"""Finite-width NTK-parameterized GD on the coin line (MAIS-O90 numerics).

f(x) = m^{-1/2} sum_j a_j relu(u_j . x), a ~ N(0,1), u ~ N(0, I_3), full-batch GD with
step eta on the population cloning loss L_eps (weights mu_eps(c)/L on p != c), explicit
backprop update with relu'(0) = 0 (MAIS-A8 Remark 1.1), simultaneous update.
B independent initializations are run in parallel. Records the probe logit at checkpoints.

Also runs the infinite-width kernel GD f_{k+1} = f_k + eta K r_k from a Gaussian-process
initialization (covariance = arc-cosine kernel K1), the m = infinity column.

Usage: python3 O90/scripts/ntk_sim.py OUT.json L eps eta B kmax m1,m2,... [seed]
Use PyTorch for the published protocol. If PyTorch is unavailable, a NumPy
reference implementation supports small CPU runs with a different RNG.
"""
import sys, json, math, time
try:
    import torch
except ModuleNotFoundError as exc:
    if exc.name != "torch":
        raise
    torch = None
else:
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    dt = torch.float64


def examples(L, eps):
    X, y, w = [], [], []
    for c in range(1, L + 1):
        mu = (1 - eps) * (c == L) + eps / L
        if mu == 0:
            continue
        for p in range(L + 1):
            if p == c:
                continue
            X.append((1.0, p, c)); y.append(1.0 if c > p else -1.0); w.append(mu / L)
    return X, y, w


def dataset(L, eps):
    return tuple(torch.tensor(t, dtype=dt, device=dev) for t in examples(L, eps))


def probe(L):
    return torch.tensor([1.0, (L + 1) // 2, 0.0], dtype=dt, device=dev)


def checkpoints(kmax):
    ks = set([0])
    k = 1
    while k <= kmax:
        for s in (1, 2, 5):
            if s * k <= kmax:
                ks.add(s * k)
        k *= 10
    ks.add(kmax)
    return sorted(ks)


def run_width(L, eps, eta, B, kmax, m, seed):
    g = torch.Generator(device=dev).manual_seed(seed)
    X, y, w = dataset(L, eps)
    z = probe(L)
    Xz = torch.cat([X, z[None]], 0)  # N+1 x 3
    a = torch.randn(B, m, generator=g, device=dev, dtype=dt)
    U = torch.randn(B, m, 3, generator=g, device=dev, dtype=dt)
    c = eta / math.sqrt(m)
    cps = checkpoints(kmax)
    out = {}
    nflips = torch.zeros(B, device=dev, dtype=torch.long)
    prev = None
    ci = 0
    for k in range(kmax + 1):
        P = U @ Xz.T                       # B m N+1
        H = torch.relu(P)
        f = (a[:, :, None] * H).sum(1) / math.sqrt(m)  # B N+1
        fp = f[:, -1]
        s = fp > 0
        if prev is not None:
            nflips += (s != prev).long()
        prev = s
        if k == cps[ci]:
            ft = f[:, :-1]
            out[k] = dict(q=float(s.double().mean()), probe_mean=float(fp.mean()),
                          probe_med=float(fp.median()),
                          train_err=float((ft * y <= 0).double().mean()),
                          min_margin_med=float((ft * y).min(1).values.median()),
                          flips_so_far_mean=float(nflips.double().mean()))
            ci += 1
            if ci == len(cps):
                break
        r = w * y * torch.sigmoid(-y * f[:, :-1])  # B N  (= -dLoss/df_i)
        Ht = H[:, :, :-1]
        Dt = (P[:, :, :-1] > 0).to(dt)
        da = c * (Ht * r[:, None, :]).sum(2)
        dU = c * a[:, :, None] * torch.einsum("bmn,nd->bmd", Dt * r[:, None, :], X)
        a = a + da
        U = U + dU
    return out, prev.cpu()


def arccos_K(A, Bm):
    na = A.norm(dim=1)[:, None]; nb = Bm.norm(dim=1)[None, :]
    G = A @ Bm.T
    rho = (G / (na * nb)).clamp(-1, 1)
    t = torch.arccos(rho)
    k1 = na * nb / (2 * math.pi) * (torch.sqrt(1 - rho ** 2) + (math.pi - t) * rho)
    k0 = G * (math.pi - t) / (2 * math.pi)
    return k1, k0


def run_kernel(L, eps, eta, B, kmax, seed):
    g = torch.Generator(device=dev).manual_seed(seed + 99)
    X, y, w = dataset(L, eps)
    z = probe(L)
    Xz = torch.cat([X, z[None]], 0)
    K1, K0 = arccos_K(Xz, Xz)
    NTK = K1 + K0
    C = torch.linalg.cholesky(K1 + 1e-12 * torch.eye(len(Xz), device=dev, dtype=dt))
    f = torch.randn(B, len(Xz), generator=g, device=dev, dtype=dt) @ C.T
    cps = checkpoints(kmax)
    out = {}
    ci = 0
    Kcols = NTK[:, :-1]  # (N+1) x N
    for k in range(kmax + 1):
        if k == cps[ci]:
            ft = f[:, :-1]
            out[k] = dict(q=float((f[:, -1] > 0).double().mean()), probe_mean=float(f[:, -1].mean()),
                          probe_med=float(f[:, -1].median()),
                          train_err=float((ft * y <= 0).double().mean()))
            ci += 1
            if ci == len(cps):
                break
        r = w * y * torch.sigmoid(-y * f[:, :-1])
        f = f + eta * r @ Kcols.T
    return out


def run_numpy(L, eps, eta, B, kmax, m, seed):
    """Small reference runs; m=None denotes fixed-kernel GD."""
    import numpy as np
    from scipy.special import expit
    from svm import ntk

    X, y, w = map(np.asarray, examples(L, eps))
    Xz = np.vstack([X, [1, (L + 1) // 2, 0]])
    rng = np.random.default_rng(seed)
    if m is None:
        cov = ntk(Xz, Xz, "k1") + 1e-12 * np.eye(len(Xz))
        f = rng.normal(size=(B, len(Xz))) @ np.linalg.cholesky(cov).T
        Kcols = ntk(Xz, X)
    else:
        a = rng.normal(size=(B, m))
        U = rng.normal(size=(B, m, 3))
        flips = np.zeros(B)
        prev = None
    out, cps = {}, set(checkpoints(kmax))

    def lower_median(v):
        return float(np.sort(v)[(len(v) - 1) // 2])

    for k in range(kmax + 1):
        if m is not None:
            P = U @ Xz.T
            H = np.maximum(P, 0)
            f = (a[:, :, None] * H).sum(1) / math.sqrt(m)
            pos = f[:, -1] > 0
            if prev is not None:
                flips += pos != prev
            prev = pos
        margins = y * f[:, :-1]
        if k in cps:
            fp = f[:, -1]
            out[k] = dict(q=float((fp > 0).mean()), probe_mean=float(fp.mean()),
                          probe_med=lower_median(fp), train_err=float((margins <= 0).mean()))
            if m is not None:
                out[k].update(min_margin_med=lower_median(margins.min(1)),
                              flips_so_far_mean=float(flips.mean()))
        if k == kmax:
            break
        r = w * y * expit(-margins)
        if m is None:
            f += eta * r @ Kcols.T
        else:
            scale = eta / math.sqrt(m)
            da = scale * (H[:, :, :-1] * r[:, None, :]).sum(2)
            dU = scale * a[:, :, None] * (((P[:, :, :-1] > 0) * r[:, None, :]) @ X)
            a, U = a + da, U + dU
    return out


if __name__ == "__main__":
    outp, L, eps, eta, B, kmax, ms = sys.argv[1:8]
    seed = int(sys.argv[8]) if len(sys.argv) > 8 else 0
    L, eps, eta, B, kmax = int(L), float(eps), float(eta), int(B), int(kmax)
    backend = "numpy" if torch is None else "torch-" + dev
    res = dict(L=L, eps=eps, eta=eta, B=B, kmax=kmax, seed=seed, widths={}, backend=backend)
    t0 = time.time()
    print("backend:", backend, flush=True)
    for m in [None] + [int(v) for v in ms.split(",")]:
        if torch is None:
            o = run_numpy(L, eps, eta, B, kmax, m, seed + (m or 99))
        elif m is None:
            o = run_kernel(L, eps, eta, B, kmax, seed)
        else:
            o, _ = run_width(L, eps, eta, B, kmax, m, seed + m)
        if m is None:
            res["kernel"] = o
        else:
            res["widths"][m] = o
        print("m", m or "kernel", time.time() - t0, o[kmax], flush=True)
        with open(outp, "w") as stream:
            json.dump(res, stream, indent=1)

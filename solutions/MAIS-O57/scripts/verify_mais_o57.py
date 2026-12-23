#!/usr/bin/env python3
"""
Standalone numerical corroboration script for MAIS-O57 (S_5 width-128 ReLU MLP circuits).

Numerical checks at width 128 and kappa = 3/50 (lambda = 1 / (2000 * sqrt(2))):
1. C1..C7 use positive splits so that each of the 128 neurons fires on some input.
2. Full-table forward pass and stationarity residuals below 1e-14 for the output
   and both inputs, with slopes in (0, 0.9) and D > 0 on every tied gate.
3. All 14,400 products classified correctly with margin > 0.17 for C1..C6.
4. Character weights over all 120^3 triples: > 0.05 on active representations
   and < 1e-12 on inactive ones for C1..C7.
5. Negative preactivations and zero logits along a C8 trajectory at t = 0, 1, 10.

The parity test compares loss with the origin at scale 0.1 on both sides of the
critical kappa = 1/4, using kappa = 3/16 and 3/8.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""
import itertools
import math
import numpy as np


def build_s5():
    elems = list(itertools.permutations(range(5)))
    n = len(elems)
    idx = {p: i for i, p in enumerate(elems)}

    def mul(p, q):
        return tuple(p[q[i]] for i in range(5))

    def inv(p):
        r = [0] * 5
        for i, x in enumerate(p):
            r[x] = i
        return tuple(r)

    def conj(g, sub):
        gi = inv(g)
        return frozenset(mul(mul(g, h), gi) for h in sub)

    def cycle_type(p):
        seen = [False] * 5
        lens = []
        for i in range(5):
            if not seen[i]:
                c = 0
                j = i
                while not seen[j]:
                    seen[j] = True
                    j = p[j]
                    c += 1
                lens.append(c)
        return tuple(sorted(lens, reverse=True))

    def sgn(p):
        return 1 if sum(l - 1 for l in cycle_type(p)) % 2 == 0 else -1

    def subgroup_from_gens(gens):
        sub = {tuple(range(5))}
        q = [tuple(range(5))]
        while q:
            x = q.pop()
            for g in gens:
                y = mul(x, g)
                if y not in sub:
                    sub.add(y)
                    q.append(y)
        return frozenset(sub)

    a5 = frozenset(p for p in elems if sgn(p) == 1)
    s4s = [frozenset(p for p in elems if p[i] == i) for i in range(5)]
    f20_0 = subgroup_from_gens([(1, 2, 3, 4, 0), (0, 2, 4, 1, 3)])
    f20s = [conj(elems[j], f20_0) for j in range(6)]

    mul_tbl = np.array([[idx[mul(elems[a], elems[b])] for b in range(n)] for a in range(n)], dtype=np.int32)
    inv_tbl = np.array([idx[inv(elems[a])] for a in range(n)], dtype=np.int32)

    ct_order = [(1, 1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2), (4, 1), (5,)]
    chars_ct = {
        "sgn":   [1, -1,  1,  1, -1, -1,  1],
        "std":   [4,  2,  0,  1, -1,  0, -1],
        "std_s": [4, -2,  0,  1,  1,  0, -1],
        "r221":  [5, -1,  1, -1, -1,  1,  0],
        "r32":   [5,  1,  1, -1,  1, -1,  0],  # dim 5, partition (3,2)
        "r311":  [6,  0, -2,  0,  0,  0,  1],  # dim 6, partition (3,1,1)
    }
    ct_idx = {c: i for i, c in enumerate(ct_order)}
    char_vecs = {k: np.array([v[ct_idx[cycle_type(p)]] for p in elems], dtype=float) for k, v in chars_ct.items()}
    return elems, idx, mul, inv, a5, s4s, f20s, mul_tbl, inv_tbl, char_vecs


def verify_circuit(name, subs, is_faithful, expected_support, kappa, data):
    elems, idx, mul, inv, _, _, _, mul_tbl, inv_tbl, char_vecs = data
    n = 120
    lam = kappa / (n * math.sqrt(2))
    r = len(subs)
    ds = [n // len(h) for h in subs]
    cells = sum(d * d for d in ds)
    assert 0 < cells <= 128, f"{name}: cells={cells} not in (0, 128]"

    m_mat = np.zeros((n, r))
    for s, sub in enumerate(subs):
        for g in sub:
            m_mat[idx[g], s] = 1.0
        m_mat[:, s] -= 1.0 / ds[s]

    c_vec = np.array([kappa * d * math.sqrt(d - 1) for d in ds])
    alpha = np.ones(r)
    for _ in range(50):
        f1 = m_mat @ alpha
        ef = np.exp(f1 - f1.max())
        p1 = ef / ef.sum()
        g_vec = np.array([sum(p1[idx[h]] for h in subs[s]) - 1.0 + c_vec[s] for s in range(r)])
        if np.linalg.norm(g_vec) < 1e-15:
            break
        h_mat = m_mat.T @ (np.diag(p1) - np.outer(p1, p1)) @ m_mat
        alpha -= np.linalg.solve(h_mat, g_vec)
    assert np.all(alpha > 0)

    # Build all unsplit coset cells, then split into exactly 128 strictly active neurons
    # (the final cell is split equally across (129 - cells) neurons; all shares positive, summing to 1).
    base_cells = []
    for s, sub in enumerate(subs):
        d = ds[s]
        t_s = (alpha[s] ** 2 * (d - 1) / (8.0 * d * d)) ** 0.25
        lcosets = []
        seen = set()
        for g in elems:
            if g not in seen:
                lcos = frozenset(mul(g, h) for h in sub)
                lcosets.append(lcos)
                seen.update(lcos)
        rcosets = []
        seen = set()
        for g in elems:
            if g not in seen:
                rcos = frozenset(mul(h, g) for h in sub)
                rcosets.append(rcos)
                seen.update(rcos)
        for lcos in lcosets:
            u = np.full(n, -t_s)
            for a in lcos:
                u[idx[a]] = t_s
            a0 = next(iter(lcos))
            for rcos in rcosets:
                v = np.full(n, -t_s)
                for b in rcos:
                    v[idx[b]] = t_s
                b0 = next(iter(rcos))
                w = np.full(n, -alpha[s] / (2.0 * t_s * d))
                for h in sub:
                    w[idx[mul(mul(a0, h), b0)]] += alpha[s] / (2.0 * t_s)
                base_cells.append((u, v, w, t_s))

    assert len(base_cells) == cells
    neurons = []
    for idx_cell, (u, v, w, t_s) in enumerate(base_cells):
        copies = (129 - cells) if idx_cell == cells - 1 else 1
        scale = math.sqrt(1.0 / copies)
        for _ in range(copies):
            neurons.append((scale * u, scale * v, scale * w, scale * t_s))
    assert len(neurons) == 128

    f_full = np.zeros((n, n, n))
    for u, v, w, _ in neurons:
        pre = u[:, None] + v[None, :]
        assert pre.max() > 0.0, "dead neuron encountered"
        act = np.maximum(pre, 0.0)
        f_full += act[:, :, None] * w[None, None, :]

    aa = np.arange(n)[:, None, None]
    bb = np.arange(n)[None, :, None]
    cc = np.arange(n)[None, None, :]
    g_idx = mul_tbl[inv_tbl[aa], mul_tbl[cc, inv_tbl[bb]]]
    err_f = float(np.max(np.abs(f_full - f1[g_idx])))
    assert err_f < 1e-13

    f_shift = f_full - f_full.max(axis=2, keepdims=True)
    ef = np.exp(f_shift)
    prob = ef / ef.sum(axis=2, keepdims=True)
    diff = prob.copy()
    ii, jj = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    diff[ii, jj, mul_tbl] -= 1.0

    # Accuracy and margin across all 14,400 pairs (a, b)
    preds = np.argmax(f_full, axis=2)
    acc = float(np.mean(preds == mul_tbl))
    true_logits = f_full[ii, jj, mul_tbl]
    masked = f_full.copy()
    masked[ii, jj, mul_tbl] = -1e9
    min_margin = float(np.min(true_logits - masked.max(axis=2)))
    if is_faithful:
        assert acc == 1.0 and min_margin > 0.17

    # Output and Clarke input gradient residuals for all 128 split neurons
    max_gw = 0.0
    max_gu = 0.0
    max_gv = 0.0
    min_sig = 1.0
    max_sig = 0.0
    min_tied_d = float("inf")
    for u, v, w, t_s in neurons:
        pre = u[:, None] + v[None, :]
        act = np.maximum(pre, 0.0)
        gw = np.tensordot(act, diff, axes=([0, 1], [0, 1])) / (n * n) + 2.0 * lam * w
        max_gw = max(max_gw, float(np.max(np.abs(gw))))
        d_mat = np.tensordot(diff, w, axes=([2], [0])) / (n * n)
        sig = np.zeros((n, n))
        sig[pre > 1e-12] = 1.0
        l_mask = u > 0
        r_mask = v > 0
        d_lrc = d_mat[np.ix_(l_mask, ~r_mask)]
        d_lcr = d_mat[np.ix_(~l_mask, r_mask)]
        min_tied_d = min(min_tied_d, float(d_lrc.min()), float(d_lcr.min()))
        sig_lrc = (2.0 * lam * t_s) / d_lrc.sum(axis=0)
        sig_lcr = (2.0 * lam * t_s) / d_lcr.sum(axis=1)
        min_sig = min(min_sig, float(sig_lrc.min()), float(sig_lcr.min()))
        max_sig = max(max_sig, float(sig_lrc.max()), float(sig_lcr.max()))
        sig[np.ix_(l_mask, ~r_mask)] = sig_lrc[None, :]
        sig[np.ix_(~l_mask, r_mask)] = sig_lcr[:, None]
        max_gu = max(max_gu, float(np.max(np.abs((sig * d_mat).sum(axis=1) + 2.0 * lam * u))))
        max_gv = max(max_gv, float(np.max(np.abs((sig * d_mat).sum(axis=0) + 2.0 * lam * v))))

    assert max_gw < 1e-14 and max_gu < 1e-14 and max_gv < 1e-14
    assert 0.0 < min_sig and max_sig < 0.9
    assert min_tied_d > 0.0

    # Numerical 3D spectral weights over S_5^3
    g_abc = mul_tbl[mul_tbl[aa, bb], inv_tbl[cc]]
    f_norm = float(np.linalg.norm(f_full))
    weights = {}
    for k, vec in char_vecs.items():
        chi_3d = vec[g_abc]
        weights[k] = float(abs(np.sum(f_full * chi_3d)) / (f_norm * math.sqrt(n ** 3)))

    for k, val in weights.items():
        if k in expected_support:
            assert val > 0.05, f"{name}: active irrep {k} weight {val} <= 0.05"
        else:
            assert val < 1e-12, f"{name}: inactive irrep {k} weight {val} >= 1e-12"

    active_str = ", ".join(f"{k}:{v:.4f}" for k, v in weights.items() if v > 1e-12)
    print(
        f"{name:15s} cells={cells:3d}->128 acc={acc*100:5.1f}% marg={min_margin:+.4f} "
        f"max(|gw|,|gu|,|gv|)={max(max_gw,max_gu,max_gv):.1e} sig=[{min_sig:.4f},{max_sig:.4f}] "
        f"minD={min_tied_d:.2e} spec=({active_str})"
    )


def verify_cone_c8(kappa):
    n = 120
    lam = kappa / (n * math.sqrt(2))
    rng = np.random.default_rng(57)
    u0 = -0.2 - rng.random((128, n))
    v0 = -0.2 - rng.random((128, n))
    w0 = rng.normal(size=(128, n))
    for t in [0.0, 1.0, 10.0]:
        decay = math.exp(-2.0 * lam * t)
        ut, vt, wt = decay * u0, decay * v0, decay * w0
        pre = ut[:, :, None] + vt[:, None, :]
        max_pre = float(pre.max())
        assert max_pre < 0.0, f"C8 cone violated at t={t}: max pre={max_pre}"
        f_t = np.maximum(pre, 0.0).reshape(128, n * n).T @ wt
        assert np.all(f_t == 0.0)
    print("C8_empty        cells=  0->128 (concrete U_empty trajectory verified at t=0,1,10: max(u+v)<0, f=0, K_eps=empty)")


def verify_sharp_threshold(data):
    _, _, _, _, a5, _, _, mul_tbl, _, char_vecs = data
    n = 120
    sgn = char_vecs["sgn"]
    u0 = sgn.copy()
    v0 = sgn.copy()
    w0 = math.sqrt(2.0) * sgn
    norm_sq = float(np.sum(u0 ** 2) + np.sum(v0 ** 2) + np.sum(w0 ** 2))
    assert abs(norm_sq - 480.0) < 1e-12
    act0 = np.maximum(u0[:, None] + v0[None, :], 0.0)
    q0 = float(np.sum(act0 * w0[mul_tbl])) / (n * n)
    lam_crit = 1.0 / (480.0 * math.sqrt(2.0))
    assert abs(q0 / norm_sq - lam_crit) < 1e-15

    def parity_loss(t, lam):
        f = (t * t) * act0[:, :, None] * w0[None, None, :]
        f_max = f.max(axis=2, keepdims=True)
        lse = np.log(np.exp(f - f_max).sum(axis=2)) + f_max[:, :, 0]
        ii, jj = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
        ce = float(np.mean(lse - f[ii, jj, mul_tbl]))
        return ce + lam * (t * t) * norm_sq

    log120 = math.log(120.0)
    lam_below = (3.0 / 16.0) / (n * math.sqrt(2.0))  # kappa = 3/16 < 1/4
    lam_above = (3.0 / 8.0) / (n * math.sqrt(2.0))   # kappa = 3/8 > 1/4
    l_below = parity_loss(0.1, lam_below)
    l_above = parity_loss(0.1, lam_above)
    assert l_below < log120, f"expected parity beat below lam_crit: {l_below} vs {log120}"
    assert l_above > log120, f"expected origin beat above lam_crit: {l_above} vs {log120}"
    print(
        f"SHARP THRESHOLD kappa_crit=1/4 (lam_crit=1/(480*sqrt(2))={lam_crit:.6e}): "
        f"q/||theta||^2={q0/norm_sq:.6e}, L(0.1; kappa=3/16)-log120={l_below-log120:+.3e}<0, "
        f"L(0.1; kappa=3/8)-log120={l_above-log120:+.3e}>0"
    )


def main():
    data = build_s5()
    _, _, _, _, a5, s4s, f20s, _, _, _ = data
    kappa = 3.0 / 50.0
    print("=== MAIS-O57 Full-Space Width-128 Numerical Corroboration at kappa = 3/50 (lambda = 1/(2000*sqrt(2))) ===")
    for name, subs, faithful, support in [
        ("C1_5S4",        s4s,                         True,  {"std"}),
        ("C2_4S4_A5",     s4s[:4] + [a5],              True,  {"sgn", "std"}),
        ("C3_3F20",       f20s[:3],                    True,  {"r221"}),
        ("C4_3F20_A5",    f20s[:3] + [a5],             True,  {"sgn", "r221"}),
        ("C5_S4_2F20",    [s4s[0]] + f20s[:2],         True,  {"std", "r221"}),
        ("C6_S4_2F20_A5", [s4s[0]] + f20s[:2] + [a5],  True,  {"sgn", "std", "r221"}),
        ("C7_A5",         [a5],                        False, {"sgn"}),
    ]:
        verify_circuit(name, subs, faithful, support, kappa, data)
    verify_cone_c8(kappa)
    verify_sharp_threshold(data)
    print("NUMERICAL CHECKS PASSED FOR ALL 8 SUBSETS AND BOTH THRESHOLD EXAMPLES.")


if __name__ == "__main__":
    main()

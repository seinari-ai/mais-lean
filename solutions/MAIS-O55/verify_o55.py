#!/usr/bin/env python3
"""
Exact finite identities and illustrative numerical diagnostics for MAIS-O55:
Neuron purity and representation selection for S_3 networks.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import numpy as np
import sympy as sp
from itertools import permutations


# Exact group S_3 table matching the Lean 4 formalization:
# 0=id, 1=(12), 2=(01), 3=(012), 4=(021), 5=(02), with mul6(a, b) = b o a.
PERMS = [
    (0, 1, 2),  # 0: id
    (0, 2, 1),  # 1: (12)
    (1, 0, 2),  # 2: (01)
    (1, 2, 0),  # 3: (012)
    (2, 0, 1),  # 4: (021)
    (2, 1, 0),  # 5: (02)
]
IDX = {p: i for i, p in enumerate(PERMS)}
MUL6 = [[IDX[tuple(PERMS[b][PERMS[a][k]] for k in range(3))] for b in range(6)] for a in range(6)]
INV6 = [next(j for j in range(6) if MUL6[i][j] == 0) for i in range(6)]
CHI_SGN = [1, -1, -1, 1, 1, -1]
CHI_STD = [2, 0, 0, -1, -1, 0]


def verify_symbolic_golden_ratio():
    s5 = sp.sqrt(5)
    phi2 = (3 + s5) / 2
    phim2 = (3 - s5) / 2
    u5r = [phi2, -1, -1, -s5, phi2, -1]
    v5r = [1, s5, -phi2, 1, 1, -phi2]
    w5r = [1, -phim2, -phim2, 1, 1, -s5]

    c_uv_sq = sp.simplify(2 * (sum(x**2 for x in u5r) + sum(x**2 for x in v5r)))
    c_w_sq = sp.simplify(2 * sum(x**2 for x in w5r))
    assert sp.simplify(c_uv_sq - 12 * (5 + s5)) == 0
    assert sp.simplify(c_w_sq - 6 * (5 - s5)) == 0

    # Exact (1/2, 1/2) impurity between sgn and std
    def split(vec):
        m = sum(vec) / 6
        vc = [x - m for x in vec]
        tot = sp.simplify(sum(x**2 for x in vc))
        sgn_e = sp.simplify(sum(vc[i] * CHI_SGN[i] for i in range(6)) ** 2 / 6)
        return tot, sgn_e

    e_uv_tot = sp.simplify(split(u5r)[0] + split(v5r)[0])
    e_uv_sgn = sp.simplify(split(u5r)[1] + split(v5r)[1])
    e_w_tot, e_w_sgn = split(w5r)
    sgn_norm = sp.simplify(e_uv_sgn / c_uv_sq + e_w_sgn / c_w_sq)
    tot_norm = sp.simplify(e_uv_tot / c_uv_sq + e_w_tot / c_w_sq)
    assert sp.simplify(2 * sgn_norm - tot_norm) == 0

    # Exact q_5 and spectral weights
    pos = [(a, b) for a in range(6) for b in range(6) if sp.simplify(u5r[a] + v5r[b]) > 0]
    zero = [(a, b) for a in range(6) for b in range(6) if sp.simplify(u5r[a] + v5r[b]) == 0]
    assert len(pos) == 11 and len(zero) == 14
    assert all(w5r[MUL6[a][b]] < 0 for (a, b) in zero)

    num_q = sp.simplify(sum((u5r[a] + v5r[b]) * w5r[MUL6[a][b]] for (a, b) in pos))
    q5 = sp.simplify(num_q / (36 * sp.sqrt(c_uv_sq * c_w_sq)))
    assert sp.simplify(q5 - (sp.sqrt(2) + sp.sqrt(10)) / 288) == 0

    # Spectral weights b_sgn^2, b_std^2
    act_sq = sp.simplify(sum((u5r[a] + v5r[b]) ** 2 for (a, b) in pos))
    w_sq = sp.simplify(sum(x**2 for x in w5r))
    norm_f_sq = sp.simplify(act_sq * w_sq)
    assert norm_f_sq == 1080
    # Direct sum over S_3^3
    ip_sgn = sp.simplify(
        sum((u5r[a] + v5r[b]) * w5r[c] * CHI_SGN[MUL6[MUL6[a][b]][INV6[c]]]
            for (a, b) in pos for c in range(6))
    )
    ip_std = sp.simplify(
        sum((u5r[a] + v5r[b]) * w5r[c] * CHI_STD[MUL6[MUL6[a][b]][INV6[c]]]
            for (a, b) in pos for c in range(6))
    )
    b_sgn_sq = sp.simplify(ip_sgn**2 / (216 * norm_f_sq))
    b_std_sq = sp.simplify(ip_std**2 / (216 * norm_f_sq))
    assert sp.simplify(b_sgn_sq - (3 + s5) ** 2 / 720) == 0
    assert sp.simplify(b_std_sq - sp.Rational(1, 720)) == 0
    print(f"[OK] Golden-ratio x^(5): q_5 = {float(q5):.10f}, b_sgn = {float(sp.sqrt(b_sgn_sq)):.8f}, "
          f"b_std = {float(sp.sqrt(b_std_sq)):.8f}, purity = (0.5, 0.5)")


def verify_quadratic_clt(n_samples=200000, seed=0):
    M = np.zeros((36, 36))
    for a in range(6):
        for b in range(6):
            for ap in range(6):
                for bp in range(6):
                    M[6 * a + b, 6 * ap + bp] = (
                        4.0 + 2.0 * (a == ap) + 2.0 * (b == bp) + 4.0 * (a == ap and b == bp)
                    )
    vals, counts = np.unique(np.round(np.linalg.eigvalsh(M), 8), return_counts=True)
    assert list(zip(vals.tolist(), counts.tolist())) == [(4.0, 25), (16.0, 10), (172.0, 1)]
    rng = np.random.default_rng(seed)
    z1 = rng.standard_normal(n_samples)
    z2 = rng.standard_normal(n_samples)
    W = (rng.chisquare(123, n_samples) + 4.0 * rng.chisquare(50, n_samples)
         + 43.0 * rng.chisquare(5, n_samples))
    denom = z1**2 + z2**2 + W
    bs = np.sqrt(z1**2 / denom)
    bt = np.sqrt(z2**2 / denom)
    print("[OK] Quadratic CLT covariance M spectrum = {4 (x25), 16 (x10), 172 (x1)}")
    for eps in [0.005, 0.01, 0.02, 0.05]:
        s_in = bs > eps
        t_in = bt > eps
        p0 = np.mean(~s_in & ~t_in)
        ps = np.mean(s_in & ~t_in)
        pt = np.mean(~s_in & t_in)
        pb = np.mean(s_in & t_in)
        print(f"     CLT eps={eps:.3f}: empty={p0:.5f}, sgn={ps:.5f}, std={pt:.5f}, both={pb:.5f}")


def show_relu_score_bins(n_trials=2000, steps=2500, dt=0.06, seed=42):
    rng = np.random.default_rng(seed)
    mul = np.array(MUL6)
    X = rng.standard_normal((n_trials, 18))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    u, v, w = X[:, :6], X[:, 6:12], X[:, 12:18]
    for _ in range(steps):
        pre = u[:, :, None] + v[:, None, :]
        act = np.maximum(pre, 0.0)
        gate = (pre > 0.0).astype(float)
        wc = w - w.mean(axis=1, keepdims=True)
        wm = wc[:, mul]
        gu = np.sum(gate * wm, axis=2) / 36.0
        gv = np.sum(gate * wm, axis=1) / 36.0
        gw = np.zeros_like(w)
        for c in range(6):
            gw[:, c] = np.sum(act * (mul == c)[None, :, :], axis=(1, 2)) / 36.0
        gw -= gw.mean(axis=1, keepdims=True)
        q = np.sum(act * wm, axis=(1, 2)) / 36.0
        u = u + dt * (gu - 2.0 * q[:, None] * u)
        v = v + dt * (gv - 2.0 * q[:, None] * v)
        w = w + dt * (gw - 2.0 * q[:, None] * w)
        nrm = np.sqrt(np.sum(u**2 + v**2 + w**2, axis=1, keepdims=True))
        u /= nrm; v /= nrm; w /= nrm
    pre = u[:, :, None] + v[:, None, :]
    act = np.maximum(pre, 0.0)
    wc = w - w.mean(axis=1, keepdims=True)
    q = np.sum(act * wc[:, mul], axis=(1, 2)) / 36.0
    q1 = 1.0 / (24.0 * np.sqrt(2.0))
    q5 = (np.sqrt(2.0) + np.sqrt(10.0)) / 288.0
    c_sgn = np.sum(np.abs(q - q1) < 5e-4)
    c_std = np.sum((q > q5 + 5e-4) & (q < q1 - 5e-4))
    c_mix = np.sum(np.abs(q - q5) < 5e-4)
    c_sil = np.sum(q < 1e-4)
    print(f"[illustration] Finite-step q bins (N={n_trials}): "
          f"near_q1={c_sgn/n_trials:.4f}, between={c_std/n_trials:.4f}, "
          f"near_q5={c_mix/n_trials:.4f}, low={c_sil/n_trials:.4f}, "
          f"outside={n_trials - c_sgn - c_std - c_mix - c_sil}")


def verify_joint_gates():
    # Strict comparisons u_a > -v_b are determined by the total order.
    patterns = {(a > c, a > d, b > c, b > d)
                for a, b, c, d in permutations(range(4))}
    assert len(patterns) == 14
    assert max(b + c - a - d for a, b, c, d in patterns) == 1
    assert (0, 1, 1, 0) not in patterns
    print('[OK] Four-gate block: 14 chambers; maximum cut value 1')


def verify_subgroups():
    eta = sp.Symbol('eta', positive=True)
    for H, scores in [({0, 3, 4}, (sp.Rational(1, 4), 0)),
                      ({0, 1}, (0, sp.Rational(1, 18))),
                      ({0}, (sp.Rational(1, 180), sp.Rational(1, 45)))]:
        k = 6 // len(H)
        u = [(1 if a in H else -1) / (2 * sp.sqrt(6)) for a in range(6)]
        w = [(k * int(c in H) - 1) / sp.sqrt(12 * (k - 1)) for c in range(6)]
        q = sp.sqrt(k-1) / (6 * sp.sqrt(2) * k**2)
        p = eta * (k - 1) / k
        gu, gv, gw = [[0] * 6 for _ in range(3)]
        norm, ips = 0, [0, 0]
        for a in range(6):
            for b in range(6):
                z = u[a] + u[b]
                if z < 0:
                    continue
                ab = MUL6[a][b]
                if z == 0:
                    assert w[ab] < 0
                for c in range(6):
                    prob = (sp.Rational(1, 6) if z == 0 or c not in H else
                            (k - (k-1)*eta) / 6)
                    if z != 0 and c not in H:
                        prob = eta / 6
                    residual = (int(c == ab) - prob) / 36
                    gu[a] += (p if z == 0 else 1) * residual * w[c]
                    gv[b] += (p if z == 0 else 1) * residual * w[c]
                    gw[c] += z * residual
                    norm += (z*w[c])**2
                    for j, chi in enumerate((CHI_SGN, CHI_STD)):
                        ips[j] += z*w[c]*chi[MUL6[ab][INV6[c]]]
        for gradient, vec in [(gu, u), (gv, u), (gw, w)]:
            assert all(sp.simplify(g - 2*eta*q*x) == 0 for g, x in zip(gradient, vec))
        assert tuple(sp.simplify(t**2 / (216*norm)) for t in ips) == scores
        print(f'[OK] k={k}: common slope {p}, squared scores {scores}')


if __name__ == '__main__':
    verify_joint_gates()
    verify_subgroups()
    verify_symbolic_golden_ratio()
    verify_quadratic_clt()
    show_relu_score_bins()

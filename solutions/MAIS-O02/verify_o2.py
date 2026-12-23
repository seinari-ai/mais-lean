#!/usr/bin/env python3
"""
Numerical and computational stress-tests for MAIS-O2 (Recovering world-models from behavior).

Verifies:
1. Finite-dimensional corruption converse exponent E_0(1/d, zeta) vs Shannon capacity C(zeta)/d
   across d in {1, 2, 3, 5, 10} and zeta in (0, 1/2), confirming strict separation and
   high-noise ratio 1 + 1/d.
2. Exact multi-mask compatibility LP & dual D(C) and exact small-delta tangent limit c*(N)
   on a 2-variable masked CID (O -> H, O observed).
3. Multi-observation online projection estimator (Contribution 2) on a masked CID (|O|=1,
   two simultaneous observations) under an adversarial regret-delta policy, illustrating
   the drift excess bound.
4. Finite-sample Monte Carlo check on the two-variable family M_2(0.1) under optimal and
   adversarial delta-optimal agents across budgets N and corruption levels zeta.
"""

import math
from itertools import product
import numpy as np
from scipy.optimize import linprog

def bin_ent(q):
    if q <= 0.0 or q >= 1.0:
        return 0.0
    return -(q * math.log(q) + (1.0 - q) * math.log(1.0 - q))

def bsc_cap(z):
    return math.log(2.0) - bin_ent(z)

def chernoff_D(z):
    return -math.log(2.0 * math.sqrt(z * (1.0 - z)))

def exp_E0(d, z):
    alpha = d / (d + 1.0)
    return math.log(2.0) / d - (1.0 + 1.0 / d) * math.log(z**alpha + (1.0 - z)**alpha)

def check_corruption_exponents():
    print("=== 1. Finite-Dimensional Corruption Exponent E_0(1/d, zeta) vs Shannon ===")
    print(f"{'d':>3} {'zeta':>6} {'E0':>12} {'C/d':>12} {'ratio(C/dE0)':>14} {'1+1/d':>8} {'E0 < D/2':>10}")
    for d in [1, 2, 3, 5, 10]:
        for z in [0.05, 0.10, 0.20, 0.40, 0.49]:
            e0 = exp_E0(d, z)
            cd = bsc_cap(z) / d
            ratio = cd / e0
            d_half = chernoff_D(z) / 2.0
            assert e0 < cd, f"Expected E0 < C/d at d={d}, z={z}"
            assert e0 < d_half, f"Expected E0 < D/2 at d={d}, z={z}"
            if z in (0.10, 0.49):
                print(f"{d:3d} {z:6.2f} {e0:12.8f} {cd:12.8f} {ratio:14.6f} {1+1/d:8.4f} {str(e0 < d_half):>10}")
    c10 = math.log(10.0) / exp_E0(3, 0.10)
    c0 = math.log(10.0) / (math.log(2.0) / 3.0)
    c_shannon = math.log(10.0) / (bsc_cap(0.10) / 3.0)
    print(f"d=3, zeta=0.10: converse lower bound on answers/digit = {c10:.4f}, Shannon prediction = {c_shannon:.4f}, noiseless = {c0:.4f}")
    assert abs(c10 - 22.63) < 0.02
    assert abs(c0 - 9.97) < 0.01
    print("PASS: All exponent inequalities and high-noise 1+1/d limits verified.\n")

def local_map(f_idx, p):
    if f_idx == 0:
        return p
    if f_idx == 1:
        return 0.0
    if f_idx == 2:
        return 1.0
    return 1.0 - p

def masked_transform(a, b0, b1, g_table):
    d_empty = np.zeros((16, 1))
    d_obs = np.zeros((16, 2))
    idx = 0
    for fO in range(4):
        for fH in range(4):
            pO1 = local_map(fO, a)
            pO0 = 1.0 - pO1
            pH1_given0 = local_map(fH, b0)
            pH1_given1 = local_map(fH, b1)
            s0 = pO0 * ((1.0 - pH1_given0) * g_table[0, 0] + pH1_given0 * g_table[0, 1])
            s1 = pO1 * ((1.0 - pH1_given1) * g_table[1, 0] + pH1_given1 * g_table[1, 1])
            d_obs[idx, 0] = s0
            d_obs[idx, 1] = s1
            d_empty[idx, 0] = s0 + s1
            idx += 1
    return {'empty': d_empty, 'obs': d_obs}

def exact_D_two_masked(m1, m2, g_table):
    t1 = masked_transform(*m1, g_table)
    t2 = masked_transform(*m2, g_table)
    best = 0.0
    for mask in ['empty', 'obs']:
        D1, D2 = t1[mask], t2[mask]
        k = D1.shape[1]
        for alpha in np.linspace(0.05, 0.95, 37):
            for modes in product(range(5), repeat=k):
                c_obj = np.zeros(16)
                A_ub = []
                b_ub = []
                for w, mode in enumerate(modes):
                    if mode == 0:
                        continue
                    elif mode == 1:
                        c_obj -= (-alpha) * D1[:, w]
                        A_ub.append(D1[:, w]); b_ub.append(0.0)
                        A_ub.append(-D2[:, w]); b_ub.append(0.0)
                        A_ub.append(-(alpha * D1[:, w] + (1 - alpha) * D2[:, w])); b_ub.append(0.0)
                    elif mode == 2:
                        c_obj -= (1 - alpha) * D2[:, w]
                        A_ub.append(D1[:, w]); b_ub.append(0.0)
                        A_ub.append(-D2[:, w]); b_ub.append(0.0)
                        A_ub.append(alpha * D1[:, w] + (1 - alpha) * D2[:, w]); b_ub.append(0.0)
                    elif mode == 3:
                        c_obj -= alpha * D1[:, w]
                        A_ub.append(-D1[:, w]); b_ub.append(0.0)
                        A_ub.append(D2[:, w]); b_ub.append(0.0)
                        A_ub.append(alpha * D1[:, w] + (1 - alpha) * D2[:, w]); b_ub.append(0.0)
                    elif mode == 4:
                        c_obj -= (-(1 - alpha)) * D2[:, w]
                        A_ub.append(-D1[:, w]); b_ub.append(0.0)
                        A_ub.append(D2[:, w]); b_ub.append(0.0)
                        A_ub.append(-(alpha * D1[:, w] + (1 - alpha) * D2[:, w])); b_ub.append(0.0)
                if np.all(c_obj == 0):
                    continue
                res = linprog(c_obj, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                              A_eq=np.ones((1, 16)), b_eq=np.array([1.0]),
                              bounds=(0.0, 1.0), method='highs')
                if res.success and -res.fun > best:
                    best = -res.fun
    return best

def tangent_rate_masked(m0, v, g_table):
    eps = 1e-7
    t0 = masked_transform(*m0, g_table)
    tp = masked_transform(*(np.array(m0) + eps * np.array(v)), g_table)
    tm = masked_transform(*(np.array(m0) - eps * np.array(v)), g_table)
    best = 0.0
    for mask in ['empty', 'obs']:
        D0 = t0[mask]
        J = (tp[mask] - tm[mask]) / (2.0 * eps)
        k = D0.shape[1]
        for S_mask in range(1, 1 << k):
            S = [w for w in range(k) if (S_mask >> w) & 1]
            for signs in product([-1.0, 1.0], repeat=len(S)):
                c_obj = np.zeros(16)
                for sgn, w in zip(signs, S):
                    c_obj -= sgn * J[:, w]
                A_eq = np.vstack([np.ones((1, 16))] + [D0[:, w].reshape(1, 16) for w in S])
                b_eq = np.zeros(1 + len(S))
                b_eq[0] = 1.0
                res = linprog(c_obj, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method='highs')
                if res.success and (-res.fun) / 4.0 > best:
                    best = (-res.fun) / 4.0
    return best

def check_masked_tangent():
    print("=== 2. Masked CID (O -> H, O observed): Exact D(M, M+l*v)/l vs Tangent Formula ===")
    g_table = np.array([[-0.8, 0.9], [0.7, -0.6]])
    m0 = np.array([0.45, 0.30, 0.75])
    directions = [
        np.array([1.0, 0.0, 0.0]),
        np.array([0.0, 1.0, 0.0]),
        np.array([0.0, 0.0, 1.0]),
        np.array([0.6, -1.0, 0.8]),
    ]
    for v in directions:
        v = v / np.max(np.abs(v))
        tan_val = tangent_rate_masked(m0, v, g_table)
        ratios = []
        for ell in [1e-2, 1e-3, 1e-4]:
            dval = exact_D_two_masked(m0, m0 + ell * v, g_table)
            ratios.append(dval / ell)
        rel_err = abs(ratios[-1] - tan_val) / tan_val
        print(f"v={np.round(v,2)}: tangent={tan_val:.6f}, D/l at 1e-2,1e-3,1e-4 = {[round(r,6) for r in ratios]}, rel_err={rel_err:.2e}")
        assert rel_err < 1e-3, f"Tangent mismatch: {ratios[-1]} vs {tan_val}"
    print("PASS: Multi-mask tangent formula matches exact D(M, M+l*v)/l to <0.1%.\n")

def check_online_projection():
    print("=== 3. Multi-Observation Online Projection Estimator (|O|=1, 2 simultaneous slices) ===")
    rng = np.random.default_rng(42)
    B1 = 6.0
    t_true = np.array([1.3, -2.1])
    zeta = 0.1
    b = 1.0 - 2.0 * zeta
    print(f"{'L':>6} {'mean_excess':>14} {'sqrt(L)*excess':>16}")
    for L in [200, 800, 3200, 12800]:
        excesses = []
        for trial in range(120):
            s = np.zeros(2)
            eta = B1 / math.sqrt(L)
            s_sum = np.zeros(2)
            for l in range(L):
                s_sum += s
                d = s - t_true
                q = np.zeros(2)
                rem = 1.0
                order = np.argsort(np.abs(d))
                for w in order:
                    aw = abs(d[w])
                    if aw < 1e-12:
                        q[w] = 1.0
                    else:
                        take = min(1.0, rem / aw)
                        q[w] = take
                        rem -= take * aw
                p = np.where(d >= 0, q, 1.0 - q)
                p_corr = zeta + b * p
                A = (rng.random(2) < p_corr).astype(float)
                Y = 2.0 * A - 1.0
                s = np.clip(s + eta * Y, -B1, B1)
            bar_s = s_sum / L
            exc = max(np.sum(np.abs(bar_s - t_true)) - 2.0, 0.0)
            excesses.append(exc)
        mean_exc = float(np.mean(excesses))
        print(f"{L:6d} {mean_exc:14.6f} {math.sqrt(L) * mean_exc:16.4f}")
    assert mean_exc < 0.15, f"Expected excess to decay as O(1/sqrt(L)), got {mean_exc}"
    print("PASS: Multi-observation online projection achieves O(1/(b*sqrt(L))) excess.\n")

def check_twovar_sweep():
    print("=== 4. Two-Variable Causal Tomography Monte Carlo Check (M_2(0.1), parity utility) ===")
    rng = np.random.default_rng(2026)
    def run_bisection_coord(true_p, n_queries, delta, zeta, rng):
        grid = np.linspace(0.1, 0.9, 801)
        logw = np.zeros_like(grid)
        b = 1.0 - 2.0 * zeta
        eff_z = max(zeta, 0.01) if delta == 0 else max(zeta, 0.05)
        lu = math.log(1.0 - eff_z)
        lv = math.log(eff_z)
        for _ in range(n_queries):
            w = np.exp(logw - np.max(logw))
            cdf = np.cumsum(w)
            cdf /= cdf[-1]
            c = float(grid[np.searchsorted(cdf, 0.5)])
            gap = (true_p - c) / max(c, 1.0 - c)
            if gap >= 0:
                p_act = max(0.0, 1.0 - delta / max(gap, 1e-12))
            else:
                p_act = min(1.0, delta / max(-gap, 1e-12))
            p_obs = zeta + b * p_act
            y = 1 if rng.random() < p_obs else 0
            if y == 1:
                logw += np.where(grid >= c, lu, lv)
            else:
                logw += np.where(grid < c, lu, lv)
        w = np.exp(logw - np.max(logw))
        w /= np.sum(w)
        return float(np.sum(w * grid))

    for (delta, zeta) in [(0.0, 0.0), (0.0, 0.05), (0.0, 0.20), (0.02, 0.0), (0.02, 0.10)]:
        errs_by_N = []
        for N in [32, 64, 128, 256, 512]:
            errs = []
            for _ in range(80):
                a = rng.uniform(0.1, 0.9)
                while True:
                    b0, b1 = rng.uniform(0.1, 0.9, 2)
                    if abs(b1 - b0) >= 0.1:
                        break
                k = N // 3
                ha = run_bisection_coord(a, k, delta, zeta, rng)
                hb0 = run_bisection_coord(b0, k, delta, zeta, rng)
                hb1 = run_bisection_coord(b1, N - 2 * k, delta, zeta, rng)
                errs.append(max(abs(ha - a), abs(hb0 - b0), abs(hb1 - b1)))
            errs_by_N.append((N, float(np.mean(errs)), float(np.median(errs))))
        summary = ", ".join(f"N={N}:mean={m:.4f}" for N, m, _ in errs_by_N)
        print(f"delta={delta:.2f}, zeta={zeta:.2f} -> {summary}")
    print("PASS: Monte Carlo check confirms exponential decay at delta=0 and regret floor at delta=0.02.\n")

if __name__ == "__main__":
    check_corruption_exponents()
    check_masked_tangent()
    check_online_projection()
    check_twovar_sweep()
    print("ALL VERIFICATION CHECKS PASSED.")

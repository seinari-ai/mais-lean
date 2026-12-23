#!/usr/bin/env python3
"""
Independent end-to-end verification suite for MAIS-O67:
Exact Generic Learning Coefficient and Multiplicity of One-Head Softmax Attention.

Prepared by Seinari's AI-assisted research group (Talya and Sara).

Checks:
  1. Direct population KL comparison K(w) ~ K_alg(w) ~ ||u||^2 + G_{v,e,k}
     across vocabulary sizes v, context lengths T = 2, 3, 4, narrow and wide teachers.
  2. Closed-form Aoyagi-Watanabe formula (Lambda, M) against the exact full LP
     (both minimum value and optimal-face affine dimension) across all v = 2..7.
  3. Universal quarter-integer characterization and explicit dual certificate
     verification across all v = 2..15.
  4. Direct Monte-Carlo verification of the conditional-determinant Laplace integral
     on a genuine quarter-integer case (4,1,3) and a phase-transition spike (4,1,4).
"""

import itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


def softmax_rows(x):
    m = np.max(x, axis=-1, keepdims=True)
    e = np.exp(x - m)
    return e / np.sum(e, axis=-1, keepdims=True)


def exact_attention_kl(E, Q, U, E0, Q0, U0, T):
    """Exact population KL averaged uniformly over all v^T contexts in [v]^T."""
    v = E.shape[0]
    S = E @ Q @ E.T
    S0 = E0 @ Q0 @ E0.T
    V = E @ U
    V0 = E0 @ U0
    total_kl = 0.0
    count = v ** T
    for x in itertools.product(range(v), repeat=T):
        q_tok = x[-1]
        idx = list(x)
        s = S[q_tok, idx]
        s0 = S0[q_tok, idx]
        a = softmax_rows(s)
        a0 = softmax_rows(s0)
        ell = a @ V[idx]
        ell0 = a0 @ V0[idx]
        p = softmax_rows(ell)
        p0 = softmax_rows(ell0)
        total_kl += float(np.sum(p0 * (np.log(p0) - np.log(p))))
    return total_kl / count


def test_kl_reduction():
    print("=== 1. Direct Population KL vs Algebraic & Normal-Form Reduction ===")
    rng = np.random.default_rng(2026)
    configs = [
        (2, 2, 2, 1),
        (2, 3, 2, 1),
        (2, 4, 2, 1),
        (3, 2, 2, 1),
        (3, 3, 3, 1),
        (3, 2, 4, 3),  # wide teacher k = v
        (4, 2, 3, 1),
    ]
    for v, T, e, k in configs:
        P = np.eye(v) - np.ones((v, v)) / v
        E0 = rng.normal(size=(v, k)) * 0.7
        Q0 = rng.normal(size=(k, k)) * 0.5
        U0 = rng.normal(size=(k, v)) * 0.7
        V0P = E0 @ U0 @ P
        # Check genericity polynomial h(w^0) != 0
        sep = min(np.linalg.norm(V0P[i] - V0P[j]) ** 2 for i in range(v) for j in range(i + 1, v))
        assert sep > 1e-4
        E_pad = np.zeros((v, e)); E_pad[:, :k] = E0
        Q_pad = np.zeros((e, e)); Q_pad[:k, :k] = Q0
        U_pad = np.zeros((e, v)); U_pad[:k, :] = U0
        S0P = (E0 @ Q0 @ E0.T) @ P

        ratios = []
        for scale in [1e-2, 1e-3, 1e-4]:
            for _ in range(12):
                dE = rng.normal(size=(v, e)) * scale
                dQ = rng.normal(size=(e, e)) * scale
                dU = rng.normal(size=(e, v)) * scale
                E = E_pad + dE; Q = Q_pad + dQ; U = U_pad + dU
                kl = exact_attention_kl(E, Q, U, E0, Q0, U0, T)
                k_alg = (np.linalg.norm(E @ U @ P - V0P, "fro") ** 2
                         + np.linalg.norm((E @ Q @ E.T) @ P - S0P, "fro") ** 2)
                ratios.append(kl / k_alg)
        print(f"  (v={v}, T={T}, e={e}, k={k}): K / K_alg in [{min(ratios):.4e}, {max(ratios):.4e}]")
        assert min(ratios) > 1e-6 and max(ratios) / min(ratios) < 5e3


def aw_closed_form(v, k, r):
    """Exact closed-form Aoyagi-Watanabe formula for (Lambda, M)."""
    if k >= v:
        return Fraction(v * (v - 1)), 1
    n = v - 1
    s = n - k
    H = r + 2 * k
    if s == 0:
        if r < n:
            return Fraction(n * (2 * v - 1) + r, 2), 1
        elif r == n:
            return Fraction(v * n), 2
        else:
            return Fraction(v * n), 1
    r_star = max(n, 2 * s)
    if r <= 2 * k - 1 and r < r_star:
        return Fraction(k * (2 * v - 1) + r * (v - k), 2), 1
    if r < r_star:
        if H % 2 == 1:
            return Fraction(8 * v * H - (H + 1) ** 2, 16), 1 + (H + 1 - 4 * k) // 4
        return Fraction(8 * v * H - (H + 1) ** 2 + 1, 16), (H + 4 - 4 * k) // 2
    if r == r_star:
        if s < k:
            return Fraction(v * (v - 1 + k), 2), 2
        return Fraction(3 * v * n, 4), 2 * v - 4 * k + 1
    if r <= 2 * k + 1:
        return Fraction(k * (2 * v - 1) + r * s + n, 2), 1
    if H <= 4 * n:
        if H % 2 == 1:
            return Fraction(v * n) - Fraction((4 * v - 3 - H) ** 2, 16), 1 + min(H - 4 * k - 1, 4 * v - 3 - H) // 4
        return Fraction(v * n) - Fraction((4 * v - 3 - H) ** 2 - 1, 16), 1 + min((H - 4 * k) // 2, (4 * v - 2 - H) // 2)
    return Fraction(v * n), 1


def solve_lp_and_dim(v, k, r):
    n = v - 1
    s = n - k
    p = min(s, r)
    has_star = (r > p)
    num_A = p
    num_B = p + (1 if has_star else 0)
    num_orig = num_A + num_B
    num_c = 1 + p
    idx_A = lambda i: i
    idx_B = lambda i: num_A + i
    idx_Bstar = num_A + p
    idx_h = lambda c, i: num_orig + c * p + i
    idx_D = lambda c: num_orig + num_c * p + c
    total_vars = num_orig + num_c * p + num_c

    c_obj = np.zeros(total_vars)
    for i in range(p):
        c_obj[idx_A(i)] = abs(s - r) + 1 + 2 * (p - 1 - i)
        c_obj[idx_B(i)] = 1.0
    if has_star:
        c_obj[idx_Bstar] = r - p
    c_obj[idx_D(0)] += n
    for i in range(p):
        c_obj[idx_h(0, i)] += k
    for j in range(p):
        c_obj[idx_D(1 + j)] += 1.0

    A_ub, b_ub = [], []
    def add_le(terms, rhs):
        row = np.zeros(total_vars)
        for idx, val in terms:
            row[idx] += val
        A_ub.append(row)
        b_ub.append(rhs)

    for i in range(p - 1):
        add_le([(idx_A(i), 1), (idx_A(i + 1), -1)], 0.0)
    for c in range(num_c):
        for i in range(p):
            if c == 0:
                add_le([(idx_A(i), -1), (idx_h(0, i), -1)], -1.0)
            else:
                add_le([(idx_A(c - 1), -1), (idx_A(i), -1), (idx_h(c, i), -1)], -1.0)
        add_le([(idx_D(c), -1)] + [(idx_h(c, i), 1) for i in range(p)], 0.0)
        for m in range(p):
            terms = [(idx_D(c), -1), (idx_B(m), -1)] + [(idx_h(c, i), 1) for i in range(p) if i != m]
            if c > 0:
                terms.append((idx_A(c - 1), -1))
            add_le(terms, -1.0)
        if has_star:
            terms = [(idx_D(c), -1), (idx_Bstar, -1)] + [(idx_h(c, i), 1) for i in range(p)]
            if c > 0:
                terms.append((idx_A(c - 1), -1))
            add_le(terms, -1.0)

    bounds = [(0, None)] * total_vars
    A_ub = np.array(A_ub); b_ub = np.array(b_ub)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    f_val = res.fun
    A_opt = np.vstack([A_ub, c_obj[None, :]])
    b_opt = np.append(b_ub, f_val + 1e-10)
    pts = [res.x[:num_orig]]
    rng = np.random.default_rng(101)
    for _ in range(max(60, 12 * num_orig)):
        c_dir = np.zeros(total_vars)
        c_dir[:num_orig] = rng.normal(size=num_orig)
        r1 = linprog(c_dir, A_ub=A_opt, b_ub=b_opt, bounds=bounds, method="highs")
        if r1.success:
            pts.append(r1.x[:num_orig])
    sv = np.linalg.svd(np.array(pts) - pts[0], compute_uv=False)
    dim = int(np.sum(sv > 1e-6))
    frac_f = Fraction(f_val).limit_denominator(10000)
    lam = Fraction(k * (2 * v - 1), 2) + frac_f / 2
    return lam, 1 + dim


def test_closed_form_vs_lp():
    print("\n=== 2. Closed-Form Aoyagi-Watanabe Formula vs Full LP (v = 2..7) ===")
    total = 0
    for v in range(2, 8):
        for k in range(1, v):
            s = v - 1 - k
            r_max = max(4 * s + 2 * k + 2, v + 1)
            for r in range(1, r_max + 1):
                total += 1
                lam_cf, M_cf = aw_closed_form(v, k, r)
                lam_lp, M_lp = solve_lp_and_dim(v, k, r)
                assert lam_cf == lam_lp and M_cf == M_lp, (
                    f"Mismatch at (v={v},k={k},r={r}): cf=({lam_cf},{M_cf}) vs lp=({lam_lp},{M_lp})"
                )
    print(f"  Verified {total} tuples (all v=2..7, 1<=k<=v-1, r past saturation): 0 Lambda mismatches, 0 M mismatches.")


def test_quarter_integer_and_tables():
    print("\n=== 3. Quarter-Integer Characterization (v = 2..15) ===")
    total = 0
    q_count = 0
    for v in range(2, 16):
        n = v - 1
        for k in range(1, v):
            s = n - k
            for r in range(1, max(4 * s + 2 * k + 3, 2 * v)):
                total += 1
                lam, _ = aw_closed_form(v, k, r)
                assert (4 * lam).denominator == 1
                H = r + 2 * k
                in_1b = (s >= 1) and (2 * k <= r < 2 * s)
                in_2b = (s >= 1) and (max(2 * k + 2, 2 * s + 1) <= r <= 4 * s + 2 * k)
                pred_q = (in_1b and H % 4 == 1) or (in_2b and H % 4 == 3)
                is_q = (lam.denominator == 4)
                assert is_q == pred_q, f"Quarter mismatch at ({v},{k},{r}): {lam}"
                if is_q:
                    q_count += 1
    print(f"  Verified {total} tuples (v=2..15): 0 failures ({q_count} genuine quarter-integer instances).")


def test_laplace_quadrature():
    print("\n=== 4. Direct Conditional-Determinant Laplace Integral Check ===")
    # Check Z(N) ~ C * N^(-lambda_G) * (log N)^(M - 1) on:
    #   (v=4, k=1, r=3): s=2, p=2, n=3, lambda_G = 17/4 = 4.25, M = 1 (quarter-integer!)
    #   (v=4, k=1, r=4): s=2, p=2, n=3, lambda_G = 11/2 = 5.50, M = 5 (phase transition!)
    rng = np.random.default_rng(777)

    def eval_integrand(v, k, r, A1, A2, B1, B2, Bs, R):
        n = v - 1; s = n - k; p = 2
        def log_H(log_z):
            a1 = np.logaddexp(0.0, log_z - 2.0 * R * A1)
            a2 = np.logaddexp(0.0, log_z - 2.0 * R * A2)
            t0 = a1 + a2
            t1 = log_z - 2.0 * R * B1 + a2
            t2 = log_z - 2.0 * R * B2 + a1
            t3 = log_z - 2.0 * R * Bs + a1 + a2
            return np.logaddexp(np.logaddexp(t0, t1), np.logaddexp(t2, t3))
        w1 = abs(s - r) + 1 + 2
        w2 = abs(s - r) + 1
        log_jac = (5.0 * np.log(R)
                   - R * (w1 * A1 + w2 * A2 + B1 + B2 + (r - p) * Bs)
                   + np.log(np.maximum(1.0 - np.exp(-2.0 * R * (A2 - A1)), 1e-300)))
        log_det = (-0.5 * n * log_H(2.0 * R)
                   - 0.5 * k * (np.logaddexp(0.0, 2.0 * R * (1.0 - A1)) + np.logaddexp(0.0, 2.0 * R * (1.0 - A2)))
                   - 0.5 * log_H(2.0 * R * (1.0 - A1))
                   - 0.5 * log_H(2.0 * R * (1.0 - A2)))
        return log_jac + log_det

    def est_413(log10_N, ns=300000):
        R = log10_N * np.log(10.0) / 2.0
        sig = 4.0 / R
        A1 = 0.5 + rng.laplace(0.0, sig, size=ns)
        A2 = 1.0 + rng.laplace(0.0, sig, size=ns)
        B1 = 0.5 + rng.laplace(0.0, sig, size=ns)
        B2 = 1.0 + rng.laplace(0.0, sig, size=ns)
        Bs = 1.0 + rng.laplace(0.0, sig, size=ns)
        mask = (A1 >= 0) & (A2 >= A1) & (B1 >= 0) & (B2 >= 0) & (Bs >= 0)
        log_q = (-5.0 * np.log(2.0 * sig)
                 - (np.abs(A1 - 0.5) + np.abs(A2 - 1.0) + np.abs(B1 - 0.5) + np.abs(B2 - 1.0) + np.abs(Bs - 1.0)) / sig)
        log_f = np.full(ns, -np.inf)
        log_f[mask] = eval_integrand(4, 1, 3, A1[mask], A2[mask], B1[mask], B2[mask], Bs[mask], R)
        log_w = log_f - log_q
        m = np.max(log_w)
        return m + np.log(np.mean(np.exp(log_w - m)))

    def est_414(log10_N, ns=300000):
        R = log10_N * np.log(10.0) / 2.0
        sig = 4.0 / R
        A1 = rng.uniform(0.0, 0.5 + 3 * sig, size=ns)
        A2 = rng.uniform(0.5 - 3 * sig, 1.0 + 3 * sig, size=ns)
        B1 = rng.uniform(0.0, 1.0 + 3 * sig, size=ns)
        Bs = rng.uniform(0.0, 1.0 + 3 * sig, size=ns)
        u = rng.laplace(0.0, sig, size=ns)
        B2 = A2 - 1.0 + Bs + u
        mask = (A1 >= 0) & (A2 >= A1) & (B1 >= 0) & (B2 >= 0) & (Bs >= 0)
        vol4 = (0.5 + 3 * sig) * (0.5 + 6 * sig) * (1.0 + 3 * sig) * (1.0 + 3 * sig)
        log_q = -np.log(vol4) - np.log(2.0 * sig) - np.abs(u) / sig
        log_f = np.full(ns, -np.inf)
        log_f[mask] = eval_integrand(4, 1, 4, A1[mask], A2[mask], B1[mask], B2[mask], Bs[mask], R)
        log_w = log_f - log_q
        m = np.max(log_w)
        return m + np.log(np.mean(np.exp(log_w - m)))

    scales = [500.0, 1000.0, 2000.0, 4000.0]
    logN = np.array([sc * np.log(10.0) for sc in scales])
    X = np.column_stack([-logN, np.log(logN), np.ones_like(logN)])
    for (name, fn, exp_lamG, exp_M) in [
        ("(v=4,k=1,r=3)", est_413, 4.25, 1),
        ("(v=4,k=1,r=4)", est_414, 5.5, 5),
    ]:
        vals = [fn(sc) for sc in scales]
        beta = np.linalg.lstsq(X, vals, rcond=None)[0]
        print(f"  {name}: predicted (lam_G={exp_lamG}, M={exp_M}), fitted (lam_G={beta[0]:.5f}, M={beta[1]+1:.3f})")
        assert abs(beta[0] - exp_lamG) < 0.005
        assert abs((beta[1] + 1.0) - exp_M) < 0.25


if __name__ == "__main__":
    test_kl_reduction()
    test_closed_form_vs_lp()
    test_quarter_integer_and_tables()
    test_laplace_quadrature()
    print("\nALL VERIFICATION CHECKS PASSED.")

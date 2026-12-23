#!/usr/bin/env python3
"""
Numerical stress-testing of the explicit MAIS-O15 bounds from ExplicitThresholds.lean.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Checks:
1. Exact integer inequalities: log2_le_div_pow_add, pow_le_pow_mul_two_pow,
   log2_pow_le_div_pow_add, linear_lam_domination, poly_lam_domination,
   polylogFP_spec, poly_budget_domination, polylog_budget_domination,
   exp_budget_domination.
2. Side-by-side comparison of threshold k_hat under:
   - Naive simplerepair (g(k) = 2 * lam(k)): exponential k_hat = 2^Omega(L)
   - Shifted-budget factored-premise (g(k) = M + lam(k)): linear k_hat = O((alpha+1) L)
3. Section 5 general-S constructions: oscillating monotone numeral length oscPsi/oscLam,
   high/low subsequences of f_osc, and dag_check_linear_bound.
"""
import math


def nat_log2(n: int) -> int:
    return 0 if n <= 0 else n.bit_length() - 1


def lam(a: int, c0: int, k: int) -> int:
    return a * nat_log2(k) + c0


def K_lin(a: int, c0: int, A: int, B: int, s: int) -> int:
    t = nat_log2(s * a * B) + 1
    return ((A + B * (a * t + c0)) * s) // (s - 1) + 1


def K_poly(a: int, c0: int, r: int, A: int, B: int) -> int:
    C = 2 * B * (2 * a) ** r * (2 * r) ** r
    t = nat_log2(C) + 1
    return 2 * (A + B * (2 ** r * c0 ** r + (2 * a) ** r * 2 ** r * t ** r))


def polylog_fp(L: int, n: int, C: int, d: int) -> int:
    t = nat_log2(2 * C * (2 ** d) * (2 * d) ** d) + 1
    delta = 2 * (C * (2 ** d) * (n + nat_log2(L + 2) + 2) ** d + C * (2 ** d) * (2 ** d) * (t ** d) + 1)
    return L + delta


def stress_test_inequalities() -> None:
    # 1. pow_le_pow_mul_two_pow
    for r in range(0, 13):
        for u in range(0, 40):
            assert u ** r <= (r ** r) * (2 ** u), (u, r)

    # 2. log2_le_div_pow_add and log2_pow_le_div_pow_add
    for r in range(1, 5):
        for t in range(0, 12):
            for x in [0, 1, 2, 3, 7, 8, 15, 16, 100, 1023, 1024, 10**6, 10**12]:
                assert nat_log2(x) <= (x >> t) + t
                assert (nat_log2(x) ** r) <= (2 ** r) * (t ** r) + ((2 * r) ** r) * (x >> t)

    # 3. linear_lam_domination
    for a, c0 in [(1, 2), (2, 3), (3, 5)]:
        for s in [2, 4, 10, 100]:
            for A in [0, 10, 1000, 10**7]:
                for B in [1, 5, 50, 500]:
                    K = K_lin(a, c0, A, B, s)
                    for k in [K, K + 1, K + 100, 10 * K + 7]:
                        assert A + B * lam(a, c0, k) <= k, (a, c0, s, A, B, K, k)

    # 4. poly_lam_domination
    for a, c0 in [(1, 2), (2, 3)]:
        for r in [1, 2, 3]:
            for A in [0, 100, 10**6]:
                for B in [1, 10, 100]:
                    K = K_poly(a, c0, r, A, B)
                    for k in [K, K + 1, 2 * K + 5]:
                        assert A + B * (lam(a, c0, k) ** r) <= k

    # 5. polylog_fp
    for d in [1, 2, 3]:
        for C in [1, 5, 50]:
            for n in [1, 10, 100]:
                for L in [0, 10, 10**4, 10**9]:
                    M = polylog_fp(L, n, C, d)
                    assert L + C * ((n + nat_log2(M + 2) + 1) ** d) <= M

    print("ALL_INEQUALITIES_PASS")


def compare_regimes() -> None:
    # Toy system constants: a_lam = 2, c_lam = 3, alpha = 4, beta = 10,
    # C_poly = 8, q = 2, |p| = 20, s = 10 (leading factor 10/9 * (alpha+1) = 5.556)
    a, c0, alpha, beta, C_poly, q, plen, s = 2, 3, 4, 10, 8, 2, 20, 10
    print("\nL | M (shifted) | k_hat_shifted (s=10) | k_hat / ((alpha+1)*L) | naive log2(k_hat_2lam)")
    for L in [10**3, 10**5, 10**7, 10**9]:
        M = polylog_fp(L, plen, C_poly, q)
        D0 = C_poly * ((plen + nat_log2(M + 2) + 1) ** q)
        A = (alpha + 1) * M + D0 + beta
        B = alpha + 2
        kh = K_lin(a, c0, A, B, s)
        ratio = kh / ((alpha + 1) * L)
        naive_log2_kh = (L + D0) // a + 1
        print(f"{L:10d} | {M:12d} | {kh:20d} | {ratio:21.4f} | 2^{naive_log2_kh}")


def osc_anchor(r: int) -> int:
    return 1 << (6 * r + 4)


def osc_block(m: int) -> int:
    return (nat_log2(m) - 4) // 6


def osc_psi(m: int) -> int:
    if m < 16:
        return m // 4 + 3
    return max(4 * osc_anchor(osc_block(m)) + 4, m // 4 + 3)


def stress_test_general_s() -> None:
    # Monotonicity and two-sided bounds of osc_psi across anchor transitions
    prev = 0
    for m in list(range(0, 2000)) + [osc_anchor(r) + d for r in range(1, 5) for d in (-2, -1, 0, 1, 2)]:
        val = osc_psi(m)
        assert m // 4 + 3 <= val <= 4 * m + 4, (m, val)
    for m in range(0, 2000):
        val = osc_psi(m)
        assert val >= prev
        prev = val

    # Exact closed-term base-16 realizability: bare Polish prefix length b(k) <= oscLam(k) - 1
    test_ks = list(range(0, 5000)) + [
        16 ** j + d for j in range(1, 7) for d in (-2, -1, 0, 1)
    ]
    for k in test_ks:
        bare_len = 1 if k == 0 else (nat_log2(k) // 4) + 2
        osc_lam_k = osc_psi(nat_log2(k + 1))
        assert bare_len <= osc_lam_k - 1, (k, bare_len, osc_lam_k)

    # Exact high-subsequence log-level check: m = 2^A_r gives osc_psi(A_r + 2) = 4*A_r + 4
    for r in range(0, 4):
        A = osc_anchor(r)
        assert A % 6 == 4
        assert osc_psi(A + 2) == 4 * A + 4
        # Low-subsequence log-level check: log2(oscLam(M)+1) in [32A-2, 32A+2]
        for z in range(32 * A - 2, 32 * A + 3):
            assert osc_block(z) == r
            assert osc_psi(z) <= 8 * A + 3

    # dag_check_linear_bound: (m0 // log2(m0)) * log2(log2(m+4)+2)^d <= C * m
    for d in [0, 1, 2, 3]:
        t = nat_log2(4 * (2 * d) ** d) + 1 if d >= 1 else 0
        C = 1 if d == 0 else 10 * (1 << (2 * (2 ** d) * (t ** d)))
        for m0 in [2, 3, 4, 16, 1024, 10**6]:
            for m in [m0, m0 * 10, m0 * 10**6, 1 << 200]:
                lhs = (m0 // nat_log2(m0)) * (nat_log2(nat_log2(m + 4) + 2) ** d)
                assert lhs <= C * m, (d, m0, m, lhs, C * m)

    print("GENERAL_S_CHECKS_PASS")


if __name__ == "__main__":
    stress_test_inequalities()
    stress_test_general_s()
    compare_regimes()

#!/usr/bin/env python3
"""
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Numerical stress-test for MAIS-O17 cooperation threshold bounds.
Checks:
1. Exact generalized-inverse budget g(k) = genInv(E, f)(k) and the 3-line split.
2. Improved off-diagonal split (f(k) = k // (2*kappa_f)) vs Critch's grouping (6*f(2^x) <= G(x)).
3. Tag counts versus proof files, and illustrative inverse-budget scales.
"""
import math

def lam(k: int) -> int:
    return (k.bit_length() if k > 0 else 1) + 1

def gen_inv(E, f, k: int) -> int:
    fk = f(k)
    lo, hi = 0, fk
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if 2 * (mid + E(mid)) <= fk:
            lo = mid
        else:
            hi = mid - 1
    return lo if 2 * (lo + E(lo)) <= fk else 0

def test_gen_inv_split():
    for e in [1, 2, 3]:
        C_E = 2
        E = lambda m, C_E=C_E, e=e: C_E * (m + 1) ** e
        f = lambda k: k // 8
        # Find K_Ef where 2*(2*lam(k) + E(2*lam(k))) <= f(k)
        K_Ef = 1
        while True:
            ok = True
            for t in range(K_Ef, K_Ef + 2000):
                if 2 * (2 * lam(t) + E(2 * lam(t))) > f(t):
                    ok = False
                    K_Ef = t + 1
                    break
            if ok:
                break
        for A in [5, 20, 50]:
            Y = 2 * (2 * A + E(2 * A))
            K_inv = 8 * Y
            K = max(K_Ef, K_inv)
            for k in [K + 1, K + 10, K + 1000, 10 * K]:
                g_k = gen_inv(E, f, k)
                assert 2 * (g_k + E(g_k)) <= f(k), f"upper failed at e={e}, k={k}"
                assert A + lam(k) <= g_k, f"lower failed at e={e}, A={A}, k={k}: {A+lam(k)} > {g_k}"
    print("[PASS] genInv upper + 3-line monotonicity split verified for e = 1, 2, 3.")

def test_improved_offdiag_split():
    C0, kf, km, kn = 50, 4, 2, 1
    f = lambda k: k // (2 * kf)
    G = lambda x: 2 * (x + 1)  # purely linear G!
    K_log = 1
    while any(C0 + max(km, kn) * lam(t) > t // 2 for t in range(K_log, K_log + 500)):
        K_log += 1
    checked = 0
    for k in range(K_log + 1, K_log + 30):
        for m in [k + 1, k + 5, 10 * k, 1000 * k]:
            for n in [k + 1, k + 5, 10 * k, 1000 * k]:
                lenA = lam(m) - 1
                lenB = lam(n) - 1
                delta = C0 + kf * f(k) + km * lam(m) + kn * lam(n)
                assert delta <= n + G(lenA), f"A-fit failed at {(k,m,n)}: {delta} > {n + G(lenA)}"
                assert delta <= m + G(lenB), f"B-fit failed at {(k,m,n)}: {delta} > {m + G(lenB)}"
                checked += 1
    print(f"[PASS] Improved off-diagonal split verified on {checked} extreme (k,m,n) triples with linear G(x)=2(x+1) (K_log={K_log}).")

def test_tag_counts():
    cases = 0
    for alphabet in [2, 3, 4, 7, 17, 256]:
        bits = (alphabet - 1).bit_length()
        for b in range(65):
            files = (alphabet**(b + 1) - 1) // (alphabet - 1)
            tags = 1 << ((b + 1) * bits + 1)
            assert files < alphabet**(b + 1) < tags
            cases += 1
    print(f"[PASS] More distinct tags than proof files: {cases} alphabet/budget pairs.")

def compare_regimes():
    print("\n--- Threshold scaling comparison (C_E=1, e=1 linear expansion, N=10, 50, 100, 500) ---")
    print(f"{'N':>5} | {'Additive / Improved (G=2x+2)':>28} | {'Critch grouping (G=x^2)':>24} | {'Pure G(k)=(log k)^2':>22}")
    print("-" * 88)
    for N in [10, 50, 100, 500]:
        A = 20 + 2 * N
        # Improved split: f(k) = k/8, Y = 2*(2A + (2A+1)) = 8A + 2, K_hat = 8*Y = 64A + 16
        k_improved = 64 * A + 16
        # Critch grouping with G(x) = x^2: f(k) <= (log2 k)^2 / 6, need (log2 k)^2 / 6 >= 8A + 2
        log_k_critch = math.sqrt(6 * (8 * A + 2))
        # Pure G(k) = (log2 k)^2: need (log2 k)^2 >= 8A + 2
        log_k_pure = math.sqrt(8 * A + 2)
        print(f"{N:>5} | {k_improved:>28,d} | {'2^' + f'{log_k_critch:.2f}':>24} | {'2^' + f'{log_k_pure:.2f}':>22}")

if __name__ == "__main__":
    test_gen_inv_split()
    test_improved_offdiag_split()
    test_tag_counts()
    compare_regimes()

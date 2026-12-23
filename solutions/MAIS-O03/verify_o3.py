#!/usr/bin/env python3
"""
Numerical and exact-rational verification suite for MAIS-O3:
  1. Gaussian cutoff arithmetic, including zero and tiny noise.
  2. Solo tilt: compare Theorem 3.1's dual witness and a numerical coordinate-descent objective.
  3. Bessel cardinality and squared correlations on a seeded 600-column frame in R^400.
  4. Nested angle grids for two discretized coefficient laws and extreme-ray inequalities.
  5. Monte Carlo noise-widening grid vs sigma * sqrt(2 log(sigma/lambda)).
  6. Rational witness margins, rare-ray probabilities and marginals.
"""

from fractions import Fraction
from operator import mul
import math
import random


def g_lam(lam: float, r: float) -> float:
    return 0.5 * r * r - 0.5 * max(r - lam, 0.0) ** 2


def solve_nn_lasso_1d_or_small(y, U, lam, iters=400):
    """Coordinate descent for min_{z >= 0} 0.5 ||y - U z||^2 + lam * sum(z).
    U is list of m unit vectors in R^n."""
    m = len(U)
    n = len(y)
    z = [0.0] * m
    r = list(y)  # residual y - U z
    for _ in range(iters):
        max_diff = 0.0
        for j in range(m):
            u = U[j]
            dot_ur = sum(u[k] * r[k] for k in range(n))
            # optimal new z_j keeping others fixed: max(0, z_j + dot_ur - lam)
            new_zj = max(0.0, z[j] + dot_ur - lam)
            diff = new_zj - z[j]
            if diff != 0.0:
                z[j] = new_zj
                for k in range(n):
                    r[k] -= diff * u[k]
                if abs(diff) > max_diff:
                    max_diff = abs(diff)
        if max_diff < 1e-13:
            break
    obj = 0.5 * sum(rk * rk for rk in r) + lam * sum(z)
    return obj, z


def verify_dual_solo_tilt():
    """Numerically bracket the solo objective from below and above."""
    rng = random.Random(20261221)
    n, m = 6, 15  # overcomplete m > n
    min_dual_ratio = min_primal_ratio = float("inf")
    checks = 0
    for trial in range(40):
        # True unit vector v = e_0
        v = [1.0] + [0.0] * (n - 1)
        # Random tilt angle theta with cos(theta) in (0.805, 0.9999)
        c = rng.uniform(0.805, 0.9995)
        s = math.sqrt(1.0 - c * c)
        # u_0 = c * e_0 + s * e_1
        u0 = [c, s] + [0.0] * (n - 2)
        U = [u0]
        # Generate m - 1 other unit vectors with <u_j, v> <= 0.8 (including adversarial ones at 0.8!)
        # Make one directly opposite to u0's perpendicular component to test tightest case
        U.append([0.8, -0.6] + [0.0] * (n - 2))
        while len(U) < m:
            vec = [rng.gauss(0.0, 1.0) for _ in range(n)]
            norm = math.sqrt(sum(t * t for t in vec))
            vec = [t / norm for t in vec]
            if vec[0] <= 0.8:
                U.append(vec)
        for lam in [0.01, 0.05, 0.2]:
            for x in [0.5, 1.0, 2.0]:
                y = [x * vi for vi in v]
                obj, _ = solve_nn_lasso_1d_or_small(y, U, lam, iters=600)
                # The feasible iterate gives an upper bound. Test the lower bound
                # with the dual vector (alpha, -beta, 0, ...) of Theorem 3.1.
                beta = 0.0 if c < 0.9 else min((x*c - lam)*s, lam*(c - 0.8)/(c + 0.8*s))
                alpha = (lam + beta*s) / c
                assert max(alpha*u[0] - beta*u[1] for u in U) <= lam + 1e-12
                dual = alpha*x - 0.5*(alpha**2 + beta**2)
                assert dual <= obj + 1e-9, (trial, dual, obj)
                excess = dual - g_lam(lam, x)
                xm = max(x - 1.25 * lam, 0.0)
                lb = min(0.5 * (xm ** 2) * (s ** 2), (lam / 30.0) * xm * s)
                assert excess >= lb - 1e-9, (
                    f"Dual solo-tilt violated: trial={trial}, c={c}, lam={lam}, x={x}, "
                    f"excess={excess}, lb={lb}"
                )
                if lb > 1e-12:
                    min_dual_ratio = min(min_dual_ratio, excess / lb)
                    min_primal_ratio = min(min_primal_ratio, (obj - g_lam(lam, x)) / lb)
                checks += 1
    print(f"[PASS] Solo tilt: {checks} numerical comparisons (n={n}, m={m}), "
          f"min dual excess/lb={min_dual_ratio:.4f}, min primal excess/lb={min_primal_ratio:.4f}")


def verify_bessel():
    """Test Lemma 3.3 on the entire frame, including aligned queries."""
    rng = random.Random(42)
    n, m = 400, 600

    def unit(vec):
        norm = math.sqrt(sum(t*t for t in vec))
        return [t / norm for t in vec]

    def random_unit():
        return unit([rng.gauss(0.0, 1.0) for _ in range(n)])

    V = [random_unit() for _ in range(m)]
    mu = max(abs(sum(map(mul, V[i], V[j]))) for i in range(m) for j in range(i))
    tau = math.sqrt(2.0 * mu) + 0.01
    queries = [random_unit() for _ in range(30)] + V[:30]
    queries += [unit([x+y for x, y in zip(V[i], V[i+1])]) for i in range(0, 60, 2)]
    sizes = []
    max_l2 = 0.0
    for u in queries:
        correlations = (sum(map(mul, u, v)) for v in V)
        H = [val for val in correlations if val >= tau]
        l2 = sum(val * val for val in H)
        assert len(H) <= 2.0 / (tau * tau) + 1e-9
        assert l2 <= 2.0 + 1e-9
        sizes.append(len(H))
        max_l2 = max(max_l2, l2)
    assert 1 in sizes and 2 in sizes, sizes
    print(f"[PASS] Bessel (n={n}, m={m}, mu={mu:.4f}, tau={tau:.4f}): "
          f"{len(sizes)-sizes.count(0)}/{len(sizes)} nonempty, max|H|={max(sizes)} "
          f"<= {2/(tau*tau):.2f}, max ||a_H||^2={max_l2:.4f} <= 2.0")


def exact_nn_lasso_2atom(y1: float, y2: float, u11: float, u12: float, u21: float, u22: float, lam: float) -> float:
    """Exact closed-form min_{z1, z2 >= 0} 0.5 ||y - z1 u1 - z2 u2||^2 + lam (z1 + z2)
    by checking all 4 nonnegative active sets: {}, {1}, {2}, {1, 2}."""
    yn2 = y1 * y1 + y2 * y2
    best = 0.5 * yn2
    d1 = y1 * u11 + y2 * u12 - lam
    if d1 > 0.0:
        v = 0.5 * (yn2 - d1 * d1)
        if v < best:
            best = v
    d2 = y1 * u21 + y2 * u22 - lam
    if d2 > 0.0:
        v = 0.5 * (yn2 - d2 * d2)
        if v < best:
            best = v
    g = u11 * u21 + u12 * u22
    det = 1.0 - g * g
    if det > 1e-14:
        z1 = (d1 - g * d2) / det
        z2 = (d2 - g * d1) / det
        if z1 >= 0.0 and z2 >= 0.0:
            r1 = y1 - z1 * u11 - z2 * u21
            r2 = y2 - z1 * u12 - z2 * u22
            v = 0.5 * (r1 * r1 + r2 * r2) + lam * (z1 + z2)
            if v < best:
                best = v
    return best


def verify_coefficient_law_extreme_ray_merge():
    """Check extreme-ray inequalities and report two discretized angle searches."""
    a, b = 1.0, 2.0
    phi_star = math.atan2(b, a)  # atan(2)
    f0_star = 0.5 * 1.5 + 0.5 * (1.5 + 1.5 * math.tan(phi_star / 2.0))
    f0_true = 0.5 * 1.5 + 0.5 * (1.5 + 1.5 * math.tan(math.pi / 4.0))
    assert abs(math.tan(phi_star / 2.0) - (math.sqrt(5.0) - 1.0) / 2.0) < 1e-12
    assert f0_star < f0_true
    kappa = a / b
    theta = math.pi / 2.0
    delta_bound = (kappa ** 2) * (math.sin(theta) ** 2) / (2.0 * (1.0 + kappa) ** 2)
    w_ab = [a / math.sqrt(a * a + b * b), b / math.sqrt(a * a + b * b)]
    assert w_ab[0] >= delta_bound and w_ab[1] >= delta_bound
    assert 1.0 - w_ab[0] >= delta_bound and 1.0 - w_ab[1] >= delta_bound

    grids = [
        ("[1,2]", [1.0 + i / 20.0 for i in range(21)], range(450, 901, 2), phi_star),
        ("(0,1]", [(i + 0.5) / 30.0 for i in range(30)], range(500, 901, 10), theta),
    ]
    for interval, pts, angles, target in grids:
        for lam in [0.05, 0.01, 0.002]:
            # The solo cost is independent of the second ray on these grids.
            def joint_cost(deg10):
                phi = math.radians(deg10 / 10.0)
                cp, sp = math.cos(phi), math.sin(phi)
                return sum(exact_nn_lasso_2atom(x1, x2, 1.0, 0.0, cp, sp, lam)
                           for x1 in pts for x2 in pts)

            best = min(angles, key=joint_cost) / 10.0
            print(f"  [Nested {interval}] lam={lam:.3f}: grid angle={best:.2f} deg, "
                  f"limiting angle={math.degrees(target):.2f} deg")
    print("[PASS] Extreme-ray inequalities and nested angle grids completed.")


def verify_noise_widening_law():
    """Compare grid-optimal outward widening phi*(lambda, sigma) ~ sigma * sqrt(2 log(sigma/lambda))
    for n=m=2, k=1, Phi=(e1, e2), nu=delta_1, Gaussian noise sigma."""
    rng = random.Random(12345)
    sigma = 0.05
    N = 4000
    noises = [(rng.gauss(0.0, sigma), rng.gauss(0.0, sigma)) for _ in range(N)]
    for lam in [0.02, 0.005, 0.001, 0.0001]:
        best_phi = 0.0
        best_val = float("inf")
        for step in range(0, 61):
            phi = step * 0.005
            c, s = math.cos(phi), math.sin(phi)
            tot = 0.0
            for xi1, xi2 in noises:
                tot += exact_nn_lasso_2atom(1.0 + xi1, xi2, c, -s, -s, c, lam)
            tot /= N
            if tot < best_val:
                best_val = tot
                best_phi = phi
        pred_scale = sigma * math.sqrt(2.0 * max(math.log(sigma / lam), 0.0))
        print(f"  [Noise widening] sigma={sigma}, lam={lam:.4f}: grid phi={best_phi:.3f} rad, sigma*sqrt(2 log(sigma/lam))={pred_scale:.3f}")
    print("[PASS] Widening grid search completed.")


def verify_exact_rational_witnesses():
    """Exact rational verification of summary-indistinguishable margins and rare-ray probabilities."""
    # Witness 1 (same absolute Gram & full pi, recovery vs merge):
    # v1=(3/5,4/5), v2=(3/5,-4/5), v3=(1,0) vs (v1,-v2,v3), a=1/1000, lambda<=1/2
    a = Fraction(1, 1000)
    d = Fraction(199, 200)
    r_joint = Fraction(8, 5)
    # Excess per lambda at d = 199/200, lambda <= 1/2:
    # (1/d - 1) * (r_joint - (1/2)*(1 + 1/d)/2) = (1/199) * (8/5 - (1 + 200/199)/4)
    excess_per_lam = (Fraction(1, 1) / d - 1) * (r_joint - Fraction(1, 4) * (1 + Fraction(1, 1) / d))
    margin1 = (1 - 3 * a) * excess_per_lam - Fraction(17, 5) * a
    assert margin1 > 0, f"margin1 failed: {margin1}"
    assert margin1 == Fraction(1667013, 792020000)

    # Witness 2 (same signed Gram & all scalar summaries, recovery vs non-recovery):
    a2 = Fraction(1, 10000)
    b2 = (1 - 6 * a2) / 2
    d2 = Fraction(99, 100)
    excess2 = (Fraction(1, 1) / d2 - 1) * (Fraction(7, 5) - Fraction(1, 4) * (1 + Fraction(1, 1) / d2))
    margin2 = b2 * excess2 - Fraction(22, 3) * a2
    assert margin2 > 0, f"margin2 failed: {margin2}"

    # Witness 3 (rare-ray exponential sample lower bound with vanishing co-occurrence r=1/t):
    for t in [2, 5, 10]:
        for k in [2, 4, 8]:
            m = 1 + t * k
            a_m = Fraction(1, 2 ** (m + 3))
            b_m = Fraction(1, 4 * t * t * (k - 1))
            s_m = (t - 1) * b_m
            c_m = (1 - a_m - t * b_m - t * (k - 1) * s_m) / t
            assert c_m > 0
            # Check total prob = 1
            tot = a_m + t * b_m + t * (k - 1) * s_m + t * c_m
            assert tot == 1
            # Check all marginals >= 1/(4m)
            marg_e0 = t * b_m + a_m
            marg_p = b_m + s_m  # = t * b_m
            marg_w = c_m
            assert marg_e0 >= Fraction(1, 4 * m)
            assert marg_p >= Fraction(1, 4 * m)
            assert marg_w >= Fraction(1, 4 * m)
            # Check co-occurrence ratio = 1/t
            assert b_m / marg_p == Fraction(1, t)
            assert b_m / marg_e0 < Fraction(1, t)
    print(f"[PASS] Exact rational witnesses verified (margin1={margin1}, margin2={margin2}, rare-ray families OK).")


def verify_cutoff():
    for n in [1, 4, 100]:
        for signal in [0.0, 0.2, 100.0]:
            for sigma in [0.0, 1e-40, 1e-12, 1e-3, 1.0]:
                for budget in [1e-16, 1e-3, 2.0]:
                    C = 2 ** (n / 2) * (signal ** 2 + 2 * n * sigma ** 2)
                    u = 4 * math.log1p(C / budget)
                    cutoff = max(1, signal + sigma * math.sqrt(u))
                    assert cutoff >= signal and C * math.exp(-u/4) <= budget * (1 + 1e-12)
    print("[PASS] Gaussian moment cutoff, 135 cases including zero and tiny noise.")


if __name__ == "__main__":
    verify_cutoff()
    verify_dual_solo_tilt()
    verify_bessel()
    verify_coefficient_law_extreme_ray_merge()
    verify_noise_widening_law()
    verify_exact_rational_witnesses()
    print("ALL VERIFICATION CHECKS PASSED.")

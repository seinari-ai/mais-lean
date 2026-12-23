#!/usr/bin/env python3
"""
Symbolic and numerical checks for MAIS-O34.

SymPy checks the transform identities, collision, edge contraction, profile
permutations and midpoint differences. Floating-point LPs, ray searches,
quadratic bisection and a four-dimensional box search illustrate the bounds.
The numerical endpoints use ordinary rounding and are not certified intervals.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import heapq
import math
import numpy as np
import sympy as sp
from scipy.optimize import linprog, minimize


# ---------------------------------------------------------------------------
# 1. Symbolic checks (SymPy)
# ---------------------------------------------------------------------------
def symbolic_checks():
    g00, g01, g10, g11 = sp.symbols("g00 g01 g10 g11", real=True)
    a, b0, b1 = sp.symbols("a b0 b1", real=True)
    b, a0, a1 = sp.symbols("b a0 a1", real=True)
    lam, eta = sp.symbols("lam eta", real=True)

    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    h = g11 - g10 - g01 + g00

    def app(f, p):
        return {"do0": sp.Integer(0), "do1": sp.Integer(1), "id": p, "flip": 1 - p}[f]

    ints = ["do0", "do1", "id", "flip"]
    profs = [(fx, fy) for fx in ints for fy in ints]

    def dto(aa, bb0, bb1):
        res = {}
        for fx, fy in profs:
            px, py0, py1 = app(fx, aa), app(fy, bb0), app(fy, bb1)
            res[(fx, fy)] = sp.expand(
                (1 - px) * ((1 - py0) * g00 + py0 * g01)
                + px * ((1 - py1) * g10 + py1 * g11)
            )
        return res

    def dfr(bb, aa0, aa1):
        res = {}
        for fx, fy in profs:
            py, px0, px1 = app(fy, bb), app(fx, aa0), app(fx, aa1)
            res[(fx, fy)] = sp.expand(
                (1 - py) * ((1 - px0) * g00 + px0 * g10)
                + py * ((1 - px1) * g01 + px1 * g11)
            )
        return res

    V = dto(a, b0, b1)
    W = dfr(b, a0, a1)

    # Check all 11 affine identities hold identically for both graphs
    for label, M in [("G_to", V), ("G_from", W)]:
        checks = [
            M[("do0", "do0")] - g00,
            M[("do0", "do1")] - g01,
            M[("do1", "do0")] - g10,
            M[("do1", "do1")] - g11,
            M[("do0", "id")] + M[("do0", "flip")] - (g00 + g01),
            M[("do1", "id")] + M[("do1", "flip")] - (g10 + g11),
            M[("id", "do0")] + M[("flip", "do0")] - (g00 + g10),
            M[("id", "do1")] + M[("flip", "do1")] - (g01 + g11),
            M[("id", "id")] + M[("id", "flip")] - (M[("id", "do0")] + M[("id", "do1")]),
            M[("id", "id")] + M[("flip", "id")] - (M[("do0", "id")] + M[("do1", "id")]),
            M[("flip", "flip")]
            - (
                g00 + g01 + g10 + g11
                - M[("do0", "id")] - M[("do1", "id")]
                - M[("id", "do0")] - M[("id", "do1")]
                + M[("id", "id")]
            ),
        ]
        for idx, expr in enumerate(checks):
            assert sp.simplify(expr) == 0, f"{label} identity {idx} failed"

    # Check Part (a) counterexample for symbolic lam
    sub_ce = {g00: -lam, g01: -lam, g10: -lam, g11: lam}
    V_ce = {k: sp.simplify(v.subs(sub_ce).subs({a: lam, b0: lam, b1: 1 - lam})) for k, v in V.items()}
    W_ce = {k: sp.simplify(v.subs(sub_ce).subs({b: 1 - lam, a0: 1 - lam, a1: lam})) for k, v in W.items()}
    for k in profs:
        assert sp.simplify(V_ce[k] - W_ce[k]) == 0, f"Counterexample mismatch at {k}"

    # Check independent edge saturation convex-hull identities
    V_sat = dto(a, (1 - eta) * b + eta * b0, (1 - eta) * b + eta * b1)
    for fx in ints:
        assert sp.simplify(V_sat[(fx, "do0")] - V[(fx, "do0")]) == 0
        assert sp.simplify(V_sat[(fx, "do1")] - V[(fx, "do1")]) == 0
        w_id = ((1 - eta) * (1 - b), (1 - eta) * b, eta)
        assert sp.simplify(
            V_sat[(fx, "id")]
            - (w_id[0] * V[(fx, "do0")] + w_id[1] * V[(fx, "do1")] + w_id[2] * V[(fx, "id")])
        ) == 0
        assert sp.simplify(
            W[(fx, "id")]
            - (w_id[0] * W[(fx, "do0")] + w_id[1] * W[(fx, "do1")] + w_id[2] * W[(fx, "id")])
        ) == 0
        w_fl = ((1 - eta) * b, (1 - eta) * (1 - b), eta)
        assert sp.simplify(
            V_sat[(fx, "flip")]
            - (w_fl[0] * V[(fx, "do0")] + w_fl[1] * V[(fx, "do1")] + w_fl[2] * V[(fx, "flip")])
        ) == 0
        assert sp.simplify(
            W[(fx, "flip")]
            - (w_fl[0] * W[(fx, "do0")] + w_fl[1] * W[(fx, "do1")] + w_fl[2] * W[(fx, "flip")])
        ) == 0

    # Independent sign changes: hard interventions keep their labels.
    swap = {"do0": "do0", "do1": "do1", "id": "flip", "flip": "id"}
    for graph in (V, W):
        for x, y in profs:
            val = graph[x, y]
            assert sp.expand(val.subs({a: 1-a, a0: 1-a0, a1: 1-a1}) - graph[swap[x], y]) == 0
            assert sp.expand(val.subs({b: 1-b, b0: 1-b0, b1: 1-b1}) - graph[x, swap[y]]) == 0

    # Check midpoint upper-bound differences
    V_mid = dto(sp.Rational(1, 2), (1 - lam) / 2, (1 + lam) / 2)
    W_mid = dfr(sp.Rational(1, 2), (1 - lam) / 2, (1 + lam) / 2)
    expected_mid = {
        ("do0", "do0"): 0, ("do0", "do1"): 0, ("do1", "do0"): 0, ("do1", "do1"): 0,
        ("do0", "id"): -lam * d0 / 2, ("do0", "flip"): lam * d0 / 2,
        ("do1", "id"): lam * d1 / 2, ("do1", "flip"): -lam * d1 / 2,
        ("id", "do0"): lam * e0 / 2, ("flip", "do0"): -lam * e0 / 2,
        ("id", "do1"): -lam * e1 / 2, ("flip", "do1"): lam * e1 / 2,
        ("id", "id"): 0, ("flip", "flip"): 0,
        ("id", "flip"): -lam * h / 2, ("flip", "id"): lam * h / 2,
    }
    for k, exp_diff in expected_mid.items():
        assert sp.simplify((V_mid[k] - W_mid[k]) - exp_diff) == 0, f"Midpoint mismatch at {k}"

    # Theorem 6.6: rational witness. Divide the forward dual by the
    # positive root s, using p_plus**2/s=110/7 and (1-p_plus)**2/s=103/7.
    data = dict(zip((g00, g01, g10, g11, a, b0, b1, b, a0, a1),
                    map(sp.Rational, ("-.5", "-.1", ".2", ".6", ".55", ".47", ".57", ".5", ".515", ".615"))))
    pm = sp.Rational(1011, 2000)
    pairs = [(V[k].subs(data), W[k].subs(data)) for k in profs]
    assert max((103*v - 110*w)/7 for v, w in pairs) == sp.Rational(1, 2)
    assert max((1-pm)**2*w - pm**2*v for v, w in pairs) == sp.Rational(".008025991125")

    print("[PASS] Symbolic checks: 16 profiles, 11 affine identities, counterexample, edge saturation, X/Y permutations, midpoint diffs, rational witness")


# ---------------------------------------------------------------------------
# 2. Numerical core: transforms, numerical D(v, w), first-order LP c(u, theta)
# ---------------------------------------------------------------------------
def delta_to_np(g, a, b0, b1):
    g00, g01, g10, g11 = g
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    return np.array([
        g00, g01, g10, g11,
        g00 + b0 * d0, g01 - b0 * d0, g10 + b1 * d1, g11 - b1 * d1,
        g00 + a * e0, g10 - a * e0, g01 + a * e1, g11 - a * e1,
        (1 - a) * (g00 + b0 * d0) + a * (g10 + b1 * d1),
        (1 - a) * (g01 - b0 * d0) + a * (g11 - b1 * d1),
        a * (g00 + b0 * d0) + (1 - a) * (g10 + b1 * d1),
        a * (g01 - b0 * d0) + (1 - a) * (g11 - b1 * d1),
    ], dtype=float)


def delta_from_np(g, b, a0, a1):
    g00, g01, g10, g11 = g
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    return np.array([
        g00, g01, g10, g11,
        g00 + b * d0, g01 - b * d0, g10 + b * d1, g11 - b * d1,
        g00 + a0 * e0, g10 - a0 * e0, g01 + a1 * e1, g11 - a1 * e1,
        (1 - b) * (g00 + a0 * e0) + b * (g01 + a1 * e1),
        b * (g00 + a0 * e0) + (1 - b) * (g01 + a1 * e1),
        (1 - b) * (g10 - a0 * e0) + b * (g11 - a1 * e1),
        b * (g10 - a0 * e0) + (1 - b) * (g11 - a1 * e1),
    ], dtype=float)


def jacobian_to_np(g, a, b0, b1):
    g00, g01, g10, g11 = g
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    r0, r1 = g00 + b0 * d0, g10 + b1 * d1
    f0, f1 = g01 - b0 * d0, g11 - b1 * d1
    J = np.zeros((16, 3), dtype=float)
    # col 0: d/da; col 1: d/db0; col 2: d/db1
    J[4, 1] = d0;  J[5, 1] = -d0
    J[6, 2] = d1;  J[7, 2] = -d1
    J[8, 0] = e0;  J[9, 0] = -e0
    J[10, 0] = e1; J[11, 0] = -e1
    J[12, :] = [r1 - r0, (1 - a) * d0, a * d1]
    J[13, :] = [f1 - f0, -(1 - a) * d0, -a * d1]
    J[14, :] = [r0 - r1, a * d0, (1 - a) * d1]
    J[15, :] = [f0 - f1, -a * d0, -(1 - a) * d1]
    return J


IU, JU = np.triu_indices(16, 1)


def D_plus_numeric(v, w):
    """Estimate D_+(v, w) = max(0, min_p max_i ((1-p)^2 v_i - p^2 w_i)),
    also returning the maximizing two-profile witness (i1, i2, t) when D_+ > 0."""
    dv = v[IU] - v[JU]
    dw = w[IU] - w[JU]
    mask = (dv * dw) > 0
    r = np.sqrt(dv[mask] / dw[mask])
    pts = r / (1.0 + r)
    diff = v - w
    cmask = np.abs(diff) > 1e-14
    cpts = v[cmask] / diff[cmask]
    cpts = cpts[(cpts > 0.0) & (cpts < 1.0)]
    allp = np.concatenate(([0.0, 1.0], pts, cpts))
    mat = ((1.0 - allp)[:, None] ** 2) * v[None, :] - (allp[:, None] ** 2) * w[None, :]
    vals = np.max(mat, axis=1)
    idx = int(np.argmin(vals))
    M = max(0.0, float(vals[idx]))
    pstar = float(allp[idx])
    if M <= 1e-15:
        return 0.0, pstar, (0, 0, 0.0)
    # Extract active indices with deriv <= 0 and deriv >= 0
    row = mat[idx]
    act = np.where(row >= M - 1e-11)[0]
    derivs = -2.0 * (1.0 - pstar) * v[act] - 2.0 * pstar * w[act]
    i1 = int(act[int(np.argmin(derivs))])
    i2 = int(act[int(np.argmax(derivs))])
    d1, d2 = float(np.min(derivs)), float(np.max(derivs))
    if abs(d2 - d1) < 1e-14:
        t = 0.0
    else:
        t = min(1.0, max(0.0, -d1 / (d2 - d1)))
    return M, pstar, (i1, i2, t)


def D_numeric(v, w):
    dp, pp, wp = D_plus_numeric(v, w)
    dm, pm, wm = D_plus_numeric(w, v)
    if dp >= dm:
        return dp, ("+", pp, wp)
    return dm, ("-", pm, wm)


def first_order_constant_lp(g, lam, a, b0, b1):
    """Numerical first-order constant c(u, theta) via 6 explicit 5-variable LPs."""
    v = delta_to_np(g, a, b0, b1)
    J = jacobian_to_np(g, a, b0, b1)
    # Variables: x = [u_a, u_b0, u_b1, alpha_+, alpha_-]
    # Dual Lambda_v(J u) <= 1  <=>  -J u + alpha_+ v <= 1  and  J u + alpha_- v <= 1
    A_ub = []
    b_ub = []
    for i in range(16):
        A_ub.append([-J[i, 0], -J[i, 1], -J[i, 2], v[i], 0.0])
        b_ub.append(1.0)
        A_ub.append([J[i, 0], J[i, 1], J[i, 2], 0.0, v[i]])
        b_ub.append(1.0)
    # Tangent cone constraints of M_2^to(lam) at (a, b0, b1)
    tol = 1e-12
    if a <= lam + tol:
        A_ub.append([-1.0, 0.0, 0.0, 0.0, 0.0]); b_ub.append(0.0)
    if a >= 1.0 - lam - tol:
        A_ub.append([1.0, 0.0, 0.0, 0.0, 0.0]); b_ub.append(0.0)
    if b0 <= lam + tol:
        A_ub.append([0.0, -1.0, 0.0, 0.0, 0.0]); b_ub.append(0.0)
    if b0 >= 1.0 - lam - tol:
        A_ub.append([0.0, 1.0, 0.0, 0.0, 0.0]); b_ub.append(0.0)
    if b1 <= lam + tol:
        A_ub.append([0.0, 0.0, -1.0, 0.0, 0.0]); b_ub.append(0.0)
    if b1 >= 1.0 - lam - tol:
        A_ub.append([0.0, 0.0, 1.0, 0.0, 0.0]); b_ub.append(0.0)
    if abs(abs(b1 - b0) - lam) <= tol:
        if b1 > b0:
            # b1' - b0' >= lam => u_b0 - u_b1 <= 0
            A_ub.append([0.0, 1.0, -1.0, 0.0, 0.0]); b_ub.append(0.0)
        else:
            # b0' - b1' >= lam => u_b1 - u_b0 <= 0
            A_ub.append([0.0, -1.0, 1.0, 0.0, 0.0]); b_ub.append(0.0)
    A_ub = np.array(A_ub, dtype=float)
    b_ub = np.array(b_ub, dtype=float)
    best = 0.0
    for k in range(3):
        for sgn in (1.0, -1.0):
            c = np.zeros(5)
            c[k] = -sgn  # minimize -sgn * u_k
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs")
            assert res.success, f"LP failed: {res.message}"
            best = max(best, 4.0 * (-res.fun))
    return best


def audit_first_order():
    # Test 4 distinct regimes: interior, boundary, exceptional singleton, rigid lam=1/3
    cases = [
        ("interior_regular", [-0.4, -0.1, 0.2, 0.7], 0.1, (0.45, 0.25, 0.65)),
        ("box_boundary_regular", [-0.4, -0.1, 0.2, 0.7], 0.1, (0.1, 0.25, 0.35)),
        ("exceptional_singleton", [-0.3, -0.3, -0.3, 0.3], 0.3, (0.5, 0.3, 0.6)),
        ("rigid_one_third", [-0.5, 0.4, 0.4, -0.5], 1.0 / 3.0, (0.5, 1.0 / 3.0, 2.0 / 3.0)),
    ]
    delta = 1e-6
    for name, g, lam, (a, b0, b1) in cases:
        c_lp = first_order_constant_lp(g, lam, a, b0, b1)
        # Estimate r_M(delta) / delta by maximizing ||theta' - theta||_inf s.t. D <= delta
        v = delta_to_np(g, a, b0, b1)
        best_r = 0.0
        # Search grid and random directions independently of the LP solution
        rng = np.random.default_rng(10)
        dirs = []
        # Grid of candidate unit directions in R^3
        for da in (-1, 0, 1):
            for db0 in (-1, 0, 1):
                for db1 in (-1, 0, 1):
                    if da == 0 and db0 == 0 and db1 == 0:
                        continue
                    dirs.append(np.array([da, db0, db1], dtype=float))
        for _ in range(80):
            dirs.append(rng.normal(size=3))
        for u in dirs:
            u = u / max(np.max(np.abs(u)), 1e-15)
            # Check small step feasibility
            eps_test = 1e-8
            a2, b02, b12 = a + eps_test * u[0], b0 + eps_test * u[1], b1 + eps_test * u[2]
            if not (lam - 1e-14 <= a2 <= 1 - lam + 1e-14 and
                    lam - 1e-14 <= b02 <= 1 - lam + 1e-14 and
                    lam - 1e-14 <= b12 <= 1 - lam + 1e-14 and
                    abs(b12 - b02) >= lam - 1e-14):
                continue
            # Bisect step size s where D(v, delta_to(theta + s u)) = delta
            lo, hi = 0.0, 20.0 * delta * max(1.0, c_lp)
            for _ in range(50):
                mid = 0.5 * (lo + hi)
                a2, b02, b12 = a + mid * u[0], b0 + mid * u[1], b1 + mid * u[2]
                if not (lam - 1e-14 <= a2 <= 1 - lam + 1e-14 and
                        lam - 1e-14 <= b02 <= 1 - lam + 1e-14 and
                        lam - 1e-14 <= b12 <= 1 - lam + 1e-14 and
                        abs(b12 - b02) >= lam - 1e-14):
                    hi = mid
                    continue
                if D_numeric(v, delta_to_np(g, a2, b02, b12))[0] <= delta:
                    lo = mid
                else:
                    hi = mid
            best_r = max(best_r, lo / delta)
        # For rigid_one_third also verify closed-form scalar 4 / Lambda_v(dDelta/da)
        extra = ""
        if name == "rigid_one_third":
            z = jacobian_to_np(g, a, b0, b1)[:, 0]
            lam_v = 0.0
            for i in range(16):
                if abs(v[i]) < 1e-14:
                    lam_v = max(lam_v, abs(z[i]))
                elif v[i] > 0:
                    for j in range(16):
                        if v[j] < 0:
                            lam_v = max(lam_v, abs(v[i] * z[j] - v[j] * z[i]) / (v[i] - v[j]))
            c_scalar = 4.0 / lam_v
            assert abs(c_lp - c_scalar) < 1e-12
            extra = f" (closed-form scalar={c_scalar:.6f})"
        assert best_r <= c_lp * (1.0 + 1e-4) and best_r >= c_lp * 0.90, f"{name}: LP={c_lp}, emp={best_r}"
        print(f"[PASS] First-order {name:22s}: c_LP={c_lp:.6f}, ray_lower={best_r:.6f}{extra}")


# ---------------------------------------------------------------------------
# 3. Graph threshold: closed-form bounds & numerical 4D box search
# ---------------------------------------------------------------------------
def solve_quad_bound_u(K_coeff, S, u_lo_denom, u_hi_denom, lam):
    def feasible(t):
        lo = max(-1.0, -t / u_lo_denom)
        hi = min(1.0, t / u_hi_denom)
        u_unc = -2.0 * K_coeff / lam - 1.0
        u = min(max(u_unc, lo), hi)
        return (lam / 4.0) * (1.0 + u) ** 2 + K_coeff * u <= S * t

    lo, hi = 0.0, min(u_lo_denom, u_hi_denom)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if feasible(mid):
            hi = mid
        else:
            lo = mid
    # Use the low side of the bisection for the numerical lower estimate.
    return lo


def T_quad(g, lam):
    g00, g01, g10, g11 = g
    gmax, gmin_abs = max(g), -min(g)
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    vals = [0.0]
    if abs(e0) > 1e-14 and abs(e1) > 1e-14:
        S = 1.0 / abs(e0) + 1.0 / abs(e1)
        K1 = min(g00, g10) / abs(e0) + max(g01, g11) / abs(e1)
        K2 = max(g00, g10) / abs(e0) + min(g01, g11) / abs(e1)
        vals.append(solve_quad_bound_u(-K1, S, gmax, gmin_abs, lam))
        vals.append(solve_quad_bound_u(+K2, S, gmin_abs, gmax, lam))
    if abs(d0) > 1e-14 and abs(d1) > 1e-14:
        S = 1.0 / abs(d0) + 1.0 / abs(d1)
        M1 = max(g00, g01) / abs(d0) + min(g10, g11) / abs(d1)
        M2 = min(g00, g01) / abs(d0) + max(g10, g11) / abs(d1)
        vals.append(solve_quad_bound_u(+M1, S, gmin_abs, gmax, lam))
        vals.append(solve_quad_bound_u(-M2, S, gmax, gmin_abs, lam))
    return max(vals)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_scale(c, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def delta_to_iv(g, a_iv, m_iv, lam):
    g00, g01, g10, g11 = g
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    b0_iv = (m_iv[0] - 0.5 * lam, m_iv[1] - 0.5 * lam)
    b1_iv = (m_iv[0] + 0.5 * lam, m_iv[1] + 0.5 * lam)
    a1_iv = (1.0 - a_iv[1], 1.0 - a_iv[0])
    r0 = iv_add((g00, g00), iv_scale(d0, b0_iv))
    f0 = iv_sub((g01, g01), iv_scale(d0, b0_iv))
    r1 = iv_add((g10, g10), iv_scale(d1, b1_iv))
    f1 = iv_sub((g11, g11), iv_scale(d1, b1_iv))
    return [
        (g00, g00), (g01, g01), (g10, g10), (g11, g11),
        r0, f0, r1, f1,
        iv_add((g00, g00), iv_scale(e0, a_iv)),
        iv_sub((g10, g10), iv_scale(e0, a_iv)),
        iv_add((g01, g01), iv_scale(e1, a_iv)),
        iv_sub((g11, g11), iv_scale(e1, a_iv)),
        iv_add(iv_mul(a1_iv, r0), iv_mul(a_iv, r1)),
        iv_add(iv_mul(a1_iv, f0), iv_mul(a_iv, f1)),
        iv_add(iv_mul(a_iv, r0), iv_mul(a1_iv, r1)),
        iv_add(iv_mul(a_iv, f0), iv_mul(a1_iv, f1)),
    ]


def delta_from_iv(g, b_iv, n_iv, lam):
    g00, g01, g10, g11 = g
    d0, d1 = g01 - g00, g11 - g10
    e0, e1 = g10 - g00, g11 - g01
    a0_iv = (n_iv[0] - 0.5 * lam, n_iv[1] - 0.5 * lam)
    a1_iv = (n_iv[0] + 0.5 * lam, n_iv[1] + 0.5 * lam)
    b1_iv = (1.0 - b_iv[1], 1.0 - b_iv[0])
    c0 = iv_add((g00, g00), iv_scale(e0, a0_iv))
    cf0 = iv_sub((g10, g10), iv_scale(e0, a0_iv))
    c1 = iv_add((g01, g01), iv_scale(e1, a1_iv))
    cf1 = iv_sub((g11, g11), iv_scale(e1, a1_iv))
    return [
        (g00, g00), (g01, g01), (g10, g10), (g11, g11),
        iv_add((g00, g00), iv_scale(d0, b_iv)),
        iv_sub((g01, g01), iv_scale(d0, b_iv)),
        iv_add((g10, g10), iv_scale(d1, b_iv)),
        iv_sub((g11, g11), iv_scale(d1, b_iv)),
        c0, cf0, c1, cf1,
        iv_add(iv_mul(b1_iv, c0), iv_mul(b_iv, c1)),
        iv_add(iv_mul(b_iv, c0), iv_mul(b1_iv, c1)),
        iv_add(iv_mul(b1_iv, cf0), iv_mul(b_iv, cf1)),
        iv_add(iv_mul(b_iv, cf0), iv_mul(b1_iv, cf1)),
    ]


def box_lower_bound(g, lam, box, witness):
    """Floating-point lower estimate on min_{box} D(v, w) using
    monotonicity of psi_+(x, y) = x*(-y)/(x - y) in x > 0 and -y > 0."""
    sgn, _, (i1, i2, t) = witness
    v_iv = delta_to_iv(g, box[0], box[2], lam)
    w_iv = delta_from_iv(g, box[1], box[3], lam)
    if sgn == "+":
        x_iv = iv_add(iv_scale(1.0 - t, v_iv[i1]), iv_scale(t, v_iv[i2]))
        y_iv = iv_add(iv_scale(1.0 - t, w_iv[i1]), iv_scale(t, w_iv[i2]))
    else:
        x_iv = iv_add(iv_scale(1.0 - t, w_iv[i1]), iv_scale(t, w_iv[i2]))
        y_iv = iv_add(iv_scale(1.0 - t, v_iv[i1]), iv_scale(t, v_iv[i2]))
    x_lo, y_hi = x_iv[0], y_iv[1]
    if x_lo > 0.0 and y_hi < 0.0:
        return (x_lo * (-y_hi)) / (x_lo - y_hi)
    return 0.0


def certify_global_threshold(g, lam, tol=5e-5, max_boxes=8000):
    """Numerical search returning (low estimate, high estimate, split count)."""
    lo, hi = lam, 1.0 - lam
    mlo, mhi = 1.5 * lam, 1.0 - 1.5 * lam
    root = ((lo, hi), (lo, hi), (mlo, mhi), (mlo, mhi))
    tq = T_quad(g, lam)

    def evaluate(x):
        a, b, m, n = np.clip(x, [lo, lo, mlo, mlo], [hi, hi, mhi, mhi])
        return D_numeric(
            delta_to_np(g, a, m - 0.5 * lam, m + 0.5 * lam),
            delta_from_np(g, b, n - 0.5 * lam, n + 0.5 * lam),
        )

    def eval_box(box):
        val, wit = evaluate([0.5 * (u + v) for u, v in box])
        return max(tq, box_lower_bound(g, lam, box, wit)), val

    lb0, best_ub = eval_box(root)
    rng = np.random.default_rng(99)
    for _ in range(8):
        x0 = [rng.uniform(u, v) for u, v in root]
        result = minimize(lambda x: evaluate(x)[0], x0, method="Nelder-Mead",
                          options={"xatol": 1e-10, "fatol": 1e-11, "maxiter": 1000})
        best_ub = min(best_ub, result.fun)

    # Keep the same frontier and incumbent for all exits, including zero splits.
    heap = [(lb0, 0, root)]
    counter = 1
    expanded = 0
    while heap and expanded < max_boxes:
        lb, _, box = heap[0]
        if best_ub - lb <= tol:
            break
        # Split along widest coordinate
        widths = [u[1] - u[0] for u in box]
        dim = int(np.argmax(widths))
        if widths[dim] <= 1e-12:
            break
        heapq.heappop(heap)
        mid = 0.5 * (box[dim][0] + box[dim][1])
        b1 = list(box); b1[dim] = (box[dim][0], mid)
        b2 = list(box); b2[dim] = (mid, box[dim][1])
        for child in (tuple(b1), tuple(b2)):
            clb, cval = eval_box(child)
            if cval < best_ub:
                best_ub = cval
            if clb < best_ub:
                heapq.heappush(heap, (clb, counter, child))
                counter += 1
        expanded += 1
    if tq > best_ub + 1e-12:
        raise ArithmeticError(f"Quadratic estimate {tq} exceeds feasible estimate {best_ub}")
    # The incumbent also participates in the minimum when the frontier ties it.
    global_lb = min(best_ub, heap[0][0]) if heap else best_ub
    return global_lb, best_ub, expanded


def additive_T_quad_closed_form(g, lam):
    """Numerical evaluation of the three-regime formula for T_quad on additive tables (h = 0)."""
    d, e = abs(g[1] - g[0]), abs(g[2] - g[0])
    M = max(d, e)
    gmax, gmin_abs = max(g), -min(g)
    R = gmax + gmin_abs
    mu_lo, mu_hi = min(gmax, gmin_abs), max(gmax, gmin_abs)
    Delta = abs(gmax - gmin_abs)
    rho = M * lam / (4.0 * R)
    s_minus = 2.0 * rho / (1.0 - 2.0 * rho + math.sqrt(1.0 - 4.0 * rho))
    s_plus = 2.0 * rho / (1.0 + 2.0 * rho + math.sqrt(1.0 + 4.0 * rho))
    u_unc = 2.0 * Delta / (M * lam) - 1.0
    if u_unc >= s_minus:
        return mu_lo * s_minus, "upper"
    if u_unc <= -s_plus:
        return mu_hi * s_plus, "lower"
    return 0.5 * (Delta - (Delta * Delta) / (M * lam)), "interior"


def audit_graph_threshold():
    print("\n--- Numerical graph threshold estimates ---")
    # 1. Numerical three-regime formula check on additive tables (h = 0)
    add_cases = [
        ("upper-endpoint", [-0.5, -0.1, 0.2, 0.6], 0.1),
        ("interior-sharp", [-0.5325, -0.1325, 0.1675, 0.5675], 0.1),
        ("lower-endpoint", [-0.55, -0.15, 0.15, 0.55], 0.1),
    ]
    for label, g_add, lam in add_cases:
        tq = T_quad(g_add, lam)
        t_cf, reg = additive_T_quad_closed_form(g_add, lam)
        assert abs(t_cf - tq) < 1e-12, f"{label}: {t_cf} vs {tq}"
        if label == "upper-endpoint":
            lb, ub, exp = certify_global_threshold(g_add, lam)
            assert 0 <= ub - lb < 1e-12 and abs(t_cf - lb) < 1e-12 and exp == 0
            print(f"[PASS] Additive {label:14s}: T_quad≈{t_cf:.12f}, search≈[{lb:.12f}, {ub:.12f}] (regime={reg}, boxes={exp})")
        elif label == "interior-sharp":
            M = max(abs(g_add[1] - g_add[0]), abs(g_add[2] - g_add[0]))
            U = (lam / 8.0) * M
            assert abs(t_cf - U) < 1e-12
            print(f"[PASS] Additive {label:14s}: T_quad≈U≈{t_cf:.12f} (regime={reg})")
        else:
            print(f"[PASS] Additive {label:14s}: T_quad≈{t_cf:.12f} (regime={reg})")

    # 2. Numerical 4D box search
    bench = [
        ("flat_row_only", [-0.4, -0.4, -0.1, 0.5], 0.1),
        ("generic_nonadd", [-0.4, -0.1, 0.2, 0.7], 0.1),
        ("xor_balanced", [-0.5, 0.5, 0.5, -0.5], 0.1),
        ("rigid_one_third", [-0.5, 0.5, 0.5, -0.5], 1.0 / 3.0),
    ]
    for name, g, l in bench:
        d0, d1 = abs(g[1] - g[0]), abs(g[3] - g[2])
        e0, e1 = abs(g[2] - g[0]), abs(g[3] - g[1])
        h = abs(g[3] - g[2] - g[1] + g[0])
        hm_d = (d0 * d1) / (d0 + d1) if (d0 + d1) > 0 else 0.0
        hm_e = (e0 * e1) / (e0 + e1) if (e0 + e1) > 0 else 0.0
        lin_lb = (min(max(g), -min(g)) / (4.0 * (max(g) - min(g)))) * l * max(hm_d, hm_e)
        tq = T_quad(g, l)
        mid_ub = (l / 8.0) * max(d0, d1, e0, e1, h)
        glb, gub, exp = certify_global_threshold(g, l, tol=2e-4, max_boxes=4000)
        assert lin_lb <= tq + 1e-12 and tq <= glb + 1e-12 and glb <= gub and gub <= mid_ub + 1e-12
        print(
            f"[PASS] {name:16s} (lam={l:.3f}): L={lin_lb:.6f}, T_quad={tq:.6f}, "
            f"search≈[{glb:.6f}, {gub:.6f}], U={mid_ub:.6f} (boxes={exp})"
        )


if __name__ == "__main__":
    symbolic_checks()
    audit_first_order()
    audit_graph_threshold()
    print("\nALL MAIS-O34 VERIFICATION CHECKS PASSED.")

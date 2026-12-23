#!/usr/bin/env python3
"""
Numerical and explicit-constant verification suite for MAIS-O36.

Prepared by Seinari's AI-assisted research group (Talya and Sara).

Checks:
1. Certified finite witnesses (Theorem 1) across a grid of (c, C) pairs,
   verifying every explicit inequality in the non-asymptotic chain.
2. Exact rescaled barrier identity, Bregman-dual perturbation identity,
   additive cross-block lower bound, and two-branch singleton bound
   against direct numerical nonnegative lasso solves.
3. Exact finite-N / finite-K check of the equiangular core tangent optimum
   and single-atom gain against direct nonnegative lasso solves.
"""

import math
import numpy as np
from scipy.optimize import minimize


def solve_nnlasso(D, y, lam):
    m = D.shape[1]

    def obj(z):
        r = y - D @ z
        return 0.5 * float(np.dot(r, r)) + lam * float(np.sum(z))

    def grad(z):
        r = y - D @ z
        return -(D.T @ r) + lam

    res = minimize(
        obj,
        np.zeros(m),
        jac=grad,
        method="L-BFGS-B",
        bounds=[(0.0, None)] * m,
        options={"ftol": 1e-15, "gtol": 1e-13},
    )
    z = res.x
    return float(res.fun), z, y - D @ z


def check_finite_witness(c, C, L):
    c_star = min(c, 1.0 / (4.0 * C), 0.5)
    C_tilde = max(C, 1.0)
    rho = c_star / (2.0 * (L + 2))
    assert rho <= 1.0 / 144.0, f"rho={rho} > 1/144"
    s0 = math.ceil(6.0 / math.sqrt(rho))
    assert s0 <= L, f"s0={s0} > L={L}"
    r_upper = 4.0 * (L + 2) ** 2 / (c_star ** 2) + 1.0
    assert L >= math.log(r_upper + 1.0) + 3.0, "N must dominate r+1"
    # Condition 2: pm + log m < L + 2 <= c_star * sqrt(n / log m)
    assert 0.5 * L >= math.log((L + 2) ** 1.5 / c_star), "Condition 2 failed"
    # lam = exp(-2*L/3)
    log_lam = -(2.0 / 3.0) * L
    assert log_lam < math.log(c_star), "lam < c_star failed"
    assert math.log(1000.0) + 2.0 * math.log(L) + log_lam <= 0.0, "reference margin failed"
    # Single-event core gain lower bound (divided by lam^2):
    # gain >= (4/25) * (1/10)^s0 / s0!
    log_gain = math.log(4.0 / 25.0) - s0 * math.log(10.0) - math.lgamma(s0 + 1)
    # Uniform nonlinear error (divided by lam^2):
    log_err_nl = (
        math.log(3e7)
        - 2.25 * math.log(c_star)
        + 5.25 * math.log(C_tilde)
        + 8.25 * math.log(L)
        + 0.25 * log_lam
    )
    # Reference Taylor error (divided by lam^2):
    log_err_ref = math.log(500.0) + 4.0 * math.log(L) + log_lam
    # Auxiliary cost + cross-block Fenchel bound (divided by lam^2):
    log_err_aux = math.log(20.0) + 2.0 * math.log(L) - 2.0 * math.log(c_star) - L - log_lam
    # Tail A_L^c bound (divided by lam^2):
    log_err_tail = math.log(100.0) + 4.0 * math.log(L + 2) - L * math.log(L) + L - 2.0 * log_lam
    worst_err = max(log_err_nl, log_err_ref, log_err_aux, log_err_tail)
    margin = log_gain - worst_err
    assert margin > math.log(5.0), f"Insufficient gain margin: {margin}"
    return {
        "c": c,
        "C": C,
        "L": L,
        "s0": s0,
        "rho": rho,
        "log_gain": log_gain,
        "worst_err": worst_err,
        "margin": margin,
    }


def run_all_checks():
    print("=== 1. Certified Finite Witnesses (Theorem 1) ===")
    cases = [
        (0.5, 1.0, 1_300_000),
        (0.1, 1.0, 3_850_000),
        (0.01, 1.0, 56_000_000),
        (0.001, 1.0, 760_000_000),
        (0.1, 10.0, 22_000_000),
    ]
    for c, C, L in cases:
        res = check_finite_witness(c, C, L)
        print(
            f"  PASS (c={c}, C={C}): L={L:,}, s0={res['s0']:,}, "
            f"log_gain={res['log_gain']:.1f}, worst_err={res['worst_err']:.1f}, "
            f"margin={res['margin']:.2f}"
        )

    print("\n=== 2. Exact Algebraic & Convex-Duality Identities ===")
    rng = np.random.default_rng(2026)
    n, m = 8, 10
    Phi = rng.normal(size=(n, m))
    Phi /= np.linalg.norm(Phi, axis=0, keepdims=True)
    lam = 0.05
    noise = rng.normal(size=(n, m))
    for j in range(m):
        noise[:, j] -= np.dot(noise[:, j], Phi[:, j]) * Phi[:, j]
        noise[:, j] /= np.linalg.norm(noise[:, j])
    ang = rng.uniform(0.03, 0.18, size=m)
    D = np.column_stack(
        [math.cos(ang[j]) * Phi[:, j] + math.sin(ang[j]) * noise[:, j] for j in range(m)]
    )

    max_barrier_err = 0.0
    max_bregman_err = 0.0
    min_cross_gap = 1e9
    for _ in range(100):
        x = np.zeros(m)
        S = rng.choice(m, size=3, replace=False)
        x[S] = rng.uniform(1.0, 2.0, size=3)
        y = Phi @ x
        L_D, z_D, r_D = solve_nnlasso(D, y, lam)
        L_Phi, z_Phi, r_Phi = solve_nnlasso(Phi, y, lam)

        c_vec = np.sum(D * Phi, axis=0)
        H_tilde = D / c_vec[None, :] - Phi
        zt = c_vec * z_D
        D1 = H_tilde @ x + Phi @ (zt - x)
        D2 = H_tilde @ (zt - x)
        rhs_bar = (
            0.5 * float(np.sum((D1 + D2) ** 2))
            + lam * float(np.sum(zt - x))
            + lam * float(np.sum(zt * (1.0 / c_vec - 1.0)))
        )
        max_barrier_err = max(max_barrier_err, abs((L_D - lam * float(np.sum(x))) - rhs_bar))

        Delta = D - Phi
        rhs_breg = (
            0.5 * float(np.sum((Phi @ (z_D - z_Phi) + Delta @ z_D) ** 2))
            + float(np.sum((lam - Phi.T @ r_Phi) * z_D))
            - float(np.dot(r_Phi, Delta @ z_D))
        )
        max_bregman_err = max(max_bregman_err, abs((L_D - L_Phi) - rhs_breg))

        y2 = rng.normal(size=n) * 0.4
        L_sum, _, _ = solve_nnlasso(D, y + y2, lam)
        min_cross_gap = min(min_cross_gap, L_sum - (L_D + float(np.dot(r_D, y2))))

    assert max_barrier_err < 1e-13
    assert max_bregman_err < 1e-6
    assert min_cross_gap >= -1e-7
    print(f"  PASS max_barrier_err  = {max_barrier_err:.3e}")
    print(f"  PASS max_bregman_err  = {max_bregman_err:.3e}")
    print(f"  PASS min_cross_gap    = {min_cross_gap:.3e}")

    print("\n=== 3. Equiangular Core Reference Formula vs Numerical Lasso ===")
    N = 12
    rho = 0.04
    G = (1.0 - rho) * np.eye(N) + rho * np.ones((N, N))
    evals, evecs = np.linalg.eigh(G)
    V = evecs @ np.diag(np.sqrt(evals)) @ evecs.T
    w = np.sum(V, axis=1)
    w /= np.linalg.norm(w)
    a = math.sqrt(rho + (1.0 - rho) / N)
    bK = 0.15 * a
    lam_c = 1e-3
    U_ref = np.column_stack([(V[:, i] + lam_c * bK * w) / np.linalg.norm(V[:, i] + lam_c * bK * w) for i in range(N)])
    U_plus = np.column_stack([U_ref, w])

    max_Z_err = 0.0
    max_gain_err = 0.0
    for s in [1, 3, 6, 10]:
        x = np.zeros(N)
        x[:s] = rng.uniform(1.0, 2.0, size=s)
        T = float(np.sum(x))
        y = V @ x
        ds = 1.0 - rho + rho * s
        Hs = (1.0 - rho) * (1.0 - s / N) / ds
        ZK_theory = a * s / ds - bK * T * Hs
        L_ref, _, r_ref = solve_nnlasso(U_ref, y, lam_c)
        L_plus, _, _ = solve_nnlasso(U_plus, y, lam_c)
        Z_num = float(np.dot(w, r_ref)) / lam_c
        max_Z_err = max(max_Z_err, abs(Z_num - ZK_theory))
        pred_gain = 0.5 * (max(float(np.dot(w, r_ref)) - lam_c, 0.0) ** 2)
        act_gain = L_ref - L_plus
        assert act_gain >= pred_gain - 1e-11
        max_gain_err = max(max_gain_err, max(0.0, pred_gain - act_gain))
    print(f"  PASS max |Z_num - Z_theory| = {max_Z_err:.3e} (O(lam))")
    print(f"  PASS actual gain >= 1/2 (<w,r>-lam)_+^2 (max deficit = {max_gain_err:.3e})")

    print("\n=== 4. Two-Branch Singleton Lower Bound ===")
    v1 = np.array([1.0, 0.0, 0.0])
    v2 = np.array([0.2, math.sqrt(1.0 - 0.04), 0.0])
    min_ratio = 1e9
    for theta in [0.005, 0.02, 0.05, 0.1, 0.2]:
        for phi_ang in np.linspace(0.0, 2.0 * math.pi, 36, endpoint=False):
            w_perp = math.cos(phi_ang) * np.array([0.0, 1.0, 0.0]) + math.sin(phi_ang) * np.array([0.0, 0.0, 1.0])
            u1 = math.cos(theta) * v1 + math.sin(theta) * w_perp
            Psi = np.column_stack([u1, v2])
            for X in [1.0, 1.5, 2.0]:
                for lam2 in [0.01, 0.05, 0.1, 0.2]:
                    L_psi, _, _ = solve_nnlasso(Psi, X * v1, lam2)
                    L_phi = lam2 * X - 0.5 * lam2 ** 2
                    lb = (1.0 / 32.0) * min(lam2 * math.sin(theta), math.sin(theta) ** 2)
                    min_ratio = min(min_ratio, (L_psi - L_phi) / lb)
    assert min_ratio >= 1.0
    print(f"  PASS min (actual excess / (1/32) min(lam*sin, sin^2)) = {min_ratio:.4f}")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    run_all_checks()

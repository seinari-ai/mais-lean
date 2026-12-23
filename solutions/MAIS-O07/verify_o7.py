#!/usr/bin/env python3
"""
Verification suite for MAIS-O7 ("Opposing staircases").

Checks:
1. Origin zeta: 1D quadrature, truncated binomial series and 4D Monte Carlo.
2. Fiber residue: pushforward density vs scaled crossing-slice quadrature.
3. Block Hessian signature, Morse index and zero critical fiber on five shapes.
4. Variational identity, parameter trichotomy and reduced staircase on finite grids.
5. Numerical Lau et al. estimator at two critical points.
"""

import math
from fractions import Fraction
import numpy as np


def aw_lambda_mult(M: int, N: int, H: int, r: int):
    if M == 0 or N == 0:
        return Fraction(0), 1
    if M + H < N + r:
        return Fraction(H * M - H * r + N * r, 2), 1
    if N + H < M + r:
        return Fraction(H * N - H * r + M * r, 2), 1
    if M + N < H + r:
        return Fraction(M * N, 2), 1
    parity = (M + H + N + r) % 2
    val = 2 * (H + r) * (M + N) - (M - N) ** 2 - (H + r) ** 2 + parity
    return Fraction(val, 8), (2 if parity else 1)


def check_zeta_origin():
    """Verify exact 1D integral and series for Z(z; 0, delta) at M=N=r=1, H=2."""
    s = 1.7
    delta = 1.1  # delta^2 = 1.21 < 2s = 3.4
    R = delta * delta / 2.0

    def series(z, terms):
        # Binomial series continuation (valid for all z != -1, -2, ...)
        val_ser = 0.0 + 0.0j
        binom = 1.0 + 0.0j  # C(z, 2k)
        for k in range(terms):
            if k > 0:
                binom *= (z - (2 * k - 2)) * (z - (2 * k - 1)) / ((2 * k - 1) * (2 * k))
            term = (
                binom
                * ((1.0 / (2.0 * s)) ** (2 * k))
                * (
                    (delta ** 2) * (R ** (z + 2 * k + 1)) / (z + 2 * k + 1)
                    - 2.0 * (R ** (z + 2 * k + 2)) / (z + 2 * k + 2)
                )
            )
            val_ser += term
        return val_ser * 2.0 * (math.pi ** 2) * (s ** z)

    # Compare truncated series with numerical 1D integral at several z (including Re(z) in (-1, 0))
    for z in [0.0, 0.5, 1.0, 2.0, -0.5, -0.8, 0.3 + 0.7j, -0.4 + 1.2j]:
        # High-order Gauss-Legendre on [0, R] via substitution u = R * t^10 to smooth u^z for Re(z) > -0.9
        xs, ws = np.polynomial.legendre.leggauss(200)
        ts = 0.5 * (xs + 1.0)
        wts = 0.5 * ws
        us = R * (ts ** 10)
        jac = 10.0 * R * (ts ** 9)
        integrand = (us ** z) * (delta ** 2 - 2.0 * us) * (
            (s - 0.5 * us) ** z + (s + 0.5 * us) ** z
        )
        val_1d = (math.pi ** 2) * np.sum(wts * jac * integrand)

        val_ser = series(z, 35)
        err = abs(val_1d - val_ser)
        assert err < 1e-11, f"Origin zeta mismatch at z={z}: {err}"

    # Verify residue at z = -1 from series
    eps = 1e-7
    z = -1.0 + eps
    res_num = eps * series(z, 30).real
    res_exact = 2.0 * (math.pi ** 2) * (delta ** 2) / s
    assert abs(res_num - res_exact) / res_exact < 1e-5, (res_num, res_exact)

    # Cross-check against direct 4D Monte Carlo at z = 0.5
    rng = np.random.default_rng(42)
    n_mc = 400_000
    pts = rng.normal(size=(n_mc, 4))
    radii = delta * (rng.random(n_mc) ** 0.25)
    pts = pts / np.linalg.norm(pts, axis=1, keepdims=True) * radii[:, None]
    ab = pts[:, 0] * pts[:, 2] + pts[:, 1] * pts[:, 3]
    diff = np.abs(0.5 * (ab - s) ** 2 - 0.5 * s ** 2)
    vol_b4 = (math.pi ** 2 / 2.0) * (delta ** 4)
    mc_val = vol_b4 * np.mean(diff ** 0.5)
    # Exact 1D value at z = 0.5
    xs, ws = np.polynomial.legendre.leggauss(200)
    ts = 0.5 * (xs + 1.0)
    us = R * (ts ** 2)
    exact_half = (math.pi ** 2) * np.sum(
        0.5 * ws * 2.0 * R * ts * (us ** 0.5) * (delta ** 2 - 2.0 * us)
        * ((s - 0.5 * us) ** 0.5 + (s + 0.5 * us) ** 0.5)
    )
    rel_mc = abs(mc_val - exact_half) / exact_half
    assert rel_mc < 5e-3, f"4D MC mismatch: {mc_val} vs {exact_half}"
    print(
        f"[PASS] Origin zeta Z(z; 0, delta): 1D/series err < 1e-11, "
        f"Res(-1)={res_exact:.6f} (num {res_num:.6f}), 4D MC rel err={rel_mc:.4e}"
    )


def check_zeta_fiber():
    """Check the residue at z = -1/2 for one w* in C_1 by comparing density and crossing-slice estimates."""
    s = 1.7
    a_star = np.array([1.3, -0.5])
    b_star = np.array([1.0, (1.3 * 1.0 - s) / 0.5])
    assert abs(np.dot(a_star, b_star) - s) < 1e-12
    g_star = np.concatenate([b_star, a_star])
    gamma = np.linalg.norm(g_star)
    delta = gamma / 20.0  # safely < gamma / 16

    # Build orthonormal basis e1, e2, e3, e4 of R^4 with e1 = g_star / gamma
    e1 = g_star / gamma
    M_tmp = np.eye(4)
    M_tmp[:, 0] = e1
    Q_mat, _ = np.linalg.qr(M_tmp)
    if np.dot(Q_mat[:, 0], e1) < 0:
        Q_mat[:, 0] = -Q_mat[:, 0]
    basis = Q_mat  # columns are e1..e4

    def Q_form(h):
        return h[0] * h[2] + h[1] * h[3]

    def B_form(h1, h2):
        return 0.5 * (h1[0] * h2[2] + h1[1] * h2[3] + h2[0] * h1[2] + h2[1] * h1[3])

    alpha0 = Q_form(basis[:, 0])
    E_perp = basis[:, 1:]  # 4 x 3

    # Monte Carlo over y in B_delta^3(0) to estimate the pushforward density at zero
    rng = np.random.default_rng(7)
    n_y = 60_000
    ys = rng.normal(size=(n_y, 3))
    ry = delta * (rng.random(n_y) ** (1.0 / 3.0))
    ys = ys / np.linalg.norm(ys, axis=1, keepdims=True) * ry[:, None]
    vol_b3 = (4.0 / 3.0) * math.pi * (delta ** 3)

    hy = ys @ E_perp.T  # n_y x 4
    beta_y = 2.0 * np.array([B_form(basis[:, 0], v) for v in hy])
    q0_y = hy[:, 0] * hy[:, 2] + hy[:, 1] * hy[:, 3]
    R_y = np.sqrt(np.maximum(0.0, delta ** 2 - np.sum(ys ** 2, axis=1)))

    u_plus = alpha0 * (R_y ** 2) + (gamma + beta_y) * R_y + q0_y
    u_minus = alpha0 * (R_y ** 2) - (gamma + beta_y) * R_y + q0_y
    mask_cross = (u_minus < 0.0) & (u_plus > 0.0)
    disc = np.sqrt((gamma + beta_y) ** 2 - 4.0 * alpha0 * q0_y)
    psi0 = 1.0 / disc
    # Residue of Z(z) at z = -1/2 is sqrt(2) * integral_{u_- < 0 < u_+} psi(0, y) dy
    res_density = math.sqrt(2.0) * vol_b3 * np.mean(np.where(mask_cross, psi0, 0.0))

    # Noncrossing slices have zero residue but contribute at positive eps.
    # At finite eps compare the crossing contribution, weighted by its frequency.
    eps = 1e-4
    z = -0.5 + eps
    # Exact change of variables r = L * s^(1/(2*eps)) smooths the r^(-1+2*eps) singularity identically:
    #   integral_0^L f(r)^(2z) dr = (L^(2*eps) / (2*eps)) * integral_0^1 (f(r)/r)^(2z) ds
    t0 = (-(gamma + beta_y) + disc) / (2.0 * alpha0)
    xs, ws = np.polynomial.legendre.leggauss(40)
    s_unit = 0.5 * (xs + 1.0)
    wts = 0.5 * ws
    sub_idx = np.where(mask_cross)[0][:4000]
    assert len(sub_idx) == 4000
    vals = []
    for idx in sub_idx:
        Ry = R_y[idx]
        t_root = t0[idx]
        b_val = gamma + beta_y[idx]
        # f(t) = (t - t_root) * (alpha0 * (t + t_root) + b_val)
        L_len = t_root + Ry
        rL = L_len * (s_unit ** (1.0 / (2.0 * eps)))
        tL = t_root - rL
        qL = np.abs(alpha0 * (tL + t_root) + b_val)
        R_len = Ry - t_root
        rR = R_len * (s_unit ** (1.0 / (2.0 * eps)))
        tR = t_root + rR
        qR = np.abs(alpha0 * (tR + t_root) + b_val)
        I_y = (
            (L_len ** (2 * eps) / (2 * eps)) * np.sum(wts * (qL ** (2 * z)))
            + (R_len ** (2 * eps) / (2 * eps)) * np.sum(wts * (qR ** (2 * z)))
        )
        vals.append(I_y)
    frac_cross = np.mean(mask_cross)
    Z_cross = (2.0 ** (-z)) * vol_b3 * frac_cross * np.mean(vals)
    res_cross = eps * Z_cross
    rel_err = abs(res_cross - res_density) / res_density
    assert rel_err < 3e-2, f"Fiber residue mismatch: {res_cross} vs {res_density}"
    print(
        f"[PASS] Fiber zeta Z(z; w*, delta): density Res(-1/2)={res_density:.6e}, "
        f"{len(sub_idx)} crossing slices, eps*Z_cross(-1/2+eps)={res_cross:.6e} (rel diff={rel_err:.4e})"
    )


def check_saddle_blocks_and_morse_index():
    """Verify exact signature (H+k, H-k), Morse index (r-k)(H-k), and zero critical fiber."""
    rng = np.random.default_rng(123)
    cases = [(3, 3, 4, 2), (2, 4, 5, 2), (4, 3, 5, 3), (1, 1, 2, 1), (3, 5, 4, 3)]
    for M, N, H, r in cases:
        U, _ = np.linalg.qr(rng.normal(size=(N, N)))
        V, _ = np.linalg.qr(rng.normal(size=(M, M)))
        s_vals = np.sort(rng.uniform(0.5, 5.0, size=r))[::-1]
        # Ensure strict decrease
        for i in range(1, r):
            if s_vals[i] >= s_vals[i - 1] - 0.1:
                s_vals[i] = s_vals[i - 1] * 0.7
        Phi = sum(s_vals[i] * np.outer(U[:, i], V[:, i]) for i in range(r))

        for k in range(r):
            # Construct a general point (A*, B*) in C_k (including extra rank in null space)
            # First embed rank-k exact factorization of Phi_k
            Q_h, _ = np.linalg.qr(rng.normal(size=(H, H)))
            A = np.zeros((H, M))
            B = np.zeros((N, H))
            for i in range(k):
                scale = rng.uniform(0.5, 2.0)
                A += (s_vals[i] / scale) * np.outer(Q_h[:, i], V[:, i])
                B += scale * np.outer(U[:, i], Q_h[:, i])
            # Optionally add a rank-1 component in the extra orthogonal subspace (annihilated by Phi)
            if M > r and H > k:
                A += 0.3 * np.outer(Q_h[:, k], V[:, r])

            # Check criticality: B^T (BA - Phi) = 0 and (BA - Phi) A^T = 0
            Phi_k = sum(s_vals[i] * np.outer(U[:, i], V[:, i]) for i in range(k))
            assert np.linalg.norm(B @ A - Phi_k) < 1e-11
            assert np.linalg.norm(B.T @ (B @ A - Phi)) < 1e-11
            assert np.linalg.norm((B @ A - Phi) @ A.T) < 1e-11

            # Check exact zero critical fiber: for random perturbation (dA, dB) in H_k^perp,
            # gradient along H_k vanishes identically!
            dA = rng.normal(size=(H, M))
            dB = rng.normal(size=(N, H))
            for alpha in range(k, r):
                dA -= np.outer(dA @ V[:, alpha], V[:, alpha])
                dB -= np.outer(U[:, alpha], U[:, alpha] @ dB)
            A1, B1 = A + dA, B + dB
            res1 = B1 @ A1 - Phi
            for alpha in range(k, r):
                grad_x = B1.T @ (res1 @ V[:, alpha])
                grad_y = A1 @ (res1.T @ U[:, alpha])
                assert np.linalg.norm(grad_x) < 1e-11
                assert np.linalg.norm(grad_y) < 1e-11
            # Check exact loss identity on H_k^perp
            L1 = 0.5 * np.sum((B1 @ A1 - Phi) ** 2)
            L0 = 0.5 * np.sum((B @ A - Phi) ** 2)
            L_trunc = 0.5 * np.sum((B1 @ A1 - Phi_k) ** 2)
            assert abs((L1 - L0) - L_trunc) < 1e-11

            # Check block K_alpha signature = (H+k, H-k) for each alpha in {k..r-1}
            P = B.T @ B
            Q = A @ A.T
            for alpha in range(k, r):
                K_alpha = np.block([[P, -s_vals[alpha] * np.eye(H)],
                                    [-s_vals[alpha] * np.eye(H), Q]])
                eigs = np.linalg.eigvalsh(K_alpha)
                n_pos = int(np.sum(eigs > 1e-9))
                n_neg = int(np.sum(eigs < -1e-9))
                assert (n_pos, n_neg) == (H + k, H - k), (
                    f"Wrong block signature at {(M,N,H,r,k,alpha)}: {(n_pos, n_neg)}"
                )

            # Check FULL Hessian Morse index = (r - k) * (H - k)
            dim_A = H * M
            dim_tot = H * (M + N)
            Hess = np.zeros((dim_tot, dim_tot))
            eps_h = 1e-6

            def grad_vec(vec):
                Am = vec[:dim_A].reshape(H, M)
                Bm = vec[dim_A:].reshape(N, H)
                R = Bm @ Am - Phi
                return np.concatenate([(Bm.T @ R).ravel(), (R @ Am.T).ravel()])

            w0 = np.concatenate([A.ravel(), B.ravel()])
            for j in range(dim_tot):
                ej = np.zeros(dim_tot)
                ej[j] = eps_h
                Hess[:, j] = (grad_vec(w0 + ej) - grad_vec(w0 - ej)) / (2 * eps_h)
            Hess = 0.5 * (Hess + Hess.T)
            full_eigs = np.linalg.eigvalsh(Hess)
            morse_idx = int(np.sum(full_eigs < -1e-7))
            assert morse_idx == (r - k) * (H - k), (
                f"Wrong Morse index at {(M,N,H,r,k)}: {morse_idx} vs {(r-k)*(H-k)}"
            )
    print("[PASS] Five-shape block signature (H+k, H-k), Morse index (r-k)(H-k), and exact zero critical fiber")


def check_variational_trichotomy_and_gm_staircase():
    """Exhaustively check variational formula, Conjecture 3.10 trichotomy, and GM staircase."""
    for M in range(0, 15):
        for N in range(0, 15):
            for r in range(0, min(M, N) + 1):
                for H in range(r, 16):
                    lam_aw, m_aw = aw_lambda_mult(M, N, H, r)
                    vals = [
                        Fraction((M - j) * (N - j) + j * (H + r), 2)
                        for j in range(min(M - r, N - r) + 1)
                    ]
                    lam_v = min(vals)
                    m_v = sum(1 for v in vals if v == lam_v)
                    assert lam_aw == lam_v
                    if M > 0 and N > 0:
                        assert m_aw == m_v

    for M in range(1, 15):
        for N in range(1, 15):
            for r in range(1, min(M, N) + 1):
                for H in range(r + 1, 16):
                    lam_r, _ = aw_lambda_mult(M, N, H, r)
                    # Trichotomy for Conjecture 3.10 (with universal saddle collapse lam_k = 1 for k < r)
                    holds = (r == 1 and lam_r > 1)
                    assert holds == (r == 1 and M * N >= 3)
                    if r == 1 and M == 1 and N == 1:
                        assert lam_r == Fraction(1, 2)
                    if r == 1 and {M, N} == {1, 2}:
                        assert lam_r == Fraction(1, 1)
                    # Universal strict opposing staircase for lambda^{GM}_k
                    for k in range(r):
                        l0, _ = aw_lambda_mult(M - r + k, N - r + k, H, k)
                        l1, _ = aw_lambda_mult(M - r + k + 1, N - r + k + 1, H, k + 1)
                        bound = Fraction(max(M - r, N - r) + 2 * k + 1, 2)
                        assert l1 - l0 >= bound >= Fraction(2 * k + 1, 2) >= Fraction(1, 2)
    print("[PASS] Variational AW identity, Conjecture 3.10 trichotomy, and GM-residual opposing staircase (M,N<=14, H<=15)")


def check_lau_estimator_at_critical_rungs():
    """
    Estimate the 4D localized-Gibbs Lau et al. [LFWMW23] LLC functional
      lambda_hat(w*; beta, gamma) = beta * (E_{pi_{beta,gamma}}[L(w)] - L(w*))
    at both critical rungs C_0 and C_1 for M=N=r=1, H=2, s=1.0.
    """
    s = 1.0
    beta = 10.0
    # At w* = (0, 0) in C_0: exact 4D -> 1D reduction via orthogonal involution + double polar
    # L(a,b) - L(0,0) = -s*u + 0.5*u^2 where u = (p-q)/2, ||a||^2+||b||^2 = v = p+q >= 2|u|.
    # Integrating v from 2|u| to inf gives exact marginal weight exp(-gamma*|u|) in 4D.
    for gamma in [2.0, 12.0, 25.0]:
        us = np.linspace(-6.0, 6.0, 120001)
        dL = -s * us + 0.5 * (us ** 2)
        log_w = -beta * dL - gamma * np.abs(us)
        log_w -= np.max(log_w)
        w = np.exp(log_w)
        mean_dL = np.sum(w * dL) / np.sum(w)
        lam_hat = beta * mean_dL
        assert lam_hat < 0.0, f"Expected negative Lau estimator at saddle C_0 for gamma={gamma}, got {lam_hat}"
        print(f"[PASS] Lau estimator (1D grid) at C_0 (beta={beta}, gamma={gamma}): lambda_hat = {lam_hat:.4f} (< 0, descent tilt)")

    # At w* = (1, 0, 1, 0) in C_1: true 4D integral in (t, y) coordinates where
    # w* + U(t, y) has ||U(t,y)||^2 = t^2 + ||y||^2 and a.b - 1 = sqrt(2)*t + Q(t, y).
    # Sample y ~ N(0, I_3 / gamma_min) and integrate t on a fine grid for each y.
    rng = np.random.default_rng(99)
    beta_min = 200.0
    gamma_min = 1.0
    n_y = 2000
    ys = rng.normal(0.0, 1.0 / math.sqrt(gamma_min), size=(n_y, 3))
    # Left-quaternion frame with v = (1, 0, 1, 0) / sqrt(2)
    v = np.array([1.0, 0.0, 1.0, 0.0]) / math.sqrt(2.0)
    U = np.array([
        [v[0], -v[1], -v[2], -v[3]],
        [v[1],  v[0], -v[3],  v[2]],
        [v[2],  v[3],  v[0], -v[1]],
        [v[3], -v[2],  v[1],  v[0]],
    ])
    ts = np.linspace(-2.5, 2.5, 1001)
    # Vectorized over y and t: d = U @ [t, y1, y2, y3]
    u0 = U[:, 0]
    uy = ys @ U[:, 1:].T  # (n_y, 4)
    # Q(t, y) = alpha*t^2 + beta_y*t + q_y
    alpha = u0[0] * u0[2] + u0[1] * u0[3]
    beta_y = u0[0] * uy[:, 2] + uy[:, 0] * u0[2] + u0[1] * uy[:, 3] + uy[:, 1] * u0[3]
    q_y = uy[:, 0] * uy[:, 2] + uy[:, 1] * uy[:, 3]
    f_ty = (math.sqrt(2.0) + beta_y[:, None]) * ts[None, :] + alpha * (ts[None, :] ** 2) + q_y[:, None]
    L_ty = 0.5 * (f_ty ** 2)
    log_wt = -beta_min * L_ty - 0.5 * gamma_min * (ts[None, :] ** 2)
    log_wt -= np.max(log_wt)
    wt = np.exp(log_wt)
    lam_hat_c1 = beta_min * np.sum(wt * L_ty) / np.sum(wt)
    assert abs(lam_hat_c1 - 0.5) < 0.02, f"Expected ~0.5 at C_1, got {lam_hat_c1}"
    print(f"[PASS] Lau estimator (4D) at C_1 (beta={beta_min}, gamma={gamma_min}): lambda_hat = {lam_hat_c1:.4f} (~ 0.5)")


if __name__ == "__main__":
    check_zeta_origin()
    check_zeta_fiber()
    check_saddle_blocks_and_morse_index()
    check_variational_trichotomy_and_gm_staircase()
    check_lau_estimator_at_critical_rungs()
    print("ALL MAIS-O7 VERIFICATION CHECKS PASSED.")

#!/usr/bin/env python3
"""
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Numerical and exhaustive finite-grid verification for MAIS-O77:
1. Exact agreement between:
   (i) one-step recursive Aoyagi blow-up,
   (ii) discrete quadratic minimization min_{0 <= t <= min(h, q)} c(t),
   (iii) four-case closed-form formula (with zero-dimension edge cases).
2. Exact agreement between local fiber pair (s + 2*Lambda_0)/2 and unified quadratic
   psi(x) = N*x + (H + r - x)*(M - x) on [a, min(H + r - b, M)],
   global Aoyagi-Watanabe minimum (MAIS-A7 Theorem 2.6), minimal-lambda locus,
   and extremal (lambda^AW, m^AW) locus.
3. Exact critical-point Hessian signature on V_{u,v} (arbitrary spectrum, repeated
   singular values, arbitrary subset S) and explicit negative-definite subspace
   phi(ker(B A A^T)).
4. Boundary classification at H = r = 1 and opposing-staircases criterion.
"""
import numpy as np


def blowup_rec(p: int, q: int, h: int):
    """Return (2*Lambda_0, m_0) from the one-step Aoyagi blow-up recursion."""
    if min(h, q) == 0:
        return (0, 1)
    d_sub, m_sub = blowup_rec(p, q - 1, h - 1)
    a_val = h * q
    b_val = p + d_sub
    if a_val < b_val:
        return (a_val, 1)
    elif a_val > b_val:
        return (b_val, m_sub)
    else:
        return (a_val, m_sub + 1)


def discrete_min(p: int, q: int, h: int):
    """Return (2*Lambda_0, m_0) from min_{0 <= t <= min(h, q)} ((h-t)(q-t) + p*t)."""
    vals = [(h - t) * (q - t) + p * t for t in range(min(h, q) + 1)]
    mn = min(vals)
    mult = sum(1 for v in vals if v == mn)
    return (mn, mult)


def closed_form_zero(p: int, q: int, h: int):
    """Return (2*Lambda_0, m_0) from the 4-case permutation-invariant closed form."""
    if h + q <= p:
        return (h * q, 1)
    elif h + p <= q:
        return (h * p, 1)
    elif p + q <= h:
        return (p * q, 1)
    else:
        odd = (p + q + h) & 1
        num = 2 * (p * q + p * h + q * h) - (p * p + q * q + h * h) + odd
        assert num % 4 == 0
        return (num // 4, 1 + odd)


def aw_thm26(M: int, N: int, H: int, r: int):
    """MAIS-A7 Theorem 2.6: returns (2*lambda^AW, m^AW) as (float/int, int) -> exact (4*lambda, m)."""
    if M + H < N + r:
        return (2 * (H * M - H * r + N * r), 1)
    elif N + H < M + r:
        return (2 * (H * N - H * r + M * r), 1)
    elif M + N < H + r:
        return (2 * M * N, 1)
    else:
        odd = (M + H + N + r) & 1
        num = 2 * (H + r) * (M + N) - (M - N) ** 2 - (H + r) ** 2 + odd
        assert num % 2 == 0
        return (num // 2, 1 + odd)


def psi(M: int, N: int, H: int, r: int, x: int) -> int:
    return N * x + (H + r - x) * (M - x)


def test_part_a_identities():
    # 1. Exhaustive check of blowup_rec == discrete_min == closed_form_zero and S_3 invariance
    count = 0
    for p in range(13):
        for q in range(13):
            for h in range(13):
                r1 = blowup_rec(p, q, h)
                r2 = discrete_min(p, q, h)
                r3 = closed_form_zero(p, q, h)
                assert r1 == r2 == r3, f"Mismatch at {(p,q,h)}: {r1}, {r2}, {r3}"
                # Check S_3 invariance
                for perm in [(p, h, q), (q, p, h), (q, h, p), (h, p, q), (h, q, p)]:
                    assert closed_form_zero(*perm) == r3
                count += 1
    print(f"[PASS] Zero-target fiber: {count} triples (p,q,h) in [0..12]^3 matched recursion, discrete min, 4-case form, and S_3 invariance.")

    # 2. Exhaustive check of unified quadratic, AW Theorem 2.6, minimal locus, and extremal locus
    fiber_configs = 0
    nonconstant_m_witnesses = 0
    for M in range(1, 8):
        for N in range(1, 8):
            for H in range(1, 8):
                for r in range(min(M, N, H) + 1):
                    fiber_configs += 1
                    # Global minimizers of psi on [r, min(H, M)]
                    xs = list(range(r, min(H, M) + 1))
                    psi_vals = [psi(M, N, H, r, x) for x in xs]
                    psi_min = min(psi_vals)
                    X_min = [x for x, v in zip(xs, psi_vals) if v == psi_min]
                    aw_4lam, aw_m = aw_thm26(M, N, H, r)
                    assert 2 * psi_min == aw_4lam and len(X_min) == aw_m, (
                        f"AW mismatch at {(M,N,H,r)}: {(2*psi_min, len(X_min))} vs {(aw_4lam, aw_m)}"
                    )

                    # Enumerate all feasible (a, b)
                    min_locus_direct = set()
                    ext_locus_direct = set()
                    min_locus_formula = set()
                    ext_locus_formula = set()
                    for a in range(r, min(M, H) + 1):
                        for b in range(r, min(N, H) + 1):
                            if a + b > H + r:
                                continue
                            p, q, h = N - b, M - a, H + r - a - b
                            s = N * M - p * q
                            d0, m0 = discrete_min(p, q, h)
                            # Check unified quadratic identity on I(a, b)
                            hi = min(H + r - b, M)
                            I_vals = [psi(M, N, H, r, x) for x in range(a, hi + 1)]
                            assert s + d0 == min(I_vals)
                            assert m0 == sum(1 for v in I_vals if v == s + d0)

                            if s + d0 == psi_min:
                                min_locus_direct.add((a, b))
                                if m0 == aw_m:
                                    ext_locus_direct.add((a, b))

                            # Formula check:
                            in_min = any(a <= x <= hi for x in X_min)
                            in_ext = all(a <= x <= hi for x in X_min)
                            if in_min:
                                min_locus_formula.add((a, b))
                            if in_ext:
                                ext_locus_formula.add((a, b))

                    assert min_locus_direct == min_locus_formula
                    assert ext_locus_direct == ext_locus_formula
                    assert (r, r) in ext_locus_direct
                    if min_locus_direct != ext_locus_direct:
                        nonconstant_m_witnesses += 1

                    # Check opposing-staircases criterion for r = 1, H > r
                    if r == 1 and H > r:
                        # 4*lambda^AW > 4  <==>  M*N >= 3
                        assert (aw_4lam > 4) == (M * N >= 3)

    print(f"[PASS] Unified fiber quadratic & minimal strata: {fiber_configs} configs (M,N,H in 1..7, r<=min) verified; {nonconstant_m_witnesses} have strictly non-constant m on minimal-lambda locus.")


def test_part_b_hessian():
    rng = np.random.default_rng(20261221)
    trials = 0
    for (M, N, H, r, repeated) in [
        (4, 5, 4, 3, False),
        (5, 4, 4, 3, True),
        (3, 3, 4, 2, True),
        (6, 5, 5, 4, True),
        (3, 4, 3, 3, False),  # boundary H = r = 3
        (2, 2, 2, 2, True),   # boundary H = r = 2, repeated singular values!
        (1, 1, 1, 1, False),  # boundary H = r = 1
    ]:
        # Build target Phi with arbitrary (possibly repeated) singular values
        U, _ = np.linalg.qr(rng.standard_normal((N, N)))
        V, _ = np.linalg.qr(rng.standard_normal((M, M)))
        if repeated and r >= 2:
            # Make all singular values equal to force ker(H_{u,v}) != 0!
            svals = np.full(r, 2.5)
        else:
            svals = np.linspace(3.0, 1.0, r)
        Phi = sum(svals[i] * np.outer(U[:, i], V[:, i]) for i in range(r))

        # Test several subsets S (including non-top-k subsets)
        subsets = [list(range(k)) for k in range(r)]
        if r >= 2:
            subsets.append([r - 1])  # non-monotone saddle!
        for S in subsets:
            k = len(S)
            # Construct a general critical point (A, B) in C_S with arbitrary extra ranks
            # A has A v_alpha = 0 for alpha not in S; B^T u_alpha = 0 for alpha not in S
            Phi_S = sum(svals[i] * np.outer(U[:, i], V[:, i]) for i in S) if k > 0 else np.zeros((N, M))
            # Pick random invertible P in GL_H
            P = rng.standard_normal((H, H))
            while abs(np.linalg.det(P)) < 0.2:
                P = rng.standard_normal((H, H))
            A_std = np.zeros((H, M))
            B_std = np.zeros((N, H))
            for idx, mode in enumerate(S):
                A_std[idx, :] = np.sqrt(svals[mode]) * V[:, mode]
                B_std[:, idx] = np.sqrt(svals[mode]) * U[:, mode]
            # Add extra rank in the orthogonal complement of discarded modes
            free_v = [j for j in range(r, M)]
            free_u = [j for j in range(r, N)]
            rem_h = H - k
            a_extra = min(len(free_v), rem_h // 2)
            b_extra = min(len(free_u), rem_h - a_extra)
            for j in range(a_extra):
                A_std[k + j, :] = rng.standard_normal() * V[:, free_v[j]]
            for j in range(b_extra):
                B_std[:, k + a_extra + j] = rng.standard_normal() * U[:, free_u[j]]

            A = P @ A_std
            B = B_std @ np.linalg.inv(P)
            # Verify criticality
            R = Phi - B @ A
            assert np.linalg.norm(B.T @ R) < 1e-10
            assert np.linalg.norm(R @ A.T) < 1e-10

            # Pick top singular triple (s, u, v) of R
            uR, sR, vhR = np.linalg.svd(R)
            s, u, v = sR[0], uR[:, 0], vhR[0, :]
            assert s > 1e-8
            assert np.linalg.norm(B.T @ u) < 1e-10
            assert np.linalg.norm(A @ v) < 1e-10

            # Exact Hessian block H_{u,v}
            H_uv = np.block([
                [B.T @ B, -s * np.eye(H)],
                [-s * np.eye(H), A @ A.T],
            ])
            eigs = np.linalg.eigvalsh(H_uv)
            n_pos = int(np.sum(eigs > 1e-8))
            n_neg = int(np.sum(eigs < -1e-8))
            n_zero = int(np.sum(np.abs(eigs) <= 1e-8))

            k_gt = sum(1 for mode in S if svals[mode] > s + 1e-8)
            k_eq = sum(1 for mode in S if abs(svals[mode] - s) <= 1e-8)
            assert n_pos == H + k_gt, f"n_pos mismatch: {n_pos} vs {H + k_gt}"
            assert n_zero == k_eq, f"n_zero mismatch: {n_zero} vs {k_eq}"
            assert n_neg == H - k_gt - k_eq, f"n_neg mismatch: {n_neg} vs {H - k_gt - k_eq}"
            assert n_pos >= H
            assert n_neg >= H - r + 1

            # Verify our explicit negative-definite subspace phi(ker(B A A^T))
            M_ker = B @ A @ A.T
            _, sM, vhM = np.linalg.svd(M_ker, full_matrices=True)
            rank_M = int(np.sum(sM > 1e-9))
            W_basis = vhM[rank_M:, :].T  # H x (H - rank_M)
            assert W_basis.shape[1] >= H - r + 1
            eps = s / (np.linalg.norm(B, 'fro') ** 2 + 1.0)
            Phi_mat = np.vstack([(A @ A.T @ W_basis) / s + eps * W_basis, W_basis])
            Q_restr = Phi_mat.T @ H_uv @ Phi_mat
            q_eigs = np.linalg.eigvalsh(Q_restr)
            assert np.all(q_eigs < -1e-12), f"Explicit subspace not neg-def: max eig {q_eigs.max()}"

            # Verify exact polynomial expansion L(A+xv^T, B+uy^T) - L(A,B)
            x = rng.standard_normal(H) * 0.3
            y = rng.standard_normal(H) * 0.3
            L0 = 0.5 * np.linalg.norm(B @ A - Phi, 'fro') ** 2
            L1 = 0.5 * np.linalg.norm((B + np.outer(u, y)) @ (A + np.outer(x, v)) - Phi, 'fro') ** 2
            exact_rhs = 0.5 * np.linalg.norm(B @ x) ** 2 + 0.5 * np.linalg.norm(A.T @ y) ** 2 - s * np.dot(x, y) + 0.5 * (np.dot(x, y) ** 2)
            assert abs((L1 - L0) - exact_rhs) < 1e-11
            trials += 1

    print(f"[PASS] Non-minimal critical point Hessian signature, ker(B A A^T) negative subspace, and exact quartic expansion verified across {trials} trials (including repeated singular values, non-monotone saddles, and H=r boundaries).")


def test_canonical_normal_form():
    rng = np.random.default_rng(42)
    for (M, N, H, r, a, b) in [(5, 4, 4, 1, 2, 2), (4, 5, 5, 2, 3, 3), (3, 3, 3, 0, 1, 1)]:
        p, q, h = N - b, M - a, H + r - a - b
        # Canonical A, B, Phi
        A0 = np.zeros((H, M))
        B0 = np.zeros((N, H))
        Phi0 = np.zeros((N, M))
        A0[:r, :r] = np.eye(r)
        A0[r:a, r:a] = np.eye(a - r)
        B0[:r, :r] = np.eye(r)
        B0[r:b, a:a + (b - r)] = np.eye(b - r)
        Phi0[:r, :r] = np.eye(r)
        assert np.allclose(B0 @ A0, Phi0)

        # Small random perturbation
        dA = 0.05 * rng.standard_normal((H, M))
        dB = 0.05 * rng.standard_normal((N, H))
        At = A0 + dA
        Bt = B0 + dB
        E = Bt @ At - Phi0

        # Step 1: T_A normalizing A_L
        A_L = At[:, :a]
        T_A = np.eye(H)
        T_A[:, :a] = A_L
        Abar = np.linalg.inv(T_A) @ At
        Bbar = Bt @ T_A
        assert np.allclose(Bbar @ Abar - Phi0, E)

        # Step 2: block extraction
        E_tl = Bbar[:b, :a] - Phi0[:b, :a]
        E_bl = Bbar[b:, :a]
        E_tr = Bbar[:b, :] @ Abar[:, a:]
        E_br = Bbar[b:, :] @ Abar[:, a:]
        assert np.allclose(E[:b, :a], E_tl)
        assert np.allclose(E[b:, :a], E_bl)
        assert np.allclose(E[:b, a:], E_tr)
        assert np.allclose(E[b:, a:], E_br)

        # Indices of columns 1 (0..r) and 3 (a..a+b-r)
        idx13 = list(range(r)) + list(range(a, a + b - r))
        idx2 = list(range(r, a))
        idx4 = list(range(a + b - r, H))
        M_B = Bbar[:b, idx13]
        B3_13 = Bbar[b:, idx13]
        B3_2 = Bbar[b:, idx2]
        BU_2 = Bbar[:b, idx2]
        B3_4 = Bbar[b:, idx4]
        BU_4 = Bbar[:b, idx4]
        A2 = Abar[idx2, a:]
        A4 = Abar[idx4, a:]

        Y = B3_4 - B3_13 @ np.linalg.inv(M_B) @ BU_4
        X = A4
        L_U = B3_13 @ np.linalg.inv(M_B) @ E_tr + B3_2 @ A2 - B3_13 @ np.linalg.inv(M_B) @ BU_2 @ A2
        assert np.allclose(E_br, Y @ X + L_U)
        # Check two-sided norm equivalence with constants 1/2 and 2
        U_sq = np.linalg.norm(E_tl, 'fro') ** 2 + np.linalg.norm(E_bl, 'fro') ** 2 + np.linalg.norm(E_tr, 'fro') ** 2
        E_sq = np.linalg.norm(E, 'fro') ** 2
        YX_sq = np.linalg.norm(Y @ X, 'fro') ** 2
        assert 0.5 * (U_sq + YX_sq) <= E_sq <= 2.0 * (U_sq + YX_sq)

    print("[PASS] Canonical block normal form identity E_br = Y X + L(U) and [1/2, 2] norm equivalence verified.")


if __name__ == "__main__":
    test_part_a_identities()
    test_part_b_hessian()
    test_canonical_normal_form()
    print("ALL CHECKS PASSED.")

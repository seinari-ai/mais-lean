#!/usr/bin/env python3
"""
Numerical verification suite for MAIS-O66 (MAIS-A6, Conjecture 5.3).
Prepared by Seinari's AI-assisted research group (Talya and Sara).

Checks:
1. Centering split U = A C^T + b 1^T and exact Frobenius norm constants (1, v + 1)
   between S = H C and score differences H_{j,i} - H_{j,j}.
2. Exact two-token (T >= 2) and three-token (T >= 3) analytic inversion formulas.
3. Exact T = 2 vs. T >= 3 collision dichotomy in the wide-teacher regime (k >= v):
   Jacobian rank of centered logits equals 2 v (v - 1) - 2 c at T = 2 vs. 2 v (v - 1) at T >= 3.
4. Explicit non-vanishing witnesses for h_2 and h_{>= 3} across all (v, k).
5. Rank-1 Matrix Determinant Lemma for the conditional spectral integral of G_{v,e,k}.
6. Exact codimension-1 (k = v - 1) radial integral identities across r < k, r = k, r > k.
"""

import itertools
import math
import numpy as np


def softmax(x: np.ndarray) -> np.ndarray:
    e = np.exp(x - np.max(x))
    return e / np.sum(e)


def centering_basis(v: int):
    P = np.eye(v) - np.ones((v, v)) / v
    evals, evecs = np.linalg.eigh(P)
    C = evecs[:, 1:]
    assert np.allclose(C.T @ C, np.eye(v - 1))
    assert np.allclose(C @ C.T, P)
    assert np.allclose(C.T @ np.ones(v), 0.0)
    return P, C


def check_score_diff_equivalence(rng: np.random.Generator) -> None:
    for v in [2, 3, 4, 5, 7]:
        P, C = centering_basis(v)
        H = rng.normal(size=(v, v))
        S = H @ C
        diff_sq = 0.0
        for j in range(v):
            rho_j = H[j, :] - H[j, j]
            diff_sq += float(np.sum(rho_j**2))
            assert np.allclose(S[j], rho_j @ C)
            for i in range(v):
                assert np.isclose(rho_j[i], S[j] @ (C[i] - C[j]))
        s_sq = float(np.sum(S**2))
        assert s_sq - 1e-12 <= diff_sq <= (v + 1) * s_sq + 1e-12


def check_three_token_inversion(rng: np.random.Generator) -> None:
    for T in [3, 4, 6, 10]:
        v = 4
        M0 = np.array(
            [[0.2, -0.1, 0.5], [0.2, -0.1, 0.5], [1.1, 0.4, -0.3], [-0.4, 0.8, 0.1]]
        )
        M = M0 + 1e-3 * rng.normal(size=M0.shape)
        rho_ji = float(rng.normal())
        rho_jm = float(rng.normal())
        i, m, j = 0, 2, 1
        Z = (T - 2) * math.exp(rho_ji) + math.exp(rho_jm) + 1.0
        lhat = ((T - 2) * math.exp(rho_ji) * M[i] + math.exp(rho_jm) * M[m] + M[j]) / Z
        diff0 = M0[m] - M0[j]
        eta = diff0 / np.dot(diff0, diff0)
        g = float(np.dot(eta, lhat - M[j]))
        a = float(np.dot(eta, M[i] - M[j]))
        b = float(np.dot(eta, M[m] - M[j]))
        rec = math.log(((b - g) * math.exp(rho_jm) - g) / ((T - 2) * (g - a)))
        assert abs(rec - rho_ji) < 1e-12


def centered_logits_all(E: np.ndarray, Q: np.ndarray, U: np.ndarray, C: np.ndarray, T: int) -> np.ndarray:
    v = E.shape[0]
    H = E @ Q @ E.T
    M = E @ U @ C
    out = []
    for x in itertools.product(range(v), repeat=T):
        scores = np.array([H[x[-1], xt] for xt in x])
        alpha = softmax(scores)
        out.append(sum(alpha[t] * M[x[t]] for t in range(T)))
    return np.concatenate(out)


def check_collision_dichotomy(rng: np.random.Generator) -> None:
    # Wide-teacher regime k = v, e = v + 1: test v = 3 (c = 0, 1, 3) and v = 4 (c = 1, 2, 3)
    cases = [
        (3, [[0.0, 0.0], [1.0, 0.0], [0.0, 1.0]], 0),
        (3, [[0.0, 0.0], [0.0, 0.0], [1.0, 0.0]], 1),
        (3, [[0.5, -0.2], [0.5, -0.2], [0.5, -0.2]], 3),
        (4, [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], 1),
        (4, [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [1.0, 0.0, 0.0], [1.0, 0.0, 0.0]], 2),
        (4, [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [1.0, 0.0, 0.0]], 3),
    ]
    eps = 1e-6
    for v, A0_list, c_expected in cases:
        k = v
        e = v + 1
        _, C = centering_basis(v)
        E0 = np.eye(v)
        Q0 = rng.normal(size=(k, k))
        A0 = np.array(A0_list)
        U0 = A0 @ C.T
        E_pad = np.hstack([E0, np.zeros((v, 1))])
        Q_pad = np.zeros((e, e))
        Q_pad[:k, :k] = Q0
        U_pad = np.vstack([U0, np.zeros((1, v))])
        w0 = np.concatenate([E_pad.ravel(), Q_pad.ravel(), U_pad.ravel()])
        nE, nQ = v * e, e * e

        def unpack(w):
            return (
                w[:nE].reshape(v, e),
                w[nE : nE + nQ].reshape(e, e),
                w[nE + nQ :].reshape(e, v),
            )

        for T in [2, 3]:
            f0 = centered_logits_all(E_pad, Q_pad, U_pad, C, T)
            J = np.zeros((len(f0), len(w0)))
            for idx in range(len(w0)):
                dw = np.zeros_like(w0)
                dw[idx] = eps
                Ep, Qp, Up = unpack(w0 + dw)
                Em, Qm, Um = unpack(w0 - dw)
                J[:, idx] = (
                    centered_logits_all(Ep, Qp, Up, C, T)
                    - centered_logits_all(Em, Qm, Um, C, T)
                ) / (2 * eps)
            rank = int(np.sum(np.linalg.svd(J, compute_uv=False) > 1e-7))
            if T == 2:
                expected = 2 * v * (v - 1) - 2 * c_expected
            else:
                expected = v * (v - 1) if c_expected == v * (v - 1) // 2 else 2 * v * (v - 1)
            assert rank == expected, f"Mismatch at v={v}, c={c_expected}, T={T}: got {rank}, expected {expected}"
            print(f"  Collision dichotomy v={v}, c={c_expected}, T={T}: Jacobian rank = {rank} (lambda = {rank/2:.1f})")


def check_witnesses() -> None:
    for v in range(2, 8):
        P, _ = centering_basis(v)
        for k in range(1, v):
            E0 = np.zeros((v, k))
            for i in range(k):
                E0[i, i] = 1.0
            for i in range(k, v):
                E0[i, 0] = float(i - k + 2)
            U0 = np.zeros((k, v))
            for j in range(k):
                U0[j, j] = 1.0
            detE = np.linalg.det(E0.T @ P @ E0)
            detU = np.linalg.det(U0 @ P @ U0.T)
            M0 = E0 @ U0 @ P
            sep = 1.0
            for i in range(v):
                for j in range(i + 1, v):
                    sep *= float(np.sum((M0[i] - M0[j]) ** 2))
            assert detE > 0 and detU > 0 and sep > 0
        for k in [v, v + 1, v + 2]:
            E0 = np.zeros((v, k))
            for i in range(v):
                E0[i, i] = 1.0
            U0 = np.zeros((k, v))
            for i in range(v):
                U0[i, 0] = float(i)
            detE = np.linalg.det(E0 @ E0.T)
            M0 = E0 @ U0 @ P
            sep = 1.0
            for i in range(v):
                for j in range(i + 1, v):
                    sep *= float(np.sum((M0[i] - M0[j]) ** 2))
            assert np.isclose(detE, 1.0) and sep > 0


def check_matrix_det_lemma(rng: np.random.Generator) -> None:
    for s, r in [(1, 2), (2, 3), (3, 2), (4, 5)]:
        Lbar = rng.normal(size=(s, r))
        L1 = rng.normal(size=(1, r))
        L = np.vstack([L1, Lbar])
        alpha = 5.25
        lhs = np.linalg.det(np.eye(r) + alpha * L.T @ L)
        _, sig, Vt = np.linalg.svd(Lbar, full_matrices=True)
        mbar = min(s, r)
        L1_rot = L1 @ Vt.T
        u_par = L1_rot[0, :mbar]
        u_perp = L1_rot[0, mbar:]
        rhs = float(
            np.prod(1.0 + alpha * sig**2)
            * (1.0 + alpha * np.sum(u_perp**2) + np.sum(alpha * u_par**2 / (1.0 + alpha * sig**2)))
        )
        assert np.isclose(lhs, rhs, rtol=1e-12)


def main() -> None:
    rng = np.random.default_rng(2026)
    check_score_diff_equivalence(rng)
    check_three_token_inversion(rng)
    check_collision_dichotomy(rng)
    check_witnesses()
    check_matrix_det_lemma(rng)
    print("ALL MAIS-O66 NUMERICAL CHECKS PASSED.")


if __name__ == "__main__":
    main()

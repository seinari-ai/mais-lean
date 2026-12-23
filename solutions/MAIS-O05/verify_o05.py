#!/usr/bin/env python3
"""Finite checks for MAIS-O5: F8 conjugators, S5 subgroup certificates,
S3 Gaussian-limit samples and short Euler integrations of the square flow.
"""

import itertools
import math
import numpy as np


def build_Sn(n):
    perms = list(itertools.permutations(range(n)))
    idx = {p: i for i, p in enumerate(perms)}
    g = len(perms)
    mul = np.empty((g, g), dtype=np.int32)
    for i, p in enumerate(perms):
        for j, q in enumerate(perms):
            mul[i, j] = idx[tuple(q[p[k]] for k in range(n))]
    inv = np.array([int(np.where(mul[i] == 0)[0][0]) for i in range(g)], dtype=np.int32)
    return perms, mul, inv


def is_even_perm(p):
    n = len(p)
    return sum(1 for a in range(n) for b in range(a + 1, n) if p[a] > p[b]) % 2 == 0


def characters_S5(p):
    s = 1 if is_even_perm(p) else -1
    f = sum(i == j for i, j in enumerate(p))
    t = sum(i < j and p[j] == i for i, j in enumerate(p))
    v = f - 1
    a = math.comb(f, 2) + t - f
    d = (v*v - (f + 2*t - 1)) // 2
    return 1, s, v, v*s, a, a*s, d


def verify_sl2_f8_conjugacy():
    """Verify every element of SL_2(F_8) is conjugate in SL_2(F_8) to its inverse."""
    # F_8 = F_2[x] / (x^3 + x + 1)
    def mul8(a, b):
        res = 0
        for i in range(3):
            if (b >> i) & 1:
                res ^= (a << i)
        for i in range(4, 2, -1):
            if (res >> i) & 1:
                res ^= (0b1011 << (i - 3))
        return res

    sq_root = {mul8(x, x): x for x in range(8)}
    inv8 = {x: next(y for y in range(1, 8) if mul8(x, y) == 1) for x in range(1, 8)}

    def mat_mul(A, B):
        return (
            mul8(A[0], B[0]) ^ mul8(A[1], B[2]),
            mul8(A[0], B[1]) ^ mul8(A[1], B[3]),
            mul8(A[2], B[0]) ^ mul8(A[3], B[2]),
            mul8(A[2], B[1]) ^ mul8(A[3], B[3]),
        )

    def det(A):
        return mul8(A[0], A[3]) ^ mul8(A[1], A[2])

    elems = [
        (a, b, c, d)
        for a in range(8) for b in range(8) for c in range(8) for d in range(8)
        if det((a, b, c, d)) == 1
    ]
    assert len(elems) == 8 * 7 * 9, f"Expected 504 elements, got {len(elems)}"
    for A in elems:
        a, b, c, d = A
        Ainv = (d, b, c, a)
        if b == 0 and c == 0:
            P = (0, 1, 1, 0)
        elif b == 0 and c != 0:
            if a == d:
                P = (1, 0, 0, 1)
            else:
                t = mul8(c, inv8[a ^ d])
                P = (t, 1, 1 ^ mul8(t, t), t)
        elif b != 0 and c == 0:
            if a == d:
                P = (1, 0, 0, 1)
            else:
                t = mul8(b, inv8[a ^ d])
                P = (t, 1 ^ mul8(t, t), 1, t)
        else:
            y = sq_root[mul8(b, inv8[c])]
            P = (0, y, inv8[y], 0)
        assert det(P) == 1
        assert mat_mul(P, A) == mat_mul(Ainv, P)
    print(f"[PASS] SL_2(F_8): all {len(elems)} elements explicitly conjugate to their inverses")


def verify_subgroup_attractors():
    perms5, mul5, _ = build_Sn(5)
    g = len(perms5)
    labels = ('s', 'v', 'vs', 'a', 'as', 'd')
    chars = np.array([characters_S5(p) for p in perms5], dtype=np.int64)
    assert np.array_equal(chars.T @ chars, g * np.eye(7, dtype=np.int64))
    assert np.sum(chars[0] ** 2) == g
    subgroups = [
        ("A5",     {i for i, p in enumerate(perms5) if is_even_perm(p)}),
        ("S4",     {i for i, p in enumerate(perms5) if p[4] == 4}),
        ("F20",    {i for i, p in enumerate(perms5) if any(all(p[a] == (s * a + t) % 5 for a in range(5)) for s in [1, 2, 3, 4] for t in range(5))}),
        ("A4",     {i for i, p in enumerate(perms5) if p[4] == 4 and is_even_perm(p)}),
        ("S3xS2",  {i for i, p in enumerate(perms5) if set(p[:3]) == {0, 1, 2}}),
        ("D10",    {i for i, p in enumerate(perms5) if any(all(p[a] == (s * a + t) % 5 for a in range(5)) for s in [1, 4] for t in range(5))}),
        ("S3",     {i for i, p in enumerate(perms5) if p[3] == 3 and p[4] == 4}),
        ("{e}",    {0}),
    ]
    distinct_sets = set()
    above_cutoff = 0
    max_residual = 0.0
    for name, H in subgroups:
        h = len(H)
        k = g // h
        assert g == h * k and 0 in H
        assert all(mul5[i, j] in H for i in H for j in H)
        Hvec = np.array([1.0 if i in H else 0.0 for i in range(g)])
        alpha = 1.0 / (2.0 * math.sqrt(g))
        gamma = k / math.sqrt(2.0 * g * (k - 1))
        u = alpha * (2.0 * Hvec - 1.0)
        v = alpha * (2.0 * Hvec - 1.0)
        w = gamma * (Hvec - 1.0 / k)
        pre = u[:, None] + v[None, :]
        q_val = np.sum(np.maximum(pre, 0.0) * w[mul5]) / (g ** 2)
        q_exact = math.sqrt(k - 1) / (math.sqrt(2.0) * g * k ** 2)
        assert abs(q_val - q_exact) < 1e-15
        # Verify Clarke stationarity with s = (k-1)/k
        s = (k - 1.0) / k
        gate = np.where(pre > 1e-12, 1.0, np.where(pre < -1e-12, 0.0, s))
        grad_u = np.sum(gate * w[mul5], axis=1) / (g ** 2)
        grad_v = np.sum(gate * w[mul5], axis=0) / (g ** 2)
        counts = np.bincount(mul5.ravel(), weights=np.maximum(pre, 0).ravel())
        grad_w = (counts - counts.mean()) / (g ** 2)
        residual = max(float(np.max(np.abs(grad - 2*q_val*param)))
                       for grad, param in [(grad_u, u), (grad_v, v), (grad_w, w)])
        assert residual < 1e-15
        max_residual = max(max_residual, residual)
        sums = chars[list(H), 1:].sum(axis=0)
        assert np.all(sums >= 0) and np.all(sums % h == 0)
        mult = sums // h
        assert 1 + int(mult @ chars[0, 1:]) == k
        key_tuple = tuple(label for label, n in zip(labels, mult) if n)
        distinct_sets.add(key_tuple)
        smallest = int(mult[mult > 0].min())
        above_cutoff += (200*smallest)**2 > k*k*(k-1)
        min_b = smallest / (k * math.sqrt(k-1))
        print(f"  S_5 H={name:6s} (k={k:3d}): q_H={q_exact:.6e}, S(H)={list(key_tuple)}, min_b={min_b:.5f}")
    assert above_cutoff == 7
    print(f"[PASS] {above_cutoff} rows above 1/200; max stationarity residual {max_residual:.3e}")
    assert len(distinct_sets) == len(subgroups)
    print(f"[PASS] S_5 Subgroup-Coset Attractors: {len(distinct_sets)} distinct nonempty key sets certified (+ empty set = {len(distinct_sets)+1})")


def verify_clt_and_finite_flow():
    """Sample the S_3 limiting law and measure finite-width parameter drift in the detector."""
    rng = np.random.default_rng(20261221)
    # Unit character tensors for the finite flow.
    perms3, mul3, inv3 = build_Sn(3)
    chi_sgn = np.array([1.0 if is_even_perm(p) else -1.0 for p in perms3])
    chi_std = np.array([sum(1 for k in range(3) if p[k] == k) - 1.0 for p in perms3])
    abc = mul3[mul3[:, :, None], inv3]
    psi_sgn, psi_std = chi_sgn[abc], chi_std[abc]
    psi_sgn /= np.linalg.norm(psi_sgn)
    psi_std /= np.linalg.norm(psi_std)

    N = 200_000
    Z1 = rng.standard_normal(N)
    Z2 = rng.standard_normal(N)
    W = rng.chisquare(123, size=N) + 4.0 * rng.chisquare(50, size=N) + 43.0 * rng.chisquare(5, size=N)
    den = Z1 ** 2 + Z2 ** 2 + W
    b_sgn2 = Z1 ** 2 / den
    b_std2 = Z2 ** 2 / den
    eps = 0.005
    p_empty = np.mean((b_sgn2 < eps ** 2) & (b_std2 < eps ** 2))
    p_sgn = np.mean((b_sgn2 >= eps ** 2) & (b_std2 < eps ** 2))
    p_std = np.mean((b_sgn2 < eps ** 2) & (b_std2 >= eps ** 2))
    p_both = np.mean((b_sgn2 >= eps ** 2) & (b_std2 >= eps ** 2))
    print(f"[SAMPLE] S_3 CLT (N={N}, eps=0.005): empty={p_empty:.5f}, sgn={p_sgn:.5f}, std={p_std:.5f}, both={p_both:.5f}")
    assert abs(p_sgn - p_std) < 0.003

    # Forward Euler integration of exact quadratic gradient flow on S_3 (m=20, lam=1.0, tau=0.05) vs Phi_lam(theta_0) ~ theta_0
    m, lam, tau = 20, 1.0, 0.05
    max_diff = 0.0
    for seed in range(5):
        r = np.random.default_rng(1000 + seed)
        u = r.normal(0.0, tau, size=(m, 6))
        v = r.normal(0.0, tau, size=(m, 6))
        w = r.normal(0.0, tau, size=(m, 6))
        def get_b(u_, v_, w_):
            H = (u_[:, :, None] + v_[:, None, :]) ** 2
            wc = w_ - w_.mean(axis=1, keepdims=True)
            F = np.tensordot(H, wc, axes=([0], [0]))
            nrm = np.linalg.norm(F)
            return abs(np.sum(F * psi_sgn)) / nrm, abs(np.sum(F * psi_std)) / nrm
        b0 = get_b(u, v, w)
        dt = 0.02
        for _ in range(250):  # T = 5.0
            pre = u[:, :, None] + v[:, None, :]
            H = pre ** 2
            F = np.tensordot(H, w, axes=([0], [0]))
            F_shift = F - F.max(axis=2, keepdims=True)
            P = np.exp(F_shift)
            P /= P.sum(axis=2, keepdims=True)
            P[np.arange(6)[:, None], np.arange(6)[None, :], mul3] -= 1.0
            dF = P / 36.0
            # Gradients
            dw = np.tensordot(H, dF, axes=([1, 2], [0, 1])) + 2.0 * lam * w
            dH = np.einsum("abc,mc->mab", dF, w)
            du = np.sum(2.0 * pre * dH, axis=2) + 2.0 * lam * u
            dv = np.sum(2.0 * pre * dH, axis=1) + 2.0 * lam * v
            u -= dt * du
            v -= dt * dv
            w -= dt * dw
        bT = get_b(u, v, w)
        max_diff = max(max_diff, abs(bT[0] - b0[0]), abs(bT[1] - b0[1]))
    print(f"[MEASURE] S_3 Euler flow (m={m}, lam={lam}, tau={tau}): max |b(T)-b(0)| = {max_diff:.5e}")


if __name__ == "__main__":
    verify_sl2_f8_conjugacy()
    verify_subgroup_attractors()
    verify_clt_and_finite_flow()
    print("ALL VERIFICATION CHECKS PASSED.")

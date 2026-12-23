#!/usr/bin/env python3
"""Finite checks on S3 and Q8 for the MAIS-O53 manuscript.

Run with Python 3, NumPy and SciPy. The integration here tests invariants over
a finite time interval. The clock and multiplicity limits are manuscript proofs.
"""

import math
import numpy as np
from scipy.stats import beta as beta_dist


def build_s3():
    perms = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    idx = {p: i for i, p in enumerate(perms)}
    mul = np.zeros((6, 6), dtype=int)
    for a in range(6):
        for b in range(6):
            pa, pb = perms[a], perms[b]
            mul[a, b] = idx[tuple(pb[pa[k]] for k in range(3))]
    sgn = np.array([1.0, -1.0, -1.0, 1.0, 1.0, -1.0])
    sgn /= np.linalg.norm(sgn)
    return mul, sgn


def build_q8():
    # Elements: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    # Represent each element as (sign in {1,-1}, unit in {0:1,1:i,2:j,3:k})
    elems = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    idx = {e: t for t, e in enumerate(elems)}
    unit_mul = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    mul = np.zeros((8, 8), dtype=int)
    for a, (sa, ua) in enumerate(elems):
        for b, (sb, ub) in enumerate(elems):
            su, uu = unit_mul[(ua, ub)]
            mul[a, b] = idx[(sa * sb * su, uu)]
    return mul


def loss_and_grad(U, V, W, mul):
    n = mul.shape[0]
    pre = U[:, :, None] + V[:, None, :]
    act = pre * pre
    logits = np.einsum("mab,mc->abc", act, W)
    logits_shift = logits - logits.max(axis=2, keepdims=True)
    exp_l = np.exp(logits_shift)
    probs = exp_l / exp_l.sum(axis=2, keepdims=True)
    a_idx, b_idx = np.meshgrid(np.arange(n), np.arange(n), indexing="ij")
    loss = float(np.mean(np.log(exp_l.sum(axis=2)) - logits_shift[a_idx, b_idx, mul]))
    dL = probs.copy()
    dL[a_idx, b_idx, mul] -= 1.0
    dL /= float(n * n)
    gW = np.einsum("mab,abc->mc", act, dL)
    dact = np.einsum("abc,mc->mab", dL, W)
    dpre = 2.0 * pre * dact
    gU = dpre.sum(axis=2)
    gV = dpre.sum(axis=1)
    return loss, gU, gV, gW


def rk4_step(U, V, W, dt, mul):
    _, gU1, gV1, gW1 = loss_and_grad(U, V, W, mul)
    _, gU2, gV2, gW2 = loss_and_grad(U - 0.5 * dt * gU1, V - 0.5 * dt * gV1, W - 0.5 * dt * gW1, mul)
    _, gU3, gV3, gW3 = loss_and_grad(U - 0.5 * dt * gU2, V - 0.5 * dt * gV2, W - 0.5 * dt * gW2, mul)
    _, gU4, gV4, gW4 = loss_and_grad(U - dt * gU3, V - dt * gV3, W - dt * gW3, mul)
    Un = U - (dt / 6.0) * (gU1 + 2 * gU2 + 2 * gU3 + gU4)
    Vn = V - (dt / 6.0) * (gV1 + 2 * gV2 + 2 * gV3 + gV4)
    Wn = W - (dt / 6.0) * (gW1 + 2 * gW2 + 2 * gW3 + gW4)
    return Un, Vn, Wn


def check_conservation_laws():
    rng = np.random.default_rng(123)
    for name, mul in [("S3", build_s3()[0]), ("Q8", build_q8())]:
        n = mul.shape[0]
        m = 12
        U = rng.normal(0, 0.7, (m, n))
        V = rng.normal(0, 0.7, (m, n))
        W = rng.normal(0, 0.7, (m, n))
        wbar0 = W.mean(axis=1)
        uvdiff0 = U.mean(axis=1) - V.mean(axis=1)
        bal0 = (U**2 + V**2 - 2 * W**2).sum(axis=1)
        _, gU0, gV0, gW0 = loss_and_grad(U, V, W, mul)
        dbal0 = float(np.max(np.abs((U * gU0 + V * gV0 - 2 * W * gW0).sum(axis=1))))
        for _ in range(250):
            U, V, W = rk4_step(U, V, W, 0.002, mul)
        err_w = float(np.max(np.abs(W.mean(axis=1) - wbar0)))
        err_uv = float(np.max(np.abs((U.mean(axis=1) - V.mean(axis=1)) - uvdiff0)))
        err_bal = float(np.max(np.abs((U**2 + V**2 - 2 * W**2).sum(axis=1) - bal0)))
        print(
            f"[Conservation {name}] |d/dt bal|={dbal0:.2e}, "
            f"RK4 err(wbar)={err_w:.2e}, err(ubar-vbar)={err_uv:.2e}, err(balance)={err_bal:.2e}"
        )
        assert dbal0 < 1e-14 and err_w < 1e-13 and err_uv < 1e-13 and err_bal < 1e-11


def check_width_one():
    rng = np.random.default_rng(456)
    for name, mul in [("S3", build_s3()[0]), ("Q8", build_q8())]:
        n = mul.shape[0]
        bound = ((n - 1) / n) * math.log(2.0)
        min_loss = min(
            loss_and_grad(rng.normal(0, 3.0, (1, n)), rng.normal(0, 3.0, (1, n)), rng.normal(0, 3.0, (1, n)), mul)[0]
            for _ in range(500)
        )
        print(f"[Width-1 {name}] min observed loss = {min_loss:.6f} >= exact lower bound {bound:.6f}")
        assert min_loss >= bound - 1e-12

def check_uniform_control():
    # Write each cubic as (l.x)^2 (t.x) on disjoint input/output coordinates.
    # Wick's formula gives E[grad(mu_k).grad(mu_j)] = (4 + 6(l_k.l_j)^2)(t_k.t_j).
    for name, mul in [("S3", build_s3()[0]), ("Q8", build_q8())]:
        n = len(mul)
        a, b, c = np.where(mul[:, :, None] != np.arange(n))
        s = (a[:, None] == a).astype(int) + (b[:, None] == b)
        t = np.eye(n, dtype=int)[mul[a, b]] - np.eye(n, dtype=int)[c]
        gram = (4 + 6 * s**2) * (t @ t.T)
        # G h_0 = 6 c_G 1; |I| = n^2 (n-1), c_G = 2/(n(n-1)).
        assert np.all(gram.sum(axis=1) == 12 * n)
        print(f"[Uniform control {name}] {len(a)} Gram row sums = {12*n}")


def check_s3_initial_census():
    _, sign = build_s3()
    rng = np.random.default_rng(2026)
    x = rng.standard_normal((100000, 3, 6))
    x -= x.mean(axis=2, keepdims=True)
    share = ((x @ sign) ** 2).sum(axis=1) / (x**2).sum(axis=(1, 2))
    for delta in [0.125, 0.25, 0.375]:
        q_sign = beta_dist.sf(1 - delta, 1.5, 6.0)
        q_std = beta_dist.sf(1 - delta, 6.0, 1.5)
        exact = np.array([q_sign, q_std, 1 - q_sign - q_std])
        sign_count = (share >= 1 - delta).sum()
        std_count = (share <= delta).sum()
        counts = np.array([sign_count, std_count, len(x) - sign_count - std_count])
        deviation = abs(counts - len(x) * exact)
        assert np.all(deviation <= 6 * np.sqrt(len(x) * exact * (1 - exact)) + 1)
        print(f"[S3 initial, delta={delta}] sign, standard, mixed: beta={exact}; sample={counts/len(x)}")


if __name__ == "__main__":
    check_conservation_laws()
    check_width_one()
    check_uniform_control()
    check_s3_initial_census()

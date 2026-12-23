#!/usr/bin/env python3
"""Exact finite algebra and a numerical singular-value check for MAIS-O68.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""

from itertools import combinations_with_replacement
from fractions import Fraction
from sympy import Matrix
from pathlib import Path
import re
import numpy as np


def solve_generic_pair(v, k, r):
    """All cell vertices are among these candidates in units of 1/24."""
    p = v - k
    s = min(p, r)
    opt = None
    pts = []
    for t in [0, 3, 4, 6, 12]:
        C = sorted({0, 6, 12, t, 2 * t, 12 - t, 12 - 2 * t} & set(range(13)))
        for x in combinations_with_replacement(C, s):
            if x[0] > t:
                continue
            val = (
                24 * k * v
                - 12 * v
                + 12 * s * (k + v)
                + sum((r - 2 * k + 1 - 2 * i) * xi for i, xi in enumerate(x, 1))
                + sum(max(0, 12 - a - b) for a in x for b in x)
                + (v - 1) * t
                + k
                * sum(max(0, a - t) + max(0, a - 2 * t) for a in x + (12,) * (p - s))
            )
            if opt is None or val < opt:
                opt = val
                pts = []
            if val == opt:
                pts.append(x + (t, 1))
    return Fraction(opt, 24), Matrix(pts).rank()


def check_tables():
    count = 0
    for line in Path(__file__).with_name("PROOF_NOTE.md").read_text().splitlines():
        if not line.startswith("| $(") or "1:(" not in line:
            continue
        v, k = map(int, re.match(r"^\| \$\((\d+), (\d+)\)", line).groups())
        rows = re.findall(r"(\d+):\(([^,]+),(\d+)\)", line)
        for index, (r, q, m) in enumerate(rows, 1):
            assert int(r) == index
            q = re.sub(r"\\frac\{(\d+)\}\{(\d+)\}", r"\1/\2", q)
            result = solve_generic_pair(v, k, index)
            assert result == (Fraction(q), int(m)), (v, k, index, result, q, m)
            count += 1
    assert count == 95
    print(f"[PASS] Exact objective and augmented rank for {count} table entries.")


def check_psi_exact():
    for v in range(1, 11):
        for e in range(1, 11):
            s, M = sorted((v, e))
            r = max(0, min(s, (M - 2 * s + 1) // 2))
            m = s - r

            def weight(i, j):
                if min(i, j) <= r:
                    return Fraction(1)
                cut = i + j - 2 * r - (m + 1)
                return Fraction(M - s - 3 * r, 3 * m) + Fraction(
                    2 if cut < 0 else 1 if cut == 0 else 0, 3
                )

            x = [Fraction(i > r, 6) for i in range(1, s + 1)]
            primal = dual = 0
            for i, u in enumerate(x, 1):
                row = 0
                primal += (M + s + 1 - 2 * i) * u
                for j, z in enumerate(x, 1):
                    w = weight(i, j)
                    assert 0 <= w <= 1 and w == weight(j, i)
                    row += w
                    primal += max(0, Fraction(1, 2) - u - 2 * z)
                assert row <= v and 3 * row <= M + s + 1 - 2 * i
                dual += row / 2
            assert primal == dual == Fraction((v - r) * (e - r) + 3 * s * r, 6)
    print("[PASS] Exact pivot primal, dual weights and slopes for 100 pairs.")


def check_multiscale_counterexample_6_3():
    """Verify full-spark singular values 1, tau, tau^2 at (v, k) = (6, 3)."""
    rng = np.random.default_rng(68)
    E0 = rng.standard_normal((6, 3))
    Q, _ = np.linalg.qr(E0, mode="complete")
    L = Q[:, 3:]
    for tau in (1e-2, 1e-3, 1e-4):
        th = np.array([1.0, tau, tau**2, 0.0, 0.0, 0.0])
        th = th - th.mean()
        th = th / np.linalg.norm(th)
        M1 = L.T @ (th[:, None] * E0)
        sv = np.linalg.svd(M1, compute_uv=False)
        assert 0.05 < sv[0] < 5.0
        assert 0.05 < sv[1] / tau < 20.0
        assert 0.05 < sv[2] / (tau**2) < 20.0
    print(
        "[PASS] Verified (v, k) = (6, 3) multi-scale singular values (1, tau, tau^2)."
    )


def check_global_joint_layercake():
    """Verify global pointwise joint (M1, M2) layer-cake inequality for all p, k <= 8."""
    count = 0
    for p in range(1, 9):
        for k in range(1, 9):
            v = p + k
            d1 = min(p, k)
            for r1 in range(1, d1 + 1):
                for r2 in range(0, min(p - r1, r1) + 1):
                    if r1 == d1 and r2 == min(p - d1, d1):
                        c = 0
                    elif r1 < d1:
                        c = min(
                            (p - r1) * (k - r1) + (p - r1 - r2) * (r1 - r2), v - 1 - r1
                        )
                    else:
                        c = min((p - k - r2) * (k - r2), v - 2 - r2)
                    for m1 in range(0, p - r1 + 1):
                        for m2 in range(0, min(m1, p - r1 - r2) + 1):
                            assert c + m1 * r1 + m2 * r2 >= min(v - 1, k * (m1 + m2))
                            count += 1
    print(f"[PASS] Verified auxiliary integer inequality across {count} states.")


def check_narrow_gaps():
    """Integer arithmetic in units of 1/(6e), before perturbing weights."""
    count = 0
    for e in range(2, 21):
        for v in range(2 * e + 1, 4 * e + 1):
            cap = min(v, 3 * e)
            w = [e * cap + (3 * e - cap) * (e + 1 - 2 * i) for i in range(1, e + 1)]
            p = [
                4 * w[i - 1] + 6 * e * (2 * i - e - 1 + max(0, v - 3 * e))
                for i in range(1, e + 1)
            ]
            assert e * 6 * e < p[0] <= p[-1] < v * 6 * e
            for r in range(1, e):
                alpha = max(sum(p[e - m :]) - 6 * e * m * r for m in range(e - r + 1))
                gap = 6 * e * (e - r) * (v - r) - alpha
                for s in range(e - r + 1):
                    strip = min(r, s) * (v - e + s)
                    assert gap > max(0, 2 * sum(w[:s]) - 6 * e * strip), (e, v, r, s)
                    count += 1
    print(f"[PASS] Exact unperturbed angular gap arithmetic for {count} states.")


if __name__ == "__main__":
    check_psi_exact()
    check_multiscale_counterexample_6_3()
    check_global_joint_layercake()
    check_narrow_gaps()
    check_tables()
    print("ALL MAIS-O68 VERIFICATIONS PASSED.")

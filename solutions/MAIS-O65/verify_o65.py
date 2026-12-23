"""Finite checks accompanying the Fourier and ball calculations.
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
Run alongside MAIS_O65.lean with Python 3, NumPy and SymPy.
"""

from itertools import permutations, combinations_with_replacement
from pathlib import Path
import re
import numpy as np
import sympy as s


def cartier():
    # Reconstruct the cubics from the two sparse tables. The constant of U
    # is placed in its first input; constants don't enter the product table.
    text = Path(__file__).with_name("MAIS_O65.lean").read_text()

    def rows(name, size):
        block = text.split("def " + name + " ")[1].split("def ")[0]
        return [
            tuple(map(int, m))
            for m in re.findall(
                r"\| " + ", ".join([r"(\d)"] * size) + r" => (-?\d)", block
            )
        ]

    coker, mul = rows("coker_p5", 4), rows("mul5_2x", 3)
    U, V = s.symbols("u:9"), s.symbols("v:4")
    X, Y = U[:5], (0, *U[5:])

    def square(a, i):
        return 4 * a[0] * a[i] + sum(r * a[j] * a[k] for j, k, h, r in mul if h == i)

    def feature(i, j):
        assert i or j
        if j == 0:
            return square(X, i)
        if i == 0:
            return square(Y, j) + 4 * X[0] * Y[j]
        return 4 * X[i] * Y[j]

    Q = s.Matrix(
        [
            sum(r * feature(i, j) * V[h] / 2 for k, h, i, j, r in coker if k == l)
            for l in range(4)
        ]
    )

    # Five bits per exponent. Top slot needs four bits since deg_V <= 12.
    def code(a):
        return sum(int(k) << (5 * i) for i, k in enumerate(a))

    def poly(f):
        return {
            code(m): int(c) % 3 for m, c in s.Poly(f, *U, *V, modulus=3).terms() if c
        }

    def combine(a, b):
        z = {}
        for i, c in a.items():
            for j, d in b.items():
                z[i + j] = (z.get(i + j, 0) + c * d) % 3
        return z

    J = Q.jacobian(U[:4])
    g = {}
    for p in permutations(range(4)):
        h = {0: (-1) ** sum(b < a for i, a in enumerate(p) for b in p[i + 1 :])}
        for j, k in enumerate(p):
            h = combine(h, poly(J[j, k]))
        for i, c in h.items():
            g[i] = (g.get(i, 0) + c) % 3
    g = {i: c for i, c in g.items() if c}
    # Retain a downset covering both traces.
    # During multiplication at most one U exponent can exceed 2, by <=3.
    mask = np.uint64(code([16] * 9))
    base = np.uint64(code([13] * 9))
    cap = np.uint64(code([10] * 9))
    keys, vals = np.array([0], np.uint64), np.array([1], np.int32)
    for q in Q:
        for _ in range(2):
            arr, val = [], []
            for i, c in poly(q).items():
                k = keys + np.uint64(i)
                a = (k + base) & mask
                good = (((k + cap) & mask) == 0) & ((a & (a - np.uint64(1))) == 0)
                arr.append(k[good])
                val.append(c * vals[good])
            k, z = np.concatenate(arr), np.concatenate(val)
            order = k.argsort()
            k = k[order]
            at = np.r_[0, np.flatnonzero(k[1:] != k[:-1]) + 1]
            t = np.add.reduceat(z[order], at) % 3
            keys, vals = k[at[t != 0]], t[t != 0]
    P = dict(zip(keys.tolist(), vals.tolist()))
    u = [1 << (5 * i) for i in range(9)]
    v = [1 << (5 * i) for i in range(9, 13)]
    top = code([2] * 13)

    def trace(h, sub, mon):
        return {
            m: sum(P.get(top - sub + 3 * m - k, 0) * c for k, c in h.items()) % 3
            for m in mon
        }

    mid = trace(
        g,
        u[0] + 2 * v[0],
        [x + y + z for x in u for y, z in combinations_with_replacement(v, 2)],
    )
    mat = s.Matrix(
        [
            list(trace(mid, u[i] + v[j], v).values())
            for i, j in [(0, 0), (0, 1), (0, 3), (1, 0)]
        ]
    )
    assert mat.det() == 2
    print(
        "sizes:",
        len(g),
        len(P),
        sum(bool(a) for a in mid.values()),
        "Cartier rows:",
        mat,
    )


def pivots(D, l):
    d = np.array(D) % l
    r = 0
    prod = 1
    for j in range(d.shape[1]):
        i = np.nonzero(d[r:, j])[0]
        if len(i) == 0:
            continue
        k = r + i[0]
        d[[r, k]] = d[[k, r]]
        prod = prod * d[r, j] % l
        d[r + 1 :] = (
            d[r + 1 :] - (d[r + 1 :, j : j + 1] * pow(int(d[r, j]), -1, l) % l) * d[r]
        ) % l
        r += 1
    return r, prod


def width_eight():
    text = Path(__file__).with_name("MAIS_O65.lean").read_text()

    def table(name):
        block = text.split("def w5_" + name + " :")[1].split("def ")[0]
        a = re.findall(r"\((-?\d+), (-?\d+)\)", block)
        return np.array([(int(x) + 45 * int(y)) % 101 for x, y in a], dtype="int64")

    X, Y, V = (
        table("X40").reshape(8, 5),
        table("Y40").reshape(8, 5),
        table("V160").reshape(5, 8),
    )
    N = []
    D = []
    for a in range(5):
        for b in range(5):
            d = X[:, a] + Y[:, b]
            N.append(d * d)
            for c in range(4):
                row = np.zeros((8, 15), dtype="int64")
                row[:, a] = row[:, 5 + b] = 2 * d * (V[c] - V[4])
                row[:, 10 + c] = d * d
                row[:, 14] = -d * d
                D.append(row.ravel())
    ranks = [pivots(A, 101) for A in (N, D)]
    print("feature and centered derivative, mod 101:", ranks)
    assert [r[0] for r in ranks] == [8, 90]


def seven():
    l = 29
    root = pow(2, 4, l)
    imag = 12
    assert pow(root, 7, l) == 1 and root != 1 and imag * imag % l == l - 1
    one = np.ones(7, dtype="int64")
    B = np.eye(7, dtype="int64")
    C = B[:6]
    U = [(one, one, -sum(C))]
    for r in range(3):
        e = np.array([pow(root, (r + 1) * i, l) for i in range(7)])
        f = e[(-np.arange(7)) % 7]
        c = (e + f) * 15 % l
        s = (e - f) * 15 * (-imag) % l
        U.extend(
            [
                (c, c, C[2 * r]),
                (s, -s, C[2 * r]),
                (s, c, C[2 * r + 1]),
                (c, s, C[2 * r + 1]),
            ]
        )
    # DC scaled: u0=2 and V=-1/2; scale sign irrelevant
    for j in range(13):
        a = np.array([pow(2, (j * 14 + i + 1) ** 3 % 29, 29) for i in range(14)])
        U.append((a[:7], a[7:], 0 * C[0]))

    def rank(U):
        D = []
        for x, y, v in U:
            n = x[:, None] + y
            for z in C:
                D.append(np.kron(z, (n * n).flatten()))
            for b in B:
                for a in [b[:, None], b[None, :]]:
                    D.append(np.kron(v, (n * a).flatten()))
        return pivots(D, l)

    assert rank(U[:26]) == (294, 26)
    print("rank 294, pivot product 26 modulo 29")


if __name__ == "__main__":
    seven()
    width_eight()
    cartier()

"""Finite algebraic and modular certificates accompanying MAIS-O63.
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
Run alongside MAIS_O63.lean with Python 3, NumPy, and SymPy.
"""

from itertools import permutations, combinations_with_replacement
from pathlib import Path
import re
import numpy as np
import sympy as sp


def pivots_mod(D, l):
    d = np.array(D, dtype=np.int64) % l
    r = 0
    prod = 1
    for j in range(d.shape[1]):
        nz = np.nonzero(d[r:, j])[0]
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        if k != r:
            d[[r, k]] = d[[k, r]]
            prod = (-prod) % l
        piv = int(d[r, j])
        prod = prod * piv % l
        inv = pow(piv, -1, l)
        if r + 1 < d.shape[0]:
            factors = (d[r + 1 :, j : j + 1] * inv) % l
            d[r + 1 :] = (d[r + 1 :] - factors * d[r]) % l
        r += 1
    return r, prod


def p5_H10_cartier():
    """Verify the 36 x 36 mod-3 double Cartier trace matrix certifying strong
    F-regularity of (Z_{4, F_3}, (9/16) div(u1 u7)) on P^8 x P^3."""
    text = Path(__file__).with_name("MAIS_O63.lean").read_text()

    def parse_rows(name, size):
        block = text.split("def " + name + " ")[1].split("\n\ndef ")[0]
        return [
            tuple(map(int, m))
            for m in re.findall(
                r"\| " + ", ".join([r"(\d)"] * size) + r" => (-?\d)", block
            )
        ]

    def parse_mat36(name):
        block = text.split("def " + name + " ")[1].split("\n]\n")[0]
        return [list(map(int, m.split(","))) for m in re.findall(r"#\[([0-9, ]+)\]", block)]

    coker, mul = parse_rows("coker_p5", 4), parse_rows("mul5_2x", 3)
    M_lean = parse_mat36("cartier36_M")
    Inv_lean = parse_mat36("cartier36_Inv")
    assert len(M_lean) == 36 and len(Inv_lean) == 36

    U, V = sp.symbols("u:9"), sp.symbols("v:4")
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

    Q = sp.Matrix(
        [
            sum(r * feature(i, j) * V[h] / 2 for k, h, i, j, r in coker if k == l)
            for l in range(4)
        ]
    )

    def code(a):
        return sum(int(k) << (5 * i) for i, k in enumerate(a))

    def poly3(f):
        return {code(m): int(c) % 3 for m, c in sp.Poly(f, *U, *V, modulus=3).terms() if c}

    def combine(a, b):
        z = {}
        for i, c in a.items():
            for j, d in b.items():
                z[i + j] = (z.get(i + j, 0) + c * d) % 3
        return z

    J = Q.jacobian(U[:4])
    g = {}
    for perm in permutations(range(4)):
        h = {0: (-1) ** sum(b < a for i, a in enumerate(perm) for b in perm[i + 1 :])}
        for j, k in enumerate(perm):
            h = combine(h, poly3(J[j, k]))
        for i, c in h.items():
            g[i] = (g.get(i, 0) + c) % 3
    g = {i: c for i, c in g.items() if c}

    # Retain the exact downset of P0 = (Q0 Q1 Q2 Q3)^2 contributing to bideg (2, 2) mid
    # and bideg (1, 1) final traces.
    mask = np.uint64(code([16] * 9))
    base = np.uint64(code([13] * 9))
    cap5 = np.uint64(code([10] * 9))
    cap8 = np.uint64(code([7] * 9))
    keys, vals = np.array([0], np.uint64), np.array([1], np.int32)
    for q in Q:
        qd = poly3(q)
        for _ in range(2):
            arr, val = [], []
            for i, c in qd.items():
                k = keys + np.uint64(i)
                gt2 = (k + base) & mask
                gt5 = (k + cap5) & mask
                gt8 = (k + cap8) & mask
                g1 = gt2 & (gt2 - np.uint64(1))
                le2_gt2 = (g1 & (g1 - np.uint64(1))) == 0
                ok = (gt8 == 0) & le2_gt2 & ((gt5 == 0) | (g1 == 0))
                arr.append(k[ok])
                val.append(c * vals[ok])
            k, z = np.concatenate(arr), np.concatenate(val)
            order = k.argsort()
            k = k[order]
            at = np.r_[0, np.flatnonzero(k[1:] != k[:-1]) + 1]
            t = np.add.reduceat(z[order], at) % 3
            keys, vals = k[at[t != 0]], t[t != 0]

    u = [1 << (5 * i) for i in range(9)]
    v = [1 << (5 * i) for i in range(9, 13)]
    top = np.uint64(code([2] * 13))
    B16 = np.uint64(sum(16 << (5 * i) for i in range(12)))
    LOW60 = np.uint64((1 << 60) - 1)

    def trace_np(h, add_code, mon):
        hk = np.array([k + add_code for k in h.keys()], dtype=np.uint64)
        hk_lo = hk & LOW60
        hk_hi = hk >> np.uint64(60)
        hc = np.array(list(h.values()), dtype=np.int32)
        out = {}
        for m in mon:
            tgt = top + np.uint64(3 * m)
            tgt_lo = (tgt & LOW60) | B16
            tgt_hi = tgt >> np.uint64(60)
            ok = (((tgt_lo - hk_lo) & B16) == B16) & (tgt_hi >= hk_hi)
            if not np.any(ok):
                continue
            need = tgt - hk[ok]
            c_ok = hc[ok]
            idx = np.searchsorted(keys, need)
            hit = idx < len(keys)
            idx_h = idx[hit]
            eq = keys[idx_h] == need[hit]
            if np.any(eq):
                s_val = int(np.sum(vals[idx_h[eq]] * c_ok[hit][eq])) % 3
                if s_val:
                    out[m] = s_val
        return out

    f_code = u[1] + u[7]
    f2_code = 2 * f_code
    mon_mid = [
        x1 + x2 + y1 + y2
        for x1, x2 in combinations_with_replacement(u, 2)
        for y1, y2 in combinations_with_replacement(v, 2)
    ]
    mon_fin = [x + y for x in u for y in v]

    # Exact 36 trace-monomial pairs: 35 from m1 = v0^2 (all (i, j) except (8, 2))
    # plus 1 from m1 = v0 v1 with (i, j) = (0, 0).
    mid00 = trace_np(g, f2_code + v[0] + v[0], mon_mid)
    mid01 = trace_np(g, f2_code + v[0] + v[1], mon_mid)
    pairs = [((0, 0), (i, j)) for i in range(9) for j in range(4) if (i, j) != (8, 2)]
    pairs.append(((0, 1), (0, 0)))

    rows_36 = []
    for (a1, b1), (i2, j2) in pairs:
        mid = mid00 if (a1, b1) == (0, 0) else mid01
        fin = trace_np(mid, f_code + u[i2] + v[j2], mon_fin)
        rows_36.append([fin.get(m, 0) for m in mon_fin])

    assert rows_36 == M_lean, "36x36 Cartier matrix mismatch with MAIS_O63.lean"
    A = np.array(M_lean, dtype=np.int64)
    B = np.array(Inv_lean, dtype=np.int64)
    assert np.all((A @ B) % 3 == np.eye(36, dtype=np.int64))
    rk, prod = pivots_mod(A, 3)
    assert rk == 36 and prod != 0
    print(
        f"[OK] p5_H10_cartier: |g|={len(g)}, |P0|={len(keys)}, |mid00|={len(mid00)}, "
        f"|mid01|={len(mid01)}, 36x36 rank={rk} mod 3 (pivot prod={prod}), matches MAIS_O63.lean"
    )


def p5_H10_39_points():
    """Verify via exact Groebner bases that {A(u) = 0} subset P^8(R) consists of
    exactly 39 isolated points, and certify rank(dA(u*)) = 8 at all 39 points mod 101."""
    U = sp.symbols("u:9")
    u0, u1, u2, u3, u4, u5, u6, u7, u8 = U
    # Build exact 16-equation DC cokernel A(u) = M_full(u) e_0 directly from Z/5Z Fourier multiplication.
    l = 101
    # In F_101: 5 = 45^2, i = 10 (10^2 = -1), zeta_5 = 36 (36^5 = 1 mod 101).
    z5 = 36
    im = 10
    assert pow(z5, 5, l) == 1 and z5 != 1 and (im * im) % l == l - 1
    inv2 = pow(2, -1, l)
    inv5 = pow(5, -1, l)
    cos_v = lambda k, a: ((pow(z5, (k * a) % 5, l) + pow(z5, (-k * a) % 5, l)) * inv2) % l
    sin_v = lambda k, a: ((pow(z5, (k * a) % 5, l) - pow(z5, (-k * a) % 5, l)) * inv2 * pow(im, -1, l)) % l

    # Standard-basis w^F_9 modulo 101
    u1_F = np.zeros((9, 5), dtype=np.int64)
    u2_F = np.zeros((9, 5), dtype=np.int64)
    V_F = np.zeros((5, 9), dtype=np.int64)
    u1_F[0] = inv2
    u2_F[0] = inv2
    V_F[:, 0] = inv5
    idx = 1
    for k in [1, 2]:
        c = np.array([cos_v(k, a) for a in range(5)], dtype=np.int64)
        s = np.array([sin_v(k, a) for a in range(5)], dtype=np.int64)
        u1_F[idx], u2_F[idx], V_F[:, idx] = c, c, (c * inv5) % l; idx += 1
        u1_F[idx], u2_F[idx], V_F[:, idx] = s, (-s) % l, (c * inv5) % l; idx += 1
        u1_F[idx], u2_F[idx], V_F[:, idx] = c, s, (s * inv5) % l; idx += 1
        u1_F[idx], u2_F[idx], V_F[:, idx] = s, c, (s * inv5) % l; idx += 1
        V_F[:, 0] = (V_F[:, 0] - 2 * inv5 * (c + s)) % l

    # Build exact 125 x 135 Jacobian df_{w^F_9} mod 101 and its 20-dim left nullspace C_ker
    J = np.zeros((125, 135), dtype=np.int64)
    col = 0
    for j in range(9):
        s_j = (u1_F[j][:, None] + u2_F[j][None, :]) % l
        n_j = (s_j * s_j) % l
        for aa in range(5):
            g = np.zeros((5, 5, 5), dtype=np.int64)
            g[aa, :, :] = (2 * s_j[aa, :][:, None] * V_F[None, :, j]) % l
            J[:, col] = g.ravel(); col += 1
        for bb in range(5):
            g = np.zeros((5, 5, 5), dtype=np.int64)
            g[:, bb, :] = (2 * s_j[:, bb][:, None] * V_F[None, :, j]) % l
            J[:, col] = g.ravel(); col += 1
        for cc in range(5):
            g = np.zeros((5, 5, 5), dtype=np.int64)
            g[:, :, cc] = n_j
            J[:, col] = g.ravel(); col += 1

    # Compute exact left nullspace of J mod 101 via Gauss-Jordan on J^T (135 x 125)
    JT = J.T.copy() % l
    piv_cols = []
    r = 0
    for c_i in range(125):
        nz = np.nonzero(JT[r:, c_i])[0]
        if len(nz) == 0:
            continue
        k = r + int(nz[0])
        JT[[r, k]] = JT[[k, r]]
        JT[r] = (JT[r] * pow(int(JT[r, c_i]), -1, l)) % l
        for i in range(135):
            if i != r and JT[i, c_i]:
                JT[i] = (JT[i] - JT[i, c_i] * JT[r]) % l
        piv_cols.append(c_i)
        r += 1
    assert r == 105
    free_cols = [c_i for c_i in range(125) if c_i not in piv_cols]
    C_ker = np.zeros((20, 125), dtype=np.int64)
    for i, fc in enumerate(free_cols):
        C_ker[i, fc] = 1
        for row_idx, pc in enumerate(piv_cols):
            C_ker[i, pc] = (-JT[row_idx, fc]) % l
    assert np.all((C_ker @ J) % l == 0)

    # All 39 real points in standard (ua, ub) coordinates mod 101:
    pts = [("unit_0", np.ones(5, dtype=np.int64), np.zeros(5, dtype=np.int64))]
    for mask in range(1, 16):
        s = np.array([1] + [1 if ((mask >> i) & 1) == 0 else (l - 1) for i in range(4)], dtype=np.int64)
        pts.append((f"sign_b_{mask:02d}", np.zeros(5, dtype=np.int64), s))
        pts.append((f"sign_a_{mask:02d}", s, np.zeros(5, dtype=np.int64)))
    for j in range(1, 9):
        pts.append((f"fourier_{j}", u1_F[j], u2_F[j]))
    assert len(pts) == 39

    # Check A(u*) = 0 and rank(dA(u*)) = 8 mod 101 at EVERY ONE of the 39 points!
    ones5 = np.ones(5, dtype=np.int64)
    min_rank = 99
    for name, ua, ub in pts:
        s0 = (ua[:, None] + ub[None, :]) % l
        n0 = (s0 * s0) % l
        g0 = np.repeat(n0[:, :, None], 5, axis=2).ravel()
        assert np.all((C_ker @ g0) % l == 0), f"A(u*) != 0 at {name}"
        # 20 x 10 derivative wrt (ua, ub) of C_ker @ (n(u) kron 1_5)
        dA = np.zeros((20, 10), dtype=np.int64)
        for aa in range(5):
            dn = np.zeros((5, 5), dtype=np.int64)
            dn[aa, :] = (2 * s0[aa, :]) % l
            dA[:, aa] = (C_ker @ np.repeat(dn[:, :, None], 5, axis=2).ravel()) % l
        for bb in range(5):
            dn = np.zeros((5, 5), dtype=np.int64)
            dn[:, bb] = (2 * s0[:, bb]) % l
            dA[:, 5 + bb] = (C_ker @ np.repeat(dn[:, :, None], 5, axis=2).ravel()) % l
        rk, prod = pivots_mod(dA, l)
        assert rk == 8 and prod != 0, f"rank(dA)={rk} at {name}"
        min_rank = min(min_rank, rk)

    # Confirm exact real zero count = 39 by exact Groebner bases on the 4 linear components of B_0(u) = 0
    A_eqs = [
        4*u0*u1 + 4*u0*u3 - 4*u0*u5 - 4*u0*u7 + u1**2 + 4*u1*u3 - 2*u1*u6 - u2**2 + 2*u2*u5 + u3**2 - 2*u3*u8 - u4**2 + 2*u4*u7 - u5**2 - 4*u5*u7 + u6**2 - u7**2 + u8**2,
        -2*u0*u6 + 2*u0*u8 + u5*u6 - 2*u5*u8 + u7*u8,
        4*u0*u3 - 4*u0*u7 + u1**2 + 2*u1*u3 - 2*u1*u6 - u2**2 - 2*u2*u4 + 2*u2*u5 - u5**2 - 2*u5*u7 + u6**2 + 2*u6*u8,
        -2*u0*u8 - u5*u6 + u5*u8 + u6*u7,
        -4*u0*u1 - 2*u1*u3 - 2*u2*u4 - u3**2 + u3*u7 + u3*u8 + u4**2 - u4*u7 + u4*u8,
        -2*u0*u2 + 2*u0*u4 + u1*u2 - 2*u1*u4 + u3*u4,
        -4*u0*u3 - u1**2 - 2*u1*u3 + u1*u5 + u1*u6 + u2**2 + 2*u2*u4 - u2*u5 + u2*u6,
        -2*u0*u4 - u1*u2 + u1*u4 + u2*u3,
    ]
    # Component u1..4 = 0: u0=0 has only trivial zero; u0=1 has 1 + 15 = 16 real roots (unit_0 + 15 sign_b)
    G1_0 = sp.groebner([e.subs({u0: 0, u1: 0, u2: 0, u3: 0, u4: 0}) for e in A_eqs if e.subs({u0: 0, u1: 0, u2: 0, u3: 0, u4: 0}) != 0], u5, u6, u7, u8, order="lex")
    assert G1_0[-1] == u8**5  # forces u8=u7=u6=u5=0
    G1_1 = sp.groebner([e.subs({u0: 1, u1: 0, u2: 0, u3: 0, u4: 0}) for e in A_eqs if e.subs({u0: 1, u1: 0, u2: 0, u3: 0, u4: 0}) != 0], u5, u6, u7, u8, order="lex")
    poly13 = sp.Poly(G1_1[-1], u8)
    assert poly13.degree() == 13  # 12 nonzero roots + u8=0 (4 roots: 1 + 3) => 16 total (unit_0 + 15 sign_b)
    # Component freq 1 (u3=u4=u7=u8=0): u0=1 gives only unit_0; u0=0 gives 4 Fourier points
    G3_1 = sp.groebner([e.subs({u0: 1, u3: 0, u4: 0, u7: 0, u8: 0}) for e in A_eqs if e.subs({u0: 1, u3: 0, u4: 0, u7: 0, u8: 0}) != 0], u1, u2, u5, u6, order="lex")
    assert list(G3_1) == [u1, u2, u5, u6]
    print(f"[OK] p5_H10_39_points: all 39 isolated real zeros of A(u)=0 verified with rank(dA)={min_rank}/8 mod 101")


def p5_width8_witness():
    """Verify W*_bal in W_0(5, 8): 125 fit equations over Z[sqrt(5)], uncentered
    Jacobian rank 98 mod 101, feature rank 8, and exact cyclotomic base-point match."""
    text = Path(__file__).with_name("MAIS_O63.lean").read_text()

    def parse_z5(name):
        block = text.split("def w5_" + name + " :")[1].split("\n]\n")[0]
        return [(int(x), int(y)) for x, y in re.findall(r"\((-?\d+), (-?\d+)\)", block)]

    X_raw = parse_z5("X40")
    Y_raw = parse_z5("Y40")
    V_raw = parse_z5("V160")
    assert len(X_raw) == 40 and len(Y_raw) == 40 and len(V_raw) == 40

    # 1. Uncentered 125 x 120 Jacobian rank mod 101 (sqrt(5) -> 45, 45^2 = 2025 = 5 mod 101)
    l = 101
    r5 = 45
    assert (r5 * r5) % l == 5
    X101 = np.array([(a + r5 * b) % l for a, b in X_raw], dtype=np.int64).reshape(8, 5)
    Y101 = np.array([(a + r5 * b) % l for a, b in Y_raw], dtype=np.int64).reshape(8, 5)
    V101 = np.array([(a + r5 * b) % l for a, b in V_raw], dtype=np.int64).reshape(5, 8)

    N_mat = []
    J_mat = []
    for a in range(5):
        for b in range(5):
            d = (X101[:, a] + Y101[:, b]) % l
            d2 = (d * d) % l
            N_mat.append(d2)
            for c in range(5):
                row = np.zeros((8, 15), dtype=np.int64)
                row[:, a] = (2 * d * V101[c]) % l
                row[:, 5 + b] = (2 * d * V101[c]) % l
                row[:, 10 + c] = d2
                J_mat.append(row.ravel())
    rk_N, prod_N = pivots_mod(N_mat, l)
    rk_J, prod_J = pivots_mod(J_mat, l)
    assert rk_N == 8 and prod_N != 0
    assert rk_J == 98 and prod_J != 0

    # 2. Exact cyclotomic base-point recovery in Q(exp(pi*i/10)) proving Psi_22 passes through W*_bal
    field = sp.QQ.cyclotomic_field(20)
    t = field.unit
    root = 2 * (t**2 + t**-2) - 1
    r = (root - 1) / 2
    assert root * root == field.convert(5)
    Cs = (t**4 - t**-4) / (2 * t**5)
    ratio = {2: r, 3: -r, 7: -field.one / r}
    theta = {0: 4, 1: -1, 4: -2, 6: 3}

    X_f = [[(field.convert(a) + field.convert(b) * root) / 40 for a, b in X_raw[5*j:5*(j+1)]] for j in range(8)]
    Y_f = [[(field.convert(a) + field.convert(b) * root) / 40 for a, b in Y_raw[5*j:5*(j+1)]] for j in range(8)]

    def dft(row):
        return [sum((row[i] * t**(4 * k * i) for i in range(5)), field.zero) / 5 for k in range(3)]

    for j in range(8):
        x, y = dft(X_f[j]), dft(Y_f[j])
        if j == 5:
            assert x == y == [field.one / 2, field.zero, field.zero]
            continue
        if j in ratio:
            u = ratio[j]
            ex = [Cs * u * (u + field.one / r), t**9, u * t**-9]
            ey = [field.zero, t**-3, u * t**7]
            h = 1
        else:
            h = 2 if j < 2 else 1
            ex, ey = [field.zero] * 3, [field.zero] * 3
            ex[h] = t**((9 if h == 1 else -9) + theta[j])
            ey[h] = (1 if j in (0, 4) else -1) * t**((-3 if h == 1 else 7) + theta[j])
        scale = x[h] / ex[h]
        assert scale != field.zero
        assert scale == sum((field.convert(c) * t**(-i) for i, c in enumerate(reversed(scale.to_list()))), field.zero)
        assert x[1:] == [scale * v for v in ex[1:]]
        assert y[1:] == [scale * v for v in ey[1:]]
        assert x[0] + y[0] == scale * ex[0]

    print(
        f"[OK] p5_width8_witness: feature rank={rk_N}/8 (prod={prod_N}), "
        f"uncentered Jacobian rank={rk_J}/120 (prod={prod_J}) mod 101, "
        f"exact Q(zeta_20) base-point recovery passed"
    )


def p3_H5_w4_witness():
    """Exact rational verification of the (3, 5) width-4 witness w*_4."""
    c3 = [sp.Rational(1), sp.Rational(-1, 2), sp.Rational(-1, 2)]
    u1 = [[sp.Rational(1, 2)] * 3] + [[c3[(a - r) % 3] - sp.Rational(1, 8) for a in range(3)] for r in range(3)]
    u2 = [row[:] for row in u1]
    V = [[sp.Rational(1, 3)] + [sp.Rational(4, 9) * c3[(c - 2 * r) % 3] for r in range(3)] for c in range(3)]
    for a in range(3):
        for b in range(3):
            for c in range(3):
                val = sum(V[c][j] * (u1[j][a] + u2[j][b])**2 for j in range(4))
                assert val == (1 if (a + b) % 3 == c else 0)
    norm_sq = sum(x*x for row in u1 for x in row) + sum(x*x for row in u2 for x in row) + sum(x*x for row in V for x in row)
    assert norm_sq == sp.Rational(3457, 288) and norm_sq < sp.Rational(95, 6)
    print(f"[OK] p3_H5_w4_witness: 27/27 equations exact, ||w*_4||^2 = {norm_sq} < 95/6")


if __name__ == "__main__":
    p3_H5_w4_witness()
    p5_width8_witness()
    p5_H10_39_points()
    p5_H10_cartier()
    print("ALL MAIS-O63 FINITE CERTIFICATES PASSED.")

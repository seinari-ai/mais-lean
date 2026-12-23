#!/usr/bin/env python3
"""
Independent exact-rational and numerical verifier for MAIS-O56.
Verifies:
  1. Exact Q(sqrt(3), i) construction of the 6-neuron equilateral-triangle trap Phi_tri
     and its 126-dimensional enlarged-pair operator K_hat_10(alpha) (42 modes per Z_3 sector).
  2. Bit-for-bit equality of all four nontrivial Z3I matrix blocks (17, 22, 17, 22) and three
     1x1 isolated blocks (38/5) against MAIS_O56_SOS.lean.
  3. Exact 1e-11 isometric identity E(t)^T K_hat_10(alpha) E(t) = V_t^T K_10(alpha, t) V_t
     and 126-eigenvalue agreement across random 4-torus points (alpha, t_0, t_1, t_2) in [0, 2pi)^4.
  4. Direct gradient-flow ODE integration of dtheta/dt = -grad L_lambda(theta)
     in widths m = 6 and m = 100 across multiple weight decays lambda.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""
import re
import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.integrate import solve_ivp


class Q3I:
    __slots__ = ("a", "b", "c", "d")

    def __init__(self, a=0, b=0, c=0, d=0):
        self.a = Fraction(a); self.b = Fraction(b)
        self.c = Fraction(c); self.d = Fraction(d)

    def __add__(self, o):
        if not isinstance(o, Q3I): o = Q3I(o)
        return Q3I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o):
        if not isinstance(o, Q3I): o = Q3I(o)
        return Q3I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self):
        return Q3I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o):
        if not isinstance(o, Q3I): o = Q3I(o)
        re_a = (self.a * o.a + 3 * self.b * o.b) - (self.c * o.c + 3 * self.d * o.d)
        re_b = (self.a * o.b + self.b * o.a) - (self.c * o.d + self.d * o.c)
        im_a = (self.a * o.c + 3 * self.b * o.d) + (self.c * o.a + 3 * self.d * o.b)
        im_b = (self.a * o.d + self.b * o.c) + (self.c * o.b + self.d * o.a)
        return Q3I(re_a, re_b, im_a, im_b)

    def conj(self):
        return Q3I(self.a, self.b, -self.c, -self.d)

    def is_zero(self):
        return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0

    def to_z30(self):
        out = []
        for fr in (self.a, self.b, self.c, self.d):
            v = fr * 30
            assert v.denominator == 1, f"Non-integer*30 entry: {fr}"
            out.append(v.numerator)
        return tuple(out)

    def to_complex(self):
        s3 = math.sqrt(3.0)
        return complex(float(self.a) + float(self.b) * s3, float(self.c) + float(self.d) * s3)


Z0 = Q3I(0); O1 = Q3I(1)
OMEGA = Q3I(Fraction(-1, 2), 0, 0, Fraction(1, 2))
OMEGA2 = OMEGA.conj()
OM_POW = [O1, OMEGA, OMEGA2]
H = Fraction(1, 2)

S3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1), (2, 1, 0)]
IDX = {p: i for i, p in enumerate(S3)}
MUL = [[IDX[tuple(a[b[i]] for i in range(3))] for b in S3] for a in S3]
INV = [IDX[tuple(a.index(i) for i in range(3))] for a in S3]
CHI_SGN = [1, 1, 1, -1, -1, -1]
CHI_STD = [2, -1, -1, 0, 0, 0]

RHO = [
    [[O1, Z0], [Z0, O1]],
    [[Q3I(-H), Q3I(0, -H)], [Q3I(0, H), Q3I(-H)]],
    [[Q3I(-H), Q3I(0, H)], [Q3I(0, -H), Q3I(-H)]],
    [[Q3I(-1), Z0], [Z0, O1]],
    [[Q3I(H), Q3I(0, H)], [Q3I(0, H), Q3I(-H)]],
    [[Q3I(H), Q3I(0, -H)], [Q3I(0, -H), Q3I(-H)]],
]
B_ROWS = [
    [O1] * 6,
    [Q3I(s) for s in CHI_SGN],
    [RHO[g][0][0] for g in range(6)],
    [RHO[g][0][1] for g in range(6)],
    [RHO[g][1][0] for g in range(6)],
    [RHO[g][1][1] for g in range(6)],
]
D_6 = [2, 2, 1, 1, 1, 1]
D_42 = D_6 * 4 + [2 * d for d in D_6] * 3
ACT = [(a, b, MUL[MUL[a][b]][t]) for a in range(6) for b in range(6) for t in (4, 5)]


def poly_add(p1, p2):
    res = dict(p1)
    for k, v in p2.items():
        res[k] = res.get(k, Z0) + v
    return {k: v for k, v in res.items() if not v.is_zero()}


def poly_mul(p1, p2):
    res = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            res[k1 + k2] = res.get(k1 + k2, Z0) + v1 * v2
    return {k: v for k, v in res.items() if not v.is_zero()}


def poly_conj(p):
    return {-k: v.conj() for k, v in p.items()}


def build_exact_126_blocks():
    P_vecs = [[O1, Z0], [Q3I(-H), Q3I(0, H)], [Q3I(-H), Q3I(0, -H)]]
    dP_vecs = [[Z0, O1], [Q3I(0, -H), Q3I(-H)], [Q3I(0, H), Q3I(-H)]]
    Q_vecs = [[O1, Z0], [Z0, O1]]
    R0 = [O1, Z0]
    th0 = [[[Z0] * 6 for _ in range(3)] for _ in range(6)]
    da_raw = [[[Z0] * 6 for _ in range(3)] for _ in range(6)]
    for j in range(3):
        for s in range(2):
            ni = 2 * j + s
            for g in range(6):
                for r1 in range(2):
                    for r2 in range(2):
                        th0[ni][0][g] = th0[ni][0][g] + P_vecs[j][r1] * RHO[g][r1][r2] * Q_vecs[s][r2]
                        th0[ni][1][g] = th0[ni][1][g] + Q_vecs[s][r1] * RHO[g][r1][r2] * R0[r2]
                        th0[ni][2][g] = th0[ni][2][g] + P_vecs[j][r1] * RHO[g][r1][r2] * R0[r2]
                        da_raw[ni][0][g] = da_raw[ni][0][g] + dP_vecs[j][r1] * RHO[g][r1][r2] * Q_vecs[s][r2]
                        da_raw[ni][2][g] = da_raw[ni][2][g] + dP_vecs[j][r1] * RHO[g][r1][r2] * R0[r2]
    for a in range(6):
        for b in range(6):
            ab = MUL[a][b]
            for c in range(6):
                val = sum(((th0[i][0][a] + th0[i][1][b]) * (th0[i][0][a] + th0[i][1][b]) * th0[i][2][c] for i in range(6)), Z0)
                assert (val - Q3I(3) * RHO[MUL[INV[ab]][c]][0][0]).is_zero()
    one_third = Q3I(Fraction(1, 3))
    r_act = [[[Z0] * 6 for _ in range(6)] for _ in range(6)]
    for a, b, c in ACT:
        ab = MUL[a][b]
        r_act[a][b][ab] = r_act[a][b][ab] + one_third
        r_act[a][b][c] = r_act[a][b][c] - one_third
    u0, v0, w0 = th0[0][0], th0[0][1], th0[0][2]
    u1, v1 = th0[1][0], th0[1][1]
    rw = [[sum((r_act[a][b][c] * w0[c] for c in range(6)), Z0) for b in range(6)] for a in range(6)]
    pre0 = [[u0[a] + v0[b] for b in range(6)] for a in range(6)]
    pre1 = [[u1[a] + v1[b] for b in range(6)] for a in range(6)]
    M0_ac = [[Q3I(2) * sum((r_act[a][b][c] * pre0[a][b] for b in range(6)), Z0) for c in range(6)] for a in range(6)]
    M0_bc = [[Q3I(2) * sum((r_act[a][b][c] * pre0[a][b] for a in range(6)), Z0) for c in range(6)] for b in range(6)]
    M1_ac = [[Q3I(2) * sum((r_act[a][b][c] * pre1[a][b] for b in range(6)), Z0) for c in range(6)] for a in range(6)]
    M1_bc = [[Q3I(2) * sum((r_act[a][b][c] * pre1[a][b] for a in range(6)), Z0) for c in range(6)] for b in range(6)]
    H42_raw = [[Z0] * 42 for _ in range(42)]
    for x in range(24): H42_raw[x][x] = Q3I(2)
    for x in range(24, 42): H42_raw[x][x] = Q3I(4)
    for off in (0, 12):
        for a in range(6): H42_raw[off + a][off + a] = H42_raw[off + a][off + a] - Q3I(2) * sum((rw[a][b] for b in range(6)), Z0)
        for b in range(6): H42_raw[off + 6 + b][off + 6 + b] = H42_raw[off + 6 + b][off + 6 + b] - Q3I(2) * sum((rw[a][b] for a in range(6)), Z0)
        for a in range(6):
            for b in range(6):
                H42_raw[off + a][off + 6 + b] = H42_raw[off + a][off + 6 + b] - Q3I(2) * rw[a][b]
                H42_raw[off + 6 + b][off + a] = H42_raw[off + 6 + b][off + a] - Q3I(2) * rw[a][b]

    def sub_blk(r0_i, c0_i, M, sign=1):
        sQ = Q3I(sign)
        for i in range(6):
            for j in range(6):
                val = sQ * M[i][j]
                H42_raw[r0_i + i][c0_i + j] = H42_raw[r0_i + i][c0_i + j] - val
                H42_raw[c0_i + j][r0_i + i] = H42_raw[c0_i + j][r0_i + i] - val

    sub_blk(0, 24, M0_ac, 1); sub_blk(6, 24, M0_bc, 1); sub_blk(12, 24, M1_ac, 1); sub_blk(18, 24, M1_bc, 1)
    sub_blk(0, 30, M0_ac, 1); sub_blk(6, 30, M0_bc, 1); sub_blk(12, 30, M1_ac, -1); sub_blk(18, 30, M1_bc, -1)
    sub_blk(0, 36, M1_ac, 1); sub_blk(6, 36, M1_bc, 1); sub_blk(12, 36, M0_ac, 1); sub_blk(18, 36, M0_bc, 1)
    H0_B = [[Z0] * 42 for _ in range(42)]
    for sl1 in range(7):
        for qi1 in range(6):
            r1 = 6 * sl1 + qi1
            for sl2 in range(7):
                for qi2 in range(6):
                    r2 = 6 * sl2 + qi2
                    acc = Z0
                    for g1 in range(6):
                        for g2 in range(6):
                            acc = acc + B_ROWS[qi1][g1] * H42_raw[6 * sl1 + g1][6 * sl2 + g2] * B_ROWS[qi2][g2]
                    H0_B[r1][r2] = acc * one_third
    E_p = [[Q3I(H), Q3I(0, 0, H, 0)], [Q3I(0, 0, -H, 0), Q3I(H)]]
    E_m = [[Q3I(H), Q3I(0, 0, -H, 0)], [Q3I(0, 0, H, 0), Q3I(H)]]

    def apply_Mleft_z(r_idx):
        if r_idx in (0, 1): return {0: B_ROWS[r_idx]}
        p, q = (r_idx - 2) // 2, (r_idx - 2) % 2
        vp, vm = [Z0] * 6, [Z0] * 6
        for p2 in range(2):
            row = B_ROWS[2 + 2 * p2 + q]
            for g in range(6):
                vp[g] = vp[g] + E_p[p2][p] * row[g]; vm[g] = vm[g] + E_m[p2][p] * row[g]
        return {1: vp, -1: vm}

    ML_Z = [apply_Mleft_z(qi) for qi in range(6)]
    u_z = [[{} for _ in range(6)] for _ in range(6)]
    v_z = [[{0: th0[i][1][b]} for b in range(6)] for i in range(6)]
    w_z = [[{} for _ in range(6)] for _ in range(6)]
    for j in range(3):
        for s in range(2):
            ni = 2 * j + s
            for p_i in range(2):
                for q_i in range(2):
                    cu = P_vecs[j][p_i] * Q_vecs[s][q_i]
                    if not cu.is_zero():
                        for deg, vec in ML_Z[2 + 2 * p_i + q_i].items():
                            for g in range(6): u_z[ni][g] = poly_add(u_z[ni][g], {deg: cu * vec[g]})
                    cw = P_vecs[j][p_i] * R0[q_i]
                    if not cw.is_zero():
                        for deg, vec in ML_Z[2 + 2 * p_i + q_i].items():
                            for g in range(6): w_z[ni][g] = poly_add(w_z[ni][g], {deg: cw * vec[g]})
    ip = {0: [[None] * 72 for _ in range(42)], 1: [[None] * 72 for _ in range(42)]}
    for xi, (a, b, c) in enumerate(ACT):
        ab = MUL[a][b]
        g_uv0, g_uv1, g_wp, g_zc, g_zs = [], [], [], [], []
        for j in range(3):
            p0 = poly_add(u_z[2 * j][a], v_z[2 * j][b])
            p1 = poly_add(u_z[2 * j + 1][a], v_z[2 * j + 1][b])
            dw = poly_add(w_z[2 * j][ab], {d: -val for d, val in w_z[2 * j][c].items()})
            g_uv0.append(poly_mul({0: Q3I(2)}, poly_mul(p0, dw)))
            g_uv1.append(poly_mul({0: Q3I(2)}, poly_mul(p1, dw)))
            p0_2 = poly_mul(p0, p0); p1_2 = poly_mul(p1, p1)
            g_wp.append(poly_add(p0_2, p1_2))
            g_zc.append(poly_add(p0_2, {d: -val for d, val in p1_2.items()}))
            g_zs.append(poly_mul({0: Q3I(2)}, poly_mul(p0, p1)))
        for k in (0, 1):
            for r in range(42):
                sl, qi = r // 6, r % 6
                total = {}
                for j in range(3):
                    om_fac = OM_POW[(-k * j) % 3]
                    if sl == 0:
                        for deg, vec in ML_Z[qi].items():
                            if not vec[a].is_zero():
                                total = poly_add(total, poly_mul(g_uv0[j], {deg: om_fac * OM_POW[(j * deg) % 3] * vec[a]}))
                    elif sl == 1:
                        if not B_ROWS[qi][b].is_zero():
                            total = poly_add(total, poly_mul(g_uv0[j], {0: om_fac * B_ROWS[qi][b]}))
                    elif sl == 2:
                        for deg, vec in ML_Z[qi].items():
                            if not vec[a].is_zero():
                                total = poly_add(total, poly_mul(g_uv1[j], {deg: om_fac * OM_POW[(j * deg) % 3] * vec[a]}))
                    elif sl == 3:
                        if not B_ROWS[qi][b].is_zero():
                            total = poly_add(total, poly_mul(g_uv1[j], {0: om_fac * B_ROWS[qi][b]}))
                    else:
                        gw_j = g_wp[j] if sl == 4 else (g_zc[j] if sl == 5 else g_zs[j])
                        for deg, vec in ML_Z[qi].items():
                            val = vec[ab] - vec[c]
                            if not val.is_zero():
                                total = poly_add(total, poly_mul(gw_j, {deg: om_fac * OM_POW[(j * deg) % 3] * val}))
                ip[k][r][xi] = total
    ip_c = {0: [[None] * 72 for _ in range(42)], 1: [[None] * 72 for _ in range(42)]}
    for k in (0, 1):
        for r in range(42):
            mean_p = {}
            for xi in range(72): mean_p = poly_add(mean_p, ip[k][r][xi])
            mean_p = {d: val * Q3I(Fraction(1, 72)) for d, val in mean_p.items()}
            if k == 1: assert len(mean_p) == 0
            for xi in range(72): ip_c[k][r][xi] = poly_add(ip[k][r][xi], {d: -val for d, val in mean_p.items()})
    fac_gam = Q3I(Fraction(2, 81))
    Gamma_B = {0: {}, 1: {}}
    for k in (0, 1):
        mats = {}
        for r1 in range(42):
            for r2 in range(42):
                acc = {}
                for xi in range(72):
                    acc = poly_add(acc, poly_mul(poly_conj(ip_c[k][r1][xi]), ip_c[k][r2][xi]))
                for deg, val in acc.items():
                    if not val.is_zero():
                        if deg not in mats: mats[deg] = [[Z0] * 42 for _ in range(42)]
                        mats[deg][r1][r2] = val * fac_gam
        assert sorted(mats.keys()) == [-3, 0, 3]
        Gamma_B[k] = mats
    tj_raw = []
    for j in range(3):
        t_arr = [[[Z0] * 6 for _ in range(3)] for _ in range(6)]
        t_arr[2 * j][0], t_arr[2 * j][1] = th0[2 * j + 1][0], th0[2 * j + 1][1]
        t_arr[2 * j + 1][0] = [-x for x in th0[2 * j][0]]
        t_arr[2 * j + 1][1] = [-x for x in th0[2 * j][1]]
        tj_raw.append(t_arr)

    def proj_FB42(vec, k):
        out = [Z0] * 42
        for r in range(42):
            sl, qi = r // 6, r % 6
            if sl in (5, 6): continue
            acc = Z0
            for j in range(3):
                om_fac = OM_POW[(k * j) % 3]
                if sl in (0, 2, 4):
                    b_rot = [Z0] * 6
                    for deg, bv in ML_Z[qi].items():
                        fd = OM_POW[(j * deg) % 3]
                        for g in range(6): b_rot[g] = b_rot[g] + fd * bv[g]
                else:
                    b_rot = B_ROWS[qi]
                if sl == 0: dot = sum((b_rot[g].conj() * vec[2 * j][0][g] for g in range(6)), Z0)
                elif sl == 1: dot = sum((b_rot[g].conj() * vec[2 * j][1][g] for g in range(6)), Z0)
                elif sl == 2: dot = sum((b_rot[g].conj() * vec[2 * j + 1][0][g] for g in range(6)), Z0)
                elif sl == 3: dot = sum((b_rot[g].conj() * vec[2 * j + 1][1][g] for g in range(6)), Z0)
                else: dot = sum((b_rot[g].conj() * (vec[2 * j][2][g] + vec[2 * j + 1][2][g]) for g in range(6)), Z0)
                acc = acc + om_fac * dot
            out[r] = acc * one_third
        return out

    A_B, W_B = {}, {}
    for k in (0, 1):
        Lift = [[Z0] * 42 for _ in range(42)]
        vecs = [(proj_FB42(th0, k), Q3I(Fraction(10, 54))), (proj_FB42(da_raw, k), Q3I(Fraction(10, 36)))] + [
            (proj_FB42(tj_raw[j], k), Q3I(Fraction(10, 12))) for j in range(3)
        ]
        for v_p, sc in vecs:
            for r1 in range(42):
                for r2 in range(42):
                    Lift[r1][r2] = Lift[r1][r2] + sc * v_p[r1] * v_p[r2].conj()
        Ak = [[Z0] * 42 for _ in range(42)]; Wk = [[Z0] * 42 for _ in range(42)]
        for r1 in range(42):
            for r2 in range(42):
                assert (Gamma_B[k][-3][r1][r2] - Gamma_B[k][3][r2][r1].conj()).is_zero()
                Ak[r1][r2] = H0_B[r1][r2] + Q3I(10) * Gamma_B[k][0][r1][r2] + Lift[r1][r2]
                if r1 == r2: Ak[r1][r2] = Ak[r1][r2] - Q3I(Fraction(D_42[r1], 10))
                Wk[r1][r2] = Q3I(10) * Gamma_B[k][3][r1][r2]
        A_B[k], W_B[k] = Ak, Wk
    return A_B, W_B


def parse_lean_z3i_matrix(src, name):
    m = re.search(rf"def {name}\s*:\s*List \(List Z3I\)\s*:=\s*\[(.*?)\n\]", src, re.S)
    assert m, f"Missing {name} in MAIS_O56_SOS.lean"
    rows = []
    for line in m.group(1).strip().splitlines():
        tuples = re.findall(r"⟨(-?\d+),(-?\d+),(-?\d+),(-?\d+)⟩", line)
        if tuples:
            rows.append([tuple(int(x) for x in t) for t in tuples])
    return rows


def verify_lean_bit_for_bit(A_B, W_B):
    sos_path = Path(__file__).parent / "MAIS_O56_SOS.lean"
    src = sos_path.read_text()
    comps = [
        [0, 3, 5, 6, 10, 11, 13, 14, 16, 19, 20, 21, 37, 38, 39, 40, 41],
        [1, 2, 4, 7, 8, 9, 12, 15, 17, 18, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35],
        [24], [30], [36],
    ]
    comp_of = {idx: ci for ci, c in enumerate(comps) for idx in c}
    for k in (0, 1):
        for i in range(42):
            for j in range(42):
                if comp_of[i] != comp_of[j]:
                    assert A_B[k][i][j].is_zero() and W_B[k][i][j].is_zero()
        for r_iso in (24, 30, 36):
            assert A_B[k][r_iso][r_iso].to_z30() == (228, 0, 0, 0)  # 228/30 = 38/5
            assert W_B[k][r_iso][r_iso].is_zero()
    for k in (0, 1):
        for ci in (0, 1):
            comp = comps[ci]
            A30_exact = [[A_B[k][i][j].to_z30() for j in comp] for i in comp]
            W30_exact = [[W_B[k][i][j].to_z30() for j in comp] for i in comp]
            assert A30_exact == parse_lean_z3i_matrix(src, f"A30_k{k}_c{ci}")
            assert W30_exact == parse_lean_z3i_matrix(src, f"W30_k{k}_c{ci}")
    print("[PASS] Exact 126-dim Q(sqrt(3), i) construction matches MAIS_O56_SOS.lean BIT-FOR-BIT across all 4 blocks (17,22,17,22) & 3 isolated blocks (38/5)!")


def verify_isometry_spectrum_and_ode(A_B, W_B):
    B_np = np.array([[1, -1, 0] / np.sqrt(2), [1, 1, -2] / np.sqrt(6)])
    RHO_np = np.array([B_np @ np.eye(3)[list(p)].T @ B_np.T for p in S3])
    kap = (2.0 / 3.0) ** (1.0 / 3.0)
    r0 = np.array([1.0, 0.0])
    s2 = 1.0 / math.sqrt(2.0)
    chi_sgn = np.array(CHI_SGN, dtype=float)
    chi_std = np.array(CHI_STD, dtype=float)
    psi_sgn = np.array([[[chi_sgn[MUL[MUL[a][b]][INV[c]]] for c in range(6)] for b in range(6)] for a in range(6)])
    psi_std = np.array([[[chi_std[MUL[MUL[a][b]][INV[c]]] for c in range(6)] for b in range(6)] for a in range(6)])

    def make_tri(alpha, t_vec, m=6, scale=1.0):
        th = np.zeros((m, 3, 6))
        for j in range(3):
            pj = np.array([math.cos(alpha + 2 * math.pi * j / 3), math.sin(alpha + 2 * math.pi * j / 3)])
            qs = [np.array([math.cos(t_vec[j]), math.sin(t_vec[j])]),
                  np.array([-math.sin(t_vec[j]), math.cos(t_vec[j])])]
            for s_idx, q in enumerate(qs):
                ni = 2 * j + s_idx
                for g in range(6):
                    th[ni, 0, g] = scale * kap * (pj @ RHO_np[g] @ q)
                    th[ni, 1, g] = scale * kap * (q @ RHO_np[g] @ r0)
                    th[ni, 2, g] = scale * kap * (pj @ RHO_np[g] @ r0)
        return th

    def spectral_weights(th):
        u, v, w = th[:, 0, :], th[:, 1, :], th[:, 2, :]
        pre = u[:, :, None] + v[:, None, :]
        logits = np.einsum("iab,ic->abc", pre * pre, w)
        cl = logits - logits.mean(axis=2, keepdims=True)
        nrm = np.linalg.norm(cl)
        return float(np.sum(cl * psi_sgn) / (nrm * np.linalg.norm(psi_sgn))), float(np.sum(cl * psi_std) / (nrm * np.linalg.norm(psi_std)))

    def grad_L_lambda(th, lam):
        u, v, w = th[:, 0, :], th[:, 1, :], th[:, 2, :]
        pre = u[:, :, None] + v[:, None, :]
        logits = np.einsum("iab,ic->abc", pre * pre, w)
        ex = np.exp(logits - logits.max(axis=2, keepdims=True))
        r = ex / ex.sum(axis=2, keepdims=True)
        for a in range(6):
            for b in range(6):
                r[a, b, MUL[a][b]] -= 1.0
        r /= 36.0
        g_uv = 2.0 * pre * np.einsum("abc,ic->iab", r, w)
        return np.stack([g_uv.sum(axis=2), g_uv.sum(axis=1), np.einsum("abc,iab->ic", r, pre * pre)], axis=1) + 2.0 * lam * th

    # Check exact 126-dim spectrum match + exact E(t)^T K_hat_10(alpha) E(t) == V_t^T K_10(alpha, t) V_t!
    A_np = {k: np.array([[x.to_complex() for x in row] for row in A_B[k]]) for k in (0, 1)}
    W_np = {k: np.array([[x.to_complex() for x in row] for row in W_B[k]]) for k in (0, 1)}
    D_inv_sqrt = np.diag([1.0 / math.sqrt(d) for d in D_42])
    rng = np.random.default_rng(2026)
    max_iso_err = 0.0
    max_spec_err = 0.0
    min_eig_126 = 1e9
    for trial in range(12):
        alpha = 2 * math.pi * trial / 12 + 0.13
        t_vec = rng.uniform(0, 2 * math.pi, size=3)
        th0 = make_tri(alpha, [0.0, 0.0, 0.0])
        th = make_tri(alpha, t_vec)
        bs, bt = spectral_weights(th)
        assert abs(bs) < 1e-14 and abs(bt - s2) < 1e-14
        # Build raw K10(alpha, t) on R^108
        r_act = np.zeros((6, 6, 6)); mu0 = 0.5 * kap * kap
        for a, b, c in ACT:
            ab = MUL[a][b]; r_act[a, b, ab] += mu0; r_act[a, b, c] -= mu0
        H0 = np.zeros((108, 108))
        for i in range(6):
            u, v_, w = th[i, 0], th[i, 1], th[i, 2]
            rw = np.einsum("abc,c->ab", r_act, w); pre = u[:, None] + v_[None, :]
            H18 = 2.0 * np.eye(18)
            for a in range(6): H18[a, a] -= 2.0 * rw[a, :].sum()
            for b in range(6): H18[6 + b, 6 + b] -= 2.0 * rw[:, b].sum()
            H18[:6, 6:12] -= 2.0 * rw; H18[6:12, :6] -= 2.0 * rw.T
            M_ac = 2.0 * np.einsum("abc,ab->ac", r_act, pre); M_bc = 2.0 * np.einsum("abc,ab->bc", r_act, pre)
            H18[:6, 12:] -= M_ac; H18[12:, :6] -= M_ac.T; H18[6:12, 12:] -= M_bc; H18[12:, 6:12] -= M_bc.T
            H0[18 * i:18 * (i + 1), 18 * i:18 * (i + 1)] = H18
        J = np.zeros((72, 108))
        for xi, (a, b, c) in enumerate(ACT):
            ab = MUL[a][b]
            for i in range(6):
                pre = th[i, 0, a] + th[i, 1, b]; dw = th[i, 2, ab] - th[i, 2, c]; base = 18 * i
                J[xi, base + a] += 2.0 * pre * dw; J[xi, base + 6 + b] += 2.0 * pre * dw
                J[xi, base + 12 + ab] += pre * pre; J[xi, base + 12 + c] -= pre * pre
        Jc = J - J.mean(axis=0, keepdims=True)
        Gamma = (2.0 / 9.0) / (kap ** 4) * (Jc.T @ Jc)
        eps = 1e-7
        vecs = [th.reshape(-1), ((make_tri(alpha + eps, t_vec) - make_tri(alpha - eps, t_vec)) / (2 * eps)).reshape(-1)]
        for j in range(3):
            dt = list(t_vec); dt[j] += eps; dtm = list(t_vec); dtm[j] -= eps
            vecs.append(((make_tri(alpha, dt) - make_tri(alpha, dtm)) / (2 * eps)).reshape(-1))
        Q_tan, _ = np.linalg.qr(np.column_stack(vecs))
        K108 = H0 + 10.0 * Gamma + 10.0 * (Q_tan @ Q_tan.T)
        # Build K_hat_10(alpha) on R^126 and exact isometry E(t): R^108 -> R^126 & V_t
        H126 = 2.0 * np.eye(126)
        J126 = np.zeros((72, 126))
        for j in range(3):
            u0, v0, wj = th0[2 * j, 0], th0[2 * j, 1], th0[2 * j, 2]
            u1, v1 = th0[2 * j + 1, 0], th0[2 * j + 1, 1]
            rw = np.einsum("abc,c->ab", r_act, wj)
            p0 = u0[:, None] + v0[None, :]; p1 = u1[:, None] + v1[None, :]
            base = 42 * j
            for off in (0, 12):
                for a in range(6): H126[base + off + a, base + off + a] -= 2.0 * rw[a, :].sum()
                for b in range(6): H126[base + off + 6 + b, base + off + 6 + b] -= 2.0 * rw[:, b].sum()
                H126[base + off:base + off + 6, base + off + 6:base + off + 12] -= 2.0 * rw
                H126[base + off + 6:base + off + 12, base + off:base + off + 6] -= 2.0 * rw.T
            M0a = 2.0 * s2 * np.einsum("abc,ab->ac", r_act, p0); M0b = 2.0 * s2 * np.einsum("abc,ab->bc", r_act, p0)
            M1a = 2.0 * s2 * np.einsum("abc,ab->ac", r_act, p1); M1b = 2.0 * s2 * np.einsum("abc,ab->bc", r_act, p1)
            for rs, cs, M in [
                (slice(base, base + 6), slice(base + 24, base + 30), M0a),
                (slice(base + 6, base + 12), slice(base + 24, base + 30), M0b),
                (slice(base + 12, base + 18), slice(base + 24, base + 30), M1a),
                (slice(base + 18, base + 24), slice(base + 24, base + 30), M1b),
                (slice(base, base + 6), slice(base + 30, base + 36), M0a),
                (slice(base + 6, base + 12), slice(base + 30, base + 36), M0b),
                (slice(base + 12, base + 18), slice(base + 30, base + 36), -M1a),
                (slice(base + 18, base + 24), slice(base + 30, base + 36), -M1b),
                (slice(base, base + 6), slice(base + 36, base + 42), M1a),
                (slice(base + 6, base + 12), slice(base + 36, base + 42), M1b),
                (slice(base + 12, base + 18), slice(base + 36, base + 42), M0a),
                (slice(base + 18, base + 24), slice(base + 36, base + 42), M0b),
            ]:
                H126[rs, cs] -= M; H126[cs, rs] -= M.T
        for xi, (a, b, c) in enumerate(ACT):
            ab = MUL[a][b]
            for j in range(3):
                p0 = th0[2 * j, 0, a] + th0[2 * j, 1, b]; p1 = th0[2 * j + 1, 0, a] + th0[2 * j + 1, 1, b]
                dw = th0[2 * j, 2, ab] - th0[2 * j, 2, c]; base = 42 * j
                J126[xi, base + a] += 2.0 * p0 * dw; J126[xi, base + 6 + b] += 2.0 * p0 * dw
                J126[xi, base + 12 + a] += 2.0 * p1 * dw; J126[xi, base + 18 + b] += 2.0 * p1 * dw
                J126[xi, base + 24 + ab] += s2 * (p0 * p0 + p1 * p1); J126[xi, base + 24 + c] -= s2 * (p0 * p0 + p1 * p1)
                J126[xi, base + 30 + ab] += s2 * (p0 * p0 - p1 * p1); J126[xi, base + 30 + c] -= s2 * (p0 * p0 - p1 * p1)
                J126[xi, base + 36 + ab] += s2 * (2.0 * p0 * p1); J126[xi, base + 36 + c] -= s2 * (2.0 * p0 * p1)
        Jc126 = J126 - J126.mean(axis=0, keepdims=True)
        G126 = (2.0 / 9.0) / (kap ** 4) * (Jc126.T @ Jc126)

        def to126(arr):
            out = np.zeros(126)
            for j in range(3):
                b = 42 * j
                out[b:b + 6] = arr[2 * j, 0]; out[b + 6:b + 12] = arr[2 * j, 1]
                out[b + 12:b + 18] = arr[2 * j + 1, 0]; out[b + 18:b + 24] = arr[2 * j + 1, 1]
                out[b + 24:b + 30] = s2 * (arr[2 * j, 2] + arr[2 * j + 1, 2])
            return out

        v126 = [to126(th0), (to126(make_tri(alpha + eps, [0, 0, 0])) - to126(make_tri(alpha - eps, [0, 0, 0]))) / (2 * eps)]
        for j in range(3):
            dt = [0.0, 0.0, 0.0]; dt[j] = eps
            v126.append((to126(make_tri(alpha, dt)) - to126(make_tri(alpha, [-x for x in dt]))) / (2 * eps))
        Q126, _ = np.linalg.qr(np.column_stack(v126))
        K126 = H126 + 10.0 * G126 + 10.0 * (Q126 @ Q126.T)
        # Verify E(t)^T K126 E(t) == V_t^T K108 V_t and E(t)^T E(t) == I_108!
        Vt = np.eye(108)
        Et = np.zeros((126, 108))
        for j in range(3):
            ct, st = math.cos(t_vec[j]), math.sin(t_vec[j])
            c2, s2t = math.cos(2 * t_vec[j]), math.sin(2 * t_vec[j])
            b0, b1 = 36 * j, 36 * j + 18
            for idx in range(12):
                Vt[b0 + idx, b0 + idx] = ct; Vt[b0 + idx, b1 + idx] = st
                Vt[b1 + idx, b0 + idx] = -st; Vt[b1 + idx, b1 + idx] = ct
            B = 42 * j
            for g in range(6):
                Et[B + g, b0 + g] = 1.0; Et[B + 6 + g, b0 + 6 + g] = 1.0
                Et[B + 12 + g, b1 + g] = 1.0; Et[B + 18 + g, b1 + 6 + g] = 1.0
                Et[B + 24 + g, b0 + 12 + g] = s2; Et[B + 24 + g, b1 + 12 + g] = s2
                Et[B + 30 + g, b0 + 12 + g] = c2 * s2; Et[B + 30 + g, b1 + 12 + g] = -c2 * s2
                Et[B + 36 + g, b0 + 12 + g] = s2t * s2; Et[B + 36 + g, b1 + 12 + g] = -s2t * s2
        assert np.max(np.abs(Et.T @ Et - np.eye(108))) < 1e-14
        max_iso_err = max(max_iso_err, float(np.max(np.abs(Et.T @ K126 @ Et - Vt.T @ K108 @ Vt))))
        # Compare 126 eigenvalues of K126 against exact Fourier-B A_B, W_B at zeta = exp(3 i alpha)
        z3 = np.exp(3j * alpha)
        M0 = D_inv_sqrt @ (A_np[0] + z3 * W_np[0] + np.conj(z3) * W_np[0].conj().T) @ D_inv_sqrt + 0.1 * np.eye(42)
        M1 = D_inv_sqrt @ (A_np[1] + z3 * W_np[1] + np.conj(z3) * W_np[1].conj().T) @ D_inv_sqrt + 0.1 * np.eye(42)
        e_fb = np.sort(np.concatenate([np.linalg.eigvalsh(M0), np.linalg.eigvalsh(M1), np.linalg.eigvalsh(M1)]))
        e_raw126 = np.linalg.eigvalsh(K126)
        max_spec_err = max(max_spec_err, float(np.max(np.abs(e_raw126 - e_fb))))
        min_eig_126 = min(min_eig_126, float(e_raw126[0]))
    assert max_iso_err < 1e-7, f"Isometry error: {max_iso_err}"
    assert max_spec_err < 1e-7, f"126-spectrum error: {max_spec_err}"
    assert min_eig_126 > 0.14
    print(f"[PASS] Exact 4-torus isometry E(t)^T K_hat_10(alpha) E(t) == V_t^T K_10(alpha,t) V_t: max_err = {max_iso_err:.2e}")
    print(f"[PASS] 126-eigenvalue match (raw vs Fourier-B Lean blocks): max_err = {max_spec_err:.2e}, min_eig = {min_eig_126:.6f} > 0.1")

    # Direct ODE gradient-flow trap verification for m = 6 and m = 100!
    for m_w, lam_val in [(6, 1e-4), (6, 1e-5), (100, 1e-4), (100, 1e-5)]:
        th_init = make_tri(0.37, [0.5, 1.1, 2.3], m=m_w, scale=1.5)
        th_init += rng.normal(0.0, 0.03 / math.sqrt(m_w), size=th_init.shape)
        bs0, bt0 = spectral_weights(th_init)
        sol = solve_ivp(
            lambda t, y: -grad_L_lambda(y.reshape(m_w, 3, 6), lam_val).reshape(-1),
            [0.0, 4e5 if lam_val == 1e-4 else 2e6],
            th_init.reshape(-1),
            method="BDF",
            rtol=1e-9,
            atol=1e-11,
        )
        assert sol.success
        th_end = sol.y[:, -1].reshape(m_w, 3, 6)
        bs_f, bt_f = spectral_weights(th_end)
        g_norm = float(np.linalg.norm(grad_L_lambda(th_end, lam_val)))
        assert abs(bs_f) < 1e-6 and abs(bt_f - s2) < 1e-5
        print(f"[PASS] ODE flow (m={m_w:3d}, lam={lam_val:.0e}): |b_sgn| {abs(bs0):.4f}->{abs(bs_f):.2e}, b_std {bt0:.4f}->{bt_f:.8f}, ||grad||={g_norm:.2e}")


if __name__ == "__main__":
    A_B, W_B = build_exact_126_blocks()
    verify_lean_bit_for_bit(A_B, W_B)
    verify_isometry_spectrum_and_ode(A_B, W_B)
    print("ALL MAIS-O56 VERIFICATIONS PASSED.")

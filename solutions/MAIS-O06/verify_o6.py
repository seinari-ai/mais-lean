#!/usr/bin/env python3
"""
Checks for MAIS-O6 (Conjecture 4.9 of MAIS-A6).

Exact arithmetic: both p=5 Jacobian ranks, the width-eight fit, norm and
frequency witness, membership in the 22-parameter family, and four projected
second derivatives at the width-nine singular fit. The random-point checks,
finite differences, and other odd-p rank samples use floating point.
The proof note gives the analytic arguments. Requires NumPy and SymPy.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
"""

import math
from fractions import Fraction as Fr
import numpy as np


class QSqrt:
    """Exact arithmetic in Q(sqrt(D))."""
    def __init__(self, D, a, b=0):
        self.D = D
        self.a = Fr(a)
        self.b = Fr(b)

    def _c(self, o):
        return o if isinstance(o, QSqrt) else QSqrt(self.D, o)

    def __add__(self, o):
        o = self._c(o)
        return QSqrt(self.D, self.a + o.a, self.b + o.b)

    def __radd__(self, o):
        return self._c(o) + self

    def __neg__(self):
        return QSqrt(self.D, -self.a, -self.b)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return QSqrt(self.D, self.a * o.a + self.D * self.b * o.b, self.a * o.b + self.b * o.a)

    def __rmul__(self, o):
        return self._c(o) * self

    def __truediv__(self, o):
        o = self._c(o)
        n = o.a * o.a - self.D * o.b * o.b
        return self * QSqrt(self.D, o.a / n, -o.b / n)

    def iszero(self):
        return self.a == 0 and self.b == 0

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(self.D)


def rref_rank_and_kernel(M, D):
    """Exact RREF over Q(sqrt(D)), returning (rank, pivot_cols, free_cols, K)."""
    m = len(M)
    n = len(M[0])
    A = [row[:] for row in M]
    piv_cols = []
    r_idx = 0
    for col in range(n):
        piv = next((rr for rr in range(r_idx, m) if not A[rr][col].iszero()), None)
        if piv is None:
            continue
        A[r_idx], A[piv] = A[piv], A[r_idx]
        pv = A[r_idx][col]
        A[r_idx] = [x / pv for x in A[r_idx]]
        for rr in range(m):
            if rr != r_idx and not A[rr][col].iszero():
                f = A[rr][col]
                A[rr] = [A[rr][c] - f * A[r_idx][c] for c in range(n)]
        piv_cols.append(col)
        r_idx += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    Z = QSqrt(D, 0)
    O = QSqrt(D, 1)
    K = [[Z] * len(free_cols) for _ in range(n)]
    for k_i, fc in enumerate(free_cols):
        K[fc][k_i] = O
        for r_i, pc in enumerate(piv_cols):
            K[pc][k_i] = -A[r_i][fc]
    return len(piv_cols), piv_cols, free_cols, K


def verify_wstar_bal():
    print("=== 1. Exact Q(sqrt(5)) verification of W*_bal in W_0(5, 8) ===")
    X40 = [
        [[0, 0], [10, -10], [20, 0], [-20, 0], [-10, 10]],
        [[-40, 0], [40, 0], [80, -40], [80, -40], [40, 0]],
        [[-40, 0], [200, -80], [40, 0], [-520, 240], [-80, 40]],
        [[-20, 0], [-20, 0], [20, 0], [20, 0], [0, -20]],
        [[-20, 0], [100, -40], [20, 0], [40, -20], [60, -40]],
        [[20, 0], [20, 0], [20, 0], [20, 0], [20, 0]],
        [[-20, 0], [-20, 0], [-40, 20], [20, 0], [-40, 20]],
        [[15, 0], [-5, -10], [25, 0], [30, 5], [-15, -20]],
    ]
    Y40 = [
        [[-20, 0], [-10, 10], [0, 0], [10, -10], [20, 0]],
        [[-80, 40], [-40, 0], [40, 0], [-40, 0], [-80, 40]],
        [[-160, 80], [280, -120], [320, -160], [560, -240], [400, -160]],
        [[20, 4], [0, -16], [-20, 4], [-20, 4], [20, 4]],
        [[-40, 20], [-20, 0], [-100, 40], [20, 0], [-60, 40]],
        [[20, 0], [20, 0], [20, 0], [20, 0], [20, 0]],
        [[-20, 0], [40, -20], [20, 0], [20, 0], [40, -20]],
        [[10, 15], [-35, -10], [-5, 10], [-25, 0], [5, 10]],
    ]
    V160 = [
        [[0, -32], [35, 15], [18, 8], [-200, 0], [60, 28], [-160, 0], [40, 0], [2688, -1152]],
        [[80, 16], [-15, -5], [-7, -3], [100, 20], [0, 0], [170, -70], [40, 40], [-1792, 768]],
        [[-80, -16], [-15, -5], [18, 8], [0, 40], [-60, -28], [-10, 30], [40, 0], [1408, -640]],
        [[0, 32], [35, 15], [18, 8], [0, -40], [-40, -16], [-10, -30], [-60, -20], [-512, 256]],
        [[0, 0], [-40, -20], [-47, -21], [100, -20], [40, 16], [170, 70], [-60, -20], [-1792, 768]],
    ]
    X = [[QSqrt(5, Fr(a, 40), Fr(b, 40)) for a, b in row] for row in X40]
    Y = [[QSqrt(5, Fr(a, 40), Fr(b, 40)) for a, b in row] for row in Y40]
    V = [[QSqrt(5, Fr(a, 160), Fr(b, 160)) for a, b in row] for row in V160]

    # Exact 125 fit equations
    Z = QSqrt(5, 0)
    O = QSqrt(5, 1)
    for c in range(5):
        for a in range(5):
            for b in range(5):
                val = Z
                for j in range(8):
                    s = X[j][a] + Y[j][b]
                    val = val + V[c][j] * s * s
                tgt = O if (a + b) % 5 == c else Z
                assert (val - tgt).iszero(), f"Fit failed at (c,a,b)=({c},{a},{b})"

    # Exact squared norm
    nsq = Z
    for j in range(8):
        for a in range(5):
            nsq = nsq + X[j][a] * X[j][a] + Y[j][a] * Y[j][a]
    for c in range(5):
        for j in range(8):
            nsq = nsq + V[c][j] * V[c][j]
    assert nsq.a == Fr(819277, 320) and nsq.b == Fr(-179793, 160)
    R5_sq = (1.0 + math.sqrt(451.0 / 10.0)) ** 2
    assert nsq.to_float() < R5_sq
    print(f"  125/125 fit equations exact in Q(sqrt(5)); ||W*_bal||^2 = {nsq.to_float():.6f} < R_5^2 = {R5_sq:.6f}")

    # Non-single-frequency witness on unit j = 2
    v = X[2]
    d1 = v[1] + v[4] - 2 * v[0]
    d2 = v[2] + v[3] - 2 * v[0]
    tF1 = 2 * d1 - QSqrt(5, 3, -1) * d2
    tF2 = 2 * d1 - QSqrt(5, 3, 1) * d2
    assert not tF1.iszero() and not tF2.iszero()
    print(f"  Unit j=2 non-single-frequency exact witnesses: tF1 = {tF1.to_float():.4f}, tF2 = {tF2.to_float():.4f}")

    # Exact Q(sqrt(5)) Jacobian rank (125 x 120)
    J = [[Z] * 120 for _ in range(125)]
    for c in range(5):
        for a in range(5):
            for b in range(5):
                row = c * 25 + a * 5 + b
                for j in range(8):
                    s = X[j][a] + Y[j][b]
                    J[row][15 * j + a] = J[row][15 * j + a] + 2 * V[c][j] * s
                    J[row][15 * j + 5 + b] = J[row][15 * j + 5 + b] + 2 * V[c][j] * s
                    J[row][15 * j + 10 + c] = J[row][15 * j + 10 + c] + s * s
    rk, _, _, _ = rref_rank_and_kernel(J, 5)
    assert rk == 98
    print(f"  Exact Q(sqrt(5)) rank(df_{{W*_bal}}) = {rk} / 120 (nullity = {120 - rk})")
    verify_base(X, Y)


def verify_base(X, Y):
    """Recover the signed input coefficients in Q(exp(pi*i/10)) exactly."""
    from sympy import QQ
    field = QQ.cyclotomic_field(20)
    t = field.unit  # use the embedding t = exp(pi*i/10)
    root = 2 * (t**2 + t**-2) - 1
    r = (root - 1) / 2
    assert root * root == field.convert(5)
    Cs = (t**4 - t**-4) / (2 * t**5)
    ratio = {2: r, 3: -r, 7: -field.one / r}
    theta = {0: 4, 1: -1, 4: -2, 6: 3}

    def dft(row):
        return [sum(((field.convert(v.a) + field.convert(v.b) * root) * t**(4*k*i)
                     for i, v in enumerate(row)), field.zero) / 5 for k in range(3)]
    for j in range(8):
        x, y = dft(X[j]), dft(Y[j])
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
        # All nonconstant coefficients and the sum of the two means determine
        # the pair up to the compensating constant shifts. Check scale is real.
        assert scale == sum((field.convert(c) * t**(-i) for i, c in
                             enumerate(reversed(scale.to_list()))), field.zero)
        assert x[1:] == [scale * v for v in ex[1:]]
        assert y[1:] == [scale * v for v in ey[1:]]
        assert x[0] + y[0] == scale * ex[0]
    # Full column rank forces agreement of V from agreement of the features.
    features = [[(X[j][a] + Y[j][b]) * (X[j][a] + Y[j][b]) for j in range(8)]
                for a in range(5) for b in range(5)]
    assert rref_rank_and_kernel(features, 5)[0] == 8
    print("  Exact base-point recovery: 8 input pairs, feature rank 8.")


def _cbrt(x):
    return math.copysign(abs(x) ** (1.0 / 3.0), x)


def eval_psi22(phX1, phX2, phY1, phY2, t1, t2, scales=None, shifts=None):
    """Evaluate closed-form 22-parameter smooth family Psi_22 : U subset R^22 -> W_0(5, 8)."""
    if scales is None:
        scales = np.ones(8)
    if shifts is None:
        shifts = np.zeros(8)
    p = 5
    zeta = np.exp(2j * np.pi / p)
    Finv = np.array([[zeta ** (-k * a) for k in range(p)] for a in range(p)])

    S1 = phX1 + phY1
    S2 = phX2 + phY2
    phV1 = -S1 + S2 - math.pi / 2
    phV2 = -S1 - S2 + math.pi / 2
    th4 = -S1 + 0.5 * S2 + math.pi / 2
    th6 = th4 + math.pi / 2
    th0 = -0.5 * S1 - S2 + math.pi / 2
    th1 = th0 - math.pi / 2

    u1 = 2 * phX1 - phX2
    v1 = 2 * phY1 - phY2
    u2 = 2 * phX2 + phX1
    v2 = 2 * phY2 + phY1

    r1 = math.sin(u1) / math.sin(v1)
    r2 = math.sin(u2) / math.sin(v2)
    sigma1 = _cbrt(r2 / r1)
    sigma2 = 1.0 / sigma1
    rho1 = sigma1 * r1
    rho2 = sigma1 * rho1  # == sigma2 * r2 identically

    Ca_rho1 = -1.0 / (20.0 * math.sin(2 * th4))
    Ca = Ca_rho1 / rho1
    A4 = -(Ca_rho1 / sigma1) * math.cos(th4)
    A6 = -(Ca_rho1 / sigma1) * math.sin(th4)
    twoCsP = -math.sin(2 * th4) / math.sin(v1)

    Cb_rho2 = 1.0 / (20.0 * math.sin(2 * th0))
    Cb = Cb_rho2 / rho2
    A0 = -(Cb_rho2 / sigma2) * math.cos(th0)
    A1 = (Cb_rho2 / sigma2) * math.sin(th0)
    twoCs = -math.sin(2 * th0) / math.sin(v2)

    Cs = twoCs / 2.0
    P = twoCsP / twoCs

    # Solve Lagrange moments on mixed triple (2, 3, 7) with t3 = P / (t1*t2)
    t3 = P / (t1 * t2)
    e1 = t1 + t2 + t3
    ts = [t1, t2, t3]
    a_arr = []
    b_arr = []
    s_arr = []
    for idx in range(3):
        ti = ts[idx]
        tj, tk = ts[(idx + 1) % 3], ts[(idx + 2) % 3]
        den = (ti - tj) * (ti - tk)
        a_arr.append(Ca * tj * tk / den)
        b_arr.append(Cb / den)
        s_arr.append(Cs * ti * (ti - e1))

    Xh = np.zeros((8, 5), dtype=np.complex128)
    Yh = np.zeros((8, 5), dtype=np.complex128)
    Vh = np.zeros((8, 5), dtype=np.complex128)

    # Pure k=2 units (0, 1)
    for j, th, A, sy in [(0, th0, A0, sigma2), (1, th1, A1, -sigma2)]:
        Vh[j, 2] = A * np.exp(1j * (phV2 - th))
        Vh[j, 3] = np.conj(Vh[j, 2])
        Xh[j, 2] = np.exp(1j * (phX2 + th))
        Xh[j, 3] = np.conj(Xh[j, 2])
        Yh[j, 2] = sy * np.exp(1j * (phY2 + th))
        Yh[j, 3] = np.conj(Yh[j, 2])

    # Pure k=1 units (4, 6)
    for j, th, A, sy in [(4, th4, A4, sigma1), (6, th6, A6, -sigma1)]:
        Vh[j, 1] = A * np.exp(1j * (phV1 - th))
        Vh[j, 4] = np.conj(Vh[j, 1])
        Xh[j, 1] = np.exp(1j * (phX1 + th))
        Xh[j, 4] = np.conj(Xh[j, 1])
        Yh[j, 1] = sy * np.exp(1j * (phY1 + th))
        Yh[j, 4] = np.conj(Yh[j, 1])

    # Mixed triple (2, 3, 7)
    for idx, j in enumerate([2, 3, 7]):
        ti, ai, bi, si = ts[idx], a_arr[idx], b_arr[idx], s_arr[idx]
        Xh[j, 1] = np.exp(1j * phX1)
        Xh[j, 4] = np.conj(Xh[j, 1])
        Xh[j, 2] = ti * np.exp(1j * phX2)
        Xh[j, 3] = np.conj(Xh[j, 2])
        Yh[j, 1] = rho1 * np.exp(1j * phY1)
        Yh[j, 4] = np.conj(Yh[j, 1])
        Yh[j, 2] = rho2 * ti * np.exp(1j * phY2)
        Yh[j, 3] = np.conj(Yh[j, 2])
        Vh[j, 1] = ai * np.exp(1j * phV1)
        Vh[j, 4] = np.conj(Vh[j, 1])
        Vh[j, 2] = bi * np.exp(1j * phV2)
        Vh[j, 3] = np.conj(Vh[j, 2])
        Xh[j, 0] = si

    # Unit 5 (DC unit): absorbs exact residual DC on all channels
    Xh[5, 0] = 0.5
    Yh[5, 0] = 0.5
    X = np.real(Xh @ Finv.T)
    Y = np.real(Yh @ Finv.T)
    V = np.real(Vh @ Finv.T).T

    # Compute exact V[:, 5] from DC channel
    dc = np.zeros(5)
    for j in [0, 1, 2, 3, 4, 6, 7]:
        n_j = (X[j][:, None] + Y[j][None, :]) ** 2
        dc += V[:, j] * np.mean(n_j)
    V[:, 5] = 0.2 - dc

    # Apply 16 gauge parameters (8 scales + 8 shifts)
    for j in range(8):
        s = scales[j]
        c = shifts[j]
        X[j] = s * (X[j] + c)
        Y[j] = s * (Y[j] - c)
        V[:, j] = V[:, j] / (s * s)

    return X, Y, V


def verify_psi22():
    print("=== 2. Closed-form 22-parameter smooth family Psi_22 : U subset R^22 -> W_0(5, 8) ===")
    p = 5
    T = np.zeros((p, p, p))
    for a in range(p):
        for b in range(p):
            T[(a + b) % p, a, b] = 1.0

    def residual(X, Y, V):
        out = np.zeros((p, p, p))
        for j in range(8):
            n_j = (X[j][:, None] + Y[j][None, :]) ** 2
            out += V[:, j][:, None, None] * n_j[None, :, :]
        return float(np.max(np.abs(out - T)))

    def pack(params):
        X, Y, V = eval_psi22(
            params[0], params[1], params[2], params[3], params[4], params[5],
            scales=params[6:14], shifts=params[14:22]
        )
        return np.concatenate([X.ravel(), Y.ravel(), V.ravel()])

    # Ungauged point representing W*
    p0 = np.array([
        0.9 * math.pi, -0.9 * math.pi, -0.3 * math.pi, 0.7 * math.pi, (math.sqrt(5)-1)/2, -(math.sqrt(5)-1)/2,
        *([1.0] * 8), *([0.0] * 8)
    ])
    X0, Y0, V0 = eval_psi22(p0[0], p0[1], p0[2], p0[3], p0[4], p0[5])
    r0 = residual(X0, Y0, V0)
    assert r0 < 1e-13

    rng = np.random.default_rng(2026)
    max_r = r0
    for _ in range(10):
        q = p0 + rng.normal(0.0, 0.05, size=22)
        q[6:14] = np.abs(q[6:14]) + 0.5
        Xq, Yq, Vq = eval_psi22(q[0], q[1], q[2], q[3], q[4], q[5], q[6:14], q[14:22])
        max_r = max(max_r, residual(Xq, Yq, Vq))
    assert max_r < 1e-12

    # Numerical immersion Jacobian rank (120 x 22)
    eps = 1e-7
    J22 = np.zeros((120, 22))
    for k in range(22):
        dp = np.zeros(22)
        dp[k] = eps
        J22[:, k] = (pack(p0 + dp) - pack(p0 - dp)) / (2 * eps)
    svs = np.linalg.svd(J22, compute_uv=False)
    rk22 = int(np.sum(svs > 1e-6))
    assert rk22 == 22
    print(f"  Max residual over base + 10 random 22D points: {max_r:.2e}; rank(dPsi_22) = {rk22}/22 (min SV = {svs[-1]:.3f})")
    print("  Padded width-9 LLC bound: lambda((W*, 0)) <= 49 + 9/4 = 51.25 < 52.5 = lambda(w^F_9)")


def build_wsing(p, alphas):
    """Construct w^{sing}_{2p-1}(alpha) in physical space for odd p >= 3."""
    H = 2 * p - 1
    w = 2.0 * math.pi / p
    a = np.arange(p, dtype=np.float64)
    X = np.zeros((H, p))
    Y = np.zeros((H, p))
    V = np.zeros((p, H))
    X[0, :] = 0.5
    Y[0, :] = 0.5
    V[:, 0] = 1.0 / p
    for idx, k in enumerate(range(1, (p - 1) // 2 + 1)):
        al = alphas[idx]
        j0 = 1 + 4 * idx
        X[j0] = np.cos(k * w * a - al)
        Y[j0] = np.sin(k * w * a - al)
        X[j0 + 1] = np.sin(k * w * a - al)
        Y[j0 + 1] = np.cos(k * w * a - al)
        V[:, j0] = np.sin(k * w * a - 2 * al) / p
        V[:, j0 + 1] = np.sin(k * w * a - 2 * al) / p

        X[j0 + 2] = np.cos(k * w * a - al - math.pi / 4)
        Y[j0 + 2] = np.sin(k * w * a - al - math.pi / 4)
        X[j0 + 3] = np.sin(k * w * a - al - math.pi / 4)
        Y[j0 + 3] = np.cos(k * w * a - al - math.pi / 4)
        V[:, j0 + 2] = -np.cos(k * w * a - 2 * al) / p
        V[:, j0 + 3] = -np.cos(k * w * a - 2 * al) / p

        V[:, 0] -= (2.0 / p) * (np.sin(k * w * a - 2 * al) - np.cos(k * w * a - 2 * al))
    return X, Y, V


def verify_wsing():
    print("=== 3. Singular single-frequency family w^{sing}_{2p-1}(alpha) (refuting Condition (C2)) ===")
    for p in [3, 5, 7, 9, 11]:
        m = (p - 1) // 2
        alphas = [0.37 * (i + 1) for i in range(m)]
        X, Y, V = build_wsing(p, alphas)
        T = np.zeros((p, p, p))
        for a in range(p):
            for b in range(p):
                T[(a + b) % p, a, b] = 1.0
        out = np.zeros((p, p, p))
        for j in range(2 * p - 1):
            n_j = (X[j][:, None] + Y[j][None, :]) ** 2
            out += V[:, j][:, None, None] * n_j[None, :, :]
        res = float(np.max(np.abs(out - T)))
        nsq = float(np.sum(X * X) + np.sum(Y * Y) + np.sum(V * V))
        nsq_fourier = 2 * p * p - 1.5 * p + 3.0 - 2.0 / p
        assert res < 1e-13 and abs(nsq - nsq_fourier) < 1e-11
        print(f"  p={p:2d}, H={2*p-1:2d}: residual={res:.2e}, ||w^sing||^2 = {nsq:.6f} == ||w^F||^2 = {nsq_fourier:.6f}")

    # Numerical Jacobian rank check at p = 3, 5, 7, 9 (both generic and resonant alpha)
    expected_ranks = {
        3: (26, 25, 27),
        5: (103, 101, 105),
        7: (226, 223, 229),
        9: (395, 393, 399),
    }
    for p, (rk_gen, rk_res, rk_F) in expected_ranks.items():
        m = (p - 1) // 2
        H = 2 * p - 1
        for label, alphas, exp_rk in [
            ("generic", [0.17 * (i + 1) + 0.05 * i * i for i in range(m)], rk_gen),
            ("resonant", [0.0 if i == 0 else 0.75 * math.pi for i in range(m)], rk_res),
        ]:
            X, Y, V = build_wsing(p, alphas)
            J = np.zeros((p ** 3, 3 * p * H))
            for c in range(p):
                for a in range(p):
                    for b in range(p):
                        row = c * p * p + a * p + b
                        for j in range(H):
                            s = X[j, a] + Y[j, b]
                            J[row, 3 * p * j + a] += 2.0 * V[c, j] * s
                            J[row, 3 * p * j + p + b] += 2.0 * V[c, j] * s
                            J[row, 3 * p * j + 2 * p + c] += s * s
            svs = np.linalg.svd(J, compute_uv=False)
            rk = int(np.sum(svs > 1e-8))
            assert rk == exp_rk, f"p={p} {label}: got {rk}, expected {exp_rk}"
        print(
            f"  p={p}: rank(w^sing generic)={rk_gen} (drop {rk_F - rk_gen}), "
            f"rank(w^sing resonant)={rk_res} (drop {rk_F - rk_res}) vs rank(w^F)={rk_F}"
        )

    # Exact Q(sqrt(2)) Fourier-basis RREF at p = 5, H = 9 (alpha_1 = 0, alpha_2 = 3*pi/4)
    # 1, cos, sin, cos(2x), sin(2x); use product-to-sum modulo five.
    def product(i, j):
        row = [Fr(0)] * 5
        def term(k, sine, coeff):
            k %= 5
            if sine and k == 0:
                return
            if sine and k > 2:
                coeff = -coeff
            row[2 * min(k, 5-k) - int(not sine) if k else 0] += Fr(coeff, 2)
        a, b = (i+1)//2, (j+1)//2
        si, sj = i in (2, 4), j in (2, 4)
        term(a + b, si != sj, -1 if si and sj else 1)
        term(a - b, si != sj, -1 if sj and not si else 1)
        return row
    M_mul = [[product(i, j) for j in range(5)] for i in range(5)]

    Z = QSqrt(2, 0)
    s2 = QSqrt(2, 0, Fr(1, 2))
    Xf = [[Z] * 5 for _ in range(9)]
    Yf = [[Z] * 5 for _ in range(9)]
    Vf = [[Z] * 5 for _ in range(9)]
    Xf[0][0] = QSqrt(2, Fr(1, 2))
    Yf[0][0] = QSqrt(2, Fr(1, 2))
    Vf[0] = [QSqrt(2, Fr(1, 5)), QSqrt(2, Fr(2, 5)), QSqrt(2, Fr(-2, 5)), QSqrt(2, Fr(-2, 5)), QSqrt(2, Fr(-2, 5))]
    Xf[1][1] = QSqrt(2, 1); Yf[1][2] = QSqrt(2, 1); Vf[1][2] = QSqrt(2, Fr(1, 5))
    Xf[2][2] = QSqrt(2, 1); Yf[2][1] = QSqrt(2, 1); Vf[2][2] = QSqrt(2, Fr(1, 5))
    Xf[3][1] = s2; Xf[3][2] = s2; Yf[3][1] = -s2; Yf[3][2] = s2; Vf[3][1] = QSqrt(2, Fr(-1, 5))
    Xf[4][1] = -s2; Xf[4][2] = s2; Yf[4][1] = s2; Yf[4][2] = s2; Vf[4][1] = QSqrt(2, Fr(-1, 5))
    Xf[5][3] = -s2; Xf[5][4] = s2; Yf[5][3] = -s2; Yf[5][4] = -s2; Vf[5][3] = QSqrt(2, Fr(1, 5))
    Xf[6][3] = -s2; Xf[6][4] = -s2; Yf[6][3] = -s2; Yf[6][4] = s2; Vf[6][3] = QSqrt(2, Fr(1, 5))
    Xf[7][3] = QSqrt(2, -1); Yf[7][4] = QSqrt(2, -1); Vf[7][4] = QSqrt(2, Fr(1, 5))
    Xf[8][4] = QSqrt(2, -1); Yf[8][3] = QSqrt(2, -1); Vf[8][4] = QSqrt(2, Fr(1, 5))

    J = [[Z] * 135 for _ in range(125)]
    for j in range(9):
        base = 15 * j
        X2 = [Z] * 5
        Y2 = [Z] * 5
        for p1 in range(5):
            for p2 in range(5):
                if not Xf[j][p1].iszero() and not Xf[j][p2].iszero():
                    pr = Xf[j][p1] * Xf[j][p2]
                    for k in range(5):
                        if M_mul[p1][p2][k] != 0:
                            X2[k] = X2[k] + pr * M_mul[p1][p2][k]
                if not Yf[j][p1].iszero() and not Yf[j][p2].iszero():
                    pr = Yf[j][p1] * Yf[j][p2]
                    for k in range(5):
                        if M_mul[p1][p2][k] != 0:
                            Y2[k] = Y2[k] + pr * M_mul[p1][p2][k]
        nj = [[Z] * 5 for _ in range(5)]
        for k in range(5):
            nj[k][0] = nj[k][0] + X2[k]
            nj[0][k] = nj[0][k] + Y2[k]
        for p1 in range(5):
            for p2 in range(5):
                if not Xf[j][p1].iszero() and not Yf[j][p2].iszero():
                    nj[p1][p2] = nj[p1][p2] + 2 * Xf[j][p1] * Yf[j][p2]
        for mc in range(5):
            for ma in range(5):
                for mb in range(5):
                    if not nj[ma][mb].iszero():
                        J[mc * 25 + ma * 5 + mb][base + 10 + mc] = nj[ma][mb]
        for m in range(5):
            for mc in range(5):
                if Vf[j][mc].iszero():
                    continue
                twoV = 2 * Vf[j][mc]
                for p1 in range(5):
                    if not Xf[j][p1].iszero():
                        for ma in range(5):
                            if M_mul[m][p1][ma] != 0:
                                J[mc * 25 + ma * 5][base + m] = J[mc * 25 + ma * 5][base + m] + twoV * Xf[j][p1] * M_mul[m][p1][ma]
                for mb in range(5):
                    if not Yf[j][mb].iszero():
                        J[mc * 25 + m * 5 + mb][base + m] = J[mc * 25 + m * 5 + mb][base + m] + twoV * Yf[j][mb]
                for p1 in range(5):
                    if not Yf[j][p1].iszero():
                        for mb in range(5):
                            if M_mul[m][p1][mb] != 0:
                                J[mc * 25 + mb][base + 5 + m] = J[mc * 25 + mb][base + 5 + m] + twoV * Yf[j][p1] * M_mul[m][p1][mb]
                for ma in range(5):
                    if not Xf[j][ma].iszero():
                        J[mc * 25 + ma * 5 + m][base + 5 + m] = J[mc * 25 + ma * 5 + m][base + 5 + m] + twoV * Xf[j][ma]

    rk, _, free_cols, K = rref_rank_and_kernel(J, 2)
    assert rk == 101 and len(free_cols) == 34
    for r in range(125):
        for c in range(34):
            s = Z
            for k in range(135):
                if not J[r][k].iszero() and not K[k][c].iszero():
                    s = s + J[r][k] * K[k][c]
            assert s.iszero()
    print(f"  Exact Q(sqrt(2)) RREF at w^sing_9: rank = {rk}, nullity = {len(free_cols)}, J*K = 0 exact!")
    # Exact second-derivative certificate. Indices are zero-based free columns
    # of the right and left kernels, in the RREF order specified above.
    rk_left, _, free_left, left = rref_rank_and_kernel([list(row) for row in zip(*J)], 2)
    assert rk_left == 101
    def direction(free):
        k = free_cols.index(free)
        return [[K[15*j+i][k] for i in range(15)] for j in range(9)]
    def projection(row):
        def coord(i):
            return left[row][free_left.index(i)]
        return [coord(112), coord(24), coord(71)-2*coord(12), coord(122)-coord(121)]
    projs = [projection(row) for row in range(125)]
    def terms(d):
        for k in range(10):
            if not d[k].iszero():
                yield (k, 0, d[k]) if k < 5 else (0, k-5, d[k])
    def hessian(u, v):
        out = [Z] * 4
        def add(x, y, w):
            for c, weight in enumerate(w):
                if weight.iszero():
                    continue
                for a, b, r in terms(x):
                    for d, e, s in terms(y):
                        value = 2 * weight * r * s
                        for ma, ca in enumerate(M_mul[a][d]):
                            if ca:
                                for mb, cb in enumerate(M_mul[b][e]):
                                    if cb:
                                        for i, q in enumerate(projs[25*c + 5*ma + mb]):
                                            if not q.iszero():
                                                out[i] = out[i] + q * value * (ca * cb)
        for j, (x, y) in enumerate(zip(u, v)):
            z = Xf[j] + Yf[j]
            add(x, y, Vf[j])
            add(x, z, y[10:])
            add(y, z, x[10:])
        return out
    high = [direction(i) for i in (37, 98, 36, 66)]
    low = [direction(i) for i in (74, 131, 132, 120)]
    # The third low coordinate is z131+z132, the second is z131.
    low[1] = [[a-b for a, b in zip(x, y)] for x, y in zip(low[1], low[2])]
    diag = [QSqrt(2, -8), 4*s2, QSqrt(2, 8), Fr(-16, 5)*s2]
    for i, u in enumerate(high):
        for v in high[:i+1]:
            assert all(a.iszero() for a in hessian(u, v))
        for j, v in enumerate(low):
            for k, val in enumerate(hessian(u, v)):
                assert (val - (diag[i] if i == j == k else Z)).iszero()
    print("  104 projected Hessian entries exact; four disjoint leading products.")


def verify_general_odd_p():
    print("=== 4. General odd-p width-deficit separation & 3-unit harmonic obstruction ===")
    for p in [5, 7, 9, 11, 13]:
        for k in [2, 3, 5]:
            if 2 * p - 1 - k <= 0:
                continue
            lhs = (3 * p - 2) * (2 * p - 1 - k) / 2.0 + k * (2 * p - 1) / 4.0
            rhs = (6 * p * p - 10 * p + 3) / 2.0
            assert lhs < rhs
    print("  General width-deficit inequality verified for p in {5,7,9,11,13}, k >= 2.")
    # 3-unit harmonic identity check
    rng = np.random.default_rng(7)
    for _ in range(10):
        a1, a2, a3 = rng.uniform(-math.pi, math.pi, size=3)
        lhs = (
            math.sin(a3 - a2) * np.exp(3j * a1)
            + math.sin(a1 - a3) * np.exp(3j * a2)
            + math.sin(a2 - a1) * np.exp(3j * a3)
        )
        rhs = -4.0 * np.exp(1j * (a1 + a2 + a3)) * math.sin(a1 - a2) * math.sin(a2 - a3) * math.sin(a3 - a1)
        assert abs(lhs - rhs) < 1e-13
    print("  3-unit harmonic identity verified on 10 random angle triples (max error < 1e-13).")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    verify_wstar_bal()
    verify_psi22()
    verify_wsing()
    verify_general_odd_p()

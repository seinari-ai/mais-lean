"""Certified probe sign of the NTK kernel SVM at eps>0 (MAIS-O90 side ask).

For each L, takes the active set from the float solver in svm.py, then in
mpmath interval arithmetic (outward rounding, dps digits):
  1. encloses every kernel entry K(x, x') (angle enclosed by checking cos at
     the endpoints, since iv has no acos);
  2. solves K_AA beta = y_A by interval Gaussian elimination (an enclosure of
     the exact solution);
  3. checks the KKT conditions of the hard-margin SVM for every point of the
     enclosure: y_i beta_i > 0 on A, y_j h(x_j) > 1 off A;
  4. encloses the probe value h(x*) = sum_A beta_i K(x_i, x*).
If 3 passes, the exact SVM solution lies in the box (KKT is sufficient for the
convex program and the optimum is unique), so the sign of the probe interval
is the certified sign of the kernel SVM at the probe.
"""
import argparse
import json
import mpmath
from mpmath import iv, mp
import svm

DPS = 40
iv.dps = DPS
mp.dps = DPS + 20


def theta_enclosure(G, n2a, n2b):
    """Enclose acos(G / sqrt(n2a n2b)) for integers G>0, n2a, n2b."""
    rho = iv.mpf(G) / iv.sqrt(iv.mpf(n2a) * iv.mpf(n2b))
    if G * G == n2a * n2b:  # parallel (only x == x' here)
        return None, rho
    t = mp.acos(mp.mpf(G) / mp.sqrt(mp.mpf(n2a) * mp.mpf(n2b)))
    d = mp.mpf(10) ** (-(DPS - 5))
    lo, hi = iv.mpf(t - d), iv.mpf(t + d)
    # cos decreasing on [0, pi]: need cos(lo) > rho.b and cos(hi) < rho.a
    assert 0 <= lo.a <= hi.b <= iv.pi.a / 2
    assert iv.cos(lo).a > rho.b and iv.cos(hi).b < rho.a, "angle enclosure failed"
    return iv.mpf([lo.a, hi.b]), rho


def K_iv(x, z):
    x = [int(v) for v in x]
    z = [int(v) for v in z]
    G = sum(a * b for a, b in zip(x, z))
    n2a = sum(a * a for a in x)
    n2b = sum(b * b for b in z)
    th, rho = theta_enclosure(G, n2a, n2b)
    if th is None:  # x == x'
        return iv.mpf(n2a)
    na_nb = iv.sqrt(iv.mpf(n2a) * iv.mpf(n2b))
    sin_t = iv.sqrt(1 - rho * rho)
    k1 = na_nb / (2 * iv.pi) * (sin_t + (iv.pi - th) * rho)
    k0 = iv.mpf(G) * (iv.pi - th) / (2 * iv.pi)
    return k1 + k0


def set_prec(L, min_dps):
    global DPS
    DPS = max(min_dps, 30 + L)
    iv.dps = DPS
    mp.dps = DPS + 20


def certify(L, min_dps=0):
    if not __debug__:
        raise RuntimeError("Run without -O: angle enclosures use assertions.")
    set_prec(L, min_dps)
    X, y = svm.data(L)
    alpha, _ = svm.svm(X, y, svm.ntk)
    A = [i for i in range(len(y)) if alpha[i] > 1e-9]
    n = len(A)
    GA = iv.matrix(n, n)
    for a in range(n):
        for b in range(a, n):
            v = K_iv(X[A[a]], X[A[b]])
            GA[a, b] = v
            GA[b, a] = v
    yA = iv.matrix([int(y[i]) for i in A])
    beta = iv.lu_solve(GA, yA)
    ok_sign = all((beta[a].a > 0) if y[A[a]] > 0 else (beta[a].b < 0) for a in range(n))
    # margins off the active set
    min_slack = None
    ok_marg = True
    for j in range(len(y)):
        if j in A:
            continue
        h = iv.mpf(0)
        for a in range(n):
            h += beta[a] * K_iv(X[A[a]], X[j])
        m = h * int(y[j]) - 1
        if not m.a > 0:
            ok_marg = False
        min_slack = m.a if min_slack is None else min(min_slack, m.a)
    xs = svm.probe(L)[0]
    float_probe = (svm.ntk(svm.probe(L), X) @ (alpha * y)).item()
    hp = iv.mpf(0)
    for a in range(n):
        hp += beta[a] * K_iv(X[A[a]], xs)
    sign = -1 if hp.b < 0 else (1 if hp.a > 0 else 0)
    act = [(int(X[i, 1]), int(X[i, 2])) for i in A]
    expected = {(p, c) for p, c in X[:, 1:] if abs(c - p) == 1}
    adjacent = set(act) == expected
    if 4 <= L <= 64:
        if L >= 61:
            expected.remove((L, L - 1))
        assert set(act) == expected
    # These extra fields reproduce the reference table. The historical JSON
    # summaries only include the midpoint probe and the KKT checks below.
    norm2 = sum(beta[a] * int(y[A[a]]) for a in range(n))
    left = sum(beta[a] * K_iv(X[A[a]], (1, 1, 0)) for a in range(n))

    def rounded8(v):
        lo, hi = [mp.nint(mp.mpf(x) * 10**8) for x in (v.a, v.b)]
        assert lo == hi
        return f"{int(lo) / 10**8:.8f}"

    return dict(L=L, n_active=n, dps=DPS, norm2_8dp=rounded8(norm2),
                p1_8dp=rounded8(left), probe_8dp=rounded8(hp), active_is_adjacent_pairs=adjacent,
                kkt_dual_positive=ok_sign, kkt_margins_strict=ok_marg,
                min_inactive_slack=mpmath.nstr(mp.mpf(min_slack), 8) if min_slack is not None else None,
                probe_lo=mpmath.nstr(mp.mpf(hp.a), 20), probe_hi=mpmath.nstr(mp.mpf(hp.b), 20),
                probe_width=mpmath.nstr(mp.mpf(hp.b)-mp.mpf(hp.a), 3),
                certified_sign=sign if (ok_sign and ok_marg) else None,
                float_probe=float_probe)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("start", type=int)
    parser.add_argument("end", type=int)
    parser.add_argument("output", nargs="?")
    parser.add_argument("--min-dps", type=int, default=0)
    args = parser.parse_args()
    if not 4 <= args.start <= args.end:
        parser.error("expected 4 <= start <= end")
    out = []
    for L in range(args.start, args.end + 1):
        row = certify(L, args.min_dps)
        print(json.dumps(row), flush=True)
        if row["certified_sign"] != -1:
            raise RuntimeError(f"No certificate of negativity at L={L}")
        out.append(row)
    if args.output:
        with open(args.output, "w") as stream:
            json.dump(out, stream, indent=1)

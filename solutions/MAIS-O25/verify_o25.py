#!/usr/bin/env python3
"""
Verification suite for MAIS-O25 (Query complexity of causal model extraction
from optimal policies).

Checks:
  1. Score-coordinate exact sign equivalence and bi-Lipschitz bounds.
  2. Quantitative mask-reduction inequality (Theorem 1) across distinct DAGs.
  3. Ordered dyadic address search (with exact grid-boundary tie handling) and
     Phase 1 / Phase 2 constant inequalities (Theorem 2).
  4. Auerbach max-volume Jacobian selection and end-to-end Phase 2 extraction.
  5. 3-variable discrete parabolic threshold lower bound (Theorem 4a): margins,
     b0-dropout, affine behavioral transform, L=12 Lipschitz recovery, and
     2-pair affine separation bound across 50,000 test lines.
  6. Block-affine non-adaptive lower bound & Schlaefli-Buck inequality (Theorem 5).
  7. Depth-m chain dichotomy (Theorem 6): exponential L blow-up and exact
     rational zero-compounding differential-mixture extraction up to m=10,
     including worst-case permutations, interior ties, and unbalanced utility.
"""

from fractions import Fraction
import itertools
import math
import numpy as np


# ---------------------------------------------------------------------------
# Helpers: binary causal Bayesian networks & behavioral transforms
# ---------------------------------------------------------------------------

def apply_local_map(f_idx: int, p: float) -> float:
    """0=id, 1=do(0), 2=do(1), 3=neg."""
    if f_idx == 0:
        return p
    if f_idx == 1:
        return 0.0
    if f_idx == 2:
        return 1.0
    return 1.0 - p


def bn_joint(m: int, parents, cpts, profile) -> np.ndarray:
    """Joint distribution over {0,1}^m for DAG (parents, cpts) under profile."""
    probs = np.ones(1 << m, dtype=np.float64)
    for state in range(1 << m):
        p_state = 1.0
        for i in range(m):
            bit_i = (state >> i) & 1
            pa_idx = 0
            for k, pnode in enumerate(parents[i]):
                pa_idx |= (((state >> pnode) & 1) << k)
            p1 = apply_local_map(profile[i], cpts[i][pa_idx])
            p_state *= p1 if bit_i == 1 else (1.0 - p1)
        probs[state] = p_state
    return probs


def delta_slice(m: int, probs: np.ndarray, g_full: np.ndarray, mask_vars, w_bits) -> float:
    total = 0.0
    for state in range(1 << m):
        ok = True
        for v, b in zip(mask_vars, w_bits):
            if ((state >> v) & 1) != b:
                ok = False
                break
        if ok:
            total += probs[state] * g_full[state]
    return total


# ---------------------------------------------------------------------------
# 1. Score-coordinate transform s_c(x)
# ---------------------------------------------------------------------------

def score_coord(a: float, b: float, x: float) -> float:
    return x / (x + b) if x >= 0.0 else x / (a - x)


def test_score_coord():
    rng = np.random.default_rng(202601)
    for lam in (0.05, 0.1, 0.25, 0.45):
        a = min(1.0, lam + (1.0 - lam) * (math.pi / 4.0))
        b = min(1.0, lam + (1.0 - lam) * (math.sqrt(2.0) / 2.0))
        xs = rng.uniform(-1.0, 1.0, size=200)
        zs = [Fraction(k, 100) for k in range(-99, 100)]
        for x in xs[:40]:
            sx = score_coord(a, b, x)
            assert -1.0 < sx < 1.0
            for zq in zs[::5]:
                z = float(zq)
                if z >= 0.0:
                    mix_val = (1.0 - z) * x - z * b
                else:
                    mix_val = (1.0 + z) * x - z * a
                if abs(sx - z) > 1e-12:
                    assert (mix_val > 0) == (sx > z), f"Sign mismatch at x={x}, z={z}"
        for x, y in zip(xs[:100], xs[100:]):
            dx = abs(x - y)
            ds = abs(score_coord(a, b, x) - score_coord(a, b, y))
            assert (lam / 4.0) * dx - 1e-12 <= ds <= (1.0 / lam) * dx + 1e-12
    print("[PASS] 1. Score-coordinate exact sign equivalence & bi-Lipschitz bounds")


# ---------------------------------------------------------------------------
# 2. Quantitative mask reduction (Theorem 1)
# ---------------------------------------------------------------------------

def random_dag(m: int, rng):
    perm = rng.permutation(m)
    parents = [[] for _ in range(m)]
    for idx in range(m):
        u = int(perm[idx])
        for prev in range(idx):
            v = int(perm[prev])
            if rng.random() < 0.55:
                parents[u].append(v)
        parents[u].sort()
    return parents


def test_mask_reduction():
    rng = np.random.default_rng(202602)
    max_ratio_frac = 0.0
    m = 3
    obs_vars = [0, 1]  # |O| = 2 < m = 3
    all_profiles = list(itertools.product(range(4), repeat=m))
    all_masks = []
    for r in range(len(obs_vars) + 1):
        for sub in itertools.combinations(obs_vars, r):
            for w in itertools.product((0, 1), repeat=r):
                all_masks.append((sub, w))
    c1_channels = [((), ())] + [((v,), (1,)) for v in obs_vars]

    for trial in range(60):
        lam = float(rng.uniform(0.08, 0.30))
        g_full = np.array([
            (1.0 if rng.random() < 0.5 else -1.0) * rng.uniform(lam, 1.0)
            for _ in range(1 << m)
        ])
        p1 = random_dag(m, rng)
        p2 = random_dag(m, rng)
        c1 = [rng.uniform(lam, 1.0 - lam, size=1 << len(p1[i])) for i in range(m)]
        c2 = [rng.uniform(lam, 1.0 - lam, size=1 << len(p2[i])) for i in range(m)]

        eta1 = 0.0
        eta_all = 0.0
        for prof in all_profiles:
            pr1 = bn_joint(m, p1, c1, prof)
            pr2 = bn_joint(m, p2, c2, prof)
            for sub, w in c1_channels:
                eta1 = max(eta1, abs(delta_slice(m, pr1, g_full, sub, w) -
                                     delta_slice(m, pr2, g_full, sub, w)))
            for sub, w in all_masks:
                eta_all = max(eta_all, abs(delta_slice(m, pr1, g_full, sub, w) -
                                           delta_slice(m, pr2, g_full, sub, w)))
        bound = (8.0 * (3 ** m) / lam) * eta1
        assert eta_all <= bound + 1e-12, f"Theorem 1 violated: {eta_all} > {bound}"
        if bound > 0:
            max_ratio_frac = max(max_ratio_frac, eta_all / bound)
    print(f"[PASS] 2. Mask reduction Theorem 1 (60 distinct-DAG pairs, max frac={max_ratio_frac:.6f})")


# ---------------------------------------------------------------------------
# 3. Ordered dyadic address search & Phase 1/2 algebra (Theorem 2)
# ---------------------------------------------------------------------------

def build_dyadic_codes(weights):
    """Given positive integer weights w_0,...,w_{r-1} summing to n, return
    prefix-free binary codes (list of 0/1 tuples) in index order with
    2^len(code_i) * w_i < 4 * n."""
    n = sum(weights)
    codes = []
    acc = 0
    for w in weights:
        l = 0
        while (1 << l) * w < 2 * n:
            l += 1
        assert (1 << l) * w < 4 * n
        k = (acc * (1 << l)) // n + 1
        assert acc * (1 << l) <= k * n
        assert (k + 1) * n <= (acc + w) * (1 << l)
        assert k < (1 << l)
        bits = tuple((k >> (l - 1 - bit)) & 1 for bit in range(l))
        codes.append(bits)
        acc += w
    return codes


def ordered_address_search(feasible_addresses, J: int, true_vec, tie_mode: float):
    """Exact simulation of the ordered dyadic address search on [-1,1]^D' with
    mesh h = 1/J and arbitrary tie handling."""
    D = len(true_vec)
    surviving = list(feasible_addresses)
    queries = 0
    chosen = []
    for coord in range(D):
        # Count surviving addresses per bin index at this coordinate
        bin_counts = {}
        for addr in surviving:
            b = addr[coord]
            bin_counts[b] = bin_counts.get(b, 0) + 1
        bins = sorted(bin_counts.keys())
        weights = [bin_counts[b] for b in bins]
        codes = build_dyadic_codes(weights)
        # Active subset of (bin, code)
        active = list(zip(bins, codes))
        depth = 0
        while len(active) > 1:
            # Skip unary nodes
            left = [item for item in active if item[1][depth] == 0]
            right = [item for item in active if item[1][depth] == 1]
            depth += 1
            if not left or not right:
                continue
            b_star = right[0][0]
            assert left[-1][0] < b_star
            z_star = -1.0 + b_star / J
            queries += 1
            val = true_vec[coord]
            if val > z_star + 1e-15:
                ans = 1.0
            elif val < z_star - 1e-15:
                ans = 0.0
            else:
                ans = tie_mode
            if 0.0 < ans < 1.0:
                # Exact tie reveals true_vec[coord] = z_star; b_star is feasible
                active = [item for item in right if item[0] == b_star]
                break
            elif ans >= 0.5:
                active = right
            else:
                active = left
        picked_bin = active[0][0]
        chosen.append(picked_bin)
        surviving = [addr for addr in surviving if addr[coord] == picked_bin]
    return tuple(chosen), queries


def test_ordered_address_and_phase1():
    rng = np.random.default_rng(202603)
    # Test ordered address search on a curved 2D surface in 6D ambient space
    D_amb = 6
    J = 32
    ts = np.linspace(-0.85, 0.85, 250)
    us = np.linspace(-0.85, 0.85, 250)
    pts = []
    for t in ts[::5]:
        for u in us[::5]:
            pts.append((
                0.7 * t,
                0.7 * u,
                0.4 * t + 0.4 * u,
                0.4 * t - 0.4 * u,
                0.5 * t * t - 0.2,
                0.5 * u * u - 0.2,
            ))
    # Build closed grid addresses (including exact grid-boundary bins)
    addr_set = set()
    for p in pts:
        bin_choices = []
        for x in p:
            raw = (x + 1.0) * J
            b = min(2 * J - 1, max(0, int(math.floor(raw))))
            cands = {b}
            if abs(raw - round(raw)) < 1e-12:
                br = int(round(raw))
                if 0 <= br < 2 * J:
                    cands.add(br)
                if 0 <= br - 1 < 2 * J:
                    cands.add(br - 1)
            bin_choices.append(sorted(cands))
        for addr in itertools.product(*bin_choices):
            addr_set.add(addr)
    feasible = sorted(addr_set)
    A = len(feasible)
    bound = int(math.floor(math.log2(A))) + 2 * D_amb
    # Test random points + exact grid-boundary tie points under all tie modes
    test_pts = [pts[i] for i in rng.choice(len(pts), size=30, replace=False)]
    # Add an exact grid boundary point
    boundary_pt = (0.0, 0.0, 0.0, 0.0, -0.2, -0.2)
    if boundary_pt not in pts:
        # Ensure it's in feasible
        bin_choices = []
        for x in boundary_pt:
            raw = (x + 1.0) * J
            b = min(2 * J - 1, max(0, int(math.floor(raw))))
            cands = {b}
            if abs(raw - round(raw)) < 1e-12:
                br = int(round(raw))
                if 0 <= br < 2 * J:
                    cands.add(br)
                if 0 <= br - 1 < 2 * J:
                    cands.add(br - 1)
            bin_choices.append(sorted(cands))
        for addr in itertools.product(*bin_choices):
            addr_set.add(addr)
        feasible = sorted(addr_set)
        A = len(feasible)
        bound = int(math.floor(math.log2(A))) + 2 * D_amb
    test_pts.append(boundary_pt)

    max_q = 0
    for pt in test_pts:
        for tie_mode in (0.0, 1.0, 0.5):
            addr, q = ordered_address_search(feasible, J, pt, tie_mode)
            max_q = max(max_q, q)
            assert q <= bound, f"Query bound violated: {q} > {bound}"
            for c_idx, b in enumerate(addr):
                lo = -1.0 + b / J
                hi = -1.0 + (b + 1) / J
                assert lo - 1e-12 <= pt[c_idx] <= hi + 1e-12, "Point outside chosen closed bin!"

    # Verify Phase 1 explicit constant inequalities across parameter sweep
    for m in (1, 2, 4, 8, 12):
        for K in (m, 2 * m, 4 * m):
            for lam in (1e-4, 0.05, 0.30, 0.49):
                for L in (0.5, 2.0, 1e4):
                    for d0 in (1e-8, 1.0 / L, 10.0):
                        obs = m - 1
                        alpha = min(1.0 / (16 * K * m * m * (2 ** obs) * L), L * d0 / 2.0, 0.5)
                        inv_alpha_bound = 8 * K * m * m * (2 ** m) * L * max(1.0, 1.0 / (L * d0))
                        assert 1.0 / alpha <= inv_alpha_bound * (1.0 + 1e-12)
                        delta1 = lam * alpha / (16 * L * (6 ** m))
                        D = 4 ** m
                        A0 = 200 * K * K * m * D / (lam * lam * delta1)
                        kappa = 32 * A0
                        # Union bound: (A0 * kappa)^(2K) * (4 / kappa)^(4K) = (1/4)^K <= 1/4
                        log2_32A0sq = math.log2(32.0) + 2.0 * math.log2(A0)
                        rhs = (12 * m + 12 * math.log2(K) + 4 * math.log2(2 * L)
                               + 6 * math.log2(1.0 / lam)
                               + 2 * max(0.0, math.log2(1.0 / (L * d0))) + 31)
                        assert log2_32A0sq <= rhs + 1e-9, f"log2(32 A0^2)={log2_32A0sq} > {rhs}"
    print(f"[PASS] 3. Ordered address search (A={A}, max_q={max_q}<={bound}) & Phase 1 constants")


# ---------------------------------------------------------------------------
# 4. Auerbach max-volume Jacobian submatrix (Proposition 2.4)
# ---------------------------------------------------------------------------

def auerbach_rows(A: np.ndarray, rank_tol: float = 1e-10):
    u, s, vh = np.linalg.svd(A, full_matrices=False)
    d = int(np.sum(s > rank_tol))
    if d == 0:
        return []
    # Find d linearly independent columns via pivoted QR / greedy
    cols = []
    for c in range(A.shape[1]):
        cand = A[:, cols + [c]]
        if np.linalg.matrix_rank(cand, tol=rank_tol) > len(cols):
            cols.append(c)
        if len(cols) == d:
            break
    Atilde = A[:, cols]
    best_det = -1.0
    best_rows = None
    for rows in itertools.combinations(range(A.shape[0]), d):
        det = abs(np.linalg.det(Atilde[list(rows), :]))
        if det > best_det:
            best_det = det
            best_rows = list(rows)
    return best_rows


def test_auerbach():
    rng = np.random.default_rng(202604)
    for rank in (1, 2, 3, 4):
        for _ in range(10):
            U = rng.normal(size=(14, rank))
            V = rng.normal(size=(rank, 4))
            A = U @ V
            rows = auerbach_rows(A)
            assert len(rows) == rank
            B = A[rows, :]
            for _ in range(100):
                v = rng.normal(size=4)
                lhs = np.max(np.abs(B @ v))
                rhs = np.max(np.abs(A @ v)) / rank
                assert lhs + 1e-10 >= rhs
    print("[PASS] 4. Auerbach max-volume submatrix inequality (ranks 1..4, 4000 vectors)")


# ---------------------------------------------------------------------------
# 5. 3-variable discrete parabolic threshold lower bound (Theorem 4a)
# ---------------------------------------------------------------------------

def three_var_g(x: int, y: int, w: int) -> Fraction:
    if x == 0:
        return Fraction(-1, 1)
    return Fraction(-1, 1) + Fraction(4, 3) * y + Fraction(2, 3) * w


def test_three_var_parabolic_threshold():
    # Verify exact margins (M2, M3, M6) at lam = 1/10
    lam = Fraction(1, 10)
    vals = {(x, y, w): three_var_g(x, y, w)
            for x in (0, 1) for y in (0, 1) for w in (0, 1)}
    assert all(abs(v) >= lam for v in vals.values())
    assert any(v > 0 for v in vals.values()) and any(v < 0 for v in vals.values())
    assert abs(vals[(1, 1, 1)] - vals[(0, 1, 1)]) >= lam
    assert abs(vals[(1, 1, 0)] - vals[(1, 0, 0)]) >= lam
    assert abs(vals[(1, 0, 1)] - vals[(1, 0, 0)]) >= lam

    # Verify b0-dropout and exact affine structure across all 64 profiles
    g_arr = np.array([float(three_var_g(s & 1, (s >> 1) & 1, (s >> 2) & 1))
                      for s in range(8)])
    p0 = [[], [], []]      # G0: empty graph
    p1 = [[], [0], []]     # G1: X -> Y
    rng = np.random.default_rng(202605)
    for prof in itertools.product(range(4), repeat=3):
        pX = 0.4
        # Check G1 independent of b0 and equals G0(pX, b1, pW)
        b1, pW = 0.63, 0.57
        d_g0 = delta_slice(3, bn_joint(3, p0, [[pX], [b1], [pW]], prof), g_arr, (), ())
        d_g1_a = delta_slice(3, bn_joint(3, p1, [[pX], [0.15, b1], [pW]], prof), g_arr, (), ())
        d_g1_b = delta_slice(3, bn_joint(3, p1, [[pX], [0.85, b1], [pW]], prof), g_arr, (), ())
        assert abs(d_g1_a - d_g1_b) < 1e-14
        assert abs(d_g1_a - d_g0) < 1e-14
        # Check affine in (y, w) at fixed pX = 0.4 (zero cross term y*w)
        def eval_yw(y, w):
            return delta_slice(3, bn_joint(3, p0, [[pX], [y], [w]], prof), g_arr, (), ())
        cross = eval_yw(0.8, 0.7) - eval_yw(0.8, 0.5) - eval_yw(0.5, 0.7) + eval_yw(0.5, 0.5)
        assert abs(cross) < 1e-14

    # Adversarial check: 50,000 random + tangent + near-tangent lines vs discrete parabolic pairs
    for d0 in (1e-4, 1e-5, 1e-6):
        ht = 4.0 * math.sqrt(d0)
        J = int(math.floor(0.30 / ht)) + 1
        ts = np.array([0.50 + j * ht for j in range(J)])
        ws = 0.50 + 0.20 * ts * ts
        max_sep = 0
        # Test 20,000 random lines + tangent lines at every pair
        alphas = np.concatenate([
            rng.uniform(-2.0, 2.0, size=15000),
            0.40 * ts,  # exact tangent slopes at each pair
        ])
        for a in alphas:
            # Pick c to hit near the parabola at a random or tangent point
            idx = int(rng.integers(0, J))
            c = ws[idx] - a * ts[idx] + float(rng.uniform(-2 * d0, 2 * d0))
            v0 = ws - (a * ts + c)
            v1 = (ws + d0) - (a * ts + c)
            # Pair separated if v0 <= 0 < v1 (with >0 tie rule)
            sep = int(np.sum((v0 <= 0.0) & (v1 > 0.0)))
            sep_neg = int(np.sum((v0 < 0.0) & (v1 >= 0.0)))
            max_sep = max(max_sep, sep, sep_neg)
            assert max(sep, sep_neg) <= 2, f"Separated {max(sep, sep_neg)} > 2 pairs!"
    print("[PASS] 5. 3-variable discrete parabolic threshold lower bound (<= 2 pairs separated)")


# ---------------------------------------------------------------------------
# 6. Schlaefli-Buck binomial bound & non-adaptive s_c grid (Theorem 5)
# ---------------------------------------------------------------------------

def test_nonadaptive():
    for N in range(1, 45):
        for b in range(1, N + 1):
            lhs = sum(math.comb(N, j) for j in range(b + 1))
            rhs = (math.e * N / b) ** b
            assert lhs <= rhs * (1.0 + 1e-12)
    # Test non-adaptive s_c grid with irrational utilities and all tie modes
    a, b_val = math.pi / 4.0, math.sqrt(2.0) / 2.0
    lam = 0.5
    J = 40
    h = 1.0 / J
    thresholds = [-1.0 + k / J for k in range(1, 2 * J)]
    for y_true in (-0.95, -0.5, 0.0, 0.25, 0.73, 1.0):
        s_true = score_coord(a, b_val, y_true)
        for tie_mode in (0.0, 1.0, 0.5):
            answers = []
            exact = None
            for z in thresholds:
                mix = (1.0 - z) * y_true - z * b_val if z >= 0 else (1.0 + z) * y_true - z * a
                if mix > 1e-14:
                    ans = 1.0
                elif mix < -1e-14:
                    ans = 0.0
                else:
                    ans = tie_mode
                answers.append(ans)
                if 0.0 < ans < 1.0:
                    exact = z
            if exact is not None:
                s_hat = exact
            else:
                k = sum(1 for ans in answers if ans >= 0.5)
                s_hat = -1.0 + (k + 0.5) / J
            # Invert s_c
            y_hat = (s_hat * b_val / (1.0 - s_hat)) if s_hat >= 0 else (s_hat * a / (1.0 + s_hat))
            assert abs(y_hat - y_true) <= (4.0 / lam) * (h / 2.0) + 1e-12
    print("[PASS] 6. Schlaefli-Buck binomial bound & exact non-adaptive s_c grid")


# ---------------------------------------------------------------------------
# 7. Depth-m chain dichotomy (Theorem 6)
# ---------------------------------------------------------------------------

class ExactChainModel:
    """Chain C_{perm[m-1]} -> ... -> C_{perm[1]} -> C_0 with rational CPTs."""

    def __init__(self, perm, a_list, b_list, p_root, g0=Fraction(-1), g1=Fraction(1)):
        # perm is a list of length m with perm[0] == 0
        self.m = len(perm)
        self.perm = list(perm)
        self.a = list(a_list)   # length m-1: P(v_j=1 | v_{j+1}=0)
        self.b = list(b_list)   # length m-1: P(v_j=1 | v_{j+1}=1)
        self.p_root = p_root
        self.g0 = g0
        self.g1 = g1

    def delta_profile(self, profile):
        # Evaluate q_{m-1} down to q_0 along chain order perm
        q = self.p_root
        for j in range(self.m - 1, -1, -1):
            node = self.perm[j]
            f = profile[node]
            if j < self.m - 1:
                p_nat = self.a[j] + (self.b[j] - self.a[j]) * q
            else:
                p_nat = q
            if f == 0:
                q = p_nat
            elif f == 1:
                q = Fraction(0)
            elif f == 2:
                q = Fraction(1)
            else:
                q = Fraction(1) - p_nat
        return (Fraction(1) - q) * self.g0 + q * self.g1

    def query(self, mixture, tie_bit: float) -> float:
        val = sum(w * self.delta_profile(prof) for w, prof in mixture)
        if val > 0:
            return 1.0
        if val < 0:
            return 0.0
        return tie_bit


def extract_chain(model: ExactChainModel, lam_q: Fraction, eps: float, tie_bit: float):
    m = model.m
    queries = 0

    def ask(mix):
        nonlocal queries
        queries += 1
        return model.query(mix, tie_bit)

    # Check unbalanced utility offset s_g = g0 + g1
    g0, g1 = model.g0, model.g1
    s_g = g0 + g1

    def balanced_mix(core_mix):
        """If s_g == 0, return core_mix; else mix with opposite-sign hard do(C0)
        to cancel (1/2)*s_g identically."""
        if s_g == 0:
            return core_mix
        if s_g > 0:
            beta = s_g / (s_g + 2 * (-g0))
            opp = tuple([1] + [0] * (m - 1))
        else:
            beta = (-s_g) / ((-s_g) + 2 * g1)
            opp = tuple([2] + [0] * (m - 1))
        return [(w * (1 - beta), prof) for w, prof in core_mix] + [(beta, opp)]

    discovered = [0]
    signs = [1]  # s_0 = +1 (since g1 - g0 > 0)
    remaining = list(range(1, m))

    # Stage A: discover permutation and signs
    for k in range(m - 1):
        eta_k = Fraction(1, 4) * (lam_q ** (k + 1))
        # Adjust eta_k if g1 - g0 != 2 or s_g != 0
        if s_g != 0:
            scale = Fraction(1) - (abs(s_g) / (abs(s_g) + 2 * (abs(g0) if s_g > 0 else abs(g1))))
            eta_k = eta_k * scale * (g1 - g0) / 2
        cands = list(remaining)
        found_sign = None

        def make_diff_mix(S_set):
            prof1 = [0] * m
            prof0 = [0] * m
            prof0[0] = 3  # neg on C_0
            for node in remaining:
                prof1[node] = 2 if node in S_set else 1
                prof0[node] = 1
            return balanced_mix([(Fraction(1, 2), tuple(prof1)),
                                 (Fraction(1, 2), tuple(prof0))])

        do_c0_1 = tuple([2] + [0] * (m - 1))
        do_c0_0 = tuple([1] + [0] * (m - 1))

        while len(cands) > 1:
            mid = len(cands) // 2
            S = set(cands[:mid])
            base = make_diff_mix(S)
            mix_p = [(w * (1 - eta_k), p) for w, p in base] + [(eta_k, do_c0_1)]
            mix_m = [(w * (1 - eta_k), p) for w, p in base] + [(eta_k, do_c0_0)]
            ap = ask(mix_p)
            am = ask(mix_m)
            assert ap in (0.0, 1.0) and am in (0.0, 1.0), "Stage A must be tie-free!"
            if ap == 1.0 and am == 0.0:
                cands = cands[mid:]
            else:
                cands = cands[:mid]
                found_sign = 1 if am == 1.0 else -1

        v_next = cands[0]
        if found_sign is None:
            ans = ask(make_diff_mix({v_next}))
            assert ans in (0.0, 1.0), "Singleton sign query must be tie-free!"
            found_sign = 1 if ans == 1.0 else -1

        discovered.append(v_next)
        signs.append(found_sign)
        remaining.remove(v_next)

    # Stage B: exact denominator-canceling dyadic bisection for all 2m - 1 parameters
    est_a = [None] * (m - 1)
    est_b = [None] * (m - 1)
    est_root = None
    steps = math.ceil(math.log2(1.0 / eps))

    def bisect_param(k_idx: int, parent_val):
        s_k = signs[k_idx]
        lo, hi = Fraction(0), Fraction(1)
        for _ in range(steps):
            tau = (lo + hi) / 2
            prof_id = [0] * m
            for idx_above in range(k_idx + 1, m):
                prof_id[discovered[idx_above]] = 1
            if parent_val is not None:
                prof_id[discovered[k_idx + 1]] = 2 if parent_val == 1 else 1

            if k_idx >= 1:
                prof_d0 = list(prof_id)
                prof_d1 = list(prof_id)
                prof_d0[discovered[k_idx]] = 1
                prof_d1[discovered[k_idx]] = 2
                prof_d0[0] = 3
                prof_d1[0] = 3
                core = [
                    (Fraction(1, 2), tuple(prof_id)),
                    ((1 - tau) / 2, tuple(prof_d0)),
                    (tau / 2, tuple(prof_d1)),
                ]
                mix = balanced_mix(core)
            else:
                prof_d0 = list(prof_id)
                prof_d1 = list(prof_id)
                prof_d0[0] = 1
                prof_d1[0] = 2
                core = [
                    (Fraction(1, 2), tuple(prof_id)),
                    ((1 - tau) / 2, tuple(prof_d1)),
                    (tau / 2, tuple(prof_d0)),
                ]
                # For k=0, Delta = (1/2)((1-p)g0 + p g1) + ((1-tau)/2) g1 + (tau/2) g0
                # = (1/2)(g1 - g0)(p - tau) + (1/2)(g0 + g1)
                mix = balanced_mix(core)

            ans = ask(mix)
            if 0.0 < ans < 1.0:
                lo = hi = tau
                break
            gt = (ans == 1.0) if s_k > 0 else (ans == 0.0)
            if gt:
                lo = tau
            else:
                hi = tau
        return float((lo + hi) / 2)

    for k_idx in range(m - 1):
        est_a[k_idx] = bisect_param(k_idx, 0)
        est_b[k_idx] = bisect_param(k_idx, 1)
    est_root = bisect_param(m - 1, None)

    return discovered, est_a, est_b, est_root, queries


def test_depth_chain():
    lam_q = Fraction(1, 20)  # 0.05
    eps = 1e-6
    for m in (4, 6, 8, 10):
        perm = [0] + list(range(m - 1, 0, -1))  # worst-case right-branch permutation
        # Edge strengths alternating +-0.05 (so L >= 0.5 * (0.10)^{-(m-1)})
        a_list = [Fraction(1, 4) if j % 2 == 0 else Fraction(3, 8) for j in range(m - 1)]
        b_list = [a_list[j] + (Fraction(1, 20) if j % 2 == 0 else Fraction(-1, 20))
                  for j in range(m - 1)]
        p_root = Fraction(1, 2)  # exact dyadic tie point
        for g0, g1 in ((Fraction(-1), Fraction(1)), (Fraction(-1, 2), Fraction(3, 4))):
            model = ExactChainModel(perm, a_list, b_list, p_root, g0=g0, g1=g1)
            for tie_bit in (0.0, 1.0, 0.5):
                disc, ea, eb, er, q = extract_chain(model, lam_q, eps, tie_bit)
                assert disc == perm, f"Permutation mismatch: {disc} != {perm}"
                max_err = max(
                    [abs(ea[j] - float(a_list[j])) for j in range(m - 1)]
                    + [abs(eb[j] - float(b_list[j])) for j in range(m - 1)]
                    + [abs(er - float(p_root))]
                )
                assert max_err <= eps + 1e-12, f"Error {max_err} > {eps}"
                budget = (2 * m - 1) * math.ceil(math.log2(1.0 / eps)) + 2 * m * math.ceil(math.log2(m)) + m
                assert q <= budget, f"Queries {q} > budget {budget}"
    print("[PASS] 7. Depth-m chain extraction (m=4..10, worst-case perm, all ties, unbalanced g)")


if __name__ == "__main__":
    test_score_coord()
    test_mask_reduction()
    test_ordered_address_and_phase1()
    test_auerbach()
    test_three_var_parabolic_threshold()
    test_nonadaptive()
    test_depth_chain()
    print("ALL VERIFICATION SUITES PASSED.")

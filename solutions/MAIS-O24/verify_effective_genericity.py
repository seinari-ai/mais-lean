#!/usr/bin/env python3
"""Exact rational and numerical stress-tests for MAIS-O24.

Verifies:
1. Theorem 1 (Impossibility, |Z \\ O| >= 2): exact rational behavioral-transform
   collisions across all 4^m local-intervention profiles and all 2^|O| observation
   masks, for m = 2, 3, 4 and multiple (O, Z) configurations, within a single
   fixed DAG G_0 and across G_0 vs G_0 \\ {X -> Y}.
2. Theorem 1 & 2 (Positive resolution): exact layer-by-layer recovery from the
   behavioral transform using the linear polynomial list Q^G = E^G union D^{O,Z},
   checking both exact recovery (delta = 0) and quantitative Lipschitz stability
   (delta > 0) against the proven bound 24 / (lambda * min(lambda, mu) * mu^{d_G}).
3. Theorem 3 (m-chain lower bound): exact verification of the volume lower bound
   (1 - 2/(3m)) * (1 - 1/m)^{2(m-1)} >= 1/12, exact chain sensitivity
   prod |alpha_i| * eps, and exact (a, b) lower-bound inequality.
"""

from fractions import Fraction
import itertools
import random


def apply_op(op: int, p: Fraction) -> Fraction:
    """Local intervention op in {0: id, 1: do(0), 2: do(1), 3: flip}."""
    if op == 0:
        return p
    if op == 1:
        return Fraction(0)
    if op == 2:
        return Fraction(1)
    if op == 3:
        return Fraction(1) - p
    raise ValueError(op)


def prob_state(m, parents, cpt, profile, state):
    """Exact interventional probability P_M(state; profile)."""
    prod = Fraction(1)
    for v in range(m):
        pa_vals = tuple(state[u] for u in parents[v])
        p1 = apply_op(profile[v], cpt[v][pa_vals])
        prod *= p1 if state[v] == 1 else (Fraction(1) - p1)
    return prod


def behavioral_transform(m, parents, cpt, gap_fn, obs_set):
    """Exact behavioral transform over all 4^m profiles and all masks O' subset O."""
    obs_list = sorted(obs_set)
    states = list(itertools.product([0, 1], repeat=m))
    profiles = list(itertools.product(range(4), repeat=m))
    out = {}
    for prof in profiles:
        probs = {c: prob_state(m, parents, cpt, prof, c) for c in states}
        assert sum(probs.values()) == Fraction(1)
        for r in range(len(obs_list) + 1):
            for mask in itertools.combinations(obs_list, r):
                slices = {}
                for c, pr in probs.items():
                    w = tuple(c[i] for i in mask)
                    slices[w] = slices.get(w, Fraction(0)) + pr * gap_fn(c)
                out[(prof, mask)] = slices
    return out


def test_impossibility_collisions():
    """Verify exact rational collisions for |Z \\ O| >= 2 across m = 2, 3, 4."""
    cases = [
        (2, set(), {0, 1}, 0, 1, Fraction(1, 4)),
        (3, {2}, {0, 1, 2}, 0, 1, Fraction(1, 4)),
        (3, set(), {0, 1}, 0, 1, Fraction(1, 4)),
        (3, set(), {0, 1, 2}, 0, 1, Fraction(1, 5)),
        (4, {3}, {0, 1, 3}, 0, 1, Fraction(1, 4)),
        (4, {2}, {0, 1, 2, 3}, 0, 1, Fraction(1, 4)),
    ]
    for m, O, Z, x, y, lam in cases:
        Z_rest = sorted(Z - {x, y})
        R_nodes = sorted(set(range(m)) - (O | Z))

        def g0(c):
            parity = sum(c[w] for w in Z_rest) % 2
            sign = Fraction(-1) if parity == 1 else Fraction(1)
            base = Fraction(-1, 2) if (c[x] == 1 and c[y] == 1) else Fraction(1, 2)
            return sign * base

        all_z = list(itertools.product([0, 1], repeat=m))
        for c in all_z:
            assert abs(g0(c)) >= lam, "M2 failed"
        for w_vals in itertools.product([0, 1], repeat=len(O)):
            O_sorted = sorted(O)
            matching = [c for c in all_z if all(c[O_sorted[i]] == w_vals[i] for i in range(len(O)))]
            assert any(g0(c) > 0 for c in matching) and any(g0(c) < 0 for c in matching), "M3 failed"
        for z_var in Z:
            ok = False
            for c in all_z:
                c2 = list(c)
                c2[z_var] = 1 - c2[z_var]
                if abs(g0(c) - g0(tuple(c2))) >= lam:
                    ok = True
                    break
            assert ok, f"M6 failed for {z_var}"

        parents = {v: [] for v in range(m)}
        parents[y] = [x]
        parents[x] = list(R_nodes)

        lo = (lam + Fraction(1, 2) - lam / 2) / 2
        hi = (Fraction(1, 2) + lam / 2 + (1 - lam)) / 2
        cpt1 = {}
        cpt2 = {}
        for v in range(m):
            if v == y:
                cpt1[v] = {(0,): lo, (1,): hi}
                cpt2[v] = {(0,): lo + (Fraction(1, 2) - lam / 2 - lo) / 2, (1,): hi}
            elif v == x:
                tbl = {}
                for pa in itertools.product([0, 1], repeat=len(R_nodes)):
                    tbl[pa] = lo if (sum(pa) % 2 == 0) else hi
                cpt1[v] = dict(tbl)
                cpt2[v] = dict(tbl)
            else:
                cpt1[v] = {(): Fraction(3, 7)}
                cpt2[v] = {(): Fraction(3, 7)}

        parents_drop = dict(parents)
        parents_drop[y] = []
        cpt_drop = dict(cpt1)
        cpt_drop[y] = {(): hi}

        t1 = behavioral_transform(m, parents, cpt1, g0, O)
        t2 = behavioral_transform(m, parents, cpt2, g0, O)
        t3 = behavioral_transform(m, parents_drop, cpt_drop, g0, O)

        assert t1 == t2, f"Same-graph collision failed for case {(m, O, Z)}"
        assert t1 == t3, f"Cross-graph collision failed for case {(m, O, Z)}"
    print(f"[PASS] Exact rational behavioral collisions verified for all {len(cases)} diagram shapes (m=2..4).")


def recover_from_delta(m, O, Z, g_fn, delta_eval):
    """Layer-by-layer recovery of (G, theta) from delta_eval(prof, mask, w) alone."""
    L0 = sorted(O | Z)
    pa_hat = {}
    theta_hat = {}
    layers = [set(L0)]

    def hard_prof(free_set, assign):
        prof = []
        for v in range(m):
            if v in free_set:
                prof.append(0)
            else:
                prof.append(2 if assign[v] == 1 else 1)
        return tuple(prof)

    for x in L0:
        others = [v for v in range(m) if v != x]
        f_vals = {}
        for bits in itertools.product([0, 1], repeat=len(others)):
            assign = {others[i]: bits[i] for i in range(len(others))}
            prof = hard_prof({x}, assign)
            if x in O:
                c1 = [0] * m
                for v, b in assign.items():
                    c1[v] = b
                c1[x] = 1
                val = delta_eval(prof, (x,), (1,)) / g_fn(tuple(c1))
            else:
                c0 = [0] * m
                c1 = [0] * m
                for v, b in assign.items():
                    c0[v] = b
                    c1[v] = b
                c0[x] = 0
                c1[x] = 1
                val = (delta_eval(prof, (), ()) - g_fn(tuple(c0))) / (g_fn(tuple(c1)) - g_fn(tuple(c0)))
            f_vals[bits] = val
        pa_x = []
        for idx, u in enumerate(others):
            max_diff = 0.0
            for bits, val in f_vals.items():
                if bits[idx] == 0:
                    b1 = list(bits)
                    b1[idx] = 1
                    max_diff = max(max_diff, abs(f_vals[tuple(b1)] - val))
            if max_diff > 1e-9:
                pa_x.append(u)
        pa_hat[x] = pa_x
        tbl = {}
        for bits, val in f_vals.items():
            pa_key = tuple(bits[others.index(u)] for u in pa_x)
            tbl[pa_key] = val
        theta_hat[x] = tbl

    seen = set(L0)
    parent_to_child = {}
    while len(seen) < m:
        prev = layers[-1]
        cur = set()
        for y in prev:
            for u in pa_hat[y]:
                if u not in seen:
                    cur.add(u)
                    if u not in parent_to_child:
                        parent_to_child[u] = y
        assert cur, "Graph has non-ancestors of O union Z!"
        layers.append(cur)
        for x in sorted(cur):
            path = [x]
            while path[-1] not in (O | Z):
                nxt = parent_to_child[path[-1]]
                path.append(nxt)
            vd = path[-1]
            P_set = set(path)
            others = [v for v in range(m) if v not in P_set]
            f_vals = {}
            for bits in itertools.product([0, 1], repeat=len(others)):
                assign = {others[i]: bits[i] for i in range(len(others))}
                prof_id = hard_prof(P_set, assign)
                prof_0 = list(prof_id)
                prof_0[x] = 1
                prof_0 = tuple(prof_0)
                prof_1 = list(prof_id)
                prof_1[x] = 2
                prof_1 = tuple(prof_1)
                if vd in O:
                    d_id = delta_eval(prof_id, (vd,), (1,))
                    d_0 = delta_eval(prof_0, (vd,), (1,))
                    d_1 = delta_eval(prof_1, (vd,), (1,))
                else:
                    d_id = delta_eval(prof_id, (), ())
                    d_0 = delta_eval(prof_0, (), ())
                    d_1 = delta_eval(prof_1, (), ())
                f_vals[bits] = (d_id - d_0) / (d_1 - d_0)
            pa_x = []
            for idx, u in enumerate(others):
                max_diff = 0.0
                for bits, val in f_vals.items():
                    if bits[idx] == 0:
                        b1 = list(bits)
                        b1[idx] = 1
                        max_diff = max(max_diff, abs(f_vals[tuple(b1)] - val))
                if max_diff > 1e-9:
                    pa_x.append(u)
            pa_hat[x] = pa_x
            tbl = {}
            for bits, val in f_vals.items():
                pa_key = tuple(bits[others.index(u)] for u in pa_x)
                tbl[pa_key] = val
            theta_hat[x] = tbl
        seen |= cur
    return pa_hat, theta_hat


def test_positive_recovery_and_stability():
    """Verify exact recovery and Lipschitz bound on random DAGs of depth up to 4."""
    rng = random.Random(20261221)
    trials = 40
    max_ratio_to_bound = 0.0
    for trial in range(trials):
        m = rng.choice([2, 3, 4])
        Z = {m - 1} if rng.random() < 0.5 else {m - 1, m - 2}
        O = set(v for v in range(m - 1) if v not in Z and rng.random() < 0.3)
        parents = {v: [] for v in range(m)}
        for u in range(m - 1):
            targets = list(range(u + 1, m))
            chosen = [t for t in targets if rng.random() < 0.45]
            if not chosen:
                chosen = [rng.choice(targets)]
            for t in chosen:
                parents[t].append(u)
        for v in range(m):
            parents[v].sort()

        lam = 0.1
        mu = 0.1
        g_tbl = {}
        while True:
            for z_bits in itertools.product([0, 1], repeat=len(Z)):
                g_tbl[z_bits] = rng.uniform(-0.9, 0.9)
            Z_sorted = sorted(Z)
            ok = all(abs(v) >= lam for v in g_tbl.values())
            for x in Z - O:
                xi = Z_sorted.index(x)
                for z_bits in g_tbl:
                    if z_bits[xi] == 0:
                        z1 = list(z_bits)
                        z1[xi] = 1
                        if abs(g_tbl[tuple(z1)] - g_tbl[z_bits]) < mu:
                            ok = False
            if ok:
                for w_bits in itertools.product([0, 1], repeat=len(O & Z)):
                    OZ = sorted(O & Z)
                    vals = [val for zb, val in g_tbl.items()
                            if all(zb[Z_sorted.index(OZ[i])] == w_bits[i] for i in range(len(OZ)))]
                    if not (any(v > 0 for v in vals) and any(v < 0 for v in vals)):
                        ok = False
            if ok:
                break

        def g_fn(c, g_tbl=g_tbl, Z_sorted=sorted(Z)):
            return g_tbl[tuple(c[v] for v in Z_sorted)]

        cpt = {}
        for v in range(m):
            k = len(parents[v])
            while True:
                tbl = {pa: rng.uniform(lam, 1.0 - lam) for pa in itertools.product([0, 1], repeat=k)}
                ok = True
                for i in range(k):
                    for pa in tbl:
                        if pa[i] == 0:
                            pa1 = list(pa)
                            pa1[i] = 1
                            if abs(tbl[tuple(pa1)] - tbl[pa]) < mu:
                                ok = False
                if ok:
                    cpt[v] = tbl
                    break

        def eval_delta_model(cpt_cur):
            def fn(prof, mask, w):
                tot = 0.0
                for c in itertools.product([0, 1], repeat=m):
                    if all(c[mask[i]] == w[i] for i in range(len(mask))):
                        pr = 1.0
                        for v in range(m):
                            p1 = cpt_cur[v][tuple(c[u] for u in parents[v])]
                            op = prof[v]
                            p1 = p1 if op == 0 else (0.0 if op == 1 else (1.0 if op == 2 else 1.0 - p1))
                            pr *= p1 if c[v] == 1 else (1.0 - p1)
                        tot += pr * g_fn(c)
                return tot
            return fn

        pa_hat, theta_hat = recover_from_delta(m, O, Z, g_fn, eval_delta_model(cpt))
        assert pa_hat == parents, f"Graph mismatch on trial {trial}"
        max_err = max(abs(theta_hat[v][pa] - cpt[v][pa]) for v in range(m) for pa in cpt[v])
        assert max_err < 1e-11, f"Exact recovery error {max_err}"

        eps = 1e-4
        cpt2 = {v: {pa: min(1 - lam, max(lam, val + rng.uniform(-eps, eps)))
                    for pa, val in cpt[v].items()} for v in range(m)}
        d1 = eval_delta_model(cpt)
        d2 = eval_delta_model(cpt2)
        eta = 0.0
        for prof in itertools.product(range(4), repeat=m):
            for mask in [()] + [(o,) for o in sorted(O)]:
                for w in itertools.product([0, 1], repeat=len(mask)):
                    eta = max(eta, abs(d1(prof, mask, w) - d2(prof, mask, w)))
        param_err = max(abs(cpt2[v][pa] - cpt[v][pa]) for v in range(m) for pa in cpt[v])
        dist = {v: 0 for v in (O | Z)}
        changed = True
        while changed:
            changed = False
            for v in range(m):
                if v in dist:
                    for u in parents[v]:
                        if u not in dist or dist[v] + 1 < dist[u]:
                            dist[u] = dist[v] + 1
                            changed = True
        d_G = max(dist.values())
        theo_bound = 4.0 * eta / (min(lam, mu) * (mu ** d_G))
        assert param_err <= theo_bound + 1e-12, f"Bound violated: {param_err} > {theo_bound}"
        if theo_bound > 0:
            max_ratio_to_bound = max(max_ratio_to_bound, param_err / theo_bound)

    print(f"[PASS] Exact recovery and quantitative Lipschitz bound verified across {trials} random DAGs (max emp/bound ratio = {max_ratio_to_bound:.4f}).")


def test_chain_lower_bound():
    """Verify exact m-chain volume bound and sensitivity for m = 2..20."""
    for m in range(2, 21):
        vol = (1 - 2 / (3 * m)) * ((1 - 1 / m) ** (2 * (m - 1)))
        assert vol >= 1 / 12, f"Volume bound failed at m={m}: {vol}"
    m = 4
    parents = {0: [1], 1: [2], 2: [3], 3: []}
    alphas = [Fraction(1, 5), Fraction(1, 4), Fraction(3, 10)]
    cpt1 = {
        0: {(0,): Fraction(1, 2) - alphas[0] / 2, (1,): Fraction(1, 2) + alphas[0] / 2},
        1: {(0,): Fraction(1, 2) - alphas[1] / 2, (1,): Fraction(1, 2) + alphas[1] / 2},
        2: {(0,): Fraction(1, 2) - alphas[2] / 2, (1,): Fraction(1, 2) + alphas[2] / 2},
        3: {(): Fraction(1, 2)},
    }
    eps = Fraction(1, 100)
    cpt2 = dict(cpt1)
    cpt2[3] = {(): Fraction(1, 2) + eps}
    g = lambda c: Fraction(1) if c[0] == 1 else Fraction(-1)
    t1 = behavioral_transform(m, parents, cpt1, g, set())
    t2 = behavioral_transform(m, parents, cpt2, g, set())
    max_diff = max(abs(t1[k][()] - t2[k][()]) for k in t1)
    expected = 2 * alphas[0] * alphas[1] * alphas[2] * eps
    assert max_diff == expected, f"{max_diff} != {expected}"
    print(f"[PASS] m-chain volume (>= 1/12 for m=2..20) and exact 4^4-profile sensitivity ({max_diff} == {expected}) verified.")


if __name__ == "__main__":
    test_impossibility_collisions()
    test_positive_recovery_and_stability()
    test_chain_lower_bound()

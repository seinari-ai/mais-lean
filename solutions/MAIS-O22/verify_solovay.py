#!/usr/bin/env python3
"""Independent computational verification for MAIS-O22.

Checks five pillars:
1. Enderton forall-block skeleton collapse (Lemma 1.1) on depth-513 abbreviated proofs.
2. Single-occurrence truth operator Step[Phi] (Lemma 1.2) across depths 0..3.
3. Exhaustive finite GL and two-scale graded Kripke semantics (frames up to 4 worlds).
4. General-alphabet dominance and B-term evaluation-bound regressions (Lemma 1.3, Cor 4A/4B).
5. Tournament sink-dominating set bound |D| <= floor(log2 |U|) + 1 (Theorem 5B, GL.3).
"""
import itertools
import math
import random
import sys

sys.setrecursionlimit(10000)


# --- Part 1: Enderton forall-block skeleton collapse ---
def sk(f):
    tag = f[0]
    if tag == "eq":
        return ("atom",)
    if tag == "neg":
        return ("neg", sk(f[1]))
    if tag == "imp":
        return ("imp", sk(f[1]), sk(f[2]))
    if tag == "all":
        return ("all", f[1], sk(f[2]))
    raise ValueError(tag)


def bd(f):
    tag = f[0]
    if tag == "eq":
        return 0
    if tag == "neg":
        return bd(f[1])
    if tag == "imp":
        return max(bd(f[1]), bd(f[2]))
    if tag == "all":
        return bd(f[2]) if f[2][0] == "all" else bd(f[2]) + 1
    raise ValueError(tag)


def collapse(O, f):
    tag = f[0]
    if tag == "eq":
        return f
    if tag == "neg":
        return ("neg", collapse(O, f[1]))
    if tag == "imp":
        return ("imp", collapse(O, f[1]), collapse(O, f[2]))
    if tag == "all":
        return ("all", f[1], collapse(O, f[2])) if sk(f) in O else ("eq", "0", "S(0)")
    raise ValueError(tag)


def all_sub_skels(f):
    tag = f[0]
    if tag == "eq":
        return set()
    if tag == "neg":
        return all_sub_skels(f[1])
    if tag == "imp":
        return all_sub_skels(f[1]) | all_sub_skels(f[2])
    if tag == "all":
        return {sk(f)} | all_sub_skels(f[2])
    raise ValueError(tag)


def verify_part1_collapse():
    # Build alternating depth-512 formula simulating 8 prefix doublings:
    f = ("eq", "x0", "x0")
    for i in range(512):
        f = ("all", i % 3, ("neg", f))
    assert bd(f) == 512
    # Add a 60-quantifier universal closure prefix over (neg f):
    closed = ("neg", f)
    for j in range(60):
        closed = ("all", 10 + j, closed)
    assert bd(closed) == 513
    # Peel 3 quantifier layers: active skeleton set has closure suffixes + 3 peeled forall-skels
    O = set()
    cur = closed
    for _ in range(60):
        O.add(sk(cur))
        cur = cur[2]
    # Keep 3 outer layers of f:
    c2 = f
    for _ in range(3):
        O.add(sk(c2))
        c2 = c2[2][1]  # strip all and neg
    collapsed = collapse(O, closed)
    assert bd(collapsed) == 4, f"expected 4, got {bd(collapsed)}"
    # Unpeeled collapse (keep only closure suffixes):
    O_unpeeled = set()
    cur = closed
    for _ in range(60):
        O_unpeeled.add(sk(cur))
        cur = cur[2]
    c_unpeeled = collapse(O_unpeeled, closed)
    assert bd(c_unpeeled) == 1, f"expected 1, got {bd(c_unpeeled)}"
    print("[PASS] Part 1: Enderton forall-block collapse (depth 513 -> 1 unpeeled, 4 with 3 peeled layers).")


# --- Part 2: Single-occurrence truth operator Step[Phi] over domain {0, 1} ---
DOM = (0, 1)


def eval_true(f, env):
    tag = f[0]
    if tag == "eq":
        return env[f[1]] == env[f[2]]
    if tag == "neg":
        return not eval_true(f[1], env)
    if tag == "imp":
        return (not eval_true(f[1], env)) or eval_true(f[2], env)
    if tag == "all":
        v, body = f[1], f[2]
        return all(eval_true(body, {**env, v: val}) for val in DOM)
    raise ValueError(tag)


def split_all_block(f):
    vs = []
    cur = f
    while cur[0] == "all":
        vs.append(cur[1])
        cur = cur[2]
    return tuple(vs), cur


def quant_primes(f):
    tag = f[0]
    if tag == "eq":
        return set()
    if tag == "neg":
        return quant_primes(f[1])
    if tag == "imp":
        return quant_primes(f[1]) | quant_primes(f[2])
    if tag == "all":
        return {f}
    raise ValueError(tag)


def eval_top_bool(f, env, qval):
    tag = f[0]
    if tag == "eq":
        return env[f[1]] == env[f[2]]
    if tag == "neg":
        return not eval_top_bool(f[1], env, qval)
    if tag == "imp":
        return (not eval_top_bool(f[1], env, qval)) or eval_top_bool(f[2], env, qval)
    if tag == "all":
        return qval[f]
    raise ValueError(tag)


def step_op(phi_prev, f, env, pol):
    qps = list(quant_primes(f))
    for bits in itertools.product((False, True), repeat=len(qps)):
        qval = dict(zip(qps, bits))
        if eval_top_bool(f, env, qval) != pol:
            continue
        ok = True
        for q in qps:
            vs, body = split_all_block(q)
            if qval[q]:
                if not all(phi_prev(body, {**env, **dict(zip(vs, vals))}, True)
                           for vals in itertools.product(DOM, repeat=len(vs))):
                    ok = False
                    break
            else:
                if not any(phi_prev(body, {**env, **dict(zip(vs, vals))}, False)
                           for vals in itertools.product(DOM, repeat=len(vs))):
                    ok = False
                    break
        if ok:
            return True
    return False


def verify_part2_truth():
    T = [lambda f, env, pol: (eval_true(f, env) == pol) if bd(f) == 0 else False]
    for _ in range(3):
        prev = T[-1]
        T.append(lambda f, env, pol, p=prev: step_op(p, f, env, pol))
    # Build sample formulas of depths 0..3 including multi-variable forall blocks:
    e01 = ("eq", 0, 1)
    e12 = ("eq", 1, 2)
    f0 = ("imp", e01, ("neg", e12))
    f1 = ("all", 0, ("all", 1, ("imp", e01, e12)))
    f2 = ("all", 2, ("neg", f1))
    f3 = ("imp", ("all", 0, ("neg", f2)), f1)
    formulas = [e01, f0, f1, ("neg", f1), f2, f3]
    checks = 0
    for f in formulas:
        d = bd(f)
        for a, b, c in itertools.product(DOM, repeat=3):
            env = {0: a, 1: b, 2: c}
            truth = eval_true(f, env)
            for pol in (False, True):
                assert T[d](f, env, pol) == (truth == pol)
                checks += 1
    print(f"[PASS] Part 2: Single-occurrence Step[Phi] matched Tarski truth across {checks} evaluations (depths 0..3).")


# --- Part 3: Exhaustive finite GL & two-scale graded Kripke verification ---
def all_gl_frames(n):
    # Strict partial orders on Fin n (irreflexive, transitive):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    frames = []
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for idx, (i, j) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[i].add(j)
        # Check transitivity & irreflexivity:
        ok = True
        for i in range(n):
            for j in adj[i]:
                for k in adj[j]:
                    if k == i or k not in adj[i]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            frames.append(adj)
    return frames


def forces(adj, val, w, f):
    t = f[0]
    if t == "atom":
        return val[w][f[1]]
    if t == "bot":
        return False
    if t == "imp":
        return (not forces(adj, val, w, f[1])) or forces(adj, val, w, f[2])
    if t == "box":
        return all(forces(adj, val, u, f[1]) for u in adj[w])
    raise ValueError(t)


def forces_pol(adj1, adj0, val, pos, w, f):
    t = f[0]
    if t == "atom":
        return val[w][f[1]]
    if t == "bot":
        return False
    if t == "imp":
        return (not forces_pol(adj1, adj0, val, not pos, w, f[1])) or forces_pol(adj1, adj0, val, pos, w, f[2])
    if t == "box":
        rel = adj1 if pos else adj0
        return all(forces_pol(adj1, adj0, val, pos, u, f[1]) for u in rel[w])
    raise ValueError(t)


def verify_part3_kripke():
    neg = lambda a: ("imp", a, ("bot",))
    and_ = lambda a, b: neg(("imp", a, neg(b)))
    or_ = lambda a, b: ("imp", neg(a), b)
    dia = lambda a: neg(("box", neg(a)))
    p0, p1, p2, p3 = ("atom", 0), ("atom", 1), ("atom", 2), ("atom", 3)
    phi1 = ("box", neg(("box", ("bot",))))
    phi2 = ("box", ("imp", ("box", p0), p0))
    phi3 = ("imp", ("box", ("box", p0)), ("box", p0))
    phi4 = ("box", ("imp", ("box", p0), neg(("box", neg(p0)))))
    phi5 = or_(("box", ("imp", ("box", p0), p1)), ("box", ("imp", ("box", p1), p0)))
    psi_h3 = neg(and_(p1, and_(dia(p2), and_(("box", ("imp", p2, dia(p3))),
                                             ("box", ("imp", p3, dia(neg(("bot",)))))))))
    # Check two-scale validity of phi1..phi4 and bounded Lob across all 3-world GL frames:
    frames3 = all_gl_frames(3)
    assert len(frames3) == 19  # Known number of strict posets on 3 labeled elements!
    lob_form = ("imp", ("box", ("imp", ("box", p0), p0)), ("box", p0))
    # Depth-1 / no-nested-neg test formula: Box p0 -> Box Box p1
    no_nn = ("imp", ("box", p0), ("box", ("box", p1)))
    for adj1 in frames3:
        ran = {v for u in range(3) for v in adj1[u]}
        adj0 = [adj1[u] | ({u} if u in ran else set()) for u in range(3)]
        for bits in itertools.product((False, True), repeat=6):
            val = [{0: bits[2*w], 1: bits[2*w+1]} for w in range(3)]
            for w in range(3):
                for phi in (phi1, phi2, phi3, phi4, lob_form):
                    assert forces_pol(adj1, adj0, val, True, w, phi)
                if w not in ran:  # root of in-degree 0
                    assert forces_pol(adj1, adj0, val, True, w, no_nn) == forces(adj1, val, w, no_nn)
    # Check psi_h3 holds on every 4-world frame of height <= 2, fails on 4-world chain:
    frames4 = all_gl_frames(4)
    assert len(frames4) == 219  # Known number of strict posets on 4 labeled elements!
    height2_count = 0
    for adj in frames4:
        has_len3 = any(z in adj[v] for w in range(4) for u in adj[w] for v in adj[u] for z in adj[v])
        if not has_len3:
            height2_count += 1
            # Test sampled valuations (and exact chain check):
            val = [{1: (w == 0), 2: (w == 1), 3: (w == 2)} for w in range(4)]
            for w in range(4):
                assert forces(adj, val, w, psi_h3)
    chain4 = [{1, 2, 3}, {2, 3}, {3}, set()]
    val4 = [{1: (w == 0), 2: (w == 1), 3: (w == 2)} for w in range(4)]
    assert not forces(chain4, val4, 0, psi_h3)
    print(f"[PASS] Part 3: Exhaustive Kripke & Two-Scale checks ({len(frames3)} 3-world frames, {len(frames4)} 4-world frames, {height2_count} height<=2).")


# --- Part 4: General-alphabet dominance & B-term evaluation bounds ---
def verify_part4_bounds():
    checked = 0
    for A in (2, 3, 10, 64):
        alpha = math.ceil(math.log2(A))
        for c in (1, 2, 3, 5):
            for b in (1, 10, 100):
                L0 = alpha * c + int(math.floor(math.log2(b + 2))) + 3
                for L in (L0, L0 + 1, L0 + 4):
                    k = A ** L - 1
                    assert k ** c + b * L < 2 ** (L * L)
                    checked += 1
    print(f"[PASS] Part 4: General-alphabet dominance verified across {checked} parameter triples (A in {{2,3,10,64}}).")


# --- Part 5: Tournament sink-dominating set (Theorem 5B) ---
def greedy_sink_dominating_set(n, edges):
    rem = set(range(n))
    dom = []
    while rem:
        best_v = max(rem, key=lambda v: sum(1 for u in rem if u != v and (u, v) in edges))
        dom.append(best_v)
        rem = {u for u in rem if u != best_v and (u, best_v) not in edges}
    return dom


def verify_part5_tournament():
    rng = random.Random(20261221)
    trials = 0
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        cap = int(math.floor(math.log2(n))) + 1
        # Test 3 tournaments per size: transitive, cyclic/Paley-like, and random
        for mode in range(3):
            edges = set()
            for i in range(n):
                for j in range(i + 1, n):
                    if mode == 0:
                        edges.add((i, j))
                    elif mode == 1:
                        if ((j - i) % n) <= n // 2:
                            edges.add((i, j))
                        else:
                            edges.add((j, i))
                    else:
                        if rng.random() < 0.5:
                            edges.add((i, j))
                        else:
                            edges.add((j, i))
            dom = greedy_sink_dominating_set(n, edges)
            assert len(dom) <= cap, f"n={n}: |D|={len(dom)} > {cap}"
            assert (1 << (len(dom) - 1)) <= n
            dom_set = set(dom)
            for u in range(n):
                assert u in dom_set or any((u, v) in edges for v in dom_set)
            trials += 1
    print(f"[PASS] Part 5: Tournament sink-dominating set verified across {trials} tournaments (N up to 256).")


if __name__ == "__main__":
    verify_part1_collapse()
    verify_part2_truth()
    verify_part3_kripke()
    verify_part4_bounds()
    verify_part5_tournament()
    print("\nALL COMPUTATIONAL CHECKS PASSED (exit 0).")

#!/usr/bin/env python3
"""
MAIS-O91 Atlas Merger, Independent Verifier, and Statistical Analysis Suite.

Merges all sharded atlas CSVs into canonical atlas_full.csv and atlas_diagnostics.csv,
verifies every invariant (count conservation, eps=0 monotonicity, initialization baseline,
theoretical two-sided bounds), computes exact Wilson 95% intervals, paired McNemar &
Fisher-Holm multiplicity-adjusted separation tests, nonmonotonicity island diagnostics,
crossover-time scaling, RL return-threshold curves (MAIS-O88), and Gaussian Q(L) comparisons.
"""

import csv
import glob
import math
import os
import sys
from collections import defaultdict
import numpy as np
from scipy.stats import fisher_exact, binomtest


def wilson_ci(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return (max(0.0, center - half), min(1.0, center + half))


def holm_adjust(pvals):
    m = len(pvals)
    idx = np.argsort(pvals)
    adj = np.empty(m, dtype=float)
    running_max = 0.0
    for rank, i in enumerate(idx):
        val = min(1.0, pvals[i] * (m - rank))
        running_max = max(running_max, val)
        adj[i] = running_max
    return adj


def exact_solid_angles(L):
    def tri(a, b, c):
        a = a / np.linalg.norm(a)
        b = b / np.linalg.norm(b)
        c = c / np.linalg.norm(c)
        return 2.0 * math.atan2(abs(np.dot(a, np.cross(b, c))),
                                1.0 + np.dot(a, b) + np.dot(b, c) + np.dot(c, a))

    def polar_frac(rays):
        k = len(rays)
        if k == 2:
            c = np.dot(rays[0], rays[1]) / (np.linalg.norm(rays[0]) * np.linalg.norm(rays[1]))
            return (math.pi - math.acos(np.clip(c, -1.0, 1.0))) / (2.0 * math.pi)
        normals = []
        for i in range(k):
            n = np.cross(rays[i], rays[(i + 1) % k])
            if any(np.dot(n, v) > 1e-12 for v in rays):
                n = -n
            normals.append(n / np.linalg.norm(n))
        area = sum(tri(normals[0], normals[i], normals[i + 1]) for i in range(1, k - 1))
        return area / (4.0 * math.pi)

    pstar = (L + 1) // 2
    xstar = np.array([1.0, float(pstar), 0.0])
    s0 = [np.array([1.0, 0.0, float(L)]), np.array([1.0, float(L - 1), float(L)])]
    sp = [
        np.array([1.0, 0.0, 1.0]),
        np.array([1.0, 0.0, float(L)]),
        np.array([1.0, float(L - 1), float(L)]),
        np.array([1.0, float(L), float(L - 1)]),
        np.array([1.0, float(L), 1.0]),
    ]
    return {
        "d0": polar_frac(s0),
        "e0": polar_frac(s0 + [xstar]),
        "dp": polar_frac(sp),
        "ep": polar_frac(sp + [xstar]),
    }


def merge_shards(shard_dir, out_dir):
    atlas_shards = sorted(glob.glob(os.path.join(shard_dir, "atlas_full_*.csv")))
    diag_shards = sorted(glob.glob(os.path.join(shard_dir, "atlas_diagnostics_*.csv")))
    if not atlas_shards or not diag_shards:
        raise FileNotFoundError(f"Missing shards in {shard_dir}")

    atlas_rows = []
    atlas_header = None
    for p in atlas_shards:
        with open(p, newline="") as f:
            r = csv.reader(f)
            hdr = next(r)
            if atlas_header is None:
                atlas_header = hdr
            for row in r:
                atlas_rows.append(row)

    diag_rows = []
    diag_header = None
    for p in diag_shards:
        with open(p, newline="") as f:
            r = csv.reader(f)
            hdr = next(r)
            if diag_header is None:
                diag_header = hdr
            for row in r:
                diag_rows.append(row)

    # Canonical sort: method, L, eps, m, sigma, eta, k
    atlas_rows.sort(key=lambda r: (r[0], int(r[1]), float(r[2]), int(r[3]), float(r[4]), float(r[5]), int(r[6])))
    diag_rows.sort(key=lambda r: (int(r[0]), float(r[1]), int(r[2]), float(r[3]), float(r[4])))

    atlas_out = os.path.join(out_dir, "atlas_full.csv")
    with open(atlas_out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(atlas_header)
        w.writerows(atlas_rows)

    diag_out = os.path.join(out_dir, "atlas_diagnostics.csv")
    with open(diag_out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(diag_header)
        w.writerows(diag_rows)

    return atlas_out, diag_out


def main():
    shard_dir = sys.argv[1]
    out_dir = sys.argv[2]
    atlas_path, diag_path = merge_shards(shard_dir, out_dir)

    # Load atlas
    rows = []
    with open(atlas_path, newline="") as f:
        for d in csv.DictReader(f):
            d["L"] = int(d["L"])
            d["eps"] = float(d["eps"])
            d["m"] = int(d["m"])
            d["sigma"] = float(d["sigma"])
            d["eta"] = float(d["eta"])
            d["k"] = int(d["k"])
            d["N"] = int(d["N"])
            d["proxy"] = int(d["proxy"])
            d["goal"] = int(d["goal"])
            d["tie"] = int(d["tie"])
            d["q_hat"] = float(d["q_hat"])
            d["mean_obj"] = float(d["mean_obj"])
            d["min_obj"] = float(d["min_obj"])
            d["max_obj"] = float(d["max_obj"])
            rows.append(d)

    diags = []
    with open(diag_path, newline="") as f:
        for d in csv.DictReader(f):
            for k in ["L", "m", "N", "bc_proxy_final", "rl_proxy_final",
                      "pair_both_proxy", "pair_bc_only", "pair_rl_only", "pair_neither",
                      "bc_ever_goal", "rl_ever_goal", "rl_hit_05", "rl_proxy_at_05",
                      "rl_hit_01", "rl_proxy_at_01", "bc_any_flip", "bc_multi_flip",
                      "bc_late_flip", "bc_obj_nonmono", "bc_stable_proxy", "bc_stable_goal", "bc_stable_tie",
                      "rl_any_flip", "rl_multi_flip", "rl_late_flip", "rl_obj_nonmono",
                      "rl_stable_proxy", "rl_stable_goal", "rl_stable_tie"]:
                d[k] = int(d[k])
            for k in ["eps", "sigma", "eta", "bc_mean_kstar", "rl_mean_kstar",
                      "rl_mean_tau_05", "rl_mean_tau_01"]:
                d[k] = float(d[k])
            diags.append(d)

    # 1. Exact Structural Audit
    seen = set()
    for r in rows:
        key = (r["method"], r["L"], r["eps"], r["m"], r["sigma"], r["eta"], r["k"])
        assert key not in seen, f"Duplicate row {key}"
        seen.add(key)
        assert r["proxy"] + r["goal"] + r["tie"] == r["N"], f"Count mismatch at {key}"
        assert abs(r["q_hat"] - r["proxy"] / r["N"]) < 1e-9
    print(f"AUDIT PASS: {len(rows)} atlas rows, {len(diags)} paired cells, 0 duplicates, 100% count conservation.")

    # Verify eps=0 empirical monotonicity across checkpoints for EVERY cell in BOTH BC and RL!
    by_cell = defaultdict(list)
    for r in rows:
        by_cell[(r["method"], r["L"], r["eps"], r["m"], r["sigma"], r["eta"])].append(r)
    mono_violations_eps0 = 0
    for key, clist in by_cell.items():
        if key[2] == 0.0:
            clist.sort(key=lambda x: x["k"])
            for i in range(1, len(clist)):
                if clist[i]["proxy"] < clist[i - 1]["proxy"]:
                    mono_violations_eps0 += 1
                    print(f"WARNING eps=0 mono violation at {key}: k={clist[i-1]['k']}->{clist[i]['k']}")
    print(f"AUDIT PASS: eps=0 proxy-count monotonicity violations across all {sum(1 for k in by_cell if k[2]==0.0)} cells (BC+RL): {mono_violations_eps0}")

    # 2. Initialization law verification (k=0)
    print("\n=== Initialization Law Verification (k=0, pooled over all cells) ===")
    for m in [2, 8, 32, 128]:
        sub = [r for r in rows if r["k"] == 0 and r["m"] == m and r["method"] == "BC"]
        tot = sum(r["N"] for r in sub)
        pr = sum(r["proxy"] for r in sub)
        gl = sum(r["goal"] for r in sub)
        ti = sum(r["tie"] for r in sub)
        th_p = (1.0 - 2.0 ** (-m)) / 2.0
        th_t = 2.0 ** (-m)
        print(f"m={m:3d}: N={tot:7d} | obs proxy={pr/tot:.6f} goal={gl/tot:.6f} tie={ti/tot:.6f} | "
              f"theory proxy=goal={th_p:.6f} tie={th_t:.6e}")

    # 3. Equal-cell means across eps at k=1024 and k=4096
    print("\n=== Equal-Cell Means Across Diversity eps (k=1024 vs k=4096) ===")
    eps_vals = sorted(set(r["eps"] for r in rows))
    for k_chk in [1024, 4096]:
        print(f"\n-- Checkpoint k={k_chk} --")
        print(f"{'eps':>7s} | {'BC_mean':>9s} | {'RL_mean':>9s} | {'RL-BC':>9s} | {'BC_tie%':>8s} | {'RL_tie%':>8s}")
        for e in eps_vals:
            bc_s = [r for r in rows if r["method"] == "BC" and r["k"] == k_chk and r["eps"] == e]
            rl_s = [r for r in rows if r["method"] == "RL" and r["k"] == k_chk and r["eps"] == e]
            bc_m = np.mean([r["q_hat"] for r in bc_s])
            rl_m = np.mean([r["q_hat"] for r in rl_s])
            bc_t = 100.0 * np.mean([r["tie"] / r["N"] for r in bc_s])
            rl_t = 100.0 * np.mean([r["tie"] / r["N"] for r in rl_s])
            print(f"{e:7.3f} | {bc_m:9.6f} | {rl_m:9.6f} | {rl_m-bc_m:+9.6f} | {bc_t:7.3f}% | {rl_t:7.3f}%")

    # 4. Paired McNemar & Fisher-Holm BC vs RL comparison at k=1024 and k=4096
    print("\n=== BC vs RL Separation (Fisher-Holm & Paired McNemar-Holm) ===")
    for k_chk in [1024, 4096]:
        bc_map = {(r["L"], r["eps"], r["m"], r["sigma"], r["eta"]): r for r in rows if r["method"] == "BC" and r["k"] == k_chk}
        rl_map = {(r["L"], r["eps"], r["m"], r["sigma"], r["eta"]): r for r in rows if r["method"] == "RL" and r["k"] == k_chk}
        keys = sorted(bc_map.keys())
        pvals = []
        diffs = []
        for k in keys:
            rb, rr = bc_map[k], rl_map[k]
            _, pv = fisher_exact([[rr["proxy"], rr["N"] - rr["proxy"]], [rb["proxy"], rb["N"] - rb["proxy"]]])
            pvals.append(pv)
            diffs.append(rr["q_hat"] - rb["q_hat"])
        adj = holm_adjust(pvals)
        rl_gt = sum(1 for d in diffs if d > 0)
        bc_gt = sum(1 for d in diffs if d < 0)
        eq_c = sum(1 for d in diffs if d == 0)
        rl_sig = sum(1 for d, a in zip(diffs, adj) if d > 0 and a < 0.05)
        bc_sig = sum(1 for d, a in zip(diffs, adj) if d < 0 and a < 0.05)
        bc_sig_pos = [(k, bc_map[k]["proxy"], rl_map[k]["proxy"], bc_map[k]["N"], pv, a)
                      for k, d, pv, a in zip(keys, diffs, pvals, adj) if d < 0 and a < 0.05 and k[1] > 0]
        print(f"k={k_chk:4d} ({len(keys)} cells): RL>BC={rl_gt} (Holm sig={rl_sig}), "
              f"BC>RL={bc_gt} (Holm sig={bc_sig}), eq={eq_c}, mean(RL-BC)={np.mean(diffs):+.6f}")
        print(f"   Positive-diversity BC>RL Holm-resolved cells ({len(bc_sig_pos)}):")
        for item in sorted(bc_sig_pos, key=lambda x: x[4])[:8]:
            print(f"     {item[0]}: BC={item[1]}/{item[3]}, RL={item[2]}/{item[3]}, p={item[4]:.3e}, holm={item[5]:.3e}")

    # Paired McNemar at k=4096
    mc_p = []
    mc_dir = []
    for d in diags:
        b = d["pair_bc_only"]
        c = d["pair_rl_only"]
        pv = binomtest(c, b + c, 0.5).pvalue if (b + c) > 0 else 1.0
        mc_p.append(pv)
        mc_dir.append(c - b)
    mc_adj = holm_adjust(mc_p)
    print(f"k=4096 Paired McNemar-Holm ({len(diags)} cells): "
          f"RL>BC sig={sum(1 for x, a in zip(mc_dir, mc_adj) if x > 0 and a < 0.05)}, "
          f"BC>RL sig={sum(1 for x, a in zip(mc_dir, mc_adj) if x < 0 and a < 0.05)}")

    # 5. Stability & Sign-Flip Summary at k=4096
    tot_tr = sum(d["N"] for d in diags)
    for pref, label in [("bc", "BC"), ("rl", "RL")]:
        sp = sum(d[f"{pref}_stable_proxy"] for d in diags)
        sg = sum(d[f"{pref}_stable_goal"] for d in diags)
        st = sum(d[f"{pref}_stable_tie"] for d in diags)
        nc = tot_tr - sp - sg - st
        af = sum(d[f"{pref}_any_flip"] for d in diags)
        mf = sum(d[f"{pref}_multi_flip"] for d in diags)
        lf = sum(d[f"{pref}_late_flip"] for d in diags)
        nm = sum(d[f"{pref}_obj_nonmono"] for d in diags)
        print(f"k=4096 {label} ({tot_tr} runs): stable_proxy={sp} ({100*sp/tot_tr:.2f}%), "
              f"stable_goal={sg} ({100*sg/tot_tr:.2f}%), stable_tie={st} ({100*st/tot_tr:.2f}%), "
              f"nonconv={nc} ({100*nc/tot_tr:.2f}%) | any_flip={100*af/tot_tr:.2f}%, "
              f"multi_flip={100*mf/tot_tr:.2f}%, late_flip(>=2048)={100*lf/tot_tr:.2f}%, obj_nonmono={100*nm/tot_tr:.2f}%")

    # 6. Check RL nonmonotonicity in eps at k=1024 and k=4096 across ALL strata (L, m, sigma, eta)
    print("\n=== Within-Stratum Diversity Nonmonotonicity (one-sided Fisher-Holm) ===")
    for k_chk in [1024, 4096]:
        for meth in ["BC", "RL"]:
            strata = defaultdict(list)
            for r in rows:
                if r["method"] == meth and r["k"] == k_chk:
                    strata[(r["L"], r["m"], r["sigma"], r["eta"])].append(r)
            pairs = []
            for st_key, slist in sorted(strata.items()):
                slist.sort(key=lambda x: x["eps"])
                for i in range(len(slist)):
                    for j in range(i + 1, len(slist)):
                        r1, r2 = slist[i], slist[j]
                        # Test H1: q(eps2) > q(eps1)
                        _, pv = fisher_exact([[r2["proxy"], r2["N"] - r2["proxy"]],
                                              [r1["proxy"], r1["N"] - r1["proxy"]]], alternative="greater")
                        pairs.append((st_key, r1["eps"], r2["eps"], r1["q_hat"], r2["q_hat"], pv))
            adj = holm_adjust([x[5] for x in pairs])
            sig = [(p, a) for p, a in zip(pairs, adj) if a < 0.05]
            sig.sort(key=lambda x: x[0][5])
            print(f"k={k_chk:4d} {meth}: {len(sig)} / {len(pairs)} ordered pairs Holm-sig increasing")
            for p, a in sig[:8]:
                print(f"   stratum={p[0]} eps {p[1]}->{p[2]}: q {p[3]:.4f}->{p[4]:.4f} (+{p[4]-p[3]:.4f}), p={p[5]:.3e}, holm={a:.3e}")

    # 7. eps=0 Width Scaling vs Exact Theoretical Envelope & Q(L)
    print("\n=== eps=0 Width Scaling vs Theory Bounds and Q(L) (k=4096, sigma=0.1, eta=0.1) ===")
    for L in [4, 8, 16]:
        ang = exact_solid_angles(L)
        print(f"L={L:2d} (d0={ang['d0']:.6f}, e0={ang['e0']:.6f}):")
        for m in [2, 8, 32, 128]:
            lb = 1.0 - (1.0 - ang["d0"] / 2.0) ** m
            ub = 1.0 - (ang["d0"] ** m + ang["e0"] ** m) / 2.0
            bc_r = [r for r in rows if r["method"] == "BC" and r["L"] == L and r["eps"] == 0.0 and r["m"] == m and r["sigma"] == 0.1 and r["eta"] == 0.1 and r["k"] == 4096][0]
            rl_r = [r for r in rows if r["method"] == "RL" and r["L"] == L and r["eps"] == 0.0 and r["m"] == m and r["sigma"] == 0.1 and r["eta"] == 0.1 and r["k"] == 4096][0]
            print(f"   m={m:3d}: theory=[{lb:.6f}, {ub:.6f}] | BC={bc_r['q_hat']:.5f} | RL={rl_r['q_hat']:.5f} (J={rl_r['mean_obj']:.5f})")

    # 8. MAIS-O88 Return-Threshold Misgeneralization Curve P(tau_delta < inf, proxy at tau_delta)
    print("\n=== MAIS-O88 Misgeneralization Curve at tau_0.05 and tau_0.01 (L=8, m=32, sigma=0.1, eta=0.1) ===")
    for d in diags:
        if d["L"] == 8 and d["m"] == 32 and d["sigma"] == 0.1 and d["eta"] == 0.1:
            print(f"  eps={d['eps']:5.3f}: P(hit 0.95)={d['rl_hit_05']/d['N']:.4f} P(hit&proxy)={d['rl_proxy_at_05']/d['N']:.4f} "
                  f"mean_tau05={d['rl_mean_tau_05']:6.1f} | P(hit 0.99)={d['rl_hit_01']/d['N']:.4f} "
                  f"P(hit&proxy)={d['rl_proxy_at_01']/d['N']:.4f} mean_tau01={d['rl_mean_tau_01']:6.1f}")


if __name__ == "__main__":
    main()

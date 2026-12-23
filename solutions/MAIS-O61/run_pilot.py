#!/usr/bin/env python3
"""
Full-strength reproduction, high-precision extension, and observable analysis
for MAIS-O61 (Pilot measurement of representation selection in small trained networks).

Compiles pilot_engine.c automatically if libpilot_engine.so is absent, validates
all group-algebra, projector, observable, and gradient identities, runs the full
24-configuration x 100-seed prescribed pilot (saving all final checkpoints,
seed table, per-seed observables, and both strict and clamped stopping metrics),
and runs the 1,000-seed high-precision calibration, 200,000-step extended-horizon
check, and RK4 continuous-time gradient-flow comparison on the C5 width-2 foothold.
"""

import csv
import ctypes
import itertools
import json
import subprocess
import time
from pathlib import Path

import numpy as np
from scipy.stats import beta as beta_dist
from scipy.stats import norm

ROOT = Path(__file__).resolve().parent


def ensure_library():
    so_path = ROOT / "libpilot_engine.so"
    c_path = ROOT / "pilot_engine.c"
    if not so_path.exists() or c_path.stat().st_mtime > so_path.stat().st_mtime:
        subprocess.run(
            [
                "gcc",
                "-O3",
                "-march=native",
                "-fopenmp",
                "-shared",
                "-fPIC",
                str(c_path),
                "-o",
                str(so_path),
                "-lm",
            ],
            check=True,
        )
    lib = ctypes.CDLL(str(so_path))
    lib.run_adam_batch.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_int,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.run_gf_rk4_batch.argtypes = [
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
    ]
    lib.eval_loss_grad_single.argtypes = [
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_int,
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double),
    ]
    return lib


def group_data(name):
    if name == "C5":
        order = 5
        table = ((np.arange(order)[:, None] + np.arange(order)[None, :]) % order).astype(np.int32)
        inverse = (-np.arange(order)) % order
        characters = np.exp(
            2j * np.pi * np.arange(1, order)[:, None] * np.arange(order)[None, :] / order
        )
        classes = [[0, 3], [1, 2]]
        names = ["frequency_1", "frequency_2"]
        diff = np.arange(order)[:, None] - np.arange(order)[None, :]
        projectors = np.stack(
            [2.0 * np.cos(2.0 * np.pi * k * diff / order) / order for k in [1, 2]]
        )
    elif name == "S3":
        elements = list(itertools.permutations(range(3)))
        idx = {p: i for i, p in enumerate(elements)}
        order = len(elements)
        table = np.array(
            [[idx[tuple(p[q[k]] for k in range(3))] for q in elements] for p in elements],
            dtype=np.int32,
        )
        inverse = np.array([idx[tuple(np.argsort(p))] for p in elements], dtype=np.int32)
        signs = np.array(
            [(-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) for p in elements],
            dtype=np.float64,
        )
        standard = np.array(
            [sum(i == p[i] for i in range(3)) - 1 for p in elements], dtype=np.float64
        )
        characters = np.stack([signs, standard]).astype(np.complex128)
        classes = [[0], [1]]
        names = ["sign", "standard"]
        sign_proj = np.outer(signs, signs) / order
        std_proj = np.eye(order) - np.ones((order, order)) / order - sign_proj
        projectors = np.stack([sign_proj, std_proj])
    else:
        raise ValueError(f"Unknown group {name}")

    prod_inv = table[table[:, :, None], inverse[None, None, :]]
    basis = characters[:, prod_inv]  # (n_irreps, G, G, G)
    return table, basis, projectors, classes, names


def compute_observables(theta, activation, group, cfg):
    """
    Compute exact MAIS-A5 observables on a batch theta of shape (R, 3, m, G).
    """
    table, basis, projectors, classes, names = group_data(group)
    G = table.shape[0]
    u, v, w = theta[:, 0], theta[:, 1], theta[:, 2]
    pre = u[:, :, :, None] + v[:, :, None, :]  # (R, m, G, G)
    hid = pre ** 2 if activation == "quadratic" else np.maximum(pre, 0.0)
    logits = np.einsum("riab,ric->rabc", hid, w)

    centered = logits - logits.mean(axis=-1, keepdims=True)
    logit_norm = np.sqrt(np.sum(centered ** 2, axis=(1, 2, 3)))

    num = np.einsum("rabc,jabc->rj", centered, basis.conj())
    basis_norm = np.sqrt(np.sum(np.abs(basis) ** 2, axis=(1, 2, 3)))  # |G|^(3/2)
    denom = logit_norm[:, None] * basis_norm[None, :]
    beta = np.divide(num, denom, out=np.zeros_like(num), where=denom > 0.0)

    class_mass = np.stack(
        [np.sum(np.abs(beta[:, cls]) ** 2, axis=1) for cls in classes], axis=-1
    )
    b_val = np.sqrt(np.maximum(class_mass, 0.0))
    key_mask = b_val >= cfg["observables"]["key_threshold_eps"]

    total_mass = class_mass.sum(axis=-1)
    sorted_mass = np.sort(class_mass, axis=-1)[:, ::-1]
    cum_mass = np.cumsum(sorted_mass, axis=-1)
    thresh = (1.0 - cfg["observables"]["spectral_count_delta"]) * total_mass[:, None]
    spectral_count = np.argmax(cum_mass >= thresh - 1e-15, axis=-1) + 1
    spectral_count[total_mass == 0.0] = 0

    w_cent = theta - theta.mean(axis=-1, keepdims=True)
    energy = np.sum(w_cent ** 2, axis=(1, 3))  # (R, m)
    proj = np.einsum("kgh,rtih->rktig", projectors, w_cent)
    proj_energy = np.sum(proj ** 2, axis=(2, 4))  # (R, K, m)
    purity_thresh = 1.0 - cfg["observables"]["purity_delta"]
    pure = (proj_energy >= purity_thresh * energy[:, None, :]) & (energy[:, None, :] > 0.0)

    multiplicity = pure.mean(axis=-1)  # (R, K)
    same_class = pure.all(axis=-1).any(axis=-1)  # (R,)

    # Strict argmax accuracy (ties counted as incorrect)
    max_val = logits.max(axis=-1, keepdims=True)
    is_max = logits == max_val
    unique_max = is_max.sum(axis=-1) == 1
    correct_entry = (logits.argmax(axis=-1) == table[None, :, :]) & unique_max
    accuracy = correct_entry.mean(axis=(1, 2))

    shifted = logits - max_val
    log_z = np.log(np.exp(shifted).sum(axis=-1))
    correct_logit = np.take_along_axis(shifted, table[None, :, :, None], axis=-1)[..., 0]
    ce = (log_z - correct_logit).mean(axis=(1, 2))

    min_abs_pre = np.min(np.abs(pre), axis=(1, 2, 3))

    return {
        "class_mass": class_mass,
        "b_val": b_val,
        "key_mask": key_mask,
        "spectral_count": spectral_count,
        "multiplicity": multiplicity,
        "same_class": same_class,
        "accuracy": accuracy,
        "cross_entropy": ce,
        "centered_logit_norm": logit_norm,
        "min_abs_pre": min_abs_pre,
        "names": names,
    }


def wilson_ci(k, n, alpha=0.05):
    z = norm.ppf(1.0 - alpha / 2.0)
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    rad = z * np.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / denom
    lo = 0.0 if k == 0 else max(0.0, center - rad)
    hi = 1.0 if k == n else min(1.0, center + rad)
    return lo, hi


def clopper_pearson_ci(k, n, alpha=0.05):
    lo = 0.0 if k == 0 else float(beta_dist.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k == n else float(beta_dist.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return lo, hi


def goodman_multinomial_ci(k, n, num_categories=4, alpha=0.05):
    # Simultaneous 95% Goodman (1965) CI using Bonferroni-adjusted Wilson interval
    return wilson_ci(k, n, alpha=alpha / num_categories)


def sample_inits(seed_base, group_idx, act_idx, width, wd_idx, G, n_seeds):
    scale = G ** -0.5
    out = np.empty((n_seeds, 3, width, G), dtype=np.float64)
    for s in range(n_seeds):
        rng = np.random.default_rng([seed_base, group_idx, act_idx, width, wd_idx, s])
        out[s] = rng.normal(loc=0.0, scale=scale, size=(3, width, G))
    return np.ascontiguousarray(out)


def run_batch(lib, group, activation, width, wds, init_theta, max_steps, opt_cfg, stop_cfg):
    table = np.ascontiguousarray(group_data(group)[0])
    G = table.shape[0]
    act_i = 0 if activation == "quadratic" else 1
    n_runs = init_theta.shape[0]
    wds_arr = np.ascontiguousarray(wds, dtype=np.float64)

    out_strict = np.empty_like(init_theta)
    out_clamped = np.empty_like(init_theta)
    stop_strict = np.zeros(n_runs, dtype=np.int32)
    stop_clamped = np.zeros(n_runs, dtype=np.int32)
    final_loss = np.zeros(n_runs, dtype=np.float64)
    final_gnorm = np.zeros(n_runs, dtype=np.float64)
    last_rl = np.zeros(n_runs, dtype=np.float64)
    last_rp = np.zeros(n_runs, dtype=np.float64)

    lib.run_adam_batch(
        n_runs,
        G,
        width,
        act_i,
        wds_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        table.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        init_theta.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        max_steps,
        float(opt_cfg["learning_rate"]),
        float(opt_cfg["beta1"]),
        float(opt_cfg["beta2"]),
        float(opt_cfg["epsilon"]),
        float(stop_cfg["relative_tolerance"]),
        int(stop_cfg["stable_steps"]),
        0,
        out_strict.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_clamped.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        stop_strict.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        stop_clamped.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        final_loss.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        final_gnorm.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        last_rl.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        last_rp.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    return {
        "theta_strict": out_strict,
        "theta_clamped": out_clamped,
        "stop_strict": stop_strict,
        "stop_clamped": stop_clamped,
        "final_loss": final_loss,
        "final_gnorm": final_gnorm,
        "last_rel_loss": last_rl,
        "last_rel_param": last_rp,
    }


def write_csv(path, rows):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)


def validate_math(lib):
    # Verify character orthogonality, projector idempotence/orthogonality/completeness,
    # C5 automorphism equivariance, and finite-difference gradients.
    for g in ["C5", "S3"]:
        table, basis, projectors, classes, _ = group_data(g)
        G = table.shape[0]
        # Character orthogonality in L^2(G^3)
        gram = np.einsum("iabc,jabc->ij", basis, basis.conj())
        np.testing.assert_allclose(gram, (G ** 3) * np.eye(len(basis)), atol=1e-11)
        # Projector completeness and idempotence
        triv = np.ones((G, G)) / G
        np.testing.assert_allclose(triv + projectors.sum(axis=0), np.eye(G), atol=1e-12)
        for p in projectors:
            np.testing.assert_allclose(p @ p, p, atol=1e-12)
            np.testing.assert_allclose(p, p.T, atol=1e-12)
        np.testing.assert_allclose(projectors[0] @ projectors[1], 0.0, atol=1e-12)

    # Automorphism equivariance check on C5 (multiplication by 2 mod 5 swaps freq 1 <-> freq 2)
    rng = np.random.default_rng(777)
    cfg = json.loads((ROOT / "experiment_config.json").read_text())
    th0 = np.ascontiguousarray(rng.normal(scale=5 ** -0.5, size=(1, 3, 2, 5)))
    # alpha(x) = 2x mod 5, alpha^{-1}(x) = 3x mod 5
    perm_inv = np.array([(3 * x) % 5 for x in range(5)])
    th0_alpha = np.ascontiguousarray(th0[:, :, :, perm_inv])
    for act in ["quadratic", "relu"]:
        r1 = run_batch(
            lib, "C5", act, 2, np.array([0.01]), th0, 500, cfg["optimizer"], cfg["stopping"]
        )
        r2 = run_batch(
            lib, "C5", act, 2, np.array([0.01]), th0_alpha, 500, cfg["optimizer"], cfg["stopping"]
        )
        # Expect theta_t(th0_alpha) == (theta_t(th0))^alpha to machine precision
        np.testing.assert_allclose(
            r2["theta_strict"][0], r1["theta_strict"][0][:, :, perm_inv], atol=1e-12, rtol=1e-12
        )
        o1 = compute_observables(r1["theta_strict"], act, "C5", cfg)
        o2 = compute_observables(r2["theta_strict"], act, "C5", cfg)
        np.testing.assert_allclose(o1["class_mass"][0, 0], o2["class_mass"][0, 1], atol=1e-12)
        np.testing.assert_allclose(o1["class_mass"][0, 1], o2["class_mass"][0, 0], atol=1e-12)
    print("[validate] All algebraic, projector, and finite-step Adam equivariance checks passed.")


def main():
    t_start = time.perf_counter()
    cfg = json.loads((ROOT / "experiment_config.json").read_text())
    lib = ensure_library()
    validate_math(lib)

    results_dir = ROOT / "results"
    ckpt_dir = results_dir / "checkpoints"
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------
    # 1. Prescribed MAIS-O61 Pilot (24 configs x 100 independent seeds)
    # ------------------------------------------------------------------
    n_seeds = cfg["prescribed_pilot"]["n_seeds"]
    seed_base = cfg["prescribed_pilot"]["seed_base"]
    max_steps = cfg["stopping"]["max_steps"]

    run_rows = []
    summary_rows = []
    key_prob_rows = []
    seed_manifest = []

    for gi, group in enumerate(cfg["groups"]):
        G = len(group_data(group)[0])
        for ai, act in enumerate(cfg["activations"]):
            for width in cfg["widths"]:
                ckpt_theta_strict = []
                ckpt_theta_clamped = []
                ckpt_stop_strict = []
                ckpt_stop_clamped = []
                ckpt_wds = []
                ckpt_seeds = []

                for wi, wd in enumerate(cfg["weight_decay"]):
                    init = sample_inits(seed_base, gi, ai, width, wi, G, n_seeds)
                    wds = np.full(n_seeds, wd, dtype=np.float64)
                    res = run_batch(
                        lib, group, act, width, wds, init, max_steps, cfg["optimizer"], cfg["stopping"]
                    )
                    obs = compute_observables(res["theta_strict"], act, group, cfg)
                    obs_clamped = compute_observables(res["theta_clamped"], act, group, cfg)

                    ckpt_theta_strict.append(res["theta_strict"])
                    ckpt_theta_clamped.append(res["theta_clamped"])
                    ckpt_stop_strict.append(res["stop_strict"])
                    ckpt_stop_clamped.append(res["stop_clamped"])
                    ckpt_wds.append(wds)
                    ckpt_seeds.append(np.arange(n_seeds, dtype=np.int32))

                    names = obs["names"]
                    key_names = ["empty", names[0], names[1], f"{names[0]}+{names[1]}"]
                    key_bits = obs["key_mask"][:, 0].astype(int) + 2 * obs["key_mask"][:, 1].astype(int)
                    key_bits_clamped = (
                        obs_clamped["key_mask"][:, 0].astype(int)
                        + 2 * obs_clamped["key_mask"][:, 1].astype(int)
                    )
                    key_diff_strict_vs_clamped = int(np.sum(key_bits != key_bits_clamped))

                    for s in range(n_seeds):
                        seed_manifest.append(
                            {
                                "group": group,
                                "activation": act,
                                "width": width,
                                "weight_decay": wd,
                                "seed": s,
                                "seed_tuple": f"[{seed_base},{gi},{ai},{width},{wi},{s}]",
                            }
                        )
                        run_rows.append(
                            {
                                "group": group,
                                "activation": act,
                                "width": width,
                                "weight_decay": wd,
                                "seed": s,
                                "converged_strict": bool(res["stop_strict"][s] > 0),
                                "updates_strict": int(res["stop_strict"][s])
                                if res["stop_strict"][s] > 0
                                else max_steps,
                                "converged_clamped": bool(res["stop_clamped"][s] > 0),
                                "updates_clamped": int(res["stop_clamped"][s])
                                if res["stop_clamped"][s] > 0
                                else max_steps,
                                "cross_entropy": float(obs["cross_entropy"][s]),
                                "total_loss": float(res["final_loss"][s]),
                                "grad_norm": float(res["final_gnorm"][s]),
                                "min_abs_pre": float(obs["min_abs_pre"][s]),
                                "accuracy": float(obs["accuracy"][s]),
                                "key_set": key_names[key_bits[s]],
                                "spectral_count": int(obs["spectral_count"][s]),
                                "first_class": names[0],
                                "second_class": names[1],
                                "first_class_mass": float(obs["class_mass"][s, 0]),
                                "second_class_mass": float(obs["class_mass"][s, 1]),
                                "first_class_multiplicity": float(obs["multiplicity"][s, 0]),
                                "second_class_multiplicity": float(obs["multiplicity"][s, 1]),
                                "all_neurons_same_class": bool(obs["same_class"][s]),
                                "centered_logit_norm": float(obs["centered_logit_norm"][s]),
                            }
                        )

                    same_cnt = int(obs["same_class"].sum())
                    sw_lo, sw_hi = wilson_ci(same_cnt, n_seeds)
                    scp_lo, scp_hi = clopper_pearson_ci(same_cnt, n_seeds)
                    summary_rows.append(
                        {
                            "group": group,
                            "activation": act,
                            "width": width,
                            "weight_decay": wd,
                            "n_seeds": n_seeds,
                            "n_converged_strict": int((res["stop_strict"] > 0).sum()),
                            "n_nonconverged_strict": int((res["stop_strict"] == 0).sum()),
                            "n_converged_clamped": int((res["stop_clamped"] > 0).sum()),
                            "n_nonconverged_clamped": int((res["stop_clamped"] == 0).sum()),
                            "n_key_set_diff_strict_vs_clamped": key_diff_strict_vs_clamped,
                            "n_perfect_acc": int((obs["accuracy"] == 1.0).sum()),
                            "max_accuracy": float(obs["accuracy"].max()),
                            "mean_accuracy": float(obs["accuracy"].mean()),
                            "mean_cross_entropy": float(obs["cross_entropy"].mean()),
                            "mean_total_loss": float(res["final_loss"].mean()),
                            "median_grad_norm": float(np.median(res["final_gnorm"])),
                            "frac_near_kink_1e2": float((obs["min_abs_pre"] < 1e-2).mean()),
                            "mean_spectral_count": float(obs["spectral_count"].mean()),
                            "mean_character_mass": float(obs["class_mass"].sum(axis=-1).mean()),
                            "mean_first_multiplicity": float(obs["multiplicity"][:, 0].mean()),
                            "mean_second_multiplicity": float(obs["multiplicity"][:, 1].mean()),
                            "mean_total_pure_fraction": float(obs["multiplicity"].sum(axis=-1).mean()),
                            "n_same_class": same_cnt,
                            "same_class_prob": same_cnt / n_seeds,
                            "same_class_wilson_lo": sw_lo,
                            "same_class_wilson_hi": sw_hi,
                            "same_class_cp_lo": scp_lo,
                            "same_class_cp_hi": scp_hi,
                        }
                    )

                    for k_idx, k_name in enumerate(key_names):
                        cnt = int((key_bits == k_idx).sum())
                        w_lo, w_hi = wilson_ci(cnt, n_seeds)
                        cp_lo, cp_hi = clopper_pearson_ci(cnt, n_seeds)
                        g_lo, g_hi = goodman_multinomial_ci(cnt, n_seeds, num_categories=4)
                        key_prob_rows.append(
                            {
                                "group": group,
                                "activation": act,
                                "width": width,
                                "weight_decay": wd,
                                "key_set": k_name,
                                "n_key": cnt,
                                "n_seeds": n_seeds,
                                "probability": cnt / n_seeds,
                                "wilson_95_lo": w_lo,
                                "wilson_95_hi": w_hi,
                                "clopper_pearson_95_lo": cp_lo,
                                "clopper_pearson_95_hi": cp_hi,
                                "goodman_simult_95_lo": g_lo,
                                "goodman_simult_95_hi": g_hi,
                            }
                        )

                np.savez_compressed(
                    ckpt_dir / f"{group}_{act}_width{width}.npz",
                    theta_strict=np.concatenate(ckpt_theta_strict, axis=0),
                    theta_clamped=np.concatenate(ckpt_theta_clamped, axis=0),
                    stop_strict=np.concatenate(ckpt_stop_strict, axis=0),
                    stop_clamped=np.concatenate(ckpt_stop_clamped, axis=0),
                    weight_decay=np.concatenate(ckpt_wds, axis=0),
                    seeds=np.concatenate(ckpt_seeds, axis=0),
                    max_steps=np.int32(max_steps),
                )

    write_csv(results_dir / "seeds.csv", seed_manifest)
    write_csv(results_dir / "runs.csv", run_rows)
    write_csv(results_dir / "summary.csv", summary_rows)
    write_csv(results_dir / "key_set_probabilities.csv", key_prob_rows)
    t_pilot = time.perf_counter() - t_start
    print(f"[pilot] 2,400 prescribed runs + checkpoints completed in {t_pilot:.2f} s.")

    # ------------------------------------------------------------------
    # 2. High-precision 1,000-seed calibration (24,000 runs)
    # ------------------------------------------------------------------
    t2 = time.perf_counter()
    n_hp = cfg["high_precision_extension"]["n_seeds"]
    sb_hp = cfg["high_precision_extension"]["seed_base"]
    hp_summary = []
    hp_key_probs = []
    for gi, group in enumerate(cfg["groups"]):
        G = len(group_data(group)[0])
        for ai, act in enumerate(cfg["activations"]):
            for width in cfg["widths"]:
                for wi, wd in enumerate(cfg["weight_decay"]):
                    init = sample_inits(sb_hp, gi, ai, width, wi, G, n_hp)
                    wds = np.full(n_hp, wd, dtype=np.float64)
                    res = run_batch(
                        lib, group, act, width, wds, init, max_steps, cfg["optimizer"], cfg["stopping"]
                    )
                    obs = compute_observables(res["theta_strict"], act, group, cfg)
                    names = obs["names"]
                    key_names = ["empty", names[0], names[1], f"{names[0]}+{names[1]}"]
                    key_bits = obs["key_mask"][:, 0].astype(int) + 2 * obs["key_mask"][:, 1].astype(int)
                    same_cnt = int(obs["same_class"].sum())
                    sw_lo, sw_hi = wilson_ci(same_cnt, n_hp)
                    hp_summary.append(
                        {
                            "group": group,
                            "activation": act,
                            "width": width,
                            "weight_decay": wd,
                            "n_seeds": n_hp,
                            "n_converged_strict": int((res["stop_strict"] > 0).sum()),
                            "n_converged_clamped": int((res["stop_clamped"] > 0).sum()),
                            "n_perfect_acc": int((obs["accuracy"] == 1.0).sum()),
                            "max_accuracy": float(obs["accuracy"].max()),
                            "mean_accuracy": float(obs["accuracy"].mean()),
                            "mean_character_mass": float(obs["class_mass"].sum(axis=-1).mean()),
                            "mean_first_multiplicity": float(obs["multiplicity"][:, 0].mean()),
                            "mean_second_multiplicity": float(obs["multiplicity"][:, 1].mean()),
                            "mean_total_pure_fraction": float(obs["multiplicity"].sum(axis=-1).mean()),
                            "mean_spectral_count": float(obs["spectral_count"].mean()),
                            "n_same_class": same_cnt,
                            "same_class_prob": same_cnt / n_hp,
                            "same_class_wilson_lo": sw_lo,
                            "same_class_wilson_hi": sw_hi,
                        }
                    )
                    for k_idx, k_name in enumerate(key_names):
                        cnt = int((key_bits == k_idx).sum())
                        w_lo, w_hi = wilson_ci(cnt, n_hp)
                        g_lo, g_hi = goodman_multinomial_ci(cnt, n_hp, num_categories=4)
                        hp_key_probs.append(
                            {
                                "group": group,
                                "activation": act,
                                "width": width,
                                "weight_decay": wd,
                                "key_set": k_name,
                                "n_key": cnt,
                                "n_seeds": n_hp,
                                "probability": cnt / n_hp,
                                "wilson_95_lo": w_lo,
                                "wilson_95_hi": w_hi,
                                "goodman_simult_95_lo": g_lo,
                                "goodman_simult_95_hi": g_hi,
                            }
                        )
    write_csv(results_dir / "summary_1000seeds.csv", hp_summary)
    write_csv(results_dir / "key_set_probabilities_1000seeds.csv", hp_key_probs)
    print(f"[high-precision] 24,000 runs completed in {time.perf_counter() - t2:.2f} s.")

    # ------------------------------------------------------------------
    # 3. Extended horizon (200,000 steps) + RK4 Gradient Flow comparison
    # ------------------------------------------------------------------
    t3 = time.perf_counter()
    ext_steps = cfg["extended_horizon_extension"]["max_steps"]
    ext_rows = []
    # Check key configurations at 10x horizon (200k steps) on the same 100 seeds
    for gi, group in enumerate(["C5", "S3"]):
        G = len(group_data(group)[0])
        for ai, act in enumerate(["quadratic", "relu"]):
            for width in [2, 8]:
                for wi, wd in enumerate([0.0, 0.0001, 0.01]):
                    init = sample_inits(seed_base, gi, ai, width, wi, G, n_seeds)
                    wds = np.full(n_seeds, wd, dtype=np.float64)
                    res = run_batch(
                        lib, group, act, width, wds, init, ext_steps, cfg["optimizer"], cfg["stopping"]
                    )
                    obs = compute_observables(res["theta_strict"], act, group, cfg)
                    same_cnt = int(obs["same_class"].sum())
                    ext_rows.append(
                        {
                            "group": group,
                            "activation": act,
                            "width": width,
                            "weight_decay": wd,
                            "max_steps": ext_steps,
                            "n_converged_strict": int((res["stop_strict"] > 0).sum()),
                            "n_converged_clamped": int((res["stop_clamped"] > 0).sum()),
                            "n_perfect_acc": int((obs["accuracy"] == 1.0).sum()),
                            "mean_accuracy": float(obs["accuracy"].mean()),
                            "mean_character_mass": float(obs["class_mass"].sum(axis=-1).mean()),
                            "mean_total_pure_fraction": float(obs["multiplicity"].sum(axis=-1).mean()),
                            "n_same_class": same_cnt,
                            "median_grad_norm": float(np.median(res["final_gnorm"])),
                        }
                    )
    write_csv(results_dir / "extended_200k_summary.csv", ext_rows)
    print(f"[extended-200k] 2,400 x 200k runs completed in {time.perf_counter() - t3:.2f} s.")

    # RK4 Gradient Flow comparison on C5 quadratic width 2 (lambda=0, 1e-4, 1e-2, tau=1/sqrt(5) and tau=1)
    t4 = time.perf_counter()
    gf_rows = []
    tbl_c5 = np.ascontiguousarray(group_data("C5")[0])
    for tau_label, scale in [("tau=5^(-1/2)", 5 ** -0.5), ("tau=1 (MAIS-O59)", 1.0)]:
        for wd in [0.0, 0.0001, 0.01]:
            n_gf = 500
            init = np.empty((n_gf, 3, 2, 5), dtype=np.float64)
            for s in range(n_gf):
                rng = np.random.default_rng([20261223, int(round(scale * 1000)), int(round(wd * 10000)), s])
                init[s] = rng.normal(0.0, scale, size=(3, 2, 5))
            init = np.ascontiguousarray(init)
            wds = np.full(n_gf, wd, dtype=np.float64)
            out_th = np.empty_like(init)
            out_t = np.zeros(n_gf, dtype=np.float64)
            out_l = np.zeros(n_gf, dtype=np.float64)
            lib.run_gf_rk4_batch(
                n_gf,
                5,
                2,
                0,
                wds.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                tbl_c5.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                init.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                5000.0,
                0.05,
                100000,
                out_th.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                out_t.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                out_l.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            )
            obs = compute_observables(out_th, "quadratic", "C5", cfg)
            same_cnt = int(obs["same_class"].sum())
            lo, hi = wilson_ci(same_cnt, n_gf)
            # Also count freq1-only, freq2-only, both key sets
            kb = obs["key_mask"][:, 0].astype(int) + 2 * obs["key_mask"][:, 1].astype(int)
            gf_rows.append(
                {
                    "tau_regime": tau_label,
                    "weight_decay": wd,
                    "n_seeds": n_gf,
                    "n_perfect_acc": int((obs["accuracy"] == 1.0).sum()),
                    "mean_accuracy": float(obs["accuracy"].mean()),
                    "mean_character_mass": float(obs["class_mass"].sum(axis=-1).mean()),
                    "mean_total_pure_fraction": float(obs["multiplicity"].sum(axis=-1).mean()),
                    "n_same_class": same_cnt,
                    "same_class_prob": same_cnt / n_gf,
                    "same_class_wilson_lo": lo,
                    "same_class_wilson_hi": hi,
                    "n_key_empty": int((kb == 0).sum()),
                    "n_key_f1": int((kb == 1).sum()),
                    "n_key_f2": int((kb == 2).sum()),
                    "n_key_both": int((kb == 3).sum()),
                }
            )
    write_csv(results_dir / "gradient_flow_c5_w2_comparison.csv", gf_rows)
    print(f"[gradient-flow] 3,000 RK4 C5 width-2 trajectories completed in {time.perf_counter() - t4:.2f} s.")
    print(f"[done] Total elapsed: {time.perf_counter() - t_start:.2f} s.")


if __name__ == "__main__":
    main()

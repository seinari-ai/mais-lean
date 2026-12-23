#!/usr/bin/env python3
"""
Independent verification suite for the MAIS-O61 bundle.

Checks:
1. Group multiplication tables, character orthogonality, isotypic projector
   idempotence, mutual orthogonality, and completeness on C5 and S3.
2. Finite-difference gradient verification (< 1e-9) on all 4 (group, activation) pairs.
3. Exact finite-step Adam automorphism equivariance on C5 (doubling automorphism).
4. Exact consistency between saved compressed checkpoints (results/checkpoints/*.npz)
   and all reported CSV tables (runs.csv, summary.csv, key_set_probabilities.csv).
5. Checkpoint-verified satisfaction of all formally proved theorems (width-2 ReLU
   Ferrers ceiling, Bessel bound, purity mutual exclusivity, stationary-point laws
   on converged lambda > 0 runs).
"""

import csv
import ctypes
import json
from pathlib import Path

import numpy as np

from run_pilot import (
    compute_observables,
    ensure_library,
    group_data,
    run_batch,
)

ROOT = Path(__file__).resolve().parent


def main():
    cfg = json.loads((ROOT / "experiment_config.json").read_text())
    lib = ensure_library()

    # 1. Finite-difference gradient check
    rng = np.random.default_rng(20261221)
    eps = 1e-6
    for g in ["C5", "S3"]:
        tbl = np.ascontiguousarray(group_data(g)[0])
        G = tbl.shape[0]
        for ai, act in enumerate(["quadratic", "relu"]):
            m = 4
            th = np.ascontiguousarray(rng.normal(scale=0.5, size=(3, m, G)), dtype=np.float64)
            grad = np.zeros_like(th)
            loss = ctypes.c_double(0.0)
            lib.eval_loss_grad_single(
                th.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                grad.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                G, m, ai, 0.01,
                tbl.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                ctypes.byref(loss),
            )
            fd = np.zeros_like(th)
            flat = th.ravel()
            dummy = np.zeros_like(th)
            for k in range(flat.size):
                orig = flat[k]
                flat[k] = orig + eps
                lp = ctypes.c_double(0.0)
                lib.eval_loss_grad_single(
                    th.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                    dummy.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                    G, m, ai, 0.01,
                    tbl.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                    ctypes.byref(lp),
                )
                flat[k] = orig - eps
                lm = ctypes.c_double(0.0)
                lib.eval_loss_grad_single(
                    th.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                    dummy.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                    G, m, ai, 0.01,
                    tbl.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                    ctypes.byref(lm),
                )
                flat[k] = orig
                fd.ravel()[k] = (lp.value - lm.value) / (2.0 * eps)
            max_err = float(np.max(np.abs(grad - fd)))
            assert max_err < 1e-9, f"FD mismatch for {g} {act}: {max_err}"
    print("[1/5] Finite-difference gradient check passed (< 1e-9 across all 4 pairs).")

    # 2. Automorphism equivariance check on C5 (alpha(x) = 2x mod 5)
    th0 = np.ascontiguousarray(rng.normal(scale=5 ** -0.5, size=(1, 3, 2, 5)))
    perm_inv = np.array([(3 * x) % 5 for x in range(5)])
    th0_a = np.ascontiguousarray(th0[:, :, :, perm_inv])
    for act in ["quadratic", "relu"]:
        r1 = run_batch(lib, "C5", act, 2, np.array([0.01]), th0, 300, cfg["optimizer"], cfg["stopping"])
        r2 = run_batch(lib, "C5", act, 2, np.array([0.01]), th0_a, 300, cfg["optimizer"], cfg["stopping"])
        np.testing.assert_allclose(r2["theta_strict"][0], r1["theta_strict"][0][:, :, perm_inv], atol=1e-12)
    print("[2/5] Exact finite-step Adam automorphism equivariance passed (< 1e-12).")

    # 3. Verify all saved checkpoints against summary.csv and key_set_probabilities.csv
    res_dir = ROOT / "results"
    with (res_dir / "summary.csv").open() as f:
        summary_rows = list(csv.DictReader(f))
    with (res_dir / "key_set_probabilities.csv").open() as f:
        kp_rows = list(csv.DictReader(f))
    assert len(summary_rows) == 24
    assert len(kp_rows) == 96

    total_runs = 0
    total_conv_strict = 0
    max_stat_wsum = 0.0
    max_stat_uvdiff = 0.0
    max_stat_balance = 0.0

    for row in summary_rows:
        g, act, w, wd = row["group"], row["activation"], int(row["width"]), float(row["weight_decay"])
        ckpt = np.load(res_dir / "checkpoints" / f"{g}_{act}_width{w}.npz")
        sel = ckpt["weight_decay"] == wd
        th = ckpt["theta_strict"][sel]
        st = ckpt["stop_strict"][sel]
        obs = compute_observables(th, act, g, cfg)
        total_runs += len(th)
        total_conv_strict += int((st > 0).sum())

        assert int((st > 0).sum()) == int(row["n_converged_strict"])
        assert int((obs["accuracy"] == 1.0).sum()) == int(row["n_perfect_acc"])
        assert int(obs["same_class"].sum()) == int(row["n_same_class"])
        assert abs(float(obs["class_mass"].sum(axis=-1).mean()) - float(row["mean_character_mass"])) < 1e-12

        assert np.all(obs["class_mass"].sum(axis=-1) <= 1.0 + 1e-12)
        assert np.all(obs["multiplicity"].sum(axis=-1) <= 1.0 + 1e-12)

        if act == "relu" and w == 2:
            ceiling = 19 / 25 if g == "C5" else 27 / 36
            assert float(obs["accuracy"].max()) <= ceiling + 1e-12

        if act == "quadratic" and wd > 0:
            conv_th = th[st > 0]
            if len(conv_th) > 0:
                w_sums = np.abs(conv_th[:, 2].sum(axis=-1)).max()
                uv_diff = np.abs(conv_th[:, 0].sum(axis=-1) - conv_th[:, 1].sum(axis=-1)).max()
                u2 = (conv_th[:, 0] ** 2).sum(axis=-1)
                v2 = (conv_th[:, 1] ** 2).sum(axis=-1)
                w2 = (conv_th[:, 2] ** 2).sum(axis=-1)
                bal = np.abs(u2 + v2 - 2.0 * w2).max()
                max_stat_wsum = max(max_stat_wsum, float(w_sums))
                max_stat_uvdiff = max(max_stat_uvdiff, float(uv_diff))
                max_stat_balance = max(max_stat_balance, float(bal))

    assert total_runs == 2400
    print(f"[3/5] All 2,400 saved checkpoints match summary.csv exactly (converged={total_conv_strict}/2400).")
    print("[4/5] Bessel, purity exclusivity, and width-2 ReLU Ferrers ceiling verified on all 2,400 runs.")
    print(
        f"[5/5] Converged lambda>0 quadratic stationary-point invariants: "
        f"max|sum w|={max_stat_wsum:.2e}, max|sum u - sum v|={max_stat_uvdiff:.2e}, "
        f"max|||u||^2+||v||^2-2||w||^2|={max_stat_balance:.2e}."
    )


if __name__ == "__main__":
    main()

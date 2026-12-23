# *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""Checkpointed <=75s-chunk canonical full-batch (N=2^18, 200k updates, 20 seeds) MAIS-O43 runner."""
import argparse
import ctypes
import hashlib
import math
import os
import time
import numpy as np
import torch
from run_canon165 import (
    MASTER_SEED, N_DIM, M_TRUE, NUM_PAIRS, P_FIRE, N_TRAIN, N_EVAL,
    CANON_LAMBDAS, DICT_SIZES, seed_seq, init_models, sample_phi_and_pairs,
    generate_dataset, load_fast_lib, evaluate_models, bootstrap_ci, publish_json
)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--gt", type=int, required=True)
    ap.add_argument("--li", type=int, required=True)
    ap.add_argument("--chunk-steps", type=int, required=True)
    ap.add_argument("--target-steps", type=int, default=200000)
    ap.add_argument("--so-path", type=str, default="./libsae_fast.so")
    ap.add_argument("--state-in", type=str, default=None)
    ap.add_argument("--state-out", type=str, required=True)
    ap.add_argument("--out-json", type=str, default=None)
    ap.add_argument("--out-npz", type=str, default=None)
    args = ap.parse_args()

    t0 = time.perf_counter()
    device = torch.device("cuda")
    lib = load_fast_lib(args.so_path)
    M, gt, li = args.M, args.gt, args.li
    m_idx = DICT_SIZES.index(M)
    lam = CANON_LAMBDAS[li]
    seed_indices = list(range(20))
    K = 20

    Phi, pairs = sample_phi_and_pairs()
    Y_tr_np, tr_sha, q, d_true, _ = generate_dataset(gt, 2, N_TRAIN, Phi, pairs)
    Y_tr_h = torch.from_numpy(Y_tr_np).to(device=device, dtype=torch.float16).contiguous()

    if args.state_in and os.path.exists(args.state_in):
        ck = torch.load(args.state_in, map_location="cpu", weights_only=False)
        start_step = int(ck["step"])
        seeds = ck["seeds"]
        prev_elapsed = float(ck.get("elapsed_s", 0.0))
        Wf = ck["W"].to(device).contiguous()
        Df = ck["D"].to(device).contiguous()
        bf = ck["b"].to(device).contiguous()
        m1W = ck["m1W"].to(device).contiguous()
        m2W = ck["m2W"].to(device).contiguous()
        m1D = ck["m1D"].to(device).contiguous()
        m2D = ck["m2D"].to(device).contiguous()
        m1b = ck["m1b"].to(device).contiguous()
        m2b = ck["m2b"].to(device).contiguous()
    else:
        W0, D0, b0, seeds = init_models(M, gt, li, m_idx, seed_indices)
        start_step = 0
        prev_elapsed = 0.0
        Wf = torch.from_numpy(W0).to(device).contiguous()
        Df = torch.from_numpy(D0).to(device).contiguous()
        bf = torch.from_numpy(b0).to(device).contiguous()
        m1W = torch.zeros_like(Wf); m2W = torch.zeros_like(Wf)
        m1D = torch.zeros_like(Df); m2D = torch.zeros_like(Df)
        m1b = torch.zeros_like(bf); m2b = torch.zeros_like(bf)

    steps_to_run = min(args.chunk_steps, args.target_steps - start_step)
    end_step = start_step + steps_to_run
    is_final = (end_step >= args.target_steps)

    Wh = Wf.to(torch.float16).contiguous()
    Dh = Df.to(torch.float16).contiguous()
    lam_t = torch.tensor([lam] * K, device=device, dtype=torch.float32)
    gW = torch.zeros_like(Wf); gD = torch.zeros_like(Df); gb = torch.zeros_like(bf)
    nc = N_TRAIN
    R = torch.empty(K, nc, N_DIM, device=device, dtype=torch.float16) if M >= 512 else torch.empty(1, device=device, dtype=torch.float16)
    lmse = torch.zeros(K, device=device); ll1 = torch.zeros(K, device=device)

    if steps_to_run > 0:
        lib.sae_run_fp16_fast(
            Y_tr_h.data_ptr(), Wf.data_ptr(), Wh.data_ptr(), Df.data_ptr(), Dh.data_ptr(), bf.data_ptr(), lam_t.data_ptr(),
            gW.data_ptr(), gD.data_ptr(), gb.data_ptr(),
            m1W.data_ptr(), m2W.data_ptr(), m1D.data_ptr(), m2D.data_ptr(), m1b.data_ptr(), m2b.data_ptr(),
            R.data_ptr(), lmse.data_ptr(), ll1.data_ptr(),
            N_TRAIN, M, K, start_step, steps_to_run, N_TRAIN, nc,
            1e-3, 0.9, 0.999, 1e-8, 1 if is_final else 0
        )
        lib.sae_sync_fast()

    chunk_dt = time.perf_counter() - t0
    tot_elapsed = prev_elapsed + chunk_dt

    if not is_final:
        torch.save({
            "step": end_step, "seeds": seeds, "elapsed_s": tot_elapsed,
            "W": Wf.cpu(), "D": Df.cpu(), "b": bf.cpu(),
            "m1W": m1W.cpu(), "m2W": m2W.cpu(),
            "m1D": m1D.cpu(), "m2D": m2D.cpu(),
            "m1b": m1b.cpu(), "m2b": m2b.cpu(),
        }, args.state_out)
        print(f"CHUNK M={M} gt={gt} li={li} step={end_step}/{args.target_steps} chunk_dt={chunk_dt:.1f}s tot={tot_elapsed:.1f}s", flush=True)
        return

    # Final chunk: run evaluation with float64 geometry and a finite FISTA diagnostic and save final checkpoint + JSON!
    Y_ev_np, ev_sha, _, _, _ = generate_dataset(gt, 3, N_EVAL, Phi, pairs)
    Y_ev_t = torch.from_numpy(Y_ev_np).to(device=device, dtype=torch.float32)
    tr_mse = (lmse / N_TRAIN).cpu().numpy()
    tr_l1 = (ll1 / N_TRAIN).cpu().numpy()
    per_run = evaluate_models(Wf, Df, bf, lam, Y_ev_t, Phi, pairs, q, d_true)
    for r, si, sd, tm, tl in zip(per_run, seed_indices, seeds, tr_mse, tr_l1):
        r["lam_idx"] = li; r["init_idx"] = si; r["init_seed"] = sd
        r["train_mse"] = float(tm); r["train_l1"] = float(tl)

    ckpt_name = os.path.basename(args.out_npz)
    np.savez_compressed(
        args.out_npz,
        W=Wf.cpu().numpy(), D=Df.cpu().numpy(), b=bf.cpu().numpy(),
        seeds=np.asarray(seeds, dtype=np.int64),
        step=np.int64(end_step), M=np.int64(M),
        gamma=np.float64(gt / 10.0), lam=np.float64(lam),
        train_sha256=np.array(tr_sha), eval_sha256=np.array(ev_sha),
    )

    brng = np.random.default_rng(seed_seq(5, gt, li, m_idx))
    tot_elapsed = prev_elapsed + (time.perf_counter() - t0)
    out = {
        "task": "canonical_fullbatch",
        "mode": "fp16_fast_s64",
        "step": end_step,
        "batch_size": N_TRAIN,
        "gamma": gt / 10.0,
        "gamma_tenths": gt,
        "q_nested": q,
        "lam": lam,
        "lam_idx": li,
        "M": M,
        "seed_indices": seed_indices,
        "init_seeds": seeds,
        "train_sha256": tr_sha,
        "eval_sha256": ev_sha,
        "checkpoint": ckpt_name,
        "elapsed_s": tot_elapsed,
        "recovery_ci": bootstrap_ci([float(x["full_recovery"]) for x in per_run], brng),
        "merge_enc_ci": bootstrap_ci([float(x["has_merge_enc"]) for x in per_run], brng),
        "merge_fista_ci": bootstrap_ci([float(x["has_merge_fista"]) for x in per_run], brng),
        "split_enc_ci": bootstrap_ci([float(x["has_split_enc"]) for x in per_run], brng),
        "split_fista_ci": bootstrap_ci([float(x["has_split_fista"]) for x in per_run], brng),
        "matched_frac_ci": bootstrap_ci([x["matched_frac"] for x in per_run], brng),
        "ord_match_frac_ci": bootstrap_ci([x["ord_match_frac"] for x in per_run], brng),
        "par_match_frac_ci": bootstrap_ci([x["par_match_frac"] for x in per_run], brng),
        "chl_match_frac_ci": bootstrap_ci([x["chl_match_frac"] for x in per_run], brng),
        "median_best_cos_ci": bootstrap_ci([x["median_best_cos"] for x in per_run], brng),
        "density_ci": bootstrap_ci([x["density"] for x in per_run], brng),
        "eval_loss_ci": bootstrap_ci([x["eval_loss"] for x in per_run], brng),
        "eval_mse_ci": bootstrap_ci([x["eval_mse"] for x in per_run], brng),
        "median_min_dot_ci": bootstrap_ci([x["median_min_dot"] for x in per_run], brng),
        "frac_antipodal_95_ci": bootstrap_ci([x["frac_antipodal_95"] for x in per_run], brng),
        "min_merge_resid_enc_min": float(min(x["min_merge_resid_enc"] for x in per_run)),
        "min_merge_resid_fista_min": float(min(x["min_merge_resid_fista"] for x in per_run)),
        "bisector_ge95_mean": float(np.mean([x["bisector_ge95"] for x in per_run])),
        "runs": per_run,
    }
    with open(args.out_json, "w") as f:
        publish_json(out, f)
    print(f"DONE M={M} gt={gt} li={li} lam={lam} tot={tot_elapsed:.1f}s | loss={out['eval_loss_ci'][0]:.5f} rec={out['recovery_ci'][0]:.3f} mrg={out['merge_enc_ci'][0]:.3f}/{out['merge_fista_ci'][0]:.3f} spl={out['split_enc_ci'][0]:.3f}/{out['split_fista_ci'][0]:.3f} anti95={out['frac_antipodal_95_ci'][0]:.3f}", flush=True)

if __name__ == "__main__":
    main()

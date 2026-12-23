# *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""Full-strength MAIS-O43 runner: fused CUDA trainer + float64 evaluation."""
import argparse
import ctypes
import math
import os
import time
import numpy as np
import torch
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

from run_canon165 import (
    N_DIM, M_TRUE, N_TRAIN, N_EVAL, DICT_SIZES, CANON_LAMBDAS,
    seed_seq, sample_phi_and_pairs, generate_dataset, init_models,
    fista_live_mask_gpu, bootstrap_ci, publish_json, exact_merge_gpu,
)
EXT_LAMBDAS = CANON_LAMBDAS + [2e-2, 3e-2, 5e-2, 8e-2, 1e-1, 1.5e-1, 2e-1, 3e-1, 5e-1, 1.0]

def to_bW(W): K, n, M = W.shape; return W.view(K, n, M // 64, 64).permute(0, 2, 1, 3).contiguous()
def from_bW(W): K, mb, n, mt = W.shape; return W.permute(0, 2, 1, 3).contiguous().view(K, n, mb * mt)
def to_bD(D): K, M, n = D.shape; return D.view(K, M // 64, 64, n).contiguous()
def from_bD(D): K, mb, mt, n = D.shape; return D.view(K, mb * mt, n).contiguous()

def load_lib(so_path="./libsae_fused.so"):
    lib = ctypes.CDLL(so_path)
    vp, ci, cf = ctypes.c_void_p, ctypes.c_int, ctypes.c_float
    lib.sae_run_tf32.argtypes = [vp]*17 + [ci]*7 + [cf]*4 + [ci]
    lib.sae_run_bf16.argtypes = [vp]*20 + [ci]*7 + [cf]*4 + [ci]
    lib.sae_sync.argtypes = []
    return lib

@torch.no_grad()
def evaluate_models(W_knm, D_kmn, b_km, lams_list, Y_ev_t, Phi_np, pairs, q, d_true):
    """Float64 geometry + full 2^16 eval for a batch of K models."""
    device = Y_ev_t.device
    K, M, _ = D_kmn.shape
    Phi_f64 = torch.from_numpy(Phi_np).to(device=device, dtype=torch.float64)
    G_phi_f64 = Phi_f64.T @ Phi_f64
    ii_np, kk_np = np.triu_indices(M_TRUE, k=1)
    ii_t = torch.from_numpy(ii_np).to(device=device, dtype=torch.long)
    kk_t = torch.from_numpy(kk_np).to(device=device, dtype=torch.long)
    c_t = G_phi_f64[ii_t, kk_t]
    det_t = 1.0 - c_t * c_t
    sdet_t = torch.where(det_t > 1e-12, det_t, torch.ones_like(det_t))

    cats = np.zeros(M_TRUE, dtype=np.int64)
    bisectors = None
    if q > 0:
        cats[pairs[:q, 0]] = 1
        cats[pairs[:q, 1]] = 2
        bv = Phi_np[:, pairs[:q, 0]] + Phi_np[:, pairs[:q, 1]]
        bv /= np.linalg.norm(bv, axis=0, keepdims=True)
        bisectors = bv

    results = []
    # Evaluate one model at a time on all 65,536 eval samples (fast: ~5ms/model)
    for ki in range(K):
        lam = float(lams_list[ki])
        Wk = W_knm[ki]   # (64, M)
        Dk = D_kmn[ki]   # (M, 64)
        bk = b_km[ki]    # (M,)
        # Ensure float64 unit normalization of decoder for geometry
        D_f64 = Dk.to(torch.float64)
        D_f64 = D_f64 / D_f64.norm(dim=1, keepdim=True).clamp_min(1e-12)

        # Eval loss & encoder liveness on all 2^16 samples
        mse_sum = 0.0
        l1_sum = 0.0
        counts = torch.zeros(M, device=device, dtype=torch.int64)
        for s in range(0, Y_ev_t.shape[0], 16384):
            yb = Y_ev_t[s:s+16384]
            c = torch.relu(yb @ Wk + bk)
            yhat = c @ Dk
            mse_sum += float(0.5 * ((yhat - yb) ** 2).sum().item())
            l1_sum += float(c.sum().item())
            counts += (c > 1e-8).sum(dim=0)
        Ne = Y_ev_t.shape[0]
        eval_mse = mse_sum / Ne
        eval_l1 = l1_sum / Ne
        eval_loss = eval_mse + lam * eval_l1
        counts_np = counts.cpu().numpy()
        enc_live = counts_np >= 1
        enc_live_5 = counts_np >= 5
        enc_live_freq = (counts_np / Ne) >= 1e-4
        density = float(counts_np.sum()) / (Ne * M)

        # Finite-iteration FISTA diagnostic
        fista_live = fista_live_mask_gpu(Dk, Y_ev_t, lam, steps=60)

        # Exact bipartite matching recovery at eps = 0.05
        S_np = (D_f64 @ Phi_f64).cpu().numpy()  # (M, 256)
        edges = csr_matrix((S_np >= 0.95).T)
        if edges.nnz > 0:
            assign = maximum_bipartite_matching(edges, perm_type="column")
            matched = assign >= 0
        else:
            matched = np.zeros(M_TRUE, dtype=bool)
        full_rec = bool(matched.all())
        match_frac = float(matched.mean())
        ord_frac = float(matched[cats == 0].mean()) if (cats == 0).any() else float("nan")
        par_frac = float(matched[cats == 1].mean()) if (cats == 1).any() else float("nan")
        chl_frac = float(matched[cats == 2].mean()) if (cats == 2).any() else float("nan")
        best_cos = S_np.max(axis=0)
        med_cos = float(np.median(best_cos))
        mean_cos = float(np.mean(best_cos))
        n_ge90 = int((best_cos >= 0.90).sum())
        n_ge95 = int((best_cos >= 0.95).sum())

        # Splits at delta = 0.05
        splits_enc = int(((S_np[enc_live] >= 0.95).sum(axis=0) >= 2).sum()) if enc_live.any() else 0
        splits_fista = int(((S_np[fista_live] >= 0.95).sum(axis=0) >= 2).sum()) if fista_live.any() else 0

        # Three-candidate merge test at (0.05, 0.1)
        mrg_enc, min_r_enc, has_mrg_enc = exact_merge_gpu(D_f64, enc_live, Phi_f64, ii_t, kk_t, c_t, det_t, sdet_t)
        mrg_fista, min_r_fista, has_mrg_fista = exact_merge_gpu(D_f64, fista_live, Phi_f64, ii_t, kk_t, c_t, det_t, sdet_t)

        # Bisector alignment (for nested pairs)
        bis95 = 0
        bis_med = float("nan")
        if q > 0 and enc_live.any():
            D_live_np = D_f64[enc_live].cpu().numpy()
            bsim = (D_live_np @ bisectors).max(axis=0)
            bis95 = int((bsim >= 0.95).sum())
            bis_med = float(np.median(bsim))

        # Antipodal statistics among live atoms
        if enc_live.sum() > 1:
            Du = D_f64[enc_live]
            Gd = (Du @ Du.T).cpu().numpy()
            np.fill_diagonal(Gd, 1.0)
            min_dots = Gd.min(axis=1)
            med_min_dot = float(np.median(min_dots))
            frac_anti95 = float((min_dots <= -0.95).mean())
        else:
            med_min_dot = 0.0
            frac_anti95 = 0.0

        results.append({
            "lam": lam,
            "eval_loss": eval_loss, "eval_mse": eval_mse, "eval_l1": eval_l1,
            "density": density, "density_ratio": density / d_true,
            "live_enc": int(enc_live.sum()), "live_enc5": int(enc_live_5.sum()),
            "live_enc_freq": int(enc_live_freq.sum()), "live_fista": int(fista_live.sum()),
            "full_recovery": full_rec, "matched_frac": match_frac,
            "ord_match_frac": ord_frac, "par_match_frac": par_frac, "chl_match_frac": chl_frac,
            "median_best_cos": med_cos, "mean_best_cos": mean_cos,
            "count_ge90": n_ge90, "count_ge95": n_ge95,
            "has_split_enc": splits_enc > 0, "num_splits_enc": splits_enc,
            "has_split_fista": splits_fista > 0, "num_splits_fista": splits_fista,
            "has_merge_enc": has_mrg_enc, "num_merges_enc": mrg_enc, "min_merge_resid_enc": min_r_enc,
            "has_merge_fista": has_mrg_fista, "num_merges_fista": mrg_fista, "min_merge_resid_fista": min_r_fista,
            "bisector_ge95": bis95, "bisector_med_cos": bis_med,
            "median_min_dot": med_min_dot, "frac_antipodal_95": frac_anti95,
        })
    return results

def train_batch_cuda(lib, mode, Y_t, W_init, D_init, b_init, lams_list, steps, batch_size, n_chunk, start_step=0, opt_state=None):
    device = Y_t.device
    K, n, M = W_init.shape
    N = Y_t.shape[0]
    Wb = to_bW(torch.from_numpy(W_init).to(device))
    Db = to_bD(torch.from_numpy(D_init).to(device))
    bt = torch.from_numpy(b_init).to(device)
    lam_t = torch.tensor(lams_list, device=device, dtype=torch.float32)

    gW = torch.zeros_like(Wb); gD = torch.zeros_like(Db); gb = torch.zeros_like(bt)
    if opt_state is None:
        m1W = torch.zeros_like(Wb); m2W = torch.zeros_like(Wb)
        m1D = torch.zeros_like(Db); m2D = torch.zeros_like(Db)
        m1b = torch.zeros_like(bt); m2b = torch.zeros_like(bt)
    else:
        m1W, m2W, m1D, m2D, m1b, m2b = [x.to(device) for x in opt_state]

    lmse = torch.zeros(K, device=device); ll1 = torch.zeros(K, device=device)
    nc = min(n_chunk, batch_size)
    if mode == "tf32":
        R = torch.empty(K, nc, N_DIM, device=device, dtype=torch.float32)
        lib.sae_run_tf32(
            Y_t.data_ptr(), Wb.data_ptr(), Db.data_ptr(), bt.data_ptr(), lam_t.data_ptr(),
            gW.data_ptr(), gD.data_ptr(), gb.data_ptr(),
            m1W.data_ptr(), m2W.data_ptr(), m1D.data_ptr(), m2D.data_ptr(), m1b.data_ptr(), m2b.data_ptr(),
            R.data_ptr(), lmse.data_ptr(), ll1.data_ptr(),
            N, M, K, start_step, steps, batch_size, nc, 1e-3, 0.9, 0.999, 1e-8, 1
        )
    elif mode == "bf16":
        Y16 = Y_t.to(torch.bfloat16).contiguous()
        W16 = Wb.to(torch.bfloat16).contiguous()
        D16 = Db.to(torch.bfloat16).contiguous()
        R16 = torch.empty(K, nc, N_DIM, device=device, dtype=torch.bfloat16)
        lib.sae_run_bf16(
            Y_t.data_ptr(), Y16.data_ptr(), Wb.data_ptr(), W16.data_ptr(), Db.data_ptr(), D16.data_ptr(), bt.data_ptr(), lam_t.data_ptr(),
            gW.data_ptr(), gD.data_ptr(), gb.data_ptr(),
            m1W.data_ptr(), m2W.data_ptr(), m1D.data_ptr(), m2D.data_ptr(), m1b.data_ptr(), m2b.data_ptr(),
            R16.data_ptr(), lmse.data_ptr(), ll1.data_ptr(),
            N, M, K, start_step, steps, batch_size, nc, 1e-3, 0.9, 0.999, 1e-8, 1
        )
    else:
        raise ValueError(f"Unknown mode {mode}")
    lib.sae_sync()
    new_opt = (m1W.cpu(), m2W.cpu(), m1D.cpu(), m2D.cpu(), m1b.cpu(), m2b.cpu())
    return from_bW(Wb), from_bD(Db), bt, new_opt, (lmse / batch_size).cpu().numpy(), (ll1 / batch_size).cpu().numpy()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--task", choices=["ext_grid", "canon_chunk", "theory_curves", "fp32_validate"], required=True)
    ap.add_argument("--gamma-tenths", type=int, required=True)
    ap.add_argument("--M", type=int, default=256)
    ap.add_argument("--lam-indices", type=int, nargs="+", default=None)
    ap.add_argument("--seed-start", type=int, default=0)
    ap.add_argument("--seed-count", type=int, default=20)
    ap.add_argument("--steps", type=int, default=50000)
    ap.add_argument("--start-step", type=int, default=0)
    ap.add_argument("--batch-size", type=int, default=4096)
    ap.add_argument("--mode", choices=["bf16", "tf32"], default="bf16")
    ap.add_argument("--ckpt-in", type=str, default=None)
    ap.add_argument("--ckpt-out", type=str, default=None)
    ap.add_argument("--out-json", type=str, required=True)
    ap.add_argument("--so-path", type=str, default="./libsae_fused.so")
    args = ap.parse_args()

    t0 = time.perf_counter()
    device = torch.device("cuda")
    Phi, pairs = sample_phi_and_pairs()
    Y_tr_np, tr_sha, q, d_true, ex1 = generate_dataset(args.gamma_tenths, 2, N_TRAIN, Phi, pairs)
    Y_ev_np, ev_sha, _, _, _ = generate_dataset(args.gamma_tenths, 3, N_EVAL, Phi, pairs)
    Y_tr_t = torch.from_numpy(Y_tr_np).to(device)
    Y_ev_t = torch.from_numpy(Y_ev_np).to(device)

    if args.task == "theory_curves":
        # Compare coordinate signed-basis loss to one fitted encoder with decoder frozen at Phi
        torch.backends.cuda.matmul.allow_tf32 = False
        Phi_t = torch.from_numpy(Phi.astype(np.float32)).to(device)
        Phi_t_T = Phi_t.T.contiguous()
        lams = EXT_LAMBDAS
        L = len(lams)
        lam_t = torch.tensor(lams, device=device, dtype=torch.float32)
        Wf = Phi_t.unsqueeze(0).expand(L, N_DIM, M_TRUE).clone().detach().requires_grad_(True)
        bf = torch.zeros(L, 1, M_TRUE, device=device, requires_grad=True)
        opt = torch.optim.Adam([Wf, bf], lr=3e-3)
        for step in range(8000):
            s = (step * 8192) % N_TRAIN
            yb = Y_tr_t[s:s+8192]
            pre = (yb @ Wf.transpose(0, 1).reshape(N_DIM, L * M_TRUE)).view(8192, L, M_TRUE).transpose(0, 1) + bf
            c = torch.relu(pre)
            yhat = torch.matmul(c, Phi_t_T)
            loss = (0.5 * ((yhat - yb.unsqueeze(0))**2).sum(dim=2).mean(dim=1) + lam_t * c.sum(dim=2).mean(dim=1)).sum()
            opt.zero_grad(); loss.backward(); opt.step()
        # Evaluate on full 2^16 eval set
        with torch.no_grad():
            absY = Y_ev_t.abs()
            rows = []
            for li, lam in enumerate(lams):
                onb = float(torch.where(absY > lam, lam * absY - 0.5 * lam * lam, 0.5 * absY * absY).sum(dim=1).mean().item())
                mse_s, l1_s = 0.0, 0.0
                for s in range(0, N_EVAL, 16384):
                    yb = Y_ev_t[s:s+16384]
                    c = torch.relu(yb @ Wf[li] + bf[li, 0])
                    yhat = c @ Phi_t_T
                    mse_s += float(0.5 * ((yhat - yb)**2).sum().item())
                    l1_s += float(c.sum().item())
                pmse, pl1 = mse_s / N_EVAL, l1_s / N_EVAL
                rows.append({"lam": lam, "onb_loss": onb, "phi_fit_loss": pmse + lam * pl1, "phi_fit_mse": pmse, "phi_fit_l1": pl1})
        out = {"gamma": args.gamma_tenths / 10.0, "gamma_tenths": args.gamma_tenths, "q": q,
               "train_sha256": tr_sha, "eval_sha256": ev_sha, "d_true": d_true, "E_x_l1": ex1,
               "E_y_l1": float(Y_ev_t.abs().sum(1).mean().item()),
               "E_y_l2_sq": float((Y_ev_t**2).sum(1).mean().item()),
               "curves": rows, "elapsed_s": time.perf_counter() - t0}
        with open(args.out_json, "w") as f:
            publish_json(out, f, indent=2)
        print(f"theory_curves gamma={args.gamma_tenths/10:.1f} done in {out['elapsed_s']:.1f}s")
        return

    lib = load_lib(args.so_path)
    m_idx = DICT_SIZES.index(args.M)

    if args.task == "ext_grid":
        # Train all requested lambdas x 20 seeds in batches of K_batch models!
        lam_indices = args.lam_indices if args.lam_indices is not None else list(range(len(EXT_LAMBDAS)))
        W_list, D_list, b_list, lams_all, meta_all = [], [], [], [], []
        seed_indices = list(range(args.seed_start, args.seed_start + args.seed_count))
        for li in lam_indices:
            lam = EXT_LAMBDAS[li]
            W0, D0, b0, seeds = init_models(args.M, args.gamma_tenths, li, m_idx, seed_indices)
            W_list.append(W0); D_list.append(D0); b_list.append(b0)
            lams_all.extend([lam] * len(seed_indices))
            for si, sd in zip(seed_indices, seeds):
                meta_all.append((li, lam, si, sd))
        W_all = np.concatenate(W_list, axis=0)
        D_all = np.concatenate(D_list, axis=0)
        b_all = np.concatenate(b_list, axis=0)
        Wf, Df, bf, _, _, _ = train_batch_cuda(
            lib, args.mode, Y_tr_t, W_all, D_all, b_all, lams_all,
            args.steps, args.batch_size, n_chunk=min(args.batch_size, 16384)
        )
        per_run = evaluate_models(Wf, Df, bf, lams_all, Y_ev_t, Phi, pairs, q, d_true)
        for r, (li, lam, si, sd) in zip(per_run, meta_all):
            r["lam_idx"] = li; r["init_idx"] = si; r["init_seed"] = sd
        # Group by lambda and compute bootstrap 95% CIs
        by_lam = {}
        for r in per_run:
            by_lam.setdefault(r["lam_idx"], []).append(r)
        cells = []
        for li in lam_indices:
            runs = by_lam[li]
            brng = np.random.default_rng(seed_seq(5, args.gamma_tenths, li, m_idx))
            cell = {
                "gamma": args.gamma_tenths / 10.0, "gamma_tenths": args.gamma_tenths,
                "lam": EXT_LAMBDAS[li], "lam_idx": li, "M": args.M, "num_runs": len(runs),
                "train_sha256": tr_sha, "eval_sha256": ev_sha,
                "recovery_ci": bootstrap_ci([float(x["full_recovery"]) for x in runs], brng),
                "merge_enc_ci": bootstrap_ci([float(x["has_merge_enc"]) for x in runs], brng),
                "merge_fista_ci": bootstrap_ci([float(x["has_merge_fista"]) for x in runs], brng),
                "split_enc_ci": bootstrap_ci([float(x["has_split_enc"]) for x in runs], brng),
                "split_fista_ci": bootstrap_ci([float(x["has_split_fista"]) for x in runs], brng),
                "matched_frac_ci": bootstrap_ci([x["matched_frac"] for x in runs], brng),
                "ord_match_ci": bootstrap_ci([x["ord_match_frac"] for x in runs if not math.isnan(x["ord_match_frac"])], brng),
                "par_match_ci": bootstrap_ci([x["par_match_frac"] for x in runs if not math.isnan(x["par_match_frac"])], brng),
                "chl_match_ci": bootstrap_ci([x["chl_match_frac"] for x in runs if not math.isnan(x["chl_match_frac"])], brng),
                "median_best_cos_ci": bootstrap_ci([x["median_best_cos"] for x in runs], brng),
                "density_ci": bootstrap_ci([x["density"] for x in runs], brng),
                "density_ratio_ci": bootstrap_ci([x["density_ratio"] for x in runs], brng),
                "eval_loss_ci": bootstrap_ci([x["eval_loss"] for x in runs], brng),
                "eval_mse_ci": bootstrap_ci([x["eval_mse"] for x in runs], brng),
                "median_min_dot_ci": bootstrap_ci([x["median_min_dot"] for x in runs], brng),
                "frac_antipodal_95_ci": bootstrap_ci([x["frac_antipodal_95"] for x in runs], brng),
                "min_merge_resid_enc_min": float(min(x["min_merge_resid_enc"] for x in runs)),
                "bisector_ge95_mean": float(np.mean([x["bisector_ge95"] for x in runs])),
                "runs": runs,
            }
            cells.append(cell)
        out = {"task": "ext_grid", "mode": args.mode, "steps": args.steps, "batch_size": args.batch_size,
               "gamma_tenths": args.gamma_tenths, "M": args.M, "elapsed_s": time.perf_counter() - t0, "cells": cells}
        with open(args.out_json, "w") as f:
            publish_json(out, f)
        print(f"ext_grid gt={args.gamma_tenths} M={args.M} lams={lam_indices} done in {out['elapsed_s']:.1f}s")
        return

    if args.task == "canon_chunk":
        # Full-batch N=2^18 checkpointable runner!
        li = args.lam_indices[0]
        lam = EXT_LAMBDAS[li]
        seed_indices = list(range(args.seed_start, args.seed_start + args.seed_count))
        if args.ckpt_in and os.path.exists(args.ckpt_in):
            ck = torch.load(args.ckpt_in, map_location="cpu", weights_only=False)
            W0, D0, b0 = ck["W"].numpy(), ck["D"].numpy(), ck["b"].numpy()
            opt_state = ck["opt_state"]
            start_step = int(ck["step"])
            seeds = ck["seeds"]
        else:
            W0, D0, b0, seeds = init_models(args.M, args.gamma_tenths, li, m_idx, seed_indices)
            opt_state = None
            start_step = args.start_step
        Wf, Df, bf, new_opt, tr_mse, tr_l1 = train_batch_cuda(
            lib, args.mode, Y_tr_t, W0, D0, b0, [lam] * len(seed_indices),
            args.steps, N_TRAIN, n_chunk=16384, start_step=start_step, opt_state=opt_state
        )
        end_step = start_step + args.steps
        if args.ckpt_out:
            torch.save({"W": Wf.cpu(), "D": Df.cpu(), "b": bf.cpu(), "opt_state": new_opt,
                        "step": end_step, "seeds": seeds, "gamma_tenths": args.gamma_tenths,
                        "lam_idx": li, "lam": lam, "M": args.M, "seed_indices": seed_indices}, args.ckpt_out)
        per_run = evaluate_models(Wf, Df, bf, [lam] * len(seed_indices), Y_ev_t, Phi, pairs, q, d_true)
        for r, si, sd, tm, tl in zip(per_run, seed_indices, seeds, tr_mse, tr_l1):
            r["lam_idx"] = li; r["init_idx"] = si; r["init_seed"] = sd
            r["train_mse"] = float(tm); r["train_l1"] = float(tl)
        brng = np.random.default_rng(seed_seq(5, args.gamma_tenths, li, m_idx))
        out = {
            "task": "canon_chunk", "mode": args.mode, "step": end_step, "batch_size": N_TRAIN,
            "gamma": args.gamma_tenths / 10.0, "gamma_tenths": args.gamma_tenths,
            "lam": lam, "lam_idx": li, "M": args.M, "seed_indices": seed_indices,
            "train_sha256": tr_sha, "eval_sha256": ev_sha,
            "elapsed_s": time.perf_counter() - t0,
            "recovery_ci": bootstrap_ci([float(x["full_recovery"]) for x in per_run], brng),
            "merge_enc_ci": bootstrap_ci([float(x["has_merge_enc"]) for x in per_run], brng),
            "merge_fista_ci": bootstrap_ci([float(x["has_merge_fista"]) for x in per_run], brng),
            "split_enc_ci": bootstrap_ci([float(x["has_split_enc"]) for x in per_run], brng),
            "split_fista_ci": bootstrap_ci([float(x["has_split_fista"]) for x in per_run], brng),
            "matched_frac_ci": bootstrap_ci([x["matched_frac"] for x in per_run], brng),
            "median_best_cos_ci": bootstrap_ci([x["median_best_cos"] for x in per_run], brng),
            "density_ci": bootstrap_ci([x["density"] for x in per_run], brng),
            "eval_loss_ci": bootstrap_ci([x["eval_loss"] for x in per_run], brng),
            "eval_mse_ci": bootstrap_ci([x["eval_mse"] for x in per_run], brng),
            "median_min_dot_ci": bootstrap_ci([x["median_min_dot"] for x in per_run], brng),
            "frac_antipodal_95_ci": bootstrap_ci([x["frac_antipodal_95"] for x in per_run], brng),
            "min_merge_resid_enc_min": float(min(x["min_merge_resid_enc"] for x in per_run)),
            "runs": per_run,
        }
        with open(args.out_json, "w") as f:
            publish_json(out, f)
        print(f"canon_chunk gt={args.gamma_tenths} lam={lam} M={args.M} step={end_step} seeds={seed_indices[0]}..{seed_indices[-1]} done in {out['elapsed_s']:.1f}s | loss={out['eval_loss_ci'][0]:.5f} medCos={out['median_best_cos_ci'][0]:.3f} minDot={out['median_min_dot_ci'][0]:.3f}")
        return

    if args.task == "fp32_validate":
        # Strict PyTorch FP32 (allow_tf32=False) vs fused TF32 vs fused BF16 on identical seeds!
        torch.backends.cuda.matmul.allow_tf32 = False
        li = args.lam_indices[0]
        lam = EXT_LAMBDAS[li]
        seed_indices = list(range(args.seed_start, args.seed_start + args.seed_count))
        W0, D0, b0, seeds = init_models(args.M, args.gamma_tenths, li, m_idx, seed_indices)
        K = len(seed_indices)
        # Strict FP32 PyTorch
        W_p = torch.from_numpy(W0).to(device).requires_grad_(True)
        D_p = torch.from_numpy(D0).to(device).requires_grad_(True)
        b_p = torch.from_numpy(b0).to(device).requires_grad_(True)
        opt = torch.optim.Adam([W_p, b_p, D_p], lr=1e-3, betas=(0.9, 0.999), eps=1e-8)
        bs = args.batch_size
        nb = N_TRAIN // bs
        for step in range(args.steps):
            s0 = (step % nb) * bs
            yb = Y_tr_t[s0:s0+bs]
            opt.zero_grad()
            # chunked accumulation inside batch if bs == N_TRAIN
            ch = min(bs, 16384)
            for off in range(0, bs, ch):
                yc = yb[off:off+ch]
                pre = (yc @ W_p.transpose(0, 1).reshape(N_DIM, K * args.M)).view(ch, K, args.M).transpose(0, 1) + b_p.unsqueeze(1)
                c = torch.relu(pre)
                yhat = torch.bmm(c, D_p)
                loss = (0.5 * ((yhat - yc.unsqueeze(0))**2).sum(dim=2).sum(dim=1) + lam * c.sum(dim=(1, 2))).sum() / bs
                loss.backward()
            opt.step()
            with torch.no_grad():
                D_p.div_(D_p.norm(dim=2, keepdim=True).clamp_min(1e-12))
        res_fp32 = evaluate_models(W_p.detach(), D_p.detach(), b_p.detach(), [lam]*K, Y_ev_t, Phi, pairs, q, d_true)

        Wf_t, Df_t, bf_t, _, _, _ = train_batch_cuda(lib, "tf32", Y_tr_t, W0, D0, b0, [lam]*K, args.steps, bs, 16384)
        res_tf32 = evaluate_models(Wf_t, Df_t, bf_t, [lam]*K, Y_ev_t, Phi, pairs, q, d_true)

        Wf_b, Df_b, bf_b, _, _, _ = train_batch_cuda(lib, "bf16", Y_tr_t, W0, D0, b0, [lam]*K, args.steps, bs, 16384)
        res_bf16 = evaluate_models(Wf_b, Df_b, bf_b, [lam]*K, Y_ev_t, Phi, pairs, q, d_true)

        out = {"task": "fp32_validate", "gamma_tenths": args.gamma_tenths, "lam": lam, "M": args.M,
               "steps": args.steps, "batch_size": bs, "elapsed_s": time.perf_counter() - t0,
               "fp32": res_fp32, "tf32": res_tf32, "bf16": res_bf16}
        with open(args.out_json, "w") as f:
            publish_json(out, f, indent=2)
        for name, rr in [("fp32", res_fp32), ("tf32", res_tf32), ("bf16", res_bf16)]:
            print(f"  {name:4s}: loss={np.mean([x['eval_loss'] for x in rr]):.6f} mse={np.mean([x['eval_mse'] for x in rr]):.6f} dens={np.mean([x['density'] for x in rr]):.4f} medCos={np.mean([x['median_best_cos'] for x in rr]):.4f} match={np.mean([x['matched_frac'] for x in rr]):.4f} minDot={np.mean([x['median_min_dot'] for x in rr]):.4f} mrg={sum(x['has_merge_enc'] for x in rr)}")

if __name__ == "__main__":
    main()

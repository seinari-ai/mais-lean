# *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
"""Canonical 165-cell full-batch (N=2^18, 200,000 updates, 20 seeds) MAIS-O43 runner."""
import argparse
import ctypes
import hashlib
import json
import math
import os
import time
import numpy as np
import torch
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

MASTER_SEED = 20260805
N_DIM = 64
M_TRUE = 256
NUM_PAIRS = 128
P_FIRE = 1.0 / 32.0
N_TRAIN = 1 << 18
N_EVAL = 1 << 16
CANON_LAMBDAS = [1e-4, 3e-4, 1e-3, 3e-3, 1e-2]
DICT_SIZES = [128, 256, 512]

def publish_json(out, stream, **kwargs):
    # Undefined group statistics have no numeric value. Reject infinities.
    def portable(x):
        if isinstance(x, dict):
            return {k: portable(v) for k, v in x.items()}
        if isinstance(x, (list, tuple)):
            return [portable(v) for v in x]
        return None if isinstance(x, float) and math.isnan(x) else x
    json.dump(portable(out), stream, allow_nan=False, **kwargs)


def seed_seq(*key):
    return np.random.SeedSequence(MASTER_SEED, spawn_key=key)

def init_seed(gt, lam_idx, m_idx, init_idx):
    st = seed_seq(4, gt, lam_idx, m_idx, init_idx).generate_state(2, np.uint32)
    return int((int(st[0]) << 31) ^ int(st[1]))

def sample_phi_and_pairs():
    Phi = np.random.default_rng(seed_seq(0)).standard_normal((N_DIM, M_TRUE))
    Phi /= np.linalg.norm(Phi, axis=0, keepdims=True)
    pairs = np.random.default_rng(seed_seq(1)).permutation(M_TRUE).reshape(NUM_PAIRS, 2)
    return Phi, pairs

def generate_dataset(gt, purpose, num_samples, Phi, pairs):
    rng = np.random.default_rng(seed_seq(purpose, gt))
    q = (NUM_PAIRS * gt) // 10
    B = rng.random((num_samples, M_TRUE)) < P_FIRE
    A = B.copy()
    if q > 0:
        A[:, pairs[:q, 1]] = B[:, pairs[:q, 0]] & B[:, pairs[:q, 1]]
    Z = rng.uniform(1.0, 2.0, size=(num_samples, M_TRUE))
    X = np.where(A, Z, 0.0)
    Y = X @ Phi.T
    y_sha = hashlib.sha256(np.ascontiguousarray(Y, dtype=np.float64).tobytes()).hexdigest()
    return Y.astype(np.float32), y_sha, q, float(A.mean()), float(X.sum(1).mean())

def init_models(M, gt, lam_idx, m_idx, seed_indices):
    K = len(seed_indices)
    D = np.empty((K, M, N_DIM), dtype=np.float32)
    W = np.empty((K, N_DIM, M), dtype=np.float32)
    b = np.zeros((K, M), dtype=np.float32)
    seeds = []
    for ki, sidx in enumerate(seed_indices):
        sd = init_seed(gt, lam_idx, m_idx, sidx)
        seeds.append(sd)
        gen = torch.Generator(device="cpu").manual_seed(sd)
        cols = torch.randn(N_DIM, M, generator=gen, dtype=torch.float64)
        cols = cols / cols.norm(dim=0, keepdim=True)
        c32 = cols.to(torch.float32).numpy()
        D[ki] = c32.T
        W[ki] = c32
    return W, D, b, seeds

def load_fast_lib(so_path="./libsae_fast.so"):
    lib = ctypes.CDLL(so_path)
    vp, ci, cf = ctypes.c_void_p, ctypes.c_int, ctypes.c_float
    lib.sae_run_fp16_fast.argtypes = [vp]*19 + [ci]*7 + [cf]*4 + [ci]
    lib.sae_sync_fast.argtypes = []
    return lib

@torch.no_grad()
def exact_merge_gpu(D_f64, live_mask, Phi_f64, ii_t, kk_t, c_t, det_t, sdet_t, eps=0.05, delta=0.1):
    live_idx = np.where(live_mask)[0]
    if len(live_idx) == 0:
        return 0, 9.99, False
    D_live = D_f64[live_idx]
    S = D_live @ Phi_f64
    eps2 = eps * eps
    merged_atoms = 0
    best_r2 = 1e9
    big = torch.tensor(1e9, device=D_live.device, dtype=torch.float64)
    for start in range(0, D_live.shape[0], 32):
        Sb = S[start:start+32]
        pi = Sb[:, ii_t]
        pk = Sb[:, kk_t]
        elig = (pi <= 1.0 - delta) & (pk <= 1.0 - delta)
        a0 = (pi - c_t * pk) / sdet_t
        b0 = (pk - c_t * pi) / sdet_t
        v0 = elig & (det_t > 1e-12) & (a0 >= delta) & (b0 >= delta)
        r0 = torch.where(v0, torch.clamp(1.0 - 2.0*(a0*pi + b0*pk) + a0*a0 + b0*b0 + 2.0*a0*b0*c_t, min=0.0), big)
        b1 = torch.clamp(pk - delta * c_t, min=delta)
        r1 = torch.where(elig, torch.clamp(1.0 - 2.0*(delta*pi + b1*pk) + delta*delta + b1*b1 + 2.0*delta*b1*c_t, min=0.0), big)
        a2 = torch.clamp(pi - delta * c_t, min=delta)
        r2 = torch.where(elig, torch.clamp(1.0 - 2.0*(a2*pi + delta*pk) + a2*a2 + delta*delta + 2.0*a2*delta*c_t, min=0.0), big)
        rmin = torch.minimum(torch.minimum(r0, r1), r2)
        atom_min = rmin.min(dim=1).values
        merged_atoms += int((atom_min <= eps2).sum().item())
        bm = float(atom_min.min().item())
        if bm < best_r2:
            best_r2 = bm
    return merged_atoms, math.sqrt(max(best_r2, 0.0)) if best_r2 < 1e8 else 9.99, (merged_atoms > 0)

@torch.no_grad()
def fista_live_mask_gpu(D_f32, Y_ev, lam, steps=200, n_sub=8192):
    G = D_f32 @ D_f32.T
    v = torch.ones(G.shape[0], 1, device=D_f32.device)
    for _ in range(15):
        v = G @ v
        v = v / v.norm().clamp_min(1e-12)
    L_lip = float((v.T @ G @ v).item()) * 1.02
    invL = 1.0 / max(L_lip, 1e-6)
    Ye = Y_ev[:n_sub]
    YD = Ye @ D_f32.T
    z = torch.zeros_like(YD)
    u = torch.zeros_like(YD)
    t = 1.0
    for _ in range(steps):
        grad = u @ G - YD + lam
        z_new = torch.relu(u - invL * grad)
        t_new = 0.5 * (1.0 + math.sqrt(1.0 + 4.0 * t * t))
        u = z_new + ((t - 1.0) / t_new) * (z_new - z)
        z = z_new
        t = t_new
    return (z > 1e-6).any(dim=0).cpu().numpy()

def bootstrap_ci(vals, rng, n_boot=10000):
    arr = np.asarray(vals, dtype=np.float64)
    arr = arr[~np.isnan(arr)]
    if len(arr) == 0:
        return [float("nan"), float("nan"), float("nan")]
    mean = float(arr.mean())
    if np.all(arr == arr[0]):
        return [mean, mean, mean]
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    means = arr[idx].mean(axis=1)
    lo, hi = np.percentile(means, [2.5, 97.5])
    return [mean, float(lo), float(hi)]

@torch.no_grad()
def evaluate_models(W_knm, D_kmn, b_km, lam, Y_ev_t, Phi_np, pairs, q, d_true):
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
    for ki in range(K):
        Wk = W_knm[ki]
        Dk = D_kmn[ki]
        bk = b_km[ki]
        D_f64 = Dk.to(torch.float64)
        D_f64 = D_f64 / D_f64.norm(dim=1, keepdim=True).clamp_min(1e-12)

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

        fista_live = fista_live_mask_gpu(Dk, Y_ev_t, lam, steps=200, n_sub=8192)

        S_np = (D_f64 @ Phi_f64).cpu().numpy()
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

        splits_enc = int(((S_np[enc_live] >= 0.95).sum(axis=0) >= 2).sum()) if enc_live.any() else 0
        splits_fista = int(((S_np[fista_live] >= 0.95).sum(axis=0) >= 2).sum()) if fista_live.any() else 0

        mrg_enc, min_r_enc, has_mrg_enc = exact_merge_gpu(D_f64, enc_live, Phi_f64, ii_t, kk_t, c_t, det_t, sdet_t)
        mrg_fista, min_r_fista, has_mrg_fista = exact_merge_gpu(D_f64, fista_live, Phi_f64, ii_t, kk_t, c_t, det_t, sdet_t)

        bis95 = 0
        bis_med = float("nan")
        if q > 0 and enc_live.any():
            D_live_np = D_f64[enc_live].cpu().numpy()
            bsim = (D_live_np @ bisectors).max(axis=0)
            bis95 = int((bsim >= 0.95).sum())
            bis_med = float(np.median(bsim))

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

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--M", type=int, required=True)
    ap.add_argument("--gt", type=int, required=True)
    ap.add_argument("--li", type=int, required=True)
    ap.add_argument("--steps", type=int, default=200000)
    ap.add_argument("--so-path", type=str, default="./libsae_fast.so")
    ap.add_argument("--out-json", type=str, required=True)
    ap.add_argument("--out-npz", type=str, required=True)
    args = ap.parse_args()

    t0 = time.perf_counter()
    device = torch.device("cuda")
    lib = load_fast_lib(args.so_path)
    M = args.M
    gt = args.gt
    li = args.li
    m_idx = DICT_SIZES.index(M)
    lam = CANON_LAMBDAS[li]
    seed_indices = list(range(20))

    Phi, pairs = sample_phi_and_pairs()
    Y_tr_np, tr_sha, q, d_true, ex1 = generate_dataset(gt, 2, N_TRAIN, Phi, pairs)
    Y_ev_np, ev_sha, _, _, _ = generate_dataset(gt, 3, N_EVAL, Phi, pairs)
    Y_tr_h = torch.from_numpy(Y_tr_np).to(device=device, dtype=torch.float16).contiguous()
    Y_ev_t = torch.from_numpy(Y_ev_np).to(device=device, dtype=torch.float32)

    W0, D0, b0, seeds = init_models(M, gt, li, m_idx, seed_indices)
    K = 20
    Wf = torch.from_numpy(W0).to(device).contiguous()
    Df = torch.from_numpy(D0).to(device).contiguous()
    bf = torch.from_numpy(b0).to(device).contiguous()
    Wh = Wf.to(torch.float16).contiguous()
    Dh = Df.to(torch.float16).contiguous()
    lam_t = torch.tensor([lam] * K, device=device, dtype=torch.float32)

    gW = torch.zeros_like(Wf); gD = torch.zeros_like(Df); gb = torch.zeros_like(bf)
    m1W = torch.zeros_like(Wf); m2W = torch.zeros_like(Wf)
    m1D = torch.zeros_like(Df); m2D = torch.zeros_like(Df)
    m1b = torch.zeros_like(bf); m2b = torch.zeros_like(bf)
    nc = N_TRAIN
    R = torch.empty(K, nc, N_DIM, device=device, dtype=torch.float16) if M >= 512 else torch.empty(1, device=device, dtype=torch.float16)
    lmse = torch.zeros(K, device=device); ll1 = torch.zeros(K, device=device)

    chunk_steps = 20000
    cur = 0
    while cur < args.steps:
        st = min(chunk_steps, args.steps - cur)
        is_last = 1 if (cur + st == args.steps) else 0
        lib.sae_run_fp16_fast(
            Y_tr_h.data_ptr(), Wf.data_ptr(), Wh.data_ptr(), Df.data_ptr(), Dh.data_ptr(), bf.data_ptr(), lam_t.data_ptr(),
            gW.data_ptr(), gD.data_ptr(), gb.data_ptr(),
            m1W.data_ptr(), m2W.data_ptr(), m1D.data_ptr(), m2D.data_ptr(), m1b.data_ptr(), m2b.data_ptr(),
            R.data_ptr(), lmse.data_ptr(), ll1.data_ptr(),
            N_TRAIN, M, K, cur, st, N_TRAIN, nc, 1e-3, 0.9, 0.999, 1e-8, is_last
        )
        lib.sae_sync_fast()
        cur += st
        print(f"PROGRESS M={M} gt={gt} li={li} step={cur}/{args.steps} elapsed={time.perf_counter()-t0:.1f}s", flush=True)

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
        step=np.int64(args.steps), M=np.int64(M),
        gamma=np.float64(gt / 10.0), lam=np.float64(lam),
        train_sha256=np.array(tr_sha), eval_sha256=np.array(ev_sha),
    )

    brng = np.random.default_rng(seed_seq(5, gt, li, m_idx))
    out = {
        "task": "canonical_fullbatch",
        "mode": "fp16_fast_s64",
        "step": args.steps,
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
        "elapsed_s": time.perf_counter() - t0,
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
    print(f"DONE M={M} gt={gt} li={li} lam={lam} in {out['elapsed_s']:.1f}s | loss={out['eval_loss_ci'][0]:.5f} rec={out['recovery_ci'][0]:.3f} mrg={out['merge_enc_ci'][0]:.3f}/{out['merge_fista_ci'][0]:.3f} spl={out['split_enc_ci'][0]:.3f}/{out['split_fista_ci'][0]:.3f} anti95={out['frac_antipodal_95_ci'][0]:.3f}", flush=True)

if __name__ == "__main__":
    main()

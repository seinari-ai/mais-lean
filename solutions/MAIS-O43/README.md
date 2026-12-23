# MAIS-O43: Measured sparse-autoencoder recovery, merging and splitting

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**3,300 full-batch fits: 0 full recoveries, 0 merges, 104 runs with a split.** The peak was 7 of 20 initializations in two cells. [Results and proofs](PROOF_NOTE.md) · [165-cell table](data/canonical_165cells_fullbatch.tsv) · [Problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O43.md) · [Definitions and protocol](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A3/MAIS-A3.tex)

## Verify the bundle

> **Large binary artifacts (`samples/` and `checkpoints/`, ~2.3 GB uncompressed):** The 33 large `.npy` observation arrays (`train_g*.npy`, `eval_g*.npy`) and 170 `.npz` checkpoints are hosted in the [`mais-o43-data`](https://github.com/seinari-ai/mais-lean/releases/tag/mais-o43-data) GitHub release to keep the repository lightweight. `samples/phi.npy`, `samples/permutation.npy`, `cert.py`, `witness.json`, `MAIS_O43.lean`, `code/`, and `data/` are committed directly here. Before running `python3 cert.py`, download and unpack the release archives into this directory:
>
> ```sh
> gh release download mais-o43-data -R seinari-ai/mais-lean -D .
> tar -xzf MAIS-O43-checkpoints.tar.gz
> tar -xzf MAIS-O43-samples-part1.tar.gz && tar -xzf MAIS-O43-samples-part2.tar.gz
> ```


Run from this directory with Python 3 and NumPy. The checker uses assertions; run with normal Python settings.

```sh
OPENBLAS_NUM_THREADS=1 python3 cert.py
```

`cert.py` checks the published arrays, seeds, checkpoints, event intervals and geometric decisions. It recomputes the entire candidate set before consulting the Lasso certificates, checks all 221 witnesses and verifies the true dictionary's zero reconstruction floor. `witness.json` records `[checkpoint, seed index, feature, atom, evaluation row, active set]` with zero-based indices. The final lines give the minima and maxima of six certificate statistics. This CPU check uses the fitted models; training is unnecessary.

In a Lean 4.33.0 project with Mathlib v4.33.0, run the following with the path to this file:

```sh
lake env lean --trust=0 MAIS_O43.lean
```

The 14 theorems and six lemmas print their axiom dependencies: `propext`, `Classical.choice`, `Quot.sound`. The formal results concern real arithmetic and combinatorics. The numerical certificates and their error bounds are in `cert.py` and the report.

## Data

- `data/seed_and_dataset_manifest.json` gives the seed tree, files and SHA-256 digests. `samples/phi.npy` is the 64 × 256 float64 dictionary; `samples/permutation.npy` contains 256 int64 indices. For each of 11 nesting levels, concatenate the two `train_files` in order along axis 0 and load the single `eval_files` array. These are the actual float64 observations before the driver's float32 cast: 262,144 training and 65,536 evaluation rows per level. Digests cover contiguous little-endian C-order array bytes, excluding `.npy` headers.
- `data/canonical_fullbatch_cells.json` gives all 3,300 records, bootstrap triples `[mean, low, high]` and the filenames in `checkpoints/`. Each canonical NPZ contains 20 encoders `W` of shape 64 × M, decoder transposes `D` of shape M × 64, biases `b`, seeds, step, grid key and data digests. In the TSV, use `rec`, `merge_enc` and `split_enc` for the certified event fractions and their intervals. The report explains why the numerical event labels coincide with the population-liveness decisions on this grid. Undefined group statistics use JSON `null` and TSV `nan`.
- `data/phase_diagram_495cells.tsv` gives a supplementary **minibatch** sweep. `is_canonical` marks a penalty in the original grid. `data/theory_crossovers_11gammas.json` compares the signed coordinate basis with a fitted encoder at fixed decoder Φ; `phi_fit_*` are held-out measurements.
- `data/extended_and_reference_fullbatch_cells.json` gives eight diagnostic cells. Five have checkpoint files, including two 220,000-update BF16 runs. `data/val_precision_4way.json`, `data/val_diff.json` and `data/val_rec.json` contain matched-seed precision checks.

## Refit a cell

Use NumPy, SciPy, CUDA-enabled PyTorch, `nvcc` and an `sm_80` GPU. The two standalone CUDA trainers are included for public reproduction. The canonical runner takes width `--M`, nesting in tenths `--gt` and zero-based penalty index `--li`. `code/run_canon165_chunk.py` supports checkpointed training. Atomic reductions can change the last bits and subsequent trajectories across runs.

```sh
nvcc -O3 -arch=sm_80 --shared -Xcompiler -fPIC code/sae_fast.cu -o libsae_fast.so
python3 code/run_canon165.py --M 256 --gt 5 --li 3 --steps 200000 --out-json cell.json --out-npz cell.npz

# Supplementary examples: one minibatch cell and a frozen-decoder comparison
nvcc -O3 -arch=sm_80 --shared -Xcompiler -fPIC code/sae_fused.cu -o libsae_fused.so
python3 code/o43_runner.py --task ext_grid --gamma-tenths 5 --M 256 --lam-indices 3 --mode tf32 --batch-size 4096 --steps 50000 --out-json ext.json
python3 code/o43_runner.py --task theory_curves --gamma-tenths 5 --out-json curves.json
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#34](https://github.com/Math-for-AI-Safety/MAIS/issues/34) (`@alexisdpc`, 2026-09-11): MAIS-O43: partial measurements, a dominant diffuse phase (no recovery, no merging) (progress).

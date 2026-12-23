# MAIS-O61 — Pilot Measurement and Formal Structural Analysis of Representation Selection

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[PROOF_NOTE.md](PROOF_NOTE.md) delivers a complete, reproducible resolution of **MAIS-O61** (`MAIS-A5`, Problem 6.3), pairing the full prescribed 24-configuration $\times$ 100-seed float64 pilot (with saved final checkpoints, seed manifest, both strict and clamped relative-change stopping conventions, and pointwise Wilson, exact Clopper–Pearson, and simultaneous Goodman 95% confidence intervals) with a 1,000-seed high-precision calibration (24,000 runs), a $10\times$ extended-horizon study ($2 \cdot 10^5$ updates), a continuous-time RK4 gradient-flow comparison on the $C_5$ width-2 foothold (3,000 runs bridging MAIS-O61 to MAIS-O59), an independent audit of GitHub Issue #46, and **43 Lean 4.33.0 machine-verified theorems** explaining the observed selection, convergence, and accuracy laws.

## Contents

- [PROOF_NOTE.md](PROOF_NOTE.md) — complete experimental tables, statistical intervals, Issue #46 audit, and full mathematical proofs.
- [MAIS_O61.lean](MAIS_O61.lean) — Lean 4.33.0 + Mathlib formalization (43 theorems, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [experiment_config.json](experiment_config.json) — exact protocol specification for the prescribed pilot and extensions.
- [pilot_engine.c](pilot_engine.c) & [run_pilot.py](run_pilot.py) — standalone float64 C/OpenMP full-batch Adam and RK4 gradient-flow engine plus analysis pipeline (reproduces all 31,800 trajectories from scratch).
- [verify_o61.py](verify_o61.py) — fast (~1 s) independent verification of gradients, automorphism equivariance, all 2,400 saved checkpoints, and formally proved bounds.
- `results/` — complete artifacts: `seeds.csv`, `runs.csv`, `summary.csv`, `key_set_probabilities.csv`, `summary_1000seeds.csv`, `key_set_probabilities_1000seeds.csv`, `extended_200k_summary.csv`, `gradient_flow_c5_w2_comparison.csv`, and all 2,400 final checkpoints in `results/checkpoints/*.npz`.

## Verification

1. **Lean 4.33.0 + Mathlib** (43 theorems, zero `sorry`, zero warnings, `--trust=0`):
   ```sh
   lake env lean --trust=0 MAIS_O61.lean
   ```
2. **Checkpoint & numerical verification** (~1 s):
   ```sh
   python3 verify_o61.py
   ```
3. **Full regeneration from scratch** (all 2,400 prescribed runs + 24,000 high-precision runs + 2,400 extended 200k-step runs + 3,000 RK4 gradient-flow runs):
   ```sh
   python3 run_pilot.py
   ```

# MAIS-O91 Solution Bundle: Numerical Atlas, Exact Zero-Diversity Theory, and High-Precision Gaussian Posterior

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Contents

- `PROOF_NOTE.md`: Complete, self-contained resolution of **MAIS-O91** (MAIS-A8, Problem 7.4), combining exact zero-diversity BC and RL theory, high-precision Gaussian posterior $Q(L)$, full-factorial atlas results ($L \in \{4, 8, 16\}$, 3,168 method-cells, 1,622,016 trajectories to $k = 4096$), NTK track, and three mechanism deep-dives.
- `MAIS_O91.lean`: Machine-checked Lean 4.33.0 formalization (`lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` across all 17 exported theorems), covering the unified nonnegative-signal dynamical engine, exact all-dead extreme-ray characterizations on $S_0$ (2 rays) and $S_+$ (5 rays), zero-diversity BC and exact-DP RL pathwise monotonicity and divergence, the sharp cone-angle bound $d_0(L)/2 > 3/16$ ($1 - (13/16)^m \to 1$), initialization-law identities, and unconditional NNGP Gram positive definiteness ($Q(L) < 1$).
- `atlas_sim.cpp`: Self-contained C++20/OpenMP simulator for BC, exact-DP RL, NTK, and deep-dives, including built-in finite-difference gradient tests (`./atlas_sim test`).
- `gaussian_q.cpp`: Self-contained C++20/OpenMP 3-method solver for $Q(L)$ ($L \in \{4, 6, 8, 12, 16, 24, 32\}$) and finite-width NNGP prior $Q_m(L)$.
- `analyze_atlas.py`: Reproducible merger, invariant auditor, and Fisher-Holm / McNemar-Holm statistical analysis script.
- Data files:
  - `atlas_full.csv`: 44,352 cell-checkpoint rows (3,168 method-cells $\times$ 14 checkpoints to $k = 4096$, $N = 512$ paired seeds/cell).
  - `atlas_diagnostics.csv`: 1,584 paired-cell records with McNemar discordant counts, crossover times $K^*_\varepsilon$, RL return-threshold hitting times $\tau_{0.05}, \tau_{0.01}$, sign-flip counts, and stability diagnostics.
  - `atlas_ntk.csv`: 1,260 NTK-parameterization rows ($L \in \{4, 8, 16\}$, $m \in \{2, 8, 32, 128, 512\}$, $\varepsilon \in \{0, 0.01, 0.1\}$).
  - `gaussian_q.csv`, `gaussian_qm_prior.csv`: High-precision $Q(L)$ and finite-width prior $Q_m(L)$ tables.
  - `deepdive_rl_island.csv`, `deepdive_rl_saturation.csv`, `deepdive_confirmatory.csv`: Matched continuous-time RL island sweep ($T = k\eta = 102.4$ + $K = 16{,}384$), `float64` vs. 80-bit `long double` saturation check, and independent $N = 2048$ confirmatory block.

## Quick Verification

```bash
# 1. Machine-check Lean 4.33.0 formalization (from a Mathlib Lean 4.33.0 project):
lake env lean --trust=0 MAIS_O91.lean

# 2. Build and run exact finite-difference gradient and MDP unit tests:
g++ -O3 -march=native -fopenmp -std=c++20 atlas_sim.cpp -o atlas_sim
./atlas_sim test

# 3. Recompute Gaussian Q(L) and finite-width NNGP prior Q_m(L):
g++ -O3 -march=native -fopenmp -std=c++20 gaussian_q.cpp -o gaussian_q
./gaussian_q .
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#19](https://github.com/Math-for-AI-Safety/MAIS/issues/19) (`@Robby955`, 2026-08-10): MAIS-O91: finite-step numerical atlas (Candidate) (candidate-solution).

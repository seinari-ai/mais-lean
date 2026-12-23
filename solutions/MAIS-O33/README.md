# MAIS-O33 — Persistent Corruption Threshold for Goal-Based World-Model Extraction

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete, unconditional resolution of **MAIS-O33** (Problem 4.12 of MAIS-A2), including both the primary composite-goal formulation and both interpretations of its sequential-goals variant.

Read [the proof note](PROOF_NOTE.md). `PersistentCorruption.lean` uses Lean 4.33.0 and Mathlib v4.33.0. In a project with those dependencies, verify with zero trusted assumptions via:

```sh
lake env lean --trust=0 PersistentCorruption.lean
```

Run the independent numerical and combinatorial verification script via:

```sh
python3 verify_o33.py
```

## Summary of Main Results

| Regime | Query Space | Corruption Budget | Exact Threshold | Lean 4.33.0 Endpoint |
| --- | --- | --- | --- | --- |
| Primary MAIS-O33 | $\mathbf{S} \times \boldsymbol{\Psi}_n$ | $\eta \lvert \mathbf{S} \times \boldsymbol{\Psi}_n \rvert$ | $\eta^* = 0$ (unconditional) | `MAISO33.maisO33_threshold_eq_zero` |
| Sequential Variant (A) | $\mathbf{S} \times \Sigma_{\le n}$ | $\eta \lvert \mathbf{S} \times \Sigma_{\le n} \rvert$ | Empty (even $\eta = 0$ fails) | `MAISO33.maisO33_seqOnly_impossible_zero_corruption` |
| Sequential Variant (B) | $\mathbf{S} \times \boldsymbol{\Psi}_n$ | $\eta \lvert \mathbf{S} \times \Sigma_{\le n} \rvert$ | All $\eta \in [0, 1]$ tolerable | `MAISO33.maisO33_seqBudget_tolerable` |

## Verified Lean Endpoints (`PersistentCorruption.lean`)

Zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only:

- **Exact trajectory semantics and residual automaton (§1–§3):** `satCompInf_iff_exists_satFin`, `prob_step`, `optVal_bellman`.
- **Unconditional positive endpoint at $\eta = 0$ (§5, from-scratch formalization of [RABE25] Theorem 1):** `rabe_cantelli_error`, `bounded_agent_rabe_response`, `maisO33_zero_tolerable`.
- **Exact $\delta = 0$ optimal policy existence on finite cMPs (§6):** `exists_bellman_exit`, `exists_peeled_policy`, `exists_exact_optimal_policy`.
- **Unconditional negative resolution for all $\eta > 0$ (§6):** `exact_optimal_hamming_exp_small`, `maisO33_not_general_tolerable_pos`, `maisO33_not_tolerable_pos`, `maisO33_threshold_eq_zero`.
- **Sequential-goals sign-invariance and zero-corruption impossibility (§7):** `seqUnivPolicy_optimal`, `maisO33_seqOnly_impossible_zero_corruption`.
- **Random self-reducibility under sequential-goal corruption budget (§8):** `card_seqGoalLe_eq_mul_imposs`, `card_impossSet_ge`, `bounded_agent_padded_rabe_response`, `maisO33_seqBudget_tolerable`.

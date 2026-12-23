# MAIS-O2 — Sampled Causal Tomography

Bounds and a finite-game characterization for [MAIS-O2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O2.md) ([MAIS-A2, Problem 4.5](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex#L290)).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Contents

- `PROOF_NOTE.md`: exact randomized floor, tangent law, noisy switching bounds, and a class-wide upper bound for mean excess. Four models on a box of two independent roots give a matching stochastic lower bound there. The general two-point converse (18) bounds total risk. Section 5 gives a finite-game limit for each query budget.
- `CausalTomography.lean`: 24 named component results including the diagonal loss decomposition and hidden-sign inequality. The adaptive statistical arguments are in the note.
- `verify_o2.py`: Python verification script checking the corruption exponents and $1+1/d$ high-noise ratio, the multi-mask tangent formula against exact compatibility LPs on a masked two-variable diagram ($O\to H$), the multi-observation online projection estimator against an adversarial regret-$\delta$ policy, and a Monte Carlo check on $\mathcal{M}_2(0.1)$.

## Replay instructions

1. **Lean 4.33.0** (from any Lean 4.33.0 project with Mathlib v4.33.0):
   ```sh
   lake env lean --trust=0 CausalTomography.lean
   ```
2. **Python checks** (requires `numpy` and `scipy`):
   ```sh
   python3 -B verify_o2.py
   ```

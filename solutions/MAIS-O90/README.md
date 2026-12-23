# MAIS-O90 (Problem 7.3) — Finite-width limit and kernel SVM

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

- `PROOF_NOTE.md`: Mathematical solution of both clauses of MAIS-O90 (MAIS-A8, Problem 7.3):
  1. Finite-width zero-diversity NTK limit `lim_{m→∞} liminf_{k→∞} q_0^{ntk}(k; m, L, η) = 1` for all `L ≥ 1, m ≥ 1, η > 0` via pointwise neuronwise monotonicity, unconditional residual divergence, and exact positive-orthant probability `1 - (15/16)^m` (acknowledging Issue #28 on MAIS-O86 for the `ε = 0` display).
  2. Positive-diversity two-layer ReLU NTK kernel SVM verdict upgraded from "small `L`" to **all** `L ≥ 4` and **all** `ε ∈ (0, 1]`: `f_*(1, p, 0) < -p/8` for all real `p ≥ 2` (in particular at the mid-line probe `p* = ⌈L/2⌉ ≥ 2`) and `f_*(1, 1, 0) < 0`, plus the fixed-kernel logistic flow corollary from arbitrary finite initial values.
- `MAIS_O90.lean`: Lean 4.33.0 + Mathlib proofs of trajectory lemmas, Gaussian orthant probability, scalar bounds and the conditional Hilbert-space optimizer result (including exact machine-checked rational enclosures for `D(0) < 6`, `D(1/2) < 6`, and `J < 85`, standard axioms). The proof note derives the kernel representation, lift, witness identification and probabilistic limit.
- `verify_o90.py`: Zero-dependency Python exact rational-interval verifier (`fractions.Fraction`).

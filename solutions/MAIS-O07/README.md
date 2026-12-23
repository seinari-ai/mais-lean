# MAIS-O7 ("Opposing staircases") Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle provides a full-strength resolution of **MAIS-O7** (`MAIS-A7`, Conjecture 3.10 and the open saddle-invariant formulation question).

## Contents

- `PROOF_NOTE.md`: Complete mathematical resolution of MAIS-O7 across all three dimensions of the problem:
  1. **Unconditional zeta-pole refutation of Conjecture 3.10** directly under MAIS-A7 Definition 2.1 (`Z(z; w*, δ) = ∫_{B_δ(w*)} |L(w) - L(w*)|^z dw`), closing the `A7-ZETA-BRIDGE` gap left open by prior band-volume-only submissions and formalizations (Issue #5, Issue #12, Formalization Atlas, `nfeld/mais-o77-lean`).
  2. **Universal saddle-rung structure & complete parameter trichotomy** over all `(M, N, H, r)` with `1 ≤ r ≤ min(M, N)` and `H > r`: exact zero critical fiber on `ℋ_k^⊥`, exact Hessian block signature `(H + k, H - k)` and total Morse index `(r - k)(H - k)`, universal two-sided collapse `(λ(w), m(w)) = (1, 1)` on every nonterminal rung `0 ≤ k < r`, and the exact trichotomy classifying every `(M, N, H, r)` into strict reversal (`r = 1, M = N = 1`), flat/tie failure (`r ≥ 2` or `r = 1, {M, N} = {1, 2}`), or single-step literal satisfaction (`r = 1, MN ≥ 3`).
  3. **Constructive resolution of the right saddle invariant**: unified variational identity for the Aoyagi–Watanabe invariant, proof that the hyperbolic-reduced (Gromoll–Meyer residual) invariant `λ^{GM}_k = λ^{AW}(M - (r - k), N - (r - k), H, k)` uses zero by convention at `k = 0, min(M,N) = r` (the identically zero residual has no pole), and satisfies the universal strict opposing staircase `λ^{GM}_{k+1} - λ^{GM}_k ≥ (max(M - r, N - r) + 2k + 1)/2 ≥ k + 1/2 ≥ 1/2` for all `(M, N, H, r)` with sharp equality at `M = N = r, H ≥ 2r`, together with exact refutations of the center-stable RLCT, target-truncated AW, and Lau et al. tempered-posterior estimator at saddles.
- `OpposingStaircasesO7.lean`: Lean 4.33.0 (`lake env lean --trust=0`) checks the scalar zeta counterexample, matrix identities and combinatorial theorems; the general trichotomy uses the saddle-collapse hypothesis (zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_o7.py`: Independent numerical and algebraic verification script comparing origin quadrature with a truncated series at `C_0` and a density-based residue with crossing-slice quadrature at `C_1`. It also checks sampled block signatures and Morse indices, variational AW identity, parameter trichotomy, hyperbolic-reduced staircase, and 4D Lau et al. tempered-posterior estimator behavior at `C_0` vs. `C_1`.

## Verification

- **Lean 4.33.0:** `lake env lean --trust=0 OpposingStaircasesO7.lean` (zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Numerical & combinatorial cross-check:** `python3 verify_o7.py` (all 5 test suites pass).

# MAIS-O39 · Verification Guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle resolves all three parts of **MAIS-O39** (Problem 4.9 of MAIS-A3: attainment of $G_\lambda$, recovery under the Conjecture 4.4 / `MAIS-O36` regime, and creation of a live $(\varepsilon, \delta)$-merge absent from exact coding $\mathcal{M}_F$).

## Files

- `PROOF_NOTE.md`: Complete self-contained proofs of Theorems 1–4 and Corollary 4.1 (attainment dichotomy, compactly supported $\nu = \mathrm{Unif}[1, 2]$ non-attainment with $O(r^{-2})$ excess, sharpened $(d+1)\times$ simplex-block refutation of Part 1 with $\Omega(\sqrt{n})$ blowup for all $d \ge 4$, and explicit finite-$\lambda$ ($\lambda \in (0, 10^{-8}]$) 5D non-degenerate bisector merge with positive-noise stability).
- `MAIS_O39.lean`: Machine-checked Lean 4.33.0 formalization covering the core algebraic, geometric, and explicit finite-$\lambda$ theorems across all three pillars. Step C assumes the encoder cost bound. The note derives attainment and passes from minimizing sequences to dictionaries.
- `verify.py`: Independent symbolic (SymPy) and numerical (2D quadrature, parameter sweep, and two-feature plane distance) checks.

## Reproduction

### Lean 4.33.0 (`--trust=0`)

Requires Lean 4.33.0 and Mathlib `v4.33.0`:

```sh
lake env lean --trust=0 MAIS_O39.lean
```

All core theorems pass with zero proof holes, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

- **Pillar 1 (Attainment and $\mathrm{Unif}[1, 2]$ Non-Attainment):**
  - `MaisO39.softThreshold_isMin`, `MaisO39.softThreshold_value`
  - `MaisO39.pos_lambda_dual_bound`, `MaisO39.radial_rho_lower_bound`, `MaisO39.radial_gap_half`
  - `MaisO39.naV_norm`, `MaisO39.nonatt_outside_ball_margin`, `MaisO39.nonatt_inside_ball_inactive`, `MaisO39.nonatt_finite_encoder_impossible`
- **Pillar 2 (Part 1 — Sharpened Simplex-Block Refutation):**
  - `MaisO39.simplex_kernel_decomp`, `MaisO39.simplex_relu_antipodal_sum`, `MaisO39.simplex_relu_solo_lower_bound`
  - `MaisO39.part1_strict_gap_all_d_ge_4`, `MaisO39.part1_conj44_admissible`
- **Pillar 3 (Part 2 — Explicit Finite-$\lambda$ 5D Non-Degenerate Bisector Merge):**
  - `MaisO39.pos_lambda_axis_coarse`, `MaisO39.pos_lambda_axis_rigid`
  - `MaisO39.fiveD_phi_ub`, `MaisO39.fiveD_merge_ub`
  - `MaisO39.fiveD_stepA_axis_pin`, `MaisO39.fiveD_stepB_exact_no_merge`, `MaisO39.fiveD_stepC_amortized_live_merge`

### Python symbolic and numerical checks

Requires Python 3 and `sympy`:

```sh
python3 verify.py
```

Exits with code 0 in under 1 second.

# MAIS-O63 — Learning coefficients of modular addition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read [the proof note](PROOF_NOTE.md). `MAIS_O63.lean` uses Lean 4.33.0 and Mathlib v4.33.0, and `verify_o63.py` checks the accompanying finite algebraic and modular certificates (Python 3, NumPy, SymPy). Run:

```sh
lake env lean --trust=0 MAIS_O63.lean
python3 verify_o63.py
```

## Verified Lean endpoints (`MAIS_O63.lean`)

All 83 theorems and lemmas (81 public declarations audited via `#print axioms` plus 2 private helper lemmas) compile with zero `sorry`, zero `admit`, zero `native_decide`, zero warnings, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only:

- **Minimal-width Fourier Jacobian & nonlinear invariance families (Theorem 1):** `M_cos_piv_inv`, `M_sin_piv_inv`, `M_cos_res_piv_inv`, `M_sin_res_piv_inv`, `hyperbolic_boost_cos`, `phase_mix_identity`, `resonant_cos_two`.
- **Self-contained `H_min(p) ≥ (3p - 1)/2`, covering, Hessian nondegeneracy, Lebesgue singular integrals, & global plateau (Theorem 2):** `exactFit_covers`, `exactFit_feature_finrank_ge`, `component_cols_ge_three_c`, `sum_component_cols_ge`, `feature_finrank_ge_of_const_in_ker_mix`, `hmin_three_half_p_ge`, `quadForm_not_rank_one_of_perp_covered`, `global_plateau_blocks`, `fourier_plateau_blocks`, `sharpened_plateau_blocks`, `lintegral_affine_rpow_neg_le`, `lintegral_hyperbolic_plane_le`, `lintegral_elliptic_radial_le`, `rlct_ge_and_mult_one_of_upper_bound`, `global_plateau_min_and_mult_set`.
- **Intermediate-width submersion, sub-linear bending, & exact `(5, 10)` resolution (Theorems 3 & 3B):** `full_submersion_width_eq`, `s_star_ge_d_sub`, `ramp_le_ceiling`, `submersion_beats_ramp`, `p5_coker4_and_dc_u1u7_annihilate`, `p5_H10_cartier36_inv`, `p5_H10_discrepancy_ratio`, `p5_H10_exact_rlct_and_mult`.
- **Exact `(3, 5)` multiplicity-2 witness, shifted-Morse uniformity, plateau refutation, & self-contained `W*_bal` sub-Fourier witness (Theorem 4):** `w4_p3_exact_fit`, `w4_p3_norm_sq_lt_wF`, `B0_w4_left_null`, `B0_w4_piv_inv`, `Jce_w4_piv_inv`, `w4_p3_Q_signature_2_2`, `morse_shifted_slice_upper`, `morse_shifted_slice_lower`, `lintegral_mult2_product_lower`, `lintegral_mult2_radial_upper`, `p3_H5_refutes_plateau_answer`, `sub_fourier_from_width_deficit`, `sub_fourier_from_width_deficit_ball`, `p5_width8_exact_fit`, `p5_width8_norm_sq_exact`, `p5_width8_norm_lt_R5`, `p5_width8_beats_fourier_and_U`.
- **Self-contained finite sign-and-determinant chamber formula, `(3, 5)` 26-length specialization, open-threshold jump at `R_p`, & exact ball formula on `[R_p, ∞)` (Theorem 5):** `Q_tr_ge_coord_sq`, `chamber_face`, `chamber_threshold_count`, `chamber_tie_count`, `p3_H5_chamber_params`, `ncPair_mult_pos`, `nonnegative_finset_sum_asymptotic`, `finite_image_of_finite_incidence`, `stratumActive_iff_exists_ball`, `exact_ball_formula_from_thresholds`, `active_strata_constant_between_thresholds`, `open_threshold_at_Rp_causes_jump`, `finite_image_ball_stabilization_full`.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#22](https://github.com/Math-for-AI-Safety/MAIS/issues/22) (`@iris-garvy`, 2026-08-19): MAIS-O63 Part a (progress).

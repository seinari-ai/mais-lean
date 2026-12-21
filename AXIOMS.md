# Axiom check

Every module is compiled with Lean v4.33.0 against Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`
(`lake build` from a clean `.lake/build`, then `lake env lean` on a file importing the module followed by
`#print axioms`). No module contains `sorry`, `admit`, `native_decide` or an `axiom` declaration.

## MAIS-O88

`MAIS/O88/CoinSign.lean` compiled with Lean v4.33.0 against Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`
(`lake env lean`, plus `#print axioms` appended): 0 errors, 0 warnings, 0 `sorry`.

```
'MAIS.CoinSign.ret_mono_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.ret_anti_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.deriv_nonneg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.deriv_nonpos_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.deriv_mul_disp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.step_coin_minus_player' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.ret_le_floor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.CoinSign.ret_le_floor_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Issue #18

`MAIS/Issue18/LatentWitness.lean`: 0 errors, 0 warnings, 0 `sorry`, no `native_decide` (the integer comparisons
are checked by `decide` in the kernel).

```
'LatentWitness.five_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'LatentWitness.refute' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## MAIS-O62

`MAIS/O62/*.lean` (all ten modules, built through `MAIS/O62/O62LowerBound2.lean`): 0 errors, 0 `sorry`, no
`native_decide`. The build reports 19 linter warnings (unused variables or simp arguments, unused section
variables, `haveI` → `have` style suggestions, one unused `norm_num`); none affects the statements.

```
'MAIS.O62LowerBound2.no_fit_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.no_fit_general_exactFitP' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.hmin_ge_three_halves_plus_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.not_fits_nine_fourteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.hmin_nine_ge_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.not_fits_seven_eleven' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62LowerBound2.hmin_nine_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fitsConst_combine_coprime' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fitsConst_saving_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_three_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_five_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_nine_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_fifteen_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_fifteen_twentyseven' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.not_exactWidth_two_p_minus_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62Upper.fits_105_of_fitsConst_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.TriStructGen.L0_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.TriStructGen.Z2split_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.TriStructGen.LH_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.LemmaSGen.lemmaS_allGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.LemmaSGen.lemmaS_good' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.FitTools.tcl' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.FitTools.iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.LowerBound.no_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O62.Width8Sqrt5.exists_exact_fit_width8_sqrt5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Natural latents: binary lower bound

`MAIS/Latents/LatentBinaryLower.lean`: 0 errors, 0 warnings, 0 `sorry`, no `native_decide`.

```
'MAIS.LatentBinaryLower.witness_ratio_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.LatentBinaryLower.binary_lower_bound_18176' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.LatentBinaryLower.sumBound_false_18176' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## MAIS-O35

`MAIS/O35/O35Exponent.lean`, `MAIS/O35/O35Scheduler.lean`, `MAIS/O35/RegretConstant.lean`: 0 errors, 0 warnings,
0 `sorry`, no `native_decide`.

```
'MAIS.O35.variational_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_eq_at_tilt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.fair_average' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.fairPow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_lt_shannon' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_one_lt_half_chernoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.E0_third_lt_half_chernoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.timeshare_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.scheduler_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.scheduler_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.RegretConstant.affine_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.RegretConstant.attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O35.RegretConstant.inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## MAIS-O90

`MAIS/O90/NTKProbe.lean` and `MAIS/O90/KernelSVMAllL.lean`: 0 errors, 0 warnings,
0 `sorry`, no `native_decide`. Lean v4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
The output below covers all 52 named theorems and lemmas in the two modules. See the
[proof note](O90/PROOF_NOTE.md) for the division between Lean and paper proofs.

```
'MAIS.O90.NTKProbe.relu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.relu_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.le_relu' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.drelu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.drelu_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.resid_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.dot_stepWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.neuron_probe_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.probe_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.probe_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.neuron_contrib_ge_init' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.nrm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.N_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.Xb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.row_le_Xb' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.abs_dot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.abs_relu_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.abs_relu_dot_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.nrm_stepWith_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.N_stepWith_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.net_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.N_traj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.S_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.anchored_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.dot_ge_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.anchored_a_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.probe_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.logistic_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.coin_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.dot_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.relu_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.drelu_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.netStd_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.scale_stepWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.ntk_eq_std' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.NTKProbe.coin_minus_player_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.trainX_dot_probeX_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.dot3_add_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntk_probe_contrib_nondecreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntk_positive_orthant_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntk_residual_sum_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.gaussianReal_Ioi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntk_positive_orthant_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.dual_sign_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.separator_margin_and_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ray_second_deriv_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.arctan_half_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.arctan_taylor_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.arccos_eq_two_arctan_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntkK_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.ntk_endpoint_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
'MAIS.O90.KernelSVMAllL.svm_unseen_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
```

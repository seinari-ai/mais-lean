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

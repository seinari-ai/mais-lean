# MAIS Lean: MAIS-O88 sign structure

Lean 4 / Mathlib formalization accompanying the partial-progress post for
[MAIS-O88](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O88.md)
([MAIS-A8, Problem 6.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex)),
posted as [issue #89](https://github.com/Math-for-AI-Safety/MAIS/issues/89).

## What MAIS-O88 asks

Exact policy-gradient ascent on the coin line `{0,…,L}` with a two-layer ReLU policy of width `m`,
random Gaussian initialisation, fixed step `η`, stopped at the first step where the return is at
least `1 − δ`: how does the probability of reaching that stopping rule (and of doing so with the
wrong probe sign) depend on the diversity `ε`? See the problem statement for the precise model.

## What `MAIS/O88/CoinSign.lean` proves

For every length `L`, diversity `0 ≤ ε ≤ 1`, step `η ≥ 0` and width `m`:

- `ret_mono_left`: the return is monotone in each logit at a state left of its coin.
- `ret_anti_right`: the return is antitone in each logit at a state right of its coin.
- `deriv_nonneg_left`, `deriv_nonpos_right`: hence the logit derivatives used by the exact
  gradient step have the sign of `c − p`.
- `deriv_mul_disp_nonneg`: the derivative times the displacement has a fixed sign.
- `step_coin_minus_player`: in every exact policy-gradient step, the "coin minus player" hidden
  weight `w (j,3) − w (j,2)` of each unit moves in the direction of that unit's readout sign.
- `ret_le_floor_pos`, `ret_le_floor_neg`: failure floors. If all logits right (resp. left) of
  their coin have the stated sign, the return is at most that of the policy that is perfect on one
  side of the coin and fair on the other.

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.md`); there
is no `sorry`.

## Build

```
lake exe cache get
lake build
```

Lean `v4.33.0` (`lean-toolchain`); Mathlib pinned to commit
`db584cd6d46c92f209a44c0f1c829460d327499d` (the `v4.33.0`-era Mathlib, tag `master-2026-08-10`).

## Provenance

Prepared with AI assistance (Talya Klinger and collaborators); all proofs are machine-checked.

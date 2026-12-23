# MAIS-O54 · verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` proves the two-sided rates (1), (2), the strict inequality (3), and the unequal-pair assertion for every finite nonabelian group. The clock bound (1) also holds for abelian groups of order at least two. The proof distinguishes the uniform-in-time width limit from the existence question for an individual fixed width.

Use Lean 4.33.0 with mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`:

```sh
lake env lean --trust=0 Clock.lean
```

The 14 axiom reports list `propext`, `Classical.choice`, and `Quot.sound`.

- `large_decay`, `escape_deadline`: the two differential comparison steps after (6).
- `variance_budget`, `log_window`, `budget_to_window`, `suffix_control`: the contraction inequality (10), integrated finite-window selection and the simultaneous suffix estimate (12).
- `band_barrier`, `stability_exponent`, `mesh_exponents`: the regular-band, perturbation and Gaussian grid exponent comparisons in Sections 4–5.
- `strict_ratio`, `pole_gain`: the last implications of the Beta comparison and conditional second-order calculation.
- `cubic_tail`, `small_window`, `tube_contradiction`: companion comparison results for the full radius, fixed interval and fixed mass constant.

The manuscript supplies the model-specific hypotheses, shooting construction, probability and density arguments. The Lean checks cover the comparisons above.

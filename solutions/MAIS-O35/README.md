# MAIS-O35 · Recovering two-variable causal tables from sampled decisions

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof and bounds](PROOF_NOTE.md) for [the question](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md).

- **All compact targets:** matching finite bounds to any prescribed risk precision, an exact threshold test including attainment, a closed packing law above the regret scale and an exact infinite-budget floor.
- **Regular targets of dimension 1, 2 or 3:** sharp leading search cost, even with unknown graph. Independent flips cost more than inverse capacity under expected error.
- **Fine resolution:** a three-parameter example has exact floor $7\delta/[4(1+\delta)^2]$ and quadratic sample cost in the ratio of regret to excess error, down to every positive excess. A disconnected example explains why a single formula in the radius cannot work on arbitrary compact sets.

`Recovery.lean` contains 57 named lemmas and theorems. Run with Lean and Mathlib 4.33.0:

```sh
lake env lean --trust=0 Recovery.lean
```

The namespace is `CausalSearch`. The main formal results are `finite_game_iff`, `mesh_law`, `share_iff`, `Plan.test_bound`, `four_bound`, `band_pair` and `Radial.box_lower`. The note identifies which steps these verify and gives the analytic proofs.

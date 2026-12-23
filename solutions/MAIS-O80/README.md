# MAIS-O80 · Is leap determined by singularity data?

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**No.** For every fixed nonpolynomial real-analytic activation, two targets at the same dimension and width have identical singularity lists and different leaps. The examples use the one-set chain permitted in MAIS-A7, Problem 3.14. Their limiting paths stay at initialization.

[Proof note](PROOF_NOTE.md) gives the counterexamples and computes the full list for nonzero, centered, exactly representable targets when the width is at least two and the dimension is at least $r+2$, where $r$ is the first positive order with $\sigma^{(r)}(0)\ne0$. The proof conditions on all but two output coefficients, then bounds the inverse area of the two feature columns by conditioning on a pivot coordinate.

[Lean source](LeapSingularityO80.lean) checks the product inverse-moment estimate (2) from scalar tail bounds, the Gram and pivot inequalities, the two-variable square completion, the radial interval bound, uniqueness under a power-log asymptotic, the Walsh sum identity and the two ordering calculations. The proof note supplies the activation estimate (1), the conditional application of (2), changes of variables, the local lower bound, spectrum, flow limit and the nonvanishing of the Walsh coefficients.

## Replay

Place the Lean file in the root of a Lean 4.33.0 project with Mathlib v4.33.0 built and run:

```sh
lake env lean --trust=0 LeapSingularityO80.lean
```

Each of the nine `#print axioms` commands reports `propext`, `Classical.choice` and `Quot.sound`.

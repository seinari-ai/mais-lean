# MAIS-O55 — Reading and replay guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) · MAIS-A5, Problem 5.5

* **Part (a), §2:** an open all-active set refutes eventual purity or inactivity.
* **Part (b), §§3–5:** the scores converge, including when logits vanish. For each assignment exclude the positive atoms of its two limiting scores. At every other sufficiently small fixed threshold all four masses are positive.
* **Four probabilities, §7:** (14)–(16) use finite sums and ordered limits. They give the quadratic law and the set of ReLU laws attainable by assignments regular at the chosen threshold. Equation (17) handles a specified measurable assignment. Theorem 12 distinguishes paths at a single seed; it leaves open whether two assignments yield distinct Gaussian laws.

## Replay

With Lean 4.33.0 and matching Mathlib, run from the Lake project root, setting `solution` to this directory's absolute path:

```sh
for file in "$solution"/MAIS_O55*.lean; do
    lake env lean --trust=0 -R "$solution" "$file" || exit 1
done
python3 "$solution/verify_o55.py"
```

The Python script uses NumPy and SymPy. Run with assertions enabled. The proof of the law is in the note. The files below check finite parts of the argument and supplementary examples.

| Lean source | Scope |
|---|---|
| `MAIS_O55.lean` | Group table, character expansion, additive orthogonality, one-neuron ReLU bound |
| `MAIS_O55_Collapse.lean` | Softmax inequalities, radial exclusion of silent critical points, large-decay quadratic criterion |
| `MAIS_O55_Attractors.lean` | Golden-ratio example: scores, impurity, tie signs, coordinate equations and restricted quadratic bound |
| `MAIS_O55_Witnesses.lean` | Sign and standard vectors, detector and coset identities, quadratic witnesses and covariance action |
| `MAIS_O55_Closure.lean` | Order-two and identity subgroup scores and tie signs, order-two restricted form, chamber cut, formal balance obstruction and sign-branch forces |

Replay: five files, 3,118 lines, zero errors or warnings. The dependency audit covered 259 named declarations including 125 theorems and lemmas; the union was `propext`, `Classical.choice`, `Quot.sound`.

## Script outputs

The exact checks enumerate 14 joint four-gate patterns, verify the common slopes and scores for subgroup indices 2, 3 and 6, and compute the golden-ratio example. Its rounded scores are 0.19513673 and 0.03726780 with a 50/50 centered energy split.

The following diagnostics illustrate other distributions. The covariance calculation gives eigenvalues 4, 16 and 172 with multiplicities 25, 10 and 1. The Gaussian illustration takes 200,000 draws with seed 0, using two independent squared standard normals divided by their sum plus independent chi-square terms with degrees 123, 50 and 5 weighted by 1, 4 and 43. Thresholds apply to the square roots of the ratios.

| Threshold | Empty | Sign | Standard | Both |
|---:|---:|---:|---:|---:|
| 0.005 | 0.00869 | 0.08238 | 0.08296 | 0.82598 |
| 0.010 | 0.03275 | 0.14764 | 0.14803 | 0.67158 |
| 0.020 | 0.12641 | 0.22637 | 0.22642 | 0.42079 |
| 0.050 | 0.55942 | 0.18621 | 0.18626 | 0.06811 |

The one-neuron spherical ascent illustration takes 2,500 steps of size 0.06 from each of 2,000 starts, seed 42. The final scalar score bins near the sign value, between the two reference values, near the golden-ratio value and below 0.0001 have fractions 0.2075, 0.7730, 0.0090 and 0.0025. The other 16 starts fall outside those bins. These are finite-step scores. The fixed-tuple law formulas use neither simulation.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#66](https://github.com/Math-for-AI-Safety/MAIS/issues/66) (`@nuodeng33`, 2026-12-10): MAIS-O55: an active mixed shrinking basin and the support of the quadratic law (progress).

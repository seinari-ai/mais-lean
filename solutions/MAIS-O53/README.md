# MAIS-O53 · Multiplicities under quadratic gradient flow

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Conjecture 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O53.md) is false. The all-time multiplicity profile is the initialization beta tail. It varies strictly with tolerance, and its total mass is below one for each tolerance in $(0,1/2)$. For example, for $S_3$ at tolerance $1/4$, the limiting fractions are 0.000635 sign, 0.690448 standard, and 0.308917 mixed or dead.

## Proof

[PROOF_NOTE.md](PROOF_NOTE.md) gives the mathematical argument, with attribution to the earlier disproof and conditional census in MAIS issues 43 and 44.

- §§1–2 state the rates, explain the order of limits and derive the exact residual-time dynamics.
- §§3–5 prove that the scaled integrated wrong-label probability has order $1/\sqrt{\log m}$ with probability tending to one. The proof constructs an escaping solution for a time-dependent control and counts nearby initial points by a single grid valid for all controls.
- §6 transports the Gaussian density and bounds the sample error over every time, class and tolerance. The maximum error has order $1/\log m$ with probability tending to one. The upper bound suffices for the disproof.
- §7 derives finite-clock and neuron-level consequences. The existence of the purity-count limit at every fixed width is open here.

## Lean

[MAIS_O53.lean](MAIS_O53.lean) uses Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. Run from a Lake workspace with this Mathlib build, setting `bundle` to the directory containing this guide:

```sh
lake env lean --trust=0 "$bundle/MAIS_O53.lean"
```

The file prints the dependencies of all 34 theorems. The replay produced zero errors and zero warnings; all reports list `propext`, `Classical.choice` and `Quot.sound`.

The formal scope includes the cubic speed bound, reciprocal-radius and margin inequalities, conservation identities, the width-one loss bound, variance and interval-selection inequalities, shooting exponents, the cell discrepancy inequality and strict increase of the beta tail. `terminal_law` transfers an all-time probability bound to any almost sure inner limits. `refutation_conjecture_5_3` takes two all-time beta laws as inputs and rules out a common constant iterated limit. The derivation of these input laws from the trained network, including the fixed-point construction, concentration and density expansion, is in the manuscript.

## Numerical checks

With NumPy and SciPy installed, run from this directory:

```sh
python3 -B verify_o53.py
```

The script checks conservation along finite RK4 runs, 500 width-one losses per group and the Gaussian Gram row sums on $S_3$ and $Q_8$. It compares 100,000 initial $S_3$ neurons with three beta predictions. The asymptotic bounds come from the proof.

# MAIS-O47: Uniqueness of ReLU toy-model minimizers

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives both answers to MAIS-A4, Problem 5.7. For $m=5,n=2$, the regular pentagon is the unique orbit for $1-10^{-10}<S<1$. For $m=2,n=1$, regularization creates identifiability at $S=0$ and at an interior crossing in $(.29359630,.29359631)$.

## Lean checks

In a Lean 4.33.0 project with Mathlib at the matching release, run:

```bash
lake env lean --trust=0 MAIS_O47.lean
```

The file prints dependencies for four results in `MAISO47`:

- `strong_reg_identifiable`: Theorem 2A, universal identifiability for $m\ge n$, $0\le S<1$ and $\lambda>v(S)$.
- `part2_witness_zero`: Theorem 2B, `Identifiable 2 1 0 (1/6) ∧ ¬ Identifiable 2 1 0 0`.
- `active_chamber_row_integral`: the two-uniform row formula used in Theorem 2C.
- `part1_slice_orthogonality`: the rotation minimum condition used in Theorem 1.

The transitive axioms are `propext`, `Classical.choice`, `Quot.sound`. The global pentagon and interior crossing proofs combine the mathematical arguments in the note with the interval checks below.

## Interval checks

Use Python 3 with NumPy and mpmath, IEEE binary64 and gradual underflow. Run with assertions enabled:

```bash
python3 -B -u verify_o47.py
```

`[P1.1]`–`[P1.5]` check the scalar and angular bounds, the derivative estimates for low-sublevel confinement, the slice Hessian and the comparison loss. The squared capture radius is below $4.01\cdot10^{-7}$ against $4.9\cdot10^{-7}$ available. `[P2.1]`–`[P2.4]` check three stationary branches, the crossing, and the two stages of global exclusion for both penalties. The final line reports the elapsed time.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#37](https://github.com/Math-for-AI-Safety/MAIS/issues/37) (`@ChengXinbu`, 2026-09-19): MAIS-O47, part (2): an elementary candidate solution via strong regularization (candidate-solution). Theorems 2A and 2B here overlap #37's strong-regularization theorem and S = 0, λ = 1/6 witness (same bound, column-shortening step, involution, witness W = (3/5, 4/5), b = (2/25, -3/50), and gain 369/40960000); see also @MaxwellCalkin's 2026-12-01 Lean check on #37 ([`O47TwoOrbits.lean`](https://github.com/MaxwellCalkin/ai-safety-formalization-atlas/blob/20bf7c2faabfb50c83db23efe1268ab0ac3c4643/AISafetyAtlas/Examples/Conjectures/MAIS/O47TwoOrbits.lean)), which also proves attainment of the unregularized minimum in Lean.
- [Math-for-AI-Safety/MAIS#52](https://github.com/Math-for-AI-Safety/MAIS/issues/52) (`@MaxwellCalkin`, 2026-12-07): MAIS-O47, part (2): scope question on whether S ∈ (0, 1) and task loss below (m - n) v(S) are intended (discussion). Theorem 2C here addresses part (2) under every reading raised in #52, at an interior S_* ∈ (0.29359630, 0.29359631) and λ = 1/1000 with strict superposition below v(S_*) and a nonempty unregularized argmin.
- [Math-for-AI-Safety/MAIS#33](https://github.com/Math-for-AI-Safety/MAIS/issues/33) (`@26david26`, 2026-09-08): MAIS-O40: earlier candidate regular-pentagon theorem for sufficiently small activation probability (candidate-solution; relevant to part (1)).

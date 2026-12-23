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

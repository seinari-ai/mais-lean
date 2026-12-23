# MAIS-O59 · Verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` proves the stationary classification and instability on the unit sphere, constructs a positive-probability box excluding simultaneous purity, proves directional convergence using a published spherical-length theorem, and gives the probability by an exact iterated series. Equation (10) sums in the displayed order. The rate of convergence to the atom and a decimal value are unknown.

Use Lean 4.33.0 with mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d`. In a mathlib project, run:

```sh
lake env lean --trust=0 Frequency.lean
lake env lean --trust=0 Law.lean
```

- `Frequency.lean` checks 11 lemmas: the complete integer margin table, sharp minimum, squared norm, box constants, the differential inequality for normalized margin, and six real estimates used in the common- and distinct-frequency exclusions.
- `Law.lean` checks 10 lemmas: extraction of a zero atom, the positive-energy correction, the geometric and telescoping identities, summability with quadrature errors, two identities of the polynomial change of variables, and the scalar recurrence step.

Each lemma has an axiom report. Their union is `propext`, `Classical.choice`, `Quot.sound`. The harmonic expansions, gradient and stability arguments, analytic continuation, interval rule, probability arguments, and application of the angular-length theorem are paper proofs in the note.

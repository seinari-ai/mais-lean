# MAIS-O41 · verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives the complete argument. It covers the faces, all minimizers, exact tolerance and support cuts in the variable solo probability, and two discontinuity certificates. It cites issue 15 for the four-family reduction and worked slice.

Use Lean 4.33.0 and mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`:

```sh
lake env lean --trust=0 Phase.lean
```

The 10 axiom reports list `propext`, `Classical.choice`, and `Quot.sound`.

- `merge_strength` checks the two coefficient inequalities behind (2).
- `activation_identity`, `late_bracket`, `late_exclusion` and `cross_sign` check the trigonometric identities and sign comparisons in Sections 4.1–4.2.
- `slope_order`, `no_return` and `recovery_cut` check the affine comparison, exclusion of an earlier inward move given (7), and individual ratio cuts in (9).
- `jump_bounds` and `support_gap` certify the rational enclosures and the strict objective gap from the tangent bound in Section 6.

The manuscript proves localization, the calculus and code hypotheses, and the phase and root-selection theorems. The Lean file covers the specific lemmas above.

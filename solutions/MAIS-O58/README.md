# MAIS-O58 · verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read `PROOF_NOTE.md` for the proof. In a Lean 4.33.0 project with mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d` run:

```sh
lake env lean --trust=0 PairGap.lean
```

The four printed declarations check the residue counts, the moment gap 1536, the coefficient gap $6(p-5)(p-3)$, and the transfer from the two asymptotic limits and analyticity to almost-everywhere inequality. The ODE, Fourier normalization, Gaussian pairing, small-product asymptotics and analytic dependence of the Gaussian integral are proved in the note. The axiom reports use `propext`, `Quot.sound`, and `Classical.choice`.

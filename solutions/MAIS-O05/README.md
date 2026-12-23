# MAIS-O5: Representation selection in group multiplication

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) · [Lean companion](MAIS_O05.lean) · [Finite checks](verify_o05.py)

For each finite group, positive width, decay and initialization scale, and either activation:

- **(a)** Every trajectory has limiting spectral weights. The key-set law converges outside a countable set of cutoffs for each fixed measurable trajectory selection. Sections 3–4 cover arbitrary ReLU switches, cancellations and resonant decay.
- **(b)** For almost every sufficiently small positive cutoff, the limiting law is a point mass exactly for the trivial group. Section 5 constructs all square-activation subsets and ReLU basins indexed by proper subgroups, including eight nonempty sets on $S_5$.
- **(c)** For $G=\mathrm{SL}_2(\mathbb F_{32})$, activation $x^2$, width one, $\lambda=\tau=1$ and $\varepsilon=1/200$, the law is $\delta_\emptyset$ at every time and in the limit. Section 6 also gives a two-activation example over $\mathbb F_{256}$.

Section 7 gives sufficient decay bounds and an iterated Gaussian limit. The proof note credits the earlier selection-law result and distinguishes the finite law from the large-width limit.

## Reproduction

In a Lean 4.33.0 project with Mathlib v4.33.0:

```sh
lake env lean --trust=0 MAIS_O05.lean
```

The file prints the transitive axiom dependencies of 27 named theorems. The replay and the dependency audit of all 50 local theorems and lemmas and 15 definitions used the standard axioms `propext`, `Classical.choice`, `Quot.sound`, with zero warnings and zero proof holes. The Lean scope covers algebraic identities, inequalities and finite-dimensional calculations. The trajectory and probabilistic proofs are in the note.

With Python 3.8+ and NumPy:

```sh
python3 -B verify_o05.py
```

The script checks inverse conjugacy for all 504 elements of $\mathrm{SL}_2(\mathbb F_8)$, the $S_5$ character and subgroup calculations, and all three stationarity blocks at the subgroup directions. It also reports 200,000 samples of the $S_3$ Gaussian limit and five finite-width forward Euler runs.

# MAIS-O84: Crossover time and survival at a finite horizon

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` answers MAIS-A8 Problems 5.7 and 7.2. Theorem 1 gives the two-term linear crossover expansion at fixed length and step size. Theorem 2 gives a Gaussian integral for the network survival probability at every finite width and horizon, with a terminating enclosure algorithm for computable inputs and any positive step size. It includes the initial atom, the zero-diversity limit and a lower bound on permanent survival.

- `MAIS_O84.lean` formalizes supporting identities, inequalities and probability calculations. In a Lean 4.33.0 Mathlib workspace run `lake env lean --trust=0 -j 1 /path/to/MAIS_O84.lean` for the 17 bundled axiom queries. The stopping-time and general finite-horizon arguments are in the note.
- Run `python3 -B verify_o84.py` here with `python-flint` installed for reproducible numerical checks. The note identifies which calculations enter the proofs.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#16](https://github.com/Math-for-AI-Safety/MAIS/issues/16) (`@26david26`, 2026-08-07): MAIS-O84 / Problem 7.2: candidate solution of the linear crossover exponent (candidate-solution).

# MAIS-O71 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**MAIS-O71 is false.** With one input and three ReLU units, the zero truth is interior to a full-dimensional compact semialgebraic domain. The volume pair is $(11/6,1)$, but $F_n-nS_n=(11/6)\log n-(1/3)\log\log n+O_p(1)$.

- [Proof](PROOF_NOTE.md): the exact volume limit and both free-energy bounds for this domain. The upper bound suffices to contradict the joint statement.
- `ReLUFreeEnergyO71.lean`: tent and Gaussian identities, overlap bound, and conditional incompatibility given the volume and tail estimates. Run `lake env lean --trust=0 ReLUFreeEnergyO71.lean` in Lean 4.33.0 with Mathlib.
- `verify_o71.py`: numerical checks of component formulas, including auxiliary weights outside the example. Run `python3 -B verify_o71.py`.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#49](https://github.com/Math-for-AI-Safety/MAIS/issues/49) (`@jwcodes12`, 2026-11-23): MAIS-O71: a Lean-checked three-unit ReLU counterexample and a fractional log log n correction (candidate-solution).

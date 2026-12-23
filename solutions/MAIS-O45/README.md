# MAIS-O45: Antipodal recovery and transfer

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) · MAIS-A4, Problem 5.5

1. For each width $d\ge4$, §3 constructs the recovery set by polynomial sign tests in $S,\alpha,\varepsilon$. It treats the entire dictionary ball, including ties and zero columns. It also gives a sufficient region for all sufficiently large widths.
2. At $(m,n,S,\lambda,\alpha)=(2,1,1/20,1,19/10)$, every regularized optimum recovers and every unregularized optimum fails for $d\ge2$ and $0<\varepsilon<1/2$.

Lean checks the inequalities listed in §5. The note proves the geometric and population arguments. Run with Lean 4.33.0, Mathlib v4.33.0 and Python 3:

```sh
lake env lean --trust=0 MAIS_O45.lean
python3 -B verify_o45.py
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#62](https://github.com/Math-for-AI-Safety/MAIS/issues/62) (`@nuodeng33`, 2026-12-10): MAIS-O45: recovery transfer with more interpreter atoms than source features (candidate-solution).

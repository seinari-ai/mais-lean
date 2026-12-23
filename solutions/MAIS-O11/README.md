# MAIS-O11 — both parts

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

1. [A reflection gap in a chosen efficient system](PROOF_NOTE.md). Reflection costs logarithmically many symbols; direct proofs cost more than $(i+1)^2$. This gives $\delta=1$ with any fixed linear toll.
2. [Polynomial proof length in the default binary PA calculus](POLYNOMIAL.md). For premise length $k$ and sentence length $n$, the explicit-target argument bounds the direct proof by $C(k+n)^c$ symbols. The stronger linear dependence on premise length in MAIS-O10 is open here.

In a Lean 4.33.0 project with mathlib v4.33.0, run:

```sh
lake env lean --trust=0 GatedReflection.lean
lake env lean --trust=0 ExplicitTarget.lean
```

`GatedReflection.Files` checks two-stage soundness, gate admission, the lower bound, divergence and the factor-two gap. `ExplicitTarget` checks Boolean spine evaluation, the uniform Löb derivation and the final bound. The printed axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`. Each paper specifies the arithmetic and syntactic arguments supplied on paper.

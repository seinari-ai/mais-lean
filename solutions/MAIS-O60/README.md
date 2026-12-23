# MAIS-O60 · Single-neuron frequency alignment

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Negative for every integer modulus at least five.** The counterexample has a unique bounded trajectory with every gate active. [Proof and attribution](PROOF_NOTE.md).

`AllActive.lean` contains 29 lemmas and theorems. Run from a Lean 4.33.0 project with Mathlib 4.33.0:

```sh
lake env lean --trust=0 AllActive.lean
```

The final theorem is `AdditionFlow.refutation`. Its printed axioms are `propext`, `Classical.choice`, `Quot.sound`.

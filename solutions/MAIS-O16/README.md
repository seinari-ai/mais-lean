# MAIS-O16: The FairBot cooperation threshold

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**The exact threshold is 75 symbols** for the proof-term encoding of first-order PA in [the proof note](PROOF_NOTE.md). The encoding permits inferred conclusions and computational elaboration into Hilbert proofs. The number depends on this choice of proof language.

- The expansion function is $E(m)=2m+2$. A 20-symbol uniform proof constructs the witnessing files. A four-line, 6,820-symbol Hilbert file proves the standing comparison with the canonical budget term.
- A 33-symbol conditional yields a self-play proof of length $68+\operatorname{bitlen}(k)$ at every $k\ge75$.
- A structural lower bound excludes every proof at budget 74.

## Replay

Use a Lean 4.33.0 project with Mathlib v4.33.0 built. Run these commands with the paths to the files in this directory:

```sh
lake env lean --trust=0 ExpansionAndPBL.lean
lake env lean --trust=0 PAbinChecker.lean
python3 -B verify_pabin.py
```

`ExpansionAndPBL.lean` checks the character counts, symbolic proof checker, constructor equations, proof witnesses and threshold. The final theorem is uniform in the base proof validator and substitution function. `PAbinChecker.lean` checks the actual PA comparison derivation and its graph and length. `verify_pabin.py` replays the physical certificates and negative tests with Python 3.10 or later. The general elaboration into PA, the syntax of the full Hilbert calculus and the programming-language interpretation are in the note.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#23](https://github.com/Math-for-AI-Safety/MAIS/issues/23) (`@jackringel`, 2026-08-21): MAIS-O16 / MAIS-A1 Problem 4.8: preliminary empirical code (progress).
- [Math-for-AI-Safety/MAIS#56](https://github.com/Math-for-AI-Safety/MAIS/issues/56) (`@ColombanD`, 2026-12-08): MAIS-O16: the expansion bound and a finite threshold, machine-checked in a neighbouring system (progress).

# MAIS-O20 — bounded Payor and literal self-play

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) · [Problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O20.md)

The proposed internal certificates suffice. In one common proof-term encoding of PA, literal PB cooperates at all budgets from 53 and FairBot defects below 80. The proof note specifies the encoding and distinguishes the general theorem from this comparison.

Run in a Lean 4.33.0 project with Mathlib v4.33.0:

```sh
lake env lean --trust=0 BoundedPayor.lean
python3 -B verify_guard_and_thresholds.py
```

- `Arithmetic.payor` and `test_pair` use unguarded distribution with a finite-prefix argument.
- `File.literal_file`, `certified_map`, `short_ok` and `comparison_all` check the conditional file, its witness transformation, and the strict comparison uniformly in the underlying kernel tests.
- Python replays the literal files and checks auxiliary order and propositional examples. The note describes the PA elaboration and the scope of the auxiliary numerical lemmas.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#54](https://github.com/Math-for-AI-Safety/MAIS/issues/54) (`@magfrump`, 2026-12-07): MAIS-O20: Progress including complete answer to lemma half (progress).

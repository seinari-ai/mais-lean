# MAIS-O49 · verification guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

`PROOF_NOTE.md` gives the exact root formula (1)–(4), a finite comparison procedure (5)–(7), and the explicit unattained-infimum family (8). The lists are specified symbolically as a function of dimensions. No numerical solver is required to read the proofs.

Use Lean 4.33.0 and mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`:

```sh
lake env lean --trust=0 Wiring.lean
```

`Wiring.ray` completes the square, `table_exact` proves the allocation recurrence for any family of finite axis lists, `compare_frontiers` justifies the endpoint test, and `code_certificate` verifies optimality from the complementary slackness equations. `clip_floor`, `orthogonal_bound`, `collinear_gap`, and `improvement` check the scalar and comparison steps in (8). These eight axiom reports use `propext`, `Classical.choice`, and `Quot.sound`. The population, geometry and real-root derivations are in the note.

# MAIS-O65: Learning coefficients of modular addition under cross-entropy

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle resolves **MAIS-O65** ([MAIS-A6](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex)) with finite sign-and-determinant formulas for the learning-coefficient pair $(\lambda, m)$ for every odd modulus $p \ge 3$ and width $H \ge 2p - 1$, together with explicit evaluations including the padded Fourier pairs for $p = 5$: $(48, 1)$ at $H = 9$, $(50, 2)$ at $H = 10$, and $(50, 1)$ for every $H \ge 11$.

## Files

- `PROOF_NOTE.md` — Complete mathematical proof, finite arithmetic formulas, mod-3 Cartier trace exclusion, and ball-minimum / asymptotics analysis.
- `MAIS_O65.lean` — Lean 4.33.0 formalization checking 45 theorems (sparse Fourier certificates, trace-row determinant, rank and fit witnesses, and cost/tie counts) under `--trust=0` with standard axioms `[propext, Classical.choice, Quot.sound]`.
- `verify_o65.py` — Independent Python verification reconstructing the trace rows and width-8 / width-26 rank certificates.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#76](https://github.com/Math-for-AI-Safety/MAIS/issues/76) (`@shiyue-li`, 2026-12-14): [MAIS-A6 / MAIS-O65] Starter: Learning coefficients of modular addition via algebraic geometry (discussion).

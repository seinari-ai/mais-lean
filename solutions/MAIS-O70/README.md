# MAIS-O70 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete, self-contained, unconditional resolution of **MAIS-O70** (MAIS-A6, Problem 6.3: local learning coefficients and minimizing strata of reduced-rank regression).

## Contents

- `PROOF_NOTE.md`: Complete proof resolving all clauses of MAIS-O70:
  - Exact feasibility conditions and $GL_M(\mathbb{R}) \times GL_H(\mathbb{R}) \times GL_N(\mathbb{R})$ orbit transitivity proving stratum invariance of $(\lambda(w^*), m(w^*))$.
  - Explicit rational unit-determinant block gauge reduction decoupling the germ into $q = Ma + bN - ab$ regular coordinates plus $\|YX\|_F^2$ of dimensions $(p, n, h) = (M - b, N - a, H + r - a - b)$.
  - Elementary inductive Schur-complement matrix blow-up directly computing both the real-zeta pole asymptotic and the sublevel-volume asymptotic without Wishart / Laguerre eigenvalue Jacobians or unproved volume-to-zeta bridges.
  - Direct four-case closed-form local table in $(N, M, H, r, a, b)$ generalizing Theorem 3.1 of MAIS-A6, equivalent universal quadratic restriction $q + c_t = F_{N,M,H,r}(a - r + t)$, pointwise codimension / top-component identities, and complete characterizations of both $\mathcal{S}_\lambda$ and $\mathcal{S}_{\lambda, m}$ (plus the complete $N = M = H = 2$ tables and boundary-strip multiplicity-drop witnesses).
- `ReducedRankLocalRLCT.lean`: Lean 4.33.0 (`lake env lean --trust=0`) verification of rank and chart identities, real growth bounds and the table arithmetic (zero proof holes, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only). `HasZetaPole` bounds growth on a real interval. The note connects these estimates to the regression germ and the analytic pole theorem.
- `verify_o70.py`: Independent exact-arithmetic verification script checking all feasible strata for $M, N, H \le 14$ and exact rational block-gauge matrix identities.

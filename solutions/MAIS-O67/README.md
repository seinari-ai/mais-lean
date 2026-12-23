# MAIS-O67: Exact Generic Learning Coefficient and Multiplicity of One-Head Softmax Attention

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle contains a complete, self-contained resolution of **MAIS-O67** ([MAIS-A6, Problem 5.4]), including a proof of the underlying generic-constancy hypothesis **MAIS-O66** ([MAIS-A6, Conjecture 5.3]), an explicit closed-form Aoyagi–Watanabe theorem for **both** the generic local learning coefficient $\Lambda(v, T, e, e_0)$ and its multiplicity $M(v, T, e, e_0)$ across all vocabulary sizes $v \ge 2$, context lengths $T \ge 2$, and embedding dimensions $1 \le e_0 < e$, a Lean 4.33.0 formalization of the algebraic identities and optimization results listed below, and an independent numerical verification suite.

## Main Results

Let $v \ge 2$, $T \ge 2$, $k = e_0 \ge 1$, $r = e - e_0 \ge 1$, $n = v - 1$, $s = n - k$, and $H = e + e_0 = r + 2k$.

1. **Generic Constancy and $T$-Independence (MAIS-O66 / Conjecture 5.3).**
   There is an explicit real-analytic non-vanishing locus $\mathcal{U}_{v,e_0} = \{h(w^0) \neq 0\}$ of full measure (for narrow teachers $1 \le k \le v - 1$, $h(w^0) = \mathrm{Sep}(w^0)\det((E^0)^\top P E^0)\det(U^0 P (U^0)^\top)$; for wide teachers $k \ge v$, $h(w^0) = \mathrm{Sep}(w^0)\det(E^0(E^0)^\top)$) on which the population KL germ $K(w)$ at the zero-padded teacher $\iota(w^0)$ is bi-Lipschitz equivalent, after an explicit analytic triangular absorption, to a teacher-independent and $T$-independent normal form:
   - Wide teachers ($k \ge v$): regular model with $(\Lambda, M) = (v(v - 1), 1)$.
   - Narrow teachers ($1 \le k \le v - 1$): $K(w) \asymp \|u\|^2 + \|BM_1\|_F^2+\|M_2 B_1^\top\|_F^2+\|BRB_1^\top\|_F^2$ with $k(2v - 1)$ regular coordinates $u$, giving $\Lambda = \frac{1}{2}(k(2v - 1) + f_{\mathrm{opt}})$ and $M = 1 + d_0$, where $f_{\mathrm{opt}}$ and $d_0$ are the minimum value and optimal-face affine dimension of a coupled piecewise-linear variational program.

2. **Closed-Form Aoyagi–Watanabe Theorem for Attention.**
   The coupled variational program collapses to the minimum of two discrete parabolas,
   $$f_{\mathrm{opt}} = \min\!\big(f_1,\; f_2\big),$$
   yielding exact closed forms for both $\Lambda(v, T, e, k)$ and $M(v, T, e, k)$ in every regime (independent of $T \ge 2$). In particular, for the starter case $(v, T, e, e_0) = (2, 2, 2, 1)$ (indeed any $T \ge 2$), $(\Lambda, M) = (2, 2)$; for $(v, T, e, e_0) = (4, T, 4, 1)$, $(\Lambda, M) = (31/4, 1)$, the smallest genuine quarter-integer learning coefficient.

3. **Quarter-Integer Phenomenon.**
   $4\Lambda(v, T, e, k) \in \mathbb{Z}_{>0}$ for all $(v, T, e, k)$, and $\Lambda \notin \tfrac{1}{2}\mathbb{Z}$ **if and only if** $1 \le k \le v - 2$ and either:
   - $2k \le r < 2s$ with $H \equiv 1 \pmod 4$, or
   - $\max(2k + 2, 2s + 1) \le r \le 4s + 2k$ with $H \equiv 3 \pmod 4$.

4. **Phase Transition and Multiplicity Spike.**
   The branch crossover occurs at $r_* = \max(v - 1, 2(v - 1 - k))$. Whenever $2k \le v - 1$ (so $r_* = 2s$ and $H = 2(v - 1)$),
   $$\Lambda\big(v, T, 2(v - 1) - k, k\big) = \frac{3}{4}v(v - 1), \qquad M\big(v, T, 2(v - 1) - k, k\big) = 2v - 4k + 1,$$
   where $\Lambda$ reaches exactly $3/4$ of the regular ambient ceiling independent of $k$, and the optimal face expands to affine dimension $2(s - k + 1) = 2v - 4k$ cut out by $2k - 1$ explicit linear equations.

5. **Exact Saturation Threshold.**
   For $1 \le k \le v - 2$, saturation occurs at $r_{\mathrm{sat}} = 4s + 2k$ ($H = 4(v - 1)$): $\Lambda < v(v - 1)$ for all $r < r_{\mathrm{sat}}$, $\Lambda = v(v - 1)$ with $M = 2$ at $r = r_{\mathrm{sat}}$, and $(\Lambda, M) = (v(v - 1), 1)$ for all $r > r_{\mathrm{sat}}$. For $k = v - 1$ ($s = 0$), saturation occurs at $r = v - 1$ with $M = 2$, and $(\Lambda, M) = (v(v - 1), 1)$ for $r > v - 1$.

## Bundle Contents

- `PROOF_NOTE.md` — Complete mathematical proof of Conjecture 5.3 (MAIS-O66), the conditional-determinant Laplace volume reduction, the exact dual certificates and complementary-slackness face analysis, and the closed-form Aoyagi–Watanabe theorem for $(\Lambda, M)$ with worked tables.
- `MAIS_O67.lean` — Lean 4.33.0 formalization (`--trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
  - score centering and two-token separation (`score_centering_two_sided`, `two_token_separation_bound`),
  - triangular absorption and dimension counting (`triangular_absorption_bounds`, `regular_and_total_dimension_count`),
  - Vandermonde dyadic gap and rank-one determinant expansion (`vandermonde_dyadic_gap`, `rank_one_det_expansion`),
  - universal LP lower bound and exact attainment across all $k \ge 1, s \ge 0, r \ge 1$ (`F_truncation_le`, `minimizer_bounds`, `F_ge_of_dual`, `F_ge_of_dual_slack`, `master_muWeight_identity`, `F_ge_f_opt`, `F_attains_f_opt`),
  - closed-form equivalence, quarter-integer iff characterization, phase-transition, saturation, and complementary-slackness face equations (`awLambda_eq_f_opt`, `four_mul_awLambda_int`, `awLambda_not_half_int_iff`, `phase_transition_exact`, `saturation_exact`, `Bstar_zero_implies_F_splits`, `strict_branch1_forced_case1`, `transition_forced_eqs_s_ge_k`).
- `verify_o67.py` — Independent Python verification script testing direct population softmax-attention KL bounds across $T = 2, 3, 4$, floating-point LP values and sampled optimal-face dimensions across 294 tuples ($v = 2 \dots 7$), the quarter-integer iff characterization across 3,150 tuples ($v = 2 \dots 15$), and importance-sampled Laplace integration for the quarter-integer $(v=4, k=1, r=3)$ and phase-transition $(v=4, k=1, r=4)$ regimes.

## Reproduction

```bash
# Lean 4.33.0 verification (inside a Mathlib-configured Lean 4.33.0 project):
lake env lean --trust=0 MAIS_O67.lean

# Numerical and LP checks:
python3 verify_o67.py
```

# MAIS-O25 — Query Complexity of Causal Model Extraction from Optimal Policies

Self-contained resolution of [MAIS-O25](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O25.md) ([MAIS-A2, Problem 4.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex#L280-L282)).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Contents

- `PROOF_NOTE.md`: Complete proof resolving all clauses of Problem 4.3 and the agenda's depth-compounding question:
  - **Theorem 1:** Quantitative mask reduction ($\eta_{\mathrm{all}} \le \frac{8 \cdot 3^m}{\lambda}\eta_1$ over $1 + |\mathbf{O}|$ channels across distinct DAGs) and exact rational-threshold score coordinates $s_c$.
  - **Theorem 2 & Corollary 2.6:** Sharp uniform adaptive upper bound $N_{\mathrm{adapt}}(\varepsilon) \le K\log_2(1/\varepsilon) + O\bigl(K(m + \log(KL/\lambda) + \log_+(1/(L\delta_0)))\bigr)$ via Phase 1 ordered dyadic address search + Phase 2 Auerbach-Jacobian bisection (eliminating the $(1 + |\mathbf{O}|)$ multiplier on $m, \log(KL/\lambda), \log_+(1/(L\delta_0))$), plus the exact fixed-class intrinsic-dimension rate $N_{\mathrm{adapt}}(\varepsilon) = d(\mathcal{N})\log_2(1/\varepsilon) + O_{\mathcal{N}}(1)$.
  - **Theorem 3:** Sharp minimax adaptive lower bound $N_{\mathrm{adapt}}(\varepsilon) \ge K(G_0)\log_2\bigl(\frac{K(G_0)}{2(K(G_0)+1)}\frac{\rho}{\varepsilon}\bigr)$, giving exact Shannon constant $1$ whenever $K(G_0) = K$.
  - **Theorem 4:** Sharp 3-variable discrete parabolic threshold lower bound $N_{\mathrm{adapt}}(1/4) \ge \log_2(J/4 + 1) = \frac{1}{2}\log_2(1/\delta_0) - O(1)$ with zero $\log\log$ loss, 2-variable `(M1)`–`(M6)` $b_0$-dropout and $\lambda \in (1/3, 1/2)$ vacuity, and comparison with the ambient threshold dichotomy.
  - **Theorem 5:** Non-adaptive query complexity $\Theta_{m, K, \lambda, L, \rho}(1/\varepsilon)$ with explicit lower bound $\max(\frac{\rho}{4\varepsilon} - 1, \frac{K(G_0)\rho}{4em\varepsilon})$ and exact rational score-coordinate grid upper bound, yielding an exponential separation $\Omega\bigl(\frac{\max(1, K(G_0)/m)\,\rho}{K\,\varepsilon\log(1/\varepsilon)}\bigr) \to \infty$.
  - **Theorem 6:** Depth-$m$ chain dichotomy — exponential stability blow-up $L \ge \frac{1}{2}(2\lambda)^{-(m-1)}$ paired with a polynomial-time zero-compounding differential-mixture extractor using $(2m - 1)\lceil\log_2(1/\varepsilon)\rceil + 2m\lceil\log_2 m\rceil + m$ queries (including unbalanced utilities $g(0) < 0 < g(1)$).
- `CausalExtraction.lean`: Lean 4.33.0 formalization checking 32 core theorems across all five pillars under `--trust=0`, with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
- `verify_o25.py`: Python verification script checking all 7 suites (score coordinates, Theorem 1 mask reduction across distinct DAGs, ordered dyadic address search with boundary ties and Phase 1 constants, Auerbach max-volume selection, 3-variable parabolic 2-pair separation across 50,000 test lines, Schläfli–Buck binomial bound and non-adaptive grid, and exact rational chain extraction up to $m = 10$).

## Replay Instructions

1. **Lean 4.33.0** (from any Lean 4.33.0 project with Mathlib v4.33.0):
   ```sh
   lake env lean --trust=0 CausalExtraction.lean
   ```
2. **Python verification** (requires `numpy`):
   ```sh
   python3 -B verify_o25.py
   ```

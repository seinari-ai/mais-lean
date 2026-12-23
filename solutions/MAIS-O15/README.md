# MAIS-O15 — Explicit thresholds in parametric bounded Löb

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Read [the proof note](PROOF_NOTE.md). `ExplicitThresholds.lean` uses Lean 4.33.0 and Mathlib v4.33.0. In a Lake project with those dependencies, run:

```sh
lake env lean --trust=0 ExplicitThresholds.lean
```

[Sections 1–3](PROOF_NOTE.md) give a size-only computable bound $T_S(L,P,F)$ for the A1 binary calculus $\mathsf{PA}_{\mathrm{bin}}$ (handling actual internal regularity even with loose expansion certificates) and polynomial bounds in $L+|p|$ for $f(k)=k$ under a linear expansion certificate. [Section 4](PROOF_NOTE.md) records sharper conditional proof-file charges and lower bounds. [Section 5](PROOF_NOTE.md) resolves the general-system quantifier ("Fix $S$ with the standing expansion certificate", A1:384):

- Unconditional external specialization (`external_specialization_of_qd`) and two-sided monotone numeral bounds (`lam_log_lower_bound`) for every $S$ satisfying A1:86–148.
- Exact c.e.-separation criterion for computable size-only bounds (`separator_of_size_bound`, `size_bound_of_separator`), plus direct general-$S$ instance bounds under $E^\sharp$-regularity from Conjecture 4.1 alone.
- Counterexample 1 (`oscLam_mono`, `oscLam_bounds`, `oscLam_high_subseq`, `oscLam_low_subseq`, `oscLam_pbl_fails`): a monotone $\Theta(\log k)$ numeral length for which $f(k)=2^{\lambda(\lambda(k))}$ refutes the growth split and causes search (2) to diverge.
- Counterexample 2 (`dag_check_linear_bound`, `dag_nonzero_branching_bound`, `padded_system_preserves_rules`, `padded_system_no_poly_lambda`): a padded-tail transformation $S_0\mapsto S_0^{(W)}$ preserving all A1:86–148 uniform box rules, linear expansion on charged-identifier DAG abbreviations, and Conjecture 4.1 identically, while forcing $\Lambda \ge 2^{2n}$ at $L,|p|=O(n)$ for $f(k)=k$.

To replay the arithmetic and counterexample checks:

```sh
python3 -B scripts/verify_bounds.py
```

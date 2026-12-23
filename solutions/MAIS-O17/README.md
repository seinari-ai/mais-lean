# MAIS-O17 — Cooperation thresholds for a pure proof budget

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The [proof note](PROOF_NOTE.md) uses the question's $G(k)$ convention. Under a certified polynomial expansion of degree $e$, a canonical binary term either eventually dominates $k$, giving threshold $O((1+\ell+L)^{3e})$, or is subpolynomial. In the second case tagged proof-search agents defeat every polynomial upper bound. The note gives a terminating upper-bound algorithm under the repaired theorem's applicability promise and compares Critch's two conditions and additive convention.

`CooperationThresholds.lean` checks the two-implication pure-budget step, polynomial-tail arithmetic and finite-file counting lemma, plus the abstract PBL and comparison estimates. The manuscript supplies the uniform arithmetic and program implementations. `verify_bounds.py` checks numerical examples.

```sh
lake env lean --trust=0 CooperationThresholds.lean
python3 verify_bounds.py
```

Use Lean 4.33.0 with Mathlib 4.33.0.

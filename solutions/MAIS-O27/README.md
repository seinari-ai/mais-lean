# MAIS-O27: How Agent Regret Limits Causal Model Identifiability

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete solution bundle for **MAIS-O27** (Problem 4.6 of **MAIS-A2**), establishing the full 5-regime 0–1 dichotomy for Part (a) (also resolving **MAIS-O23**), exact linear asymptotics $C^\ast(\mathsf{s}, \lambda)$ across all positive regimes plus the exact general-utility finite-$\delta$ radius for $m = 1$ in Part (b), and the exact graph-identifiability threshold $\delta_{\mathrm{thr}}(s; \mathsf{s}, \lambda)$ in Part (c) — including a complete, unconditional, closed-form resolution of general unbalanced $Y \to X$ on Subcase (2b) via 3-interval explicit dual certificates and an exact quartic crossing equation.

## Contents

- `PROOF_NOTE.md` — Complete, self-contained mathematical proof of Parts (a), (b), and (c) across all parameter regimes, with exact statements, proofs, counterexamples, and comparison to prior work (including GitHub Issue `#98` and `[RE24]`).
- `MaisO27.lean` — 34 component lemmas. See the [scope map](PROOF_NOTE.md#overview-and-summary-of-results) for the one-slice formula, finite-sum weak duality, profile identities, scalar inversions and graph-threshold certificates. The note supplies the arbitrary-skeleton classification, limit and global graph threshold.
- `verify_mais_o27.py` — Independent symbolic (SymPy) and numerical LP (SciPy HiGHS) verification script running three suites: the 64-profile noisy-AND identity, 300 one-variable trials (227 in the margin class; 73 testing the algebraic extension outside (M2)), and 100 pointwise $Y \to X$ tests plus 5 quartic optima to machine precision ($< 10^{-15}$).

## Reproduction

```sh
# Lean 4.33.0 zero-trust verification (from a Lean 4.33.0 + Mathlib project):
lake env lean --trust=0 MaisO27.lean

# Independent symbolic & numerical LP verification:
python3 verify_mais_o27.py
```

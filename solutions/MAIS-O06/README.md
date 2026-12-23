# MAIS-O6: Geometric Simplicity vs. Legible Mechanisms in Modular Addition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle contains the proof note, Lean 4.33.0 formal verification, and standalone exact-arithmetic verification script for **MAIS-O6** (Conjecture 4.9 of `MAIS-A6`).

The universal conjecture is false by [Theorem 1, v2, reported in issue 21](https://doi.org/10.5281/zenodo.25295524): odd $p\ge5$, $H\ge p^3$, e.g. $(5,125)$. The small-width results here concern individual fits. At $(5,9)$ the all-fit comparison is open.

## Contents

- `PROOF_NOTE.md` — Full mathematical proof note covering:
  1. Unconditional resolution of Condition (C1) at the headline minimal-width case $p = 5, H = 9$: exact $\mathbb{Z}[\sqrt{5}]$ interior mixed-frequency fit $W^*_{\mathrm{bal}} \in W_0(5, 8)$ ($\|W^*_{\mathrm{bal}}\|^2 \approx 47.557 < 59.531 \approx R_5^2$, exact Jacobian rank $98$), closed-form $22$-dimensional smooth immersion $\Psi_{22} : U \subset \mathbb{R}^{22} \to W_0(5, 8)$, and padded bound $\lambda((W^*_{\mathrm{bal}}, 0)) \le 51.25 < 52.5 = \lambda(w^F_9)$.
  2. Unconditional refutation of Condition (C2) (the first-order Jacobian rank lower bound on $W_0^{\mathrm{sf}}(p, 2p-1)$) at $(5,9)$ via the equal-norm singular single-frequency family $w^{\mathrm{sing}}_{2p-1}(\alpha)$, with exact $\mathbb{Z}[\sqrt{2}]$ proof of $\operatorname{rank}(df_{w^{\mathrm{sing}}_9}) = 101 < 103 < 105$ at $p = 5, H = 9$, and four projected Hessian components and a holomorphic degeneration proving $\lambda(w^{\mathrm{sing}}_9) = 101/2 + 2 = 52.5$.
  3. Exact $3$-unit harmonic obstruction and general odd-$p$ width-deficit separation ($p \ge 5$, deficit $k \ge 2$).
  4. A sufficient additional comparison for the minimal-width $(p = 5, H = 9)$ slice: proving $\inf\{\lambda(w) : w \in W_0^{\mathrm{sf}}(5, 9),\; \|w\| \le R_5\} > 51.25$ across higher-order singular strata.
- `MAIS_O06.lean` — Lean 4.33.0 component proofs with $21$ printed axiom checks (`lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_o6.py` — Exact arithmetic for the two Jacobian ranks, the width-eight fit and family membership, and 104 entries of the projected Hessian. The immersion samples, odd-$p$ rank table and harmonic spot checks use numerical arithmetic. Requires NumPy and SymPy.

## Verification

```sh
# 1. Lean 4.33.0 formal verification (inside any Lean 4.33.0 + Mathlib project):
lake env lean --trust=0 MAIS_O06.lean

# 2. Exact certificates and numerical cross-checks:
python3 verify_o6.py
```

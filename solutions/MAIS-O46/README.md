# MAIS-O46 · Verification Guide

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle resolves [MAIS-O46](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O46.md) (Question 5.6 of MAIS-A4) in the affirmative across minimal, overparameterized ($d > m$), strictly overcomplete ($n < m$), and signed-coherence ($\mu_+$) regimes, with an end-to-end Lean 4.33.0 formalization of the population objective $J_{W, S, \alpha}$ and recovery predicate $\mathrm{REC}_S$.

## Files

- `PROOF_NOTE.md` — Self-contained mathematical manuscript covering Theorems 1–5, exact constants, prior-work comparison, and the honest remaining open frontier.
- `MAIS_O46.lean` — End-to-end Lean 4.33.0 formalization defining the literal sparse feature product measure $\mathcal{D}_{m, S}$, per-sample sparse-coding minimization $f_\alpha(y; D)$, population objective $J_{W, S, \alpha}(D)$, coherence $\mu(W)$, signed coherence $\mu_+(W)$, and recovery predicate $\mathrm{REC}_S(W; d, \alpha, \varepsilon)$, and kernel-checking Theorems 1, 2, 3, 4(a), and the algebraic/box/margin core of Theorem 5.
- `verify_o46.py` — Independent SymPy symbolic integration and numerical verification script.

## Reproduction

### Lean 4.33.0 verification

Requires Lean `v4.33.0` with Mathlib `v4.33.0`:

```sh
lake env lean --trust=0 MAIS_O46.lean
```

All exported theorems compile with zero `sorry`, zero warnings, and depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

- `MaisO46.REC_antipodal_pair` — Theorem 1: exact $0$-recovery of $W' = [e_1, -e_1] \in \mathbb{R}^{n \times 2}$ for all $n \ge 1, d \ge 2, S \in (0, 1), \alpha \in (0, 2), \varepsilon \in (0, 1)$.
- `MaisO46.mais_o46_minimal_macroscopic` and `MaisO46.mais_o46_affirmative` — Theorem 2: end-to-end affirmative resolution at $(2, 2, 2)$, all $S \in (0, 1)$, macroscopic $\varepsilon = \frac{1}{25}$, $\mu(W) = 0 < 1 = \mu(W')$.
- `MaisO46.mais_o46_all_overparameterized` — Theorem 3: end-to-end overparameterized reversal for all $d \ge 2$ and all $S \in (0, 1)$.
- `MaisO46.REC_antipodal_cross_all_d` — Theorem 4(a): universal strictly-overcomplete recovery of $W' = [\pm e_1, \pm e_2] \in \mathbb{R}^{n \times 4}$ for all $n \ge 2$ and all $d \ge 4$.
- `MaisO46.W_sim_strictly_lower_both_coherences`, `MaisO46.W_sim_normSq_identity`, `MaisO46.W_sim_normSq_le_nine_fourths`, `MaisO46.W_sim_force_margin_pos` — Theorem 5 algebraic, box, and margin certificates for $W_{\mathrm{sim}} \in \mathbb{R}^{3 \times 4}$ ($\mu = \frac{1}{2} < 1$, $\mu_+ = -\frac{1}{8} < 0$).

### Symbolic and numerical verification

Requires Python 3 with `sympy`, `numpy`, and `scipy`:

```sh
python3 verify_o46.py
```

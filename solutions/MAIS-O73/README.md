# MAIS-O73 — Full Resolution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Contents

- `PROOF_NOTE.md`: Mathematical solution of [MAIS-O73](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O73.md) ([MAIS-A7, Problem 3.4](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L248)):
  - **Theorem 1 (Universal Factorization):** Unconditional mass-over-capacity law $\mathbb{E}_x[\tau_{B_\rho}] = M_A(\varepsilon)/\operatorname{cap}_\varepsilon(A^*, B)\,(1+o(1))$ uniformly on compact $Q \subset U$, unconditional Hironaka resolution formula for $M_A(\varepsilon)$ (removing the standing volume hypothesis of Wang–Zhu `arXiv:2611.14603v1`), universal capacity bounds $c_1\varepsilon^d e^{-h/\varepsilon} \le \operatorname{cap}_\varepsilon \le C_1\varepsilon^{-1}e^{-h/\varepsilon}$, and unconditional exact reversibility ratio for arbitrary real-analytic $L \colon \mathbb{T}^d \to [0,\infty)$.
  - **Theorem 2 (Refutation of Literal Integer $q \in \mathbb{Z}$):** Explicit nonnegative trigonometric polynomial $L$ on $\mathbb{T}^6$ with $W_0 = K_A \sqcup K_B$ (two smooth $2$-spheres, $\lambda_A = 5/3$, $m_A = 1$), barrier $h = 1$, $\{L < 1\} = U \sqcup U_B$, and unique isolated gate $\{0\}$, proving $\operatorname{cap}_\varepsilon = C_G\,\varepsilon^2(\log\tfrac{1}{\varepsilon})^{-1/2}e^{-1/\varepsilon}(1+o(1))$ and $\mathbb{E}_x[\tau_{B_\rho}] = (c_A/C_G)\,\varepsilon^{-1/3}(\log\tfrac{1}{\varepsilon})^{1/2}e^{1/\varepsilon}(1+o(1))$ with $q = 1/2 \notin \mathbb{Z}$.
  - **Theorems 3A & 3B (Positive cases):** Conditional valley-network reduction using matched local boundary costs for multiple competing gates (parallel, series, and general graphs) plus leading laws for separable singular gates (including negative $q \in \mathbb{Z}_{<0}$), Morse–Bott submanifold gates, and non-separable homogeneous isolated gates.
- `MAIS_O73.lean`: Verified Lean 4.33.0 + Mathlib proofs of geometric identities, divergence cancellation, scalar profile bounds including the clipped radial cost, exponent exclusion and network identities (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify.py`: Numerical checks of the constants, model integrals and clipped profile. The six-dimensional weighted estimates and flux matching are in the proof note.

## Verification

```sh
# Lean 4.33.0 + Mathlib check (run inside a Lean 4.33.0 + Mathlib workspace):
lake env lean --trust=0 MAIS_O73.lean

# Numerical verification:
python3 verify.py
```

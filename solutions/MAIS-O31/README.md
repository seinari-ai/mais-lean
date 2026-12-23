# MAIS-O31 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete, full-strength resolution of **MAIS-O31** (MAIS-A2, Question 4.10: single-intervention identifiability in a binary causal chain $C_m \to C_{m-1} \to \dots \to C_1$ with $\mathbf{O} = \emptyset$, $\mathbf{Z} = \{C_1\}$, and $W = \{C_j\}$).

## Contents

- `PROOF_NOTE.md`: Complete proof for all $m \ge 1$, $1 \le j \le m$, $\lambda \in (0, 1/3)$ (plus $\lambda = 1/3$ and boundary corners), and all utilities $u$ satisfying (M2)–(M3):
  - exact equivalence-relation partition $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda) = \mathcal{S} \sqcup \overline{\mathcal{C}}_+ \sqcup \overline{\mathcal{C}}_-$ and complete invariant $(r, x_*, \operatorname{sgn}(B))$ on $\mathcal{S}$ (showing negation `flip` adds zero identifying power and rational 3-profile mixtures suffice);
  - exact table-coordinate classification ($\{p_m\}$ on $\mathcal{S}$ when $j = m$; $\emptyset$ otherwise a.e.; $\{p_1\}$ everywhere when $m = 1$);
  - full-measure refutation of both positive claims of the printed heuristic (composite transfer map $(A, B)$ and observational marginal $P_M(C_1 = 1)$ fail to be identifiable for Lebesgue-almost-every $\theta$ whenever $j \ge 2$) and refutation of its upstream negative claim throughout $\mathcal{S}$;
  - exact chamber feasibility thresholds $L_d(\lambda), U_d(\lambda), M_d^-(\lambda), M_d^+(\lambda)$ ($d = j - 1 \ge 1$) with $(2m-1)$-dimensional Lebesgue measure proofs.
- `ChainIdentifiabilityO31.lean`: Machine-checked Lean 4.33.0 (`--trust=0`, Mathlib v4.33.0) verification of all 20 core theorems starting from the full $2^m$-state CBN joint distribution, with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Verification

From a Lean 4.33.0 + Mathlib v4.33.0 project directory:

```sh
lake env lean --trust=0 ChainIdentifiabilityO31.lean
```

# MAIS-O48 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete mathematical proof and Lean 4.33.0 formalization for **MAIS-O48** (MAIS-A4, Problem 5.8: *Loss frontier for neuron-feature alignment under a bottleneck*).

## Contents

- `PROOF_NOTE.md`: Complete, self-contained mathematical proofs of all five theorems (Part 1 zero threshold, exact $k=1$ right-hand limit and $S=3/7$ phase transition, $k \ge 2$ shared-anchor subspace collapse and multi-pair high-sparsity collapse, non-local-minimality of monosemantic global optima, and Part 2 full-rank active-hidden plus unequal-loss local minima).
- `MAIS_O48.lean`: Self-contained Lean 4.33.0 formalization (Mathlib) verifying all 16 public theorems with `--trust=0`, zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Verification

From any Lean 4.33.0 project with Mathlib available in the Lake environment, run:

```sh
lake env lean --trust=0 MAIS_O48.lean
```

To verify axiom usage for all 16 public theorems, append `#print axioms MAISO48.<thm>` for each theorem listed in Section 7 of `PROOF_NOTE.md`. Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Theorem Map

1. **Part 1 — Exact Zero Threshold (`frontier_zero_eq`, `loss_tiltedNet_le`, `strict_improvement_all_pos`, `deltaStar_eq_zero`, `deltaStar_zero_width`):**
   - $P'_{m,k,S}(0) = (m-k)v(S)$ where $v(S) = (1-S)(1+3S)/12$.
   - $\delta^*(m,k,S) = 0$ for every $1 \le k < m$ and every $S \in (0,1)$, with explicit quantitative clipping saving $\ge \frac{S^2(1-S)^2}{4}\frac{\varepsilon^2(1-\varepsilon)^2}{(1+\varepsilon^2)^2}$.
   - $\delta^*(m,0,S) = 1$ for $0 < m$ and $S \in (0,1)$.
2. **Sharp $k=1$ Phase Transition at $S = 3/7$ (`k1_high_sparsity_upper`, `k1_strict_jump_gt_three_sevenths`, `k1_m2_right_limit_exact`, `k1_m2_phase_transition`):**
   - $P'_{m,1,S}(\delta) \le (m-2)v(S) + (1-S)^2/3$ for all $m \ge 2, S \in (0,1), \delta > 0$, giving a strict right jump $\ge (1-S)(7S-3)/12$ for all $S > 3/7$.
   - Exact limit $\lim_{\delta\downarrow 0} P'_{2,1,S}(\delta) = \min(v(S), (1-S)^2/3)$ for all $S \in (0,1)$: right-continuous at $\delta=0$ iff $S \le 3/7$, right-discontinuous iff $S > 3/7$.
3. **Subspace Collapse & Multi-Pair Jumps for $k \ge 2$ (`shared_anchor_subspace_collapse`, `multi_pair_right_jump`, `high_sparsity_collapse`):**
   - Exact realization of any $(m-1, k-1)$ linear-encoder affine-ReLU-decoder bottleneck at $M(\theta) \ge 1 - \delta$ for every $2 \le k < m, \delta > 0$.
   - Multi-pair jump $\ge \min(k-1, m-k)\max\!\bigl(\frac{S^4(1-S)(7-3S)}{24}, \frac{(1-S)(7S-3)}{12}\bigr)$ for all $S \in (0,1), \delta > 0$.
   - Relative collapse $P'_{m,k,S}(\delta)/P'_{m,k,S}(0) \le 4(1-S)/(1+3S) \to 0$ as $S \uparrow 1$ whenever $2 \le k < m \le 2k-1$.
4. **Obstruction to Monosemantic Optimal Local Minima (`no_mono_opt_local_min`):**
   - No parameter $\theta$ with $M(\theta) = 1$ and $L'_{m,k,S}(\theta) = (m-k)v(S)$ is a local minimum of $L'_{m,k,S}$ ($1 \le k < m, S \in (0,1)$).
5. **Part 2 — Full-Rank & Unequal-Loss Local Minima (`full_rank_local_min_pair`, `unequal_loss_local_min_pair_3_2`, `unequal_loss_local_min_pair_2_1`):**
   - For all $2 \le k < m$ and all $S \in (0,1)$: full-rank active-hidden local minima $\theta_{\mathrm{mono}}$ ($M = 1$) and $\theta_{\mathrm{poly}}$ ($M_j = 1/k \le 1/2$ on every neuron), distinct reconstruction maps, equal loss $(m-k)(1-S)/3$.
   - Strictly unequal-loss local-minimum pairs at $(3,2,1/8)$ (gap $v(S)/11 < v(S)/10$) and $(2,1,7/20)$ (gap $\frac{2}{41}v(S) < v(S)/10$).

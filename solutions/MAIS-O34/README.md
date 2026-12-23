# MAIS-O34 — Exact Identified Set for Two-Variable Causal Models

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Complete solution bundle for **MAIS-O34** (Problem 5.2 of MAIS-A2: *Exact identified set for two-variable causal models* on the family $\mathcal{M}_2(\lambda)$).

## Files

- `PROOF_NOTE.md` — Full mathematical proof covering Part (a), Part (b), the exact global graph threshold $\tau_{\mathrm{graph}}(u, \lambda)$, closed-form quadratic lower and upper bounds, the additive lower-bound formula and explicit equality witnesses, and comparison with prior upstream work (GitHub Issue #4).
- `TwoVarCausal.lean` — Lean 4.33.0 formalization of the key identities and inequalities listed below. The proof note derives the asymptotic and optimization results.
- `verify_o34.py` — SymPy identity checks and numerical LP and graph-threshold experiments.

## Verification

### Lean 4.33.0 (`--trust=0`)

From any Lean 4.33.0 project with Mathlib v4.33.0:

```sh
lake env lean --trust=0 /path/to/TwoVarCausal.lean
```

All 23 audited declarations compile with zero proof holes, zero warnings, and axioms restricted to `[propext, Classical.choice, Quot.sound]`:

- **Model & reduction:** `nonempty_ValidTo_iff`, `deltaTo_eq_iff`, `deltaCross_eq_iff`.
- **Part (a):** `global_singleton_to_iff`, `global_singleton_from_iff`, `margin_alone_insufficient`, `lambda_one_third_no_same_dir_collision`.
- **Part (b) gauge & local geometry:** `common_policy_iff_psi`, `dual_attained_two_profile`, `common_policy_family_iff_dual`, `dualFeas_ge_linf_with_anchors`, `first_order_dual_upper`, `first_order_zero_mixture_lower`, `limiting_radius_Kset`.
- **Global graph threshold:** `edge_saturation_to`, `edge_saturation_from`, `four_cell_involution_X`, `four_cell_involution_Y`, `quad_lower_bound_X`, `quad_lower_bound_Y`, `universal_linear_lower_bound`, `universal_upper_bound`, `graph_threshold_pos_iff`.

### Python symbolic and numerical checks

```sh
python3 verify_o34.py
```

SymPy checks the profile identities, collision, contraction, independent permutations, midpoint differences and rational witness from §6.3. The script compares six LPs with directional searches at four base points and checks the additive formula against numerical bisection. `certify_global_threshold` returns floating-point search estimates and a split count. Use Theorem 6.3 for the exact threshold program.

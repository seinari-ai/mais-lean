# MAIS-O57 Solution Bundle

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Affirmative resolution of **MAIS-O57**: at common weight decay $\lambda = \frac{1}{2000\sqrt{2}}$ ($\kappa = \frac{3}{50}$) and width $m = 128$, Clarke gradient flow on $S_5$ multiplication charges all **8 subsets** of $\{\mathrm{sgn}, \mathrm{std}, \rho_{(2,2,1)}\}$ — including **6 faithful 100%-accurate circuits**, the partial parity circuit $\{\mathrm{sgn}\}$, and the all-inactive open cone $\emptyset$ — with probability strictly bounded away from zero as $t \to \infty$, for every initialization scale $\tau > 0$ and every spectral threshold $\varepsilon \in (0, \tfrac{1}{20})$. We also establish the exact sharp critical weight-decay threshold $\lambda_{\mathrm{crit}}(S_5) = \frac{1}{480\sqrt{2}}$ ($\kappa_{\mathrm{crit}} = \tfrac{1}{4}$), attained by $A_5$.

## Files

- `PROOF_NOTE.md` — Complete mathematical proof, exact constants, 8-circuit table, explicit paper-vs-Lean bridge inventory, and references.
- `MAIS_O57_Algebra.lean` — Lean 4.33.0 formalization of $S_5$ group operations, character table, subgroup cell counts, faithful width-128 obstructions, norm completion, positive neuron splitting, double-coset cancellation, and end-to-end proof of the exact sharp critical threshold $\lambda_{\mathrm{crit}}(S_5) = \frac{1}{480\sqrt{2}}$ (`s5_sharp_critical_threshold`, `a5_parity_attains_critical_threshold`, `s5_global_collapse_above_threshold`, `a5_parity_beats_origin_below_threshold`).
- `MAIS_O57_Faithful.lean` — Lean 4.33.0 formalization of interval-certified existence, full-space output gradient vanishing, full-space Clarke input stationarity with strictly interior slopes $\sigma \in (0, 9/10)$ and $D > 0$ on tied gates, 3D-to-1D spectral weights, global face minimality for all $t_\nu \ge 0$ (`global_face_minimality`), exact full-space local minimality (`full_space_local_minimizer`), width-128 positive-split assembly (`assemble_width128_local_minimizer`, `width128_local_min_C1_5S4` through `width128_local_min_C7_A5`), explicit open-cone exponential-decay path (`all_inactive_cone_invariant`), and the aggregate conjunction theorem `MAIS_O57_all_eight_subsets_at_common_decay`.
- `scripts/verify_mais_o57.py` — Standalone Python/NumPy numerical corroboration on the full $120 \times 120 \times 120$ multiplication table: checks positively split width-128 realizations of `C1`–`C7` (gradient residuals $< 10^{-14}$, 100% accuracy and logit margins $> 0.17$ on `C1`–`C6`, tied-gate slopes and $D > 0$, explicit 3D character support assertions), concrete open-cone trajectory checks for `C8`, and parity-loss examples on both sides of the sharp collapse threshold $\lambda_{\mathrm{crit}} = \frac{1}{480\sqrt{2}}$ ($\kappa_{\mathrm{crit}} = \tfrac{1}{4}$).

## Verification Commands

### Lean 4.33.0 (`--trust=0`, Mathlib environment)
```sh
lake env lean --trust=0 MAIS_O57_Algebra.lean
lake env lean --trust=0 MAIS_O57_Faithful.lean
```
Both files compile with exit code 0, zero proof holes, zero warnings, and depend only on standard axioms `[propext, Classical.choice, Quot.sound]`.

### Standalone Numerical Corroboration
```sh
python3 scripts/verify_mais_o57.py
```
Runs in ~6 seconds and corroborates all 8 subsets at width 128 and two examples straddling the collapse threshold on the complete $120 \times 120 \times 120$ multiplication table.

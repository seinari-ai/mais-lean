# MAIS-O38 — Sharp Polynomial and Universal Sample Complexity for Dictionary Uniqueness

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Results

`PROOF_NOTE.md` resolves MAIS-O38 (MAIS-A3, Problem 4.8) affirmatively and strengthens the sample complexity, quantifier strength, constructivity, and lower bounds across all regimes ($m \ge 2$, $1 \le k < m$, $n \ge 2k$, $d = \min(n, m)$):

- **Sharp almost-every-$A$ uniqueness (Theorem 1):** $N = m$ ($k = 1$), $N = m(d - 1) + 1$ ($2 \le k \le m - 2$, giving $m(2k - 1) + 1$ at $n = 2k$ and $O(m \log m)$ at $k = \lceil\log m\rceil$), and $N = m^2$ ($k = m - 1$ and uniformly over all $n \ge 2k$, improving the open candidate $m^3 + 2m$ by a factor of $m$).
- **Universal uniqueness over every spark-$k$ matrix $A$ (Theorem 2):** zero excluded null set of dictionaries, with $N = m$ ($k = 1$), $N = m(m - 1) + 1$ ($m/2 \le k \le m - 2$), $N = m^2$ ($k = m - 1$), and $N = m(\lfloor m^2/4 \rfloor + k + 1)$ ($2 \le k < m/2$, or $m(2k(m - 2k) + k + 1)$ at $n = 2k$).
- **Explicit closed-form codes:** achieved both by explicit algebraically independent coefficients $c_j = e^{2^{j/(kN+1)}}$ (Lindemann–Weierstrass, via transcendence-degree avoidance) and by Lebesgue-almost every coefficient array (via Hausdorff-measure nullity of locally Lipschitz maps and Tonelli).
- **Exact lower bounds and boundary theorem (Theorems 3–5):** universal lower bound $N \ge \lceil m(m-1)/(m-k) \rceil$ for all $1 \le k < m$; sharpened $N \ge m(m-1) + 1$ at $k = m - 1$ ($m \ge 3$), proving $N = m^2$ has the sharp $k$-uniform exponent $2$ and leading constant $1$; exact $N^*(3, 2) = 7$ achieved universally by seven explicit integer codes; and impossibility for all $k \ge m$ requiring only two linearly independent columns.

## Verification

Run in any Lean 4.33.0 project with Mathlib v4.33.0:

```sh
lake env lean --trust=0 DictionaryUniqueness.lean
```

All 21 exported theorems compile with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

- Definitions & reductions: `uniquelyCoded_iff_matrix`, `spark_unique_kSparse`, `spark_distinct_samples`, `spark_colSpan_iInf`, `proj_reduction_to_range`.
- Cyclic-window combinatorics: `cyclic_window_inter_card_bound`, `cyclic_window_full_uniqueness`, `cyclic_window_unused_bound`.
- Dimension inequalities: `dim_bound_fixed_d`, `dim_bound_k_eq_m_sub_1`, `dim_bound_universal`.
- Elimination engines: `failed_sample_rational_param`, `volume_image_eq_zero_of_locallyLipschitz`, `tonelli_null_swap`, `algebraicIndependent_not_subset_adjoin`.
- Sharpness, lower bounds, & boundary: `k_eq_one_universal`, `boundary_k_ge_m`, `lower_bound_rank1_perturbation`, `exact_m3_k2_seven_codes`, `dual_basis_swap_nonvanishing`, `three_cycle_swap_nonvanishing`.

Run the independent numerical and combinatorial checks:

```sh
python3 verify_o38.py
```

## Files

- `PROOF_NOTE.md` — full self-contained mathematical proof note.
- `DictionaryUniqueness.lean` — Lean 4.33.0 formal verification of all 21 pillars.
- `verify_o38.py` — reproducible combinatorial and numerical verification script.
- `README.md` — summary and verification instructions.

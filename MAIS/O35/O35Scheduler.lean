/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import MAIS.O35.O35Exponent

/-!
# MAIS-O35: the width-equalising scheduler bound for coordinate (pin) queries

For coordinate thresholds ("pins") with an adaptive scheduler, a large-deviation heuristic
says nature pays `(1 + Σᵢ D(qᵢ‖z)/C(qᵢ)) / (Σᵢ 1/C(qᵢ))` per answer when the queries on
coordinate `i` carry flip fraction `qᵢ` and the scheduler equalises posterior widths.
`scheduler_bound` shows this is never below `E0 (1/3) z`, the conjectured sharp exponent.
Equality holds at `qᵢ = tilt (1/3) z` (`scheduler_tight`). So, granting the heuristic, the
adaptive pin exponent is `E0 (1/3) z`. A fixed schedule only gets `E0 1 z / 3`, which is
strictly smaller (`MAIS.O35.timeshare_lt`).
-/

open Real

namespace MAIS.O35

theorem scheduler_bound {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (q : Fin 3 → ℝ)
    (hq0 : ∀ i, 0 < q i) (hq1 : ∀ i, q i < 1) (hc : ∀ i, 0 < cap (q i)) :
    E0 (1 / 3) z * ∑ i, 1 / cap (q i) ≤ 1 + ∑ i, kl (q i) z / cap (q i) := by
  have h : ∀ i, E0 (1 / 3) z * (1 / cap (q i)) ≤ kl (q i) z / cap (q i) + 1 / 3 := by
    intro i
    have := E0_le (ρ := 1 / 3) (by norm_num) hz0 hz1 (hq0 i) (hq1 i)
    rw [mul_one_div, div_le_iff₀ (hc i), add_mul, div_mul_cancel₀ _ (hc i).ne']
    linarith
  rw [Finset.mul_sum]
  calc ∑ i, E0 (1 / 3) z * (1 / cap (q i))
      ≤ ∑ i : Fin 3, (kl (q i) z / cap (q i) + 1 / 3) := Finset.sum_le_sum (fun i _ => h i)
    _ = 1 + ∑ i, kl (q i) z / cap (q i) := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Equality at equal tilts: the bound of `scheduler_bound` is attained. -/
theorem scheduler_tight {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1)
    (hc : 0 < cap (tilt (1 / 3) z)) :
    E0 (1 / 3) z * ∑ _i : Fin 3, 1 / cap (tilt (1 / 3) z)
      = 1 + ∑ _i : Fin 3, kl (tilt (1 / 3) z) z / cap (tilt (1 / 3) z) := by
  have e := E0_eq_at_tilt (ρ := 1 / 3) (by norm_num) hz0 hz1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e]
  generalize kl (tilt (1 / 3) z) z = k
  generalize cap (tilt (1 / 3) z) = c at hc ⊢
  have hc0 : c ≠ 0 := hc.ne'
  rw [mul_one_div, div_eq_mul_inv, div_eq_mul_inv]
  have : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  linear_combination this

end MAIS.O35

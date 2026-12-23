import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# MAIS-O69: Sharp Gaussian-Localization Window and Exact Transitional Limit

This file machine-checks the exact algebraic, Gamma-function, Gaussian-integral,
suppression-bound, and asymptotic-ratio pillars resolving **MAIS-O69**
(MAIS-A6, Problem 6.1):

Model: `μ(w₁, w₂) = (w₁ - 1) * (w₁² + w₂²)²`, `w* = (1, 0)`, `W = {‖w‖ ≤ 3}`,
`t_n = n / log n`, `D_n = γ_n - (1/2) log t_n - log log t_n`.

Verified theorems:
1. `loss_diff_completed_square`: exact identity relating the empirical log-likelihood
   difference `n(L_n(w) - L_n(w*)) / log n` to the completed-square energy
   `(t/2)(μ(w) - a)² - t a² / 2` (`a = Z / √n`).
2. `mu_sq_bound_on_W` & `outer_energy_lower_bound`: uniform upper bound `μ(w)² ≤ 324²`
   on `W = {‖w‖ ≤ 3}` and uniform lower bound `(γ/2)‖w - w*‖² ≥ γ δ² / 2` outside `B_δ(w*)`.
3. `origin_gamma_moment_ratio`: `Γ(5/4) / Γ(1/4) = 1/4` (exact origin-chart local
   learning coefficient).
4. `line_gaussian_moment_ratio`: exact Gaussian integral ratio
   `(t/2) * (∫ u² exp(-((t+γ)/2) u²)) / (∫ exp(-((t+γ)/2) u²)) = t / (2(t + γ)) = 1 / (2(1 + γ/t))`.
5. `transition_ratio_exact`: exact algebraic identity
   `((π/4) * 2^(1/4) * Γ(1/4) * t^(-1/4) * exp(-γ/2)) / (2π * (t * γ)^(-1/2)) = R_s * √(1 + (2 log log t + 2 s) / log t)`
   at `γ = (1/2) log t + log log t + s`, where `R_s = 2^(-13/4) * Γ(1/4) * exp(-s/2)`.
6. `mixture_formula_properties`: `(1/2 + (1/4) R) / (1 + R) = (2 + R) / (4(1 + R))`,
   strictly between `1/4` and `1/2` for all `R > 0`, and strictly increasing in `s ∈ ℝ`.
-/

namespace GaussianLocalization

open MeasureTheory Real

/-- Model mean function `μ(w₁, w₂) = (w₁ - 1) (w₁² + w₂²)²`. -/
def mu (w₁ w₂ : ℝ) : ℝ := (w₁ - 1) * (w₁ ^ 2 + w₂ ^ 2) ^ 2

/-- Reference point `w* = (1, 0)` vanishes under `μ`. -/
lemma mu_at_star : mu 1 0 = 0 := by unfold mu; ring

/-- Origin `(0, 0)` vanishes under `μ`. -/
lemma mu_at_origin : mu 0 0 = 0 := by unfold mu; ring

/-- Zero set characterization: `μ(w₁, w₂) = 0 ↔ w₁ = 1 ∨ (w₁ = 0 ∧ w₂ = 0)`. -/
theorem mu_zero_set (w₁ w₂ : ℝ) :
    mu w₁ w₂ = 0 ↔ w₁ = 1 ∨ (w₁ = 0 ∧ w₂ = 0) := by
  unfold mu
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · left; linarith
    · right
      have hsum : w₁ ^ 2 + w₂ ^ 2 = 0 := sq_eq_zero_iff.mp h2
      have hw1 : w₁ ^ 2 = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
      have hw2 : w₂ ^ 2 = 0 := by nlinarith [sq_nonneg w₁, sq_nonneg w₂]
      exact ⟨sq_eq_zero_iff.mp hw1, sq_eq_zero_iff.mp hw2⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> ring

/-- Exact completed-square identity for the tempered empirical log-likelihood ratio. -/
theorem loss_diff_completed_square (t a m : ℝ) :
    (t / 2) * m ^ 2 - t * a * m = (t / 2) * (m - a) ^ 2 - (t / 2) * a ^ 2 := by
  ring

/-- Uniform bound on `|μ(w)|` over the parameter disk `W = {w₁² + w₂² ≤ 9}`. -/
theorem mu_abs_le_on_disk {w₁ w₂ : ℝ} (hW : w₁ ^ 2 + w₂ ^ 2 ≤ 9) :
    |mu w₁ w₂| ≤ 324 := by
  unfold mu
  have hw1_sq : w₁ ^ 2 ≤ 9 := by linarith [sq_nonneg w₂]
  have hw1_abs : |w₁| ≤ 3 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1 : |w₁ - 1| ≤ 4 := by
    rcases abs_le.mp hw1_abs with ⟨hl, hr⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (w₁ ^ 2 + w₂ ^ 2) ^ 2 ≤ 81 := by
    have hnn : 0 ≤ w₁ ^ 2 + w₂ ^ 2 := by positivity
    nlinarith
  rw [abs_mul, abs_of_nonneg (sq_nonneg (w₁ ^ 2 + w₂ ^ 2))]
  nlinarith [abs_nonneg (w₁ - 1)]

/-- Uniform Gaussian-pin suppression lower bound outside the disk of radius `δ` around `w* = (1, 0)`. -/
theorem outer_energy_lower_bound {t γ δ w₁ w₂ a : ℝ}
    (ht : 0 ≤ t) (hγ : 0 ≤ γ) (hout : δ ^ 2 ≤ (w₁ - 1) ^ 2 + w₂ ^ 2) :
    (γ / 2) * δ ^ 2 ≤ (t / 2) * (mu w₁ w₂ - a) ^ 2 + (γ / 2) * ((w₁ - 1) ^ 2 + w₂ ^ 2) := by
  have h1 : 0 ≤ (t / 2) * (mu w₁ w₂ - a) ^ 2 := by positivity
  have h2 : (γ / 2) * δ ^ 2 ≤ (γ / 2) * ((w₁ - 1) ^ 2 + w₂ ^ 2) := by nlinarith
  linarith

/-! ### Exact Origin-Chart Gamma Moment Ratio -/

/-- Exact origin-chart moment ratio `Γ(5/4) / Γ(1/4) = 1/4`. -/
theorem origin_gamma_moment_ratio :
    Real.Gamma (5 / 4 : ℝ) / Real.Gamma (1 / 4 : ℝ) = 1 / 4 := by
  have hpos : (0 : ℝ) < 1 / 4 := by norm_num
  have hne : Real.Gamma (1 / 4 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  have hrec : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num]
    exact Real.Gamma_add_one hpos.ne'
  rw [hrec]
  field_simp [hne]

/-! ### Exact Line-Chart Gaussian Moment Ratio -/

/-- Exact Gaussian integral ratio on the regular line chart:
`(t/2) * (∫ u² exp(-((t+γ)/2) u²)) / (∫ exp(-((t+γ)/2) u²)) = t / (2(t + γ))`. -/
theorem line_gaussian_moment_ratio {t γ : ℝ} (ht : 0 < t) (hγ : 0 < γ) :
    (t / 2) * ((∫ u : ℝ, u ^ 2 * Real.exp (-((t + γ) / 2) * u ^ 2)) /
      (∫ u : ℝ, Real.exp (-((t + γ) / 2) * u ^ 2))) = t / (2 * (t + γ)) := by
  set b : ℝ := (t + γ) / 2
  have hb : 0 < b := by positivity
  -- Integration by parts on `F(u) = -(2 * b)⁻¹ * u * exp(-b * u^2)`.
  have hderiv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(2 * b)⁻¹ * x * Real.exp (-b * x ^ 2))
      (u ^ 2 * Real.exp (-b * u ^ 2) - (2 * b)⁻¹ * Real.exp (-b * u ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -(2 * b)⁻¹ * x) (-(2 * b)⁻¹) u := by
      simpa using (hasDerivAt_id u).const_mul (-(2 * b)⁻¹)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
        (Real.exp (-b * u ^ 2) * (-b * (2 * u))) u := by
      have hp : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * u)) u := by
        simpa [pow_one] using (hasDerivAt_pow 2 u).const_mul (-b)
      exact hp.exp
    refine (h1.mul h2).congr_deriv ?_
    have h2b : 2 * b ≠ 0 := by linarith
    have hmul : -(2 * b)⁻¹ * u * (Real.exp (-b * u ^ 2) * (-b * (2 * u))) =
        ((2 * b)⁻¹ * (2 * b)) * (u ^ 2 * Real.exp (-b * u ^ 2)) := by ring
    rw [hmul, inv_mul_cancel₀ h2b]
    ring
  have hint1 : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-b * u ^ 2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  have hint2 : Integrable (fun u : ℝ => (2 * b)⁻¹ * Real.exp (-b * u ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have htend_top : Filter.Tendsto (fun x : ℝ => -(2 * b)⁻¹ * x * Real.exp (-b * x ^ 2))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) Filter.atTop (nhds 0) := by
      have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (1 : ℝ)
      have hexp_half : Filter.Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        exact this.congr fun x => by dsimp; congr 1; ring
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-b * x ^ 2)) Filter.atTop (nhds 0) :=
        ho.trans_tendsto hexp_half
      exact h1.congr' (Filter.eventually_atTop.mpr ⟨0, fun x _ => by simp [Real.rpow_one]⟩)
    simpa [mul_assoc] using h0.const_mul (-(2 * b)⁻¹)
  have htend_bot : Filter.Tendsto (fun x : ℝ => -(2 * b)⁻¹ * x * Real.exp (-b * x ^ 2))
      Filter.atBot (nhds 0) := by
    have hneg : Filter.Tendsto (fun x : ℝ => -(-(2 * b)⁻¹ * (-x) * Real.exp (-b * (-x) ^ 2)))
        Filter.atBot (nhds (-0)) :=
      (htend_top.comp Filter.tendsto_neg_atBot_atTop).neg
    simpa [neg_sq] using hneg
  have hibp : ∫ u : ℝ, (u ^ 2 * Real.exp (-b * u ^ 2) - (2 * b)⁻¹ * Real.exp (-b * u ^ 2)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) htend_bot htend_top
  rw [integral_sub hint1 hint2, integral_const_mul] at hibp
  have hnum : ∫ u : ℝ, u ^ 2 * Real.exp (-b * u ^ 2) =
      (2 * b)⁻¹ * ∫ u : ℝ, Real.exp (-b * u ^ 2) := by linarith
  have hden_pos : 0 < ∫ u : ℝ, Real.exp (-b * u ^ 2) := by
    rw [integral_gaussian b]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']
  have htg : t + γ ≠ 0 := by linarith
  simp only [b]
  field_simp [htg]

/-- Equivalent normalized form `t / (2(t + γ)) = 1 / (2(1 + γ/t))`. -/
theorem line_limit_normalized {t γ : ℝ} (ht : 0 < t) (hγ : 0 ≤ γ) :
    t / (2 * (t + γ)) = 1 / (2 * (1 + γ / t)) := by
  have htg : t + γ ≠ 0 := by linarith
  have h1 : 1 + γ / t ≠ 0 := by positivity
  field_simp [ht.ne', htg, h1]

/-! ### Exact Transitional Ratio `R_s = 2^(-13/4) Γ(1/4) exp(-s/2)` -/

/-- Exact transitional ratio constant `R_s = 2^(-13/4) * Γ(1/4) * exp(-s/2)`. -/
noncomputable def R_trans (s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(13 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) * Real.exp (-s / 2)

lemma R_trans_pos (s : ℝ) : 0 < R_trans s := by
  unfold R_trans
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(13 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hg : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have he : 0 < Real.exp (-s / 2) := Real.exp_pos _
  positivity

/-- Exact algebraic factorization of the leading chart-mass ratio `Z_orig / Z_line`
at the transitional scaling `γ = (1/2) log t + log log t + s`. -/
theorem transition_ratio_exact {t s : ℝ} (ht : Real.exp 1 < t)
    (hγ : 0 < (1 / 2 : ℝ) * Real.log t + Real.log (Real.log t) + s) :
    let γ := (1 / 2 : ℝ) * Real.log t + Real.log (Real.log t) + s
    ((Real.pi / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
        t ^ (-(1 / 4 : ℝ)) * Real.exp (-γ / 2)) /
      (2 * Real.pi * t ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ))) =
    R_trans s * Real.sqrt (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) := by
  have htpos : 0 < t := lt_trans (Real.exp_pos 1) ht
  have hlogt : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) ht
  have hlogt_pos : 0 < Real.log t := by linarith
  dsimp only
  set γ := (1 / 2 : ℝ) * Real.log t + Real.log (Real.log t) + s
  -- Factor `exp(-γ / 2) = t^(-1/4) * (log t)^(-1/2) * exp(-s/2)`.
  have hexp : Real.exp (-γ / 2) =
      t ^ (-(1 / 4 : ℝ)) * (Real.log t) ^ (-(1 / 2 : ℝ)) * Real.exp (-s / 2) := by
    have hsplit : -γ / 2 = (-(1 / 4 : ℝ)) * Real.log t + (-(1 / 2 : ℝ)) * Real.log (Real.log t) + (-s / 2) := by
      simp only [γ]; ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    rw [Real.rpow_def_of_pos htpos, Real.rpow_def_of_pos hlogt_pos]
    congr 1; congr 1 <;> congr 1 <;> ring
  -- Combine powers of `t`: `t^(-1/4) * t^(-1/4) / t^(-1/2) = 1`.
  have ht_pow : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add htpos]; norm_num
  -- Combine powers of `2`: `(2^(1/4) / 8) * (1 / √2) = 2^(-13/4)`.
  have h2_pow : ((2 : ℝ) ^ (1 / 4 : ℝ) / 8) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(13 / 4 : ℝ)) := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  -- Express `γ^(1/2) * (log t)^(-1/2) = 2^(-1/2) * √(1 + (2 log log t + 2 s) / log t)`.
  have hγ_ratio : (Real.log t) ^ (-(1 / 2 : ℝ)) / γ ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) := by
    have hγ_eq : γ = (1 / 2 : ℝ) * Real.log t * (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) := by
      simp only [γ]; field_simp [hlogt_pos.ne']; ring
    have hfac_pos : 0 < 1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t := by
      have : 0 < (1 / 2 : ℝ) * Real.log t * (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) := by
        rw [← hγ_eq]; exact hγ
      nlinarith
    rw [Real.rpow_neg hlogt_pos.le, Real.rpow_neg hγ.le, div_inv_eq_mul, inv_mul_eq_div]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_div hγ.le]
    rw [hγ_eq, show (1 / 2 : ℝ) * Real.log t * (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) / Real.log t =
        (1 / 2 : ℝ) * (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) by
      field_simp [hlogt_pos.ne']]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  -- Assemble the full ratio.
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have htp : t ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos htpos _).ne'
  have hγp : γ ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hγ _).ne'
  rw [hexp]
  calc ((Real.pi / 4) * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) *
          t ^ (-(1 / 4 : ℝ)) * (t ^ (-(1 / 4 : ℝ)) * (Real.log t) ^ (-(1 / 2 : ℝ)) * Real.exp (-s / 2))) /
        (2 * Real.pi * t ^ (-(1 / 2 : ℝ)) * γ ^ (-(1 / 2 : ℝ)))
      = ((2 : ℝ) ^ (1 / 4 : ℝ) / 8) * Real.Gamma (1 / 4 : ℝ) * Real.exp (-s / 2) *
          ((t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) / t ^ (-(1 / 2 : ℝ))) *
          ((Real.log t) ^ (-(1 / 2 : ℝ)) / γ ^ (-(1 / 2 : ℝ))) := by
        field_simp [hpi, htp, hγp]; ring
    _ = ((2 : ℝ) ^ (1 / 4 : ℝ) / 8) * Real.Gamma (1 / 4 : ℝ) * Real.exp (-s / 2) * 1 *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t)) := by
        rw [ht_pow, div_self htp, hγ_ratio]
    _ = R_trans s * Real.sqrt (1 + (2 * Real.log (Real.log t) + 2 * s) / Real.log t) := by
        unfold R_trans
        rw [← h2_pow]
        ring

/-! ### Exact Mixture Limit Formula and Monotonicity -/

/-- Exact transitional limit identity and strict bounds `(1/4, 1/2)`. -/
theorem mixture_formula_properties {R : ℝ} (hR : 0 < R) :
    ((1 / 2 : ℝ) + (1 / 4 : ℝ) * R) / (1 + R) = (2 + R) / (4 * (1 + R)) ∧
    (1 / 4 : ℝ) < (2 + R) / (4 * (1 + R)) ∧
    (2 + R) / (4 * (1 + R)) < 1 / 2 := by
  have h1R : 0 < 1 + R := by linarith
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h1R.ne']; ring
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- The transitional limit `(2 + R_s) / (4(1 + R_s))` is strictly increasing in `s ∈ ℝ`. -/
theorem transitional_limit_strictMono {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    (2 + R_trans s₁) / (4 * (1 + R_trans s₁)) <
      (2 + R_trans s₂) / (4 * (1 + R_trans s₂)) := by
  have hR1 : 0 < R_trans s₁ := R_trans_pos s₁
  have hR2 : 0 < R_trans s₂ := R_trans_pos s₂
  have hRlt : R_trans s₂ < R_trans s₁ := by
    unfold R_trans
    have hexp : Real.exp (-s₂ / 2) < Real.exp (-s₁ / 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hfac : 0 < (2 : ℝ) ^ (-(13 / 4 : ℝ)) * Real.Gamma (1 / 4 : ℝ) := by
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(13 / 4 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hg : 0 < Real.Gamma (1 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      positivity
    exact mul_lt_mul_of_pos_left hexp hfac
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

#print axioms mu_zero_set
#print axioms loss_diff_completed_square
#print axioms mu_abs_le_on_disk
#print axioms outer_energy_lower_bound
#print axioms origin_gamma_moment_ratio
#print axioms line_gaussian_moment_ratio
#print axioms line_limit_normalized
#print axioms transition_ratio_exact
#print axioms mixture_formula_properties
#print axioms transitional_limit_strictMono

end GaussianLocalization

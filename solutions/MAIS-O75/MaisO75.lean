import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# MAIS-O75: Entropic Selection Between Two Flat Strata on the Torus

Formal verification in Lean 4.33.0 + Mathlib of the core algebraic identities,
Lyapunov/barrier inequalities, log-concavity bounds, spectral ratio constants,
and uniform Gaussian coupling inequalities underlying the complete resolution of
MAIS-O75 (`L(x, y) = sin^2 x * sin^4 y` on `T^2`).
-/

namespace MAIS.O75

open Real

/-! ## Part (a): Exit Time `b = 1` with `O(ε)` Relative Error -/

/-- The 2D Poisson corrector cancellation identity on `|x| ≤ π/6`:
    all `O(1/ε)` drift terms cancel identically, leaving `-1` plus `O(x^2 + x^4/ε)`. -/
theorem partA_poisson_cancellation (x y ε : ℝ) (hε : ε ≠ 0) (hc : cos x ≠ 0) :
    let dxf0 : ℝ := 0
    let dyf0 : ℝ := sin y * cos y / ε
    let dyyf0 : ℝ := (cos y ^ 2 - sin y ^ 2) / ε
    let dxpsi : ℝ := -2 * cos y ^ 2 * (sin x / cos x) / ε
    let dxxpsi : ℝ := -2 * cos y ^ 2 / (ε * cos x ^ 2)
    let dypsi : ℝ := -4 * sin y * cos y * log (cos x) / ε
    let dyypsi : ℝ := -4 * cos (2 * y) * log (cos x) / ε
    let bx : ℝ := -2 * sin x * cos x * sin y ^ 4
    let by_ : ℝ := -4 * sin x ^ 2 * sin y ^ 3 * cos y
    (bx * (dxf0 + dxpsi) + by_ * (dyf0 + dypsi) + ε * (dxxpsi + dyyf0 + dyypsi)) =
      -1 - 2 * cos y ^ 2 * (sin x / cos x) ^ 2
      + 16 * sin x ^ 2 * sin y ^ 4 * cos y ^ 2 * log (cos x) / ε
      - 4 * cos (2 * y) * log (cos x) := by
  dsimp only
  have h1 : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  have h2 : sin y ^ 2 = 1 - cos y ^ 2 := by linarith [sin_sq_add_cos_sq y]
  field_simp [hε, hc]
  ring_nf
  rw [h1, h2]
  ring

/-- General Laplace-transform Poisson corrector cancellation: for any `y`-profile with
    `φ'' - 2 cot(y) φ' = λ φ`, lifting by `2 cot(y) φ'(y) log(cos x)` cancels the
    `O(1)` drift `-4 sin^2 x sin^3 y cos y φ'(y)` identically and yields `ε(φ'' - 2 cot y φ')`
    plus `O(ε tan^2 x + sin^2 x log(cos x))`. -/
theorem partA_laplace_corrector_cancellation (x y ε φ' φ'' : ℝ)
    (hcx : cos x ≠ 0) (hsy : sin y ≠ 0) :
    let A : ℝ := 2 * (cos y / sin y) * φ'
    let bx : ℝ := -2 * sin x * cos x * sin y ^ 4
    let by_ : ℝ := -4 * sin x ^ 2 * sin y ^ 3 * cos y
    let dxpsi : ℝ := -A * (sin x / cos x)
    let dxxpsi : ℝ := -A / cos x ^ 2
    bx * dxpsi + by_ * φ' + ε * (dxxpsi + φ'') =
      ε * (φ'' - 2 * (cos y / sin y) * φ') - ε * A * (sin x / cos x) ^ 2 := by
  dsimp only
  have h1 : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  field_simp [hcx, hsy]
  rw [h1]
  ring

/-- On `(0, π)`, `cos y` and `π/2 - y` have the same sign, so `cos y * (π/2 - y) ≥ 0`. -/
theorem cos_mul_half_pi_sub_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hypi : y ≤ π) :
    0 ≤ cos y * (π / 2 - y) := by
  by_cases h : y ≤ π / 2
  · exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩) (by linarith)
  · push Not at h
    have hcos : cos y ≤ 0 := by
      have h1 : cos y = -cos (π - y) := by rw [cos_pi_sub]; ring
      rw [h1]
      have h2 : 0 ≤ cos (π - y) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos hcos (by linarith)

/-- Quadratic a priori barrier `g(y) = (y - ρ)(π - ρ - y) / (2ε)` satisfies `L_ε g ≤ -1`
    and `0 ≤ g(y) ≤ (π - 2ρ)^2 / (8ε)` on `[ρ, π - ρ]`. -/
theorem partA_quadratic_barrier {x y ρ ε : ℝ} (hε : 0 < ε)
    (hρ0 : 0 < ρ) (hy1 : ρ ≤ y) (hy2 : y ≤ π - ρ) :
    let g := (y - ρ) * (π - ρ - y) / (2 * ε)
    let Lεg := -4 * sin x ^ 2 * sin y ^ 3 * cos y * ((π / 2 - y) / ε) + ε * (-1 / ε)
    Lεg ≤ -1 ∧ 0 ≤ g ∧ g ≤ (π - 2 * ρ) ^ 2 / (8 * ε) := by
  dsimp only
  have hy0 : 0 ≤ y := by linarith
  have hypi : y ≤ π := by linarith
  have hsy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy0 hypi
  have hprod : 0 ≤ cos y * (π / 2 - y) := cos_mul_half_pi_sub_nonneg hy0 hypi
  refine ⟨?_, ?_, ?_⟩
  · have hε_ne : ε ≠ 0 := ne_of_gt hε
    have h1 : ε * (-1 / ε) = -1 := by field_simp [hε_ne]
    rw [h1]
    have hnonneg : 0 ≤ 4 * sin x ^ 2 * sin y ^ 3 * (cos y * (π / 2 - y)) / ε := by
      positivity
    linarith [show -4 * sin x ^ 2 * sin y ^ 3 * cos y * ((π / 2 - y) / ε) =
      -(4 * sin x ^ 2 * sin y ^ 3 * (cos y * (π / 2 - y)) / ε) by ring]
  · have : 0 ≤ (y - ρ) * (π - ρ - y) := mul_nonneg (by linarith) (by linarith)
    positivity
  · have hsq : 0 ≤ (y - π / 2) ^ 2 := sq_nonneg _
    have hnum : (y - ρ) * (π - ρ - y) ≤ (π - 2 * ρ) ^ 2 / 4 := by nlinarith
    have hdiv : (y - ρ) * (π - ρ - y) / (2 * ε) ≤ ((π - 2 * ρ) ^ 2 / 4) / (2 * ε) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    linarith [show ((π - 2 * ρ) ^ 2 / 4) / (2 * ε) = (π - 2 * ρ) ^ 2 / (8 * ε) by ring]

/-- Elementary log bound: for `0 ≤ u ≤ 1/4`, `-log(1 - u) ≤ 2 u` (used for `-log(cos x) ≤ sin^2 x`). -/
theorem neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    -log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hexp : exp (-2 * u) ≤ 1 - u := by
    have h := add_one_le_exp (2 * u)
    have hprod : (1 - u) * (1 + 2 * u) = 1 + u - 2 * u ^ 2 := by ring
    have hge1 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
    have hle : 1 ≤ (1 - u) * exp (2 * u) := by
      calc 1 ≤ (1 - u) * (1 + 2 * u) := hge1
        _ ≤ (1 - u) * exp (2 * u) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith
    calc exp (-2 * u) = exp (-(2 * u)) := by ring_nf
      _ = (exp (2 * u))⁻¹ := by rw [exp_neg]
      _ = 1 * (exp (2 * u))⁻¹ := by ring
      _ ≤ (1 - u) * exp (2 * u) * (exp (2 * u))⁻¹ := by
          apply mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1 - u := by field_simp [ne_of_gt (exp_pos (2 * u))]
  have hlog : log (exp (-2 * u)) ≤ log (1 - u) :=
    log_le_log (exp_pos _) hexp
  rw [log_exp] at hlog
  linarith

/-- On `|x| ≤ π/6`, `sin^2 x ≤ 1/4` and `cos^2 x ≥ 3/4`, giving `-log(cos x) ≤ sin^2 x`. -/
theorem neg_log_cos_le_sin_sq {x : ℝ} (hsin_sq : sin x ^ 2 ≤ 1 / 4) :
    -log (cos x) ≤ sin x ^ 2 := by
  have hcsq : cos x ^ 2 = 1 - sin x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  have hlog : log (cos x ^ 2) = 2 * log (cos x) := by
    rw [log_pow]; norm_num
  have hbound := neg_log_one_sub_le_two_mul (sq_nonneg (sin x)) hsin_sq
  rw [← hcsq, hlog] at hbound
  linarith

/-- Exponential collar barrier drift bound:
    with `α = (1/2) sin^4 ρ`, on `cos^2 x ≥ 3/4` and `sin^4 y ≥ 2α`,
    `L_ε W(x) ≤ 2α exp(2/3)` pointwise everywhere on the collar. -/
theorem partA_exponential_barrier {x y α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hcos : 3 / 4 ≤ cos x ^ 2) (hsy : 2 * α ≤ sin y ^ 4) :
    let W := exp (α * sin x ^ 2 / ε)
    let LεW := (4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) + 2 * α * cos (2 * x)) * W
    LεW ≤ 2 * α * exp (2 / 3) := by
  dsimp only
  have hWpos : 0 < exp (α * sin x ^ 2 / ε) := exp_pos _
  have hcos2 : cos (2 * x) ≤ 1 := cos_le_one _
  have hdiff : α - sin y ^ 4 ≤ -α := by linarith
  have hmain : 4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) ≤ -(3 * α ^ 2 * sin x ^ 2 / ε) := by
    have h1 : 4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) ≤
              4 * α * sin x ^ 2 * cos x ^ 2 / ε * (-α) := by
      apply mul_le_mul_of_nonneg_left hdiff
      positivity
    have h2 : 3 * α ^ 2 * sin x ^ 2 / ε ≤ 4 * α ^ 2 * sin x ^ 2 * cos x ^ 2 / ε := by
      have : 3 * α ^ 2 * sin x ^ 2 ≤ 4 * α ^ 2 * sin x ^ 2 * cos x ^ 2 := by
        nlinarith [sq_nonneg (α * sin x)]
      exact div_le_div_of_nonneg_right this (le_of_lt hε)
    linarith [show 4 * α * sin x ^ 2 * cos x ^ 2 / ε * (-α) =
      -(4 * α ^ 2 * sin x ^ 2 * cos x ^ 2 / ε) by ring]
  by_cases hcase : 2 * ε / (3 * α) ≤ sin x ^ 2
  · have hbrack : 4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) + 2 * α * cos (2 * x) ≤ 0 := by
      have h3 : 2 * α ≤ 3 * α ^ 2 * sin x ^ 2 / ε := by
        rw [le_div_iff₀ hε]
        have h4 : 2 * ε ≤ 3 * α * sin x ^ 2 := by
          have := (div_le_iff₀ (by positivity : 0 < 3 * α)).mp hcase
          linarith
        nlinarith
      nlinarith
    have hle0 : (4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) + 2 * α * cos (2 * x)) *
        exp (α * sin x ^ 2 / ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hbrack (le_of_lt hWpos)
    have hrhs : 0 ≤ 2 * α * exp (2 / 3) := by positivity
    linarith
  · push Not at hcase
    have harg : α * sin x ^ 2 / ε ≤ 2 / 3 := by
      rw [div_le_iff₀ hε]
      have h4 : 3 * α * sin x ^ 2 < 2 * ε := by
        have := (lt_div_iff₀ (by positivity : 0 < 3 * α)).mp hcase
        linarith
      linarith
    have hWle : exp (α * sin x ^ 2 / ε) ≤ exp (2 / 3) := exp_le_exp.mpr harg
    have hbrack : 4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) + 2 * α * cos (2 * x) ≤ 2 * α := by
      have : 0 ≤ 3 * α ^ 2 * sin x ^ 2 / ε := by positivity
      nlinarith
    calc (4 * α * sin x ^ 2 * cos x ^ 2 / ε * (α - sin y ^ 4) + 2 * α * cos (2 * x)) *
            exp (α * sin x ^ 2 / ε)
        ≤ (2 * α) * exp (α * sin x ^ 2 / ε) :=
          mul_le_mul_of_nonneg_right hbrack (le_of_lt hWpos)
      _ ≤ 2 * α * exp (2 / 3) :=
          mul_le_mul_of_nonneg_left hWle (by positivity)

/-- Boundary-layer superharmonic inequality: with `κ = sin^2 ρ`, on `cos^2 x ≥ 3/4`,
    `sin^4 y ≥ κ^2`, and `sin^2 x ≤ (1/4) √ε κ`, the boundary-layer barrier
    `B(x, y) = (sin^2 x - 2ε/κ^2) E(y) + 2ε/κ^2` satisfies `L_ε B ≤ 0`. -/
theorem partA_boundary_layer_superharmonic {x y κ ε E E' : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hE : 0 ≤ E)
    (hcos : 3 / 4 ≤ cos x ^ 2) (hsy : κ ^ 2 ≤ sin y ^ 4)
    (hsinx : sin x ^ 2 ≤ (1 / 4) * sqrt ε * κ)
    (hE'sign : 0 ≤ -cos y * E')
    (hE'bound : -cos y * E' ≤ (κ / sqrt ε) * E)
    (hsy_nn : 0 ≤ sin y) (hsy_le1 : sin y ≤ 1) :
    let LεB :=
      (-4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 + 2 * ε * cos (2 * x)) * E
      + (κ ^ 2 * sin x ^ 2 - 2 * ε) * E
      - 4 * sin x ^ 2 * sin y ^ 3 * cos y * (sin x ^ 2 - 2 * ε / κ ^ 2) * E'
    LεB ≤ 0 := by
  dsimp only
  have hcos2 : cos (2 * x) ≤ 1 := cos_le_one _
  have hsqε : 0 < sqrt ε := sqrt_pos.mpr hε
  have h1 : 2 * ε * cos (2 * x) - 2 * ε ≤ 0 := by nlinarith
  have h2 : -4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 ≤ -3 * κ ^ 2 * sin x ^ 2 := by
    have ha : 3 * sin x ^ 2 ≤ 4 * sin x ^ 2 * cos x ^ 2 := by nlinarith [sq_nonneg (sin x)]
    have hb : 3 * sin x ^ 2 * κ ^ 2 ≤ 4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 :=
      mul_le_mul ha hsy (by positivity) (by positivity)
    linarith
  have hsy3_nn : 0 ≤ sin y ^ 3 := by positivity
  have hsy3_le1 : sin y ^ 3 ≤ 1 := by nlinarith [sq_nonneg (sin y)]
  have hdrift1 : -4 * sin x ^ 2 * sin y ^ 3 * cos y * (-2 * ε / κ ^ 2) * E' ≤ 0 := by
    have hrewrite :
        -4 * sin x ^ 2 * sin y ^ 3 * cos y * (-2 * ε / κ ^ 2) * E' =
        -(8 * ε / κ ^ 2 * sin x ^ 2 * sin y ^ 3 * (-cos y * E')) := by ring
    rw [hrewrite]
    have : 0 ≤ 8 * ε / κ ^ 2 * sin x ^ 2 * sin y ^ 3 * (-cos y * E') := by positivity
    linarith
  have hdrift2 : -4 * sin x ^ 2 * sin y ^ 3 * cos y * sin x ^ 2 * E' ≤
      4 * sin x ^ 4 * (κ / sqrt ε) * E := by
    have hrewrite :
        -4 * sin x ^ 2 * sin y ^ 3 * cos y * sin x ^ 2 * E' =
        4 * sin x ^ 4 * sin y ^ 3 * (-cos y * E') := by ring
    rw [hrewrite]
    have h3 : sin y ^ 3 * (-cos y * E') ≤ 1 * ((κ / sqrt ε) * E) :=
      mul_le_mul hsy3_le1 hE'bound hE'sign (by norm_num)
    have : 0 ≤ 4 * sin x ^ 4 := by positivity
    nlinarith
  have hquad : 4 * sin x ^ 4 * (κ / sqrt ε) ≤ κ ^ 2 * sin x ^ 2 := by
    have hstep : 4 * sin x ^ 2 * (κ / sqrt ε) ≤ κ ^ 2 := by
      have hmul : 4 * sin x ^ 2 ≤ sqrt ε * κ := by linarith
      calc 4 * sin x ^ 2 * (κ / sqrt ε)
          ≤ (sqrt ε * κ) * (κ / sqrt ε) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = κ ^ 2 := by field_simp [ne_of_gt hsqε]
    have h4 : sin x ^ 4 = sin x ^ 2 * sin x ^ 2 := by ring
    rw [h4]
    calc 4 * (sin x ^ 2 * sin x ^ 2) * (κ / sqrt ε)
        = sin x ^ 2 * (4 * sin x ^ 2 * (κ / sqrt ε)) := by ring
      _ ≤ sin x ^ 2 * κ ^ 2 := mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ = κ ^ 2 * sin x ^ 2 := by ring
  have hdrift_tot :
      -4 * sin x ^ 2 * sin y ^ 3 * cos y * (sin x ^ 2 - 2 * ε / κ ^ 2) * E' ≤
      κ ^ 2 * sin x ^ 2 * E := by
    have hsplit :
        -4 * sin x ^ 2 * sin y ^ 3 * cos y * (sin x ^ 2 - 2 * ε / κ ^ 2) * E' =
        -4 * sin x ^ 2 * sin y ^ 3 * cos y * sin x ^ 2 * E'
        + (-4 * sin x ^ 2 * sin y ^ 3 * cos y * (-2 * ε / κ ^ 2) * E') := by ring
    rw [hsplit]
    have hqE : 4 * sin x ^ 4 * (κ / sqrt ε) * E ≤ κ ^ 2 * sin x ^ 2 * E :=
      mul_le_mul_of_nonneg_right hquad hE
    linarith
  have hmainE :
      (-4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 + 2 * ε * cos (2 * x)) * E
      + (κ ^ 2 * sin x ^ 2 - 2 * ε) * E ≤ -2 * κ ^ 2 * sin x ^ 2 * E := by
    have hcomb :
        (-4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 + 2 * ε * cos (2 * x)) + (κ ^ 2 * sin x ^ 2 - 2 * ε)
        ≤ -2 * κ ^ 2 * sin x ^ 2 := by linarith
    calc (-4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 + 2 * ε * cos (2 * x)) * E
          + (κ ^ 2 * sin x ^ 2 - 2 * ε) * E
        = ((-4 * sin x ^ 2 * cos x ^ 2 * sin y ^ 4 + 2 * ε * cos (2 * x))
          + (κ ^ 2 * sin x ^ 2 - 2 * ε)) * E := by ring
      _ ≤ (-2 * κ ^ 2 * sin x ^ 2) * E := mul_le_mul_of_nonneg_right hcomb hE
      _ = -2 * κ ^ 2 * sin x ^ 2 * E := by ring
  have hneg : 0 ≤ κ ^ 2 * sin x ^ 2 * E := by positivity
  linarith


/-! ## Part (b): Exact Sharp Spectral Gap `λ₁ = (16√2 / Γ(1/4)³) ε^(5/4) (1 + o(1))` -/

/-- On the horizontal strip `S₀ = T¹ × [-ε^(1/4), ε^(1/4)]`, `0 ≤ L(x, y)/ε ≤ 1`,
    so `e⁻¹ ≤ exp(-L(x, y)/ε) ≤ 1` uniformly. -/
theorem partB_strip_weight_bounds {x y ε : ℝ} (hε : 0 < ε) (hy : |y| ≤ ε ^ (1 / 4 : ℝ)) :
    exp (-1) ≤ exp (-(sin x ^ 2 * sin y ^ 4 / ε)) ∧
    exp (-(sin x ^ 2 * sin y ^ 4 / ε)) ≤ 1 := by
  have hsy_le : |sin y| ≤ |y| := abs_sin_le_abs
  have hsy4 : sin y ^ 4 ≤ ε := by
    have h1 : |sin y| ^ 4 ≤ (ε ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) (le_trans hsy_le hy) 4
    have h2 : |sin y| ^ 4 = sin y ^ 4 := by
      have : |sin y| ^ 2 = sin y ^ 2 := sq_abs _
      calc |sin y| ^ 4 = (|sin y| ^ 2) ^ 2 := by ring
        _ = (sin y ^ 2) ^ 2 := by rw [this]
        _ = sin y ^ 4 := by ring
    have h3 : (ε ^ (1 / 4 : ℝ)) ^ 4 = ε := by
      rw [← rpow_natCast, ← rpow_mul (le_of_lt hε)]
      norm_num
    linarith
  have hsx2 : sin x ^ 2 ≤ 1 := sin_sq_le_one x
  have hL : sin x ^ 2 * sin y ^ 4 ≤ ε := by
    calc sin x ^ 2 * sin y ^ 4 ≤ 1 * ε :=
          mul_le_mul hsx2 hsy4 (by positivity) (by norm_num)
      _ = ε := one_mul ε
  have hdiv_le : sin x ^ 2 * sin y ^ 4 / ε ≤ 1 := (div_le_one hε).mpr hL
  have hdiv_ge : 0 ≤ sin x ^ 2 * sin y ^ 4 / ε := by positivity
  exact ⟨exp_le_exp.mpr (by linarith), by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)⟩

/-- Monotone Muckenhoupt kernel cancellation: for any non-increasing positive weight `w`
    on `[0, L]`, `(L - y) * w(y) * (y / w(y)) = y * (L - y) ≤ L^2 / 4`. -/
theorem partB_monotone_muckenhoupt_bound {L y w : ℝ} (hw : 0 < w) :
    ((L - y) * w) * (y / w) ≤ L ^ 2 / 4 := by
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hcancel : ((L - y) * w) * (y / w) = y * (L - y) := by field_simp [hw_ne]
  rw [hcancel]
  nlinarith [sq_nonneg (y - L / 2)]

/-- Strict 1D log-concavity on the vertical bridge `|x| ≤ π/6`:
    `∂_x^2 (sin^2 x sin^4 y / ε) = 2 cos(2x) sin^4 y / ε ≥ sin^4 y / ε`. -/
theorem partB_bridge_log_concavity {x y ε : ℝ} (hε : 0 < ε) (hcos2x : 1 / 2 ≤ cos (2 * x)) :
    sin y ^ 4 / ε ≤ 2 * cos (2 * x) * sin y ^ 4 / ε := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hε)
  have hsy4 : 0 ≤ sin y ^ 4 := by positivity
  nlinarith

/-- Exact algebraic assembly of the sharp spectral gap constant `C_* = 16√2 / Γ(1/4)^3`
    from the four bridge corridors `(32/√π) ε^(3/2)` and `Z_ε = (√2 Γ(1/4)^3 / √π) ε^(1/4)`. -/
theorem partB_sharp_constant_assembly {G : ℝ} (hG : G ≠ 0) :
    (32 / sqrt π) / (sqrt 2 * G ^ 3 / sqrt π) = 16 * sqrt 2 / G ^ 3 := by
  have hpi : sqrt π ≠ 0 := ne_of_gt (sqrt_pos.mpr pi_pos)
  have hsq2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp [hG, hpi]
  nlinarith [hsq2]

/-- Exact variance decomposition between two equal-mass basins `B₀, B_π` with
    conditional means `m₀ = -m_π = m` and conditional variances `v₀, v_π`. -/
theorem partB_variance_decomposition (m v0 vpi : ℝ) :
    (1 / 2 : ℝ) * (v0 + m ^ 2) + (1 / 2 : ℝ) * (vpi + (-m) ^ 2) =
      m ^ 2 + (1 / 2 : ℝ) * v0 + (1 / 2 : ℝ) * vpi := by ring

/-- Young's inequality with parameter `γ > 0` used in the bridge slice-average lower bound. -/
theorem partB_young_sq {a b γ : ℝ} (hγ : 0 < γ) :
    (a + b) ^ 2 ≤ (1 + γ) * a ^ 2 + (1 + 1 / γ) * b ^ 2 := by
  have h : 0 ≤ (sqrt γ * a - b / sqrt γ) ^ 2 := sq_nonneg _
  have hsq : sqrt γ ^ 2 = γ := sq_sqrt (le_of_lt hγ)
  have hne : sqrt γ ≠ 0 := ne_of_gt (sqrt_pos.mpr hγ)
  have hexp : (sqrt γ * a - b / sqrt γ) ^ 2 = γ * a ^ 2 - 2 * a * b + (1 / γ) * b ^ 2 := by
    field_simp [hne]
    rw [show sqrt γ ^ 2 = γ from hsq]
    ring
  linarith


/-! ## Part (c): Degenerate Noise `√(2εL)` and Uniform Hitting Laws -/

/-- On `(0, π)^2`, the drift `b_U` and diffusion variance `σ_U^2` of `U = log L` are
    globally bounded: `-20 - 6ε ≤ b_U ≤ 0` and `0 ≤ σ_U^2 ≤ 40ε`. -/
theorem partC_logL_bounded {x y ε : ℝ} (hε : 0 ≤ ε) :
    let bU := (-4 * cos x ^ 2 * sin y ^ 4 - 16 * sin x ^ 2 * sin y ^ 2 * cos y ^ 2
              - 2 * ε * sin y ^ 4 - 4 * ε * sin x ^ 2 * sin y ^ 2);
    let σU2 := 2 * ε * (4 * cos x ^ 2 * sin y ^ 4 + 16 * sin x ^ 2 * sin y ^ 2 * cos y ^ 2);
    -20 - 6 * ε ≤ bU ∧ bU ≤ 0 ∧ 0 ≤ σU2 ∧ σU2 ≤ 40 * ε := by
  dsimp only
  have hsx : sin x ^ 2 ≤ 1 := sin_sq_le_one x
  have hcx : cos x ^ 2 ≤ 1 := cos_sq_le_one x
  have hsy : sin y ^ 2 ≤ 1 := sin_sq_le_one y
  have hcy : cos y ^ 2 ≤ 1 := cos_sq_le_one y
  have hsy4_le : sin y ^ 4 ≤ 1 := by nlinarith [sq_nonneg (sin y)]
  have h1 : cos x ^ 2 * sin y ^ 4 ≤ 1 := by nlinarith [sq_nonneg (cos x), sq_nonneg (sin y)]
  have h2 : sin x ^ 2 * sin y ^ 2 * cos y ^ 2 ≤ 1 := by
    have ha : sin x ^ 2 * sin y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin x), sq_nonneg (sin y)]
    nlinarith [sq_nonneg (cos y)]
  have h3 : sin x ^ 2 * sin y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (sin x), sq_nonneg (sin y)]
  have h1_nn : 0 ≤ cos x ^ 2 * sin y ^ 4 := by positivity
  have h2_nn : 0 ≤ sin x ^ 2 * sin y ^ 2 * cos y ^ 2 := by positivity
  have h3_nn : 0 ≤ sin x ^ 2 * sin y ^ 2 := by positivity
  have hsy4_nn : 0 ≤ sin y ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Exact time-change decoupling algebra under `ds = 2 L dt`:
    the drifts of `u = cos x` and `v = cos y` divide by `2L` cleanly to
    `(1 - ε/2) u` and `(2 - ε/2) v`. -/
theorem partC_decoupling_drift (x y ε : ℝ) (hL : sin x ^ 2 * sin y ^ 4 ≠ 0) :
    let L := sin x ^ 2 * sin y ^ 4
    let du_drift := -sin x * (-2 * sin x * cos x * sin y ^ 4) - (1 / 2) * cos x * (2 * ε * L)
    let dv_drift := -sin y * (-4 * sin x ^ 2 * sin y ^ 3 * cos y) - (1 / 2) * cos y * (2 * ε * L)
    du_drift / (2 * L) = (1 - ε / 2) * cos x ∧
    dv_drift / (2 * L) = (2 - ε / 2) * cos y := by
  dsimp only
  have hsx : sin x ≠ 0 := by
    intro h; apply hL; rw [h]; ring
  have hsy : sin y ≠ 0 := by
    intro h; apply hL; rw [h]; ring
  constructor
  · field_simp [hsx, hsy]
  · field_simp [hsx, hsy]; ring

/-- Universal finite-exit barrier for ALL `ε > 0` and `γ ≥ 0` in angle coordinates
    `dθ = -γ cot(θ) ds + √ε dW`: for `g(θ) = θ(π - θ)`, `G g(θ) = -γ cot θ (π - 2θ) - ε ≤ -ε`. -/
theorem partC_universal_exit_barrier {θ γ ε : ℝ} (hγ : 0 ≤ γ)
    (hθ0 : 0 < θ) (hθpi : θ < π) :
    -γ * (cos θ / sin θ) * (π - 2 * θ) - ε ≤ -ε := by
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hprod : 0 ≤ cos θ * (π / 2 - θ) := cos_mul_half_pi_sub_nonneg (le_of_lt hθ0) (le_of_lt hθpi)
  have hrewrite : cos θ / sin θ * (π - 2 * θ) = 2 * (cos θ * (π / 2 - θ)) / sin θ := by ring
  rw [show -γ * (cos θ / sin θ) * (π - 2 * θ) = -(γ * (cos θ / sin θ * (π - 2 * θ))) by ring]
  rw [hrewrite]
  have : 0 ≤ γ * (2 * (cos θ * (π / 2 - θ)) / sin θ) := by positivity
  linarith

/-- Deterministic separatrix equivalence: for `u₀, v₀ ∈ (-1, 1) \ {0}`,
    `s_u(u₀) < s_v(v₀) ↔ u₀^2 > |v₀|`. -/
theorem partC_separatrix_iff {u0 v0 : ℝ} (hu : u0 ≠ 0) (hv : v0 ≠ 0) :
    -log |u0| < -(1 / 2 : ℝ) * log |v0| ↔ |v0| < u0 ^ 2 := by
  have hu_pos : 0 < |u0| := abs_pos.mpr hu
  have hv_pos : 0 < |v0| := abs_pos.mpr hv
  have hsq : log (u0 ^ 2) = 2 * log |u0| := by
    rw [← sq_abs u0, log_pow]; norm_num
  constructor
  · intro h
    have hlt : log |v0| < log (u0 ^ 2) := by linarith
    exact (log_lt_log_iff hv_pos (sq_pos_of_ne_zero hu)).mp hlt
  · intro h
    have hlt : log |v0| < log (u0 ^ 2) := log_lt_log hv_pos h
    linarith

/-- Exact closed-form named-start variance at `X₀ = (π/4, π/2)` (`u₀ = 1/√2`, `v₀ = 0`):
    `Σ_V^2(1/√2, 0) = (1 - u₀^4) / (4 u₀^4) = 3/4`. -/
theorem partC_named_start_variance :
    let u0 : ℝ := 1 / sqrt 2
    (1 - u0 ^ 4) / (4 * u0 ^ 4) = 3 / 4 := by
  dsimp only
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h4 : (1 / sqrt 2) ^ 4 = 1 / 4 := by
    calc (1 / sqrt 2) ^ 4 = 1 / (sqrt 2 ^ 2) ^ 2 := by ring
      _ = 1 / 2 ^ 2 := by rw [h2]
      _ = 1 / 4 := by norm_num
  rw [h4]
  norm_num

/-- Strict positivity of the 1D arrival-time variance function `t⁻¹ - 1 + log t > 0`
    for all `t ∈ (0, 1)`, hence `τ₁²(u₀) > 0` and `τ₂²(v₀) > 0`. -/
theorem partC_timing_variance_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 1 / t - 1 + log t := by
  have hinv_gt : 1 < 1 / t := (one_lt_div ht0).mpr ht1
  have hlog : log (1 / t) < 1 / t - 1 := by
    have := log_lt_sub_one_of_pos (by positivity : 0 < 1 / t) (ne_of_gt hinv_gt)
    exact this
  rw [one_div, log_inv] at hlog
  rw [one_div]
  linarith

/-- Strict positivity of the Gaussian martingale terminal variance
    `V_γ(z₀; T_γ) = (1 - z₀^2 + 2 z₀^2 log|z₀|) / (2γ) > 0` on `|z₀| < 1`. -/
theorem partC_martingale_variance_pos {z γ : ℝ} (hγ : 0 < γ) (hz : |z| < 1) :
    0 < (1 - z ^ 2 + 2 * z ^ 2 * log |z|) / (2 * γ) := by
  by_cases h0 : z = 0
  · subst h0; norm_num; positivity
  · have ht0 : 0 < z ^ 2 := sq_pos_of_ne_zero h0
    have ht1 : z ^ 2 < 1 := by
      have : |z| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg z]) hz
      rwa [sq_abs, one_pow] at this
    have hlog : 2 * log |z| = log (z ^ 2) := by rw [← sq_abs z, log_pow]; norm_num
    have hpos := partC_timing_variance_pos ht0 ht1
    have hmul : 0 < z ^ 2 * (1 / z ^ 2 - 1 + log (z ^ 2)) := mul_pos ht0 hpos
    have hsimp : z ^ 2 * (1 / z ^ 2 - 1 + log (z ^ 2)) = 1 - z ^ 2 + 2 * z ^ 2 * log |z| := by
      rw [← hlog]; field_simp [ne_of_gt ht0]
    rw [hsimp] at hmul
    positivity

/-- Exact separatrix variance identity: for `v = u^2 ∈ (0, 1)`,
    `4 v^2 (τ₁²(√v) + τ₂²(v)) = (1 + 8v - 9v^2)/4 + (5/2) v^2 log v`. -/
theorem partC_separatrix_variance_identity {v : ℝ} (hv : 0 < v) :
    let τ1sq := (1 - v) / (2 * v) + (1 / 2) * log v
    let τ2sq := (1 - v ^ 2) / (16 * v ^ 2) + (1 / 8) * log v
    4 * v ^ 2 * (τ1sq + τ2sq) = (1 + 8 * v - 9 * v ^ 2) / 4 + (5 / 2) * v ^ 2 * log v := by
  dsimp only
  field_simp [ne_of_gt hv]
  ring

/-- Core square-root Hölder inequality for the Uniform Gaussian Coupling Lemma:
    `(√p - √q)^2 ≤ |p - q|` for all `p, q ≥ 0`. -/
theorem partC_sqrt_sq_le_abs_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (sqrt p - sqrt q) ^ 2 ≤ |p - q| := by
  have h1 : |sqrt p - sqrt q| ≤ sqrt p + sqrt q := by
    rw [abs_le]
    constructor <;> linarith [sqrt_nonneg p, sqrt_nonneg q]
  have h2 : (sqrt p - sqrt q) ^ 2 = |sqrt p - sqrt q| * |sqrt p - sqrt q| := by
    rw [← sq_abs, sq]
  have h3 : |sqrt p - sqrt q| * (sqrt p + sqrt q) = |p - q| := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg p) (sqrt_nonneg q)), ← abs_mul]
    congr 1
    have hsp : sqrt p ^ 2 = p := sq_sqrt hp
    have hsq : sqrt q ^ 2 = q := sq_sqrt hq
    nlinarith
  calc (sqrt p - sqrt q) ^ 2
      = |sqrt p - sqrt q| * |sqrt p - sqrt q| := h2
    _ ≤ |sqrt p - sqrt q| * (sqrt p + sqrt q) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |p - q| := h3

/-- Core algebraic bound for Case (ii) of the Uniform Gaussian Coupling Lemma:
    `|e^(-εr) (z₀ + √ε M)^2 - z₀^2| ≤ (1 - e^(-εr)) z₀^2 + 2 √ε |z₀| |M| + ε M^2`. -/
theorem partC_coupling_integrand_bound {z0 M ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    |exp (-ε * r) * (z0 + sqrt ε * M) ^ 2 - z0 ^ 2| ≤
      (1 - exp (-ε * r)) * z0 ^ 2 + 2 * sqrt ε * |z0| * |M| + ε * M ^ 2 := by
  have he_pos : 0 < exp (-ε * r) := exp_pos _
  have he_le1 : exp (-ε * r) ≤ 1 := by
    rw [← exp_zero]
    exact exp_le_exp.mpr (by nlinarith)
  have hsqε : sqrt ε ^ 2 = ε := sq_sqrt hε
  have hexp :
      exp (-ε * r) * (z0 + sqrt ε * M) ^ 2 - z0 ^ 2 =
      -(1 - exp (-ε * r)) * z0 ^ 2 + exp (-ε * r) * (2 * sqrt ε * z0 * M + ε * M ^ 2) := by
    calc exp (-ε * r) * (z0 + sqrt ε * M) ^ 2 - z0 ^ 2
        = exp (-ε * r) * (z0 ^ 2 + 2 * sqrt ε * z0 * M + sqrt ε ^ 2 * M ^ 2) - z0 ^ 2 := by ring
      _ = exp (-ε * r) * (z0 ^ 2 + 2 * sqrt ε * z0 * M + ε * M ^ 2) - z0 ^ 2 := by rw [hsqε]
      _ = -(1 - exp (-ε * r)) * z0 ^ 2 + exp (-ε * r) * (2 * sqrt ε * z0 * M + ε * M ^ 2) := by ring
  rw [hexp]
  have htri := abs_add_le (-(1 - exp (-ε * r)) * z0 ^ 2)
    (exp (-ε * r) * (2 * sqrt ε * z0 * M + ε * M ^ 2))
  have hterm1 : |-(1 - exp (-ε * r)) * z0 ^ 2| = (1 - exp (-ε * r)) * z0 ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg z0)]
  have hterm2 : |exp (-ε * r) * (2 * sqrt ε * z0 * M + ε * M ^ 2)| ≤
      2 * sqrt ε * |z0| * |M| + ε * M ^ 2 := by
    rw [abs_mul, abs_of_pos he_pos]
    have hinner : |2 * sqrt ε * z0 * M + ε * M ^ 2| ≤ 2 * sqrt ε * |z0| * |M| + ε * M ^ 2 := by
      calc |2 * sqrt ε * z0 * M + ε * M ^ 2|
          ≤ |2 * sqrt ε * z0 * M| + |ε * M ^ 2| := abs_add_le _ _
        _ = 2 * sqrt ε * |z0| * |M| + ε * M ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (sqrt_nonneg ε),
                abs_of_nonneg (by positivity : 0 ≤ ε * M ^ 2)]
    calc exp (-ε * r) * |2 * sqrt ε * z0 * M + ε * M ^ 2|
        ≤ 1 * (2 * sqrt ε * |z0| * |M| + ε * M ^ 2) :=
          mul_le_mul he_le1 hinner (abs_nonneg _) (by norm_num)
      _ = 2 * sqrt ε * |z0| * |M| + ε * M ^ 2 := one_mul _
  linarith

/-- Parabolic corner window Gaussian event equivalence:
    `|β + (1/2) Z| < α^2 ↔ -2(α^2 + β) < Z ∧ Z < 2(α^2 - β)`,
    yielding `P(X_∞ ∈ V) → Φ(2(α^2 - β)) - Φ(-2(α^2 + β))`. -/
theorem partC_parabolic_corner_iff (α β Z : ℝ) :
    |β + (1 / 2 : ℝ) * Z| < α ^ 2 ↔ -2 * (α ^ 2 + β) < Z ∧ Z < 2 * (α ^ 2 - β) := by
  rw [abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

#print axioms partA_poisson_cancellation
#print axioms partA_laplace_corrector_cancellation
#print axioms partA_quadratic_barrier
#print axioms partA_exponential_barrier
#print axioms partA_boundary_layer_superharmonic
#print axioms partB_strip_weight_bounds
#print axioms partB_monotone_muckenhoupt_bound
#print axioms partB_bridge_log_concavity
#print axioms partB_sharp_constant_assembly
#print axioms partB_variance_decomposition
#print axioms partB_young_sq
#print axioms partC_logL_bounded
#print axioms partC_decoupling_drift
#print axioms partC_universal_exit_barrier
#print axioms partC_separatrix_iff
#print axioms partC_named_start_variance
#print axioms partC_timing_variance_pos
#print axioms partC_martingale_variance_pos
#print axioms partC_separatrix_variance_identity
#print axioms partC_sqrt_sq_le_abs_sub
#print axioms partC_coupling_integrand_bound
#print axioms partC_parabolic_corner_iff

end MAIS.O75

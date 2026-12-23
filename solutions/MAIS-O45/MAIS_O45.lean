import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # MAIS-O45: projection, matching and transfer inequalities -/

namespace MAISO45

open Real
noncomputable section

/-! ## Pillar 1: Dual Projection Identity and Unit-Norm Monotonicity -/

/-- Exact 1D Fenchel–Moreau / Moreau-envelope identity for nonnegative sparse coding:
    `min_{a ≥ 0} ((h - a)^2 + 2 τ a) = h^2 - (max (h - τ) 0)^2`. -/
theorem dual_projection_1d (h τ : ℝ) (_hτ : 0 < τ) :
    (∀ a : ℝ, 0 ≤ a → h ^ 2 - (max (h - τ) 0) ^ 2 ≤ (h - a) ^ 2 + 2 * τ * a) ∧
    (∃ a : ℝ, 0 ≤ a ∧ (h - a) ^ 2 + 2 * τ * a = h ^ 2 - (max (h - τ) 0) ^ 2) := by
  constructor
  · intro a ha
    by_cases hle : h ≤ τ
    · rw [max_eq_right (by linarith)]
      nlinarith
    · push Not at hle
      rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (a - (h - τ))]
  · refine ⟨max (h - τ) 0, le_max_right _ _, ?_⟩
    by_cases hle : h ≤ τ
    · rw [max_eq_right (by linarith)]
      ring
    · push Not at hle
      rw [max_eq_left (by linarith)]
      ring

/-- General finite-dimensional weak duality: for any `h, z ∈ ℝ^n` and columns `D_j`
    satisfying `⟨z, D_j⟩ ≤ τ`, every nonnegative code `a ≥ 0` satisfies
    `‖h‖^2 - ‖h - z‖^2 ≤ ‖h - Da‖^2 + 2 τ ∑ a_j`. -/
theorem dual_weak_duality {n d : ℕ} (h z : Fin n → ℝ) (D : Fin d → Fin n → ℝ)
    (a : Fin d → ℝ) (τ : ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hz : ∀ j, ∑ i, z i * D j i ≤ τ) :
    (∑ i, (h i) ^ 2) - (∑ i, (h i - z i) ^ 2) ≤
      (∑ i, (h i - ∑ j, a j * D j i) ^ 2) + 2 * τ * ∑ j, a j := by
  have h1 : ∀ i, (h i) ^ 2 - (h i - z i) ^ 2 = 2 * z i * h i - (z i) ^ 2 := by
    intro i; ring
  have hsq : 0 ≤ ∑ i, (h i - ∑ j, a j * D j i - z i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexp : ∑ i, (h i - ∑ j, a j * D j i - z i) ^ 2 =
      (∑ i, (h i - ∑ j, a j * D j i) ^ 2)
      - 2 * (∑ i, z i * h i)
      + 2 * (∑ i, z i * ∑ j, a j * D j i)
      + ∑ i, (z i) ^ 2 := by
    have hterm : ∀ i, (h i - ∑ j, a j * D j i - z i) ^ 2 =
        (h i - ∑ j, a j * D j i) ^ 2 - 2 * (z i * h i) +
        2 * (z i * ∑ j, a j * D j i) + (z i) ^ 2 := by
      intro i; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : ∑ i, z i * ∑ j, a j * D j i = ∑ j, a j * ∑ i, z i * D j i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  have hbound : ∑ j, a j * ∑ i, z i * D j i ≤ τ * ∑ j, a j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := mul_le_mul_of_nonneg_left (hz j) (ha j)
    linarith
  have hlhs : (∑ i, (h i) ^ 2) - (∑ i, (h i - z i) ^ 2) =
      2 * (∑ i, z i * h i) - ∑ i, (z i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib]
    have hmul : ∑ i, 2 * z i * h i = 2 * ∑ i, z i * h i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hmul]
  linarith

/-- Scaling a column of norm `r ∈ (0, 1]` up to unit norm shrinks its dual half-space
    `{z : ⟨z, D_j⟩ ≤ τ}` whenever `τ > 0`. -/
theorem unit_norm_shrinks_halfspace {n : ℕ} (z u : Fin n → ℝ) (r τ : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hτ : 0 < τ)
    (hu : ∑ i, z i * u i ≤ τ) :
    ∑ i, z i * (r * u i) ≤ τ := by
  have h1 : ∑ i, z i * (r * u i) = r * ∑ i, z i * u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1]
  nlinarith

/-! ## Pillar 2: Universal Failure Boundary for Antipodal Part (1) -/

/-- If `τ ≥ √2` and `‖D_j‖₂ ≤ 1`, then every point `h ∈ [-1, 1]^2` lies in the dual
    polyhedron `K_τ(D)`, so `dist(h, K_τ(D)) = 0` identically. -/
theorem disk_containment_failure (h₁ h₂ d₁ d₂ τ : ℝ)
    (hh₁ : |h₁| ≤ 1) (hh₂ : |h₂| ≤ 1)
    (hd : d₁ ^ 2 + d₂ ^ 2 ≤ 1) (hτ : Real.sqrt 2 ≤ τ) :
    h₁ * d₁ + h₂ * d₂ ≤ τ := by
  have h1sq : h₁ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hh₁]
  have h2sq : h₂ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hh₂]
  have hcs : (h₁ * d₁ + h₂ * d₂) ^ 2 ≤ (h₁ ^ 2 + h₂ ^ 2) * (d₁ ^ 2 + d₂ ^ 2) := by
    nlinarith [sq_nonneg (h₁ * d₂ - h₂ * d₁)]
  have hprod : (h₁ ^ 2 + h₂ ^ 2) * (d₁ ^ 2 + d₂ ^ 2) ≤ 2 := by
    nlinarith [sq_nonneg h₁, sq_nonneg h₂, sq_nonneg d₁, sq_nonneg d₂]
  have hτ0 : 0 ≤ τ := le_trans (Real.sqrt_nonneg 2) hτ
  have hτsq : 2 ≤ τ ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith [sq_nonneg (h₁ * d₁ + h₂ * d₂ - τ)]

/-- Squaring a normalized matching test needs both a positive norm and a sign test. -/
theorem match_sign (v r ε : ℝ) (hr : 0 < r) (he : ε < 1) :
    (1 - ε ≤ v / Real.sqrt r) ↔ (0 ≤ v ∧ (1 - ε) ^ 2 * r ≤ v ^ 2) := by
  have hs := Real.sqrt_pos.mpr hr
  rw [le_div_iff₀ hs]
  have h0 : 0 < (1 - ε) * Real.sqrt r := mul_pos (by linarith) hs
  have hsq : ((1 - ε) * Real.sqrt r) ^ 2 = (1 - ε) ^ 2 * r := by
    rw [mul_pow, Real.sq_sqrt hr.le]
  rw [← hsq]
  constructor
  · intro h
    exact ⟨h0.le.trans h, pow_le_pow_left₀ h0.le h 2⟩
  · rintro ⟨hv, h⟩
    nlinarith

/-! ## Pillar 3: Part (2) — Theorem 2A (Explicit Scalar Transfer for All `d ≥ 2, ε ∈ (0, 1/2)`) -/

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3S) / 12`. -/
def vFloor (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- 1-Lipschitz ReLU covariance constant `C(S) = 2 (1 - S) ∫_μ^1 (u - μ) u du`,
    where `μ = (1 - S) / 2`. -/
def lipschitzConst (S : ℝ) : ℝ :=
  let μ := (1 - S) / 2
  2 * (1 - S) * (1 / 3 - μ / 2 + μ ^ 3 / 6)

/-- Exact pointwise ReLU 1-Lipschitz inequality: for `a ≥ 0`,
    `0 ≤ ReLU(t + a) - ReLU(t) ≤ a`. -/
theorem relu_shift_bounds (t a : ℝ) (ha : 0 ≤ a) :
    0 ≤ max (t + a) 0 - max t 0 ∧ max (t + a) 0 - max t 0 ≤ a := by
  constructor
  · have : max t 0 ≤ max (t + a) 0 := max_le_max_right 0 (by linarith)
    linarith
  · have h1 : t + a ≤ max t 0 + a := by linarith [le_max_left t 0]
    have h2 : (0 : ℝ) ≤ max t 0 + a := by linarith [le_max_right t 0]
    have : max (t + a) 0 ≤ max t 0 + a := max_le h1 h2
    linarith

/-- Pointwise inner-product bound used in the 4-line loss floor `L_i ≥ v(S) - C(S) r_i`:
    if `0 ≤ Δ ≤ r x` and `x ≥ 0`, then `(x - μ) Δ ≤ r * max (x - μ) 0 * x`. -/
theorem pointwise_cov_bound (x μ r Δ : ℝ)
    (_hx : 0 ≤ x) (hΔ0 : 0 ≤ Δ) (hΔr : Δ ≤ r * x) :
    (x - μ) * Δ ≤ r * max (x - μ) 0 * x := by
  by_cases h : x ≤ μ
  · rw [max_eq_right (by linarith)]
    have : (x - μ) * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hΔ0
    linarith
  · push Not at h
    rw [max_eq_left (by linarith)]
    have h1 : (x - μ) * Δ ≤ (x - μ) * (r * x) :=
      mul_le_mul_of_nonneg_left hΔr (by linarith)
    linarith

/-- Exact regularized exclusion at `(m, n, S, λ) = (2, 1, 1/20, 1)`:
    given `L₁ ≥ v(S) - C(S) w₁²` and `L₂ ≥ v(S) - C(S) w₂²` with `L₁, L₂ ≥ 0`,
    every `(w₁, w₂)` with `w₁ * w₂ ≠ 0` satisfies `L₁ + L₂ + 2 (w₁ w₂)² > v(1/20)`. -/
theorem regularized_exclusion_21 (w₁ w₂ L₁ L₂ : ℝ)
    (hL10 : 0 ≤ L₁) (hL20 : 0 ≤ L₂)
    (hL1 : vFloor (1 / 20) - lipschitzConst (1 / 20) * w₁ ^ 2 ≤ L₁)
    (hL2 : vFloor (1 / 20) - lipschitzConst (1 / 20) * w₂ ^ 2 ≤ L₂)
    (hne : w₁ * w₂ ≠ 0) :
    vFloor (1 / 20) < L₁ + L₂ + 2 * (w₁ * w₂) ^ 2 := by
  have hv : vFloor (1 / 20) = 437 / 4800 := by unfold vFloor; norm_num
  have hC : lipschitzConst (1 / 20) = 276507 / 1280000 := by unfold lipschitzConst; norm_num
  rw [hv] at hL1 hL2 ⊢
  rw [hC] at hL1 hL2
  have hw1 : w₁ ≠ 0 := left_ne_zero_of_mul hne
  have hw2 : w₂ ≠ 0 := right_ne_zero_of_mul hne
  have hw1sq : 0 < w₁ ^ 2 := sq_pos_of_ne_zero hw1
  have hw2sq : 0 < w₂ ^ 2 := sq_pos_of_ne_zero hw2
  by_cases hsmall : w₁ ^ 2 ≤ 1 / 6 ∧ w₂ ^ 2 ≤ 1 / 6
  · have hR : 0 ≤ 2 * (w₁ * w₂) ^ 2 := by positivity
    nlinarith [hsmall.1, hsmall.2]
  · push Not at hsmall
    by_cases h1 : 1 / 6 < w₁ ^ 2
    · have hR : 1 / 3 * w₂ ^ 2 < 2 * (w₁ * w₂) ^ 2 := by
        have : (w₁ * w₂) ^ 2 = w₁ ^ 2 * w₂ ^ 2 := by ring
        rw [this]; nlinarith
      nlinarith
    · push Not at h1
      have h2 : 1 / 6 < w₂ ^ 2 := hsmall h1
      have hR : 1 / 3 * w₁ ^ 2 < 2 * (w₁ * w₂) ^ 2 := by
        have : (w₁ * w₂) ^ 2 = w₁ ^ 2 * w₂ ^ 2 := by ring
        rw [this]; nlinarith
      nlinarith

/-- Exact cubic nuisance-slope minimization on `[0, 1]` for fixed `x ∈ [0, 1]` and `c > 0`:
    for every `t ∈ [0, 1]`,
    `x² - c x t² + c² t³ / 3 ≥ (if 2 x ≤ c then x² - 4 x³ / (3 c) else c² / 12)`. -/
theorem nuisance_cubic_min (x c t : ℝ) (hx0 : 0 ≤ x) (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (if 2 * x ≤ c then x ^ 2 - 4 * x ^ 3 / (3 * c) else c ^ 2 / 12) ≤
      x ^ 2 - c * x * t ^ 2 + c ^ 2 * t ^ 3 / 3 := by
  split_ifs with h
  · have hid : (x ^ 2 - c * x * t ^ 2 + c ^ 2 * t ^ 3 / 3) - (x ^ 2 - 4 * x ^ 3 / (3 * c)) =
        (c * t - 2 * x) ^ 2 * (c * t + x) / (3 * c) := by
      field_simp [ne_of_gt hc]; ring
    have hnn : 0 ≤ (c * t - 2 * x) ^ 2 * (c * t + x) / (3 * c) := by positivity
    linarith
  · push Not at h
    have hdiff : (x ^ 2 - c * x * t ^ 2 + c ^ 2 * t ^ 3 / 3) - (x ^ 2 - c * x + c ^ 2 / 3) =
        c * (1 - t) * (x * (1 + t) - c * (1 + t + t ^ 2) / 3) := by ring
    have h1mt : 0 ≤ 1 - t := by linarith
    have h12t : 0 ≤ 1 + 2 * t := by linarith
    have hbrack : 0 ≤ x * (1 + t) - c * (1 + t + t ^ 2) / 3 := by
      have hpoly : c * (1 + t) / 2 - c * (1 + t + t ^ 2) / 3 = c * (1 - t) * (1 + 2 * t) / 6 := by ring
      have hnn1 : 0 ≤ c * (1 - t) * (1 + 2 * t) / 6 := by positivity
      nlinarith
    have hmon : 0 ≤ c * (1 - t) * (x * (1 + t) - c * (1 + t + t ^ 2) / 3) := by positivity
    have hat1 : c ^ 2 / 12 ≤ x ^ 2 - c * x + c ^ 2 / 3 := by nlinarith [sq_nonneg (x - c / 2)]
    linarith

/-- Exact integrated nuisance-slope lower bound at `S = 1/20` and `c = |w₁ w₂| ≥ (19/20)²`:
    `2 (1 - S)² · c² (4 - c) / 48 > v(1/20)` (and the same for `c ≥ 2` where the bound is `2(1-S)²/6`). -/
theorem nuisance_slope_beats_vFloor_21 (c : ℝ) (hc : (19 / 20 : ℝ) ^ 2 ≤ c) :
    (c ≤ 2 → vFloor (1 / 20) < 2 * (1 - 1 / 20 : ℝ) ^ 2 * (c ^ 2 * (4 - c) / 48)) ∧
    (2 < c → vFloor (1 / 20) < 2 * (1 - 1 / 20 : ℝ) ^ 2 * (1 / 3 - 1 / (3 * c))) := by
  have hv : vFloor (1 / 20) = 437 / 4800 := by unfold vFloor; norm_num
  rw [hv]
  constructor
  · intro hc2
    have hc_lo : (361 / 400 : ℝ) ≤ c := by linarith [show (19 / 20 : ℝ) ^ 2 = 361 / 400 by norm_num]
    have hfac : c ^ 2 * (4 - c) - (361 / 400 : ℝ) ^ 2 * (4 - 361 / 400) =
        (c - 361 / 400) * (4 * (c + 361 / 400) - (c ^ 2 + c * (361 / 400) + (361 / 400) ^ 2)) := by ring
    have hpos : 0 ≤ 4 * (c + 361 / 400 : ℝ) - (c ^ 2 + c * (361 / 400) + (361 / 400) ^ 2) := by nlinarith
    have hmon : (361 / 400 : ℝ) ^ 2 * (4 - 361 / 400) ≤ c ^ 2 * (4 - c) := by nlinarith
    have hnum : (437 / 4800 : ℝ) <
        2 * (1 - 1 / 20 : ℝ) ^ 2 * ((361 / 400 : ℝ) ^ 2 * (4 - 361 / 400) / 48) := by norm_num
    linarith
  · intro hc2
    have h1 : (1 / 3 - 1 / (3 * c)) > 1 / 6 := by
      have hcp : 0 < 3 * c := by linarith
      have : 1 / (3 * c) < 1 / 6 := by
        rw [div_lt_div_iff₀ hcp (by norm_num)]; linarith
      linarith
    linarith

/-- Exact rational witness for `(m, n, S) = (2, 1, 1/20)`:
    `w₁ = 15/16, w₂ = -3/8, b₁ = 9/40, b₂ = 23/40` satisfies `b₂ ≥ |w₁ w₂|` (linear feature 2),
    `0 ≤ b₁ < |w₁ w₂| ≤ w₁² + b₁` (single-triangle ReLU clip for feature 1), and has exact
    loss strictly below `v(1/20)`. -/
theorem unregularized_witness_beats_vFloor_21 :
    let S : ℝ := 1 / 20
    let w₁ : ℝ := 15 / 16
    let w₂ : ℝ := -3 / 8
    let b₁ : ℝ := 9 / 40
    let b₂ : ℝ := 23 / 40
    let a11 := w₁ ^ 2
    let c := -(w₁ * w₂)
    let a22 := w₂ ^ 2
    let μ := (1 - S) / 2
    let v := vFloor S
    let L2 := (c ^ 2 + (1 - a22) ^ 2) * v + (c * μ + (1 - a22) * μ - b₂) ^ 2
    let L1_lin := ((1 - a11) ^ 2 + c ^ 2) * v + ((1 - a11) * μ + c * μ - b₁) ^ 2
    let corr01 := S * (1 - S) * (-(c - b₁) ^ 3 / (3 * c))
    let corr11 := (1 - S) ^ 2 * (-(1 + a11) * (c - b₁) ^ 4 / (12 * c * a11 ^ 2))
    c ≤ b₂ ∧ 0 ≤ b₁ ∧ b₁ < c ∧ c ≤ a11 + b₁ ∧ L1_lin + corr01 + corr11 + L2 < v := by
  dsimp only
  unfold vFloor
  norm_num

/-- Coercivity lower bound for 1D ReLU slope: for `a > 1` and `t = 4/5`,
    if `a ≥ 16`, then `(1 - 1/20) * min(t³/3, (a - 1)² (1 - t)³ / 12) > v(1/20)`,
    proving every sublevel point `L ≤ v(1/20)` lies in `|w₁|, |w₂| ≤ 4`. -/
theorem coercivity_threshold_21 (a : ℝ) (ha : 16 ≤ a) :
    vFloor (1 / 20) < (1 - 1 / 20 : ℝ) * min ((4 / 5 : ℝ) ^ 3 / 3) ((a - 1) ^ 2 * (1 - 4 / 5 : ℝ) ^ 3 / 12) := by
  rw [show vFloor (1 / 20) = 437 / 4800 by unfold vFloor; norm_num]
  have h1 : (437 / 4800 : ℝ) < (1 - 1 / 20 : ℝ) * ((4 / 5 : ℝ) ^ 3 / 3) := by norm_num
  have h2 : (437 / 4800 : ℝ) < (1 - 1 / 20 : ℝ) * ((a - 1) ^ 2 * (1 - 4 / 5 : ℝ) ^ 3 / 12) := by
    have ha1 : 15 ≤ a - 1 := by linarith
    have hasq : 225 ≤ (a - 1) ^ 2 := by nlinarith
    nlinarith
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact lt_min h1 h2

/-- Scalar 1D dictionary coding failure when `min(|w₁|, |w₂|) ≤ τ` or `w₁ w₂ > 0`:
    for every `x₁, x₂ ∈ [0, 1]` and `h = w₁ x₁ + w₂ x₂`, if `w₁ ≥ 0` and `-τ ≤ w₂`,
    then `-τ ≤ h`, so no negative atom `D_j < 0` can ever activate on `h`. -/
theorem scalar_no_negative_activation (w₁ w₂ x₁ x₂ τ : ℝ)
    (hw1 : 0 ≤ w₁) (hw2 : -τ ≤ w₂) (hx1 : 0 ≤ x₁) (hx20 : 0 ≤ x₂) (hx21 : x₂ ≤ 1)
    (hτ : 0 < τ) :
    -(w₁ * x₁ + w₂ * x₂) ≤ τ := by
  nlinarith

end
end MAISO45

#print axioms MAISO45.dual_projection_1d
#print axioms MAISO45.dual_weak_duality
#print axioms MAISO45.unit_norm_shrinks_halfspace
#print axioms MAISO45.disk_containment_failure
#print axioms MAISO45.match_sign
#print axioms MAISO45.relu_shift_bounds
#print axioms MAISO45.pointwise_cov_bound
#print axioms MAISO45.regularized_exclusion_21
#print axioms MAISO45.nuisance_cubic_min
#print axioms MAISO45.nuisance_slope_beats_vFloor_21
#print axioms MAISO45.unregularized_witness_beats_vFloor_21
#print axioms MAISO45.coercivity_threshold_21
#print axioms MAISO45.scalar_no_negative_activation

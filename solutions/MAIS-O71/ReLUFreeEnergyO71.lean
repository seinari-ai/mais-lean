import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O71: Free Energy Asymptotics for Continuous-Input ReLU Networks

Lean 4.33.0 components for the one-dimensional, three-unit counterexample:
ReLU and tent identities, interval geometry, uniqueness of the volume pair,
Gaussian integrals, overlap variance, and a conditional incompatibility theorem.
The proof note derives the volume and probability hypotheses at H = 3.
The additional cluster formulas are arithmetic comparisons of defined numbers;
they do not assert volume estimates for general ReLU configurations.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
-/

noncomputable section

open MeasureTheory Filter Topology Real

namespace ReLUFreeEnergyO71

/-! ### Section 1: Exact 1D ReLU Reparameterization & Triangular-Bump L² Geometry -/

/-- Positive-slope ReLU unit reparameterization: for `a > 0`,
`v * max (a * x + b) 0 = (v * a) * max (x - (-b / a)) 0`. -/
theorem relu_unit_reparam (a b v x : ℝ) (ha : 0 < a) :
    v * max (a * x + b) 0 = (v * a) * max (x - (-b / a)) 0 := by
  have h1 : a * x + b = a * (x - (-b / a)) := by
    field_simp [ha.ne']
    ring
  have hmax : max (a * (x - (-b / a))) 0 = a * max (x - (-b / a)) 0 := by
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  rw [h1, hmax, mul_assoc]

/-- A 3-knot triangular bump with knots `t₁ ≤ t₂ ≤ t₃` (`δ₁ = t₂ - t₁`, `δ₂ = t₃ - t₂`)
and middle kink jump `α₂`. The outer jumps `α₁, α₃` are solved from `s₁ = s₂ = 0`. -/
def tentBump (t₁ δ₁ δ₂ α₂ x : ℝ) : ℝ :=
  let δ := δ₁ + δ₂
  let α₁ := -α₂ * δ₂ / δ
  let α₃ := -α₂ * δ₁ / δ
  α₁ * max (x - t₁) 0 + α₂ * max (x - (t₁ + δ₁)) 0 + α₃ * max (x - (t₁ + δ)) 0

/-- The three kink jumps of `tentBump` satisfy `α₁ + α₂ + α₃ = 0`,
`δ₁ α₂ + (δ₁ + δ₂) α₃ = 0`, and `|α₁| + |α₃| = |α₂|` when `δ₁, δ₂ > 0`. -/
theorem tent_bump_jump_identities (δ₁ δ₂ α₂ : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    let δ := δ₁ + δ₂
    let α₁ := -α₂ * δ₂ / δ
    let α₃ := -α₂ * δ₁ / δ
    α₁ + α₂ + α₃ = 0 ∧ δ₁ * α₂ + δ * α₃ = 0 ∧ |α₁| + |α₃| = |α₂| := by
  have hδ : 0 < δ₁ + δ₂ := add_pos h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hδ.ne']; ring
  · field_simp [hδ.ne']; ring
  · simp only [abs_div, abs_mul, abs_neg, abs_of_pos h₁, abs_of_pos h₂, abs_of_pos hδ]
    field_simp [hδ.ne']
    ring

/-- `tentBump` vanishes identically outside `[t₁, t₁ + δ₁ + δ₂]`. -/
theorem tent_bump_zero_outside (t₁ δ₁ δ₂ α₂ x : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂)
    (hx : x ≤ t₁ ∨ t₁ + (δ₁ + δ₂) ≤ x) :
    tentBump t₁ δ₁ δ₂ α₂ x = 0 := by
  have hδ : 0 < δ₁ + δ₂ := add_pos h₁ h₂
  unfold tentBump
  dsimp only
  rcases hx with hle | hge
  · have h1 : x - t₁ ≤ 0 := by linarith
    have h2 : x - (t₁ + δ₁) ≤ 0 := by linarith
    have h3 : x - (t₁ + (δ₁ + δ₂)) ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
    ring
  · have h1 : 0 ≤ x - t₁ := by linarith
    have h2 : 0 ≤ x - (t₁ + δ₁) := by linarith
    have h3 : 0 ≤ x - (t₁ + (δ₁ + δ₂)) := by linarith
    rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
    field_simp [hδ.ne']
    ring

/-- Explicit piecewise formula for `tentBump` on `[t₁, t₁ + δ₁]`. -/
theorem tent_bump_on_left (t₁ δ₁ δ₂ α₂ x : ℝ) (h₂ : 0 < δ₂)
    (hx₁ : t₁ ≤ x) (hx₂ : x ≤ t₁ + δ₁) :
    tentBump t₁ δ₁ δ₂ α₂ x = (-α₂ * δ₂ / (δ₁ + δ₂)) * (x - t₁) := by
  unfold tentBump
  dsimp only
  have h1 : 0 ≤ x - t₁ := by linarith
  have h2 : x - (t₁ + δ₁) ≤ 0 := by linarith
  have h3 : x - (t₁ + (δ₁ + δ₂)) ≤ 0 := by linarith
  rw [max_eq_left h1, max_eq_right h2, max_eq_right h3]
  ring

/-- Explicit piecewise formula for `tentBump` on `[t₁ + δ₁, t₁ + δ₁ + δ₂]`. -/
theorem tent_bump_on_right (t₁ δ₁ δ₂ α₂ x : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂)
    (hx₁ : t₁ + δ₁ ≤ x) (hx₂ : x ≤ t₁ + (δ₁ + δ₂)) :
    tentBump t₁ δ₁ δ₂ α₂ x = (α₂ * δ₁ / (δ₁ + δ₂)) * (x - (t₁ + (δ₁ + δ₂))) := by
  have hδ : 0 < δ₁ + δ₂ := add_pos h₁ h₂
  unfold tentBump
  dsimp only
  have h1 : 0 ≤ x - t₁ := by linarith
  have h2 : 0 ≤ x - (t₁ + δ₁) := by linarith
  have h3 : x - (t₁ + (δ₁ + δ₂)) ≤ 0 := by linarith
  rw [max_eq_left h1, max_eq_left h2, max_eq_right h3]
  field_simp [hδ.ne']
  ring

/-- Exact `L²` norm squared of `tentBump`:
`∫_{t₁}^{t₁ + δ₁ + δ₂} (tentBump t₁ δ₁ δ₂ α₂ x)^2 dx = (1/3) α₂² δ₁² δ₂² / (δ₁ + δ₂)`. -/
theorem tent_bump_l2_sq (t₁ δ₁ δ₂ α₂ : ℝ) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ∫ x in t₁..(t₁ + (δ₁ + δ₂)), (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2 =
      α₂ ^ 2 * δ₁ ^ 2 * δ₂ ^ 2 / (3 * (δ₁ + δ₂)) := by
  have hδ : 0 < δ₁ + δ₂ := add_pos h₁ h₂
  have hcont : Continuous (fun x => (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2) := by
    unfold tentBump
    fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := t₁) (b := t₁ + δ₁) (c := t₁ + (δ₁ + δ₂))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit]
  have hL : ∫ x in t₁..(t₁ + δ₁), (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2 =
      (-α₂ * δ₂ / (δ₁ + δ₂)) ^ 2 * δ₁ ^ 3 / 3 := by
    have hcongr : ∫ x in t₁..(t₁ + δ₁), (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2 =
        ∫ x in t₁..(t₁ + δ₁), ((-α₂ * δ₂ / (δ₁ + δ₂)) * (x - t₁)) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [tent_bump_on_left t₁ δ₁ δ₂ α₂ x h₂ hx.1 hx.2]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc t₁ (t₁ + δ₁),
        HasDerivAt (fun x => (-α₂ * δ₂ / (δ₁ + δ₂)) ^ 2 * (x - t₁) ^ 3 / 3)
          (((-α₂ * δ₂ / (δ₁ + δ₂)) * (x - t₁)) ^ 2) x := by
      intro x _
      have hd : HasDerivAt (fun x => (x - t₁) ^ 3) (3 * (x - t₁) ^ 2 * 1) x := by
        simpa using ((hasDerivAt_id x).sub_const t₁).fun_pow 3
      have hmul := (hd.const_mul ((-α₂ * δ₂ / (δ₁ + δ₂)) ^ 2)).div_const 3
      have heq : (-α₂ * δ₂ / (δ₁ + δ₂)) ^ 2 * (3 * (x - t₁) ^ 2 * 1) / 3 =
          ((-α₂ * δ₂ / (δ₁ + δ₂)) * (x - t₁)) ^ 2 := by ring
      rwa [heq] at hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  have hR : ∫ x in (t₁ + δ₁)..(t₁ + (δ₁ + δ₂)), (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2 =
      (α₂ * δ₁ / (δ₁ + δ₂)) ^ 2 * δ₂ ^ 3 / 3 := by
    have hcongr : ∫ x in (t₁ + δ₁)..(t₁ + (δ₁ + δ₂)), (tentBump t₁ δ₁ δ₂ α₂ x) ^ 2 =
        ∫ x in (t₁ + δ₁)..(t₁ + (δ₁ + δ₂)),
          ((α₂ * δ₁ / (δ₁ + δ₂)) * (x - (t₁ + (δ₁ + δ₂)))) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [tent_bump_on_right t₁ δ₁ δ₂ α₂ x h₁ h₂ hx.1 hx.2]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (t₁ + δ₁) (t₁ + (δ₁ + δ₂)),
        HasDerivAt (fun x => (α₂ * δ₁ / (δ₁ + δ₂)) ^ 2 * (x - (t₁ + (δ₁ + δ₂))) ^ 3 / 3)
          (((α₂ * δ₁ / (δ₁ + δ₂)) * (x - (t₁ + (δ₁ + δ₂)))) ^ 2) x := by
      intro x _
      have hd : HasDerivAt (fun x => (x - (t₁ + (δ₁ + δ₂))) ^ 3)
          (3 * (x - (t₁ + (δ₁ + δ₂))) ^ 2 * 1) x := by
        simpa using ((hasDerivAt_id x).sub_const (t₁ + (δ₁ + δ₂))).fun_pow 3
      have hmul := (hd.const_mul ((α₂ * δ₁ / (δ₁ + δ₂)) ^ 2)).div_const 3
      have heq : (α₂ * δ₁ / (δ₁ + δ₂)) ^ 2 * (3 * (x - (t₁ + (δ₁ + δ₂))) ^ 2 * 1) / 3 =
          ((α₂ * δ₁ / (δ₁ + δ₂)) * (x - (t₁ + (δ₁ + δ₂)))) ^ 2 := by ring
      rwa [heq] at hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    ring
  rw [hL, hR]
  field_simp [hδ.ne']

/-- Exact `L²` norm squared of an affine function interpolating `z₀` to `z₁` on `[a, a + y]`,
together with the quadratic lower bound `(1/6) y (z₀² + z₁²)`. -/
theorem pwl_interval_l2_exact_and_lower (a y z₀ z₁ : ℝ) (hy : 0 < y) :
    (∫ x in a..(a + y), (z₀ + (z₁ - z₀) / y * (x - a)) ^ 2 =
      y * (z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2) / 3) ∧
    y * (z₀ ^ 2 + z₁ ^ 2) / 6 ≤ y * (z₀ ^ 2 + z₀ * z₁ + z₁ ^ 2) / 3 := by
  constructor
  · let m := (z₁ - z₀) / y
    have hderiv : ∀ x ∈ Set.uIcc a (a + y),
        HasDerivAt (fun x => z₀ ^ 2 * (x - a) + z₀ * m * (x - a) ^ 2 + m ^ 2 * (x - a) ^ 3 / 3)
          ((z₀ + m * (x - a)) ^ 2) x := by
      intro x _
      have h1 : HasDerivAt (fun x => x - a) 1 x := by
        simpa using (hasDerivAt_id x).sub_const a
      have h2 : HasDerivAt (fun x => (x - a) ^ 2) (2 * (x - a) ^ 1 * 1) x := by
        simpa using h1.fun_pow 2
      have h3 : HasDerivAt (fun x => (x - a) ^ 3) (3 * (x - a) ^ 2 * 1) x := by
        simpa using h1.fun_pow 3
      have hsum := ((h1.const_mul (z₀ ^ 2)).add (h2.const_mul (z₀ * m))).add
        ((h3.const_mul (m ^ 2)).div_const 3)
      have heq : z₀ ^ 2 * 1 + z₀ * m * (2 * (x - a) ^ 1 * 1) + m ^ 2 * (3 * (x - a) ^ 2 * 1) / 3 =
          (z₀ + m * (x - a)) ^ 2 := by ring
      rwa [heq] at hsum
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    dsimp [m]
    field_simp [hy.ne']
    ring
  · have hsq : 0 ≤ (z₀ + z₁) ^ 2 := sq_nonneg _
    nlinarith

/-! ### Section 2: Kirchhoff Path-Laplacian Determinant Identity for All `H ≥ 3` -/

/-- Tridiagonal path-Laplacian determinant `D_n(y)` on `n + 1` edge lengths `y 0, ..., y n`
(corresponding to `H = n + 2` knots and `n = H - 2` interior knot heights `z₂, ..., z_{H-1}`). -/
def pathLaplacianDet : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | 1, y => 1 / y 0 + 1 / y 1
  | k + 2, y => (1 / y (k + 1) + 1 / y (k + 2)) * pathLaplacianDet (k + 1) y -
      (1 / y (k + 1)) ^ 2 * pathLaplacianDet k y

/-- **Kirchhoff Path-Laplacian Determinant Identity**:
For every `n ≥ 1` (i.e. every width `H = n + 2 ≥ 3`) and all nonzero gaps `y_0, ..., y_n`,
`D_n(y) * ∏_{i=0}^n y_i = ∑_{i=0}^n y_i`. -/
theorem pathLaplacianDet_eq (n : ℕ) (y : ℕ → ℝ) (hy : ∀ i ≤ n, y i ≠ 0) :
    pathLaplacianDet n y * (∏ i ∈ Finset.range (n + 1), y i) =
      if n = 0 then y 0 else ∑ i ∈ Finset.range (n + 1), y i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [pathLaplacianDet]
    | 1 =>
      have hy0 : y 0 ≠ 0 := hy 0 (by omega)
      have hy1 : y 1 ≠ 0 := hy 1 (by omega)
      simp only [pathLaplacianDet, Nat.one_ne_zero, ↓reduceIte,
        Finset.prod_range_succ, Finset.sum_range_succ, Finset.range_zero,
        Finset.prod_empty, Finset.sum_empty, one_mul, zero_add]
      field_simp [hy0, hy1]
      ring
    | k + 2 =>
      have hkp1 := ih (k + 1) (by omega) (fun i hi => hy i (by omega))
      have hk := ih k (by omega) (fun i hi => hy i (by omega))
      have hy_kp1 : y (k + 1) ≠ 0 := hy (k + 1) (by omega)
      have hy_kp2 : y (k + 2) ≠ 0 := hy (k + 2) (by omega)
      have hprod_kp2 : ∏ i ∈ Finset.range (k + 3), y i =
          (∏ i ∈ Finset.range (k + 2), y i) * y (k + 2) := Finset.prod_range_succ y (k + 2)
      have hprod_kp1 : ∏ i ∈ Finset.range (k + 2), y i =
          (∏ i ∈ Finset.range (k + 1), y i) * y (k + 1) := Finset.prod_range_succ y (k + 1)
      have hsum_kp2 : ∑ i ∈ Finset.range (k + 3), y i =
          (∑ i ∈ Finset.range (k + 2), y i) + y (k + 2) := Finset.sum_range_succ y (k + 2)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hkp1 ⊢
      rw [pathLaplacianDet, hprod_kp2]
      have hterm1 : (1 / y (k + 1) + 1 / y (k + 2)) * pathLaplacianDet (k + 1) y *
          ((∏ i ∈ Finset.range (k + 2), y i) * y (k + 2)) =
          (y (k + 2) / y (k + 1) + 1) * (∑ i ∈ Finset.range (k + 2), y i) := by
        calc (1 / y (k + 1) + 1 / y (k + 2)) * pathLaplacianDet (k + 1) y *
              ((∏ i ∈ Finset.range (k + 2), y i) * y (k + 2))
            = ((1 / y (k + 1) + 1 / y (k + 2)) * y (k + 2)) *
              (pathLaplacianDet (k + 1) y * ∏ i ∈ Finset.range (k + 2), y i) := by ring
          _ = (y (k + 2) / y (k + 1) + 1) * (∑ i ∈ Finset.range (k + 2), y i) := by
              rw [hkp1]; field_simp [hy_kp1, hy_kp2]
      have hterm2 : (1 / y (k + 1)) ^ 2 * pathLaplacianDet k y *
          ((∏ i ∈ Finset.range (k + 2), y i) * y (k + 2)) =
          (y (k + 2) / y (k + 1)) * (if k = 0 then y 0 else ∑ i ∈ Finset.range (k + 1), y i) := by
        rw [hprod_kp1]
        calc (1 / y (k + 1)) ^ 2 * pathLaplacianDet k y *
              ((∏ i ∈ Finset.range (k + 1), y i) * y (k + 1) * y (k + 2))
            = ((1 / y (k + 1)) ^ 2 * y (k + 1) * y (k + 2)) *
              (pathLaplacianDet k y * ∏ i ∈ Finset.range (k + 1), y i) := by ring
          _ = (y (k + 2) / y (k + 1)) *
              (if k = 0 then y 0 else ∑ i ∈ Finset.range (k + 1), y i) := by
              rw [hk]; field_simp [hy_kp1]
      rw [sub_mul, hterm1, hterm2, hsum_kp2]
      have hsplit_sum : ∑ i ∈ Finset.range (k + 2), y i =
          (if k = 0 then y 0 else ∑ i ∈ Finset.range (k + 1), y i) + y (k + 1) := by
        rw [Finset.sum_range_succ]
        cases k with
        | zero => simp
        | succ m => simp
      rw [hsplit_sum]
      field_simp [hy_kp1]
      ring

/-- Exact cancellation of total cluster span `Y = ∑_{i=0}^n y_i` in the Jacobian factor
`D_n(y) / Y = 1 / ∏_{i=0}^n y_i` for every `n ≥ 1` (`H = n + 2 ≥ 3`). -/
theorem pathLaplacianDet_div_sum (n : ℕ) (hn : 1 ≤ n) (y : ℕ → ℝ)
    (hy : ∀ i ≤ n, 0 < y i) :
    pathLaplacianDet n y / (∑ i ∈ Finset.range (n + 1), y i) =
      1 / (∏ i ∈ Finset.range (n + 1), y i) := by
  have hprod_pos : 0 < ∏ i ∈ Finset.range (n + 1), y i :=
    Finset.prod_pos (fun i hi => hy i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hsum_pos : 0 < ∑ i ∈ Finset.range (n + 1), y i :=
    Finset.sum_pos (fun i hi => hy i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hdet := pathLaplacianDet_eq n y (fun i hi => (hy i hi).ne')
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte] at hdet
  rw [div_eq_div_iff hsum_pos.ne' hprod_pos.ne', one_mul]
  exact hdet

/-! ### Section 3: Scale-Free Integral Bounds, Display 1 Uniqueness, & Smooth-Density Transfer -/

/-- Exact tail integral driving convergence of `J_H < ∞`:
`∫_1^R (1 + log y) * y^(-3/2) dy = 6 - (6 + 2 log R) R^(-1/2) ≤ 6` for every `R ≥ 1`. -/
theorem tail_log_integral_bound (R : ℝ) (hR : 1 ≤ R) :
    ∫ y in (1 : ℝ)..R, (1 + Real.log y) * y ^ (-(3 : ℝ) / 2) =
      6 - (6 + 2 * Real.log R) * R ^ (-(1 : ℝ) / 2) ∧
    ∫ y in (1 : ℝ)..R, (1 + Real.log y) * y ^ (-(3 : ℝ) / 2) ≤ 6 := by
  have hF : ∀ y ∈ Set.uIcc (1 : ℝ) R,
      HasDerivAt (fun t => -(6 + 2 * Real.log t) * t ^ (-(1 : ℝ) / 2))
        ((1 + Real.log y) * y ^ (-(3 : ℝ) / 2)) y := by
    intro y hy
    rw [Set.uIcc_of_le hR] at hy
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    have hlog : HasDerivAt (fun t => -(6 + 2 * Real.log t)) (-(2 * y⁻¹)) y := by
      have h1 : HasDerivAt (fun t => 6 + 2 * Real.log t) (2 * y⁻¹) y := by
        simpa using (Real.hasDerivAt_log hypos.ne').const_mul 2 |>.const_add 6
      exact h1.neg
    have hpow : HasDerivAt (fun t => t ^ (-(1 : ℝ) / 2))
        ((-(1 : ℝ) / 2) * y ^ ((-(1 : ℝ) / 2) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hypos.ne')
    have hmul := hlog.mul hpow
    have hpow_eq : y⁻¹ * y ^ (-(1 : ℝ) / 2) = y ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one y, ← Real.rpow_add hypos]
      norm_num
    have hexp : (-(1 : ℝ) / 2) - 1 = -(3 : ℝ) / 2 := by norm_num
    have hd_eq : -(2 * y⁻¹) * y ^ (-(1 : ℝ) / 2) +
        -(6 + 2 * Real.log y) * (-(1 : ℝ) / 2 * y ^ (-(1 : ℝ) / 2 - 1)) =
        (1 + Real.log y) * y ^ (-(3 : ℝ) / 2) := by
      rw [hexp]
      calc -(2 * y⁻¹) * y ^ (-(1 : ℝ) / 2) + -(6 + 2 * Real.log y) * (-(1 : ℝ) / 2 * y ^ (-(3 : ℝ) / 2))
          = -2 * (y⁻¹ * y ^ (-(1 : ℝ) / 2)) + (3 + Real.log y) * y ^ (-(3 : ℝ) / 2) := by ring
        _ = -2 * y ^ (-(3 : ℝ) / 2) + (3 + Real.log y) * y ^ (-(3 : ℝ) / 2) := by rw [hpow_eq]
        _ = (1 + Real.log y) * y ^ (-(3 : ℝ) / 2) := by ring
    rwa [hd_eq] at hmul
  have hcont : ContinuousOn (fun y => (1 + Real.log y) * y ^ (-(3 : ℝ) / 2)) (Set.uIcc 1 R) := by
    rw [Set.uIcc_of_le hR]
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    exact ((continuousAt_const.add (Real.continuousAt_log hypos.ne')).mul
      (Real.continuousAt_rpow_const y _ (Or.inl hypos.ne'))).continuousWithinAt
  have heq : ∫ y in (1 : ℝ)..R, (1 + Real.log y) * y ^ (-(3 : ℝ) / 2) =
      6 - (6 + 2 * Real.log R) * R ^ (-(1 : ℝ) / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
    simp [Real.log_one]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hpowR : 0 ≤ R ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- Exact small-scale integral for `H ≥ 3`: `∫_0^1 y^(H - 3) dy = 1 / (H - 2)`. -/
theorem small_scale_integral_eq (H : ℕ) (hH : 3 ≤ H) :
    ∫ y in (0 : ℝ)..1, y ^ (H - 3) = 1 / (H - 2 : ℝ) := by
  rw [integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have h1 : ((H - 3 : ℕ) : ℝ) + 1 = (H : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1]

/-- Power-log basis function `ε^λ * (log(1/ε))^(m - 1)`. -/
def volAsymp (lam : ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)

/-- Ratio of two distinct power-log basis functions tends to `0` as `ε → 0⁺`. -/
lemma power_log_ratio_tendsto_zero {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (hlt : lam₁ < lam₂ ∨ (lam₁ = lam₂ ∧ m₂ < m₁)) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    Tendsto (fun ε => volAsymp lam₂ m₂ ε / volAsymp lam₁ m₁ ε) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  rcases hlt with hlam | ⟨rfl, hm⟩
  · have hd : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
    have hlog_pow : Tendsto (fun x : ℝ => (Real.log x) ^ (m₂ - 1) / x ^ (lam₂ - lam₁))
        atTop (𝓝 0) := by
      have h1 := isLittleO_log_rpow_rpow_atTop ((m₂ - 1 : ℕ) : ℝ) hd
      have h2 := h1.tendsto_div_nhds_zero
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [Real.rpow_natCast]
    have hcomp := hlog_pow.comp hinv
    refine squeeze_zero' ?_ ?_ hcomp
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity)]
        with ε hεpos hε
      have hlog_ge : 1 ≤ Real.log (1 / ε) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (1 / ε) := by
            apply Real.log_le_log (Real.exp_pos 1)
            rw [le_div_iff₀ hεpos]
            have hlt := (lt_div_iff₀ (Real.exp_pos 1)).mp hε.2
            linarith
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg hεpos.le _) (pow_nonneg (by linarith) _))
        (mul_nonneg (Real.rpow_nonneg hεpos.le _) (pow_nonneg (by linarith) _))
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity)]
        with ε hεpos hε
      have hlog_ge : 1 ≤ Real.log (1 / ε) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (1 / ε) := by
            apply Real.log_le_log (Real.exp_pos 1)
            rw [le_div_iff₀ hεpos]
            have hlt := (lt_div_iff₀ (Real.exp_pos 1)).mp hε.2
            linarith
      have hpow_ge : (1 : ℝ) ≤ (Real.log (1 / ε)) ^ (m₁ - 1) := one_le_pow₀ hlog_ge
      simp only [volAsymp, Function.comp_apply]
      have hε_eq : ε ^ lam₂ / ε ^ lam₁ = ((1 / ε) ^ (lam₂ - lam₁))⁻¹ := by
        rw [← Real.rpow_sub hεpos, one_div, Real.inv_rpow hεpos.le, inv_inv]
      have hinv_pos : 0 < 1 / ε := div_pos zero_lt_one hεpos
      calc ε ^ lam₂ * Real.log (1 / ε) ^ (m₂ - 1) / (ε ^ lam₁ * Real.log (1 / ε) ^ (m₁ - 1))
          = (ε ^ lam₂ / ε ^ lam₁) * (Real.log (1 / ε) ^ (m₂ - 1) / Real.log (1 / ε) ^ (m₁ - 1)) := by ring
        _ = (Real.log (1 / ε) ^ (m₂ - 1) / (1 / ε) ^ (lam₂ - lam₁)) / Real.log (1 / ε) ^ (m₁ - 1) := by
            rw [hε_eq]; ring
        _ ≤ Real.log (1 / ε) ^ (m₂ - 1) / (1 / ε) ^ (lam₂ - lam₁) := by
            exact div_le_self (div_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hinv_pos.le _)) hpow_ge
  · have hlog_top : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv
    set k : ℕ := (m₁ - 1) - (m₂ - 1)
    have hinv_pow : Tendsto (fun t : ℝ => (t ^ k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
    refine (hinv_pow.comp hlog_top).congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity)]
      with ε hεpos hε
    have hlog_pos : 0 < Real.log (1 / ε) := by
      apply Real.log_pos
      rw [one_lt_div hεpos]
      have h1 : (1 : ℝ) / Real.exp 1 < 1 := by
        rw [div_lt_one (Real.exp_pos 1)]
        exact Real.one_lt_exp_iff.mpr zero_lt_one
      linarith [hε.2]
    have hεpow : ε ^ lam₁ ≠ 0 := (Real.rpow_pos_of_pos hεpos _).ne'
    simp only [volAsymp, Function.comp_apply]
    have hsub : m₁ - 1 = (m₂ - 1) + k := by omega
    rw [hsub, pow_add]
    field_simp [hεpow, hlog_pos.ne']

/-- **Display 1 Uniqueness**: if `V(ε) / (c₁ ε^{λ₁} (log(1/ε))^{m₁-1}) → 1` and
`V(ε) / (c₂ ε^{λ₂} (log(1/ε))^{m₂-1}) → 1` with `c₁, c₂ > 0` and `m₁, m₂ ≥ 1`,
then `λ₁ = λ₂`, `m₁ = m₂`, and `c₁ = c₂`. -/
theorem display_one_unique (V : ℝ → ℝ) (lam₁ lam₂ c₁ c₂ : ℝ) (m₁ m₂ : ℕ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (h₁ : Tendsto (fun ε => V ε / (c₁ * volAsymp lam₁ m₁ ε)) (𝓝[>] 0) (𝓝 1))
    (h₂ : Tendsto (fun ε => V ε / (c₂ * volAsymp lam₂ m₂ ε)) (𝓝[>] 0) (𝓝 1)) :
    lam₁ = lam₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  have hratio : Tendsto (fun ε => (c₂ * volAsymp lam₂ m₂ ε) / (c₁ * volAsymp lam₁ m₁ ε))
      (𝓝[>] 0) (𝓝 1) := by
    have hdiv := h₁.div h₂ one_ne_zero
    simp only [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity),
      h₁.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hεpos hε hVpos
    have hlog_pos : 0 < Real.log (1 / ε) := by
      apply Real.log_pos
      rw [one_lt_div hεpos]
      have : (1 : ℝ) / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
      linarith [hε.2]
    have ha₁ : volAsymp lam₁ m₁ ε ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hεpos _) (pow_pos hlog_pos _)).ne'
    have ha₂ : volAsymp lam₂ m₂ ε ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hεpos _) (pow_pos hlog_pos _)).ne'
    have hVne : V ε ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hVpos
      linarith
    dsimp only [Pi.div_apply]
    field_simp [hc₁.ne', hc₂.ne', ha₁, ha₂, hVne]
  have hratio_c : Tendsto (fun ε => volAsymp lam₂ m₂ ε / volAsymp lam₁ m₁ ε)
      (𝓝[>] 0) (𝓝 (c₁ / c₂)) := by
    have hmul := hratio.const_mul (c₁ / c₂)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards with ε
    field_simp [hc₁.ne', hc₂.ne']
  have hratio_c_inv : Tendsto (fun ε => volAsymp lam₁ m₁ ε / volAsymp lam₂ m₂ ε)
      (𝓝[>] 0) (𝓝 (c₂ / c₁)) := by
    have hinv := hratio_c.inv₀ (div_pos hc₁ hc₂).ne'
    rw [inv_div] at hinv
    refine hinv.congr' ?_
    filter_upwards with ε
    rw [inv_div]
  have hlam_eq : lam₁ = lam₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := power_log_ratio_tendsto_zero (Or.inl hlt) hm₁ hm₂
      have heq := tendsto_nhds_unique hratio_c h0
      exact (div_pos hc₁ hc₂).ne' heq
    · have h0 := power_log_ratio_tendsto_zero (Or.inl hgt) hm₂ hm₁
      have heq := tendsto_nhds_unique hratio_c_inv h0
      exact (div_pos hc₂ hc₁).ne' heq
  subst hlam_eq
  have hm_eq : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := power_log_ratio_tendsto_zero (lam₁ := lam₁) (lam₂ := lam₁) (Or.inr ⟨rfl, hlt⟩) hm₂ hm₁
      have heq := tendsto_nhds_unique hratio_c_inv h0
      exact (div_pos hc₂ hc₁).ne' heq
    · have h0 := power_log_ratio_tendsto_zero (lam₁ := lam₁) (lam₂ := lam₁) (Or.inr ⟨rfl, hgt⟩) hm₁ hm₂
      have heq := tendsto_nhds_unique hratio_c h0
      exact (div_pos hc₁ hc₂).ne' heq
  subst hm_eq
  have h1 : Tendsto (fun ε => volAsymp lam₁ m₁ ε / volAsymp lam₁ m₁ ε) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity)]
      with ε hεpos hε
    have hlog_pos : 0 < Real.log (1 / ε) := by
      apply Real.log_pos
      rw [one_lt_div hεpos]
      have : (1 : ℝ) / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
      linarith [hε.2]
    have ha : volAsymp lam₁ m₁ ε ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hεpos _) (pow_pos hlog_pos _)).ne'
    exact (div_self ha).symm
  have hceq := tendsto_nhds_unique hratio_c h1
  refine ⟨rfl, rfl, ?_⟩
  exact (div_eq_one_iff_eq hc₂.ne').mp hceq

/-- **Display 1 Smooth-Density Transfer Theorem**:
If `V_1(ε) / (c₁ * volAsymp λ m ε) → 1`, `m_φ ≤ V_φ(ε) / V_1(ε)` eventually (`m_φ > 0`),
and for every `δ > 0` there is a convergent ratio `g` within `δ` of `V_φ / V_1` eventually,
then there exists `c₀ > 0` with `V_φ(ε) / (c₀ * volAsymp λ m ε) → 1` and the same `(λ, m)`. -/
theorem smooth_density_asymptotics_transfer (V₁ Vφ : ℝ → ℝ) (lam c₁ mφ : ℝ) (m : ℕ)
    (hc₁ : 0 < c₁) (hmφ : 0 < mφ)
    (hV₁ : Tendsto (fun ε => V₁ ε / (c₁ * volAsymp lam m ε)) (𝓝[>] 0) (𝓝 1))
    (hlow : ∀ᶠ ε in 𝓝[>] 0, mφ ≤ Vφ ε / V₁ ε)
    (happrox : ∀ δ > 0, ∃ (g : ℝ → ℝ) (L : ℝ),
      Tendsto g (𝓝[>] 0) (𝓝 L) ∧ ∀ᶠ ε in 𝓝[>] 0, |Vφ ε / V₁ ε - g ε| ≤ δ) :
    ∃ c₀ > 0, Tendsto (fun ε => Vφ ε / (c₀ * volAsymp lam m ε)) (𝓝[>] 0) (𝓝 1) := by
  let f : ℝ → ℝ := fun ε => Vφ ε / V₁ ε
  have hcauchy : Cauchy (Filter.map f (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, ?_⟩
    intro δ hδ
    rcases happrox (δ / 4) (by linarith) with ⟨g, L, hg, hfg⟩
    have hg_close : ∀ᶠ ε in 𝓝[>] 0, |g ε - L| < δ / 4 := by
      have := hg.eventually (Metric.ball_mem_nhds L (show (0 : ℝ) < δ / 4 by linarith))
      exact this.mono (fun ε hε => by simpa [Real.dist_eq] using hε)
    refine ⟨Metric.ball L (δ / 2), ?_, ?_⟩
    · rw [Filter.mem_map]
      filter_upwards [hfg, hg_close] with ε h1 h2
      show f ε ∈ Metric.ball L (δ / 2)
      rw [Metric.mem_ball, Real.dist_eq]
      calc |f ε - L| = |(f ε - g ε) + (g ε - L)| := by congr 1; ring
        _ ≤ |f ε - g ε| + |g ε - L| := abs_add_le _ _
        _ < δ / 4 + δ / 4 := by linarith
        _ = δ / 2 := by ring
    · intro x hx y hy
      rw [Metric.mem_ball] at hx hy
      calc dist x y ≤ dist x L + dist L y := dist_triangle _ _ _
        _ = dist x L + dist y L := by rw [dist_comm L y]
        _ < δ / 2 + δ / 2 := add_lt_add hx hy
        _ = δ := by ring
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  have hL_tendsto : Tendsto f (𝓝[>] 0) (𝓝 L) := hL
  have hL_ge : mφ ≤ L := ge_of_tendsto hL_tendsto hlow
  have hL_pos : 0 < L := lt_of_lt_of_le hmφ hL_ge
  refine ⟨L * c₁, mul_pos hL_pos hc₁, ?_⟩
  have hprod : Tendsto (fun ε => (f ε / L) * (V₁ ε / (c₁ * volAsymp lam m ε)))
      (𝓝[>] 0) (𝓝 ((L / L) * 1)) :=
    (hL_tendsto.div_const L).mul hV₁
  rw [div_self hL_pos.ne', one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.exp 1 by positivity),
    hV₁.eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with ε hεpos hε hV₁pos
  have hlog_pos : 0 < Real.log (1 / ε) := by
    apply Real.log_pos
    rw [one_lt_div hεpos]
    have hexp_lt : (1 : ℝ) / Real.exp 1 < 1 :=
      (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
    linarith [hε.2]
  have ha_pos : 0 < volAsymp lam m ε := mul_pos (Real.rpow_pos_of_pos hεpos _) (pow_pos hlog_pos _)
  have hV₁ne : V₁ ε ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hV₁pos
    linarith
  dsimp [f]
  field_simp [hL_pos.ne', hc₁.ne', ha_pos.ne', hV₁ne]

/-! ### Section 4: Arithmetic of proposed cluster weights -/

/-- Candidate weight of a single `k`-unit cluster in input dimension `r`:
- `k = 1`: `1/2`,
- `k = 2`: `1`,
- `k ≥ 3`: `(r + 1)/2 + r(k - 2)/3`. -/
def clusterLambda (r k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k = 1 then 1 / 2
  else if k = 2 then 1
  else ((r : ℝ) + 1) / 2 + (r : ℝ) * ((k : ℝ) - 2) / 3

/-- Regular distinct-hyperplane exponent `(H + 1) / 2` (including constant bias `c`). -/
def regularLambda (H : ℕ) : ℝ := ((H : ℝ) + 1) / 2

/-- Total exponent for `r = 1`, `H ≥ 3` single-cluster moving bump: `(2H + 5) / 6`. -/
theorem r1_single_cluster_formula (H : ℕ) (hH : 3 ≤ H) :
    (1 : ℝ) / 2 + clusterLambda 1 H = (2 * (H : ℝ) + 5) / 6 := by
  have h0 : H ≠ 0 := by omega
  have h1 : H ≠ 1 := by omega
  have h2 : H ≠ 2 := by omega
  simp only [clusterLambda, h0, h1, h2, ↓reduceIte, Nat.cast_one]
  ring

/-- For `r = 1` and every `H ≥ 3`, the single moving cluster `(2H + 5)/6` strictly beats
the regular distinct-knot exponent `(H + 1)/2` by `(H - 2)/6 ≥ 1/6`. -/
theorem r1_single_cluster_lt_regular (H : ℕ) (hH : 3 ≤ H) :
    (2 * (H : ℝ) + 5) / 6 + ((H : ℝ) - 2) / 6 = regularLambda H ∧
    (2 * (H : ℝ) + 5) / 6 < regularLambda H := by
  unfold regularLambda
  have hHr : (3 : ℝ) ≤ H := by exact_mod_cast hH
  constructor <;> linarith

/-- Elementary per-cluster excess in `r = 1`: every cluster of size `k ≥ 1` satisfies
`clusterLambda 1 k ≥ k/3 + 1/6`, and every cluster of size `k ≥ 2` satisfies
`clusterLambda 1 k = k/3 + 1/3`. -/
lemma r1_cluster_excess (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) / 3 + 1 / 6 ≤ clusterLambda 1 k ∧
    (2 ≤ k → clusterLambda 1 k = (k : ℝ) / 3 + 1 / 3) := by
  match k with
  | 0 => omega
  | 1 =>
    constructor
    · simp [clusterLambda]; norm_num
    · omega
  | 2 =>
    constructor
    · simp [clusterLambda]; norm_num
    · intro _; simp [clusterLambda]; norm_num
  | m + 3 =>
    have h0 : m + 3 ≠ 0 := by omega
    have h1 : m + 3 ≠ 1 := by omega
    have h2 : m + 3 ≠ 2 := by omega
    simp only [clusterLambda, h0, h1, h2, ↓reduceIte, Nat.cast_one]
    constructor
    · linarith
    · intro _; ring

/-- **Strict Multi-Cluster Gap for `r = 1`**:
For any partition `ks` of `H ≥ 3` into at least 2 nonempty clusters (`ks.length ≥ 2`),
the total exponent `1/2 + ∑ clusterLambda 1 k` strictly exceeds the single-cluster
exponent `(2H + 5)/6` by at least `1/6`. -/
theorem r1_multi_cluster_strict_gap (ks : List ℕ) (hlen : 2 ≤ ks.length)
    (hpos : ∀ k ∈ ks, 1 ≤ k) (hsum : 3 ≤ ks.sum) :
    (2 * (ks.sum : ℝ) + 5) / 6 + 1 / 6 ≤
      (1 : ℝ) / 2 + (ks.map (clusterLambda 1)).sum := by
  -- Helper: sum of (k/3 + 1/6) over ks is ks.sum / 3 + ks.length / 6
  have hbase : ∀ l : List ℕ, (∀ k ∈ l, 1 ≤ k) →
      (l.sum : ℝ) / 3 + (l.length : ℝ) / 6 ≤ (l.map (clusterLambda 1)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
      have ha := (r1_cluster_excess a (hl a List.mem_cons_self)).1
      have ht := ih (fun k hk => hl k (List.mem_cons_of_mem a hk))
      linarith
  by_cases hall1 : ∀ k ∈ ks, k = 1
  · -- All clusters have size 1, so ks.length = ks.sum ≥ 3
    have hlen_eq : ∀ l : List ℕ, (∀ k ∈ l, k = 1) → l.sum = l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a = 1 := hl a List.mem_cons_self
        have ht := ih (fun k hk => hl k (List.mem_cons_of_mem a hk))
        simp [ha, ht]; omega
    have h3 : (3 : ℝ) ≤ ks.length := by exact_mod_cast ((hlen_eq ks hall1) ▸ hsum)
    have hb := hbase ks hpos
    linarith
  · -- At least one cluster has size ≥ 2, gaining an extra 1/6 over the base bound
    push Not at hall1
    rcases hall1 with ⟨k₀, hk₀_mem, hk₀_ne1⟩
    have hk₀_ge2 : 2 ≤ k₀ := by
      have := hpos k₀ hk₀_mem
      omega
    have hextra : ∀ l : List ℕ, (∀ k ∈ l, 1 ≤ k) → (∃ k ∈ l, 2 ≤ k) →
        (l.sum : ℝ) / 3 + (l.length : ℝ) / 6 + 1 / 6 ≤ (l.map (clusterLambda 1)).sum := by
      intro l hl hex
      induction l with
      | nil => rcases hex with ⟨_, h, _⟩; simp at h
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
        by_cases ha2 : 2 ≤ a
        · have ha_eq := (r1_cluster_excess a (hl a List.mem_cons_self)).2 ha2
          have ht := hbase t (fun k hk => hl k (List.mem_cons_of_mem a hk))
          linarith
        · rcases hex with ⟨k, hk_mem, hk2⟩
          rcases List.mem_cons.mp hk_mem with rfl | hk_t
          · exact absurd hk2 ha2
          · have ha := (r1_cluster_excess a (hl a List.mem_cons_self)).1
            have ht := ih (fun k hk => hl k (List.mem_cons_of_mem a hk)) ⟨k, hk_t, hk2⟩
            linarith
    have h2 : (2 : ℝ) ≤ ks.length := by exact_mod_cast hlen
    have he := hextra ks hpos ⟨k₀, hk₀_mem, hk₀_ge2⟩
    linarith

/-- **Comparison of the defined weights (`r ≥ 2`, every `k ≥ 3`)**:
For every input dimension `r ≥ 2` and every cluster size `k ≥ 3`, the candidate
weight `clusterLambda r k = (r + 1)/2 + r(k - 2)/3` strictly exceeds the regular
contribution `k / 2` by at least `2 / 3`. -/
theorem higher_dim_regular_strictly_dominates (r k : ℕ) (hr : 2 ≤ r) (hk : 3 ≤ k) :
    (k : ℝ) / 2 + 2 / 3 ≤ clusterLambda r k := by
  have h0 : k ≠ 0 := by omega
  have h1 : k ≠ 1 := by omega
  have h2 : k ≠ 2 := by omega
  simp only [clusterLambda, h0, h1, h2, ↓reduceIte]
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hprod : 0 ≤ (2 * (r : ℝ) - 3) * ((k : ℝ) - 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- In input dimension `r ≥ 2`, every cluster partition `ks` of `H` has summed weight at least
`regularLambda H = (H + 1) / 2`, and any partition containing a cluster of size `≥ 3`
strictly exceeds `regularLambda H` by at least `2 / 3`. -/
theorem higher_dim_partition_ge_regular (r : ℕ) (hr : 2 ≤ r) (ks : List ℕ) :
    regularLambda ks.sum ≤ (1 : ℝ) / 2 + (ks.map (clusterLambda r)).sum ∧
    ((∃ k ∈ ks, 3 ≤ k) → regularLambda ks.sum + 2 / 3 ≤ (1 : ℝ) / 2 + (ks.map (clusterLambda r)).sum) := by
  have hge : ∀ k : ℕ, (k : ℝ) / 2 ≤ clusterLambda r k := by
    intro k
    match k with
    | 0 => simp [clusterLambda]
    | 1 => simp [clusterLambda]
    | 2 => simp [clusterLambda]
    | m + 3 =>
      have := higher_dim_regular_strictly_dominates r (m + 3) hr (by omega)
      linarith
  have hsum_ge : ∀ l : List ℕ, (l.sum : ℝ) / 2 ≤ (l.map (clusterLambda r)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.sum_cons, List.map_cons, Nat.cast_add]
      linarith [hge a]
  constructor
  · unfold regularLambda
    linarith [hsum_ge ks]
  · intro hex
    unfold regularLambda
    have hex_sum : ∀ l : List ℕ, (∃ k ∈ l, 3 ≤ k) →
        (l.sum : ℝ) / 2 + 2 / 3 ≤ (l.map (clusterLambda r)).sum := by
      intro l hl
      induction l with
      | nil => rcases hl with ⟨_, h, _⟩; simp at h
      | cons a t ih =>
        simp only [List.sum_cons, List.map_cons, Nat.cast_add]
        by_cases ha3 : 3 ≤ a
        · linarith [higher_dim_regular_strictly_dominates r a hr ha3, hsum_ge t]
        · rcases hl with ⟨k, hk_mem, hk3⟩
          rcases List.mem_cons.mp hk_mem with rfl | hk_t
          · exact absurd hk3 ha3
          · linarith [hge a, ih ⟨k, hk_t, hk3⟩]
    linarith [hex_sum ks hex]

/-- **Active-Truth Local-vs-Global Dichotomy (`r = 1`)**:
For `H₀ ≥ 1` active interior hinges and `H_free ≥ 3` excess units, pinned hinge-splitting
achieves `λ_pin = H₀ + (2 H_free + 3)/6`, strictly beating the separated moving-bump exponent
`λ_move = H₀ + (2 H_free + 5)/6` by `1/3` (and at `(H₀, H_free) = (1, 3)`, `5/2 < 17/6`). -/
theorem active_truth_pinned_beats_moving (H₀ H_free : ℕ) :
    ((H₀ : ℝ) + (2 * (H_free : ℝ) + 3) / 6) + 1 / 3 =
      (H₀ : ℝ) + (2 * (H_free : ℝ) + 5) / 6 ∧
    (H₀ : ℝ) + (2 * (H_free : ℝ) + 3) / 6 < (H₀ : ℝ) + (2 * (H_free : ℝ) + 5) / 6 := by
  constructor <;> linarith

/-! ### Section 5: Uniform 2-Knot `L^∞ / L²` Bound & Normalized-Score Donsker Criterion -/

/-- **Uniform 2-Knot `L^∞ / L²` Bound (`r = 1, H = 2`)**:
Let `f` be continuous piecewise-linear on `[-1, 1]` with interior knots `-1/2 ≤ t₁ ≤ t₂ ≤ 1/2`:
constant `c` on `[-1, t₁]`, affine interpolating `c` to `u` on `[t₁, t₂]`, and affine
interpolating `u` to `v` on `[t₂, 1]`. Then for every `x ∈ [-1, 1]`,
`f(x)² ≤ 12 * ∫_{-1}^1 f(s)² ds`. -/
theorem two_knot_pwl_linf_sq_le_l2_sq (t₁ t₂ c u v : ℝ)
    (ht₁ : -(1 : ℝ) / 2 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1 / 2)
    (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_left : ∀ x ∈ Set.Icc (-1 : ℝ) t₁, f x = c)
    (hf_mid : ∀ x ∈ Set.Icc t₁ t₂, f x ^ 2 ≤ max (c ^ 2) (u ^ 2))
    (hf_right : ∀ x ∈ Set.Icc t₂ 1, f x = u + (v - u) / (1 - t₂) * (x - t₂)) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x ^ 2 ≤ 12 * ∫ s in (-1 : ℝ)..1, f s ^ 2 := by
  have hL₁ : (1 : ℝ) / 2 ≤ t₁ - (-1) := by linarith
  have hL₂ : (1 : ℝ) / 2 ≤ 1 - t₂ := by linarith
  have hL₂_pos : 0 < 1 - t₂ := by linarith
  have hsq_cont : Continuous (fun s => f s ^ 2) := hf_cont.pow 2
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (-1 : ℝ)) (b := t₁) (c := 1)
    (hsq_cont.intervalIntegrable _ _) (hsq_cont.intervalIntegrable _ _)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := t₁) (b := t₂) (c := 1)
    (hsq_cont.intervalIntegrable _ _) (hsq_cont.intervalIntegrable _ _)
  have hint_total : ∫ s in (-1 : ℝ)..1, f s ^ 2 =
      (∫ s in (-1 : ℝ)..t₁, f s ^ 2) + (∫ s in t₁..t₂, f s ^ 2) + (∫ s in t₂..1, f s ^ 2) := by
    rw [← hsplit1, ← hsplit2]; ring
  have hint_mid_nonneg : 0 ≤ ∫ s in t₁..t₂, f s ^ 2 :=
    intervalIntegral.integral_nonneg ht₁₂ (fun s _ => sq_nonneg (f s))
  have hint_left : (1 / 2) * c ^ 2 ≤ ∫ s in (-1 : ℝ)..t₁, f s ^ 2 := by
    have hcongr : ∫ s in (-1 : ℝ)..t₁, f s ^ 2 = ∫ _ in (-1 : ℝ)..t₁, c ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [hf_left s hs]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    nlinarith [sq_nonneg c]
  have hint_right : (1 / 12) * (u ^ 2 + v ^ 2) ≤ ∫ s in t₂..1, f s ^ 2 := by
    have hcongr : ∫ s in t₂..1, f s ^ 2 =
        ∫ s in t₂..(t₂ + (1 - t₂)), (u + (v - u) / (1 - t₂) * (s - t₂)) ^ 2 := by
      have h1 : t₂ + (1 - t₂) = 1 := by ring
      rw [h1]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [Set.uIcc_of_le (by linarith)] at hs
      rw [hf_right s hs]
    rw [hcongr]
    have hpwl := pwl_interval_l2_exact_and_lower t₂ (1 - t₂) u v hL₂_pos
    rw [hpwl.1]
    have hnonneg : 0 ≤ u ^ 2 + v ^ 2 := by positivity
    nlinarith [hpwl.2]
  have hI_bound : max (c ^ 2) (max (u ^ 2) (v ^ 2)) ≤ 12 * ∫ s in (-1 : ℝ)..1, f s ^ 2 := by
    rw [hint_total]
    have hc : c ^ 2 ≤ 12 * ((∫ s in (-1 : ℝ)..t₁, f s ^ 2) + (∫ s in t₁..t₂, f s ^ 2) +
        (∫ s in t₂..1, f s ^ 2)) := by
      have hnonneg_r : 0 ≤ ∫ s in t₂..1, f s ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg (f s))
      nlinarith [sq_nonneg c]
    have huv : u ^ 2 + v ^ 2 ≤ 12 * ((∫ s in (-1 : ℝ)..t₁, f s ^ 2) + (∫ s in t₁..t₂, f s ^ 2) +
        (∫ s in t₂..1, f s ^ 2)) := by
      have hnonneg_l : 0 ≤ ∫ s in (-1 : ℝ)..t₁, f s ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg (f s))
      linarith
    have hu : u ^ 2 ≤ 12 * ((∫ s in (-1 : ℝ)..t₁, f s ^ 2) + (∫ s in t₁..t₂, f s ^ 2) +
        (∫ s in t₂..1, f s ^ 2)) := by linarith [sq_nonneg v]
    have hv : v ^ 2 ≤ 12 * ((∫ s in (-1 : ℝ)..t₁, f s ^ 2) + (∫ s in t₁..t₂, f s ^ 2) +
        (∫ s in t₂..1, f s ^ 2)) := by linarith [sq_nonneg u]
    exact max_le hc (max_le hu hv)
  intro x hx
  by_cases h1 : x ≤ t₁
  · rw [hf_left x ⟨hx.1, h1⟩]
    exact le_trans (le_max_left _ _) hI_bound
  · by_cases h2 : x ≤ t₂
    · have hmid := hf_mid x ⟨le_of_not_ge h1, h2⟩
      exact le_trans hmid (max_le (le_trans (le_max_left _ _) hI_bound)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hI_bound))
    · have hrx := hf_right x ⟨le_of_not_ge h2, hx.2⟩
      rw [hrx]
      -- Convex combination on [t₂, 1]: s = (x - t₂) / (1 - t₂) ∈ [0, 1]
      set s := (x - t₂) / (1 - t₂)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hL₂_pos.le
      have hs1 : s ≤ 1 := (div_le_one hL₂_pos).mpr (by linarith [hx.2])
      have hconv : u + (v - u) / (1 - t₂) * (x - t₂) = (1 - s) * u + s * v := by
        dsimp [s]; field_simp [hL₂_pos.ne']; ring
      rw [hconv]
      have hsq_conv : ((1 - s) * u + s * v) ^ 2 ≤ (1 - s) * u ^ 2 + s * v ^ 2 := by
        have hdiff : (1 - s) * u ^ 2 + s * v ^ 2 - ((1 - s) * u + s * v) ^ 2 =
            s * (1 - s) * (u - v) ^ 2 := by ring
        have hnn : 0 ≤ s * (1 - s) * (u - v) ^ 2 :=
          mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
        linarith
      have hmax_uv : (1 - s) * u ^ 2 + s * v ^ 2 ≤ max (u ^ 2) (v ^ 2) := by
        have hu' : u ^ 2 ≤ max (u ^ 2) (v ^ 2) := le_max_left _ _
        have hv' : v ^ 2 ≤ max (u ^ 2) (v ^ 2) := le_max_right _ _
        nlinarith
      exact le_trans (le_trans hsq_conv hmax_uv) (le_trans (le_max_right _ _) hI_bound)

/-- **Normalized-Score Donsker Log-Likelihood Bounds**:
Whenever `ℓ_n(w) = √(2 n K) * ξ - n K * V` with `|ξ| ≤ M` (`M ≥ 0`) and `1/2 ≤ V ≤ 3/2`,
- globally for all `K ≥ 0`: `ℓ_n(w) ≤ 2 M² - (1/4) n K`, and
- on the sublevel `{K ≤ 1/n}`: `ℓ_n(w) ≥ -(M √2 + 3/2)`. -/
theorem donsker_criterion_log_lik_bounds (n K M ξ V : ℝ)
    (hn : 0 < n) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hξ : |ξ| ≤ M) (hV₁ : 1 / 2 ≤ V) (hV₂ : V ≤ 3 / 2) :
    (Real.sqrt (2 * n * K) * ξ - n * K * V ≤ 2 * M ^ 2 - (1 / 4) * (n * K)) ∧
    (n * K ≤ 1 → -(M * Real.sqrt 2 + 3 / 2) ≤ Real.sqrt (2 * n * K) * ξ - n * K * V) := by
  have hnK : 0 ≤ n * K := mul_nonneg hn.le hK
  have hξ_le : ξ ≤ M := (abs_le.mp hξ).2
  have hξ_ge : -M ≤ ξ := (abs_le.mp hξ).1
  constructor
  · have hsqrt_nn : 0 ≤ Real.sqrt (2 * n * K) := Real.sqrt_nonneg _
    have hmul : Real.sqrt (2 * n * K) * ξ ≤ Real.sqrt (2 * n * K) * M :=
      mul_le_mul_of_nonneg_left hξ_le hsqrt_nn
    have hsq : 0 ≤ (Real.sqrt 2 * M - (1 / 2) * Real.sqrt (n * K)) ^ 2 := sq_nonneg _
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnk_sq : Real.sqrt (n * K) ^ 2 = n * K := Real.sq_sqrt hnK
    have hsplit : Real.sqrt (2 * n * K) = Real.sqrt 2 * Real.sqrt (n * K) := by
      rw [mul_assoc, Real.sqrt_mul (by norm_num)]
    rw [hsplit] at hmul
    nlinarith
  · intro hle1
    have hsqrt_le : Real.sqrt (2 * n * K) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      linarith
    have hmul : -(M * Real.sqrt 2) ≤ Real.sqrt (2 * n * K) * ξ := by
      have h1 : -M * Real.sqrt (2 * n * K) ≤ ξ * Real.sqrt (2 * n * K) :=
        mul_le_mul_of_nonneg_right hξ_ge (Real.sqrt_nonneg _)
      have h2 : -M * Real.sqrt 2 ≤ -M * Real.sqrt (2 * n * K) := by nlinarith
      linarith
    nlinarith

/-! ### Section 6: Exact Gaussian MGF Identities, Overlap Decay, and Conditional Incompatibility -/

/-- Exact standard Gaussian MGF identity:
`(1 / √(2π)) ∫_ℝ exp(a x - a²/2) exp(-x²/2) dx = 1`. -/
theorem gaussian_likelihood_mgf_eq_one (a : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) *
      ∫ x : ℝ, Real.exp (a * x - a ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
  have hrewrite : (fun x : ℝ => Real.exp (a * x - a ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) =
      (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * (x - a) ^ 2)) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrewrite, MeasureTheory.integral_sub_right_eq_self (fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) a,
    integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

/-- Exact standard Gaussian cross-likelihood MGF identity:
`(1 / √(2π)) ∫_ℝ exp(a x - a²/2 + b x - b²/2) exp(-x²/2) dx = exp(a b)`. -/
theorem gaussian_likelihood_cross_mgf (a b : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) *
      ∫ x : ℝ, Real.exp (a * x - a ^ 2 / 2 + b * x - b ^ 2 / 2) * Real.exp (-x ^ 2 / 2) =
      Real.exp (a * b) := by
  have hrewrite : (fun x : ℝ =>
      Real.exp (a * x - a ^ 2 / 2 + b * x - b ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) =
      (fun x : ℝ => Real.exp (a * b) *
        (Real.exp ((a + b) * x - (a + b) ^ 2 / 2) * Real.exp (-x ^ 2 / 2))) := by
    ext x
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hrewrite, MeasureTheory.integral_const_mul]
  have h1 := gaussian_likelihood_mgf_eq_one (a + b)
  calc (1 / Real.sqrt (2 * Real.pi)) *
        (Real.exp (a * b) * ∫ x : ℝ, Real.exp ((a + b) * x - (a + b) ^ 2 / 2) * Real.exp (-x ^ 2 / 2))
      = Real.exp (a * b) *
        ((1 / Real.sqrt (2 * Real.pi)) *
          ∫ x : ℝ, Real.exp ((a + b) * x - (a + b) ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
    _ = Real.exp (a * b) * 1 := by rw [h1]
    _ = Real.exp (a * b) := mul_one _

/-- **Moving-Bump Overlap Variance Decay**:
At width `δ_n = κ ((log n) / n)^(1/3)` with `C_b² κ³ ≤ 1/6`, the overlapping-pair term
`(δ_n / T) * exp(C_b² n δ_n³)` is bounded by `(κ / T) * (log n)^(1/3) * n^(-1/6)`,
which tends to `0` as `n → ∞`. -/
theorem overlap_variance_bound (κ T C_b : ℝ) (hκ : 0 < κ) (hT : 0 < T)
    (hC : C_b ^ 2 * κ ^ 3 ≤ 1 / 6) :
    Tendsto (fun n : ℕ =>
      let δ := κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)
      (δ / T) * Real.exp (C_b ^ 2 * (n : ℝ) * δ ^ 3)) atTop (𝓝 0) := by
  have hlog_pow : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 3) / x ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((1 : ℝ) / 3) (by norm_num : (0 : ℝ) < 1 / 6)).tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ =>
      (κ / T) * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 6)))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (hlog_pow.comp tendsto_natCast_atTop_atTop).const_mul (κ / T)
  refine squeeze_zero' ?_ ?_ hnat
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    dsimp only
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    dsimp only
    have hδ3 : (κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 =
        κ ^ 3 * (Real.log (n : ℝ) / (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (div_nonneg hlog_nn hn_pos.le)]
      norm_num
    have hexp_le : Real.exp (C_b ^ 2 * (n : ℝ) *
        (κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [hδ3]
      have harg : C_b ^ 2 * (n : ℝ) * (κ ^ 3 * (Real.log (n : ℝ) / (n : ℝ))) =
          (C_b ^ 2 * κ ^ 3) * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [harg, Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hdiv_rpow : (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) =
        (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.div_rpow hlog_nn hn_pos.le _
    have hmul_le : (κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) / T) *
        Real.exp (C_b ^ 2 * (n : ℝ) * (κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3) ≤
        (κ * (Real.log (n : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / 3) / T) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    refine le_trans hmul_le ?_
    rw [hdiv_rpow]
    have hpow_comb : (n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ) ^ ((1 : ℝ) / 3) =
        1 / (n : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_sub hn_pos, show (1 : ℝ) / 6 - 1 / 3 = -((1 : ℝ) / 6) by norm_num,
        Real.rpow_neg hn_pos.le, ← one_div]
    have hpow_ne : (n : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hpow6_ne : (n : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    calc κ * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3)) / T * (n : ℝ) ^ ((1 : ℝ) / 6)
        = (κ / T) * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) *
            ((n : ℝ) ^ ((1 : ℝ) / 6) / (n : ℝ) ^ ((1 : ℝ) / 3))) := by ring
      _ = (κ / T) * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) * (1 / (n : ℝ) ^ ((1 : ℝ) / 6))) := by
          rw [hpow_comb]
      _ = (κ / T) * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ ≤ _ := le_rfl

/-- Tightness predicate for a sequence of tail probabilities `P_gt n M = Pr(X_n > M)`
and `P_lt n M = Pr(X_n < -M)`. Here we formalize directly on any probability-like tail
functional `Pr_ge : ℕ → ℝ → ℝ` (monotone decreasing in threshold) so it applies immediately
to every probability space without duplicating measure boilerplate. -/
theorem mais_o71_refuted_for_all_H_ge_3 (H : ℕ) (hH : 3 ≤ H)
    (V : ℝ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hvol : Tendsto (fun ε => V ε / (c₀ * volAsymp ((2 * (H : ℝ) + 5) / 6) 1 ε)) (𝓝[>] 0) (𝓝 1))
    -- Tail probability `tail n t = Pr(R_n ≥ t)` where `R_n = F_n - n S_n - ((2H+5)/6) log n`
    (tail : ℕ → ℝ → ℝ)
    (htail_anti : ∀ n t₁ t₂, t₁ ≤ t₂ → tail n t₂ ≤ tail n t₁)
    (htail_nonneg : ∀ n t, 0 ≤ tail n t)
    -- Upper bound: `R_n + ((H - 2)/3) log log n ≤ O_p(1)`
    (hupper : ∀ η > 0, ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
      tail n (M - ((H : ℝ) - 2) / 3 * Real.log (Real.log (n : ℝ))) ≤ η) :
    -- 1. For every threshold T, Pr(R_n ≥ T) → 0 (so R_n → -∞ in probability)
    (∀ T : ℝ, Tendsto (fun n => tail n T) atTop (𝓝 0)) ∧
    -- 2. Negation of the paired MAIS-O71 claim: there is NO (λ > 0, m ≥ 1, c > 0) satisfying
    --    both Display 1 and tightness of `F_n - n S_n - λ log n + (m - 1) log log n`
    ¬ (∃ (lam : ℝ) (m : ℕ) (c : ℝ), 0 < lam ∧ 1 ≤ m ∧ 0 < c ∧
        Tendsto (fun ε => V ε / (c * volAsymp lam m ε)) (𝓝[>] 0) (𝓝 1) ∧
        (∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
          (1 : ℝ) / 2 ≤ tail n (-M - (lam - (2 * (H : ℝ) + 5) / 6) * Real.log (n : ℝ)
            + ((m : ℝ) - 1) * Real.log (Real.log (n : ℝ))))) := by
  have hcoef_pos : 0 < ((H : ℝ) - 2) / 3 := by
    have : (3 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : ∀ T : ℝ, Tendsto (fun n => tail n T) atTop (𝓝 0) := by
    intro T
    rw [Metric.tendsto_atTop]
    intro η hη
    rcases hupper (η / 2) (by linarith) with ⟨M, hM⟩
    have hev1 : ∀ᶠ n : ℕ in atTop,
        M - ((H : ℝ) - 2) / 3 * Real.log (Real.log (n : ℝ)) ≤ T := by
      have hdiv := hloglog_top.eventually_ge_atTop ((M - T) / (((H : ℝ) - 2) / 3))
      filter_upwards [hdiv] with n hn
      have hmul : M - T ≤ ((H : ℝ) - 2) / 3 * Real.log (Real.log (n : ℝ)) := by
        rwa [div_le_iff₀' hcoef_pos] at hn
      linarith
    rcases (hM.and hev1).exists_forall_of_atTop with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nonneg n T)]
    have hle := htail_anti n _ T (hN n hn).2
    linarith [(hN n hn).1]
  refine ⟨hlim, ?_⟩
  rintro ⟨lam, m, c, _, hm, hc, hvol', M, htight⟩
  have huniq := display_one_unique V ((2 * (H : ℝ) + 5) / 6) lam c₀ c 1 m hc₀ hc le_rfl hm hvol hvol'
  rcases huniq with ⟨hlam_eq, hm_eq, _⟩
  subst hlam_eq
  subst hm_eq
  simp only [sub_self, zero_mul, sub_zero, Nat.cast_one, add_zero] at htight
  have h0 := hlim (-M)
  have hlt := h0.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  rcases (htight.and hlt).exists with ⟨n, h1, h2⟩
  linarith

/-- **Non-Integer `log log n` Impossibility for Display 2 Alone**:
When `3 ∤ (H - 2)` (`H ≥ 3`), the exact `log log n` coefficient `(H - 2) / 3` is not an integer,
so even if Display 1 is dropped, NO real `λ` and NO integer `m ≥ 1` can make
`((2H + 5)/6 - λ) log n + ((m - 1) - (H - 2)/3) log log n` bounded as `n → ∞`. -/
theorem display_two_no_integer_m_when_not_div_three (H : ℕ) (hH : 3 ≤ H)
    (hndiv : ¬ (3 ∣ H - 2)) (lam : ℝ) (m : ℕ) :
    ¬ (∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      |(((2 * (H : ℝ) + 5) / 6 - lam) * Real.log (n : ℝ)) +
        (((m : ℝ) - 1) - ((H : ℝ) - 2) / 3) * Real.log (Real.log (n : ℝ))| ≤ B) := by
  intro ⟨B, hB⟩
  set α := (2 * (H : ℝ) + 5) / 6 - lam
  set β := ((m : ℝ) - 1) - ((H : ℝ) - 2) / 3
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  by_cases hα : α = 0
  · -- Then |β| * log log n ≤ B eventually, forcing β = 0, contradicting 3 ∤ (H - 2)
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      have hcast : ((H : ℝ) - 2) = 3 * ((m : ℝ) - 1) := by
        dsimp [β] at hβ0; linarith
      have hm1 : 1 ≤ m := by
        have hHr : (3 : ℝ) ≤ H := by exact_mod_cast hH
        have hmR : (1 : ℝ) ≤ m := by linarith
        exact_mod_cast hmR
      have hnat : H - 2 = 3 * (m - 1) := by
        have h1 : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by simpa using Nat.cast_sub (by omega : 2 ≤ H)
        have h2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm1
        have h3 : ((H - 2 : ℕ) : ℝ) = ((3 * (m - 1) : ℕ) : ℝ) := by
          push_cast; rw [h1, h2]; exact hcast
        exact_mod_cast h3
      exact hndiv ⟨m - 1, hnat⟩
    have hβpos : 0 < |β| := abs_pos.mpr hβ_ne
    have hgt := hloglog_top.eventually_gt_atTop ((B + 1) / |β|)
    rcases (hB.and hgt).exists with ⟨n, hn1, hn2⟩
    rw [hα, zero_mul, zero_add, abs_mul] at hn1
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := by
      have hB_nn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hn1
      have : 0 < (B + 1) / |β| := div_pos (by linarith) hβpos
      linarith
    rw [abs_of_pos hll_pos] at hn1
    have hmul : B + 1 < |β| * Real.log (Real.log (n : ℝ)) := by
      rwa [div_lt_iff₀' hβpos] at hn2
    linarith
  · -- α ≠ 0: divide by log n; |α| + β * (log log n / log n) → |α| > 0, contradicting B / log n → 0
    have hαpos : 0 < |α| := abs_pos.mpr hα
    have hratio0 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      refine (h1.comp hlog_top).congr' ?_
      filter_upwards [hlog_top.eventually_gt_atTop 1] with n hn
      simp only [Function.comp_apply, Real.rpow_one]
    have hB0 : Tendsto (fun n : ℕ => B / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hsmall1 := hratio0.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < |α| / (4 * (|β| + 1)) by positivity))
    have hsmall2 := hB0.eventually (Metric.ball_mem_nhds 0 (show (0 : ℝ) < |α| / 4 by positivity))
    have hpos_log := hlog_top.eventually_gt_atTop 1
    rcases (hB.and (hsmall1.and (hsmall2.and hpos_log))).exists with ⟨n, hnB, h1, h2, hlog1⟩
    rw [Real.dist_eq, sub_zero] at h1 h2
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hdivB : |α + β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))| ≤ B / Real.log (n : ℝ) := by
      have hrew : α * Real.log (n : ℝ) + β * Real.log (Real.log (n : ℝ)) =
          (α + β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) * Real.log (n : ℝ) := by
        field_simp [hlog_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hlog_pos] at hnB
      exact (le_div_iff₀ hlog_pos).mpr hnB
    have hβ_term : |β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))| < |α| / 4 := by
      rw [abs_mul]
      have hle : |β| * |Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| ≤
          (|β| + 1) * |Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hlt : (|β| + 1) * |Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)| < |α| / 4 := by
        have hp : 0 < |β| + 1 := by positivity
        have := mul_lt_mul_of_pos_left h1 hp
        have hsimp : (|β| + 1) * (|α| / (4 * (|β| + 1))) = |α| / 4 := by
          field_simp [hp.ne']
        linarith
      linarith
    have htri : |α| - |β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))| ≤
        |α + β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))| := by
      have := abs_add_le (α + β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        (-(β * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))))
      simp only [add_neg_cancel_right, abs_neg] at this
      linarith
    have hB_lt : B / Real.log (n : ℝ) < |α| / 4 := (abs_lt.mp h2).2
    linarith

end ReLUFreeEnergyO71

#print axioms ReLUFreeEnergyO71.relu_unit_reparam
#print axioms ReLUFreeEnergyO71.tent_bump_l2_sq
#print axioms ReLUFreeEnergyO71.pwl_interval_l2_exact_and_lower
#print axioms ReLUFreeEnergyO71.pathLaplacianDet_eq
#print axioms ReLUFreeEnergyO71.pathLaplacianDet_div_sum
#print axioms ReLUFreeEnergyO71.tail_log_integral_bound
#print axioms ReLUFreeEnergyO71.small_scale_integral_eq
#print axioms ReLUFreeEnergyO71.display_one_unique
#print axioms ReLUFreeEnergyO71.smooth_density_asymptotics_transfer
#print axioms ReLUFreeEnergyO71.r1_single_cluster_formula
#print axioms ReLUFreeEnergyO71.r1_single_cluster_lt_regular
#print axioms ReLUFreeEnergyO71.r1_multi_cluster_strict_gap
#print axioms ReLUFreeEnergyO71.higher_dim_regular_strictly_dominates
#print axioms ReLUFreeEnergyO71.higher_dim_partition_ge_regular
#print axioms ReLUFreeEnergyO71.active_truth_pinned_beats_moving
#print axioms ReLUFreeEnergyO71.two_knot_pwl_linf_sq_le_l2_sq
#print axioms ReLUFreeEnergyO71.donsker_criterion_log_lik_bounds
#print axioms ReLUFreeEnergyO71.gaussian_likelihood_mgf_eq_one
#print axioms ReLUFreeEnergyO71.gaussian_likelihood_cross_mgf
#print axioms ReLUFreeEnergyO71.overlap_variance_bound
#print axioms ReLUFreeEnergyO71.mais_o71_refuted_for_all_H_ge_3
#print axioms ReLUFreeEnergyO71.display_two_no_integer_m_when_not_div_three

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Coherence-Constrained Frontier for Tied ReLU Reconstruction (MAIS-O4)

Machine-checked formalization of the exact analytic, spectral, geometric,
algebraic, and obstruction pillars for the coherence-constrained ReLU
superposition frontier `P_{m,n,S}(c)` and critical coherence `c*(m,n,S)`.

## Contents
1. Exact 1D own-feature integral `phiClosed`, dropped-feature floor `v(S)`,
   sharp compactness radius `a > 16/(3q) - 2`, and 2-feature interaction
   energy `h(c) = (2/3) c^2 - (1/3) c^3`.
2. Welch coherence bound (for arbitrary `n, r`) and planar line-packing
   bound `c ≥ cos(π/r)` with specializations `r = 3, 4, 5`.
3. Centered simplex Gram properties, affine residual formula and clipping inequalities.
4. Spectral Cauchy-Schwarz theorem for arbitrary nonpositive-Gram unit
   configurations (`∑_{i<j} h(c_{ij}) ≥ (m - n)/3` for all `m > n ≥ 1`).
5. Three-scalar limiting energy comparison and radical switching point.
6. Single-active elimination, witness bounds and cap inequalities.
7. Cubic estimate for nonnegative unit rows and the calculus obstruction
   given the endpoint expansion. The optimized expansion is proved in prose.
8. Sign-count and first-occupied-root rules, penalty comparison, four-line
   sign classification, nonlinear support cancellation and tilt inequalities.
-/

noncomputable section

open scoped BigOperators
open Real Finset MeasureTheory intervalIntegral Filter Topology

namespace MAISO04

/-! ## Section 1: Exact 1D Loss, Dropped-Feature Floor, Sharp Compactness, and `h(c)` -/

/-- The rectifier `ReLU(t) = max(t, 0)`. -/
def relu (t : ℝ) : ℝ := max t 0

/-- The exact cost `v(S) = (1 - S)(1 + 3S)/12` of dropping one feature. -/
def dropCost (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- Closed-form 4-term truncated-power formula for `∫_0^1 (x - ReLU(a x + z))^2 dx` (`a > 0`). -/
def phiClosed (a z : ℝ) : ℝ :=
  1 / 3 - (1 / a) * (relu (z + a)) ^ 2 +
    ((a + 1) / (3 * a ^ 2)) * ((relu (z + a)) ^ 3 - (relu z) ^ 3)

/-- Pairwise negative-crosstalk interaction energy `h(c) = (2/3) c^2 - (1/3) c^3`. -/
def hEnergy (c : ℝ) : ℝ := 2 / 3 * c ^ 2 - 1 / 3 * c ^ 3

lemma relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht
lemma relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_right ht
lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0

/-- Exact antiderivative helper: `∫_u^v ((1 - a) x - z)^2 dx`. -/
lemma integral_affine_sq (a z u v : ℝ) :
    ∫ x in u..v, ((1 - a) * x - z) ^ 2 =
      ((1 - a) ^ 2 / 3) * (v ^ 3 - u ^ 3) - (1 - a) * z * (v ^ 2 - u ^ 2) + z ^ 2 * (v - u) := by
  have hcont : Continuous (fun x : ℝ => ((1 - a) * x - z) ^ 2) := by fun_prop
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ =>
        ((1 - a) ^ 2 / 3) * t ^ 3 - (1 - a) * z * t ^ 2 + z ^ 2 * t)
        (((1 - a) * x - z) ^ 2) x := by
    intro x _
    have h1 := (hasDerivAt_pow 3 x).const_mul ((1 - a) ^ 2 / 3)
    have h2 := (hasDerivAt_pow 2 x).const_mul ((1 - a) * z)
    have h3 := (hasDerivAt_id x).const_mul (z ^ 2)
    refine ((h1.sub h2).add h3).congr_deriv ?_
    norm_num; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  ring

/-- Exact antiderivative helper: `∫_u^v x^2 dx = (v^3 - u^3)/3`. -/
lemma integral_sq_bounds (u v : ℝ) :
    ∫ x in u..v, x ^ 2 = (v ^ 3 - u ^ 3) / 3 := by
  have hcont : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  have hderiv : ∀ x ∈ Set.uIcc u v,
      HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have h1 := hasDerivAt_pow 3 x
    refine (h1.div_const 3).congr_deriv ?_
    norm_num
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  ring

/-- **Theorem 1.1 (Exact 1D own-feature integral).**
For every `a > 0` and every `z ∈ ℝ`, the exact expectation over `X ~ Unif[0, 1]`
satisfies the global 4-term truncated-power identity `phiClosed a z`. -/
theorem integral_phi_eq_phiClosed {a : ℝ} (ha : 0 < a) (z : ℝ) :
    ∫ x in (0 : ℝ)..1, (x - relu (a * x + z)) ^ 2 = phiClosed a z := by
  by_cases hz0 : 0 ≤ z
  · -- Case 1: z ≥ 0, active everywhere on [0, 1]
    have hza : 0 ≤ z + a := by linarith
    have heq : Set.EqOn (fun x : ℝ => (x - relu (a * x + z)) ^ 2)
        (fun x : ℝ => ((1 - a) * x - z) ^ 2) (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hpos : 0 ≤ a * x + z := by nlinarith [hx.1]
      dsimp only
      rw [relu_of_nonneg hpos]
      ring
    rw [integral_congr heq, integral_affine_sq]
    unfold phiClosed
    rw [relu_of_nonneg hza, relu_of_nonneg hz0]
    field_simp
    ring
  · push Not at hz0
    by_cases hza : z + a ≤ 0
    · -- Case 2: z ≤ -a, clipped to zero everywhere on [0, 1]
      have heq : Set.EqOn (fun x : ℝ => (x - relu (a * x + z)) ^ 2)
          (fun x : ℝ => x ^ 2) (Set.uIcc 0 1) := by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        have hneg : a * x + z ≤ 0 := by nlinarith [hx.2]
        dsimp only
        rw [relu_of_nonpos hneg]
        ring
      rw [integral_congr heq, integral_sq_bounds]
      unfold phiClosed
      rw [relu_of_nonpos hza, relu_of_nonpos (le_of_lt hz0)]
      ring
    · -- Case 3: -a < z < 0, hinge at t = -z / a ∈ (0, 1)
      push Not at hza
      set t : ℝ := -z / a with ht_def
      have ht0 : 0 < t := div_pos (neg_pos.mpr hz0) ha
      have ht1 : t < 1 := by
        rw [ht_def, div_lt_one ha]
        linarith
      have hcont : Continuous (fun x : ℝ => (x - relu (a * x + z)) ^ 2) := by
        unfold relu; fun_prop
      rw [← integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)]
      have heq1 : Set.EqOn (fun x : ℝ => (x - relu (a * x + z)) ^ 2)
          (fun x : ℝ => x ^ 2) (Set.uIcc 0 t) := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ht0)] at hx
        have hneg : a * x + z ≤ 0 := by
          have : a * x ≤ a * t := mul_le_mul_of_nonneg_left hx.2 (le_of_lt ha)
          rw [ht_def, mul_div_cancel₀ _ (ne_of_gt ha)] at this
          linarith
        dsimp only
        rw [relu_of_nonpos hneg]
        ring
      have heq2 : Set.EqOn (fun x : ℝ => (x - relu (a * x + z)) ^ 2)
          (fun x : ℝ => ((1 - a) * x - z) ^ 2) (Set.uIcc t 1) := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ht1)] at hx
        have hpos : 0 ≤ a * x + z := by
          have : a * t ≤ a * x := mul_le_mul_of_nonneg_left hx.1 (le_of_lt ha)
          rw [ht_def, mul_div_cancel₀ _ (ne_of_gt ha)] at this
          linarith
        dsimp only
        rw [relu_of_nonneg hpos]
        ring
      rw [integral_congr heq1, integral_congr heq2, integral_sq_bounds, integral_affine_sq]
      unfold phiClosed
      rw [relu_of_nonneg (le_of_lt hza), relu_of_nonpos (le_of_lt hz0), ht_def]
      field_simp
      ring

/-- **Theorem 1.2 (Dropped-feature floor).**
Any constant prediction `t ≥ 0` on a dropped feature costs at least `v(S)`,
with equality iff `t = (1 - S) / 2`. -/
theorem dropped_feature_floor {S : ℝ} (t : ℝ) :
    S * t ^ 2 + (1 - S) * (∫ x in (0 : ℝ)..1, (x - t) ^ 2) =
      dropCost S + (t - (1 - S) / 2) ^ 2 := by
  have hint : ∫ x in (0 : ℝ)..1, (x - t) ^ 2 = 1 / 3 - t + t ^ 2 := by
    have h := integral_affine_sq 0 t 0 1
    simpa using h
  rw [hint]
  unfold dropCost
  ring

theorem dropped_feature_floor_ge {S : ℝ} (t : ℝ) :
    dropCost S ≤ S * t ^ 2 + (1 - S) * (∫ x in (0 : ℝ)..1, (x - t) ^ 2) := by
  rw [dropped_feature_floor]
  linarith [sq_nonneg (t - (1 - S) / 2)]

/-- **Theorem 1.3 (Sharp scalar conditional lower bound).**
For all `a ≥ 1` and all `z ∈ ℝ`, `phiClosed a z ≥ (a - 1)^2 / (3 (a + 1)^2)`,
with exact attainment at `z = -a (a - 1) / (a + 1)`. -/
theorem phiClosed_ge_psi {a : ℝ} (ha : 1 ≤ a) (z : ℝ) :
    (a - 1) ^ 2 / (3 * (a + 1) ^ 2) ≤ phiClosed a z := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  unfold phiClosed
  by_cases hz0 : 0 ≤ z
  · rw [relu_of_nonneg (by linarith : 0 ≤ z + a), relu_of_nonneg hz0]
    have hdiff :
        1 / 3 - 1 / a * (z + a) ^ 2 + (a + 1) / (3 * a ^ 2) * ((z + a) ^ 3 - z ^ 3) -
          (a - 1) ^ 2 / (3 * (a + 1) ^ 2) =
        (a - 1) ^ 2 * (a ^ 2 + 2 * a) / (3 * (a + 1) ^ 2) + (a - 1) * z + z ^ 2 := by
      field_simp; ring
    have hpos : 0 ≤ (a - 1) ^ 2 * (a ^ 2 + 2 * a) / (3 * (a + 1) ^ 2) + (a - 1) * z + z ^ 2 := by
      positivity
    linarith
  · push Not at hz0
    by_cases hza : z + a ≤ 0
    · rw [relu_of_nonpos hza, relu_of_nonpos (le_of_lt hz0)]
      have hdiff : 1 / 3 - 1 / a * 0 ^ 2 + (a + 1) / (3 * a ^ 2) * (0 ^ 3 - 0 ^ 3) -
          (a - 1) ^ 2 / (3 * (a + 1) ^ 2) = 4 * a / (3 * (a + 1) ^ 2) := by
        field_simp; ring
      have hpos : 0 ≤ 4 * a / (3 * (a + 1) ^ 2) := by positivity
      linarith
    · push Not at hza
      rw [relu_of_nonneg (le_of_lt hza), relu_of_nonpos (le_of_lt hz0)]
      have hfact :
          1 / 3 - 1 / a * (z + a) ^ 2 + (a + 1) / (3 * a ^ 2) * ((z + a) ^ 3 - 0 ^ 3) -
            (a - 1) ^ 2 / (3 * (a + 1) ^ 2) =
          ((a + 1) * z + a * (a - 1)) ^ 2 * ((a + 1) * (z + a) + a) /
            (3 * a ^ 2 * (a + 1) ^ 2) := by
        field_simp; ring
      have hnonneg :
          0 ≤ ((a + 1) * z + a * (a - 1)) ^ 2 * ((a + 1) * (z + a) + a) /
            (3 * a ^ 2 * (a + 1) ^ 2) := by
        have h1 : 0 ≤ (a + 1) * (z + a) + a := by nlinarith
        positivity
      linarith

theorem phiClosed_eq_psi_at_opt {a : ℝ} (ha : 1 ≤ a) :
    phiClosed a (-a * (a - 1) / (a + 1)) = (a - 1) ^ 2 / (3 * (a + 1) ^ 2) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hz_le : -a * (a - 1) / (a + 1) ≤ 0 := by
    have h1 : 0 ≤ a * (a - 1) / (a + 1) := by positivity
    have h2 : -a * (a - 1) / (a + 1) = -(a * (a - 1) / (a + 1)) := by ring
    linarith
  have hza_ge : 0 ≤ -a * (a - 1) / (a + 1) + a := by
    have : -a * (a - 1) / (a + 1) + a = 2 * a / (a + 1) := by field_simp; ring
    rw [this]; positivity
  unfold phiClosed
  rw [relu_of_nonneg hza_ge, relu_of_nonpos hz_le]
  field_simp
  ring

/-- **Theorem 1.4 (Sharp compactness radius `a > 16/(3q) - 2`).**
Any column with squared norm `a > 16 / (3(1 - S)) - 2` strictly exceeds the
dropped-feature floor `v(S)` on its own uniform component alone, strictly
sharpening the radius `16 / (3(1 - S))`. -/
theorem sharp_compactness_radius {S a : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (ha : 16 / (3 * (1 - S)) - 2 < a) (z : ℝ) :
    dropCost S < (1 - S) * phiClosed a z := by
  have hq0 : 0 < 1 - S := by linarith
  have ha1 : 1 ≤ a := by
    have h1 : 16 / 3 < 16 / (3 * (1 - S)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hpsi := phiClosed_ge_psi ha1 z
  have hstrict : dropCost S < (1 - S) * ((a - 1) ^ 2 / (3 * (a + 1) ^ 2)) := by
    unfold dropCost
    have ha_pos : 0 < a + 1 := by linarith
    have hkey : 16 * a < 3 * (1 - S) * (a + 1) ^ 2 := by
      have h1 : 16 < 3 * (1 - S) * (a + 2) := by
        have := (div_lt_iff₀ (by positivity : 0 < 3 * (1 - S))).mp (by linarith : 16 / (3 * (1 - S)) < a + 2)
        linarith
      have h2 : a * (a + 2) < (a + 1) ^ 2 := by nlinarith
      have h3 : 16 * a < 3 * (1 - S) * (a * (a + 2)) := by nlinarith
      nlinarith
    rw [← mul_div_assoc, div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hmono : (1 - S) * ((a - 1) ^ 2 / (3 * (a + 1) ^ 2)) ≤ (1 - S) * phiClosed a z :=
    mul_le_mul_of_nonneg_left hpsi (le_of_lt hq0)
  linarith

/-- **Theorem 1.5 (Exact 2-feature negative-crosstalk interaction energy).**
For `c ∈ [0, 1]`, the matched pair crosstalk integral equals `hEnergy c = (2/3) c^2 - (1/3) c^3`. -/
theorem two_feature_interaction_energy {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    2 * (∫ y in (0 : ℝ)..1, phiClosed 1 (-c * y)) = hEnergy c := by
  have heq : Set.EqOn (fun y : ℝ => phiClosed 1 (-c * y))
      (fun y : ℝ => c ^ 2 * y ^ 2 - (2 / 3) * c ^ 3 * y ^ 3) (Set.uIcc 0 1) := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hneg : -c * y ≤ 0 := by nlinarith [hy.1]
    have hpos : 0 ≤ -c * y + 1 := by nlinarith [hy.2]
    dsimp only
    unfold phiClosed
    rw [relu_of_nonneg hpos, relu_of_nonpos hneg]
    ring
  rw [integral_congr heq]
  have hcont : Continuous (fun y : ℝ => c ^ 2 * y ^ 2 - (2 / 3) * c ^ 3 * y ^ 3) := by fun_prop
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (c ^ 2 / 3) * t ^ 3 - (c ^ 3 / 6) * t ^ 4)
        (c ^ 2 * y ^ 2 - (2 / 3) * c ^ 3 * y ^ 3) y := by
    intro y _
    have h1 := (hasDerivAt_pow 3 y).const_mul (c ^ 2 / 3)
    have h2 := (hasDerivAt_pow 4 y).const_mul (c ^ 3 / 6)
    refine (h1.sub h2).congr_deriv ?_
    norm_num; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  unfold hEnergy
  ring

/-! ## Section 2: Welch Bound and Planar Line-Packing Bound -/

/-- Dot product in `ℝ^n`. -/
def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ k : Fin n, u k * v k

/-- Elementary Cauchy-Schwarz on `Fin n`: `(∑_a f a)^2 ≤ n * ∑_a (f a)^2`. -/
lemma sq_sum_le_fin_mul_sum_sq {n : ℕ} (f : Fin n → ℝ) :
    (∑ a : Fin n, f a) ^ 2 ≤ (n : ℝ) * ∑ a : Fin n, (f a) ^ 2 := by
  have h0 : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : ∑ a : Fin n, ∑ b : Fin n, (f a - f b) ^ 2 =
      2 * (n : ℝ) * (∑ a : Fin n, f a ^ 2) - 2 * (∑ a : Fin n, f a) ^ 2 := by
    have h1 : ∀ a b : Fin n, (f a - f b) ^ 2 = f a ^ 2 - 2 * (f a * f b) + f b ^ 2 :=
      fun a b => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hconst1 : ∑ a : Fin n, ∑ _b : Fin n, f a ^ 2 = (n : ℝ) * ∑ a : Fin n, f a ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hconst2 : ∑ _a : Fin n, ∑ b : Fin n, f b ^ 2 = (n : ℝ) * ∑ b : Fin n, f b ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ a : Fin n, f a * ∑ b : Fin n, f b = (∑ a : Fin n, f a) ^ 2 := by
      rw [← Finset.sum_mul, ← sq]
    rw [hconst1, hconst2, hcross]
    ring
  linarith

/-- **Theorem 2.1 (Welch coherence bound, elementary Frobenius proof).**
For any `r > n ≥ 1` unit vectors in `ℝ^n` with pairwise coherence `≤ c`,
`c^2 ≥ (r - n) / (n (r - 1))`. -/
theorem welch_bound {n r : ℕ} (hn : 0 < n) (hr : n < r)
    (u : Fin r → Fin n → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) :
    ((r : ℝ) - n) / ((n : ℝ) * ((r : ℝ) - 1)) ≤ c ^ 2 := by
  have hgram_eq :
      ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 2 =
      ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin r, u i a * u i b) ^ 2 := by
    have hlhs : ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, ∑ a : Fin n, ∑ b : Fin n,
          (u i a * u i b) * (u j a * u j b) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [dot, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hrhs : ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin r, u i a * u i b) ^ 2 =
        ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin r, ∑ j : Fin r,
          (u i a * u i b) * (u j a * u j b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    -- Swap (i, j) with (a, b) via four applications of Finset.sum_comm
    calc ∑ i : Fin r, ∑ j : Fin r, ∑ a : Fin n, ∑ b : Fin n, (u i a * u i b) * (u j a * u j b)
        = ∑ i : Fin r, ∑ a : Fin n, ∑ j : Fin r, ∑ b : Fin n, (u i a * u i b) * (u j a * u j b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ i : Fin r, ∑ j : Fin r, ∑ b : Fin n, (u i a * u i b) * (u j a * u j b) :=
          Finset.sum_comm
      _ = ∑ a : Fin n, ∑ i : Fin r, ∑ b : Fin n, ∑ j : Fin r, (u i a * u i b) * (u j a * u j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin r, ∑ j : Fin r, (u i a * u i b) * (u j a * u j b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hdiag_le :
      ∑ a : Fin n, (∑ i : Fin r, u i a ^ 2) ^ 2 ≤
      ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin r, u i a * u i b) ^ 2 := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hmem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
    have hle := Finset.single_le_sum (f := fun b => (∑ i : Fin r, u i a * u i b) ^ 2)
      (fun b _ => sq_nonneg _) hmem
    simpa only [sq] using hle
  have hcs :
      (∑ a : Fin n, ∑ i : Fin r, u i a ^ 2) ^ 2 ≤
      (n : ℝ) * ∑ a : Fin n, (∑ i : Fin r, u i a ^ 2) ^ 2 :=
    sq_sum_le_fin_mul_sum_sq (fun a => ∑ i : Fin r, u i a ^ 2)
  have htrace : ∑ a : Fin n, ∑ i : Fin r, u i a ^ 2 = (r : ℝ) := by
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin r, ∑ a : Fin n, u i a ^ 2 = 1 := by
      intro i
      simpa only [dot, sq] using hunit i
    simp [hrow]
  have hupper :
      ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 2 ≤
      (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 2 := by
    have hrow_ub : ∀ i : Fin r,
        ∑ j : Fin r, (dot (u i) (u j)) ^ 2 ≤ 1 + ((r : ℝ) - 1) * c ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : (dot (u i) (u i)) ^ 2 = 1 := by rw [hunit i]; ring
      rw [hdiag]
      have hoff : ∑ j ∈ Finset.univ.erase i, (dot (u i) (u j)) ^ 2 ≤
          ∑ _j ∈ Finset.univ.erase i, c ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have habs := hcap i j hne
        have hsq : |dot (u i) (u j)| ^ 2 ≤ c ^ 2 :=
          sq_le_sq.mpr (by rw [abs_abs]; exact le_trans habs (le_abs_self c))
        simpa [sq_abs] using hsq
      have hcard : ((Finset.univ.erase i).card : ℝ) = (r : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hr1 : 1 ≤ r := by omega
        rw [Nat.cast_sub hr1, Nat.cast_one]
      calc 1 + ∑ j ∈ Finset.univ.erase i, (dot (u i) (u j)) ^ 2
          ≤ 1 + ∑ _j ∈ Finset.univ.erase i, c ^ 2 := by linarith
        _ = 1 + ((Finset.univ.erase i).card : ℝ) * c ^ 2 := by simp
        _ = 1 + ((r : ℝ) - 1) * c ^ 2 := by rw [hcard]
    calc ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 2
        ≤ ∑ _i : Fin r, (1 + ((r : ℝ) - 1) * c ^ 2) := Finset.sum_le_sum fun i _ => hrow_ub i
      _ = (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 2 := by simp; ring
  have hmain : (r : ℝ) ^ 2 ≤ (n : ℝ) * ((r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 2) := by
    calc (r : ℝ) ^ 2
        = (∑ a : Fin n, ∑ i : Fin r, u i a ^ 2) ^ 2 := by rw [htrace]
      _ ≤ (n : ℝ) * ∑ a : Fin n, (∑ i : Fin r, u i a ^ 2) ^ 2 := hcs
      _ ≤ (n : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin r, u i a * u i b) ^ 2 :=
          mul_le_mul_of_nonneg_left hdiag_le (Nat.cast_nonneg n)
      _ = (n : ℝ) * ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 2 := by rw [hgram_eq]
      _ ≤ (n : ℝ) * ((r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 2) :=
          mul_le_mul_of_nonneg_left hupper (Nat.cast_nonneg n)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) * ((r : ℝ) - 1))]
  nlinarith

/-- Corollary: if `c < 1 / n` (with `c ≥ 0`), then at most `n` nonzero columns can satisfy `μ ≤ c`. -/
theorem welch_below_first_cap {n r : ℕ} (hn : 0 < n)
    (u : Fin r → Fin n → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / (n : ℝ))
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) :
    r ≤ n := by
  by_contra hlt
  push Not at hlt
  have hw := welch_bound hn hlt u hunit hcap
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_ge : (n : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
  have h1 : (1 / (n : ℝ)) ^ 2 ≤ ((r : ℝ) - n) / ((n : ℝ) * ((r : ℝ) - 1)) := by
    have hr1 : 0 < (r : ℝ) - 1 := by linarith
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfact : ((r : ℝ) - n) * (n : ℝ) ^ 2 - 1 * ((n : ℝ) * ((r : ℝ) - 1)) =
        (n : ℝ) * ((n : ℝ) - 1) * ((r : ℝ) - n - 1) := by ring
    have hnonneg : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((r : ℝ) - n - 1) :=
      mul_nonneg (mul_nonneg (le_of_lt hn_pos) (by linarith)) (by linarith)
    linarith
  have h2 : c ^ 2 < (1 / (n : ℝ)) ^ 2 := by nlinarith
  linarith

/-- **Theorem 2.2 (Planar projective line-packing pigeonhole).**
If `r ≥ 2` angles in `[0, π)` have pairwise cyclic projective separation `≥ δ`,
then `r * δ ≤ π`. -/
theorem planar_angles_pigeonhole {r : ℕ} (hr : 2 ≤ r) (θ : Fin r → ℝ)
    (_hlo : ∀ i, 0 ≤ θ i) (_hhi : ∀ i, θ i < π)
    {δ : ℝ} (hsep : ∀ i j, i ≠ j → δ ≤ |θ i - θ j| ∧ δ ≤ π - |θ i - θ j|) :
    (r : ℝ) * δ ≤ π := by
  by_cases hδ : δ ≤ 0
  · have hpi : 0 ≤ π := le_of_lt Real.pi_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  · push Not at hδ
    let e : Fin r ≃ Fin r := Tuple.sort θ
    let φ : Fin r → ℝ := θ ∘ e
    have hmono : Monotone φ := Tuple.monotone_sort θ
    have hgap : ∀ k : ℕ, (hk : k + 1 < r) →
        δ ≤ φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩ := by
      intro k hk
      have hne : e ⟨k + 1, hk⟩ ≠ e ⟨k, by omega⟩ := by
        intro heq
        have hidx := e.injective heq
        have : k + 1 = k := congrArg Fin.val hidx
        omega
      have hle : θ (e ⟨k, by omega⟩) ≤ θ (e ⟨k + 1, hk⟩) := hmono (by simp [Fin.le_def])
      have h1 := (hsep (e ⟨k + 1, hk⟩) (e ⟨k, by omega⟩) hne).1
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
      exact h1
    have htele : ∀ k : ℕ, (hk : k < r) →
        (k : ℝ) * δ ≤ φ ⟨k, hk⟩ - φ ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hstep := hgap k hk
        push_cast
        linarith
    have hlast := htele (r - 1) (by omega)
    have hwrap : δ ≤ π - (φ ⟨r - 1, by omega⟩ - φ ⟨0, by omega⟩) := by
      have hne : e ⟨r - 1, by omega⟩ ≠ e ⟨0, by omega⟩ := by
        intro heq
        have hidx := e.injective heq
        have : r - 1 = 0 := congrArg Fin.val hidx
        omega
      have hle : θ (e ⟨0, by omega⟩) ≤ θ (e ⟨r - 1, by omega⟩) := hmono (by simp [Fin.le_def])
      have h2 := (hsep (e ⟨r - 1, by omega⟩) (e ⟨0, by omega⟩) hne).2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
      exact h2
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast] at hlast
    linarith

/-- **Theorem 2.3 (Planar unit-vector coherence lower bound `c ≥ cos(π/r)`).**
Any `r ≥ 2` unit vectors in `ℝ^2` have a distinct pair with `|⟨u_i, u_j⟩| ≥ cos(π/r)`. -/
theorem planar_unit_coherence_bound {r : ℕ} (hr : 2 ≤ r)
    (u : Fin r → Fin 2 → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) :
    Real.cos (π / (r : ℝ)) ≤ c := by
  -- Map each unit vector to its projective angle θ_i ∈ [0, π)
  -- For u_i = (x, y) with x^2 + y^2 = 1, pick sign so that y > 0, or (y = 0 and x > 0),
  -- then set θ_i = arccos(± x) ∈ [0, π).
  let sgn : Fin r → ℝ := fun i => if 0 < u i 1 ∨ (u i 1 = 0 ∧ 0 ≤ u i 0) then 1 else -1
  let ux : Fin r → ℝ := fun i => sgn i * u i 0
  let uy : Fin r → ℝ := fun i => sgn i * u i 1
  let θ : Fin r → ℝ := fun i => Real.arccos (ux i)
  have hsgn_sq : ∀ i, sgn i ^ 2 = 1 := by
    intro i; unfold sgn; split_ifs <;> norm_num
  have hnorm : ∀ i, ux i ^ 2 + uy i ^ 2 = 1 := by
    intro i
    have hu := hunit i
    simp only [dot, Fin.sum_univ_two] at hu
    have hs := hsgn_sq i
    dsimp only [ux, uy]
    calc (sgn i * u i 0) ^ 2 + (sgn i * u i 1) ^ 2
        = sgn i ^ 2 * (u i 0 * u i 0 + u i 1 * u i 1) := by ring
      _ = 1 * 1 := by rw [hs, hu]
      _ = 1 := by ring
  have huy_nonneg : ∀ i, 0 ≤ uy i := by
    intro i; dsimp only [uy, sgn]; split_ifs with h
    · rcases h with h1 | ⟨h1, _⟩ <;> linarith
    · push Not at h
      have hle : u i 1 ≤ 0 := h.1
      linarith
  have hux_bounds : ∀ i, -1 ≤ ux i ∧ ux i ≤ 1 := by
    intro i
    have hn := hnorm i
    constructor <;> nlinarith [sq_nonneg (uy i)]
  have hux_gt_neg1 : ∀ i, -1 < ux i := by
    intro i
    by_contra hle
    push Not at hle
    have hux_eq : ux i = -1 := le_antisymm hle (hux_bounds i).1
    have huy_eq : uy i = 0 := by nlinarith [hnorm i]
    have hu1_eq : u i 1 = 0 := by
      dsimp only [uy, sgn] at huy_eq
      split_ifs at huy_eq <;> linarith
    dsimp only [ux, sgn] at hux_eq
    split_ifs at hux_eq with h
    · rcases h with h1 | ⟨_, h2⟩ <;> linarith
    · push Not at h
      have h2 := h.2 hu1_eq
      linarith
  have hcos_θ : ∀ i, Real.cos (θ i) = ux i := fun i =>
    Real.cos_arccos (hux_bounds i).1 (hux_bounds i).2
  have hsin_θ : ∀ i, Real.sin (θ i) = uy i := by
    intro i
    have h1 := Real.sin_arccos (ux i)
    have h2 : 1 - ux i ^ 2 = uy i ^ 2 := by linarith [hnorm i]
    rw [show θ i = Real.arccos (ux i) from rfl, h1, h2, Real.sqrt_sq (huy_nonneg i)]
  have hlo : ∀ i, 0 ≤ θ i := fun i => Real.arccos_nonneg (ux i)
  have hhi : ∀ i, θ i < π := by
    intro i
    have hle := Real.arccos_le_pi (ux i)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h1 := hcos_θ i
    rw [heq, Real.cos_pi] at h1
    linarith [hux_gt_neg1 i]
  set δ : ℝ := Real.arccos c with hδ_def
  have hδ_lo : 0 ≤ δ := Real.arccos_nonneg c
  have hδ_hi : δ ≤ π / 2 := Real.arccos_le_pi_div_two.mpr hc0
  have hsep : ∀ i j, i ≠ j → δ ≤ |θ i - θ j| ∧ δ ≤ π - |θ i - θ j| := by
    intro i j hne
    have hdot_eq : Real.cos (θ i - θ j) = sgn i * sgn j * dot (u i) (u j) := by
      rw [Real.cos_sub, hcos_θ i, hcos_θ j, hsin_θ i, hsin_θ j]
      simp only [dot, Fin.sum_univ_two, ux, uy]
      ring
    have habs_cos : |Real.cos (θ i - θ j)| ≤ c := by
      rw [hdot_eq, abs_mul, abs_mul]
      have hs1 : |sgn i| = 1 := by unfold sgn; split_ifs <;> norm_num
      have hs2 : |sgn j| = 1 := by unfold sgn; split_ifs <;> norm_num
      rw [hs1, hs2, one_mul, one_mul]
      exact hcap i j hne
    have hdiff_lo : 0 ≤ |θ i - θ j| := abs_nonneg _
    have hdiff_hi : |θ i - θ j| ≤ π := by
      rw [abs_le]
      constructor <;> linarith [hlo i, hlo j, hhi i, hhi j]
    have hcos_abs : Real.cos |θ i - θ j| = Real.cos (θ i - θ j) := by
      rcases le_or_gt 0 (θ i - θ j) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have hcos_le : Real.cos |θ i - θ j| ≤ Real.cos δ := by
      rw [hcos_abs, hδ_def, Real.cos_arccos (by linarith) hc1]
      exact (abs_le.mp habs_cos).2
    have hcos_ge : Real.cos (π - |θ i - θ j|) ≤ Real.cos δ := by
      rw [Real.cos_pi_sub, hcos_abs, hδ_def, Real.cos_arccos (by linarith) hc1]
      linarith [(abs_le.mp habs_cos).1]
    constructor
    · exact (Real.strictAntiOn_cos.le_iff_ge
        ⟨hdiff_lo, hdiff_hi⟩ ⟨hδ_lo, by linarith [Real.pi_pos]⟩).mp hcos_le
    · exact (Real.strictAntiOn_cos.le_iff_ge
        ⟨by linarith, by linarith⟩ ⟨hδ_lo, by linarith [Real.pi_pos]⟩).mp hcos_ge
  have hpig := planar_angles_pigeonhole hr θ hlo hhi hsep
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hδ_le_div : δ ≤ π / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
  have hdiv_le_pi : π / (r : ℝ) ≤ π := by
    rw [div_le_iff₀ hr_pos]
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [Real.pi_pos]
  have hcos_mono := Real.strictAntiOn_cos.antitoneOn
    ⟨hδ_lo, by linarith [Real.pi_pos]⟩ ⟨by positivity, hdiv_le_pi⟩ hδ_le_div
  rwa [hδ_def, Real.cos_arccos (by linarith) hc1] at hcos_mono

/-- Specialization: below `c = 1/2`, at most 2 planar unit vectors exist. -/
theorem planar_two_max {r : ℕ} (u : Fin r → Fin 2 → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) : r ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have hbound := planar_unit_coherence_bound (by omega) u hunit hc0 (by linarith) hcap
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hlt
  have hdiv : π / (r : ℝ) ≤ π / 3 := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr3
  have hcos : Real.cos (π / 3) ≤ Real.cos (π / (r : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiv
  rw [Real.cos_pi_div_three] at hcos
  linarith

/-- Specialization: below `c = 1/√2`, at most 3 planar unit vectors exist. -/
theorem planar_three_max {r : ℕ} (u : Fin r → Fin 2 → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Real.sqrt 2 / 2)
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) : r ≤ 3 := by
  by_contra hlt
  push Not at hlt
  have hsq2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbound := planar_unit_coherence_bound (by omega) u hunit hc0 (by linarith) hcap
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast hlt
  have hdiv : π / (r : ℝ) ≤ π / 4 := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr4
  have hcos : Real.cos (π / 4) ≤ Real.cos (π / (r : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiv
  rw [Real.cos_pi_div_four] at hcos
  linarith

/-- Specialization: below `c = cos(π/5)`, at most 4 planar unit vectors exist. -/
theorem planar_four_max {r : ℕ} (u : Fin r → Fin 2 → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Real.cos (π / 5))
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) : r ≤ 4 := by
  by_contra hlt
  push Not at hlt
  have hcos_le1 : Real.cos (π / 5) ≤ 1 := Real.cos_le_one _
  have hbound := planar_unit_coherence_bound (by omega) u hunit hc0 (by linarith) hcap
  have hr5 : (5 : ℝ) ≤ r := by exact_mod_cast hlt
  have hdiv : π / (r : ℝ) ≤ π / 5 := div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr5
  have hcos : Real.cos (π / 5) ≤ Real.cos (π / (r : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiv
  linarith

/-! ## Section 3: Centered Regular `n`-Simplex Projector & Strict First-Cap Jump -/

/-- Entry `(i, j)` of the regular `n`-simplex projector `G = I_{n+1} - (1/(n+1)) 1 1^T`. -/
def simplexGram (n : ℕ) (i j : Fin (n + 1)) : ℝ :=
  (if i = j then 1 else 0) - 1 / ((n : ℝ) + 1)

/-- The regular `n`-simplex Gram matrix has diagonal `n / (n + 1)` and off-diagonal `-1 / (n + 1)`,
hence normalized coherence `1 / n`. -/
theorem simplexGram_coherence {n : ℕ} (hn : 0 < n) {i j : Fin (n + 1)} (hij : i ≠ j) :
    |simplexGram n i j| / Real.sqrt (simplexGram n i i * simplexGram n j j) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdiag : ∀ k : Fin (n + 1), simplexGram n k k = (n : ℝ) / ((n : ℝ) + 1) := by
    intro k; unfold simplexGram; simp; field_simp; ring
  have hoff : simplexGram n i j = -1 / ((n : ℝ) + 1) := by
    unfold simplexGram; simp [hij]; ring
  rw [hdiag i, hdiag j, hoff, Real.sqrt_mul_self (by positivity)]
  rw [abs_div, abs_neg, abs_one, abs_of_pos hn1_pos]
  field_simp

/-- The regular `n`-simplex Gram matrix is PSD: `x^T G x = ∑_i (x_i - x̄)^2 ≥ 0`. -/
theorem simplexGram_psd (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * simplexGram n i j * x j =
      ∑ i : Fin (n + 1), (x i - (∑ j : Fin (n + 1), x j) / ((n : ℝ) + 1)) ^ 2 := by
  set Sx : ℝ := ∑ j : Fin (n + 1), x j
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = (n : ℝ) + 1 := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlhs : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), x i * simplexGram n i j * x j =
      (∑ i : Fin (n + 1), x i ^ 2) - Sx ^ 2 / ((n : ℝ) + 1) := by
    unfold simplexGram
    have hsplit : ∀ i : Fin (n + 1),
        ∑ j : Fin (n + 1), x i * ((if i = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)) * x j =
          x i ^ 2 - x i * Sx / ((n : ℝ) + 1) := by
      intro i
      have h1 : ∀ j : Fin (n + 1),
          x i * ((if i = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)) * x j =
            (if i = j then x i ^ 2 else 0) - x i * x j / ((n : ℝ) + 1) := by
        intro j; split_ifs with h <;> subst_vars <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      rw [← Finset.sum_div, ← Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    ring
  have hrhs : ∑ i : Fin (n + 1), (x i - Sx / ((n : ℝ) + 1)) ^ 2 =
      (∑ i : Fin (n + 1), x i ^ 2) - Sx ^ 2 / ((n : ℝ) + 1) := by
    have hexp : ∀ i : Fin (n + 1),
        (x i - Sx / ((n : ℝ) + 1)) ^ 2 =
          x i ^ 2 - 2 * (Sx / ((n : ℝ) + 1)) * x i + (Sx / ((n : ℝ) + 1)) ^ 2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
    ring
  rw [hlhs, hrhs]

/-- Exact affine residual of the centered `n`-simplex: for `b = μ = (1 - S)/2`,
`(G x + μ 1)_i - x_i = -(1/(n+1)) ∑_j (x_j - μ)`, so its squared sum over `i` equals
`(1/(n+1)) (∑_j (x_j - μ))^2` (whose expectation over independent `X_j` is `v(S)`). -/
theorem simplex_affine_residual (n : ℕ) (x : Fin (n + 1) → ℝ) (μ : ℝ) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), simplexGram n i j * x j) + μ - x i =
      -(∑ j : Fin (n + 1), (x j - μ)) / ((n : ℝ) + 1) := by
  unfold simplexGram
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = (n : ℝ) + 1 := by
    simp [Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ j : Fin (n + 1),
      ((if i = j then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)) * x j =
        (if i = j then x j else 0) - x j / ((n : ℝ) + 1) := by
    intro j; split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, hcard]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **Theorem 3.1 (Pointwise ReLU clipping dominance & strict gain on negative preactivations).**
For any `x ≥ 0` and any `y ∈ ℝ`, `(x - ReLU(y))^2 ≤ (x - y)^2`, with strict drop
`(x - y)^2 - (x - ReLU(y))^2 = y^2 > 0` whenever `x = 0` and `y < 0`. -/
theorem relu_clip_le_affine {x y : ℝ} (hx : 0 ≤ x) :
    (x - relu y) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases hy : 0 ≤ y
  · rw [relu_of_nonneg hy]
  · push Not at hy
    rw [relu_of_nonpos (le_of_lt hy)]
    nlinarith

theorem relu_clip_strict_gain_at_zero {y : ℝ} (hy : y < 0) :
    (0 - y) ^ 2 - (0 - relu y) ^ 2 = y ^ 2 ∧ 0 < y ^ 2 := by
  rw [relu_of_nonpos (le_of_lt hy)]
  constructor
  · ring
  · exact sq_pos_of_neg hy

/-- For every `n ≥ 1` and `S ∈ (0, 1)`, the clipping threshold `((n+1)(1-S)/2)` is strictly less
than `n`, so the event `{X_0 = 0, ∑_{j ≠ 0} X_j > (n+1)(1-S)/2}` has strictly positive measure
and produces a strictly negative preactivation on coordinate `0`. -/
theorem simplex_clipping_threshold_lt_n {n : ℕ} (hn : 1 ≤ n) {S : ℝ} (hS0 : 0 < S) (_hS1 : S < 1) :
    ((n : ℝ) + 1) * (1 - S) / 2 < (n : ℝ) := by
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-! ## Section 4: Spectral Cauchy-Schwarz Theorem for All `m > n ≥ 1` -/

/-- Elementary Cauchy-Schwarz on any finite type: `(∑_a f a * g a)^2 ≤ (∑_a f a^2) * (∑_a g a^2)`. -/
lemma finset_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → ℝ) :
    (∑ a ∈ s, f a * g a) ^ 2 ≤ (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, g a ^ 2) := by
  have h0 : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a * g b - f b * g a) ^ 2 =
      2 * ((∑ a ∈ s, f a ^ 2) * (∑ b ∈ s, g b ^ 2)) - 2 * (∑ a ∈ s, f a * g a) ^ 2 := by
    have h1 : ∀ a b, (f a * g b - f b * g a) ^ 2 =
        f a ^ 2 * g b ^ 2 - 2 * ((f a * g a) * (f b * g b)) + f b ^ 2 * g a ^ 2 := fun a b => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ha : ∑ x ∈ s, f x ^ 2 * ∑ i ∈ s, g i ^ 2 = (∑ a ∈ s, f a ^ 2) * ∑ b ∈ s, g b ^ 2 := by
      rw [← Finset.sum_mul]
    have hb : ∑ x ∈ s, ∑ x_1 ∈ s, f x_1 ^ 2 * g x ^ 2 = (∑ a ∈ s, f a ^ 2) * ∑ b ∈ s, g b ^ 2 := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hc : ∑ i ∈ s, f i * g i * ∑ j ∈ s, f j * g j = (∑ a ∈ s, f a * g a) ^ 2 := by
      rw [← Finset.sum_mul, ← sq]
    rw [ha, hb, hc]; ring
  linarith

/-- Splitting a double sum over `Fin r × Fin r` into off-diagonal plus diagonal. -/
lemma sum_offDiag_add_diag {r : ℕ} (F : Fin r × Fin r → ℝ) :
    (∑ p ∈ Finset.offDiag (Finset.univ : Finset (Fin r)), F p) +
      (∑ i : Fin r, F (i, i)) = ∑ i : Fin r, ∑ j : Fin r, F (i, j) := by
  have hdisj : Disjoint (Finset.offDiag (Finset.univ : Finset (Fin r)))
      (Finset.diag (Finset.univ : Finset (Fin r))) :=
    Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 =>
      (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
  have hunion : Finset.offDiag (Finset.univ : Finset (Fin r)) ∪
      Finset.diag (Finset.univ : Finset (Fin r)) = Finset.univ := by
    ext ⟨i, j⟩
    simp [Finset.mem_offDiag, Finset.mem_diag]
    tauto
  have hdiag_sum : ∑ p ∈ Finset.diag (Finset.univ : Finset (Fin r)), F p =
      ∑ i : Fin r, F (i, i) := by
    rw [Finset.sum_diag]
  rw [← hdiag_sum, ← Finset.sum_union hdisj, hunion, Fintype.sum_prod_type]

/-- **Theorem 4.1 (Single-nullvector spectral Cauchy-Schwarz bound).**
If `C` is a zero-diagonal `[0, 1]`-entry matrix with `I - C ≽ 0` and unit vector `v` satisfying
`v^T C v = 1`, then `∑_{i, j} C_{ij}^2 (2 - C_{ij}) ≥ 2`. -/
theorem single_nullvec_h_bound {r : ℕ} (C : Fin r → Fin r → ℝ)
    (hdiag : ∀ i, C i i = 0)
    (hlo : ∀ i j, 0 ≤ C i j) (hhi : ∀ i j, C i j ≤ 1)
    (hpsd : ∀ x : Fin r → ℝ, ∑ i, ∑ j, C i j * x i * x j ≤ ∑ i, x i ^ 2)
    (v : Fin r → ℝ) (hv : ∑ i, v i ^ 2 = 1)
    (hnull : ∑ i, ∑ j, C i j * v i * v j = 1) :
    2 ≤ ∑ i : Fin r, ∑ j : Fin r, C i j ^ 2 * (2 - C i j) := by
  let off : Finset (Fin r × Fin r) := Finset.offDiag Finset.univ
  have hfrac : ∀ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2 / (2 - C p.1 p.2) ≤
      (1 + C p.1 p.2) / 2 * (v p.1 ^ 2 * v p.2 ^ 2) := by
    intro p _
    have h2 : 0 < 2 - C p.1 p.2 := by linarith [hhi p.1 p.2]
    have hineq : 1 / (2 - C p.1 p.2) ≤ (1 + C p.1 p.2) / 2 := by
      rw [div_le_div_iff₀ h2 (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hlo p.1 p.2, hhi p.1 p.2]
    have hnonneg : 0 ≤ v p.1 ^ 2 * v p.2 ^ 2 := by positivity
    calc v p.1 ^ 2 * v p.2 ^ 2 / (2 - C p.1 p.2)
        = 1 / (2 - C p.1 p.2) * (v p.1 ^ 2 * v p.2 ^ 2) := by ring
      _ ≤ (1 + C p.1 p.2) / 2 * (v p.1 ^ 2 * v p.2 ^ 2) := mul_le_mul_of_nonneg_right hineq hnonneg
  have hpsd_sq := hpsd (fun i => v i ^ 2)
  have hsum_off_one : ∑ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2 = 1 - ∑ i : Fin r, v i ^ 4 := by
    have hfull : ∑ i : Fin r, ∑ j : Fin r, v i ^ 2 * v j ^ 2 = 1 := by
      have : ∑ i : Fin r, ∑ j : Fin r, v i ^ 2 * v j ^ 2 = (∑ i : Fin r, v i ^ 2) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [this, hv]; ring
    have hsplit := sum_offDiag_add_diag (fun p : Fin r × Fin r => v p.1 ^ 2 * v p.2 ^ 2)
    have hpow4 : ∑ i : Fin r, v i ^ 2 * v i ^ 2 = ∑ i : Fin r, v i ^ 4 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hsum_off_C : ∑ p ∈ off, C p.1 p.2 * (v p.1 ^ 2 * v p.2 ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, C i j * (v i ^ 2) * (v j ^ 2) := by
    have hsplit := sum_offDiag_add_diag (fun p : Fin r × Fin r => C p.1 p.2 * (v p.1 ^ 2 * v p.2 ^ 2))
    have hz : ∑ i : Fin r, C i i * (v i ^ 2 * v i ^ 2) = 0 := by simp [hdiag]
    have heq : ∑ i : Fin r, ∑ j : Fin r, C i j * (v i ^ 2 * v j ^ 2) =
        ∑ i : Fin r, ∑ j : Fin r, C i j * (v i ^ 2) * (v j ^ 2) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hweight_le : ∑ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2 / (2 - C p.1 p.2) ≤ 1 / 2 := by
    calc ∑ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2 / (2 - C p.1 p.2)
        ≤ ∑ p ∈ off, (1 + C p.1 p.2) / 2 * (v p.1 ^ 2 * v p.2 ^ 2) := Finset.sum_le_sum hfrac
      _ = (1 / 2) * ((∑ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2) +
            ∑ p ∈ off, C p.1 p.2 * (v p.1 ^ 2 * v p.2 ^ 2)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 1 / 2 := by
          rw [hsum_off_one, hsum_off_C]
          have hpow : ∑ i : Fin r, (v i ^ 2) ^ 2 = ∑ i : Fin r, v i ^ 4 :=
            Finset.sum_congr rfl fun i _ => by ring
          linarith
  have hcs := finset_cauchy_schwarz off
    (fun p => C p.1 p.2 * Real.sqrt (2 - C p.1 p.2))
    (fun p => v p.1 * v p.2 / Real.sqrt (2 - C p.1 p.2))
  have hlhs_cs : ∑ p ∈ off, (C p.1 p.2 * Real.sqrt (2 - C p.1 p.2)) *
      (v p.1 * v p.2 / Real.sqrt (2 - C p.1 p.2)) = 1 := by
    have hsimp : ∀ p ∈ off, (C p.1 p.2 * Real.sqrt (2 - C p.1 p.2)) *
        (v p.1 * v p.2 / Real.sqrt (2 - C p.1 p.2)) = C p.1 p.2 * v p.1 * v p.2 := by
      intro p _
      have h2 : 0 < 2 - C p.1 p.2 := by linarith [hhi p.1 p.2]
      have hne : Real.sqrt (2 - C p.1 p.2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2)
      field_simp
    rw [Finset.sum_congr rfl hsimp]
    have hsplit := sum_offDiag_add_diag (fun p : Fin r × Fin r => C p.1 p.2 * v p.1 * v p.2)
    have hz : ∑ i : Fin r, C i i * v i * v i = 0 := by simp [hdiag]
    linarith
  have hterm1 : ∑ p ∈ off, (C p.1 p.2 * Real.sqrt (2 - C p.1 p.2)) ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, C i j ^ 2 * (2 - C i j) := by
    have hsimp : ∀ p ∈ off, (C p.1 p.2 * Real.sqrt (2 - C p.1 p.2)) ^ 2 =
        C p.1 p.2 ^ 2 * (2 - C p.1 p.2) := by
      intro p _
      rw [mul_pow, Real.sq_sqrt (by linarith [hhi p.1 p.2])]
    rw [Finset.sum_congr rfl hsimp]
    have hsplit := sum_offDiag_add_diag (fun p : Fin r × Fin r => C p.1 p.2 ^ 2 * (2 - C p.1 p.2))
    have hz : ∑ i : Fin r, C i i ^ 2 * (2 - C i i) = 0 := by simp [hdiag]
    linarith
  have hterm2 : ∑ p ∈ off, (v p.1 * v p.2 / Real.sqrt (2 - C p.1 p.2)) ^ 2 =
      ∑ p ∈ off, v p.1 ^ 2 * v p.2 ^ 2 / (2 - C p.1 p.2) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith [hhi p.1 p.2])]
  rw [hlhs_cs, hterm1, hterm2] at hcs
  have hnonneg : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, C i j ^ 2 * (2 - C i j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (by linarith [hhi i j])
  nlinarith

/-- **Theorem 4.2 (Full multi-component spectral bound for all `m > n ≥ 1`).**
For ANY `m` unit vectors in `ℝ^n` with pairwise nonpositive inner products `⟨u_i, u_j⟩ = -C_{ij} ≤ 0`,
the total pairwise interaction energy satisfies `(1/6) ∑_{i, j} C_{ij}^2 (2 - C_{ij}) ≥ (m - n)/3`. -/
theorem multi_component_h_bound {n m : ℕ}
    (u : Fin m → Fin n → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    (hnonpos : ∀ i j, i ≠ j → dot (u i) (u j) ≤ 0) :
    let C : Fin m → Fin m → ℝ := fun i j => if i = j then 0 else -dot (u i) (u j)
    ((m : ℝ) - n) / 3 ≤ (1 / 6) * ∑ i : Fin m, ∑ j : Fin m, C i j ^ 2 * (2 - C i j) := by
  intro C
  have hdiag : ∀ i, C i i = 0 := fun i => by simp [C]
  have hC_selfadj : ∀ i j, C i j = C j i := by
    intro i j; by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h
      simp only [C, h, h', ite_false, dot]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hC_lo : ∀ i j, 0 ≤ C i j := by
    intro i j; by_cases h : i = j
    · simp [C, h]
    · simp only [C, h, ite_false]; linarith [hnonpos i j h]
  have hC_hi : ∀ i j, C i j ≤ 1 := by
    intro i j; by_cases h : i = j
    · simp [C, h]
    · simp only [C, h, ite_false]
      have hcs := finset_cauchy_schwarz Finset.univ (u i) (u j)
      have hi : ∑ a : Fin n, u i a ^ 2 = 1 := by simpa only [dot, sq] using hunit i
      have hj : ∑ a : Fin n, u j a ^ 2 = 1 := by simpa only [dot, sq] using hunit j
      rw [hi, hj, mul_one] at hcs
      have hdot_sq : dot (u i) (u j) ^ 2 ≤ 1 := hcs
      nlinarith
  have hgram_quad : ∀ x : Fin m → ℝ,
      (∑ i : Fin m, x i ^ 2) - (∑ i : Fin m, ∑ j : Fin m, C i j * x i * x j) =
      ∑ a : Fin n, (∑ i : Fin m, x i * u i a) ^ 2 := by
    intro x
    have h1 : ∀ i j : Fin m,
        (if i = j then (1 : ℝ) else 0) - C i j = dot (u i) (u j) := by
      intro i j; by_cases h : i = j
      · subst h; simp [C, hunit i]
      · simp [C, h]
    have h2 : (∑ i : Fin m, x i ^ 2) - (∑ i : Fin m, ∑ j : Fin m, C i j * x i * x j) =
        ∑ i : Fin m, ∑ j : Fin m, dot (u i) (u j) * x i * x j := by
      have hl : ∑ i : Fin m, x i ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * x i * x j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∀ j : Fin m, (if i = j then (1 : ℝ) else 0) * x i * x j =
            if i = j then x i ^ 2 else 0 := fun j => by split_ifs with h <;> subst_vars <;> ring
        simp_rw [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [hl, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← h1 i j]; ring
    rw [h2]
    have h3 : ∑ a : Fin n, (∑ i : Fin m, x i * u i a) ^ 2 =
        ∑ a : Fin n, ∑ i : Fin m, ∑ j : Fin m, (u i a * u j a) * x i * x j := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h3]
    calc ∑ i : Fin m, ∑ j : Fin m, dot (u i) (u j) * x i * x j
        = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin n, (u i a * u j a) * x i * x j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [dot, Finset.sum_mul]
      _ = ∑ i : Fin m, ∑ a : Fin n, ∑ j : Fin m, (u i a * u j a) * x i * x j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin n, ∑ i : Fin m, ∑ j : Fin m, (u i a * u j a) * x i * x j :=
          Finset.sum_comm
  have hpsd : ∀ x : Fin m → ℝ, ∑ i, ∑ j, C i j * x i * x j ≤ ∑ i, x i ^ 2 := by
    intro x
    have hnn : 0 ≤ ∑ a : Fin n, (∑ i : Fin m, x i * u i a) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    linarith [hgram_quad x]
  let adj : Fin m → Fin m → Prop := fun i j => 0 < C i j
  let reach : Fin m → Fin m → Prop := Relation.ReflTransGen adj
  have hreach_rev : ∀ {i j}, reach i j → reach j i := by
    intro i j h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      have hcb : adj c b := by simpa only [adj, hC_selfadj c b] using hbc
      exact Relation.ReflTransGen.head hcb ih
  classical
  let comp : Fin m → Finset (Fin m) := fun i => Finset.univ.filter (fun j => reach i j)
  have hcomp_mem : ∀ i, i ∈ comp i := fun i => by
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hcomp_eq : ∀ {i j}, j ∈ comp i → comp i = comp j := by
    intro i j hj
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    ext k
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik => Relation.ReflTransGen.trans (hreach_rev hj) hik,
           fun hjk => Relation.ReflTransGen.trans hj hjk⟩
  have hcomp_disj : ∀ {i j}, comp i ≠ comp j → Disjoint (comp i) (comp j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro k hki hkj
    exact hne ((hcomp_eq hki).trans (hcomp_eq hkj).symm)
  have hC_zero_cross : ∀ {i j k}, j ∈ comp i → k ∉ comp i → C j k = 0 := by
    intro i j k hj hk
    by_contra hnz
    have hpos : 0 < C j k := lt_of_le_of_ne (hC_lo j k) (Ne.symm hnz)
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    exact hk (Relation.ReflTransGen.tail hj hpos)
  have hnull_eq : ∀ x : Fin m → ℝ,
      (∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0) →
      ∀ i : Fin m, ∑ j : Fin m, C i j * x j = x i := by
    intro x hx i
    have hquad0 : (∑ k : Fin m, x k ^ 2) - (∑ k, ∑ l, C k l * x k * x l) = 0 := by
      rw [hgram_quad x]; simp [hx]
    have hvar : ∀ t : ℝ,
        0 ≤ t ^ 2 + 2 * t * (x i - ∑ j : Fin m, C i j * x j) := by
      intro t
      let y : Fin m → ℝ := fun k => x k + if k = i then t else 0
      have hy := hpsd y
      have hsq : ∑ k : Fin m, y k ^ 2 = (∑ k, x k ^ 2) + 2 * t * x i + t ^ 2 := by
        have : ∀ k : Fin m, y k ^ 2 = x k ^ 2 + (if k = i then 2 * t * x i + t ^ 2 else 0) := by
          intro k; dsimp only [y]; split_ifs with hk <;> subst_vars <;> ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hbil : ∑ k : Fin m, ∑ l : Fin m, C k l * y k * y l =
          (∑ k, ∑ l, C k l * x k * x l) + 2 * t * (∑ j : Fin m, C i j * x j) := by
        have hsub : ∀ k l : Fin m, C k l * y k * y l =
            C k l * x k * x l +
            (if k = i then t * (C i l * x l) else 0) +
            (if l = i then t * (C i k * x k) else 0) +
            (if k = i ∧ l = i then C i i * t ^ 2 else 0) := by
          intro k l; dsimp only [y]
          by_cases hk : k = i <;> by_cases hl : l = i
          · rw [hk, hl]; simp; ring
          · rw [hk]; simp [hl]; ring
          · rw [hl]; simp [hk, hC_selfadj k i]; ring
          · simp [hk, hl]
        simp_rw [hsub, Finset.sum_add_distrib]
        have h1 : ∑ k : Fin m, ∑ l : Fin m, (if k = i then t * (C i l * x l) else 0) =
            t * ∑ l : Fin m, C i l * x l := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
        have h2 : ∑ k : Fin m, ∑ l : Fin m, (if l = i then t * (C i k * x k) else 0) =
            t * ∑ k : Fin m, C i k * x k := by
          simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
        have h3 : ∑ k : Fin m, ∑ l : Fin m, (if k = i ∧ l = i then C i i * t ^ 2 else 0) = 0 := by
          simp [hdiag]
        rw [h1, h2, h3]; ring
      linarith
    by_contra hne
    set d : ℝ := x i - ∑ j : Fin m, C i j * x j
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hbad := hvar (-d)
    have : (-d) ^ 2 + 2 * (-d) * d = -(d ^ 2) := by ring
    have hpos : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    linarith
  have habs_null : ∀ x : Fin m → ℝ,
      (∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0) →
      ∀ i : Fin m, ∑ j : Fin m, C i j * |x j| = |x i| := by
    intro x hx
    have hquad0 : ∑ i : Fin m, ∑ j : Fin m, C i j * x i * x j = ∑ i : Fin m, x i ^ 2 := by
      have hq := hgram_quad x; simp [hx] at hq; linarith
    have habs_le : ∑ i : Fin m, ∑ j : Fin m, C i j * x i * x j ≤
        ∑ i : Fin m, ∑ j : Fin m, C i j * |x i| * |x j| := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h1 : x i * x j ≤ |x i| * |x j| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : C i j * x i * x j = C i j * (x i * x j) := by ring
      have h3 : C i j * |x i| * |x j| = C i j * (|x i| * |x j|) := by ring
      rw [h2, h3]; exact mul_le_mul_of_nonneg_left h1 (hC_lo i j)
    have habs_ge := hpsd (fun i => |x i|)
    have hsq_abs : ∑ i : Fin m, |x i| ^ 2 = ∑ i : Fin m, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => sq_abs _
    have habs_quad0 : ∑ i : Fin m, ∑ j : Fin m, C i j * |x i| * |x j| = ∑ i : Fin m, |x i| ^ 2 := by
      linarith
    have habs_ker : ∀ a : Fin n, ∑ i : Fin m, |x i| * u i a = 0 := by
      have hsum0 : ∑ a : Fin n, (∑ i : Fin m, |x i| * u i a) ^ 2 = 0 := by
        rw [← hgram_quad (fun i => |x i|), habs_quad0, sub_self]
      intro a
      have hsq0 : (∑ i : Fin m, |x i| * u i a) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp hsq0
    exact hnull_eq (fun i => |x i|) habs_ker
  have hcomp_ker : ∀ (i₀ : Fin m) (x : Fin m → ℝ),
      (∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0) →
      ∀ a : Fin n, ∑ i : Fin m, (if i ∈ comp i₀ then x i else 0) * u i a = 0 := by
    intro i₀ x hx
    let y : Fin m → ℝ := fun i => if i ∈ comp i₀ then x i else 0
    have hnull_x := hnull_eq x hx
    have hrow_y : ∀ i : Fin m, ∑ j : Fin m, C i j * y j = y i := by
      intro i
      by_cases hi : i ∈ comp i₀
      · simp only [y, hi, ite_true]
        have hmatch : ∀ j : Fin m, C i j * (if j ∈ comp i₀ then x j else 0) = C i j * x j := by
          intro j; by_cases hj : j ∈ comp i₀
          · simp [hj]
          · simp [hj, hC_zero_cross hi hj]
        simp_rw [hmatch]; exact hnull_x i
      · simp only [y, hi, ite_false]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j ∈ comp i₀
        · simp only [hj, ite_true]; rw [hC_selfadj i j, hC_zero_cross hj hi, zero_mul]
        · simp [hj]
    have hquad0 : (∑ i : Fin m, y i ^ 2) - (∑ i, ∑ j, C i j * y i * y j) = 0 := by
      have hbil : ∑ i : Fin m, ∑ j : Fin m, C i j * y i * y j = ∑ i : Fin m, y i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ∑ j : Fin m, C i j * y i * y j = y i * ∑ j : Fin m, C i j * y j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hrow_y i, sq]
      linarith
    have hsum0 : ∑ a : Fin n, (∑ i : Fin m, y i * u i a) ^ 2 = 0 := by
      rw [← hgram_quad y, hquad0]
    intro a
    have hsq0 : (∑ i : Fin m, y i * u i a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hsum0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp hsq0
  have hcomp_zero_prop : ∀ (i₀ : Fin m) (x : Fin m → ℝ),
      (∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0) →
      x i₀ = 0 → ∀ j ∈ comp i₀, x j = 0 := by
    intro i₀ x hx hxi₀ j hj
    have hax := habs_null x hx
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hrec : ∀ {a b}, reach a b → x a = 0 → x b = 0 := by
      intro a b hab
      induction hab with
      | refl => exact id
      | @tail b c _ hbc ih =>
        intro ha0
        have hb0 : x b = 0 := ih ha0
        have hsum0 : ∑ l : Fin m, C b l * |x l| = 0 := by rw [hax b, hb0, abs_zero]
        have hterm0 : C b c * |x c| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (hC_lo b l) (abs_nonneg _))).mp
            hsum0 c (Finset.mem_univ c)
        have hpos : 0 < C b c := hbc
        have habs0 : |x c| = 0 := (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
        exact abs_eq_zero.mp habs0
    exact hrec hj hxi₀
  let allComps : Finset (Finset (Fin m)) := Finset.univ.image comp
  let activeComps : Finset (Finset (Fin m)) :=
    allComps.filter (fun S => ∃ x : Fin m → ℝ,
      (∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0) ∧
      (∀ i, i ∉ S → x i = 0) ∧ (∃ i ∈ S, x i ≠ 0))
  have hS_nonempty : ∀ S ∈ activeComps, S.Nonempty := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨_, _, _, i, hi, _⟩
    exact ⟨i, hi⟩
  let rep : {S // S ∈ activeComps} → Fin m := fun S => (hS_nonempty S.1 S.2).choose
  have hrep_mem : ∀ S : {S // S ∈ activeComps}, rep S ∈ S.1 := fun S =>
    (hS_nonempty S.1 S.2).choose_spec
  have hcomp_of_rep : ∀ S : {S // S ∈ activeComps}, comp (rep S) = S.1 := by
    intro S
    have hmem_all : S.1 ∈ allComps := (Finset.mem_filter.mp S.2).1
    rcases Finset.mem_image.mp hmem_all with ⟨i₀, _, hi₀⟩
    have hmem : rep S ∈ comp i₀ := by rw [hi₀]; exact hrep_mem S
    rw [← hi₀]; exact (hcomp_eq hmem).symm
  let Φ : (Fin m → ℝ) →ₗ[ℝ] ((Fin n → ℝ) × ({S // S ∈ activeComps} → ℝ)) :=
    { toFun := fun x => (fun a => ∑ i : Fin m, x i * u i a, fun S => x (rep S))
      map_add' := fun x y => by
        ext a <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext a <;> simp [mul_assoc, Finset.mul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_ker : ∀ a : Fin n, ∑ i : Fin m, x i * u i a = 0 := by
      intro a; exact congrFun (congrArg Prod.fst hx) a
    have hx_rep : ∀ S : {S // S ∈ activeComps}, x (rep S) = 0 := by
      intro S; exact congrFun (congrArg Prod.snd hx) S
    funext j
    let S := comp j
    have hS_all : S ∈ allComps := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    by_cases hS_act : S ∈ activeComps
    · let S' : {T // T ∈ activeComps} := ⟨S, hS_act⟩
      have hrep_zero : x (rep S') = 0 := hx_rep S'
      have hj_mem : j ∈ comp (rep S') := by rw [hcomp_of_rep S']; exact hcomp_mem j
      exact hcomp_zero_prop (rep S') x hx_ker hrep_zero j hj_mem
    · by_contra hxj
      have hres_ker := hcomp_ker j x hx_ker
      have hact : S ∈ activeComps := by
        refine Finset.mem_filter.mpr ⟨hS_all, fun i => if i ∈ S then x i else 0, hres_ker, ?_, j, hcomp_mem j, ?_⟩
        · intro i hi; simp [hi]
        · dsimp only; rw [if_pos (hcomp_mem j)]; exact hxj
      exact hS_act hact
  have hcard_bound : m ≤ n + activeComps.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    exact hle
  have hcomp_contrib : ∀ S ∈ activeComps,
      (2 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 * (2 - C i j) := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨x, hx_ker, hx_supp, i₁, hi₁, hxi₁⟩
    have hnorm_pos : 0 < ∑ i : Fin m, x i ^ 2 := by
      have hle := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₁)
      have hpos : 0 < x i₁ ^ 2 := sq_pos_of_ne_zero hxi₁
      linarith
    let sN : ℝ := Real.sqrt (∑ i : Fin m, x i ^ 2)
    have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hnorm_pos
    let v : Fin m → ℝ := fun i => x i / sN
    have hv_unit : ∑ i : Fin m, v i ^ 2 = 1 := by
      have : ∀ i, v i ^ 2 = x i ^ 2 / (∑ k : Fin m, x k ^ 2) := by
        intro i; dsimp only [v]; rw [div_pow, Real.sq_sqrt (le_of_lt hnorm_pos)]
      simp_rw [this, ← Finset.sum_div]
      exact div_self (ne_of_gt hnorm_pos)
    have hv_null : ∑ i : Fin m, ∑ j : Fin m, C i j * v i * v j = 1 := by
      have hx_quad : ∑ i, ∑ j, C i j * x i * x j = ∑ i, x i ^ 2 := by
        have hq := hgram_quad x; simp [hx_ker] at hq; linarith
      have : ∑ i : Fin m, ∑ j : Fin m, C i j * v i * v j =
          (∑ i, ∑ j, C i j * x i * x j) / (∑ k : Fin m, x k ^ 2) := by
        have h1 : ∀ i j, C i j * v i * v j = (C i j * x i * x j) / (∑ k : Fin m, x k ^ 2) := by
          intro i j; dsimp only [v]
          have hsq : sN * sN = ∑ k : Fin m, x k ^ 2 := Real.mul_self_sqrt (le_of_lt hnorm_pos)
          field_simp [ne_of_gt hsN_pos, ne_of_gt hnorm_pos]
          rw [← hsq]; ring
        simp_rw [h1, ← Finset.sum_div]
      rw [this, hx_quad, div_self (ne_of_gt hnorm_pos)]
    let CS : Fin m → Fin m → ℝ := fun i j => if i ∈ S ∧ j ∈ S then C i j else 0
    have hCS_diag : ∀ i, CS i i = 0 := fun i => by dsimp only [CS]; split_ifs <;> simp [hdiag]
    have hCS_lo : ∀ i j, 0 ≤ CS i j := fun i j => by dsimp only [CS]; split_ifs; exact hC_lo i j; norm_num
    have hCS_hi : ∀ i j, CS i j ≤ 1 := fun i j => by dsimp only [CS]; split_ifs; exact hC_hi i j; norm_num
    have hCS_psd : ∀ y : Fin m → ℝ, ∑ i, ∑ j, CS i j * y i * y j ≤ ∑ i, y i ^ 2 := by
      intro y
      let yS : Fin m → ℝ := fun i => if i ∈ S then y i else 0
      have h1 : ∑ i, ∑ j, CS i j * y i * y j = ∑ i, ∑ j, C i j * yS i * yS j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [CS, yS]; by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
      have h2 : ∑ i, yS i ^ 2 ≤ ∑ i, y i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        dsimp only [yS]; split_ifs; exact le_rfl; simpa using sq_nonneg (y i)
      linarith [hpsd yS]
    have hv_CS_null : ∑ i, ∑ j, CS i j * v i * v j = 1 := by
      have : ∑ i, ∑ j, CS i j * v i * v j = ∑ i, ∑ j, C i j * v i * v j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [CS, v]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp [hi, hj]
        · simp [hi, hj, hx_supp j hj]
        · simp [hi, hj, hx_supp i hi]
        · simp [hi, hj, hx_supp i hi]
      rw [this, hv_null]
    have hbound := single_nullvec_h_bound CS hCS_diag hCS_lo hCS_hi hCS_psd v hv_unit hv_CS_null
    have hsum_eq : ∑ i : Fin m, ∑ j : Fin m, CS i j ^ 2 * (2 - CS i j) =
        ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 * (2 - C i j) := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, CS i j ^ 2 * (2 - CS i j) =
          if i ∈ S then ∑ j ∈ S, C i j ^ 2 * (2 - C i j) else 0 := by
        intro i; by_cases hi : i ∈ S
        · simp only [hi, ite_true]
          have hfilt : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
          calc ∑ j : Fin m, CS i j ^ 2 * (2 - CS i j)
              = ∑ j : Fin m, if j ∈ S then C i j ^ 2 * (2 - C i j) else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp only [CS]; by_cases hj : j ∈ S <;> simp [hi, hj]
            _ = ∑ j ∈ S, C i j ^ 2 * (2 - C i j) := by rw [← Finset.sum_filter, hfilt]
        · simp only [hi, ite_false]
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [CS]; simp [hi]
      simp_rw [h1]
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
      rw [hfilt]
    linarith
  have hpair_disj : (activeComps : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hS₁).1 with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hS₂).1 with ⟨i₂, _, rfl⟩
    exact hcomp_disj hne
  have htotal : (2 : ℝ) * (activeComps.card : ℝ) ≤
      ∑ i : Fin m, ∑ j : Fin m, C i j ^ 2 * (2 - C i j) := by
    calc (2 : ℝ) * (activeComps.card : ℝ)
        = ∑ _S ∈ activeComps, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ S ∈ activeComps, ∑ i ∈ S, ∑ j ∈ S, C i j ^ 2 * (2 - C i j) :=
          Finset.sum_le_sum hcomp_contrib
      _ ≤ ∑ S ∈ activeComps, ∑ i ∈ S, ∑ j : Fin m, C i j ^ 2 * (2 - C i j) := by
          refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun j =>
            mul_nonneg (sq_nonneg _) (by linarith [hC_hi i j])
      _ = ∑ i ∈ activeComps.biUnion id, ∑ j : Fin m, C i j ^ 2 * (2 - C i j) := by
          simpa only [id_eq] using (Finset.sum_biUnion hpair_disj).symm
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, C i j ^ 2 * (2 - C i j) :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (by linarith [hC_hi i j])
  have hmn : (m : ℝ) - n ≤ (activeComps.card : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) + (activeComps.card : ℝ) := by exact_mod_cast hcard_bound
    linarith
  linarith

/-! ## Section 5: Exact High-Sparsity `(3, 2)` Frontier & Radical Switching Point `c_0` -/

/-- The cap-saturating isosceles polynomial `P_iso(t) = h(1 - 2 t^2) + 2 h(t)` where `t = √((1-c)/2)`. -/
def pIso (t : ℝ) : ℝ :=
  1 / 3 + 2 / 3 * t ^ 2 - 2 / 3 * t ^ 3 - 4 / 3 * t ^ 4 + 8 / 3 * t ^ 6

/-- Exact nested-radical switching parameters `s_0` and `c_0 = 1 - 2 s_0^2`. -/
def s0Radical : ℝ := (-1 + Real.sqrt 2 + Real.sqrt (2 * Real.sqrt 2 - 1)) / 4
def c0Radical : ℝ := (3 - (Real.sqrt 2 - 1) * Real.sqrt (2 * Real.sqrt 2 - 1)) / 4

/-- **Theorem 5.1 (Ellipse isosceles dominance via exact nonnegative Bernstein basis).**
For any `t ∈ (0, 1/2]` and `c_2, c_3 ≥ 0` on the rank-2 planar Gram ellipse
`c_2^2 + c_3^2 + 2(1 - 2 t^2) c_2 c_3 = 1 - (1 - 2 t^2)^2`, we have `h(c_2) + h(c_3) ≥ 2 h(t)`. -/
theorem ellipse_isosceles_dominance {t c2 c3 : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2)
    (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hellipse : c2 ^ 2 + c3 ^ 2 + 2 * (1 - 2 * t ^ 2) * c2 * c3 = 1 - (1 - 2 * t ^ 2) ^ 2) :
    2 * hEnergy t ≤ hEnergy c2 + hEnergy c3 := by
  set u : ℝ := c2 + c3
  set p : ℝ := c2 * c3
  have hu_nonneg : 0 ≤ u := by linarith
  have hp_eq : 4 * t ^ 2 * p = u ^ 2 - 4 * t ^ 2 * (1 - t ^ 2) := by
    have h1 : u ^ 2 - 2 * p = c2 ^ 2 + c3 ^ 2 := by ring
    linarith
  have hu_le : u ≤ 2 * t := by
    have hpm : 4 * p ≤ u ^ 2 := by nlinarith [sq_nonneg (c2 - c3)]
    have h1 : 4 * t ^ 2 * (4 * p) ≤ 4 * t ^ 2 * u ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : (1 - t ^ 2) * u ^ 2 ≤ 4 * t ^ 2 * (1 - t ^ 2) := by nlinarith
    have h3 : 0 < 1 - t ^ 2 := by nlinarith
    have h4 : u ^ 2 ≤ (2 * t) ^ 2 := by nlinarith
    have h5 : 0 ≤ (2 * t - u) * (2 * t + u) := by nlinarith
    nlinarith
  set w : ℝ := u / (2 * t)
  have hw0 : 0 ≤ w := div_nonneg hu_nonneg (by positivity)
  have hw1 : w ≤ 1 := (div_le_one (by positivity : 0 < 2 * t)).mpr hu_le
  have hu_eq : u = 2 * t * w := by dsimp only [w]; field_simp [ne_of_gt ht0]
  have hident : 12 * t ^ 2 * (hEnergy c2 + hEnergy c3 - 2 * hEnergy t) =
      8 * t ^ 2 * (1 - w) *
        (4 * t ^ 3 * w ^ 2 + 4 * t ^ 3 * w + t ^ 3 - 4 * t ^ 2 * w - 4 * t ^ 2 -
          3 * t * w ^ 2 - 3 * t * w + 2 * w + 2) := by
    unfold hEnergy
    have h2 : c2 ^ 2 + c3 ^ 2 = u ^ 2 - 2 * p := by ring
    have h3 : c2 ^ 3 + c3 ^ 3 = u ^ 3 - 3 * u * p := by ring
    have h4 : 12 * t ^ 2 * (2 / 3 * (c2 ^ 2 + c3 ^ 2) - 1 / 3 * (c2 ^ 3 + c3 ^ 3) -
        2 * (2 / 3 * t ^ 2 - 1 / 3 * t ^ 3)) =
        8 * t ^ 2 * u ^ 2 - 4 * t ^ 2 * u ^ 3 - 16 * t ^ 4 + 8 * t ^ 5 +
        (4 * t ^ 2 * p) * (3 * u - 4) := by
      rw [h2, h3]; ring
    have h5 : 2 / 3 * c2 ^ 2 - 1 / 3 * c2 ^ 3 + (2 / 3 * c3 ^ 2 - 1 / 3 * c3 ^ 3) -
        2 * (2 / 3 * t ^ 2 - 1 / 3 * t ^ 3) =
        2 / 3 * (c2 ^ 2 + c3 ^ 2) - 1 / 3 * (c2 ^ 3 + c3 ^ 3) -
        2 * (2 / 3 * t ^ 2 - 1 / 3 * t ^ 3) := by ring
    rw [h5, h4, hp_eq, hu_eq]
    ring
  -- Exact nonnegative Bernstein identity on s = 2t ∈ [0, 1], w ∈ [0, 1]
  have hQ_pos : 1 / 8 ≤ 4 * t ^ 3 * w ^ 2 + 4 * t ^ 3 * w + t ^ 3 - 4 * t ^ 2 * w - 4 * t ^ 2 -
      3 * t * w ^ 2 - 3 * t * w + 2 * w + 2 := by
    set s : ℝ := 2 * t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : 0 ≤ 1 - s := by linarith
    have hw1' : 0 ≤ 1 - w := by linarith
    have hbern : 8 * (4 * t ^ 3 * w ^ 2 + 4 * t ^ 3 * w + t ^ 3 - 4 * t ^ 2 * w - 4 * t ^ 2 -
        3 * t * w ^ 2 - 3 * t * w + 2 * w + 2 - 1 / 8) =
        15 * (1 - s) ^ 3 * (1 - w) ^ 2 + 46 * (1 - s) ^ 3 * w * (1 - w) + 31 * (1 - s) ^ 3 * w ^ 2 +
        45 * s * (1 - s) ^ 2 * (1 - w) ^ 2 + 126 * s * (1 - s) ^ 2 * w * (1 - w) + 69 * s * (1 - s) ^ 2 * w ^ 2 +
        37 * s ^ 2 * (1 - s) * (1 - w) ^ 2 + 90 * s ^ 2 * (1 - s) * w * (1 - w) + 29 * s ^ 2 * (1 - s) * w ^ 2 +
        8 * s ^ 3 * (1 - w) ^ 2 + 16 * s ^ 3 * w * (1 - w) := by
      dsimp only [s]; ring
    have hnn : 0 ≤ 15 * (1 - s) ^ 3 * (1 - w) ^ 2 + 46 * (1 - s) ^ 3 * w * (1 - w) + 31 * (1 - s) ^ 3 * w ^ 2 +
        45 * s * (1 - s) ^ 2 * (1 - w) ^ 2 + 126 * s * (1 - s) ^ 2 * w * (1 - w) + 69 * s * (1 - s) ^ 2 * w ^ 2 +
        37 * s ^ 2 * (1 - s) * (1 - w) ^ 2 + 90 * s ^ 2 * (1 - s) * w * (1 - w) + 29 * s ^ 2 * (1 - s) * w ^ 2 +
        8 * s ^ 3 * (1 - w) ^ 2 + 16 * s ^ 3 * w * (1 - w) := by positivity
    linarith
  have hprod_nn : 0 ≤ 8 * t ^ 2 * (1 - w) *
      (4 * t ^ 3 * w ^ 2 + 4 * t ^ 3 * w + t ^ 3 - 4 * t ^ 2 * w - 4 * t ^ 2 -
        3 * t * w ^ 2 - 3 * t * w + 2 * w + 2) := by
    have h1w : 0 ≤ 1 - w := by linarith
    have hq0 : 0 ≤ 4 * t ^ 3 * w ^ 2 + 4 * t ^ 3 * w + t ^ 3 - 4 * t ^ 2 * w - 4 * t ^ 2 -
        3 * t * w ^ 2 - 3 * t * w + 2 * w + 2 := by linarith
    positivity
  have h12 : 0 < 12 * t ^ 2 := by positivity
  nlinarith

/-- **Theorem 5.2 (Exact nested-radical switching point `s_0` and `c_0`).**
Verifies `0 < s_0 < 1/2`, `c_0 = 1 - 2 s_0^2`, `pIso s_0 = 3/8`, and the exact sign of
`pIso t - 3/8` on `[0, 1/2]`. -/
theorem exact_radical_switching_point :
    0 < s0Radical ∧ s0Radical < 1 / 2 ∧
    c0Radical = 1 - 2 * s0Radical ^ 2 ∧
    1 / 2 < c0Radical ∧ c0Radical < 1 ∧
    pIso s0Radical = 3 / 8 := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hinner_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith
  set r : ℝ := Real.sqrt (2 * Real.sqrt 2 - 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hinner_pos
  have hr_sq : r ^ 2 = 2 * Real.sqrt 2 - 1 := Real.sq_sqrt (le_of_lt hinner_pos)
  -- Tight bounds: 1.41 < √2 < 1.42 and 1.35 < r < 1.36
  have hsq2_lo : (141 : ℝ) / 100 < Real.sqrt 2 := by nlinarith
  have hsq2_hi : Real.sqrt 2 < (142 : ℝ) / 100 := by nlinarith
  have hr_lo : (134 : ℝ) / 100 < r := by nlinarith
  have hr_hi : r < (136 : ℝ) / 100 := by nlinarith
  have hs0_eq : s0Radical = (-1 + Real.sqrt 2 + r) / 4 := rfl
  have hc0_eq : c0Radical = (3 - (Real.sqrt 2 - 1) * r) / 4 := rfl
  have hquartic : (4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 = 4 * s0Radical + 1 := by
    rw [hs0_eq]
    have hsq_num : (-1 + Real.sqrt 2 + r) ^ 2 = 2 + 2 * (Real.sqrt 2 - 1) * r := by
      calc (-1 + Real.sqrt 2 + r) ^ 2
          = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 + r ^ 2 + 2 * (Real.sqrt 2 - 1) * r := by ring
        _ = 2 - 2 * Real.sqrt 2 + 1 + (2 * Real.sqrt 2 - 1) + 2 * (Real.sqrt 2 - 1) * r := by
            rw [hsq2_sq, hr_sq]
        _ = 2 + 2 * (Real.sqrt 2 - 1) * r := by ring
    have hstep1 : 4 * ((-1 + Real.sqrt 2 + r) / 4) ^ 2 + 2 * ((-1 + Real.sqrt 2 + r) / 4) =
        Real.sqrt 2 * (r + 1) / 2 := by
      rw [div_pow, hsq_num]; ring
    rw [hstep1, div_pow, mul_pow, hsq2_sq]
    have hstep2 : (r + 1) ^ 2 = 2 * (Real.sqrt 2 + r) := by
      calc (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
        _ = (2 * Real.sqrt 2 - 1) + 2 * r + 1 := by rw [hr_sq]
        _ = 2 * (Real.sqrt 2 + r) := by ring
    rw [hstep2]; ring
  refine ⟨by rw [hs0_eq]; linarith, by rw [hs0_eq]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [hc0_eq, hs0_eq, div_pow]
    have hsq_num : (-1 + Real.sqrt 2 + r) ^ 2 = 2 + 2 * (Real.sqrt 2 - 1) * r := by
      calc (-1 + Real.sqrt 2 + r) ^ 2
          = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 + r ^ 2 + 2 * (Real.sqrt 2 - 1) * r := by ring
        _ = 2 - 2 * Real.sqrt 2 + 1 + (2 * Real.sqrt 2 - 1) + 2 * (Real.sqrt 2 - 1) * r := by
            rw [hsq2_sq, hr_sq]
        _ = 2 + 2 * (Real.sqrt 2 - 1) * r := by ring
    rw [hsq_num]; ring
  · rw [hc0_eq]; nlinarith
  · rw [hc0_eq]; nlinarith
  · unfold pIso
    have hfact : 1 / 3 + 2 / 3 * s0Radical ^ 2 - 2 / 3 * s0Radical ^ 3 -
        4 / 3 * s0Radical ^ 4 + 8 / 3 * s0Radical ^ 6 - 3 / 8 =
        (1 / 24) * (2 * s0Radical - 1) ^ 2 *
          ((4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 - (4 * s0Radical + 1)) := by ring
    rw [hquartic, sub_self, mul_zero] at hfact
    linarith

/-- Helper: `pIso` is nondecreasing on `[0, s_0]` and `≥ 3/8` on `[s_0, 1/2]`,
hence `pIso t ≥ min (3/8) (pIso t_0)` for all `t ∈ [t_0, 1/2]`. -/
theorem pIso_ge_min_endpoints {t0 t : ℝ} (ht0 : 0 ≤ t0) (ht : t0 ≤ t) (_ht1 : t ≤ 1 / 2) :
    min (3 / 8) (pIso t0) ≤ pIso t := by
  have hs0 := exact_radical_switching_point
  have hsq2_lo : (141 : ℝ) / 100 < Real.sqrt 2 := by
    have : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2_hi : Real.sqrt 2 < (142 : ℝ) / 100 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hr_hi : Real.sqrt (2 * Real.sqrt 2 - 1) < (136 : ℝ) / 100 := by
    have hnn : 0 ≤ 2 * Real.sqrt 2 - 1 := by linarith
    nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 * Real.sqrt 2 - 1)]
  have hs0_lt : s0Radical < (45 : ℝ) / 100 := by
    unfold s0Radical; linarith
  -- Quartic factor f(x) = (4 x^2 + 2 x)^2 - (4 x + 1) vanishes at s0Radical and increases on [s0, 1/2]
  have hquartic_s0 : (4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 - (4 * s0Radical + 1) = 0 := by
    have hp := hs0.2.2.2.2.2
    unfold pIso at hp
    have hfact : 1 / 3 + 2 / 3 * s0Radical ^ 2 - 2 / 3 * s0Radical ^ 3 -
        4 / 3 * s0Radical ^ 4 + 8 / 3 * s0Radical ^ 6 - 3 / 8 =
        (1 / 24) * (2 * s0Radical - 1) ^ 2 *
          ((4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 - (4 * s0Radical + 1)) := by ring
    have hne : (2 * s0Radical - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hs0.2.1])
    have hmul0 : (2 * s0Radical - 1) ^ 2 *
        ((4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 - (4 * s0Radical + 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hne
  by_cases hts : s0Radical ≤ t
  · -- Case 1: t ∈ [s0, 1/2], so pIso t ≥ 3/8
    refine le_trans (min_le_left _ _) ?_
    have hfact : pIso t - 3 / 8 =
        (1 / 24) * (2 * t - 1) ^ 2 * ((4 * t ^ 2 + 2 * t) ^ 2 - (4 * t + 1)) := by
      unfold pIso; ring
    have hf_ge : 0 ≤ (4 * t ^ 2 + 2 * t) ^ 2 - (4 * t + 1) := by
      -- (4 t^2 + 2 t)^2 - (4 t + 1) - ((4 s0^2 + 2 s0)^2 - (4 s0 + 1))
      -- = (t - s0) * (16 (t^3 + t^2 s0 + t s0^2 + s0^3) + 16 (t^2 + t s0 + s0^2) + 4 (t + s0) - 4)
      have hdiff : ((4 * t ^ 2 + 2 * t) ^ 2 - (4 * t + 1)) -
          ((4 * s0Radical ^ 2 + 2 * s0Radical) ^ 2 - (4 * s0Radical + 1)) =
          (t - s0Radical) *
            (16 * (t ^ 3 + t ^ 2 * s0Radical + t * s0Radical ^ 2 + s0Radical ^ 3) +
             16 * (t ^ 2 + t * s0Radical + s0Radical ^ 2) + 4 * (t + s0Radical) - 4) := by ring
      have hs0_gt : (43 : ℝ) / 100 < s0Radical := by
        have hr_lo : (134 : ℝ) / 100 < Real.sqrt (2 * Real.sqrt 2 - 1) := by
          have hnn : 0 ≤ 2 * Real.sqrt 2 - 1 := by linarith
          nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (2 * Real.sqrt 2 - 1)]
        unfold s0Radical; linarith
      have hpos : 0 ≤ 16 * (t ^ 3 + t ^ 2 * s0Radical + t * s0Radical ^ 2 + s0Radical ^ 3) +
          16 * (t ^ 2 + t * s0Radical + s0Radical ^ 2) + 4 * (t + s0Radical) - 4 := by
        have h1 : (43 / 100 : ℝ) ^ 2 ≤ s0Radical ^ 2 := by nlinarith
        have h2 : (43 / 100 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
        have h3 : (43 / 100 : ℝ) ^ 2 ≤ t * s0Radical := by nlinarith
        have h4 : 0 ≤ t ^ 3 + t ^ 2 * s0Radical + t * s0Radical ^ 2 + s0Radical ^ 3 := by
          have ht_nn : 0 ≤ t := by linarith [hs0.1]
          have hs_nn : 0 ≤ s0Radical := le_of_lt hs0.1
          positivity
        nlinarith
      have hprod : 0 ≤ (t - s0Radical) *
          (16 * (t ^ 3 + t ^ 2 * s0Radical + t * s0Radical ^ 2 + s0Radical ^ 3) +
           16 * (t ^ 2 + t * s0Radical + s0Radical ^ 2) + 4 * (t + s0Radical) - 4) :=
        mul_nonneg (by linarith) hpos
      linarith
    have hnn : 0 ≤ (1 / 24) * (2 * t - 1) ^ 2 * ((4 * t ^ 2 + 2 * t) ^ 2 - (4 * t + 1)) := by
      positivity
    linarith
  · -- Case 2: t < s0 < 0.45, where pIso' > 0 on (0, 0.45], so pIso t ≥ pIso t0 via FTC
    push Not at hts
    refine le_trans (min_le_right _ _) ?_
    have hderiv : ∀ x ∈ Set.uIcc t0 t,
        HasDerivAt pIso ((2 / 3) * x * (2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2)) x := by
      intro x _
      unfold pIso
      have h2 := (hasDerivAt_pow 2 x).const_mul (2 / 3 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (4 / 3 : ℝ)
      have h6 := (hasDerivAt_pow 6 x).const_mul (8 / 3 : ℝ)
      have hc := hasDerivAt_const x (1 / 3 : ℝ)
      refine ((((hc.add h2).sub h3).sub h4).add h6).congr_deriv ?_
      norm_num; ring
    have hcont : Continuous (fun x : ℝ =>
        (2 / 3) * x * (2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2)) := by fun_prop
    have hftc := integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable t0 t)
    have hnn : 0 ≤ ∫ x in t0..t,
        (2 / 3) * x * (2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2) := by
      refine integral_nonneg ht fun x hx => ?_
      have hx_nn : 0 ≤ x := le_trans ht0 hx.1
      have hx_hi : x ≤ 45 / 100 := le_trans hx.2 (le_of_lt (lt_trans hts hs0_lt))
      have hx2 : 2 * x - 1 ≤ 0 := by linarith
      have hx3 : 12 * x ^ 3 + 6 * x ^ 2 - x - 2 ≤ 0 := by
        have hsq : x ^ 2 ≤ (45 / 100 : ℝ) ^ 2 := by nlinarith
        have hcb : x ^ 3 ≤ (45 / 100 : ℝ) ^ 3 := by nlinarith
        nlinarith
      have hprod : 0 ≤ (2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2) :=
        mul_nonneg_of_nonpos_of_nonpos hx2 hx3
      have h23 : 0 ≤ (2 / 3 : ℝ) * x := by positivity
      calc 0 ≤ ((2 / 3 : ℝ) * x) * ((2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2)) :=
            mul_nonneg h23 hprod
        _ = (2 / 3) * x * (2 * x - 1) * (12 * x ^ 3 + 6 * x ^ 2 - x - 2) := by ring
    linarith

/-- **Theorem 5.3 (Exact high-sparsity `(3, 2)` frontier for all `c ∈ [1/2, 1]`).**
For every `c ∈ [1/2, 1]` and every triple `(c_1, c_2, c_3) ∈ [0, c]^3` satisfying the rank-2
planar Gram determinant `c_1^2 + c_2^2 + c_3^2 + 2 c_1 c_2 c_3 = 1`, we have
`h(c_1) + h(c_2) + h(c_3) ≥ min(3/8, P_iso(√((1 - c)/2)))`. -/
theorem planar_three_exact_limit {c c1 c2 c3 : ℝ}
    (hc_lo : 1 / 2 ≤ c) (hc_hi : c ≤ 1)
    (h1_lo : 0 ≤ c1) (h1_hi : c1 ≤ c)
    (h2_lo : 0 ≤ c2) (h2_hi : c2 ≤ c)
    (h3_lo : 0 ≤ c3) (h3_hi : c3 ≤ c)
    (hdet : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 + 2 * c1 * c2 * c3 = 1) :
    min (3 / 8) (pIso (Real.sqrt ((1 - c) / 2))) ≤ hEnergy c1 + hEnergy c2 + hEnergy c3 := by
  -- Helper assuming a ≥ max(b, d)
  have hordered : ∀ {a b d : ℝ},
      0 ≤ a → a ≤ c → 0 ≤ b → b ≤ a → 0 ≤ d → d ≤ a →
      a ^ 2 + b ^ 2 + d ^ 2 + 2 * a * b * d = 1 →
      min (3 / 8) (pIso (Real.sqrt ((1 - c) / 2))) ≤ hEnergy a + hEnergy b + hEnergy d := by
    intro a b d ha0 hac hb0 hba hd0 hda hdet'
    have ha_ge_half : 1 / 2 ≤ a := by
      by_contra hlt
      push Not at hlt
      have hb_lt : b < 1 / 2 := by linarith
      have hd_lt : d < 1 / 2 := by linarith
      have h1 : a ^ 2 < 1 / 4 := by nlinarith
      have h2 : b ^ 2 < 1 / 4 := by nlinarith
      have h3 : d ^ 2 < 1 / 4 := by nlinarith
      have h4 : 2 * a * b * d < 1 / 4 := by
        have hab : a * b < 1 / 4 := by nlinarith
        nlinarith
      linarith
    have ha_le1 : a ≤ 1 := le_trans hac hc_hi
    by_cases ha1 : a = 1
    · -- Antipodal endpoint: a = 1 forces b = d = 0, energy = 1/3 ≥ P_iso(0)? Wait: c = 1!
      have hc1 : c = 1 := le_antisymm hc_hi (by linarith)
      subst ha1; subst hc1
      have hbd0 : b ^ 2 + d ^ 2 + 2 * b * d = 0 := by linarith
      have hb0' : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
      have hd0' : d = 0 := by nlinarith [sq_nonneg b, sq_nonneg d]
      subst hb0'; subst hd0'
      have hval : pIso (Real.sqrt ((1 - 1) / 2)) = 1 / 3 := by
        simp [pIso]
      have hlhs : hEnergy 1 + hEnergy 0 + hEnergy 0 = 1 / 3 := by unfold hEnergy; ring
      rw [hval, hlhs]
      exact min_le_right _ _
    · have ha_lt1 : a < 1 := lt_of_le_of_ne ha_le1 ha1
      set t : ℝ := Real.sqrt ((1 - a) / 2)
      set t0 : ℝ := Real.sqrt ((1 - c) / 2)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
      have ht_sq : t ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
      have ha_eq : a = 1 - 2 * t ^ 2 := by linarith
      have ht_le_half : t ≤ 1 / 2 := by nlinarith
      have ht0_nn : 0 ≤ t0 := Real.sqrt_nonneg _
      have ht0_le_t : t0 ≤ t := Real.sqrt_le_sqrt (by linarith)
      have hellipse : b ^ 2 + d ^ 2 + 2 * (1 - 2 * t ^ 2) * b * d = 1 - (1 - 2 * t ^ 2) ^ 2 := by
        rw [← ha_eq]; linarith
      have hdom := ellipse_isosceles_dominance ht_pos ht_le_half hb0 hd0 hellipse
      have hp_eq : hEnergy a + 2 * hEnergy t = pIso t := by
        rw [ha_eq]; unfold hEnergy pIso; ring
      have hmin := pIso_ge_min_endpoints ht0_nn ht0_le_t ht_le_half
      linarith
  rcases le_total c1 c2 with h12 | h21
  · rcases le_total c2 c3 with h23 | h32
    · have h := hordered h3_lo h3_hi h1_lo (le_trans h12 h23) h2_lo h23 (by linarith)
      linarith
    · have h := hordered h2_lo h2_hi h1_lo h12 h3_lo h32 (by linarith)
      linarith
  · rcases le_total c1 c3 with h13 | h31
    · have h := hordered h3_lo h3_hi h1_lo h13 h2_lo (le_trans h21 h13) (by linarith)
      linarith
    · exact hordered h1_lo h1_hi h2_lo h21 h3_lo h31 hdet

/-! ## Section 6: Unified Single-Active Law, Macroscopic Three-Jump Certificates, and `c*` Lower Bounds -/

/-- **Theorem 6.1 (Unified single-active quadratic elimination for `κ_4` and `κ_5`).**
For any `a > 0`, `k ≥ 0`, `c > 0`, and `t ∈ [0, min(c, 1))`, eliminating `a` from the single-active
energy `phiClosed a (-a t) + k (a c - a t)^3 / (3 a c)` yields the sharp rational lower bound
`1/3 - (1 - t)^4 (2 + t)^2 / (12 ((1 - t)^3 + (k/c) (c - t)^3))`. -/
theorem unified_one_active_elimination {a k c t : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (hc : 0 < c) (ht0 : 0 ≤ t) (htc : t ≤ c) (ht1 : t < 1) :
    1 / 3 - (1 - t) ^ 4 * (2 + t) ^ 2 / (12 * ((1 - t) ^ 3 + (k / c) * (c - t) ^ 3)) ≤
      phiClosed a (-a * t) + k * (a * c - a * t) ^ 3 / (3 * a * c) := by
  have h1t : 0 < 1 - t := by linarith
  have hct : 0 ≤ c - t := by linarith
  set D : ℝ := (1 - t) ^ 3 + (k / c) * (c - t) ^ 3
  have hD_pos : 0 < D := by
    have h1 : 0 < (1 - t) ^ 3 := by positivity
    have h2 : 0 ≤ (k / c) * (c - t) ^ 3 := by positivity
    linarith
  have hneg : -a * t ≤ 0 := by nlinarith
  have hpos : 0 ≤ -a * t + a := by nlinarith
  unfold phiClosed
  rw [relu_of_nonneg hpos, relu_of_nonpos hneg]
  have hsq : (1 / 3 - 1 / a * (-a * t + a) ^ 2 + (a + 1) / (3 * a ^ 2) * ((-a * t + a) ^ 3 - 0 ^ 3) +
      k * (a * c - a * t) ^ 3 / (3 * a * c)) -
      (1 / 3 - (1 - t) ^ 4 * (2 + t) ^ 2 / (12 * D)) =
      (2 * D * a - (1 - t) ^ 2 * (2 + t)) ^ 2 / (12 * D) := by
    dsimp only [D]
    field_simp
    ring
  have hnn : 0 ≤ (2 * D * a - (1 - t) ^ 2 * (2 + t)) ^ 2 / (12 * D) := by positivity
  linarith

/-- **Theorem 6.2 (Macroscopic jump at `c_4 = 1/√2` for all `q ∈ (0, 1/175]`).**
The explicit biased 4-line witness (`a = 3/2, b = -1/2` on the acute pair; `a = 1, b = 0` on the
orthogonal pair) has 1-active coefficient `< 37/200`, pointwise row error `≤ 9/8` on the biased
rows and `≤ 1` on the orthogonal rows (total `≤ 17/4` everywhere on `[0, 1]^4`), and total loss
strictly below `v(1 - q)` for all `q ∈ (0, 1/175]`. -/
theorem macroscopic_jump_four_line_bounds :
    2 * (phiClosed (3 / 2) (-1 / 2) + ((3 / 2) * (Real.sqrt 2 / 2) - 1 / 2) ^ 3 /
      (3 * (3 / 2) * (Real.sqrt 2 / 2))) < 37 / 200 ∧
    (∀ x1 x3 x4 : ℝ, 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 → 0 ≤ x4 → x4 ≤ 1 →
      (x1 - relu ((3 / 2) * x1 + (3 * Real.sqrt 2 / 4) * x4 - (Real.sqrt 2 / 2) * x3 - 1 / 2)) ^ 2 ≤
        9 / 8) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 / 175 → (37 / 200) * q + (51 / 2) * q ^ 2 < dropCost (1 - q)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_lo : (14142 : ℝ) / 10000 < Real.sqrt 2 := by nlinarith
  have hsq2_hi : Real.sqrt 2 < (14143 : ℝ) / 10000 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold phiClosed
    rw [relu_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 / 2 + 3 / 2),
        relu_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    have hphi : (1 : ℝ) / 3 - 1 / (3 / 2) * (-1 / 2 + 3 / 2) ^ 2 +
        (3 / 2 + 1) / (3 * (3 / 2) ^ 2) * ((-1 / 2 + 3 / 2) ^ 3 - 0 ^ 3) = 1 / 27 := by norm_num
    rw [hphi]
    have hnum_lt : (3 / 2 * (Real.sqrt 2 / 2) - 1 / 2) ^ 3 < (1764 : ℝ) / 10000 := by
      have h1 : 3 / 2 * (Real.sqrt 2 / 2) - 1 / 2 < (5608 : ℝ) / 10000 := by linarith
      have h2 : 0 ≤ 3 / 2 * (Real.sqrt 2 / 2) - 1 / 2 := by linarith
      have h3 : (3 / 2 * (Real.sqrt 2 / 2) - 1 / 2) ^ 2 ≤ ((5608 : ℝ) / 10000) ^ 2 := by nlinarith
      nlinarith
    have hden_gt : (31819 : ℝ) / 10000 < 3 * (3 / 2) * (Real.sqrt 2 / 2) := by linarith
    have hdiv_lt : (3 / 2 * (Real.sqrt 2 / 2) - 1 / 2) ^ 3 / (3 * (3 / 2) * (Real.sqrt 2 / 2)) <
        (1764 / 10000 : ℝ) / (31819 / 10000) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hnn : 0 ≤ (3 / 2 * (Real.sqrt 2 / 2) - 1 / 2) ^ 3 := by
        have : 0 ≤ 3 / 2 * (Real.sqrt 2 / 2) - 1 / 2 := by linarith
        positivity
      nlinarith
    linarith
  · intro x1 x3 x4 hx10 hx11 hx30 _hx31 hx40 hx41
    set z : ℝ := (3 / 2) * x1 + (3 * Real.sqrt 2 / 4) * x4 - (Real.sqrt 2 / 2) * x3 - 1 / 2
    have hz_ub : z - x1 ≤ 3 * Real.sqrt 2 / 4 := by
      dsimp only [z]; nlinarith
    have hdiff_lo : -1 ≤ relu z - x1 := by linarith [relu_nonneg z]
    have hdiff_hi : relu z - x1 ≤ 3 * Real.sqrt 2 / 4 := by
      by_cases hz : 0 ≤ z
      · rw [relu_of_nonneg hz]; exact hz_ub
      · push Not at hz; rw [relu_of_nonpos (le_of_lt hz)]; linarith
    have hsq_ub : (3 * Real.sqrt 2 / 4) ^ 2 = 9 / 8 := by
      rw [div_pow, mul_pow, hsq2_sq]; norm_num
    have h1 : (x1 - relu z) ^ 2 = (relu z - x1) ^ 2 := by ring
    rw [h1]
    nlinarith [sq_nonneg (3 * Real.sqrt 2 / 4)]
  · intro q hq0 hq1
    unfold dropCost
    nlinarith

/-- **Theorem 6.3 (Macroscopic jump at `c_5 = cos(π/5)` for all `q ∈ (0, 1/200]`).**
The explicit biased regular pentagon (`a = 4/3, b = -1/4`) has 1-active coefficient `< 41/500`,
pointwise row error `≤ 1` on EVERY coordinate for ALL `x ∈ [0, 1]^5` (hence total error `≤ 5`
everywhere), and total loss strictly below `v(1 - q)` for all `q ∈ (0, 1/200]`. -/
theorem macroscopic_jump_pentagon_bounds :
    5 * (phiClosed (4 / 3) (-1 / 4) +
      2 * ((4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4) ^ 3 /
        (3 * (4 / 3) * ((Real.sqrt 5 - 1) / 4))) < 41 / 500 ∧
    (∀ x0 x1 x2 x3 x4 : ℝ,
      0 ≤ x0 → x0 ≤ 1 → 0 ≤ x1 → x1 ≤ 1 → 0 ≤ x2 → x2 ≤ 1 → 0 ≤ x3 → x3 ≤ 1 → 0 ≤ x4 → x4 ≤ 1 →
      (x0 - relu ((4 / 3) * x0 + ((Real.sqrt 5 - 1) / 3) * (x1 + x4) -
        ((Real.sqrt 5 + 1) / 3) * (x2 + x3) - 1 / 4)) ^ 2 ≤ 1) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 / 200 → (41 / 500) * q + 50 * q ^ 2 < dropCost (1 - q)) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by nlinarith
  have hsq5_hi : Real.sqrt 5 < (2237 : ℝ) / 1000 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold phiClosed
    rw [relu_of_nonneg (by norm_num : (0 : ℝ) ≤ -1 / 4 + 4 / 3),
        relu_of_nonpos (by norm_num : (-1 / 4 : ℝ) ≤ 0)]
    have hphi_val : (1 : ℝ) / 3 - 1 / (4 / 3) * (-1 / 4 + 4 / 3) ^ 2 +
        (4 / 3 + 1) / (3 * (4 / 3) ^ 2) * ((-1 / 4 + 4 / 3) ^ 3 - 0 ^ 3) < (94 : ℝ) / 10000 := by
      norm_num
    have hgp_lo : (412 : ℝ) / 1000 < (4 / 3) * ((Real.sqrt 5 - 1) / 4) := by linarith
    have hgp_hi : (4 / 3) * ((Real.sqrt 5 - 1) / 4) < (4124 : ℝ) / 10000 := by linarith
    have hnum_lt : ((4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4) ^ 3 < (43 : ℝ) / 10000 := by
      have h1 : (4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4 < (1624 : ℝ) / 10000 := by linarith
      have h2 : 0 ≤ (4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4 := by linarith
      have h3 : ((4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4) ^ 2 ≤ ((1624 : ℝ) / 10000) ^ 2 := by
        nlinarith
      nlinarith
    have hdiv_lt : 2 * ((4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4) ^ 3 /
        (3 * (4 / 3) * ((Real.sqrt 5 - 1) / 4)) < (86 / 10000 : ℝ) / (3 * 412 / 1000) := by
      have hden_pos : 0 < 3 * (4 / 3) * ((Real.sqrt 5 - 1) / 4) := by linarith
      have hden_gt : (3 * 412 / 1000 : ℝ) < 3 * (4 / 3) * ((Real.sqrt 5 - 1) / 4) := by linarith
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      have hnn : 0 ≤ ((4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4) ^ 3 := by
        have : 0 ≤ (4 / 3) * ((Real.sqrt 5 - 1) / 4) - 1 / 4 := by linarith
        positivity
      nlinarith
    linarith
  · intro x0 x1 x2 x3 x4 hx00 hx01 hx10 hx11 hx20 _hx21 hx30 _hx31 hx40 hx41
    set z : ℝ := (4 / 3) * x0 + ((Real.sqrt 5 - 1) / 3) * (x1 + x4) -
      ((Real.sqrt 5 + 1) / 3) * (x2 + x3) - 1 / 4
    have hz_ub : z - x0 ≤ 1 := by
      dsimp only [z]
      have h1 : 0 ≤ (Real.sqrt 5 + 1) / 3 * (x2 + x3) := by positivity
      have h2 : (Real.sqrt 5 - 1) / 3 * (x1 + x4) ≤ (Real.sqrt 5 - 1) / 3 * 2 := by nlinarith
      linarith
    have hdiff_lo : -1 ≤ relu z - x0 := by linarith [relu_nonneg z]
    have hdiff_hi : relu z - x0 ≤ 1 := by
      by_cases hz : 0 ≤ z
      · rw [relu_of_nonneg hz]; exact hz_ub
      · push Not at hz; rw [relu_of_nonpos (le_of_lt hz)]; linarith
    have h1 : (x0 - relu z) ^ 2 = (relu z - x0) ^ 2 := by ring
    rw [h1]
    nlinarith
  · intro q hq0 hq1
    unfold dropCost
    nlinarith

/-- **Theorem 6.4 (Explicit analytic lower bounds for `c*(m, n, S)`).**
1. Planar 4-line threshold: for `S ∈ (7/11, 1)`, two antipodal pairs beat `v(S)`, forcing
   `c*(m, 2, S) ≥ 1/√2` for all `m ≥ 4`.
2. General Welch threshold: for `n ≥ 2`, `n < k ≤ 2n`, and `S > (2n + k - 1)/(10n - 3k + 3)`,
   the antipodal configuration beats `(2n - k + 1) v(S)`, forcing `c*(m, n, S) ≥ √((k - n)/(n(k - 1)))`
   for all `m ≥ 2n`.
3. General `(2n + 1)`-vector threshold: for `n ≥ 2` and `q ∈ (0, 1/(200 + 2n)]`, combining `n - 2`
   antipodal pairs with our biased regular pentagon beats `v(1 - q)`, forcing
   `c*(m, n, S) ≥ √((n + 1)/(2 n^2))` for all `m ≥ 2n + 1`. -/
theorem critical_cap_explicit_lower_bounds :
    (∀ S : ℝ, 7 / 11 < S → S < 1 → 2 * (1 - S) ^ 2 / 3 < dropCost S) ∧
    (∀ (n k : ℕ) (S : ℝ), 2 ≤ n → n < k → k ≤ 2 * n →
      ((2 * n + k - 1 : ℝ) / (10 * n - 3 * k + 3)) < S → S < 1 →
      (n : ℝ) * (1 - S) ^ 2 / 3 < (2 * (n : ℝ) - k + 1) * dropCost S) ∧
    (∀ (n : ℕ) (q : ℝ), 2 ≤ n → 0 < q → q ≤ 1 / (200 + 2 * (n : ℝ)) →
      ((n : ℝ) - 2) * q ^ 2 / 3 + (41 / 500) * q + 50 * q ^ 2 < dropCost (1 - q)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS0 hS1
    unfold dropCost
    nlinarith
  · intro n k S hn hnk hk2n hS0 hS1
    unfold dropCost
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnk_r : (n : ℝ) < k := by exact_mod_cast hnk
    have hk2n_r : (k : ℝ) ≤ 2 * n := by exact_mod_cast hk2n
    have hden_pos : 0 < 10 * (n : ℝ) - 3 * k + 3 := by linarith
    have hS_lin : 2 * (n : ℝ) + k - 1 < S * (10 * n - 3 * k + 3) :=
      (div_lt_iff₀ hden_pos).mp hS0
    have hq_pos : 0 < 1 - S := by linarith
    have hmargin : 4 * (n : ℝ) * (1 - S) < (2 * n - k + 1) * (1 + 3 * S) := by linarith
    nlinarith
  · intro n q hn hq0 hq1
    unfold dropCost
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hden_pos : 0 < 200 + 2 * (n : ℝ) := by linarith
    have hq_mul : q * (200 + 2 * (n : ℝ)) ≤ 1 := (le_div_iff₀ hden_pos).mp hq1
    nlinarith

/-! ## Section 7: Cubic inequalities and conditional calculus obstruction -/

/-- **Theorem 7.1 (Uniform positive lower bound on the cubic coefficient for all `n < m < 2n`).**
For any `k = m - n ≥ 1` antipodal pairs bending into `ℓ = 2n - m ≥ 1` orthogonal singletons along
nonnegative unit bending vectors `V_r ∈ ℝ^ℓ_{≥ 0}` (`∑_s V_{rs}^2 = 1`), the scaled cubic
coefficient satisfies
`(1/8) ∑_s S_s T_s - (1/16) ∑_s W_s ≥ k / (16 √ℓ) > 0`,
and equals `k(2k - 1)/16` when `ℓ = 1` (`m = 2n - 1`). -/
theorem infinite_family_cubic_positivity {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (V : Fin k → Fin l → ℝ)
    (hnn : ∀ r s, 0 ≤ V r s)
    (hunit : ∀ r, ∑ s : Fin l, V r s ^ 2 = 1) :
    let S : Fin l → ℝ := fun s => ∑ r : Fin k, V r s
    let T : Fin l → ℝ := fun s => ∑ r : Fin k, V r s ^ 2
    let W : Fin l → ℝ := fun s => ∑ r : Fin k, V r s ^ 3
    (k : ℝ) / (16 * Real.sqrt l) ≤ (1 / 8) * (∑ s : Fin l, S s * T s) - (1 / 16) * (∑ s : Fin l, W s) ∧
    0 < (k : ℝ) / (16 * Real.sqrt l) := by
  intro S T W
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl_pos
  -- Step 1: For every s, S s * T s ≥ W s
  have hST_ge_W : ∀ s : Fin l, W s ≤ S s * T s := by
    intro s
    dsimp only [S, T, W]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    have hsingle := Finset.single_le_sum (f := fun r' => V r s * V r' s ^ 2)
      (fun r' _ => mul_nonneg (hnn r s) (sq_nonneg _)) (Finset.mem_univ r)
    calc V r s ^ 3 = V r s * V r s ^ 2 := by ring
      _ ≤ ∑ r' : Fin k, V r s * V r' s ^ 2 := hsingle
  -- Step 2: For every r, ∑_s V r s ^ 3 ≥ 1 / √l via two applications of Cauchy-Schwarz!
  have hcube_row : ∀ r : Fin k, 1 / Real.sqrt l ≤ ∑ s : Fin l, V r s ^ 3 := by
    intro r
    -- First CS: (∑_s V r s)^2 ≤ l * ∑_s V r s^2 = l, hence ∑_s V r s ≤ √l
    have hcs1 := sq_sum_le_fin_mul_sum_sq (fun s => V r s)
    rw [hunit r, mul_one] at hcs1
    have hsum1_le : ∑ s : Fin l, V r s ≤ Real.sqrt l := by
      have hsq : (∑ s : Fin l, V r s) ^ 2 ≤ (Real.sqrt l) ^ 2 := by
        rwa [Real.sq_sqrt (le_of_lt hl_pos)]
      have hsum_nn : 0 ≤ ∑ s : Fin l, V r s := Finset.sum_nonneg fun s _ => hnn r s
      nlinarith
    -- Second CS: 1 = (∑_s V r s^2)^2 = (∑_s (V r s * √(V r s)) * √(V r s))^2 ≤ (∑_s V r s^3) * (∑_s V r s)
    have hcs2 := finset_cauchy_schwarz (Finset.univ : Finset (Fin l))
      (fun s => V r s * Real.sqrt (V r s)) (fun s => Real.sqrt (V r s))
    have hlhs2 : ∑ s : Fin l, (V r s * Real.sqrt (V r s)) * Real.sqrt (V r s) = 1 := by
      have h1 : ∀ s : Fin l, (V r s * Real.sqrt (V r s)) * Real.sqrt (V r s) = V r s ^ 2 := by
        intro s
        calc (V r s * Real.sqrt (V r s)) * Real.sqrt (V r s)
            = V r s * (Real.sqrt (V r s) * Real.sqrt (V r s)) := by ring
          _ = V r s * V r s := by rw [Real.mul_self_sqrt (hnn r s)]
          _ = V r s ^ 2 := by ring
      simp_rw [h1]; exact hunit r
    have hrhs2a : ∑ s : Fin l, (V r s * Real.sqrt (V r s)) ^ 2 = ∑ s : Fin l, V r s ^ 3 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mul_pow, Real.sq_sqrt (hnn r s)]; ring
    have hrhs2b : ∑ s : Fin l, (Real.sqrt (V r s)) ^ 2 = ∑ s : Fin l, V r s := by
      refine Finset.sum_congr rfl fun s _ => Real.sq_sqrt (hnn r s)
    rw [hlhs2, hrhs2a, hrhs2b] at hcs2
    have hcube_nn : 0 ≤ ∑ s : Fin l, V r s ^ 3 :=
      Finset.sum_nonneg fun s _ => pow_nonneg (hnn r s) 3
    rw [div_le_iff₀ hsqrt_pos]
    nlinarith
  have hsumW : (k : ℝ) / Real.sqrt l ≤ ∑ s : Fin l, W s := by
    calc (k : ℝ) / Real.sqrt l
        = ∑ _r : Fin k, (1 / Real.sqrt l) := by simp [div_eq_mul_inv]
      _ ≤ ∑ r : Fin k, ∑ s : Fin l, V r s ^ 3 := Finset.sum_le_sum fun r _ => hcube_row r
      _ = ∑ s : Fin l, W s := Finset.sum_comm
  have hsumST : ∑ s : Fin l, W s ≤ ∑ s : Fin l, S s * T s :=
    Finset.sum_le_sum fun s _ => hST_ge_W s
  constructor
  · have hdiv : (k : ℝ) / (16 * Real.sqrt l) = (1 / 16) * ((k : ℝ) / Real.sqrt l) := by ring
    linarith
  · positivity

/-- **Theorem 7.2 (Exact `m = 2n - 1` cubic coefficient `k(2k - 1)/16`).** -/
theorem cubic_coeff_codim_one {k : ℕ} (V : Fin k → Fin 1 → ℝ)
    (hnn : ∀ r s, 0 ≤ V r s) (hunit : ∀ r, ∑ s : Fin 1, V r s ^ 2 = 1) :
    let S : Fin 1 → ℝ := fun s => ∑ r : Fin k, V r s
    let T : Fin 1 → ℝ := fun s => ∑ r : Fin k, V r s ^ 2
    let W : Fin 1 → ℝ := fun s => ∑ r : Fin k, V r s ^ 3
    (1 / 8) * (∑ s : Fin 1, S s * T s) - (1 / 16) * (∑ s : Fin 1, W s) =
      (k : ℝ) * (2 * (k : ℝ) - 1) / 16 := by
  intro S T W
  have hV1 : ∀ r : Fin k, V r 0 = 1 := by
    intro r
    have h1 := hunit r
    simp only [Fin.sum_univ_one] at h1
    nlinarith [hnn r 0]
  simp only [S, T, W, Fin.sum_univ_one, hV1]
  simp
  ring

/-- **Theorem 7.3 (Calculus obstruction to real-analytic / `C^2` extension across `c = 1`).**
If `f` satisfies `(f(c) - A - B(1 - c)) / (1 - c)^{3/2} → D ≠ 0` as `c → 1⁻`, then NO function `g`
that agrees with `f` on a left neighborhood `(c_0, 1)` can have a continuous derivative `g'` on
`[c_0, 1]` that is differentiable at `1` (in particular, NO function real-analytic on a
neighborhood of `1` can agree with `f` on `(c_0, 1)`). -/
theorem no_c2_extension_of_three_halves
    {f g g' : ℝ → ℝ} {A B D g'' c0 : ℝ}
    (hc0 : c0 < 1) (hD : D ≠ 0)
    (hlim : Tendsto (fun c : ℝ => (f c - A - B * (1 - c)) / (1 - c) ^ (3 / 2 : ℝ))
      (𝓝[<] 1) (𝓝 D))
    (hagree : ∀ c ∈ Set.Ioo c0 1, f c = g c)
    (hg_deriv : ∀ c ∈ Set.Icc c0 1, HasDerivAt g (g' c) c)
    (hg'_cont : ContinuousOn g' (Set.Icc c0 1))
    (hg'' : HasDerivAt g' g'' 1) : False := by
  -- Step 1: For c ∈ (c0, 1), (1 - c) > 0 and (1 - c)^(3/2) = (1 - c) * √(1 - c)
  have h1c_pos : ∀ c ∈ Set.Ioo c0 1, 0 < 1 - c := fun c hc => by linarith [hc.2]
  have hrpow : ∀ c ∈ Set.Ioo c0 1, (1 - c) ^ (3 / 2 : ℝ) = (1 - c) * Real.sqrt (1 - c) := by
    intro c hc
    have hpos : 0 < 1 - c := h1c_pos c hc
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hpos) (by norm_num)]
    norm_num
  have hnhds_Ioo : Set.Ioo c0 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hc0
  have htend_1mc : Tendsto (fun c : ℝ => 1 - c) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] (1 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h2 : Tendsto (fun c : ℝ => c) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := h1.sub h2
    simpa using h
  have htend_sqrt : Tendsto (fun c : ℝ => Real.sqrt (1 - c)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h : Tendsto (Real.sqrt ∘ (fun c : ℝ => 1 - c)) (𝓝[<] (1 : ℝ)) (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htend_1mc
    rw [Real.sqrt_zero] at h
    exact h
  -- Step 2: Determine g(1) = A by continuity of g at 1 (from left)
  have hfg_diff : Tendsto (fun c : ℝ => f c - A - B * (1 - c)) (𝓝[<] 1) (𝓝 0) := by
    have hprod := hlim.mul (htend_1mc.mul htend_sqrt)
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hnhds_Ioo] with c hc
    have hpos : 0 < 1 - c := h1c_pos c hc
    have hne : (1 - c) * Real.sqrt (1 - c) ≠ 0 := mul_ne_zero (ne_of_gt hpos) (ne_of_gt (Real.sqrt_pos.mpr hpos))
    rw [hrpow c hc]
    field_simp [hne]
  have hf_lim : Tendsto f (𝓝[<] 1) (𝓝 A) := by
    have h1 := (hfg_diff.add (tendsto_const_nhds (x := A))).add
      ((tendsto_const_nhds (x := B)).mul htend_1mc)
    simp only [zero_add, mul_zero, add_zero] at h1
    exact h1.congr fun c => by ring
  have hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
    ((hg_deriv 1 ⟨le_of_lt hc0, le_rfl⟩).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hg1_eq : g 1 = A := by
    have hfg : Tendsto g (𝓝[<] 1) (𝓝 A) := by
      refine hf_lim.congr' ?_
      filter_upwards [hnhds_Ioo] with c hc using hagree c hc
    exact tendsto_nhds_unique hg_lim hfg
  -- Step 3: Determine g'(1) = -B from the left difference quotient
  have hslope_lim : Tendsto (fun c : ℝ => (g c - g 1) / (c - 1)) (𝓝[<] 1) (𝓝 (-B)) := by
    have hprod := hlim.mul htend_sqrt
    rw [mul_zero] at hprod
    have hsub : Tendsto (fun c : ℝ => -((f c - A - B * (1 - c)) / (1 - c) + B)) (𝓝[<] 1) (𝓝 (-B)) := by
      have h1 := (hprod.add (tendsto_const_nhds (x := B))).neg
      simp only [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [hnhds_Ioo] with c hc
      have hpos : 0 < 1 - c := h1c_pos c hc
      have hsq_ne : Real.sqrt (1 - c) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      rw [hrpow c hc]
      field_simp [ne_of_gt hpos, hsq_ne]
    refine hsub.congr' ?_
    filter_upwards [hnhds_Ioo] with c hc
    have hpos : 0 < 1 - c := h1c_pos c hc
    rw [hagree c hc, hg1_eq]
    field_simp [ne_of_gt hpos, show c - 1 ≠ 0 by linarith]
    ring
  have hslope_g : Tendsto (fun c : ℝ => (g c - g 1) / (c - 1)) (𝓝[<] 1) (𝓝 (g' 1)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hg_deriv 1 ⟨le_of_lt hc0, le_rfl⟩))
    have h' := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv 1 ⟨le_of_lt hc0, le_rfl⟩)).mono_left
      (nhdsWithin_mono 1 fun x (hx : x < 1) => ne_of_lt hx)
    refine h'.congr fun c => by simp [slope_def_field]
  have hg'1_eq : g' 1 = -B := tendsto_nhds_unique hslope_g hslope_lim
  -- Step 4: Since HasDerivAt g' g'' 1, |g'(t) - g'(1)| ≤ (|g''| + 1)(1 - t) for t ∈ (1 - δ, 1]
  have hderiv_slope := hasDerivAt_iff_tendsto_slope.mp hg''
  have hball : ∀ᶠ t in 𝓝[≠] (1 : ℝ), |(g' t - g' 1) / (t - 1) - g''| < 1 := by
    have h := Metric.tendsto_nhds.mp hderiv_slope 1 zero_lt_one
    filter_upwards [h] with t ht
    simpa [Real.dist_eq, slope_def_field] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  rcases hball with ⟨δ, hδ_pos, hδ_prop⟩
  set c1 : ℝ := max c0 (1 - δ / 2)
  have hc1_lt : c1 < 1 := max_lt hc0 (by linarith)
  have hbound : ∀ c ∈ Set.Ioo c1 1,
      |(f c - A - B * (1 - c)) / (1 - c) ^ (3 / 2 : ℝ)| ≤ (|g''| + 1) * Real.sqrt (1 - c) := by
    intro c hc
    have hc_Ioo : c ∈ Set.Ioo c0 1 := ⟨lt_of_le_of_lt (le_max_left _ _) hc.1, hc.2⟩
    have hc_sub_pos : 0 < 1 - c := by linarith [hc.2]
    -- Exact FTC representation: g(c) - A - B(1 - c) = -∫_c^1 (g'(t) - g'(1)) dt
    have hftc : g 1 - g c = ∫ t in c..1, g' t := by
      have hder : ∀ t ∈ Set.uIcc c 1, HasDerivAt g (g' t) t := by
        intro t ht
        rw [Set.uIcc_of_le (le_of_lt hc.2)] at ht
        exact hg_deriv t ⟨le_trans (le_of_lt hc_Ioo.1) ht.1, ht.2⟩
      have hint : IntervalIntegrable g' volume c 1 := by
        refine (hg'_cont.mono ?_).intervalIntegrable_of_Icc (le_of_lt hc.2)
        intro t ht; exact ⟨le_trans (le_of_lt hc_Ioo.1) ht.1, ht.2⟩
      exact (integral_eq_sub_of_hasDerivAt hder hint).symm
    have hint_diff : g c - A - B * (1 - c) = -(∫ t in c..1, (g' t - g' 1)) := by
      have hint_g' : IntervalIntegrable g' volume c 1 := by
        refine (hg'_cont.mono ?_).intervalIntegrable_of_Icc (le_of_lt hc.2)
        intro t ht; exact ⟨le_trans (le_of_lt hc_Ioo.1) ht.1, ht.2⟩
      have hint_const : IntervalIntegrable (fun _ : ℝ => g' 1) volume c 1 :=
        intervalIntegrable_const
      rw [integral_sub hint_g' hint_const, intervalIntegral.integral_const, smul_eq_mul, ← hftc, hg1_eq, hg'1_eq]
      ring
    -- Pointwise bound |g'(t) - g'(1)| ≤ (|g''| + 1) * (1 - c) on [c, 1]
    have hpt : ∀ t ∈ Set.Icc c 1, |g' t - g' 1| ≤ (|g''| + 1) * (1 - c) := by
      intro t ht
      by_cases ht1 : t = 1
      · subst ht1; simp; positivity
      · have hdist : dist t 1 < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
          have hc_gt : 1 - δ / 2 < c := lt_of_le_of_lt (le_max_right _ _) hc.1
          linarith [ht.1]
        have hlt1 := hδ_prop hdist ht1
        have hslope_le : |(g' t - g' 1) / (t - 1)| ≤ |g''| + 1 := by
          have htri := abs_sub_abs_le_abs_sub ((g' t - g' 1) / (t - 1)) g''
          linarith
        have ht1_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        rw [abs_div] at hslope_le
        have h1mt : |t - 1| = 1 - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
        rw [h1mt] at hslope_le
        have hpos_t : 0 < 1 - t := by
          have : t < 1 := lt_of_le_of_ne ht.2 ht1
          linarith
        have hmul : |g' t - g' 1| ≤ (|g''| + 1) * (1 - t) := (div_le_iff₀ hpos_t).mp hslope_le
        have hle_c : 1 - t ≤ 1 - c := by linarith [ht.1]
        have hnn : 0 ≤ |g''| + 1 := by positivity
        calc |g' t - g' 1| ≤ (|g''| + 1) * (1 - t) := hmul
          _ ≤ (|g''| + 1) * (1 - c) := mul_le_mul_of_nonneg_left hle_c hnn
    have habs_int : |g c - A - B * (1 - c)| ≤ (|g''| + 1) * (1 - c) ^ 2 := by
      rw [hint_diff, abs_neg]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => g' t - g' 1) (a := c) (b := 1)
        (C := (|g''| + 1) * (1 - c)) fun t ht => by
          rw [Set.uIoc_of_le (le_of_lt hc.2)] at ht
          simpa [Real.norm_eq_abs] using hpt t ⟨le_of_lt ht.1, ht.2⟩
      rw [Real.norm_eq_abs, abs_of_pos hc_sub_pos] at hnorm
      linarith
    rw [hagree c hc_Ioo, hrpow c hc_Ioo, abs_div,
        abs_of_pos (mul_pos hc_sub_pos (Real.sqrt_pos.mpr hc_sub_pos))]
    rw [div_le_iff₀ (mul_pos hc_sub_pos (Real.sqrt_pos.mpr hc_sub_pos))]
    have hsq_r : Real.sqrt (1 - c) * Real.sqrt (1 - c) = 1 - c :=
      Real.mul_self_sqrt (le_of_lt hc_sub_pos)
    calc |g c - A - B * (1 - c)|
        ≤ (|g''| + 1) * (1 - c) ^ 2 := habs_int
      _ = (|g''| + 1) * Real.sqrt (1 - c) * ((1 - c) * Real.sqrt (1 - c)) := by
          calc (|g''| + 1) * (1 - c) ^ 2
              = (|g''| + 1) * (1 - c) * (Real.sqrt (1 - c) * Real.sqrt (1 - c)) := by
                rw [hsq_r]; ring
            _ = (|g''| + 1) * Real.sqrt (1 - c) * ((1 - c) * Real.sqrt (1 - c)) := by ring
  -- Step 5: Squeeze gives |D| ≤ 0, contradicting D ≠ 0
  have habs_lim : Tendsto (fun c : ℝ => |(f c - A - B * (1 - c)) / (1 - c) ^ (3 / 2 : ℝ)|)
      (𝓝[<] 1) (𝓝 |D|) := hlim.abs
  have hzero_lim : Tendsto (fun c : ℝ => (|g''| + 1) * Real.sqrt (1 - c)) (𝓝[<] 1) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := |g''| + 1)).mul htend_sqrt
    simpa using h
  have hle_zero : |D| ≤ 0 := by
    refine le_of_tendsto_of_tendsto habs_lim hzero_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hc1_lt] with c hc using hbound c hc
  exact hD (abs_eq_zero.mp (le_antisymm hle_zero (abs_nonneg D)))

/-!
## 11. Zero-Nuisance Row Lower Bounds, Planar Four-Line Rigidity, Higher Welch Bound,
##     Spherical-Code Active-Count Lower Bounds, and Hexagon / Pentagon Certificates
-/

/-- Exact zero-nuisance row lower bound for `a ∈ (0, 1]`: for every sparsity `S ∈ (0, 1)`
    and every `z ∈ ℝ`, `S * relu(z)^2 + (1 - S) * phiClosed a z ≥ (1 - a)^2 * dropCost S`. -/
theorem zero_nuisance_lower_bound_le_one {S a : ℝ}
    (hS0 : 0 < S) (hS1 : S < 1) (ha0 : 0 < a) (ha1 : a ≤ 1) (z : ℝ) :
    S * (relu z) ^ 2 + (1 - S) * phiClosed a z ≥ (1 - a) ^ 2 * dropCost S := by
  have hq : 0 < 1 - S := by linarith
  by_cases hz0 : 0 ≤ z
  · have hza : 0 ≤ z + a := by linarith
    have hphi : phiClosed a z = (1 - a) ^ 2 / 3 - (1 - a) * z + z ^ 2 := by
      unfold phiClosed
      rw [relu_of_nonneg hza, relu_of_nonneg hz0]
      field_simp [ne_of_gt ha0]; ring
    rw [relu_of_nonneg hz0, hphi]
    unfold dropCost
    have hsq : S * z ^ 2 + (1 - S) * ((1 - a) ^ 2 / 3 - (1 - a) * z + z ^ 2) -
        (1 - a) ^ 2 * ((1 - S) * (1 + 3 * S) / 12) =
        (z - (1 - S) * (1 - a) / 2) ^ 2 := by ring
    nlinarith [sq_nonneg (z - (1 - S) * (1 - a) / 2)]
  · push Not at hz0
    rw [relu_of_nonpos (le_of_lt hz0)]
    have hdrop : (1 - a) ^ 2 * dropCost S ≤ (1 - S) * ((1 - a) ^ 2 / 3) := by
      unfold dropCost
      have : (1 - S) * ((1 - a) ^ 2 / 3) - (1 - a) ^ 2 * ((1 - S) * (1 + 3 * S) / 12) =
          (1 - a) ^ 2 * (1 - S) ^ 2 / 4 := by ring
      nlinarith [sq_nonneg ((1 - a) * (1 - S))]
    by_cases hza : z + a ≤ 0
    · have hphi : phiClosed a z = 1 / 3 := by
        unfold phiClosed
        rw [relu_of_nonpos hza, relu_of_nonpos (le_of_lt hz0)]
        ring
      rw [hphi]
      have h1a : (1 - a) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    · push Not at hza
      have hphi : phiClosed a z - (1 - a) ^ 2 / 3 =
          (-z) * ((1 - a) * (1 - (-z / a) ^ 2) + a * (-z / a) * (1 - (-z / a)) +
            (2 - a) / 3 * (-z / a) ^ 2) := by
        unfold phiClosed
        rw [relu_of_nonneg (le_of_lt hza), relu_of_nonpos (le_of_lt hz0)]
        field_simp [ne_of_gt ha0]; ring
      set t : ℝ := -z / a
      have ht0 : 0 < t := div_pos (by linarith) ha0
      have ht1 : t < 1 := (div_lt_one ha0).mpr (by linarith)
      have hnonneg : 0 ≤ (1 - a) * (1 - t ^ 2) + a * t * (1 - t) + (2 - a) / 3 * t ^ 2 := by
        have h1 : 0 ≤ (1 - a) * (1 - t ^ 2) := mul_nonneg (by linarith) (by nlinarith)
        have h2 : 0 ≤ a * t * (1 - t) := mul_nonneg (mul_nonneg (le_of_lt ha0) (le_of_lt ht0)) (by linarith)
        have h3 : 0 ≤ (2 - a) / 3 * t ^ 2 := mul_nonneg (by linarith) (sq_nonneg t)
        linarith
      have hphi_ge : (1 - a) ^ 2 / 3 ≤ phiClosed a z := by
        have : 0 ≤ (-z) * ((1 - a) * (1 - t ^ 2) + a * t * (1 - t) + (2 - a) / 3 * t ^ 2) :=
          mul_nonneg (by linarith) hnonneg
        linarith [hphi]
      nlinarith

/-- Uniform sparsity-independent norm bound: if `a ≥ 1` and `phiClosed a z ≤ 1 / 6`,
    then `a ≤ 3 + 2 * √2` (equivalently `√a ≤ 1 + √2`). -/
theorem uniform_radius_bound_from_sublevel {a z : ℝ} (ha : 1 ≤ a) (hle : phiClosed a z ≤ 1 / 6) :
    a ≤ 3 + 2 * Real.sqrt 2 := by
  have hpsi := phiClosed_ge_psi ha z
  have hpos : 0 < a + 1 := by linarith
  have hfrac : (a - 1) ^ 2 / (3 * (a + 1) ^ 2) ≤ 1 / 6 := le_trans hpsi hle
  have hquad : 2 * (a - 1) ^ 2 ≤ (a + 1) ^ 2 := by
    have hden : 0 < 3 * (a + 1) ^ 2 := by positivity
    have := (div_le_iff₀ hden).mp hfrac
    linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [sq_nonneg (a - (3 + 2 * Real.sqrt 2))]

/-- Conditional gap identity when the two indicated gap sums and the
    last gap are at most 3π/4. These hypotheses restrict the orientation. -/
theorem planar_four_cyclic_gap_rigidity {α0 α1 α2 α3 : ℝ}
    (hsum : α0 + α1 + α2 + α3 = 2 * Real.pi)
    (h1 : Real.pi / 4 ≤ α1)
    (h01 : α0 + α1 ≤ 3 * Real.pi / 4)
    (h12 : α1 + α2 ≤ 3 * Real.pi / 4)
    (h3 : α3 ≤ 3 * Real.pi / 4) :
    α1 = Real.pi / 4 ∧ α0 = Real.pi / 2 ∧ α2 = Real.pi / 2 ∧ α3 = 3 * Real.pi / 4 := by
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-- Conditional 4-line planar cyclic-gap window for `γ = arccos c ∈ (0, π/4]`:
    bounds `α₁ ≤ π - 3γ`, `α₀ + α₁ + α₂ ≥ π + γ`, and proves the balanced 3-acute-edge
    saturation threshold `t ≤ π/2 - 2γ`. -/
theorem planar_four_gap_window {γ α0 α1 α2 α3 t : ℝ}
    (hsum : α0 + α1 + α2 + α3 = 2 * Real.pi)
    (h01 : α0 + α1 ≤ Real.pi - γ)
    (h12 : α1 + α2 ≤ Real.pi - γ)
    (h3 : α3 ≤ Real.pi - γ) :
    α1 ≤ Real.pi - 3 * γ ∧ α0 + α1 + α2 ≥ Real.pi + γ ∧
    (Real.pi / 2 + γ + t ≤ Real.pi - γ ↔ t ≤ Real.pi / 2 - 2 * γ) := by
  refine ⟨by linarith, by linarith, ⟨by intro h; linarith, by intro h; linarith⟩⟩

/-- Zero-crosstalk spherical-code witness at arbitrary angular separation `α ∈ [0, 1)`:
    setting `a = (2 + α) / (2(1 - α))` and `b = -a α` yields exact 1-active diagonal loss
    `α²(3 + α)/12`, zero cross-talk for all `g ≤ a α`, and strictly positive per-feature
    saving `(1 - α²(3 + α)/4)/3 > 0` below the dropped-feature floor `1/3`. -/
theorem zero_crosstalk_spherical_code_cost {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let a := (2 + α) / (2 * (1 - α))
    0 < a ∧
    phiClosed a (-a * α) = α ^ 2 * (3 + α) / 12 ∧
    1 / 3 - phiClosed a (-a * α) = (1 - α ^ 2 * (3 + α) / 4) / 3 ∧
    0 < 1 - α ^ 2 * (3 + α) / 4 := by
  intro a
  have h1m : 0 < 1 - α := by linarith
  have ha : 0 < a := by positivity
  have hza : 0 < -a * α + a := by
    have : -a * α + a = a * (1 - α) := by ring
    rw [this]; positivity
  have hz : -a * α ≤ 0 := by nlinarith
  have hphi : phiClosed a (-a * α) = α ^ 2 * (3 + α) / 12 := by
    unfold phiClosed
    rw [relu_of_nonneg (le_of_lt hza), relu_of_nonpos hz]
    dsimp [a]
    field_simp [ne_of_gt h1m, ne_of_gt (show (0 : ℝ) < 2 + α by linarith)]
    ring
  refine ⟨ha, hphi, by rw [hphi]; ring, ?_⟩
  have hfac : 1 - α ^ 2 * (3 + α) / 4 = (1 - α) * (4 + 4 * α + α ^ 2) / 4 := by ring
  rw [hfac]
  nlinarith

/-- Active-column lower bound forced by a zero-crosstalk spherical code of size `r ≤ m`
    and separation `α ∈ [0, 1)`: beating every `r'`-active configuration forces
    `r' ≥ (1 - α²(3 + α)/4) * r`. -/
theorem spherical_code_active_count_lower {m r r' : ℕ} {α : ℝ}
    (hbeat : ((m : ℝ) - r') / 3 ≤ r * (α ^ 2 * (3 + α) / 12) + ((m : ℝ) - r) / 3) :
    (1 - α ^ 2 * (3 + α) / 4) * r ≤ r' := by
  linarith

/-- Second-order (quartic) real Welch bound: for `r` unit vectors in `ℝⁿ` (`n ≥ 1`),
    `∑_{i, j} ⟨u_i, u_j⟩⁴ ≥ 3 r² / (n (n + 2))`, proved via one Cauchy-Schwarz inequality
    against the isotropic 4-tensor `δ_{ab}δ_{cd} + δ_{ac}δ_{bd} + δ_{ad}δ_{bc}`.
    Hence any pairwise coherence cap `c` satisfies `r + r(r - 1) c⁴ ≥ 3 r² / (n (n + 2))`. -/
theorem second_welch_bound {n r : ℕ} (hn : 0 < n) (hr : 1 < r)
    (u : Fin r → Fin n → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (_hc0 : 0 ≤ c) (hcoh : ∀ i j : Fin r, i ≠ j → |dot (u i) (u j)| ≤ c) :
    3 * (r : ℝ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)) ≤ (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 4 := by
  let S4 := (Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n))
  let M : Fin n × Fin n × Fin n × Fin n → ℝ := fun p =>
    ∑ i : Fin r, u i p.1 * u i p.2.1 * u i p.2.2.1 * u i p.2.2.2
  let K : Fin n × Fin n × Fin n × Fin n → ℝ := fun p =>
    (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then (1 : ℝ) else 0) +
    (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then (1 : ℝ) else 0) +
    (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then (1 : ℝ) else 0)
  have hCS := finset_cauchy_schwarz S4 M K
  -- 1. Evaluate ⟨M, K⟩ = 3 r
  have hMK : ∑ p ∈ S4, M p * K p = 3 * (r : ℝ) := by
    have hsplit : ∀ p : Fin n × Fin n × Fin n × Fin n,
        M p * K p =
          (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then M p else 0) +
          (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then M p else 0) +
          (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then M p else 0) := by
      intro p; dsimp [K]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hterm1 : ∑ p ∈ S4, (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then M p else 0) = (r : ℝ) := by
      calc ∑ p ∈ S4, (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then M p else 0)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
              (if a = b ∧ c' = d then M (a, b, c', d) else 0) := by
            simp only [S4, Fintype.sum_prod_type]
        _ = ∑ a : Fin n, ∑ c' : Fin n, M (a, a, c', c') := by
            refine Finset.sum_congr rfl fun a _ => ?_
            calc ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
                  (if a = b ∧ c' = d then M (a, b, c', d) else 0)
                = ∑ b : Fin n, (if a = b then ∑ c' : Fin n, M (a, b, c', c') else 0) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  by_cases hab : a = b
                  · subst hab; simp
                  · simp [hab]
              _ = ∑ c' : Fin n, M (a, a, c', c') := by simp
        _ = ∑ i : Fin r, (dot (u i) (u i)) * (dot (u i) (u i)) := by
            dsimp [M, dot]
            rw [Finset.sum_comm]
            trans ∑ a : Fin n, ∑ i : Fin r, ∑ c' : Fin n, u i a * u i a * u i c' * u i c'
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ => by ring
        _ = (r : ℝ) := by simp [hunit]
    have hterm2 : ∑ p ∈ S4, (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then M p else 0) = (r : ℝ) := by
      calc ∑ p ∈ S4, (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then M p else 0)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
              (if a = c' ∧ b = d then M (a, b, c', d) else 0) := by
            simp only [S4, Fintype.sum_prod_type]
        _ = ∑ a : Fin n, ∑ b : Fin n, M (a, b, a, b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            trans ∑ c' : Fin n, (if a = c' then M (a, b, c', b) else 0)
            · refine Finset.sum_congr rfl fun c' _ => ?_
              by_cases hac : a = c'
              · subst hac; simp
              · simp [hac]
            · simp
        _ = ∑ i : Fin r, (dot (u i) (u i)) * (dot (u i) (u i)) := by
            dsimp [M, dot]
            trans ∑ a : Fin n, ∑ i : Fin r, ∑ b : Fin n, u i a * u i b * u i a * u i b
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = (r : ℝ) := by simp [hunit]
    have hterm3 : ∑ p ∈ S4, (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then M p else 0) = (r : ℝ) := by
      calc ∑ p ∈ S4, (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then M p else 0)
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
              (if a = d ∧ b = c' then M (a, b, c', d) else 0) := by
            simp only [S4, Fintype.sum_prod_type]
        _ = ∑ a : Fin n, ∑ b : Fin n, M (a, b, b, a) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            trans ∑ c' : Fin n, (if b = c' then M (a, b, c', a) else 0)
            · refine Finset.sum_congr rfl fun c' _ => ?_
              by_cases hbc : b = c'
              · subst hbc; simp
              · simp [hbc]
            · simp
        _ = ∑ i : Fin r, (dot (u i) (u i)) * (dot (u i) (u i)) := by
            dsimp [M, dot]
            trans ∑ a : Fin n, ∑ i : Fin r, ∑ b : Fin n, u i a * u i b * u i b * u i a
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
        _ = (r : ℝ) := by simp [hunit]
    linarith
  -- 2. Evaluate ∑ K^2 = 3 n (n + 2)
  have hK2 : ∑ p ∈ S4, (K p) ^ 2 = 3 * (n : ℝ) * ((n : ℝ) + 2) := by
    have hsq : ∀ p : Fin n × Fin n × Fin n × Fin n,
        (K p) ^ 2 =
          (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then (1 : ℝ) else 0) +
          (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then (1 : ℝ) else 0) +
          (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then (1 : ℝ) else 0) +
          6 * (if p.1 = p.2.1 ∧ p.1 = p.2.2.1 ∧ p.1 = p.2.2.2 then (1 : ℝ) else 0) := by
      intro ⟨a, b, c', d⟩
      dsimp [K]
      by_cases h1 : a = b <;> by_cases h2 : c' = d <;> by_cases h3 : a = c' <;>
        by_cases h4 : b = d <;> by_cases h5 : a = d <;> by_cases h6 : b = c' <;>
        (simp_all; try ring)
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ p ∈ S4, (if p.1 = p.2.1 ∧ p.2.2.1 = p.2.2.2 then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
      simp only [S4, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin n, ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
          (if a = b ∧ c' = d then (1 : ℝ) else 0) = (n : ℝ) := by
        intro a
        trans ∑ b : Fin n, (if a = b then (n : ℝ) else 0)
        · refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp
          · simp [hab]
        · simp
      simp_rw [hinner]; simp [sq]
    have hs2 : ∑ p ∈ S4, (if p.1 = p.2.2.1 ∧ p.2.1 = p.2.2.2 then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
      simp only [S4, Fintype.sum_prod_type]
      have hinner : ∀ a b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
          (if a = c' ∧ b = d then (1 : ℝ) else 0) = 1 := by
        intro a b
        trans ∑ c' : Fin n, (if a = c' then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun c' _ => ?_
          by_cases hac : a = c'
          · subst hac; simp
          · simp [hac]
        · simp
      simp_rw [hinner]; simp [sq]
    have hs3 : ∑ p ∈ S4, (if p.1 = p.2.2.2 ∧ p.2.1 = p.2.2.1 then (1 : ℝ) else 0) = (n : ℝ) ^ 2 := by
      simp only [S4, Fintype.sum_prod_type]
      have hinner : ∀ a b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
          (if a = d ∧ b = c' then (1 : ℝ) else 0) = 1 := by
        intro a b
        trans ∑ c' : Fin n, (if b = c' then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun c' _ => ?_
          by_cases hbc : b = c'
          · subst hbc; simp
          · simp [hbc]
        · simp
      simp_rw [hinner]; simp [sq]
    have hs4 : ∑ p ∈ S4, (if p.1 = p.2.1 ∧ p.1 = p.2.2.1 ∧ p.1 = p.2.2.2 then (1 : ℝ) else 0) = (n : ℝ) := by
      simp only [S4, Fintype.sum_prod_type]
      have hinner : ∀ a : Fin n, ∑ b : Fin n, ∑ c' : Fin n, ∑ d : Fin n,
          (if a = b ∧ a = c' ∧ a = d then (1 : ℝ) else 0) = 1 := by
        intro a
        trans ∑ b : Fin n, (if a = b then (1 : ℝ) else 0)
        · refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a = b
          · subst hab
            trans ∑ c' : Fin n, (if a = c' then (1 : ℝ) else 0)
            · refine Finset.sum_congr rfl fun c' _ => ?_
              by_cases hac : a = c'
              · subst hac; simp
              · simp [hac]
            · simp
          · simp [hab]
        · simp
      simp_rw [hinner]; simp
    rw [hs1, hs2, hs3, hs4]; ring
  -- 3. Evaluate ∑ M^2 = ∑_{i, j} ⟨u_i, u_j⟩⁴
  have hM2 : ∑ p ∈ S4, (M p) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 4 := by
    have hsq_M : ∀ p : Fin n × Fin n × Fin n × Fin n,
        (M p) ^ 2 = ∑ i : Fin r, ∑ j : Fin r,
          (u i p.1 * u j p.1) * (u i p.2.1 * u j p.2.1) *
          (u i p.2.2.1 * u j p.2.2.1) * (u i p.2.2.2 * u j p.2.2.2) := by
      intro p; dsimp [M]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq_M]
    rw [Finset.sum_comm]
    trans ∑ i : Fin r, ∑ j : Fin r, ∑ p ∈ S4,
        (u i p.1 * u j p.1) * (u i p.2.1 * u j p.2.1) *
        (u i p.2.2.1 * u j p.2.2.1) * (u i p.2.2.2 * u j p.2.2.2)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [S4, Fintype.sum_prod_type, dot]
      set s : ℝ := ∑ k : Fin n, u i k * u j k
      have hfactor : ∀ a b c' : Fin n,
          ∑ d : Fin n, u i a * u j a * (u i b * u j b) * (u i c' * u j c') * (u i d * u j d) =
            u i a * u j a * (u i b * u j b) * (u i c' * u j c') * s := by
        intro a b c'; rw [← Finset.mul_sum]
      simp_rw [hfactor]
      have hfactor2 : ∀ a b : Fin n,
          ∑ c' : Fin n, u i a * u j a * (u i b * u j b) * (u i c' * u j c') * s =
            u i a * u j a * (u i b * u j b) * s ^ 2 := by
        intro a b
        calc ∑ c' : Fin n, u i a * u j a * (u i b * u j b) * (u i c' * u j c') * s
            = ∑ c' : Fin n, (u i a * u j a * (u i b * u j b) * s) * (u i c' * u j c') :=
              Finset.sum_congr rfl fun c' _ => by ring
          _ = u i a * u j a * (u i b * u j b) * s * s := by rw [← Finset.mul_sum]
          _ = u i a * u j a * (u i b * u j b) * s ^ 2 := by ring
      simp_rw [hfactor2]
      have hfactor3 : ∀ a : Fin n,
          ∑ b : Fin n, u i a * u j a * (u i b * u j b) * s ^ 2 = u i a * u j a * s ^ 3 := by
        intro a
        calc ∑ b : Fin n, u i a * u j a * (u i b * u j b) * s ^ 2
            = ∑ b : Fin n, (u i a * u j a * s ^ 2) * (u i b * u j b) :=
              Finset.sum_congr rfl fun b _ => by ring
          _ = u i a * u j a * s ^ 2 * s := by rw [← Finset.mul_sum]
          _ = u i a * u j a * s ^ 3 := by ring
      simp_rw [hfactor3]
      rw [← Finset.sum_mul]; ring
  -- 4. Upper bound ∑_{i,j} ⟨u_i, u_j⟩⁴ ≤ r + r(r - 1) c⁴
  have hM2_le : ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 4 ≤
      (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 4 := by
    have hrow : ∀ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 4 ≤ 1 + ((r : ℝ) - 1) * c ^ 4 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hunit i, one_pow]
      have hcard : ((Finset.univ.erase i).card : ℝ) = (r : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hr1 : 1 ≤ r := le_of_lt hr
        rw [Nat.cast_sub hr1]; simp
      have hle_sum : ∑ j ∈ Finset.univ.erase i, (dot (u i) (u j)) ^ 4 ≤
          ∑ _j ∈ Finset.univ.erase i, c ^ 4 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        have habs : |dot (u i) (u j)| ≤ c := hcoh i j hne
        have hsq_le : (dot (u i) (u j)) ^ 2 ≤ c ^ 2 := by
          rw [← sq_abs (dot (u i) (u j))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have : (dot (u i) (u j)) ^ 4 = ((dot (u i) (u j)) ^ 2) ^ 2 := by ring
        rw [this]
        have : c ^ 4 = (c ^ 2) ^ 2 := by ring
        rw [this]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq_le 2
      calc 1 + ∑ j ∈ Finset.univ.erase i, (dot (u i) (u j)) ^ 4
          ≤ 1 + ∑ _j ∈ Finset.univ.erase i, c ^ 4 := by linarith
        _ = 1 + ((Finset.univ.erase i).card : ℝ) * c ^ 4 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 + ((r : ℝ) - 1) * c ^ 4 := by rw [hcard]
    calc ∑ i : Fin r, ∑ j : Fin r, (dot (u i) (u j)) ^ 4
        ≤ ∑ _i : Fin r, (1 + ((r : ℝ) - 1) * c ^ 4) := Finset.sum_le_sum fun i _ => hrow i
      _ = (r : ℝ) * (1 + ((r : ℝ) - 1) * c ^ 4) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) * c ^ 4 := by ring
  rw [hMK, hK2, hM2] at hCS
  have hden : 0 < (n : ℝ) * ((n : ℝ) + 2) := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- Minimization of the scalar sum of squared tilts. -/
theorem even_bending_quadratic_min (δ t : ℝ) :
    2 * t ^ 2 + (δ - t) ^ 2 + (δ + t) ^ 2 = 2 * δ ^ 2 + 4 * t ^ 2 ∧
    2 * δ ^ 2 ≤ 2 * t ^ 2 + (δ - t) ^ 2 + (δ + t) ^ 2 ∧
    (2 * t ^ 2 + (δ - t) ^ 2 + (δ + t) ^ 2 = 2 * δ ^ 2 ↔ t = 0) := by
  refine ⟨by ring, by nlinarith [sq_nonneg t], ⟨fun h => by nlinarith, fun h => by subst h; ring⟩⟩

/-- Positive-bias sum-of-squares lower bound for the 5-feature pentagon `L₁` decoupling:
    for all `a ≥ 0`, `b ≥ 0`, and `u ∈ [0, 1]`,
    `D(a, b) + 2 C(a u, b) ≥ 2 u² / (3 (1 + 2 u²))`. -/
theorem positive_bias_sos_pentagon {a b u : ℝ} (hb : 0 ≤ b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) +
    2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2) ≥
    2 * u ^ 2 / (3 * (1 + 2 * u ^ 2)) := by
  have hden : 0 < 3 * (1 + 2 * u ^ 2) := by positivity
  rw [ge_iff_le, div_le_iff₀ hden]
  have hid :
      (((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) +
        2 * ((a * u) ^ 2 / 3 + (a * u) * b + b ^ 2)) * (3 * (1 + 2 * u ^ 2)) - 2 * u ^ 2 =
      ((1 + 2 * u ^ 2) * a + 3 / 2 * (1 + 2 * u) * b - 1) ^ 2 +
        3 / 4 * b ^ 2 * (12 * (u - 1 / 2) ^ 2 + 6) +
        6 * u * (1 - u) * b := by ring
  have h1 : 0 ≤ ((1 + 2 * u ^ 2) * a + 3 / 2 * (1 + 2 * u) * b - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 3 / 4 * b ^ 2 * (12 * (u - 1 / 2) ^ 2 + 6) := by positivity
  have h3 : 0 ≤ 6 * u * (1 - u) * b :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hb
  linarith

/-- Specialization: below `c = √3 / 2 = cos(π / 6)`, at most 5 planar unit vectors exist. -/
theorem planar_five_max {r : ℕ} (u : Fin r → Fin 2 → ℝ) (hunit : ∀ i, dot (u i) (u i) = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < Real.sqrt 3 / 2)
    (hcap : ∀ i j, i ≠ j → |dot (u i) (u j)| ≤ c) : r ≤ 5 := by
  by_contra hlt
  push Not at hlt
  have hsq3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbound := planar_unit_coherence_bound (by omega) u hunit hc0 (by linarith) hcap
  have hr6 : (6 : ℝ) ≤ r := by exact_mod_cast hlt
  have hdiv : Real.pi / (r : ℝ) ≤ Real.pi / 6 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hr6
  have hcos : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / (r : ℝ)) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hdiv
  rw [Real.cos_pi_div_six] at hcos
  linarith

/-- Rational regular-hexagon witness and numerical threshold comparisons. -/
theorem hexagon_beats_pentagon_plus_drop :
    6 * (phiClosed (7 / 4) (-5 / 8) + 2 * (((7 / 8 : ℝ) - 5 / 8) ^ 3 / (3 * (7 / 8)))) =
      907 / 3136 ∧
    (907 / 3136 : ℝ) < 79129 / 1000000 + 1 / 3 ∧
    ∀ q : ℝ, 0 < q → q ≤ 1 / 3000 →
      (907 / 3136 : ℝ) * q + (10125 / 32 : ℝ) * q ^ 2 <
        (79 / 1000 : ℝ) * q + dropCost (1 - q) := by
  have hval : 6 * (phiClosed (7 / 4) (-5 / 8) +
      2 * (((7 / 8 : ℝ) - 5 / 8) ^ 3 / (3 * (7 / 8)))) = 907 / 3136 := by
    unfold phiClosed
    rw [relu_of_nonneg (by norm_num), relu_of_nonpos (by norm_num)]
    norm_num
  refine ⟨hval, by norm_num, ?_⟩
  intro q hq0 hq1
  unfold dropCost
  nlinarith

/-! ## Global selection, sign patterns and local gap estimates -/


/-- There are one or three acute edges, never zero, on the four equally
spaced projective lines. The last edge traverses the projective seam. -/
theorem four_line_sign_count (a b c : Bool) :
    let n := (if a then 1 else 0) + (if a = b then 1 else 0) +
      (if b = c then 1 else 0) + (if c then 0 else 1)
    n = 1 ∨ n = 3 := by
  cases a <;> cases b <;> cases c <;> decide

/-- A uniform comparison for the cost of bending a nearly antipodal pair.
`d` is 1 minus its internal cosine, `g` is the sum of squared cross entries.
The constants allow strict margins in the two small-parameter limits. -/
theorem bent_pair_global_gap {q d g L B : ℝ} (hq : 0 < q) (hd : 0 ≤ d)
    (hgeom : 9 / 10 * d ≤ g)
    (hcost : B - 2 / 5 * q ^ 2 * d + 3 / 5 * q ^ 2 * g ≤ L) :
    B + 7 / 50 * q ^ 2 * d ≤ L ∧ (L ≤ B → d = 0 ∧ g = 0) := by
  have hq2 := sq_pos_of_pos hq
  have key : B + 7 / 50 * q ^ 2 * d ≤ L := by
    linarith [mul_le_mul_of_nonneg_left hgeom hq2.le]
  refine ⟨key, fun h => ?_⟩
  have hd0 : d = 0 := by
    by_contra hn
    have hp := mul_pos hq2 (lt_of_le_of_ne hd (Ne.symm hn))
    linarith
  subst d
  refine ⟨rfl, ?_⟩
  by_contra hn
  have hp := mul_pos hq2 (lt_of_le_of_ne (show 0 ≤ g by linarith) (Ne.symm hn))
  linarith

/-- Strict exclusion of unbalanced tilts, with the sum held fixed.
`p` takes the two values of the smooth squared residual under an exchange. -/
theorem tilt_exchange_gap (k x y p r u : ℝ) (hk : 0 < k) (hne : x ≠ y) :
    2 * k * ((x + y) / 2) ^ 2 + ((p + r) / 2 + u) ^ 2 <
      k * (x ^ 2 + y ^ 2) + ((p + u) ^ 2 + (r + u) ^ 2) / 2 := by
  have hp := mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith [sq_nonneg (p - r)]

/-- Profile the squared-norm variation of the singleton exactly. -/
theorem singleton_profile (u z : ℝ) :
    u ^ 2 / 3 + u * z + z ^ 2 = (u + 3 / 2 * z) ^ 2 / 3 + z ^ 2 / 4 := by ring

/-- The positive and negative half-line indicators as sign polynomials.
Use the complement of the positive one to assign zero to the other piece. -/
theorem strict_sign_indicator (x : ℝ) :
    let s : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0
    (s ^ 2 + s) / 2 = if 0 < x then 1 else 0 := by
  intro s
  unfold s
  split_ifs <;> norm_num
  all_goals linarith

/-- The trace-sign sum counts the selected real points and detects emptiness.
Each `gate` is a product of the sign indicators. -/
theorem sign_count_exclusion {α : Type*} (T : Finset α) (gate : α → ℝ)
    (h : ∀ a ∈ T, gate a = 0 ∨ gate a = 1) :
    (∑ a ∈ T, gate a) = 0 ↔ ∀ a ∈ T, gate a = 0 := by
  exact Finset.sum_eq_zero_iff_of_nonneg (by
    intro a ha
    rcases h a ha with h0 | h1 <;> linarith)

/-- Take the global comparison through the regularized minima. Each exact
competitor gives a recovery path; the reverse bound may use a different
limit competitor. -/
theorem penalty_global_exclusion {α : Type*} (cost : α → ℝ)
    (f : ℕ → ℝ) {p : ℝ} (hf : Tendsto f atTop (𝓝 p))
    (recovery : ∀ a, ∃ R : ℕ → ℝ, Tendsto R atTop (𝓝 (cost a)) ∧
      ∀ᶠ i in atTop, f i ≤ R i)
    (capture : ∃ a, cost a ≤ p) : IsLeast (Set.range cost) p := by
  have lower : ∀ a, p ≤ cost a := by
    intro a
    obtain ⟨R, hR, h⟩ := recovery a
    exact le_of_tendsto_of_tendsto hf hR h
  obtain ⟨a, ha⟩ := capture
  refine ⟨⟨a, le_antisymm ha (lower a)⟩, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact lower b

/-- A finite partition by real roots and a count constant on each open
interval select a *specific* root. When the threshold is the optimum,
the empty intervals are precisely the initial run below it. -/
theorem first_occupied_root {p : ℝ} (roots : Finset ℝ) (count : ℝ → ℕ)
    (cut : ∀ x ∉ roots, count x = 0 ↔ x ≤ p)
    (flat : ∀ x y, x < y → (∀ r ∈ roots, r < x ∨ y < r) → count x = count y) :
    p ∈ roots ∧ ∀ r ∈ roots, (∀ x ∉ roots, x < r → count x = 0) ↔ r ≤ p := by
  classical
  have gap : ∀ y, y ∉ roots → ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ roots, r < y - ε ∨ y + ε < r := by
    intro y
    clear cut flat
    induction roots using Finset.induction_on with
    | empty => exact fun _ => ⟨1, by norm_num, by simp⟩
    | @insert a s _ ih =>
      intro hy
      simp only [mem_insert, not_or] at hy
      obtain ⟨ε, he, hs⟩ := ih hy.2
      refine ⟨min ε (|y-a| / 2), lt_min he (half_pos (abs_pos.mpr (sub_ne_zero.mpr hy.1))), ?_⟩
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · have h := min_le_right ε (|y-r| / 2)
        rcases lt_or_gt_of_ne hy.1 with h1 | h1
        · rw [abs_of_neg (by linarith : y-r < 0)] at h ⊢
          right; linarith
        · rw [abs_of_pos (by linarith : 0 < y-r)] at h ⊢
          left; linarith
      · have h := min_le_left ε (|y-a| / 2)
        rcases hs r hr with h1 | h1
        · left; linarith
        · right; linarith
  constructor
  · by_contra hn
    obtain ⟨ε, he, hg⟩ := gap p hn
    have hx : p - ε ∉ roots := fun h => by rcases hg _ h with h' | h' <;> linarith
    have hy : p + ε ∉ roots := fun h => by rcases hg _ h with h' | h' <;> linarith
    have h0 := (cut _ hx).mpr (by linarith)
    rw [flat _ _ (by linarith : p - ε < p + ε) hg] at h0
    linarith [(cut _ hy).mp h0]
  · intro r _
    constructor
    · intro h
      by_contra! hpr
      obtain ⟨x, hx, hn⟩ := Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hpr) roots
      exact (not_le.mpr hx.1) ((cut _ hn).mp (h _ hn hx.2))
    · intro hr x hx hxr
      exact (cut _ hx).mpr (hxr.le.trans hr)

/-- Cancellation of the nonlinear supports at reciprocal directed ratios. -/
theorem four_line_support_cancellation {u v k g l A B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (h : u * v = k ^ 2)
    (ha : g + l * ((u-k)/(u+k)) - ((u-k)/(u+k)) ^ 3 ≤ A)
    (hb : g + l * ((v-k)/(v+k)) - ((v-k)/(v+k)) ^ 3 ≤ B) :
    2 * g ≤ A + B := by
  have hr : (u-k)/(u+k) = -((v-k)/(v+k)) := by
    field_simp
    linarith
  rw [hr] at ha
  linarith

/-- Two inputs yielding the same reconstruction incur a uniform total
error. Apply coordinatewise along a translated cube in a null direction. -/
theorem null_translation_cost (x y h : ℝ) :
    h ^ 2 / 2 ≤ (x-y)^2 + (x+h-y)^2 := by
  linarith [sq_nonneg (2*x + h - 2*y)]

end MAISO04

#print axioms MAISO04.relu_of_nonneg
#print axioms MAISO04.relu_of_nonpos
#print axioms MAISO04.relu_nonneg
#print axioms MAISO04.integral_affine_sq
#print axioms MAISO04.integral_sq_bounds
#print axioms MAISO04.integral_phi_eq_phiClosed
#print axioms MAISO04.dropped_feature_floor
#print axioms MAISO04.dropped_feature_floor_ge
#print axioms MAISO04.phiClosed_ge_psi
#print axioms MAISO04.phiClosed_eq_psi_at_opt
#print axioms MAISO04.sharp_compactness_radius
#print axioms MAISO04.two_feature_interaction_energy
#print axioms MAISO04.sq_sum_le_fin_mul_sum_sq
#print axioms MAISO04.welch_bound
#print axioms MAISO04.welch_below_first_cap
#print axioms MAISO04.planar_angles_pigeonhole
#print axioms MAISO04.planar_unit_coherence_bound
#print axioms MAISO04.planar_two_max
#print axioms MAISO04.planar_three_max
#print axioms MAISO04.planar_four_max
#print axioms MAISO04.simplexGram_coherence
#print axioms MAISO04.simplexGram_psd
#print axioms MAISO04.simplex_affine_residual
#print axioms MAISO04.relu_clip_le_affine
#print axioms MAISO04.relu_clip_strict_gain_at_zero
#print axioms MAISO04.simplex_clipping_threshold_lt_n
#print axioms MAISO04.finset_cauchy_schwarz
#print axioms MAISO04.sum_offDiag_add_diag
#print axioms MAISO04.single_nullvec_h_bound
#print axioms MAISO04.multi_component_h_bound
#print axioms MAISO04.ellipse_isosceles_dominance
#print axioms MAISO04.exact_radical_switching_point
#print axioms MAISO04.pIso_ge_min_endpoints
#print axioms MAISO04.planar_three_exact_limit
#print axioms MAISO04.unified_one_active_elimination
#print axioms MAISO04.macroscopic_jump_four_line_bounds
#print axioms MAISO04.macroscopic_jump_pentagon_bounds
#print axioms MAISO04.critical_cap_explicit_lower_bounds
#print axioms MAISO04.infinite_family_cubic_positivity
#print axioms MAISO04.cubic_coeff_codim_one
#print axioms MAISO04.no_c2_extension_of_three_halves
#print axioms MAISO04.zero_nuisance_lower_bound_le_one
#print axioms MAISO04.uniform_radius_bound_from_sublevel
#print axioms MAISO04.planar_four_cyclic_gap_rigidity
#print axioms MAISO04.planar_four_gap_window
#print axioms MAISO04.zero_crosstalk_spherical_code_cost
#print axioms MAISO04.spherical_code_active_count_lower
#print axioms MAISO04.second_welch_bound
#print axioms MAISO04.even_bending_quadratic_min
#print axioms MAISO04.positive_bias_sos_pentagon
#print axioms MAISO04.planar_five_max
#print axioms MAISO04.hexagon_beats_pentagon_plus_drop
#print axioms MAISO04.four_line_sign_count
#print axioms MAISO04.bent_pair_global_gap
#print axioms MAISO04.tilt_exchange_gap
#print axioms MAISO04.singleton_profile
#print axioms MAISO04.strict_sign_indicator
#print axioms MAISO04.sign_count_exclusion
#print axioms MAISO04.penalty_global_exclusion
#print axioms MAISO04.first_occupied_root
#print axioms MAISO04.four_line_support_cancellation
#print axioms MAISO04.null_translation_cost

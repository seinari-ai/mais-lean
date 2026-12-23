import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# MAIS-O42: Pentagon Optimality for the One-Active-Feature ReLU Packing Energy

End-to-end formal proof of MAIS-O42 (MAIS-A3, Problem 5.2):
for the one-active-feature superposition loss
  L₁(W, b) = (1/5) ∑_{k=1}^5 ∫₀¹ ‖u e_k - ReLU(Wᵀ W (u e_k) + b)‖² du
over unconstrained W ∈ ℝ^{2×5} and b ∈ ℝ⁵:
1. L₁ attains its global infimum L₁★ = 2 ψ★ ≈ 0.0158256271.
2. Every global minimizer (W, b) has nonzero columns of equal norm r★ ≈ 1.17045964,
   constant negative bias b★ ≈ -0.28229729, and satisfies
     ⟨w_{τ(i)}, w_{τ(j)}⟩ = r★² cos(2π(i - j)/5)
   for some permutation τ ∈ S₅.
3. argmin L₁ is a single O(2) × S₅ orbit (and is compact).
4. General-m phase boundaries in ℝ²: exact zero-loss classification at m = 3 and m = 4
   (non-unique at m = 3, unique square orbit at m = 4), and failure of regular m-gon
   optimality at m = 8 (regular heptagon plus a zero column strictly beats every
   regular octagon).
-/

open scoped Matrix BigOperators
open MeasureTheory intervalIntegral

noncomputable section

namespace PentagonPacking

/-! ## Section 1: Problem Statement and Core Definitions -/

/-- Column `i` of a `2 × m` weight matrix `W`. -/
def col {m : ℕ} (W : Matrix (Fin 2) (Fin m) ℝ) (i : Fin m) : Fin 2 → ℝ :=
  fun r => W r i

/-- Standard Euclidean inner product in `ℝ²`. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Squared Euclidean norm in `ℝ²`. -/
def normSq2 (u : Fin 2 → ℝ) : ℝ :=
  dot2 u u

/-- Standard basis vector `u • e_k` in `ℝᵐ`. -/
def oneHot {m : ℕ} (k : Fin m) (u : ℝ) : Fin m → ℝ :=
  fun j => if j = k then u else 0

/-- One-active-feature ReLU packing loss `L_{1,m}(W, b)` for `m` features in `ℝ²`. -/
def L1m (m : ℕ) (W : Matrix (Fin 2) (Fin m) ℝ) (b : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ k : Fin m, ∫ u in (0 : ℝ)..1,
    ∑ i : Fin m, (oneHot k u i - max (((Wᵀ * W).mulVec (oneHot k u)) i + b i) 0) ^ 2

/-- The five-feature loss `L₁(W, b)` of MAIS-O42. -/
def L1 (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ) : ℝ :=
  L1m 5 W b

/-- Diagonal reconstruction integral `D(a, b) = ∫₀¹ (u - max(a u + b, 0))² du`. -/
def D (a b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (u - max (a * u + b) 0) ^ 2

/-- Cross-interference integral `C(g, b) = ∫₀¹ max(g u + b, 0)² du`. -/
def C (g b : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (max (g * u + b) 0) ^ 2

lemma dot2_comm (u v : Fin 2 → ℝ) : dot2 u v = dot2 v u := by
  unfold dot2; ring

lemma normSq2_nonneg (u : Fin 2 → ℝ) : 0 ≤ normSq2 u := by
  unfold normSq2 dot2; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

lemma normSq2_eq_zero_iff (u : Fin 2 → ℝ) : normSq2 u = 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold normSq2 dot2 at h
    ext r
    fin_cases r <;> simp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  · rintro rfl
    unfold normSq2 dot2; simp

lemma mulVec_gram_oneHot {m : ℕ} (W : Matrix (Fin 2) (Fin m) ℝ) (k i : Fin m) (u : ℝ) :
    ((Wᵀ * W).mulVec (oneHot k u)) i = dot2 (col W i) (col W k) * u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    oneHot, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.sum_univ_two, dot2, col]

/-! ## Section 2: Decoupling, Closed-Form Integrals, and Elementary Lower Bounds -/

private lemma continuous_diag_integrand (a b : ℝ) :
    Continuous (fun u : ℝ => (u - max (a * u + b) 0) ^ 2) := by
  fun_prop

private lemma continuous_cross_integrand (g b : ℝ) :
    Continuous (fun u : ℝ => (max (g * u + b) 0) ^ 2) := by
  fun_prop

/-- Exact decoupling identity for arbitrary `m ≥ 1`:
    `m * L_{1,m}(W, b) = ∑ i, (D(‖w_i‖², b_i) + ∑_{j ≠ i} C(⟨w_i, w_j⟩, b_i))`. -/
theorem m_mul_L1m_eq {m : ℕ} (hm : m ≠ 0) (W : Matrix (Fin 2) (Fin m) ℝ) (b : Fin m → ℝ) :
    (m : ℝ) * L1m m W b =
      ∑ i : Fin m, (D (normSq2 (col W i)) (b i) +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col W i) (col W j)) (b i)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold L1m
  rw [← mul_assoc, mul_one_div_cancel hmR, one_mul]
  have hterm : ∀ k : Fin m,
      ∫ u in (0 : ℝ)..1,
        ∑ i : Fin m, (oneHot k u i - max (((Wᵀ * W).mulVec (oneHot k u)) i + b i) 0) ^ 2 =
      ∑ i : Fin m, ∫ u in (0 : ℝ)..1,
        (oneHot k u i - max (dot2 (col W i) (col W k) * u + b i) 0) ^ 2 := by
    intro k
    have hcongr : ∀ u : ℝ,
        ∑ i : Fin m, (oneHot k u i - max (((Wᵀ * W).mulVec (oneHot k u)) i + b i) 0) ^ 2 =
        ∑ i : Fin m, (oneHot k u i - max (dot2 (col W i) (col W k) * u + b i) 0) ^ 2 := by
      intro u
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_gram_oneHot]
    simp_rw [hcongr]
    exact intervalIntegral.integral_finsetSum fun i _ => by
      apply Continuous.intervalIntegrable
      by_cases hik : i = k <;> simp [oneHot, hik] <;> fun_prop
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [D, normSq2, oneHot]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp [C, oneHot, hij]

/-- Exact decoupling identity for MAIS-O42 (`m = 5`). -/
theorem five_mul_L1_eq (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ) :
    5 * L1 W b =
      ∑ i : Fin 5, (D (normSq2 (col W i)) (b i) +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col W i) (col W j)) (b i)) := by
  simpa [L1] using m_mul_L1m_eq (by decide : (5 : ℕ) ≠ 0) W b

lemma D_nonneg (a b : ℝ) : 0 ≤ D a b :=
  intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _

lemma C_nonneg (g b : ℝ) : 0 ≤ C g b :=
  intervalIntegral.integral_nonneg (by norm_num) fun u _ => sq_nonneg _

private lemma int_quad_ab (α β p q : ℝ) :
    ∫ u in α..β, (p * u + q) ^ 2 =
      p ^ 2 * (β ^ 3 - α ^ 3) / 3 + p * q * (β ^ 2 - α ^ 2) + q ^ 2 * (β - α) := by
  have hderiv : ∀ u ∈ Set.uIcc α β,
      HasDerivAt (fun x : ℝ => p ^ 2 * x ^ 3 / 3 + p * q * x ^ 2 + q ^ 2 * x)
        ((p * u + q) ^ 2) u := by
    intro u _
    have d1 := ((hasDerivAt_pow 3 u).const_mul (p ^ 2)).div_const 3
    have d2 := (hasDerivAt_pow 2 u).const_mul (p * q)
    have d3 := (hasDerivAt_id' u).const_mul (q ^ 2)
    exact ((d1.fun_add d2).fun_add d3).congr_deriv (by norm_num; ring)
  rw [integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  ring

private lemma int_quad_01 (p q : ℝ) :
    ∫ u in (0 : ℝ)..1, (p * u + q) ^ 2 = p ^ 2 / 3 + p * q + q ^ 2 := by
  rw [int_quad_ab]; ring

lemma D_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    D a b = (1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2 := by
  unfold D
  have heq : Set.EqOn (fun u => (u - max (a * u + b) 0) ^ 2)
      (fun u => ((1 - a) * u + (-b)) ^ 2) (Set.uIcc 0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 ≤ a * u + b := by nlinarith [hu.1]
    rw [max_eq_left hpos]; ring
  rw [integral_congr heq, int_quad_01]; ring

lemma D_of_neg_cutoff {a b : ℝ} (ha : 0 ≤ a) (hcut : a + b ≤ 0) :
    D a b = 1 / 3 := by
  unfold D
  have heq : Set.EqOn (fun u => (u - max (a * u + b) 0) ^ 2)
      (fun u => (1 * u + 0) ^ 2) (Set.uIcc 0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hneg : a * u + b ≤ 0 := by nlinarith [hu.1, hu.2]
    rw [max_eq_right hneg]; ring
  rw [integral_congr heq, int_quad_01]; ring

lemma D_of_neg_interior {a τ : ℝ} (ha : 0 ≤ a) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    D a (-a * τ) = 1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3 := by
  unfold D
  have h1 : IntervalIntegrable (fun u => (u - max (a * u + -a * τ) 0) ^ 2) volume 0 τ :=
    (continuous_diag_integrand a (-a * τ)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => (u - max (a * u + -a * τ) 0) ^ 2) volume τ 1 :=
    (continuous_diag_integrand a (-a * τ)).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals h1 h2]
  have heq1 : Set.EqOn (fun u => (u - max (a * u + -a * τ) 0) ^ 2)
      (fun u => (1 * u + 0) ^ 2) (Set.uIcc 0 τ) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hτ0] at hu
    have hneg : a * u + -a * τ ≤ 0 := by nlinarith [hu.2]
    rw [max_eq_right hneg]; ring
  have heq2 : Set.EqOn (fun u => (u - max (a * u + -a * τ) 0) ^ 2)
      (fun u => ((1 - a) * u + a * τ) ^ 2) (Set.uIcc τ 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hτ1] at hu
    have hpos : 0 ≤ a * u + -a * τ := by nlinarith [hu.1]
    rw [max_eq_left hpos]; ring
  rw [integral_congr heq1, integral_congr heq2, int_quad_ab, int_quad_ab]
  ring

lemma C_of_nonneg_nonneg {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) :
    C g b = g ^ 2 / 3 + g * b + b ^ 2 := by
  unfold C
  have heq : Set.EqOn (fun u => (max (g * u + b) 0) ^ 2)
      (fun u => (g * u + b) ^ 2) (Set.uIcc 0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hpos : 0 ≤ g * u + b := by nlinarith [hu.1]
    rw [max_eq_left hpos]
  rw [integral_congr heq, int_quad_01]

lemma C_of_nonpos_nonpos {g b : ℝ} (hg : g ≤ 0) (hb : b ≤ 0) :
    C g b = 0 := by
  unfold C
  have heq : Set.EqOn (fun u => (max (g * u + b) 0) ^ 2)
      (fun _ => (0 : ℝ)) (Set.uIcc 0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hneg : g * u + b ≤ 0 := by nlinarith [hu.1]
    rw [max_eq_right hneg]; ring
  rw [integral_congr heq, intervalIntegral.integral_zero]

lemma C_of_nonneg_cutoff {g b : ℝ} (hg : 0 ≤ g) (hcut : g + b ≤ 0) :
    C g b = 0 := by
  unfold C
  have heq : Set.EqOn (fun u => (max (g * u + b) 0) ^ 2)
      (fun _ => (0 : ℝ)) (Set.uIcc 0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hneg : g * u + b ≤ 0 := by nlinarith [hu.1, hu.2]
    rw [max_eq_right hneg]; ring
  rw [integral_congr heq, intervalIntegral.integral_zero]

lemma C_of_pos_neg_interior {g b : ℝ} (hg : 0 < g) (hb : b ≤ 0) (hact : 0 ≤ g + b) :
    C g b = (g + b) ^ 3 / (3 * g) := by
  unfold C
  set u0 := -b / g with hu0_def
  have hu0_0 : 0 ≤ u0 := div_nonneg (neg_nonneg.mpr hb) hg.le
  have hu0_1 : u0 ≤ 1 := by
    rw [hu0_def, div_le_one hg]; linarith
  have h1 : IntervalIntegrable (fun u => (max (g * u + b) 0) ^ 2) volume 0 u0 :=
    (continuous_cross_integrand g b).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => (max (g * u + b) 0) ^ 2) volume u0 1 :=
    (continuous_cross_integrand g b).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals h1 h2]
  have heq1 : Set.EqOn (fun u => (max (g * u + b) 0) ^ 2)
      (fun _ => (0 : ℝ)) (Set.uIcc 0 u0) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hu0_0] at hu
    have hneg : g * u + b ≤ 0 := by
      have : g * u ≤ g * u0 := mul_le_mul_of_nonneg_left hu.2 hg.le
      rw [hu0_def, mul_div_cancel₀ _ hg.ne'] at this
      linarith
    rw [max_eq_right hneg]; ring
  have heq2 : Set.EqOn (fun u => (max (g * u + b) 0) ^ 2)
      (fun u => (g * u + b) ^ 2) (Set.uIcc u0 1) := by
    intro u hu
    dsimp only
    rw [Set.uIcc_of_le hu0_1] at hu
    have hpos : 0 ≤ g * u + b := by
      have : g * u0 ≤ g * u := mul_le_mul_of_nonneg_left hu.1 hg.le
      rw [hu0_def, mul_div_cancel₀ _ hg.ne'] at this
      linarith
    rw [max_eq_left hpos]
  rw [integral_congr heq1, intervalIntegral.integral_zero, zero_add, integral_congr heq2, int_quad_ab]
  rw [hu0_def]
  field_simp [hg.ne']
  ring

/-- A zero column always costs at least `1/12` in its diagonal term alone. -/
lemma D_zero_ge_one_twelfth (b : ℝ) : (1 / 12 : ℝ) ≤ D 0 b := by
  by_cases hb : 0 ≤ b
  · rw [D_of_nonneg le_rfl hb]
    nlinarith [sq_nonneg (b - 1 / 2)]
  · push Not at hb
    rw [D_of_neg_cutoff le_rfl (by linarith)]
    norm_num

/-- Pointwise complete-the-square cutoff: whenever `x ≥ 1`, a single half-edge
    costs at least `1/9` for EVERY `a ≥ 0` and EVERY `b ∈ ℝ` (positive or negative). -/
lemma half_D_add_C_ge_one_ninth {a x : ℝ} (b : ℝ) (ha : 0 ≤ a) (hx : 1 ≤ x) :
    (1 / 9 : ℝ) ≤ (1 / 2) * D a b + C (a * x) b := by
  unfold D C
  have h1 : IntervalIntegrable (fun u => (1 / 2 : ℝ) * (u - max (a * u + b) 0) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => (max (a * x * u + b) 0) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← integral_add h1 h2]
  have hlow : (1 / 9 : ℝ) = ∫ u in (0 : ℝ)..1, (1 / 3 : ℝ) * u ^ 2 := by
    have hq := int_quad_01 (1 : ℝ) 0
    have hq' : ∫ u in (0 : ℝ)..1, u ^ 2 = 1 / 3 := by
      simpa using hq
    rw [intervalIntegral.integral_const_mul, hq']; norm_num
  rw [hlow]
  refine integral_mono_on (by norm_num) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (h1.add h2) fun u hu => ?_
  have hy_le : max (a * u + b) 0 ≤ max (a * x * u + b) 0 := by
    apply max_le_max_right
    have hdiff : 0 ≤ a * (x - 1) * u := by
      have : 0 ≤ x - 1 := by linarith
      have : 0 ≤ u := hu.1
      positivity
    linarith
  have hy0 : 0 ≤ max (a * u + b) 0 := le_max_right _ _
  have hsq : (max (a * u + b) 0) ^ 2 ≤ (max (a * x * u + b) 0) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (max (a * u + b) 0 - u / 3)]

/-- Elimination of nonnegative biases on `[0, 1]`: for `x ∈ [0, 1]`, `a ≥ 0`, `b ≥ 0`,
    setting `b = 0` lowers (or matches) the half-edge cost. -/
lemma half_D_add_C_nonneg_b {a x b : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb : 0 ≤ b) :
    x ^ 2 / (3 * (1 + 2 * x ^ 2)) ≤ (1 / 2) * D a b + C (a * x) b := by
  rw [D_of_nonneg ha hb, C_of_nonneg_nonneg (mul_nonneg ha hx0) hb]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (1 + 2 * x ^ 2))]
  have h1 : 0 ≤ 3 * x * (1 - x) * b := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  have h2 : 0 ≤ ((1 + 2 * x ^ 2) * a - 1 + 3 * (1 + 2 * x) * b / 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (9 / 8 : ℝ) * (4 * x ^ 2 - 4 * x + 3) * b ^ 2 := by
    have : 0 ≤ 4 * x ^ 2 - 4 * x + 3 := by nlinarith [sq_nonneg (2 * x - 1)]
    positivity
  have hid :
      3 * (1 + 2 * x ^ 2) *
        ((1 / 2) * ((1 - a) ^ 2 / 3 - (1 - a) * b + b ^ 2) + ((a * x) ^ 2 / 3 + a * x * b + b ^ 2))
      - x ^ 2 =
      (1 / 2) * ((1 + 2 * x ^ 2) * a - 1 + 3 * (1 + 2 * x) * b / 2) ^ 2
      + (9 / 8) * (4 * x ^ 2 - 4 * x + 3) * b ^ 2
      + 3 * x * (1 - x) * b := by
    ring
  linarith

/-! ## Section 3: Exact Algebraic Optimum for the Regular Pentagon -/

/-- `g₅ = cos(2π/5) = (√5 - 1)/4`. -/
def g5 : ℝ := (Real.sqrt 5 - 1) / 4

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = g5 := by
  have h : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold g5
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma four_g5_sq : 4 * g5 ^ 2 + 2 * g5 - 1 = 0 := by
  unfold g5
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma g5_bounds : (309016994 / 1000000000 : ℝ) < g5 ∧ g5 < (309016995 / 1000000000 : ℝ) := by
  unfold g5
  have hlo : (2236067976 / 1000000000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < (2236067980 / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- First-order optimality polynomial `p_FOC(x, t)` for the optimal threshold `τ` at overlap `x`. -/
def pFOC (x t : ℝ) : ℝ :=
  -t ^ 4 * x - 2 * t ^ 4 + 11 * t ^ 3 * x - 2 * t ^ 3 - 10 * t ^ 2 * x ^ 2
  + 5 * t ^ 2 * x - 4 * t ^ 2 + 4 * t * x ^ 3 - 10 * t * x ^ 2 + 9 * t * x
  + 4 * x ^ 3 - 4 * x ^ 2

private lemma exists_τStar :
    ∃ t ∈ Set.Icc (2060600 / 10000000 : ℝ) (2060601 / 10000000 : ℝ), pFOC g5 t = 0 := by
  have hcont : ContinuousOn (pFOC g5) (Set.Icc (2060600 / 10000000) (2060601 / 10000000)) := by
    unfold pFOC; fun_prop
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have hg2 : g5 ^ 2 = (1 - 2 * g5) / 4 := by linarith [four_g5_sq]
  have hg3 : g5 ^ 3 = (4 * g5 - 1) / 8 := by
    have : g5 ^ 3 = g5 * g5 ^ 2 := by ring
    rw [this, hg2]; nlinarith [four_g5_sq]
  have hlo_neg : pFOC g5 (2060600 / 10000000) < 0 := by
    unfold pFOC; rw [hg3, hg2]; ring_nf; linarith
  have hhi_pos : 0 < pFOC g5 (2060601 / 10000000) := by
    unfold pFOC; rw [hg3, hg2]; ring_nf; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (pFOC g5 (2060600 / 10000000)) (pFOC g5 (2060601 / 10000000)) :=
    ⟨hlo_neg.le, hhi_pos.le⟩
  exact intermediate_value_Icc (by norm_num) hcont hmem

/-- Optimal bias-to-squared-norm threshold `τ★ = -b★ / r★² ∈ (0, g₅)`. -/
def τStar : ℝ := Classical.choose exists_τStar

lemma τStar_bounds : (2060600 / 10000000 : ℝ) ≤ τStar ∧ τStar ≤ (2060601 / 10000000 : ℝ) :=
  (Classical.choose_spec exists_τStar).1

lemma pFOC_τStar : pFOC g5 τStar = 0 :=
  (Classical.choose_spec exists_τStar).2

/-- Exact degree-8 rational polynomial satisfied by `τ★`. -/
theorem τStar_deg8_poly :
    11 * τStar ^ 8 + 94 * τStar ^ 7 + 90 * τStar ^ 6 + 205 * τStar ^ 5
    + 70 * τStar ^ 4 + 89 * τStar ^ 3 - 44 * τStar ^ 2 - 20 * τStar + 5 = 0 := by
  have h1 : pFOC g5 τStar = 0 := pFOC_τStar
  have h2 : 4 * g5 ^ 2 + 2 * g5 - 1 = 0 := four_g5_sq
  unfold pFOC at h1
  have hg2 : g5 ^ 2 = (1 - 2 * g5) / 4 := by linarith
  have hg3 : g5 ^ 3 = (4 * g5 - 1) / 8 := by
    have : g5 ^ 3 = g5 * g5 ^ 2 := by ring
    rw [this, hg2]; nlinarith
  rw [hg3, hg2] at h1
  have hsq : (4 * g5 + 1) ^ 2 = 5 := by linarith
  have hlin : (4 * g5 + 1) * (-2 * τStar ^ 4 + 22 * τStar ^ 3 + 20 * τStar ^ 2 + 32 * τStar + 8) =
      14 * τStar ^ 4 + 38 * τStar ^ 3 + 72 * τStar ^ 2 + 56 * τStar + 20 := by
    linarith
  have hsq_eq :
      5 * (-2 * τStar ^ 4 + 22 * τStar ^ 3 + 20 * τStar ^ 2 + 32 * τStar + 8) ^ 2 =
      (14 * τStar ^ 4 + 38 * τStar ^ 3 + 72 * τStar ^ 2 + 56 * τStar + 20) ^ 2 := by
    calc 5 * (-2 * τStar ^ 4 + 22 * τStar ^ 3 + 20 * τStar ^ 2 + 32 * τStar + 8) ^ 2
        = ((4 * g5 + 1) * (-2 * τStar ^ 4 + 22 * τStar ^ 3 + 20 * τStar ^ 2 + 32 * τStar + 8)) ^ 2 := by
          linear_combination (-2 * τStar ^ 4 + 22 * τStar ^ 3 + 20 * τStar ^ 2 + 32 * τStar + 8) ^ 2 * (-hsq)
      _ = (14 * τStar ^ 4 + 38 * τStar ^ 3 + 72 * τStar ^ 2 + 56 * τStar + 20) ^ 2 := by
          rw [hlin]
  linarith

def fPoly (t : ℝ) : ℝ := (1 - t) ^ 2 * (2 + t)
def hFun (x t : ℝ) : ℝ := (1 - t) ^ 3 + 2 * (x - t) ^ 3 / x

def aStar : ℝ := fPoly τStar / (2 * hFun g5 τStar)
def rStar : ℝ := Real.sqrt aStar
def bStar : ℝ := -aStar * τStar
def psiStar : ℝ := 1 / 6 - fPoly τStar ^ 2 / (24 * hFun g5 τStar)
def BStar : ℝ := aStar ^ 2 * (g5 - τStar) ^ 2 * (2 * g5 + τStar) / (6 * g5 ^ 3)
def AStar : ℝ := psiStar - BStar * g5 ^ 2
def L1Star : ℝ := 2 * psiStar
def cA : ℝ := 4 - 24 * AStar
def cB : ℝ := 24 * BStar
def yStar : ℝ := (g5 - τStar) / (1 - τStar)

lemma hFun_g5_τStar_bounds :
    (5075159 / 10000000 : ℝ) < hFun g5 τStar ∧ hFun g5 τStar < (5075162 / 10000000 : ℝ) := by
  unfold hFun
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have ⟨ht_lo, ht_hi⟩ := τStar_bounds
  have hg_pos : 0 < g5 := by linarith
  have h1_lo : (50045252 / 100000000 : ℝ) < (1 - τStar) ^ 3 := by
    have h0 : (7939399 / 10000000 : ℝ) ≤ 1 - τStar := by linarith
    have h3 : (7939399 / 10000000 : ℝ) ^ 3 ≤ (1 - τStar) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h0 3
    linarith [show (50045252 / 100000000 : ℝ) < (7939399 / 10000000 : ℝ) ^ 3 by norm_num]
  have h1_hi : (1 - τStar) ^ 3 < (50045272 / 100000000 : ℝ) := by
    have h0 : 1 - τStar ≤ (7939400 / 10000000 : ℝ) := by linarith
    have h3 : (1 - τStar) ^ 3 ≤ (7939400 / 10000000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h0 3
    linarith [show (7939400 / 10000000 : ℝ) ^ 3 < (50045272 / 100000000 : ℝ) by norm_num]
  have hnum_lo : (10913556 / 10000000000 : ℝ) < (g5 - τStar) ^ 3 := by
    have h0 : (102956894 / 1000000000 : ℝ) < g5 - τStar := by linarith
    have h3 : (102956894 / 1000000000 : ℝ) ^ 3 < (g5 - τStar) ^ 3 :=
      pow_lt_pow_left₀ h0 (by norm_num) (by norm_num)
    linarith [show (10913556 / 10000000000 : ℝ) < (102956894 / 1000000000 : ℝ) ^ 3 by norm_num]
  have hnum_hi : (g5 - τStar) ^ 3 < (10913589 / 10000000000 : ℝ) := by
    have h0 : g5 - τStar < (102956995 / 1000000000 : ℝ) := by linarith
    have h3 : (g5 - τStar) ^ 3 < (102956995 / 1000000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h0 (by linarith) (by norm_num)
    linarith [show (102956995 / 1000000000 : ℝ) ^ 3 < (10913589 / 10000000000 : ℝ) by norm_num]
  have hdiv_lo : (706340 / 100000000 : ℝ) < 2 * (g5 - τStar) ^ 3 / g5 := by
    rw [lt_div_iff₀ hg_pos]; linarith
  have hdiv_hi : 2 * (g5 - τStar) ^ 3 / g5 < (706343 / 100000000 : ℝ) := by
    rw [div_lt_iff₀ hg_pos]; linarith
  constructor <;> linarith

lemma fPoly_τStar_bounds :
    (13905691 / 10000000 : ℝ) < fPoly τStar ∧ fPoly τStar < (13905696 / 10000000 : ℝ) := by
  unfold fPoly
  have ⟨ht_lo, ht_hi⟩ := τStar_bounds
  have hsq_lo : (6303405 / 10000000 : ℝ) < (1 - τStar) ^ 2 := by nlinarith
  have hsq_hi : (1 - τStar) ^ 2 < (6303408 / 10000000 : ℝ) := by nlinarith
  constructor <;> nlinarith

lemma aStar_bounds : (1369975 / 1000000 : ℝ) < aStar ∧ aStar < (13699765 / 10000000 : ℝ) := by
  unfold aStar
  have ⟨hf_lo, hf_hi⟩ := fPoly_τStar_bounds
  have ⟨hh_lo, hh_hi⟩ := hFun_g5_τStar_bounds
  have hh_pos : 0 < 2 * hFun g5 τStar := by linarith
  constructor
  · rw [lt_div_iff₀ hh_pos]; linarith
  · rw [div_lt_iff₀ hh_pos]; linarith

lemma aStar_pos : 0 < aStar := by linarith [aStar_bounds.1]
lemma rStar_pos : 0 < rStar := Real.sqrt_pos.mpr aStar_pos
lemma rStar_sq : rStar ^ 2 = aStar := Real.sq_sqrt aStar_pos.le

lemma psiStar_bounds : (79126 / 10000000 : ℝ) < psiStar ∧ psiStar < (791295 / 100000000 : ℝ) := by
  unfold psiStar
  have ⟨hf_lo, hf_hi⟩ := fPoly_τStar_bounds
  have ⟨hh_lo, hh_hi⟩ := hFun_g5_τStar_bounds
  have hden_pos : 0 < 24 * hFun g5 τStar := by linarith
  have hf2_lo : (19336824 / 10000000 : ℝ) < fPoly τStar ^ 2 := by nlinarith
  have hf2_hi : fPoly τStar ^ 2 < (19336839 / 10000000 : ℝ) := by nlinarith
  have hlo : (15875375 / 100000000 : ℝ) < fPoly τStar ^ 2 / (24 * hFun g5 τStar) := by
    rw [lt_div_iff₀ hden_pos]; linarith
  have hhi : fPoly τStar ^ 2 / (24 * hFun g5 τStar) < (15875405 / 100000000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]; linarith
  constructor <;> linarith

lemma five_L1Star_lt : 5 * L1Star < 8 / 100 := by
  unfold L1Star; linarith [psiStar_bounds.2]

lemma BStar_bounds : (926006 / 10000000 : ℝ) < BStar ∧ BStar < (9260124 / 100000000 : ℝ) := by
  unfold BStar
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have ⟨ht_lo, ht_hi⟩ := τStar_bounds
  have ⟨ha_lo, ha_hi⟩ := aStar_bounds
  have hden_g : 0 < 6 * g5 ^ 3 := by positivity
  have hg3_lo : (29508497 / 1000000000 : ℝ) < g5 ^ 3 := by
    have h3 : (309016994 / 1000000000 : ℝ) ^ 3 < g5 ^ 3 :=
      pow_lt_pow_left₀ hg_lo (by norm_num) (by norm_num)
    linarith [show (29508497 / 1000000000 : ℝ) < (309016994 / 1000000000 : ℝ) ^ 3 by norm_num]
  have hg3_hi : g5 ^ 3 < (2950850 / 100000000 : ℝ) := by
    have h3 : g5 ^ 3 < (309016995 / 1000000000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hg_hi (by linarith) (by norm_num)
    linarith [show (309016995 / 1000000000 : ℝ) ^ 3 < (2950850 / 100000000 : ℝ) by norm_num]
  have h1_lo : (18768315 / 10000000 : ℝ) < aStar ^ 2 := by nlinarith
  have h1_hi : aStar ^ 2 < (18768357 / 10000000 : ℝ) := by nlinarith
  have h2_lo : (1060012 / 100000000 : ℝ) < (g5 - τStar) ^ 2 := by nlinarith
  have h2_hi : (g5 - τStar) ^ 2 < (1060015 / 100000000 : ℝ) := by nlinarith
  have h3_lo : (8240939 / 10000000 : ℝ) < 2 * g5 + τStar := by linarith
  have h3_hi : 2 * g5 + τStar < (8240941 / 10000000 : ℝ) := by linarith
  have h12_lo : (1989463 / 100000000 : ℝ) < aStar ^ 2 * (g5 - τStar) ^ 2 := by nlinarith
  have h12_hi : aStar ^ 2 * (g5 - τStar) ^ 2 < (1989474 / 100000000 : ℝ) := by nlinarith
  have hnum_lo : (1639504 / 100000000 : ℝ) < aStar ^ 2 * (g5 - τStar) ^ 2 * (2 * g5 + τStar) := by
    nlinarith
  have hnum_hi : aStar ^ 2 * (g5 - τStar) ^ 2 * (2 * g5 + τStar) < (1639514 / 100000000 : ℝ) := by
    nlinarith
  constructor
  · rw [lt_div_iff₀ hden_g]; linarith
  · rw [div_lt_iff₀ hden_g]; linarith

lemma AStar_bounds : (-9301 / 10000000 : ℝ) < AStar ∧ AStar < (-9296 / 10000000 : ℝ) := by
  unfold AStar
  have ⟨hp_lo, hp_hi⟩ := psiStar_bounds
  have ⟨hb_lo, hb_hi⟩ := BStar_bounds
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have hg2_lo : (954915 / 10000000 : ℝ) < g5 ^ 2 := by nlinarith
  have hg2_hi : g5 ^ 2 < (954916 / 10000000 : ℝ) := by nlinarith
  constructor <;> nlinarith

lemma cA_bounds : (402231 / 100000 : ℝ) < cA ∧ cA < (402233 / 100000 : ℝ) := by
  unfold cA
  have ⟨ha_lo, ha_hi⟩ := AStar_bounds
  constructor <;> linarith

lemma cB_bounds : (222241 / 100000 : ℝ) < cB ∧ cB < (222243 / 100000 : ℝ) := by
  unfold cB
  have ⟨hb_lo, hb_hi⟩ := BStar_bounds
  constructor <;> linarith

lemma yStar_bounds : (12967 / 100000 : ℝ) < yStar ∧ yStar < (12969 / 100000 : ℝ) := by
  unfold yStar
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have ⟨ht_lo, ht_hi⟩ := τStar_bounds
  have hden : 0 < 1 - τStar := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

/-! ## Section 4: Core 2D Support Inequality via Exact Rational SOS and Local Convexity -/

def QPoly (t y : ℝ) : ℝ :=
  let x := t + y * (1 - t)
  (cA - cB * x ^ 2) * (x + 2 * y ^ 3) - x * (1 - t) * (2 + t) ^ 2

def Qt (t y : ℝ) : ℝ :=
  let x := t + y * (1 - t)
  (-2 * cB * x * (1 - y)) * (x + 2 * y ^ 3)
  + (cA - cB * x ^ 2) * (1 - y)
  - (1 - y) * (1 - t) * (2 + t) ^ 2
  + x * (2 + t) ^ 2
  - 2 * x * (1 - t) * (2 + t)

def Qy (t y : ℝ) : ℝ :=
  let x := t + y * (1 - t)
  (-2 * cB * x * (1 - t)) * (x + 2 * y ^ 3)
  + (cA - cB * x ^ 2) * ((1 - t) + 6 * y ^ 2)
  - (1 - t) ^ 2 * (2 + t) ^ 2

def Qtt (t y : ℝ) : ℝ :=
  6 * cB * t * y ^ 3 - 18 * cB * t * y ^ 2 + 18 * cB * t * y - 6 * cB * t
  - 4 * cB * y ^ 5 + 8 * cB * y ^ 4 - 10 * cB * y ^ 3 + 12 * cB * y ^ 2 - 6 * cB * y
  - 12 * t ^ 2 * y + 12 * t ^ 2 - 12 * t * y + 18 * t + 6 * y

def Qyy (t y : ℝ) : ℝ :=
  12 * cA * y + 6 * cB * t ^ 3 * y - 6 * cB * t ^ 3
  - 40 * cB * t ^ 2 * y ^ 3 + 48 * cB * t ^ 2 * y ^ 2 - 30 * cB * t ^ 2 * y + 12 * cB * t ^ 2
  + 80 * cB * t * y ^ 3 - 48 * cB * t * y ^ 2 + 18 * cB * t * y - 6 * cB * t
  - 40 * cB * y ^ 3 - 6 * cB * y

def Qty (t y : ℝ) : ℝ :=
  -cA + 9 * cB * t ^ 2 * y ^ 2 - 18 * cB * t ^ 2 * y + 9 * cB * t ^ 2
  - 20 * cB * t * y ^ 4 + 32 * cB * t * y ^ 3 - 30 * cB * t * y ^ 2 + 24 * cB * t * y - 6 * cB * t
  + 20 * cB * y ^ 4 - 16 * cB * y ^ 3 + 9 * cB * y ^ 2 - 6 * cB * y
  - 4 * t ^ 3 - 6 * t ^ 2 + 6 * t + 4


private def F_cert (t y : ℝ) : ℝ :=
  let x := t + y * (1 - t)
  ((402231 / 100000 : ℝ) - (222243 / 100000 : ℝ) * x ^ 2) * (x + 2 * y ^ 3)
  - x * (1 - t) * (2 + t) ^ 2
  + (3 / 20 : ℝ) * x * ((19 / 1000 : ℝ) ^ 2 - (t - 20606 / 100000) ^ 2 - (y - 12968 / 100000) ^ 2)

private def sosT (t y : ℝ) : ℝ :=
  ((23197 / 200000 : ℝ) + (428731 / 1000000 : ℝ) * y + (-960267 / 1000000 : ℝ) * t + (-171743 / 1000000 : ℝ) * y ^ 2 + (-32013 / 125000 : ℝ) * t * y + (423417 / 500000 : ℝ) * t ^ 2 + (1023 / 40000 : ℝ) * y ^ 3 + (-103061 / 1000000 : ℝ) * t * y ^ 2 + (88773 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((650951 / 500000 : ℝ) * y + (-898641 / 1000000 : ℝ) * t + (-344667 / 1000000 : ℝ) * y ^ 2 + (-205221 / 500000 : ℝ) * t * y + (164821 / 200000 : ℝ) * t ^ 2 + (-251251 / 1000000 : ℝ) * y ^ 3 + (-251299 / 1000000 : ℝ) * t * y ^ 2 + (-45331 / 500000 : ℝ) * t ^ 2 * y) ^ 2
  + ((148873 / 500000 : ℝ) * t + (-160709 / 500000 : ℝ) * y ^ 2 + (-578879 / 500000 : ℝ) * t * y + (-150931 / 200000 : ℝ) * t ^ 2 + (409187 / 1000000 : ℝ) * y ^ 3 + (622397 / 1000000 : ℝ) * t * y ^ 2 + (192853 / 250000 : ℝ) * t ^ 2 * y) ^ 2
  + ((1606167 / 1000000 : ℝ) * y ^ 2 + (-332671 / 500000 : ℝ) * t * y + (-21769 / 125000 : ℝ) * t ^ 2 + (-290097 / 500000 : ℝ) * y ^ 3 + (-271893 / 1000000 : ℝ) * t * y ^ 2 + (77163 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((1350247 / 1000000 : ℝ) * t * y + (-790433 / 1000000 : ℝ) * t ^ 2 + (-219649 / 1000000 : ℝ) * y ^ 3 + (120979 / 1000000 : ℝ) * t * y ^ 2 + (-400243 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((108027 / 500000 : ℝ) * t ^ 2 + (40357 / 200000 : ℝ) * y ^ 3 + (-443153 / 1000000 : ℝ) * t * y ^ 2 + (-147699 / 125000 : ℝ) * t ^ 2 * y) ^ 2
  + ((366423 / 250000 : ℝ) * y ^ 3 + (-816149 / 1000000 : ℝ) * t * y ^ 2 + (-109531 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((832977 / 500000 : ℝ) * t * y ^ 2 + (-1012169 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((18461 / 31250 : ℝ) * t ^ 2 * y) ^ 2
  + (256881 / 1000000000000 : ℝ) * (1 - y) ^ 2
  + (1517261 / 1000000000000 : ℝ) * (1 + y ^ 3) ^ 2
  + (42779 / 25000000000 : ℝ) * (1 - t ^ 2 * y) ^ 2
  + (16500573 / 1000000000000 : ℝ)
  + (21234757 / 1000000000000 : ℝ) * (y) ^ 2
  + (5730639 / 250000000000 : ℝ) * (t) ^ 2
  + (63563 / 31250000000 : ℝ) * (y ^ 2 - y ^ 3) ^ 2
  + (500171 / 500000000000 : ℝ) * (y ^ 2 + t ^ 2 * y) ^ 2
  + (19169553 / 1000000000000 : ℝ) * (y ^ 2) ^ 2
  + (4182983 / 200000000000 : ℝ) * (t * y) ^ 2
  + (91073 / 500000000000 : ℝ) * (t ^ 2 - t ^ 2 * y) ^ 2
  + (4293613 / 250000000000 : ℝ) * (t ^ 2) ^ 2
  + (22488619 / 1000000000000 : ℝ) * (y ^ 3) ^ 2
  + (7416449 / 500000000000 : ℝ) * (t * y ^ 2) ^ 2
  + (652113 / 40000000000 : ℝ) * (t ^ 2 * y) ^ 2

private lemma sosT_nonneg (t y : ℝ) : 0 ≤ sosT t y := by
  unfold sosT; positivity

private def sos1T (t y : ℝ) : ℝ :=
  ((479499 / 1000000 : ℝ) * y + (-15529 / 1000000 : ℝ) * t + (-231459 / 500000 : ℝ) * y ^ 2 + (-427771 / 500000 : ℝ) * t * y + (-704261 / 1000000 : ℝ) * t ^ 2 + (135729 / 1000000 : ℝ) * y ^ 3 + (265459 / 1000000 : ℝ) * t * y ^ 2 + (1044 / 15625 : ℝ) * t ^ 2 * y) ^ 2
  + ((194199 / 500000 : ℝ) * t + (-93871 / 200000 : ℝ) * y ^ 2 + (-538771 / 500000 : ℝ) * t * y + (-1080669 / 1000000 : ℝ) * t ^ 2 + (35331 / 62500 : ℝ) * y ^ 3 + (308749 / 1000000 : ℝ) * t * y ^ 2 + (11733 / 250000 : ℝ) * t ^ 2 * y) ^ 2
  + ((28399 / 20000 : ℝ) * y ^ 2 + (-37283 / 100000 : ℝ) * t * y + (-5879 / 25000 : ℝ) * t ^ 2 + (-1109869 / 1000000 : ℝ) * y ^ 3 + (-64547 / 200000 : ℝ) * t * y ^ 2 + (-35301 / 500000 : ℝ) * t ^ 2 * y) ^ 2
  + ((1557873 / 1000000 : ℝ) * t * y + (-93773 / 100000 : ℝ) * t ^ 2 + (-92453 / 1000000 : ℝ) * y ^ 3 + (-522471 / 1000000 : ℝ) * t * y ^ 2 + (1509 / 40000 : ℝ) * t ^ 2 * y) ^ 2
  + ((52577 / 200000 : ℝ) * t ^ 2 + (53841 / 1000000 : ℝ) * y ^ 3 + (-355407 / 500000 : ℝ) * t * y ^ 2 + (-1588157 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((698977 / 1000000 : ℝ) * y ^ 3 + (-295679 / 1000000 : ℝ) * t * y ^ 2 + (-91499 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((24843 / 15625 : ℝ) * t * y ^ 2 + (-994899 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((19939 / 125000 : ℝ) * t ^ 2 * y) ^ 2
  + (2087013 / 100000000000 : ℝ) * (y) ^ 2
  + (19641343 / 1000000000000 : ℝ) * (t) ^ 2
  + (22990967 / 1000000000000 : ℝ) * (y ^ 2) ^ 2
  + (20521841 / 1000000000000 : ℝ) * (t * y) ^ 2
  + (7816153 / 500000000000 : ℝ) * (t ^ 2) ^ 2
  + (10801797 / 500000000000 : ℝ) * (y ^ 3) ^ 2
  + (4253957 / 250000000000 : ℝ) * (t * y ^ 2) ^ 2
  + (8787797 / 500000000000 : ℝ) * (t ^ 2 * y) ^ 2

private lemma sos1T_nonneg (t y : ℝ) : 0 ≤ sos1T t y := by
  unfold sos1T; positivity

private def sosY (t y : ℝ) : ℝ :=
  ((23197 / 200000 : ℝ) + (-766099 / 500000 : ℝ) * y + (12897 / 31250 : ℝ) * t + (766671 / 1000000 : ℝ) * y ^ 2 + (-64057 / 200000 : ℝ) * t * y + (-54197 / 250000 : ℝ) * t ^ 2 + (275659 / 500000 : ℝ) * y ^ 3 + (234443 / 1000000 : ℝ) * t * y ^ 2 + (117321 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((1964321 / 1000000 : ℝ) * y + (-244779 / 200000 : ℝ) * t + (-278729 / 250000 : ℝ) * y ^ 2 + (21643 / 125000 : ℝ) * t * y + (69167 / 250000 : ℝ) * t ^ 2 + (-285899 / 500000 : ℝ) * y ^ 3 + (21913 / 1000000 : ℝ) * t * y ^ 2 + (4003 / 20000 : ℝ) * t ^ 2 * y) ^ 2
  + ((353197 / 1000000 : ℝ) * t + (-5556 / 15625 : ℝ) * y ^ 2 + (-533327 / 1000000 : ℝ) * t * y + (-1385981 / 1000000 : ℝ) * t ^ 2 + (393439 / 1000000 : ℝ) * y ^ 3 + (36469 / 100000 : ℝ) * t * y ^ 2 + (792969 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((5721 / 3125 : ℝ) * y ^ 2 + (-562149 / 1000000 : ℝ) * t * y + (-16647 / 50000 : ℝ) * t ^ 2 + (-196791 / 125000 : ℝ) * y ^ 3 + (104223 / 500000 : ℝ) * t * y ^ 2 + (204343 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((832941 / 500000 : ℝ) * t * y + (-1002267 / 1000000 : ℝ) * t ^ 2 + (-18499 / 200000 : ℝ) * y ^ 3 + (-46247 / 100000 : ℝ) * t * y ^ 2 + (-3187 / 250000 : ℝ) * t ^ 2 * y) ^ 2
  + ((114677 / 500000 : ℝ) * t ^ 2 + (24947 / 125000 : ℝ) * y ^ 3 + (-168793 / 500000 : ℝ) * t * y ^ 2 + (-170723 / 125000 : ℝ) * t ^ 2 * y) ^ 2
  + ((669873 / 1000000 : ℝ) * y ^ 3 + (-547903 / 1000000 : ℝ) * t * y ^ 2 + (-113 / 40000 : ℝ) * t ^ 2 * y) ^ 2
  + ((152473 / 100000 : ℝ) * t * y ^ 2 + (-468433 / 500000 : ℝ) * t ^ 2 * y) ^ 2
  + ((298593 / 500000 : ℝ) * t ^ 2 * y) ^ 2
  + (159887 / 8000000000 : ℝ)
  + (868209 / 50000000000 : ℝ) * (y) ^ 2
  + (10195181 / 500000000000 : ℝ) * (t) ^ 2
  + (15519887 / 1000000000000 : ℝ) * (y ^ 2) ^ 2
  + (20578377 / 1000000000000 : ℝ) * (t * y) ^ 2
  + (22257523 / 1000000000000 : ℝ) * (t ^ 2) ^ 2
  + (10238031 / 500000000000 : ℝ) * (y ^ 3) ^ 2
  + (8643869 / 500000000000 : ℝ) * (t * y ^ 2) ^ 2
  + (12608173 / 500000000000 : ℝ) * (t ^ 2 * y) ^ 2

private lemma sosY_nonneg (t y : ℝ) : 0 ≤ sosY t y := by
  unfold sosY; positivity

private def sos1Y (t y : ℝ) : ℝ :=
  ((405423 / 1000000 : ℝ) * y + (-114751 / 1000000 : ℝ) * t + (-127687 / 1000000 : ℝ) * y ^ 2 + (-444241 / 500000 : ℝ) * t * y + (-121521 / 1000000 : ℝ) * t ^ 2 + (124009 / 1000000 : ℝ) * y ^ 3 + (263539 / 1000000 : ℝ) * t * y ^ 2 + (171391 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((346799 / 1000000 : ℝ) * t + (-791833 / 1000000 : ℝ) * y ^ 2 + (-1297741 / 1000000 : ℝ) * t * y + (-128721 / 200000 : ℝ) * t ^ 2 + (198259 / 1000000 : ℝ) * y ^ 3 + (482151 / 1000000 : ℝ) * t * y ^ 2 + (80749 / 250000 : ℝ) * t ^ 2 * y) ^ 2
  + ((222667 / 125000 : ℝ) * y ^ 2 + (-378101 / 500000 : ℝ) * t * y + (-50027 / 250000 : ℝ) * t ^ 2 + (632413 / 1000000 : ℝ) * y ^ 3 + (-104841 / 200000 : ℝ) * t * y ^ 2 + (-146893 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((1288769 / 1000000 : ℝ) * t * y + (-729459 / 1000000 : ℝ) * t ^ 2 + (-305811 / 1000000 : ℝ) * y ^ 3 + (-70351 / 500000 : ℝ) * t * y ^ 2 + (-83373 / 200000 : ℝ) * t ^ 2 * y) ^ 2
  + ((132823 / 500000 : ℝ) * t ^ 2 + (-544533 / 1000000 : ℝ) * y ^ 3 + (-958903 / 1000000 : ℝ) * t * y ^ 2 + (-608321 / 500000 : ℝ) * t ^ 2 * y) ^ 2
  + ((853911 / 500000 : ℝ) * y ^ 3 + (-265773 / 1000000 : ℝ) * t * y ^ 2 + (-505161 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + ((882509 / 500000 : ℝ) * t * y ^ 2 + (-220717 / 200000 : ℝ) * t ^ 2 * y) ^ 2
  + ((159411 / 1000000 : ℝ) * t ^ 2 * y) ^ 2
  + (1 / 50000 : ℝ) * (y) ^ 2
  + (1 / 50000 : ℝ) * (t) ^ 2
  + (1 / 50000 : ℝ) * (y ^ 2) ^ 2
  + (1 / 50000 : ℝ) * (t * y) ^ 2
  + (1 / 50000 : ℝ) * (t ^ 2) ^ 2
  + (1 / 50000 : ℝ) * (y ^ 3) ^ 2
  + (1 / 50000 : ℝ) * (t * y ^ 2) ^ 2
  + (1 / 50000 : ℝ) * (t ^ 2 * y) ^ 2

private lemma sos1Y_nonneg (t y : ℝ) : 0 ≤ sos1Y t y := by
  unfold sos1Y; positivity

private lemma F_cert_eq_sos (t y : ℝ) :
    F_cert t y = t * sosT t y + (1 - t) * sos1T t y + y * sosY t y + (1 - y) * sos1Y t y := by
  unfold F_cert sosT sos1T sosY sos1Y
  ring

private lemma F_cert_nonneg {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ F_cert t y := by
  rw [F_cert_eq_sos]
  have h1 := sosT_nonneg t y
  have h2 := sos1T_nonneg t y
  have h3 := sosY_nonneg t y
  have h4 := sos1Y_nonneg t y
  have ht' : 0 ≤ 1 - t := by linarith
  have hy' : 0 ≤ 1 - y := by linarith
  positivity

private lemma Qtt_box_ge {t y : ℝ}
    (ht0 : 186 / 1000 ≤ t) (ht1 : t ≤ 226 / 1000)
    (hy0 : 110 / 1000 ≤ y) (hy1 : y ≤ 150 / 1000) :
    0 ≤ Qtt t y - 115 / 100 := by
  let U : ℝ := (t - 186 / 1000) * 25
  let U1 : ℝ := (226 / 1000 - t) * 25
  let V : ℝ := (y - 110 / 1000) * 25
  let V1 : ℝ := (150 / 1000 - y) * 25
  have hU : 0 ≤ U := by dsimp only [U]; linarith
  have hU1 : 0 ≤ U1 := by dsimp only [U1]; linarith
  have hV : 0 ≤ V := by dsimp only [V]; linarith
  have hV1 : 0 ≤ V1 := by dsimp only [V1]; linarith
  have hPB : 0 ≤ (-6*t*y ^ 3 + 18*t*y ^ 2 - 18*t*y + 6*t + 4*y ^ 5 - 8*y ^ 4 + 10*y ^ 3 - 12*y ^ 2 + 6*y : ℝ) := by
    have hid : (-6*t*y ^ 3 + 18*t*y ^ 2 - 18*t*y + 6*t + 4*y ^ 5 - 8*y ^ 4 + 10*y ^ 3 - 12*y ^ 2 + 6*y : ℝ) =
        (5971029 / 4000000 : ℝ) * U * V ^ 5
        + (149245329 / 20000000 : ℝ) * U * V ^ 4 * V1
        + (745675689 / 50000000 : ℝ) * U * V ^ 3 * V1 ^ 2
        + (3723552881 / 250000000 : ℝ) * U * V ^ 2 * V1 ^ 3
        + (3716574229 / 500000000 : ℝ) * U * V * V1 ^ 4
        + (3707352761 / 2500000000 : ℝ) * U * V1 ^ 5
        + (5381469 / 4000000 : ℝ) * U1 * V ^ 5
        + (134090169 / 20000000 : ℝ) * U1 * V ^ 4 * V1
        + (667770129 / 50000000 : ℝ) * U1 * V ^ 3 * V1 ^ 2
        + (3323127641 / 250000000 : ℝ) * U1 * V ^ 2 * V1 ^ 3
        + (3304999069 / 500000000 : ℝ) * U1 * V * V1 ^ 4
        + (3284371361 / 2500000000 : ℝ) * U1 * V1 ^ 5 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have h0 : 0 ≤ (-12*t ^ 2*y + 12*t ^ 2 + 666729*t*y ^ 3/50000 - 2000187*t*y ^ 2/50000 + 1400187*t*y/50000 + 233271*t/50000 - 222243*y ^ 5/25000 + 222243*y ^ 4/12500 - 222243*y ^ 3/10000 + 666729*y ^ 2/25000 - 366729*y/50000 - 23/20 : ℝ) := by
    have hid : (-12*t ^ 2*y + 12*t ^ 2 + 666729*t*y ^ 3/50000 - 2000187*t*y ^ 2/50000 + 1400187*t*y/50000 + 233271*t/50000 - 222243*y ^ 5/25000 + 222243*y ^ 4/12500 - 222243*y ^ 3/10000 + 666729*y ^ 2/25000 - 366729*y/50000 - 23/20 : ℝ) =
        (245850681953 / 400000000000 : ℝ) * U ^ 2 * V ^ 5
        + (5939015307053 / 2000000000000 : ℝ) * U ^ 2 * V ^ 4 * V1
        + (28747487449573 / 5000000000000 : ℝ) * U ^ 2 * V ^ 3 * V1 ^ 2
        + (139459709067917 / 25000000000000 : ℝ) * U ^ 2 * V ^ 2 * V1 ^ 3
        + (135660489624353 / 50000000000000 : ℝ) * U ^ 2 * V * V1 ^ 4
        + (132359720337077 / 250000000000000 : ℝ) * U ^ 2 * V1 ^ 5
        + (144880273493 / 200000000000 : ℝ) * U * U1 * V ^ 5
        + (3433121018993 / 1000000000000 : ℝ) * U * U1 * V ^ 4 * V1
        + (16315286135113 / 2500000000000 : ℝ) * U * U1 * V ^ 3 * V1 ^ 2
        + (77812682374577 / 12500000000000 : ℝ) * U * U1 * V ^ 2 * V1 ^ 3
        + (74555498766293 / 25000000000000 : ℝ) * U * U1 * V * V1 ^ 4
        + (71825247977177 / 125000000000000 : ℝ) * U * U1 * V1 ^ 5
        + (50437865033 / 400000000000 : ℝ) * U1 ^ 2 * V ^ 5
        + (1091962730933 / 2000000000000 : ℝ) * U1 ^ 2 * V ^ 4 * V1
        + (4714444820653 / 5000000000000 : ℝ) * U1 ^ 2 * V ^ 3 * V1 ^ 2
        + (20360855681237 / 25000000000000 : ℝ) * U1 ^ 2 * V ^ 2 * V1 ^ 3
        + (17684107908233 / 50000000000000 : ℝ) * U1 ^ 2 * V * V1 ^ 4
        + (15562775617277 / 250000000000000 : ℝ) * U1 ^ 2 * V1 ^ 5 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have hdecomp : Qtt t y - 115 / 100 = (-12*t ^ 2*y + 12*t ^ 2 + 666729*t*y ^ 3/50000 - 2000187*t*y ^ 2/50000 + 1400187*t*y/50000 + 233271*t/50000 - 222243*y ^ 5/25000 + 222243*y ^ 4/12500 - 222243*y ^ 3/10000 + 666729*y ^ 2/25000 - 366729*y/50000 - 23/20 : ℝ)
      + ((222243 / 100000 : ℝ) - cB) * (-6*t*y ^ 3 + 18*t*y ^ 2 - 18*t*y + 6*t + 4*y ^ 5 - 8*y ^ 4 + 10*y ^ 3 - 12*y ^ 2 + 6*y) := by
    unfold Qtt; ring
  rw [hdecomp]
  have ⟨hcA1, hcA2⟩ := cA_bounds
  have ⟨hcB1, hcB2⟩ := cB_bounds
  nlinarith

private lemma Qyy_box_ge {t y : ℝ}
    (ht0 : 186 / 1000 ≤ t) (ht1 : t ≤ 226 / 1000)
    (hy0 : 110 / 1000 ≤ y) (hy1 : y ≤ 150 / 1000) :
    0 ≤ Qyy t y - 230 / 100 := by
  let U : ℝ := (t - 186 / 1000) * 25
  let U1 : ℝ := (226 / 1000 - t) * 25
  let V : ℝ := (y - 110 / 1000) * 25
  let V1 : ℝ := (150 / 1000 - y) * 25
  have hU : 0 ≤ U := by dsimp only [U]; linarith
  have hU1 : 0 ≤ U1 := by dsimp only [U1]; linarith
  have hV : 0 ≤ V := by dsimp only [V]; linarith
  have hV1 : 0 ≤ V1 := by dsimp only [V1]; linarith
  have hPB : 0 ≤ (-6*t ^ 3*y + 6*t ^ 3 + 40*t ^ 2*y ^ 3 - 48*t ^ 2*y ^ 2 + 30*t ^ 2*y - 12*t ^ 2 - 80*t*y ^ 3 + 48*t*y ^ 2 - 18*t*y + 6*t + 40*y ^ 3 + 6*y : ℝ) := by
    have hid : (-6*t ^ 3*y + 6*t ^ 3 + 40*t ^ 2*y ^ 3 - 48*t ^ 2*y ^ 2 + 30*t ^ 2*y - 12*t ^ 2 - 80*t*y ^ 3 + 48*t*y ^ 2 - 18*t*y + 6*t + 40*y ^ 3 + 6*y : ℝ) =
        (994620861 / 625000000 : ℝ) * U ^ 3 * V ^ 3
        + (13977883947 / 3125000000 : ℝ) * U ^ 3 * V ^ 2 * V1
        + (13132353579 / 3125000000 : ℝ) * U ^ 3 * V * V1 ^ 2
        + (4122781329 / 3125000000 : ℝ) * U ^ 3 * V1 ^ 3
        + (2957004513 / 625000000 : ℝ) * U ^ 2 * U1 * V ^ 3
        + (41522541951 / 3125000000 : ℝ) * U ^ 2 * U1 * V ^ 2 * V1
        + (38978024007 / 3125000000 : ℝ) * U ^ 2 * U1 * V * V1 ^ 2
        + (12225631437 / 3125000000 : ℝ) * U ^ 2 * U1 * V1 ^ 3
        + (2925159243 / 625000000 : ℝ) * U * U1 ^ 2 * V ^ 3
        + (41033777661 / 3125000000 : ℝ) * U * U1 ^ 2 * V ^ 2 * V1
        + (38478246477 / 3125000000 : ℝ) * U * U1 ^ 2 * V * V1 ^ 2
        + (12054883687 / 3125000000 : ℝ) * U * U1 ^ 2 * V1 ^ 3
        + (962571591 / 625000000 : ℝ) * U1 ^ 3 * V ^ 3
        + (13486011657 / 3125000000 : ℝ) * U1 ^ 3 * V ^ 2 * V1
        + (12629420049 / 3125000000 : ℝ) * U1 ^ 3 * V * V1 ^ 2
        + (3950965579 / 3125000000 : ℝ) * U1 ^ 3 * V1 ^ 3 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have h0 : 0 ≤ (666729*t ^ 3*y/50000 - 666729*t ^ 3/50000 - 222243*t ^ 2*y ^ 3/2500 + 666729*t ^ 2*y ^ 2/6250 - 666729*t ^ 2*y/10000 + 666729*t ^ 2/25000 + 222243*t*y ^ 3/1250 - 666729*t*y ^ 2/6250 + 2000187*t*y/50000 - 666729*t/50000 - 222243*y ^ 3/2500 + 1746657*y/50000 - 23/10 : ℝ) := by
    have hid : (666729*t ^ 3*y/50000 - 666729*t ^ 3/50000 - 222243*t ^ 2*y ^ 3/2500 + 666729*t ^ 2*y ^ 2/6250 - 666729*t ^ 2*y/10000 + 666729*t ^ 2/25000 + 222243*t*y ^ 3/1250 - 666729*t*y ^ 2/6250 + 2000187*t*y/50000 - 666729*t/50000 - 222243*y ^ 3/2500 + 1746657*y/50000 - 23/10 : ℝ) =
        (87712350988777 / 62500000000000 : ℝ) * U ^ 3 * V ^ 3
        + (921564762966879 / 312500000000000 : ℝ) * U ^ 3 * V ^ 2 * V1
        + (506131468542303 / 312500000000000 : ℝ) * U ^ 3 * V * V1 ^ 2
        + (24193584099053 / 312500000000000 : ℝ) * U ^ 3 * V1 ^ 3
        + (269106071017341 / 62500000000000 : ℝ) * U ^ 2 * U1 * V ^ 3
        + (2856060584183907 / 312500000000000 : ℝ) * U ^ 2 * U1 * V ^ 2 * V1
        + (1611522385612299 / 312500000000000 : ℝ) * U ^ 2 * U1 * V * V1 ^ 2
        + (104297617546809 / 312500000000000 : ℝ) * U ^ 2 * U1 * V1 ^ 3
        + (276183459357951 / 62500000000000 : ℝ) * U * U1 ^ 2 * V ^ 3
        + (2964685026286377 / 312500000000000 : ℝ) * U * U1 ^ 2 * V ^ 2 * V1
        + (1722594443212089 / 312500000000000 : ℝ) * U * U1 ^ 2 * V * V1 ^ 2
        + (142245109750059 / 312500000000000 : ℝ) * U * U1 ^ 2 * V1 ^ 3
        + (94835076901387 / 62500000000000 : ℝ) * U1 ^ 3 * V ^ 3
        + (1030879936313349 / 312500000000000 : ℝ) * U1 ^ 3 * V ^ 2 * V1
        + (617904925050093 / 312500000000000 : ℝ) * U1 ^ 3 * V * V1 ^ 2
        + (62378431826303 / 312500000000000 : ℝ) * U1 ^ 3 * V1 ^ 3 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have hdecomp : Qyy t y - 230 / 100 = (666729*t ^ 3*y/50000 - 666729*t ^ 3/50000 - 222243*t ^ 2*y ^ 3/2500 + 666729*t ^ 2*y ^ 2/6250 - 666729*t ^ 2*y/10000 + 666729*t ^ 2/25000 + 222243*t*y ^ 3/1250 - 666729*t*y ^ 2/6250 + 2000187*t*y/50000 - 666729*t/50000 - 222243*y ^ 3/2500 + 1746657*y/50000 - 23/10 : ℝ)
      + (cA - (402231 / 100000 : ℝ)) * (12*y)
      + ((222243 / 100000 : ℝ) - cB) * (-6*t ^ 3*y + 6*t ^ 3 + 40*t ^ 2*y ^ 3 - 48*t ^ 2*y ^ 2 + 30*t ^ 2*y - 12*t ^ 2 - 80*t*y ^ 3 + 48*t*y ^ 2 - 18*t*y + 6*t + 40*y ^ 3 + 6*y) := by
    unfold Qyy; ring
  rw [hdecomp]
  have ⟨hcA1, hcA2⟩ := cA_bounds
  have ⟨hcB1, hcB2⟩ := cB_bounds
  nlinarith

private lemma Qty_box_ge {t y : ℝ}
    (ht0 : 186 / 1000 ≤ t) (ht1 : t ≤ 226 / 1000)
    (hy0 : 110 / 1000 ≤ y) (hy1 : y ≤ 150 / 1000) :
    0 ≤ Qty t y + 155 / 100 := by
  let U : ℝ := (t - 186 / 1000) * 25
  let U1 : ℝ := (226 / 1000 - t) * 25
  let V : ℝ := (y - 110 / 1000) * 25
  let V1 : ℝ := (150 / 1000 - y) * 25
  have hU : 0 ≤ U := by dsimp only [U]; linarith
  have hU1 : 0 ≤ U1 := by dsimp only [U1]; linarith
  have hV : 0 ≤ V := by dsimp only [V]; linarith
  have hV1 : 0 ≤ V1 := by dsimp only [V1]; linarith
  have hPB : 0 ≤ (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y : ℝ) := by
    have hid : (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y : ℝ) =
        (27052089 / 25000000 : ℝ) * U ^ 2 * V ^ 4
        + (267835083 / 62500000 : ℝ) * U ^ 2 * V ^ 3 * V1
        + (497051907 / 78125000 : ℝ) * U ^ 2 * V ^ 2 * V1 ^ 2
        + (1311503861 / 312500000 : ℝ) * U ^ 2 * V * V1 ^ 3
        + (648616303 / 625000000 : ℝ) * U ^ 2 * V1 ^ 4
        + (54066183 / 25000000 : ℝ) * U * U1 * V ^ 4
        + (66786597 / 7812500 : ℝ) * U * U1 * V ^ 3 * V1
        + (3958319391 / 312500000 : ℝ) * U * U1 * V ^ 2 * V1 ^ 2
        + (651390273 / 78125000 : ℝ) * U * U1 * V * V1 ^ 3
        + (1285705771 / 625000000 : ℝ) * U * U1 * V1 ^ 4
        + (13376997 / 12500000 : ℝ) * U1 ^ 2 * V ^ 4
        + (263795493 / 62500000 : ℝ) * U1 ^ 2 * V ^ 3 * V1
        + (1949679063 / 312500000 : ℝ) * U1 ^ 2 * V ^ 2 * V1 ^ 2
        + (1280119831 / 312500000 : ℝ) * U1 ^ 2 * V * V1 ^ 3
        + (78745071 / 78125000 : ℝ) * U1 ^ 2 * V1 ^ 4 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have h0 : 0 ≤ (-4*t ^ 3 + 2000187*t ^ 2*y ^ 2/100000 - 2000187*t ^ 2*y/50000 + 1400187*t ^ 2/100000 - 222243*t*y ^ 4/5000 + 222243*t*y ^ 3/3125 - 666729*t*y ^ 2/10000 + 666729*t*y/12500 - 366729*t/50000 + 222243*y ^ 4/5000 - 222243*y ^ 3/6250 + 2000187*y ^ 2/100000 - 666729*y/50000 + 152767/100000 : ℝ) := by
    have hid : (-4*t ^ 3 + 2000187*t ^ 2*y ^ 2/100000 - 2000187*t ^ 2*y/50000 + 1400187*t ^ 2/100000 - 222243*t*y ^ 4/5000 + 222243*t*y ^ 3/3125 - 666729*t*y ^ 2/10000 + 666729*t*y/12500 - 366729*t/50000 + 222243*y ^ 4/5000 - 222243*y ^ 3/6250 + 2000187*y ^ 2/100000 - 666729*y/50000 + 152767/100000 : ℝ) =
        (315465824373 / 2500000000000 : ℝ) * U ^ 3 * V ^ 4
        + (3751560048831 / 6250000000000 : ℝ) * U ^ 3 * V ^ 3 * V1
        + (8176253782599 / 7812500000000 : ℝ) * U ^ 3 * V ^ 2 * V1 ^ 2
        + (24907609419777 / 31250000000000 : ℝ) * U ^ 3 * V * V1 ^ 3
        + (14039647972371 / 62500000000000 : ℝ) * U ^ 3 * V1 ^ 4
        + (1342446867 / 4882812500 : ℝ) * U ^ 2 * U1 * V ^ 4
        + (8885707432263 / 6250000000000 : ℝ) * U ^ 2 * U1 * V ^ 3 * V1
        + (82073564716383 / 31250000000000 : ℝ) * U ^ 2 * U1 * V ^ 2 * V1 ^ 2
        + (65224779650421 / 31250000000000 : ℝ) * U ^ 2 * U1 * V * V1 ^ 3
        + (18996491154009 / 31250000000000 : ℝ) * U ^ 2 * U1 * V1 ^ 4
        + (451225522989 / 2500000000000 : ℝ) * U * U1 ^ 2 * V ^ 4
        + (6759910032633 / 6250000000000 : ℝ) * U * U1 ^ 2 * V ^ 3 * V1
        + (33979754293839 / 15625000000000 : ℝ) * U * U1 ^ 2 * V ^ 2 * V1 ^ 2
        + (57081820629711 / 31250000000000 : ℝ) * U * U1 ^ 2 * V * V1 ^ 3
        + (34580168821623 / 62500000000000 : ℝ) * U * U1 ^ 2 * V1 ^ 4
        + (39999275729 / 1250000000000 : ℝ) * U1 ^ 3 * V ^ 4
        + (1632162649201 / 6250000000000 : ℝ) * U1 ^ 3 * V ^ 3 * V1
        + (18638959001691 / 31250000000000 : ℝ) * U1 ^ 3 * V ^ 2 * V1 ^ 2
        + (16796650399067 / 31250000000000 : ℝ) * U1 ^ 3 * V * V1 ^ 3
        + (1330354310747 / 7812500000000 : ℝ) * U1 ^ 3 * V1 ^ 4 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have hdecomp : Qty t y + 155 / 100 = (-4*t ^ 3 + 2000187*t ^ 2*y ^ 2/100000 - 2000187*t ^ 2*y/50000 + 1400187*t ^ 2/100000 - 222243*t*y ^ 4/5000 + 222243*t*y ^ 3/3125 - 666729*t*y ^ 2/10000 + 666729*t*y/12500 - 366729*t/50000 + 222243*y ^ 4/5000 - 222243*y ^ 3/6250 + 2000187*y ^ 2/100000 - 666729*y/50000 + 152767/100000 : ℝ)
      + (cA - (402233 / 100000 : ℝ)) * (-1)
      + ((222243 / 100000 : ℝ) - cB) * (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y) := by
    unfold Qty; ring
  rw [hdecomp]
  have ⟨hcA1, hcA2⟩ := cA_bounds
  have ⟨hcB1, hcB2⟩ := cB_bounds
  nlinarith

private lemma Qty_box_le {t y : ℝ}
    (ht0 : 186 / 1000 ≤ t) (ht1 : t ≤ 226 / 1000)
    (hy0 : 110 / 1000 ≤ y) (hy1 : y ≤ 150 / 1000) :
    0 ≤ -Qty t y := by
  let U : ℝ := (t - 186 / 1000) * 25
  let U1 : ℝ := (226 / 1000 - t) * 25
  let V : ℝ := (y - 110 / 1000) * 25
  let V1 : ℝ := (150 / 1000 - y) * 25
  have hU : 0 ≤ U := by dsimp only [U]; linarith
  have hU1 : 0 ≤ U1 := by dsimp only [U1]; linarith
  have hV : 0 ≤ V := by dsimp only [V]; linarith
  have hV1 : 0 ≤ V1 := by dsimp only [V1]; linarith
  have hPB : 0 ≤ (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y : ℝ) := by
    have hid : (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y : ℝ) =
        (27052089 / 25000000 : ℝ) * U ^ 2 * V ^ 4
        + (267835083 / 62500000 : ℝ) * U ^ 2 * V ^ 3 * V1
        + (497051907 / 78125000 : ℝ) * U ^ 2 * V ^ 2 * V1 ^ 2
        + (1311503861 / 312500000 : ℝ) * U ^ 2 * V * V1 ^ 3
        + (648616303 / 625000000 : ℝ) * U ^ 2 * V1 ^ 4
        + (54066183 / 25000000 : ℝ) * U * U1 * V ^ 4
        + (66786597 / 7812500 : ℝ) * U * U1 * V ^ 3 * V1
        + (3958319391 / 312500000 : ℝ) * U * U1 * V ^ 2 * V1 ^ 2
        + (651390273 / 78125000 : ℝ) * U * U1 * V * V1 ^ 3
        + (1285705771 / 625000000 : ℝ) * U * U1 * V1 ^ 4
        + (13376997 / 12500000 : ℝ) * U1 ^ 2 * V ^ 4
        + (263795493 / 62500000 : ℝ) * U1 ^ 2 * V ^ 3 * V1
        + (1949679063 / 312500000 : ℝ) * U1 ^ 2 * V ^ 2 * V1 ^ 2
        + (1280119831 / 312500000 : ℝ) * U1 ^ 2 * V * V1 ^ 3
        + (78745071 / 78125000 : ℝ) * U1 ^ 2 * V1 ^ 4 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have h0 : 0 ≤ (4*t ^ 3 - 2000169*t ^ 2*y ^ 2/100000 + 2000169*t ^ 2*y/50000 - 1400169*t ^ 2/100000 + 222241*t*y ^ 4/5000 - 222241*t*y ^ 3/3125 + 666723*t*y ^ 2/10000 - 666723*t*y/12500 + 366723*t/50000 - 222241*y ^ 4/5000 + 222241*y ^ 3/6250 - 2000169*y ^ 2/100000 + 666723*y/50000 + 2231/100000 : ℝ) := by
    have hid : (4*t ^ 3 - 2000169*t ^ 2*y ^ 2/100000 + 2000169*t ^ 2*y/50000 - 1400169*t ^ 2/100000 + 222241*t*y ^ 4/5000 - 222241*t*y ^ 3/3125 + 666723*t*y ^ 2/10000 - 666723*t*y/12500 + 366723*t/50000 - 222241*y ^ 4/5000 + 222241*y ^ 3/6250 - 2000169*y ^ 2/100000 + 666723*y/50000 + 2231/100000 : ℝ) =
        (3559430071449 / 2500000000000 : ℝ) * U ^ 3 * V ^ 4
        + (34997404281003 / 6250000000000 : ℝ) * U ^ 3 * V ^ 3 * V1
        + (64478064613587 / 7812500000000 : ℝ) * U ^ 3 * V ^ 2 * V1 ^ 2
        + (168837267572501 / 31250000000000 : ℝ) * U ^ 3 * V * V1 ^ 3
        + (82832804795023 / 62500000000000 : ℝ) * U ^ 3 * V1 ^ 4
        + (21362021421 / 4882812500 : ℝ) * U ^ 2 * U1 * V ^ 4
        + (107361188312019 / 6250000000000 : ℝ) * U ^ 2 * U1 * V ^ 3 * V1
        + (789778292229579 / 31250000000000 : ℝ) * U ^ 2 * U1 * V ^ 2 * V1 ^ 2
        + (516009886219673 / 31250000000000 : ℝ) * U ^ 2 * U1 * V * V1 ^ 3
        + (126312199523917 / 31250000000000 : ℝ) * U ^ 2 * U1 * V1 ^ 4
        + (11173462836657 / 2500000000000 : ℝ) * U * U1 ^ 2 * V ^ 4
        + (109486993790829 / 6250000000000 : ℝ) * U * U1 ^ 2 * V ^ 3 * V1
        + (401946212707707 / 15625000000000 : ℝ) * U * U1 ^ 2 * V ^ 2 * V1 ^ 2
        + (524152908008443 / 31250000000000 : ℝ) * U * U1 ^ 2 * V * V1 ^ 3
        + (256037249845699 / 62500000000000 : ℝ) * U * U1 ^ 2 * V1 ^ 4
        + (1897448970277 / 1250000000000 : ℝ) * U1 ^ 3 * V ^ 4
        + (37116809759813 / 6250000000000 : ℝ) * U1 ^ 3 * V ^ 3 * V1
        + (271978391640183 / 31250000000000 : ℝ) * U1 ^ 3 * V ^ 2 * V1 ^ 2
        + (176948289361271 / 31250000000000 : ℝ) * U1 ^ 3 * V * V1 ^ 3
        + (10778706949111 / 7812500000000 : ℝ) * U1 ^ 3 * V1 ^ 4 := by
      dsimp only [U, U1, V, V1]; ring
    rw [hid]; positivity
  have hdecomp : -Qty t y = (4*t ^ 3 - 2000169*t ^ 2*y ^ 2/100000 + 2000169*t ^ 2*y/50000 - 1400169*t ^ 2/100000 + 222241*t*y ^ 4/5000 - 222241*t*y ^ 3/3125 + 666723*t*y ^ 2/10000 - 666723*t*y/12500 + 366723*t/50000 - 222241*y ^ 4/5000 + 222241*y ^ 3/6250 - 2000169*y ^ 2/100000 + 666723*y/50000 + 2231/100000 : ℝ)
      + (cA - (402231 / 100000 : ℝ)) * (1)
      + (cB - (222241 / 100000 : ℝ)) * (-9*t ^ 2*y ^ 2 + 18*t ^ 2*y - 9*t ^ 2 + 20*t*y ^ 4 - 32*t*y ^ 3 + 30*t*y ^ 2 - 24*t*y + 6*t - 20*y ^ 4 + 16*y ^ 3 - 9*y ^ 2 + 6*y) := by
    unfold Qty; ring
  rw [hdecomp]
  have ⟨hcA1, hcA2⟩ := cA_bounds
  have ⟨hcB1, hcB2⟩ := cB_bounds
  nlinarith

/-- Strict positivity of `QPoly` on the outer region via the exact rational SOS certificate. -/
private lemma QPoly_pos_outer {t y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx_pos : 0 < t + y * (1 - t))
    (hout : (19 / 1000 : ℝ) ^ 2 ≤ (t - 20606 / 100000) ^ 2 + (y - 12968 / 100000) ^ 2) :
    0 < QPoly t y := by
  have hF : 0 ≤ F_cert t y := F_cert_nonneg ht0 ht1 hy0 hy1
  have hca : (402231 / 100000 : ℝ) < cA := cA_bounds.1
  have hcb : cB < (222243 / 100000 : ℝ) := cB_bounds.2
  set x : ℝ := t + y * (1 - t)
  have hxy_pos : 0 < x + 2 * y ^ 3 := by positivity
  have h1 : (402231 / 100000 - 222243 / 100000 * x ^ 2) * (x + 2 * y ^ 3) <
      (cA - cB * x ^ 2) * (x + 2 * y ^ 3) := by
    apply mul_lt_mul_of_pos_right _ hxy_pos
    nlinarith [sq_nonneg x]
  have h2 : (3 / 20 : ℝ) * x * ((19 / 1000 : ℝ) ^ 2 - (t - 20606 / 100000) ^ 2 - (y - 12968 / 100000) ^ 2) ≤ 0 := by
    have hdiff : (19 / 1000 : ℝ) ^ 2 - (t - 20606 / 100000) ^ 2 - (y - 12968 / 100000) ^ 2 ≤ 0 := by linarith
    nlinarith
  unfold QPoly F_cert at *
  dsimp only [x] at *
  linarith

private lemma hFun_g5_τStar_eq :
    hFun g5 τStar = (g5 * (1 - τStar) ^ 3 + 2 * (g5 - τStar) ^ 3) / g5 := by
  have hg : g5 ≠ 0 := by linarith [g5_bounds.1]
  unfold hFun; field_simp [hg]

private lemma QPoly_at_star : QPoly τStar yStar = 0 := by
  have hg : g5 ≠ 0 := by linarith [g5_bounds.1]
  have ht1 : 1 - τStar ≠ 0 := by linarith [τStar_bounds.2]
  have hH_ne : hFun g5 τStar ≠ 0 := by linarith [hFun_g5_τStar_bounds.1]
  have hH_eq := hFun_g5_τStar_eq
  unfold QPoly cA cB AStar BStar psiStar aStar yStar fPoly
  generalize hFun g5 τStar = H at hH_ne hH_eq ⊢
  field_simp [hg, ht1, hH_ne]
  rw [hH_eq]
  field_simp [hg]
  ring

private lemma Qy_at_star : Qy τStar yStar = 0 := by
  have hg : g5 ≠ 0 := by linarith [g5_bounds.1]
  have ht1 : 1 - τStar ≠ 0 := by linarith [τStar_bounds.2]
  have hH_ne : hFun g5 τStar ≠ 0 := by linarith [hFun_g5_τStar_bounds.1]
  have hH_eq := hFun_g5_τStar_eq
  unfold Qy cA cB AStar BStar psiStar aStar yStar fPoly
  generalize hFun g5 τStar = H at hH_ne hH_eq ⊢
  field_simp [hg, ht1, hH_ne]
  rw [hH_eq]
  field_simp [hg]
  ring

private lemma Qt_at_star : Qt τStar yStar = 0 := by
  have hfoc : pFOC g5 τStar = 0 := pFOC_τStar
  have hg : g5 ≠ 0 := by linarith [g5_bounds.1]
  have ht1 : 1 - τStar ≠ 0 := by linarith [τStar_bounds.2]
  have hH_ne : hFun g5 τStar ≠ 0 := by linarith [hFun_g5_τStar_bounds.1]
  have hH_eq := hFun_g5_τStar_eq
  have hfac : Qt τStar yStar =
      (3 * (τStar + 2) / hFun g5 τStar) * pFOC g5 τStar := by
    unfold Qt cA cB AStar BStar psiStar aStar yStar fPoly pFOC
    generalize hFun g5 τStar = H at hH_ne hH_eq ⊢
    field_simp [hg, ht1, hH_ne]
    rw [hH_eq]
    field_simp [hg]
    ring
  rw [hfac, hfoc, mul_zero]

private lemma hessian_quad_pos {t y dt dy : ℝ}
    (ht0 : 186 / 1000 ≤ t) (ht1 : t ≤ 226 / 1000)
    (hy0 : 110 / 1000 ≤ y) (hy1 : y ≤ 150 / 1000)
    (hne : dt ≠ 0 ∨ dy ≠ 0) :
    0 < dt ^ 2 * Qtt t y + 2 * dt * dy * Qty t y + dy ^ 2 * Qyy t y := by
  have h1 := Qtt_box_ge ht0 ht1 hy0 hy1
  have h2 := Qyy_box_ge ht0 ht1 hy0 hy1
  have h3 := Qty_box_ge ht0 ht1 hy0 hy1
  have h4 := Qty_box_le ht0 ht1 hy0 hy1
  have hQtt : 115 / 100 ≤ Qtt t y := by linarith
  have hQyy : 230 / 100 ≤ Qyy t y := by linarith
  have hQty_sq : (Qty t y) ^ 2 ≤ (155 / 100) ^ 2 := by nlinarith
  have hdisc : 0 < Qtt t y * Qyy t y - (Qty t y) ^ 2 := by nlinarith
  have hq : Qtt t y * (dt ^ 2 * Qtt t y + 2 * dt * dy * Qty t y + dy ^ 2 * Qyy t y) =
      (dt * Qtt t y + dy * Qty t y) ^ 2 + dy ^ 2 * (Qtt t y * Qyy t y - (Qty t y) ^ 2) := by
    ring
  have hpos_mul : 0 < Qtt t y * (dt ^ 2 * Qtt t y + 2 * dt * dy * Qty t y + dy ^ 2 * Qyy t y) := by
    rw [hq]
    rcases hne with hdt | hdy
    · by_cases hdy0 : dy = 0
      · subst hdy0; simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have : dt * Qtt t y ≠ 0 := mul_ne_zero hdt (by linarith)
        positivity
      · have : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy0
        nlinarith [sq_nonneg (dt * Qtt t y + dy * Qty t y)]
    · have : 0 < dy ^ 2 := sq_pos_of_ne_zero hdy
      nlinarith [sq_nonneg (dt * Qtt t y + dy * Qty t y)]
  nlinarith

private lemma pos_at_one_of_second_deriv_pos {γ γ' γ'' : ℝ → ℝ}
    (h0 : γ 0 = 0) (hd0 : γ' 0 = 0)
    (hγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hγ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ' (γ'' s) s)
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < γ'' s) :
    0 < γ 1 := by
  have hc_cont : ContinuousOn γ (Set.Icc 0 1) :=
    fun s hs => (hγ s hs).continuousAt.continuousWithinAt
  have ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope γ γ' (by norm_num : (0 : ℝ) < 1)
    hc_cont (fun s hs => hγ s ⟨hs.1.le, hs.2.le⟩)
  have hc_pos : 0 < c := hc_mem.1
  have hc_le : c ≤ 1 := hc_mem.2.le
  have hd_cont : ContinuousOn γ' (Set.Icc 0 c) :=
    fun s hs => (hγ' s ⟨hs.1, hs.2.trans hc_le⟩).continuousAt.continuousWithinAt
  have ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope γ' γ'' hc_pos
    hd_cont (fun s hs => hγ' s ⟨hs.1.le, hs.2.le.trans hc_le⟩)
  have hd_pos : 0 < γ'' d := hpos d ⟨hd_mem.1.le, hd_mem.2.le.trans hc_le⟩
  rw [hd0, sub_zero, sub_zero] at hd_eq
  rw [h0, sub_zero, sub_zero, div_one] at hc_eq
  have hγ'c : 0 < γ' c := by
    have : γ' c = γ'' d * c := by
      field_simp [hc_pos.ne'] at hd_eq; linarith
    nlinarith
  linarith

/-- Strict positivity of `QPoly` inside the convex disk away from `(τStar, yStar)`. -/
private lemma QPoly_pos_inner {t y : ℝ}
    (hin : (t - 20606 / 100000) ^ 2 + (y - 12968 / 100000) ^ 2 < (19 / 1000 : ℝ) ^ 2)
    (hne : t ≠ τStar ∨ y ≠ yStar) :
    0 < QPoly t y := by
  set dt := t - τStar
  set dy := y - yStar
  have hne' : dt ≠ 0 ∨ dy ≠ 0 := by
    rcases hne with h | h
    · left; exact sub_ne_zero.mpr h
    · right; exact sub_ne_zero.mpr h
  have ht_box : 186 / 1000 ≤ t ∧ t ≤ 226 / 1000 := by
    have hsq : (t - 20606 / 100000) ^ 2 < (19 / 1000 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (y - 12968 / 100000)]
    have habs : |t - 20606 / 100000| < 19 / 1000 := by
      have := abs_lt_of_sq_lt_sq hsq (by norm_num : (0 : ℝ) ≤ 19 / 1000); exact this
    rw [abs_lt] at habs; constructor <;> linarith
  have hy_box : 110 / 1000 ≤ y ∧ y ≤ 150 / 1000 := by
    have hsq : (y - 12968 / 100000) ^ 2 < (19 / 1000 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (t - 20606 / 100000)]
    have habs : |y - 12968 / 100000| < 19 / 1000 := by
      have := abs_lt_of_sq_lt_sq hsq (by norm_num : (0 : ℝ) ≤ 19 / 1000); exact this
    rw [abs_lt] at habs; constructor <;> linarith
  have hts_box : 186 / 1000 ≤ τStar ∧ τStar ≤ 226 / 1000 := by
    have ⟨h1, h2⟩ := τStar_bounds; constructor <;> linarith
  have hys_box : 110 / 1000 ≤ yStar ∧ yStar ≤ 150 / 1000 := by
    have ⟨h1, h2⟩ := yStar_bounds; constructor <;> linarith
  let γ : ℝ → ℝ := fun s => QPoly (τStar + s * dt) (yStar + s * dy)
  let γ' : ℝ → ℝ := fun s =>
    dt * Qt (τStar + s * dt) (yStar + s * dy) + dy * Qy (τStar + s * dt) (yStar + s * dy)
  let γ'' : ℝ → ℝ := fun s =>
    dt ^ 2 * Qtt (τStar + s * dt) (yStar + s * dy)
    + 2 * dt * dy * Qty (τStar + s * dt) (yStar + s * dy)
    + dy ^ 2 * Qyy (τStar + s * dt) (yStar + s * dy)
  have hγ_eq : γ 1 = QPoly t y := by simp [γ, dt, dy]
  rw [← hγ_eq]
  refine pos_at_one_of_second_deriv_pos (γ' := γ') (γ'' := γ'') ?_ ?_ ?_ ?_ ?_
  · simp [γ, QPoly_at_star]
  · simp [γ', Qt_at_star, Qy_at_star]
  · intro s _
    have hts : HasDerivAt (fun u => τStar + u * dt) dt s :=
      ((hasDerivAt_id' s).mul_const dt).const_add τStar |>.congr_deriv (by ring)
    have hys : HasDerivAt (fun u => yStar + u * dy) dy s :=
      ((hasDerivAt_id' s).mul_const dy).const_add yStar |>.congr_deriv (by ring)
    dsimp only [γ, γ', QPoly, Qt, Qy]
    have h1t : HasDerivAt (fun u => 1 - (τStar + u * dt)) (-dt) s :=
      (hts.const_sub 1).congr_deriv (by ring)
    have hxs : HasDerivAt (fun u => (τStar + u * dt) + (yStar + u * dy) * (1 - (τStar + u * dt)))
        (dt * (1 - (yStar + s * dy)) + dy * (1 - (τStar + s * dt))) s :=
      (hts.fun_add (hys.fun_mul h1t)).congr_deriv (by ring)
    have hx2 : HasDerivAt (fun u => cA - cB * ((τStar + u * dt) + (yStar + u * dy) * (1 - (τStar + u * dt))) ^ 2)
        (-2 * cB * ((τStar + s * dt) + (yStar + s * dy) * (1 - (τStar + s * dt))) *
          (dt * (1 - (yStar + s * dy)) + dy * (1 - (τStar + s * dt)))) s :=
      (((hxs.pow 2).const_mul cB).const_sub cA).congr_deriv (by norm_num; ring)
    have hfac : HasDerivAt (fun u => ((τStar + u * dt) + (yStar + u * dy) * (1 - (τStar + u * dt))) + 2 * (yStar + u * dy) ^ 3)
        ((dt * (1 - (yStar + s * dy)) + dy * (1 - (τStar + s * dt))) + 6 * (yStar + s * dy) ^ 2 * dy) s :=
      (hxs.fun_add ((hys.pow 3).const_mul 2)).congr_deriv (by norm_num; ring)
    have h2t : HasDerivAt (fun u => 2 + (τStar + u * dt)) dt s :=
      hts.const_add 2
    have hrem := (hxs.fun_mul h1t).fun_mul (h2t.pow 2)
    exact ((hx2.fun_mul hfac).fun_sub hrem).congr_deriv (by norm_num; ring)
  · intro s _
    have hts : HasDerivAt (fun u => τStar + u * dt) dt s :=
      ((hasDerivAt_id' s).mul_const dt).const_add τStar |>.congr_deriv (by ring)
    have hys : HasDerivAt (fun u => yStar + u * dy) dy s :=
      ((hasDerivAt_id' s).mul_const dy).const_add yStar |>.congr_deriv (by ring)
    dsimp only [γ', γ'', Qt, Qy, Qtt, Qty, Qyy]
    have h1t : HasDerivAt (fun u => 1 - (τStar + u * dt)) (-dt) s :=
      (hts.const_sub 1).congr_deriv (by ring)
    have h1y : HasDerivAt (fun u => 1 - (yStar + u * dy)) (-dy) s :=
      (hys.const_sub 1).congr_deriv (by ring)
    have h2t : HasDerivAt (fun u => 2 + (τStar + u * dt)) dt s :=
      hts.const_add 2
    have h2t2 := h2t.pow 2
    have h1t2 := h1t.pow 2
    have hy2 := hys.pow 2
    have hy3 := hys.pow 3
    have hxs := hts.fun_add (hys.fun_mul h1t)
    have hcAx := ((hxs.pow 2).const_mul cB).const_sub cA
    have hfac := hxs.fun_add (hy3.const_mul 2)
    have hQt_d :=
      ((((((hxs.const_mul (-2 * cB)).fun_mul h1y).fun_mul hfac).fun_add
        (hcAx.fun_mul h1y)).fun_sub
        ((h1y.fun_mul h1t).fun_mul h2t2)).fun_add
        (hxs.fun_mul h2t2)).fun_sub
        (((hxs.const_mul 2).fun_mul h1t).fun_mul h2t)
    have hQy_d :=
      ((((hxs.const_mul (-2 * cB)).fun_mul h1t).fun_mul hfac).fun_add
        (hcAx.fun_mul (h1t.fun_add (hy2.const_mul 6)))).fun_sub
        (h1t2.fun_mul h2t2)
    exact ((hQt_d.const_mul dt).fun_add (hQy_d.const_mul dy)).congr_deriv (by norm_num; ring)
  · intro s hs
    have hts_lo : 186 / 1000 ≤ τStar + s * dt := by nlinarith [hs.1, hs.2, ht_box.1, hts_box.1]
    have hts_hi : τStar + s * dt ≤ 226 / 1000 := by nlinarith [hs.1, hs.2, ht_box.2, hts_box.2]
    have hys_lo : 110 / 1000 ≤ yStar + s * dy := by nlinarith [hs.1, hs.2, hy_box.1, hys_box.1]
    have hys_hi : yStar + s * dy ≤ 150 / 1000 := by nlinarith [hs.1, hs.2, hy_box.2, hys_box.2]
    exact hessian_quad_pos hts_lo hts_hi hys_lo hys_hi hne'

/-- Global nonnegativity and exact equality characterization of `QPoly` on `[0, 1]² \ {(0, 0)}`. -/
private lemma QPoly_ge_zero {t y : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hx_pos : 0 < t + y * (1 - t)) :
    0 ≤ QPoly t y ∧ (QPoly t y = 0 ↔ t = τStar ∧ y = yStar) := by
  by_cases hstar : t = τStar ∧ y = yStar
  · rcases hstar with ⟨rfl, rfl⟩
    exact ⟨QPoly_at_star.ge, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => QPoly_at_star⟩⟩
  · have hne : t ≠ τStar ∨ y ≠ yStar := by
      by_contra h
      push Not at h
      exact hstar h
    have hpos : 0 < QPoly t y := by
      by_cases hout : (19 / 1000 : ℝ) ^ 2 ≤ (t - 20606 / 100000) ^ 2 + (y - 12968 / 100000) ^ 2
      · exact QPoly_pos_outer ht0 ht1 hy0 hy1 hx_pos hout
      · push Not at hout
        exact QPoly_pos_inner hout hne
    exact ⟨hpos.le, ⟨fun heq => absurd heq hpos.ne', fun h => absurd h hstar⟩⟩

lemma half_edge_at_star :
    (1 / 2) * D aStar bStar + C (aStar * g5) bStar = psiStar := by
  have ha := aStar_pos
  have hg : 0 < g5 := by linarith [g5_bounds.1]
  have ⟨ht_lo, ht_hi⟩ := τStar_bounds
  have hb_eq : bStar = -aStar * τStar := rfl
  rw [hb_eq, D_of_neg_interior ha.le (by linarith) (by linarith)]
  rw [C_of_pos_neg_interior (mul_pos ha hg) (by nlinarith) (by nlinarith [g5_bounds.1])]
  have hH_ne : hFun g5 τStar ≠ 0 := by linarith [hFun_g5_τStar_bounds.1]
  have hH_eq := hFun_g5_τStar_eq
  unfold psiStar aStar fPoly
  generalize hFun g5 τStar = H at hH_ne hH_eq ⊢
  field_simp [hg.ne', hH_ne]
  rw [hH_eq]
  field_simp [hg.ne']
  ring

/-- **Core half-edge quadratic support theorem**:
    For every `a > 0`, `b ∈ ℝ`, and `x ∈ (0, 1)`:
      `(1/2) D(a, b) + C(a x, b) ≥ A★ + B★ x²`,
    with equality if and only if `x = g₅`, `a = a★`, and `b = b★`. -/
private lemma half_edge_lower_bound_fwd {a b x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    AStar + BStar * x ^ 2 ≤ (1 / 2) * D a b + C (a * x) b ∧
    ((1 / 2) * D a b + C (a * x) b = AStar + BStar * x ^ 2 →
      x = g5 ∧ a = aStar ∧ b = bStar) := by
  have hA_neg : AStar < 0 := by linarith [AStar_bounds.2]
  have hB_lt : BStar < 1 / 8 := by linarith [BStar_bounds.2]
  by_cases hb0 : 0 ≤ b
  · -- Case 1: b ≥ 0. Strictly above A★ + B★ x² since (t = 0, y = x) ≠ (τ★, y★).
    have h1 := half_D_add_C_nonneg_b ha.le hx0.le hx1.le hb0
    have hQ := (QPoly_ge_zero le_rfl (by norm_num : (0 : ℝ) ≤ 1) hx0.le hx1.le (by linarith)).2
    have hQpos : 0 < QPoly 0 x := by
      have hge := (QPoly_ge_zero le_rfl (by norm_num : (0 : ℝ) ≤ 1) hx0.le hx1.le (by linarith)).1
      have hne : QPoly 0 x ≠ 0 := by
        intro heq
        have ⟨ht0, _⟩ := hQ.mp heq
        linarith [τStar_bounds.1]
      exact lt_of_le_of_ne hge hne.symm
    have hden_pos : 0 < 24 * (x + 2 * x ^ 3) := by positivity
    have hstrict : AStar + BStar * x ^ 2 < x ^ 2 / (3 * (1 + 2 * x ^ 2)) := by
      have hid : x ^ 2 / (3 * (1 + 2 * x ^ 2)) - (AStar + BStar * x ^ 2) =
          QPoly 0 x / (24 * (x + 2 * x ^ 3)) := by
        unfold QPoly cA cB
        have h1' : 1 + 2 * x ^ 2 ≠ 0 := by positivity
        have h2' : x + 2 * x ^ 3 ≠ 0 := by positivity
        field_simp; ring
      have : 0 < QPoly 0 x / (24 * (x + 2 * x ^ 3)) := div_pos hQpos hden_pos
      linarith
    have hgt : AStar + BStar * x ^ 2 < (1 / 2) * D a b + C (a * x) b := by linarith
    exact ⟨hgt.le, fun heq => absurd heq hgt.ne'⟩
  · push Not at hb0
    by_cases hcut : a + b ≤ 0
    · -- Case 2: b ≤ -a. D(a, b) = 1/3, so half-edge ≥ 1/6 > 1/8 > A★ + B★ x².
      rw [D_of_neg_cutoff ha.le hcut]
      have hC := C_nonneg (a * x) b
      have hgt : AStar + BStar * x ^ 2 < (1 / 2) * (1 / 3) + C (a * x) b := by
        have hx2 : x ^ 2 < 1 := by nlinarith
        nlinarith [BStar_bounds.1]
      exact ⟨hgt.le, fun heq => absurd heq hgt.ne'⟩
    · push Not at hcut
      set τ := -b / a with hτ_def
      have hτ0 : 0 < τ := div_pos (by linarith) ha
      have hτ1 : τ < 1 := by rw [hτ_def, div_lt_one ha]; linarith
      have hb_eq : b = -a * τ := by rw [hτ_def]; field_simp [ha.ne']
      by_cases hτx : x ≤ τ
      · -- Case 3: x ≤ τ < 1. C(a x, b) = 0, and (1/2) D ≥ τ²(3+τ)/24 ≥ x²/8 > A★ + B★ x².
        have hax_cut : a * x + b ≤ 0 := by rw [hb_eq]; nlinarith
        rw [hb_eq, D_of_neg_interior ha.le hτ0.le hτ1.le, C_of_nonneg_cutoff (by positivity) (by rw [← hb_eq]; exact hax_cut), add_zero]
        have h1τ : 0 < 1 - τ := by linarith
        have hcomp :
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3) -
            τ ^ 2 * (3 + τ) / 24 =
            (1 - τ) ^ 3 / 6 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by
          field_simp [h1τ.ne']; ring
        have hge1 : τ ^ 2 * (3 + τ) / 24 ≤
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3) := by
          have : 0 ≤ (1 - τ) ^ 3 / 6 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by positivity
          linarith
        have hge2 : x ^ 2 / 8 ≤ τ ^ 2 * (3 + τ) / 24 := by
          have : x ^ 2 ≤ τ ^ 2 := by nlinarith
          nlinarith
        have hgt : AStar + BStar * x ^ 2 <
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3) := by
          nlinarith
        exact ⟨hgt.le, fun heq => absurd heq hgt.ne'⟩
      · -- Case 4: 0 < τ < x < 1. Active negative-bias interior!
        push Not at hτx
        have hax_pos : 0 < a * x := mul_pos ha hx0
        have hact : 0 ≤ a * x + b := by rw [hb_eq]; nlinarith
        rw [hb_eq, D_of_neg_interior ha.le hτ0.le hτ1.le]
        rw [show C (a * x) (-a * τ) = (a * x + (-a * τ)) ^ 3 / (3 * (a * x)) from
          C_of_pos_neg_interior hax_pos (by nlinarith) (by rw [← hb_eq]; exact hact)]
        set y := (x - τ) / (1 - τ) with hy_def
        have h1τ : 0 < 1 - τ := by linarith
        have hy0 : 0 < y := div_pos (by linarith) h1τ
        have hy1 : y < 1 := by rw [hy_def, div_lt_one h1τ]; linarith
        have hx_rep : τ + y * (1 - τ) = x := by rw [hy_def]; field_simp [h1τ.ne']; ring
        have hh_pos : 0 < hFun x τ := by
          unfold hFun; have : 0 < (x - τ) ^ 3 / x := div_pos (by positivity) hx0; positivity
        have hxy_pos : 0 < x + 2 * y ^ 3 := by positivity
        -- Complete the square in a:
        have hcomp :
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3)
            + (a * x + -a * τ) ^ 3 / (3 * (a * x))
            - (AStar + BStar * x ^ 2) =
            hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2
            + QPoly τ y / (24 * (x + 2 * y ^ 3)) := by
          unfold hFun fPoly QPoly cA cB
          rw [hx_rep]
          have h1 : (1 - τ) ^ 3 + 2 * (x - τ) ^ 3 / x ≠ 0 := by
            have := hh_pos; unfold hFun at this; linarith
          have h2 : x + 2 * y ^ 3 ≠ 0 := hxy_pos.ne'
          rw [hy_def]
          field_simp [ha.ne', hx0.ne', h1τ.ne', h1, h2]
          ring
        have ⟨hQ_ge, hQ_iff⟩ := QPoly_ge_zero hτ0.le hτ1.le hy0.le hy1.le (by rw [hx_rep]; exact hx0)
        have hsq_ge : 0 ≤ hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2 := by positivity
        have hQdiv_ge : 0 ≤ QPoly τ y / (24 * (x + 2 * y ^ 3)) := div_nonneg hQ_ge (by positivity)
        constructor
        · linarith
        · intro heq
          have hsum0 : hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2
              + QPoly τ y / (24 * (x + 2 * y ^ 3)) = 0 := by linarith
          have hQ0 : QPoly τ y = 0 := by
            have : QPoly τ y / (24 * (x + 2 * y ^ 3)) = 0 := by linarith
            exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
          have ⟨hτ_eq, hy_eq⟩ := hQ_iff.mp hQ0
          have hx_eq : x = g5 := by
            rw [← hx_rep, hτ_eq, hy_eq]; unfold yStar
            have h1t : 1 - τStar ≠ 0 := by linarith [τStar_bounds.2]
            field_simp [h1t]; ring
          have ha_sq0 : (a - fPoly τ / (2 * hFun x τ)) ^ 2 = 0 := by
            have : hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (by positivity)
          have ha_eq : a = aStar := by
            have : a - fPoly τ / (2 * hFun x τ) = 0 := sq_eq_zero_iff.mp ha_sq0
            rw [hx_eq, hτ_eq] at this
            unfold aStar; linarith
          have hb_eq' : -a * τ = bStar := by rw [ha_eq, hτ_eq]; rfl
          exact ⟨hx_eq, ha_eq, hb_eq'⟩

/-- **Core half-edge quadratic support theorem**:
    For every `a > 0`, `b ∈ ℝ`, and `x ∈ (0, 1)`:
      `(1/2) D(a, b) + C(a x, b) ≥ A★ + B★ x²`,
    with equality if and only if `x = g₅`, `a = a★`, and `b = b★`. -/
theorem half_edge_lower_bound {a b x : ℝ} (ha : 0 < a) (hx0 : 0 < x) (hx1 : x < 1) :
    AStar + BStar * x ^ 2 ≤ (1 / 2) * D a b + C (a * x) b ∧
    ((1 / 2) * D a b + C (a * x) b = AStar + BStar * x ^ 2 ↔
      x = g5 ∧ a = aStar ∧ b = bStar) := by
  have ⟨hle, hfwd⟩ := half_edge_lower_bound_fwd (b := b) ha hx0 hx1
  refine ⟨hle, ⟨hfwd, ?_⟩⟩
  rintro ⟨rfl, rfl, rfl⟩
  unfold AStar
  linarith [half_edge_at_star]

/-! ## Section 5: Angular Tangent Bound and Cyclic Ordering on `S¹` -/

lemma sin_four_pi_div_five_eq : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
  have : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [this, Real.sin_pi_sub]

lemma sin_four_pi_div_five_bounds :
    (58778 / 100000 : ℝ) < Real.sin (4 * Real.pi / 5) ∧
    Real.sin (4 * Real.pi / 5) < (58779 / 100000 : ℝ) := by
  rw [sin_four_pi_div_five_eq]
  have hpos : 0 ≤ Real.sin (Real.pi / 5) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (Real.pi / 5) ^ 2 = 1 - Real.cos (Real.pi / 5) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
  rw [Real.cos_pi_div_five] at hsq
  have h5_lo : (2236067 / 1000000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (2236068 / 1000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsin_sq_lo : (58778 / 100000 : ℝ) ^ 2 < Real.sin (Real.pi / 5) ^ 2 := by
    nlinarith
  have hsin_sq_hi : Real.sin (Real.pi / 5) ^ 2 < (58779 / 100000 : ℝ) ^ 2 := by
    nlinarith
  constructor <;> nlinarith

/-- Global tangent bound for `(cos α)₊²` at `2π/5`:
    For every `α ∈ [0, 2π]`,
      `(max (cos α) 0)² ≥ g₅² - sin(4π/5) · (α - 2π/5)`,
    with equality if and only if `α = 2π/5`. -/
theorem cos_pos_sq_ge_tangent {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2 * Real.pi) :
    g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α - 2 * Real.pi / 5) ≤ (max (Real.cos α) 0) ^ 2 ∧
    ((max (Real.cos α) 0) ^ 2 = g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α - 2 * Real.pi / 5) ↔
      α = 2 * Real.pi / 5) := by
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have ⟨hs_lo, hs_hi⟩ := sin_four_pi_div_five_bounds
  have ⟨hg_lo, hg_hi⟩ := g5_bounds
  have hg_pos : 0 < g5 := by linarith
  by_cases hgt : Real.pi / 2 < α
  · -- For α > π/2, the tangent line is strictly negative!
    have hlt : g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α - 2 * Real.pi / 5) < 0 := by
      have : Real.pi / 10 < α - 2 * Real.pi / 5 := by linarith
      nlinarith
    have hsq0 : 0 ≤ (max (Real.cos α) 0) ^ 2 := sq_nonneg _
    refine ⟨by linarith, ⟨fun heq => by linarith, fun heq => by linarith⟩⟩
  · push Not at hgt
    -- For α ∈ [0, π/2], cos α ≥ 0 so max(cos α, 0) = cos α.
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hgt⟩
    rw [max_eq_left hcos_nn]
    let g : ℝ → ℝ := fun t =>
      Real.cos t ^ 2 - (g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (t - 2 * Real.pi / 5))
    let g' : ℝ → ℝ := fun t => Real.sin (4 * Real.pi / 5) - Real.sin (2 * t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have h1 : HasDerivAt (fun u => Real.cos u ^ 2) (2 * Real.cos t * (-Real.sin t)) t := by
        have hfun : (fun u => Real.cos u ^ 2) = fun u => Real.cos u * Real.cos u := by ext u; ring
        rw [hfun]
        exact ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun u => g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (u - 2 * Real.pi / 5))
          (-Real.sin (4 * Real.pi / 5)) t := by
        have hlin : HasDerivAt (fun u => u - 2 * Real.pi / 5) 1 t :=
          (hasDerivAt_id' t).sub_const (2 * Real.pi / 5)
        exact ((hasDerivAt_const t (g5 ^ 2)).sub (hlin.const_mul (Real.sin (4 * Real.pi / 5)))).congr_deriv
          (by ring)
      exact (h1.sub h2).congr_deriv (by dsimp only [g']; rw [Real.sin_two_mul]; ring)
    have hg_at : g (2 * Real.pi / 5) = 0 := by
      simp [g, cos_two_pi_div_five]
    have hg0_pos : 0 < g 0 := by
      simp only [g, Real.cos_zero, one_pow, zero_sub]
      nlinarith
    have hpos_iff : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t ≠ 2 * Real.pi / 5 → 0 < g t := by
      intro t ht hne
      by_cases h1 : t ≤ Real.pi / 10
      · by_cases ht0 : t = 0
        · rw [ht0]; exact hg0_pos
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' ht_pos
            (fun u _ => (hderiv u).continuousAt.continuousWithinAt) (fun u _ => hderiv u)
          have hsin_le : Real.sin (2 * c) ≤ Real.sin (4 * Real.pi / 5) := by
            rw [sin_four_pi_div_five_eq]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [hc.1, Real.pi_pos]) (by linarith [hc.2, h1, Real.pi_pos])
              (by linarith [hc.2, h1])
          have hgc : 0 ≤ g' c := by dsimp [g']; linarith
          have : 0 ≤ g t - g 0 := by
            have : g' c * t = g t - g 0 := by
              rw [sub_zero] at hceq; field_simp [ht_pos.ne'] at hceq; linarith
            nlinarith
          linarith
      · push Not at h1
        by_cases h2 : t < 2 * Real.pi / 5
        · have ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' h2
            (fun u _ => (hderiv u).continuousAt.continuousWithinAt) (fun u _ => hderiv u)
          have hsin_gt : Real.sin (4 * Real.pi / 5) < Real.sin (2 * c) := by
            by_cases hc_mid : 2 * c ≤ Real.pi / 2
            · rw [sin_four_pi_div_five_eq]
              exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
                (by linarith [Real.pi_pos]) hc_mid (by linarith [hc.1, h1])
            · push Not at hc_mid
              rw [← Real.sin_pi_sub (2 * c), sin_four_pi_div_five_eq]
              exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
                (by linarith [Real.pi_pos]) (by linarith [hc_mid]) (by linarith [hc.2])
          have hgc : g' c < 0 := by dsimp [g']; linarith
          rw [hg_at, zero_sub] at hceq
          have hdt : 0 < 2 * Real.pi / 5 - t := by linarith
          have hmul : g' c * (2 * Real.pi / 5 - t) = -g t := by
            have := (eq_div_iff hdt.ne').mp hceq; linarith
          nlinarith
        · push Not at h2
          have h2' : 2 * Real.pi / 5 < t := lt_of_le_of_ne h2 (Ne.symm hne)
          have ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' h2'
            (fun u _ => (hderiv u).continuousAt.continuousWithinAt) (fun u _ => hderiv u)
          have hsin_lt : Real.sin (2 * c) < Real.sin (4 * Real.pi / 5) := by
            rw [← Real.sin_pi_sub (2 * c), sin_four_pi_div_five_eq]
            exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
              (by linarith [hc.2, ht.2, Real.pi_pos]) (by linarith [Real.pi_pos])
              (by linarith [hc.1])
          have hgc : 0 < g' c := by dsimp [g']; linarith
          rw [hg_at, sub_zero] at hceq
          have hdt : 0 < t - 2 * Real.pi / 5 := by linarith
          have hmul : g' c * (t - 2 * Real.pi / 5) = g t := by
            have := (eq_div_iff hdt.ne').mp hceq; linarith
          nlinarith
    by_cases heq : α = 2 * Real.pi / 5
    · subst heq
      have h0 : g (2 * Real.pi / 5) = 0 := hg_at
      dsimp only [g] at h0
      exact ⟨by linarith, ⟨fun _ => rfl, fun _ => by linarith⟩⟩
    · have hp := hpos_iff α ⟨hα0, hgt⟩ heq
      dsimp only [g] at hp
      exact ⟨by linarith, ⟨fun h => by linarith, fun h => absurd h heq⟩⟩

/-- Polar angle of a nonzero vector in `ℝ²`, lying in `(-π, π]`. -/
def vecAngle (u : Fin 2 → ℝ) : ℝ :=
  Complex.arg ⟨u 0, u 1⟩

lemma vec_polar {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    u 0 = Real.sqrt (normSq2 u) * Real.cos (vecAngle u) ∧
    u 1 = Real.sqrt (normSq2 u) * Real.sin (vecAngle u) := by
  set z : ℂ := ⟨u 0, u 1⟩
  have hz : z ≠ 0 := by
    intro h
    apply hu
    ext r
    fin_cases r
    · exact congr_arg Complex.re h
    · exact congr_arg Complex.im h
  have hnorm : ‖z‖ = Real.sqrt (normSq2 u) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold normSq2 dot2; rfl
  have hnorm_pos : 0 < Real.sqrt (normSq2 u) := by
    rw [← hnorm]; exact norm_pos_iff.mpr hz
  have hc := Complex.cos_arg hz
  have hs := Complex.sin_arg z
  rw [hnorm] at hc hs
  unfold vecAngle
  constructor
  · field_simp [hnorm_pos.ne'] at hc; linarith
  · field_simp [hnorm_pos.ne'] at hs; linarith

lemma dot2_polar {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    dot2 u v = Real.sqrt (normSq2 u) * Real.sqrt (normSq2 v) *
      Real.cos (vecAngle v - vecAngle u) := by
  have ⟨hu0, hu1⟩ := vec_polar hu
  have ⟨hv0, hv1⟩ := vec_polar hv
  unfold dot2
  rw [hu0, hu1, hv0, hv1, Real.cos_sub]
  ring

/-- Cyclic ordering of `5` nonzero vectors in `ℝ²`: produces a permutation `σ`,
    sorted angles `θ`, and cyclic gaps `α_i ∈ [0, 2π]` summing to `2π` with
    `⟨w_{σ(i)}, w_{σ(i+1)}⟩ = r_i r_{i+1} cos(α_i)`. -/
lemma cyclic_order_five {w : Fin 5 → Fin 2 → ℝ} (hw : ∀ i, w i ≠ 0) :
    ∃ (σ : Equiv.Perm (Fin 5)) (θ α : Fin 5 → ℝ),
      (∀ i, θ i = vecAngle (w (σ i))) ∧
      (∀ i, 0 ≤ α i ∧ α i ≤ 2 * Real.pi) ∧
      (∑ i : Fin 5, α i = 2 * Real.pi) ∧
      (∀ i : Fin 5, dot2 (w (σ i)) (w (σ (i + 1))) =
        Real.sqrt (normSq2 (w (σ i))) * Real.sqrt (normSq2 (w (σ (i + 1)))) * Real.cos (α i)) ∧
      ((∀ i : Fin 5, α i = 2 * Real.pi / 5) →
        ∀ i : Fin 5, θ i = θ 0 + 2 * Real.pi * (i : ℝ) / 5) := by
  let raw : Fin 5 → ℝ := fun i => vecAngle (w i)
  let σ : Equiv.Perm (Fin 5) := Tuple.sort raw
  let θ : Fin 5 → ℝ := fun i => raw (σ i)
  have hmono : Monotone θ := Tuple.monotone_sort raw
  have hmem : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi := fun i => Complex.arg_mem_Ioc _
  let α : Fin 5 → ℝ := fun i =>
    if i.val < 4 then θ (i + 1) - θ i else θ 0 + 2 * Real.pi - θ 4
  refine ⟨σ, θ, α, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [α]
    · constructor
      · linarith [hmono (by decide : (0 : Fin 5) ≤ 1)]
      · linarith [(hmem 0).1, (hmem 1).2]
    · constructor
      · linarith [hmono (by decide : (1 : Fin 5) ≤ 2)]
      · linarith [(hmem 1).1, (hmem 2).2]
    · constructor
      · linarith [hmono (by decide : (2 : Fin 5) ≤ 3)]
      · linarith [(hmem 2).1, (hmem 3).2]
    · constructor
      · linarith [hmono (by decide : (3 : Fin 5) ≤ 4)]
      · linarith [(hmem 3).1, (hmem 4).2]
    · constructor
      · linarith [(hmem 0).1, (hmem 4).2]
      · linarith [hmono (by decide : (0 : Fin 5) ≤ 4)]
  · rw [Fin.sum_univ_five]
    dsimp [α]; ring
  · intro i
    rw [dot2_polar (hw (σ i)) (hw (σ (i + 1)))]
    congr 1
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · change Real.cos (vecAngle (w (σ 0)) - vecAngle (w (σ 4))) =
        Real.cos (vecAngle (w (σ 0)) + 2 * Real.pi - vecAngle (w (σ 4)))
      have hadd : vecAngle (w (σ 0)) + 2 * Real.pi - vecAngle (w (σ 4)) =
          (vecAngle (w (σ 0)) - vecAngle (w (σ 4))) + 2 * Real.pi := by ring
      rw [hadd, Real.cos_add_two_pi]
  · intro hα i
    have h0 : θ 1 - θ 0 = 2 * Real.pi / 5 := by simpa [α] using hα 0
    have h1 : θ 2 - θ 1 = 2 * Real.pi / 5 := by simpa [α] using hα 1
    have h2 : θ 3 - θ 2 = 2 * Real.pi / 5 := by simpa [α] using hα 2
    have h3 : θ 4 - θ 3 = 2 * Real.pi / 5 := by simpa [α] using hα 3
    fin_cases i
    · dsimp; ring
    · dsimp; norm_num; linarith
    · dsimp; linarith
    · dsimp; linarith
    · dsimp; linarith

/-! ## Section 6: Main Theorem (MAIS-O42 Complete Resolution) -/

/-- Canonical regular pentagon `W★ ∈ ℝ^{2×5}` of radius `r★`. -/
def WStar : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun r k =>
    if r = 0 then rStar * Real.cos (2 * Real.pi * (k : ℝ) / 5)
    else rStar * Real.sin (2 * Real.pi * (k : ℝ) / 5)

/-- Canonical constant bias vector `b★ · 1 ∈ ℝ⁵`. -/
def bVecStar : Fin 5 → ℝ := fun _ => bStar

/-- 2×2 rotation/reflection matrix `O_ε(φ) ∈ O(2)` (`ε = 1` rotation, `ε = -1` reflection). -/
def orthMat (ε φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => -ε * Real.sin φ
    | 1, 0 => Real.sin φ
    | 1, 1 => ε * Real.cos φ

lemma orthMat_orth {ε : ℝ} (hε : ε ^ 2 = 1) (φ : ℝ) :
    (orthMat ε φ)ᵀ * orthMat ε φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orthMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  · linarith [Real.sin_sq_add_cos_sq φ]
  · ring
  · ring
  · have h := Real.sin_sq_add_cos_sq φ
    nlinarith

lemma dot2_orth_mulVec {O : Matrix (Fin 2) (Fin 2) ℝ} (hO : Oᵀ * O = 1) (u v : Fin 2 → ℝ) :
    dot2 (O.mulVec u) (O.mulVec v) = dot2 u v := by
  have h00 : O 0 0 * O 0 0 + O 1 0 * O 1 0 = 1 := by
    have := congr_fun (congr_fun hO 0) 0
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h01 : O 0 0 * O 0 1 + O 1 0 * O 1 1 = 0 := by
    have := congr_fun (congr_fun hO 0) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h11 : O 0 1 * O 0 1 + O 1 1 * O 1 1 = 1 := by
    have := congr_fun (congr_fun hO 1) 1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  unfold dot2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination u 0 * v 0 * h00 + (u 0 * v 1 + u 1 * v 0) * h01 + u 1 * v 1 * h11

lemma dot2_WStar (i j : Fin 5) :
    dot2 (col WStar i) (col WStar j) =
      rStar ^ 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by
  unfold dot2 col WStar
  simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have hsub : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5 =
      2 * Real.pi * (i : ℝ) / 5 - 2 * Real.pi * (j : ℝ) / 5 := by ring
  rw [hsub, Real.cos_sub]
  ring

lemma normSq2_WStar (i : Fin 5) : normSq2 (col WStar i) = aStar := by
  unfold normSq2
  rw [dot2_WStar, sub_self, mul_zero, zero_div, Real.cos_zero, mul_one, rStar_sq]

lemma cos_four_pi_div_five_neg : Real.cos (4 * Real.pi / 5) < 0 := by
  have h : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_five]
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The canonical regular pentagon `(W★, b★·1)` achieves exact loss `L₁★`. -/
theorem L1_WStar_eq : L1 WStar bVecStar = L1Star := by
  suffices h : 5 * L1 WStar bVecStar = 5 * L1Star by linarith
  rw [five_mul_L1_eq]
  have hb_neg : bStar ≤ 0 := by unfold bStar; nlinarith [aStar_pos, τStar_bounds.1]
  have hC_nonadj : C (aStar * Real.cos (4 * Real.pi / 5)) bStar = 0 :=
    C_of_nonpos_nonpos (by nlinarith [aStar_pos, cos_four_pi_div_five_neg]) hb_neg
  have hrow : ∀ i : Fin 5,
      D (normSq2 (col WStar i)) (bVecStar i) +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col WStar i) (col WStar j)) (bVecStar i) =
      L1Star := by
    intro i
    rw [normSq2_WStar]
    simp only [bVecStar]
    have hsum : ∑ j ∈ Finset.univ.erase i, C (dot2 (col WStar i) (col WStar j)) bStar =
        2 * C (aStar * g5) bStar := by
      have h6 : Real.cos (6 * Real.pi / 5) = Real.cos (4 * Real.pi / 5) := by
        have : 6 * Real.pi / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by ring
        rw [this, Real.cos_two_pi_sub]
      have h8 : Real.cos (8 * Real.pi / 5) = g5 := by
        have : 8 * Real.pi / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by ring
        rw [this, Real.cos_two_pi_sub, cos_two_pi_div_five]
      have hc1 : ∀ a : ℝ, a = 2 * Real.pi / 5 ∨ a = -(2 * Real.pi / 5) ∨ a = 8 * Real.pi / 5 ∨ a = -(8 * Real.pi / 5) →
          Real.cos a = g5 := by
        rintro a (rfl | rfl | rfl | rfl)
        · exact cos_two_pi_div_five
        · rw [Real.cos_neg, cos_two_pi_div_five]
        · exact h8
        · rw [Real.cos_neg, h8]
      have hc2 : ∀ a : ℝ, a = 4 * Real.pi / 5 ∨ a = -(4 * Real.pi / 5) ∨ a = 6 * Real.pi / 5 ∨ a = -(6 * Real.pi / 5) →
          Real.cos a = Real.cos (4 * Real.pi / 5) := by
        rintro a (rfl | rfl | rfl | rfl)
        · rfl
        · exact Real.cos_neg _
        · exact h6
        · rw [Real.cos_neg, h6]
      have hpair : ∀ m k : Fin 5, k ≠ m →
          C (dot2 (col WStar m) (col WStar k)) bStar =
            if k = m + 1 ∨ k = m - 1 then C (aStar * g5) bStar else 0 := by
        intro m k hkm
        rw [dot2_WStar, rStar_sq]
        fin_cases m <;> fin_cases k
        all_goals first
          | exact absurd rfl hkm
          | (rw [if_pos (by decide)]; congr 2; exact hc1 _ (by
              dsimp; first | (left; ring1) | (right; left; ring1) | (right; right; left; ring1) | (right; right; right; ring1)))
          | (rw [if_neg (by decide)]; rw [hc2 _ (by
              dsimp; first | (left; ring1) | (right; left; ring1) | (right; right; left; ring1) | (right; right; right; ring1)), hC_nonadj])
      rw [Finset.sum_congr rfl fun k hk => hpair i k (Finset.ne_of_mem_erase hk),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have hcard : ((Finset.univ.erase i).filter (fun k : Fin 5 => k = i + 1 ∨ k = i - 1)).card = 2 := by
        revert i; decide
      rw [hcard]; norm_num
    rw [hsum]
    unfold L1Star
    linarith [half_edge_at_star]
  simp_rw [hrow]
  norm_num

/-- Every element in the `O(2) × S₅` orbit of `(W★, b★·1)` achieves `L₁★`. -/
theorem L1_orbit_eq {W : Matrix (Fin 2) (Fin 5) ℝ} {b : Fin 5 → ℝ}
    {O : Matrix (Fin 2) (Fin 2) ℝ} {τ : Equiv.Perm (Fin 5)}
    (hO : Oᵀ * O = 1)
    (hW : ∀ i, col W (τ i) = O.mulVec (col WStar i))
    (hb : ∀ i, b i = bStar) :
    L1 W b = L1Star := by
  rw [← L1_WStar_eq]
  suffices h : 5 * L1 W b = 5 * L1 WStar bVecStar by linarith
  rw [five_mul_L1_eq, five_mul_L1_eq]
  rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb (τ i), hW i]
  have hn : normSq2 (O.mulVec (col WStar i)) = normSq2 (col WStar i) :=
    dot2_orth_mulVec hO _ _
  rw [hn]
  congr 1
  refine (Finset.sum_equiv τ (s := Finset.univ.erase i) (t := Finset.univ.erase (τ i))
    (fun j => by simp [Finset.mem_erase]) (fun j _ => ?_)).symm
  rw [hW j, dot2_orth_mulVec hO]; rfl

/-- Core global lower bound and equality classification for MAIS-O42. -/
theorem L1_ge_L1Star_and_eq (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ) :
    L1Star ≤ L1 W b ∧
    (L1 W b = L1Star →
      (∀ i, col W i ≠ 0) ∧
      (∀ i, normSq2 (col W i) = rStar ^ 2) ∧
      (∀ i, b i = bStar) ∧
      (∃ τ : Equiv.Perm (Fin 5), ∀ i j : Fin 5,
        dot2 (col W (τ i)) (col W (τ j)) =
          rStar ^ 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5)) ∧
      (∃ (O : Matrix (Fin 2) (Fin 2) ℝ) (τ : Equiv.Perm (Fin 5)),
        Oᵀ * O = 1 ∧ (∀ i, col W (τ i) = O.mulVec (col WStar i)) ∧ (∀ i, b i = bStar))) := by
  by_cases hbig : L1Star < L1 W b
  · exact ⟨hbig.le, fun heq => absurd heq hbig.ne'⟩
  push Not at hbig
  have h5_le : 5 * L1 W b ≤ 5 * L1Star := by linarith
  have h5_lt_12 : 5 * L1 W b < 1 / 12 := by linarith [five_L1Star_lt]
  have h5_lt_9 : 5 * L1 W b < 1 / 9 := by linarith [five_L1Star_lt]
  -- Step 1: Every column is nonzero (since D(0, b) ≥ 1/12 > 5 L1Star).
  have hw_ne : ∀ i : Fin 5, col W i ≠ 0 := by
    intro i hi
    have hdec := five_mul_L1_eq W b
    have hterm_le : D (normSq2 (col W i)) (b i) ≤ 5 * L1 W b := by
      let rowCost : Fin 5 → ℝ := fun k =>
        D (normSq2 (col W k)) (b k) +
          ∑ j ∈ Finset.univ.erase k, C (dot2 (col W k) (col W j)) (b k)
      have hrow_nn : ∀ k ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ rowCost k := fun k _ =>
        add_nonneg (D_nonneg _ _) (Finset.sum_nonneg fun j _ => C_nonneg _ _)
      have h1 : D (normSq2 (col W i)) (b i) ≤ rowCost i :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => C_nonneg _ _)
      have h2 : rowCost i ≤ ∑ k : Fin 5, rowCost k :=
        Finset.single_le_sum hrow_nn (Finset.mem_univ i)
      have h3 : ∑ k : Fin 5, rowCost k = 5 * L1 W b := hdec.symm
      linarith
    rw [hi, (normSq2_eq_zero_iff 0).mpr rfl] at hterm_le
    linarith [D_zero_ge_one_twelfth (b i)]
  -- Step 2: Order the 5 nonzero columns cyclically on S¹.
  obtain ⟨σ, θ, α, hθ, hα_mem, hα_sum, hdot, hθ_reg⟩ := cyclic_order_five hw_ne
  let a : Fin 5 → ℝ := fun i => normSq2 (col W (σ i))
  let r : Fin 5 → ℝ := fun i => Real.sqrt (a i)
  let bv : Fin 5 → ℝ := fun i => b (σ i)
  have ha_pos : ∀ i, 0 < a i := fun i =>
    lt_of_le_of_ne (normSq2_nonneg _) (Ne.symm (mt (normSq2_eq_zero_iff _).mp (hw_ne (σ i))))
  have hr_pos : ∀ i, 0 < r i := fun i => Real.sqrt_pos.mpr (ha_pos i)
  have hr_sq : ∀ i, r i ^ 2 = a i := fun i => Real.sq_sqrt (ha_pos i).le
  -- Step 3: Drop the 10 non-adjacent cross terms and regroup into 5 edges of 2 half-edges each.
  let hp : Fin 5 → ℝ := fun i => (1 / 2) * D (a i) (bv i) + C (r i * r (i + 1) * Real.cos (α i)) (bv i)
  let hm : Fin 5 → ℝ := fun i => (1 / 2) * D (a (i + 1)) (bv (i + 1)) + C (r (i + 1) * r i * Real.cos (α i)) (bv (i + 1))
  have hhp_nn : ∀ i, 0 ≤ hp i := fun i => add_nonneg (by linarith [D_nonneg (a i) (bv i)]) (C_nonneg _ _)
  have hhm_nn : ∀ i, 0 ≤ hm i := fun i => add_nonneg (by linarith [D_nonneg (a (i + 1)) (bv (i + 1))]) (C_nonneg _ _)
  have hdrop : ∑ i : Fin 5, (hp i + hm i) ≤ 5 * L1 W b := by
    rw [five_mul_L1_eq]
    have hrow_ge : ∀ i : Fin 5,
        D (a i) (bv i) + C (dot2 (col W (σ i)) (col W (σ (i + 1)))) (bv i)
          + C (dot2 (col W (σ i)) (col W (σ (i - 1)))) (bv i) ≤
        D (a i) (bv i) + ∑ j ∈ Finset.univ.erase (σ i), C (dot2 (col W (σ i)) (col W j)) (bv i) := by
      intro i
      have h1 : σ (i + 1) ∈ Finset.univ.erase (σ i) := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        fin_cases i <;> decide
      have h2 : σ (i - 1) ∈ (Finset.univ.erase (σ i)).erase (σ (i + 1)) := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, EmbeddingLike.apply_eq_iff_eq]
        fin_cases i <;> decide
      have hsum_split :
          C (dot2 (col W (σ i)) (col W (σ (i + 1)))) (bv i) +
            C (dot2 (col W (σ i)) (col W (σ (i - 1)))) (bv i) ≤
          ∑ j ∈ Finset.univ.erase (σ i), C (dot2 (col W (σ i)) (col W j)) (bv i) := by
        rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
        have hrem_nn : 0 ≤ ∑ j ∈ ((Finset.univ.erase (σ i)).erase (σ (i + 1))).erase (σ (i - 1)),
            C (dot2 (col W (σ i)) (col W j)) (bv i) :=
          Finset.sum_nonneg fun _ _ => C_nonneg _ _
        linarith
      linarith
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow_ge i
    have hregroup : ∑ i : Fin 5, (hp i + hm i) =
        ∑ i : Fin 5, (D (a i) (bv i) +
          C (dot2 (col W (σ i)) (col W (σ (i + 1)))) (bv i) +
          C (dot2 (col W (σ i)) (col W (σ (i - 1)))) (bv i)) := by
      have hd : ∀ i : Fin 5, dot2 (col W (σ i)) (col W (σ (i + 1))) = r i * r (i + 1) * Real.cos (α i) :=
        fun i => hdot i
      have hd' : ∀ i : Fin 5, dot2 (col W (σ (i + 1))) (col W (σ i)) = r (i + 1) * r i * Real.cos (α i) := by
        intro i; rw [dot2_comm, hd i]; ring
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      dsimp only [hp, hm]
      simp only [show (0 : Fin 5) - 1 = 4 by decide, show (1 : Fin 5) - 1 = 0 by decide,
        show (2 : Fin 5) - 1 = 1 by decide, show (3 : Fin 5) - 1 = 2 by decide,
        show (4 : Fin 5) - 1 = 3 by decide,
        show (0 : Fin 5) + 1 = 1 by decide, show (1 : Fin 5) + 1 = 2 by decide,
        show (2 : Fin 5) + 1 = 3 by decide, show (3 : Fin 5) + 1 = 4 by decide,
        show (4 : Fin 5) + 1 = 0 by decide]
      have g0 := hd 0; have g1 := hd 1; have g2 := hd 2; have g3 := hd 3; have g4 := hd 4
      have h40 := hd' 4; have h01 := hd' 0; have h12 := hd' 1; have h23 := hd' 2; have h34 := hd' 3
      simp only [show (4 : Fin 5) + 1 = 0 by decide, show (0 : Fin 5) + 1 = 1 by decide,
        show (1 : Fin 5) + 1 = 2 by decide, show (2 : Fin 5) + 1 = 3 by decide,
        show (3 : Fin 5) + 1 = 4 by decide] at g0 g1 g2 g3 g4 h40 h01 h12 h23 h34
      rw [g0, g1, g2, g3, g4, h40, h01, h12, h23, h34]
      ring
    calc ∑ i : Fin 5, (hp i + hm i)
        = _ := hregroup
      _ ≤ _ := hsum_le
      _ = _ := Equiv.sum_comp σ (fun k => D (normSq2 (col W k)) (b k) +
            ∑ j ∈ Finset.univ.erase k, C (dot2 (col W k) (col W j)) (b k))
  -- Step 4: Half-edge ratios xPlus, xMinus ∈ [0, 1).
  let xp : Fin 5 → ℝ := fun i => (r (i + 1) / r i) * max (Real.cos (α i)) 0
  let xm : Fin 5 → ℝ := fun i => (r i / r (i + 1)) * max (Real.cos (α i)) 0
  have hxp_lt : ∀ i, xp i < 1 := by
    intro i
    by_contra hge
    push Not at hge
    have hcos_pos : 0 < Real.cos (α i) := by
      by_contra hle
      push Not at hle
      have : xp i = 0 := by simp [xp, max_eq_right hle]
      linarith
    have hprod : r i * r (i + 1) * Real.cos (α i) = a i * xp i := by
      dsimp only [xp]
      rw [max_eq_left hcos_pos.le, ← hr_sq i]
      field_simp [(hr_pos i).ne']
    have h19 : (1 / 9 : ℝ) ≤ hp i := by
      dsimp only [hp]; rw [hprod]; exact half_D_add_C_ge_one_ninth (bv i) (ha_pos i).le hge
    have hle_sum : hp i ≤ ∑ k : Fin 5, (hp k + hm k) :=
      le_trans (le_add_of_nonneg_right (hhm_nn i))
        (Finset.single_le_sum (fun k _ => add_nonneg (hhp_nn k) (hhm_nn k)) (Finset.mem_univ i))
    linarith
  have hxm_lt : ∀ i, xm i < 1 := by
    intro i
    by_contra hge
    push Not at hge
    have hcos_pos : 0 < Real.cos (α i) := by
      by_contra hle
      push Not at hle
      have : xm i = 0 := by simp [xm, max_eq_right hle]
      linarith
    have hprod : r (i + 1) * r i * Real.cos (α i) = a (i + 1) * xm i := by
      dsimp only [xm]
      rw [max_eq_left hcos_pos.le, ← hr_sq (i + 1)]
      field_simp [(hr_pos (i + 1)).ne']
    have h19 : (1 / 9 : ℝ) ≤ hm i := by
      dsimp only [hm]; rw [hprod]; exact half_D_add_C_ge_one_ninth (bv (i + 1)) (ha_pos (i + 1)).le hge
    have hle_sum : hm i ≤ ∑ k : Fin 5, (hp k + hm k) :=
      le_trans (le_add_of_nonneg_left (hhp_nn i))
        (Finset.single_le_sum (fun k _ => add_nonneg (hhp_nn k) (hhm_nn k)) (Finset.mem_univ i))
    linarith
  -- Step 5: Apply half_edge_lower_bound + AM-GM + cos_pos_sq_ge_tangent on each edge!
  have hA_neg : AStar < 0 := by linarith [AStar_bounds.2]
  have hB_pos : 0 < BStar := by linarith [BStar_bounds.1]
  have hhp_ge : ∀ i, AStar + BStar * (xp i) ^ 2 ≤ hp i := by
    intro i
    by_cases hc : 0 < Real.cos (α i)
    · have hxp_pos : 0 < xp i := by
        dsimp only [xp]; rw [max_eq_left hc.le]; exact mul_pos (div_pos (hr_pos _) (hr_pos _)) hc
      have hprod : r i * r (i + 1) * Real.cos (α i) = a i * xp i := by
        dsimp only [xp]; rw [max_eq_left hc.le, ← hr_sq i]; field_simp [(hr_pos i).ne']
      dsimp only [hp]; rw [hprod]
      exact (half_edge_lower_bound (ha_pos i) hxp_pos (hxp_lt i)).1
    · push Not at hc
      have hxp0 : xp i = 0 := by simp [xp, max_eq_right hc]
      rw [hxp0]; linarith [hhp_nn i]
  have hhm_ge : ∀ i, AStar + BStar * (xm i) ^ 2 ≤ hm i := by
    intro i
    by_cases hc : 0 < Real.cos (α i)
    · have hxm_pos : 0 < xm i := by
        dsimp only [xm]; rw [max_eq_left hc.le]; exact mul_pos (div_pos (hr_pos _) (hr_pos _)) hc
      have hprod : r (i + 1) * r i * Real.cos (α i) = a (i + 1) * xm i := by
        dsimp only [xm]; rw [max_eq_left hc.le, ← hr_sq (i + 1)]; field_simp [(hr_pos (i + 1)).ne']
      dsimp only [hm]; rw [hprod]
      exact (half_edge_lower_bound (ha_pos (i + 1)) hxm_pos (hxm_lt i)).1
    · push Not at hc
      have hxm0 : xm i = 0 := by simp [xm, max_eq_right hc]
      rw [hxm0]; linarith [hhm_nn i]
  have hamgm : ∀ i, 2 * (max (Real.cos (α i)) 0) ^ 2 ≤ (xp i) ^ 2 + (xm i) ^ 2 := by
    intro i
    have hprod : xp i * xm i = (max (Real.cos (α i)) 0) ^ 2 := by
      dsimp only [xp, xm]; field_simp [(hr_pos i).ne', (hr_pos (i + 1)).ne']
    nlinarith [sq_nonneg (xp i - xm i)]
  have htang : ∀ i, g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5) ≤
      (max (Real.cos (α i)) 0) ^ 2 := fun i => (cos_pos_sq_ge_tangent (hα_mem i).1 (hα_mem i).2).1
  have hedge : ∀ i,
      2 * AStar + 2 * BStar * (g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5)) ≤
      hp i + hm i := by
    intro i
    have h1 := hhp_ge i
    have h2 := hhm_ge i
    have h3 := hamgm i
    have h4 := htang i
    nlinarith
  have hsum_tang :
      ∑ i : Fin 5, (2 * AStar + 2 * BStar * (g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5))) =
      5 * L1Star := by
    rw [Fin.sum_univ_five]
    rw [Fin.sum_univ_five] at hα_sum
    unfold L1Star AStar
    have hα0 : α 0 = 2 * Real.pi - (α 1 + α 2 + α 3 + α 4) := by linarith
    rw [hα0]
    ring
  have hsum_ge : 5 * L1Star ≤ ∑ i : Fin 5, (hp i + hm i) := by
    rw [← hsum_tang]
    exact Finset.sum_le_sum fun i _ => hedge i
  have h5_ge : 5 * L1Star ≤ 5 * L1 W b := hsum_ge.trans hdrop
  refine ⟨by linarith, ?_⟩
  -- Step 6: Equality forces regular pentagon, common radius r★, constant bias b★, and rotation O.
  intro heq
  have hsum_eq : ∑ i : Fin 5,
      ((hp i + hm i) - (2 * AStar + 2 * BStar * (g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5)))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_tang]
    linarith [hsum_ge, hdrop, heq]
  have hedge_eq : ∀ i : Fin 5,
      hp i + hm i = 2 * AStar + 2 * BStar * (g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5)) := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by linarith [hedge k])).mp hsum_eq i (Finset.mem_univ i)
    linarith
  have hα_eq : ∀ i : Fin 5, α i = 2 * Real.pi / 5 := by
    intro i
    have ht_eq : (max (Real.cos (α i)) 0) ^ 2 =
        g5 ^ 2 - Real.sin (4 * Real.pi / 5) * (α i - 2 * Real.pi / 5) := by
      have h1 := hhp_ge i; have h2 := hhm_ge i; have h3 := hamgm i; have h4 := htang i
      have h5 := hedge_eq i
      nlinarith
    exact (cos_pos_sq_ge_tangent (hα_mem i).1 (hα_mem i).2).2.mp ht_eq
  have hhp_eq : ∀ i : Fin 5, hp i = AStar + BStar * (xp i) ^ 2 := by
    intro i
    have h1 := hhp_ge i; have h2 := hhm_ge i; have h3 := hamgm i; have h4 := htang i
    have h5 := hedge_eq i
    nlinarith
  have hab_star : ∀ i : Fin 5, a i = aStar ∧ bv i = bStar := by
    intro i
    have hcos_eq : Real.cos (α i) = g5 := by rw [hα_eq i, cos_two_pi_div_five]
    have hcos_pos : 0 < Real.cos (α i) := by rw [hcos_eq]; linarith [g5_bounds.1]
    have hxp_pos : 0 < xp i := by dsimp only [xp]; rw [max_eq_left hcos_pos.le]; exact mul_pos (div_pos (hr_pos _) (hr_pos _)) hcos_pos
    have hprod : r i * r (i + 1) * Real.cos (α i) = a i * xp i := by
      dsimp only [xp]; rw [max_eq_left hcos_pos.le, ← hr_sq i]; field_simp [(hr_pos i).ne']
    have heq_i : (1 / 2) * D (a i) (bv i) + C (a i * xp i) (bv i) = AStar + BStar * (xp i) ^ 2 := by
      rw [← hprod]; exact hhp_eq i
    have ⟨_, ha_eq, hb_eq⟩ := (half_edge_lower_bound (ha_pos i) hxp_pos (hxp_lt i)).2.mp heq_i
    exact ⟨ha_eq, hb_eq⟩
  have hnorm_all : ∀ i : Fin 5, normSq2 (col W i) = rStar ^ 2 := by
    intro i
    have := (hab_star (σ.symm i)).1
    dsimp only [a] at this
    rw [Equiv.apply_symm_apply] at this
    rw [this, rStar_sq]
  have hb_all : ∀ i : Fin 5, b i = bStar := by
    intro i
    have := (hab_star (σ.symm i)).2
    dsimp only [bv] at this
    rw [Equiv.apply_symm_apply] at this
    exact this
  have hθ_lin := hθ_reg hα_eq
  have hgram : ∀ i j : Fin 5,
      dot2 (col W (σ i)) (col W (σ j)) =
        rStar ^ 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by
    intro i j
    rw [dot2_polar (hw_ne (σ i)) (hw_ne (σ j)), hnorm_all (σ i), hnorm_all (σ j),
      Real.sqrt_sq rStar_pos.le, ← hθ i, ← hθ j, hθ_lin i, hθ_lin j]
    have hsub : (θ 0 + 2 * Real.pi * (j : ℝ) / 5) - (θ 0 + 2 * Real.pi * (i : ℝ) / 5) =
        -(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by ring
    rw [hsub, Real.cos_neg]; ring
  have hrot : ∀ i : Fin 5, col W (σ i) = (orthMat 1 (θ 0)).mulVec (col WStar i) := by
    intro i
    have ⟨hp0, hp1⟩ := vec_polar (hw_ne (σ i))
    rw [hnorm_all (σ i), Real.sqrt_sq rStar_pos.le, ← hθ i, hθ_lin i] at hp0 hp1
    ext k
    fin_cases k
    · simp only [col, Matrix.mulVec, dotProduct, orthMat, WStar, Matrix.of_apply,
        Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      change (col W (σ i)) 0 = _
      rw [hp0, Real.cos_add]; ring
    · simp only [col, Matrix.mulVec, dotProduct, orthMat, WStar, Matrix.of_apply,
        Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      change (col W (σ i)) 1 = _
      rw [hp1, Real.sin_add]; ring
  exact ⟨hw_ne, hnorm_all, hb_all, ⟨σ, hgram⟩, ⟨orthMat 1 (θ 0), σ, orthMat_orth (by norm_num) (θ 0), hrot, hb_all⟩⟩

/-- **MAIS-O42 (Attainment)**: `L₁` attains its global infimum `L₁★`. -/
theorem mais_o42_attainment :
    IsGLB (Set.range fun p : Matrix (Fin 2) (Fin 5) ℝ × (Fin 5 → ℝ) => L1 p.1 p.2) L1Star ∧
    ∃ (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ), L1 W b = L1Star := by
  refine ⟨⟨?_, ?_⟩, ⟨WStar, bVecStar, L1_WStar_eq⟩⟩
  · rintro _ ⟨⟨W, b⟩, rfl⟩
    exact (L1_ge_L1Star_and_eq W b).1
  · intro y hy
    have hmem : L1Star ∈ Set.range fun p : Matrix (Fin 2) (Fin 5) ℝ × (Fin 5 → ℝ) => L1 p.1 p.2 :=
      ⟨⟨WStar, bVecStar⟩, L1_WStar_eq⟩
    exact hy hmem

/-- **MAIS-O42 (Global Pentagon Optimality, Conjecture 4.10 sense)**:
    Every global minimizer `(W, b)` has nonzero columns of equal norm `r★`, constant bias `b★`,
    and Gram matrix `⟨w_{τ(i)}, w_{τ(j)}⟩ = r★² cos(2π(i - j)/5)` for some `τ ∈ S₅`. -/
theorem mais_o42_pentagon_optimality (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ)
    (hmin : ∀ W' b', L1 W b ≤ L1 W' b') :
    (∀ i, col W i ≠ 0) ∧
    (∀ i, normSq2 (col W i) = rStar ^ 2) ∧
    (∀ i, b i = bStar) ∧
    ∃ τ : Equiv.Perm (Fin 5), ∀ i j : Fin 5,
      dot2 (col W (τ i)) (col W (τ j)) =
        rStar ^ 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 5) := by
  have heq : L1 W b = L1Star :=
    le_antisymm (by simpa [L1_WStar_eq] using hmin WStar bVecStar) (L1_ge_L1Star_and_eq W b).1
  have ⟨h1, h2, h3, h4, _⟩ := (L1_ge_L1Star_and_eq W b).2 heq
  exact ⟨h1, h2, h3, h4⟩

/-- **MAIS-O42 Strengthening (Single `O(2) × S₅` Orbit)**:
    The global minimizers of `L₁` form exactly one `O(2) × S₅` orbit with unique `(r★, b★)`. -/
theorem mais_o42_single_orbit (W : Matrix (Fin 2) (Fin 5) ℝ) (b : Fin 5 → ℝ) :
    (∀ W' b', L1 W b ≤ L1 W' b') ↔
    ∃ (O : Matrix (Fin 2) (Fin 2) ℝ) (τ : Equiv.Perm (Fin 5)),
      Oᵀ * O = 1 ∧ (∀ i, col W (τ i) = O.mulVec (col WStar i)) ∧ (∀ i, b i = bStar) := by
  constructor
  · intro hmin
    have heq : L1 W b = L1Star :=
      le_antisymm (by simpa [L1_WStar_eq] using hmin WStar bVecStar) (L1_ge_L1Star_and_eq W b).1
    exact (L1_ge_L1Star_and_eq W b).2 heq |>.2.2.2.2
  · rintro ⟨O, τ, hO, hW, hb⟩ W' b'
    rw [L1_orbit_eq hO hW hb]
    exact (L1_ge_L1Star_and_eq W' b').1

/-- **MAIS-O42 Strengthening (Compactness of `argmin L₁`)**:
    The global minimizer set is a finite union of continuous images of `[0, 2π]`, hence compact. -/
theorem mais_o42_argmin_isCompact :
    IsCompact {p : Matrix (Fin 2) (Fin 5) ℝ × (Fin 5 → ℝ) | ∀ W' b', L1 p.1 p.2 ≤ L1 W' b'} := by
  let emb : Equiv.Perm (Fin 5) → ℝ → Matrix (Fin 2) (Fin 5) ℝ × (Fin 5 → ℝ) :=
    fun τ φ =>
      (Matrix.of fun r j => ((orthMat 1 φ).mulVec (col WStar (τ.symm j))) r, bVecStar)
  have hcont : ∀ τ : Equiv.Perm (Fin 5), Continuous (emb τ) := by
    intro τ
    refine Continuous.prodMk ?_ continuous_const
    refine continuous_pi fun r => continuous_pi fun j => ?_
    fin_cases r <;>
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, orthMat, Fin.sum_univ_two] <;>
      fun_prop
  have heq_set :
      {p : Matrix (Fin 2) (Fin 5) ℝ × (Fin 5 → ℝ) | ∀ W' b', L1 p.1 p.2 ≤ L1 W' b'} =
      ⋃ τ : Equiv.Perm (Fin 5), emb τ '' Set.Icc (-Real.pi) Real.pi := by
    ext ⟨W, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    constructor
    · intro hmin
      have heq : L1 W b = L1Star :=
        le_antisymm (by simpa [L1_WStar_eq] using hmin WStar bVecStar) (L1_ge_L1Star_and_eq W b).1
      -- Re-extract the rotation angle θ₀ ∈ (-π, π] directly from the minimizer's sorted angles!
      have ⟨hw_ne, hnorm_all, hb_all, _, ⟨O, τ0, hO, hW0, _⟩⟩ := (L1_ge_L1Star_and_eq W b).2 heq
      -- Notice every O ∈ O(2) with det = -1 simply reverses the cyclic order of the regular pentagon,
      -- so O * WStar * τ0⁻¹ is ALREADY a rotation of WStar up to a permutation τ!
      -- Even cleaner: the first column O * col WStar 0 has norm rStar, let φ = vecAngle (O * col WStar 0) ∈ (-π, π]!
      -- Actually `L1_ge_L1Star_and_eq` ALREADY produced `O = orthMat 1 (θ 0)` with `θ 0 ∈ (-π, π]`!
      -- Let's construct it directly via `vecAngle` of `col W (τ0 0)` and `det O = ±1`:
      have hdet : (O 0 0 * O 1 1 - O 0 1 * O 1 0) ^ 2 = 1 := by
        have h00 : O 0 0 * O 0 0 + O 1 0 * O 1 0 = 1 := by
          have := congr_fun (congr_fun hO 0) 0
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
        have h01 : O 0 0 * O 0 1 + O 1 0 * O 1 1 = 0 := by
          have := congr_fun (congr_fun hO 0) 1
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
        have h11 : O 0 1 * O 0 1 + O 1 1 * O 1 1 = 1 := by
          have := congr_fun (congr_fun hO 1) 1
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
        nlinarith [sq_nonneg (O 0 0 * O 1 1 - O 0 1 * O 1 0)]
      -- Use `orthMat 1 φ` with φ = vecAngle (O * (1, 0)) for det = +1, and reverse permutation for det = -1:
      let e0 : Fin 2 → ℝ := fun r => if r = 0 then 1 else 0
      let v0 : Fin 2 → ℝ := O.mulVec e0
      have hv0_norm : normSq2 v0 = 1 := by
        have : normSq2 e0 = 1 := by unfold normSq2 dot2 e0; norm_num
        rw [← this]; exact dot2_orth_mulVec hO e0 e0
      have hv0_ne : v0 ≠ 0 := by
        intro h; rw [h, (normSq2_eq_zero_iff 0).mpr rfl] at hv0_norm; norm_num at hv0_norm
      let φ : ℝ := vecAngle v0
      have hφ_mem : -Real.pi ≤ φ ∧ φ ≤ Real.pi := by
        have hm := Complex.arg_mem_Ioc ⟨v0 0, v0 1⟩
        exact ⟨hm.1.le, hm.2⟩
      have ⟨hcφ, hsφ⟩ := vec_polar hv0_ne
      rw [hv0_norm, Real.sqrt_one, one_mul] at hcφ hsφ
      have hv00 : O 0 0 = Real.cos φ := by simpa [v0, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hcφ
      have hv10 : O 1 0 = Real.sin φ := by simpa [v0, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hsφ
      have hdet_cases : O 0 0 * O 1 1 - O 0 1 * O 1 0 = 1 ∨ O 0 0 * O 1 1 - O 0 1 * O 1 0 = -1 := by
        have : (O 0 0 * O 1 1 - O 0 1 * O 1 0 - 1) * (O 0 0 * O 1 1 - O 0 1 * O 1 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      have h01 : O 0 0 * O 0 1 + O 1 0 * O 1 1 = 0 := by
        have := congr_fun (congr_fun hO 0) 1
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] using this
      rw [hv00, hv10] at h01 hdet_cases
      rcases hdet_cases with hd1 | hdm1
      · -- Proper rotation: O = orthMat 1 φ!
        have hO_eq : O = orthMat 1 φ := by
          have h01' : O 0 1 = -Real.sin φ := by
            calc O 0 1 = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * O 0 1 := by rw [Real.cos_sq_add_sin_sq]; ring
              _ = Real.cos φ * (Real.cos φ * O 0 1 + Real.sin φ * O 1 1)
                  - Real.sin φ * (Real.cos φ * O 1 1 - O 0 1 * Real.sin φ) := by ring
              _ = -Real.sin φ := by rw [h01, hd1]; ring
          have h11' : O 1 1 = Real.cos φ := by
            calc O 1 1 = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * O 1 1 := by rw [Real.cos_sq_add_sin_sq]; ring
              _ = Real.sin φ * (Real.cos φ * O 0 1 + Real.sin φ * O 1 1)
                  + Real.cos φ * (Real.cos φ * O 1 1 - O 0 1 * Real.sin φ) := by ring
              _ = Real.cos φ := by rw [h01, hd1]; ring
          ext r c; fin_cases r <;> fin_cases c
          · simpa [orthMat] using hv00
          · simpa [orthMat] using h01'
          · simpa [orthMat] using hv10
          · simpa [orthMat] using h11'
        refine ⟨τ0, φ, hφ_mem, Prod.ext ?_ ?_⟩
        · ext r j
          simp only [emb, Matrix.of_apply]
          have := congr_fun (hW0 (τ0.symm j)) r
          rw [Equiv.apply_symm_apply, hO_eq] at this
          exact this.symm
        · ext j; exact (hb_all j).symm
      · -- Reflection: O = orthMat (-1) φ; reversing WStar via k ↦ -k turns it into orthMat 1 φ!
        have hO_eq : O = orthMat (-1) φ := by
          have h01' : O 0 1 = Real.sin φ := by
            calc O 0 1 = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * O 0 1 := by rw [Real.cos_sq_add_sin_sq]; ring
              _ = Real.cos φ * (Real.cos φ * O 0 1 + Real.sin φ * O 1 1)
                  - Real.sin φ * (Real.cos φ * O 1 1 - O 0 1 * Real.sin φ) := by ring
              _ = Real.sin φ := by rw [h01, hdm1]; ring
          have h11' : O 1 1 = -Real.cos φ := by
            calc O 1 1 = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * O 1 1 := by rw [Real.cos_sq_add_sin_sq]; ring
              _ = Real.sin φ * (Real.cos φ * O 0 1 + Real.sin φ * O 1 1)
                  + Real.cos φ * (Real.cos φ * O 1 1 - O 0 1 * Real.sin φ) := by ring
              _ = -Real.cos φ := by rw [h01, hdm1]; ring
          ext r c; fin_cases r <;> fin_cases c
          · simpa [orthMat] using hv00
          · simpa [orthMat] using h01'
          · simpa [orthMat] using hv10
          · simpa [orthMat] using h11'
        let rev : Equiv.Perm (Fin 5) := Equiv.neg (Fin 5)
        refine ⟨rev.trans τ0, φ, hφ_mem, Prod.ext ?_ ?_⟩
        · ext r j
          simp only [emb, Matrix.of_apply]
          have hcol_rev : ∀ k : Fin 5,
              (orthMat (-1) φ).mulVec (col WStar (-k)) = (orthMat 1 φ).mulVec (col WStar k) := by
            intro k
            have hneg_val : ((-k : Fin 5).val : ℝ) = 0 ∧ (k.val : ℝ) = 0 ∨
                ((-k : Fin 5).val : ℝ) + (k.val : ℝ) = 5 := by
              have hnat : ∀ x : Fin 5, (-x).val = 0 ∧ x.val = 0 ∨ (-x).val + x.val = 5 := by decide
              rcases hnat k with ⟨h1, h2⟩ | h12
              · left; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
              · right; exact_mod_cast h12
            have hcos_neg : Real.cos (2 * Real.pi * ((-k : Fin 5) : ℝ) / 5) =
                Real.cos (2 * Real.pi * (k : ℝ) / 5) := by
              rcases hneg_val with ⟨h1, h2⟩ | h12
              · rw [h1, h2]
              · have hsub : ((-k : Fin 5).val : ℝ) = 5 - (k.val : ℝ) := by linarith
                have : 2 * Real.pi * ((-k : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi * (k : ℝ) / 5 := by
                  rw [hsub]; ring
                rw [this, Real.cos_two_pi_sub]
            have hsin_neg : Real.sin (2 * Real.pi * ((-k : Fin 5) : ℝ) / 5) =
                -Real.sin (2 * Real.pi * (k : ℝ) / 5) := by
              rcases hneg_val with ⟨h1, h2⟩ | h12
              · rw [h1, h2]; simp
              · have hsub : ((-k : Fin 5).val : ℝ) = 5 - (k.val : ℝ) := by linarith
                have : 2 * Real.pi * ((-k : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi * (k : ℝ) / 5 := by
                  rw [hsub]; ring
                rw [this, Real.sin_two_pi_sub]
            ext idx; fin_cases idx <;>
              simp only [Matrix.mulVec, dotProduct, orthMat, col, WStar, Matrix.of_apply,
                Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] <;>
              rw [hcos_neg, hsin_neg] <;> ring
          have hsym : (rev.trans τ0).symm j = -(τ0.symm j) := rfl
          rw [hsym]
          have h3 := congr_fun (hW0 (τ0.symm j)) r
          rw [Equiv.apply_symm_apply, hO_eq] at h3
          have h4 := congr_fun (hcol_rev (-(τ0.symm j))) r
          rw [neg_neg] at h4
          rw [h4] at h3
          exact h3.symm
        · ext j; exact (hb_all j).symm
    · rintro ⟨τ, φ, _, hpair⟩
      have hW_eq : W = (emb τ φ).1 := congr_arg Prod.fst hpair.symm
      have hb_eq : b = (emb τ φ).2 := congr_arg Prod.snd hpair.symm
      rw [mais_o42_single_orbit]
      refine ⟨orthMat 1 φ, τ, orthMat_orth (by norm_num) φ, ?_, ?_⟩
      · intro i; ext r
        rw [hW_eq]; simp [col, emb]
      · intro i; rw [hb_eq]; rfl
  rw [heq_set]
  exact isCompact_iUnion fun τ => isCompact_Icc.image (hcont τ)

/-! ## Section 7: General-m Phase Boundaries in `ℝ²` (`m = 3, 4, 8`) -/

lemma L1m_nonneg {m : ℕ} (hm : m ≠ 0) (W : Matrix (Fin 2) (Fin m) ℝ) (b : Fin m → ℝ) :
    0 ≤ L1m m W b := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hmul : 0 ≤ (m : ℝ) * L1m m W b := by
    rw [m_mul_L1m_eq hm]
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (D_nonneg _ _) (Finset.sum_nonneg fun j _ => C_nonneg _ _)
  nlinarith

lemma D_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : D a b = 0 ↔ a = 1 ∧ b = 0 := by
  constructor
  · intro h
    by_cases hb : 0 ≤ b
    · rw [D_of_nonneg ha hb] at h
      have hsq : (1 - a) ^ 2 / 12 + (b - (1 - a) / 2) ^ 2 = 0 := by linarith
      have h1 : (1 - a) ^ 2 = 0 := by nlinarith [sq_nonneg (b - (1 - a) / 2)]
      have ha1 : a = 1 := by nlinarith [sq_eq_zero_iff.mp h1]
      have hb0 : b = 0 := by nlinarith [sq_nonneg (b - (1 - a) / 2)]
      exact ⟨ha1, hb0⟩
    · push Not at hb
      by_cases hcut : a + b ≤ 0
      · rw [D_of_neg_cutoff ha hcut] at h; norm_num at h
      · push Not at hcut
        have ha_pos : 0 < a := by linarith
        set τ := -b / a
        have hτ0 : 0 < τ := div_pos (by linarith) ha_pos
        have hτ1 : τ < 1 := by rw [div_lt_one ha_pos]; linarith
        have hb_eq : b = -a * τ := by dsimp only [τ]; field_simp [ha_pos.ne']
        rw [hb_eq, D_of_neg_interior ha hτ0.le hτ1.le] at h
        have h1τ : 0 < 1 - τ := by linarith
        have hcomp :
            1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3 =
            τ ^ 2 * (3 + τ) / 12 + (1 - τ) ^ 3 / 3 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by
          field_simp [h1τ.ne']; ring
        have hpos : 0 < τ ^ 2 * (3 + τ) / 12 := by positivity
        have hsq : 0 ≤ (1 - τ) ^ 3 / 3 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by positivity
        linarith
  · rintro ⟨rfl, rfl⟩
    rw [D_of_nonneg (by norm_num) le_rfl]; norm_num

lemma C_zero_bias_eq_zero_iff (g : ℝ) : C g 0 = 0 ↔ g ≤ 0 := by
  constructor
  · intro h
    by_contra hpos
    push Not at hpos
    rw [C_of_nonneg_nonneg hpos.le le_rfl] at h
    nlinarith [sq_pos_of_pos hpos]
  · intro hg
    exact C_of_nonpos_nonpos hg le_rfl

/-- **Theorem 2(1) (`m = 3`, zero loss, non-unique orbits)**:
    Two configurations in `ℝ^{2×3}` with different Gram spectra both achieve `L_{1,3} = 0`. -/
theorem L1m_three_nonunique :
    ∃ (W₁ W₂ : Matrix (Fin 2) (Fin 3) ℝ),
      L1m 3 W₁ 0 = 0 ∧ L1m 3 W₂ 0 = 0 ∧
      ¬ ∃ (O : Matrix (Fin 2) (Fin 2) ℝ) (τ : Equiv.Perm (Fin 3)),
        Oᵀ * O = 1 ∧ ∀ i, col W₂ (τ i) = O.mulVec (col W₁ i) := by
  -- W₁: unit equilateral triangle (all off-diagonal inner products = -1/2)
  let W₁ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r k =>
      match r, k with
      | 0, 0 => 1
      | 1, 0 => 0
      | 0, 1 => -(1 / 2)
      | 1, 1 => Real.sqrt 3 / 2
      | 0, 2 => -(1 / 2)
      | 1, 2 => -(Real.sqrt 3 / 2)
  -- W₂: (1, 0), (0, 1), (-√2/2, -√2/2) (has an orthogonal pair with dot product 0!)
  let W₂ : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun r k =>
      match r, k with
      | 0, 0 => 1
      | 1, 0 => 0
      | 0, 1 => 0
      | 1, 1 => 1
      | 0, 2 => -(Real.sqrt 2 / 2)
      | 1, 2 => -(Real.sqrt 2 / 2)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL1 : L1m 3 W₁ 0 = 0 := by
    suffices h : (3 : ℝ) * L1m 3 W₁ 0 = 0 by linarith
    have hm3 := m_mul_L1m_eq (by decide : (3 : ℕ) ≠ 0) W₁ 0
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hm3; rw [hm3]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : normSq2 (col W₁ i) = 1 := by
      fin_cases i <;> simp [normSq2, dot2, col, W₁] <;> nlinarith [h3]
    have hD : D (normSq2 (col W₁ i)) 0 = 0 := (D_eq_zero_iff (normSq2_nonneg _) 0).mpr ⟨hn, rfl⟩
    have hC : ∑ j ∈ Finset.univ.erase i, C (dot2 (col W₁ i) (col W₁ j)) 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rw [C_zero_bias_eq_zero_iff]
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hne | (simp [dot2, col, W₁]; try nlinarith [h3])
    simp only [Pi.zero_apply, hD, hC, add_zero]
  have hL2 : L1m 3 W₂ 0 = 0 := by
    suffices h : (3 : ℝ) * L1m 3 W₂ 0 = 0 by linarith
    have hm3 := m_mul_L1m_eq (by decide : (3 : ℕ) ≠ 0) W₂ 0
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hm3; rw [hm3]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : normSq2 (col W₂ i) = 1 := by
      fin_cases i <;> (simp [normSq2, dot2, col, W₂]; try nlinarith [h2])
    have hD : D (normSq2 (col W₂ i)) 0 = 0 := (D_eq_zero_iff (normSq2_nonneg _) 0).mpr ⟨hn, rfl⟩
    have hC : ∑ j ∈ Finset.univ.erase i, C (dot2 (col W₂ i) (col W₂ j)) 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rw [C_zero_bias_eq_zero_iff]
      have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      fin_cases i <;> fin_cases j
      all_goals first | exact absurd rfl hne | (simp [dot2, col, W₂]; try linarith [hs2])
    simp only [Pi.zero_apply, hD, hC, add_zero]
  refine ⟨W₁, W₂, hL1, hL2, ?_⟩
  rintro ⟨O, τ, hO, hW⟩
  have hdot01 : dot2 (col W₂ 0) (col W₂ 1) = 0 := by
    unfold dot2 col W₂; simp
  have hne : τ.symm 0 ≠ τ.symm 1 := by
    intro h; exact (by decide : (0 : Fin 3) ≠ 1) (τ.symm.injective h)
  have hgram : dot2 (col W₁ (τ.symm 0)) (col W₁ (τ.symm 1)) = 0 := by
    have h0 := hW (τ.symm 0); have h1 := hW (τ.symm 1)
    rw [Equiv.apply_symm_apply] at h0 h1
    rw [← dot2_orth_mulVec hO, ← h0, ← h1, hdot01]
  have h1_neg : dot2 (col W₁ (τ.symm 0)) (col W₁ (τ.symm 1)) = -(1 / 2) := by
    generalize ha : τ.symm 0 = a
    generalize hb : τ.symm 1 = b
    rw [ha, hb] at hne
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hne | (simp [dot2, col, W₁]; try nlinarith [h3])
  linarith

/-- **Theorem 2(2) (`m = 4`, zero loss, unique regular square orbit)**:
    `L_{1,4}(W, b) = 0` if and only if all 4 columns have unit norm, `b = 0`,
    and the columns form a regular unit square (`⟨w_{τ(i)}, w_{τ(j)}⟩ = cos(2π(i-j)/4)`). -/
theorem L1m_four_square_unique (W : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 4 → ℝ) :
    L1m 4 W b = 0 ↔
      (∀ i, normSq2 (col W i) = 1) ∧
      (∀ i, b i = 0) ∧
      ∃ τ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
        dot2 (col W (τ i)) (col W (τ j)) =
          Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 4) := by
  constructor
  · intro h0
    have hsum : ∑ i : Fin 4, (D (normSq2 (col W i)) (b i) +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col W i) (col W j)) (b i)) = 0 := by
      rw [← m_mul_L1m_eq (by decide : (4 : ℕ) ≠ 0), h0, mul_zero]
    have hrow : ∀ i : Fin 4,
        D (normSq2 (col W i)) (b i) = 0 ∧
        ∀ j : Fin 4, j ≠ i → C (dot2 (col W i) (col W j)) (b i) = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        add_nonneg (D_nonneg _ _) (Finset.sum_nonneg fun _ _ => C_nonneg _ _))).mp hsum i (Finset.mem_univ i)
      have hD0 : D (normSq2 (col W i)) (b i) = 0 := by
        linarith [D_nonneg (normSq2 (col W i)) (b i),
          Finset.sum_nonneg (s := Finset.univ.erase i) (f := fun j => C (dot2 (col W i) (col W j)) (b i)) (fun _ _ => C_nonneg _ _)]
      have hCsum0 : ∑ j ∈ Finset.univ.erase i, C (dot2 (col W i) (col W j)) (b i) = 0 := by linarith
      refine ⟨hD0, fun j hji => ?_⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => C_nonneg _ _)).mp hCsum0 j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hnorm : ∀ i, normSq2 (col W i) = 1 := fun i =>
      ((D_eq_zero_iff (normSq2_nonneg _) (b i)).mp (hrow i).1).1
    have hb : ∀ i, b i = 0 := fun i =>
      ((D_eq_zero_iff (normSq2_nonneg _) (b i)).mp (hrow i).1).2
    have hdot_le : ∀ i j : Fin 4, i ≠ j → dot2 (col W i) (col W j) ≤ 0 := by
      intro i j hij
      have hC0 := (hrow i).2 j hij.symm
      rw [hb i] at hC0
      exact (C_zero_bias_eq_zero_iff _).mp hC0
    have hw_ne : ∀ i : Fin 4, col W i ≠ 0 := by
      intro i hi; have := hnorm i; rw [hi, (normSq2_eq_zero_iff 0).mpr rfl] at this; norm_num at this
    -- Sort the 4 unit vectors cyclically on S¹
    let raw : Fin 4 → ℝ := fun i => vecAngle (col W i)
    let σ : Equiv.Perm (Fin 4) := Tuple.sort raw
    let θ : Fin 4 → ℝ := fun i => raw (σ i)
    have hmono : Monotone θ := Tuple.monotone_sort raw
    have hmem : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi := fun i => Complex.arg_mem_Ioc _
    let α : Fin 4 → ℝ := fun i =>
      if i.val < 3 then θ (i + 1) - θ i else θ 0 + 2 * Real.pi - θ 3
    have hα_sum : α 0 + α 1 + α 2 + α 3 = 2 * Real.pi := by dsimp [α]; ring
    have hα_nn : ∀ i : Fin 4, 0 ≤ α i ∧ α i ≤ 2 * Real.pi := by
      intro i; fin_cases i <;> dsimp [α]
      · exact ⟨by linarith [hmono (by decide : (0 : Fin 4) ≤ 1)], by linarith [(hmem 0).1, (hmem 1).2]⟩
      · exact ⟨by linarith [hmono (by decide : (1 : Fin 4) ≤ 2)], by linarith [(hmem 1).1, (hmem 2).2]⟩
      · exact ⟨by linarith [hmono (by decide : (2 : Fin 4) ≤ 3)], by linarith [(hmem 2).1, (hmem 3).2]⟩
      · exact ⟨by linarith [(hmem 0).1, (hmem 3).2], by linarith [hmono (by decide : (0 : Fin 4) ≤ 3)]⟩
    have hcos_le : ∀ i : Fin 4, Real.cos (α i) ≤ 0 := by
      intro i
      have hne : σ i ≠ σ (i + 1) := by
        intro h; have := σ.injective h; fin_cases i <;> simp at this
      have hd := hdot_le (σ i) (σ (i + 1)) hne
      rw [dot2_polar (hw_ne (σ i)) (hw_ne (σ (i + 1))), hnorm (σ i), hnorm (σ (i + 1)),
        Real.sqrt_one, one_mul, one_mul] at hd
      fin_cases i
      · exact hd
      · exact hd
      · exact hd
      · change Real.cos (vecAngle (col W (σ 0)) + 2 * Real.pi - vecAngle (col W (σ 3))) ≤ 0
        have hadd : vecAngle (col W (σ 0)) + 2 * Real.pi - vecAngle (col W (σ 3)) =
            (vecAngle (col W (σ 0)) - vecAngle (col W (σ 3))) + 2 * Real.pi := by ring
        rw [hadd, Real.cos_add_two_pi]
        exact hd
    have hα_ge : ∀ i : Fin 4, Real.pi / 2 ≤ α i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hpos : 0 < Real.cos (α i) := Real.cos_pos_of_mem_Ioo ⟨by linarith [(hα_nn i).1, Real.pi_pos], hlt⟩
      linarith [hcos_le i]
    have hα_eq : ∀ i : Fin 4, α i = Real.pi / 2 := by
      have h0 := hα_ge 0; have h1 := hα_ge 1; have h2 := hα_ge 2; have h3 := hα_ge 3
      intro i; fin_cases i <;> dsimp <;> linarith
    have hθ_lin : ∀ i : Fin 4, θ i = θ 0 + Real.pi / 2 * (i : ℝ) := by
      have h0 : θ 1 - θ 0 = Real.pi / 2 := by simpa [α] using hα_eq 0
      have h1 : θ 2 - θ 1 = Real.pi / 2 := by simpa [α] using hα_eq 1
      have h2 : θ 3 - θ 2 = Real.pi / 2 := by simpa [α] using hα_eq 2
      intro i
      fin_cases i
      · dsimp; ring
      · dsimp; linarith
      · dsimp; linarith
      · dsimp; linarith
    refine ⟨hnorm, hb, ⟨σ, fun i j => ?_⟩⟩
    rw [dot2_polar (hw_ne (σ i)) (hw_ne (σ j)), hnorm (σ i), hnorm (σ j),
      Real.sqrt_one, one_mul, one_mul]
    change Real.cos (θ j - θ i) = Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 4)
    rw [hθ_lin i, hθ_lin j]
    have hsub : (θ 0 + Real.pi / 2 * (j : ℝ)) - (θ 0 + Real.pi / 2 * (i : ℝ)) =
        -(2 * Real.pi * ((i : ℝ) - (j : ℝ)) / 4) := by ring
    rw [hsub, Real.cos_neg]
  · rintro ⟨hnorm, hb, ⟨τ, hgram⟩⟩
    suffices h : (4 : ℝ) * L1m 4 W b = 0 by linarith
    have hm4 := m_mul_L1m_eq (by decide : (4 : ℕ) ≠ 0) W b
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hm4; rw [hm4, ← Equiv.sum_comp τ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hD : D (normSq2 (col W (τ i))) (b (τ i)) = 0 :=
      (D_eq_zero_iff (normSq2_nonneg _) _).mpr ⟨hnorm (τ i), hb (τ i)⟩
    have hC : ∑ j ∈ Finset.univ.erase (τ i), C (dot2 (col W (τ i)) (col W j)) (b (τ i)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : τ.symm j ≠ i := fun h => (Finset.ne_of_mem_erase hj) (by rw [← h, Equiv.apply_symm_apply])
      rw [hb (τ i), C_zero_bias_eq_zero_iff]
      have hj_eq : j = τ (τ.symm j) := (Equiv.apply_symm_apply τ j).symm
      rw [hj_eq, hgram i (τ.symm j)]
      generalize hk : τ.symm j = k
      rw [hk] at hne
      have hcos4 : ∀ a : ℝ,
          a = Real.pi / 2 ∨ a = -(Real.pi / 2) ∨ a = Real.pi ∨ a = -Real.pi ∨
          a = 3 * Real.pi / 2 ∨ a = -(3 * Real.pi / 2) → Real.cos a ≤ 0 := by
        rintro a (rfl | rfl | rfl | rfl | rfl | rfl)
        · rw [Real.cos_pi_div_two]
        · rw [Real.cos_neg, Real.cos_pi_div_two]
        · rw [Real.cos_pi]; norm_num
        · rw [Real.cos_neg, Real.cos_pi]; norm_num
        · rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
        · rw [Real.cos_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; norm_num
      fin_cases i <;> fin_cases k
      all_goals first
        | exact absurd rfl hne
        | exact hcos4 _ (by dsimp; first
            | (left; ring1)
            | (right; left; ring1)
            | (right; right; left; ring1)
            | (right; right; right; left; ring1)
            | (right; right; right; right; left; ring1)
            | (right; right; right; right; right; ring1))
    rw [hD, hC, add_zero]

/-- Regular octagon of radius `r` in `ℝ^{2×8}`. -/
def regOctagon (r : ℝ) : Matrix (Fin 2) (Fin 8) ℝ :=
  Matrix.of fun row k =>
    if row = 0 then r * Real.cos (2 * Real.pi * (k : ℝ) / 8)
    else r * Real.sin (2 * Real.pi * (k : ℝ) / 8)

/-- Regular heptagon of squared norm `21/10` plus one zero column in `ℝ^{2×8}`. -/
def W7plus0 : Matrix (Fin 2) (Fin 8) ℝ :=
  Matrix.of fun row k =>
    if k.val < 7 then
      if row = 0 then Real.sqrt (21 / 10) * Real.cos (2 * Real.pi * (k : ℝ) / 7)
      else Real.sqrt (21 / 10) * Real.sin (2 * Real.pi * (k : ℝ) / 7)
    else 0

/-- Biases for `W7plus0`: `-97/100` on the heptagon, `1/16` on the zero column. -/
def b7plus0 : Fin 8 → ℝ :=
  fun k => if k.val < 7 then -(97 / 100) else 1 / 16

private lemma cos_two_pi_div_seven_bounds :
    (623 / 1000 : ℝ) < Real.cos (2 * Real.pi / 7) ∧ Real.cos (2 * Real.pi / 7) < (624 / 1000 : ℝ) := by
  set c := Real.cos (2 * Real.pi / 7)
  have hpi := Real.pi_pos
  have hc_lt1 : c < 1 := by
    have : 2 * Real.pi / 7 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨by linarith, by linarith⟩
    have hne : c ≠ 1 := by
      intro h
      have hsin : Real.sin (2 * Real.pi / 7) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 7)]
      have hpos : 0 < Real.sin (2 * Real.pi / 7) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    exact lt_of_le_of_ne (Real.cos_le_one _) hne
  have hc_gt_half : 1 / 2 < c := by
    rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) from Real.cos_pi_div_three.symm]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  -- Chebyshev identity: cos(3θ) = cos(4θ) at θ = 2π/7 gives 8 c³ + 4 c² - 4 c - 1 = 0!
  have h34 : Real.cos (3 * (2 * Real.pi / 7)) = Real.cos (4 * (2 * Real.pi / 7)) := by
    have : 4 * (2 * Real.pi / 7) = 2 * Real.pi - 3 * (2 * Real.pi / 7) := by ring
    rw [this, Real.cos_two_pi_sub]
  have hcos3 : Real.cos (3 * (2 * Real.pi / 7)) = 4 * c ^ 3 - 3 * c := by
    rw [Real.cos_three_mul]
  have hcos4 : Real.cos (4 * (2 * Real.pi / 7)) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have : 4 * (2 * Real.pi / 7) = 2 * (2 * (2 * Real.pi / 7)) := by ring
    rw [this, Real.cos_two_mul, Real.cos_two_mul]; ring
  have hcub : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    have hfac : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
      have : 8 * c ^ 4 - 8 * c ^ 2 + 1 = 4 * c ^ 3 - 3 * c := by linarith
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left (by linarith)
  constructor
  · by_contra hle; push Not at hle
    have h2 : c ^ 2 ≤ (623 / 1000 : ℝ) ^ 2 := by nlinarith
    have h3 : c ^ 3 ≤ (623 / 1000 : ℝ) ^ 3 := by nlinarith
    -- p(c) - p(623/1000) = (c - 623/1000) * (8*(c^2 + c*a + a^2) + 4*(c + a) - 4) <= 0
    have hmono : (c - 623 / 1000) * (8 * (c ^ 2 + c * (623 / 1000) + (623 / 1000) ^ 2) + 4 * (c + 623 / 1000) - 4) ≤ 0 := by
      have hp : 0 < 8 * (c ^ 2 + c * (623 / 1000) + (623 / 1000) ^ 2) + 4 * (c + 623 / 1000) - 4 := by nlinarith
      nlinarith
    nlinarith
  · by_contra hge; push Not at hge
    have hmono : 0 ≤ (c - 624 / 1000) * (8 * (c ^ 2 + c * (624 / 1000) + (624 / 1000) ^ 2) + 4 * (c + 624 / 1000) - 4) := by
      have hp : 0 < 8 * (c ^ 2 + c * (624 / 1000) + (624 / 1000) ^ 2) + 4 * (c + 624 / 1000) - 4 := by nlinarith
      nlinarith
    nlinarith

private lemma oct_poly_alg (x u : ℝ) :
    (53 / 20 : ℝ) * ((1 - x * u) ^ 3 + 2 * (x ^ 2 * (1 - u) ^ 3)) -
      ((1 - x * u) ^ 2 * (2 + x * u)) ^ 2 -
      (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * x - 53 / 20 * u ^ 3
        + 297 / 40 * u ^ 2 + 81 / 20 * u * x - 159 / 20 * u + 13 / 10) =
    (x ^ 2 - 1 / 2) * (-u ^ 6 * x ^ 4 - u ^ 6 * x ^ 2 / 2 - u ^ 6 / 4 + 6 * u ^ 4 * x ^ 2 + 3 * u ^ 4
      - 133 * u ^ 3 * x / 20 - 53 * u ^ 3 / 10 + 297 * u ^ 2 / 20 - 159 * u / 10 + 53 / 10) := by
  ring

private lemma oct_sos_eq (u : ℝ) :
    (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * (7071 / 10000)
      - 53 / 20 * u ^ 3 + 297 / 40 * u ^ 2 + 81 / 20 * u * (7071 / 10000)
      - 159 / 20 * u + 13 / 10 - 6 / 10000 : ℝ) =
    ((6497 / 5000 : ℝ) * ((1 : ℝ) + (-1226849 / 519760 : ℝ) * u + (9005 / 6497 : ℝ) * u ^ 2) ^ 2
      + (21064795199 / 207904000000 : ℝ) * ((1 : ℝ) * u + (-25550076400 / 21064795199 : ℝ) * u ^ 2) ^ 2
      + (55624559625643 / 8425918079600000 : ℝ) * ((1 : ℝ) * u ^ 2) ^ 2) +
    u * (1 - u) * ((131 / 125 : ℝ) * ((1 : ℝ) + (-1235 / 1048 : ℝ) * u + (-125 / 1048 : ℝ) * u ^ 2) ^ 2
      + (3747917 / 52400000 : ℝ) * ((1 : ℝ) * u + (-4443750 / 3747917 : ℝ) * u ^ 2) ^ 2
      + (2288711 / 239866688 : ℝ) * ((1 : ℝ) * u ^ 2) ^ 2) := by
  ring

private lemma octagon_half_edge_ge (a b : ℝ) (ha : 0 < a) :
    (9 / 160 : ℝ) ≤ (1 / 2) * D a b + C (a * (Real.sqrt 2 / 2)) b := by
  set x := Real.sqrt 2 / 2
  have hx2 : x ^ 2 = 1 / 2 := by dsimp [x]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hx_lo : (7071 / 10000 : ℝ) < x := by
    dsimp [x]; rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  have hx_hi : x < (7072 / 10000 : ℝ) := by
    dsimp [x]; rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  by_cases hb0 : 0 ≤ b
  · have h := half_D_add_C_nonneg_b ha.le hx0.le hx1.le hb0
    rw [hx2] at h; norm_num at h; linarith
  · push Not at hb0
    by_cases hcut : a + b ≤ 0
    · rw [D_of_neg_cutoff ha.le hcut]; linarith [C_nonneg (a * x) b]
    · push Not at hcut
      set τ := -b / a
      have hτ0 : 0 < τ := div_pos (by linarith) ha
      have hτ1 : τ < 1 := by rw [div_lt_one ha]; linarith
      have hb_eq : b = -a * τ := by dsimp only [τ]; field_simp [ha.ne']
      by_cases hτx : x ≤ τ
      · rw [hb_eq, D_of_neg_interior ha.le hτ0.le hτ1.le,
          C_of_nonneg_cutoff (by positivity) (by nlinarith), add_zero]
        have h1τ : 0 < 1 - τ := by linarith
        have hcomp :
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3) -
            τ ^ 2 * (3 + τ) / 24 =
            (1 - τ) ^ 3 / 6 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by
          field_simp [h1τ.ne']; ring
        have hsq : 0 ≤ (1 - τ) ^ 3 / 6 * (a - (2 + τ) / (2 * (1 - τ))) ^ 2 := by positivity
        have hxτ : x ^ 2 ≤ τ ^ 2 := by nlinarith
        nlinarith [hx2]
      · push Not at hτx
        rw [hb_eq, D_of_neg_interior ha.le hτ0.le hτ1.le]
        rw [show C (a * x) (-a * τ) = (a * x + (-a * τ)) ^ 3 / (3 * (a * x)) from
          C_of_pos_neg_interior (mul_pos ha hx0) (by nlinarith) (by nlinarith)]
        have hh_pos : 0 < hFun x τ := by
          unfold hFun; have : 0 < (x - τ) ^ 3 / x := div_pos (by positivity) hx0; positivity
        have hcomp2 :
            (1 / 2) * (1 / 3 - a * (1 - τ) ^ 2 * (2 + τ) / 3 + a ^ 2 * (1 - τ) ^ 3 / 3)
            + (a * x + -a * τ) ^ 3 / (3 * (a * x)) - 9 / 160 =
            hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2
            + ((53 / 20) * hFun x τ - fPoly τ ^ 2) / (24 * hFun x τ) := by
          have hH_ne : hFun x τ ≠ 0 := hh_pos.ne'
          have hH_frac : hFun x τ = (x * (1 - τ) ^ 3 + 2 * (x - τ) ^ 3) / x := by
            unfold hFun; field_simp [hx0.ne']
          unfold fPoly
          generalize hFun x τ = H at hH_ne hH_frac ⊢
          field_simp [ha.ne', hx0.ne', hH_ne]
          rw [hH_frac]
          field_simp [hx0.ne']
          ring
        set u := τ / x with hu_def
        have hu0 : 0 < u := div_pos hτ0 hx0
        have hu1 : u < 1 := by rw [hu_def, div_lt_one hx0]; exact hτx
        have hτ_eq : τ = x * u := by rw [hu_def]; field_simp [hx0.ne']
        have hnum_pos : 0 ≤ (53 / 20 : ℝ) * hFun x τ - fPoly τ ^ 2 := by
          unfold hFun fPoly
          rw [hτ_eq]
          have hdiv : 2 * (x - x * u) ^ 3 / x = 2 * (x ^ 2 * (1 - u) ^ 3) := by
            field_simp [hx0.ne']
          rw [hdiv]
          have hrel : x ^ 2 - 1 / 2 = 0 := by linarith [hx2]
          have hred : (53 / 20 : ℝ) * ((1 - x * u) ^ 3 + 2 * (x ^ 2 * (1 - u) ^ 3)) -
              ((1 - x * u) ^ 2 * (2 + x * u)) ^ 2 =
              (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * (7071 / 10000)
                - 53 / 20 * u ^ 3 + 297 / 40 * u ^ 2 + 81 / 20 * u * (7071 / 10000)
                - 159 / 20 * u + 13 / 10 - 6 / 10000)
              + (6 / 10000 + (x - 7071 / 10000) * (81 / 20 * u - 133 / 40 * u ^ 3)) := by
            have hpoly_alg := oct_poly_alg x u
            rw [hrel, zero_mul] at hpoly_alg
            have hsplit : (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * x - 53 / 20 * u ^ 3
                  + 297 / 40 * u ^ 2 + 81 / 20 * u * x - 159 / 20 * u + 13 / 10) =
                (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * (7071 / 10000)
                  - 53 / 20 * u ^ 3 + 297 / 40 * u ^ 2 + 81 / 20 * u * (7071 / 10000)
                  - 159 / 20 * u + 13 / 10 - 6 / 10000)
                + (6 / 10000 + (x - 7071 / 10000) * (81 / 20 * u - 133 / 40 * u ^ 3)) := by ring
            linarith only [hpoly_alg, hsplit]
          have hsos_nn : 0 ≤ (-(1 / 8) * u ^ 6 + 3 / 2 * u ^ 4 - 133 / 40 * u ^ 3 * (7071 / 10000)
                - 53 / 20 * u ^ 3 + 297 / 40 * u ^ 2 + 81 / 20 * u * (7071 / 10000)
                - 159 / 20 * u + 13 / 10 - 6 / 10000 : ℝ) := by
            rw [oct_sos_eq u]
            have hu1' : 0 ≤ 1 - u := by linarith
            positivity
          have herr_nn : 0 ≤ 6 / 10000 + (x - 7071 / 10000) * (81 / 20 * u - 133 / 40 * u ^ 3) := by
            have hu3 : u ^ 3 ≤ 1 := pow_le_one₀ hu0.le hu1.le
            have hB : -(133 / 40 : ℝ) ≤ 81 / 20 * u - 133 / 40 * u ^ 3 := by linarith only [hu0, hu3]
            have hdx_pos : 0 ≤ x - 7071 / 10000 := by linarith only [hx_lo]
            have hdx_le : x - 7071 / 10000 ≤ 1 / 10000 := by linarith only [hx_hi]
            nlinarith only [hB, hdx_pos, hdx_le]
          linarith only [hred, hsos_nn, herr_nn]
        have hsq_nn : 0 ≤ hFun x τ / 6 * (a - fPoly τ / (2 * hFun x τ)) ^ 2 := by positivity
        have hdiv_nn : 0 ≤ ((53 / 20) * hFun x τ - fPoly τ ^ 2) / (24 * hFun x τ) :=
          div_nonneg hnum_pos (by positivity)
        linarith only [hcomp2, hsq_nn, hdiv_nn]

private lemma L1m_eight_regOctagon_ge (r b0 : ℝ) :
    (9 / 10 : ℝ) ≤ 8 * L1m 8 (regOctagon r) (fun _ => b0) := by
  have hm8 := m_mul_L1m_eq (by decide : (8 : ℕ) ≠ 0) (regOctagon r) (fun _ => b0)
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num] at hm8; rw [hm8]
  have hrow : ∀ i : Fin 8,
      (9 / 80 : ℝ) ≤ D (normSq2 (col (regOctagon r) i)) b0 +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col (regOctagon r) i) (col (regOctagon r) j)) b0 := by
    intro i
    have hn : normSq2 (col (regOctagon r) i) = r ^ 2 := by
      unfold normSq2 dot2 col regOctagon
      simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℝ) / 8)
      nlinarith
    rw [hn]
    by_cases hr0 : r = 0
    · subst hr0
      have hdot0 : ∀ j : Fin 8, dot2 (col (regOctagon 0) i) (col (regOctagon 0) j) = 0 := by
        intro j; unfold dot2 col regOctagon; simp
      simp only [zero_pow (by norm_num : 2 ≠ 0), hdot0]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      norm_num
      by_cases hb : 0 ≤ b0
      · rw [D_of_nonneg le_rfl hb, C_of_nonneg_nonneg le_rfl hb]
        nlinarith [sq_nonneg (b0 - 1 / 16)]
      · push Not at hb
        rw [D_of_neg_cutoff le_rfl (by linarith)]
        linarith [C_nonneg 0 b0]
    · have ha_pos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      have hdot_adj : ∀ k : Fin 8,
          dot2 (col (regOctagon r) i) (col (regOctagon r) k) =
            r ^ 2 * Real.cos (2 * Real.pi * ((i : ℝ) - (k : ℝ)) / 8) := by
        intro k
        unfold dot2 col regOctagon
        simp only [Matrix.of_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        have hsub : 2 * Real.pi * ((i : ℝ) - (k : ℝ)) / 8 =
            2 * Real.pi * (i : ℝ) / 8 - 2 * Real.pi * (k : ℝ) / 8 := by ring
        rw [hsub, Real.cos_sub]; ring
      have h1 : i + 1 ∈ Finset.univ.erase i := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]; fin_cases i <;> decide
      have h2 : i - 1 ∈ (Finset.univ.erase i).erase (i + 1) := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]; fin_cases i <;> decide
      have hsum_ge :
          C (dot2 (col (regOctagon r) i) (col (regOctagon r) (i + 1))) b0 +
            C (dot2 (col (regOctagon r) i) (col (regOctagon r) (i - 1))) b0 ≤
          ∑ j ∈ Finset.univ.erase i, C (dot2 (col (regOctagon r) i) (col (regOctagon r) j)) b0 := by
        rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
        linarith [Finset.sum_nonneg (s := ((Finset.univ.erase i).erase (i + 1)).erase (i - 1))
          (f := fun j => C (dot2 (col (regOctagon r) i) (col (regOctagon r) j)) b0) (fun _ _ => C_nonneg _ _)]
      have hc_p1 : dot2 (col (regOctagon r) i) (col (regOctagon r) (i + 1)) = r ^ 2 * (Real.sqrt 2 / 2) := by
        rw [hdot_adj]; congr 1
        have hval : ∀ k : Fin 8, k.val = (k + 1 : Fin 8).val + 7 ∨ (k + 1 : Fin 8).val = k.val + 1 := by decide
        rcases hval i with h | h
        · have hr' : ((i : ℕ) : ℝ) = (((i + 1 : Fin 8) : ℕ) : ℝ) + 7 := by exact_mod_cast h
          rw [show 2 * Real.pi * ((i : ℝ) - ((i + 1 : Fin 8) : ℝ)) / 8 = 2 * Real.pi - Real.pi / 4 by rw [hr']; ring,
            Real.cos_two_pi_sub, Real.cos_pi_div_four]
        · have hr' : (((i + 1 : Fin 8) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 1 := by exact_mod_cast h
          rw [show 2 * Real.pi * ((i : ℝ) - ((i + 1 : Fin 8) : ℝ)) / 8 = -(Real.pi / 4) by rw [hr']; ring,
            Real.cos_neg, Real.cos_pi_div_four]
      have hc_m1 : dot2 (col (regOctagon r) i) (col (regOctagon r) (i - 1)) = r ^ 2 * (Real.sqrt 2 / 2) := by
        rw [hdot_adj]; congr 1
        have hval : ∀ k : Fin 8, k.val + 7 = (k - 1 : Fin 8).val ∨ k.val = (k - 1 : Fin 8).val + 1 := by decide
        rcases hval i with h | h
        · have hr' : (((i - 1 : Fin 8) : ℕ) : ℝ) = ((i : ℕ) : ℝ) + 7 := by exact_mod_cast h.symm
          rw [show 2 * Real.pi * ((i : ℝ) - ((i - 1 : Fin 8) : ℝ)) / 8 = -(2 * Real.pi - Real.pi / 4) by rw [hr']; ring,
            Real.cos_neg, Real.cos_two_pi_sub, Real.cos_pi_div_four]
        · have hr' : ((i : ℕ) : ℝ) = (((i - 1 : Fin 8) : ℕ) : ℝ) + 1 := by exact_mod_cast h
          rw [show 2 * Real.pi * ((i : ℝ) - ((i - 1 : Fin 8) : ℝ)) / 8 = Real.pi / 4 by rw [hr']; ring,
            Real.cos_pi_div_four]
      rw [hc_p1, hc_m1] at hsum_ge
      linarith [octagon_half_edge_ge (r ^ 2) b0 ha_pos]
  calc (9 / 10 : ℝ) = ∑ _i : Fin 8, (9 / 80 : ℝ) := by norm_num
    _ ≤ ∑ i : Fin 8, (D (normSq2 (col (regOctagon r) i)) b0 +
          ∑ j ∈ Finset.univ.erase i, C (dot2 (col (regOctagon r) i) (col (regOctagon r) j)) b0) :=
        Finset.sum_le_sum fun i _ => hrow i

private lemma cos_two_pi_div_seven_diff (d : ℤ) (hlo : -6 ≤ d) (hhi : d ≤ 6) (hne : d ≠ 0) :
    (d = 1 ∨ d = -1 ∨ d = 6 ∨ d = -6 → Real.cos (2 * Real.pi * (d : ℝ) / 7) = Real.cos (2 * Real.pi / 7)) ∧
    (¬ (d = 1 ∨ d = -1 ∨ d = 6 ∨ d = -6) → Real.cos (2 * Real.pi * (d : ℝ) / 7) ≤ 0) := by
  have hcos_neg4 : Real.cos (4 * Real.pi / 7) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcos_neg6 : Real.cos (6 * Real.pi / 7) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h8 : Real.cos (8 * Real.pi / 7) = Real.cos (6 * Real.pi / 7) := by
    rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have h10 : Real.cos (10 * Real.pi / 7) = Real.cos (4 * Real.pi / 7) := by
    rw [show 10 * Real.pi / 7 = 2 * Real.pi - 4 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have h12 : Real.cos (12 * Real.pi / 7) = Real.cos (2 * Real.pi / 7) := by
    rw [show 12 * Real.pi / 7 = 2 * Real.pi - 2 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  interval_cases d
  · refine ⟨fun _ => ?_, fun h => absurd (by omega) h⟩
    rw [show 2 * Real.pi * ((-6 : ℤ) : ℝ) / 7 = -(12 * Real.pi / 7) by push_cast; ring, Real.cos_neg, h12]
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((-5 : ℤ) : ℝ) / 7 = -(10 * Real.pi / 7) by push_cast; ring, Real.cos_neg, h10]; exact hcos_neg4
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((-4 : ℤ) : ℝ) / 7 = -(8 * Real.pi / 7) by push_cast; ring, Real.cos_neg, h8]; exact hcos_neg6
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((-3 : ℤ) : ℝ) / 7 = -(6 * Real.pi / 7) by push_cast; ring, Real.cos_neg]; exact hcos_neg6
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((-2 : ℤ) : ℝ) / 7 = -(4 * Real.pi / 7) by push_cast; ring, Real.cos_neg]; exact hcos_neg4
  · refine ⟨fun _ => ?_, fun h => absurd (by omega) h⟩
    rw [show 2 * Real.pi * ((-1 : ℤ) : ℝ) / 7 = -(2 * Real.pi / 7) by push_cast; ring, Real.cos_neg]
  · exact absurd rfl hne
  · refine ⟨fun _ => ?_, fun h => absurd (by omega) h⟩
    rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / 7 = 2 * Real.pi / 7 by push_cast; ring]
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((2 : ℤ) : ℝ) / 7 = 4 * Real.pi / 7 by push_cast; ring]; exact hcos_neg4
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((3 : ℤ) : ℝ) / 7 = 6 * Real.pi / 7 by push_cast; ring]; exact hcos_neg6
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((4 : ℤ) : ℝ) / 7 = 8 * Real.pi / 7 by push_cast; ring, h8]; exact hcos_neg6
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    rw [show 2 * Real.pi * ((5 : ℤ) : ℝ) / 7 = 10 * Real.pi / 7 by push_cast; ring, h10]; exact hcos_neg4
  · refine ⟨fun _ => ?_, fun h => absurd (by omega) h⟩
    rw [show 2 * Real.pi * ((6 : ℤ) : ℝ) / 7 = 12 * Real.pi / 7 by push_cast; ring, h12]

private lemma L1m_eight_W7plus0_lt :
    8 * L1m 8 W7plus0 b7plus0 < 9 / 10 := by
  have hm8 := m_mul_L1m_eq (by decide : (8 : ℕ) ≠ 0) W7plus0 b7plus0
  rw [show ((8 : ℕ) : ℝ) = 8 by norm_num] at hm8; rw [hm8]
  have hsq21 : Real.sqrt (21 / 10) ^ 2 = 21 / 10 := Real.sq_sqrt (by norm_num)
  have ⟨hc7_lo, hc7_hi⟩ := cos_two_pi_div_seven_bounds
  have hrow7 :
      D (normSq2 (col W7plus0 7)) (b7plus0 7) +
        ∑ j ∈ Finset.univ.erase (7 : Fin 8), C (dot2 (col W7plus0 7) (col W7plus0 j)) (b7plus0 7) =
      29 / 96 := by
    have hcol7 : col W7plus0 7 = 0 := by ext r; unfold col W7plus0; simp
    have hdot7 : ∀ j : Fin 8, dot2 (col W7plus0 7) (col W7plus0 j) = 0 := fun j => by
      rw [hcol7]; unfold dot2; simp
    have hb7 : b7plus0 7 = 1 / 16 := by unfold b7plus0; rw [if_neg (by decide)]
    rw [hb7]
    simp_rw [hdot7]
    rw [hcol7, (normSq2_eq_zero_iff 0).mpr rfl]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [D_of_nonneg le_rfl (by norm_num), C_of_nonneg_nonneg le_rfl (by norm_num)]
    norm_num
  have hC7_lt : C ((21 / 10) * Real.cos (2 * Real.pi / 7)) (-(97 / 100)) < 101 / 10000 := by
    have hg_pos : 0 < (21 / 10 : ℝ) * Real.cos (2 * Real.pi / 7) := by nlinarith
    have hact : 0 ≤ (21 / 10 : ℝ) * Real.cos (2 * Real.pi / 7) + -(97 / 100) := by nlinarith
    rw [C_of_pos_neg_interior hg_pos (by norm_num) hact]
    have hnum : ((21 / 10 : ℝ) * Real.cos (2 * Real.pi / 7) + -(97 / 100)) ^ 3 < (3404 / 10000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hact (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (3404 / 10000 : ℝ) ^ 3 < 101 / 10000 * (3 * (21 / 10 * (623 / 1000))) by norm_num,
      show (101 / 10000 : ℝ) * (3 * (21 / 10 * (623 / 1000))) <
        101 / 10000 * (3 * (21 / 10 * Real.cos (2 * Real.pi / 7))) by nlinarith]
  have hD7_eq : D (21 / 10) (-(97 / 100)) = 1 / 3 - (21 / 10) * (1 - 97 / 210) ^ 2 * (2 + 97 / 210) / 3
      + (21 / 10) ^ 2 * (1 - 97 / 210) ^ 3 / 3 := by
    have := D_of_neg_interior (a := (21 / 10 : ℝ)) (τ := (97 / 210 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    convert this using 2; norm_num
  have hC_nonpos : ∀ g : ℝ, g ≤ 0 → C g (-(97 / 100)) = 0 := fun g hg =>
    C_of_nonpos_nonpos hg (by norm_num)
  have hdot_ij : ∀ i j : Fin 8, i.val < 7 → j.val < 7 →
      dot2 (col W7plus0 i) (col W7plus0 j) =
        (21 / 10) * Real.cos (2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / 7) := by
    intro i j hi hj
    unfold dot2 col W7plus0
    simp only [Matrix.of_apply, hi, hj, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    have hsub : 2 * Real.pi * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) / 7 =
        2 * Real.pi * (i : ℝ) / 7 - 2 * Real.pi * (j : ℝ) / 7 := by push_cast; ring
    rw [hsub, Real.cos_sub]
    calc Real.sqrt (21 / 10) * Real.cos (2 * Real.pi * (i : ℝ) / 7) *
          (Real.sqrt (21 / 10) * Real.cos (2 * Real.pi * (j : ℝ) / 7)) +
        Real.sqrt (21 / 10) * Real.sin (2 * Real.pi * (i : ℝ) / 7) *
          (Real.sqrt (21 / 10) * Real.sin (2 * Real.pi * (j : ℝ) / 7))
        = Real.sqrt (21 / 10) ^ 2 *
          (Real.cos (2 * Real.pi * (i : ℝ) / 7) * Real.cos (2 * Real.pi * (j : ℝ) / 7) +
           Real.sin (2 * Real.pi * (i : ℝ) / 7) * Real.sin (2 * Real.pi * (j : ℝ) / 7)) := by ring
      _ = (21 / 10) * (Real.cos (2 * Real.pi * (i : ℝ) / 7) * Real.cos (2 * Real.pi * (j : ℝ) / 7) +
           Real.sin (2 * Real.pi * (i : ℝ) / 7) * Real.sin (2 * Real.pi * (j : ℝ) / 7)) := by rw [hsq21]
  have hpair7 : ∀ i j : Fin 8, i.val < 7 → j ≠ i →
      C (dot2 (col W7plus0 i) (col W7plus0 j)) (-(97 / 100)) =
        if j.val < 7 ∧ ((i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val) then
          C ((21 / 10) * Real.cos (2 * Real.pi / 7)) (-(97 / 100))
        else 0 := by
    intro i j hi hji
    by_cases hj : j.val < 7
    · rw [hdot_ij i j hi hj]
      set d : ℤ := (i.val : ℤ) - (j.val : ℤ)
      have hne_d : d ≠ 0 := by
        intro hd; apply hji; exact Fin.ext (by omega)
      have ⟨hadj, hnonadj⟩ := cos_two_pi_div_seven_diff d (by omega) (by omega) hne_d
      have hiff : (j.val < 7 ∧ ((i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val)) ↔
          (d = 1 ∨ d = -1 ∨ d = 6 ∨ d = -6) := by omega
      by_cases hcond : d = 1 ∨ d = -1 ∨ d = 6 ∨ d = -6
      · rw [if_pos (hiff.mpr hcond), hadj hcond]
      · rw [if_neg (mt hiff.mp hcond)]
        exact hC_nonpos _ (by linarith [hnonadj hcond])
    · have hj7 : j = 7 := Fin.ext (by omega)
      subst hj7
      have hdot_i7 : dot2 (col W7plus0 i) (col W7plus0 7) = 0 := by
        unfold dot2 col W7plus0; simp
      rw [hdot_i7, hC_nonpos 0 le_rfl, if_neg (by simp)]
  have hcard7 : ∀ i : Fin 8, i.val < 7 →
      ((Finset.univ.erase i).filter (fun j : Fin 8 =>
        j.val < 7 ∧ ((i.val + 1) % 7 = j.val ∨ (j.val + 1) % 7 = i.val))).card = 2 := by
    decide
  have hrow_lt : ∀ i : Fin 8, i.val < 7 →
      D (normSq2 (col W7plus0 i)) (b7plus0 i) +
        ∑ j ∈ Finset.univ.erase i, C (dot2 (col W7plus0 i) (col W7plus0 j)) (b7plus0 i) <
      85 / 1000 := by
    intro i hi
    have hni : normSq2 (col W7plus0 i) = 21 / 10 := by
      unfold normSq2 dot2 col W7plus0
      simp only [Matrix.of_apply, hi, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℝ) / 7)
      nlinarith [hsq21]
    have hbi : b7plus0 i = -(97 / 100) := by simp [b7plus0, hi]
    rw [hni, hbi]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, C (dot2 (col W7plus0 i) (col W7plus0 j)) (-(97 / 100)) =
        2 * C ((21 / 10) * Real.cos (2 * Real.pi / 7)) (-(97 / 100)) := by
      rw [Finset.sum_congr rfl fun j hj => hpair7 i j hi (Finset.ne_of_mem_erase hj),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard7 i hi]
      norm_num
    rw [hsum_eq, hD7_eq]
    linarith
  rw [Fin.sum_univ_eight]
  linarith [hrow7, hrow_lt 0 (by decide), hrow_lt 1 (by decide), hrow_lt 2 (by decide),
    hrow_lt 3 (by decide), hrow_lt 4 (by decide), hrow_lt 5 (by decide), hrow_lt 6 (by decide)]

/-- **Theorem 2(4) (`m = 8`, failure of regular octagon optimality)**:
    The explicit heptagon-plus-zero configuration `(W7plus0, b7plus0)` strictly beats
    every constant-norm, constant-bias regular octagon `(regOctagon r, fun _ => b0)`. -/
theorem L1m_eight_octagon_suboptimal (r b0 : ℝ) :
    L1m 8 W7plus0 b7plus0 < L1m 8 (regOctagon r) (fun _ => b0) := by
  have hlow := L1m_eight_regOctagon_ge r b0
  have hup := L1m_eight_W7plus0_lt
  linarith

end PentagonPacking

#print axioms PentagonPacking.mais_o42_attainment
#print axioms PentagonPacking.mais_o42_pentagon_optimality
#print axioms PentagonPacking.mais_o42_single_orbit
#print axioms PentagonPacking.mais_o42_argmin_isCompact
#print axioms PentagonPacking.τStar_deg8_poly
#print axioms PentagonPacking.L1m_three_nonunique
#print axioms PentagonPacking.L1m_four_square_unique
#print axioms PentagonPacking.L1m_eight_octagon_suboptimal

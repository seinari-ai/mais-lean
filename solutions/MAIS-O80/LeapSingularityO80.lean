import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# MAIS-O80: Leap and the singularity data at initialization

The note proves the analytic and dynamical statements. This file checks the
product inverse-moment estimate, two-column algebra, radial interval bound,
uniqueness under a power-log asymptotic, Walsh identity and ordering costs.
-/

namespace LeapSingularityO80

open Real Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-! ## Product estimates -/

/-- Under a product probability law, suppose each nonnegative extended variable has
probability at most `K / 2^n` of exceeding `2^(r*n)`. The minimum of `m > r` such
variables has uniformly bounded expectation. Apply to the reciprocals of absolute
coordinate differences; an exact zero is assigned infinite reciprocal. -/
theorem product_inverse_moment {r m : ℕ} (hr : 0 < r) (hm : r < m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (K : ℝ≥0∞)
    (F : Fin m → ℝ → ℝ≥0∞) (hF : ∀ i, Measurable (F i))
    (htail : ∀ i (n : ℕ), μ {x | ((2 : ℝ≥0∞) ^ r) ^ n < F i x} ≤ K * (2⁻¹) ^ n) :
    (∫⁻ t, ⨅ i, F i (t i) ∂(Measure.pi fun _ : Fin m => μ)) ≤
      1 + (2 ^ r * K ^ m) * 2 := by
  let B : ℝ≥0∞ := 2 ^ r
  let ν := Measure.pi fun _ : Fin m => μ
  let S := fun (n : ℕ) i => {x | B ^ n < F i x}
  let E := fun n => Set.univ.pi (S n)
  let g := fun n => (E n).indicator (fun _ => B ^ (n + 1))
  have hE : ∀ n, MeasurableSet (E n) := fun n =>
    MeasurableSet.univ_pi fun i => measurableSet_lt measurable_const (hF i)
  have hg : ∀ n, Measurable (g n) := fun n => measurable_const.indicator (hE n)
  have hmaj (t : Fin m → ℝ) : (⨅ i, F i (t i)) ≤ 1 + ∑' n, g n t := by
    let H := ⨅ i, F i (t i)
    have hlim : Tendsto (fun n : ℕ => min H (B ^ n)) atTop (𝓝 H) := by
      have hB : 1 < B := one_lt_pow₀ (by norm_num) hr.ne'
      simpa using (tendsto_const_nhds (x := H)).min
        (ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hB)
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => exact (min_le_right _ _).trans (by simp)
    | succ n ih =>
      by_cases h : B ^ n < H
      · have ht : t ∈ E n := fun i _ => h.trans_le (iInf_le (fun j => F j (t j)) i)
        calc min H (B ^ (n + 1)) ≤ B ^ (n + 1) := min_le_right _ _
          _ = g n t := by simp [g, ht]
          _ ≤ ∑' j, g j t := ENNReal.le_tsum n
          _ ≤ 1 + ∑' j, g j t := le_add_self
      · rw [min_eq_left (le_of_not_gt h)] at ih
        exact (min_le_left _ _).trans ih
  have hint (n : ℕ) : (∫⁻ t, g n t ∂ν) ≤ B * K ^ m * (2⁻¹) ^ n := by
    have hbox : ν (E n) ≤ (K * (2⁻¹) ^ n) ^ m := by
      unfold ν E
      rw [Measure.pi_pi]
      simpa using Finset.prod_le_prod' (s := Finset.univ) fun i _ => htail i n
    unfold g
    rw [lintegral_indicator_const (hE n)]
    have hdecay : ((2 : ℝ≥0∞)⁻¹ ^ n) ^ m ≤ ((2 : ℝ≥0∞)⁻¹ ^ n) ^ (r + 1) :=
      pow_le_pow_of_le_one (by simp) (pow_le_one₀ (by simp) (by simp)) hm
    calc B ^ (n + 1) * ν (E n) ≤ B ^ (n + 1) * (K * (2⁻¹) ^ n) ^ m :=
            mul_le_mul_right hbox _
      _ ≤ B ^ (n + 1) * (K ^ m * ((2⁻¹) ^ n) ^ (r + 1)) := by
            rw [mul_pow]; gcongr
      _ = B * K ^ m * (2⁻¹) ^ n := by
            have hc : B ^ n * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ r = 1 := by
              unfold B
              rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, ← ENNReal.inv_pow]
              exact (congrArg (· ^ r) (ENNReal.mul_inv_cancel (by simp) (by simp))).trans (one_pow _)
            rw [pow_succ B, pow_succ _ r]
            calc _ = (B ^ n * ((2 : ℝ≥0∞)⁻¹ ^ n) ^ r) * (B * K ^ m * (2⁻¹) ^ n) := by ring
              _ = _ := by rw [hc, one_mul]
  refine (lintegral_mono (μ := ν) hmaj).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
    lintegral_tsum (fun n => (hg n).aemeasurable)]
  have hsum := ENNReal.tsum_le_tsum hint
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two] at hsum
  exact add_le_add le_rfl hsum

/-! ## Two output coefficients -/

/-- The sum over ordered row pairs is twice the two-column Gram determinant. -/
theorem twice_gram {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, ∑ j, (u i * v j - u j * v i) ^ 2) =
      2 * ((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) := by
  have h (i j : ι) : (u i * v j - u j * v i) ^ 2 =
      u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 - 2 * (u i * v i) * (u j * v j) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- One pivot and one residual coordinate control the area, even when the full
network has more columns than rows. -/
theorem pivot_minor_bound {ι : Type*} [Fintype ι] (u v : ι → ℝ) (p j : ι) (hp : u p ≠ 0) :
    (u p * (v j - (u j / u p) * v p)) ^ 2 ≤
      2 * ((∑ i, u i ^ 2) * (∑ i, v i ^ 2) - (∑ i, u i * v i) ^ 2) := by
  rw [← twice_gram, show u p * (v j - (u j / u p) * v p) = u p * v j - u j * v p by
    field_simp]
  apply le_trans _ (Finset.single_le_sum (f := fun i => ∑ k, (u i * v k - u k * v i) ^ 2)
    (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ p))
  exact Finset.single_le_sum (f := fun k => (u p * v k - u k * v p) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

/-- Triangular completion in two variables with arbitrary linear and constant terms.
The scaling factor `s` is the square root of the two-column Gram determinant. -/
theorem two_column_square (A B C P Q R x y s : ℝ) (hs : s ^ 2 = A * C - B ^ 2) (hne : s ≠ 0) :
    2 * A * ((A * x ^ 2 + 2 * B * x * y + C * y ^ 2) / 2 + P * x + Q * y + R) =
      (A * x + B * y + P) ^ 2 + (s * y + (A * Q - B * P) / s) ^ 2 +
        (2 * A * R - P ^ 2 - ((A * Q - B * P) / s) ^ 2) := by
  have h : s * ((A * Q - B * P) / s) = A * Q - B * P := mul_div_cancel₀ _ hne
  linear_combination -(y ^ 2) * hs - 2 * y * h

/-- After passing to the squared radius, a band of half-width `ε` has length at most `2 ε`,
regardless of the shift and of any further restrictions on the domain. -/
theorem radial_interval_bound (g ε : ℝ) :
    volume {u : ℝ | |u + g| < ε} ≤ ENNReal.ofReal (2 * ε) := by
  have hsub : {u : ℝ | |u + g| < ε} ⊆ Set.Ioo (-g - ε) (-g + ε) := by
    intro u hu
    have habs := abs_lt.mp (show |u + g| < ε from hu)
    exact ⟨by linarith, by linarith⟩
  calc volume {u : ℝ | |u + g| < ε} ≤ volume (Set.Ioo (-g - ε) (-g + ε)) := measure_mono hsub
    _ = ENNReal.ofReal ((-g + ε) - (-g - ε)) := Real.volume_Ioo
    _ = ENNReal.ofReal (2 * ε) := by ring_nf

/-- Uniqueness of `(λ, m) = (1, 1)` from two-sided linear volume bounds `c₁ ε ≤ V(ε) ≤ c₂ ε`. -/
theorem rlct_pair_unique_one_one (V : ℝ → ℝ) (c₁ c₂ ε₀ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hε₀ : 0 < ε₀)
    (hbd : ∀ ε, 0 < ε → ε < ε₀ → c₁ * ε ≤ V ε ∧ V ε ≤ c₂ * ε)
    (lam : ℝ) (m : ℕ) (hm : 1 ≤ m) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hasymp : Tendsto (fun ε => V ε / (ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)))
      (𝓝[>] 0) (nhds c₀)) :
    lam = 1 ∧ m = 1 := by
  -- Evaluate along ε_k = exp (-k) → 0⁺ so log (1 / ε_k) = k and ε_k ^ (1 - lam) = exp ((lam - 1) * k)
  have hseq_pos : ∀ k : ℕ, 0 < Real.exp (-(k : ℝ)) := fun k => Real.exp_pos _
  have hseq_tendsto : Tendsto (fun k : ℕ => Real.exp (-(k : ℝ))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
      (Filter.Eventually.of_forall hseq_pos)
  have hlim := hasymp.comp hseq_tendsto
  have hK₀ : ∃ K₀ : ℕ, ∀ k ≥ K₀, Real.exp (-(k : ℝ)) < ε₀ := by
    have hev := hseq_tendsto.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hε₀))
    exact Filter.eventually_atTop.mp hev
  rcases hK₀ with ⟨K₀, hK₀⟩
  -- For k ≥ max K₀ 2, the ratio sits between c₁ * exp ((lam - 1) * k) / k^(m-1) and c₂ * same
  have hratio_bounds : ∀ k ≥ max K₀ 2,
      c₁ * (Real.exp ((lam - 1) * (k : ℝ)) / ((k : ℝ) ^ (m - 1))) ≤
        V (Real.exp (-(k : ℝ))) / ((Real.exp (-(k : ℝ))) ^ lam *
          (Real.log (1 / Real.exp (-(k : ℝ)))) ^ (m - 1)) ∧
      V (Real.exp (-(k : ℝ))) / ((Real.exp (-(k : ℝ))) ^ lam *
          (Real.log (1 / Real.exp (-(k : ℝ)))) ^ (m - 1)) ≤
        c₂ * (Real.exp ((lam - 1) * (k : ℝ)) / ((k : ℝ) ^ (m - 1))) := by
    intro k hk
    have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlog : Real.log (1 / Real.exp (-(k : ℝ))) = (k : ℝ) := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hrpow : (Real.exp (-(k : ℝ))) ^ lam = Real.exp (-(lam * (k : ℝ))) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hV := hbd (Real.exp (-(k : ℝ))) (hseq_pos k) (hK₀ k hk0)
    have hden_pos : 0 < Real.exp (-(lam * (k : ℝ))) * (k : ℝ) ^ (m - 1) := by positivity
    have hexp_div : Real.exp (-(k : ℝ)) / Real.exp (-(lam * (k : ℝ))) =
        Real.exp ((lam - 1) * (k : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hlog, hrpow]
    constructor
    · calc c₁ * (Real.exp ((lam - 1) * (k : ℝ)) / (k : ℝ) ^ (m - 1))
          = (c₁ * Real.exp (-(k : ℝ))) / (Real.exp (-(lam * (k : ℝ))) * (k : ℝ) ^ (m - 1)) := by
              rw [← hexp_div]; field_simp [(Real.exp_pos _).ne', (pow_pos hk_pos _).ne']
        _ ≤ V (Real.exp (-(k : ℝ))) / (Real.exp (-(lam * (k : ℝ))) * (k : ℝ) ^ (m - 1)) :=
              div_le_div_of_nonneg_right hV.1 (le_of_lt hden_pos)
    · calc V (Real.exp (-(k : ℝ))) / (Real.exp (-(lam * (k : ℝ))) * (k : ℝ) ^ (m - 1))
          ≤ (c₂ * Real.exp (-(k : ℝ))) / (Real.exp (-(lam * (k : ℝ))) * (k : ℝ) ^ (m - 1)) :=
              div_le_div_of_nonneg_right hV.2 (le_of_lt hden_pos)
        _ = c₂ * (Real.exp ((lam - 1) * (k : ℝ)) / (k : ℝ) ^ (m - 1)) := by
              rw [← hexp_div]; field_simp [(Real.exp_pos _).ne', (pow_pos hk_pos _).ne']
  -- From hlim (converging to c₀ > 0), eventually the ratio is in (c₀ / 2, 2 c₀).
  have hev_pos := (tendsto_order.mp hlim).1 (c₀ / 2) (by linarith)
  have hev_ub := (tendsto_order.mp hlim).2 (2 * c₀) (by linarith)
  rcases Filter.eventually_atTop.mp (hev_pos.and hev_ub) with ⟨K₁, hK₁⟩
  -- Step 1: Prove lam = 1 by ruling out lam > 1 and lam < 1.
  have hlam : lam = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- lam < 1: exp ((lam - 1) * k) / k^(m-1) ≤ exp ((lam - 1) * k) → 0, contradicting > c₀ / 2
      have htend0 : Tendsto (fun k : ℕ => c₂ * Real.exp ((lam - 1) * (k : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (lam - 1) * (k : ℝ)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul c₂
      rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 (c₀ / 2) (by linarith)) with ⟨K₂, hK₂⟩
      set k := max (max K₀ 2) (max K₁ K₂)
      have hk_bd := (hratio_bounds k (le_max_left _ _)).2
      have hk_lim := (hK₁ k (le_trans (le_max_left _ _) (le_max_right _ _))).1
      dsimp only [Function.comp_apply] at hk_lim
      have hk_small := hK₂ k (le_trans (le_max_right _ _) (le_max_right _ _))
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (m - 1) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by
          have : 2 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
          exact_mod_cast (show 1 ≤ k by omega)
        exact one_le_pow₀ this
      have hdiv_le : Real.exp ((lam - 1) * (k : ℝ)) / (k : ℝ) ^ (m - 1) ≤ Real.exp ((lam - 1) * (k : ℝ)) :=
        div_le_self (le_of_lt (Real.exp_pos _)) hk_ge1
      nlinarith
    · -- lam > 1: exp ((lam - 1) * k) / k^(m-1) → +∞, contradicting < 2 c₀
      have hrate : 0 < lam - 1 := by linarith
      have htendTop : Tendsto (fun k : ℕ => c₁ * (Real.exp ((lam - 1) * (k : ℝ)) / (k : ℝ) ^ (m - 1)))
          atTop atTop := by
        have hbase : Tendsto (fun x : ℝ => Real.exp x / x ^ (m - 1)) atTop atTop :=
          Real.tendsto_exp_div_pow_atTop (m - 1)
        have hcomp : Tendsto (fun k : ℕ => Real.exp ((lam - 1) * (k : ℝ)) / ((lam - 1) * (k : ℝ)) ^ (m - 1))
            atTop atTop :=
          hbase.comp (Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop)
        have hmul_eq : ∀ k : ℕ, c₁ * (Real.exp ((lam - 1) * (k : ℝ)) / (k : ℝ) ^ (m - 1)) =
            (c₁ * (lam - 1) ^ (m - 1)) *
              (Real.exp ((lam - 1) * (k : ℝ)) / ((lam - 1) * (k : ℝ)) ^ (m - 1)) := by
          intro k
          rw [mul_pow]
          have hpow_ne : (lam - 1) ^ (m - 1) ≠ 0 := pow_ne_zero _ hrate.ne'
          field_simp [hpow_ne]
        simp_rw [hmul_eq]
        exact Tendsto.const_mul_atTop (by positivity) hcomp
      rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp htendTop) (2 * c₀ + 1)) with ⟨K₂, hK₂⟩
      set k := max (max K₀ 2) (max K₁ K₂)
      have hk_bd := (hratio_bounds k (le_max_left _ _)).1
      have hk_lim := (hK₁ k (le_trans (le_max_left _ _) (le_max_right _ _))).2
      dsimp only [Function.comp_apply] at hk_lim
      have hk_big := hK₂ k (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith
  -- Step 2: With lam = 1, the upper bound is c₂ / k^(m-1), forcing m = 1.
  have hm1 : m = 1 := by
    by_contra hne
    have hm_gt : 1 ≤ m - 1 := by omega
    have htend0 : Tendsto (fun k : ℕ => c₂ * (1 / (k : ℝ) ^ (m - 1))) atTop (nhds 0) := by
      have hpow : Tendsto (fun k : ℕ => (k : ℝ) ^ (m - 1)) atTop atTop :=
        (tendsto_pow_atTop (by omega : m - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (m - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow
      simpa using hdiv.const_mul c₂
    rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend0).2 (c₀ / 2) (by linarith)) with ⟨K₂, hK₂⟩
    set k := max (max K₀ 2) (max K₁ K₂)
    have hk_bd := (hratio_bounds k (le_max_left _ _)).2
    have hk_lim := (hK₁ k (le_trans (le_max_left _ _) (le_max_right _ _))).1
    dsimp only [Function.comp_apply] at hk_lim
    have hk_small := hK₂ k (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [hlam, sub_self, zero_mul, Real.exp_zero] at hk_bd
    rw [hlam] at hk_lim
    linarith
  exact ⟨hlam, hm1⟩

/-! ## Walsh representation and ordering costs -/

/-- Exact `2^m`-neuron Walsh representation identity: for EVERY activation `σ : ℝ → ℝ`,
    every `δ : ℝ`, and every Boolean vector `x : Fin m → ℝ` (`x_j ∈ {-1, 1}`),
      `∑_{ε ∈ {-1, 1}^m} (∏ ε_j) σ(δ ∑ ε_j x_j) = C(σ, δ) * ∏ x_j`. -/
theorem walsh_parity_exact_representation (m : ℕ) (σ : ℝ → ℝ) (δ : ℝ)
    (x : Fin m → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) :
    (∑ ε : Fin m → Bool,
      (∏ j : Fin m, (if ε j then (1 : ℝ) else -1)) *
        σ (δ * ∑ j : Fin m, (if ε j then (1 : ℝ) else -1) * x j)) =
    (∑ η : Fin m → Bool,
      (∏ j : Fin m, (if η j then (1 : ℝ) else -1)) *
        σ (δ * ∑ j : Fin m, (if η j then (1 : ℝ) else -1))) *
      (∏ j : Fin m, x j) := by
  -- Bijection on `Fin m → Bool`: flip coordinate `j` iff `x j = -1`.
  let sgn : Fin m → Bool := fun j => decide (x j = 1)
  have hsgn_val : ∀ j : Fin m, (if sgn j then (1 : ℝ) else -1) = x j := by
    intro j
    rcases hx j with h1 | hm1
    · simp [sgn, h1]
    · simp [sgn, hm1]; norm_num
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    Equiv.piCongrRight fun j =>
      { toFun := fun b => Bool.xor b (!sgn j)
        invFun := fun b => Bool.xor b (!sgn j)
        left_inv := fun b => by cases b <;> cases sgn j <;> rfl
        right_inv := fun b => by cases b <;> cases sgn j <;> rfl }
  have hmul_coord : ∀ (ε : Fin m → Bool) (j : Fin m),
      (if ε j then (1 : ℝ) else -1) * x j = (if e ε j then (1 : ℝ) else -1) := by
    intro ε j
    rw [← hsgn_val j]
    dsimp [e]
    cases h1 : ε j <;> cases h2 : sgn j <;> simp [h1, h2]
  have hprod : ∀ ε : Fin m → Bool,
      (∏ j : Fin m, (if ε j then (1 : ℝ) else -1)) =
        (∏ j : Fin m, (if e ε j then (1 : ℝ) else -1)) * (∏ j : Fin m, x j) := by
    intro ε
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← hmul_coord ε j, mul_assoc]
    have hxsq : x j * x j = 1 := by rcases hx j with h | h <;> rw [h] <;> norm_num
    rw [hxsq, mul_one]
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ fun ε => ?_
  rw [hprod ε]
  have hsum_eq : (∑ j : Fin m, (if ε j then (1 : ℝ) else -1) * x j) =
      ∑ j : Fin m, (if e ε j then (1 : ℝ) else -1) :=
    Finset.sum_congr rfl fun j _ => hmul_coord ε j
  rw [hsum_eq]
  ring

/-- Step-wise leap cost of an ordering `L : List (Finset (Fin d))` of Fourier subsets. -/
def orderingLeap {d : ℕ} : Finset (Fin d) → List (Finset (Fin d)) → ℕ
  | _, [] => 0
  | seen, S :: rest => max (S \ seen).card (orderingLeap (seen ∪ S) rest)

/-- Exact leap of a single-monomial target `f = χ_A`: `Leap({A}) = |A|`. -/
theorem leap_single_subset {d : ℕ} (A : Finset (Fin d)) :
    orderingLeap ∅ [A] = A.card := by
  simp [orderingLeap]

/-- Exact leap of a two-monomial target `f = χ_A + χ_B` with `A ⊆ B` and `2 |A| < |B|`:
    ordering `[A, B]` gives `|B| - |A|`, ordering `[B, A]` gives `|B|`, so the minimum
    is `|B| - |A| > |A|`. -/
theorem leap_two_nested_subsets {d : ℕ} (A B : Finset (Fin d))
    (hsub : A ⊆ B) (hgap : 2 * A.card < B.card) :
    min (orderingLeap ∅ [A, B]) (orderingLeap ∅ [B, A]) = B.card - A.card ∧
    A.card < B.card - A.card := by
  have hcard_diff : (B \ A).card = B.card - A.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hAB : orderingLeap ∅ [A, B] = B.card - A.card := by
    simp only [orderingLeap, Finset.sdiff_empty, Finset.empty_union, hcard_diff]
    omega
  have hBA : orderingLeap ∅ [B, A] = B.card := by
    have hdiff0 : A \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
    simp only [orderingLeap, Finset.sdiff_empty, Finset.empty_union, hdiff0, Finset.card_empty]
    omega
  rw [hAB, hBA]
  constructor <;> omega

#print axioms product_inverse_moment
#print axioms twice_gram
#print axioms pivot_minor_bound
#print axioms two_column_square
#print axioms radial_interval_bound
#print axioms rlct_pair_unique_one_one
#print axioms walsh_parity_exact_representation
#print axioms leap_single_subset
#print axioms leap_two_nested_subsets

end
end LeapSingularityO80

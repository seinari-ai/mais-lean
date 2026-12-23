import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAIS-O53: inequalities for the residual clock and the multiplicity limit

The ODE, probability estimates for the training ensemble and transport expansion
are proved in the accompanying manuscript. The last theorem takes the uniform
law as input and rules out a common iterated limit at two tolerances.
-/

namespace MAIS_O53

open MeasureTheory Filter Topology Set Finset
open scoped RealInnerProductSpace BigOperators

/-! ## 1. Sharp Single-Neuron Cubic Speed Constant and Path-Length Control -/

/-- The sharp single-neuron speed constant `C_max = 4 * √6 / 3 = √(32 / 3)`. -/
noncomputable def Cmax : ℝ := 4 * Real.sqrt 6 / 3

theorem Cmax_pos : 0 < Cmax := by
  unfold Cmax
  positivity

theorem Cmax_sq : Cmax ^ 2 = 32 / 3 := by
  unfold Cmax
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Exact algebraic bound for the squared Euclidean norm of `∇ μ_{abc}(ω)`:
for `x = u_a + v_b`, `y = w_{ab} - w_c`, and `R2 ≥ u_a^2 + v_b^2 + w_{ab}^2 + w_c^2`,
we have `8 x^2 y^2 + 2 x^4 ≤ (32 / 3) R2^2`. -/
theorem cubic_grad_sq_le (ua vb wab wc R2 : ℝ)
    (hR : ua ^ 2 + vb ^ 2 + wab ^ 2 + wc ^ 2 ≤ R2) :
    8 * (ua + vb) ^ 2 * (wab - wc) ^ 2 + 2 * (ua + vb) ^ 4 ≤ (32 / 3) * R2 ^ 2 := by
  have hx : (ua + vb) ^ 2 ≤ 2 * (ua ^ 2 + vb ^ 2) := by
    nlinarith [sq_nonneg (ua - vb)]
  have hy : (wab - wc) ^ 2 ≤ 2 * (wab ^ 2 + wc ^ 2) := by
    nlinarith [sq_nonneg (wab + wc)]
  have hxy : (ua + vb) ^ 2 + (wab - wc) ^ 2 ≤ 2 * R2 := by linarith
  have h1 : 8 * (ua + vb) ^ 2 * (wab - wc) ^ 2 + 2 * (ua + vb) ^ 4 ≤
      16 * (ua + vb) ^ 2 * R2 - 6 * (ua + vb) ^ 4 := by
    nlinarith [sq_nonneg (ua + vb)]
  have h2 : 16 * (ua + vb) ^ 2 * R2 - 6 * (ua + vb) ^ 4 =
      (32 / 3) * R2 ^ 2 - 6 * ((ua + vb) ^ 2 - (4 / 3) * R2) ^ 2 := by ring
  nlinarith [sq_nonneg ((ua + vb) ^ 2 - (4 / 3) * R2)]

/-- The sharp speed constant `C_max^2 = 32 / 3` is attained on the unit sphere at
`u_a = v_b = 1/√3`, `w_{ab} = 1/√6`, `w_c = -1/√6`. -/
theorem cubic_grad_sq_attained :
    let ua := 1 / Real.sqrt 3
    let vb := 1 / Real.sqrt 3
    let wab := 1 / Real.sqrt 6
    let wc := -(1 / Real.sqrt 6)
    ua ^ 2 + vb ^ 2 + wab ^ 2 + wc ^ 2 = 1 ∧
    8 * (ua + vb) ^ 2 * (wab - wc) ^ 2 + 2 * (ua + vb) ^ 4 = 32 / 3 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have h6ne : Real.sqrt 6 ≠ 0 := by positivity
  constructor
  · field_simp
    nlinarith
  · field_simp
    have h34 : Real.sqrt 3 ^ 4 = 9 := by nlinarith
    nlinarith

/-- Lower-bound constant `(C_max * √2)⁻¹ = √3 / 8` for `τ B_m √(log m)`. -/
theorem sharp_clock_lower_constant :
    (Cmax * Real.sqrt 2)⁻¹ = Real.sqrt 3 / 8 := by
  unfold Cmax
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6eq : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [h6eq]
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h3p : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith

/-- If a positive differentiable radius satisfies `|r'(s)| ≤ C * r(s)^2`, then
its reciprocal `y(s) = 1 / r(s)` has derivative bounded in absolute value by `C`. -/
theorem inv_radius_deriv_bound (r : ℝ → ℝ) (s C : ℝ) (hr : 0 < r s)
    (hd : DifferentiableAt ℝ r s) (hb : |deriv r s| ≤ C * (r s) ^ 2) :
    |deriv (fun t => (r t)⁻¹) s| ≤ C := by
  have hinv : HasDerivAt (fun t => (r t)⁻¹) (-(deriv r s) / (r s) ^ 2) s :=
    hd.hasDerivAt.inv hr.ne'
  rw [hinv.deriv, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hr)]
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr hb

/-- On any closed interval `[a, b]` where `r > 0` and `|r'| ≤ C r^2`, the reciprocal
`1 / r` is `C`-Lipschitz: `|1 / r(b) - 1 / r(a)| ≤ C * (b - a)`. -/
theorem inv_radius_lipschitz (r : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hpos : ∀ s ∈ Icc a b, 0 < r s)
    (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ r s)
    (hb : ∀ s ∈ Ioo a b, |deriv r s| ≤ C * (r s) ^ 2) :
    |(r b)⁻¹ - (r a)⁻¹| ≤ C * (b - a) := by
  have hcont : ContinuousOn (fun t => (r t)⁻¹) (Icc a b) :=
    fun s hs => ((hdiff s hs).hasDerivAt.inv (hpos s hs).ne').continuousAt.continuousWithinAt
  have hdiffIoo : DifferentiableOn ℝ (fun t => (r t)⁻¹) (Ioo a b) :=
    fun s hs => ((hdiff s (Ioo_subset_Icc_self hs)).hasDerivAt.inv
      (hpos s (Ioo_subset_Icc_self hs)).ne').differentiableAt.differentiableWithinAt
  have hdiffInt : DifferentiableOn ℝ (fun t => (r t)⁻¹) (interior (Icc a b)) := by
    rw [interior_Icc]; exact hdiffIoo
  have hle := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiffInt (C := C)
    (by
      rw [interior_Icc]
      intro s hs
      exact (abs_le.mp (inv_radius_deriv_bound r s C (hpos s (Ioo_subset_Icc_self hs))
        (hdiff s (Ioo_subset_Icc_self hs)) (hb s hs))).2)
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hge := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hcont hdiffInt (C := -C)
    (by
      rw [interior_Icc]
      intro s hs
      exact (abs_le.mp (inv_radius_deriv_bound r s C (hpos s (Ioo_subset_Icc_self hs))
        (hdiff s (Ioo_subset_Icc_self hs)) (hb s hs))).1)
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  rw [abs_le]
  constructor <;> linarith

/-- Small-neuron radius control: if `C * r(0) * s < 1` and `|r'| ≤ C r^2`,
then `r(s) ≤ r(0) / (1 - C * r(0) * s)`. -/
theorem small_neuron_radius_bound (r : ℝ → ℝ) (s C : ℝ) (hs : 0 ≤ s)
    (hpos : ∀ t ∈ Icc 0 s, 0 < r t) (hdiff : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ r t)
    (hb : ∀ t ∈ Ioo 0 s, |deriv r t| ≤ C * (r t) ^ 2) (hsmall : C * r 0 * s < 1) :
    r s ≤ r 0 / (1 - C * r 0 * s) := by
  have hlip := inv_radius_lipschitz r 0 s C hs hpos hdiff hb
  have hr0 : 0 < r 0 := hpos 0 (left_mem_Icc.mpr hs)
  have hrs : 0 < r s := hpos s (right_mem_Icc.mpr hs)
  have hsub : (r 0)⁻¹ - C * s ≤ (r s)⁻¹ := by
    have := (abs_le.mp hlip).1
    linarith
  have hden : 0 < 1 - C * r 0 * s := sub_pos.mpr hsmall
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hsub hrs.le
  rw [mul_inv_cancel₀ hrs.ne'] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul hr0.le
  have hsimp : r 0 * (r s * ((r 0)⁻¹ - C * s)) = r s * (1 - C * r 0 * s) := by
    field_simp
  linarith

/-! ## 2. Exact Per-Neuron Conservation Laws and Non-Death of Diverging Neurons -/

section ConservationLaws

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

def neuronMargin (u v w : G → ℝ) (a b c : G) : ℝ :=
  (u a + v b) ^ 2 * (w (a * b) - w c)

def gradU (u v w : G → ℝ) (a b c : G) (g : G) : ℝ :=
  if g = a then 2 * (u a + v b) * (w (a * b) - w c) else 0

def gradV (u v w : G → ℝ) (a b c : G) (g : G) : ℝ :=
  if g = b then 2 * (u a + v b) * (w (a * b) - w c) else 0

def gradW (u v _w : G → ℝ) (a b c : G) (g : G) : ℝ :=
  ((if g = a * b then (1 : ℝ) else 0) - (if g = c then 1 else 0)) * (u a + v b) ^ 2

theorem gradW_sum_zero (u v w : G → ℝ) (a b c : G) :
    ∑ g : G, gradW u v w a b c g = 0 := by
  simp [gradW, sub_mul, Finset.sum_sub_distrib]

theorem gradU_sum_eq_gradV_sum (u v w : G → ℝ) (a b c : G) :
    ∑ g : G, gradU u v w a b c g = ∑ g : G, gradV u v w a b c g := by
  simp [gradU, gradV]

theorem euler_uv_degree_two (u v w : G → ℝ) (a b c : G) :
    (∑ g : G, u g * gradU u v w a b c g) + (∑ g : G, v g * gradV u v w a b c g) =
      2 * neuronMargin u v w a b c := by
  simp [gradU, gradV, neuronMargin]
  ring

theorem euler_w_degree_one (u v w : G → ℝ) (a b c : G) :
    ∑ g : G, w g * gradW u v w a b c g = neuronMargin u v w a b c := by
  simp [gradW, neuronMargin, mul_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem layer_balance_inner_zero (u v w : G → ℝ) (a b c : G) :
    (∑ g : G, u g * gradU u v w a b c g) + (∑ g : G, v g * gradV u v w a b c g) -
      2 * (∑ g : G, w g * gradW u v w a b c g) = 0 := by
  rw [euler_uv_degree_two, euler_w_degree_one]
  ring

omit [Group G] [DecidableEq G] in
theorem centered_norm_sq_add_mean (x : G → ℝ) (hn : (Fintype.card G : ℝ) ≠ 0) :
    let m := (∑ g : G, x g) / (Fintype.card G : ℝ)
    ∑ g : G, x g ^ 2 = (∑ g : G, (x g - m) ^ 2) + (Fintype.card G : ℝ) * m ^ 2 := by
  intro m
  have hsum : ∑ g : G, x g = (Fintype.card G : ℝ) * m := by
    dsimp [m]; field_simp
  have hexp : ∑ g : G, (x g - m) ^ 2 =
      (∑ g : G, x g ^ 2) - 2 * m * (∑ g : G, x g) + (Fintype.card G : ℝ) * m ^ 2 := by
    have : ∀ g : G, (x g - m) ^ 2 = x g ^ 2 - 2 * m * x g + m ^ 2 := fun g => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum] at hexp
  linarith

omit [Group G] [DecidableEq G] in
theorem centered_balance_split (u v w : G → ℝ) (hn : (Fintype.card G : ℝ) ≠ 0) :
    let n := (Fintype.card G : ℝ)
    let mu := (∑ g : G, u g) / n
    let mv := (∑ g : G, v g) / n
    let mw := (∑ g : G, w g) / n
    (∑ g : G, u g ^ 2) + (∑ g : G, v g ^ 2) - 2 * (∑ g : G, w g ^ 2) =
      ((∑ g : G, (u g - mu) ^ 2) + (∑ g : G, (v g - mv) ^ 2) -
        2 * (∑ g : G, (w g - mw) ^ 2) + (n / 2) * (mu + mv) ^ 2) +
      (n / 2) * (mu - mv) ^ 2 - 2 * n * mw ^ 2 := by
  intro n mu mv mw
  have hu := centered_norm_sq_add_mean u hn
  have hv := centered_norm_sq_add_mean v hn
  have hw := centered_norm_sq_add_mean w hn
  dsimp only at hu hv hw
  linarith

theorem diverging_neuron_centered_w_share (U2 V2 W2 Wc2 : ℝ → ℝ) (C1 C2 : ℝ)
    (hbal : ∀ t, U2 t + V2 t - 2 * W2 t = C1)
    (hmean : ∀ t, W2 t - Wc2 t = C2)
    (hdiv : Tendsto (fun t => U2 t + V2 t + W2 t) atTop atTop) :
    Tendsto (fun t => Wc2 t / (U2 t + V2 t + W2 t)) atTop (𝓝 (1 / 3 : ℝ)) := by
  have heq : ∀ᶠ t in atTop,
      Wc2 t / (U2 t + V2 t + W2 t) = 1 / 3 - (C1 / 3 + C2) / (U2 t + V2 t + W2 t) := by
    filter_upwards [hdiv.eventually (eventually_gt_atTop (0 : ℝ))] with t ht
    have h1 := hbal t
    have h2 := hmean t
    have h3 : Wc2 t = (U2 t + V2 t + W2 t) / 3 - (C1 / 3 + C2) := by linarith
    rw [h3]
    field_simp
  rw [tendsto_congr' heq]
  have hzero : Tendsto (fun t => (C1 / 3 + C2) / (U2 t + V2 t + W2 t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdiv
  simpa using tendsto_const_nhds.sub hzero

end ConservationLaws

/-! ## 3. Margin-Clock Equivalence, Blow-Up Rate, and Zero-Subleading Dichotomy -/

/-- Lyu–Li monotonicity in residual time: when `γ > 0`, `R > 0`, `(R^2)' = 6A` (i.e. `R' = 3A/R`),
`γ' ≥ 9 A^2 / R^2`, and `A ≥ γ`, the normalized margin `γ / R^3` has nonnegative derivative. -/
theorem normalized_margin_deriv_nonneg (γ R : ℝ → ℝ) (s A D : ℝ)
    (hγ : 0 < γ s) (hR : 0 < R s)
    (hdγ : HasDerivAt γ D s) (hdR : HasDerivAt R (3 * A / R s) s)
    (hA : γ s ≤ A) (hc : 9 * A ^ 2 ≤ (R s) ^ 2 * D) :
    0 ≤ deriv (fun t => γ t / (R t) ^ 3) s := by
  have hdR3 : HasDerivAt (fun t => (R t) ^ 3) (3 * (R s) ^ 2 * (3 * A / R s)) s := by
    simpa [pow_two] using hdR.fun_pow 3
  have hdiv := hdγ.fun_div hdR3 (pow_ne_zero 3 hR.ne')
  rw [hdiv.deriv]
  apply div_nonneg _ (sq_nonneg _)
  have hsimp : γ s * (3 * R s ^ 2 * (3 * A / R s)) = 9 * γ s * A * R s := by
    field_simp; ring
  rw [hsimp]
  have hnum : D * R s ^ 3 - 9 * γ s * A * R s =
      R s * (R s ^ 2 * D - 9 * A ^ 2) + 9 * A * R s * (A - γ s) := by ring
  rw [hnum]
  have hA0 : 0 < A := lt_of_lt_of_le hγ hA
  exact add_nonneg (mul_nonneg hR.le (by linarith)) (mul_nonneg (by positivity) (by linarith))

/-- Finite residual clock and reciprocal blow-up upper bound from `R'(s) ≥ 3 c₀ R(s)^2`:
on `[s₀, S]`, `1 / R(s₀) - 1 / R(S) ≥ 3 c₀ (S - s₀)`, hence `S - s₀ ≤ 1 / (3 c₀ R(s₀))`
and if `1 / R(t) → 0` as `t → B`, then `R(s) ≤ 1 / (3 c₀ (B - s))`. -/
theorem finite_clock_and_blowup_upper (R : ℝ → ℝ) (s0 S c0 : ℝ) (hle : s0 ≤ S)
    (hpos : ∀ s ∈ Icc s0 S, 0 < R s) (hdiff : ∀ s ∈ Icc s0 S, DifferentiableAt ℝ R s)
    (hgrow : ∀ s ∈ Ioo s0 S, 3 * c0 * (R s) ^ 2 ≤ deriv R s) :
    3 * c0 * (S - s0) ≤ (R s0)⁻¹ - (R S)⁻¹ := by
  have hcont : ContinuousOn (fun t => (R t)⁻¹) (Icc s0 S) :=
    fun s hs => ((hdiff s hs).hasDerivAt.inv (hpos s hs).ne').continuousAt.continuousWithinAt
  have hdiffInt : DifferentiableOn ℝ (fun t => (R t)⁻¹) (interior (Icc s0 S)) := by
    rw [interior_Icc]
    exact fun s hs => ((hdiff s (Ioo_subset_Icc_self hs)).hasDerivAt.inv
      (hpos s (Ioo_subset_Icc_self hs)).ne').differentiableAt.differentiableWithinAt
  have hmvt := (convex_Icc s0 S).image_sub_le_mul_sub_of_deriv_le hcont hdiffInt (C := -(3 * c0))
    (by
      rw [interior_Icc]
      intro s hs
      have hsIcc := Ioo_subset_Icc_self hs
      have hinv : HasDerivAt (fun t => (R t)⁻¹) (-(deriv R s) / (R s) ^ 2) s :=
        (hdiff s hsIcc).hasDerivAt.inv (hpos s hsIcc).ne'
      rw [hinv.deriv, div_le_iff₀ (sq_pos_of_pos (hpos s hsIcc))]
      linarith [hgrow s hs])
    s0 (left_mem_Icc.mpr hle) S (right_mem_Icc.mpr hle) hle
  linarith

/-- Zero-subleading-blowup dichotomy: if `1 / r_i(s) → 0` as `s ↑ B` and `|1/r_i(t) - 1/r_i(s)| ≤ C(t-s)`
while `R(s) ≤ 1 / (3 c₀ (B - s))`, then `r_i(s) ≥ (3 c₀ / C) * R(s)` for all `s < B`. -/
theorem no_subleading_blowup (r R : ℝ → ℝ) (B C c0 s : ℝ)
    (hsB : s < B) (hC : 0 < C) (hc0 : 0 < c0) (hrs : 0 < r s)
    (hlip : (r s)⁻¹ ≤ C * (B - s))
    (hRupper : R s ≤ (3 * c0 * (B - s))⁻¹) :
    (3 * c0 / C) * R s ≤ r s := by
  have hBs : 0 < B - s := sub_pos.mpr hsB
  have hr_lower : (C * (B - s))⁻¹ ≤ r s := by
    rw [inv_le_comm₀ (mul_pos hC hBs) hrs]
    exact hlip
  have hratio : (3 * c0 / C) * (3 * c0 * (B - s))⁻¹ = (C * (B - s))⁻¹ := by
    field_simp
  calc
    (3 * c0 / C) * R s ≤ (3 * c0 / C) * (3 * c0 * (B - s))⁻¹ :=
      mul_le_mul_of_nonneg_left hRupper (by positivity)
    _ = (C * (B - s))⁻¹ := hratio
    _ ≤ r s := hr_lower

/-! ## 4. A width-one loss bound -/

section WidthOne

variable {G : Type*} [Fintype G] [Group G] [DecidableEq G]

/-- Single-neuron cross-entropy loss on the full multiplication table of `G`. -/
noncomputable def widthOneLoss (u v w : G → ℝ) : ℝ :=
  (1 / ((Fintype.card G : ℝ) ^ 2)) *
    ∑ a : G, ∑ b : G,
      (Real.log (∑ c : G, Real.exp ((u a + v b) ^ 2 * w c)) -
        (u a + v b) ^ 2 * w (a * b))

omit [Group G] [DecidableEq G] in
/-- Each row cross-entropy loss is nonnegative. -/
theorem row_ce_nonneg (f : G → ℝ) (c0 : G) :
    0 ≤ Real.log (∑ c : G, Real.exp (f c)) - f c0 := by
  have hle : Real.exp (f c0) ≤ ∑ c : G, Real.exp (f c) :=
    Finset.single_le_sum (fun c _ => (Real.exp_pos (f c)).le) (Finset.mem_univ c0)
  have hlog := Real.log_le_log (Real.exp_pos (f c0)) hle
  rw [Real.log_exp] at hlog
  linarith

omit [Group G] in
/-- If another label `c* ≠ c0` has logit `f(c*) ≥ f(c0)`, the row loss is at least `log 2`. -/
theorem row_ce_ge_log_two (f : G → ℝ) (c0 cstar : G) (hne : cstar ≠ c0) (hf : f c0 ≤ f cstar) :
    Real.log 2 ≤ Real.log (∑ c : G, Real.exp (f c)) - f c0 := by
  have hpair : Real.exp (f c0) + Real.exp (f cstar) ≤ ∑ c : G, Real.exp (f c) := by
    have hsub : ({c0, cstar} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => (Real.exp_pos (f c)).le)
    rwa [Finset.sum_pair hne.symm] at hsum
  have h2 : 2 * Real.exp (f c0) ≤ ∑ c : G, Real.exp (f c) := by
    have hexp : Real.exp (f c0) ≤ Real.exp (f cstar) := Real.exp_le_exp.mpr hf
    linarith
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by norm_num) (Real.exp_pos (f c0)).ne', Real.log_exp] at hlog
  linarith

/-- Universal Width-1 Impossibility Theorem: for EVERY finite group `G` of order `n ≥ 1`
and EVERY single quadratic neuron `(u, v, w)`, `L_0(u, v, w) ≥ ((n - 1) / n) * log 2`.
In particular, for `n ≥ 2`, `L_0 ≥ (1/2) log 2 > 0`, so `B_1 = ∞` deterministically
and any separating network requires at least `2` diverging neurons (`m_div ≥ 2`). -/
theorem width_one_loss_lower_bound (u v w : G → ℝ) :
    (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) * Real.log 2 ≤
      widthOneLoss u v w := by
  have hne : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨cstar, _, hcmax⟩ := Finset.exists_max_image Finset.univ w hne
  have hrow : ∀ a b : G,
      (if a * b = cstar then (0 : ℝ) else Real.log 2) ≤
        Real.log (∑ c : G, Real.exp ((u a + v b) ^ 2 * w c)) - (u a + v b) ^ 2 * w (a * b) := by
    intro a b
    split_ifs with hab
    · exact row_ce_nonneg (fun c => (u a + v b) ^ 2 * w c) (a * b)
    · apply row_ce_ge_log_two (fun c => (u a + v b) ^ 2 * w c) (a * b) cstar (Ne.symm hab)
      exact mul_le_mul_of_nonneg_left (hcmax (a * b) (Finset.mem_univ _)) (sq_nonneg _)
  have hinner : ∀ a : G,
      ∑ b : G, (if a * b = cstar then (0 : ℝ) else Real.log 2) =
        ((Fintype.card G : ℝ) - 1) * Real.log 2 := by
    intro a
    have hiff : ∀ b : G, (a * b = cstar) ↔ (b = a⁻¹ * cstar) := by
      intro b
      constructor
      · intro h; rw [← h]; group
      · intro h; rw [h]; group
    simp_rw [hiff]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun b : G => b ≠ a⁻¹ * cstar)).card =
        Fintype.card G - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [hcard]
    have hge1 : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
    rw [Nat.cast_sub hge1, Nat.cast_one]
  have hsum :
      ((Fintype.card G : ℝ) * (((Fintype.card G : ℝ) - 1) * Real.log 2)) ≤
        ∑ a : G, ∑ b : G,
          (Real.log (∑ c : G, Real.exp ((u a + v b) ^ 2 * w c)) - (u a + v b) ^ 2 * w (a * b)) := by
    calc
      (Fintype.card G : ℝ) * (((Fintype.card G : ℝ) - 1) * Real.log 2)
          = ∑ _a : G, (((Fintype.card G : ℝ) - 1) * Real.log 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ a : G, ∑ b : G, (if a * b = cstar then (0 : ℝ) else Real.log 2) := by
            simp_rw [hinner]
      _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hrow a b
  unfold widthOneLoss
  have hn : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2 := sq_pos_of_pos hn
  have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hsq.le)
  have hlhs :
      (1 / (Fintype.card G : ℝ) ^ 2) *
        ((Fintype.card G : ℝ) * (((Fintype.card G : ℝ) - 1) * Real.log 2)) =
      (((Fintype.card G : ℝ) - 1) / (Fintype.card G : ℝ)) * Real.log 2 := by
    field_simp
  linarith [show (1 / (Fintype.card G : ℝ) ^ 2) *
      ((Fintype.card G : ℝ) * (((Fintype.card G : ℝ) - 1) * Real.log 2)) ≤
      (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a : G, ∑ b : G,
        (Real.log (∑ c : G, Real.exp ((u a + v b) ^ 2 * w c)) - (u a + v b) ^ 2 * w (a * b)) from by
    simpa [one_div] using hdiv]

end WidthOne

/-! ## 5. A short interval for the control -/

/-- Large-block ratio decay `(Y / γ)' ≤ -2` once `A_J ≥ (19/20) γ` and `Y γ' ≥ 9 A_J^2`. -/
theorem large_neuron_ratio_decay (Y g : ℝ → ℝ) (s A D : ℝ) (hg : 0 < g s)
    (hy : HasDerivAt Y (6 * A) s) (hd : HasDerivAt g D s)
    (hA : 19 * g s ≤ 20 * A) (hc : 9 * A ^ 2 ≤ Y s * D) :
    deriv (fun t => Y t / g t) s ≤ -2 := by
  rw [(hy.fun_div hd hg.ne').deriv, div_le_iff₀ (sq_pos_of_pos hg)]
  have h1 : 0 ≤ (20 * A - 19 * g s) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (20 * A - 19 * g s) * g s := mul_nonneg (by linarith) hg.le
  nlinarith [sq_nonneg (g s)]

/-- A nonnegative ratio with slope at most `-2` cannot survive longer than `f(s) / 2`. -/
theorem escape_deadline (f : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hc : DifferentiableOn ℝ f (Icc s t)) (ht : 0 ≤ f t)
    (hd : ∀ x ∈ Ioo s t, deriv f x ≤ -2) : 2 * (t - s) ≤ f s := by
  have he := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hc.continuousOn
    (hc.mono interior_subset) (C := -2) (by rw [interior_Icc]; exact hd)
    s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  linarith

/-- Weighted variance-budget differential inequality for the adaptive clock control. -/
theorem variance_budget {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (E : ℝ → ℝ) (s err : ℝ) (v z pz : H) (hs : 0 < s)
    (he : HasDerivAt E (‖v‖ ^ 2) s) (hz : ‖pz‖ ≤ ‖z‖)
    (h : E s ≤ ⟪v, pz⟫ + err) :
    (E s - ‖z‖ ^ 2 / s) / s ^ 2 ≤ deriv (fun r => E r / r) s + 2 * err / s ^ 2 := by
  have hd : HasDerivAt (fun r => E r / r) ((‖v‖ ^ 2 * s - E s * 1) / s ^ 2) s :=
    he.fun_div (hasDerivAt_id s) hs.ne'
  rw [hd.deriv]
  have hyn := sq_nonneg ‖s • v - pz‖
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs] at hyn
  have hsq : ‖pz‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hs.le]

/-- Finite-window logarithmic selection: an `s⁻²`-weighted variance integral bound
forces a window `S ∈ [a, b]` with mean-square variation `< η`. -/
theorem log_window (V : ℝ → ℝ) (a b η C : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hi : IntervalIntegrable (fun s => V s / s ^ 2) volume a b)
    (hb : (∫ s in a..b, V s / s ^ 2) ≤ C) (hlog : C < η * Real.log (b / a)) :
    ∃ s ∈ Icc a b, V s / s < η := by
  by_contra! h
  have h0 : 0 ∉ uIcc a b := by rw [uIcc_of_le hab]; exact fun hh => ha.not_ge hh.1
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) :=
    (continuousOn_id' _).inv₀ (fun x hx he => h0 (he ▸ hx))
  have hle := intervalIntegral.integral_mono_on hab
    ((hcont.intervalIntegrable (μ := volume)).const_mul η) hi (by
      intro s hs
      have hs0 : 0 < s := ha.trans_le hs.1
      have hm := (le_div_iff₀ hs0).mp (h s hs)
      field_simp
      linarith)
  rw [intervalIntegral.integral_const_mul, integral_inv h0] at hle
  exact hlog.not_ge (hle.trans hb)

/-- Simultaneous suffix control: minimizing `F(t) - η t` on `[0, S]` yields `T ∈ (0, S]`
controlling every suffix `[s, T]`. -/
theorem suffix_control (F : ℝ → ℝ) (S η : ℝ) (hS : 0 < S)
    (hF : ContinuousOn F (Icc 0 S)) (hend : F S - F 0 < η * S) :
    ∃ T ∈ Ioc 0 S, ∀ s ∈ Icc 0 T, F T - F s ≤ η * (T - s) := by
  obtain ⟨T, hT, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hS.le)
    (show ContinuousOn (fun t => F t - η * t) (Icc 0 S) from
      hF.sub (continuousOn_const.mul (continuousOn_id' _)))
  have ht : 0 < T := by
    rcases hT.1.eq_or_lt with hh | hh
    · have hk : F T - η * T ≤ F S - η * S := hm (right_mem_Icc.mpr hS.le)
      rw [← hh] at hk
      linarith
    · exact hh
  refine ⟨T, ⟨ht, hT.2⟩, ?_⟩
  intro s hs
  have hh : F T - η * T ≤ F s - η * s := hm ⟨hs.1, hs.2.trans hT.2⟩
  linarith

/-- Shooting stability and cell-mesh exponent inequalities (`k = 13/5 < 3`). -/
theorem shooting_and_mesh_exponents (M d D κ : ℝ) (hM : 0 < M) (hd : d ≤ M / 8)
    (hD : 0 ≤ D) (hκ : 0 < κ) (hdef : 10 * (D + 2) * κ = 1) :
    (25 * M / 4 + d) / (5 * M / 2) < 13 / 5 ∧
    (κ * (13 / 5 - 1) * D - 1) / 2 < -(κ / 5 + κ * (13 / 5 - 1)) ∧
    0 < κ * (3 - 13 / 5) - κ / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · nlinarith
  · nlinarith

/-- Positive polynomial decay exponent `α = 1 / (3 C_max^2 C_*^2) > 0` for the
diverging-neuron fraction from the Gaussian tail cutoff `r_i ≥ 1 / (C_max C_*) √(log m)`. -/
theorem diverging_fraction_exponent_pos (Cstar : ℝ) (hC : 0 < Cstar) :
    let c1 := (Cmax * Cstar)⁻¹
    let α := c1 ^ 2 / 3
    0 < α ∧ α < c1 ^ 2 / 2 := by
  have hcm : 0 < Cmax := Cmax_pos
  have hc1 : 0 < (Cmax * Cstar)⁻¹ := inv_pos.mpr (mul_pos hcm hC)
  have hsq : 0 < ((Cmax * Cstar)⁻¹) ^ 2 := sq_pos_of_pos hc1
  exact ⟨by positivity, by linarith⟩

/-! ## 6. Beta tails and iterated limits -/

/-- Positive mass of every interior band of the beta density. -/
theorem beta_band_pos (a b Z δ1 δ2 : ℝ) (hZ : 0 < Z)
    (hδ1 : 0 < δ1) (h12 : δ1 < δ2) (hδ2 : δ2 < 1 / 2) :
    let f : ℝ → ℝ := fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)
    0 < (∫ x in (1 - δ2)..(1 - δ1), f x) / Z := by
  intro f
  apply div_pos _ hZ
  have hlt : 1 - δ2 < 1 - δ1 := by linarith
  have hcont : ContinuousOn f (Icc (1 - δ2) (1 - δ1)) := by
    apply ContinuousOn.mul
    · exact (continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [hx.1]))
    · exact ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx => Or.inl (by dsimp; linarith [hx.2]))
  have hpos : ∀ x ∈ Icc (1 - δ2) (1 - δ1), 0 < f x := by
    intro x hx
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
      (Real.rpow_pos_of_pos (by linarith [hx.2]) _)
  exact intervalIntegral.integral_pos hlt hcont
    (fun x hx => (hpos x (Ioc_subset_Icc_self hx)).le)
    ⟨1 - (δ1 + δ2) / 2, ⟨by linarith, by linarith⟩, hpos _ ⟨by linarith, by linarith⟩⟩

/-- Bound the discrepancy on any event, including one chosen after seeing the sample.
`p,q` are cell masses and `u,v` are conditional event fractions. Outside the
boundary cells, the two fractions agree. -/
theorem cell_discrepancy {ι : Type*} [Fintype ι] (p q u v : ι → ℝ) (B : Finset ι)
    (hq : ∀ i, 0 ≤ q i) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (hc : ∀ i, i ∉ B → u i = v i) :
    |(∑ i, p i * u i) - ∑ i, q i * v i| ≤ (∑ i, |p i - q i|) + ∑ i ∈ B, q i := by
  classical
  have eq : (∑ i ∈ B, q i) = ∑ i, if i ∈ B then q i else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [← Finset.sum_sub_distrib, eq, ← Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h₁ : |(p i - q i) * u i| ≤ |p i - q i| := by
    rw [abs_mul, abs_of_nonneg (hu i).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu i).2
  have h₂ : |q i * (u i - v i)| ≤ if i ∈ B then q i else 0 := by
    split_ifs with hi
    · rw [abs_mul, abs_of_nonneg (hq i)]
      apply mul_le_of_le_one_right (hq i)
      exact abs_le.mpr (by constructor <;> linarith [(hu i).1, (hu i).2, (hv i).1, (hv i).2])
    · simp [hc i hi]
  rw [show p i * u i - q i * v i = (p i - q i) * u i + q i * (u i - v i) by ring]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

noncomputable def betaTail (a b Z δ : ℝ) : ℝ :=
  (∫ x in (1 - δ)..1, x ^ (a - 1) * (1 - x) ^ (b - 1)) / Z

theorem beta_tail_strict_mono (a b Z δ₁ δ₂ : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hZ : 0 < Z)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1 / 2) :
    betaTail a b Z δ₁ < betaTail a b Z δ₂ := by
  let f := fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hf : Continuous f :=
    (continuous_id.rpow_const (fun _ => .inr (sub_nonneg.mpr ha))).mul
      ((continuous_const.sub continuous_id).rpow_const (fun _ => .inr (sub_nonneg.mpr hb)))
  have h := beta_band_pos a b Z δ₁ δ₂ hZ h₁ h₁₂ h₂
  change 0 < (∫ x in (1 - δ₂)..(1 - δ₁), f x) / Z at h
  change (∫ x in (1 - δ₁)..1, f x) / Z < (∫ x in (1 - δ₂)..1, f x) / Z
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (1 - δ₂) (1 - δ₁)) (hf.intervalIntegrable (1 - δ₁) 1), add_div]
  exact lt_add_of_pos_left _ h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A pathwise uniform approximation in probability, over nonnegative real times. -/
def AllTimeLaw (μ : Measure Ω) (f : ℕ → Ω → ℝ → ℝ) (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun m => μ {ω | ∃ t : ℝ, 0 ≤ t ∧ ε ≤ dist (f m ω t) p})
    atTop (𝓝 0)

/-- If the inner limits exist almost surely, the same profile holds in probability
at those limits. The event with deviation `ε` is covered by the all-time event
with deviation `ε/2`, modulo a null set. -/
theorem terminal_law {f : ℕ → Ω → ℝ → ℝ} {p : ℝ} (h : AllTimeLaw μ f p)
    {L : ℕ → Ω → ℝ} (ht : ∀ m, ∀ᵐ ω ∂μ, Tendsto (f m ω) atTop (𝓝 (L m ω))) :
    TendstoInMeasure μ L atTop (fun _ => p) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / 2) (by positivity)) (fun _ => zero_le) ?_
  intro m
  apply measure_mono_ae
  filter_upwards [ht m] with ω hω
  intro hbad
  change ε ≤ dist (L m ω) p at hbad
  have hdist : Tendsto (fun t => dist (f m ω t) p) atTop (𝓝 (dist (L m ω) p)) :=
    hω.dist tendsto_const_nhds
  have hev := hdist.eventually (lt_mem_nhds (show ε / 2 < dist (L m ω) p by linarith))
  obtain ⟨t, h₀, h₁⟩ := ((eventually_ge_atTop (0 : ℝ)).and hev).exists
  exact ⟨t, h₀, h₁.le⟩

/-- Two trained multiplicity processes for the same class at distinct tolerances
cannot share a constant iterated limit if they satisfy the two all-time beta laws. -/
theorem refutation_conjecture_5_3 [IsProbabilityMeasure μ]
    {f g : ℕ → Ω → ℝ → ℝ} {a b Z δ₁ δ₂ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hZ : 0 < Z)
    (h₁ : 0 < δ₁) (h₁₂ : δ₁ < δ₂) (h₂ : δ₂ < 1 / 2)
    (hf : AllTimeLaw μ f (betaTail a b Z δ₁)) (hg : AllTimeLaw μ g (betaTail a b Z δ₂)) :
    ¬ ∃ (q : ℝ) (L M : ℕ → Ω → ℝ),
      (∀ m, ∀ᵐ ω ∂μ, Tendsto (f m ω) atTop (𝓝 (L m ω))) ∧
      (∀ m, ∀ᵐ ω ∂μ, Tendsto (g m ω) atTop (𝓝 (M m ω))) ∧
      TendstoInMeasure μ L atTop (fun _ => q) ∧ TendstoInMeasure μ M atTop (fun _ => q) := by
  rintro ⟨q, L, M, hl, hm, hL, hM⟩
  have he := tendstoInMeasure_ae_unique (terminal_law hf hl) hL
  have he' := tendstoInMeasure_ae_unique (terminal_law hg hm) hM
  obtain ⟨ω, hω⟩ := (he.trans he'.symm).exists
  exact (beta_tail_strict_mono a b Z δ₁ δ₂ ha hb hZ h₁ h₁₂ h₂).ne hω

#print axioms Cmax_pos
#print axioms Cmax_sq
#print axioms cubic_grad_sq_le
#print axioms cubic_grad_sq_attained
#print axioms sharp_clock_lower_constant
#print axioms inv_radius_deriv_bound
#print axioms inv_radius_lipschitz
#print axioms small_neuron_radius_bound
#print axioms gradW_sum_zero
#print axioms gradU_sum_eq_gradV_sum
#print axioms euler_uv_degree_two
#print axioms euler_w_degree_one
#print axioms layer_balance_inner_zero
#print axioms centered_norm_sq_add_mean
#print axioms centered_balance_split
#print axioms diverging_neuron_centered_w_share
#print axioms normalized_margin_deriv_nonneg
#print axioms finite_clock_and_blowup_upper
#print axioms no_subleading_blowup
#print axioms row_ce_nonneg
#print axioms row_ce_ge_log_two
#print axioms width_one_loss_lower_bound
#print axioms large_neuron_ratio_decay
#print axioms escape_deadline
#print axioms variance_budget
#print axioms log_window
#print axioms suffix_control
#print axioms shooting_and_mesh_exponents
#print axioms diverging_fraction_exponent_pos
#print axioms beta_band_pos
#print axioms cell_discrepancy
#print axioms beta_tail_strict_mono
#print axioms terminal_law
#print axioms refutation_conjecture_5_3

end MAIS_O53

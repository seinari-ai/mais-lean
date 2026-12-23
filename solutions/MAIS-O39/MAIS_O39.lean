import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# MAIS-O39: Machine-Checked Core Theorems

Lean covers the following steps of Problem 4.9 in MAIS-A3:

1. The one-atom soft threshold, radial and dual lower bounds, and the margin
   and affine obstructions in the compact-support non-attainment example.
2. The regular simplex decomposition and antipodal ReLU estimate, the strict
   population gap for all $d \ge 4$, and admissibility for all large $d$.
3. At $0 < \lambda \le 10^{-8}$, objective bounds for explicit competitors,
   axis rigidity, exact-code merge exclusion, and the live bisector merge
   for every encoder meeting the stated cost bound. The proof note handles
   existence and passage to limits.
-/

open scoped BigOperators RealInnerProductSpace

namespace MaisO39

noncomputable def relu (t : ℝ) : ℝ := max t 0

lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right t 0
lemma le_relu (t : ℝ) : t ≤ relu t := le_max_left t 0
lemma relu_eq_self {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_left ht
lemma relu_eq_zero {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_right ht

lemma relu_convex_combo {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    relu (w * a + (1 - w) * b) ≤ w * relu a + (1 - w) * relu b := by
  unfold relu
  apply max_le
  · have h1 : w * a ≤ w * max a 0 := mul_le_mul_of_nonneg_left (le_max_left a 0) hw0
    have h2 : (1 - w) * b ≤ (1 - w) * max b 0 :=
      mul_le_mul_of_nonneg_left (le_max_left b 0) (by linarith)
    linarith
  · positivity

/-! ## Section 1: Attainment, Radial/Dual Bounds, and $\mathrm{Unif}[1, 2]$ Non-Attainment -/

section Section1

variable {n M : ℕ}

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Pointwise $\ell_\lambda$ objective at dictionary `Ψ` and nonnegative code `z`. -/
noncomputable def codeCost (lam : ℝ) (y : Vec n) (Ψ : Fin M → Vec n) (z : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - ∑ j, z j • Ψ j‖ ^ 2 + lam * ∑ j, z j

/-- Theorem 1(1): For $M = 1$, exact coding equals one-unit ReLU soft-thresholding. -/
theorem softThreshold_isMin {lam : ℝ} {u y : Vec n} (hu : ‖u‖ = 1) {z : ℝ} (hz : 0 ≤ z) :
    let zstar := relu (⟪u, y⟫ - lam)
    (1 / 2 : ℝ) * ‖y - zstar • u‖ ^ 2 + lam * zstar ≤
    (1 / 2 : ℝ) * ‖y - z • u‖ ^ 2 + lam * z := by
  intro zstar
  have hu2 : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have expand : ∀ t : ℝ, (1 / 2 : ℝ) * ‖y - t • u‖ ^ 2 + lam * t =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 - (⟪u, y⟫ - lam) * t := by
    intro t
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm]
    ring
  rw [expand zstar, expand z]
  by_cases h : 0 ≤ ⟪u, y⟫ - lam
  · have hzstar : zstar = ⟪u, y⟫ - lam := relu_eq_self h
    rw [hzstar]
    nlinarith [sq_nonneg (z - (⟪u, y⟫ - lam))]
  · push Not at h
    have hzstar : zstar = 0 := relu_eq_zero (le_of_lt h)
    rw [hzstar]
    nlinarith [sq_nonneg z]

/-- Exact value of the $M = 1$ soft-thresholding cost. -/
theorem softThreshold_value {lam : ℝ} {u y : Vec n} (hu : ‖u‖ = 1) :
    let zstar := relu (⟪u, y⟫ - lam)
    (1 / 2 : ℝ) * ‖y - zstar • u‖ ^ 2 + lam * zstar =
    (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * (relu (⟪u, y⟫ - lam)) ^ 2 := by
  intro zstar
  have expand : (1 / 2 : ℝ) * ‖y - zstar • u‖ ^ 2 + lam * zstar =
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * zstar ^ 2 - (⟪u, y⟫ - lam) * zstar := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm]
    ring
  rw [expand]
  by_cases h : 0 ≤ ⟪u, y⟫ - lam
  · have hzstar : relu (⟪u, y⟫ - lam) = ⟪u, y⟫ - lam := relu_eq_self h
    dsimp only [zstar] at *; rw [hzstar]; ring
  · push Not at h
    have hzstar : relu (⟪u, y⟫ - lam) = 0 := relu_eq_zero (le_of_lt h)
    dsimp only [zstar] at *; rw [hzstar]; ring

/-- Positive-$\lambda$ LP duality lower bound (used throughout Parts 1 and 2). -/
theorem pos_lambda_dual_bound {lam : ℝ} (hlam : 0 ≤ lam) (y h : Vec n)
    (Ψ : Fin M → Vec n) (z : Fin M → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hdual : ∀ j, ⟪h, Ψ j⟫ ≤ 1) :
    lam * ⟪h, y⟫ - (1 / 2 : ℝ) * lam ^ 2 * ‖h‖ ^ 2 ≤ codeCost lam y Ψ z := by
  unfold codeCost
  set r := y - ∑ j, z j • Ψ j
  have h1 : ⟪h, ∑ j, z j • Ψ j⟫ ≤ ∑ j, z j := by
    rw [inner_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [real_inner_smul_right]
    nlinarith [hz j, hdual j]
  have h2 : ⟪h, y⟫ - ⟪h, r⟫ ≤ ∑ j, z j := by
    have : y - r = ∑ j, z j • Ψ j := by simp [r]
    rw [← inner_sub_right, this]
    exact h1
  have h3 : (1 / 2 : ℝ) * ‖r‖ ^ 2 - lam * ⟪h, r⟫ + (1 / 2 : ℝ) * lam ^ 2 * ‖h‖ ^ 2 ≥ 0 := by
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖r - lam • h‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam,
        real_inner_smul_right, real_inner_comm] at hsq
    linarith
  nlinarith

/-- Positive-$\lambda$ radial lower bound along any unit direction `y_hat` with $\rho = \max_j \langle u_j, \hat y \rangle$. -/
theorem radial_rho_lower_bound {lam x rho : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    (y_hat : Vec n) (hy : ‖y_hat‖ = 1) (Ψ : Fin M → Vec n) (z : Fin M → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hrho : ∀ j, ⟪y_hat, Ψ j⟫ ≤ rho) :
    (rho ≤ 0 → (1 / 2 : ℝ) * x ^ 2 ≤ codeCost lam (x • y_hat) Ψ z) ∧
    (0 < rho →
      (x ≤ lam / rho → (1 / 2 : ℝ) * x ^ 2 ≤ codeCost lam (x • y_hat) Ψ z) ∧
      (lam / rho ≤ x → (lam / rho) * x - (1 / 2 : ℝ) * (lam / rho) ^ 2 ≤ codeCost lam (x • y_hat) Ψ z)) := by
  set t := ∑ j, z j
  set s := ⟪y_hat, ∑ j, z j • Ψ j⟫
  have ht : 0 ≤ t := Finset.sum_nonneg (fun j _ => hz j)
  have hs_le : s ≤ rho * t := by
    simp only [s, t, inner_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [real_inner_smul_right]
    nlinarith [hz j, hrho j]
  have hnorm : (x - s) ^ 2 ≤ ‖x • y_hat - ∑ j, z j • Ψ j‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm y_hat (x • y_hat - ∑ j, z j • Ψ j)
    rw [hy, one_mul] at hcs
    have hval : ⟪y_hat, x • y_hat - ∑ j, z j • Ψ j⟫ = x - s := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy]
      simp [s]
    rw [hval] at hcs
    have hle := abs_le.mp hcs
    nlinarith
  have hcost : (1 / 2 : ℝ) * (x - s) ^ 2 + lam * t ≤ codeCost lam (x • y_hat) Ψ z := by
    unfold codeCost; linarith
  refine ⟨?_, ?_⟩
  · intro hrho0
    have hs0 : s ≤ 0 := by nlinarith
    nlinarith [sq_nonneg s]
  · intro hrho_pos
    have ht_ge : s / rho ≤ t := (div_le_iff₀ hrho_pos).mpr (by linarith)
    have hquad : ∀ s' : ℝ, (1 / 2 : ℝ) * (x - s') ^ 2 + (lam / rho) * s' =
        (1 / 2 : ℝ) * (s' - (x - lam / rho)) ^ 2 + (lam / rho) * x - (1 / 2 : ℝ) * (lam / rho) ^ 2 := by
      intro s'; ring
    constructor
    · intro hle
      by_cases hs0 : s ≤ 0
      · nlinarith [sq_nonneg s]
      · push Not at hs0
        have h1 : (1 / 2 : ℝ) * (x - s) ^ 2 + (lam / rho) * s ≤ codeCost lam (x • y_hat) Ψ z := by
          have : (lam / rho) * s ≤ lam * t := by
            have hmul : lam * (s / rho) ≤ lam * t := mul_le_mul_of_nonneg_left ht_ge (le_of_lt hlam)
            linarith [show lam * (s / rho) = (lam / rho) * s by ring]
          linarith
        nlinarith [sq_nonneg s]
    · intro hge
      have h1 : (1 / 2 : ℝ) * (x - s) ^ 2 + (lam / rho) * s ≤ codeCost lam (x • y_hat) Ψ z := by
        have : (lam / rho) * s ≤ lam * t := by
          have hmul : lam * (s / rho) ≤ lam * t := mul_le_mul_of_nonneg_left ht_ge (le_of_lt hlam)
          linarith [show lam * (s / rho) = (lam / rho) * s by ring]
        linarith
      rw [hquad s] at h1
      nlinarith [sq_nonneg (s - (x - lam / rho))]

/-- Quantitative $\rho$-gap at $\lambda = 1/2$ and every $x \in [1, 2]$. -/
theorem radial_gap_half {x rho : ℝ} (hx1 : 1 ≤ x) (_hx2 : x ≤ 2) (hrho1 : rho ≤ 1)
    (y_hat : Vec n) (hy : ‖y_hat‖ = 1) (Ψ : Fin M → Vec n) (z : Fin M → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hrho : ∀ j, ⟪y_hat, Ψ j⟫ ≤ rho) :
    ((1 / 2 : ℝ) * x - 1 / 8) + (1 / 8 : ℝ) * min 1 (1 - rho) ≤
    codeCost (1 / 2) (x • y_hat) Ψ z := by
  have hrb := radial_rho_lower_bound (lam := 1 / 2) (x := x) (rho := rho) (by norm_num) (by linarith) y_hat hy Ψ z hz hrho
  by_cases h0 : rho ≤ 0
  · have hbase := hrb.1 h0
    have hmin : min 1 (1 - rho) = 1 := min_eq_left (by linarith)
    rw [hmin]; nlinarith [sq_nonneg (x - 1 / 2)]
  · push Not at h0
    by_cases hhalf : rho ≤ 1 / 2
    · have hdiv : 1 ≤ (1 / 2 : ℝ) / rho := (le_div_iff₀ h0).mpr (by linarith)
      by_cases hle : x ≤ (1 / 2 : ℝ) / rho
      · have hbase := (hrb.2 h0).1 hle
        have hmin : min 1 (1 - rho) ≤ 1 := min_le_left _ _
        nlinarith [sq_nonneg (x - 1 / 2)]
      · push Not at hle
        have hbase := (hrb.2 h0).2 (le_of_lt hle)
        set mu := (1 / 2 : ℝ) / rho
        have hmin : min 1 (1 - rho) ≤ 1 := min_le_left _ _
        nlinarith [sq_nonneg (mu - 1)]
    · push Not at hhalf
      have hdiv : (1 / 2 : ℝ) / rho ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
      have hbase := (hrb.2 h0).2 (le_trans hdiv hx1)
      set inv_rho := 1 / rho
      have hinv1 : 1 ≤ inv_rho := (le_div_iff₀ h0).mpr (by linarith)
      have hinv2 : inv_rho ≤ 2 := (div_le_iff₀ h0).mpr (by linarith)
      have hinv_diff : 1 - rho ≤ inv_rho - 1 := by
        have : inv_rho * rho = 1 := one_div_mul_cancel (ne_of_gt h0)
        nlinarith
      have hmin : min 1 (1 - rho) ≤ 1 - rho := min_le_right _ _
      have hrewrite : (1 / 2 : ℝ) / rho * x - 1 / 2 * ((1 / 2 : ℝ) / rho) ^ 2 =
          (1 / 2 : ℝ) * inv_rho * x - (1 / 8 : ℝ) * inv_rho ^ 2 := by
        simp only [inv_rho]; ring
      rw [hrewrite] at hbase
      nlinarith

/-- Non-attainment model with $\nu = \mathrm{Unif}[1, 2]$ in $\mathbb{R}^3$:
    $v_1 = (1,0,0), v_2 = (4/5, 3/5, 0), v_3 = (0,0,1), v_4 = (0, -\sqrt{3}/2, -1/2)$. -/
noncomputable def naV (i : Fin 4) : Vec 3 :=
  match i with
  | ⟨0, _⟩ => !₂[1, 0, 0]
  | ⟨1, _⟩ => !₂[4 / 5, 3 / 5, 0]
  | ⟨2, _⟩ => !₂[0, 0, 1]
  | ⟨3, _⟩ => !₂[0, -Real.sqrt 3 / 2, -1 / 2]

lemma naV_norm (i : Fin 4) : ‖naV i‖ = 1 := by
  fin_cases i <;>
  · rw [EuclideanSpace.norm_eq]
    simp [naV, Fin.sum_univ_three]
    try norm_num
    try (rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)

/-- Outside-ball separation margin for the $\mathrm{Unif}[1, 2]$ non-attainment model:
    $(1 - \eta)/2 \cdot (\delta^2 / 16) - \eta \cdot (29/24) = 223573 / 384000000 > 0$. -/
theorem nonatt_outside_ball_margin :
    let eta : ℝ := 1 / 10000
    let delta : ℝ := 3 / 20
    (1 - eta) / 2 * (delta ^ 2 / 16) - eta * (29 / 24) = 223573 / 384000000 ∧
    (0 : ℝ) < 223573 / 384000000 := by
  norm_num

/-- Inside-ball zero-activation bound on $S = \{3, 4\}$:
    for all $x_3, x_4 \in [1, 2]$ and $\|u_1 - v_1\|, \|u_2 - v_2\| \le 3/20$,
    both $\langle y, u_1 \rangle < 1/2$ and $\langle y, u_2 \rangle < 1/2$. -/
theorem nonatt_inside_ball_inactive {x3 x4 : ℝ} (hx3_1 : 1 ≤ x3) (hx3_2 : x3 ≤ 2)
    (hx4_1 : 1 ≤ x4) (hx4_2 : x4 ≤ 2) (u1 u2 : Vec 3)
    (hu1 : ‖u1 - naV 0‖ ≤ 3 / 20) (hu2 : ‖u2 - naV 1‖ ≤ 3 / 20) :
    let y : Vec 3 := x3 • naV 2 + x4 • naV 3
    ⟪y, u1⟫ < 1 / 2 ∧ ⟪y, u2⟫ < 1 / 2 := by
  intro y
  have hy_norm_sq : ‖y‖ ^ 2 = x3 ^ 2 - x3 * x4 + x4 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    simp [y, naV, Fin.sum_univ_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq3]
  have hy_le_2 : ‖y‖ ≤ 2 := by
    have hsq : ‖y‖ ^ 2 ≤ 4 := by
      rw [hy_norm_sq]
      nlinarith
    nlinarith [norm_nonneg y]
  have hy_v1 : ⟪y, naV 0⟫ = 0 := by
    simp [y, naV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have hy_v2 : ⟪y, naV 1⟫ = -(3 * Real.sqrt 3 / 10) * x4 := by
    simp [y, naV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  have hcs1 : ⟪y, u1 - naV 0⟫ ≤ ‖y‖ * ‖u1 - naV 0‖ := real_inner_le_norm _ _
  have hcs2 : ⟪y, u2 - naV 1⟫ ≤ ‖y‖ * ‖u2 - naV 1‖ := real_inner_le_norm _ _
  have h1 : ⟪y, u1⟫ = ⟪y, naV 0⟫ + ⟪y, u1 - naV 0⟫ := by
    rw [← inner_add_right]; simp
  have h2 : ⟪y, u2⟫ = ⟪y, naV 1⟫ + ⟪y, u2 - naV 1⟫ := by
    rw [← inner_add_right]; simp
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · nlinarith [norm_nonneg (u1 - naV 0)]
  · nlinarith [norm_nonneg (u2 - naV 1)]

/-- Non-attainment impossibility: no finite row $(w_1, b_1) \in \mathbb{R}^3 \times \mathbb{R}$
    can realize exact codes a.e. for $[v_1, v_2]$ on the $\nu = \mathrm{Unif}[1, 2]$ model. -/
theorem nonatt_finite_encoder_impossible (w1 : Vec 3) (b1 : ℝ)
    (hS1 : ∀ x1 ∈ Set.Icc (1 : ℝ) 2, relu (⟪w1, x1 • naV 0⟫ + b1) = x1 - 1 / 2)
    (hS2 : relu (⟪w1, (2 : ℝ) • naV 1⟫ + b1) = 0)
    (hS34_lim : relu (⟪w1, (1 : ℝ) • naV 2 + (2 : ℝ) • naV 3⟫ + b1) = 0) : False := by
  have h1 := hS1 1 ⟨le_refl 1, by norm_num⟩
  have h2 := hS1 2 ⟨by norm_num, le_refl 2⟩
  have hpos1 : ⟪w1, (1 : ℝ) • naV 0⟫ + b1 = 1 / 2 := by
    unfold relu at h1
    by_cases h : 0 ≤ ⟪w1, (1 : ℝ) • naV 0⟫ + b1
    · rw [max_eq_left h] at h1; linarith
    · rw [max_eq_right (le_of_not_ge h)] at h1; norm_num at h1
  have hpos2 : ⟪w1, (2 : ℝ) • naV 0⟫ + b1 = 3 / 2 := by
    unfold relu at h2
    by_cases h : 0 ≤ ⟪w1, (2 : ℝ) • naV 0⟫ + b1
    · rw [max_eq_left h] at h2; linarith
    · rw [max_eq_right (le_of_not_ge h)] at h2; norm_num at h2
  have hw0 : w1 0 = 1 ∧ b1 = -1 / 2 := by
    simp [naV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hpos1 hpos2
    constructor <;> linarith
  have hle2 : ⟪w1, (2 : ℝ) • naV 1⟫ + b1 ≤ 0 := by
    have := le_relu (⟪w1, (2 : ℝ) • naV 1⟫ + b1); linarith
  have hle34 : ⟪w1, (1 : ℝ) • naV 2 + (2 : ℝ) • naV 3⟫ + b1 ≤ 0 := by
    have := le_relu (⟪w1, (1 : ℝ) • naV 2 + (2 : ℝ) • naV 3⟫ + b1); linarith
  simp [naV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hle2 hle34
  have hw1_ub : w1 1 ≤ -11 / 12 := by linarith [hw0.1, hw0.2]
  have hs3_lo : (1 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h34_simp : -(Real.sqrt 3 * w1 1) - 1 / 2 ≤ 0 := by linarith [hw0.2]
  nlinarith

end Section1

/-! ## Section 2: Part 1 — Sharpened Simplex-Block Refutation of Conjecture 4.4 -/

section Section2

/-- Regular $d$-simplex structure in $\mathbb{R}^d$: $d+1$ unit vectors with pairwise
    inner products $-1/d$ and zero sum. -/
structure RegularSimplex (d : ℕ) where
  v : Fin (d + 1) → Vec d
  unit : ∀ i, ‖v i‖ = 1
  equi : ∀ i j, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / d
  sum_zero : ∑ i, v i = 0

lemma RegularSimplex.inner_self {d : ℕ} (S : RegularSimplex d) (i : Fin (d + 1)) :
    ⟪S.v i, S.v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, S.unit i]; norm_num

/-- Frame identity: for any $y = \sum_j c_j v_j$, the coordinates satisfy
    $c_k = \frac{d}{d+1} \langle v_k, y \rangle + \alpha$ where $\alpha = \frac{1}{d+1} \sum_j c_j$. -/
theorem simplex_kernel_decomp {d : ℕ} (hd : 0 < d) (S : RegularSimplex d)
    (c : Fin (d + 1) → ℝ) (y : Vec d) (hy : ∑ j, c j • S.v j = y) (k : Fin (d + 1)) :
    c k = ((d : ℝ) / (d + 1)) * ⟪S.v k, y⟫ + (∑ j, c j) / (d + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hinner : ⟪S.v k, y⟫ = c k - (1 / (d : ℝ)) * (∑ j ∈ Finset.univ.erase k, c j) := by
    rw [← hy, inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [real_inner_smul_right, S.inner_self k, mul_one]
    have hsum : ∑ j ∈ Finset.univ.erase k, ⟪S.v k, c j • S.v j⟫ =
        -(1 / (d : ℝ)) * ∑ j ∈ Finset.univ.erase k, c j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [real_inner_smul_right, S.equi k j hne]
      ring
    rw [hsum]; ring
  have htot : ∑ j, c j = c k + ∑ j ∈ Finset.univ.erase k, c j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  rw [hinner, htot]
  field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
  ring

/-- Core antipodal inequality for a single ReLU encoder unit on a regular $d$-simplex.
    For every $k \in \mathrm{Fin}(d+1)$, summing the constraint at the $d$ antipodal points
    $y^{(j)} = -2 v_j$ ($j \neq k$) forces $2 \langle a_k, v_k \rangle + d \beta_k \ge \frac{2 d^2}{d+1}$. -/
theorem simplex_relu_antipodal_sum {d : ℕ} (hd : 3 ≤ d) (S : RegularSimplex d)
    (W : Fin (d + 1) → Vec d) (b : Fin (d + 1) → ℝ)
    (hrecon : ∀ j : Fin (d + 1),
      ∑ i, relu (⟪W i, (-2 : ℝ) • S.v j⟫ + b i) • S.v i = (-2 : ℝ) • S.v j)
    (k : Fin (d + 1)) :
    let a_k : Vec d := W k - ((d : ℝ) / (d + 1)) • S.v k
    2 * ⟪a_k, S.v k⟫ + (d : ℝ) * b k ≥ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by
  intro a_k
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hpt : ∀ j ∈ Finset.univ.erase k,
      -2 * ⟪a_k, S.v j⟫ + b k ≥ 2 * (d : ℝ) / ((d : ℝ) + 1) := by
    intro j hj
    have hkj : k ≠ j := (Finset.ne_of_mem_erase hj).symm
    set yj : Vec d := (-2 : ℝ) • S.v j
    set cj : Fin (d + 1) → ℝ := fun i => relu (⟪W i, yj⟫ + b i)
    set alpha_j : ℝ := (∑ i, cj i) / ((d : ℝ) + 1)
    have hdecomp_j := simplex_kernel_decomp (by omega) S cj yj (hrecon j) j
    have hdecomp_k := simplex_kernel_decomp (by omega) S cj yj (hrecon j) k
    have halpha_lb : 2 * (d : ℝ) / ((d : ℝ) + 1) ≤ alpha_j := by
      have hcj0 : 0 ≤ cj j := relu_nonneg _
      have hvyj : ⟪S.v j, yj⟫ = -2 := by
        dsimp [yj]; rw [real_inner_smul_right, S.inner_self j]; ring
      rw [hvyj] at hdecomp_j
      have hmul : (d : ℝ) / ((d : ℝ) + 1) * -2 = -(2 * (d : ℝ) / ((d : ℝ) + 1)) := by ring
      have : cj j = -(2 * (d : ℝ) / ((d : ℝ) + 1)) + alpha_j := by
        dsimp [alpha_j] at *; linarith [hdecomp_j, hmul]
      linarith
    have hvyk : ⟪S.v k, yj⟫ = 2 / (d : ℝ) := by
      simp [yj, real_inner_smul_right, S.equi k j hkj]
      ring
    have hbranch1 : -((d : ℝ) / ((d : ℝ) + 1)) * ⟪S.v k, yj⟫ = -2 / ((d : ℝ) + 1) := by
      rw [hvyk]; field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
    have hck_pos : 0 < cj k := by
      rw [hdecomp_k]
      have h1 : ((d : ℝ) / ((d : ℝ) + 1)) * ⟪S.v k, yj⟫ = 2 / ((d : ℝ) + 1) := by
        rw [hvyk]; field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
      rw [h1]
      have : (0 : ℝ) < 2 / ((d : ℝ) + 1) := by positivity
      have : (0 : ℝ) < 2 * (d : ℝ) / ((d : ℝ) + 1) := by positivity
      linarith
    have hactive : cj k = ⟪W k, yj⟫ + b k := by
      dsimp [cj] at hck_pos ⊢
      unfold relu at hck_pos ⊢
      by_cases h : 0 ≤ ⟪W k, yj⟫ + b k
      · exact max_eq_left h
      · rw [max_eq_right (le_of_not_ge h)] at hck_pos; linarith
    have hval : alpha_j = -2 * ⟪a_k, S.v j⟫ + b k := by
      have h1 : ⟪a_k, yj⟫ = -2 * ⟪a_k, S.v j⟫ := by
        simp [yj, real_inner_smul_right]
      have h2 : ⟪W k, yj⟫ - ((d : ℝ) / ((d : ℝ) + 1)) * ⟪S.v k, yj⟫ = ⟪a_k, yj⟫ := by
        simp [a_k, inner_sub_left, real_inner_smul_left]
      linarith [hdecomp_k, hactive, h1, h2]
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hsum_v : ∑ j ∈ Finset.univ.erase k, S.v j = -S.v k := by
    have h0 := S.sum_zero
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hlhs : ∑ j ∈ Finset.univ.erase k, (-2 * ⟪a_k, S.v j⟫ + b k) =
      2 * ⟪a_k, S.v k⟫ + (d : ℝ) * b k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hsum_v, inner_neg_right,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [hlhs] at hsum
  have hrhs : (d : ℝ) * (2 * (d : ℝ) / ((d : ℝ) + 1)) = 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by ring
  linarith

/-- Sharpened solo-ray lower bound (Case 2): if $\beta_k < \frac{d}{d+1}$, then for EVERY
    $x \in [1, 2]$ on the solo ray $y = x v_k$,
    $\|c(x v_k)\|_1 = (d+1)\alpha(x v_k) \ge \frac{d^2}{2} x + d$. -/
theorem simplex_relu_solo_lower_bound {d : ℕ} (hd : 3 ≤ d) (S : RegularSimplex d)
    (W : Fin (d + 1) → Vec d) (b : Fin (d + 1) → ℝ) (k : Fin (d + 1))
    (hantip : 2 * ⟪W k - ((d : ℝ) / (d + 1)) • S.v k, S.v k⟫ + (d : ℝ) * b k ≥
              2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1))
    (hbeta : b k < (d : ℝ) / ((d : ℝ) + 1))
    {x : ℝ} (hx1 : 1 ≤ x)
    (hrecon_solo : ∑ i, relu (⟪W i, x • S.v k⟫ + b i) • S.v i = x • S.v k) :
    (d : ℝ) ^ 2 / 2 * x + (d : ℝ) ≤ ∑ i, relu (⟪W i, x • S.v k⟫ + b i) := by
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  set c : Fin (d + 1) → ℝ := fun i => relu (⟪W i, x • S.v k⟫ + b i)
  have hdecomp := simplex_kernel_decomp (by omega) S c (x • S.v k) hrecon_solo k
  have hck_ge : ⟪W k, x • S.v k⟫ + b k ≤ c k := le_relu _
  set a_k : Vec d := W k - ((d : ℝ) / (d + 1)) • S.v k
  have hrel : ⟪W k, x • S.v k⟫ - ((d : ℝ) / (d + 1)) * ⟪S.v k, x • S.v k⟫ =
      x * ⟪a_k, S.v k⟫ := by
    simp [a_k, inner_sub_left, real_inner_smul_left, real_inner_smul_right]; ring
  have halpha_ge : x * ⟪a_k, S.v k⟫ + b k ≤ (∑ i, c i) / ((d : ℝ) + 1) := by linarith
  have hcoeff_neg : 1 - (d : ℝ) * x / 2 ≤ 0 := by nlinarith
  have hstep1 : x * ⟪a_k, S.v k⟫ + b k =
      (x / 2) * (2 * ⟪a_k, S.v k⟫ + (d : ℝ) * b k) + (1 - (d : ℝ) * x / 2) * b k := by ring
  have hstep2 : (x / 2) * (2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1)) +
      (1 - (d : ℝ) * x / 2) * ((d : ℝ) / ((d : ℝ) + 1)) ≤ x * ⟪a_k, S.v k⟫ + b k := by
    rw [hstep1]
    have ht1 : (x / 2) * (2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1)) ≤
        (x / 2) * (2 * ⟪a_k, S.v k⟫ + (d : ℝ) * b k) :=
      mul_le_mul_of_nonneg_left hantip (by linarith)
    have ht2 : (1 - (d : ℝ) * x / 2) * ((d : ℝ) / ((d : ℝ) + 1)) ≤
        (1 - (d : ℝ) * x / 2) * b k :=
      mul_le_mul_of_nonpos_left (le_of_lt hbeta) hcoeff_neg
    linarith
  have hstep3 : ((d : ℝ) ^ 2 / 2 * x + (d : ℝ)) / ((d : ℝ) + 1) =
      (x / 2) * (2 * (d : ℝ) ^ 2 / ((d : ℝ) + 1)) +
      (1 - (d : ℝ) * x / 2) * ((d : ℝ) / ((d : ℝ) + 1)) := by
    field_simp [ne_of_gt hd1_pos]; ring
  have hfinal : ((d : ℝ) ^ 2 / 2 * x + (d : ℝ)) / ((d : ℝ) + 1) ≤ (∑ i, c i) / ((d : ℝ) + 1) := by
    linarith
  exact (div_le_div_iff_of_pos_right hd1_pos).mp hfinal

/-- Sharpened $(d+1)\times$ gap theorem: for EVERY $d \ge 4$ with $p = d^{-2}$, the Block-0
    lower bound alone strictly exceeds the non-recovering upper bound $\frac32 + \frac{3}{\sqrt{d}} - \frac{3}{2d}$. -/
theorem part1_strict_gap_all_d_ge_4 (d : ℕ) (hd : 4 ≤ d) :
    let p : ℝ := 1 / (d : ℝ) ^ 2
    let lb : ℝ := min (d : ℝ) (((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p * (1 - p) ^ d)
    let ub : ℝ := 3 / 2 + 3 / Real.sqrt (d : ℝ) - 3 / (2 * (d : ℝ))
    ub < lb := by
  intro p lb ub
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hp_le1 : -2 ≤ -p := by
    have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have : p ≤ 1 := (div_le_one (by positivity)).mpr this
    linarith
  have hbern : 1 - (d : ℝ) * p ≤ (1 - p) ^ d := by
    have h := one_add_mul_le_pow hp_le1 d
    simpa [sub_eq_add_neg, mul_neg] using h
  have hdp : 1 - (d : ℝ) * p = 1 - 1 / (d : ℝ) := by
    simp only [p]; field_simp [ne_of_gt hd_pos]
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hd_pos)]; nlinarith
  have hub_le : ub ≤ 3 - 3 / (2 * (d : ℝ)) := by
    dsimp [ub]
    have : 3 / Real.sqrt (d : ℝ) ≤ 3 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge2
    linarith
  have hterm1 : ub < (d : ℝ) := by
    have : (0 : ℝ) < 3 / (2 * (d : ℝ)) := by positivity
    linarith
  have hterm2 : ub < ((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p * (1 - p) ^ d := by
    have hcoeff_pos : 0 ≤ ((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p := by positivity
    have h1 : ((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p * (1 - 1 / (d : ℝ)) ≤
              ((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p * (1 - p) ^ d :=
      mul_le_mul_of_nonneg_left (hdp ▸ hbern) hcoeff_pos
    have hsimp : ((3 / 4 : ℝ) * (d : ℝ) ^ 2 + (d : ℝ)) * ((d : ℝ) + 1) * p * (1 - 1 / (d : ℝ)) =
        (3 / 4 : ℝ) * (d : ℝ) + 1 - 3 / (4 * (d : ℝ)) - 1 / (d : ℝ) ^ 2 := by
      simp only [p]; field_simp [ne_of_gt hd_pos]; ring
    rw [hsimp] at h1
    have hdiff : (3 - 3 / (2 * (d : ℝ))) < (3 / 4 : ℝ) * (d : ℝ) + 1 - 3 / (4 * (d : ℝ)) - 1 / (d : ℝ) ^ 2 := by
      have hmul : (3 - 3 / (2 * (d : ℝ))) * (4 * (d : ℝ) ^ 2) <
                  ((3 / 4 : ℝ) * (d : ℝ) + 1 - 3 / (4 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) * (4 * (d : ℝ) ^ 2) := by
        have hl : (3 - 3 / (2 * (d : ℝ))) * (4 * (d : ℝ) ^ 2) = 12 * (d : ℝ) ^ 2 - 6 * (d : ℝ) := by
          field_simp [ne_of_gt hd_pos]; ring
        have hr : ((3 / 4 : ℝ) * (d : ℝ) + 1 - 3 / (4 * (d : ℝ)) - 1 / (d : ℝ) ^ 2) * (4 * (d : ℝ) ^ 2) =
            3 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 2 - 3 * (d : ℝ) - 4 := by
          field_simp [ne_of_gt hd_pos]
        rw [hl, hr]
        nlinarith [sq_nonneg ((d : ℝ) - 4)]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    linarith
  exact lt_min hterm1 hterm2

/-- Admissibility under both Conjecture 4.4 (`MAIS-O36`) hypotheses for all sufficiently large $d$. -/
theorem part1_conj44_admissible (c : ℝ) (hc : 0 < c) :
    ∃ d0 : ℕ, 4 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      let n : ℝ := (d : ℝ) ^ 2
      let m : ℝ := (d : ℝ) ^ 2 + (d : ℝ)
      let mu : ℝ := 1 / Real.sqrt (d : ℝ)
      let p : ℝ := 1 / (d : ℝ) ^ 2
      m > n ∧
      mu * (p * m + Real.log m) ≤ c ∧
      p * m + Real.log m ≤ c * Real.sqrt (n / Real.log m) := by
  -- Use elementary bound log(t) <= 8 * t^(1/8) for t > 0 via log(u) <= u for u = t^(1/8)
  have hlog_bound : ∀ t : ℝ, 1 ≤ t → Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hpow_pos : 0 < t ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow ht_pos] at h1
    linarith
  -- K > max (20/c) 4 lets both estimates use the same threshold K^4.

  obtain ⟨K, hK⟩ := exists_nat_gt (max (20 / c) 4)
  refine ⟨K ^ 4, ?_, ?_⟩
  · have hK4 : 4 ≤ K := by
      have : (4 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
      exact_mod_cast le_of_lt this
    calc 4 ≤ K := hK4
      _ ≤ K ^ 4 := Nat.le_self_pow (by norm_num) K
  · intro d hd n m mu p
    have hK_real : 20 / c < K := lt_of_le_of_lt (le_max_left _ _) hK
    have hK_ge4 : (4 : ℝ) < K := lt_of_le_of_lt (le_max_right _ _) hK
    have hd_ge : (K : ℝ) ^ 4 ≤ d := by exact_mod_cast hd
    have hK_pos : (0 : ℝ) < K := by linarith
    have hd_pos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd_ge
    have hd_ge16 : (16 : ℝ) ≤ d := by
      have h1 : (4 : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (le_of_lt hK_ge4) 4
      linarith [show (16 : ℝ) ≤ (4 : ℝ) ^ 4 by norm_num]
    have hm_gt_n : m > n := by dsimp [m, n]; linarith
    have hm_ge2 : (2 : ℝ) ≤ m := by dsimp [m]; linarith only [hd_ge16, sq_nonneg (d : ℝ)]
    have hm_le : m ≤ 2 * (d : ℝ) ^ 2 := by dsimp [m]; nlinarith only [hd_ge16]
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
    -- Bound log m <= 16 * d^(1/4)
    have hlogm_ub : Real.log m ≤ 16 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log m ≤ Real.log (2 * (d : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hm_le
      have h2 := hlog_bound (2 * (d : ℝ) ^ 2) (by linarith only [hm_ge2, hm_le])
      have h3 : (2 * (d : ℝ) ^ 2) ^ (1 / 8 : ℝ) ≤ 2 * (d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (d : ℝ) 2,
            ← Real.rpow_mul (le_of_lt hd_pos)]
        have h2pow : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
          simpa using this
        have hexp : ((2 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 / 4 := by norm_num
        rw [hexp]
        exact mul_le_mul_of_nonneg_right h2pow (by positivity)
      linarith only [h1, h2, h3]

    have hpm : p * m ≤ 2 := by
      dsimp [p, m]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      exact hm_le
    have hsum_ub : p * m + Real.log m ≤ 18 * (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hd14_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      linarith only [hpm, hlogm_ub, hd14_ge1]
    have hsqrt_eq : Real.sqrt (d : ℝ) = (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
    have hd14_geK : (K : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : ((K : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        exact_mod_cast hd
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    refine ⟨hm_gt_n, ?_, ?_⟩
    · -- mu * (p * m + log m) <= 18 / d^(1/4) <= 18 / K < c
      have hd14_pos : (0 : ℝ) < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      have h1 : mu * (p * m + Real.log m) ≤ 18 / (d : ℝ) ^ (1 / 4 : ℝ) := by
        dsimp [mu]
        rw [hsqrt_eq]
        have hmul : (1 / ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ))) * (p * m + Real.log m) ≤
            (1 / ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ))) * (18 * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_ub (by positivity)
        have hsimp : (1 / ((d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ))) * (18 * (d : ℝ) ^ (1 / 4 : ℝ)) =
            18 / (d : ℝ) ^ (1 / 4 : ℝ) := by field_simp [ne_of_gt hd14_pos]
        exact hmul.trans_eq hsimp
      have h2 : 18 / (d : ℝ) ^ (1 / 4 : ℝ) ≤ 18 / (K : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hd14_geK
      have h3 : 18 / (K : ℝ) ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        have : 20 < c * (K : ℝ) := (div_lt_iff₀ hc).mp hK_real |>.trans_eq (mul_comm _ _)
        linarith only [this]
      exact h1.trans (h2.trans h3)

    · -- p * m + log m <= c * sqrt(n / log m)
      -- Equivalently (p*m + log m)^2 * log m <= c^2 * d^2
      -- The coefficient estimate is 5184 ≤ 400 K^3 < c² K^5.

      have hd14_pos : (0 : ℝ) < (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hd_pos _
      have hsq_goal : (p * m + Real.log m) ^ 2 ≤ c ^ 2 * (n / Real.log m) := by
        rw [← mul_div_assoc, le_div_iff₀ hlogm_pos]
        have hsum_nn : 0 ≤ p * m + Real.log m := by positivity
        have hlhs : (p * m + Real.log m) ^ 2 * Real.log m ≤
            (18 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (16 * (d : ℝ) ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul (pow_le_pow_left₀ hsum_nn hsum_ub 2) hlogm_ub (le_of_lt hlogm_pos) (by positivity)
        have hpow_id : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5 = (d : ℝ) ^ 2 := by
          have h4 : ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (d : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]; norm_num
          calc ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5
              = (((d : ℝ) ^ (1 / 4 : ℝ)) ^ 4) ^ 2 := by ring
            _ = (d : ℝ) ^ 2 := by rw [h4]
        have hK_pow5 : (20 : ℝ) ^ 2 < c ^ 2 * (K : ℝ) ^ 2 := by
          have : 20 < c * (K : ℝ) := (div_lt_iff₀ hc).mp hK_real |>.trans_eq (mul_comm _ _)
          rw [← mul_pow]; exact pow_lt_pow_left₀ this (by norm_num) (by norm_num)
        have h5184 : (5184 : ℝ) ≤ (20 : ℝ) ^ 2 * (K : ℝ) ^ 3 := by
          linarith only [pow_le_pow_left₀ (by norm_num) hK_ge4.le 3]

        have hK5_le : (K : ℝ) ^ 5 ≤ ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by positivity) hd14_geK 5
        have hchain : (5184 : ℝ) ≤ c ^ 2 * ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5 := by
          have hK5 : (5184 : ℝ) ≤ c ^ 2 * (K : ℝ) ^ 5 := by
            linarith only [h5184, mul_le_mul_of_nonneg_right hK_pow5.le (show 0 ≤ (K : ℝ) ^ 3 by positivity)]
          exact hK5.trans (mul_le_mul_of_nonneg_left hK5_le (sq_nonneg _))

        have hmul := mul_le_mul_of_nonneg_left hchain (show 0 ≤ ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) by positivity)
        dsimp [n]
        calc (p * m + Real.log m) ^ 2 * Real.log m
            ≤ (18 * (d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (16 * (d : ℝ) ^ (1 / 4 : ℝ)) := hlhs
          _ = ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) * 5184 := by ring
          _ ≤ ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) * (c ^ 2 * ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5) := hmul
          _ = c ^ 2 * (((d : ℝ) ^ (1 / 4 : ℝ)) ^ 2 * (d : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) ^ (1 / 4 : ℝ)) ^ 5) := by ring
          _ = c ^ 2 * (d : ℝ) ^ 2 := by rw [hpow_id]
      have hsr : Real.sqrt ((p * m + Real.log m) ^ 2) ≤ Real.sqrt (c ^ 2 * (n / Real.log m)) :=
        Real.sqrt_le_sqrt hsq_goal
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hc)] at hsr
      exact hsr

end Section2

/-! ## Section 3: Part 2 — Explicit Finite-$\lambda$ 5D Non-Degenerate Bisector Merge -/

section Section3

/-- Standard basis vector $e_i \in \mathbb{R}^5$. -/
noncomputable def e5 (i : Fin 5) : Vec 5 := EuclideanSpace.single i 1

lemma e5_norm (i : Fin 5) : ‖e5 i‖ = 1 := by simp [e5]

lemma e5_apply (i j : Fin 5) : (e5 i) j = if j = i then 1 else 0 := by
  simp [e5, PiLp.single_apply]

lemma inner_e5 (x : Vec 5) (i : Fin 5) : ⟪x, e5 i⟫ = x i := by
  simp [e5, EuclideanSpace.inner_single_right]

lemma inner_e5_left (i : Fin 5) (x : Vec 5) : ⟪e5 i, x⟫ = x i := by
  rw [real_inner_comm, inner_e5]

lemma e5_inner_e5 (i j : Fin 5) : ⟪e5 i, e5 j⟫ = if i = j then 1 else 0 := by
  rw [inner_e5_left, e5_apply]

lemma sq_sqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sq_sqrt5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt2_bounds : (141421 / 100000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 141422 / 100000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt3_bounds : (17320 / 10000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sqrt5_bounds : (22360 / 10000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 22361 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma norm_sq_vec5 (u : Vec 5) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [Fin.sum_univ_five]

lemma inner_vec5 (u v : Vec 5) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_five]
  ring

/-- The six true features in $\mathbb{R}^5$:
    $e_1, e_2, e_3, (e_1+e_2+e_3)/\sqrt{3}, e_4, e_5$. -/
noncomputable def v5D (i : Fin 6) : Vec 5 :=
  match i.val with
  | 0 => e5 0
  | 1 => e5 1
  | 2 => e5 2
  | 3 => (1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2)
  | 4 => e5 3
  | _ => e5 4

/-- Pair bisector $w_{56} = (e_4 + e_5)/\sqrt{2}$. -/
noncomputable def w56 : Vec 5 := (1 / Real.sqrt 2) • (e5 3 + e5 4)

lemma w56_norm : ‖w56‖ = 1 := by
  have hsq : ‖w56‖ ^ 2 = 1 := by
    rw [norm_sq_vec5]
    simp [w56, e5_apply]
    have h2 : (Real.sqrt 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2]
    linarith [sq_sqrt2]
  nlinarith [norm_nonneg w56]

lemma v5D_norm (i : Fin 6) : ‖v5D i‖ = 1 := by
  fin_cases i
  · exact e5_norm 0
  · exact e5_norm 1
  · exact e5_norm 2
  · change ‖(1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2)‖ = 1
    have hsq : ‖(1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2)‖ ^ 2 = 1 := by
      rw [norm_sq_vec5]
      simp [e5_apply]
      have h3 : (Real.sqrt 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h3]
      linarith [sq_sqrt3]
    nlinarith [norm_nonneg ((1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2))]
  · exact e5_norm 3
  · exact e5_norm 4

/-- The merged competitor dictionary $\Psi_{\mathrm{merge}} = [e_1, e_2, e_3, e_4, e_5, w_{56}]$. -/
noncomputable def psiMerge (j : Fin 6) : Vec 5 :=
  match j.val with
  | 0 => e5 0
  | 1 => e5 1
  | 2 => e5 2
  | 3 => e5 3
  | 4 => e5 4
  | _ => w56

lemma psiMerge_norm (j : Fin 6) : ‖psiMerge j‖ = 1 := by
  fin_cases j
  · exact e5_norm 0
  · exact e5_norm 1
  · exact e5_norm 2
  · exact e5_norm 3
  · exact e5_norm 4
  · exact w56_norm

/-- The 11 data points of the 5D superposition model ($\nu = \delta_1, \sigma = 0$):
    0..4: $e_1..e_5$; 5: $v_4$; 6: $e_4+e_5$; 7: $0$; 8: $e_1+e_2$; 9: $e_2+e_3$; 10: $e_1+e_3$. -/
noncomputable def y5D (k : Fin 11) : Vec 5 :=
  match k.val with
  | 0 => e5 0
  | 1 => e5 1
  | 2 => e5 2
  | 3 => e5 3
  | 4 => e5 4
  | 5 => v5D 3
  | 6 => e5 3 + e5 4
  | 7 => 0
  | 8 => e5 0 + e5 1
  | 9 => e5 1 + e5 2
  | _ => e5 0 + e5 2

noncomputable def tau5D : ℝ := 1 / 1000000
noncomputable def a5D : ℝ := (1 - tau5D) / 5
noncomputable def p4_5D : ℝ := 9 / 20 * tau5D
noncomputable def q5D : ℝ := 9 / 20 * tau5D
noncomputable def p0_5D : ℝ := 17 / 200 * tau5D
noncomputable def eta5D : ℝ := 1 / 200 * tau5D

noncomputable def prob5D (k : Fin 11) : ℝ :=
  match k.val with
  | 0 => a5D
  | 1 => a5D
  | 2 => a5D
  | 3 => a5D
  | 4 => a5D
  | 5 => p4_5D
  | 6 => q5D
  | 7 => p0_5D
  | 8 => eta5D
  | 9 => eta5D
  | _ => eta5D

lemma prob5D_sum : ∑ k : Fin 11, prob5D k = 1 := by
  simp [Fin.sum_univ_succ, prob5D, a5D, p4_5D, q5D, p0_5D, eta5D, tau5D]
  norm_num

lemma prob5D_pos (k : Fin 11) : 0 < prob5D k := by
  fin_cases k <;> norm_num [prob5D, a5D, p4_5D, q5D, p0_5D, eta5D, tau5D]

/-- Population objective at a code table `z : Fin 11 → Fin 6 → ℝ`. -/
noncomputable def obj5D (lam : ℝ) (Ψ : Fin 6 → Vec 5) (z : Fin 11 → Fin 6 → ℝ) : ℝ :=
  ∑ k : Fin 11, prob5D k * codeCost lam (y5D k) Ψ (z k)

/-- Amortized objective $G_\lambda(\Psi, W, b)$ on the 11-point 5D model. -/
noncomputable def G5D (lam : ℝ) (Ψ : Fin 6 → Vec 5) (W : Fin 6 → Vec 5) (b : Fin 6 → ℝ) : ℝ :=
  obj5D lam Ψ (fun k j => relu (⟪W j, y5D k⟫ + b j))

/-- Exact polynomial identity separating parallel residual, perpendicular residual, and
    $\ell^1$ excess along any unit direction $e_i$. -/
lemma axis_cost_identity {lam : ℝ} (i : Fin 5) (Ψ : Fin 6 → Vec 5) (z : Fin 6 → ℝ) :
    let u : Vec 5 := ∑ j, z j • Ψ j
    let s : ℝ := u i
    let t : ℝ := ∑ j, z j
    codeCost lam (e5 i) Ψ z - (lam - (1 / 2 : ℝ) * lam ^ 2) =
      (1 / 2 : ℝ) * (1 - s - lam) ^ 2 +
      (1 / 2 : ℝ) * (‖u‖ ^ 2 - s ^ 2) +
      lam * (t - s) := by
  intro u s t
  unfold codeCost
  have h1 : ‖e5 i - u‖ ^ 2 = 1 - 2 * s + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, e5_norm, inner_e5_left]
    ring
  rw [show ∑ j, z j • Ψ j = u from rfl, h1]
  ring

lemma perp_sq_nonneg (i : Fin 5) (u : Vec 5) : 0 ≤ ‖u‖ ^ 2 - (u i) ^ 2 := by
  have h := PiLp.norm_apply_le u i
  rw [Real.norm_eq_abs] at h
  exact sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg u)]))

/-- Positive-$\lambda$ coarse axis proximity: $\ell_\lambda(e_i, \Psi) \le \lambda - \frac12\lambda^2 + \lambda\varepsilon$
    forces some column within $2\sqrt{\varepsilon}$ of $e_i$. -/
theorem pos_lambda_axis_coarse {lam eps : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 2 / 1000000)
    (i : Fin 5) (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hcost : codeCost lam (e5 i) Ψ z ≤ lam - (1 / 2 : ℝ) * lam ^ 2 + lam * eps) :
    ∃ j : Fin 6, ‖Ψ j - e5 i‖ ≤ 2 * Real.sqrt eps := by
  by_contra hno
  push Not at hno
  have hinner : ∀ j, (Ψ j) i < 1 - 2 * eps := by
    intro j
    have hgt := hno j
    have hsq : 4 * eps < ‖Ψ j - e5 i‖ ^ 2 := by
      have hpos : 0 ≤ 2 * Real.sqrt eps := by positivity
      have h : (2 * Real.sqrt eps) ^ 2 < ‖Ψ j - e5 i‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (Ψ j - e5 i)]) hgt
      have h4 : (2 * Real.sqrt eps) ^ 2 = 4 * eps := by
        rw [mul_pow, Real.sq_sqrt heps0]; ring
      linarith
    have hexp : ‖Ψ j - e5 i‖ ^ 2 = 2 - 2 * (Ψ j) i := by
      rw [norm_sub_sq_real, hunit j, e5_norm, inner_e5]; ring
    linarith
  set u : Vec 5 := ∑ j, z j • Ψ j
  set s : ℝ := u i
  set t : ℝ := ∑ j, z j
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun j _ => hz j)
  have hid := axis_cost_identity (lam := lam) i Ψ z
  have hperp := perp_sq_nonneg i u
  have hs_le : s ≤ (1 - 2 * eps) * t := by
    have hu : s = ∑ j, z j * (Ψ j) i := by
      dsimp [s, u]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hu, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_comm (1 - 2 * eps)]; exact mul_le_mul_of_nonneg_left (hinner j).le (hz j)
  have hts : 0 ≤ t - s := by linarith only [hs_le, mul_nonneg heps0 ht0]
  have hpar : (1 / 2 : ℝ) * (1 - s - lam) ^ 2 ≤ lam * eps := by linarith only [hid, hcost, hperp, mul_nonneg hlam0.le hts]
  have hdiff : lam * (t - s) ≤ lam * eps := by linarith only [hid, hcost, hperp, sq_nonneg (1 - s - lam)]
  have hts_ub : t - s ≤ eps := le_of_mul_le_mul_left hdiff hlam0
  have hs_lb : 1 / 2 < s := by
    have hsq_small : (1 - s - lam) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by linarith only [hpar, mul_le_mul hlam1 heps1 heps0 (by norm_num)]
    have habs : |1 - s - lam| ≤ 1 / 10 := by
      simpa using sq_le_sq.mp hsq_small
    linarith only [hlam1, (abs_le.mp habs).2]
  have ht_lb : 1 / 2 < t := by linarith only [hs_lb, hts]
  -- Since t > 0, some j has z j > 0, so s < (1 - 2 * eps) * t strictly!
  have hs_lt : s < (1 - 2 * eps) * t := by
    have hu : s = ∑ j, z j * (Ψ j) i := by
      dsimp [s, u]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hu, Finset.mul_sum]
    have hex : ∃ j : Fin 6, 0 < z j := by
      by_contra hall
      push Not at hall
      have : t ≤ 0 := Finset.sum_nonpos (fun j _ => hall j)
      linarith only [this, ht_lb]
    obtain ⟨j0, hj0⟩ := hex
    apply Finset.sum_lt_sum
    · intro j _; rw [mul_comm (1 - 2 * eps)]; exact mul_le_mul_of_nonneg_left (hinner j).le (hz j)
    · exact ⟨j0, Finset.mem_univ j0, by rw [mul_comm (1 - 2 * eps)]; exact mul_lt_mul_of_pos_left (hinner j0) hj0⟩
  linarith only [hs_lt, hts_ub, mul_le_mul_of_nonneg_left ht_lb.le heps0]

/-- From a unit vector `u` with nonnegative `i`-th coordinate and perpendicular norm `≤ 16 * eps`
    (`eps ≤ 1/160`), deduce `‖u - e5 i‖ ≤ 17 * eps`. -/
lemma unit_vec_dist_of_perp_le (u : Vec 5) (i : Fin 5) {eps : ℝ}
    (hu : ‖u‖ = 1) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 160)
    (hpos : 0 ≤ u i) (hproj : ‖u - (u i) • e5 i‖ ≤ 16 * eps) :
    ‖u - e5 i‖ ≤ 17 * eps := by
  have hpyth : (u i) ^ 2 + ‖u - (u i) • e5 i‖ ^ 2 = 1 := by
    have hsq : ‖u - (u i) • e5 i‖ ^ 2 = ‖u‖ ^ 2 - (u i) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e5_norm, mul_one, sq_abs,
          real_inner_smul_right, inner_e5]
      ring
    rw [hsq, hu]; ring
  have hdist_sq : ‖u - e5 i‖ ^ 2 = 2 * (1 - u i) := by
    rw [norm_sub_sq_real, hu, e5_norm, inner_e5]; ring
  have h2 : ‖u - (u i) • e5 i‖ ^ 2 ≤ (16 * eps) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj 2
  have h1minus : 1 - u i ≤ ‖u - (u i) • e5 i‖ ^ 2 := by
    nlinarith only [hpyth, hpos]
  have hcoord_lb : 1 - (16 * eps) ^ 2 ≤ u i := by
    linarith only [h1minus, h2]
  have h1 : (1 + u i) * (1 - u i) = ‖u - (u i) • e5 i‖ ^ 2 := by
    have : ‖u - (u i) • e5 i‖ ^ 2 = 1 - (u i) ^ 2 := by linarith only [hpyth]
    rw [this]; ring
  have h4 : (16 * eps) ^ 2 ≤ (1 / 100 : ℝ) := by
    nlinarith only [heps0, heps1]
  have hsharp : ‖u - e5 i‖ ^ 2 ≤ (17 * eps) ^ 2 := by
    nlinarith only [hdist_sq, h1, h2, hcoord_lb, h4, sq_nonneg eps]
  have habs := sq_le_sq.mp hsharp
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by linarith only [heps0])] at habs

set_option maxHeartbeats 400000 in
/-- Positive-$\lambda$ linear-order axis rigidity: when all other atoms have inner product
    $\le 9/10$ with $e_i$ and $\lambda \le \varepsilon \le 2\cdot 10^{-6}$,
    $\|u_{j_0} - e_i\| \le 17\varepsilon$. -/
theorem pos_lambda_axis_rigid {lam eps : ℝ} (hlam0 : 0 < lam) (hlam_eps : lam ≤ eps)
    (heps1 : eps ≤ 2 / 1000000)
    (i : Fin 5) (j0 : Fin 6) (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (hother : ∀ j, j ≠ j0 → (Ψ j) i ≤ 9 / 10)
    (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hcost : codeCost lam (e5 i) Ψ z ≤ lam - (1 / 2 : ℝ) * lam ^ 2 + lam * eps) :
    ‖Ψ j0 - e5 i‖ ≤ 17 * eps := by
  have heps0 : 0 ≤ eps := by linarith
  set u : Vec 5 := ∑ j, z j • Ψ j
  set s : ℝ := u i
  set t : ℝ := ∑ j, z j
  set S : ℝ := ∑ j ∈ Finset.univ.erase j0, z j
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun j _ => hz j)
  have ht_eq : t = z j0 + S := (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
  have hj0_le1 : (Ψ j0) i ≤ 1 := by
    have h := real_inner_le_norm (Ψ j0) (e5 i)
    rw [hunit j0, e5_norm, mul_one, inner_e5] at h; exact h
  have hs_le : s ≤ z j0 + (9 / 10 : ℝ) * S := by
    have hu : s = z j0 * (Ψ j0) i + ∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i := by
      dsimp [s, u]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hu, Finset.mul_sum]
    have hrest : ∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i ≤
        ∑ j ∈ Finset.univ.erase j0, (9 / 10 : ℝ) * z j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_comm (9 / 10 : ℝ)]; exact mul_le_mul_of_nonneg_left (hother j (Finset.ne_of_mem_erase hj)) (hz j)
    exact add_le_add (mul_le_of_le_one_right (hz j0) hj0_le1) hrest
  have hid := axis_cost_identity (lam := lam) i Ψ z
  have hperp := perp_sq_nonneg i u
  have hts : 0 ≤ t - s := by linarith only [ht_eq, hS0, hs_le]
  have hdiff : lam * (t - s) ≤ lam * eps := by linarith only [hid, hcost, hperp, sq_nonneg (1 - s - lam)]
  have hts_ub : t - s ≤ eps := le_of_mul_le_mul_left hdiff hlam0
  have hS_ub : S ≤ 10 * eps := by linarith only [ht_eq, hs_le, hts_ub]
  have hpar : (1 - s - lam) ^ 2 ≤ 2 * eps ^ 2 := by linarith only [hid, hcost, hperp, mul_nonneg hlam0.le hts, mul_le_mul_of_nonneg_right hlam_eps heps0]
  have hs_lb : 1 - 3 * eps ≤ s := by nlinarith only [hpar, heps0, hlam_eps]
  have hzj0_lb : 3 / 4 ≤ z j0 := by linarith only [hs_le, heps1, hs_lb, hS_ub]
  have hperp_ub : ‖u - s • e5 i‖ ^ 2 ≤ 2 * eps ^ 2 := by
    have hsq_eq : ‖u - s • e5 i‖ ^ 2 = ‖u‖ ^ 2 - s ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e5_norm, mul_one, sq_abs,
          real_inner_smul_right, inner_e5]
      ring
    rw [hsq_eq]
    linarith only [hid, hcost, sq_nonneg (1-s-lam), mul_nonneg hlam0.le hts, mul_le_mul_of_nonneg_right hlam_eps heps0]
  have hperp_norm : ‖u - s • e5 i‖ ≤ 2 * eps := by
    nlinarith only [hperp_ub, heps0]
  let proj : Vec 5 → Vec 5 := fun x => x - x i • e5 i
  have hproj_norm_le : ∀ x : Vec 5, ‖proj x‖ ≤ ‖x‖ := by
    intro x
    have hsq : ‖proj x‖ ^ 2 = ‖x‖ ^ 2 - (x i) ^ 2 := by
      dsimp [proj]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e5_norm, mul_one, sq_abs,
          real_inner_smul_right, inner_e5]
      ring
    have : ‖proj x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hsq]; linarith only [sq_nonneg (x i)]
    exact le_of_sq_le_sq this (norm_nonneg x)
  have hproj_u : proj u = z j0 • proj (Ψ j0) + ∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j) := by
    have h1 : u = z j0 • Ψ j0 + ∑ j ∈ Finset.univ.erase j0, z j • Ψ j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j0)).symm
    have h2 : u i = z j0 * (Ψ j0) i + ∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i := by
      rw [h1]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j) =
        (∑ j ∈ Finset.univ.erase j0, z j • Ψ j) -
        (∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i) • e5 i := by
      simp only [proj, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
    dsimp only [proj]
    rw [h3, h2, h1, smul_sub, smul_smul, add_smul]
    abel
  have hrest_norm : ‖∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j)‖ ≤ S := by
    calc ‖∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j)‖
        ≤ ∑ j ∈ Finset.univ.erase j0, ‖z j • proj (Ψ j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase j0, z j * ‖proj (Ψ j)‖ := by
          apply Finset.sum_congr rfl; intro j _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz j)]
      _ ≤ ∑ j ∈ Finset.univ.erase j0, z j := by
          apply Finset.sum_le_sum; intro j _
          have := hproj_norm_le (Ψ j)
          rw [hunit j] at this
          exact mul_le_of_le_one_right (hz j) this
  have htri : z j0 * ‖proj (Ψ j0)‖ ≤ ‖proj u‖ + S := by
    have h1 : z j0 • proj (Ψ j0) = proj u - ∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j) := by
      rw [hproj_u]; abel
    have h2 := norm_sub_le (proj u) (∑ j ∈ Finset.univ.erase j0, z j • proj (Ψ j))
    rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz j0)] at h2
    exact h2.trans (add_le_add le_rfl hrest_norm)
  have hproj_j0 : ‖proj (Ψ j0)‖ ≤ 16 * eps := by
    have hpu : ‖proj u‖ ≤ 2 * eps := hperp_norm
    have h34 : (3 / 4 : ℝ) * ‖proj (Ψ j0)‖ ≤ z j0 * ‖proj (Ψ j0)‖ :=
      mul_le_mul_of_nonneg_right hzj0_lb (norm_nonneg _)
    linarith only [h34, htri, hpu, hS_ub]
  have hpos_coord : 0 ≤ (Ψ j0) i := by
    have h1 : s - (9 / 10 : ℝ) * S ≤ z j0 * (Ψ j0) i := by
      have hu : s = z j0 * (Ψ j0) i + ∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i := by
        dsimp [s, u]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hrest : ∑ j ∈ Finset.univ.erase j0, z j * (Ψ j) i ≤ (9 / 10 : ℝ) * S := by
        dsimp only [S]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j hj
        have h := mul_le_mul_of_nonneg_left (hother j (Finset.ne_of_mem_erase hj)) (hz j)
        exact h.trans_eq (mul_comm _ _)
      exact sub_le_iff_le_add.mpr (hu.le.trans (add_le_add (le_refl _) hrest))
    have hprod : 0 ≤ z j0 * (Ψ j0) i := by
      have h2 : (9 / 10 : ℝ) * S ≤ 9 * eps := by
        have hmul := mul_le_mul_of_nonneg_left hS_ub (show (0 : ℝ) ≤ 9 / 10 by norm_num)
        exact hmul.trans_eq (show (9 / 10 : ℝ) * (10 * eps) = 9 * eps by ring)
      have h3 : (0 : ℝ) ≤ (1 - 3 * eps) - 9 * eps := by linarith only [heps1]
      exact h3.trans ((sub_le_sub hs_lb h2).trans h1)
    have hzj0_pos : 0 < z j0 := lt_of_lt_of_le (by norm_num) hzj0_lb
    exact nonneg_of_mul_nonneg_right hprod hzj0_pos
  exact unit_vec_dist_of_perp_le (Ψ j0) i (hunit j0) heps0 (by linarith only [heps1]) hpos_coord hproj_j0

/-- Exact upper bound for $\Phi$ on the 5D 11-point model:
    $F_\lambda(\Phi) \le 5 a (\lambda - \frac12\lambda^2) + \lambda(p_4 + 2q + 6\eta)$. -/

lemma codeCost_single_atom {lam : ℝ} (_hlam0 : 0 < lam)
    (Ψ : Fin 6 → Vec 5) (j0 : Fin 6) (hnorm : ‖Ψ j0‖ = 1) (y : Vec 5) (hy : y = Ψ j0) :
    codeCost lam y Ψ (fun j => if j = j0 then 1 - lam else 0) = lam - (1 / 2 : ℝ) * lam ^ 2 := by
  unfold codeCost
  have hsum_v : (∑ j : Fin 6, (if j = j0 then (1 - lam) else 0) • Ψ j) = (1 - lam) • Ψ j0 := by
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hsum_s : (∑ j : Fin 6, if j = j0 then (1 - lam) else 0) = 1 - lam := by
    simp
  rw [hsum_v, hsum_s, hy]
  have hdiff : Ψ j0 - (1 - lam) • Ψ j0 = lam • Ψ j0 := by
    rw [sub_smul, one_smul]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, hnorm, mul_one, sq_abs]
  ring

lemma codeCost_orth_pair {lam : ℝ} (_hlam0 : 0 < lam)
    (Ψ : Fin 6 → Vec 5) (j1 j2 : Fin 6) (hj12 : j1 ≠ j2)
    (i1 i2 : Fin 5) (hi12 : i1 ≠ i2) (h1 : Ψ j1 = e5 i1) (h2 : Ψ j2 = e5 i2) :
    codeCost lam (e5 i1 + e5 i2) Ψ (fun j => if j = j1 ∨ j = j2 then 1 - lam else 0) =
      2 * lam - lam ^ 2 := by
  unfold codeCost
  have hsum_v : (∑ j : Fin 6, (if j = j1 ∨ j = j2 then (1 - lam) else 0) • Ψ j) =
      (1 - lam) • e5 i1 + (1 - lam) • e5 i2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j2⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j2,
        (if j = j1 ∨ j = j2 then (1 - lam) else 0) • Ψ j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj1, hj2]
    rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl), h1, h2]
  have hsum_s : (∑ j : Fin 6, if j = j1 ∨ j = j2 then (1 - lam) else 0) = 2 * (1 - lam) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ j2⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j1).erase j2,
        (if j = j1 ∨ j = j2 then (1 - lam) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj2 : j ≠ j2 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [hj1, hj2]
    rw [hrest, add_zero, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]; ring
  rw [hsum_v, hsum_s]
  have hdiff : (e5 i1 + e5 i2) - ((1 - lam) • e5 i1 + (1 - lam) • e5 i2) =
      lam • e5 i1 + lam • e5 i2 := by module
  rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, e5_norm, e5_norm,
      mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right, e5_inner_e5,
      if_neg hi12]
  ring

lemma obj5D_expand (lam : ℝ) (Ψ : Fin 6 → Vec 5) (z : Fin 11 → Fin 6 → ℝ) :
    obj5D lam Ψ z =
      a5D * codeCost lam (y5D 0) Ψ (z 0) + a5D * codeCost lam (y5D 1) Ψ (z 1) +
      a5D * codeCost lam (y5D 2) Ψ (z 2) + a5D * codeCost lam (y5D 3) Ψ (z 3) +
      a5D * codeCost lam (y5D 4) Ψ (z 4) + p4_5D * codeCost lam (y5D 5) Ψ (z 5) +
      q5D * codeCost lam (y5D 6) Ψ (z 6) + p0_5D * codeCost lam (y5D 7) Ψ (z 7) +
      eta5D * codeCost lam (y5D 8) Ψ (z 8) + eta5D * codeCost lam (y5D 9) Ψ (z 9) +
      eta5D * codeCost lam (y5D 10) Ψ (z 10) := by
  unfold obj5D
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change a5D * codeCost lam (y5D 0) Ψ (z 0) + (a5D * codeCost lam (y5D 1) Ψ (z 1) +
      (a5D * codeCost lam (y5D 2) Ψ (z 2) + (a5D * codeCost lam (y5D 3) Ψ (z 3) +
      (a5D * codeCost lam (y5D 4) Ψ (z 4) + (p4_5D * codeCost lam (y5D 5) Ψ (z 5) +
      (q5D * codeCost lam (y5D 6) Ψ (z 6) + (p0_5D * codeCost lam (y5D 7) Ψ (z 7) +
      (eta5D * codeCost lam (y5D 8) Ψ (z 8) + (eta5D * codeCost lam (y5D 9) Ψ (z 9) +
      eta5D * codeCost lam (y5D 10) Ψ (z 10)))))))))) = _
  ring

theorem fiveD_phi_ub {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100) :
    ∃ z : Fin 11 → Fin 6 → ℝ, (∀ k j, 0 ≤ z k j) ∧
      obj5D lam v5D z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
        lam * (p4_5D + 2 * q5D + 6 * eta5D) := by
  let z : Fin 11 → Fin 6 → ℝ := fun k =>
    match k.val with
    | 0 => fun j => if j = 0 then 1 - lam else 0
    | 1 => fun j => if j = 1 then 1 - lam else 0
    | 2 => fun j => if j = 2 then 1 - lam else 0
    | 3 => fun j => if j = 4 then 1 - lam else 0
    | 4 => fun j => if j = 5 then 1 - lam else 0
    | 5 => fun j => if j = 3 then 1 - lam else 0
    | 6 => fun j => if j = 4 ∨ j = 5 then 1 - lam else 0
    | 7 => fun _ => 0
    | 8 => fun j => if j = 0 ∨ j = 1 then 1 - lam else 0
    | 9 => fun j => if j = 1 ∨ j = 2 then 1 - lam else 0
    | _ => fun j => if j = 0 ∨ j = 2 then 1 - lam else 0
  refine ⟨z, ?_, ?_⟩
  · intro k j
    have h1 : 0 ≤ 1 - lam := by linarith
    fin_cases k <;> simp only [z] <;> (try split_ifs) <;> linarith
  · rw [obj5D_expand]
    have hc0 : codeCost lam (y5D 0) v5D (z 0) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 0 (v5D_norm 0) (y5D 0) rfl
    have hc1 : codeCost lam (y5D 1) v5D (z 1) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 1 (v5D_norm 1) (y5D 1) rfl
    have hc2 : codeCost lam (y5D 2) v5D (z 2) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 2 (v5D_norm 2) (y5D 2) rfl
    have hc3 : codeCost lam (y5D 3) v5D (z 3) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 4 (v5D_norm 4) (y5D 3) rfl
    have hc4 : codeCost lam (y5D 4) v5D (z 4) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 5 (v5D_norm 5) (y5D 4) rfl
    have hc5 : codeCost lam (y5D 5) v5D (z 5) = lam - (1 / 2 : ℝ) * lam ^ 2 :=
      codeCost_single_atom hlam0 v5D 3 (v5D_norm 3) (y5D 5) rfl
    have hc6 : codeCost lam (y5D 6) v5D (z 6) = 2 * lam - lam ^ 2 :=
      codeCost_orth_pair hlam0 v5D 4 5 (by decide) 3 4 (by decide) rfl rfl
    have hc7 : codeCost lam (y5D 7) v5D (z 7) = 0 := by simp [codeCost, y5D, z]
    have hc8 : codeCost lam (y5D 8) v5D (z 8) = 2 * lam - lam ^ 2 :=
      codeCost_orth_pair hlam0 v5D 0 1 (by decide) 0 1 (by decide) rfl rfl
    have hc9 : codeCost lam (y5D 9) v5D (z 9) = 2 * lam - lam ^ 2 :=
      codeCost_orth_pair hlam0 v5D 1 2 (by decide) 1 2 (by decide) rfl rfl
    have hc10 : codeCost lam (y5D 10) v5D (z 10) = 2 * lam - lam ^ 2 :=
      codeCost_orth_pair hlam0 v5D 0 2 (by decide) 0 2 (by decide) rfl rfl
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
    have hp4 : 0 ≤ p4_5D := by norm_num [p4_5D, tau5D]
    have hq : 0 ≤ q5D := by norm_num [q5D, tau5D]
    have heta : 0 ≤ eta5D := by norm_num [eta5D, tau5D]
    linarith only [mul_nonneg hp4 (sq_nonneg lam), mul_nonneg hq (sq_nonneg lam), mul_nonneg heta (sq_nonneg lam)]

/-- Explicit zero-gap ReLU encoder for $\Psi_{\mathrm{merge}}$ achieving
    $G_\lambda(\Psi_{\mathrm{merge}}, W^*, b^*) \le 5 a (\lambda - \frac12\lambda^2) + \lambda(\sqrt{3}p_4 + \sqrt{2}q + 6\eta)$. -/
theorem fiveD_merge_ub {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100) :
    ∃ (W : Fin 6 → Vec 5) (b : Fin 6 → ℝ),
      G5D lam psiMerge W b ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
        lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D) := by
  let W : Fin 6 → Vec 5 := fun j =>
    match j.val with
    | 0 => e5 0
    | 1 => e5 1
    | 2 => e5 2
    | 3 => (1 - lam) • (e5 3 - e5 4)
    | 4 => (1 - lam) • (e5 4 - e5 3)
    | _ => (Real.sqrt 2 - lam) • (e5 3 + e5 4)
  let b : Fin 6 → ℝ := fun j =>
    match j.val with
    | 0 => -lam
    | 1 => -lam
    | 2 => -lam
    | 3 => 0
    | 4 => 0
    | _ => -(Real.sqrt 2 - lam)
  refine ⟨W, b, ?_⟩
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hs3_pos : 0 < Real.sqrt 3 := by linarith
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have hinv3 : lam ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3_pos]; nlinarith
  have h1mlam : 0 ≤ 1 - lam := by linarith
  have hs2mlam : 0 ≤ Real.sqrt 2 - lam := by linarith
  let c : Fin 11 → Fin 6 → ℝ := fun k j => relu (⟪W j, y5D k⟫ + b j)
  have h0 : c 0 = fun j => if j = 0 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h1 : c 1 = fun j => if j = 1 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h2 : c 2 = fun j => if j = 2 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h3 : c 3 = fun j => if j = 3 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h4 : c 4 = fun j => if j = 4 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h7 : c 7 = fun _ => 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_zero_right, zero_add]
      exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h8 : c 8 = fun j => if j = 0 ∨ j = 1 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, inner_add_right,
        real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h9 : c 9 = fun j => if j = 1 ∨ j = 2 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, inner_add_right,
        real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have h10 : c 10 = fun j => if j = 0 ∨ j = 2 then 1 - lam else 0 := by
    funext j; fin_cases j <;>
    · dsimp [c, W, b, y5D]; simp only [inner_sub_left, inner_add_left, inner_add_right,
        real_inner_smul_left, e5_inner_e5]
      simp; first | exact relu_eq_self (by linarith only [hlam0, h1mlam, hs2mlam]) | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
  have hc5 : codeCost lam (y5D 5) psiMerge (c 5) ≤ Real.sqrt 3 * lam := by
    have hrel5 : c 5 = fun j => if j = 0 ∨ j = 1 ∨ j = 2 then 1 / Real.sqrt 3 - lam else 0 := by
      funext j; fin_cases j <;>
      · dsimp [c, W, b, y5D, v5D]; simp only [inner_sub_left, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, e5_inner_e5]
        simp only [Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_one, mul_zero,
          sub_self, one_div]
        first
        | (rw [show (Real.sqrt 3)⁻¹ + -lam = (Real.sqrt 3)⁻¹ - lam by ring]; exact relu_eq_self (by rw [one_div] at hinv3; exact sub_nonneg.mpr hinv3))
        | exact relu_eq_zero (by linarith only [hlam0, h1mlam, hs2mlam])
    unfold codeCost; rw [hrel5]
    have hsum1 : ∑ j : Fin 6, (if j = 0 ∨ j = 1 ∨ j = 2 then 1 / Real.sqrt 3 - lam else 0) • psiMerge j =
        (1 / Real.sqrt 3 - lam) • (e5 0 + e5 1 + e5 2) := by
      simp [Fin.sum_univ_six, psiMerge, smul_add, add_assoc]
    have hsum2 : ∑ j : Fin 6, (if j = 0 ∨ j = 1 ∨ j = 2 then 1 / Real.sqrt 3 - lam else (0 : ℝ)) =
        Real.sqrt 3 - 3 * lam := by
      simp [Fin.sum_univ_six]
      have h3 : 3 * (Real.sqrt 3)⁻¹ = Real.sqrt 3 := by
        field_simp [ne_of_gt hs3_pos]; linarith [sq_sqrt3]
      linarith
    rw [hsum1, hsum2]
    have hsub : y5D 5 - (1 / Real.sqrt 3 - lam) • (e5 0 + e5 1 + e5 2) = lam • (e5 0 + e5 1 + e5 2) := by
      change (1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2) - (1 / Real.sqrt 3 - lam) • (e5 0 + e5 1 + e5 2) = _
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hlam0)]
    have hn3 : ‖e5 0 + e5 1 + e5 2‖ ^ 2 = 3 := by
      rw [norm_sq_vec5]; simp [e5_apply]; norm_num
    rw [mul_pow, hn3]; linarith only [sq_nonneg lam]
  have hc6 : codeCost lam (y5D 6) psiMerge (c 6) ≤ Real.sqrt 2 * lam := by
    have hrel6 : c 6 = fun j => if j = 5 then Real.sqrt 2 - lam else 0 := by
      funext j; fin_cases j <;>
      · dsimp [c, W, b, y5D]
        simp only [inner_add_right, inner_sub_left, inner_add_left, real_inner_smul_left, e5_inner_e5]
        simp only [Fin.reduceEq, ite_true, ite_false]
        first
        | (have heq : (Real.sqrt 2 - lam) * (1 + 0) + (Real.sqrt 2 - lam) * (0 + 1) + -(Real.sqrt 2 - lam) = Real.sqrt 2 - lam := by ring
           rw [heq]; exact relu_eq_self hs2mlam)
        | (apply relu_eq_zero; ring_nf; linarith only [hlam0, hlam1])
    unfold codeCost; rw [hrel6]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hy6 : y5D 6 = Real.sqrt 2 • w56 := by
      dsimp [y5D, w56]; rw [smul_smul]; field_simp [ne_of_gt hs2_pos]; simp
    rw [hy6]
    have hsub : Real.sqrt 2 • w56 - (Real.sqrt 2 - lam) • psiMerge 5 = lam • w56 := by
      change Real.sqrt 2 • w56 - (Real.sqrt 2 - lam) • w56 = lam • w56; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hlam0), w56_norm]
    linarith only [sq_nonneg lam]
  unfold G5D
  change obj5D lam psiMerge c ≤ _
  rw [obj5D_expand, h0, h1, h2, h3, h4, h7, h8, h9, h10]
  have hcc8 : codeCost lam (y5D 8) psiMerge (fun j => if j = 0 ∨ j = 1 then 1 - lam else 0) = 2 * lam - lam ^ 2 :=
    codeCost_orth_pair hlam0 psiMerge 0 1 (by decide) 0 1 (by decide) rfl rfl
  have hcc9 : codeCost lam (y5D 9) psiMerge (fun j => if j = 1 ∨ j = 2 then 1 - lam else 0) = 2 * lam - lam ^ 2 :=
    codeCost_orth_pair hlam0 psiMerge 1 2 (by decide) 1 2 (by decide) rfl rfl
  have hcc10 : codeCost lam (y5D 10) psiMerge (fun j => if j = 0 ∨ j = 2 then 1 - lam else 0) = 2 * lam - lam ^ 2 :=
    codeCost_orth_pair hlam0 psiMerge 0 2 (by decide) 0 2 (by decide) rfl rfl
  rw [codeCost_single_atom hlam0 psiMerge 0 (psiMerge_norm 0) (y5D 0) rfl,
      codeCost_single_atom hlam0 psiMerge 1 (psiMerge_norm 1) (y5D 1) rfl,
      codeCost_single_atom hlam0 psiMerge 2 (psiMerge_norm 2) (y5D 2) rfl,
      codeCost_single_atom hlam0 psiMerge 3 (psiMerge_norm 3) (y5D 3) rfl,
      codeCost_single_atom hlam0 psiMerge 4 (psiMerge_norm 4) (y5D 4) rfl,
      hcc8, hcc9, hcc10]
  have hc7 : codeCost lam (y5D 7) psiMerge (fun _ => 0) = 0 := by simp [codeCost, y5D]
  rw [hc7]
  have hp4 : 0 ≤ p4_5D := by norm_num [p4_5D, tau5D]
  have hq : 0 ≤ q5D := by norm_num [q5D, tau5D]
  have heta : 0 ≤ eta5D := by norm_num [eta5D, tau5D]
  linarith only [mul_le_mul_of_nonneg_left hc5 hp4, mul_le_mul_of_nonneg_left hc6 hq,
    mul_nonneg heta (sq_nonneg lam)]

/-- Universal radial lower bound on any vector `y` with `‖y‖ ≥ lam`:
    `lam * ‖y‖ - lam^2 / 2 ≤ codeCost lam y Ψ z`. -/
lemma radial_simple_lb {lam : ℝ} (hlam0 : 0 < lam) (y : Vec 5) (hy : lam ≤ ‖y‖)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1) (z : Fin 6 → ℝ) (hz : ∀ j, 0 ≤ z j) :
    lam * ‖y‖ - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam y Ψ z := by
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hlam0 hy
  set yhat : Vec 5 := (1 / ‖y‖) • y
  have hyhat_norm : ‖yhat‖ = 1 := by
    dsimp [yhat]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp [ne_of_gt hy_pos]
  have hrho : ∀ j, ⟪yhat, Ψ j⟫ ≤ 1 := by
    intro j
    have h := real_inner_le_norm yhat (Ψ j)
    rw [hyhat_norm, hunit j, mul_one] at h; exact h
  have hy_eq : ‖y‖ • yhat = y := by
    dsimp [yhat]; rw [smul_smul]; field_simp [ne_of_gt hy_pos]; simp
  have hrb := (radial_rho_lower_bound (lam := lam) (x := ‖y‖) (rho := 1) hlam0 (le_of_lt hy_pos)
    yhat hyhat_norm Ψ z hz hrho).2 (by norm_num) |>.2 (by simpa using hy)
  rw [hy_eq] at hrb; simpa using hrb

lemma y5D_norm_single (k : Fin 5) : ‖y5D k.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc‖ = 1 := by
  fin_cases k <;> simp [y5D, e5_norm]

lemma y5D_norm_vals :
    ‖y5D 0‖ = 1 ∧ ‖y5D 1‖ = 1 ∧ ‖y5D 2‖ = 1 ∧ ‖y5D 3‖ = 1 ∧ ‖y5D 4‖ = 1 ∧
    ‖y5D 5‖ = 1 ∧ ‖y5D 6‖ = Real.sqrt 2 ∧ ‖y5D 8‖ = Real.sqrt 2 ∧
    ‖y5D 9‖ = Real.sqrt 2 ∧ ‖y5D 10‖ = Real.sqrt 2 := by
  have hp : ∀ (i j : Fin 5), i ≠ j → ‖e5 i + e5 j‖ = Real.sqrt 2 := by
    intro i j hij
    have hsq : ‖e5 i + e5 j‖ ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [norm_add_sq_real, e5_norm, e5_norm, e5_inner_e5, if_neg hij, sq_sqrt2]; norm_num
    have hnn1 : 0 ≤ ‖e5 i + e5 j‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  refine ⟨e5_norm 0, e5_norm 1, e5_norm 2, e5_norm 3, e5_norm 4, v5D_norm 3,
    hp 3 4 (by decide), hp 0 1 (by decide), hp 1 2 (by decide), hp 0 2 (by decide)⟩

/-- For any unit-column `Ψ` and nonnegative code table `z` achieving at most the
    $\Psi_{\mathrm{merge}}$ upper bound at `0 < lam ≤ 10⁻⁸`, every solo axis `e5 i`
    has excess at most `18/10 * tau5D * lam`. -/
lemma fiveD_axis_excess_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100000000)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (z : Fin 11 → Fin 6 → ℝ) (hz : ∀ k j, 0 ≤ z k j)
    (hub : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D))
    (i : Fin 5) :
    codeCost lam (e5 i) Ψ (z ⟨i.val, by omega⟩) ≤
      (lam - (1 / 2 : ℝ) * lam ^ 2) + lam * (17 / 10 * tau5D) := by
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hyn := y5D_norm_vals
  have hrb0 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 0) Ψ (z 0) := by
    have h := radial_simple_lb hlam0 (y5D 0) (by rw [hyn.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 0) (hz 0)
    rw [hyn.1, mul_one] at h; exact h
  have hrb1 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 1) Ψ (z 1) := by
    have h := radial_simple_lb hlam0 (y5D 1) (by rw [hyn.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 1) (hz 1)
    rw [hyn.2.1, mul_one] at h; exact h
  have hrb2 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 2) Ψ (z 2) := by
    have h := radial_simple_lb hlam0 (y5D 2) (by rw [hyn.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 2) (hz 2)
    rw [hyn.2.2.1, mul_one] at h; exact h
  have hrb3 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 3) Ψ (z 3) := by
    have h := radial_simple_lb hlam0 (y5D 3) (by rw [hyn.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 3) (hz 3)
    rw [hyn.2.2.2.1, mul_one] at h; exact h
  have hrb4 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 4) Ψ (z 4) := by
    have h := radial_simple_lb hlam0 (y5D 4) (by rw [hyn.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 4) (hz 4)
    rw [hyn.2.2.2.2.1, mul_one] at h; exact h
  have hrb5 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 5) Ψ (z 5) := by
    have h := radial_simple_lb hlam0 (y5D 5) (by rw [hyn.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 5) (hz 5)
    rw [hyn.2.2.2.2.2.1, mul_one] at h; exact h
  have hrb6 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 6) Ψ (z 6) := by
    have h := radial_simple_lb hlam0 (y5D 6) (by rw [hyn.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 6) (hz 6)
    rw [hyn.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb7 : 0 ≤ codeCost lam (y5D 7) Ψ (z 7) := by
    unfold codeCost; have hsum0 : 0 ≤ ∑ j : Fin 6, z 7 j := Finset.sum_nonneg (fun j _ => hz 7 j); positivity
  have hrb8 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 8) Ψ (z 8) := by
    have h := radial_simple_lb hlam0 (y5D 8) (by rw [hyn.2.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 8) (hz 8)
    rw [hyn.2.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb9 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 9) Ψ (z 9) := by
    have h := radial_simple_lb hlam0 (y5D 9) (by rw [hyn.2.2.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ hunit (z 9) (hz 9)
    rw [hyn.2.2.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb10 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 10) Ψ (z 10) := by
    have h := radial_simple_lb hlam0 (y5D 10) (by rw [hyn.2.2.2.2.2.2.2.2.2]; linarith only [hlam1, hs2.1]) Ψ hunit (z 10) (hz 10)
    rw [hyn.2.2.2.2.2.2.2.2.2] at h; linarith only [h]
  rw [obj5D_expand] at hub
  have hE : a5D * (codeCost lam (e5 i) Ψ (z ⟨i.val, by omega⟩) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤
      lam * ((Real.sqrt 3 - 1) * p4_5D + 3 * (2 - Real.sqrt 2) * eta5D) +
      (1 / 2 : ℝ) * lam ^ 2 * (p4_5D + q5D + 3 * eta5D) := by
    have ha_nn : 0 ≤ a5D := by norm_num [a5D, tau5D]
    have hp4_nn : 0 ≤ p4_5D := by norm_num [p4_5D, tau5D]
    have hq_nn : 0 ≤ q5D := by norm_num [q5D, tau5D]
    have hp0_nn : 0 ≤ p0_5D := by norm_num [p0_5D, tau5D]
    have heta_nn : 0 ≤ eta5D := by norm_num [eta5D, tau5D]
    have m0 := mul_le_mul_of_nonneg_left hrb0 ha_nn
    have m1 := mul_le_mul_of_nonneg_left hrb1 ha_nn
    have m2 := mul_le_mul_of_nonneg_left hrb2 ha_nn
    have m3 := mul_le_mul_of_nonneg_left hrb3 ha_nn
    have m4 := mul_le_mul_of_nonneg_left hrb4 ha_nn
    have m5 := mul_le_mul_of_nonneg_left hrb5 hp4_nn
    have m6 := mul_le_mul_of_nonneg_left hrb6 hq_nn
    have m7 := mul_le_mul_of_nonneg_left hrb7 hp0_nn
    have m8 := mul_le_mul_of_nonneg_left hrb8 heta_nn
    have m9 := mul_le_mul_of_nonneg_left hrb9 heta_nn
    have m10 := mul_le_mul_of_nonneg_left hrb10 heta_nn
    have hrest_sum : p4_5D * (lam - (1 / 2 : ℝ) * lam ^ 2) + q5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) +
        eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) + eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) +
        eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) ≤
        p4_5D * codeCost lam (y5D 5) Ψ (z 5) + q5D * codeCost lam (y5D 6) Ψ (z 6) +
        p0_5D * codeCost lam (y5D 7) Ψ (z 7) + eta5D * codeCost lam (y5D 8) Ψ (z 8) +
        eta5D * codeCost lam (y5D 9) Ψ (z 9) + eta5D * codeCost lam (y5D 10) Ψ (z 10) := by
      linarith only [m5, m6, m7, m8, m9, m10]
    have h5axes : a5D * codeCost lam (y5D 0) Ψ (z 0) + a5D * codeCost lam (y5D 1) Ψ (z 1) +
        a5D * codeCost lam (y5D 2) Ψ (z 2) + a5D * codeCost lam (y5D 3) Ψ (z 3) +
        a5D * codeCost lam (y5D 4) Ψ (z 4) ≤
        5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
        lam * ((Real.sqrt 3 - 1) * p4_5D + 3 * (2 - Real.sqrt 2) * eta5D) +
        (1 / 2 : ℝ) * lam ^ 2 * (p4_5D + q5D + 3 * eta5D) := by
      linarith only [hub, hrest_sum]
    fin_cases i
    · change a5D * (codeCost lam (y5D 0) Ψ (z 0) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤ _
      linarith only [h5axes, m1, m2, m3, m4]
    · change a5D * (codeCost lam (y5D 1) Ψ (z 1) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤ _
      linarith only [h5axes, m0, m2, m3, m4]
    · change a5D * (codeCost lam (y5D 2) Ψ (z 2) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤ _
      linarith only [h5axes, m0, m1, m3, m4]
    · change a5D * (codeCost lam (y5D 3) Ψ (z 3) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤ _
      linarith only [h5axes, m0, m1, m2, m4]
    · change a5D * (codeCost lam (y5D 4) Ψ (z 4) - (lam - (1 / 2 : ℝ) * lam ^ 2)) ≤ _
      linarith only [h5axes, m0, m1, m2, m3]
  have hbound_num : (Real.sqrt 3 - 1) * p4_5D + 3 * (2 - Real.sqrt 2) * eta5D +
      (1 / 2 : ℝ) * lam * (p4_5D + q5D + 3 * eta5D) ≤ a5D * (17 / 10 * tau5D) := by
    simp only [a5D, p4_5D, q5D, eta5D, tau5D]
    linarith only [hlam1, hs3.2, hs2.1]
  have hha : 0 < a5D := by norm_num [a5D, tau5D]
  apply le_of_mul_le_mul_left _ hha
  linarith only [hE, mul_le_mul_of_nonneg_left hbound_num hlam0.le]

/-- Reindexing an objective by a permutation of columns preserves `codeCost` and `obj5D`. -/
lemma codeCost_perm (lam : ℝ) (y : Vec 5) (Ψ : Fin 6 → Vec 5) (z : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    codeCost lam y (Ψ ∘ σ) (z ∘ σ) = codeCost lam y Ψ z := by
  unfold codeCost
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun j => z j • Ψ j), Equiv.sum_comp σ z]

lemma obj5D_perm (lam : ℝ) (Ψ : Fin 6 → Vec 5) (z : Fin 11 → Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    obj5D lam (Ψ ∘ σ) (fun k => z k ∘ σ) = obj5D lam Ψ z := by
  unfold obj5D
  apply Finset.sum_congr rfl
  intro k _
  rw [codeCost_perm]

/-- Step A1: Coarse permutation extraction — five distinct columns lie within `3/1000` of $e_1..e_5$. -/
lemma fiveD_coarse_perm {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100000000)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (z : Fin 11 → Fin 6 → ℝ) (hz : ∀ k j, 0 ≤ z k j)
    (hub : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D)) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 5, ‖Ψ (σ i.castSucc) - e5 i‖ ≤ 3 / 1000 := by
  have heps : ∀ i : Fin 5, ∃ j : Fin 6, ‖Ψ j - e5 i‖ ≤ 3 / 1000 := by
    intro i
    have hcost := fiveD_axis_excess_bound hlam0 hlam1 Ψ hunit z hz hub i
    obtain ⟨j, hj⟩ := pos_lambda_axis_coarse hlam0 (by linarith)
      (by norm_num [tau5D]) (by norm_num [tau5D]) i Ψ hunit (z ⟨i.val, by omega⟩)
      (hz ⟨i.val, by omega⟩) hcost
    refine ⟨j, le_trans hj ?_⟩
    have hrt : 2 * Real.sqrt (17 / 10 * tau5D) ≤ 3 / 1000 := by
      have : Real.sqrt (17 / 10 * tau5D) ≤ 3 / 2000 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num [tau5D]
      linarith
    exact hrt
  choose f hf using heps
  have hinj : Function.Injective f := by
    intro i1 i2 heq
    by_contra hne
    have hdist : ‖e5 i1 - e5 i2‖ = Real.sqrt 2 := by
      have hsq : ‖e5 i1 - e5 i2‖ ^ 2 = Real.sqrt 2 ^ 2 := by
        rw [norm_sub_sq_real, e5_norm, e5_norm, e5_inner_e5, if_neg hne, sq_sqrt2]; norm_num
      nlinarith [norm_nonneg (e5 i1 - e5 i2), Real.sqrt_nonneg 2]
    have htri : ‖e5 i1 - e5 i2‖ ≤ ‖Ψ (f i1) - e5 i1‖ + ‖Ψ (f i2) - e5 i2‖ := by
      have : e5 i1 - e5 i2 = (Ψ (f i2) - e5 i2) - (Ψ (f i1) - e5 i1) := by rw [heq]; abel
      rw [this]; linarith [norm_sub_le (Ψ (f i2) - e5 i2) (Ψ (f i1) - e5 i1)]
    have := sqrt2_bounds
    linarith [hf i1, hf i2]
  -- Pick the unique remaining index j5 ∉ range f
  have hcard : (Finset.univ.image f).card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hrem_nonempty : (Finset.univ \ Finset.univ.image f).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ Finset.univ.image f := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have : 6 ≤ 5 := by
      calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
        _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ = 5 := hcard
    omega
  obtain ⟨j5, hj5_mem⟩ := hrem_nonempty
  have hj5_not : ∀ i : Fin 5, f i ≠ j5 := by
    intro i hi
    have : j5 ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    exact (Finset.mem_sdiff.mp hj5_mem).2 this
  let g : Fin 6 → Fin 6 := fun k =>
    if hk : k.val < 5 then f ⟨k.val, hk⟩ else j5
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp [g] at hab
    by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5
    · simp only [dif_pos ha, dif_pos hb] at hab
      have h : (⟨a.val, ha⟩ : Fin 5) = ⟨b.val, hb⟩ := hinj hab
      have hval : a.val = b.val := congrArg (fun x : Fin 5 => x.val) h
      exact Fin.ext hval
    · simp only [dif_pos ha, dif_neg hb] at hab
      exact absurd hab (hj5_not ⟨a.val, ha⟩)
    · simp only [dif_neg ha, dif_pos hb] at hab
      exact absurd hab.symm (hj5_not ⟨b.val, hb⟩)
    · ext; omega
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, ?_⟩
  intro i
  have hval : σ i.castSucc = f i := by
    change g i.castSucc = f i
    simp [g, i.isLt]
  rw [hval]
  exact hf i

/-- Helper: given a dual vector `h` with `‖h‖^2 ≤ 5` and `⟪h, Ψ j⟫ ≤ 1` for all `j`,
    the positive-$\lambda$ dual lower bound applies cleanly. -/
lemma dual_dot_bound_near_axis (h u : Vec 5) (i : Fin 5) {delta : ℝ}
    (hdist : ‖u - e5 i‖ ≤ delta) (hh : ‖h‖ ≤ Real.sqrt 5) :
    ⟪h, u⟫ ≤ h i + Real.sqrt 5 * delta := by
  have h1 : ⟪h, u⟫ = ⟪h, e5 i⟫ + ⟪h, u - e5 i⟫ := by rw [← inner_add_right]; simp
  rw [h1, inner_e5]
  have hcs := real_inner_le_norm h (u - e5 i)
  have hmul : ‖h‖ * ‖u - e5 i‖ ≤ Real.sqrt 5 * delta :=
    mul_le_mul hh hdist (norm_nonneg _) (Real.sqrt_nonneg 5)
  linarith

/-! Shared budget and dual certificates for the two training objectives. -/

private noncomputable def pointCost (lam : ℝ) (Ψ : Fin 6 → Vec 5)
    (z : Fin 11 → Fin 6 → ℝ) (i : Fin 11) := codeCost lam (y5D i) Ψ (z i)

/-- The six non-axis costs, in units of the smallest sample probability. -/
private def TailBudget (lam : ℝ) (c : Fin 11 → ℝ) : Prop :=
  90 * (c 5 + c 6) + 17 * c 7 + c 8 + c 9 + c 10 ≤
    lam * (90 * (Real.sqrt 3 + Real.sqrt 2) + 6)

private lemma tail_budget {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (unit : ∀ j, ‖Ψ j‖ = 1)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j)
    (hub : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D)) :
    TailBudget lam (pointCost lam Ψ z) := by
  have axis (i : Fin 5) : lam - (1 / 2 : ℝ) * lam ^ 2 ≤
      codeCost lam (y5D ⟨i.val, by omega⟩) Ψ (z ⟨i.val, by omega⟩) := by
    have hi : ‖y5D ⟨i.val, by omega⟩‖ = 1 := y5D_norm_single i
    have h := radial_simple_lb hl _ (by rw [hi]; linarith only [hu]) Ψ unit _ (hz ⟨i.val, by omega⟩)
    rw [hi, mul_one] at h
    exact h
  rw [obj5D_expand] at hub
  unfold TailBudget pointCost
  simp only [a5D, p4_5D, q5D, p0_5D, eta5D, tau5D] at hub
  have m0 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 0) Ψ (z 0) := axis 0
  have m1 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 1) Ψ (z 1) := axis 1
  have m2 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 2) Ψ (z 2) := axis 2
  have m3 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 3) Ψ (z 3) := axis 3
  have m4 : lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 4) Ψ (z 4) := axis 4
  linarith only [hub, m0, m1, m2, m3, m4]

private lemma point_nn {lam : ℝ} (hl : 0 < lam) (Ψ : Fin 6 → Vec 5)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j) (i : Fin 11) :
    0 ≤ pointCost lam Ψ z i :=
  add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg hl.le (Finset.sum_nonneg fun j _ => hz i j))

private lemma tail_bounds {lam : ℝ} (hl : 0 < lam) {c : Fin 11 → ℝ}
    (nn : ∀ i, 0 ≤ c i) (B : TailBudget lam c) :
    c 5 + c 6 ≤ 322 / 100 * lam ∧ c 7 ≤ 300 * lam ∧ c 8 ≤ 300 * lam ∧
      c 9 ≤ 300 * lam ∧ c 10 ≤ 300 * lam := by
  have h : 90 * (c 5 + c 6) + 17 * c 7 + c 8 + c 9 + c 10 ≤ 2898 / 10 * lam := by
    unfold TailBudget at B
    rw [mul_comm (2898 / 10 : ℝ)]
    exact B.trans (mul_le_mul_of_nonneg_left (by linarith only [sqrt2_bounds.2, sqrt3_bounds.2]) hl.le)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [h, hl, nn 5, nn 6, nn 7, nn 8, nn 9, nn 10]

private noncomputable def hA5 : Vec 5 := e5 0 + e5 1 + e5 2
private noncomputable def hB5 : Vec 5 := e5 3 + e5 4

private lemma hA5_inner (x : Vec 5) : ⟪hA5, x⟫ = x 0 + x 1 + x 2 := by
  simp only [hA5, inner_add_left, inner_e5_left]
private lemma hB5_inner (x : Vec 5) : ⟪hB5, x⟫ = x 3 + x 4 := by
  simp only [hB5, inner_add_left, inner_e5_left]
private lemma hA5_coord (i : Fin 5) : hA5 i ≤ 1 := by
  fin_cases i <;> simp [hA5, e5_apply]
private lemma hB5_coord (i : Fin 5) : hB5 i ≤ 1 := by
  fin_cases i <;> simp [hB5, e5_apply]
private lemma hA5_norm : ‖hA5‖ ^ 2 = 3 := by rw [norm_sq_vec5]; simp [hA5, e5_apply]; norm_num
private lemma hB5_norm : ‖hB5‖ ^ 2 = 2 := by rw [norm_sq_vec5]; simp [hB5, e5_apply]; norm_num
private lemma hA5_y : ⟪hA5, y5D 5⟫ = Real.sqrt 3 := by
  rw [hA5_inner]; simp [y5D, v5D, e5_apply]
  field_simp [ne_of_gt (show 0 < Real.sqrt 3 by positivity)]; linarith only [sq_sqrt3]
private lemma hB5_y : ⟪hB5, y5D 6⟫ = 2 := by rw [hB5_inner]; simp [y5D, e5_apply]; norm_num

/-- The last column may exceed the dual cap. Its actual coefficient pays the excess. -/
private lemma axis_dual {lam δ t : ℝ} (hl : 0 < lam)
    {Ψ : Fin 6 → Vec 5} (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ δ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hd : t + Real.sqrt 5 * δ ≤ 1)
    {z : Fin 6 → ℝ} (hz : ∀ j, 0 ≤ z j) (y h : Vec 5)
    (hc : ∀ i, h i ≤ 1) (hn : ‖h‖ ^ 2 ≤ 5) {E : ℝ}
    (last : z 5 * (t * ⟪h, Ψ 5⟫ - 1) ≤ E) :
    lam * (t * ⟪h, y⟫ - E) - 5 / 2 * lam ^ 2 ≤ codeCost lam y Ψ z := by
  let d := t • h
  have hd2 : ‖d‖ ^ 2 ≤ 5 := by
    rw [show d = t • h from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [ht, ht1] : t^2 ≤ 1)).trans hn
  have hd5 := (Real.le_sqrt (norm_nonneg d) (by norm_num : (0:ℝ) ≤ 5)).mpr hd2
  have dot : ⟪d, ∑ j, z j • Ψ j⟫ ≤ (∑ j, z j) + E := by
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (5 : Fin 6)),
        ← Finset.add_sum_erase _ (fun j => z j) (Finset.mem_univ (5 : Fin 6))]
    have rest : ∑ j ∈ Finset.univ.erase 5, ⟪d, z j • Ψ j⟫ ≤ ∑ j ∈ Finset.univ.erase 5, z j := by
      apply Finset.sum_le_sum; intro j hj
      have hj5 : j ≠ 5 := Finset.ne_of_mem_erase hj
      obtain ⟨i, rfl⟩ : ∃ i : Fin 5, j = i.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
      rw [real_inner_smul_right]
      apply mul_le_of_le_one_right (hz _)
      have dc : d i ≤ t := mul_le_of_le_one_right ht (hc i)
      exact (dual_dot_bound_near_axis d _ i (pin i) hd5).trans ((add_le_add_left dc _).trans hd)
    rw [real_inner_smul_right, show d = t • h from rfl, real_inner_smul_left]
    dsimp only [d] at rest
    linarith only [rest, last]
  let r := y - ∑ j, z j • Ψ j
  have sq := sq_nonneg ‖r - lam • d‖
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hl, mul_pow,
    real_inner_smul_right, real_inner_comm, show ⟪d, r⟫ = t * ⟪h, y⟫ - ⟪d, ∑ j, z j • Ψ j⟫ by
      rw [show r = y - ∑ j, z j • Ψ j from rfl, inner_sub_right, show d = t • h from rfl, real_inner_smul_left]] at sq
  change _ ≤ (1 / 2 : ℝ) * ‖r‖^2 + lam * ∑ j, z j
  linarith only [sq, mul_le_mul_of_nonneg_left hd2 (sq_nonneg lam), mul_le_mul_of_nonneg_left dot hl.le]

private lemma cap_free {u t z : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hz : 0 ≤ z)
    (hu : u ≤ 1) : z * (t * u - 1) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hz (sub_nonpos.mpr ((mul_le_of_le_one_right ht hu).trans ht1))

private lemma dual_coarse {lam : ℝ} (hl : 0 < lam) {Ψ : Fin 6 → Vec 5}
    (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 3 / 1000)
    {z : Fin 6 → ℝ} (hz : ∀ j, 0 ≤ z j) (y h : Vec 5)
    (hc : ∀ i, h i ≤ 1) (hn : ‖h‖ ^ 2 ≤ 5) (hu : ⟪h, Ψ 5⟫ ≤ 1) :
    lam * (99 / 100 * ⟪h, y⟫) - 5 / 2 * lam ^ 2 ≤ codeCost lam y Ψ z := by
  have b := axis_dual (t := 99 / 100) hl pin (by norm_num) (by norm_num)
    (by linarith only [sqrt5_bounds.2]) hz y h hc hn (cap_free (by norm_num) (by norm_num) (hz 5) hu)
  rwa [sub_zero] at b

private lemma dual_fine {lam : ℝ} (hl : 0 < lam) {Ψ : Fin 6 → Vec 5}
    (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 6 → ℝ} (hz : ∀ j, 0 ≤ z j) (y h : Vec 5)
    (hc : ∀ i, h i ≤ 1) (hn : ‖h‖ ^ 2 ≤ 5) (hu : ⟪h, Ψ 5⟫ ≤ 1 ∨ z 5 = 0) :
    lam * (99993 / 100000 * ⟪h, y⟫) - 5 / 2 * lam ^ 2 ≤ codeCost lam y Ψ z := by
  have b := axis_dual (t := 99993 / 100000) (E := 0) hl pin (by norm_num) (by norm_num)
    (by unfold tau5D; linarith only [sqrt5_bounds.2]) hz y h hc hn (by
      rcases hu with hc | he
      · exact cap_free (by norm_num) (by norm_num) (hz 5) hc
      · rw [he, zero_mul])
  rwa [sub_zero] at b

/-- Cauchy–Schwarz on the plane perpendicular to coordinate i. -/
private lemma off_axis (h u : Vec 5) (i : Fin 5) (unit : ‖u‖ = 1) (hi : 9/10 < u i) :
    (⟪h, u⟫ - h i * u i)^2 ≤ (‖h‖^2 - (h i)^2) * (19 / 100) := by
  have orth (v : Vec 5) : ‖v - (v i) • e5 i‖^2 = ‖v‖^2 - (v i)^2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e5_norm, mul_one, sq_abs,
      real_inner_smul_right, inner_e5]; ring
  have hh : ⟪h - (h i) • e5 i, u - (u i) • e5 i⟫ = ⟪h, u⟫ - h i * u i := by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_e5, inner_e5_left, e5_inner_e5, if_pos rfl]
    ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (h - h i • e5 i) (u - u i • e5 i)) 2
  rw [sq_abs, hh, mul_pow, orth u, unit, orth h] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hi]) (by rw [← orth]; exact sq_nonneg _))

private lemma clip_axis (h u : Vec 5) (i : Fin 5) (unit : ‖u‖ = 1)
    (hc : ∀ j, h j ≤ 1) (hi : h i = 1) (hn : ‖h‖ ^ 2 ≤ 3)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ha : ⟪h, u⟫ - u i ≤ r) :
    (∀ j, (h - r • e5 i) j ≤ 1) ∧ ‖h - r • e5 i‖^2 ≤ 5 ∧ ⟪h - r • e5 i, u⟫ ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e5_apply]
    split_ifs <;> linarith only [hc j, hr]
  · rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, e5_norm, mul_one, sq_abs,
      real_inner_smul_right, inner_e5, hi]
    nlinarith only [hr, hr1, hn]
  · rw [inner_sub_left, real_inner_smul_left, inner_e5_left]
    have ub := real_inner_le_norm (e5 i) u
    rw [inner_e5_left, unit, e5_norm, one_mul] at ub
    linarith only [ha, mul_le_mul_of_nonneg_left ub (sub_nonneg.mpr hr1)]

private lemma axis_exclusion {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (unit : ∀ j, ‖Ψ j‖ = 1)
    (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 3 / 1000)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j)
    (B : TailBudget lam (pointCost lam Ψ z)) (i : Fin 5) : (Ψ 5) i ≤ 9 / 10 := by
  by_contra! hi
  have U := (tail_bounds hl (point_nn hl Ψ hz) B).1
  unfold pointCost at U
  have a := off_axis hA5 (Ψ 5) i (unit 5) hi
  have b := off_axis hB5 (Ψ 5) i (unit 5) hi
  rw [hA5_norm] at a; rw [hB5_norm] at b
  have which : (hA5 i = 1 ∧ hB5 i = 0) ∨ (hA5 i = 0 ∧ hB5 i = 1) := by
    fin_cases i <;> simp [hA5, hB5, e5_apply]
  have hsmall := mul_le_mul_of_nonneg_left hu hl.le
  rcases which with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, one_mul] at a; rw [hb, zero_mul, sub_zero] at b
    obtain ⟨xc, xn, xu⟩ := clip_axis hA5 _ i (unit 5) hA5_coord ha hA5_norm.le
      (r := 65/100) (by norm_num) (by norm_num) (by nlinarith only [a])
    have da := dual_coarse hl pin (hz 5) (y5D 5) _ xc xn xu
    have db := dual_coarse hl pin (hz 6) (y5D 6) hB5 hB5_coord (by rw [hB5_norm]; norm_num)
      (by nlinarith only [b])
    rw [hB5_y] at db
    rw [inner_sub_left, hA5_y, real_inner_smul_left, inner_e5_left,
      show y5D 5 i = 1 / Real.sqrt 3 by
        change ((1 / Real.sqrt 3) • hA5) i = _
        rw [PiLp.smul_apply, smul_eq_mul, ha, mul_one]] at da
    have inv : 1 / Real.sqrt 3 ≤ 58 / 100 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [sqrt3_bounds.1]
    linarith only [U, da, db, hsmall, hl, mul_le_mul_of_nonneg_left inv hl.le,
      mul_lt_mul_of_pos_left sqrt3_bounds.1 hl]
  · rw [ha, zero_mul, sub_zero] at a; rw [hb, one_mul] at b
    obtain ⟨xc, xn, xu⟩ := clip_axis hB5 _ i (unit 5) hB5_coord hb
      (by rw [hB5_norm]; norm_num) (r := 45/100) (by norm_num) (by norm_num) (by nlinarith only [b])
    have da := dual_coarse hl pin (hz 5) (y5D 5) hA5 hA5_coord (by rw [hA5_norm]; norm_num)
      (by nlinarith only [a])
    have db := dual_coarse hl pin (hz 6) (y5D 6) _ xc xn xu
    rw [hA5_y] at da
    rw [inner_sub_left, hB5_y, real_inner_smul_left, inner_e5_left, show y5D 6 i = 1 from hb] at db
    linarith only [U, da, db, hl, hsmall, mul_lt_mul_of_pos_left sqrt3_bounds.1 hl]
/-- Step A (Complete Axis Pinning): for EVERY unit-column `Ψ` achieving at most the
    $\Psi_{\mathrm{merge}}$ upper bound at `0 < lam ≤ 10⁻⁸`, after column permutation,
    ALL five axis atoms satisfy `‖Ψ' i - e5 i‖ ≤ 30 * tau5D` AND `max_{i<5} (Ψ' 5) i ≤ 9/10`. -/
theorem fiveD_stepA_axis_pin {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100000000)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (z : Fin 11 → Fin 6 → ℝ) (hz : ∀ k j, 0 ≤ z k j)
    (hub : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D)) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 5, ‖Ψ (σ i.castSucc) - e5 i‖ ≤ 30 * tau5D) ∧
      (∀ i : Fin 5, (Ψ (σ 5)) i ≤ 9 / 10) := by
  obtain ⟨σ, hcoarse⟩ := fiveD_coarse_perm hlam0 hlam1 Ψ hunit z hz hub
  refine ⟨σ, ?_⟩
  set Ψ' : Fin 6 → Vec 5 := Ψ ∘ σ
  set z' : Fin 11 → Fin 6 → ℝ := fun k => z k ∘ σ
  have hunit' : ∀ j, ‖Ψ' j‖ = 1 := fun j => hunit (σ j)
  have hz' : ∀ k j, 0 ≤ z' k j := fun k j => hz k (σ j)
  have hub' : obj5D lam Ψ' z' ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D) := by
    rwa [obj5D_perm]
  have hcoarse' : ∀ i : Fin 5, ‖Ψ' i.castSucc - e5 i‖ ≤ 3 / 1000 := hcoarse
  have hother_axes : ∀ (i i' : Fin 5), i ≠ i' → (Ψ' i'.castSucc) i ≤ 9 / 10 := by
    intro i i' hne
    have hcs : |(Ψ' i'.castSucc) i| ≤ ‖Ψ' i'.castSucc - e5 i'‖ := by
      have : (Ψ' i'.castSucc - e5 i') i = (Ψ' i'.castSucc) i := by
        simp [e5_apply, hne]
      rw [← this]
      exact PiLp.norm_apply_le (Ψ' i'.castSucc - e5 i') i
    linarith [(abs_le.mp hcs).2, hcoarse' i']
  -- Helper: if (Ψ' 5) i ≤ 9/10 then axis i is rigidly pinned to 30 * tau5D
  have hrigid_of_le : ∀ i : Fin 5, (Ψ' 5) i ≤ 9 / 10 → ‖Ψ' i.castSucc - e5 i‖ ≤ 30 * tau5D := by
    intro i hle
    have hcost := fiveD_axis_excess_bound hlam0 hlam1 Ψ' hunit' z' hz' hub' i
    have hother : ∀ j : Fin 6, j ≠ i.castSucc → (Ψ' j) i ≤ 9 / 10 := by
      intro j hj
      by_cases h5 : j = 5
      · rw [h5]; exact hle
      · have hj5 : j.val < 5 := by omega
        have hj_eq : j = (⟨j.val, hj5⟩ : Fin 5).castSucc := by ext; rfl
        have hne : i ≠ ⟨j.val, hj5⟩ := by
          intro heq; apply hj; rw [hj_eq, ← heq]
        rw [hj_eq]; exact hother_axes i ⟨j.val, hj5⟩ hne
    have h17 := pos_lambda_axis_rigid hlam0 (by norm_num [tau5D]; linarith)
      (by norm_num [tau5D]) i i.castSucc Ψ' hunit' hother (z' ⟨i.val, by omega⟩)
      (hz' ⟨i.val, by omega⟩) hcost
    exact h17.trans (by norm_num [tau5D])
  have hu6_le := axis_exclusion hlam0 hlam1 hunit' hcoarse' hz' (tail_budget hlam0 hlam1 hunit' hz' hub')
  exact ⟨fun i => hrigid_of_le i (hu6_le i), hu6_le⟩

/-- Universal dual lower bounds on `v4` and `e4 + e5` given all 5 axes pinned within `30 * tau5D`. -/
lemma fiveD_universal_dual_bounds {lam : ℝ} (hlam0 : 0 < lam)
    (Ψ' : Fin 6 → Vec 5) (_hunit' : ∀ j, ‖Ψ' j‖ = 1)
    (hpin : ∀ i : Fin 5, ‖Ψ' i.castSucc - e5 i‖ ≤ 30 * tau5D)
    (z5 z6 : Fin 6 → ℝ) (hz5 : ∀ j, 0 ≤ z5 j) (hz6 : ∀ j, 0 ≤ z6 j) :
    let r0 : ℝ := Real.sqrt ((Ψ' 5) 0 ^ 2 + (Ψ' 5) 1 ^ 2 + (Ψ' 5) 2 ^ 2)
    let r1 : ℝ := Real.sqrt ((Ψ' 5) 3 ^ 2 + (Ψ' 5) 4 ^ 2)
    let θ : ℝ := 1 / (1 + 7 / 100000)
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → α * Real.sqrt 3 * r0 - r1 ≤ 1 →
      lam * (θ * (Real.sqrt 3 * α)) - (5 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 5) Ψ' z5) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 → β * Real.sqrt 2 * r1 - r0 ≤ 1 →
      lam * (θ * (2 * β)) - (5 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 6) Ψ' z6) := by
  intro r0 r1 θ
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hs5 := sqrt5_bounds
  have hθ_pos : 0 < θ := by norm_num [θ]
  have hθ_le1 : θ ≤ 1 := by norm_num [θ]
  have hθ_rig : θ + Real.sqrt 5 * (30 * tau5D) ≤ 1 := by
    simp only [θ, tau5D]; ring_nf; linarith only [hs5.2]
  let sgn : Fin 5 → ℝ := fun k => if 0 ≤ (Ψ' 5) k then 1 else -1
  have hsgn_sq : ∀ k, sgn k ^ 2 = 1 := by intro k; dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ k, sgn k * (Ψ' 5) k = |(Ψ' 5) k| := by
    intro k; dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hsgn_le1 : ∀ k, -sgn k ≤ 1 := by intro k; dsimp [sgn]; split_ifs <;> norm_num
  have hr0_cs : (Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2 ≤ Real.sqrt 3 * r0 := by
    have h1 : ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) ^ 2 ≤ 3 * ((Ψ' 5) 0 ^ 2 + (Ψ' 5) 1 ^ 2 + (Ψ' 5) 2 ^ 2) := by
      nlinarith only [sq_nonneg ((Ψ' 5) 0 - (Ψ' 5) 1), sq_nonneg ((Ψ' 5) 1 - (Ψ' 5) 2), sq_nonneg ((Ψ' 5) 0 - (Ψ' 5) 2)]
    have h2 : (Real.sqrt 3 * r0) ^ 2 = 3 * ((Ψ' 5) 0 ^ 2 + (Ψ' 5) 1 ^ 2 + (Ψ' 5) 2 ^ 2) := by
      rw [mul_pow, sq_sqrt3, Real.sq_sqrt (by positivity)]
    have h3 : ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) ^ 2 ≤ (Real.sqrt 3 * r0) ^ 2 := by linarith only [h1, h2]
    have h4 := (abs_le.mp (sq_le_sq.mp h3)).2
    rwa [abs_of_nonneg (by positivity)] at h4
  have hr1_cs : (Ψ' 5) 3 + (Ψ' 5) 4 ≤ Real.sqrt 2 * r1 := by
    have h1 : ((Ψ' 5) 3 + (Ψ' 5) 4) ^ 2 ≤ 2 * ((Ψ' 5) 3 ^ 2 + (Ψ' 5) 4 ^ 2) := by
      nlinarith only [sq_nonneg ((Ψ' 5) 3 - (Ψ' 5) 4)]
    have h2 : (Real.sqrt 2 * r1) ^ 2 = 2 * ((Ψ' 5) 3 ^ 2 + (Ψ' 5) 4 ^ 2) := by
      rw [mul_pow, sq_sqrt2, Real.sq_sqrt (by positivity)]
    have h3 : ((Ψ' 5) 3 + (Ψ' 5) 4) ^ 2 ≤ (Real.sqrt 2 * r1) ^ 2 := by linarith only [h1, h2]
    have h4 := (abs_le.mp (sq_le_sq.mp h3)).2
    rwa [abs_of_nonneg (by positivity)] at h4
  have hr0_l1 : r0 ≤ |(Ψ' 5) 0| + |(Ψ' 5) 1| + |(Ψ' 5) 2| := by
    have hsq : r0 ^ 2 ≤ (|(Ψ' 5) 0| + |(Ψ' 5) 1| + |(Ψ' 5) 2|) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [sq_abs ((Ψ' 5) 0), sq_abs ((Ψ' 5) 1), sq_abs ((Ψ' 5) 2),
        abs_nonneg ((Ψ' 5) 0), abs_nonneg ((Ψ' 5) 1), abs_nonneg ((Ψ' 5) 2)]
    have h4 := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)] at h4
  have hr1_l1 : r1 ≤ |(Ψ' 5) 3| + |(Ψ' 5) 4| := by
    have hsq : r1 ^ 2 ≤ (|(Ψ' 5) 3| + |(Ψ' 5) 4|) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [sq_abs ((Ψ' 5) 3), sq_abs ((Ψ' 5) 4),
        abs_nonneg ((Ψ' 5) 3), abs_nonneg ((Ψ' 5) 4)]
    have h4 := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)] at h4
  constructor
  · intro α hα0 hα1 hα_cond
    let h : Vec 5 := θ • (α • e5 0 + α • e5 1 + α • e5 2 + (-sgn 3) • e5 3 + (-sgn 4) • e5 4)
    have hh_sq : ‖h‖ ^ 2 ≤ 5 := by
      rw [norm_sq_vec5]
      simp only [h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e5_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_one, mul_zero]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith only [hθ_pos, hθ_le1]
      have hexp : (θ * α) ^ 2 + (θ * α) ^ 2 + (θ * α) ^ 2 + (θ * -sgn 3) ^ 2 + (θ * -sgn 4) ^ 2 =
          θ ^ 2 * (3 * α ^ 2 + sgn 3 ^ 2 + sgn 4 ^ 2) := by ring
      rw [hexp, hsgn_sq 3, hsgn_sq 4]
      nlinarith only [hα2, hθ2, sq_nonneg θ]
    have hh_s5 : ‖h‖ ≤ Real.sqrt 5 := by rw [Real.le_sqrt (norm_nonneg _) (by norm_num)]; exact hh_sq
    have hdual : ∀ j : Fin 6, ⟪h, Ψ' j⟫ ≤ 1 := by
      intro j
      by_cases hj5 : j = 5
      · rw [hj5, inner_vec5]
        simp only [h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e5_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_one, mul_zero]
        have h3 := hsgn_mul 3; have h4 := hsgn_mul 4
        have hprod : α * ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) ≤ α * (Real.sqrt 3 * r0) :=
          mul_le_mul_of_nonneg_left hr0_cs hα0
        have hsum_le : θ * (α * ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) - (|(Ψ' 5) 3| + |(Ψ' 5) 4|)) ≤ 1 := by
          have : α * ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) - (|(Ψ' 5) 3| + |(Ψ' 5) 4|) ≤ 1 := by
            linarith only [hprod, hr1_l1, hα_cond]
          nlinarith only [this, hθ_pos, hθ_le1]
        calc _ = θ * (α * ((Ψ' 5) 0 + (Ψ' 5) 1 + (Ψ' 5) 2) - (sgn 3 * (Ψ' 5) 3 + sgn 4 * (Ψ' 5) 4)) := by ring
          _ ≤ 1 := by rw [h3, h4]; exact hsum_le
      · have hjlt : j.val < 5 := by omega
        obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = k.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
        have hdb := dual_dot_bound_near_axis h (Ψ' k.castSucc) k (hpin k) hh_s5
        have hval : h k ≤ θ := by
          fin_cases k <;> (simp [h, e5_apply]; nlinarith only [hα1, hsgn_le1 3, hsgn_le1 4, hθ_pos])
        nlinarith only [hdb, hval, hθ_rig]
    have hd := pos_lambda_dual_bound (le_of_lt hlam0) (y5D 5) h Ψ' z5 hz5 hdual
    have hdot : ⟪h, y5D 5⟫ = θ * (Real.sqrt 3 * α) := by
      rw [inner_vec5]; simp [h, y5D, v5D, e5_apply]
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (by linarith only [hs3.1])
      field_simp [h3ne]; ring_nf; rw [sq_sqrt3]
    rw [hdot] at hd
    nlinarith only [hd, hh_sq, sq_nonneg lam]
  · intro β hβ0 hβ1 hβ_cond
    let h : Vec 5 := θ • ((-sgn 0) • e5 0 + (-sgn 1) • e5 1 + (-sgn 2) • e5 2 + β • e5 3 + β • e5 4)
    have hh_sq : ‖h‖ ^ 2 ≤ 5 := by
      rw [norm_sq_vec5]
      simp only [h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e5_apply,
        Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_one, mul_zero]
      have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
      have hθ2 : θ ^ 2 ≤ 1 := by nlinarith only [hθ_pos, hθ_le1]
      have hexp : (θ * -sgn 0) ^ 2 + (θ * -sgn 1) ^ 2 + (θ * -sgn 2) ^ 2 + (θ * β) ^ 2 + (θ * β) ^ 2 =
          θ ^ 2 * (sgn 0 ^ 2 + sgn 1 ^ 2 + sgn 2 ^ 2 + 2 * β ^ 2) := by ring
      rw [hexp, hsgn_sq 0, hsgn_sq 1, hsgn_sq 2]
      nlinarith only [hβ2, hθ2, sq_nonneg θ]
    have hh_s5 : ‖h‖ ≤ Real.sqrt 5 := by rw [Real.le_sqrt (norm_nonneg _) (by norm_num)]; exact hh_sq
    have hdual : ∀ j : Fin 6, ⟪h, Ψ' j⟫ ≤ 1 := by
      intro j
      by_cases hj5 : j = 5
      · rw [hj5, inner_vec5]
        simp only [h, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, e5_apply, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add, mul_one, mul_zero]
        have h0 := hsgn_mul 0; have h1 := hsgn_mul 1; have h2 := hsgn_mul 2
        have hprod : β * ((Ψ' 5) 3 + (Ψ' 5) 4) ≤ β * (Real.sqrt 2 * r1) :=
          mul_le_mul_of_nonneg_left hr1_cs hβ0
        have hsum_le : θ * (β * ((Ψ' 5) 3 + (Ψ' 5) 4) - (|(Ψ' 5) 0| + |(Ψ' 5) 1| + |(Ψ' 5) 2|)) ≤ 1 := by
          have : β * ((Ψ' 5) 3 + (Ψ' 5) 4) - (|(Ψ' 5) 0| + |(Ψ' 5) 1| + |(Ψ' 5) 2|) ≤ 1 := by
            linarith only [hprod, hr0_l1, hβ_cond]
          nlinarith only [this, hθ_pos, hθ_le1]
        calc _ = θ * (β * ((Ψ' 5) 3 + (Ψ' 5) 4) - (sgn 0 * (Ψ' 5) 0 + sgn 1 * (Ψ' 5) 1 + sgn 2 * (Ψ' 5) 2)) := by ring
          _ ≤ 1 := by rw [h0, h1, h2]; exact hsum_le
      · have hjlt : j.val < 5 := by omega
        obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = k.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
        have hdb := dual_dot_bound_near_axis h (Ψ' k.castSucc) k (hpin k) hh_s5
        have hval : h k ≤ θ := by
          fin_cases k <;> (simp [h, e5_apply]; nlinarith only [hβ1, hsgn_le1 0, hsgn_le1 1, hsgn_le1 2, hθ_pos])
        nlinarith only [hdb, hval, hθ_rig]
    have hd := pos_lambda_dual_bound (le_of_lt hlam0) (y5D 6) h Ψ' z6 hz6 hdual
    have hdot : ⟪h, y5D 6⟫ = θ * (2 * β) := by
      rw [inner_vec5]; simp [h, y5D, e5_apply]; ring
    rw [hdot] at hd
    nlinarith only [hd, hh_sq, sq_nonneg lam]

/-- Distance from any true feature `v5D k` to any two-feature span `span(v5D i, v5D i')`
    with `k ≠ i` and `k ≠ i'` is at least `1 / √3 > 57 / 100`. -/
lemma fiveD_feature_plane_dist (k i i' : Fin 6) (hki : k ≠ i) (hki' : k ≠ i')
    (α β : ℝ) : (57 / 100 : ℝ) ≤ ‖v5D k - α • v5D i - β • v5D i'‖ := by
  have hcoord : ∀ (m : Fin 5) (u : Vec 5), (u m) ^ 2 ≤ ‖u‖ ^ 2 := by
    intro m u; exact sub_nonneg.mp (perp_sq_nonneg m u)

  have hpair : ∀ (m1 m2 : Fin 5) (hm : m1 ≠ m2) (u : Vec 5), (u m1) ^ 2 + (u m2) ^ 2 ≤ ‖u‖ ^ 2 := by
    intro m1 m2 hm u
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({m1, m2} : Finset (Fin 5))) (f := fun j => (u j)^2)
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hm, Fin.sum_univ_five] at h
    rwa [norm_sq_vec5]

  have hinv : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, sq_sqrt3]
  have htwo : ∀ t : ℝ, (1 / 3 : ℝ) ≤ (1 - t) ^ 2 + (-t) ^ 2 := fun t => by nlinarith only [sq_nonneg (2 * t - 1)]
  have hzero3 : ∀ (j : Fin 6), j ≠ 4 → (v5D j) 3 = 0 := by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | simp [v5D, e5_apply]
  have hzero4 : ∀ (j : Fin 6), j ≠ 5 → (v5D j) 4 = 0 := by
    intro j hj; fin_cases j <;> first | exact absurd rfl hj | simp [v5D, e5_apply]
  have hzero0 : ∀ (j : Fin 6), j ≠ 0 → j ≠ 3 → (v5D j) 0 = 0 := by
    intro j h0 h3; fin_cases j <;> first | exact absurd rfl h0 | exact absurd rfl h3 | simp [v5D, e5_apply]
  have hzero1 : ∀ (j : Fin 6), j ≠ 1 → j ≠ 3 → (v5D j) 1 = 0 := by
    intro j h1 h3; fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h3 | simp [v5D, e5_apply]
  have hzero2 : ∀ (j : Fin 6), j ≠ 2 → j ≠ 3 → (v5D j) 2 = 0 := by
    intro j h2 h3; fin_cases j <;> first | exact absurd rfl h2 | exact absurd rfl h3 | simp [v5D, e5_apply]
  have hsq_ge : (1 / 3 : ℝ) ≤ ‖v5D k - α • v5D i - β • v5D i'‖ ^ 2 := by
    set u := v5D k - α • v5D i - β • v5D i'
    have hcase012 : ∀ (m0 : Fin 5) (k0 : Fin 6),
        (v5D k0) m0 = 1 → (∀ j : Fin 6, j ≠ k0 → j ≠ 3 → (v5D j) m0 = 0) →
        (v5D 3) m0 = 1 / Real.sqrt 3 →
        (∃ m1 : Fin 5, m1 ≠ m0 ∧ (v5D k0) m1 = 0 ∧ (v5D 3) m1 = 1 / Real.sqrt 3 ∧ (i' ≠ 3 → (v5D i') m1 = 0)) →
        (∃ m2 : Fin 5, m2 ≠ m0 ∧ (v5D k0) m2 = 0 ∧ (v5D 3) m2 = 1 / Real.sqrt 3 ∧ (i ≠ 3 → (v5D i) m2 = 0)) →
        k = k0 → (1 / 3 : ℝ) ≤ ‖u‖ ^ 2 := by
      intro m0 k0 hvk0 hzm0 hv30 hm1 hm2 hk0
      subst hk0
      by_cases hi3 : i = 3
      · obtain ⟨m1, hm1_ne, hkm1, hv31, hi'1⟩ := hm1
        by_cases hi'3 : i' = 3
        · have hu0 : u m0 = 1 - (α + β) * (1 / Real.sqrt 3) := by
            simp [u, hi3, hi'3, hvk0, hv30]; ring
          have hu1 : u m1 = -((α + β) * (1 / Real.sqrt 3)) := by
            simp [u, hi3, hi'3, hkm1, hv31]; ring
          have hp := hpair m0 m1 hm1_ne.symm u
          rw [hu0, hu1] at hp
          exact (htwo ((α + β) * (1 / Real.sqrt 3))).trans hp
        · have hu0 : u m0 = 1 - α * (1 / Real.sqrt 3) := by
            simp [u, hi3, hvk0, hv30, hzm0 i' hki'.symm hi'3]
          have hu1 : u m1 = -(α * (1 / Real.sqrt 3)) := by
            simp [u, hi3, hkm1, hv31, hi'1 hi'3]
          have hp := hpair m0 m1 hm1_ne.symm u
          rw [hu0, hu1] at hp
          exact (htwo (α * (1 / Real.sqrt 3))).trans hp
      · by_cases hi'3 : i' = 3
        · obtain ⟨m2, hm2_ne, hkm2, hv32, hi2⟩ := hm2
          have hu0 : u m0 = 1 - β * (1 / Real.sqrt 3) := by
            simp [u, hi'3, hvk0, hv30, hzm0 i hki.symm hi3]
          have hu2 : u m2 = -(β * (1 / Real.sqrt 3)) := by
            simp [u, hi'3, hkm2, hv32, hi2 hi3]
          have hp := hpair m0 m2 hm2_ne.symm u
          rw [hu0, hu2] at hp
          exact (htwo (β * (1 / Real.sqrt 3))).trans hp
        · have hu0 : u m0 = 1 := by
            simp [u, hvk0, hzm0 i hki.symm hi3, hzm0 i' hki'.symm hi'3]
          nlinarith only [hcoord m0 u, hu0]
    fin_cases k
    · exact hcase012 0 0 (by simp [v5D, e5_apply]) hzero0 (by simp [v5D, e5_apply])
        (by by_cases h : i' = 1
            · exact ⟨2, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨1, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero1 i' h h3⟩)
        (by by_cases h : i = 1
            · exact ⟨2, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨1, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero1 i h h3⟩) rfl
    · exact hcase012 1 1 (by simp [v5D, e5_apply]) hzero1 (by simp [v5D, e5_apply])
        (by by_cases h : i' = 0
            · exact ⟨2, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨0, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero0 i' h h3⟩)
        (by by_cases h : i = 0
            · exact ⟨2, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨0, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero0 i h h3⟩) rfl
    · exact hcase012 2 2 (by simp [v5D, e5_apply]) hzero2 (by simp [v5D, e5_apply])
        (by by_cases h : i' = 0
            · exact ⟨1, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨0, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero0 i' h h3⟩)
        (by by_cases h : i = 0
            · exact ⟨1, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun _ => by rw [h]; simp [v5D, e5_apply]⟩
            · exact ⟨0, by decide, by simp [v5D, e5_apply], by simp [v5D, e5_apply], fun h3 => hzero0 i h h3⟩) rfl
    · have hv30 : (v5D 3) 0 = 1 / Real.sqrt 3 := by simp [v5D, e5_apply]
      have hv31 : (v5D 3) 1 = 1 / Real.sqrt 3 := by simp [v5D, e5_apply]
      have hv32 : (v5D 3) 2 = 1 / Real.sqrt 3 := by simp [v5D, e5_apply]
      by_cases h0 : i ≠ 0 ∧ i' ≠ 0
      · have hu0 : u 0 = 1 / Real.sqrt 3 := by
          change (v5D 3) 0 - α * (v5D i) 0 - β * (v5D i') 0 = 1 / Real.sqrt 3
          rw [hv30, hzero0 i h0.1 hki.symm, hzero0 i' h0.2 hki'.symm]; ring
        calc (1 / 3 : ℝ) = (1 / Real.sqrt 3) ^ 2 := hinv.symm
          _ = (u 0) ^ 2 := by rw [hu0]
          _ ≤ ‖u‖ ^ 2 := hcoord 0 u
      · by_cases h1 : i ≠ 1 ∧ i' ≠ 1
        · have hu1 : u 1 = 1 / Real.sqrt 3 := by
            change (v5D 3) 1 - α * (v5D i) 1 - β * (v5D i') 1 = 1 / Real.sqrt 3
            rw [hv31, hzero1 i h1.1 hki.symm, hzero1 i' h1.2 hki'.symm]; ring
          calc (1 / 3 : ℝ) = (1 / Real.sqrt 3) ^ 2 := hinv.symm
            _ = (u 1) ^ 2 := by rw [hu1]
            _ ≤ ‖u‖ ^ 2 := hcoord 1 u
        · have h2 : i ≠ 2 ∧ i' ≠ 2 := by
            omega
          have hu2 : u 2 = 1 / Real.sqrt 3 := by
            change (v5D 3) 2 - α * (v5D i) 2 - β * (v5D i') 2 = 1 / Real.sqrt 3
            rw [hv32, hzero2 i h2.1 hki.symm, hzero2 i' h2.2 hki'.symm]; ring
          calc (1 / 3 : ℝ) = (1 / Real.sqrt 3) ^ 2 := hinv.symm
            _ = (u 2) ^ 2 := by rw [hu2]
            _ ≤ ‖u‖ ^ 2 := hcoord 2 u
    · have h3 : u 3 = 1 := by
        change (v5D 4) 3 - α * (v5D i) 3 - β * (v5D i') 3 = 1
        have hv43 : (v5D 4) 3 = 1 := by simp [v5D, e5_apply]
        rw [hv43, hzero3 i hki.symm, hzero3 i' hki'.symm]; ring
      nlinarith only [hcoord 3 u, h3]
    · have h4 : u 4 = 1 := by
        change (v5D 5) 4 - α * (v5D i) 4 - β * (v5D i') 4 = 1
        have hv54 : (v5D 5) 4 = 1 := by simp [v5D, e5_apply]
        rw [hv54, hzero4 i hki.symm, hzero4 i' hki'.symm]; ring
      nlinarith only [hcoord 4 u, h4]
  have h57 : (57 / 100 : ℝ) ^ 2 ≤ 1 / 3 := by norm_num
  have hsq : (57 / 100 : ℝ) ^ 2 ≤ ‖v5D k - α • v5D i - β • v5D i'‖ ^ 2 := le_trans h57 hsq_ge
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by norm_num), abs_of_nonneg (norm_nonneg _)] at habs

/-- Step B (Exact-Coding Merge Exclusion): for EVERY `0 < lam ≤ 10⁻⁸`, any unit-column `Ψ`
    and nonnegative code table `z` achieving at most the `Φ` upper bound (in particular,
    every `Ψ ∈ M_{F_lam}`) pins five atoms within `30 * tau5D` of `e1..e5` and the sixth
    within `22 / 100` of `v4`, and contains NO `(1/10, 1/5)`-merge of any pair of features. -/
theorem fiveD_stepB_exact_no_merge {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100000000)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (z : Fin 11 → Fin 6 → ℝ) (hz : ∀ k j, 0 ≤ z k j)
    (hub_phi : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (p4_5D + 2 * q5D + 6 * eta5D)) :
    (∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 5, ‖Ψ (σ i.castSucc) - e5 i‖ ≤ 30 * tau5D) ∧
      ‖Ψ (σ 5) - v5D 3‖ ≤ 22 / 100) ∧
    (∀ (k i i' : Fin 6), i ≠ i' → ∀ (α β : ℝ),
      1 / 5 ≤ α → 1 / 5 ≤ β →
      ⟪Ψ k, v5D i⟫ ≤ 4 / 5 → ⟪Ψ k, v5D i'⟫ ≤ 4 / 5 →
      1 / 10 < ‖Ψ k - α • v5D i - β • v5D i'‖) := by
  have hs2 := sqrt2_bounds
  have hs3 := sqrt3_bounds
  have hub_merge : obj5D lam Ψ z ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D) := by
    have hdiff : p4_5D + 2 * q5D ≤ Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D := by
      simp only [p4_5D, q5D, tau5D]; linarith only [hs2.1, hs3.1]
    nlinarith only [hub_phi, hdiff, hlam0]
  obtain ⟨σ, hpin, _⟩ := fiveD_stepA_axis_pin hlam0 hlam1 Ψ hunit z hz hub_merge
  set Ψ' : Fin 6 → Vec 5 := Ψ ∘ σ
  set z' : Fin 11 → Fin 6 → ℝ := fun k => z k ∘ σ
  have hunit' : ∀ j, ‖Ψ' j‖ = 1 := fun j => hunit (σ j)
  have hz' : ∀ k j, 0 ≤ z' k j := fun k j => hz k (σ j)
  have hub_phi' : obj5D lam Ψ' z' ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (p4_5D + 2 * q5D + 6 * eta5D) := by rwa [obj5D_perm]
  set r0 : ℝ := Real.sqrt ((Ψ' 5) 0 ^ 2 + (Ψ' 5) 1 ^ 2 + (Ψ' 5) 2 ^ 2)
  set r1 : ℝ := Real.sqrt ((Ψ' 5) 3 ^ 2 + (Ψ' 5) 4 ^ 2)
  set θ : ℝ := 1 / (1 + 7 / 100000)
  have hr01_sq : r0 ^ 2 + r1 ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have := norm_sq_vec5 (Ψ' 5); rw [hunit' 5] at this; linarith only [this]
  have hr0_nn : 0 ≤ r0 := Real.sqrt_nonneg _
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have hdual := fiveD_universal_dual_bounds hlam0 Ψ' hunit' hpin (z' 5) (z' 6) (hz' 5) (hz' 6)
  have hyn := y5D_norm_vals
  have hrb_solo : ∀ k : Fin 5, lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D ⟨k.val, by omega⟩) Ψ' (z' ⟨k.val, by omega⟩) := by
    intro k
    have hk_norm : ‖y5D ⟨k.val, by omega⟩‖ = 1 := by fin_cases k <;> simp [y5D, e5_norm]
    have h := radial_simple_lb hlam0 (y5D ⟨k.val, by omega⟩) (by rw [hk_norm]; linarith only [hlam1]) Ψ' hunit' (z' ⟨k.val, by omega⟩) (hz' ⟨k.val, by omega⟩)
    rw [hk_norm, mul_one] at h; exact h
  have hrb6 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 6) Ψ' (z' 6) := by
    have h := radial_simple_lb hlam0 (y5D 6) (by rw [hyn.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ' hunit' (z' 6) (hz' 6)
    rw [hyn.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb7 : 0 ≤ codeCost lam (y5D 7) Ψ' (z' 7) := by
    unfold codeCost; have hsum0 : 0 ≤ ∑ j : Fin 6, z' 7 j := Finset.sum_nonneg (fun j _ => hz' 7 j); positivity
  have hrb8 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 8) Ψ' (z' 8) := by
    have h := radial_simple_lb hlam0 (y5D 8) (by rw [hyn.2.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ' hunit' (z' 8) (hz' 8)
    rw [hyn.2.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb9 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 9) Ψ' (z' 9) := by
    have h := radial_simple_lb hlam0 (y5D 9) (by rw [hyn.2.2.2.2.2.2.2.2.1]; linarith only [hlam1, hs2.1]) Ψ' hunit' (z' 9) (hz' 9)
    rw [hyn.2.2.2.2.2.2.2.2.1] at h; linarith only [h]
  have hrb10 : Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2 ≤ codeCost lam (y5D 10) Ψ' (z' 10) := by
    have h := radial_simple_lb hlam0 (y5D 10) (by rw [hyn.2.2.2.2.2.2.2.2.2]; linarith only [hlam1, hs2.1]) Ψ' hunit' (z' 10) (hz' 10)
    rw [hyn.2.2.2.2.2.2.2.2.2] at h; linarith only [h]
  have ha_nn : 0 ≤ a5D := by norm_num [a5D, tau5D]
  have hp4_nn : 0 ≤ p4_5D := by norm_num [p4_5D, tau5D]
  have hq_nn : 0 ≤ q5D := by norm_num [q5D, tau5D]
  have hp0_nn : 0 ≤ p0_5D := by norm_num [p0_5D, tau5D]
  have heta_nn : 0 ≤ eta5D := by norm_num [eta5D, tau5D]
  have m0 : a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) ≤ a5D * codeCost lam (y5D 0) Ψ' (z' 0) := mul_le_mul_of_nonneg_left (hrb_solo 0) ha_nn
  have m1 : a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) ≤ a5D * codeCost lam (y5D 1) Ψ' (z' 1) := mul_le_mul_of_nonneg_left (hrb_solo 1) ha_nn
  have m2 : a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) ≤ a5D * codeCost lam (y5D 2) Ψ' (z' 2) := mul_le_mul_of_nonneg_left (hrb_solo 2) ha_nn
  have m3 : a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) ≤ a5D * codeCost lam (y5D 3) Ψ' (z' 3) := mul_le_mul_of_nonneg_left (hrb_solo 3) ha_nn
  have m4 : a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) ≤ a5D * codeCost lam (y5D 4) Ψ' (z' 4) := mul_le_mul_of_nonneg_left (hrb_solo 4) ha_nn
  have m7 := mul_le_mul_of_nonneg_left hrb7 hp0_nn
  have m8 := mul_le_mul_of_nonneg_left hrb8 heta_nn
  have m9 := mul_le_mul_of_nonneg_left hrb9 heta_nn
  have m10 := mul_le_mul_of_nonneg_left hrb10 heta_nn
  rw [obj5D_expand] at hub_phi'
  -- Step B1: prove r0 > 87/100
  have hr0_gt : 87 / 100 < r0 := by
    by_contra hle
    push Not at hle
    have hr1_ge : 49 / 100 ≤ r1 := by nlinarith only [hr01_sq, hle, hr0_nn, hr1_nn]
    have hα_cond : (98 / 100 : ℝ) * Real.sqrt 3 * r0 - r1 ≤ 1 := by
      nlinarith only [hle, hr1_ge, hr0_nn, hs3.1, hs3.2]
    have hc5_lb := hdual.1 (98 / 100) (by norm_num) (by norm_num) hα_cond
    have m5 := mul_le_mul_of_nonneg_left hc5_lb hp4_nn
    have m6 := mul_le_mul_of_nonneg_left hrb6 hq_nn
    have htot : p4_5D * (lam * (θ * (Real.sqrt 3 * (98 / 100 : ℝ))) - (5 / 2 : ℝ) * lam ^ 2) +
        q5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) +
        3 * eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) ≤
        lam * (p4_5D + 2 * q5D + 6 * eta5D) := by
      linarith only [hub_phi', m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10]
    have hdiv : p4_5D * (θ * (Real.sqrt 3 * (98 / 100 : ℝ))) + q5D * Real.sqrt 2 +
        3 * eta5D * Real.sqrt 2 - (5 / 2 : ℝ) * lam * (p4_5D + q5D + eta5D) ≤
        p4_5D + 2 * q5D + 6 * eta5D := by
      nlinarith only [htot, hlam0, hp4_nn, hq_nn, heta_nn, sq_nonneg lam]
    simp only [p4_5D, q5D, eta5D, tau5D, θ] at hdiv
    ring_nf at hdiv
    linarith only [hdiv, hs2.1, hs2.2, hs3.1, hs3.2, hlam1]
  -- Step B2: since r0 > 0.87, r1 < 0.50, so β = 1 gives ell_lam(e4+e5) ≥ 2*θ*lam - 5/2*lam^2
  have hr1_lt : r1 < 50 / 100 := by nlinarith only [hr01_sq, hr0_gt, hr0_nn, hr1_nn]
  have hβ_cond : (1 : ℝ) * Real.sqrt 2 * r1 - r0 ≤ 1 := by nlinarith only [hr1_lt, hr0_gt, hr1_nn, hs2.1, hs2.2]
  have hc6_lb := hdual.2 1 (by norm_num) (by norm_num) hβ_cond
  have m6 := mul_le_mul_of_nonneg_left hc6_lb hq_nn
  -- Hence codeCost(v4) ≤ 1025/1000 * lam
  have hc5_ub : codeCost lam (y5D 5) Ψ' (z' 5) ≤ (1022 / 1000 : ℝ) * lam := by
    have hp4_c5 : p4_5D * codeCost lam (y5D 5) Ψ' (z' 5) ≤
        lam * (p4_5D + 2 * q5D + 6 * eta5D) -
        q5D * (lam * (θ * (2 * 1)) - (5 / 2 : ℝ) * lam ^ 2) -
        3 * eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) := by
      linarith only [hub_phi', m0, m1, m2, m3, m4, m6, m7, m8, m9, m10]
    have hnum : (p4_5D + 2 * q5D + 6 * eta5D) - q5D * (θ * 2) - 3 * eta5D * Real.sqrt 2 +
        (5 / 2 : ℝ) * lam * (q5D + eta5D) ≤ (1022 / 1000 : ℝ) * p4_5D := by
      simp only [p4_5D, q5D, eta5D, tau5D, θ]; ring_nf; linarith only [hs2.1, hlam1]
    have hmul : p4_5D * codeCost lam (y5D 5) Ψ' (z' 5) ≤ p4_5D * ((1022 / 1000 : ℝ) * lam) := by
      have hfac : lam * (p4_5D + 2 * q5D + 6 * eta5D) -
          q5D * (lam * (θ * (2 * 1)) - (5 / 2 : ℝ) * lam ^ 2) -
          3 * eta5D * (Real.sqrt 2 * lam - (1 / 2 : ℝ) * lam ^ 2) ≤
          lam * ((p4_5D + 2 * q5D + 6 * eta5D) - q5D * (θ * 2) - 3 * eta5D * Real.sqrt 2 +
            (5 / 2 : ℝ) * lam * (q5D + eta5D)) := by
        have : eta5D * lam ^ 2 ≥ 0 := by positivity
        nlinarith only [this, hq_nn, heta_nn]
      nlinarith only [hp4_c5, hfac, hnum, hlam0]
    exact le_of_mul_le_mul_left hmul (by norm_num [p4_5D, tau5D])
  -- By radial_rho_lower_bound on y5D 5 = v5D 3, ‖Ψ' 5 - v5D 3‖ ≤ 22 / 100!
  have hu6_v4 : ‖Ψ' 5 - v5D 3‖ ≤ 22 / 100 := by
    by_contra hgt
    push Not at hgt
    have hinner5 : ⟪v5D 3, Ψ' 5⟫ < 9758 / 10000 := by
      have hsq : (22 / 100 : ℝ) ^ 2 < ‖Ψ' 5 - v5D 3‖ ^ 2 :=
        sq_lt_sq' (by linarith only [norm_nonneg (Ψ' 5 - v5D 3)]) hgt
      have hexp : ‖Ψ' 5 - v5D 3‖ ^ 2 = 2 - 2 * ⟪v5D 3, Ψ' 5⟫ := by
        rw [norm_sub_sq_real, hunit' 5, v5D_norm 3, real_inner_comm]; ring
      linarith only [hsq, hexp]
    have hrho_all : ∀ j : Fin 6, ⟪v5D 3, Ψ' j⟫ ≤ 9758 / 10000 := by
      intro j
      by_cases hj5 : j = 5
      · rw [hj5]; exact le_of_lt hinner5
      · have hjlt : j.val < 5 := by omega
        obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = k.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
        have hcs : ⟪v5D 3, Ψ' k.castSucc⟫ = ⟪v5D 3, e5 k⟫ + ⟪v5D 3, Ψ' k.castSucc - e5 k⟫ := by
          rw [← inner_add_right]; simp
        have hdot_e : ⟪v5D 3, e5 k⟫ ≤ 1 / Real.sqrt 3 := by
          rw [inner_e5]; fin_cases k <;> (simp [v5D, e5_apply]; try positivity)
        have herr := real_inner_le_norm (v5D 3) (Ψ' k.castSucc - e5 k)
        rw [v5D_norm 3, one_mul] at herr
        have hinv3 : 1 / Real.sqrt 3 ≤ 58 / 100 := by
          rw [div_le_iff₀ (by linarith only [hs3.1])]; linarith only [hs3.1]
        have hpk : ‖Ψ' k.castSucc - e5 k‖ ≤ 30 * (1 / 1000000 : ℝ) := by
          simpa only [Ψ', Function.comp_apply, tau5D] using hpin k
        linarith only [hcs, hdot_e, herr, hinv3, hpk]
    have hrb := (radial_rho_lower_bound (lam := lam) (x := 1) (rho := 9758 / 10000) hlam0
      (by norm_num) (v5D 3) (v5D_norm 3) Ψ' (z' 5) (hz' 5) hrho_all).2 (by norm_num) |>.2
      (by linarith only [hlam1])
    rw [one_smul] at hrb
    change lam / (9758 / 10000) * 1 - (1 / 2 : ℝ) * (lam / (9758 / 10000)) ^ 2 ≤ codeCost lam (y5D 5) Ψ' (z' 5) at hrb
    have hdiv : lam / (9758 / 10000) * 1 - (1 / 2 : ℝ) * (lam / (9758 / 10000)) ^ 2 > (1022 / 1000 : ℝ) * lam := by
      nlinarith only [hlam0, hlam1]
    linarith only [hrb, hc5_ub, hdiv]
  -- Now prove both conclusions!
  refine ⟨⟨σ, hpin, hu6_v4⟩, ?_⟩
  intro k i i' hii' α β hα hβ hi_le hi'_le
  -- Let m_k be the true feature matched to Ψ k
  obtain ⟨j, hj⟩ : ∃ j : Fin 6, σ.symm k = j := ⟨σ.symm k, rfl⟩
  have hΨk : Ψ k = Ψ' j := by simp [Ψ', ← hj]
  have hmatch : ∃ f : Fin 6, ‖Ψ k - v5D f‖ ≤ 22 / 100 := by
    rw [hΨk]
    fin_cases j
    · exact ⟨0, le_trans (hpin 0) (by norm_num [tau5D])⟩
    · exact ⟨1, le_trans (hpin 1) (by norm_num [tau5D])⟩
    · exact ⟨2, le_trans (hpin 2) (by norm_num [tau5D])⟩
    · exact ⟨4, le_trans (hpin 3) (by norm_num [tau5D])⟩
    · exact ⟨5, le_trans (hpin 4) (by norm_num [tau5D])⟩
    · exact ⟨3, hu6_v4⟩
  obtain ⟨f, hf⟩ := hmatch
  have hf_ne_i : f ≠ i := by
    intro heq; rw [heq] at hf
    have hsq : ‖Ψ k - v5D i‖ ^ 2 ≤ (22 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    have hexp : ‖Ψ k - v5D i‖ ^ 2 = 2 - 2 * ⟪Ψ k, v5D i⟫ := by
      rw [norm_sub_sq_real, hunit k, v5D_norm i]; ring
    linarith only [hsq, hexp, hi_le]
  have hf_ne_i' : f ≠ i' := by
    intro heq; rw [heq] at hf
    have hsq : ‖Ψ k - v5D i'‖ ^ 2 ≤ (22 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
    have hexp : ‖Ψ k - v5D i'‖ ^ 2 = 2 - 2 * ⟪Ψ k, v5D i'⟫ := by
      rw [norm_sub_sq_real, hunit k, v5D_norm i']; ring
    linarith only [hsq, hexp, hi'_le]
  have hplane := fiveD_feature_plane_dist f i i' hf_ne_i hf_ne_i' α β
  have htri : ‖v5D f - α • v5D i - β • v5D i'‖ ≤ ‖Ψ k - v5D f‖ + ‖Ψ k - α • v5D i - β • v5D i'‖ := by
    have : v5D f - α • v5D i - β • v5D i' = (Ψ k - α • v5D i - β • v5D i') - (Ψ k - v5D f) := by abel
    rw [this]; linarith only [norm_sub_le (Ψ k - α • v5D i - β • v5D i') (Ψ k - v5D f)]
  linarith only [hplane, hf, htri]

/-- Convexity of ReLU on the exact 4-point convex combination
    $v_4 = \frac{\sqrt{3}}{6}(e_1+e_2) + \frac{\sqrt{3}}{6}(e_2+e_3) + \frac{\sqrt{3}}{6}(e_1+e_3) + (1 - \frac{\sqrt{3}}{2})\cdot 0$. -/
lemma relu_v4_convex_bound (w : Vec 5) (b : ℝ) :
    relu (⟪w, y5D 5⟫ + b) ≤
      (Real.sqrt 3 / 6) * relu (⟪w, y5D 8⟫ + b) +
      (Real.sqrt 3 / 6) * relu (⟪w, y5D 9⟫ + b) +
      (Real.sqrt 3 / 6) * relu (⟪w, y5D 10⟫ + b) +
      (1 - Real.sqrt 3 / 2) * relu (⟪w, y5D 7⟫ + b) := by
  have hs3 := sqrt3_bounds
  have hv4 : y5D 5 = (Real.sqrt 3 / 6) • y5D 8 + (Real.sqrt 3 / 6) • y5D 9 +
      (Real.sqrt 3 / 6) • y5D 10 + (1 - Real.sqrt 3 / 2) • y5D 7 := by
    change (1 / Real.sqrt 3) • (e5 0 + e5 1 + e5 2) =
      (Real.sqrt 3 / 6) • (e5 0 + e5 1) + (Real.sqrt 3 / 6) • (e5 1 + e5 2) +
      (Real.sqrt 3 / 6) • (e5 0 + e5 2) + (1 - Real.sqrt 3 / 2) • (0 : Vec 5)
    have hcoeff : (1 : ℝ) / Real.sqrt 3 = Real.sqrt 3 / 6 + Real.sqrt 3 / 6 := by
      have h3ne : Real.sqrt 3 ≠ 0 := ne_of_gt (by linarith only [hs3.1])
      field_simp [h3ne]; linarith only [sq_sqrt3]
    rw [smul_zero, add_zero, hcoeff]
    module
  have hlin : ⟪w, y5D 5⟫ + b =
      (Real.sqrt 3 / 6) * (⟪w, y5D 8⟫ + b) +
      (Real.sqrt 3 / 6) * (⟪w, y5D 9⟫ + b) +
      (Real.sqrt 3 / 6) * (⟪w, y5D 10⟫ + b) +
      (1 - Real.sqrt 3 / 2) * (⟪w, y5D 7⟫ + b) := by
    rw [hv4]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  rw [hlin]
  unfold relu
  apply max_le
  · have c1 : 0 ≤ Real.sqrt 3 / 6 := by linarith only [hs3.1]
    have c2 : 0 ≤ 1 - Real.sqrt 3 / 2 := by linarith only [hs3.2]
    have m8 := mul_le_mul_of_nonneg_left (le_max_left (⟪w, y5D 8⟫ + b) 0) c1
    have m9 := mul_le_mul_of_nonneg_left (le_max_left (⟪w, y5D 9⟫ + b) 0) c1
    have m10 := mul_le_mul_of_nonneg_left (le_max_left (⟪w, y5D 10⟫ + b) 0) c1
    have m7 := mul_le_mul_of_nonneg_left (le_max_left (⟪w, y5D 7⟫ + b) 0) c2
    linarith only [m8, m9, m10, m7]
  · have c1 : 0 ≤ Real.sqrt 3 / 6 := by linarith only [hs3.1]
    have c2 : 0 ≤ 1 - Real.sqrt 3 / 2 := by linarith only [hs3.2]
    have n8 := mul_nonneg c1 (le_max_right (⟪w, y5D 8⟫ + b) 0)
    have n9 := mul_nonneg c1 (le_max_right (⟪w, y5D 9⟫ + b) 0)
    have n10 := mul_nonneg c1 (le_max_right (⟪w, y5D 10⟫ + b) 0)
    have n7 := mul_nonneg c2 (le_max_right (⟪w, y5D 7⟫ + b) 0)
    linarith only [n8, n9, n10, n7]

/-- A missing coordinate controls the code on the extra atom. -/
private lemma missing_mass {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 6 → ℝ} (hz : ∀ j, 0 ≤ z j) (y : Vec 5) (i : Fin 5) (hy : y i = 0)
    (hi : 5/100 < (Ψ 5) i) (cost : codeCost lam y Ψ z ≤ 300 * lam) : z 5 ≤ 1/4 := by
  let u := ∑ j, z j • Ψ j
  have hh : (1/2:ℝ) * ‖y - u‖ ^ 2 + lam * ∑ j, z j ≤ 300 * lam := cost
  have sum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hz j)
  have t : ∑ j, z j ≤ 300 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hh, sq_nonneg ‖y-u‖]
  have e : ‖y-u‖ ≤ 25/10000 := by
    nlinarith only [hh, hu, mul_nonneg hl.le sum]
  have ub := (abs_le.mp (le_trans (show |(y-u) i| ≤ ‖y-u‖ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y-u) i) e)).1
  rw [PiLp.sub_apply, hy] at ub
  have lb : ∑ j ∈ Finset.univ.erase 5, (-(30 * tau5D) * z j) ≤
      ∑ j ∈ Finset.univ.erase 5, ⟪e5 i, z j • Ψ j⟫ := by
    apply Finset.sum_le_sum; intro j hj
    have hj5 : j ≠ 5 := Finset.ne_of_mem_erase hj
    obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = k.castSucc := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    rw [real_inner_smul_right, inner_e5_left, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hz _)
    have err := (abs_le.mp (le_trans (show |(Ψ k.castSucc - e5 k) i| ≤ ‖Ψ k.castSucc - e5 k‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Ψ k.castSucc - e5 k) i) (pin k))).1
    rw [PiLp.sub_apply] at err
    have pos : 0 ≤ (e5 k) i := by rw [e5_apply]; split <;> norm_num
    linarith only [err, pos]
  have decomp : u i = z 5 * (Ψ 5) i + ∑ j ∈ Finset.univ.erase 5, ⟪e5 i, z j • Ψ j⟫ := by
    rw [← inner_e5_left, show u = ∑ j, z j • Ψ j from rfl, inner_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (5 : Fin 6)), real_inner_smul_right, inner_e5_left]
  rw [← Finset.mul_sum, tau5D] at lb
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (5 : Fin 6))] at t
  linarith only [lb, t, decomp, ub, hz 5, mul_le_mul_of_nonneg_left hi.le (hz 5)]

private lemma convex_cap {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j) (B : TailBudget lam (pointCost lam Ψ z))
    (conv : z 5 5 ≤ (Real.sqrt 3 / 6) * z 8 5 + (Real.sqrt 3 / 6) * z 9 5 +
      (Real.sqrt 3 / 6) * z 10 5 + (1 - Real.sqrt 3 / 2) * z 7 5)
    (h : 5/100 < (Ψ 5) 0 ∧ 5/100 < (Ψ 5) 1 ∧ 5/100 < (Ψ 5) 2) : z 5 5 ≤ 1/4 := by
  obtain ⟨_, b7, b8, b9, b10⟩ := tail_bounds hl (point_nn hl Ψ hz) B
  have a := missing_mass hl hu pin (hz 7) (y5D 7) 0 rfl h.1 b7
  have b := missing_mass hl hu pin (hz 8) (y5D 8) 2 (by simp [y5D, e5_apply]) h.2.2 b8
  have c := missing_mass hl hu pin (hz 9) (y5D 9) 0 (by simp [y5D, e5_apply]) h.1 b9
  have d := missing_mass hl hu pin (hz 10) (y5D 10) 1 (by simp [y5D, e5_apply]) h.2.1 b10
  have s : 0 ≤ Real.sqrt 3 / 6 := by positivity
  have t : 0 ≤ 1 - Real.sqrt 3 / 2 := by linarith only [sqrt3_bounds.2]
  linarith only [conv, mul_le_mul_of_nonneg_left a t, mul_le_mul_of_nonneg_left b s,
    mul_le_mul_of_nonneg_left c s, mul_le_mul_of_nonneg_left d s]

/-- Put weight 1 on a small coordinate and .67 on the other two. -/
private lemma small_coord {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (unit : ∀ j, ‖Ψ j‖ = 1)
    (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 6 → ℝ} (hz : ∀ j, 0 ≤ z j) (i : Fin 5) (hi : hA5 i = 1)
    (small : (Ψ 5) i ≤ 5/100) : 13/10 * lam ≤ codeCost lam (y5D 5) Ψ z := by
  let d := hA5 - e5 i
  let h := (67/100 : ℝ) • d + e5 i
  have di : ⟪d, e5 i⟫ = 0 := by
    simp [d, inner_sub_left, inner_e5, e5_norm, hi]
  have dn : ‖d‖^2 = 2 := by
    unfold d; rw [norm_sub_sq_real, hA5_norm, e5_norm, inner_e5, hi]; norm_num
  have hc (j : Fin 5) : h j ≤ 1 := by
    simp only [h, d, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e5_apply]
    split <;> linarith only [hA5_coord j]
  have hn : ‖h‖^2 ≤ 5 := by
    unfold h; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, dn,
      real_inner_smul_left, di, e5_norm]; norm_num
  have cap : ⟪h, Ψ 5⟫ ≤ 1 := by
    have cs := real_inner_le_norm d (Ψ 5)
    rw [unit 5, mul_one] at cs
    have db : ‖d‖ ≤ 1415/1000 := by nlinarith only [dn]
    unfold h; rw [inner_add_left, real_inner_smul_left, inner_e5_left]
    linarith only [small, cs, db]
  have lb := dual_fine hl pin hz (y5D 5) h hc hn (.inl cap)
  have yi : y5D 5 i = 1 / Real.sqrt 3 := by
    change ((1 / Real.sqrt 3) • hA5) i = _
    rw [PiLp.smul_apply, smul_eq_mul, hi, mul_one]
  have lo : 57 / 100 ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith only [sqrt3_bounds.2]
  have hy : 134 / 100 ≤ ⟪h, y5D 5⟫ := by
    unfold h d; rw [inner_add_left, real_inner_smul_left, inner_sub_left, hA5_y, inner_e5_left, yi]
    linarith only [lo, sqrt3_bounds.1]
  linarith only [hl, lb, mul_le_mul_of_nonneg_left hu hl.le, mul_le_mul_of_nonneg_left hy hl.le]

private lemma first_block_cap {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (unit : ∀ j, ‖Ψ j‖ = 1)
    (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j) (B : TailBudget lam (pointCost lam Ψ z))
    (conv : z 5 5 ≤ (Real.sqrt 3 / 6) * z 8 5 + (Real.sqrt 3 / 6) * z 9 5 +
      (Real.sqrt 3 / 6) * z 10 5 + (1 - Real.sqrt 3 / 2) * z 7 5) : ⟪hA5, Ψ 5⟫ ≤ 1 := by
  by_contra! high
  have U := (tail_bounds hl (point_nn hl Ψ hz) B).1
  unfold pointCost at U
  have hc (i : Fin 5) : (hB5 - hA5) i ≤ 1 := by fin_cases i <;> simp [hA5, hB5, e5_apply]
  have hn : ‖hB5 - hA5‖ ^ 2 ≤ 5 := by rw [norm_sq_vec5]; simp [hA5, hB5, e5_apply]; norm_num
  have cap : ⟪hB5 - hA5, Ψ 5⟫ ≤ 1 := by
    rw [inner_sub_left]
    have h := real_inner_le_norm hB5 (Ψ 5)
    rw [unit 5, mul_one] at h
    have h2 : ‖hB5‖ ≤ 2 := by nlinarith only [hB5_norm]
    linarith only [h, h2, high]
  have b := dual_fine hl pin (hz 6) (y5D 6) (hB5-hA5) hc hn (.inl cap)
  rw [inner_sub_left, hB5_y, show ⟪hA5, y5D 6⟫ = 0 by rw [hA5_inner]; simp [y5D, e5_apply]] at b
  have a : 13/10 * lam ≤ codeCost lam (y5D 5) Ψ (z 5) := by
    by_cases pos : 5/100 < (Ψ 5) 0 ∧ 5/100 < (Ψ 5) 1 ∧ 5/100 < (Ψ 5) 2
    · have m := convex_cap hl hu pin hz B conv pos
      have cs := real_inner_le_norm hA5 (Ψ 5)
      rw [unit 5, mul_one] at cs
      have db : ‖hA5‖ ≤ 2 := by nlinarith only [hA5_norm]
      have E : z 5 5 * (99993/100000 * ⟪hA5, Ψ 5⟫ - 1) ≤ 1/4 := by
        exact (mul_le_of_le_one_right (hz 5 5) (by linarith only [cs, db])).trans m
      have l := axis_dual (t := 99993 / 100000) hl pin (by norm_num) (by norm_num)
        (by unfold tau5D; linarith only [sqrt5_bounds.2]) (hz 5) (y5D 5) hA5 hA5_coord
        (by rw [hA5_norm]; norm_num) E
      rw [hA5_y] at l
      linarith only [hl, l, mul_le_mul_of_nonneg_left hu hl.le, mul_lt_mul_of_pos_left sqrt3_bounds.1 hl]
    · have small : (Ψ 5) 0 ≤ 5/100 ∨ (Ψ 5) 1 ≤ 5/100 ∨ (Ψ 5) 2 ≤ 5/100 := by
        by_contra! h; exact pos h
      rcases small with h | h | h
      · exact small_coord hl hu unit pin (hz 5) 0 (by simp [hA5, e5_apply]) h
      · exact small_coord hl hu unit pin (hz 5) 1 (by simp [hA5, e5_apply]) h
      · exact small_coord hl hu unit pin (hz 5) 2 (by simp [hA5, e5_apply]) h
  linarith only [a, b, hl, U, mul_le_mul_of_nonneg_left hu hl.le]
/-- Every budget-feasible code with the first-block cap (or a dead sixth
    atom) must spend almost exactly the radial minimum on the second block. -/
private lemma second_block_budget {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j) (B : TailBudget lam (pointCost lam Ψ z))
    (cap : ⟪hA5, Ψ 5⟫ ≤ 1 ∨ ∀ k, z k 5 = 0) :
    codeCost lam (y5D 6) Ψ (z 6) ≤ 14144 / 10000 * lam := by
  have a (k : Fin 11) := dual_fine hl pin (hz k) (y5D k) hA5 hA5_coord
    (by rw [hA5_norm]; norm_num) (cap.imp_right fun h => h k)
  have a5 := a 5
  rw [hA5_y] at a5
  have a8 := a 8
  have a9 := a 9
  have a10 := a 10
  rw [show ⟪hA5, y5D 8⟫ = 2 by rw [hA5_inner]; simp [y5D, e5_apply]; norm_num] at a8
  rw [show ⟪hA5, y5D 9⟫ = 2 by rw [hA5_inner]; simp [y5D, e5_apply]; norm_num] at a9
  rw [show ⟪hA5, y5D 10⟫ = 2 by rw [hA5_inner]; simp [y5D, e5_apply]; norm_num] at a10
  have a7 := point_nn hl Ψ hz 7
  unfold TailBudget pointCost at B
  unfold pointCost at a7
  linarith only [B, a5, a7, a8, a9, a10, hl, mul_le_mul_of_nonneg_left hu hl.le,
    mul_lt_mul_of_pos_left sqrt3_bounds.2 hl, mul_lt_mul_of_pos_left sqrt2_bounds.2 hl]

private lemma sixth_live {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1 / 100000000)
    {Ψ : Fin 6 → Vec 5} (pin : ∀ i : Fin 5, ‖Ψ i.castSucc - e5 i‖ ≤ 30 * tau5D)
    {z : Fin 11 → Fin 6 → ℝ} (hz : ∀ k j, 0 ≤ z k j) (B : TailBudget lam (pointCost lam Ψ z))
    (dead : ∀ k, z k 5 = 0) : False := by
  have c6 := second_block_budget hl hu pin hz B (.inr dead)
  have d := dual_fine hl pin (hz 6) (y5D 6) hB5 hB5_coord
    (by rw [hB5_norm]; norm_num) (.inr (dead 6))
  rw [hB5_y] at d
  linarith only [d, c6, hl, mul_le_mul_of_nonneg_left hu hl.le]
/-- Step C (Amortized Live Non-Degenerate Bisector Merge): for EVERY `0 < lam ≤ 10⁻⁸`,
    any unit-column `Ψ` with an encoder `(W, b)` achieving at most the `PsiMerge` upper bound
    (in particular, every `Ψ ∈ A_{G_lam}`):
    1. After column permutation, pins five atoms within `30 * tau5D` of `e1..e5` and the sixth
       atom `u6 = Ψ (σ 5)` within `2 / 100` of the pair bisector `w56 = (e4 + e5)/√2`.
    2. `u6` satisfies the `(2/100, 1/5)`-merge (and hence `(1/10, 1/5)`-merge) inequalities
       for `(v5D 4, v5D 5)` with `α = β = 1/√2 ≥ 1/5`.
    3. `u6` is strictly **live** under exact coding `F_lam`: any nonnegative code table `z'`
       putting zero mass on `u6` has strictly higher population objective than `G5D lam Ψ W b`. -/
theorem fiveD_stepC_amortized_live_merge {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 100000000)
    (Ψ : Fin 6 → Vec 5) (hunit : ∀ j, ‖Ψ j‖ = 1)
    (W : Fin 6 → Vec 5) (b : Fin 6 → ℝ)
    (hub : G5D lam Ψ W b ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D)) :
    ∃ σ : Equiv.Perm (Fin 6),
      (∀ i : Fin 5, ‖Ψ (σ i.castSucc) - e5 i‖ ≤ 30 * tau5D) ∧
      ‖Ψ (σ 5) - w56‖ ≤ 2 / 100 ∧
      (1 / 5 ≤ 1 / Real.sqrt 2 ∧
       ‖Ψ (σ 5) - (1 / Real.sqrt 2) • v5D 4 - (1 / Real.sqrt 2) • v5D 5‖ ≤ 2 / 100 ∧
       ⟪Ψ (σ 5), v5D 4⟫ ≤ 4 / 5 ∧ ⟪Ψ (σ 5), v5D 5⟫ ≤ 4 / 5) ∧
      (∀ z' : Fin 11 → Fin 6 → ℝ, (∀ k j, 0 ≤ z' k j) → (∀ k, z' k (σ 5) = 0) →
        G5D lam Ψ W b < obj5D lam Ψ z') := by
  have hs2 := sqrt2_bounds
  let c : Fin 11 → Fin 6 → ℝ := fun k j => relu (⟪W j, y5D k⟫ + b j)
  have hc_nn : ∀ k j, 0 ≤ c k j := fun k j => relu_nonneg _
  obtain ⟨σ, hpin, _⟩ := fiveD_stepA_axis_pin hlam0 hlam1 Ψ hunit c hc_nn hub
  set Ψ' : Fin 6 → Vec 5 := Ψ ∘ σ
  set c' : Fin 11 → Fin 6 → ℝ := fun k => c k ∘ σ
  have hunit' : ∀ j, ‖Ψ' j‖ = 1 := fun j => hunit (σ j)
  have hc'_nn : ∀ k j, 0 ≤ c' k j := fun k j => hc_nn k (σ j)
  have hub' : obj5D lam Ψ' c' ≤ 5 * a5D * (lam - (1 / 2 : ℝ) * lam ^ 2) +
      lam * (Real.sqrt 3 * p4_5D + Real.sqrt 2 * q5D + 6 * eta5D) := by
    unfold G5D at hub; rwa [obj5D_perm]
  have B := tail_budget hlam0 hlam1 hunit' hc'_nn hub'
  have hpin' : ∀ i : Fin 5, ‖Ψ' i.castSucc - e5 i‖ ≤ 30 * tau5D := hpin
  have cap := first_block_cap hlam0 hlam1 hunit' hpin' hc'_nn B
    (relu_v4_convex_bound (W (σ 5)) (b (σ 5)))
  have hc6_ub := second_block_budget hlam0 hlam1 hpin' hc'_nn B (.inl cap)
  -- Radial bound on y5D 6 = √2 • w56 pins ‖Ψ' 5 - w56‖ ≤ 2/100!
  have hu6_w56 : ‖Ψ' 5 - w56‖ ≤ 2 / 100 := by
    by_contra hgt
    push Not at hgt
    have hinner5 : ⟪w56, Ψ' 5⟫ < 9998 / 10000 := by
      have hsq : (2 / 100 : ℝ) ^ 2 < ‖Ψ' 5 - w56‖ ^ 2 :=
        sq_lt_sq' (by linarith only [norm_nonneg (Ψ' 5 - w56)]) hgt
      have hexp : ‖Ψ' 5 - w56‖ ^ 2 = 2 - 2 * ⟪w56, Ψ' 5⟫ := by
        rw [norm_sub_sq_real, hunit' 5, w56_norm, real_inner_comm]; ring
      linarith only [hsq, hexp]
    have hrho_all : ∀ j : Fin 6, ⟪w56, Ψ' j⟫ ≤ 9998 / 10000 := by
      intro j
      by_cases hj5 : j = 5
      · rw [hj5]; exact le_of_lt hinner5
      · have hjlt : j.val < 5 := by omega
        obtain ⟨k, rfl⟩ : ∃ k : Fin 5, j = k.castSucc := ⟨⟨j.val, hjlt⟩, Fin.ext rfl⟩
        have hcs : ⟪w56, Ψ' k.castSucc⟫ = ⟪w56, e5 k⟫ + ⟪w56, Ψ' k.castSucc - e5 k⟫ := by
          rw [← inner_add_right]; simp
        have hdot_e : ⟪w56, e5 k⟫ ≤ 1 / Real.sqrt 2 := by
          rw [inner_e5]; fin_cases k <;> (simp [w56, e5_apply]; try positivity)
        have herr := real_inner_le_norm w56 (Ψ' k.castSucc - e5 k)
        rw [w56_norm, one_mul] at herr
        have hinv2 : 1 / Real.sqrt 2 ≤ 71 / 100 := by
          rw [div_le_iff₀ (by linarith only [hs2.1])]; linarith only [hs2.1]
        have hpk : ‖Ψ' k.castSucc - e5 k‖ ≤ 30 * (1 / 1000000 : ℝ) := by
          simpa only [Ψ', Function.comp_apply, tau5D] using hpin k
        linarith only [hcs, hdot_e, herr, hinv2, hpk]
    have hy6_eq : Real.sqrt 2 • w56 = y5D 6 := by
      change Real.sqrt 2 • ((1 / Real.sqrt 2) • (e5 3 + e5 4)) = e5 3 + e5 4
      rw [smul_smul, mul_one_div_cancel (ne_of_gt (by linarith only [hs2.1])), one_smul]
    have hrb := (radial_rho_lower_bound (lam := lam) (x := Real.sqrt 2) (rho := 9998 / 10000) hlam0
      (by linarith only [hs2.1]) w56 w56_norm Ψ' (c' 6) (hc'_nn 6) hrho_all).2 (by norm_num) |>.2
      (by linarith only [hlam1, hs2.1])
    rw [hy6_eq] at hrb
    have hdiv : lam / (9998 / 10000) * Real.sqrt 2 - (1 / 2 : ℝ) * (lam / (9998 / 10000)) ^ 2 >
        (14144 / 10000 : ℝ) * lam := by
      nlinarith only [hlam0, hlam1, hs2.1]
    linarith only [hrb, hc6_ub, hdiv]
  -- Merge geometry & strict liveness!
  refine ⟨σ, hpin, hu6_w56, ?_, ?_⟩
  · -- Merge geometry for (v5D 4, v5D 5) = (e5 3, e5 4)
    have hinv2_ge : 1 / 5 ≤ 1 / Real.sqrt 2 := by
      rw [le_div_iff₀ (by linarith only [hs2.1])]; linarith only [hs2.2]
    have hcomb : (1 / Real.sqrt 2) • v5D 4 + (1 / Real.sqrt 2) • v5D 5 = w56 := by
      change (1 / Real.sqrt 2) • e5 3 + (1 / Real.sqrt 2) • e5 4 = (1 / Real.sqrt 2) • (e5 3 + e5 4)
      rw [smul_add]
    have hsub_eq : Ψ (σ 5) - (1 / Real.sqrt 2) • v5D 4 - (1 / Real.sqrt 2) • v5D 5 = Ψ' 5 - w56 := by
      rw [sub_sub, hcomb]; rfl
    have hdot4 : ⟪Ψ' 5, v5D 4⟫ ≤ 4 / 5 := by
      have h1 : ⟪Ψ' 5, e5 3⟫ = ⟪w56, e5 3⟫ + ⟪Ψ' 5 - w56, e5 3⟫ := by rw [← inner_add_left]; simp
      have h2 : ⟪w56, e5 3⟫ = 1 / Real.sqrt 2 := by rw [inner_e5]; simp [w56, e5_apply]
      have h3 := real_inner_le_norm (Ψ' 5 - w56) (e5 3)
      rw [e5_norm, mul_one] at h3
      have h4 : 1 / Real.sqrt 2 ≤ 71 / 100 := by
        rw [div_le_iff₀ (by linarith only [hs2.1])]; linarith only [hs2.1]
      change ⟪Ψ' 5, e5 3⟫ ≤ 4 / 5
      linarith only [h1, h2, h3, h4, hu6_w56]
    have hdot5 : ⟪Ψ' 5, v5D 5⟫ ≤ 4 / 5 := by
      have h1 : ⟪Ψ' 5, e5 4⟫ = ⟪w56, e5 4⟫ + ⟪Ψ' 5 - w56, e5 4⟫ := by rw [← inner_add_left]; simp
      have h2 : ⟪w56, e5 4⟫ = 1 / Real.sqrt 2 := by rw [inner_e5]; simp [w56, e5_apply]
      have h3 := real_inner_le_norm (Ψ' 5 - w56) (e5 4)
      rw [e5_norm, mul_one] at h3
      have h4 : 1 / Real.sqrt 2 ≤ 71 / 100 := by
        rw [div_le_iff₀ (by linarith only [hs2.1])]; linarith only [hs2.1]
      change ⟪Ψ' 5, e5 4⟫ ≤ 4 / 5
      linarith only [h1, h2, h3, h4, hu6_w56]
    exact ⟨hinv2_ge, by rw [hsub_eq]; exact hu6_w56, hdot4, hdot5⟩
  · -- Strict liveness of Ψ (σ 5) under exact coding F_lam!
    intro z_dead hz_dead hzero5
    set z_d : Fin 11 → Fin 6 → ℝ := fun k => z_dead k ∘ σ
    have hz_d_nn : ∀ k j, 0 ≤ z_d k j := fun k j => hz_dead k (σ j)
    have hz_d_5 : ∀ k, z_d k 5 = 0 := fun k => hzero5 k
    have hobj_eq : obj5D lam Ψ z_dead = obj5D lam Ψ' z_d := (obj5D_perm lam Ψ z_dead σ).symm
    rw [hobj_eq]
    by_contra! cheaper
    exact sixth_live hlam0 hlam1 hpin' hz_d_nn
      (tail_budget hlam0 hlam1 hunit' hz_d_nn (cheaper.trans hub)) hz_d_5

end Section3
end MaisO39

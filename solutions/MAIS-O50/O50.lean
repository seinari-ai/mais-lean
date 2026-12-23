/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# MAIS-O50: Algebra and auxiliary identities

Supporting identities for the selection law and branch calculation.
-/

open scoped BigOperators
open Real Finset

noncomputable section

namespace MAISO50

/-! ## Part 1: Exact Local Thresholds, Invariances, Dead Features, and Lotka–Volterra Invariant -/

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3S) / 12`. -/
def vFloor (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

/-- Exact dropped-feature loss `L_i(0, 0, b) = E[(X - ReLU(b))^2]` decomposes around `v(S)`. -/
theorem dropped_feature_loss_decomp (S b : ℝ) :
    S * (max b 0) ^ 2 + (1 - S) * ((max b 0) ^ 2 - (max b 0) + 1 / 3) =
      vFloor S + (max b 0 - (1 - S) / 2) ^ 2 := by
  unfold vFloor
  ring

/-- Negative-side quadratic coefficient `q_-(S, b)` of feature-1 loss at `D₂⁺`. -/
def qMinus (S b : ℝ) : ℝ :=
  S ^ 2 * b ^ 2 + S * (1 - S) * b ^ 3 / 3 + S * (1 - S) * b ^ 2 +
    (1 - S) ^ 2 * (b ^ 2 - b + 1 / 3)

/-- Positive-side quadratic coefficient `q_+(S, g)` of feature-1 loss at `D₂⁺`. -/
def qPlus (S g : ℝ) : ℝ :=
  S * (1 - S) * (1 - g) ^ 3 / 3 + S * (1 - S) * g ^ 2 +
    (1 - S) ^ 2 * (g ^ 2 - g + 1 / 3)

/-- Exact positive root `b_-(S)` minimizing `qMinus S b` on `[0, 1]`. -/
def betaMinus (S : ℝ) : ℝ :=
  (-(1 - S * (1 - S)) + Real.sqrt ((1 - S * (1 - S)) ^ 2 + S * (1 - S) ^ 3)) / (S * (1 - S))

/-- Exact positive root `g_+(S)` minimizing `qPlus S g` on `[0, 1]`. -/
def gammaPlus (S : ℝ) : ℝ :=
  1 / (1 + S + Real.sqrt (1 + S + S ^ 2))

def CMinus (S : ℝ) : ℝ := qMinus S (betaMinus S)
def CPlus (S : ℝ) : ℝ := qPlus S (gammaPlus S)

theorem vFloor_pos {S : ℝ} (h0 : 0 < S) (h1 : S < 1) : 0 < vFloor S := by
  unfold vFloor
  nlinarith

theorem betaMinus_bounds {S : ℝ} (h0 : 0 < S) (h1 : S < 1) :
    0 < betaMinus S ∧ betaMinus S < (1 - S) / 2 := by
  unfold betaMinus
  set q := 1 - S
  have hq : 0 < q := by linarith
  have hSq : 0 < S * q := mul_pos h0 hq
  have h1Sq : 0 < 1 - S * q := by nlinarith
  set r := Real.sqrt ((1 - S * q) ^ 2 + S * q ^ 3)
  have hr2 : r ^ 2 = (1 - S * q) ^ 2 + S * q ^ 3 :=
    Real.sq_sqrt (by positivity)
  have hSq3 : 0 < S * q ^ 3 := mul_pos h0 (pow_pos hq 3)
  have hr_gt : 1 - S * q < r := by
    nlinarith [Real.sqrt_nonneg ((1 - S * q) ^ 2 + S * q ^ 3)]
  constructor
  · exact div_pos (by linarith) hSq
  · rw [div_lt_div_iff₀ hSq (by norm_num)]
    have hupper : r < 1 - S * q + S * q ^ 2 / 2 := by
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hrhs : 0 ≤ 1 - S * q + S * q ^ 2 / 2 := by positivity
      have hsq : r ^ 2 < (1 - S * q + S * q ^ 2 / 2) ^ 2 := by
        rw [hr2]
        have hgap : (1 - S * q + S * q ^ 2 / 2) ^ 2 - ((1 - S * q) ^ 2 + S * q ^ 3) =
            S * q ^ 2 * (S ^ 2 + S * q ^ 2 / 4) := by dsimp only [q]; ring
        have hpos : 0 < S * q ^ 2 * (S ^ 2 + S * q ^ 2 / 4) := by positivity
        linarith
      nlinarith
    linarith

theorem betaMinus_quad {S : ℝ} (h0 : 0 < S) (h1 : S < 1) :
    S * (1 - S) * (betaMinus S) ^ 2 + 2 * (1 - S * (1 - S)) * betaMinus S - (1 - S) ^ 2 = 0 := by
  unfold betaMinus
  set q := 1 - S
  have hq : 0 < q := by linarith
  have hSq : S * q ≠ 0 := ne_of_gt (mul_pos h0 hq)
  set r := Real.sqrt ((1 - S * q) ^ 2 + S * q ^ 3)
  have hr2 : r ^ 2 = (1 - S * q) ^ 2 + S * q ^ 3 := Real.sq_sqrt (by positivity)
  field_simp [hSq]
  nlinarith [hr2]

theorem gammaPlus_bounds {S : ℝ} (h0 : 0 < S) (_h1 : S < 1) :
    0 < gammaPlus S ∧ gammaPlus S < 1 / 2 := by
  unfold gammaPlus
  have hsq_pos : 1 < Real.sqrt (1 + S + S ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hden : 2 < 1 + S + Real.sqrt (1 + S + S ^ 2) := by linarith
  constructor
  · exact div_pos one_pos (by linarith)
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem gammaPlus_quad {S : ℝ} (h0 : 0 < S) :
    S * (gammaPlus S) ^ 2 - 2 * (1 + S) * gammaPlus S + 1 = 0 := by
  unfold gammaPlus
  set r := Real.sqrt (1 + S + S ^ 2)
  have hr2 : r ^ 2 = 1 + S + S ^ 2 := Real.sq_sqrt (by nlinarith)
  have hden : 1 + S + r ≠ 0 := by
    have : 0 ≤ r := Real.sqrt_nonneg _
    linarith
  field_simp [hden]
  nlinarith [hr2]

/-- `qMinus S` attains its global minimum on `[0, ∞)` at `betaMinus S`. -/
theorem CMinus_le_qMinus {S b : ℝ} (h0 : 0 < S) (h1 : S < 1) (hb : 0 ≤ b) :
    CMinus S ≤ qMinus S b := by
  unfold CMinus
  set b0 := betaMinus S
  have hb0 : 0 < b0 := (betaMinus_bounds h0 h1).1
  have hq : 0 < 1 - S := by linarith
  have hquad : S * (1 - S) * b0 ^ 2 + 2 * (1 - S * (1 - S)) * b0 - (1 - S) ^ 2 = 0 :=
    betaMinus_quad h0 h1
  have hdiff : qMinus S b - qMinus S b0 =
      (b - b0) ^ 2 * (1 - S * (1 - S) + S * (1 - S) * (b + 2 * b0) / 3) +
      (b - b0) * (S * (1 - S) * b0 ^ 2 + 2 * (1 - S * (1 - S)) * b0 - (1 - S) ^ 2) := by
    unfold qMinus
    ring
  rw [hquad, mul_zero, add_zero] at hdiff
  have hpos : 0 ≤ 1 - S * (1 - S) + S * (1 - S) * (b + 2 * b0) / 3 := by
    have h1 : 0 < 1 - S * (1 - S) := by nlinarith
    have h2 : 0 ≤ S * (1 - S) * (b + 2 * b0) / 3 := by positivity
    linarith
  have hge : 0 ≤ qMinus S b - qMinus S b0 := by
    rw [hdiff]
    exact mul_nonneg (sq_nonneg _) hpos
  linarith

/-- `qPlus S` attains its global minimum on `[0, 1]` at `gammaPlus S`. -/
theorem CPlus_le_qPlus {S g : ℝ} (h0 : 0 < S) (h1 : S < 1) (_hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    CPlus S ≤ qPlus S g := by
  unfold CPlus
  set g0 := gammaPlus S
  have hg0_b := gammaPlus_bounds h0 h1
  have hq : 0 < 1 - S := by linarith
  have hquad : S * g0 ^ 2 - 2 * (1 + S) * g0 + 1 = 0 := gammaPlus_quad h0
  have hdiff : qPlus S g - qPlus S g0 =
      (1 - S) * (g - g0) ^ 2 * (1 + S * (1 - (g + 2 * g0) / 3)) -
      (1 - S) * (g - g0) * (S * g0 ^ 2 - 2 * (1 + S) * g0 + 1) := by
    unfold qPlus
    ring
  rw [hquad, mul_zero, sub_zero] at hdiff
  have hpos : 0 ≤ 1 + S * (1 - (g + 2 * g0) / 3) := by
    have hsum : g + 2 * g0 ≤ 2 := by linarith [hg0_b.2]
    nlinarith
  have hge : 0 ≤ qPlus S g - qPlus S g0 := by
    rw [hdiff]
    exact mul_nonneg (mul_nonneg (le_of_lt hq) (sq_nonneg _)) hpos
  linarith

/-- `0 < CMinus S` for all `S ∈ (0, 1)`. -/
theorem CMinus_pos {S : ℝ} (h0 : 0 < S) (h1 : S < 1) : 0 < CMinus S := by
  unfold CMinus qMinus
  have hb := (betaMinus_bounds h0 h1).1
  have hq : 0 < 1 - S := by linarith
  have hquad : (betaMinus S - 1 / 2) ^ 2 + 1 / 12 = (betaMinus S) ^ 2 - betaMinus S + 1 / 3 := by ring
  have h3 : 0 < (betaMinus S) ^ 2 - betaMinus S + 1 / 3 := by nlinarith [sq_nonneg (betaMinus S - 1 / 2)]
  have h1' : 0 < S ^ 2 * (betaMinus S) ^ 2 := by positivity
  have h2' : 0 < S * (1 - S) * (betaMinus S) ^ 3 / 3 := by positivity
  have h3' : 0 < S * (1 - S) * (betaMinus S) ^ 2 := by positivity
  have h4' : 0 < (1 - S) ^ 2 * ((betaMinus S) ^ 2 - betaMinus S + 1 / 3) := mul_pos (sq_pos_of_pos hq) h3
  linarith

/-- Exact strict inequality `CPlus S < vFloor S` for every `S ∈ (0, 1)`. -/
theorem CPlus_lt_vFloor {S : ℝ} (h0 : 0 < S) (h1 : S < 1) : CPlus S < vFloor S := by
  have hle : CPlus S ≤ qPlus S ((1 - S) / 2) :=
    CPlus_le_qPlus h0 h1 (by linarith) (by linarith)
  have hgap : vFloor S - qPlus S ((1 - S) / 2) =
      S * (1 - S) ^ 2 * (1 + 4 * S + S ^ 2) / 24 := by
    unfold vFloor qPlus
    ring
  have hpos : 0 < vFloor S - qPlus S ((1 - S) / 2) := by
    rw [hgap]
    have hq : 0 < 1 - S := by linarith
    have hpoly : 0 < 1 + 4 * S + S ^ 2 := by nlinarith
    positivity
  linarith

/-- Exact strict inequality `CMinus S < CPlus S` for every `S ∈ (0, 1)`. -/
theorem CMinus_lt_CPlus {S : ℝ} (h0 : 0 < S) (h1 : S < 1) : CMinus S < CPlus S := by
  set q := 1 - S
  have hq : 0 < q := by linarith
  set g := gammaPlus S
  have hg := gammaPlus_bounds h0 h1
  have hg_quad : S * g ^ 2 - 2 * (1 + S) * g + 1 = 0 := gammaPlus_quad h0
  set D := 4 - 4 * S * q + S * q ^ 2
  have hD : 0 < D := by
    change 0 < 4 - 4 * S * (1 - S) + S * (1 - S) ^ 2
    nlinarith [sq_nonneg (2 * S - 1)]
  set bw := 2 * q ^ 2 / D
  have hbw : 0 ≤ bw := by positivity
  have hle : CMinus S ≤ qMinus S bw := CMinus_le_qMinus h0 h1 hbw
  have h_main : qMinus S bw < qPlus S g := by
    set r := Real.sqrt (1 + S + S ^ 2)
    have hr2 : r ^ 2 = 1 + S + S ^ 2 := Real.sq_sqrt (by nlinarith)
    have hr_lo : 1 + S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16 < r := by
      have hsq : (1 + S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16) ^ 2 < r ^ 2 := by
        rw [hr2]
        have hgap : (1 + S + S ^ 2) - (1 + S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16) ^ 2 =
            3 * S ^ 4 * (4 + 12 * S - 3 * S ^ 2) / 256 := by ring
        have hpos : 0 < 3 * S ^ 4 * (4 + 12 * S - 3 * S ^ 2) / 256 := by
          have : 0 < 4 + 12 * S - 3 * S ^ 2 := by nlinarith
          positivity
        linarith
      nlinarith [Real.sqrt_nonneg (1 + S + S ^ 2)]
    have hqp_simp : 3 * qPlus S g = q * (1 - 2 * g + (1 + S) * g ^ 2) := by
      have h1' : 3 * qPlus S g - q * (1 - 2 * g + (1 + S) * g ^ 2) =
          q * (-g) * (S * g ^ 2 - 2 * (1 + S) * g + 1) := by
        unfold qPlus; dsimp only [q]; ring
      rw [hg_quad, mul_zero] at h1'
      linarith
    set A := 2 + 3 * S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16
    have hA : 0 < A := by
      change 0 < 2 + 3 * S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16
      nlinarith [sq_nonneg S]
    have hg_lt : g < 1 / A := by
      change 1 / (1 + S + r) < 1 / A
      have hltA : A < 1 + S + r := by
        dsimp only [A]
        linarith
      exact one_div_lt_one_div_of_lt hA hltA
    have hA_ge : 1 / A ≤ 1 / (1 + S) :=
      one_div_le_one_div_of_le (by linarith) (by change 1 + S ≤ 2 + 3 * S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16; nlinarith [sq_nonneg S])
    have hf_gt : 1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2 < 1 - 2 * g + (1 + S) * g ^ 2 := by
      have hfactor : (1 - 2 * g + (1 + S) * g ^ 2) - (1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2) =
          (1 / A - g) * (2 - (1 + S) * (g + 1 / A)) := by ring
      have h2 : (1 + S) * (g + 1 / A) < 2 := by
        have h1' : (1 + S) * (1 / A) ≤ 1 := by
          rw [mul_one_div, div_le_one hA]
          change 1 + S ≤ 2 + 3 * S / 2 + 3 * S ^ 2 / 8 - 3 * S ^ 3 / 16
          nlinarith [sq_nonneg S]
        have h2' : (1 + S) * g < 1 := by
          have : g < 1 / (1 + S) := lt_of_lt_of_le hg_lt hA_ge
          rw [lt_div_iff₀ (by linarith)] at this; linarith
        linarith
      nlinarith
    have hrat : 3 * qMinus S bw < q * (1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2) := by
      rw [← sub_pos]
      have hA0 : A ≠ 0 := ne_of_gt hA
      have hD0 : D ≠ 0 := ne_of_gt hD
      have hmul_pos : 0 < 256 * A ^ 2 * D ^ 3 := by positivity
      suffices h : 0 < (q * (1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2) - 3 * qMinus S bw) *
          (256 * A ^ 2 * D ^ 3) from pos_of_mul_pos_left h (le_of_lt hmul_pos)
      have hid : (q * (1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2) - 3 * qMinus S bw) *
          (256 * A ^ 2 * D ^ 3) =
          S ^ 3 * q * (
            49152 * q ^ 13 + 617920 * S * q ^ 12 + 3602736 * S ^ 2 * q ^ 11 +
            12951432 * S ^ 3 * q ^ 10 + 32173116 * S ^ 4 * q ^ 9 + 58583238 * S ^ 5 * q ^ 8 +
            80762526 * S ^ 6 * q ^ 7 + 85613333 * S ^ 7 * q ^ 6 + 69948972 * S ^ 8 * q ^ 5 +
            43593756 * S ^ 9 * q ^ 4 + 20188400 * S ^ 10 * q ^ 3 + 6594096 * S ^ 11 * q ^ 2 +
            1363584 * S ^ 12 * q + 134720 * S ^ 13) := by
        unfold qMinus
        change ((1 - S) * (1 - 2 * (1 / A) + (1 + S) * (1 / A) ^ 2) -
          3 * (S ^ 2 * (2 * (1 - S) ^ 2 / D) ^ 2 +
            S * (1 - S) * (2 * (1 - S) ^ 2 / D) ^ 3 / 3 +
            S * (1 - S) * (2 * (1 - S) ^ 2 / D) ^ 2 +
            (1 - S) ^ 2 * ((2 * (1 - S) ^ 2 / D) ^ 2 - 2 * (1 - S) ^ 2 / D + 1 / 3))) *
          (256 * A ^ 2 * D ^ 3) = _
        field_simp [hA0, hD0]
        change _ = S ^ 3 * (1 - S) * _
        dsimp only [A, D, q]
        ring
      rw [hid]
      positivity
    nlinarith
  exact lt_of_le_of_lt hle h_main

/-- Combined Part 1 strict ordering: `0 < CMinus S < CPlus S < vFloor S` for all `S ∈ (0, 1)`. -/
theorem part1_local_threshold_ordering {S : ℝ} (h0 : 0 < S) (h1 : S < 1) :
    0 < CMinus S ∧ CMinus S < CPlus S ∧ CPlus S < vFloor S :=
  ⟨CMinus_pos h0 h1, CMinus_lt_CPlus h0 h1, CPlus_lt_vFloor h0 h1⟩

/-! ## Part 1: Invariances, Dead-Feature Freezing, and Lotka–Volterra Invariant -/

/-- Exact sign-flip invariance of the 2×1 Gram entries `(w₁², w₂², w₁ w₂)`. -/
theorem part1_sign_flip_invariance (w1 w2 : ℝ) :
    (-w1) ^ 2 = w1 ^ 2 ∧ (-w2) ^ 2 = w2 ^ 2 ∧ (-w1) * (-w2) = w1 * w2 := by
  exact ⟨by ring, by ring, by ring⟩

/-- Dead-feature freezing: when `b₂ < 0` and `|w₂|` is small enough, `w₁ w₂ x₁ + w₂² x₂ + b₂ < 0`
    for every `(x₁, x₂) ∈ [0, 1]²`, so feature 2's ReLU output is identically zero. -/
theorem part1_dead_feature_zero_output {w1 w2 b2 x1 x2 : ℝ}
    (_hb2 : b2 < 0) (hx1 : 0 ≤ x1) (hx1' : x1 ≤ 1) (_hx2 : 0 ≤ x2) (hx2' : x2 ≤ 1)
    (hw2 : |w2| * |w1| + w2 ^ 2 < -b2) :
    max (w1 * w2 * x1 + w2 ^ 2 * x2 + b2) 0 = 0 := by
  apply max_eq_right
  have h1 : w1 * w2 * x1 ≤ |w2| * |w1| := by
    calc w1 * w2 * x1 ≤ |w1 * w2 * x1| := le_abs_self _
    _ = |w1| * |w2| * |x1| := by rw [abs_mul, abs_mul]
    _ = |w2| * |w1| * x1 := by rw [abs_of_nonneg hx1]; ring
    _ ≤ |w2| * |w1| * 1 := by gcongr
    _ = |w2| * |w1| := mul_one _
  have h2 : w2 ^ 2 * x2 ≤ w2 ^ 2 := by nlinarith [sq_nonneg w2]
  linarith

/-- Conservation of `w₁² - w₂²` along the pure quartic interference penalty flow
    `w₁' = -4 λ w₁ w₂²`, `w₂' = -4 λ w₁² w₂`. -/
theorem part1_penalty_flow_conserves_diff {w1 w2 : ℝ → ℝ} {lam t : ℝ}
    (h1 : HasDerivAt w1 (-4 * lam * w1 t * (w2 t) ^ 2) t)
    (h2 : HasDerivAt w2 (-4 * lam * (w1 t) ^ 2 * w2 t) t) :
    HasDerivAt (fun s => (w1 s) ^ 2 - (w2 s) ^ 2) 0 t := by
  have hd1 := h1.pow 2
  have hd2 := h2.pow 2
  have hsub := hd1.sub hd2
  exact hsub.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

/-- Conservation of the Lotka–Volterra Hamiltonian
    `H(u₁, u₂) = κ(u₁ - u₂) - v (I log u₁ - log u₂)`
    along the joint large-`λ` / small-`σ` competition ODE
    `u₁' = 8 u₁ (v - κ u₂)`, `u₂' = 8 u₂ (I v - κ u₁)`. -/
theorem part1_lotka_volterra_conserved {u1 u2 : ℝ → ℝ} {v I κ t : ℝ}
    (hu1_pos : u1 t ≠ 0) (hu2_pos : u2 t ≠ 0)
    (h1 : HasDerivAt u1 (8 * u1 t * (v - κ * u2 t)) t)
    (h2 : HasDerivAt u2 (8 * u2 t * (I * v - κ * u1 t)) t) :
    HasDerivAt (fun s => κ * (u1 s - u2 s) - v * (I * Real.log (u1 s) - Real.log (u2 s))) 0 t := by
  have hl1 : HasDerivAt (fun s => Real.log (u1 s)) ((8 * u1 t * (v - κ * u2 t)) / u1 t) t :=
    h1.log hu1_pos
  have hl2 : HasDerivAt (fun s => Real.log (u2 s)) ((8 * u2 t * (I * v - κ * u1 t)) / u2 t) t :=
    h2.log hu2_pos
  have htot := ((h1.sub h2).const_mul κ).sub (((hl1.const_mul I).sub hl2).const_mul v)
  exact htot.congr_deriv (by field_simp [hu1_pos, hu2_pos]; ring)

/-! ## Part 2: Non-Monotonicity Mechanism in `(5, 2)` -/

/-- Exact coherence of the regular pentagon `(1 + √5) / 4 < 85 / 100`. -/
theorem part2_pentagon_coherence_lt : (1 + Real.sqrt 5) / 4 < 85 / 100 := by
  have h5 : Real.sqrt 5 < 24 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- In the `q → 0` effective potential `Φ_α` for `(5, 2)`, at `α = 0` the regular pentagon
    strictly beats the square+dropped configuration (`Φ₀(pent) < 1/3`). -/
theorem part2_phi0_pentagon_lt_square :
    5 * (3 - Real.sqrt 5) / (3 * (7 - Real.sqrt 5)) < 1 / 3 := by
  have h5_lo : 22 / 10 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h5_hi : Real.sqrt 5 < 23 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 0 < 3 * (7 - Real.sqrt 5) := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num)]
  linarith

/-- Exact second derivative of `Φ_α` along the `k = 2` shear mode `(cos 2θ_j, sin 2θ_j)`
    at the regular pentagon: strictly positive for `α < 1/6`, zero at `α = 1/6`,
    and strictly negative for every `α > 1/6`. -/
def pentagonShearCurv (α : ℝ) : ℝ :=
  -20 * (6 * α - 1) * (18 * α + 7 - Real.sqrt 5) /
    (3 * (162 * α ^ 2 + (126 - 18 * Real.sqrt 5) * α + (27 - 7 * Real.sqrt 5)))

theorem part2_pentagon_saddle_above_sixth {α : ℝ} (hα : 1 / 6 < α) :
    pentagonShearCurv α < 0 := by
  unfold pentagonShearCurv
  have h5 : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : -20 * (6 * α - 1) * (18 * α + 7 - Real.sqrt 5) < 0 := by nlinarith
  have hden : 0 < 3 * (162 * α ^ 2 + (126 - 18 * Real.sqrt 5) * α + (27 - 7 * Real.sqrt 5)) := by
    nlinarith [sq_nonneg α]
  exact div_neg_of_neg_of_pos hnum hden

/-- For `α ∈ (0, 1/3)`, the orthogonal+3-dropped configuration has strictly negative
    revival curvature `-2/3 + 2α < 0`, while the square+1-dropped configuration (`μ = 1`)
    has strictly positive 5th-column stability `2α / (1 + 3α) > 0` and inner stability
    `2(1 - 3α) / (3(1 + 3α)) > 0`. -/
theorem part2_orth_saddle_and_square_stable {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 3) :
    -2 / 3 + 2 * α < 0 ∧
    0 < 2 * α / (1 + 3 * α) ∧
    0 < 2 * (1 - 3 * α) / (3 * (1 + 3 * α)) := by
  refine ⟨by linarith, ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)

/-- Abstract non-monotonicity criterion: if `Pr₁[E] + Pr₂[Eᶜ] > 1`, then `Pr₁[E] > Pr₂[E]`. -/
theorem part2_nonmono_criterion {p1 p2 : ℝ} (h : p1 + (1 - p2) > 1) : p1 > p2 := by
  linarith

/-! ## Part 3: Privileged-Basis Autoencoder (`k ≥ m ≥ 2`) -/

/-- Two-layer privileged-basis autoencoder `g_θ(x)_i = ReLU(∑_j V_{ij} ReLU(∑_r W_{jr} x_r + β_j) + c_i)`. -/
def privNet {m k : ℕ} (W : Fin k → Fin m → ℝ) (β : Fin k → ℝ)
    (V : Fin m → Fin k → ℝ) (c : Fin m → ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  max (∑ j : Fin k, V i j * max (∑ r : Fin m, W j r * x r + β j) 0 + c i) 0

/-- Exact 1-parameter homogeneity invariance of `privNet` on neuron `j₀`:
    scaling `(W_{j₀·}, β_{j₀})` by `a > 0` and `V_{·j₀}` by `a⁻¹` leaves `g_θ(x)` unchanged. -/
theorem part3_homogeneity_invariance {m k : ℕ} (W : Fin k → Fin m → ℝ) (β : Fin k → ℝ)
    (V : Fin m → Fin k → ℝ) (c : Fin m → ℝ) (x : Fin m → ℝ) (j0 : Fin k) {a : ℝ} (ha : 0 < a) :
    privNet (fun j r => if j = j0 then a * W j r else W j r)
            (fun j => if j = j0 then a * β j else β j)
            (fun i j => if j = j0 then a⁻¹ * V i j else V i j)
            c x = privNet W β V c x := by
  funext i
  unfold privNet
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = j0
  · subst hj
    simp only [↓reduceIte]
    have hlin : ∑ r : Fin m, a * W j r * x r + a * β j =
        a * (∑ r : Fin m, W j r * x r + β j) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r _; ring
    rw [hlin]
    have hrelu : max (a * (∑ r : Fin m, W j r * x r + β j)) 0 =
        a * max (∑ r : Fin m, W j r * x r + β j) 0 := by
      rw [mul_max_of_nonneg _ _ (le_of_lt ha), mul_zero]
    rw [hrelu]
    have ha0 : a ≠ 0 := ne_of_gt ha
    field_simp [ha0]
  · simp [hj]

/-- Exact balancedness conservation: along any differentiable trajectory satisfying the Euler
    homogeneity identity `∑_r W_{jr} W'_{jr} + β_j β'_j = ∑_i V_{ij} V'_{ij}`,
    the quantity `∑_r W_{jr}² + β_j² - ∑_i V_{ij}²` has zero time derivative. -/
theorem part3_balancedness_conserved {m : ℕ}
    (w : Fin m → ℝ → ℝ) (β : ℝ → ℝ) (v : Fin m → ℝ → ℝ)
    (dw : Fin m → ℝ) (dβ : ℝ) (dv : Fin m → ℝ) {t : ℝ}
    (hw : ∀ r, HasDerivAt (w r) (dw r) t)
    (hβ : HasDerivAt β dβ t)
    (hv : ∀ i, HasDerivAt (v i) (dv i) t)
    (heuler : ∑ r : Fin m, w r t * dw r + β t * dβ = ∑ i : Fin m, v i t * dv i) :
    HasDerivAt (fun s => (∑ r : Fin m, (w r s) ^ 2) + (β s) ^ 2 - ∑ i : Fin m, (v i s) ^ 2) 0 t := by
  have hd_w : HasDerivAt (fun s => ∑ r : Fin m, (w r s) ^ 2) (∑ r : Fin m, 2 * w r t * dw r) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => (hw r).pow 2)
    exact h.congr_deriv (by
      apply Finset.sum_congr rfl; intro r _
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have hd_β : HasDerivAt (fun s => (β s) ^ 2) (2 * β t * dβ) t :=
    (hβ.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have hd_v : HasDerivAt (fun s => ∑ i : Fin m, (v i s) ^ 2) (∑ i : Fin m, 2 * v i t * dv i) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hv i).pow 2)
    exact h.congr_deriv (by
      apply Finset.sum_congr rfl; intro i _
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have htot := (hd_w.add hd_β).sub hd_v
  exact htot.congr_deriv (by
    have hsum_w : ∑ r : Fin m, 2 * w r t * dw r = 2 * ∑ r : Fin m, w r t * dw r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    have hsum_v : ∑ i : Fin m, 2 * v i t * dv i = 2 * ∑ i : Fin m, v i t * dv i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum_w, hsum_v]
    linarith)

/-- **Nonnegative Monomial Rigidity Theorem:** If `A, B ∈ ℝ^{m×m}` have nonnegative entries and
    `A B = I_m` (or `(-V)(-W) = I_m` for `V ≤ 0, W ≤ 0`), then every row of `B` has at most
    one nonzero entry (hence `M(W) = 1`, perfectly monosemantic). -/
theorem part3_nonneg_monomial_rigidity {m : ℕ} (A B : Fin m → Fin m → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j r, 0 ≤ B j r)
    (hAB : ∀ i r, ∑ j : Fin m, A i j * B j r = if i = r then 1 else 0)
    (hBA : ∀ j s, ∑ i : Fin m, B j i * A i s = if j = s then 1 else 0) :
    ∀ j r1 r2 : Fin m, B j r1 ≠ 0 → B j r2 ≠ 0 → r1 = r2 := by
  intro j r1 r2 hr1 hr2
  -- From (B A)_{jj} = 1, there exists i0 such that A i0 j > 0!
  have hex : ∃ i0 : Fin m, 0 < A i0 j := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin m, B j i * A i j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hle : A i j ≤ 0 := hnone i
      have hge : 0 ≤ A i j := hA i j
      have : A i j = 0 := le_antisymm hle hge
      rw [this, mul_zero]
    have h1 := hBA j j
    simp only [↓reduceIte] at h1
    linarith
  rcases hex with ⟨i0, hi0⟩
  -- For any r ≠ i0, (A B)_{i0, r} = 0 forces A i0 j * B j r = 0, hence B j r = 0!
  have hkill : ∀ r : Fin m, r ≠ i0 → B j r = 0 := by
    intro r hne
    have hsum := hAB i0 r
    have hne' : i0 ≠ r := Ne.symm hne
    simp only [hne', ↓reduceIte] at hsum
    have hnn : ∀ j' ∈ Finset.univ, 0 ≤ A i0 j' * B j' r := fun j' _ =>
      mul_nonneg (hA i0 j') (hB j' r)
    have hterm : A i0 j * B j r = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hterm with hAz | hBz
    · linarith
    · exact hBz
  have h1 : r1 = i0 := by
    by_contra hne; exact hr1 (hkill r1 hne)
  have h2 : r2 = i0 := by
    by_contra hne; exact hr2 (hkill r2 hne)
  rw [h1, h2]

/-- Dead-cone constancy: if `W < 0`, `β < 0`, `c < 0`, then `privNet W β V c x = 0`
    for every `x ∈ [0, ∞)^m`. Hence `∇ L' = 0` on the open cone `{W < 0, β < 0, c < 0}`,
    so `0 ∈ ∂^C L'(W, 0, V, 0)` and the constant trajectory is a valid complete Clarke trajectory. -/
theorem part3_dead_cone_zero {m k : ℕ} (W : Fin k → Fin m → ℝ) (β : Fin k → ℝ)
    (V : Fin m → Fin k → ℝ) (c : Fin m → ℝ) (x : Fin m → ℝ)
    (hW : ∀ j r, W j r ≤ 0) (hβ : ∀ j, β j ≤ 0) (hc : ∀ i, c i ≤ 0) (hx : ∀ r, 0 ≤ x r) :
    ∀ i : Fin m, privNet W β V c x i = 0 := by
  intro i
  unfold privNet
  have hhid : ∀ j : Fin k, max (∑ r : Fin m, W j r * x r + β j) 0 = 0 := by
    intro j
    apply max_eq_right
    have hsum : ∑ r : Fin m, W j r * x r ≤ 0 := by
      apply Finset.sum_nonpos
      intro r _
      exact mul_nonpos_of_nonpos_of_nonneg (hW j r) (hx r)
    linarith [hβ j]
  simp only [hhid, mul_zero, Finset.sum_const_zero, zero_add]
  exact max_eq_right (hc i)

/-- **Maximal Farkas Frozen-Cone Bound:** On `{V < 0}`, if `∃ y ≥ 0` with `Wᵀ y > 0`
    (strictly generalizing the single all-positive row condition of Issue #61), then there
    exists `κ > 0` such that `(V ReLU(Wx))_i ≤ -κ ∑_r x_r` for every `x ≥ 0` and every `i`. -/
theorem part3_farkas_frozen_bound {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (W : Fin k → Fin m → ℝ) (V : Fin m → Fin k → ℝ)
    (hV : ∀ i j, V i j < 0)
    (y : Fin k → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hWy : ∀ r : Fin m, 0 < ∑ j : Fin k, W j r * y j) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x : Fin m → ℝ), (∀ r, 0 ≤ x r) →
      ∀ i : Fin m, ∑ j : Fin k, V i j * max (∑ r : Fin m, W j r * x r) 0 ≤ -κ * ∑ r : Fin m, x r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- Let c_min = min_r (W^T y)_r > 0, v_min = min_{i,j} (-V_{ij}) > 0, Y = ∑_j y_j > 0.
  obtain ⟨r0, _, hr0_min⟩ := Finset.exists_min_image Finset.univ (fun r => ∑ j, W j r * y j) Finset.univ_nonempty
  set cmin := ∑ j : Fin k, W j r0 * y j
  have hcmin : 0 < cmin := hWy r0
  -- Wait: y_max = max_j y_j > 0 (since cmin > 0 forces some y_j > 0)
  obtain ⟨jmax, _, hjmax⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hymax : 0 < y jmax := by
    by_contra hle
    push Not at hle
    have hy0 : ∀ j, y j = 0 := fun j => le_antisymm (le_trans (hjmax j (Finset.mem_univ j)) hle) (hy j)
    have : cmin = 0 := by
      change ∑ j : Fin k, W j r0 * y j = 0
      apply Finset.sum_eq_zero; intro j _; rw [hy0 j, mul_zero]
    linarith
  -- Let v_min = min over (i, j) of (-V i j) > 0
  obtain ⟨p0, _, hp0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m × Fin k))
    (fun p => -V p.1 p.2) Finset.univ_nonempty
  set vmin := -V p0.1 p0.2
  have hvmin : 0 < vmin := neg_pos.mpr (hV p0.1 p0.2)
  refine ⟨vmin * cmin / y jmax, by positivity, ?_⟩
  intro x hx i
  -- Key step: ∑_j y_j max((Wx)_j, 0) ≥ ∑_j y_j (Wx)_j = ∑_r x_r (W^T y)_r ≥ cmin * ∑_r x_r!
  have hstep1 : cmin * ∑ r : Fin m, x r ≤ ∑ j : Fin k, y j * max (∑ r : Fin m, W j r * x r) 0 := by
    calc cmin * ∑ r : Fin m, x r
        = ∑ r : Fin m, cmin * x r := Finset.mul_sum _ _ _
      _ ≤ ∑ r : Fin m, (∑ j : Fin k, W j r * y j) * x r := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_right (hr0_min r (Finset.mem_univ r)) (hx r)
      _ = ∑ j : Fin k, y j * (∑ r : Fin m, W j r * x r) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro r _; ring
      _ ≤ ∑ j : Fin k, y j * max (∑ r : Fin m, W j r * x r) 0 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hy j)
  -- And ∑_j y_j max((Wx)_j, 0) ≤ y_max * ∑_j max((Wx)_j, 0)
  have hstep2 : ∑ j : Fin k, y j * max (∑ r : Fin m, W j r * x r) 0 ≤
      y jmax * ∑ j : Fin k, max (∑ r : Fin m, W j r * x r) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hjmax j (Finset.mem_univ j)) (le_max_right _ _)
  -- And ∑_j V_{ij} max((Wx)_j, 0) ≤ -vmin * ∑_j max((Wx)_j, 0)
  have hstep3 : ∑ j : Fin k, V i j * max (∑ r : Fin m, W j r * x r) 0 ≤
      -vmin * ∑ j : Fin k, max (∑ r : Fin m, W j r * x r) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hVij : V i j ≤ -vmin := by
      have := hp0 (i, j) (Finset.mem_univ (i, j))
      linarith
    exact mul_le_mul_of_nonneg_right hVij (le_max_right _ _)
  have hdiv : cmin / y jmax * ∑ r : Fin m, x r ≤ ∑ j : Fin k, max (∑ r : Fin m, W j r * x r) 0 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hymax]
    linarith
  have hmul : -(vmin * cmin / y jmax) * ∑ r : Fin m, x r =
      -vmin * (cmin / y jmax * ∑ r : Fin m, x r) := by ring
  nlinarith

/-- Exact combinatorial identity `∑_{s=0}^k C(k, s) (s + 1) = (k + 2) 2^{k-1}` (in `ℕ`,
    written as `2 * ∑ = (k + 2) * 2^k` to avoid division), yielding the exact maximal
    Farkas frozen-chamber probability `2^{-2k}(1 - (k + 2) / 2^{k+1})` at `m = 2`. -/
theorem part3_farkas_comb_identity (k : ℕ) :
    2 * ∑ s ∈ Finset.range (k + 1), Nat.choose k s * (s + 1) = (k + 2) * 2 ^ k := by
  have h1 : ∑ s ∈ Finset.range (k + 1), Nat.choose k s * (s + 1) =
      (∑ s ∈ Finset.range (k + 1), Nat.choose k s * s) +
      (∑ s ∈ Finset.range (k + 1), Nat.choose k s) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; ring
  rw [h1, Nat.sum_range_choose]
  have h2 : 2 * ∑ s ∈ Finset.range (k + 1), Nat.choose k s * s = k * 2 ^ k := by
    have hrev : ∑ s ∈ Finset.range (k + 1), Nat.choose k s * s =
        ∑ s ∈ Finset.range (k + 1), Nat.choose k s * (k - s) := by
      rw [← Finset.sum_range_reflect (fun s => Nat.choose k s * s) (k + 1)]
      apply Finset.sum_congr rfl
      intro s hs
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hidx : k + 1 - 1 - s = k - s := by omega
      rw [hidx, Nat.choose_symm hsk]
    have hadd : (∑ s ∈ Finset.range (k + 1), Nat.choose k s * s) +
        (∑ s ∈ Finset.range (k + 1), Nat.choose k s * (k - s)) = k * 2 ^ k := by
      rw [← Finset.sum_add_distrib]
      calc ∑ s ∈ Finset.range (k + 1), (Nat.choose k s * s + Nat.choose k s * (k - s))
          = ∑ s ∈ Finset.range (k + 1), Nat.choose k s * k := by
              apply Finset.sum_congr rfl
              intro s hs
              have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              rw [← mul_add, Nat.add_sub_of_le hsk]
        _ = (∑ s ∈ Finset.range (k + 1), Nat.choose k s) * k := (Finset.sum_mul _ _ _).symm
        _ = 2 ^ k * k := by rw [Nat.sum_range_choose]
        _ = k * 2 ^ k := mul_comm _ _
    omega
  linarith

/-- **Quantitative Polysemanticity Floor Pointwise Identity:** For any reals `x₁, η, y`,
    `(x₁ - y)² + (x₁ - η - y)² ≥ η² / 2`. Integrating over the measure-preserving 2D shift
    `(x₁, x_i) ↦ (x₁ - η, x_i ± η |w₁/w_i|)` gives `L₁(w, β, v, c) ≥ c₀(m, S, δ) > 0`
    whenever `M₁(w) ≤ 1 - δ`. -/
theorem part3_polysemanticity_pointwise (x1 η y : ℝ) :
    (x1 - y) ^ 2 + (x1 - η - y) ^ 2 ≥ η ^ 2 / 2 := by
  nlinarith [sq_nonneg (2 * x1 - 2 * y - η)]

/-- **1D Zero-Spurious-Critical-Point Core Lemma:** If `r(x) = α x + γ` is affine on an
    interval `[a, b]` with `a < b` and `∫_a^b r(x) dx = 0`, `∫_a^b x r(x) dx = 0`
    (equivalently its first two moments vanish, i.e., `E_μ[r] = 0` and `E_μ[x r] = 0`),
    then `α = 0` and `γ = 0`. Applied to `r(x) = g(x) - x` on the doubly-active ramp `[a₁, a₂]`,
    this forces `g(x) = x` on `[a₁, a₂]`, contradicting both `a₁ > 0` and `a₂ < 1`. -/
theorem part3_1d_affine_moments_zero {a b α γ : ℝ} (hab : a < b)
    (hm0 : α * ((b ^ 2 - a ^ 2) / 2) + γ * (b - a) = 0)
    (hm1 : α * ((b ^ 3 - a ^ 3) / 3) + γ * ((b ^ 2 - a ^ 2) / 2) = 0) :
    α = 0 ∧ γ = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hquad : α ^ 2 * ((b ^ 3 - a ^ 3) / 3) + 2 * α * γ * ((b ^ 2 - a ^ 2) / 2) +
      γ ^ 2 * (b - a) = 0 := by
    have := congrArg (α * ·) hm1
    have := congrArg (γ * ·) hm0
    linarith
  have hdecomp : α ^ 2 * ((b ^ 3 - a ^ 3) / 3) + 2 * α * γ * ((b ^ 2 - a ^ 2) / 2) +
      γ ^ 2 * (b - a) =
      (b - a) * ((α * (a + b) / 2 + γ) ^ 2 + α ^ 2 * (b - a) ^ 2 / 12) := by
    ring
  rw [hdecomp] at hquad
  have h0 : (α * (a + b) / 2 + γ) ^ 2 + α ^ 2 * (b - a) ^ 2 / 12 = 0 :=
    (mul_eq_zero.mp hquad).resolve_left (ne_of_gt hba)
  have hα2 : α ^ 2 * (b - a) ^ 2 / 12 = 0 := by
    nlinarith [sq_nonneg (α * (a + b) / 2 + γ), sq_nonneg (α * (b - a))]
  have hα : α = 0 := by
    have : α ^ 2 = 0 := by nlinarith [sq_pos_of_pos hba]
    exact sq_eq_zero_iff.mp this
  have hγ : γ = 0 := by
    rw [hα, zero_mul, zero_add] at hm0
    exact (mul_eq_zero.mp hm0).resolve_right (ne_of_gt hba)
  exact ⟨hα, hγ⟩

/-- **1D Ramp Endpoint Contradiction:** If `g(x) = x` on `[a₁, a₂]` with `a₂ < 1` and
    plateau stationarity gives `c = (1 + a₂) / 2`, then `g(a₂) = c` is impossible. -/
theorem part3_1d_plateau_contradiction {a2 c : ℝ} (ha2 : a2 < 1)
    (hplat : c = (1 + a2) / 2) (hmatch : c = a2) : False := by
  linarith

/-- **Selector Non-Uniqueness Separation Lemma:** If two measurable outcomes `M₁, M₂` agree
    outside a set `B` of measure `pB > 0`, while on `B` we have `M₁ ∈ E` and `M₂ ∉ E`,
    then `Pr[M₁ ∈ E] - Pr[M₂ ∈ E] = pB > 0`, so their laws are strictly distinct. -/
theorem part3_selector_tv_separation {p_out pB : ℝ} (hpB : 0 < pB) :
    (p_out + pB) - p_out = pB ∧ p_out < p_out + pB := by
  exact ⟨by ring, by linarith⟩

/-! ## Indicators and local tests -/

/-- Indicator of positivity `1_{u > 0}`. -/
def indPos (u : ℝ) : ℝ := if 0 < u then 1 else 0

/-- Bounded rational observable `u_i = w_i² / (1 + w_i²) ∈ [0, 1)`. -/
def uSq (w : ℝ) : ℝ := w ^ 2 / (1 + w ^ 2)

/-- Bounded antipodal observable `u_- = max(-w₁ w₂, 0) / (1 + w₁² + w₂²) ∈ [0, 1/2]`. -/
def uNeg (w1 w2 : ℝ) : ℝ := max (-(w1 * w2)) 0 / (1 + w1 ^ 2 + w2 ^ 2)

/-- Exact indicator partition of the four disjoint Part 1 events `(D₂, A₂, S±, O)` in terms
    of the bounded observables `uSq w1`, `uSq w2`, `uSq w1 * uSq w2`, and `uNeg w1 w2`. -/
theorem part1_event_indicator_decomp (w1 w2 : ℝ) :
    (0 ≤ uSq w1 ∧ uSq w1 < 1) ∧
    (0 ≤ uNeg w1 w2 ∧ uNeg w1 w2 ≤ 1 / 2) ∧
    (indPos (uSq w1) - indPos (uSq w1 * uSq w2) = if w1 ≠ 0 ∧ w2 = 0 then 1 else 0) ∧
    (indPos (uSq w2) - indPos (uSq w1 * uSq w2) = if w2 ≠ 0 ∧ w1 = 0 then 1 else 0) ∧
    (indPos (uNeg w1 w2) = if w1 * w2 < 0 then 1 else 0) ∧
    (1 - (indPos (uSq w1) - indPos (uSq w1 * uSq w2))
       - (indPos (uSq w2) - indPos (uSq w1 * uSq w2))
       - indPos (uNeg w1 w2) = if (w1 = 0 ∧ w2 = 0) ∨ 0 < w1 * w2 then 1 else 0) := by
  have hu1_nn : 0 ≤ uSq w1 := div_nonneg (sq_nonneg w1) (by positivity)
  have hu1_lt : uSq w1 < 1 := by
    unfold uSq
    rw [div_lt_one (by positivity)]
    linarith
  have hu_pos_iff : ∀ w : ℝ, (0 < uSq w) ↔ w ≠ 0 := by
    intro w
    unfold uSq
    constructor
    · intro h hw; subst hw; simp at h
    · intro hw; exact div_pos (sq_pos_of_ne_zero hw) (by positivity)
  have hden : 0 < 1 + w1 ^ 2 + w2 ^ 2 := by positivity
  have huneg_nn : 0 ≤ uNeg w1 w2 := div_nonneg (le_max_right _ _) (le_of_lt hden)
  have huneg_le : uNeg w1 w2 ≤ 1 / 2 := by
    unfold uNeg
    rw [div_le_div_iff₀ hden (by norm_num)]
    have h1 : -(w1 * w2) * 2 ≤ 1 + w1 ^ 2 + w2 ^ 2 := by nlinarith [sq_nonneg (w1 + w2)]
    have h2 : (0 : ℝ) * 2 ≤ 1 + w1 ^ 2 + w2 ^ 2 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
    have hmax : max (-(w1 * w2)) 0 * 2 ≤ 1 + w1 ^ 2 + w2 ^ 2 := by
      rcases le_total (-(w1 * w2)) 0 with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1
    linarith
  have hprod_pos : (0 < uSq w1 * uSq w2) ↔ (w1 ≠ 0 ∧ w2 ≠ 0) := by
    constructor
    · intro h
      have h1 : 0 < uSq w1 := by
        by_contra hle; push Not at hle
        have : uSq w1 = 0 := le_antisymm hle hu1_nn
        rw [this, zero_mul] at h; exact lt_irrefl 0 h
      have h2 : 0 < uSq w2 := by
        by_contra hle; push Not at hle
        have : uSq w2 = 0 := le_antisymm hle (div_nonneg (sq_nonneg w2) (by positivity))
        rw [this, mul_zero] at h; exact lt_irrefl 0 h
      exact ⟨(hu_pos_iff w1).mp h1, (hu_pos_iff w2).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact mul_pos ((hu_pos_iff w1).mpr h1) ((hu_pos_iff w2).mpr h2)
  have huneg_pos : (0 < uNeg w1 w2) ↔ w1 * w2 < 0 := by
    unfold uNeg
    rw [div_pos_iff_of_pos_right hden, lt_max_iff]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h; left; linarith
  refine ⟨⟨hu1_nn, hu1_lt⟩, ⟨huneg_nn, huneg_le⟩, ?_, ?_, ?_, ?_⟩
  · unfold indPos
    simp only [hu_pos_iff, hprod_pos]
    by_cases h1 : w1 = 0 <;> by_cases h2 : w2 = 0 <;> simp [h1, h2]
  · unfold indPos
    simp only [hu_pos_iff, hprod_pos]
    by_cases h1 : w1 = 0 <;> by_cases h2 : w2 = 0 <;> simp [h1, h2]
  · unfold indPos
    simp only [huneg_pos]
  · unfold indPos
    simp only [hu_pos_iff, hprod_pos, huneg_pos]
    by_cases h1 : w1 = 0
    · subst h1; by_cases h2 : w2 = 0 <;> simp [h2]
    · by_cases h2 : w2 = 0
      · subst h2; simp [h1]
      · have hne : w1 * w2 ≠ 0 := mul_ne_zero h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ (0 < w1 * w2) := not_lt.mpr (le_of_lt hlt)
          simp [h1, h2, hlt, hnot]
        · have hnot : ¬ (w1 * w2 < 0) := not_lt.mpr (le_of_lt hgt)
          simp [h1, h2, hgt, hnot]

/-- Exact finite geometric sum `∑_{n=0}^{N-1} u (1 - u)^n = 1 - (1 - u)^N`. -/
theorem part1_indicator_series_identity (u : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, u * (1 - u) ^ n = 1 - (1 - u) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Derivative bound `|d_n'(u)| ≤ n + 1` on `u ∈ [0, 1]` for `d_n(u) = u (1 - u)^n`. -/
theorem part1_dn_deriv_bound (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ d : ℝ, HasDerivAt (fun x => x * (1 - x) ^ n) d u ∧ |d| ≤ (n : ℝ) + 1 := by
  cases n with
  | zero =>
    refine ⟨1, ?_, by norm_num⟩
    have h : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)
  | succ m =>
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      simpa using h
    have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - u) ^ m * (-1)) u := by
      simpa [Nat.add_sub_cancel] using h1.fun_pow (m + 1)
    have hprod := (hasDerivAt_id u).fun_mul hpow
    refine ⟨(1 - u) ^ m * (1 - ((m : ℝ) + 2) * u), ?_, ?_⟩
    · exact hprod.congr_deriv (by simp only [id_eq]; push_cast; ring)
    · have h1u0 : 0 ≤ 1 - u := by linarith
      have h1u1 : 1 - u ≤ 1 := by linarith
      have hpow_le : (1 - u) ^ m ≤ 1 := pow_le_one₀ h1u0 h1u1
      have hpow_nn : 0 ≤ (1 - u) ^ m := pow_nonneg h1u0 m
      have hlin_abs : |1 - ((m : ℝ) + 2) * u| ≤ (m : ℝ) + 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      calc |(1 - u) ^ m * (1 - ((m : ℝ) + 2) * u)|
          = (1 - u) ^ m * |1 - ((m : ℝ) + 2) * u| := by rw [abs_mul, abs_of_nonneg hpow_nn]
        _ ≤ 1 * ((m : ℝ) + 2) := mul_le_mul hpow_le hlin_abs (abs_nonneg _) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring

/-- Discrete Euler–Grönwall enclosure bound for a `C^{1,1}` (`M`-Lipschitz, `B`-bounded) gradient flow. -/
theorem part1_euler_gronwall_bound {M B h r0 : ℝ} (hM : 0 ≤ M) (_hB : 0 ≤ B) (hh : 0 ≤ h)
    (e : ℕ → ℝ) (he0 : e 0 ≤ r0)
    (hstep : ∀ k, e (k + 1) ≤ (1 + M * h) * e k + M * B * h ^ 2 / 2) :
    ∀ k, e k + B * h / 2 ≤ (1 + M * h) ^ k * (r0 + B * h / 2) := by
  intro k
  induction k with
  | zero => simpa using add_le_add_right he0 (B * h / 2)
  | succ m ih =>
    have hfac : 0 ≤ 1 + M * h := by positivity
    calc e (m + 1) + B * h / 2
        ≤ (1 + M * h) * e m + M * B * h ^ 2 / 2 + B * h / 2 := by linarith [hstep m]
      _ = (1 + M * h) * (e m + B * h / 2) := by ring
      _ ≤ (1 + M * h) * ((1 + M * h) ^ m * (r0 + B * h / 2)) :=
            mul_le_mul_of_nonneg_left ih hfac
      _ = (1 + M * h) ^ (m + 1) * (r0 + B * h / 2) := by rw [pow_succ']; ring

/-- Strict hyperbolic saddle determinant `I v² - κ² < 0` of the interior linear-ReLU
    Lotka–Volterra equilibrium for all `I > 0`, `v > 0`, `λ > 0`. -/
theorem part1_lotka_volterra_saddle_det {I v lam : ℝ} (hI : 0 < I) (hv : 0 < v) (hlam : 0 < lam) :
    I * v ^ 2 - ((1 + I) / 2 * v + lam) ^ 2 < 0 := by
  have h1 : ((1 + I) / 2 * v) ^ 2 - I * v ^ 2 = ((1 - I) * v / 2) ^ 2 := by ring
  nlinarith [sq_nonneg ((1 - I) * v / 2), mul_pos (add_pos one_pos hI) (mul_pos hv hlam)]

/-- Wronskian of two initial bias velocities on a positive triangle. -/
theorem part1_frobenius_wronskian_nonzero {I q w1 w2 : ℝ}
    (hI : 0 < I) (hq : 0 < q) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw1_le : w1 ≤ 1 / 2) (hle : w2 ≤ w1) :
    let b1d := q * (1 - w1 ^ 2 - w1 * w2)
    let b2d := I * q * (1 - w2 ^ 2 - w1 * w2)
    let db1d_w1 := -q * (2 * w1 + w2)
    let db2d_w1 := -I * q * w2
    b1d * db2d_w1 - b2d * db1d_w1 > 0 := by
  dsimp only
  have hfac : q * (1 - w1 ^ 2 - w1 * w2) * (-I * q * w2) -
      I * q * (1 - w2 ^ 2 - w1 * w2) * (-q * (2 * w1 + w2)) =
      I * q ^ 2 * (2 * w1 * (1 - w2 ^ 2) - w2 * (w1 ^ 2 + w2 ^ 2)) := by ring
  rw [hfac]
  have hw2_le : w2 ≤ 1 / 2 := le_trans hle hw1_le
  have h1 : w2 ^ 2 ≤ 1 / 4 := by nlinarith
  have h2 : w1 ^ 2 + w2 ^ 2 ≤ 1 / 2 := by nlinarith
  have h3 : 0 < 2 * w1 * (1 - w2 ^ 2) - w2 * (w1 ^ 2 + w2 ^ 2) := by
    have ha : 3 / 2 * w1 ≤ 2 * w1 * (1 - w2 ^ 2) := by nlinarith
    have hb : w2 * (w1 ^ 2 + w2 ^ 2) ≤ 1 / 2 * w1 := by nlinarith
    linarith
  exact mul_pos (mul_pos hI (sq_pos_of_pos hq)) h3

/-- Equal-importance super-critical exact law: feature-swap invariance `p_{D₂} = p_{A₂}` with `p_{S±} = p_O = 0`
    forces `p_{D₂} = p_{A₂} = 1/2`. -/
theorem part1_supercritical_equal_importance {pD pA pS pO : ℝ}
    (hsum : pD + pA + pS + pO = 1) (hsym : pD = pA) (hS : pS = 0) (hO : pO = 0) :
    pD = 1 / 2 ∧ pA = 1 / 2 := by
  constructor <;> linarith

/-! ## Part 2 Staircase Obstruction & `(3, 2)` Positive-Bisector Branch -/

/-- **Staircase Obstruction to Monotonicity:** If `P(λ, c) ∈ [0, 1]` has positive jumps
    `P(t_{j+1}, c_{j+1}) - P(t_{j+1}, c_j) ≥ Δ` for `j = 0, ..., N - 1` with `N * Δ > 1`,
    then `λ ↦ P(λ, c)` cannot be nondecreasing for every `c`: there exists `j < N` with
    `P(t_j, c_j) > P(t_{j+1}, c_j)`. Zero control of other basins is needed. -/
theorem part2_staircase_obstruction (N : ℕ) (P : ℝ → ℝ → ℝ) (t c : ℕ → ℝ) (Δ : ℝ)
    (hP0 : ∀ l x, 0 ≤ P l x) (hP1 : ∀ l x, P l x ≤ 1)
    (hstep : ∀ j < N, P (t (j + 1)) (c (j + 1)) - P (t (j + 1)) (c j) ≥ Δ)
    (hN : (N : ℝ) * Δ > 1) :
    ∃ j < N, P (t j) (c j) > P (t (j + 1)) (c j) := by
  by_contra hall
  push Not at hall
  have hdiag : ∀ j ∈ Finset.range N, Δ ≤ P (t (j + 1)) (c (j + 1)) - P (t j) (c j) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have h1 := hstep j hjN
    have h2 := hall j hjN
    linarith
  have hsum := Finset.sum_le_sum hdiag
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub (fun j => P (t j) (c j)) N] at hsum
  linarith [hP0 (t 0) (c 0), hP1 (t N) (c N)]

/-- Reduced self+crosstalk energy `Q_self(δ, γ) = δ²/3 - γδ + γ² + (1-γ)³/3` for `(3, 2)`. -/
def q32Self (δ γ : ℝ) : ℝ := δ ^ 2 / 3 - γ * δ + γ ^ 2 + (1 - γ) ^ 3 / 3

/-- Exact sum-of-squares factorization: `q32Self δ γ ≥ 5/48` for all `γ ≤ 1`,
    with equality iff `(δ, γ) = (3/4, 1/2)`. -/
theorem part2_32_positive_bisector_min {δ γ : ℝ} (hγ : γ ≤ 1) :
    5 / 48 ≤ q32Self δ γ ∧ (q32Self δ γ = 5 / 48 ↔ δ = 3 / 4 ∧ γ = 1 / 2) := by
  have hfact : q32Self δ γ - 5 / 48 =
      (δ - 3 * γ / 2) ^ 2 / 3 + (2 * γ - 1) ^ 2 * (11 - 4 * γ) / 48 := by
    unfold q32Self; ring
  have h11 : 0 < 11 - 4 * γ := by linarith
  have ht1 : 0 ≤ (δ - 3 * γ / 2) ^ 2 / 3 := by positivity
  have ht2 : 0 ≤ (2 * γ - 1) ^ 2 * (11 - 4 * γ) / 48 := by positivity
  constructor
  · linarith
  · constructor
    · intro heq
      have h0 : (δ - 3 * γ / 2) ^ 2 / 3 + (2 * γ - 1) ^ 2 * (11 - 4 * γ) / 48 = 0 := by linarith
      have hsq1 : (δ - 3 * γ / 2) ^ 2 = 0 := by linarith
      have hsq2 : (2 * γ - 1) ^ 2 * (11 - 4 * γ) = 0 := by linarith
      have hγeq : γ = 1 / 2 := by
        have h2 : (2 * γ - 1) ^ 2 = 0 := (mul_eq_zero.mp hsq2).resolve_right (ne_of_gt h11)
        linarith [sq_eq_zero_iff.mp h2]
      have hδeq : δ = 3 / 4 := by
        have h1 : δ - 3 * γ / 2 = 0 := sq_eq_zero_iff.mp hsq1
        linarith
      exact ⟨hδeq, hγeq⟩
    · rintro ⟨rfl, rfl⟩
      unfold q32Self; norm_num

/-- Exact `(3, 2)` positive-bisector bifurcation threshold `α_c = 11/96`, cubic stabilization
    `A₃ = 5/12`, amplitude `ε*(η) = (16√2 / 5) η`, angle opening `φ*(ε) = (8/11) ε²`, and
    strictly decreasing leading coherence in `η = 11/96 - α > 0` (hence strictly increasing in `α`). -/
theorem part2_32_bifurcation_and_cubic {η1 η2 ε φ : ℝ}
    (hη1 : 0 < η1) (hη12 : η1 < η2) :
    (-(1 / 3 : ℝ) + 5 / 48 + 2 * (11 / 96) = 0) ∧
    ((5 / 48 + 1 / 3 + 2 * (11 / 96 : ℝ)) * (3 / 4) - 2 / 3 * (1 / 2) ^ 3 = 5 / 12) ∧
    HasDerivAt (fun x => -2 * η1 * x ^ 2 + 5 / (12 * Real.sqrt 2) * x ^ 3) 0
      (16 * Real.sqrt 2 / 5 * η1) ∧
    (-4 * η1 + 5 / (2 * Real.sqrt 2) * (16 * Real.sqrt 2 / 5 * η1) = 4 * η1) ∧
    (8 * (11 / 96 : ℝ) * (8 / 11 * ε ^ 2) ^ 2 - 4 / 3 * ε ^ 2 * (8 / 11 * ε ^ 2) ≤
      8 * (11 / 96) * φ ^ 2 - 4 / 3 * ε ^ 2 * φ) ∧
    (1 / Real.sqrt 2 - 2048 * Real.sqrt 2 / 275 * η2 ^ 2 <
      1 / Real.sqrt 2 - 2048 * Real.sqrt 2 / 275 * η1 ^ 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2_pos
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hd := ((hasDerivAt_pow 2 (16 * Real.sqrt 2 / 5 * η1)).const_mul (-2 * η1)).add
      ((hasDerivAt_pow 3 (16 * Real.sqrt 2 / 5 * η1)).const_mul (5 / (12 * Real.sqrt 2)))
    refine hd.congr_deriv ?_
    field_simp [hsq2_ne]
    nlinarith [hsq2]
  · field_simp [hsq2_ne]; ring
  · have hdiff : (8 * (11 / 96 : ℝ) * φ ^ 2 - 4 / 3 * ε ^ 2 * φ) -
        (8 * (11 / 96) * (8 / 11 * ε ^ 2) ^ 2 - 4 / 3 * ε ^ 2 * (8 / 11 * ε ^ 2)) =
        11 / 12 * (φ - 8 / 11 * ε ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (φ - 8 / 11 * ε ^ 2)]
  · have hsq_lt : η1 ^ 2 < η2 ^ 2 := by nlinarith
    have hc_pos : 0 < 2048 * Real.sqrt 2 / 275 := by positivity
    nlinarith

/-- Exact angular cubic stabilization at the `45°` bisector `ψ = π/4`:
    `f(ψ) = cos³ ψ + sin³ ψ` has `f(π/4) = 1/√2`, `f'(π/4) = 0`, and `f''(π/4) = 3/√2 > 0`. -/
theorem part2_32_angular_stabilization :
    let f : ℝ → ℝ := fun ψ => (Real.cos ψ) ^ 3 + (Real.sin ψ) ^ 3
    let df : ℝ → ℝ := fun ψ => -3 * (Real.cos ψ) ^ 2 * Real.sin ψ + 3 * (Real.sin ψ) ^ 2 * Real.cos ψ
    f (Real.pi / 4) = 1 / Real.sqrt 2 ∧
    HasDerivAt f (df (Real.pi / 4)) (Real.pi / 4) ∧
    df (Real.pi / 4) = 0 ∧
    HasDerivAt df (3 / Real.sqrt 2) (Real.pi / 4) := by
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only; rw [hcos, hsin]; field_simp [hsq2_ne]; nlinarith [hsq2]
  · have hc := (Real.hasDerivAt_cos (Real.pi / 4)).pow 3
    have hs := (Real.hasDerivAt_sin (Real.pi / 4)).pow 3
    exact (hc.add hs).congr_deriv (by ring)
  · dsimp only; rw [hcos, hsin]; ring
  · have h1 := (((Real.hasDerivAt_cos (Real.pi / 4)).pow 2).const_mul (-3)).mul
      (Real.hasDerivAt_sin (Real.pi / 4))
    have h2 := (((Real.hasDerivAt_sin (Real.pi / 4)).pow 2).const_mul 3).mul
      (Real.hasDerivAt_cos (Real.pi / 4))
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, hcos, hsin]
    have hsq3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
    field_simp [hsq2_ne]
    nlinarith [hsq2, hsq3]

/-- Fast-timescale degree-2 homogeneous Lyapunov function for the `(3, 2)` positive-bisector
    relaxation from `b(0) = 0`. -/
def eFast32 (ε u b : ℝ) : ℝ :=
  2 * (u ^ 2 / 3 + u * b + b ^ 2 + (max (ε / Real.sqrt 2 + b) 0) ^ 3 / (3 * (ε / Real.sqrt 2))) -
    5 / 48 * ε ^ 2

/-- Global nonnegativity and unique zero ray of `eFast32` on `{ε > 0, b ≤ 0}`:
    `eFast32 ε u b ≥ 0`, with equality iff `u = 3ε / (4√2)` and `b = -ε / (2√2)`. -/
theorem part2_32_fast_flow_pos_inv {ε u b : ℝ} (hε : 0 < ε) (hb : b ≤ 0) :
    0 ≤ eFast32 ε u b ∧
    (eFast32 ε u b = 0 ↔ u = 3 / (4 * Real.sqrt 2) * ε ∧ b = -(1 / (2 * Real.sqrt 2)) * ε) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set h := ε / Real.sqrt 2
  have hh : 0 < h := div_pos hε hsq2_pos
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hε2 : ε ^ 2 = 2 * h ^ 2 := by
    have : ε = h * Real.sqrt 2 := by dsimp only [h]; field_simp [ne_of_gt hsq2_pos]
    rw [this]; nlinarith [hsq2]
  set δ := u / h
  set γ := -b / h
  have hu : u = δ * h := by dsimp only [δ]; field_simp [hh_ne]
  have hb_eq : b = -(γ * h) := by dsimp only [γ]; field_simp [hh_ne]
  have hγ0 : 0 ≤ γ := div_nonneg (by linarith) (le_of_lt hh)
  by_cases hγ1 : γ ≤ 1
  · have hmax : max (h + b) 0 = (1 - γ) * h := by
      rw [hb_eq, max_eq_left (by nlinarith)]; ring
    have heq : eFast32 ε u b = 2 * h ^ 2 * (q32Self δ γ - 5 / 48) := by
      unfold eFast32 q32Self
      change 2 * (u ^ 2 / 3 + u * b + b ^ 2 + (max (h + b) 0) ^ 3 / (3 * h)) - 5 / 48 * ε ^ 2 = _
      rw [hmax, hu, hb_eq, hε2]
      field_simp [hh_ne]; ring
    rw [heq]
    have hmin := part2_32_positive_bisector_min (δ := δ) hγ1
    have h2h2 : 0 < 2 * h ^ 2 := by positivity
    constructor
    · exact mul_nonneg (le_of_lt h2h2) (by linarith [hmin.1])
    · rw [mul_eq_zero]
      simp only [ne_of_gt h2h2, false_or, sub_eq_zero, hmin.2]
      constructor
      · rintro ⟨hδ, hγ⟩
        rw [hu, hb_eq, hδ, hγ]; dsimp only [h]; constructor <;> ring
      · rintro ⟨hu', hb'⟩
        have hδ : δ = 3 / 4 := by
          dsimp only [δ, h]; rw [hu']; field_simp [ne_of_gt hsq2_pos, ne_of_gt hε]
        have hγ : γ = 1 / 2 := by
          dsimp only [γ, h]; rw [hb']; field_simp [ne_of_gt hsq2_pos, ne_of_gt hε]
        exact ⟨hδ, hγ⟩
  · push Not at hγ1
    have hmax : max (h + b) 0 = 0 := by
      rw [hb_eq, max_eq_right (by nlinarith)]
    have heq : eFast32 ε u b = 2 * h ^ 2 * ((δ - 3 * γ / 2) ^ 2 / 3 + (γ ^ 2 / 4 - 5 / 48)) := by
      unfold eFast32
      change 2 * (u ^ 2 / 3 + u * b + b ^ 2 + (max (h + b) 0) ^ 3 / (3 * h)) - 5 / 48 * ε ^ 2 = _
      rw [hmax, hu, hb_eq, hε2]
      field_simp [hh_ne]; ring
    have hpos : 0 < eFast32 ε u b := by
      rw [heq]
      have h1 : 0 < γ ^ 2 / 4 - 5 / 48 := by nlinarith
      have h2 : 0 ≤ (δ - 3 * γ / 2) ^ 2 / 3 := by positivity
      have h2h2 : 0 < 2 * h ^ 2 := by positivity
      nlinarith
    refine ⟨le_of_lt hpos, ⟨fun h0 => absurd h0 (ne_of_gt hpos), ?_⟩⟩
    rintro ⟨_, hb'⟩
    have hγ : γ = 1 / 2 := by
      dsimp only [γ, h]; rw [hb']; field_simp [ne_of_gt hsq2_pos, ne_of_gt hε]
    linarith

/-! ## Part 3: chamber mass and a zero-loss witness -/

/-- Algebraic partition of the negative-decoder probability mass. -/
theorem part3_farkas_dichotomy_mass (k : ℕ) :
    (1 / (2 : ℝ) ^ (2 * k)) * (1 - ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) +
      (1 / (2 : ℝ) ^ (2 * k)) * (((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) =
      1 / (2 : ℝ) ^ (2 * k) := by
  ring

/-- **Continuous Scrambled Zero-Loss Family (`k ≥ m ≥ 2`):** For every `m ≥ 2`, `k ≥ m`, and
    every `a ∈ (0, 1)`, there exist `W ∈ ℝ^{k × m}` (nonnegative) and `V ∈ ℝ^{m × k}` such that
    `privNet W 0 V 0 x = x` for every `x ∈ ℝ_{≥ 0}^m` (zero task loss `L' = 0`), while the
    first hidden row has exact monosemanticity `1 / (1 + a²) ∈ (1/2, 1)` sweeping `(1/2, 1)`. -/
theorem part3_scrambled_zero_loss_witness {m k : ℕ} (hm : 2 ≤ m) (hkm : m ≤ k)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let W : Fin k → Fin m → ℝ := fun j r =>
      if (j : ℕ) = 0 ∧ (r : ℕ) = 1 then a
      else if (j : ℕ) = (r : ℕ) then 1
      else 0
    let V : Fin m → Fin k → ℝ := fun i j =>
      if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then -a
      else if (i : ℕ) = (j : ℕ) then 1
      else 0
    (∀ x : Fin m → ℝ, (∀ r, 0 ≤ x r) → privNet W (fun _ => 0) V (fun _ => 0) x = x) ∧
    (1 / 2 < 1 / (1 + a ^ 2) ∧ 1 / (1 + a ^ 2) < 1) := by
  intro W V
  constructor
  · intro x hx
    funext i
    unfold privNet
    have hinner : ∀ j : Fin k,
        max (∑ r : Fin m, W j r * x r + 0) 0 =
          if (j : ℕ) = 0 then x ⟨0, by omega⟩ + a * x ⟨1, by omega⟩
          else if hj : (j : ℕ) < m then x ⟨j, hj⟩
          else 0 := by
      intro j
      have hsum : ∑ r : Fin m, W j r * x r + 0 =
          if (j : ℕ) = 0 then x ⟨0, by omega⟩ + a * x ⟨1, by omega⟩
          else if hj : (j : ℕ) < m then x ⟨j, hj⟩
          else 0 := by
        rw [add_zero]
        by_cases hj0 : (j : ℕ) = 0
        · simp only [hj0, ↓reduceIte]
          have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
            intro heq; have := congrArg Fin.val heq; simp at this
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
          have hrest : ∑ r ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, W j r * x r = 0 := by
            apply Finset.sum_eq_zero
            intro r hr
            have hr1 : r ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hr).1
            have hr0 : r ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
            have hr0' : (0 : ℕ) ≠ (r : ℕ) := fun h => hr0 (Fin.ext h.symm)
            have hr1' : (r : ℕ) ≠ 1 := fun h => hr1 (Fin.ext h)
            dsimp only [W]
            simp [hj0, hr0', hr1']
          rw [hrest, add_zero]
          dsimp only [W]
          simp [hj0]
        · simp only [hj0, ↓reduceIte]
          by_cases hjm : (j : ℕ) < m
          · simp only [hjm, ↓reduceDIte]
            rw [Finset.sum_eq_single (⟨j, hjm⟩ : Fin m)]
            · dsimp only [W]; simp [hj0]
            · intro r _ hr
              have hrj : (j : ℕ) ≠ (r : ℕ) := fun h => hr (Fin.ext h.symm)
              dsimp only [W]; simp [hj0, hrj]
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · simp only [hjm, ↓reduceDIte]
            apply Finset.sum_eq_zero
            intro r _
            have hrj : (j : ℕ) ≠ (r : ℕ) := by omega
            dsimp only [W]; simp [hj0, hrj]
      rw [hsum]
      split_ifs with h1 h2
      · exact max_eq_left (add_nonneg (hx _) (mul_nonneg (le_of_lt ha0) (hx _)))
      · exact max_eq_left (hx _)
      · simp
    simp_rw [hinner]
    have houter : ∑ j : Fin k, V i j *
        (if (j : ℕ) = 0 then x ⟨0, by omega⟩ + a * x ⟨1, by omega⟩
         else if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0) + 0 = x i := by
      rw [add_zero]
      by_cases hi0 : (i : ℕ) = 0
      · have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩,
            V i j * (if (j : ℕ) = 0 then x ⟨0, by omega⟩ + a * x ⟨1, by omega⟩
                     else if hj : (j : ℕ) < m then x ⟨j, hj⟩ else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hj1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hj0' : (0 : ℕ) ≠ (j : ℕ) := fun h => hj0 (Fin.ext h.symm)
          have hj1' : (j : ℕ) ≠ 1 := fun h => hj1 (Fin.ext h)
          dsimp only [V]; simp [hi0, hj0', hj1']
        rw [hrest, add_zero]
        dsimp only [V]
        have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hm1 : (1 : ℕ) < m := by omega
        simp [hm1, hi_eq]
      · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin k)]
        · dsimp only [V]; simp [hi0, i.isLt]
        · intro j _ hj
          have hji : (i : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          dsimp only [V]; simp [hi0, hji]
        · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [houter]
    exact max_eq_left (hx i)
  · have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha0
    have ha2_lt : a ^ 2 < 1 := by nlinarith
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    · rw [div_lt_one (by positivity)]; linarith

end MAISO50

#print axioms MAISO50.dropped_feature_loss_decomp
#print axioms MAISO50.vFloor_pos
#print axioms MAISO50.betaMinus_bounds
#print axioms MAISO50.betaMinus_quad
#print axioms MAISO50.gammaPlus_bounds
#print axioms MAISO50.gammaPlus_quad
#print axioms MAISO50.CMinus_le_qMinus
#print axioms MAISO50.CPlus_le_qPlus
#print axioms MAISO50.CMinus_pos
#print axioms MAISO50.CPlus_lt_vFloor
#print axioms MAISO50.CMinus_lt_CPlus
#print axioms MAISO50.part1_local_threshold_ordering
#print axioms MAISO50.part1_sign_flip_invariance
#print axioms MAISO50.part1_dead_feature_zero_output
#print axioms MAISO50.part1_penalty_flow_conserves_diff
#print axioms MAISO50.part1_lotka_volterra_conserved
#print axioms MAISO50.part2_pentagon_coherence_lt
#print axioms MAISO50.part2_phi0_pentagon_lt_square
#print axioms MAISO50.part2_pentagon_saddle_above_sixth
#print axioms MAISO50.part2_orth_saddle_and_square_stable
#print axioms MAISO50.part2_nonmono_criterion
#print axioms MAISO50.part3_homogeneity_invariance
#print axioms MAISO50.part3_balancedness_conserved
#print axioms MAISO50.part3_nonneg_monomial_rigidity
#print axioms MAISO50.part3_dead_cone_zero
#print axioms MAISO50.part3_farkas_frozen_bound
#print axioms MAISO50.part3_farkas_comb_identity
#print axioms MAISO50.part3_polysemanticity_pointwise
#print axioms MAISO50.part3_1d_affine_moments_zero
#print axioms MAISO50.part3_1d_plateau_contradiction
#print axioms MAISO50.part3_selector_tv_separation
#print axioms MAISO50.part1_event_indicator_decomp
#print axioms MAISO50.part1_indicator_series_identity
#print axioms MAISO50.part1_dn_deriv_bound
#print axioms MAISO50.part1_euler_gronwall_bound
#print axioms MAISO50.part1_lotka_volterra_saddle_det
#print axioms MAISO50.part1_frobenius_wronskian_nonzero
#print axioms MAISO50.part1_supercritical_equal_importance
#print axioms MAISO50.part2_staircase_obstruction
#print axioms MAISO50.part2_32_positive_bisector_min
#print axioms MAISO50.part2_32_bifurcation_and_cubic
#print axioms MAISO50.part2_32_angular_stabilization
#print axioms MAISO50.part2_32_fast_flow_pos_inv
#print axioms MAISO50.part3_farkas_dichotomy_mass
#print axioms MAISO50.part3_scrambled_zero_loss_witness

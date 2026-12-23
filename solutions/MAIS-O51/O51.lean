import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# MAIS-O51: Exact Regularized Phase Diagram of the (2, 1) Toy Model
Algebraic lemmas for MAIS-A4, Example 6.1. The analytic reduction and
the global sign test are proved in the accompanying mathematical note.
-/

open Real

noncomputable section

namespace MAISO51

/-! ## 1. Exact Model Primitives, Pure Baseline, Duality, and Gain Ratio -/

/-- Dropped-feature variance floor `v(S) = (1 - S)(1 + 3S) / 12`. -/
def vFloor (S : ℝ) : ℝ := (1 - S) * (1 + 3 * S) / 12

theorem vFloor_pos {S : ℝ} (h0 : 0 < S) (h1 : S < 1) : 0 < vFloor S := by
  unfold vFloor
  nlinarith

theorem vFloor_eq_q (S : ℝ) :
    vFloor S = (1 - S) / 3 - (1 - S) ^ 2 / 4 := by
  unfold vFloor
  ring

/-- Exact dropped-feature loss decomposes around `v(S)` with unique minimum at `max b 0 = (1 - S) / 2`. -/
theorem dropped_feature_loss_decomp (S b : ℝ) :
    S * (max b 0) ^ 2 + (1 - S) * ((max b 0) ^ 2 - max b 0 + 1 / 3) =
      vFloor S + (max b 0 - (1 - S) / 2) ^ 2 := by
  unfold vFloor
  ring

/-- Best pure-storage value is `min 1 I * v(S)`, strictly below double-drop `(1 + I) * v(S)`. -/
theorem pure_storage_comparison {I S : ℝ} (hI : 0 < I) (h0 : 0 < S) (h1 : S < 1) :
    min (I * vFloor S) (vFloor S) = min 1 I * vFloor S ∧
      min 1 I * vFloor S < (1 + I) * vFloor S := by
  have hv : 0 < vFloor S := vFloor_pos h0 h1
  constructor
  · by_cases h : 1 ≤ I
    · rw [min_eq_left h, one_mul, min_eq_right (by nlinarith)]
    · push Not at h
      rw [min_eq_right (le_of_lt h), min_eq_left (by nlinarith)]
  · have hmin : min 1 I ≤ 1 := min_le_left 1 I
    nlinarith

/-- Feature-swap duality across `I = 1`: `(I, S, lam)` maps to `(1/I, S, lam/I)`. -/
theorem feature_swap_duality {I lam h1 h2 u v : ℝ} (hI : I ≠ 0) :
    h1 + I * h2 + 2 * lam * u * v =
      I * (h2 + (1 / I) * h1 + 2 * (lam / I) * v * u) := by
  field_simp [hI]
  ring

/-- Comparison of a fixed mixed point with a pure baseline. -/
theorem gain_ratio_iff {pure L lam w1 w2 : ℝ} (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    L + 2 * lam * w1 ^ 2 * w2 ^ 2 < pure ↔
      lam < (pure - L) / (2 * w1 ^ 2 * w2 ^ 2) := by
  have hden : 0 < 2 * w1 ^ 2 * w2 ^ 2 := by positivity
  rw [lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-! ## 2. Exact 1D Kernel `phi_a(z)`, Unimodality, Monotone Curvature, and Linear Identity -/

/-- Exact 1D conditional risk `phi_a(z) = E_X[(X - ReLU(a X + z))^2]` on its three pieces. -/
def phiPos (a q z : ℝ) : ℝ :=
  z ^ 2 - q * (1 - a) * z + q * (1 - a) ^ 2 / 3

def phiMid (a q z : ℝ) : ℝ :=
  q * (1 - a) ^ 2 / 3 - q * (1 - a) * z + q * z ^ 2 + q * (1 + a) / (3 * a ^ 2) * z ^ 3

def phi (a q z : ℝ) : ℝ :=
  if 0 ≤ z then phiPos a q z
  else if -a ≤ z then phiMid a q z
  else q / 3

def dphiPos (a q z : ℝ) : ℝ := 2 * z - q * (1 - a)

def dphiMid (a q z : ℝ) : ℝ :=
  q * (-(1 - a) + 2 * z + (1 + a) / a ^ 2 * z ^ 2)

/-- C^1 gluing of `phi` and `dphi` across the knots `z = 0` and `z = -a`. -/
theorem phi_gluing {a q : ℝ} (ha : a ≠ 0) :
    phiMid a q 0 = phiPos a q 0 ∧
      dphiMid a q 0 = dphiPos a q 0 ∧
      phiMid a q (-a) = q / 3 ∧
      dphiMid a q (-a) = 0 := by
  unfold phiPos phiMid dphiPos dphiMid
  refine ⟨by ring, by ring, ?_, ?_⟩
  · field_simp [ha]; ring
  · field_simp [ha]; ring

/-- For `0 < a ≤ 1`, `phi_a(z) ≥ (1 - a)^2 v(S)` everywhere, with equality iff `z = q(1 - a)/2`. -/
theorem phi_ge_sq_vFloor {a S z : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hS0 : 0 < S) (hS1 : S < 1) :
    (1 - a) ^ 2 * vFloor S ≤ phi a (1 - S) z := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hv_eq : vFloor S = q / 3 - q ^ 2 / 4 := vFloor_eq_q S
  unfold phi
  split_ifs with h0 h1
  · unfold phiPos
    rw [hv_eq]
    have hsq : 0 ≤ (z - q * (1 - a) / 2) ^ 2 := sq_nonneg _
    nlinarith
  · unfold phiMid
    rw [hv_eq]
    have hstep : 0 ≤ q * (1 - a) ^ 2 / 3 - (1 - a) ^ 2 * (q / 3 - q ^ 2 / 4) := by
      have : q * (1 - a) ^ 2 / 3 - (1 - a) ^ 2 * (q / 3 - q ^ 2 / 4) = q ^ 2 * (1 - a) ^ 2 / 4 := by
        ring
      rw [this]; positivity
    have hzn : 0 ≤ -z := by linarith
    have hza : -z ≤ a := by linarith
    have ha2 : 0 < 3 * a ^ 2 := by positivity
    have hfactor :
        -q * (1 - a) * z + q * z ^ 2 + q * (1 + a) / (3 * a ^ 2) * z ^ 3 =
          q * (-z) * ((1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z)) / (3 * a ^ 2) := by
      field_simp [ne_of_gt ha0]; ring
    have hz2 : z ^ 2 ≤ a ^ 2 := by nlinarith
    have h1' : 0 ≤ (1 - a) * (3 * a ^ 2 - z ^ 2) := by nlinarith
    have h2' : 0 ≤ a * (-z) * (3 * a + 2 * z) := by
      have h3a : 0 ≤ 3 * a + 2 * z := by linarith
      positivity
    have hnum : 0 ≤ q * (-z) * ((1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z)) := by
      have : 0 ≤ (1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z) := by linarith
      positivity
    have hmid_nonneg : 0 ≤ -q * (1 - a) * z + q * z ^ 2 + q * (1 + a) / (3 * a ^ 2) * z ^ 3 := by
      rw [hfactor]; exact div_nonneg hnum (le_of_lt ha2)
    linarith
  · rw [hv_eq]
    have h1a : (1 - a) ^ 2 ≤ 1 := by nlinarith
    have hq_pos : 0 < q / 3 - q ^ 2 / 4 := by nlinarith
    nlinarith

/-- Strict inequality in `phi_ge_sq_vFloor` whenever `z ≠ q(1 - a)/2`. -/
theorem phi_gt_sq_vFloor_of_ne {a S z : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hS0 : 0 < S) (hS1 : S < 1) (hne : z ≠ (1 - S) * (1 - a) / 2) :
    (1 - a) ^ 2 * vFloor S < phi a (1 - S) z := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hv_eq : vFloor S = q / 3 - q ^ 2 / 4 := vFloor_eq_q S
  unfold phi
  split_ifs with h0 h1
  · unfold phiPos
    rw [hv_eq]
    have hsq : 0 < (z - q * (1 - a) / 2) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro hzero
      exact hne (by linarith)
    nlinarith
  · unfold phiMid
    rw [hv_eq]
    have hzn : 0 < -z := by linarith
    have ha2 : 0 < 3 * a ^ 2 := by positivity
    have hfactor :
        -q * (1 - a) * z + q * z ^ 2 + q * (1 + a) / (3 * a ^ 2) * z ^ 3 =
          q * (-z) * ((1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z)) / (3 * a ^ 2) := by
      field_simp [ne_of_gt ha0]; ring
    have hz2 : z ^ 2 ≤ a ^ 2 := by nlinarith
    have h1' : 0 ≤ (1 - a) * (3 * a ^ 2 - z ^ 2) := by nlinarith
    have h3a : 0 < 3 * a + 2 * z := by linarith
    have h2' : 0 < a * (-z) * (3 * a + 2 * z) := by positivity
    have hnum : 0 < q * (-z) * ((1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z)) := by
      have : 0 < (1 - a) * (3 * a ^ 2 - z ^ 2) + a * (-z) * (3 * a + 2 * z) := by linarith
      positivity
    have hmid_pos : 0 < -q * (1 - a) * z + q * z ^ 2 + q * (1 + a) / (3 * a ^ 2) * z ^ 3 := by
      rw [hfactor]; exact div_pos hnum ha2
    have hstep : 0 ≤ q * (1 - a) ^ 2 / 3 - (1 - a) ^ 2 * (q / 3 - q ^ 2 / 4) := by
      have : q * (1 - a) ^ 2 / 3 - (1 - a) ^ 2 * (q / 3 - q ^ 2 / 4) = q ^ 2 * (1 - a) ^ 2 / 4 := by
        ring
      rw [this]; positivity
    linarith
  · rw [hv_eq]
    have h1a : (1 - a) ^ 2 ≤ 1 := by nlinarith
    have hq_pos : 0 < q ^ 2 / 4 := by positivity
    have hq3 : 0 < q / 3 - q ^ 2 / 4 := by nlinarith
    nlinarith

/-- Curvature monotonicity of `phi_a`: `phi''` is strictly increasing on `(-a, 0)` and jumps up at `0`. -/
def ddphiMid (a q z : ℝ) : ℝ := 2 * q * (1 + (1 + a) / a ^ 2 * z)

theorem phi_curvature_monotone {a q z1 z2 : ℝ} (ha : 0 < a) (hq0 : 0 < q) (hq1 : q < 1)
    (h12 : z1 < z2) (hz2 : z2 < 0) :
    ddphiMid a q z1 < ddphiMid a q z2 ∧ ddphiMid a q z2 < 2 := by
  unfold ddphiMid
  have ha2 : 0 < (1 + a) / a ^ 2 := by positivity
  constructor
  · have hmul : (1 + a) / a ^ 2 * z1 < (1 + a) / a ^ 2 * z2 := mul_lt_mul_of_pos_left h12 ha2
    nlinarith
  · have : (1 + a) / a ^ 2 * z2 < 0 := mul_neg_of_pos_of_neg ha2 hz2
    nlinarith

/-- For every `a > 0`, `S ∈ (0, 1)`, and `z < 0`, the clipped branch `phiMid` lies strictly below
the quadratic continuation `phiPos` by `S z^2 + q(1+a)(-z)^3 / (3 a^2)`. -/
theorem phi_mid_lt_pos {a S z : ℝ} (ha : 0 < a) (hS0 : 0 < S) (hS1 : S < 1) (hz : z < 0) :
    phiMid a (1 - S) z < phiPos a (1 - S) z := by
  have hq : 0 < 1 - S := by linarith
  have hzn : 0 < -z := by linarith
  have hdiff : phiPos a (1 - S) z - phiMid a (1 - S) z =
      S * z ^ 2 + (1 - S) * (1 + a) * (-z) ^ 3 / (3 * a ^ 2) := by
    unfold phiPos phiMid
    field_simp [ne_of_gt ha]
    ring
  have hpos : 0 < S * z ^ 2 + (1 - S) * (1 + a) * (-z) ^ 3 / (3 * a ^ 2) := by positivity
  linarith

/-- Reflected domination around `z_* = q(1 - a)/2` for `0 < a ≤ 1`:
`phi(z_* - u) ≤ phi(z_* + u)` for all `u ≥ 0`, strictly whenever `z_* - u < 0`. -/
theorem phi_reflected_domination {a S u : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hS0 : 0 < S) (hS1 : S < 1) (hu : 0 ≤ u) :
    phi a (1 - S) ((1 - S) * (1 - a) / 2 - u) ≤
      phi a (1 - S) ((1 - S) * (1 - a) / 2 + u) := by
  set q := 1 - S
  set z0 := q * (1 - a) / 2
  have hq0 : 0 < q := by linarith
  have hz0_nonneg : 0 ≤ z0 := by positivity
  have hzr_nonneg : 0 ≤ z0 + u := by linarith
  have hparab : phiPos a q (z0 - u) = phiPos a q (z0 + u) := by
    unfold phiPos; dsimp only [z0]; ring
  unfold phi
  rw [if_pos hzr_nonneg]
  split_ifs with h1 h2
  · exact le_of_eq hparab
  · have hlt := phi_mid_lt_pos ha0 hS0 hS1 (by linarith : z0 - u < 0)
    rw [← hparab]
    exact le_of_lt hlt
  · have hlt_ma : phiMid a q (-a) < phiPos a q (-a) :=
      phi_mid_lt_pos ha0 hS0 hS1 (by linarith)
    have hma_eq : phiMid a q (-a) = q / 3 := (phi_gluing (ne_of_gt ha0)).2.2.1
    have hmono : phiPos a q (-a) < phiPos a q (z0 - u) := by
      unfold phiPos
      have h1' : z0 - u < -a := by linarith
      have h2' : -a + (z0 - u) < 2 * z0 := by linarith
      have hdiff : phiPos a q (z0 - u) - phiPos a q (-a) =
          ((-a) - (z0 - u)) * (2 * z0 - (-a) - (z0 - u)) := by
        unfold phiPos; dsimp only [z0]; ring
      have hfac1 : 0 < (-a) - (z0 - u) := by linarith
      have hfac2 : 0 < 2 * z0 - (-a) - (z0 - u) := by linarith
      have hprod : 0 < ((-a) - (z0 - u)) * (2 * z0 - (-a) - (z0 - u)) := mul_pos hfac1 hfac2
      unfold phiPos at hdiff
      linarith
    linarith

/-- Exact rank-1 linear autoencoder lower bound eliminating unclipped (`UU`) and same-sign unclipped solutions. -/
theorem rank1_linear_lower_bound (I u v : ℝ) :
    ((1 - u) ^ 2 + u * v) + I * (u * v + (1 - v) ^ 2) - I =
      (1 - I) * ((1 - u) ^ 2 + u * v) + I * (u + v - 1) ^ 2 := by
  ring

theorem rank1_linear_strict_for_I_lt_one {I u v : ℝ} (hI0 : 0 < I) (hI1 : I < 1)
    (hu : 0 < u) (hv : 0 < v) :
    I < ((1 - u) ^ 2 + u * v) + I * (u * v + (1 - v) ^ 2) := by
  have h := rank1_linear_lower_bound I u v
  have h1 : 0 < (1 - I) * ((1 - u) ^ 2 + u * v) := by
    have : 0 < (1 - u) ^ 2 + u * v := by nlinarith [sq_nonneg (1 - u)]
    nlinarith
  have h2 : 0 ≤ I * (u + v - 1) ^ 2 := by positivity
  linarith

/-! ## 3. Identities for the bias and cell reductions -/

/-- Conditional first-order bias integrand `psi_0(t) = ∫_t^1 ((a - 1)x - a t) dx` for `b ≤ 0`. -/
def psi0 (a t : ℝ) : ℝ := (t - 1) * (a * t - a + t + 1) / 2

/-- Conditional scaling integrand `psi_1(t) = ∫_t^1 a(2x - t)((a - 1)x - a t) dx` for `b ≤ 0`. -/
def psi1 (a t : ℝ) : ℝ := -a * (t - 1) * (a * t ^ 2 - 5 * a * t + 4 * a - t ^ 2 - t - 4) / 6

/-- Exact polynomial identity eliminating all negative-bias regimes (`N`, `C`):
`psi_1(t) - a * psi_0(t) = a(a - 1)(1 - t)^3 / 6 > 0` for `a > 1` and `t ∈ [0, 1)`. -/
theorem bias_positivity_polynomial_identity (a t : ℝ) :
    psi1 a t - a * psi0 a t = a * (a - 1) * (1 - t) ^ 3 / 6 := by
  unfold psi0 psi1
  ring

theorem bias_positivity_strict {a t : ℝ} (ha : 1 < a) (ht : t < 1) :
    0 < psi1 a t - a * psi0 a t := by
  rw [bias_positivity_polynomial_identity]
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have ht1 : 0 < 1 - t := by linarith
  positivity

/-- For `a > 0`, `0 < q < 1`, the minimizer of the conditional risk. -/
def zStar (a q : ℝ) : ℝ :=
  if a ≤ 1 then q * (1 - a) / 2 else -a * (a - 1) / (a + 1)

theorem dphi_pos_right_of_zStar {a q z : ℝ} (ha : 0 < a) (hq0 : 0 < q)
    (hz : zStar a q < z) :
    (0 ≤ z → 0 < dphiPos a q z) ∧ (-a ≤ z ∧ z < 0 → 0 < dphiMid a q z) := by
  unfold zStar dphiPos dphiMid at *
  constructor
  · intro hz0
    by_cases ha1 : a ≤ 1
    · rw [if_pos ha1] at hz; linarith
    · push Not at ha1; nlinarith
  · rintro ⟨hza, hz0⟩
    by_cases ha1 : a ≤ 1
    · rw [if_pos ha1] at hz
      have : 0 ≤ q * (1 - a) / 2 := by nlinarith
      linarith
    · push Not at ha1
      rw [if_neg (not_le_of_gt ha1)] at hz
      have hfactor :
          -(1 - a) + 2 * z + (1 + a) / a ^ 2 * z ^ 2 =
            (a + z) * (a * (a - 1) + (a + 1) * z) / a ^ 2 := by
        field_simp [ne_of_gt ha]; ring
      rw [hfactor]
      have h1 : 0 < a + z := by
        have : -a < -a * (a - 1) / (a + 1) := by
          rw [lt_div_iff₀ (by linarith : 0 < a + 1)]
          nlinarith
        linarith
      have h2 : 0 < a * (a - 1) + (a + 1) * z := by
        have hmul := (div_lt_iff₀ (by linarith : 0 < a + 1)).mp hz
        linarith
      have ha2 : 0 < a ^ 2 := by positivity
      exact mul_pos hq0 (div_pos (mul_pos h1 h2) ha2)

/-- Positivity of the piecewise second derivative under the two sign hypotheses. -/
theorem bias_strict_convexity_criterion {S q c ddphi_b dphi_b dphi_bc : ℝ}
    (hS : 0 < S) (hq : 0 < q) (hc : 0 < c)
    (hdd : 0 < ddphi_b) (hd : dphi_bc < dphi_b) :
    0 < S * ddphi_b + (q / c) * (dphi_b - dphi_bc) := by
  have h1 : 0 < S * ddphi_b := mul_pos hS hdd
  have h2 : 0 < (q / c) * (dphi_b - dphi_bc) := mul_pos (div_pos hq hc) (by linarith)
  linarith

/-- Implications used in cell elimination for ordered weights `w1 ≥ w2 > 0` and positive biases `b1, b2 > 0`:
1. Feature 1 cannot be in `W` (`b1 - c > -a1`), eliminating `WU`, `WM`, `WW`.
2. Feature 1 in `U` (`(1+S)c ≤ q(1-a1)`) forces Feature 2 into `U` (`(1+S)c ≤ q(1-a2)`)
   and implies `2c ≤ q`, whereas Feature 2 in `W` requires `q < 2c`. -/
theorem cell_elimination_3cells {S a1 a2 c b1 b2 : ℝ}
    (hS0 : 0 < S) (hS1 : S < 1)
    (ha2 : 0 < a2) (hc_le : c ≤ a1) (ha_ord : a2 ≤ a1)
    (hb1 : 0 < b1) :
    (-a1 < b1 - c) ∧
      ((1 + S) * c ≤ (1 - S) * (1 - a1) →
        (1 + S) * c ≤ (1 - S) * (1 - a2) ∧ 2 * c ≤ 1 - S) ∧
      ((1 - S) * (1 - a2) / 2 ≤ b2 ∧ b2 < c - a2 → 1 - S < 2 * c) := by
  have hq : 0 < 1 - S := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · intro hU1
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hb2_lo, hb2_hi⟩
    nlinarith

/-! ## 4. Unequal-Importance Balance Obstruction (`I ≠ 1`) & Weight Risk Ordering -/

/-- Incompatibility of the tilt and scale equations at positive cross derivative. -/
theorem unequal_importance_balance_obstruction {I w lam dhda dhdc : ℝ}
    (hI0 : 0 < I) (hIne : I ≠ 1) (hw : 0 < w) (hlam : 0 ≤ lam) (hdc : 0 < dhdc)
    (htilt : (1 - I) * w ^ 2 * dhda = 0)
    (hscale : (1 + I) * w ^ 2 * (dhda + dhdc) + 4 * lam * w ^ 4 = 0) :
    False := by
  have h1I : 1 - I ≠ 0 := sub_ne_zero.mpr hIne.symm
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hw)
  have hda : dhda = 0 := by
    have hmul : ((1 - I) * w ^ 2) * dhda = 0 := htilt
    rcases mul_eq_zero.mp hmul with hcoef | hzero
    · exfalso; exact mul_ne_zero h1I hw2 hcoef
    · exact hzero
  rw [hda, zero_add] at hscale
  have hpos1 : 0 < (1 + I) * w ^ 2 * dhdc := by positivity
  have hnonneg2 : 0 ≤ 4 * lam * w ^ 4 := by positivity
  linarith

/-- Swapping `(w1, -w2)` with `(w2, -w1)` proves `h1 ≤ h2` at every global minimizer with `0 < I < 1`. -/
theorem weight_risk_ordering {I h1 h2 : ℝ} (hI : I < 1)
    (hopt : h1 + I * h2 ≤ h2 + I * h1) :
    h1 ≤ h2 := by
  nlinarith

/-! ## 5. Pure storage at large penalties -/

/-- Unit-importance universal pure-storage bound: for all `u, v > 0`, mixed loss + `2 v(S) u v`
strictly exceeds `v(S)` across all three cases (`u,v ≤ 1`; one `> 1`; both `> 1`). -/
theorem universal_pure_storage_bound_unit {vS u v h1 h2 : ℝ}
    (hvS : 0 < vS) (hu : 0 < u) (hv : 0 < v)
    (hh1_nonneg : 0 ≤ h1) (hh2_nonneg : 0 ≤ h2)
    (hh1_gt : u ≤ 1 → (1 - u) ^ 2 * vS < h1)
    (hh2_gt : v ≤ 1 → (1 - v) ^ 2 * vS < h2) :
    vS < h1 + h2 + 2 * vS * u * v := by
  by_cases hu1 : u ≤ 1
  · by_cases hv1 : v ≤ 1
    · have h1' := hh1_gt hu1
      have h2' := hh2_gt hv1
      have hid : (1 - u) ^ 2 * vS + (1 - v) ^ 2 * vS + 2 * vS * u * v =
          vS * (1 + (u + v - 1) ^ 2) := by ring
      have hsq : 0 ≤ (u + v - 1) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hv1
      have h1' := hh1_gt hu1
      have h2u_pos : 0 < 2 * vS * u := by positivity
      have h2uv : 2 * vS * u < 2 * vS * u * v := by nlinarith
      have hid : (1 - u) ^ 2 * vS + 2 * vS * u = vS * (1 + u ^ 2) := by ring
      have hu2 : 0 < u ^ 2 := by positivity
      nlinarith
  · push Not at hu1
    by_cases hv1 : v ≤ 1
    · have h2' := hh2_gt hv1
      have h2v_pos : 0 < 2 * vS * v := by positivity
      have h2uv : 2 * vS * v < 2 * vS * u * v := by nlinarith
      have hid : (1 - v) ^ 2 * vS + 2 * vS * v = vS * (1 + v ^ 2) := by ring
      have hv2 : 0 < v ^ 2 := by positivity
      nlinarith
    · push Not at hv1
      have h2vS_pos : 0 < 2 * vS := by positivity
      have huv_gt : 1 < u * v := by nlinarith
      have h2uv : 2 * vS < 2 * vS * u * v := by nlinarith
      nlinarith

/-- Weighted universal pure-storage bound for ALL `I > 0`, `S ∈ (0, 1)`, and `lam ≥ min(1, I) v(S)`. -/
theorem universal_pure_storage_bound_weighted {I S lam u v h1 h2 : ℝ}
    (hI : 0 < I) (hS0 : 0 < S) (hS1 : S < 1)
    (hlam : min 1 I * vFloor S ≤ lam)
    (hu : 0 < u) (hv : 0 < v)
    (hh1_nonneg : 0 ≤ h1) (hh2_nonneg : 0 ≤ h2)
    (hh1_gt : u ≤ 1 → (1 - u) ^ 2 * vFloor S < h1)
    (hh2_gt : v ≤ 1 → (1 - v) ^ 2 * vFloor S < h2) :
    min 1 I * vFloor S < h1 + I * h2 + 2 * lam * u * v := by
  have hvS : 0 < vFloor S := vFloor_pos hS0 hS1
  have hunit := universal_pure_storage_bound_unit hvS hu hv hh1_nonneg hh2_nonneg hh1_gt hh2_gt
  by_cases hI1 : I ≤ 1
  · rw [min_eq_right hI1] at hlam ⊢
    have h1I : I * h1 ≤ h1 := by nlinarith
    have hpen : 2 * (I * vFloor S) * u * v ≤ 2 * lam * u * v := by nlinarith [mul_pos hu hv]
    nlinarith
  · push Not at hI1
    rw [min_eq_left (le_of_lt hI1)] at hlam ⊢
    have h2I : h2 ≤ I * h2 := by nlinarith
    have hpen : 2 * vFloor S * u * v ≤ 2 * lam * u * v := by nlinarith [mul_pos hu hv]
    nlinarith

/-! ## 6. Boundary polynomial for the linear row -/

/-- Exact second-order Feature-1 cost `Q_S(delta, beta)` along `w1 = 1 + delta*eps, w2 = -eps, b1 = beta*eps`. -/
def QLocal (S d b : ℝ) : ℝ :=
  let q := 1 - S
  (4 / 3) * q * d ^ 2 + q * (2 * b - q) * d +
    S * b ^ 2 + (S * q / 3) * b ^ 3 + q ^ 2 * (b ^ 2 - b + 1 / 3)

/-- Reduced local cost after exact minimization over `delta`, attained at `delta*(b) = (3/8)(q - 2b)`. -/
def QLocalStar (S b : ℝ) : ℝ :=
  let q := 1 - S
  S * b ^ 2 + (S * q / 3) * b ^ 3 + q ^ 2 * (b ^ 2 - b + 1 / 3) -
    (3 * q / 16) * (q - 2 * b) ^ 2

theorem local_quadratic_exact_min (S d b : ℝ) :
    QLocal S d b = QLocalStar S b + (4 / 3) * (1 - S) * (d - (3 / 8) * ((1 - S) - 2 * b)) ^ 2 := by
  unfold QLocal QLocalStar
  ring

/-- Exact closed-form local bias root `beta_loc(S)` solving `d/db QLocalStar = 0`. -/
def betaLoc (S : ℝ) : ℝ :=
  let q := 1 - S
  let B := 2 - (7 / 2) * q + 2 * q ^ 2
  (-B + Real.sqrt (B ^ 2 + S * q ^ 3)) / (2 * S * q)

def CLoc (S : ℝ) : ℝ := QLocalStar S (betaLoc S)

theorem betaLoc_bounds {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    0 < betaLoc S ∧ betaLoc S < (1 - S) / 2 := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  set B := 2 - (7 / 2) * q + 2 * q ^ 2
  have hB : 0 < B := by
    have : B = 2 * (q - 7 / 8) ^ 2 + 15 / 32 := by ring
    nlinarith [sq_nonneg (q - 7 / 8)]
  have hden : 0 < 2 * S * q := by positivity
  have hrad_pos : 0 < B ^ 2 + S * q ^ 3 := by positivity
  have hsqrt_gt : B < Real.sqrt (B ^ 2 + S * q ^ 3) := by
    have hsq3 : 0 < S * q ^ 3 := by positivity
    have hlt : B ^ 2 < B ^ 2 + S * q ^ 3 := by linarith
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg B) hlt
    rwa [Real.sqrt_sq (le_of_lt hB)] at h1
  constructor
  · unfold betaLoc
    exact div_pos (by dsimp only [B, q] at hsqrt_gt; linarith) hden
  · unfold betaLoc
    rw [div_lt_iff₀ hden]
    have hgoal : Real.sqrt (B ^ 2 + S * q ^ 3) < B + S * q ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hexp : (B + S * q ^ 2) ^ 2 - (B ^ 2 + S * q ^ 3) =
          S * q ^ 2 * (4 * S ^ 2 + S * q ^ 2) := by
        dsimp only [B, q]; ring
      have hpos : 0 < S * q ^ 2 * (4 * S ^ 2 + S * q ^ 2) := by positivity
      linarith
    dsimp only [B, q] at hgoal
    have hmul : (1 - S) / 2 * (2 * S * (1 - S)) = S * (1 - S) ^ 2 := by ring
    linarith

/-- Factorization of the midpoint gap. -/
theorem vFloor_sub_QLocalStar_mid (S : ℝ) :
    vFloor S - QLocalStar S ((1 - S) / 2) = S * (1 - S) * (1 + S) ^ 3 / 24 := by
  unfold vFloor QLocalStar
  ring

theorem vFloor_sub_QLocalStar_mid_pos {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    0 < vFloor S - QLocalStar S ((1 - S) / 2) := by
  rw [vFloor_sub_QLocalStar_mid]
  have hq : 0 < 1 - S := by linarith
  have h1S : 0 < 1 + S := by linarith
  positivity

/-- The local minimum beats the pure variance. -/
theorem CLoc_lt_vFloor {S : ℝ} (hS0 : 0 < S) (hS1 : S < 1) :
    CLoc S < vFloor S := by
  set q := 1 - S
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  set b := betaLoc S
  have ⟨hb0, hbq⟩ := betaLoc_bounds hS0 hS1
  -- Show QLocalStar S b ≤ QLocalStar S (q / 2) via exact difference factorization!
  -- First prove b satisfies the quadratic equation S*q*b^2 + B*b - q^2/4 = 0.
  set B := 2 - (7 / 2) * q + 2 * q ^ 2
  have hB_pos : 0 < B := by
    have : B = 2 * (q - 7 / 8) ^ 2 + 15 / 32 := by ring
    nlinarith [sq_nonneg (q - 7 / 8)]
  have hquad : S * q * b ^ 2 + B * b - q ^ 2 / 4 = 0 := by
    have hsq : Real.sqrt (B ^ 2 + S * q ^ 3) ^ 2 = B ^ 2 + S * q ^ 3 :=
      Real.sq_sqrt (by positivity)
    have hden_pos : 0 < 2 * S * q := by positivity
    have hden : 2 * S * q ≠ 0 := ne_of_gt hden_pos
    have hb_eq : b = (-B + Real.sqrt (B ^ 2 + S * q ^ 3)) / (2 * S * q) := rfl
    have hdef : 2 * S * q * b + B = Real.sqrt (B ^ 2 + S * q ^ 3) := by
      rw [hb_eq]
      field_simp [hden]
      ring
    have hsq2 : (2 * S * q * b + B) ^ 2 = B ^ 2 + S * q ^ 3 := by
      rw [hdef, hsq]
    have hfac : (4 * S * q) * (S * q * b ^ 2 + B * b - q ^ 2 / 4) =
        (2 * S * q * b + B) ^ 2 - (B ^ 2 + S * q ^ 3) := by
      ring
    have hprod0 : (4 * S * q) * (S * q * b ^ 2 + B * b - q ^ 2 / 4) = 0 := by
      linarith
    have h4ne : 4 * S * q ≠ 0 := by positivity
    exact (mul_eq_zero.mp hprod0).resolve_left h4ne
  -- Compute QLocalStar S (q/2) - QLocalStar S b using hquad:
  -- For any cubic P(x) = (a3/3)x^3 + (a2/2)x^2 + a1 x + a0 with P'(b) = a3 b^2 + a2 b + a1 = 0,
  -- P(y) - P(b) = (y - b)^2 * (a3*(y + 2b)/3 + a2/2)!
  have hdiff : QLocalStar S (q / 2) - QLocalStar S b =
      (q / 2 - b) ^ 2 * ((S * q / 3) * (q / 2 + 2 * b) + B / 2) := by
    have hpoly :
        QLocalStar S (q / 2) - QLocalStar S b -
          (q / 2 - b) ^ 2 * ((S * q / 3) * (q / 2 + 2 * b) + B / 2) =
          (q / 2 - b) * (S * q * b ^ 2 + B * b - q ^ 2 / 4) := by
      unfold QLocalStar
      dsimp [B, q]
      ring
    rw [hquad, mul_zero] at hpoly
    linarith
  have hle : QLocalStar S b ≤ QLocalStar S (q / 2) := by
    have hnonneg : 0 ≤ (q / 2 - b) ^ 2 * ((S * q / 3) * (q / 2 + 2 * b) + B / 2) := by
      positivity
    linarith
  have hlt := vFloor_sub_QLocalStar_mid_pos hS0 hS1
  unfold CLoc
  linarith

/-! ## 7. Polynomial charts -/

/-- Eliminating positive scale by completing the square. -/
theorem chart_square {A D : ℝ} (C u : ℝ) (hD : 0 < D) :
    C - 2 * u * A + u ^ 2 * D = C - A ^ 2 / D + D * (u - A / D) ^ 2 := by
  field_simp [ne_of_gt hD]
  ring

/-- Sign test at scale optimum, including equality. -/
theorem chart_compare {A D : ℝ} (C K : ℝ) (hD : 0 < D) :
    (C - A ^ 2 / D < K ↔ 0 < A ^ 2 - (C - K) * D) ∧
    (C - A ^ 2 / D = K ↔ A ^ 2 - (C - K) * D = 0) := by
  have hid : A ^ 2 - (C - K) * D = (K - (C - A ^ 2 / D)) * D := by
    field_simp [ne_of_gt hD]; ring
  rw [hid, mul_pos_iff_of_pos_right hD, mul_eq_zero, or_iff_left (ne_of_gt hD)]
  constructor <;> constructor <;> intro h <;> linarith

/-- The exact t² factor at a pure limit; a=αm, l=αμ(x-μ), n=αN,
    j=αJ, v=βV. -/
theorem linear_row_contact (a l n j v t lam : ℝ) :
    (a + l * t + v * t ^ 2 + j * t ^ 3) ^ 2 -
      a * (a + 2 * l * t + n * t ^ 2 - 2 * j * t ^ 3 +
        v * (t ^ 2 + t ^ 4) + 2 * lam * t ^ 2) =
    t ^ 2 * (l ^ 2 + a * (v - n - 2 * lam) +
      t * (4 * a * j + 2 * l * (v + t * j)) +
      t ^ 2 * ((v + t * j) ^ 2 - a * v)) := by
  ring

/-- The positive decomposition of the boundary polynomial. -/
theorem boundary_decomposition (S x : ℝ) :
    let q := 1 - S
    QLocalStar S x = q * vFloor S + q / 4 * (x - q / 2) ^ 2 +
      S * (S * x ^ 2 + q * x ^ 3 / 3) := by
  unfold QLocalStar vFloor
  ring

end MAISO51

#print axioms MAISO51.vFloor_pos
#print axioms MAISO51.vFloor_eq_q
#print axioms MAISO51.dropped_feature_loss_decomp
#print axioms MAISO51.pure_storage_comparison
#print axioms MAISO51.feature_swap_duality
#print axioms MAISO51.gain_ratio_iff
#print axioms MAISO51.phi_gluing
#print axioms MAISO51.phi_ge_sq_vFloor
#print axioms MAISO51.phi_gt_sq_vFloor_of_ne
#print axioms MAISO51.phi_curvature_monotone
#print axioms MAISO51.phi_mid_lt_pos
#print axioms MAISO51.phi_reflected_domination
#print axioms MAISO51.rank1_linear_lower_bound
#print axioms MAISO51.rank1_linear_strict_for_I_lt_one
#print axioms MAISO51.bias_positivity_polynomial_identity
#print axioms MAISO51.bias_positivity_strict
#print axioms MAISO51.dphi_pos_right_of_zStar
#print axioms MAISO51.bias_strict_convexity_criterion
#print axioms MAISO51.cell_elimination_3cells
#print axioms MAISO51.unequal_importance_balance_obstruction
#print axioms MAISO51.weight_risk_ordering
#print axioms MAISO51.universal_pure_storage_bound_unit
#print axioms MAISO51.universal_pure_storage_bound_weighted
#print axioms MAISO51.local_quadratic_exact_min
#print axioms MAISO51.betaLoc_bounds
#print axioms MAISO51.vFloor_sub_QLocalStar_mid
#print axioms MAISO51.vFloor_sub_QLocalStar_mid_pos
#print axioms MAISO51.CLoc_lt_vFloor
#print axioms MAISO51.chart_square
#print axioms MAISO51.chart_compare
#print axioms MAISO51.linear_row_contact
#print axioms MAISO51.boundary_decomposition

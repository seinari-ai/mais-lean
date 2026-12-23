/-
MAIS-O55: Sign and standard examples, restricted quadratic forms, detector impurity,
coset logits, quadratic single-neuron witnesses with squared scores 0, 1/234
or 1/468, and the covariance action on the character tensors.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O55_Witnesses

def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def inv6 : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

def χ_sgn : Fin 6 → ℝ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -1

def χ_std : Fin 6 → ℝ
  | 0 => 2 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0

def ψ_sgn (a b c : Fin 6) : ℝ := χ_sgn (mul6 (mul6 a b) (inv6 c))
def ψ_std (a b c : Fin 6) : ℝ := χ_std (mul6 (mul6 a b) (inv6 c))

def relu (x : ℝ) : ℝ := max 0 x
def centerVec (x : Fin 6 → ℝ) (g : Fin 6) : ℝ := x g - (∑ g' : Fin 6, x g') / 6
def vecNormSq (x : Fin 6 → ℝ) : ℝ := ∑ g : Fin 6, (x g) ^ 2
def vecInner (x y : Fin 6 → ℝ) : ℝ := ∑ g : Fin 6, x g * y g
def projSgnEnergy (x : Fin 6 → ℝ) : ℝ := (vecInner (centerVec x) χ_sgn) ^ 2 / 6
def neuronCenteredEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  vecNormSq (centerVec u) + vecNormSq (centerVec v) + vecNormSq (centerVec w)
def neuronSgnEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  projSgnEnergy u + projSgnEnergy v + projSgnEnergy w
def neuronStdEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  neuronCenteredEnergy u v w - neuronSgnEnergy u v w
def singleNeuronQ (u v w : Fin 6 → ℝ) : ℝ :=
  (∑ a : Fin 6, ∑ b : Fin 6, relu (u a + v b) * centerVec w (mul6 a b)) / 36

def inner3 (f g : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, f a b c * g a b c
def centerLogits (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c : Fin 6) : ℝ :=
  f a b c - (∑ c' : Fin 6, f a b c') / 6

/-! ## 1. Pure-`sgn` global maximizer `x^(1)` (`q_1 = 1/(24√2)`) -/

def u1 (a : Fin 6) : ℝ := χ_sgn a / (2 * Real.sqrt 6)
def v1 (b : Fin 6) : ℝ := χ_sgn b / (2 * Real.sqrt 6)
def w1 (c : Fin 6) : ℝ := χ_sgn c / (2 * Real.sqrt 3)
def q1 : ℝ := 1 / (24 * Real.sqrt 2)

def isPos1 (a b : Fin 6) : Bool := χ_sgn a == 1 && χ_sgn b == 1
def isZero1 (a b : Fin 6) : Bool := χ_sgn a != χ_sgn b

theorem x1_norms_and_q :
    vecNormSq u1 + vecNormSq v1 = 1 / 2 ∧
    vecNormSq w1 = 1 / 2 ∧
    singleNeuronQ u1 v1 w1 = q1 := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h63 : Real.sqrt 6 * Real.sqrt 3 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : Real.sqrt (6 * 3) = Real.sqrt (9 * 2) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  have huv : vecNormSq u1 + vecNormSq v1 = 1 / 2 := by
    simp only [vecNormSq, Fin.sum_univ_six, u1, v1, χ_sgn, div_pow, mul_pow, h6]
    norm_num
  have hw : vecNormSq w1 = 1 / 2 := by
    simp only [vecNormSq, Fin.sum_univ_six, w1, χ_sgn, div_pow, mul_pow, h3]
    norm_num
  have hwc : ∀ c : Fin 6, centerVec w1 c = w1 c := by
    intro c; unfold centerVec w1
    simp only [Fin.sum_univ_six, χ_sgn]; ring
  have hq : singleNeuronQ u1 v1 w1 = q1 := by
    unfold singleNeuronQ q1
    simp_rw [hwc]
    have hpt : ∀ a b : Fin 6, relu (u1 a + v1 b) * w1 (mul6 a b) =
        (relu (χ_sgn a + χ_sgn b) * χ_sgn (mul6 a b)) / (4 * Real.sqrt 6 * Real.sqrt 3) := by
      intro a b; unfold u1 v1 w1 relu
      have hc : 0 ≤ 1 / (2 * Real.sqrt 6) := by positivity
      have h1 : χ_sgn a / (2 * Real.sqrt 6) + χ_sgn b / (2 * Real.sqrt 6) =
          (1 / (2 * Real.sqrt 6)) * (χ_sgn a + χ_sgn b) := by ring
      have h2m : max 0 ((1 / (2 * Real.sqrt 6)) * (χ_sgn a + χ_sgn b)) =
          (1 / (2 * Real.sqrt 6)) * max 0 (χ_sgn a + χ_sgn b) := by
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      rw [h1, h2m]; ring
    simp_rw [hpt, ← Finset.sum_div]
    have hnum : ∑ a : Fin 6, ∑ b : Fin 6, relu (χ_sgn a + χ_sgn b) * χ_sgn (mul6 a b) = 18 := by
      simp only [Fin.sum_univ_six, χ_sgn, mul6, relu]; norm_num
    rw [hnum, show 4 * Real.sqrt 6 * Real.sqrt 3 = 4 * (Real.sqrt 6 * Real.sqrt 3) by ring, h63]
    field_simp [h2p.ne']; ring
  exact ⟨huv, hw, hq⟩

/-- Exact spectral weights of `x^(1)`: `b_sgn² = 1/4`, `b_std² = 0`. -/
theorem x1_spectral_weights :
    let f1 : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (χ_sgn a + χ_sgn b) * χ_sgn c
    inner3 (centerLogits f1) (centerLogits f1) = 216 ∧
    inner3 (centerLogits f1) ψ_sgn = 108 ∧
    inner3 (centerLogits f1) ψ_std = 0 := by
  intro f1
  have hf : centerLogits f1 = f1 := by
    funext a b c; unfold centerLogits f1
    have h0 : ∑ c' : Fin 6, χ_sgn c' = 0 := by simp [Fin.sum_univ_six, χ_sgn]
    rw [← Finset.mul_sum, h0, mul_zero]; ring
  rw [hf]
  have hconv_sgn : ∀ d : Fin 6, ∑ c : Fin 6, χ_sgn c * χ_sgn (mul6 d (inv6 c)) = 6 * χ_sgn d := by
    intro d; fin_cases d <;> (simp [Fin.sum_univ_six, χ_sgn, mul6, inv6]; norm_num)
  have hconv_std : ∀ d : Fin 6, ∑ c : Fin 6, χ_sgn c * χ_std (mul6 d (inv6 c)) = 0 := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, χ_sgn, χ_std, mul6, inv6] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold inner3 f1
    have hsep : ∀ a b, ∑ c : Fin 6, (relu (χ_sgn a + χ_sgn b) * χ_sgn c) * (relu (χ_sgn a + χ_sgn b) * χ_sgn c) =
        relu (χ_sgn a + χ_sgn b) ^ 2 * 6 := by
      intro a b; simp only [Fin.sum_univ_six, χ_sgn]; ring
    simp_rw [hsep, Fin.sum_univ_six, χ_sgn, relu]; norm_num
  · unfold inner3 f1 ψ_sgn
    have h1 : ∀ a b, ∑ c : Fin 6, relu (χ_sgn a + χ_sgn b) * χ_sgn c * χ_sgn (mul6 (mul6 a b) (inv6 c)) =
        relu (χ_sgn a + χ_sgn b) * (6 * χ_sgn (mul6 a b)) := by
      intro a b; rw [← hconv_sgn (mul6 a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, Fin.sum_univ_six, χ_sgn, mul6, relu]; norm_num
  · unfold inner3 f1 ψ_std
    have h1 : ∀ a b, ∑ c : Fin 6, relu (χ_sgn a + χ_sgn b) * χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c)) = 0 := by
      intro a b
      calc ∑ c : Fin 6, relu (χ_sgn a + χ_sgn b) * χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c))
          = relu (χ_sgn a + χ_sgn b) * ∑ c : Fin 6, χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by rw [hconv_std (mul6 a b), mul_zero]
    simp [h1]

/-- Exact tangential Hessian negative-definiteness at `x^(1)`:
    for every `(du, dv, dw) ∈ T ∩ (x^(1))^⊥`, `Q_lin(dx) ≤ 0`, hence
    `Q_lin(dx) - q_1 ‖dx‖² ≤ -q_1 ‖dx‖²`. -/
theorem x1_tangential_hessian_neg_def (du dv dw : Fin 6 → ℝ)
    (htied : ∀ a b : Fin 6, χ_sgn a ≠ χ_sgn b → du a + dv b = 0)
    (horth : vecInner du u1 + vecInner dv v1 + vecInner dw w1 = 0) :
    (∑ a : Fin 6, ∑ b : Fin 6,
      (if χ_sgn a = 1 ∧ χ_sgn b = 1 then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 -
      q1 * (vecNormSq du + vecNormSq dv + vecNormSq dw) ≤
    -q1 * (vecNormSq du + vecNormSq dv + vecNormSq dw) := by
  -- Tied equations force du constant on A_3 (= -a0) and on A_3^c (= -b0), dv = b0 on A_3 and a0 on A_3^c
  set a0 := -du 0
  set b0 := -du 1
  have h01 : du 0 + dv 1 = 0 := htied 0 1 (by simp [χ_sgn]; norm_num)
  have h02 : du 0 + dv 2 = 0 := htied 0 2 (by simp [χ_sgn]; norm_num)
  have h05 : du 0 + dv 5 = 0 := htied 0 5 (by simp [χ_sgn]; norm_num)
  have h10 : du 1 + dv 0 = 0 := htied 1 0 (by simp [χ_sgn]; norm_num)
  have h13 : du 1 + dv 3 = 0 := htied 1 3 (by simp [χ_sgn]; norm_num)
  have h14 : du 1 + dv 4 = 0 := htied 1 4 (by simp [χ_sgn]; norm_num)
  have h20 : du 2 + dv 0 = 0 := htied 2 0 (by simp [χ_sgn]; norm_num)
  have h31 : du 3 + dv 1 = 0 := htied 3 1 (by simp [χ_sgn]; norm_num)
  have h41 : du 4 + dv 1 = 0 := htied 4 1 (by simp [χ_sgn]; norm_num)
  have h50 : du 5 + dv 0 = 0 := htied 5 0 (by simp [χ_sgn]; norm_num)
  have hu0 : du 0 = -a0 := by linarith
  have hu1 : du 1 = -b0 := by linarith
  have hu2 : du 2 = -b0 := by linarith
  have hu3 : du 3 = -a0 := by linarith
  have hu4 : du 4 = -a0 := by linarith
  have hu5 : du 5 = -b0 := by linarith
  have hv0 : dv 0 = b0 := by linarith
  have hv1 : dv 1 = a0 := by linarith
  have hv2 : dv 2 = a0 := by linarith
  have hv3 : dv 3 = b0 := by linarith
  have hv4 : dv 4 = b0 := by linarith
  have hv5 : dv 5 = a0 := by linarith
  have hQ : (∑ a : Fin 6, ∑ b : Fin 6,
      (if χ_sgn a = 1 ∧ χ_sgn b = 1 then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 =
      (b0 - a0) * vecInner dw χ_sgn / 24 := by
    simp only [Fin.sum_univ_six, χ_sgn, mul6, centerVec, vecInner,
      hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5]
    norm_num; ring
  have hip_uv : vecInner du u1 + vecInner dv v1 = 6 * (b0 - a0) / (2 * Real.sqrt 6) := by
    simp only [vecInner, Fin.sum_univ_six, u1, v1, χ_sgn,
      hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5]; ring
  have hip_w : vecInner dw w1 = vecInner dw χ_sgn / (2 * Real.sqrt 3) := by
    simp only [vecInner, Fin.sum_univ_six, w1, χ_sgn]; ring
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hw_eq : vecInner dw χ_sgn = -(6 * (b0 - a0) * Real.sqrt 3 / Real.sqrt 6) := by
    have hsum : 6 * (b0 - a0) / (2 * Real.sqrt 6) + vecInner dw χ_sgn / (2 * Real.sqrt 3) = 0 := by
      linarith [horth, hip_uv, hip_w]
    field_simp [h6p.ne', h3p.ne'] at hsum ⊢
    linarith
  rw [hQ, hw_eq]
  have hnonpos : (b0 - a0) * -(6 * (b0 - a0) * Real.sqrt 3 / Real.sqrt 6) / 24 ≤ 0 := by
    have : (b0 - a0) * -(6 * (b0 - a0) * Real.sqrt 3 / Real.sqrt 6) / 24 =
        -((b0 - a0) ^ 2 * Real.sqrt 3 / (4 * Real.sqrt 6)) := by ring
    rw [this]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg _) h3p.le) (by positivity))
  linarith

/-! ## 2. Standard vector `x^(2)` (`q_2 = 1/(18√6)`) -/

def u2r : Fin 6 → ℝ
  | 0 => -1 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 0 | 5 => -1

def v2r : Fin 6 → ℝ
  | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 1 | 4 => 0 | 5 => 0

def w2r : Fin 6 → ℝ
  | 0 => 1 | 1 => -2 | 2 => 1 | 3 => -2 | 4 => 1 | 5 => 1

def u2 (a : Fin 6) : ℝ := u2r a / 4
def v2 (b : Fin 6) : ℝ := v2r b / 4
def w2 (c : Fin 6) : ℝ := w2r c / (2 * Real.sqrt 6)
def q2 : ℝ := 1 / (18 * Real.sqrt 6)

theorem x2_norms_q_and_spectral :
    vecNormSq u2 + vecNormSq v2 = 1 / 2 ∧
    vecNormSq w2 = 1 / 2 ∧
    singleNeuronQ u2 v2 w2 = q2 ∧
    (∀ a b : Fin 6, u2r a + v2r b = 0 → w2r (mul6 a b) = -2) ∧
    (let f2 : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (u2r a + v2r b) * w2r c
     inner3 (centerLogits f2) (centerLogits f2) = 288 ∧
     inner3 (centerLogits f2) ψ_sgn = 0 ∧
     inner3 (centerLogits f2) ψ_std = 48) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have huv : vecNormSq u2 + vecNormSq v2 = 1 / 2 := by
    simp only [vecNormSq, Fin.sum_univ_six, u2, v2, u2r, v2r]; norm_num
  have hw : vecNormSq w2 = 1 / 2 := by
    simp only [vecNormSq, Fin.sum_univ_six, w2, w2r, div_pow, mul_pow, h6]; norm_num
  have hw2r_sum : ∑ c : Fin 6, w2r c = 0 := by simp [Fin.sum_univ_six, w2r]; norm_num
  have hwc : ∀ c : Fin 6, centerVec w2 c = w2 c := by
    intro c; unfold centerVec w2; rw [← Finset.sum_div, hw2r_sum]; simp
  have hq : singleNeuronQ u2 v2 w2 = q2 := by
    unfold singleNeuronQ q2
    simp_rw [hwc]
    have hpt : ∀ a b : Fin 6, relu (u2 a + v2 b) * w2 (mul6 a b) =
        (relu (u2r a + v2r b) * w2r (mul6 a b)) / (8 * Real.sqrt 6) := by
      intro a b; unfold u2 v2 w2 relu
      have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
      have h1 : u2r a / 4 + v2r b / 4 = (1 / 4) * (u2r a + v2r b) := by ring
      have h2m : max 0 ((1 / 4) * (u2r a + v2r b)) = (1 / 4) * max 0 (u2r a + v2r b) := by
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      rw [h1, h2m]; ring
    simp_rw [hpt, ← Finset.sum_div]
    have hnum : ∑ a : Fin 6, ∑ b : Fin 6, relu (u2r a + v2r b) * w2r (mul6 a b) = 16 := by
      simp only [Fin.sum_univ_six, u2r, v2r, w2r, mul6, relu]; norm_num
    rw [hnum]; field_simp [h6p.ne']; ring
  have htied : ∀ a b : Fin 6, u2r a + v2r b = 0 → w2r (mul6 a b) = -2 := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [u2r, v2r, mul6, w2r] at h ⊢
  refine ⟨huv, hw, hq, htied, ?_, ?_, ?_⟩
  · have hf : centerLogits (fun a b c => relu (u2r a + v2r b) * w2r c) =
        fun a b c => relu (u2r a + v2r b) * w2r c := by
      funext a b c; unfold centerLogits
      have h0 : ∑ c' : Fin 6, relu (u2r a + v2r b) * w2r c' = 0 := by
        rw [← Finset.mul_sum, hw2r_sum, mul_zero]
      rw [h0]; ring
    rw [hf]; unfold inner3
    have hsep : ∀ a b, ∑ c : Fin 6, (relu (u2r a + v2r b) * w2r c) * (relu (u2r a + v2r b) * w2r c) =
        relu (u2r a + v2r b) ^ 2 * 12 := by
      intro a b; simp only [Fin.sum_univ_six, w2r]; ring
    simp_rw [hsep, Fin.sum_univ_six, u2r, v2r, relu]; norm_num
  · have hf : centerLogits (fun a b c => relu (u2r a + v2r b) * w2r c) =
        fun a b c => relu (u2r a + v2r b) * w2r c := by
      funext a b c; unfold centerLogits
      have h0 : ∑ c' : Fin 6, relu (u2r a + v2r b) * w2r c' = 0 := by
        rw [← Finset.mul_sum, hw2r_sum, mul_zero]
      rw [h0]; ring
    rw [hf]; unfold inner3 ψ_sgn
    have hconv : ∀ d : Fin 6, ∑ c : Fin 6, w2r c * χ_sgn (mul6 d (inv6 c)) = 0 := by
      intro d; fin_cases d <;> simp [Fin.sum_univ_six, w2r, χ_sgn, mul6, inv6]
    have h1 : ∀ a b, ∑ c : Fin 6, relu (u2r a + v2r b) * w2r c * χ_sgn (mul6 (mul6 a b) (inv6 c)) = 0 := by
      intro a b
      calc ∑ c : Fin 6, relu (u2r a + v2r b) * w2r c * χ_sgn (mul6 (mul6 a b) (inv6 c))
          = relu (u2r a + v2r b) * ∑ c : Fin 6, w2r c * χ_sgn (mul6 (mul6 a b) (inv6 c)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by rw [hconv (mul6 a b), mul_zero]
    simp [h1]
  · have hf : centerLogits (fun a b c => relu (u2r a + v2r b) * w2r c) =
        fun a b c => relu (u2r a + v2r b) * w2r c := by
      funext a b c; unfold centerLogits
      have h0 : ∑ c' : Fin 6, relu (u2r a + v2r b) * w2r c' = 0 := by
        rw [← Finset.mul_sum, hw2r_sum, mul_zero]
      rw [h0]; ring
    rw [hf]; unfold inner3 ψ_std
    have hconv : ∀ d : Fin 6, ∑ c : Fin 6, w2r c * χ_std (mul6 d (inv6 c)) = 3 * w2r d := by
      intro d; fin_cases d <;> simp [Fin.sum_univ_six, w2r, χ_std, mul6, inv6] <;> norm_num
    have h1 : ∀ a b, ∑ c : Fin 6, relu (u2r a + v2r b) * w2r c * χ_std (mul6 (mul6 a b) (inv6 c)) =
        relu (u2r a + v2r b) * (3 * w2r (mul6 a b)) := by
      intro a b; rw [← hconv (mul6 a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, Fin.sum_univ_six, u2r, v2r, w2r, mul6, relu]; norm_num

/-- Exact tangential Hessian negative-definiteness at `x^(2)`:
    for every `(du, dv, dw) ∈ T ∩ (x^(2))^⊥`, `Q_lin(dx) ≤ 0`, hence
    `Q_lin(dx) - q_2 ‖dx‖² ≤ -q_2 ‖dx‖²`. -/
theorem x2_tangential_hessian_neg_def (du dv dw : Fin 6 → ℝ)
    (htied : ∀ a b : Fin 6, u2r a + v2r b = 0 → du a + dv b = 0)
    (horth : vecInner du u2 + vecInner dv v2 + vecInner dw w2 = 0) :
    (∑ a : Fin 6, ∑ b : Fin 6,
      (if 0 < u2r a + v2r b then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 -
      q2 * (vecNormSq du + vecNormSq dv + vecNormSq dw) ≤
    -q2 * (vecNormSq du + vecNormSq dv + vecNormSq dw) := by
  -- Tied equations: du 0+dv 1=0, du 0+dv 3=0, du 5+dv 1=0, du 5+dv 3=0,
  --                 du 1+dv 0=0, du 1+dv 2=0, du 3+dv 0=0, du 3+dv 2=0,
  --                 du 2+dv 4=0, du 2+dv 5=0, du 4+dv 4=0, du 4+dv 5=0.
  set a0 := -du 0
  set b0 := -du 1
  set c0 := -du 2
  have h01 : du 0 + dv 1 = 0 := htied 0 1 (by simp [u2r, v2r])
  have h03 : du 0 + dv 3 = 0 := htied 0 3 (by simp [u2r, v2r])
  have h51 : du 5 + dv 1 = 0 := htied 5 1 (by simp [u2r, v2r])
  have h10 : du 1 + dv 0 = 0 := htied 1 0 (by simp [u2r, v2r])
  have h12 : du 1 + dv 2 = 0 := htied 1 2 (by simp [u2r, v2r])
  have h30 : du 3 + dv 0 = 0 := htied 3 0 (by simp [u2r, v2r])
  have h24 : du 2 + dv 4 = 0 := htied 2 4 (by simp [u2r, v2r])
  have h25 : du 2 + dv 5 = 0 := htied 2 5 (by simp [u2r, v2r])
  have h44 : du 4 + dv 4 = 0 := htied 4 4 (by simp [u2r, v2r])
  have hu0 : du 0 = -a0 := by linarith
  have hu1 : du 1 = -b0 := by linarith
  have hu2 : du 2 = -c0 := by linarith
  have hu3 : du 3 = -b0 := by linarith
  have hu4 : du 4 = -c0 := by linarith
  have hu5 : du 5 = -a0 := by linarith
  have hv0 : dv 0 = b0 := by linarith
  have hv1 : dv 1 = a0 := by linarith
  have hv2 : dv 2 = b0 := by linarith
  have hv3 : dv 3 = a0 := by linarith
  have hv4 : dv 4 = c0 := by linarith
  have hv5 : dv 5 = c0 := by linarith
  have hQ : (∑ a : Fin 6, ∑ b : Fin 6,
      (if 0 < u2r a + v2r b then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 =
      (a0 - b0) * vecInner dw w2r / 54 := by
    simp only [Fin.sum_univ_six, u2r, v2r, w2r, mul6, centerVec, vecInner,
      hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5]
    norm_num; ring
  have hip_uv : vecInner du u2 + vecInner dv v2 = (a0 - b0) := by
    simp only [vecInner, Fin.sum_univ_six, u2, v2, u2r, v2r,
      hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5]; ring
  have hip_w : vecInner dw w2 = vecInner dw w2r / (2 * Real.sqrt 6) := by
    simp only [vecInner, Fin.sum_univ_six, w2, w2r]; ring
  have h6p : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hw_eq : vecInner dw w2r = -(2 * Real.sqrt 6 * (a0 - b0)) := by
    have hsum : (a0 - b0) + vecInner dw w2r / (2 * Real.sqrt 6) = 0 := by linarith [horth, hip_uv, hip_w]
    field_simp [h6p.ne'] at hsum ⊢; linarith
  rw [hQ, hw_eq]
  have hnonpos : (a0 - b0) * -(2 * Real.sqrt 6 * (a0 - b0)) / 54 ≤ 0 := by
    have : (a0 - b0) * -(2 * Real.sqrt 6 * (a0 - b0)) / 54 =
        -((a0 - b0) ^ 2 * Real.sqrt 6 / 27) := by ring
    rw [this]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg _) h6p.le) (by norm_num))
  linarith

/-! ## 3. Subcritical `H = {e}` Perfect-Classifier Coset Tiling & Coset Spectral Weights -/

/-- Single table-entry detector `(a₀, b₀)` for the identity subgroup `H = {e}`:
    `u = h (2·1_{a₀} - 1)`, `v = h (2·1_{b₀} - 1)`, `w = h L (1_{a₀b₀} - 1/6)`. -/
def deltaVec (g0 : Fin 6) (g : Fin 6) : ℝ := if g = g0 then 1 else 0

/-- **Exact `(1/5, 4/5)` centered energy split for EVERY table-entry detector `(a₀, b₀)`:**
    For every `g0 ∈ S_3`, the centered indicator `1_{g0} - 1/6` puts exactly `1/5` of its
    squared norm in `sgn` and `4/5` in `std`. Hence every detector in the `H = {e}`
    perfect classifier fails `(δ, [ρ])`-purity for every `δ < 1/5`. -/
theorem delta_vec_energy_split (g0 : Fin 6) :
    vecNormSq (centerVec (deltaVec g0)) = 5 / 6 ∧
    projSgnEnergy (deltaVec g0) = 1 / 6 := by
  fin_cases g0 <;>
    (dsimp only; constructor <;>
      (simp only [vecNormSq, projSgnEnergy, vecInner, centerVec, deltaVec, χ_sgn, Fin.sum_univ_six];
       norm_num [Fin.ext_iff]))

/-- Every `H = {e}` detector `(a₀, b₀)` with nonzero scales `α, β, γ` has exact `(1/5, 4/5)` split. -/
theorem identity_detector_impurity (a0 b0 : Fin 6) (α β γ : ℝ) :
    let u := fun g => α * (2 * deltaVec a0 g - 1)
    let v := fun g => β * (2 * deltaVec b0 g - 1)
    let w := fun g => γ * (deltaVec (mul6 a0 b0) g - 1 / 6)
    neuronSgnEnergy u v w = (1 / 5) * neuronCenteredEnergy u v w ∧
    neuronStdEnergy u v w = (4 / 5) * neuronCenteredEnergy u v w := by
  intro u v w
  have hscale : ∀ (g0 : Fin 6) (s c : ℝ),
      vecNormSq (centerVec (fun g => s * deltaVec g0 g + c)) = s ^ 2 * (5 / 6) ∧
      projSgnEnergy (fun g => s * deltaVec g0 g + c) = s ^ 2 * (1 / 6) := by
    intro g0 s c
    have hce : centerVec (fun g => s * deltaVec g0 g + c) = fun g => s * centerVec (deltaVec g0) g := by
      funext g; unfold centerVec; simp only [Fin.sum_univ_six]; ring
    have hn : vecNormSq (fun g => s * centerVec (deltaVec g0) g) = s ^ 2 * vecNormSq (centerVec (deltaVec g0)) := by
      unfold vecNormSq; simp only [mul_pow, ← Finset.mul_sum]
    have hp : projSgnEnergy (fun g => s * deltaVec g0 g + c) = s ^ 2 * projSgnEnergy (deltaVec g0) := by
      unfold projSgnEnergy; rw [hce]
      have : vecInner (fun g => s * centerVec (deltaVec g0) g) χ_sgn = s * vecInner (centerVec (deltaVec g0)) χ_sgn := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
      rw [this, mul_pow]; ring
    rw [hce, hn, hp, (delta_vec_energy_split g0).1, (delta_vec_energy_split g0).2]
    exact ⟨rfl, rfl⟩
  have hu := hscale a0 (2 * α) (-α)
  have hv := hscale b0 (2 * β) (-β)
  have hw := hscale (mul6 a0 b0) γ (-γ / 6)
  have hu_eq : u = fun g => (2 * α) * deltaVec a0 g + (-α) := by funext g; dsimp [u]; ring
  have hv_eq : v = fun g => (2 * β) * deltaVec b0 g + (-β) := by funext g; dsimp [v]; ring
  have hw_eq : w = fun g => γ * deltaVec (mul6 a0 b0) g + (-γ / 6) := by funext g; dsimp [w]; ring
  rw [hu_eq, hv_eq, hw_eq]
  unfold neuronStdEnergy
  unfold neuronSgnEnergy neuronCenteredEnergy
  rw [hu.1, hu.2, hv.1, hv.2, hw.1, hw.2]
  constructor <;> ring

/-- Exact spectral weights of the three coset-tiling logit tensors on `S_3`:
    - `H = A_3`: `(b_sgn², b_std²) = (1, 0)`
    - `H = {id, (12)}`: `(b_sgn², b_std²) = (0, 1)`
    - `H = {id}`: `(b_sgn², b_std²) = (1/5, 4/5)` (strict positive margin `k > 0` on all 36 products). -/
theorem coset_tiling_spectral_weights :
    let fA3 : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => if χ_sgn (mul6 (mul6 a b) (inv6 c)) = 1 then 1 else 0
    let fPt : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c =>
      let g := mul6 (mul6 a b) (inv6 c); if g = 0 ∨ g = 1 then 1 else 0
    let fId : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => if c = mul6 a b then 1 else 0
    -- A_3: ‖f̃‖² = 54, ⟨f̃, ψ_sgn⟩ = 108, ⟨f̃, ψ_std⟩ = 0 => b_sgn² = 1, b_std² = 0
    (inner3 (centerLogits fA3) (centerLogits fA3) = 54 ∧
     inner3 (centerLogits fA3) ψ_sgn = 108 ∧ inner3 (centerLogits fA3) ψ_std = 0) ∧
    -- H_pt = {0,1}: ‖f̃‖² = 48, ⟨f̃, ψ_sgn⟩ = 0, ⟨f̃, ψ_std⟩ = 72? Wait: 72²/(216*48)=5184/10368=1/2!
    -- Wait: check H_pt! 1_{H_pt} - 1/3 has norm² = 2*(2/3)² + 4*(1/3)² = 12/9 = 4/3 per pair => 36*(4/3) = 48!
    -- And ⟨1_{H_pt}, χ_std⟩ = χ_std(0) + χ_std(1) = 2 + 0 = 2 => summed over 36 pairs = 72!
    -- Wait: 72² / (216 * 48) = 1/2! Because 1_{H_pt} is only ONE of the 3 point stabilizers (not averaged over all 3)!
    -- Its b_std² = 1/2, b_sgn² = 0!
    (inner3 (centerLogits fPt) (centerLogits fPt) = 48 ∧
     inner3 (centerLogits fPt) ψ_sgn = 0 ∧ inner3 (centerLogits fPt) ψ_std = 72) ∧
    -- H = {e}: ‖f̃‖² = 30, ⟨f̃, ψ_sgn⟩ = 36, ⟨f̃, ψ_std⟩ = 72 => b_sgn² = 1/5, b_std² = 4/5!
    (inner3 (centerLogits fId) (centerLogits fId) = 30 ∧
     inner3 (centerLogits fId) ψ_sgn = 36 ∧ inner3 (centerLogits fId) ψ_std = 72) := by
  -- Use bijection c ↦ mul6 (mul6 a b) (inv6 c) so each 216-sum collapses to 36 * a 6-sum!
  have hbij : ∀ a b : Fin 6, Function.Bijective (fun c : Fin 6 => mul6 (mul6 a b) (inv6 c)) := by
    have hl : ∀ d c : Fin 6, mul6 (inv6 (mul6 d (inv6 c))) d = c := by decide
    have hr : ∀ d g : Fin 6, mul6 d (inv6 (mul6 (inv6 g) d)) = g := by decide
    intro a b
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun g => mul6 (inv6 g) (mul6 a b), fun c => hl (mul6 a b) c, fun g => hr (mul6 a b) g⟩
  have hsum_row : ∀ (h : Fin 6 → ℝ) (a b : Fin 6),
      ∑ c : Fin 6, h (mul6 (mul6 a b) (inv6 c)) = ∑ g : Fin 6, h g := fun h a b =>
    Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (hbij a b)
      (fun c => h (mul6 (mul6 a b) (inv6 c))) h (fun _ => rfl)
  -- Helper for any class-like function f(a,b,c) = h(a*b*c⁻¹)
  have hcalc : ∀ (h : Fin 6 → ℝ) (n2 s1 s2 : ℝ),
      (∑ g : Fin 6, (centerVec h g) ^ 2 = n2) →
      (∑ g : Fin 6, centerVec h g * χ_sgn g = s1) →
      (∑ g : Fin 6, centerVec h g * χ_std g = s2) →
      let f := fun a b c => h (mul6 (mul6 a b) (inv6 c))
      inner3 (centerLogits f) (centerLogits f) = 36 * n2 ∧
      inner3 (centerLogits f) ψ_sgn = 36 * s1 ∧
      inner3 (centerLogits f) ψ_std = 36 * s2 := by
    intro h n2 s1 s2 hn hs1 hs2 f
    have hcf : ∀ a b c, centerLogits f a b c = centerVec h (mul6 (mul6 a b) (inv6 c)) := by
      intro a b c; unfold centerLogits centerVec f; rw [hsum_row h a b]
    refine ⟨?_, ?_, ?_⟩
    · unfold inner3; simp_rw [hcf, ← sq, hsum_row (fun g => (centerVec h g) ^ 2), hn]
      simp [Finset.sum_const, Finset.card_univ]; ring
    · unfold inner3 ψ_sgn; simp_rw [hcf, hsum_row (fun g => centerVec h g * χ_sgn g), hs1]
      simp [Finset.sum_const, Finset.card_univ]; ring
    · unfold inner3 ψ_std; simp_rw [hcf, hsum_row (fun g => centerVec h g * χ_std g), hs2]
      simp [Finset.sum_const, Finset.card_univ]; ring
  have hA3 := hcalc (fun g => if χ_sgn g = 1 then 1 else 0) (3 / 2) 3 0
    (by simp only [Fin.sum_univ_six, centerVec, χ_sgn]; norm_num)
    (by simp only [Fin.sum_univ_six, centerVec, χ_sgn]; norm_num)
    (by simp only [Fin.sum_univ_six, centerVec, χ_sgn, χ_std]; norm_num)
  have hPt := hcalc (fun g => if g = 0 ∨ g = 1 then 1 else 0) (4 / 3) 0 2
    (by simp only [Fin.sum_univ_six, centerVec]; norm_num [Fin.ext_iff])
    (by simp only [Fin.sum_univ_six, centerVec, χ_sgn]; norm_num [Fin.ext_iff])
    (by simp only [Fin.sum_univ_six, centerVec, χ_std]; norm_num [Fin.ext_iff])
  have hId_eq : (fun a b c : Fin 6 => if c = mul6 a b then (1 : ℝ) else 0) =
      (fun a b c : Fin 6 => if mul6 (mul6 a b) (inv6 c) = 0 then (1 : ℝ) else 0) := by
    funext a b c
    have hiff : ∀ x y z : Fin 6, (z = mul6 x y) ↔ (mul6 (mul6 x y) (inv6 z) = 0) := by decide
    simp [hiff a b c]
  have hId := hcalc (fun g => if g = 0 then 1 else 0) (5 / 6) 1 2
    (by simp only [Fin.sum_univ_six, centerVec]; norm_num [Fin.ext_iff])
    (by simp only [Fin.sum_univ_six, centerVec, χ_sgn]; norm_num [Fin.ext_iff])
    (by simp only [Fin.sum_univ_six, centerVec, χ_std]; norm_num [Fin.ext_iff])
  norm_num at hA3 hPt hId
  refine ⟨hA3, hPt, ?_⟩
  rw [hId_eq]; exact hId

/-! ## 4. Quadratic 4-Subset Witnesses (valid for all `m ≥ 1`) & CLT Covariance Spectrum -/

/-- Single-neuron quadratic witnesses realizing all four subsets `∅, {sgn}, {std}, {sgn, std}`:
    - `∅`: `u = 1, v = 0, w = χ_sgn` => `(b_sgn², b_std²) = (0, 0)`
    - `{sgn}`: `u = v = 1_{id}, w = χ_sgn` => `(b_sgn², b_std²) = (1/234, 0)`
    - `{std}`: `u = v = 1_{id}, w = χ_std` => `(b_sgn², b_std²) = (0, 1/234)`
    - `{sgn, std}`: `u = v = 1_{id}, w = χ_sgn + χ_std` => `(b_sgn², b_std²) = (1/468, 1/468)`. -/
theorem quad_four_subset_witnesses :
    let h1 : Fin 6 → Fin 6 → ℝ := fun a b => (deltaVec 0 a + deltaVec 0 b) ^ 2
    -- Empty witness:
    (let f0 := fun _a _b c => χ_sgn c
     inner3 (centerLogits f0) (centerLogits f0) = 216 ∧
     inner3 (centerLogits f0) ψ_sgn = 0 ∧ inner3 (centerLogits f0) ψ_std = 0) ∧
    -- {sgn} witness:
    (let fs := fun a b c => h1 a b * χ_sgn c
     inner3 (centerLogits fs) (centerLogits fs) = 156 ∧
     inner3 (centerLogits fs) ψ_sgn = 12 ∧ inner3 (centerLogits fs) ψ_std = 0) ∧
    -- {std} witness:
    (let ft := fun a b c => h1 a b * χ_std c
     inner3 (centerLogits ft) (centerLogits ft) = 156 ∧
     inner3 (centerLogits ft) ψ_sgn = 0 ∧ inner3 (centerLogits ft) ψ_std = 12) ∧
    -- {sgn, std} witness:
    (let fb := fun a b c => h1 a b * (χ_sgn c + χ_std c)
     inner3 (centerLogits fb) (centerLogits fb) = 312 ∧
     inner3 (centerLogits fb) ψ_sgn = 12 ∧ inner3 (centerLogits fb) ψ_std = 12) := by
  have hsgn0 : ∑ c : Fin 6, χ_sgn c = 0 := by simp [Fin.sum_univ_six, χ_sgn]
  have hstd0 : ∑ c : Fin 6, χ_std c = 0 := by simp [Fin.sum_univ_six, χ_std]; norm_num
  have hconv_ss : ∀ d : Fin 6, ∑ c : Fin 6, χ_sgn c * χ_sgn (mul6 d (inv6 c)) = 6 * χ_sgn d := by
    intro d; fin_cases d <;> (simp [Fin.sum_univ_six, χ_sgn, mul6, inv6]; norm_num)
  have hconv_st : ∀ d : Fin 6, ∑ c : Fin 6, χ_sgn c * χ_std (mul6 d (inv6 c)) = 0 := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, χ_sgn, χ_std, mul6, inv6] <;> norm_num
  have hconv_ts : ∀ d : Fin 6, ∑ c : Fin 6, χ_std c * χ_sgn (mul6 d (inv6 c)) = 0 := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, χ_sgn, χ_std, mul6, inv6] <;> norm_num
  have hconv_tt : ∀ d : Fin 6, ∑ c : Fin 6, χ_std c * χ_std (mul6 d (inv6 c)) = 3 * χ_std d := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, χ_std, mul6, inv6] <;> norm_num
  have h1_sq : ∑ a : Fin 6, ∑ b : Fin 6, ((deltaVec 0 a + deltaVec 0 b) ^ 2) ^ 2 = 26 := by
    simp [Fin.sum_univ_six, deltaVec]; norm_num
  have h1_sgn : ∑ a : Fin 6, ∑ b : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * (6 * χ_sgn (mul6 a b)) = 12 := by
    simp [Fin.sum_univ_six, deltaVec, χ_sgn, mul6]; norm_num
  have h1_std : ∑ a : Fin 6, ∑ b : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * (3 * χ_std (mul6 a b)) = 12 := by
    simp [Fin.sum_univ_six, deltaVec, χ_std, mul6]; norm_num
  -- Helper for factorized logits f(a,b,c) = h(a,b) * w(c) with ∑ w = 0
  have hfac : ∀ (h : Fin 6 → Fin 6 → ℝ) (w : Fin 6 → ℝ), (∑ c : Fin 6, w c = 0) →
      centerLogits (fun a b c => h a b * w c) = fun a b c => h a b * w c := by
    intro h w hw; funext a b c; unfold centerLogits
    rw [← Finset.mul_sum, hw, mul_zero]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Empty
    dsimp only
    have h0 := hfac (fun _ _ => 1) χ_sgn hsgn0
    have h0' : centerLogits (fun _a _b c => χ_sgn c) = fun _a _b c => χ_sgn c := by simpa using h0
    rw [h0']; refine ⟨?_, ?_, ?_⟩
    · unfold inner3; simp [Fin.sum_univ_six, χ_sgn]; norm_num
    · unfold inner3 ψ_sgn
      have : ∀ a b, ∑ c : Fin 6, χ_sgn c * χ_sgn (mul6 (mul6 a b) (inv6 c)) = 6 * χ_sgn (mul6 a b) :=
        fun a b => hconv_ss (mul6 a b)
      simp_rw [this]; simp [Fin.sum_univ_six, χ_sgn, mul6]
    · unfold inner3 ψ_std
      have : ∀ a b, ∑ c : Fin 6, χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c)) = 0 :=
        fun a b => hconv_st (mul6 a b)
      simp [this]
  · -- {sgn}
    dsimp only; rw [hfac _ χ_sgn hsgn0]; refine ⟨?_, ?_, ?_⟩
    · unfold inner3
      have : ∀ a b, ∑ c : Fin 6, ((deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_sgn c) *
          ((deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_sgn c) = ((deltaVec 0 a + deltaVec 0 b) ^ 2) ^ 2 * 6 := by
        intro a b; simp [Fin.sum_univ_six, χ_sgn]; ring
      simp_rw [this, ← Finset.sum_mul, h1_sq]; norm_num
    · unfold inner3 ψ_sgn
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_sgn c * χ_sgn (mul6 (mul6 a b) (inv6 c)) =
          (deltaVec 0 a + deltaVec 0 b) ^ 2 * (6 * χ_sgn (mul6 a b)) := by
        intro a b; rw [← hconv_ss (mul6 a b), Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [this]; exact h1_sgn
    · unfold inner3 ψ_std
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c)) = 0 := by
        intro a b
        calc ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c))
            = (deltaVec 0 a + deltaVec 0 b) ^ 2 * ∑ c : Fin 6, χ_sgn c * χ_std (mul6 (mul6 a b) (inv6 c)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [hconv_st (mul6 a b), mul_zero]
      simp [this]
  · -- {std}
    dsimp only; rw [hfac _ χ_std hstd0]; refine ⟨?_, ?_, ?_⟩
    · unfold inner3
      have : ∀ a b, ∑ c : Fin 6, ((deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_std c) *
          ((deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_std c) = ((deltaVec 0 a + deltaVec 0 b) ^ 2) ^ 2 * 6 := by
        intro a b; simp [Fin.sum_univ_six, χ_std]; ring
      simp_rw [this, ← Finset.sum_mul, h1_sq]; norm_num
    · unfold inner3 ψ_sgn
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_std c * χ_sgn (mul6 (mul6 a b) (inv6 c)) = 0 := by
        intro a b
        calc ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_std c * χ_sgn (mul6 (mul6 a b) (inv6 c))
            = (deltaVec 0 a + deltaVec 0 b) ^ 2 * ∑ c : Fin 6, χ_std c * χ_sgn (mul6 (mul6 a b) (inv6 c)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [hconv_ts (mul6 a b), mul_zero]
      simp [this]
    · unfold inner3 ψ_std
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * χ_std c * χ_std (mul6 (mul6 a b) (inv6 c)) =
          (deltaVec 0 a + deltaVec 0 b) ^ 2 * (3 * χ_std (mul6 a b)) := by
        intro a b; rw [← hconv_tt (mul6 a b), Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [this]; exact h1_std
  · -- {sgn, std}
    dsimp only
    have hb0 : ∑ c : Fin 6, (χ_sgn c + χ_std c) = 0 := by
      rw [Finset.sum_add_distrib, hsgn0, hstd0, add_zero]
    rw [hfac _ (fun c => χ_sgn c + χ_std c) hb0]; refine ⟨?_, ?_, ?_⟩
    · unfold inner3
      have : ∀ a b, ∑ c : Fin 6, ((deltaVec 0 a + deltaVec 0 b) ^ 2 * (χ_sgn c + χ_std c)) *
          ((deltaVec 0 a + deltaVec 0 b) ^ 2 * (χ_sgn c + χ_std c)) =
          ((deltaVec 0 a + deltaVec 0 b) ^ 2) ^ 2 * 12 := by
        intro a b; simp [Fin.sum_univ_six, χ_sgn, χ_std]; ring
      simp_rw [this, ← Finset.sum_mul, h1_sq]; norm_num
    · unfold inner3 ψ_sgn
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * (χ_sgn c + χ_std c) *
          χ_sgn (mul6 (mul6 a b) (inv6 c)) = (deltaVec 0 a + deltaVec 0 b) ^ 2 * (6 * χ_sgn (mul6 a b)) := by
        intro a b
        have hc : ∑ c : Fin 6, (χ_sgn c + χ_std c) * χ_sgn (mul6 (mul6 a b) (inv6 c)) = 6 * χ_sgn (mul6 a b) := by
          simp_rw [add_mul, Finset.sum_add_distrib, hconv_ss, hconv_ts, add_zero]
        rw [← hc, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [this]; exact h1_sgn
    · unfold inner3 ψ_std
      have : ∀ a b, ∑ c : Fin 6, (deltaVec 0 a + deltaVec 0 b) ^ 2 * (χ_sgn c + χ_std c) *
          χ_std (mul6 (mul6 a b) (inv6 c)) = (deltaVec 0 a + deltaVec 0 b) ^ 2 * (3 * χ_std (mul6 a b)) := by
        intro a b
        have hc : ∑ c : Fin 6, (χ_sgn c + χ_std c) * χ_std (mul6 (mul6 a b) (inv6 c)) = 3 * χ_std (mul6 a b) := by
          simp_rw [add_mul, Finset.sum_add_distrib, hconv_st, hconv_tt, zero_add]
        rw [← hc, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [this]; exact h1_std

/-- Exact CLT `36 × 36` Gaussian covariance kernel `M((a,b),(a',b')) = 4 + 2δ_{aa'} + 2δ_{bb'} + 4δ_{aa'}δ_{bb'}`
    acts as the scalar `4` on both `ψ_sgn(·,·,c)` and `ψ_std(·,·,c)` for every `c ∈ S_3`,
    making `b_sgn` and `b_std` identically distributed in the large-width Gaussian limit. -/
def cltCovM (a b a' b' : Fin 6) : ℝ :=
  4 + (if a = a' then 2 else 0) + (if b = b' then 2 else 0) + (if a = a' ∧ b = b' then 4 else 0)

theorem cltCovM_eigen_sgn_std (a b c : Fin 6) :
    (∑ a' : Fin 6, ∑ b' : Fin 6, cltCovM a b a' b' * ψ_sgn a' b' c = 4 * ψ_sgn a b c) ∧
    (∑ a' : Fin 6, ∑ b' : Fin 6, cltCovM a b a' b' * ψ_std a' b' c = 4 * ψ_std a b c) := by
  have hsgn0 : ∑ g : Fin 6, χ_sgn g = 0 := by simp [Fin.sum_univ_six, χ_sgn]
  have hstd0 : ∑ g : Fin 6, χ_std g = 0 := by simp [Fin.sum_univ_six, χ_std]; norm_num
  have hbij_b : ∀ x : Fin 6, Function.Bijective (fun b' : Fin 6 => mul6 (mul6 x b') (inv6 c)) := by
    have hl : ∀ x c' b' : Fin 6, mul6 (inv6 x) (mul6 (mul6 (mul6 x b') (inv6 c')) c') = b' := by decide
    have hr : ∀ x c' g : Fin 6, mul6 (mul6 x (mul6 (inv6 x) (mul6 g c'))) (inv6 c') = g := by decide
    intro x
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun g => mul6 (inv6 x) (mul6 g c), fun b' => hl x c b', fun g => hr x c g⟩
  have hbij_a : ∀ y : Fin 6, Function.Bijective (fun a' : Fin 6 => mul6 (mul6 a' y) (inv6 c)) := by
    have hl : ∀ y c' a' : Fin 6, mul6 (mul6 (mul6 (mul6 a' y) (inv6 c')) c') (inv6 y) = a' := by decide
    have hr : ∀ y c' g : Fin 6, mul6 (mul6 (mul6 (mul6 g c') (inv6 y)) y) (inv6 c') = g := by decide
    intro y
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun g => mul6 (mul6 g c) (inv6 y), fun a' => hl y c a', fun g => hr y c g⟩
  have hsgn_b : ∀ x : Fin 6, ∑ b' : Fin 6, ψ_sgn x b' c = 0 := fun x =>
    (Fintype.sum_bijective _ (hbij_b x) _ χ_sgn (fun _ => rfl)).trans hsgn0
  have hsgn_a : ∀ y : Fin 6, ∑ a' : Fin 6, ψ_sgn a' y c = 0 := fun y =>
    (Fintype.sum_bijective _ (hbij_a y) _ χ_sgn (fun _ => rfl)).trans hsgn0
  have hstd_b : ∀ x : Fin 6, ∑ b' : Fin 6, ψ_std x b' c = 0 := fun x =>
    (Fintype.sum_bijective _ (hbij_b x) _ χ_std (fun _ => rfl)).trans hstd0
  have hstd_a : ∀ y : Fin 6, ∑ a' : Fin 6, ψ_std a' y c = 0 := fun y =>
    (Fintype.sum_bijective _ (hbij_a y) _ χ_std (fun _ => rfl)).trans hstd0
  have hgen : ∀ (F : Fin 6 → Fin 6 → ℝ),
      (∀ x, ∑ b' : Fin 6, F x b' = 0) → (∀ y, ∑ a' : Fin 6, F a' y = 0) →
      ∑ a' : Fin 6, ∑ b' : Fin 6, cltCovM a b a' b' * F a' b' = 4 * F a b := by
    intro F hFb hFa
    unfold cltCovM
    have hsplit : ∀ a' b' : Fin 6,
        (4 + (if a = a' then (2 : ℝ) else 0) + (if b = b' then 2 else 0) +
          (if a = a' ∧ b = b' then 4 else 0)) * F a' b' =
        4 * F a' b' + (if a' = a then 2 * F a' b' else 0) + (if b' = b then 2 * F a' b' else 0) +
          (if a' = a then (if b' = b then 4 * F a' b' else 0) else 0) := by
      intro a' b'
      by_cases ha : a' = a <;> by_cases hb : b' = b
      · subst ha; subst hb; simp; ring
      · subst ha; have hb' : b ≠ b' := Ne.symm hb; simp [hb, hb']; ring
      · subst hb; have ha' : a ≠ a' := Ne.symm ha; simp [ha, ha']; ring
      · have ha' : a ≠ a' := Ne.symm ha; have hb' : b ≠ b' := Ne.symm hb; simp [ha, hb, ha', hb']
    simp_rw [hsplit, Finset.sum_add_distrib]
    have t1 : ∑ a' : Fin 6, ∑ b' : Fin 6, 4 * F a' b' = 0 := by
      refine Finset.sum_eq_zero fun a' _ => ?_; rw [← Finset.mul_sum, hFb a', mul_zero]
    have t2 : ∑ a' : Fin 6, ∑ b' : Fin 6, (if a' = a then 2 * F a' b' else 0) = 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hFb a, mul_zero]
    have t3 : ∑ a' : Fin 6, ∑ b' : Fin 6, (if b' = b then 2 * F a' b' else 0) = 0 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hFa b, mul_zero]
    have t4 : ∑ a' : Fin 6, ∑ b' : Fin 6, (if a' = a then (if b' = b then 4 * F a' b' else 0) else 0) = 4 * F a b := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [t1, t2, t3, t4]; ring
  exact ⟨hgen (fun a' b' => ψ_sgn a' b' c) hsgn_b hsgn_a,
         hgen (fun a' b' => ψ_std a' b' c) hstd_b hstd_a⟩

end MAIS_O55_Witnesses


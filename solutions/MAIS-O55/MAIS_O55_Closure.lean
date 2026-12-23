/-
MAIS-O55: Subgroup examples: norms, scores, tie signs and an order-two subgroup
quadratic bound. A four-gate obstruction and the sign-branch equations.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O55_Closure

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
def singleNeuronQ (u v w : Fin 6 → ℝ) : ℝ :=
  (∑ a : Fin 6, ∑ b : Fin 6, relu (u a + v b) * centerVec w (mul6 a b)) / 36

def inner3 (f g : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, f a b c * g a b c
def centerLogits (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c : Fin 6) : ℝ :=
  f a b c - (∑ c' : Fin 6, f a b c') / 6

lemma fin6_sum (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_six]

lemma sqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
lemma sqrt60_pos : 0 < Real.sqrt 60 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt60_sq : Real.sqrt 60 ^ 2 = 60 := Real.sq_sqrt (by norm_num)

/-! ## 1. Subgroup vector `x_{S_2}` (`H = {0, 1}`, `q = 1/54`, `{std}`) -/

def uS2_raw : Fin 6 → ℝ
  | 0 => 1 | 1 => 1 | _ => -1

def wS2_raw : Fin 6 → ℝ
  | 0 => 2 | 1 => 2 | _ => -1

def uS2 (a : Fin 6) : ℝ := uS2_raw a / (2 * Real.sqrt 6)
def vS2 (b : Fin 6) : ℝ := uS2_raw b / (2 * Real.sqrt 6)
def wS2 (c : Fin 6) : ℝ := wS2_raw c / (2 * Real.sqrt 6)
def qS2 : ℝ := 1 / 54

lemma wS2_sum_zero : ∑ c : Fin 6, wS2 c = 0 := by
  rw [fin6_sum]; simp [wS2, wS2_raw]; ring

lemma centerVec_wS2 (c : Fin 6) : centerVec wS2 c = wS2 c := by
  simp [centerVec, wS2_sum_zero]

theorem xS2_norms_and_q :
    vecNormSq uS2 + vecNormSq vS2 = 1 / 2 ∧
    vecNormSq wS2 = 1 / 2 ∧
    singleNeuronQ uS2 vS2 wS2 = qS2 := by
  have h6 : Real.sqrt 6 ≠ 0 := sqrt6_pos.ne'
  have h6p : 0 < Real.sqrt 6 := sqrt6_pos
  have h6s : Real.sqrt 6 ^ 2 = 6 := sqrt6_sq
  have huv : vecNormSq uS2 + vecNormSq vS2 = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, uS2, vS2, uS2_raw]
    field_simp [h6]; rw [h6s]; ring
  have hw : vecNormSq wS2 = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, wS2, wS2_raw]
    field_simp [h6]; rw [h6s]; ring
  have hq : singleNeuronQ uS2 vS2 wS2 = qS2 := by
    simp only [singleNeuronQ, centerVec_wS2, fin6_sum, uS2, vS2, wS2, uS2_raw, wS2_raw,
      mul6, relu, qS2]
    have hpos : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) := by positivity
    have hneg : -1 / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) ≤ 0 := by
      have : 0 < 1 / (2 * Real.sqrt 6) := by positivity
      rw [neg_div]; linarith
    have hzero1 : (1 : ℝ) / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) = 0 := by ring
    have hzero2 : (-1 : ℝ) / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) = 0 := by ring
    simp only [hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    field_simp [h6]; rw [h6s]; ring
  exact ⟨huv, hw, hq⟩

theorem xS2_tied_w_neg :
    ∀ a b : Fin 6, uS2 a + vS2 b = 0 → wS2 (mul6 a b) < 0 := by
  have h6p : 0 < Real.sqrt 6 := sqrt6_pos
  have h6 : Real.sqrt 6 ≠ 0 := h6p.ne'
  intro a b hab
  have hneg : (-1 : ℝ) / (2 * Real.sqrt 6) < 0 := by
    rw [neg_div]; linarith [div_pos (show (0 : ℝ) < 1 by norm_num) (mul_pos (show (0 : ℝ) < 2 by norm_num) h6p)]
  fin_cases a <;> fin_cases b <;>
    dsimp only [uS2, vS2, wS2, uS2_raw, wS2_raw, mul6] at hab ⊢ <;>
    first
    | exact hneg
    | (exfalso; field_simp [h6] at hab; norm_num at hab)

theorem xS2_spectral_weights :
    let f : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (uS2 a + vS2 b) * wS2 c
    inner3 f f = 1 / 3 ∧
    inner3 f ψ_sgn = 0 ∧
    inner3 f ψ_std = 2 ∧
    (inner3 f ψ_std) ^ 2 / (216 * inner3 f f) = 1 / 18 := by
  have h6 : Real.sqrt 6 ≠ 0 := sqrt6_pos.ne'
  have h6p : 0 < Real.sqrt 6 := sqrt6_pos
  have h6s : Real.sqrt 6 ^ 2 = 6 := sqrt6_sq
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) := by positivity
  have hneg : -1 / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) ≤ 0 := by
    have : 0 < 1 / (2 * Real.sqrt 6) := by positivity
    rw [neg_div]; linarith
  have hzero1 : (1 : ℝ) / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) = 0 := by ring
  have hzero2 : (-1 : ℝ) / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) = 0 := by ring
  have hf_norm : inner3 (fun a b c => relu (uS2 a + vS2 b) * wS2 c)
      (fun a b c => relu (uS2 a + vS2 b) * wS2 c) = 1 / 3 := by
    simp only [inner3, fin6_sum, uS2, vS2, wS2, uS2_raw, wS2_raw, relu,
      hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    field_simp [h6]
    have h6q : Real.sqrt 6 ^ 4 = 36 := by
      rw [show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, h6s]; norm_num
    linarith [h6q]
  have hf_sgn : inner3 (fun a b c => relu (uS2 a + vS2 b) * wS2 c) ψ_sgn = 0 := by
    simp only [inner3, fin6_sum, uS2, vS2, wS2, uS2_raw, wS2_raw, relu,
      ψ_sgn, χ_sgn, mul6, inv6, hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    ring
  have hf_std : inner3 (fun a b c => relu (uS2 a + vS2 b) * wS2 c) ψ_std = 2 := by
    simp only [inner3, fin6_sum, uS2, vS2, wS2, uS2_raw, wS2_raw, relu,
      ψ_std, χ_std, mul6, inv6, hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    field_simp [h6]; rw [h6s]; ring
  refine ⟨hf_norm, hf_sgn, hf_std, ?_⟩
  rw [hf_norm, hf_std]; norm_num

/-- Tangential negative-definiteness of `L_0` on `T_{S_2} ∩ x_{S_2}^⊥`:
    every tangent vector `(du, dv, dw)` vanishing on all 16 tied gates of `x_{S_2}`
    and orthogonal to `x_{S_2}` satisfies `L_0(du, dv, dw) ≤ 0`. -/
theorem xS2_tangential_L0_nonpos (du dv dw : Fin 6 → ℝ)
    (hT : ∀ a b : Fin 6, uS2 a + vS2 b = 0 → du a + dv b = 0)
    (horth : vecInner du uS2 + vecInner dv vS2 + vecInner dw wS2 = 0) :
    (∑ a : Fin 6, ∑ b : Fin 6,
      (if a.val < 2 ∧ b.val < 2 then du a + dv b else 0) * centerVec dw (mul6 a b)) / 36 ≤ 0 := by
  have h6p : 0 < Real.sqrt 6 := sqrt6_pos
  have h6 : Real.sqrt 6 ≠ 0 := h6p.ne'
  have hz : ∀ a b : Fin 6, (a.val < 2 ∧ ¬ b.val < 2) ∨ (¬ a.val < 2 ∧ b.val < 2) → du a + dv b = 0 := by
    intro a b hab
    apply hT a b
    fin_cases a <;> fin_cases b <;> simp [uS2, vS2, uS2_raw] at hab ⊢ <;> ring
  have h02 := hz 0 2 (Or.inl ⟨by decide, by decide⟩)
  have h12 := hz 1 2 (Or.inl ⟨by decide, by decide⟩)
  have h03 := hz 0 3 (Or.inl ⟨by decide, by decide⟩)
  have h04 := hz 0 4 (Or.inl ⟨by decide, by decide⟩)
  have h05 := hz 0 5 (Or.inl ⟨by decide, by decide⟩)
  have h20 := hz 2 0 (Or.inr ⟨by decide, by decide⟩)
  have h21 := hz 2 1 (Or.inr ⟨by decide, by decide⟩)
  have h30 := hz 3 0 (Or.inr ⟨by decide, by decide⟩)
  have h40 := hz 4 0 (Or.inr ⟨by decide, by decide⟩)
  have h50 := hz 5 0 (Or.inr ⟨by decide, by decide⟩)
  -- Express all du, dv in terms of A = du 0 and B = dv 0
  set A := du 0
  set B := dv 0
  have hdu1 : du 1 = A := by linarith
  have hdv1 : dv 1 = B := by linarith
  have hdu2 : du 2 = -B := by linarith
  have hdu3 : du 3 = -B := by linarith
  have hdu4 : du 4 = -B := by linarith
  have hdu5 : du 5 = -B := by linarith
  have hdv2 : dv 2 = -A := by linarith
  have hdv3 : dv 3 = -A := by linarith
  have hdv4 : dv 4 = -A := by linarith
  have hdv5 : dv 5 = -A := by linarith
  have horth' : 6 * (A + B) + 3 * (centerVec dw 0 + centerVec dw 1) = 0 := by
    have hdu0 : du 0 = A := rfl
    have hdv0 : dv 0 = B := rfl
    simp only [vecInner, fin6_sum, uS2, vS2, wS2, uS2_raw, wS2_raw,
      hdu0, hdv0, hdu1, hdv1, hdu2, hdu3, hdu4, hdu5, hdv2, hdv3, hdv4, hdv5] at horth
    simp only [centerVec, fin6_sum]
    -- Direct algebraic simplification from horth
    have hEq : (6 * (A + B) + (2 * dw 0 + 2 * dw 1 - dw 2 - dw 3 - dw 4 - dw 5)) / (2 * Real.sqrt 6) = 0 := by
      have : (6 * (A + B) + (2 * dw 0 + 2 * dw 1 - dw 2 - dw 3 - dw 4 - dw 5)) / (2 * Real.sqrt 6) =
        A * (1 / (2 * Real.sqrt 6)) + A * (1 / (2 * Real.sqrt 6)) +
        -B * (-1 / (2 * Real.sqrt 6)) + -B * (-1 / (2 * Real.sqrt 6)) +
        -B * (-1 / (2 * Real.sqrt 6)) + -B * (-1 / (2 * Real.sqrt 6)) +
        (B * (1 / (2 * Real.sqrt 6)) + B * (1 / (2 * Real.sqrt 6)) +
        -A * (-1 / (2 * Real.sqrt 6)) + -A * (-1 / (2 * Real.sqrt 6)) +
        -A * (-1 / (2 * Real.sqrt 6)) + -A * (-1 / (2 * Real.sqrt 6))) +
        (dw 0 * (2 / (2 * Real.sqrt 6)) + dw 1 * (2 / (2 * Real.sqrt 6)) +
        dw 2 * (-1 / (2 * Real.sqrt 6)) + dw 3 * (-1 / (2 * Real.sqrt 6)) +
        dw 4 * (-1 / (2 * Real.sqrt 6)) + dw 5 * (-1 / (2 * Real.sqrt 6))) := by ring
      rw [this]; exact horth
    have hnum : 6 * (A + B) + (2 * dw 0 + 2 * dw 1 - dw 2 - dw 3 - dw 4 - dw 5) = 0 :=
      (div_eq_zero_iff.mp hEq).resolve_right (by positivity)
    linarith
  have hsum : (∑ a : Fin 6, ∑ b : Fin 6,
      (if a.val < 2 ∧ b.val < 2 then du a + dv b else 0) * centerVec dw (mul6 a b)) / 36 =
      (2 * (A + B) * (centerVec dw 0 + centerVec dw 1)) / 36 := by
    simp only [fin6_sum, mul6]
    norm_num
    rw [hdu1, hdv1]
    ring
  rw [hsum]
  have hcw : centerVec dw 0 + centerVec dw 1 = -2 * (A + B) := by linarith
  rw [hcw]
  nlinarith [sq_nonneg (A + B)]

/-! ## 2. Subgroup vector `x_{e}` (`H = {0}`, `q = √10/432`, `{sgn, std}`) -/

def uE_raw : Fin 6 → ℝ
  | 0 => 1 | _ => -1

def wE_raw : Fin 6 → ℝ
  | 0 => 5 | _ => -1

def uE (a : Fin 6) : ℝ := uE_raw a / (2 * Real.sqrt 6)
def vE (b : Fin 6) : ℝ := uE_raw b / (2 * Real.sqrt 6)
def wE (c : Fin 6) : ℝ := wE_raw c / Real.sqrt 60
def qE : ℝ := Real.sqrt 10 / 432

lemma wE_sum_zero : ∑ c : Fin 6, wE c = 0 := by
  rw [fin6_sum]; simp [wE, wE_raw]; ring

lemma centerVec_wE (c : Fin 6) : centerVec wE c = wE c := by
  simp [centerVec, wE_sum_zero]

theorem xE_norms_q_and_spectral :
    vecNormSq uE + vecNormSq vE = 1 / 2 ∧
    vecNormSq wE = 1 / 2 ∧
    singleNeuronQ uE vE wE = qE ∧
    (let f : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (uE a + vE b) * wE c
     inner3 f f = 1 / 12 ∧
     (inner3 f ψ_sgn) ^ 2 / (216 * inner3 f f) = 1 / 180 ∧
     (inner3 f ψ_std) ^ 2 / (216 * inner3 f f) = 1 / 45) ∧
    5 * neuronSgnEnergy uE vE wE = neuronCenteredEnergy uE vE wE := by
  have h6 : Real.sqrt 6 ≠ 0 := sqrt6_pos.ne'
  have h60 : Real.sqrt 60 ≠ 0 := sqrt60_pos.ne'
  have h10 : Real.sqrt 10 ≠ 0 := sqrt10_pos.ne'
  have h6s : Real.sqrt 6 ^ 2 = 6 := sqrt6_sq
  have h60s : Real.sqrt 60 ^ 2 = 60 := sqrt60_sq
  have h10s : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
  have hprod : Real.sqrt 6 * Real.sqrt 60 = 6 * Real.sqrt 10 := by
    have h1 : (Real.sqrt 6 * Real.sqrt 60) ^ 2 = (6 * Real.sqrt 10) ^ 2 := by
      rw [mul_pow, mul_pow, h6s, h60s, h10s]; norm_num
    nlinarith [sqrt6_pos, sqrt60_pos, sqrt10_pos, mul_pos sqrt6_pos sqrt60_pos]
  have hpos : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) := by positivity
  have hneg : -1 / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) ≤ 0 := by
    have : 0 < 1 / (2 * Real.sqrt 6) := by positivity
    rw [neg_div]; linarith
  have hzero1 : (1 : ℝ) / (2 * Real.sqrt 6) + -1 / (2 * Real.sqrt 6) = 0 := by ring
  have hzero2 : (-1 : ℝ) / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6) = 0 := by ring
  have huv : vecNormSq uE + vecNormSq vE = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, uE, vE, uE_raw]
    field_simp [h6]; rw [h6s]; ring
  have hw : vecNormSq wE = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, wE, wE_raw]
    field_simp [h60]; rw [h60s]; ring
  have hq : singleNeuronQ uE vE wE = qE := by
    simp only [singleNeuronQ, centerVec_wE, fin6_sum, uE, vE, wE, uE_raw, wE_raw,
      mul6, relu, qE, hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    have hsimp : (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (5 / Real.sqrt 60) / 36 =
        5 / (36 * (Real.sqrt 6 * Real.sqrt 60)) := by field_simp [h6, h60]; ring
    have : (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (5 / Real.sqrt 60) + 0 + 0 + 0 + 0 + 0 +
        (0 + 0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0 + 0) +
        (0 + 0 + 0 + 0 + 0 + 0) + (0 + 0 + 0 + 0 + 0 + 0) =
        (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (5 / Real.sqrt 60) := by ring
    simp only [zero_mul]
    rw [this, hsimp, hprod]
    field_simp [h10]; rw [h10s]; ring
  have hfnorm : inner3 (fun a b c => relu (uE a + vE b) * wE c)
      (fun a b c => relu (uE a + vE b) * wE c) = 1 / 12 := by
    simp only [inner3, fin6_sum, uE, vE, wE, uE_raw, wE_raw, relu,
      hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    field_simp [h6, h60]; rw [h6s, h60s]; ring
  have hfsgn : inner3 (fun a b c => relu (uE a + vE b) * wE c) ψ_sgn = 1 / Real.sqrt 10 := by
    simp only [inner3, fin6_sum, uE, vE, wE, uE_raw, wE_raw, relu,
      ψ_sgn, χ_sgn, mul6, inv6, hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    have h1 : (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (5 / Real.sqrt 60) * 1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * -1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * -1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * 1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * 1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * -1 =
      6 / (Real.sqrt 6 * Real.sqrt 60) := by field_simp [h6, h60]; ring
    simp only [zero_mul, add_zero]
    rw [h1, hprod]; field_simp [h10]
  have hfstd : inner3 (fun a b c => relu (uE a + vE b) * wE c) ψ_std = 2 / Real.sqrt 10 := by
    simp only [inner3, fin6_sum, uE, vE, wE, uE_raw, wE_raw, relu,
      ψ_std, χ_std, mul6, inv6, hzero1, hzero2, max_self, max_eq_right hpos, max_eq_left hneg]
    have h1 : (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (5 / Real.sqrt 60) * 2 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * 0 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * 0 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * -1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * -1 +
      (1 / (2 * Real.sqrt 6) + 1 / (2 * Real.sqrt 6)) * (-1 / Real.sqrt 60) * 0 =
      12 / (Real.sqrt 6 * Real.sqrt 60) := by field_simp [h6, h60]; ring
    simp only [zero_mul, add_zero]
    rw [h1, hprod]; field_simp [h10]; ring
  have hbsgn : (inner3 (fun a b c => relu (uE a + vE b) * wE c) ψ_sgn) ^ 2 /
      (216 * inner3 (fun a b c => relu (uE a + vE b) * wE c)
        (fun a b c => relu (uE a + vE b) * wE c)) = 1 / 180 := by
    rw [hfsgn, hfnorm, div_pow, one_pow, h10s]; norm_num
  have hbstd : (inner3 (fun a b c => relu (uE a + vE b) * wE c) ψ_std) ^ 2 /
      (216 * inner3 (fun a b c => relu (uE a + vE b) * wE c)
        (fun a b c => relu (uE a + vE b) * wE c)) = 1 / 45 := by
    rw [hfstd, hfnorm, div_pow, h10s]; norm_num
  have himp : 5 * neuronSgnEnergy uE vE wE = neuronCenteredEnergy uE vE wE := by
    simp only [neuronSgnEnergy, neuronCenteredEnergy, projSgnEnergy, vecNormSq, vecInner,
      centerVec, fin6_sum, uE, vE, wE, uE_raw, wE_raw, χ_sgn]
    field_simp [h6, h60]; rw [h6s, h60s]; ring
  exact ⟨huv, hw, hq, ⟨hfnorm, hbsgn, hbstd⟩, himp⟩

theorem xE_tied_w_neg :
    ∀ a b : Fin 6, uE a + vE b = 0 → wE (mul6 a b) < 0 := by
  have h6p : 0 < Real.sqrt 6 := sqrt6_pos
  have h6 : Real.sqrt 6 ≠ 0 := h6p.ne'
  have h60p : 0 < Real.sqrt 60 := sqrt60_pos
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    simp only [uE, vE, wE, uE_raw, wE_raw, mul6] at hab ⊢ <;>
    first
    | (rw [neg_div]; linarith [div_pos (show (0 : ℝ) < 1 by norm_num) h60p])
    | (exfalso; field_simp [h6] at hab; norm_num at hab)

/-! ## 3. Four-gate obstruction at `x* ∈ F_9 ∩ S^{17}` -/

def uBif : Fin 6 → ℝ
  | 0 => 0 | 1 => 0 | 2 => -1 / 4 | 3 => -1 / 4 | 4 => 1 / 4 | 5 => -1 / 4

def vBif : Fin 6 → ℝ
  | 0 => 0 | 1 => -1 / 4 | 2 => 0 | 3 => -1 / 4 | 4 => 1 / 4 | 5 => -1 / 4

def wBif_raw : Fin 6 → ℝ
  | 0 => -1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => 1

def wBif (c : Fin 6) : ℝ := wBif_raw c / (2 * Real.sqrt 3)
def qBif : ℝ := 1 / (48 * Real.sqrt 3)

lemma wBif_sum_zero : ∑ c : Fin 6, wBif c = 0 := by
  rw [fin6_sum]; simp [wBif, wBif_raw]; ring

lemma centerVec_wBif (c : Fin 6) : centerVec wBif c = wBif c := by
  simp [centerVec, wBif_sum_zero]

theorem xBif_norms_q_and_spectral :
    vecNormSq uBif + vecNormSq vBif = 1 / 2 ∧
    vecNormSq wBif = 1 / 2 ∧
    singleNeuronQ uBif vBif wBif = qBif ∧
    (let f : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (uBif a + vBif b) * wBif c
     inner3 f f = 1 / 4 ∧
     (inner3 f ψ_sgn) ^ 2 / (216 * inner3 f f) = 1 / 648 ∧
     (inner3 f ψ_std) ^ 2 / (216 * inner3 f f) = 2 / 81) := by
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have h3s : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  have huv : vecNormSq uBif + vecNormSq vBif = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, uBif, vBif]; norm_num
  have hw : vecNormSq wBif = 1 / 2 := by
    simp only [vecNormSq, fin6_sum, wBif, wBif_raw]
    field_simp [h3]; rw [h3s]; ring
  have hq : singleNeuronQ uBif vBif wBif = qBif := by
    simp only [singleNeuronQ, centerVec_wBif, fin6_sum, uBif, vBif, wBif, wBif_raw, mul6, relu, qBif]
    norm_num
    field_simp [h3]; ring
  have hfnorm : inner3 (fun a b c => relu (uBif a + vBif b) * wBif c)
      (fun a b c => relu (uBif a + vBif b) * wBif c) = 1 / 4 := by
    simp only [inner3, fin6_sum, uBif, vBif, wBif, wBif_raw, relu]
    norm_num
    field_simp [h3]; rw [h3s]; ring
  have hfsgn : inner3 (fun a b c => relu (uBif a + vBif b) * wBif c) ψ_sgn = 1 / (2 * Real.sqrt 3) := by
    simp only [inner3, fin6_sum, uBif, vBif, wBif, wBif_raw, relu, ψ_sgn, χ_sgn, mul6, inv6]
    norm_num
    field_simp [h3]; ring
  have hfstd : inner3 (fun a b c => relu (uBif a + vBif b) * wBif c) ψ_std = 2 / Real.sqrt 3 := by
    simp only [inner3, fin6_sum, uBif, vBif, wBif, wBif_raw, relu, ψ_std, χ_std, mul6, inv6]
    norm_num
    field_simp [h3]; ring
  have hbsgn : (inner3 (fun a b c => relu (uBif a + vBif b) * wBif c) ψ_sgn) ^ 2 /
      (216 * inner3 (fun a b c => relu (uBif a + vBif b) * wBif c)
        (fun a b c => relu (uBif a + vBif b) * wBif c)) = 1 / 648 := by
    rw [hfsgn, hfnorm, div_pow, one_pow, mul_pow, h3s]; norm_num
  have hbstd : (inner3 (fun a b c => relu (uBif a + vBif b) * wBif c) ψ_std) ^ 2 /
      (216 * inner3 (fun a b c => relu (uBif a + vBif b) * wBif c)
        (fun a b c => relu (uBif a + vBif b) * wBif c)) = 2 / 81 := by
    rw [hfstd, hfnorm, div_pow, h3s]; norm_num
  exact ⟨huv, hw, hq, ⟨hfnorm, hbsgn, hbstd⟩⟩

/-- Exact gate classification at `x*`: the unique tied gate with positive weight is `(1, 2) → 3`;
    all other 9 tied gates have strictly negative `wBif (mul6 a b) < 0`. -/
theorem xBif_tied_gate_signs :
    ∀ a b : Fin 6, uBif a + vBif b = 0 →
      (a = 1 ∧ b = 2 ∧ 0 < wBif (mul6 a b)) ∨ (¬(a = 1 ∧ b = 2) ∧ wBif (mul6 a b) < 0) := by
  have h3p : 0 < Real.sqrt 3 := sqrt3_pos
  have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 3) := by positivity
  have hneg : (-1 : ℝ) / (2 * Real.sqrt 3) < 0 := by rw [neg_div]; linarith
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    dsimp only [uBif, vBif, wBif, wBif_raw, mul6] at hab ⊢ <;>
    first
    | (left; exact ⟨rfl, rfl, hpos⟩)
    | (right; exact ⟨by decide, hneg⟩)
    | (norm_num at hab)

/-- Infeasible formal slopes on `F_9` at `x*`:
    `1` on the 5 strictly positive gates plus `(0, 2)` and `(1, 0)`,
    `3/4` on the 6 outer tied gates, and `0` on `(0, 0)`, `(1, 2)`, and all negative gates. -/
def sBif (a b : Fin 6) : ℝ :=
  match a.val, b.val with
  | 0, 4 => 1 | 1, 4 => 1 | 4, 0 => 1 | 4, 2 => 1 | 4, 4 => 1
  | 0, 2 => 1 | 1, 0 => 1
  | 2, 4 => 3 / 4 | 3, 4 => 3 / 4 | 5, 4 => 3 / 4
  | 4, 1 => 3 / 4 | 4, 3 => 3 / 4 | 4, 5 => 3 / 4
  | _, _ => 0

def reluBif (a b : Fin 6) : ℝ :=
  match a.val, b.val with
  | 0, 4 => 1 / 4 | 1, 4 => 1 / 4 | 4, 0 => 1 / 4 | 4, 2 => 1 / 4 | 4, 4 => 1 / 2
  | _, _ => 0

lemma relu_uBif_vBif (a b : Fin 6) : relu (uBif a + vBif b) = reluBif a b := by
  fin_cases a <;> fin_cases b <;> norm_num [relu, uBif, vBif, reluBif]

theorem xBif_formal_coordinate_balance :
    (∀ a : Fin 6, (∑ b : Fin 6, sBif a b * wBif (mul6 a b)) / 36 = 2 * qBif * uBif a) ∧
    (∀ b : Fin 6, (∑ a : Fin 6, sBif a b * wBif (mul6 a b)) / 36 = 2 * qBif * vBif b) ∧
    (∀ c : Fin 6, (∑ a : Fin 6, ∑ b : Fin 6,
      (if mul6 a b = c then relu (uBif a + vBif b) else 0)) / 36 -
      (∑ a : Fin 6, ∑ b : Fin 6, relu (uBif a + vBif b)) / 216 = 2 * qBif * wBif c) := by
  have h3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have h3s : Real.sqrt 3 ^ 2 = 3 := sqrt3_sq
  refine ⟨?_, ?_, ?_⟩
  · intro a; fin_cases a <;>
      (simp only [fin6_sum, sBif, wBif, wBif_raw, mul6, qBif, uBif]; norm_num; field_simp [h3]; ring)
  · intro b; fin_cases b <;>
      (simp only [fin6_sum, sBif, wBif, wBif_raw, mul6, qBif, vBif]; norm_num; field_simp [h3]; ring)
  · intro c
    simp_rw [relu_uBif_vBif]
    fin_cases c <;>
      (simp only [fin6_sum, Fin.ext_iff]; dsimp only [reluBif, mul6, wBif, wBif_raw, qBif];
       norm_num; field_simp [h3]; rw [h3s]; ring)

/-- The four indicators of every strict additive chamber satisfy this cut. -/
theorem chamber_cut (a b c d : ℝ) (h : a + d = b + c) :
    (if b > 0 then (1 : ℝ) else 0) + (if c > 0 then (1 : ℝ) else 0) -
      (if a > 0 then (1 : ℝ) else 0) - (if d > 0 then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> linarith

/-- At x*, preserving the weighted normal sum forces s₀₀ = -t,
    s₀₂ = s₁₀ = 1+t and s₁₂ = t. The cut fails for every t ≥ 0. -/
theorem formal_balance_outside_cut (t : ℝ) (ht : 0 ≤ t) :
    1 < (sBif 0 2 + t) + (sBif 1 0 + t) - (sBif 0 0 - t) - (sBif 1 2 + t) := by
  norm_num [sBif]
  linarith

/-- Common tie fraction and the three scalar forces before weight decay.
    T is the mean sign under the active-row probabilities. -/
theorem sign_branch_forces (a b T : ℝ) (h0 : 0 ≤ T) (h1 : T < 1) :
    let p := (1 - T) / 2
    0 < p ∧ p < 1 ∧
    (3 * b * (1 - T) - 3 * b * p) / 36 = b * (1 - T) / 24 ∧
    -3 * b * p / 36 = -(b * (1 - T) / 24) ∧
    2 * a * (3 - 9 * ((1 + T) / 6)) / 36 = a * (1 - T) / 12 ∧
    2 * a * (0 - 9 * ((1 - T) / 6)) / 36 = -(a * (1 - T) / 12) := by
  dsimp only
  exact ⟨by linarith, by linarith, by ring, by ring, by ring, by ring⟩

end MAIS_O55_Closure

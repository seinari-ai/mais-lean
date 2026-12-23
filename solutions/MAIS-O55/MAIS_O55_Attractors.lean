/-
MAIS-O55: Golden-ratio vector: norms, scores, impurity, gate signs, half-slope
coordinate equations and a quadratic bound on the tie subspace.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O55_Attractors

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

/-! ## 1. The Golden-Ratio Maximally-Impure Strict Local Maximum `x^(5)` -/

def s5 : ℝ := Real.sqrt 5
def phi2 : ℝ := (3 + s5) / 2
def phim2 : ℝ := (3 - s5) / 2

lemma s5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma s5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
lemma s5_gt_2 : 2 < s5 := by
  have : (2 : ℝ) ^ 2 < s5 ^ 2 := by rw [s5_sq]; norm_num
  nlinarith [s5_pos]
lemma s5_lt_3 : s5 < 3 := by
  have : s5 ^ 2 < (3 : ℝ) ^ 2 := by rw [s5_sq]; norm_num
  nlinarith [s5_pos]

def u5r : Fin 6 → ℝ
  | 0 => phi2 | 1 => -1 | 2 => -1 | 3 => -s5 | 4 => phi2 | 5 => -1

def v5r : Fin 6 → ℝ
  | 0 => 1 | 1 => s5 | 2 => -phi2 | 3 => 1 | 4 => 1 | 5 => -phi2

def w5r : Fin 6 → ℝ
  | 0 => 1 | 1 => -phim2 | 2 => -phim2 | 3 => 1 | 4 => 1 | 5 => -s5

/-- Normalization scalars: `‖u5r‖² + ‖v5r‖² = 6(5+√5)`, `‖w5r‖² = 3(5-√5)`. -/
def c_uv5 : ℝ := Real.sqrt (12 * (5 + s5))
def c_w5 : ℝ := Real.sqrt (6 * (5 - s5))

def u5 (a : Fin 6) : ℝ := u5r a / c_uv5
def v5 (b : Fin 6) : ℝ := v5r b / c_uv5
def w5 (c : Fin 6) : ℝ := w5r c / c_w5

def q5 : ℝ := (Real.sqrt 2 + Real.sqrt 10) / 288

lemma c_uv5_pos : 0 < c_uv5 := Real.sqrt_pos.mpr (by linarith [s5_pos])
lemma c_w5_pos : 0 < c_w5 := Real.sqrt_pos.mpr (by linarith [s5_lt_3])
lemma c_uv5_sq : c_uv5 ^ 2 = 12 * (5 + s5) := Real.sq_sqrt (by linarith [s5_pos])
lemma c_w5_sq : c_w5 ^ 2 = 6 * (5 - s5) := Real.sq_sqrt (by linarith [s5_lt_3])
lemma c_prod_sq : (c_uv5 * c_w5) ^ 2 = 1440 := by
  rw [mul_pow, c_uv5_sq, c_w5_sq]
  have h5 := s5_sq
  nlinarith

lemma c_prod_eq : c_uv5 * c_w5 = 12 * Real.sqrt 10 := by
  have h1 : 0 < c_uv5 * c_w5 := mul_pos c_uv5_pos c_w5_pos
  have h2 : 0 < 12 * Real.sqrt 10 := by positivity
  have hsq : (c_uv5 * c_w5) ^ 2 = (12 * Real.sqrt 10) ^ 2 := by
    rw [c_prod_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

lemma u5r_sum : ∑ a : Fin 6, u5r a = 0 := by
  simp only [Fin.sum_univ_six, u5r, phi2]; ring
lemma v5r_sum : ∑ b : Fin 6, v5r b = 0 := by
  simp only [Fin.sum_univ_six, v5r, phi2]; ring
lemma w5r_sum : ∑ c : Fin 6, w5r c = 0 := by
  simp only [Fin.sum_univ_six, w5r, phim2]; ring

lemma u5_center (a : Fin 6) : centerVec u5 a = u5 a := by
  unfold centerVec u5; rw [← Finset.sum_div, u5r_sum]; simp
lemma v5_center (b : Fin 6) : centerVec v5 b = v5 b := by
  unfold centerVec v5; rw [← Finset.sum_div, v5r_sum]; simp
lemma w5_center (c : Fin 6) : centerVec w5 c = w5 c := by
  unfold centerVec w5; rw [← Finset.sum_div, w5r_sum]; simp

lemma u5_center_eq : centerVec u5 = u5 := funext u5_center
lemma v5_center_eq : centerVec v5 = v5 := funext v5_center
lemma w5_center_eq : centerVec w5 = w5 := funext w5_center

theorem x5_norms :
    vecNormSq u5 + vecNormSq v5 = 1 / 2 ∧ vecNormSq w5 = 1 / 2 := by
  have h5 := s5_sq
  have huv_r : vecNormSq u5r + vecNormSq v5r = 6 * (5 + s5) := by
    simp only [vecNormSq, Fin.sum_univ_six, u5r, v5r, phi2]
    nlinarith
  have hw_r : vecNormSq w5r = 3 * (5 - s5) := by
    simp only [vecNormSq, Fin.sum_univ_six, w5r, phim2]
    nlinarith
  have huv : vecNormSq u5 + vecNormSq v5 = (vecNormSq u5r + vecNormSq v5r) / c_uv5 ^ 2 := by
    simp only [vecNormSq, u5, v5, div_pow, ← Finset.sum_div, ← add_div]
  have hw : vecNormSq w5 = vecNormSq w5r / c_w5 ^ 2 := by
    simp only [vecNormSq, w5, div_pow, ← Finset.sum_div]
  rw [huv, huv_r, c_uv5_sq, hw, hw_r, c_w5_sq]
  have h1 : 5 + s5 ≠ 0 := by linarith [s5_pos]
  have h2 : 5 - s5 ≠ 0 := by linarith [s5_lt_3]
  constructor <;> field_simp [h1, h2] <;> ring

theorem x5_maximally_impure :
    neuronCenteredEnergy u5 v5 w5 = 1 ∧
    neuronSgnEnergy u5 v5 w5 = 1 / 2 ∧
    neuronStdEnergy u5 v5 w5 = 1 / 2 := by
  have hcent : neuronCenteredEnergy u5 v5 w5 = 1 := by
    unfold neuronCenteredEnergy
    rw [u5_center_eq, v5_center_eq, w5_center_eq]
    linarith [x5_norms.1, x5_norms.2]
  have hu_ip : vecInner u5r χ_sgn = 6 := by
    simp only [vecInner, Fin.sum_univ_six, u5r, χ_sgn, phi2]; ring
  have hv_ip : vecInner v5r χ_sgn = 6 := by
    simp only [vecInner, Fin.sum_univ_six, v5r, χ_sgn, phi2]; ring
  have hw_ip : vecInner w5r χ_sgn = 6 := by
    simp only [vecInner, Fin.sum_univ_six, w5r, χ_sgn, phim2]; ring
  have hpu : projSgnEnergy u5 = 6 / c_uv5 ^ 2 := by
    unfold projSgnEnergy; rw [u5_center_eq]
    have : vecInner u5 χ_sgn = vecInner u5r χ_sgn / c_uv5 := by
      simp only [vecInner, u5, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, hu_ip, div_pow]; ring
  have hpv : projSgnEnergy v5 = 6 / c_uv5 ^ 2 := by
    unfold projSgnEnergy; rw [v5_center_eq]
    have : vecInner v5 χ_sgn = vecInner v5r χ_sgn / c_uv5 := by
      simp only [vecInner, v5, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, hv_ip, div_pow]; ring
  have hpw : projSgnEnergy w5 = 6 / c_w5 ^ 2 := by
    unfold projSgnEnergy; rw [w5_center_eq]
    have : vecInner w5 χ_sgn = vecInner w5r χ_sgn / c_w5 := by
      simp only [vecInner, w5, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, hw_ip, div_pow]; ring
  have hsgn : neuronSgnEnergy u5 v5 w5 = 1 / 2 := by
    unfold neuronSgnEnergy
    rw [hpu, hpv, hpw, c_uv5_sq, c_w5_sq]
    have h1 : 5 + s5 ≠ 0 := by linarith [s5_pos]
    have h2 : 5 - s5 ≠ 0 := by linarith [s5_lt_3]
    have h5 := s5_sq
    field_simp [h1, h2]
    nlinarith
  refine ⟨hcent, hsgn, ?_⟩
  unfold neuronStdEnergy; linarith

/-- Sign classification of the 36 preactivations `u5r a + v5r b`:
    11 strictly positive, 14 identically zero (tied), 11 strictly negative. -/
def isPos5 (a b : Fin 6) : Bool :=
  match a, b with
  | 0, 0 | 0, 1 | 0, 3 | 0, 4 | 1, 1 | 2, 1 | 4, 0
  | 4, 1 | 4, 3 | 4, 4 | 5, 1 => true
  | _, _ => false

def isZero5 (a b : Fin 6) : Bool :=
  match a, b with
  | 0, 2 | 0, 5 | 1, 0 | 1, 3 | 1, 4 | 2, 0 | 2, 3
  | 2, 4 | 3, 1 | 4, 2 | 4, 5 | 5, 0 | 5, 3 | 5, 4 => true
  | _, _ => false

lemma pre5_signs (a b : Fin 6) :
    (isPos5 a b = true → 0 < u5r a + v5r b) ∧
    (isZero5 a b = true → u5r a + v5r b = 0) ∧
    (isPos5 a b = false ∧ isZero5 a b = false → u5r a + v5r b < 0) := by
  have h2 := s5_gt_2; have h3 := s5_lt_3
  fin_cases a <;> fin_cases b <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (try simp [isPos5, isZero5] at h) <;>
    simp [u5r, v5r, phi2] <;> linarith

/-- Every one of the 14 tied gates at `x^(5)` has strictly negative `w5r (mul6 a b) < 0`. -/
theorem x5_tied_w_neg (a b : Fin 6) (hz : isZero5 a b = true) : w5r (mul6 a b) < 0 := by
  have h2 := s5_gt_2; have h3 := s5_lt_3
  fin_cases a <;> fin_cases b <;> simp [isZero5] at hz <;>
    simp [mul6, w5r, phim2] <;> linarith

lemma relu_u5r_v5r (a b : Fin 6) :
    relu (u5r a + v5r b) = if isPos5 a b then u5r a + v5r b else 0 := by
  have h := pre5_signs a b
  unfold relu
  by_cases hp : isPos5 a b = true
  · simp only [hp, ↓reduceIte]; exact max_eq_right (h.1 hp).le
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have hpf : isPos5 a b = false := Bool.eq_false_iff.mpr hp
    by_cases hz : isZero5 a b = true
    · rw [h.2.1 hz]; simp
    · have hzf : isZero5 a b = false := Bool.eq_false_iff.mpr hz
      exact max_eq_left (h.2.2 ⟨hpf, hzf⟩).le

/-- Exact correlation value `q(x^(5)) = (√2 + √10) / 288`. -/
theorem x5_q_exact : singleNeuronQ u5 v5 w5 = q5 := by
  have hscale : singleNeuronQ u5 v5 w5 =
      (∑ a : Fin 6, ∑ b : Fin 6, relu (u5r a + v5r b) * w5r (mul6 a b)) / (36 * (c_uv5 * c_w5)) := by
    unfold singleNeuronQ
    simp_rw [w5_center]
    have hpt : ∀ a b : Fin 6, relu (u5 a + v5 b) * w5 (mul6 a b) =
        (relu (u5r a + v5r b) * w5r (mul6 a b)) / (c_uv5 * c_w5) := by
      intro a b
      unfold u5 v5 w5 relu
      have hc1 : 0 ≤ 1 / c_uv5 := by positivity [c_uv5_pos]
      have h1 : u5r a / c_uv5 + v5r b / c_uv5 = (1 / c_uv5) * (u5r a + v5r b) := by ring
      have hmax : max 0 ((1 / c_uv5) * (u5r a + v5r b)) = (1 / c_uv5) * max 0 (u5r a + v5r b) := by
        rw [mul_max_of_nonneg _ _ hc1, mul_zero]
      rw [h1, hmax]; ring
    simp_rw [hpt, ← Finset.sum_div]; ring
  rw [hscale]
  have hnum : ∑ a : Fin 6, ∑ b : Fin 6, relu (u5r a + v5r b) * w5r (mul6 a b) = 3 * (5 + s5) := by
    simp_rw [relu_u5r_v5r]
    simp only [Fin.sum_univ_six, isPos5, ↓reduceIte, Bool.false_eq_true,
      zero_mul, mul6, u5r, v5r, w5r, phi2, phim2]
    have h5 := s5_sq
    nlinarith
  rw [hnum, c_prod_eq]
  unfold q5 s5
  have h10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h210 : Real.sqrt 2 * Real.sqrt 10 = 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : Real.sqrt (2 * 10) = Real.sqrt (4 * 5) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  field_simp [h10.ne']
  nlinarith [h10sq, h210]

/-- Exact spectral weights of `x^(5)`:
    `b_sgn² = (3 + √5)² / 720` and `b_std² = 1 / 720` (both strictly positive!). -/
theorem x5_spectral_weights :
    let f5 : Fin 6 → Fin 6 → Fin 6 → ℝ := fun a b c => relu (u5r a + v5r b) * w5r c
    inner3 (centerLogits f5) (centerLogits f5) = 1080 ∧
    inner3 (centerLogits f5) ψ_sgn = 18 * (3 + s5) ∧
    inner3 (centerLogits f5) ψ_std = 18 := by
  intro f5
  have hf_cent : centerLogits f5 = f5 := by
    funext a b c; unfold centerLogits f5
    have h0 : ∑ c' : Fin 6, relu (u5r a + v5r b) * w5r c' = 0 := by
      rw [← Finset.mul_sum, w5r_sum, mul_zero]
    rw [h0]; ring
  rw [hf_cent]
  have hact_sq : ∑ a : Fin 6, ∑ b : Fin 6, relu (u5r a + v5r b) ^ 2 = 18 * (5 + s5) := by
    simp_rw [relu_u5r_v5r]
    simp only [Fin.sum_univ_six, isPos5, ↓reduceIte, Bool.false_eq_true, u5r, v5r, phi2]
    have h5 := s5_sq; nlinarith
  have hw_sq : ∑ c : Fin 6, w5r c ^ 2 = 3 * (5 - s5) := by
    simp only [Fin.sum_univ_six, w5r, phim2]; have h5 := s5_sq; nlinarith
  have hnorm : inner3 f5 f5 = 1080 := by
    unfold inner3 f5
    have hsep : ∀ a b, ∑ c : Fin 6, (relu (u5r a + v5r b) * w5r c) * (relu (u5r a + v5r b) * w5r c) =
        relu (u5r a + v5r b) ^ 2 * ∑ c : Fin 6, w5r c ^ 2 := by
      intro a b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hsep, ← Finset.sum_mul, hact_sq, hw_sq]
    have h5 := s5_sq; nlinarith
  -- Compute s(d) = ∑_{ab=d} relu(u5r a + v5r b) for inner3 with ψ_sgn, ψ_std
  -- Since ∑_c w5r c * χ_ρ(ab c⁻¹) = (w5r * χ_ρ)(ab):
  have hconv_sgn : ∀ d : Fin 6, ∑ c : Fin 6, w5r c * χ_sgn (mul6 d (inv6 c)) = 6 * χ_sgn d := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, w5r, χ_sgn, mul6, inv6, phim2] <;> ring
  have hconv_std : ∀ d : Fin 6, ∑ c : Fin 6, w5r c * χ_std (mul6 d (inv6 c)) =
      3 * w5r d - 3 * χ_sgn d := by
    intro d; fin_cases d <;> simp [Fin.sum_univ_six, w5r, χ_std, χ_sgn, mul6, inv6, phim2] <;> ring
  have hsgn_ip : inner3 f5 ψ_sgn = 18 * (3 + s5) := by
    unfold inner3 f5 ψ_sgn
    have h1 : ∀ a b, ∑ c : Fin 6, relu (u5r a + v5r b) * w5r c * χ_sgn (mul6 (mul6 a b) (inv6 c)) =
        relu (u5r a + v5r b) * (6 * χ_sgn (mul6 a b)) := by
      intro a b
      rw [← hconv_sgn (mul6 a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, relu_u5r_v5r]
    simp only [Fin.sum_univ_six, isPos5, ↓reduceIte, Bool.false_eq_true, zero_mul, mul6, u5r, v5r, χ_sgn, phi2]
    ring
  have hstd_ip : inner3 f5 ψ_std = 18 := by
    unfold inner3 f5 ψ_std
    have h1 : ∀ a b, ∑ c : Fin 6, relu (u5r a + v5r b) * w5r c * χ_std (mul6 (mul6 a b) (inv6 c)) =
        relu (u5r a + v5r b) * (3 * w5r (mul6 a b) - 3 * χ_sgn (mul6 a b)) := by
      intro a b
      rw [← hconv_std (mul6 a b), Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [h1, relu_u5r_v5r]
    simp only [Fin.sum_univ_six, isPos5, ↓reduceIte, Bool.false_eq_true, zero_mul, mul6, u5r, v5r, w5r, χ_sgn, phi2, phim2]
    have h5 := s5_sq; nlinarith
  exact ⟨hnorm, hsgn_ip, hstd_ip⟩

lemma sum_isPos5 (f : Fin 6 → Fin 6 → ℝ) :
    ∑ a : Fin 6, ∑ b : Fin 6, (if isPos5 a b then f a b else 0) =
    f 0 0 + f 0 1 + f 0 3 + f 0 4 + f 1 1 + f 2 1 + f 4 0 + f 4 1 + f 4 3 + f 4 4 + f 5 1 := by
  simp only [Fin.sum_univ_six, isPos5, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
  ring

/-- Exact half-slope (`α = 1/2`) Clarke stationarity at `x^(5)`:
    `∇Q_{lin}(x^(5)) = 2 q_5 x^(5)` in every coordinate `u, v, w`. -/
theorem x5_half_slope_stationary :
    (∀ a : Fin 6, (∑ b : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5 (mul6 a b)) / 36
        = 2 * q5 * u5 a) ∧
    (∀ b : Fin 6, (∑ a : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5 (mul6 a b)) / 36
        = 2 * q5 * v5 b) ∧
    (∀ c : Fin 6, (∑ a : Fin 6, ∑ b : Fin 6,
        (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) *
          (u5 a + v5 b) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6)) / 36
        = 2 * q5 * w5 c) := by
  have h5 := s5_sq
  have h25 : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h210 : Real.sqrt 2 * Real.sqrt 10 = 2 * s5 := by
    unfold s5; rw [← Real.sqrt_mul (by norm_num)]
    have : Real.sqrt (2 * 10) = Real.sqrt (4 * 5) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hratio_uv : 2 * q5 * (c_w5 / c_uv5) = 1 / 72 := by
    have hrew : c_w5 / c_uv5 = (c_uv5 * c_w5) / c_uv5 ^ 2 := by
      field_simp [c_uv5_pos.ne']
    rw [hrew, c_prod_eq, c_uv5_sq]
    unfold q5
    have h1 : 5 + s5 ≠ 0 := by linarith [s5_pos]
    field_simp [h1]
    nlinarith [h210, h10sq]
  have hratio_w : 2 * q5 * (c_uv5 / c_w5) = phi2 / 36 := by
    have hrew : c_uv5 / c_w5 = (c_uv5 * c_w5) / c_w5 ^ 2 := by
      field_simp [c_w5_pos.ne']
    rw [hrew, c_prod_eq, c_w5_sq]
    unfold q5 phi2
    have h2 : 5 - s5 ≠ 0 := by linarith [s5_lt_3]
    field_simp [h2]
    nlinarith [h210, h10sq, h5]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hraw : ∑ b : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5r (mul6 a b) =
        (1 / 2) * u5r a := by
      fin_cases a <;> simp [Fin.sum_univ_six, isPos5, isZero5, mul6, w5r, u5r, phi2, phim2] <;> ring
    have h1 : (∑ b : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5 (mul6 a b)) / 36 =
        ((1 / 2) * u5r a) / (36 * c_w5) := by
      unfold w5
      simp_rw [mul_div_assoc', ← Finset.sum_div, hraw]
      ring
    rw [h1]; unfold u5
    have hcw : c_w5 ≠ 0 := c_w5_pos.ne'
    have hcuv : c_uv5 ≠ 0 := c_uv5_pos.ne'
    have : 2 * q5 * (u5r a / c_uv5) = (2 * q5 * (c_w5 / c_uv5)) * (u5r a / c_w5) := by
      field_simp [hcw, hcuv]
    rw [this, hratio_uv]; ring
  · intro b
    have hraw : ∑ a : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5r (mul6 a b) =
        (1 / 2) * v5r b := by
      fin_cases b <;> simp [Fin.sum_univ_six, isPos5, isZero5, mul6, w5r, v5r, phi2, phim2] <;> ring
    have h1 : (∑ a : Fin 6, (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * w5 (mul6 a b)) / 36 =
        ((1 / 2) * v5r b) / (36 * c_w5) := by
      unfold w5
      simp_rw [mul_div_assoc', ← Finset.sum_div, hraw]
      ring
    rw [h1]; unfold v5
    have hcw : c_w5 ≠ 0 := c_w5_pos.ne'
    have hcuv : c_uv5 ≠ 0 := c_uv5_pos.ne'
    have : 2 * q5 * (v5r b / c_uv5) = (2 * q5 * (c_w5 / c_uv5)) * (v5r b / c_w5) := by
      field_simp [hcw, hcuv]
    rw [this, hratio_uv]; ring
  · intro c
    have hraw : ∑ a : Fin 6, ∑ b : Fin 6,
        (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) *
          (u5r a + v5r b) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) = phi2 * w5r c := by
      have hterm : ∀ a b : Fin 6,
          (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) * (u5r a + v5r b) *
            ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) =
          if isPos5 a b then (u5r a + v5r b) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) else 0 := by
        intro a b
        by_cases hp : isPos5 a b = true
        · simp [hp]
        · by_cases hz : isZero5 a b = true
          · simp [hp, hz, (pre5_signs a b).2.1 hz]
          · simp [hp, hz]
      simp_rw [hterm]
      rw [sum_isPos5]
      fin_cases c <;>
        (dsimp only; simp only [mul6, u5r, v5r, w5r, phi2, phim2]; norm_num [Fin.ext_iff];
         ring_nf; try rw [h5]; ring)
    have h1 : (∑ a : Fin 6, ∑ b : Fin 6,
        (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) *
          (u5 a + v5 b) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6)) / 36 =
        (phi2 * w5r c) / (36 * c_uv5) := by
      unfold u5 v5
      have hpt : ∀ a b : Fin 6,
          (if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) *
            (u5r a / c_uv5 + v5r b / c_uv5) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) =
          ((if isPos5 a b then (1 : ℝ) else if isZero5 a b then 1 / 2 else 0) *
            (u5r a + v5r b) * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6)) / c_uv5 := by
        intro a b; ring
      simp_rw [hpt, ← Finset.sum_div]
      rw [hraw]; ring
    rw [h1]; unfold w5
    have hcw : c_w5 ≠ 0 := c_w5_pos.ne'
    have hcuv : c_uv5 ≠ 0 := c_uv5_pos.ne'
    calc (phi2 * w5r c) / (36 * c_uv5)
        = (phi2 / 36) * (w5r c / c_uv5) := by ring
      _ = (2 * q5 * (c_uv5 / c_w5)) * (w5r c / c_uv5) := by rw [hratio_w]
      _ = 2 * q5 * (w5r c / c_w5) := by field_simp [hcw, hcuv]

/-- **Exact tangential Hessian negative-definiteness at `x^(5)`:**
    For EVERY perturbation `(du, dv, dw)` lying in the tied subspace `T`
    (`du a + dv b = 0` on all 14 tied gates) and orthogonal to `x^(5)`:
    `Q_lin(du, dv, dw) - q_5 * (‖du‖² + ‖dv‖² + ‖dw‖²) ≤ -(√2 / 144) * (‖du‖² + ‖dv‖² + ‖dw‖²)`.
    -/
theorem x5_tangential_hessian_neg_def (du dv dw : Fin 6 → ℝ)
    (htied : ∀ a b : Fin 6, isZero5 a b = true → du a + dv b = 0)
    (horth : vecInner du u5 + vecInner dv v5 + vecInner dw w5 = 0) :
    (∑ a : Fin 6, ∑ b : Fin 6,
      (if isPos5 a b then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 -
      q5 * (vecNormSq du + vecNormSq dv + vecNormSq dw) ≤
    -(Real.sqrt 2 / 144) * (vecNormSq du + vecNormSq dv + vecNormSq dw) := by
  -- Parameterize T_uv by a = -dv 1, b = -dv 2, c = -dv 0
  set a0 := -dv 1
  set b0 := -dv 2
  set c0 := -dv 0
  have h10 : du 1 + dv 0 = 0 := htied 1 0 rfl
  have h20 : du 2 + dv 0 = 0 := htied 2 0 rfl
  have h50 : du 5 + dv 0 = 0 := htied 5 0 rfl
  have h31 : du 3 + dv 1 = 0 := htied 3 1 rfl
  have h02 : du 0 + dv 2 = 0 := htied 0 2 rfl
  have h42 : du 4 + dv 2 = 0 := htied 4 2 rfl
  have h13 : du 1 + dv 3 = 0 := htied 1 3 rfl
  have h14 : du 1 + dv 4 = 0 := htied 1 4 rfl
  have h05 : du 0 + dv 5 = 0 := htied 0 5 rfl
  have hv0 : dv 0 = -c0 := by linarith
  have hv1 : dv 1 = -a0 := by linarith
  have hv2 : dv 2 = -b0 := by linarith
  have hv3 : dv 3 = -c0 := by linarith
  have hv4 : dv 4 = -c0 := by linarith
  have hv5 : dv 5 = -b0 := by linarith
  have hu0 : du 0 = b0 := by linarith
  have hu1 : du 1 = c0 := by linarith
  have hu2 : du 2 = c0 := by linarith
  have hu3 : du 3 = a0 := by linarith
  have hu4 : du 4 = b0 := by linarith
  have hu5 : du 5 = c0 := by linarith
  -- Set p = a0 - c0, r = b0 - c0
  set p := a0 - c0
  set r := b0 - c0
  have h5 := s5_sq
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h10sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h25 : Real.sqrt 2 * s5 = Real.sqrt 10 := by
    unfold s5; rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h210 : Real.sqrt 2 * Real.sqrt 10 = 2 * s5 := by
    unfold s5; rw [← Real.sqrt_mul (by norm_num)]
    have : Real.sqrt (2 * 10) = Real.sqrt (4 * 5) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  -- Simplify norms and inner products
  have huv_norm : vecNormSq du + vecNormSq dv = 2 * a0 ^ 2 + 4 * b0 ^ 2 + 6 * c0 ^ 2 := by
    simp only [vecNormSq, Fin.sum_univ_six, hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5]; ring
  have huv_min : 2 * a0 ^ 2 + 4 * b0 ^ 2 + 6 * c0 ^ 2 ≥ (5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3 := by
    have : 2 * a0 ^ 2 + 4 * b0 ^ 2 + 6 * c0 ^ 2 - (5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3 =
        (6 * c0 + p + 2 * r) ^ 2 / 3 := by dsimp [p, r]; ring
    nlinarith [sq_nonneg (6 * c0 + p + 2 * r)]
  -- Express s_c(du, dv) and Q_lin(du, dv, dw)
  let sc : Fin 6 → ℝ
    | 0 => -p / 6 + 2 * r / 3
    | 1 => -p / 6 - r / 3
    | 2 => -p / 6 - r / 3
    | 3 => -p / 6 + 2 * r / 3
    | 4 => -p / 6 + 2 * r / 3
    | 5 => 5 * p / 6 - 4 * r / 3
  have hQlin : (∑ a : Fin 6, ∑ b : Fin 6,
      (if isPos5 a b then (1 : ℝ) else 0) * (du a + dv b) * centerVec dw (mul6 a b)) / 36 =
      vecInner sc dw / 36 := by
    simp only [Fin.sum_univ_six, isPos5, ↓reduceIte, Bool.false_eq_true, zero_mul, mul6,
      hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5, centerVec, vecInner, sc, p, r]
    ring
  -- Use orthogonality <dw, w5> = -(<du, u5> + <dv, v5>)
  have hip_uv : vecInner du u5r + vecInner dv v5r = 2 * (-s5 * p + (3 + s5) * r) := by
    simp only [vecInner, Fin.sum_univ_six, hu0, hu1, hu2, hu3, hu4, hu5, hv0, hv1, hv2, hv3, hv4, hv5,
      u5r, v5r, phi2, p, r]
    ring
  have hip_sc_w5r : vecInner sc w5r = -s5 * p + (3 + s5) * r := by
    simp only [vecInner, Fin.sum_univ_six, sc, w5r, phim2]
    ring
  -- Let β = <dw, w5> / ‖w5‖² = 2 * <dw, w5>, and dw_perp = dw - β w5
  set β := 2 * vecInner dw w5
  let dw_perp : Fin 6 → ℝ := fun c => dw c - β * w5 c
  have hdw_orth : vecInner dw_perp w5 = 0 := by
    have hw5n : vecNormSq w5 = 1 / 2 := x5_norms.2
    have h1 : vecInner dw_perp w5 = vecInner dw w5 - β * vecNormSq w5 := by
      simp only [vecInner, vecNormSq, dw_perp, Fin.sum_univ_six]; ring
    rw [h1, hw5n]; dsimp [β]; ring
  have hdw_pyth : vecNormSq dw = β ^ 2 / 2 + vecNormSq dw_perp := by
    have hw5n : vecNormSq w5 = 1 / 2 := x5_norms.2
    have h1 : vecNormSq dw = vecNormSq dw_perp + 2 * β * vecInner dw_perp w5 + β ^ 2 * vecNormSq w5 := by
      simp only [vecNormSq, vecInner, dw_perp, Fin.sum_univ_six]; ring
    rw [h1, hdw_orth, hw5n]; ring
  -- Likewise decompose sc = α * w5 + sc_perp with α = 2 * <sc, w5>
  set α := 2 * vecInner sc w5
  let sc_perp : Fin 6 → ℝ := fun c => sc c - α * w5 c
  have hsc_orth : vecInner sc_perp w5 = 0 := by
    have hw5n : vecNormSq w5 = 1 / 2 := x5_norms.2
    have h1 : vecInner sc_perp w5 = vecInner sc w5 - α * vecNormSq w5 := by
      simp only [vecInner, vecNormSq, sc_perp, Fin.sum_univ_six]; ring
    rw [h1, hw5n]; dsimp [α]; ring
  have hsc_dw : vecInner sc dw = α * β / 2 + vecInner sc_perp dw_perp := by
    have hw5n : vecNormSq w5 = 1 / 2 := x5_norms.2
    have h1 : vecInner sc dw = vecInner sc_perp dw_perp + α * vecInner dw_perp w5 +
        β * vecInner sc_perp w5 + α * β * vecNormSq w5 := by
      simp only [vecInner, vecNormSq, sc_perp, dw_perp, Fin.sum_univ_six]; ring
    rw [h1, hdw_orth, hsc_orth, hw5n]; ring
  -- Crucially α * β ≤ 0! Check:
  -- β = -2 * (<du, u5r> + <dv, v5r>) / c_uv5 = -4 * L / c_uv5, where L = -s5*p + (3+s5)*r
  -- α = 2 * <sc, w5r> / c_w5 = 2 * L / c_w5
  -- So α * β = -8 * L² / (c_uv5 * c_w5) ≤ 0!
  set L := -s5 * p + (3 + s5) * r
  have hαβ_nonpos : α * β ≤ 0 := by
    have hβ_eq : β = -4 * L / c_uv5 := by
      have h1 : vecInner du u5 + vecInner dv v5 = (vecInner du u5r + vecInner dv v5r) / c_uv5 := by
        simp only [vecInner, u5, v5, mul_div_assoc', ← Finset.sum_div, ← add_div]
      have h2 : vecInner dw w5 = -(vecInner du u5 + vecInner dv v5) := by linarith
      rw [show β = 2 * vecInner dw w5 from rfl, h2, h1, hip_uv]; ring
    have hα_eq : α = 2 * L / c_w5 := by
      have h1 : vecInner sc w5 = vecInner sc w5r / c_w5 := by
        simp only [vecInner, w5, mul_div_assoc', ← Finset.sum_div]
      rw [show α = 2 * vecInner sc w5 from rfl, h1, hip_sc_w5r]; ring
    rw [hα_eq, hβ_eq]
    have hc : 0 < c_w5 * c_uv5 := mul_pos c_w5_pos c_uv5_pos
    have : (2 * L / c_w5) * (-4 * L / c_uv5) = -(8 * L ^ 2) / (c_w5 * c_uv5) := by ring
    rw [this]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by norm_num) (sq_nonneg L))) hc.le
  -- Bound vecInner sc_perp dw_perp / 36 by direct SOS with c_rem = q5 - √2/144 = (√10 - √2)/288!
  set c_rem := q5 - Real.sqrt 2 / 144
  have hc_rem_eq : c_rem = (Real.sqrt 10 - Real.sqrt 2) / 288 := by
    dsimp only [c_rem]; unfold q5; ring
  have hc_rem_pos : 0 < c_rem := by
    rw [hc_rem_eq]
    have : Real.sqrt 2 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcs_perp : vecInner sc_perp dw_perp / 36 ≤
      c_rem * vecNormSq dw_perp + vecNormSq sc_perp / (4 * 1296 * c_rem) := by
    have haux : ∀ (x y : Fin 6 → ℝ) (k : ℝ), 0 < k →
        vecInner x y / 36 ≤ k * vecNormSq y + vecNormSq x / (4 * 1296 * k) := by
      intro x y k hk
      have hsq : 0 ≤ ∑ c : Fin 6, (2 * 36 * k * y c - x c) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ c : Fin 6, (2 * 36 * k * y c - x c) ^ 2 =
          4 * 1296 * k ^ 2 * vecNormSq y - 144 * k * vecInner x y + vecNormSq x := by
        simp only [vecNormSq, vecInner, Fin.sum_univ_six]; ring
      rw [hexp] at hsq
      have h4k : 0 < 4 * 1296 * k := by positivity
      have hident : k * vecNormSq y + vecNormSq x / (4 * 1296 * k) - vecInner x y / 36 =
          (4 * 1296 * k ^ 2 * vecNormSq y - 144 * k * vecInner x y + vecNormSq x) / (4 * 1296 * k) := by
        field_simp [hk.ne']; ring
      have h0 : 0 ≤ k * vecNormSq y + vecNormSq x / (4 * 1296 * k) - vecInner x y / 36 := by
        rw [hident]; exact div_nonneg hsq h4k.le
      linarith
    exact haux sc_perp dw_perp c_rem hc_rem_pos
  -- Finally prove: vecNormSq sc_perp / (4 * 1296 * c_rem) ≤ c_rem * ((5p² - 4pr + 8r²)/3)!
  -- Equivalently: 3 * vecNormSq sc_perp ≤ 4 * 1296 * c_rem² * (5p² - 4pr + 8r²)!
  have hsc_perp_eq : vecNormSq sc_perp =
      (5 * p ^ 2 / 6 - 8 * p * r / 3 + 10 * r ^ 2 / 3) - L ^ 2 / (3 * (5 - s5)) := by
    have hpyth : vecNormSq sc = α ^ 2 / 2 + vecNormSq sc_perp := by
      have hw5n : vecNormSq w5 = 1 / 2 := x5_norms.2
      have h1 : vecNormSq sc = vecNormSq sc_perp + 2 * α * vecInner sc_perp w5 + α ^ 2 * vecNormSq w5 := by
        simp only [vecNormSq, vecInner, sc_perp, Fin.sum_univ_six]; ring
      rw [h1, hsc_orth, hw5n]; ring
    have hscn : vecNormSq sc = 5 * p ^ 2 / 6 - 8 * p * r / 3 + 10 * r ^ 2 / 3 := by
      simp only [vecNormSq, Fin.sum_univ_six, sc]; ring
    have hα2 : α ^ 2 / 2 = L ^ 2 / (3 * (5 - s5)) := by
      have h1 : vecInner sc w5 = L / c_w5 := by
        have : vecInner sc w5 = vecInner sc w5r / c_w5 := by
          simp only [vecInner, w5, mul_div_assoc', ← Finset.sum_div]
        rw [this, hip_sc_w5r]
      rw [show α = 2 * vecInner sc w5 from rfl, h1, mul_div_assoc', div_pow, c_w5_sq]
      have hne : 5 - s5 ≠ 0 := by linarith [s5_lt_3]
      field_simp [hne]; ring
    linarith
  have hc_rem_sq : 4 * 1296 * c_rem ^ 2 = (3 - s5) / 4 := by
    rw [hc_rem_eq]
    have : (Real.sqrt 10 - Real.sqrt 2) ^ 2 = 12 - 4 * s5 := by
      calc (Real.sqrt 10 - Real.sqrt 2) ^ 2
          = Real.sqrt 10 ^ 2 - 2 * (Real.sqrt 2 * Real.sqrt 10) + Real.sqrt 2 ^ 2 := by ring
        _ = 12 - 4 * s5 := by rw [h10sq, h2sq, h210]; ring
    calc 4 * 1296 * ((Real.sqrt 10 - Real.sqrt 2) / 288) ^ 2
        = 4 * 1296 * (Real.sqrt 10 - Real.sqrt 2) ^ 2 / 82944 := by ring
      _ = 4 * 1296 * (12 - 4 * s5) / 82944 := by rw [this]
      _ = (3 - s5) / 4 := by ring
  have h2x2_aux : ∀ (p' r' : ℝ),
      ((5 * p' ^ 2 / 6 - 8 * p' * r' / 3 + 10 * r' ^ 2 / 3) -
        (-s5 * p' + (3 + s5) * r') ^ 2 / (3 * (5 - s5))) ≤
      (3 - s5) / 4 * ((5 * p' ^ 2 - 4 * p' * r' + 8 * r' ^ 2) / 3) := by
    intro p' r'
    have h5m : 0 < 5 - s5 := by linarith [s5_lt_3]
    have hpoly : (3 - s5) * (5 - s5) * (5 * p' ^ 2 - 4 * p' * r' + 8 * r' ^ 2) -
        ((10 * p' ^ 2 - 32 * p' * r' + 40 * r' ^ 2) * (5 - s5) -
          4 * (-s5 * p' + (3 + s5) * r') ^ 2) =
        ((3 * s5 - 5) * p' - 4 * r') ^ 2 := by
      calc (3 - s5) * (5 - s5) * (5 * p' ^ 2 - 4 * p' * r' + 8 * r' ^ 2) -
            ((10 * p' ^ 2 - 32 * p' * r' + 40 * r' ^ 2) * (5 - s5) -
              4 * (-s5 * p' + (3 + s5) * r') ^ 2)
          = (25 - 30 * s5 + 9 * s5 ^ 2) * p' ^ 2 + (100 - 12 * s5 ^ 2 - 24 * s5) * p' * r' +
            (-44 + 12 * s5 ^ 2) * r' ^ 2 := by ring
        _ = (25 - 30 * s5 + 9 * 5) * p' ^ 2 + (100 - 12 * 5 - 24 * s5) * p' * r' +
            (-44 + 12 * 5) * r' ^ 2 := by rw [h5]
        _ = (25 - 30 * s5 + 9 * s5 ^ 2) * p' ^ 2 + (40 - 24 * s5) * p' * r' + 16 * r' ^ 2 := by
            rw [h5]; ring
        _ = ((3 * s5 - 5) * p' - 4 * r') ^ 2 := by ring
    have hdiff : (3 - s5) / 4 * ((5 * p' ^ 2 - 4 * p' * r' + 8 * r' ^ 2) / 3) -
        ((5 * p' ^ 2 / 6 - 8 * p' * r' / 3 + 10 * r' ^ 2 / 3) -
          (-s5 * p' + (3 + s5) * r') ^ 2 / (3 * (5 - s5))) =
        ((3 * s5 - 5) * p' - 4 * r') ^ 2 / (12 * (5 - s5)) := by
      field_simp [h5m.ne']
      linarith [hpoly]
    have hsq0 : 0 ≤ ((3 * s5 - 5) * p' - 4 * r') ^ 2 / (12 * (5 - s5)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h2x2 : vecNormSq sc_perp / (4 * 1296 * c_rem) ≤ c_rem * ((5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3) := by
    have hpos : 0 < 4 * 1296 * c_rem := by positivity
    rw [div_le_iff₀ hpos]
    have hrhs : c_rem * ((5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3) * (4 * 1296 * c_rem) =
        (4 * 1296 * c_rem ^ 2) * ((5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3) := by ring
    rw [hrhs, hc_rem_sq, hsc_perp_eq]
    exact h2x2_aux p r
  -- Assemble all pieces!
  rw [hQlin, hsc_dw, huv_norm, hdw_pyth]
  have hβ0 : 0 ≤ β ^ 2 / 2 := by positivity
  have h1 : c_rem * ((5 * p ^ 2 - 4 * p * r + 8 * r ^ 2) / 3) ≤
      c_rem * (2 * a0 ^ 2 + 4 * b0 ^ 2 + 6 * c0 ^ 2) :=
    mul_le_mul_of_nonneg_left huv_min hc_rem_pos.le
  have h2 : 0 ≤ c_rem * (β ^ 2 / 2) := mul_nonneg hc_rem_pos.le hβ0
  have hq5_eq : q5 = c_rem + Real.sqrt 2 / 144 := by dsimp only [c_rem]; ring
  rw [hq5_eq]
  linarith [hcs_perp, h2x2, hαβ_nonpos]

end MAIS_O55_Attractors


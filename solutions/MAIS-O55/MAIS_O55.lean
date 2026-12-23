/-
MAIS-O55: Character identities, centered projections and the one-neuron ReLU bound.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O55

/-! ## 1. The group S_3, its multiplication table, and irreducible characters -/

/-- Explicit indexing of `S_3` by `Fin 6`:
  0 = id, 1 = (12), 2 = (01), 3 = (012), 4 = (021), 5 = (02). -/
def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def inv6 : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

/-- Explicit isomorphism `Fin 6 → Equiv.Perm (Fin 3)` sending `mul6` to composition. -/
def toPerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 5 => Equiv.swap 0 2

theorem toPerm_mul (a b : Fin 6) : toPerm (mul6 a b) = toPerm a * toPerm b := by
  fin_cases a <;> fin_cases b <;> decide

theorem toPerm_inv (a : Fin 6) : toPerm (inv6 a) = (toPerm a)⁻¹ := by
  fin_cases a <;> decide

def fromPerm (p : Equiv.Perm (Fin 3)) : Fin 6 :=
  match p 0, p 1 with
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 2
  | 2, 0 => 3
  | 1, 2 => 4
  | _, _ => 5

theorem toPerm_bijective : Function.Bijective toPerm := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fromPerm, ?_, ?_⟩
  · intro a; fin_cases a <;> decide
  · intro p
    have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
    have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
    have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
    have hsum : ∀ x0 x1 x2 : Fin 3, x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 →
        (toPerm (match x0, x1 with | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2 | 2, 0 => 3 | 1, 2 => 4 | _, _ => 5)) 0 = x0 ∧
        (toPerm (match x0, x1 with | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2 | 2, 0 => 3 | 1, 2 => 4 | _, _ => 5)) 1 = x1 ∧
        (toPerm (match x0, x1 with | 0, 1 => 0 | 0, 2 => 1 | 1, 0 => 2 | 2, 0 => 3 | 1, 2 => 4 | _, _ => 5)) 2 = x2 := by
      decide
    have h := hsum (p 0) (p 1) (p 2) h01 h02 h12
    ext i
    fin_cases i
    · exact congrArg Fin.val h.1
    · exact congrArg Fin.val h.2.1
    · exact congrArg Fin.val h.2.2

/-- Canonical equivalence `(Fin 6, mul6) ≃ Equiv.Perm (Fin 3)`. -/
def s3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective toPerm toPerm_bijective

theorem mul6_left_bijective (a : Fin 6) : Function.Bijective (mul6 a) := by
  refine ⟨fun b₁ b₂ h => ?_, fun c => ⟨mul6 (inv6 a) c, ?_⟩⟩
  · fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | cases h
  · fin_cases a <;> fin_cases c <;> rfl

theorem mul6_right_bijective (b : Fin 6) : Function.Bijective (fun a => mul6 a b) := by
  refine ⟨fun a₁ a₂ h => ?_, fun c => ⟨mul6 c (inv6 b), ?_⟩⟩
  · fin_cases b <;> fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | cases h
  · fin_cases b <;> fin_cases c <;> rfl

/-- Sign character of `S_3`: +1 on `A_3 = {0, 3, 4}`, -1 on transpositions `{1, 2, 5}`. -/
def χ_sgn : Fin 6 → ℝ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -1

/-- Standard 2D character of `S_3`: 2 at id, 0 on transpositions, -1 on 3-cycles. -/
def χ_std : Fin 6 → ℝ
  | 0 => 2 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0

/-- Character basis functions `ψ_ρ(a,b,c) = χ_ρ(a*b*c⁻¹)` on `S_3³`. -/
def ψ_sgn (a b c : Fin 6) : ℝ := χ_sgn (mul6 (mul6 a b) (inv6 c))
def ψ_std (a b c : Fin 6) : ℝ := χ_std (mul6 (mul6 a b) (inv6 c))

lemma inv6_bijective : Function.Bijective inv6 :=
  Function.bijective_iff_has_inverse.mpr ⟨inv6, fun a => by fin_cases a <;> rfl, fun a => by fin_cases a <;> rfl⟩

lemma mul6_inv_right_bijective (x : Fin 6) : Function.Bijective (fun c => mul6 x (inv6 c)) :=
  (mul6_left_bijective x).comp inv6_bijective

lemma mul6_right_inv_bijective (b c : Fin 6) : Function.Bijective (fun a => mul6 (mul6 a b) (inv6 c)) :=
  (mul6_right_bijective (inv6 c)).comp (mul6_right_bijective b)

lemma mul6_left_inv_bijective (a c : Fin 6) : Function.Bijective (fun b => mul6 (mul6 a b) (inv6 c)) :=
  (mul6_right_bijective (inv6 c)).comp (mul6_left_bijective a)

lemma sum_chi_sgn : ∑ g : Fin 6, χ_sgn g = 0 := by simp [Fin.sum_univ_six, χ_sgn]
lemma sum_chi_std : ∑ g : Fin 6, χ_std g = 0 := by simp [Fin.sum_univ_six, χ_std]; norm_num
lemma sum_chi_sgn_sq : ∑ g : Fin 6, (χ_sgn g) ^ 2 = 6 := by simp [Fin.sum_univ_six, χ_sgn]; norm_num
lemma sum_chi_std_sq : ∑ g : Fin 6, (χ_std g) ^ 2 = 6 := by simp [Fin.sum_univ_six, χ_std]; norm_num
lemma sum_chi_orthog : ∑ g : Fin 6, χ_sgn g * χ_std g = 0 := by simp [Fin.sum_univ_six, χ_sgn, χ_std]; norm_num

lemma sum_psi_sgn_sq_c (a b : Fin 6) : ∑ c : Fin 6, (ψ_sgn a b c) ^ 2 = 6 := by
  rw [Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (mul6_inv_right_bijective (mul6 a b))
      (fun c => (ψ_sgn a b c) ^ 2) (fun g => (χ_sgn g) ^ 2) (fun _ => rfl)]
  exact sum_chi_sgn_sq

lemma sum_psi_std_sq_c (a b : Fin 6) : ∑ c : Fin 6, (ψ_std a b c) ^ 2 = 6 := by
  rw [Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (mul6_inv_right_bijective (mul6 a b))
      (fun c => (ψ_std a b c) ^ 2) (fun g => (χ_std g) ^ 2) (fun _ => rfl)]
  exact sum_chi_std_sq

lemma sum_psi_orthog_c (a b : Fin 6) : ∑ c : Fin 6, ψ_sgn a b c * ψ_std a b c = 0 := by
  rw [Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (mul6_inv_right_bijective (mul6 a b))
      (fun c => ψ_sgn a b c * ψ_std a b c) (fun g => χ_sgn g * χ_std g) (fun _ => rfl)]
  exact sum_chi_orthog

theorem psi_sgn_norm_sq :
    ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (ψ_sgn a b c) ^ 2 = 216 := by
  simp_rw [sum_psi_sgn_sq_c]; norm_num

theorem psi_std_norm_sq :
    ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (ψ_std a b c) ^ 2 = 216 := by
  simp_rw [sum_psi_std_sq_c]; norm_num

theorem psi_orthog :
    ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, ψ_sgn a b c * ψ_std a b c = 0 := by
  simp_rw [sum_psi_orthog_c]; norm_num

lemma sum_psi_sgn_b (a c : Fin 6) : ∑ b : Fin 6, ψ_sgn a b c = 0 := by
  rw [Fintype.sum_bijective (fun b => mul6 (mul6 a b) (inv6 c)) (mul6_left_inv_bijective a c)
      (fun b => ψ_sgn a b c) χ_sgn (fun _ => rfl)]
  exact sum_chi_sgn

lemma sum_psi_sgn_a (b c : Fin 6) : ∑ a : Fin 6, ψ_sgn a b c = 0 := by
  rw [Fintype.sum_bijective (fun a => mul6 (mul6 a b) (inv6 c)) (mul6_right_inv_bijective b c)
      (fun a => ψ_sgn a b c) χ_sgn (fun _ => rfl)]
  exact sum_chi_sgn

lemma sum_psi_sgn_c (a b : Fin 6) : ∑ c : Fin 6, ψ_sgn a b c = 0 := by
  rw [Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (mul6_inv_right_bijective (mul6 a b))
      (fun c => ψ_sgn a b c) χ_sgn (fun _ => rfl)]
  exact sum_chi_sgn

lemma sum_psi_std_b (a c : Fin 6) : ∑ b : Fin 6, ψ_std a b c = 0 := by
  rw [Fintype.sum_bijective (fun b => mul6 (mul6 a b) (inv6 c)) (mul6_left_inv_bijective a c)
      (fun b => ψ_std a b c) χ_std (fun _ => rfl)]
  exact sum_chi_std

lemma sum_psi_std_a (b c : Fin 6) : ∑ a : Fin 6, ψ_std a b c = 0 := by
  rw [Fintype.sum_bijective (fun a => mul6 (mul6 a b) (inv6 c)) (mul6_right_inv_bijective b c)
      (fun a => ψ_std a b c) χ_std (fun _ => rfl)]
  exact sum_chi_std

lemma sum_psi_std_c (a b : Fin 6) : ∑ c : Fin 6, ψ_std a b c = 0 := by
  rw [Fintype.sum_bijective (fun c => mul6 (mul6 a b) (inv6 c)) (mul6_inv_right_bijective (mul6 a b))
      (fun c => ψ_std a b c) χ_std (fun _ => rfl)]
  exact sum_chi_std

lemma char_expansion_g (g : Fin 6) :
    ((if g = 0 then (1 : ℝ) else 0) - 1 / 6) = (1 / 6) * χ_sgn g + (1 / 3) * χ_std g := by
  fin_cases g <;> simp [χ_sgn, χ_std] <;> norm_num

lemma mul6_inv_eq_zero_iff (x c : Fin 6) : mul6 x (inv6 c) = 0 ↔ c = x := by
  fin_cases x <;> fin_cases c <;> decide

/-- Exact character expansion of the centered multiplication-table target. -/
theorem target_char_expansion (a b c : Fin 6) :
    ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) =
      (1 / 6) * ψ_sgn a b c + (1 / 3) * ψ_std a b c := by
  have h := char_expansion_g (mul6 (mul6 a b) (inv6 c))
  simp only [mul6_inv_eq_zero_iff] at h
  exact h

/-! ## 2. Centered logits, spectral correlations, and additive-logit orthogonality -/

def centerLogits (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c : Fin 6) : ℝ :=
  f a b c - (∑ c' : Fin 6, f a b c') / 6

def inner3 (f g : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, f a b c * g a b c

def normSq3 (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ := inner3 f f

/-- Correct-label correlation `Q(f) = (1/36) ∑_{a,b} f̃(a,b,ab)`. -/
def Q_corr (f : Fin 6 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  (∑ a : Fin 6, ∑ b : Fin 6, centerLogits f a b (mul6 a b)) / 36

/-- Exact `Q`-to-spectral identity:
    `Q(f) = (1/216) ⟨f̃, ψ_sgn⟩ + (1/108) ⟨f̃, ψ_std⟩`. -/
theorem Q_corr_eq_spectral (f : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    Q_corr f = inner3 (centerLogits f) ψ_sgn / 216 + inner3 (centerLogits f) ψ_std / 108 := by
  unfold Q_corr inner3
  have hrow : ∀ a b : Fin 6,
      centerLogits f a b (mul6 a b) =
        ∑ c : Fin 6, centerLogits f a b c * ((if c = mul6 a b then (1 : ℝ) else 0) - 1 / 6) := by
    intro a b
    have hsum0 : ∑ c : Fin 6, centerLogits f a b c = 0 := by
      simp only [centerLogits, Fin.sum_univ_six]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hsum0, zero_mul, sub_zero]
  simp_rw [hrow, target_char_expansion, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ a b : Fin 6,
      ∑ c : Fin 6, centerLogits f a b c * (1 / 6 * ψ_sgn a b c) =
        (1 / 6) * ∑ c : Fin 6, centerLogits f a b c * ψ_sgn a b c := by
    intro a b; rw [Finset.mul_sum]; congr 1; ext c; ring
  have h2 : ∀ a b : Fin 6,
      ∑ c : Fin 6, centerLogits f a b c * (1 / 3 * ψ_std a b c) =
        (1 / 3) * ∑ c : Fin 6, centerLogits f a b c * ψ_std a b c := by
    intro a b; rw [Finset.mul_sum]; congr 1; ext c; ring
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

theorem centerLogits_ne_zero_of_Q_ne_zero {f : Fin 6 → Fin 6 → Fin 6 → ℝ} (hQ : Q_corr f ≠ 0) :
    ∃ a b c, centerLogits f a b c ≠ 0 := by
  by_contra h
  push Not at h
  apply hQ; unfold Q_corr; simp [h]

lemma inner3_centerLogits_eq {f g : Fin 6 → Fin 6 → Fin 6 → ℝ}
    (hg : ∀ a b, ∑ c : Fin 6, g a b c = 0) :
    inner3 (centerLogits f) g = inner3 f g := by
  unfold inner3 centerLogits
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hg a b, mul_zero, sub_zero]

theorem additive_orthog_sgn (A B : Fin 6 → Fin 6 → ℝ) :
    inner3 (centerLogits (fun a b c => A a c + B b c)) ψ_sgn = 0 := by
  rw [inner3_centerLogits_eq sum_psi_sgn_c]
  unfold inner3
  simp only [add_mul, Finset.sum_add_distrib]
  have hA : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, A a c * ψ_sgn a b c = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, sum_psi_sgn_b, mul_zero]
  have hB : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, B b c * ψ_sgn a b c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, sum_psi_sgn_a, mul_zero]
  linarith

theorem additive_orthog_std (A B : Fin 6 → Fin 6 → ℝ) :
    inner3 (centerLogits (fun a b c => A a c + B b c)) ψ_std = 0 := by
  rw [inner3_centerLogits_eq sum_psi_std_c]
  unfold inner3
  simp only [add_mul, Finset.sum_add_distrib]
  have hA : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, A a c * ψ_std a b c = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, sum_psi_std_b, mul_zero]
  have hB : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, B b c * ψ_std a b c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum, sum_psi_std_a, mul_zero]
  linarith

theorem additive_Q_zero (A B : Fin 6 → Fin 6 → ℝ) :
    Q_corr (fun a b c => A a c + B b c) = 0 := by
  rw [Q_corr_eq_spectral, additive_orthog_sgn, additive_orthog_std]; ring

/-! ## 3. Centered vectors, isotypic projections, and purity -/

def centerVec (x : Fin 6 → ℝ) (g : Fin 6) : ℝ :=
  x g - (∑ g' : Fin 6, x g') / 6

def vecNormSq (x : Fin 6 → ℝ) : ℝ := ∑ g : Fin 6, (x g) ^ 2

def vecInner (x y : Fin 6 → ℝ) : ℝ := ∑ g : Fin 6, x g * y g

lemma sum_centerVec (x : Fin 6 → ℝ) : ∑ g : Fin 6, centerVec x g = 0 := by
  simp only [centerVec, Fin.sum_univ_six]; ring

lemma vecNormSq_centerVec_le (x : Fin 6 → ℝ) : vecNormSq (centerVec x) ≤ vecNormSq x := by
  unfold vecNormSq centerVec
  set m := (∑ g' : Fin 6, x g') / 6
  have h : ∑ g : Fin 6, (x g - m) ^ 2 = (∑ g : Fin 6, (x g) ^ 2) - 6 * m ^ 2 := by
    simp only [Fin.sum_univ_six, m]; ring
  rw [h]
  nlinarith

def projSgnEnergy (x : Fin 6 → ℝ) : ℝ :=
  (vecInner (centerVec x) χ_sgn) ^ 2 / 6

def neuronCenteredEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  vecNormSq (centerVec u) + vecNormSq (centerVec v) + vecNormSq (centerVec w)

def neuronSgnEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  projSgnEnergy u + projSgnEnergy v + projSgnEnergy w

def neuronStdEnergy (u v w : Fin 6 → ℝ) : ℝ :=
  neuronCenteredEnergy u v w - neuronSgnEnergy u v w

theorem projSgnEnergy_le (x : Fin 6 → ℝ) : projSgnEnergy x ≤ vecNormSq (centerVec x) := by
  unfold projSgnEnergy vecInner vecNormSq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6)) (centerVec x) χ_sgn
  have hχ : ∑ g : Fin 6, (χ_sgn g) ^ 2 = 6 := by
    simp only [Fin.sum_univ_six, χ_sgn]; norm_num
  rw [hχ] at hcs
  linarith

/-! ## 4. Sharp universal ReLU bound `q(u,v,w) ≤ (1/(24√2)) (‖u‖² + ‖v‖² + ‖w‖²)` -/

def relu (x : ℝ) : ℝ := max 0 x

def singleNeuronQ (u v w : Fin 6 → ℝ) : ℝ :=
  (∑ a : Fin 6, ∑ b : Fin 6, relu (u a + v b) * centerVec w (mul6 a b)) / 36

lemma prod_le_avg_quarter {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) : a * b ≤ (a + b) / 8 := by
  have h1 : a * b ≤ (1 / 4) * b := mul_le_mul_of_nonneg_right ha hb0
  have h2 : a * b ≤ a * (1 / 4) := mul_le_mul_of_nonneg_left hb ha0
  linarith

lemma cov_indicator_le_quarter (A B : Fin 6 → ℝ)
    (hA01 : ∀ i, A i = 0 ∨ A i = 1) (hB01 : ∀ i, B i = 0 ∨ B i = 1)
    (hsub : ∀ i, A i ≤ B i) :
    let pA := (∑ i, A i) / 6
    let pB := (∑ i, B i) / 6
    let cov := (∑ i, (A i - pA) * (B i - pB)) / 6
    0 ≤ cov ∧ cov ≤ 1 / 4 := by
  intro pA pB cov
  have hAB : ∀ i, A i * B i = A i := by
    intro i
    rcases hA01 i with h | h
    · simp [h]
    · have hBi : B i = 1 := by rcases hB01 i with hB | hB; linarith [hsub i]; exact hB
      simp [h, hBi]
  have hcov_eq : cov = pA * (1 - pB) := by
    have hexp : ∑ i : Fin 6, (A i - pA) * (B i - pB) =
        (∑ i, A i * B i) - pB * (∑ i, A i) - pA * (∑ i, B i) + 6 * (pA * pB) := by
      simp only [Fin.sum_univ_six]; ring
    dsimp [cov]
    rw [hexp]
    simp_rw [hAB]
    dsimp [pA, pB]
    ring
  have hpA0 : 0 ≤ pA := by
    dsimp [pA]
    have : 0 ≤ ∑ i : Fin 6, A i := Finset.sum_nonneg fun i _ => by rcases hA01 i with h | h <;> linarith
    linarith
  have hpB1 : pB ≤ 1 := by
    dsimp [pB]
    have : ∑ i : Fin 6, B i ≤ 6 := by
      calc ∑ i : Fin 6, B i ≤ ∑ _i : Fin 6, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by rcases hB01 i with h | h <;> linarith
        _ = 6 := by norm_num
    linarith
  have hpAB : pA ≤ pB := by
    dsimp [pA, pB]
    have : ∑ i : Fin 6, A i ≤ ∑ i : Fin 6, B i := Finset.sum_le_sum fun i _ => hsub i
    linarith
  rw [hcov_eq]
  refine ⟨mul_nonneg hpA0 (by linarith), ?_⟩
  have h1 : pA * (1 - pB) ≤ pA * (1 - pA) := mul_le_mul_of_nonneg_left (by linarith) hpA0
  nlinarith [sq_nonneg (pA - 1 / 2)]

lemma fin_sum_sub {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (f j.succ - f j.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last k).castSucc - f 0 := by
      have hsc : ∀ i : Fin k, i.castSucc.succ = i.succ.castSucc := fun i => rfl
      simp_rw [hsc]
      exact ih (fun i => f i.castSucc)
    rw [hcast]
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast]; ring

lemma relu_eq_sum_grid {k : ℕ} (t : Fin (k + 1) → ℝ) (hmono : Monotone t)
    {x y : ℝ} (hx : ∃ i, t i = x) (hy : ∃ j, t j = -y) :
    relu (x + y) = ∑ j : Fin k, (t j.succ - t j.castSucc) *
      (if t j.castSucc < x then (1 : ℝ) else 0) * (if -y ≤ t j.castSucc then (1 : ℝ) else 0) := by
  rcases hx with ⟨ix, rfl⟩
  rcases hy with ⟨iy, hy'⟩
  have hxy : t ix + y = t ix - t iy := by linarith
  unfold relu
  rw [hxy, ← hy']
  have hterm : ∀ j : Fin k,
      (t j.succ - t j.castSucc) *
        (if t j.castSucc < t ix then (1 : ℝ) else 0) *
        (if t iy ≤ t j.castSucc then (1 : ℝ) else 0) =
      if t iy ≤ t j.castSucc ∧ t j.castSucc < t ix then t j.succ - t j.castSucc else 0 := by
    intro j
    by_cases h1 : t j.castSucc < t ix <;> by_cases h2 : t iy ≤ t j.castSucc <;> simp [h1, h2]
  simp_rw [hterm]
  have hstep : ∀ j : Fin k,
      (if t iy ≤ t j.castSucc ∧ t j.castSucc < t ix then t j.succ - t j.castSucc else 0) =
        min (max (t j.succ) (t iy)) (max (t ix) (t iy)) -
          min (max (t j.castSucc) (t iy)) (max (t ix) (t iy)) := by
    intro j
    have hle : t j.castSucc ≤ t j.succ := hmono (Fin.castSucc_le_succ j)
    by_cases h1 : t j.castSucc < t ix
    · have hsucc_le : t j.succ ≤ t ix := by
        by_contra hgt; push Not at hgt
        have hlt1 : j.castSucc < ix := by
          by_contra hge; push Not at hge; linarith [hmono hge]
        linarith [hmono (show j.succ ≤ ix from hlt1)]
      by_cases h2 : t iy ≤ t j.castSucc
      · simp only [h1, h2, and_self, ↓reduceIte]
        rw [max_eq_left (le_trans h2 hle), max_eq_left (le_trans h2 h1.le), max_eq_left h2,
            min_eq_left hsucc_le, min_eq_left h1.le]
      · simp only [h2, false_and, ↓reduceIte]
        push Not at h2
        have hsucc_le_iy : t j.succ ≤ t iy := by
          by_contra hgt; push Not at hgt
          have hlt1 : j.castSucc < iy := by
            by_contra hge; push Not at hge; linarith [hmono hge]
          linarith [hmono (show j.succ ≤ iy from hlt1)]
        rw [max_eq_right hsucc_le_iy, max_eq_right h2.le, sub_self]
    · simp only [h1, and_false, ↓reduceIte]
      push Not at h1
      have hsucc_ge : t ix ≤ t j.succ := le_trans h1 hle
      by_cases hiy : t iy ≤ t ix
      · rw [max_eq_left (le_trans hiy hsucc_ge), max_eq_left hiy,
            max_eq_left (le_trans hiy h1), min_eq_right hsucc_ge, min_eq_right h1, sub_self]
      · push Not at hiy
        rw [max_eq_right hiy.le, min_eq_right (le_max_right _ _), min_eq_right (le_max_right _ _), sub_self]
  simp_rw [hstep]
  rw [fin_sum_sub (fun i : Fin (k + 1) => min (max (t i) (t iy)) (max (t ix) (t iy)))]
  have hlast_ix : t ix ≤ t (Fin.last k) := hmono (Fin.le_last ix)
  have hlast_iy : t iy ≤ t (Fin.last k) := hmono (Fin.le_last iy)
  have hzero_iy : t 0 ≤ t iy := hmono (Fin.zero_le iy)
  rw [max_eq_left hlast_iy, min_eq_right (max_le hlast_ix hlast_iy),
      max_eq_right hzero_iy, min_eq_left (le_max_right (t ix) (t iy))]
  by_cases h : t iy ≤ t ix
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
  · push Not at h
    rw [max_eq_right h.le, sub_self, max_eq_left (sub_nonpos.mpr h.le)]

lemma telescope_gt {k : ℕ} (t : Fin (k + 1) → ℝ) (hmono : Monotone t)
    {x : ℝ} (hx : ∃ i, t i = x) :
    ∑ j : Fin k, (t j.succ - t j.castSucc) * (if t j.castSucc < x then (1 : ℝ) else 0) =
      x - t 0 := by
  have h := relu_eq_sum_grid t hmono hx (y := -t 0) ⟨0, by ring⟩
  have hge : t 0 ≤ x := by rcases hx with ⟨i, rfl⟩; exact hmono (Fin.zero_le i)
  have hrelu : relu (x + -t 0) = x - t 0 := by
    unfold relu; rw [max_eq_right (by linarith)]; ring
  rw [hrelu] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0j : t 0 ≤ t j.castSucc := hmono (Fin.zero_le j.castSucc)
  rw [neg_neg, if_pos h0j, mul_one]

lemma telescope_le {k : ℕ} (t : Fin (k + 1) → ℝ) (hmono : Monotone t)
    {y : ℝ} (hy : ∃ j, t j = -y) :
    ∑ j : Fin k, (t j.succ - t j.castSucc) * (if -y ≤ t j.castSucc then (1 : ℝ) else 0) =
      t (Fin.last k) + y := by
  have h := relu_eq_sum_grid t hmono ⟨Fin.last k, rfl⟩ hy
  have hle : -y ≤ t (Fin.last k) := by rcases hy with ⟨j, hj⟩; rw [← hj]; exact hmono (Fin.le_last j)
  have hrelu : relu (t (Fin.last k) + y) = t (Fin.last k) + y := by
    unfold relu; rw [max_eq_right (by linarith)]
  rw [hrelu] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : t j.castSucc < t (Fin.last k)
  · simp [hlt]
  · push Not at hlt
    have heq : t j.succ = t j.castSucc := le_antisymm
      (le_trans (hmono (Fin.le_last j.succ)) hlt) (hmono (Fin.castSucc_le_succ j))
    simp [heq]

/-- Finite Hoeffding double-centered ReLU variance bound:
    `‖doubleCenter(relu (u ⊕ v))‖² ≤ (6/8) * (‖u°‖² + ‖v°‖²)`. -/
theorem double_centered_relu_bound (u v : Fin 6 → ℝ) :
    let z : Fin 6 → Fin 6 → ℝ := fun a b => relu (u a + v b)
    let zdc : Fin 6 → Fin 6 → ℝ := fun a b =>
      z a b - (∑ b', z a b') / 6 - (∑ a', z a' b) / 6 + (∑ a', ∑ b', z a' b') / 36
    ∑ a : Fin 6, ∑ b : Fin 6, (zdc a b) ^ 2 ≤
      (3 / 4 : ℝ) * (vecNormSq (centerVec u) + vecNormSq (centerVec v)) := by
  intro z zdc
  -- Build a monotone sorted grid of 12 values covering {u a} ∪ {-v b}
  let raw : Fin 12 → ℝ := fun i =>
    if h : i.val < 6 then u ⟨i.val, h⟩ else -v ⟨i.val - 6, by omega⟩
  let σ : Equiv.Perm (Fin 12) := Tuple.sort raw
  let t : Fin 12 → ℝ := raw ∘ σ
  have hmono : Monotone t := Tuple.monotone_sort raw
  have hu_mem : ∀ a : Fin 6, ∃ i : Fin 12, t i = u a := by
    intro a
    refine ⟨σ.symm ⟨a.val, by omega⟩, ?_⟩
    simp [t, raw, a.isLt]
  have hv_mem : ∀ b : Fin 6, ∃ j : Fin 12, t j = -v b := by
    intro b
    refine ⟨σ.symm ⟨b.val + 6, by omega⟩, ?_⟩
    have hnot : ¬ (b.val + 6 < 6) := by omega
    simp [t, raw, hnot]
  let Δ : Fin 11 → ℝ := fun j => t j.succ - t j.castSucc
  have hΔ : ∀ j, 0 ≤ Δ j := fun j => sub_nonneg.mpr (hmono (Fin.castSucc_le_succ j))
  let A : Fin 11 → Fin 6 → ℝ := fun j a => if t j.castSucc < u a then 1 else 0
  let B : Fin 11 → Fin 6 → ℝ := fun j b => if -v b ≤ t j.castSucc then 1 else 0
  let Ac : Fin 11 → Fin 6 → ℝ := fun j a => A j a - (∑ a' : Fin 6, A j a') / 6
  let Bc : Fin 11 → Fin 6 → ℝ := fun j b => B j b - (∑ b' : Fin 6, B j b') / 6
  have hAc0 : ∀ j, ∑ a : Fin 6, Ac j a = 0 := fun j => by
    simp only [Ac, Fin.sum_univ_six]; ring
  have hBc0 : ∀ j, ∑ b : Fin 6, Bc j b = 0 := fun j => by
    simp only [Bc, Fin.sum_univ_six]; ring
  have hz_eq : ∀ a b, z a b = ∑ j : Fin 11, Δ j * A j a * B j b := fun a b =>
    relu_eq_sum_grid t hmono (hu_mem a) (hv_mem b)
  -- Check zdc a b = ∑ j, Δ j * Ac j a * Bc j b
  have hzdc_eq : ∀ a b, zdc a b = ∑ j : Fin 11, Δ j * Ac j a * Bc j b := by
    intro a b
    dsimp only [zdc]
    simp_rw [hz_eq]
    have h1 : (∑ b' : Fin 6, ∑ j : Fin 11, Δ j * A j a * B j b') / 6 =
        ∑ j : Fin 11, Δ j * A j a * ((∑ b' : Fin 6, B j b') / 6) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
    have h2 : (∑ a' : Fin 6, ∑ j : Fin 11, Δ j * A j a' * B j b) / 6 =
        ∑ j : Fin 11, Δ j * ((∑ a' : Fin 6, A j a') / 6) * B j b := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ a' : Fin 6, Δ j * A j a' * B j b = Δ j * B j b * ∑ a' : Fin 6, A j a' := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      rw [this]; ring
    have h3 : (∑ a' : Fin 6, ∑ b' : Fin 6, ∑ j : Fin 11, Δ j * A j a' * B j b') / 36 =
        ∑ j : Fin 11, Δ j * ((∑ a' : Fin 6, A j a') / 6) * ((∑ b' : Fin 6, B j b') / 6) := by
      have hswap : ∑ a' : Fin 6, ∑ b' : Fin 6, ∑ j : Fin 11, Δ j * A j a' * B j b' =
          ∑ j : Fin 11, ∑ a' : Fin 6, ∑ b' : Fin 6, Δ j * A j a' * B j b' := by
        calc ∑ a', ∑ b', ∑ j, Δ j * A j a' * B j b'
            = ∑ a', ∑ j, ∑ b', Δ j * A j a' * B j b' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ a', ∑ b', Δ j * A j a' * B j b' := Finset.sum_comm
      rw [hswap, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ∑ a' : Fin 6, ∑ b' : Fin 6, Δ j * A j a' * B j b' =
          Δ j * (∑ a' : Fin 6, A j a') * (∑ b' : Fin 6, B j b') := by
        calc ∑ a' : Fin 6, ∑ b' : Fin 6, Δ j * A j a' * B j b'
            = ∑ a' : Fin 6, (Δ j * A j a') * ∑ b' : Fin 6, B j b' :=
              Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ a' : Fin 6, Δ j * A j a') * ∑ b' : Fin 6, B j b' := (Finset.sum_mul _ _ _).symm
          _ = Δ j * (∑ a' : Fin 6, A j a') * ∑ b' : Fin 6, B j b' := by rw [← Finset.mul_sum]
      rw [this]; ring
    rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Ac, Bc]; ring
  -- Expand ‖zdc‖² = 36 * ∑_{i,j} Δ_i Δ_j covA(i,j) covB(i,j)
  let covA : Fin 11 → Fin 11 → ℝ := fun i j => (∑ a : Fin 6, Ac i a * Ac j a) / 6
  let covB : Fin 11 → Fin 11 → ℝ := fun i j => (∑ b : Fin 6, Bc i b * Bc j b) / 6
  have hnorm_eq : ∑ a : Fin 6, ∑ b : Fin 6, (zdc a b) ^ 2 =
      36 * ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j * covB i j := by
    simp_rw [hzdc_eq, sq, Finset.sum_mul, Finset.mul_sum]
    calc ∑ a : Fin 6, ∑ b : Fin 6, ∑ i : Fin 11, ∑ j : Fin 11,
            (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b)
        = ∑ a : Fin 6, ∑ i : Fin 11, ∑ b : Fin 6, ∑ j : Fin 11,
            (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 11, ∑ a : Fin 6, ∑ j : Fin 11, ∑ b : Fin 6,
            (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 11, ∑ j : Fin 11, ∑ a : Fin 6, ∑ b : Fin 6,
            (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 11, ∑ j : Fin 11, 36 * (Δ i * Δ j * covA i j * covB i j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hfac : ∑ a : Fin 6, ∑ b : Fin 6, (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b) =
              Δ i * Δ j * (∑ a : Fin 6, Ac i a * Ac j a) * (∑ b : Fin 6, Bc i b * Bc j b) := by
            calc ∑ a : Fin 6, ∑ b : Fin 6, (Δ i * Ac i a * Bc i b) * (Δ j * Ac j a * Bc j b)
                = ∑ a : Fin 6, (Δ i * Δ j * (Ac i a * Ac j a)) * ∑ b : Fin 6, Bc i b * Bc j b := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
              _ = (∑ a : Fin 6, Δ i * Δ j * (Ac i a * Ac j a)) * ∑ b : Fin 6, Bc i b * Bc j b :=
                  (Finset.sum_mul _ _ _).symm
              _ = Δ i * Δ j * (∑ a : Fin 6, Ac i a * Ac j a) * ∑ b : Fin 6, Bc i b * Bc j b := by
                  rw [← Finset.mul_sum]
          rw [hfac]; dsimp only [covA, covB]; ring
  -- Bound each covA i j and covB i j in [0, 1/4]
  have hcovA_bd : ∀ i j : Fin 11, 0 ≤ covA i j ∧ covA i j ≤ 1 / 4 := by
    intro i j
    have h01 : ∀ k a, A k a = 0 ∨ A k a = 1 := fun k a => by
      dsimp only [A]; split_ifs <;> simp
    by_cases hij : i ≤ j
    · have hsub : ∀ a, A j a ≤ A i a := fun a => by
        dsimp only [A]
        have hti : t i.castSucc ≤ t j.castSucc := hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      have h := cov_indicator_le_quarter (A j) (A i) (h01 j) (h01 i) hsub
      have hsym : covA i j = (∑ a : Fin 6, (A j a - (∑ a', A j a') / 6) * (A i a - (∑ a', A i a') / 6)) / 6 := by
        dsimp only [covA, Ac]; congr 1; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsym]; exact h
    · push Not at hij
      have hsub : ∀ a, A i a ≤ A j a := fun a => by
        dsimp only [A]
        have hti : t j.castSucc ≤ t i.castSucc := hmono (Fin.castSucc_le_castSucc_iff.mpr hij.le)
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      exact cov_indicator_le_quarter (A i) (A j) (h01 i) (h01 j) hsub
  have hcovB_bd : ∀ i j : Fin 11, 0 ≤ covB i j ∧ covB i j ≤ 1 / 4 := by
    intro i j
    have h01 : ∀ k b, B k b = 0 ∨ B k b = 1 := fun k b => by
      dsimp only [B]; split_ifs <;> simp
    by_cases hij : i ≤ j
    · have hsub : ∀ b, B i b ≤ B j b := fun b => by
        dsimp only [B]
        have hti : t i.castSucc ≤ t j.castSucc := hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      exact cov_indicator_le_quarter (B i) (B j) (h01 i) (h01 j) hsub
    · push Not at hij
      have hsub : ∀ b, B j b ≤ B i b := fun b => by
        dsimp only [B]
        have hti : t j.castSucc ≤ t i.castSucc := hmono (Fin.castSucc_le_castSucc_iff.mpr hij.le)
        split_ifs with h1 h2
        · exact le_rfl
        · linarith
        · norm_num
        · exact le_rfl
      have h := cov_indicator_le_quarter (B j) (B i) (h01 j) (h01 i) hsub
      have hsym : covB i j = (∑ b : Fin 6, (B j b - (∑ b', B j b') / 6) * (B i b - (∑ b', B i b') / 6)) / 6 := by
        dsimp only [covB, Bc]; congr 1; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hsym]; exact h
  -- Identify ∑ Δ_i Δ_j covA(i,j) = vecNormSq (centerVec u) / 6 and likewise for v
  have hvarA : ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j = vecNormSq (centerVec u) / 6 := by
    have htel : ∀ a : Fin 6, ∑ i : Fin 11, Δ i * Ac i a = centerVec u a := by
      intro a
      dsimp only [Ac]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin 11, Δ i * A i a = u a - t 0 := telescope_gt t hmono (hu_mem a)
      have h2 : ∑ i : Fin 11, Δ i * ((∑ a' : Fin 6, A i a') / 6) = (∑ a' : Fin 6, u a') / 6 - t 0 := by
        have : ∑ i : Fin 11, Δ i * ((∑ a' : Fin 6, A i a') / 6) =
            (∑ a' : Fin 6, ∑ i : Fin 11, Δ i * A i a') / 6 := by
          calc ∑ i : Fin 11, Δ i * ((∑ a' : Fin 6, A i a') / 6)
              = (∑ i : Fin 11, ∑ a' : Fin 6, Δ i * A i a') / 6 := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum]; ring
            _ = (∑ a' : Fin 6, ∑ i : Fin 11, Δ i * A i a') / 6 := by rw [Finset.sum_comm]
        rw [this]
        have ht : ∀ a' : Fin 6, ∑ i : Fin 11, Δ i * A i a' = u a' - t 0 := fun a' =>
          telescope_gt t hmono (hu_mem a')
        simp_rw [ht, Fin.sum_univ_six]; ring
      rw [h1, h2]; unfold centerVec; ring
    have hexp : ∑ a : Fin 6, (centerVec u a) ^ 2 =
        6 * ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j := by
      have hsq : ∀ a : Fin 6, (centerVec u a) ^ 2 =
          ∑ i : Fin 11, ∑ j : Fin 11, (Δ i * Ac i a) * (Δ j * Ac j a) := by
        intro a; rw [← htel a, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      calc ∑ a : Fin 6, ∑ i : Fin 11, ∑ j : Fin 11, (Δ i * Ac i a) * (Δ j * Ac j a)
          = ∑ i : Fin 11, ∑ a : Fin 6, ∑ j : Fin 11, (Δ i * Ac i a) * (Δ j * Ac j a) := Finset.sum_comm
        _ = ∑ i : Fin 11, ∑ j : Fin 11, ∑ a : Fin 6, (Δ i * Ac i a) * (Δ j * Ac j a) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = 6 * ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have : ∑ a : Fin 6, (Δ i * Ac i a) * (Δ j * Ac j a) =
                Δ i * Δ j * ∑ a : Fin 6, Ac i a * Ac j a := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
            rw [this]; dsimp only [covA]; ring
    unfold vecNormSq; linarith
  have hvarB : ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covB i j = vecNormSq (centerVec v) / 6 := by
    have htel : ∀ b : Fin 6, ∑ i : Fin 11, Δ i * Bc i b = centerVec v b := by
      intro b
      dsimp only [Bc]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin 11, Δ i * B i b = t (Fin.last 11) + v b := telescope_le t hmono (hv_mem b)
      have h2 : ∑ i : Fin 11, Δ i * ((∑ b' : Fin 6, B i b') / 6) = t (Fin.last 11) + (∑ b' : Fin 6, v b') / 6 := by
        have : ∑ i : Fin 11, Δ i * ((∑ b' : Fin 6, B i b') / 6) =
            (∑ b' : Fin 6, ∑ i : Fin 11, Δ i * B i b') / 6 := by
          calc ∑ i : Fin 11, Δ i * ((∑ b' : Fin 6, B i b') / 6)
              = (∑ i : Fin 11, ∑ b' : Fin 6, Δ i * B i b') / 6 := by
                rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.mul_sum]; ring
            _ = (∑ b' : Fin 6, ∑ i : Fin 11, Δ i * B i b') / 6 := by rw [Finset.sum_comm]
        rw [this]
        have ht : ∀ b' : Fin 6, ∑ i : Fin 11, Δ i * B i b' = t (Fin.last 11) + v b' := fun b' =>
          telescope_le t hmono (hv_mem b')
        simp_rw [ht, Fin.sum_univ_six]; ring
      rw [h1, h2]; unfold centerVec; ring
    have hexp : ∑ b : Fin 6, (centerVec v b) ^ 2 =
        6 * ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covB i j := by
      have hsq : ∀ b : Fin 6, (centerVec v b) ^ 2 =
          ∑ i : Fin 11, ∑ j : Fin 11, (Δ i * Bc i b) * (Δ j * Bc j b) := by
        intro b; rw [← htel b, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      calc ∑ b : Fin 6, ∑ i : Fin 11, ∑ j : Fin 11, (Δ i * Bc i b) * (Δ j * Bc j b)
          = ∑ i : Fin 11, ∑ b : Fin 6, ∑ j : Fin 11, (Δ i * Bc i b) * (Δ j * Bc j b) := Finset.sum_comm
        _ = ∑ i : Fin 11, ∑ j : Fin 11, ∑ b : Fin 6, (Δ i * Bc i b) * (Δ j * Bc j b) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = 6 * ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covB i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have : ∑ b : Fin 6, (Δ i * Bc i b) * (Δ j * Bc j b) =
                Δ i * Δ j * ∑ b : Fin 6, Bc i b * Bc j b := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            rw [this]; dsimp only [covB]; ring
    unfold vecNormSq; linarith
  -- Apply prod_le_avg_quarter termwise
  rw [hnorm_eq]
  have hsum_le : ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j * covB i j ≤
      ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * ((covA i j + covB i j) / 8) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hprod := prod_le_avg_quarter (hcovA_bd i j).1 (hcovA_bd i j).2 (hcovB_bd i j).1 (hcovB_bd i j).2
    have hdd : 0 ≤ Δ i * Δ j := mul_nonneg (hΔ i) (hΔ j)
    calc Δ i * Δ j * covA i j * covB i j
        = (Δ i * Δ j) * (covA i j * covB i j) := by ring
      _ ≤ (Δ i * Δ j) * ((covA i j + covB i j) / 8) := mul_le_mul_of_nonneg_left hprod hdd
  have hsplit : ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * ((covA i j + covB i j) / 8) =
      (∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covA i j +
       ∑ i : Fin 11, ∑ j : Fin 11, Δ i * Δ j * covB i j) / 8 := by
    have : ∀ i j : Fin 11, Δ i * Δ j * ((covA i j + covB i j) / 8) =
        (Δ i * Δ j * covA i j + Δ i * Δ j * covB i j) / 8 := fun i j => by ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsplit, hvarA, hvarB] at hsum_le
  linarith

/-- **Sharp universal ReLU correlation bound for `S_3`:**
    `q(u, v, w) ≤ (1 / (24 * √2)) * (‖u°‖² + ‖v°‖² + ‖w°‖²) ≤ (1 / (24 * √2)) * (‖u‖² + ‖v‖² + ‖w‖²)`. -/
theorem singleNeuronQ_le_sharp (u v w : Fin 6 → ℝ) :
    singleNeuronQ u v w ≤ (1 / (24 * Real.sqrt 2)) * (vecNormSq u + vecNormSq v + vecNormSq w) := by
  let z : Fin 6 → Fin 6 → ℝ := fun a b => relu (u a + v b)
  let zdc : Fin 6 → Fin 6 → ℝ := fun a b =>
    z a b - (∑ b', z a b') / 6 - (∑ a', z a' b) / 6 + (∑ a', ∑ b', z a' b') / 36
  -- Show ∑_{a,b} z(a,b) wc(ab) = ∑_{a,b} zdc(a,b) wc(ab)
  have hsum_w_b : ∀ a : Fin 6, ∑ b : Fin 6, centerVec w (mul6 a b) = 0 := by
    intro a
    rw [Fintype.sum_bijective (mul6 a) (mul6_left_bijective a) _ _ (fun _ => rfl)]
    exact sum_centerVec w
  have hsum_w_a : ∀ b : Fin 6, ∑ a : Fin 6, centerVec w (mul6 a b) = 0 := by
    intro b
    rw [Fintype.sum_bijective (fun a => mul6 a b) (mul6_right_bijective b) _ _ (fun _ => rfl)]
    exact sum_centerVec w
  have hQ_eq : ∑ a : Fin 6, ∑ b : Fin 6, z a b * centerVec w (mul6 a b) =
      ∑ a : Fin 6, ∑ b : Fin 6, zdc a b * centerVec w (mul6 a b) := by
    dsimp only [zdc]
    have h1 : ∑ a : Fin 6, ∑ b : Fin 6, ((∑ b', z a b') / 6) * centerVec w (mul6 a b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hsum_w_b a, mul_zero]
    have h2 : ∑ a : Fin 6, ∑ b : Fin 6, ((∑ a', z a' b) / 6) * centerVec w (mul6 a b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, hsum_w_a b, mul_zero]
    have h3 : ∑ a : Fin 6, ∑ b : Fin 6, ((∑ a', ∑ b', z a' b') / 36) * centerVec w (mul6 a b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hsum_w_b a, mul_zero]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    ring
  have hw_sq : ∑ a : Fin 6, ∑ b : Fin 6, (centerVec w (mul6 a b)) ^ 2 = 6 * vecNormSq (centerVec w) := by
    have hrow : ∀ a : Fin 6, ∑ b : Fin 6, (centerVec w (mul6 a b)) ^ 2 = vecNormSq (centerVec w) := by
      intro a
      exact Fintype.sum_bijective (mul6 a) (mul6_left_bijective a)
        (fun x => (centerVec w (mul6 a x)) ^ 2) (fun x => (centerVec w x) ^ 2) (fun _ => rfl)
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  -- Cauchy-Schwarz on Fin 6 × Fin 6
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6 × Fin 6))
    (fun p => zdc p.1 p.2) (fun p => centerVec w (mul6 p.1 p.2))
  simp only [Fintype.sum_prod_type] at hcs
  rw [← hQ_eq, hw_sq] at hcs
  have hzdc_bd := double_centered_relu_bound u v
  have hnorm_u := vecNormSq_centerVec_le u
  have hnorm_v := vecNormSq_centerVec_le v
  have hnorm_w := vecNormSq_centerVec_le w
  have hw0 : 0 ≤ vecNormSq (centerVec w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have huv0 : 0 ≤ vecNormSq (centerVec u) + vecNormSq (centerVec v) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq_le : (∑ a : Fin 6, ∑ b : Fin 6, z a b * centerVec w (mul6 a b)) ^ 2 ≤
      (9 / 8 : ℝ) * (vecNormSq u + vecNormSq v + vecNormSq w) ^ 2 := by
    have h1 : (∑ a : Fin 6, ∑ b : Fin 6, z a b * centerVec w (mul6 a b)) ^ 2 ≤
        ((3 / 4 : ℝ) * (vecNormSq (centerVec u) + vecNormSq (centerVec v))) * (6 * vecNormSq (centerVec w)) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hzdc_bd (by linarith))
    have h2 : (vecNormSq (centerVec u) + vecNormSq (centerVec v)) * vecNormSq (centerVec w) ≤
        ((vecNormSq (centerVec u) + vecNormSq (centerVec v) + vecNormSq (centerVec w)) ^ 2) / 4 := by
      nlinarith [sq_nonneg (vecNormSq (centerVec u) + vecNormSq (centerVec v) - vecNormSq (centerVec w))]
    have h3 : vecNormSq (centerVec u) + vecNormSq (centerVec v) + vecNormSq (centerVec w) ≤
        vecNormSq u + vecNormSq v + vecNormSq w := by linarith
    have h4 : (vecNormSq (centerVec u) + vecNormSq (centerVec v) + vecNormSq (centerVec w)) ^ 2 ≤
        (vecNormSq u + vecNormSq v + vecNormSq w) ^ 2 := by nlinarith
    nlinarith
  have htot0 : 0 ≤ vecNormSq u + vecNormSq v + vecNormSq w :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold singleNeuronQ
  have hrhs0 : 0 ≤ (1 / (24 * Real.sqrt 2)) * (vecNormSq u + vecNormSq v + vecNormSq w) :=
    mul_nonneg (div_nonneg (by norm_num) (by positivity)) htot0
  have hsq_eq : ((36 : ℝ) * ((1 / (24 * Real.sqrt 2)) * (vecNormSq u + vecNormSq v + vecNormSq w))) ^ 2 =
      (9 / 8 : ℝ) * (vecNormSq u + vecNormSq v + vecNormSq w) ^ 2 := by
    field_simp [hrt2.ne']
    rw [hrt2_sq]; ring
  have hlin : ∑ a : Fin 6, ∑ b : Fin 6, z a b * centerVec w (mul6 a b) ≤
      36 * ((1 / (24 * Real.sqrt 2)) * (vecNormSq u + vecNormSq v + vecNormSq w)) := by
    by_contra hlt; push Not at hlt
    have hsq_gt : (36 * ((1 / (24 * Real.sqrt 2)) * (vecNormSq u + vecNormSq v + vecNormSq w))) ^ 2 <
        (∑ a : Fin 6, ∑ b : Fin 6, z a b * centerVec w (mul6 a b)) ^ 2 := by
      nlinarith
    rw [hsq_eq] at hsq_gt
    linarith
  linarith

end MAIS_O55

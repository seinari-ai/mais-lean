import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O66: Generic Constancy of Local Learning Coefficients for One-Head Attention Teachers

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Lean 4.33.0 (`--trust=0`) companion to MAIS-O66 (`MAIS-A6`, Conjecture 5.3).
The note proves local analytic inversion, volume comparison and existence of the
asymptotic pair. The lemmas here check the following identities and implications;
two-sided bounds preserve the pair and allow different leading coefficients:

1. **Centering projection, exact coordinate split, and score-difference isomorphism**
   (including exact constants `1` and `v + 1` in the Frobenius norm equivalence between
   centered score features `H C` and score differences `H_{j,i} - H_{j,j}`).
2. **One-head softmax attention context identities, categorical Fisher positivity, and
   explicit closed-form analytic recovery** for both `T = 2` (two-token contexts) and
   `T ≥ 3` (three-token contexts removing the pairwise-separation requirement), plus the
   exact `T = 2` collision bound showing colliding value rows drop score differences.
3. **Exact `GL(e)` gauge invariance and two-stage analytic block diffeomorphisms**
   (`Γ₁` and `Γ₂` with explicit inverses and actions on `(E, A, Q)`).
4. **Exact comparison normal form matrix identities, dimension counts, 3-term germ
   simplification `‖L D‖² + ‖L Y‖² = ‖L [D | Y]‖²`, and Hadamard bi-Lipschitz elimination.**
5. **Submersion regime (`k ≥ v`) and the exact `T = 2` vs `T ≥ 3` collision dichotomy.**
6. **Explicit non-vanishing witnesses for the discriminant polynomial `h(θ)`** for every
   `v ≥ 2` and `k ≥ 1`, plus automatic non-constancy of `P E⁰ U⁰ P` from rank conditions.
7. **Rank-1 Matrix Determinant Lemma**, exact codimension-1 closed form (`k = v - 1`, all
   `v ≥ 2`, all `r ≥ 1`), and exact sublevel volume for `(v, T, e, k) = (2, T, 2, 1)`.
8. **Exact sublevel-volume exponent/multiplicity uniqueness and regular-block shift**
   (convolving with `‖u‖²` on `ℝ^q` shifts `λ ↦ λ + q/2` and preserves `m`).
-/

namespace MAIS_O66

open Finset BigOperators Matrix

/-- Horizontal block concatenation `[A | B]`. -/
def hstack {m n₁ n₂ : Type*} (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    Matrix m (n₁ ⊕ n₂) ℝ :=
  Matrix.of fun i j => Sum.elim (A i) (B i) j

/-- Vertical block concatenation `[A ; B]`. -/
def vstack {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₁ ⊕ m₂) n ℝ :=
  Matrix.of fun i j => Sum.elim (fun i₁ => A i₁ j) (fun i₂ => B i₂ j) i

@[simp] lemma hstack_inl {m n₁ n₂ : Type*} (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ)
    (i : m) (j : n₁) : hstack A B i (Sum.inl j) = A i j := rfl

@[simp] lemma hstack_inr {m n₁ n₂ : Type*} (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ)
    (i : m) (j : n₂) : hstack A B i (Sum.inr j) = B i j := rfl

@[simp] lemma vstack_inl {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₁) (j : n) : vstack A B (Sum.inl i) j = A i j := rfl

@[simp] lemma vstack_inr {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ)
    (i : m₂) (j : n) : vstack A B (Sum.inr i) j = B i j := rfl

/-! ## Section 1: Centering Projection, Coordinate Split, and Score-Difference Isomorphism -/

/-- Orthogonal projection `P = I_v - (1/v) 1 1ᵀ` onto `1^⊥ ⊂ ℝ^v`. -/
noncomputable def centeringProj (v : ℕ) : Matrix (Fin v) (Fin v) ℝ :=
  (1 : Matrix (Fin v) (Fin v) ℝ) - Matrix.of fun _ _ => (1 : ℝ) / (v : ℝ)

/-- Squared Frobenius norm of a real matrix. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma centeringProj_apply (v : ℕ) (i j : Fin v) :
    centeringProj v i j = (if i = j then (1 : ℝ) else 0) - 1 / (v : ℝ) := by
  simp [centeringProj, Matrix.one_apply]

lemma centeringProj_transpose (v : ℕ) : (centeringProj v)ᵀ = centeringProj v := by
  ext i j
  simp only [transpose_apply, centeringProj_apply, eq_comm]

lemma centeringProj_idempotent {v : ℕ} (hv : 0 < v) :
    centeringProj v * centeringProj v = centeringProj v := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  ext i j
  simp only [mul_apply, centeringProj_apply]
  have hexp : ∀ x : Fin v,
      ((if i = x then (1 : ℝ) else 0) - 1 / (v : ℝ)) *
      ((if x = j then (1 : ℝ) else 0) - 1 / (v : ℝ)) =
      (if i = x then (if x = j then (1 : ℝ) else 0) else 0)
      - (if i = x then 1 / (v : ℝ) else 0)
      - (if x = j then 1 / (v : ℝ) else 0)
      + (1 / (v : ℝ)) * (1 / (v : ℝ)) := by
    intro x; split_ifs <;> ring
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hv0]
  ring

lemma centeringProj_mul_ones {v : ℕ} (hv : 0 < v) (i : Fin v) :
    ∑ j : Fin v, centeringProj v i j = 0 := by
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  simp only [centeringProj_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hv0]
  ring

/-- Exact linear reconstruction `U = (U C) Cᵀ + ((1/v) U 1) 1ᵀ` whenever `C Cᵀ = P`. -/
theorem U_split_reconstruct {v e : ℕ}
    (C : Matrix (Fin v) (Fin (v - 1)) ℝ)
    (hCCt : C * Cᵀ = centeringProj v)
    (U : Matrix (Fin e) (Fin v) ℝ) :
    let A : Matrix (Fin e) (Fin (v - 1)) ℝ := U * C
    let b : Fin e → ℝ := fun r => (∑ j : Fin v, U r j) / (v : ℝ)
    A * Cᵀ + Matrix.of (fun r _ => b r) = U := by
  intro A b
  ext r j
  have hACt : (A * Cᵀ) r j = (U * centeringProj v) r j := by
    dsimp [A]; rw [Matrix.mul_assoc, hCCt]
  simp only [Matrix.add_apply, hACt, of_apply, mul_apply, centeringProj_apply]
  have hsum : ∑ x : Fin v, U r x * ((if x = j then (1 : ℝ) else 0) - 1 / (v : ℝ)) =
      U r j - (∑ x : Fin v, U r x) / (v : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    ring
  rw [hsum]
  dsimp [b]
  ring

/-- Centered logit norm preservation: `‖ℓ P‖₂² = ‖ℓ C‖₂²` whenever `C Cᵀ = P`. -/
theorem centered_logit_norm_eq {v : ℕ} (hv : 0 < v)
    (C : Matrix (Fin v) (Fin (v - 1)) ℝ)
    (hCCt : C * Cᵀ = centeringProj v)
    (ℓ : Fin v → ℝ) :
    ∑ j : Fin v, (∑ i : Fin v, ℓ i * centeringProj v i j) ^ 2 =
    ∑ m : Fin (v - 1), (∑ i : Fin v, ℓ i * C i m) ^ 2 := by
  have hP2 := centeringProj_idempotent hv
  have hPt := centeringProj_transpose v
  have hL : ∑ j : Fin v, (∑ i : Fin v, ℓ i * centeringProj v i j) ^ 2 =
      ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k * centeringProj v i k := by
    calc ∑ j : Fin v, (∑ i : Fin v, ℓ i * centeringProj v i j) ^ 2
        = ∑ j : Fin v, (∑ i : Fin v, ℓ i * centeringProj v i j) *
            (∑ k : Fin v, ℓ k * centeringProj v k j) := by
          congr 1; ext j; rw [sq]
      _ = ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k *
            (∑ j : Fin v, centeringProj v i j * centeringProj v j k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; ext i
          rw [Finset.sum_comm]
          congr 1; ext k
          apply Finset.sum_congr rfl; intro j _
          have hkj : centeringProj v k j = centeringProj v j k := by
            have := congr_fun (congr_fun hPt j) k
            simpa [transpose_apply] using this
          rw [hkj]; ring
      _ = ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k * centeringProj v i k := by
          congr 1; ext i; congr 1; ext k
          have : ∑ j : Fin v, centeringProj v i j * centeringProj v j k =
              (centeringProj v * centeringProj v) i k := rfl
          rw [this, hP2]
  have hR : ∑ m : Fin (v - 1), (∑ i : Fin v, ℓ i * C i m) ^ 2 =
      ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k * centeringProj v i k := by
    calc ∑ m : Fin (v - 1), (∑ i : Fin v, ℓ i * C i m) ^ 2
        = ∑ m : Fin (v - 1), (∑ i : Fin v, ℓ i * C i m) *
            (∑ k : Fin v, ℓ k * C k m) := by
          congr 1; ext m; rw [sq]
      _ = ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k *
            (∑ m : Fin (v - 1), C i m * C k m) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1; ext i
          rw [Finset.sum_comm]
          congr 1; ext k
          apply Finset.sum_congr rfl; intro m _
          ring
      _ = ∑ i : Fin v, ∑ k : Fin v, ℓ i * ℓ k * centeringProj v i k := by
          congr 1; ext i; congr 1; ext k
          have : ∑ m : Fin (v - 1), C i m * C k m = (C * Cᵀ) i k := by
            simp [mul_apply, transpose_apply]
          rw [this, hCCt]
  rw [hL, hR]

/-- Score feature row `S_j = (H C)_j` expressed explicitly in terms of score differences `H_{j,i} - H_{j,j}`. -/
theorem score_feature_from_diffs {v : ℕ}
    (C : Matrix (Fin v) (Fin (v - 1)) ℝ)
    (hC1 : ∀ m : Fin (v - 1), ∑ i : Fin v, C i m = 0)
    (H : Matrix (Fin v) (Fin v) ℝ) (j : Fin v) (m : Fin (v - 1)) :
    (H * C) j m = ∑ i : Fin v, (H j i - H j j) * C i m := by
  simp only [mul_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hC1 m,
    mul_zero, sub_zero]

/-- Score differences `H_{j,i} - H_{j,j}` recovered explicitly from the score feature `S = H C`. -/
theorem score_diffs_from_feature {v : ℕ}
    (C : Matrix (Fin v) (Fin (v - 1)) ℝ)
    (hCCt : C * Cᵀ = centeringProj v)
    (H : Matrix (Fin v) (Fin v) ℝ) (j i : Fin v) :
    H j i - H j j = ∑ m : Fin (v - 1), (H * C) j m * (C i m - C j m) := by
  symm
  calc ∑ m : Fin (v - 1), (H * C) j m * (C i m - C j m)
      = ∑ m : Fin (v - 1), (∑ k : Fin v, H j k * C k m) * (C i m - C j m) := rfl
    _ = ∑ k : Fin v, H j k * (∑ m : Fin (v - 1), C k m * (C i m - C j m)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; ext k
        rw [Finset.mul_sum]
        congr 1; ext m; ring
    _ = ∑ k : Fin v, H j k * (centeringProj v k i - centeringProj v k j) := by
        congr 1; ext k; congr 1
        have h1 : ∑ m : Fin (v - 1), C k m * (C i m - C j m) =
            (C * Cᵀ) k i - (C * Cᵀ) k j := by
          simp only [mul_sub, Finset.sum_sub_distrib, mul_apply, transpose_apply]
        rw [h1, hCCt]
    _ = H j i - H j j := by
        have hdiff : ∀ k : Fin v, centeringProj v k i - centeringProj v k j =
            (if k = i then (1 : ℝ) else 0) - (if k = j then (1 : ℝ) else 0) := by
          intro k; simp only [centeringProj_apply]; ring
        simp_rw [hdiff]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact rowwise variance identity linking score differences to centered row norm:
`∑_i (h_i - h_j)^2 = ‖h P‖₂² + v (h_j - h̄)^2`. -/
lemma row_diffs_sq_eq {v : ℕ} (hv : 0 < v) (h : Fin v → ℝ) (j : Fin v) :
    let hbar : ℝ := (∑ i : Fin v, h i) / (v : ℝ)
    ∑ i : Fin v, (h i - h j) ^ 2 =
      (∑ i : Fin v, (h i - hbar) ^ 2) + (v : ℝ) * (h j - hbar) ^ 2 := by
  intro hbar
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  have hmean : ∑ i : Fin v, (h i - hbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp [hbar]
    field_simp [hv0]
    ring
  calc ∑ i : Fin v, (h i - h j) ^ 2
      = ∑ i : Fin v, ((h i - hbar) - (h j - hbar)) ^ 2 := by
        congr 1; ext i; ring
    _ = ∑ i : Fin v, ((h i - hbar) ^ 2 - 2 * (h j - hbar) * (h i - hbar) + (h j - hbar) ^ 2) := by
        congr 1; ext i; ring
    _ = (∑ i : Fin v, (h i - hbar) ^ 2)
        - 2 * (h j - hbar) * (∑ i : Fin v, (h i - hbar))
        + (v : ℝ) * (h j - hbar) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i : Fin v, (h i - hbar) ^ 2) + (v : ℝ) * (h j - hbar) ^ 2 := by
        rw [hmean]; ring

/-- Exact two-sided Frobenius norm equivalence between `S = H C` and the score-difference table
`ρ_{j,i} = H_{j,i} - H_{j,j}` with explicit universal constants `1` and `v + 1`. -/
theorem score_diffs_frob_equiv {v : ℕ} (hv : 0 < v)
    (C : Matrix (Fin v) (Fin (v - 1)) ℝ)
    (hCCt : C * Cᵀ = centeringProj v)
    (H : Matrix (Fin v) (Fin v) ℝ) :
    frobSq (H * C) ≤ ∑ j : Fin v, ∑ i : Fin v, (H j i - H j j) ^ 2 ∧
    ∑ j : Fin v, ∑ i : Fin v, (H j i - H j j) ^ 2 ≤ ((v : ℝ) + 1) * frobSq (H * C) := by
  have hrow : ∀ j : Fin v,
      ∑ m : Fin (v - 1), ((H * C) j m) ^ 2 =
      ∑ i : Fin v, (H j i - (∑ k : Fin v, H j k) / (v : ℝ)) ^ 2 := by
    intro j
    have hnorm := (centered_logit_norm_eq hv C hCCt (fun i => H j i)).symm
    have hmul : ∀ m : Fin (v - 1), (H * C) j m = ∑ i : Fin v, H j i * C i m := fun _ => rfl
    simp_rw [hmul]
    rw [hnorm]
    congr 1; ext i
    congr 1
    simp only [centeringProj_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    ring
  constructor
  · show ∑ j : Fin v, ∑ m : Fin (v - 1), ((H * C) j m) ^ 2 ≤
        ∑ j : Fin v, ∑ i : Fin v, (H j i - H j j) ^ 2
    apply Finset.sum_le_sum
    intro j _
    rw [hrow j, row_diffs_sq_eq hv (fun i => H j i) j]
    have hnn : 0 ≤ (v : ℝ) * (H j j - (∑ k : Fin v, H j k) / (v : ℝ)) ^ 2 :=
      mul_nonneg (Nat.cast_nonneg v) (sq_nonneg _)
    linarith
  · show ∑ j : Fin v, ∑ i : Fin v, (H j i - H j j) ^ 2 ≤
        ((v : ℝ) + 1) * ∑ j : Fin v, ∑ m : Fin (v - 1), ((H * C) j m) ^ 2
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hrow j, row_diffs_sq_eq hv (fun i => H j i) j]
    have hle : (H j j - (∑ k : Fin v, H j k) / (v : ℝ)) ^ 2 ≤
        ∑ i : Fin v, (H j i - (∑ k : Fin v, H j k) / (v : ℝ)) ^ 2 :=
      Finset.single_le_sum (f := fun i => (H j i - (∑ k : Fin v, H j k) / (v : ℝ)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    have hvnn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    nlinarith

/-! ## Section 2: Attention Context Identities, Fisher Positivity, and Explicit Recovery -/

/-- Softmax probability vector on `Fin T`. -/
noncomputable def softmaxVec {T : ℕ} (s : Fin T → ℝ) : Fin T → ℝ :=
  fun t => Real.exp (s t) / ∑ u : Fin T, Real.exp (s u)

lemma softmaxVec_denom_pos {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) :
    0 < ∑ u : Fin T, Real.exp (s u) :=
  Finset.sum_pos (fun u _ => Real.exp_pos (s u)) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

lemma softmaxVec_pos {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) (t : Fin T) :
    0 < softmaxVec s t :=
  div_pos (Real.exp_pos (s t)) (softmaxVec_denom_pos hT s)

lemma softmaxVec_sum_one {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) :
    ∑ t : Fin T, softmaxVec s t = 1 := by
  simp only [softmaxVec, ← Finset.sum_div]
  exact div_self (ne_of_gt (softmaxVec_denom_pos hT s))

lemma softmaxVec_shift_inv {T : ℕ} (s : Fin T → ℝ) (c : ℝ) (t : Fin T) :
    softmaxVec (fun u => s u + c) t = softmaxVec s t := by
  simp only [softmaxVec, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos c))

/-- Strict positive definiteness of the categorical Fisher information (covariance matrix)
on `1^⊥`: for every strictly positive probability vector `p` and every nonzero `u ∈ 1^⊥`,
`∑_i p_i u_i^2 - (∑_i p_i u_i)^2 > 0`. -/
theorem categorical_fisher_pos_def {v : ℕ} (p u : Fin v → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin v, p i = 1)
    (hu_zero : ∑ i : Fin v, u i = 0) (hu_ne : ∃ i, u i ≠ 0) :
    0 < (∑ i : Fin v, p i * (u i) ^ 2) - (∑ i : Fin v, p i * u i) ^ 2 := by
  set μ : ℝ := ∑ i : Fin v, p i * u i
  have hvar : (∑ i : Fin v, p i * (u i) ^ 2) - μ ^ 2 =
      ∑ i : Fin v, p i * (u i - μ) ^ 2 := by
    have : ∑ i : Fin v, p i * (u i - μ) ^ 2 =
        (∑ i : Fin v, p i * (u i) ^ 2) - 2 * μ * (∑ i : Fin v, p i * u i) +
        μ ^ 2 * (∑ i : Fin v, p i) := by
      calc ∑ i : Fin v, p i * (u i - μ) ^ 2
          = ∑ i : Fin v, (p i * (u i) ^ 2 - 2 * μ * (p i * u i) + μ ^ 2 * p i) := by
            congr 1; ext i; ring
        _ = (∑ i : Fin v, p i * (u i) ^ 2) - 2 * μ * (∑ i : Fin v, p i * u i) +
            μ ^ 2 * (∑ i : Fin v, p i) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [this, hp_sum]; dsimp [μ]; ring
  rw [hvar]
  have hne : ∃ i : Fin v, u i ≠ μ := by
    by_contra hall
    push Not at hall
    rcases hu_ne with ⟨i₀, hi₀⟩
    have hv_pos : 0 < v := Fin.pos i₀
    have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv_pos)
    have hsum_eq : ∑ i : Fin v, u i = (v : ℝ) * μ := by
      simp_rw [hall]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hu_zero] at hsum_eq
    have hμ0 : μ = 0 := by
      have : (v : ℝ) * μ = 0 := hsum_eq.symm
      exact (mul_eq_zero.mp this).resolve_left hv0
    exact hi₀ (by rw [hall i₀, hμ0])
  rcases hne with ⟨i₁, hi₁⟩
  have hterm_pos : 0 < p i₁ * (u i₁ - μ) ^ 2 :=
    mul_pos (hp_pos i₁) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₁))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (f := fun i => p i * (u i - μ) ^ 2)
      (fun i _ => mul_nonneg (le_of_lt (hp_pos i)) (sq_nonneg _))
      (Finset.mem_univ i₁))

/-- Centered logit produced by one-head softmax attention on context `x : Fin T → Fin v`
from value feature `M : Matrix (Fin v) (Fin (v - 1)) ℝ` and score matrix `H : Matrix (Fin v) (Fin v) ℝ`. -/
noncomputable def centeredLogit {v T : ℕ} (hT : 0 < T)
    (M : Matrix (Fin v) (Fin (v - 1)) ℝ) (H : Matrix (Fin v) (Fin v) ℝ)
    (x : Fin T → Fin v) (m : Fin (v - 1)) : ℝ :=
  let q := x ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  let α := softmaxVec (fun t => H q (x t))
  ∑ t : Fin T, α t * M (x t) m

/-- On every constant context `x = (i, ..., i)`, the centered logit equals row `M_i` exactly. -/
theorem constant_context_recovers_M {v T : ℕ} (hT : 0 < T)
    (M : Matrix (Fin v) (Fin (v - 1)) ℝ) (H : Matrix (Fin v) (Fin v) ℝ)
    (i : Fin v) (m : Fin (v - 1)) :
    centeredLogit hT M H (fun _ => i) m = M i m := by
  simp only [centeredLogit, ← Finset.sum_mul, softmaxVec_sum_one hT, one_mul]

/-- The strictly monotone two-token attention weight `σ_T(τ) = ((T - 1) e^τ) / (1 + (T - 1) e^τ)`. -/
noncomputable def sigmaT (T : ℕ) (τ : ℝ) : ℝ :=
  (((T - 1 : ℕ) : ℝ) * Real.exp τ) / (1 + ((T - 1 : ℕ) : ℝ) * Real.exp τ)

lemma sigmaT_denom_pos {T : ℕ} (hT : 2 ≤ T) (τ : ℝ) :
    0 < 1 + ((T - 1 : ℕ) : ℝ) * Real.exp τ := by
  have h1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_pos h1 (Real.exp_pos τ)]

lemma sigmaT_pos {T : ℕ} (hT : 2 ≤ T) (τ : ℝ) : 0 < sigmaT T τ := by
  have h1 : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos (mul_pos h1 (Real.exp_pos τ)) (sigmaT_denom_pos hT τ)

lemma sigmaT_lt_one {T : ℕ} (hT : 2 ≤ T) (τ : ℝ) : sigmaT T τ < 1 := by
  rw [sigmaT, div_lt_one (sigmaT_denom_pos hT τ)]
  linarith

/-- Exact derivative `σ_T'(τ) = ((T - 1) e^τ) / (1 + (T - 1) e^τ)^2 > 0` for all `T ≥ 2`. -/
theorem sigmaT_hasDerivAt {T : ℕ} (hT : 2 ≤ T) (τ : ℝ) :
    HasDerivAt (sigmaT T)
      ((((T - 1 : ℕ) : ℝ) * Real.exp τ) / (1 + ((T - 1 : ℕ) : ℝ) * Real.exp τ) ^ 2) τ := by
  set c : ℝ := ((T - 1 : ℕ) : ℝ)
  have hnum : HasDerivAt (fun t => c * Real.exp t) (c * Real.exp τ) τ :=
    (Real.hasDerivAt_exp τ).const_mul c
  have hden : HasDerivAt (fun t => 1 + c * Real.exp t) (c * Real.exp τ) τ := by
    simpa using hnum.const_add (1 : ℝ)
  have hq := hnum.div hden (ne_of_gt (sigmaT_denom_pos hT τ))
  have hfn : ((fun t => c * Real.exp t) / (fun t => 1 + c * Real.exp t)) = sigmaT T := rfl
  rw [hfn] at hq
  have hder : (c * Real.exp τ * (1 + c * Real.exp τ) - c * Real.exp τ * (c * Real.exp τ)) /
      (1 + c * Real.exp τ) ^ 2 = c * Real.exp τ / (1 + c * Real.exp τ) ^ 2 := by ring
  rw [hder] at hq
  exact hq

/-- Explicit closed-form analytic left inverse of `σ_T` for all `T ≥ 2`:
`log(σ_T(τ) / ((T - 1)(1 - σ_T(τ)))) = τ`. -/
theorem sigmaT_explicit_inv {T : ℕ} (hT : 2 ≤ T) (τ : ℝ) :
    Real.log (sigmaT T τ / (((T - 1 : ℕ) : ℝ) * (1 - sigmaT T τ))) = τ := by
  set c : ℝ := ((T - 1 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  have hden : 0 < 1 + c * Real.exp τ := sigmaT_denom_pos hT τ
  have hratio : sigmaT T τ / (c * (1 - sigmaT T τ)) = Real.exp τ := by
    simp only [sigmaT]
    field_simp [ne_of_gt hc, ne_of_gt hden]
    ring
  rw [hratio, Real.log_exp]

/-- Two-token context `(i, ..., i, j)` of length `T ≥ 2`. -/
def twoTokenCtx {v T : ℕ} (i j : Fin v) : Fin T → Fin v :=
  fun t => if t.val < T - 1 then i else j

/-- Exact centered logit on the two-token context `(i, ..., i, j)`:
`ℓ̂(i, ..., i, j) = M_j + σ_T(H_{j,i} - H_{j,j}) (M_i - M_j)`. -/
theorem two_token_context_formula {v T : ℕ} (hT : 2 ≤ T)
    (M : Matrix (Fin v) (Fin (v - 1)) ℝ) (H : Matrix (Fin v) (Fin v) ℝ)
    (i j : Fin v) (m : Fin (v - 1)) :
    let hT0 : 0 < T := by omega
    centeredLogit hT0 M H (twoTokenCtx i j) m =
      M j m + sigmaT T (H j i - H j j) * (M i m - M j m) := by
  intro hT0
  have hlast : twoTokenCtx (T := T) i j ⟨T - 1, Nat.sub_lt hT0 Nat.one_pos⟩ = j := by
    simp [twoTokenCtx]
  let lastIdx : Fin T := ⟨T - 1, Nat.sub_lt hT0 Nat.one_pos⟩
  have hsplit : ∀ f : Fin T → ℝ,
      ∑ t : Fin T, f t =
        (∑ t ∈ Finset.univ.erase lastIdx, f t) + f lastIdx := by
    intro f
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)]
  have hcard : (Finset.univ.erase lastIdx).card = T - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_univ, Fintype.card_fin]
  have hlt : ∀ t ∈ Finset.univ.erase lastIdx, t.val < T - 1 := by
    intro t ht
    have hne : t ≠ lastIdx := Finset.ne_of_mem_erase ht
    have hne_val : t.val ≠ T - 1 := fun h => hne (Fin.ext h)
    omega
  have hshift : ∀ t : Fin T,
      softmaxVec (fun u => H j (twoTokenCtx i j u)) t =
      softmaxVec (fun u => H j (twoTokenCtx i j u) - H j j) t := by
    intro t
    have := softmaxVec_shift_inv (fun u => H j (twoTokenCtx i j u)) (-H j j) t
    simpa [sub_eq_add_neg] using this.symm
  have hden : ∑ u : Fin T, Real.exp (H j (twoTokenCtx i j u) - H j j) =
      1 + ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j) := by
    rw [hsplit]
    have hlast_term : Real.exp (H j (twoTokenCtx i j lastIdx) - H j j) = 1 := by
      simp [lastIdx, twoTokenCtx]
    have hrest : ∑ t ∈ Finset.univ.erase lastIdx,
        Real.exp (H j (twoTokenCtx i j t) - H j j) =
        ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j) := by
      calc ∑ t ∈ Finset.univ.erase lastIdx, Real.exp (H j (twoTokenCtx i j t) - H j j)
          = ∑ _t ∈ Finset.univ.erase lastIdx, Real.exp (H j i - H j j) :=
            Finset.sum_congr rfl fun t ht => by simp [twoTokenCtx, hlt t ht]
        _ = ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hrest, hlast_term]; ring
  have hden_pos : 0 < 1 + ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j) :=
    sigmaT_denom_pos hT (H j i - H j j)
  dsimp only [centeredLogit]
  rw [hlast]
  simp_rw [hshift]
  rw [hsplit]
  have hlast_val :
      softmaxVec (fun u => H j (twoTokenCtx i j u) - H j j) lastIdx *
        M (twoTokenCtx i j lastIdx) m =
      (1 / (1 + ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j))) * M j m := by
    unfold softmaxVec
    rw [hden]
    simp only [lastIdx, twoTokenCtx, lt_self_iff_false, ↓reduceIte, sub_self, Real.exp_zero]
  have hrest_val :
      ∑ t ∈ Finset.univ.erase lastIdx,
        softmaxVec (fun u => H j (twoTokenCtx i j u) - H j j) t *
          M (twoTokenCtx i j t) m =
      sigmaT T (H j i - H j j) * M i m := by
    calc ∑ t ∈ Finset.univ.erase lastIdx,
          softmaxVec (fun u => H j (twoTokenCtx i j u) - H j j) t *
            M (twoTokenCtx i j t) m
        = ∑ _t ∈ Finset.univ.erase lastIdx,
          (Real.exp (H j i - H j j) /
            (1 + ((T - 1 : ℕ) : ℝ) * Real.exp (H j i - H j j))) * M i m := by
          apply Finset.sum_congr rfl
          intro t ht
          unfold softmaxVec
          rw [hden]
          simp only [twoTokenCtx, hlt t ht, ↓reduceIte]
      _ = sigmaT T (H j i - H j j) * M i m := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, sigmaT]
          ring
  rw [hrest_val, hlast_val, sigmaT]
  field_simp [ne_of_gt hden_pos]
  ring

/-- Three-token context `(i, ..., i, m, j)` of length `T ≥ 3` (`T - 2` copies of `i`,
one copy of `m` at position `T - 2`, and query token `j` at position `T - 1`). -/
def threeTokenCtx {v T : ℕ} (i m j : Fin v) : Fin T → Fin v :=
  fun t => if t.val < T - 2 then i else if t.val = T - 2 then m else j

/-- Exact centered logit on the three-token context `(i, ..., i, m, j)` for all `T ≥ 3`. -/
theorem three_token_context_formula {v T : ℕ} (hT : 3 ≤ T)
    (M : Matrix (Fin v) (Fin (v - 1)) ℝ) (H : Matrix (Fin v) (Fin v) ℝ)
    (i k j : Fin v) (c : Fin (v - 1)) :
    let hT0 : 0 < T := by omega
    let eji := Real.exp (H j i - H j j)
    let ejk := Real.exp (H j k - H j j)
    centeredLogit hT0 M H (threeTokenCtx i k j) c =
      (((T - 2 : ℕ) : ℝ) * eji * M i c + ejk * M k c + M j c) /
        (((T - 2 : ℕ) : ℝ) * eji + ejk + 1) := by
  intro hT0 eji ejk
  let idxLast : Fin T := ⟨T - 1, Nat.sub_lt hT0 Nat.one_pos⟩
  let idxPrev : Fin T := ⟨T - 2, by omega⟩
  have hne_prev : idxPrev ≠ idxLast := by
    intro h; have := congr_arg Fin.val h; dsimp [idxPrev, idxLast] at this; omega
  have hlast_tok : threeTokenCtx (T := T) i k j idxLast = j := by
    have h1 : ¬ (T - 1 < T - 2) := by omega
    have h2 : ¬ (T - 1 = T - 2) := by omega
    simp [threeTokenCtx, idxLast, h1, h2]
  have hprev_tok : threeTokenCtx (T := T) i k j idxPrev = k := by
    simp [threeTokenCtx, idxPrev]
  let S_rest : Finset (Fin T) := (Finset.univ.erase idxLast).erase idxPrev
  have hmem_prev : idxPrev ∈ Finset.univ.erase idxLast :=
    Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩
  have hsplit : ∀ f : Fin T → ℝ,
      ∑ t : Fin T, f t = (∑ t ∈ S_rest, f t) + f idxPrev + f idxLast := by
    intro f
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ idxLast),
      ← Finset.sum_erase_add _ _ hmem_prev]
  have hcard : S_rest.card = T - 2 := by
    dsimp [S_rest]
    rw [Finset.card_erase_of_mem hmem_prev,
      Finset.card_erase_of_mem (Finset.mem_univ idxLast),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hrest_tok : ∀ t ∈ S_rest, threeTokenCtx (T := T) i k j t = i := by
    intro t ht
    have h1 : t ≠ idxPrev := Finset.ne_of_mem_erase ht
    have h2 : t ≠ idxLast := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
    have hlt : t.val < T - 2 := by
      have hv1 : t.val ≠ T - 2 := fun h => h1 (Fin.ext h)
      have hv2 : t.val ≠ T - 1 := fun h => h2 (Fin.ext h)
      omega
    simp [threeTokenCtx, hlt]
  have hshift : ∀ t : Fin T,
      softmaxVec (fun u => H j (threeTokenCtx i k j u)) t =
      softmaxVec (fun u => H j (threeTokenCtx i k j u) - H j j) t := by
    intro t
    have := softmaxVec_shift_inv (fun u => H j (threeTokenCtx i k j u)) (-H j j) t
    simpa [sub_eq_add_neg] using this.symm
  have hden : ∑ u : Fin T, Real.exp (H j (threeTokenCtx i k j u) - H j j) =
      ((T - 2 : ℕ) : ℝ) * eji + ejk + 1 := by
    rw [hsplit]
    have hrest : ∑ t ∈ S_rest, Real.exp (H j (threeTokenCtx i k j t) - H j j) =
        ((T - 2 : ℕ) : ℝ) * eji := by
      calc ∑ t ∈ S_rest, Real.exp (H j (threeTokenCtx i k j t) - H j j)
          = ∑ _t ∈ S_rest, eji := Finset.sum_congr rfl fun t ht => by rw [hrest_tok t ht]
        _ = ((T - 2 : ℕ) : ℝ) * eji := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [hrest, hprev_tok, hlast_tok, sub_self, Real.exp_zero]
  have hden_pos : 0 < ((T - 2 : ℕ) : ℝ) * eji + ejk + 1 := by
    have hc : (0 : ℝ) < ((T - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [mul_pos hc (Real.exp_pos (H j i - H j j)), Real.exp_pos (H j k - H j j)]
  dsimp only [centeredLogit]
  rw [hlast_tok]
  simp_rw [hshift]
  rw [hsplit]
  have hrest_val : ∑ t ∈ S_rest,
      softmaxVec (fun u => H j (threeTokenCtx i k j u) - H j j) t *
        M (threeTokenCtx i k j t) c =
      ((T - 2 : ℕ) : ℝ) * (eji / (((T - 2 : ℕ) : ℝ) * eji + ejk + 1) * M i c) := by
    calc ∑ t ∈ S_rest,
          softmaxVec (fun u => H j (threeTokenCtx i k j u) - H j j) t *
            M (threeTokenCtx i k j t) c
        = ∑ _t ∈ S_rest, (eji / (((T - 2 : ℕ) : ℝ) * eji + ejk + 1) * M i c) := by
          apply Finset.sum_congr rfl
          intro t ht
          unfold softmaxVec
          dsimp only
          rw [hden, hrest_tok t ht]
      _ = ((T - 2 : ℕ) : ℝ) * (eji / (((T - 2 : ℕ) : ℝ) * eji + ejk + 1) * M i c) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hrest_val]
  unfold softmaxVec
  dsimp only
  rw [hden, hprev_tok, hlast_tok, sub_self, Real.exp_zero]
  dsimp [ejk]
  field_simp [ne_of_gt hden_pos]

/-- Explicit closed-form analytic recovery of `ρ_{ji}` from a three-token context when `T ≥ 3`
(even when `M_i⁰ = M_j⁰`, provided `M_m⁰ ≠ M_j⁰`). -/
theorem three_token_explicit_inv {T : ℕ} (hT : 3 ≤ T)
    (ρji ρjm a b : ℝ)
    (g : ℝ)
    (hg : g = (((T - 2 : ℕ) : ℝ) * Real.exp ρji * a + Real.exp ρjm * b) /
      (((T - 2 : ℕ) : ℝ) * Real.exp ρji + Real.exp ρjm + 1))
    (hga : g ≠ a) :
    Real.log (((b - g) * Real.exp ρjm - g) / (((T - 2 : ℕ) : ℝ) * (g - a))) = ρji := by
  set c : ℝ := ((T - 2 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < c * Real.exp ρji + Real.exp ρjm + 1 := by
    linarith [mul_pos hc (Real.exp_pos ρji), Real.exp_pos ρjm]
  have hga_ne : g - a ≠ 0 := sub_ne_zero.mpr hga
  have hmul : g * (c * Real.exp ρji + Real.exp ρjm + 1) =
      c * Real.exp ρji * a + Real.exp ρjm * b := by
    rw [hg]; exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
  have hratio : ((b - g) * Real.exp ρjm - g) / (c * (g - a)) = Real.exp ρji := by
    rw [div_eq_iff (mul_ne_zero (ne_of_gt hc) hga_ne)]
    linarith
  rw [hratio, Real.log_exp]

/-- At the teacher point `a = 0, b = 1` (i.e. `M_i⁰ = M_j⁰ ≠ M_m⁰`), both numerator and denominator
of the explicit three-token inversion formula are strictly positive for all `T ≥ 3`. -/
theorem three_token_teacher_signs {T : ℕ} (hT : 3 ≤ T) (ρji ρjm : ℝ) :
    let g := Real.exp ρjm / (((T - 2 : ℕ) : ℝ) * Real.exp ρji + Real.exp ρjm + 1)
    0 < ((T - 2 : ℕ) : ℝ) * g ∧ 0 < (1 - g) * Real.exp ρjm - g := by
  intro g
  set c : ℝ := ((T - 2 : ℕ) : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr (by omega)
  have he1 : 0 < Real.exp ρji := Real.exp_pos ρji
  have he2 : 0 < Real.exp ρjm := Real.exp_pos ρjm
  have hden : 0 < c * Real.exp ρji + Real.exp ρjm + 1 := by linarith [mul_pos hc he1]
  have hg_pos : 0 < g := div_pos he2 hden
  constructor
  · exact mul_pos hc hg_pos
  · have hnum : (1 - g) * Real.exp ρjm - g =
        (c * Real.exp ρji * Real.exp ρjm) / (c * Real.exp ρji + Real.exp ρjm + 1) := by
      dsimp [g]; field_simp [ne_of_gt hden]; ring
    rw [hnum]
    exact div_pos (mul_pos (mul_pos hc he1) he2) hden

/-- At `T = 2`, when two value rows collide (`M_i⁰ = M_j⁰`), the two-token residual
`ℓ̂(i, j) - ℓ̂⁰(i, j)` is uniformly bounded by `‖M_i - M_i⁰‖² + ‖M_j - M_j⁰‖²`
independently of `ρ_{ji} ∈ ℝ`, so `ρ_{ji}` drops out of the loss ideal completely. -/
theorem collision_T2_ideal_bound {v : ℕ}
    (M M0 : Matrix (Fin v) (Fin (v - 1)) ℝ) (H H0 : Matrix (Fin v) (Fin v) ℝ)
    (i j : Fin v) (hcoll : ∀ m, M0 i m = M0 j m) :
    ∑ m : Fin (v - 1),
      (centeredLogit (by omega : 0 < 2) M H (twoTokenCtx i j) m -
       centeredLogit (by omega : 0 < 2) M0 H0 (twoTokenCtx i j) m) ^ 2 ≤
    (∑ m : Fin (v - 1), (M i m - M0 i m) ^ 2) +
    (∑ m : Fin (v - 1), (M j m - M0 j m) ^ 2) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [two_token_context_formula (by omega : 2 ≤ 2) M H i j m,
      two_token_context_formula (by omega : 2 ≤ 2) M0 H0 i j m]
  set s := sigmaT 2 (H j i - H j j)
  have hs0 : 0 < s := sigmaT_pos (by omega : 2 ≤ 2) _
  have hs1 : s < 1 := sigmaT_lt_one (by omega : 2 ≤ 2) _
  have hdiff : M j m + s * (M i m - M j m) -
      (M0 j m + sigmaT 2 (H0 j i - H0 j j) * (M0 i m - M0 j m)) =
      s * (M i m - M0 i m) + (1 - s) * (M j m - M0 j m) := by
    rw [hcoll m]; ring
  rw [hdiff]
  set a := M i m - M0 i m
  set b := M j m - M0 j m
  have hconv : (s * a + (1 - s) * b) ^ 2 ≤ s * a ^ 2 + (1 - s) * b ^ 2 := by
    have : s * a ^ 2 + (1 - s) * b ^ 2 - (s * a + (1 - s) * b) ^ 2 =
        s * (1 - s) * (a - b) ^ 2 := by ring
    nlinarith [mul_nonneg (le_of_lt hs0) (le_of_lt (sub_pos.mpr hs1)), sq_nonneg (a - b)]
  have hle1 : s * a ^ 2 ≤ a ^ 2 := mul_le_of_le_one_left (sq_nonneg a) (le_of_lt hs1)
  have hle2 : (1 - s) * b ^ 2 ≤ b ^ 2 := mul_le_of_le_one_left (sq_nonneg b) (by linarith)
  linarith

/-! ## Section 3: Exact `GL(e)` Gauge Invariance and Two-Stage Block Diffeomorphisms -/

/-- Exact `GL(e)` gauge invariance of the value feature `M = E A`. -/
theorem gauge_invariance_M {v e s : ℕ}
    (E : Matrix (Fin v) (Fin e) ℝ) (A : Matrix (Fin e) (Fin s) ℝ)
    (Γ Γinv : Matrix (Fin e) (Fin e) ℝ) (hΓ : Γ * Γinv = 1) :
    (E * Γ) * (Γinv * A) = E * A := by
  calc (E * Γ) * (Γinv * A) = E * (Γ * Γinv) * A := by simp [Matrix.mul_assoc]
    _ = E * A := by rw [hΓ, Matrix.mul_one]

/-- Exact `GL(e)` gauge invariance of the score feature `S = E Q Eᵀ C`. -/
theorem gauge_invariance_S {v e m : ℕ}
    (E : Matrix (Fin v) (Fin e) ℝ) (Q : Matrix (Fin e) (Fin e) ℝ)
    (C : Matrix (Fin v) (Fin m) ℝ)
    (Γ Γinv : Matrix (Fin e) (Fin e) ℝ) (hΓ : Γ * Γinv = 1) :
    (E * Γ) * (Γinv * Q * Γinvᵀ) * (E * Γ)ᵀ * C = E * Q * Eᵀ * C := by
  have hΓt : Γinvᵀ * Γᵀ = 1 := by
    rw [← Matrix.transpose_mul, hΓ, Matrix.transpose_one]
  calc (E * Γ) * (Γinv * Q * Γinvᵀ) * (E * Γ)ᵀ * C
      = E * (Γ * Γinv) * Q * (Γinvᵀ * Γᵀ) * Eᵀ * C := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = E * Q * Eᵀ * C := by
        rw [hΓ, hΓt, Matrix.mul_one, Matrix.mul_one]

/-- First gauge block matrix `Γ₁ = [[A₁₁, 0], [A₂₁, I_r]]` and its explicit inverse
`Γ₁⁻¹ = [[A₁₁⁻¹, 0], [-A₂₁ A₁₁⁻¹, I_r]]`. -/
def gamma1 {k r : ℕ} (A11 : Matrix (Fin k) (Fin k) ℝ) (A21 : Matrix (Fin r) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ :=
  Matrix.fromBlocks A11 0 A21 1

def gamma1Inv {k r : ℕ} (A11inv : Matrix (Fin k) (Fin k) ℝ) (A21 : Matrix (Fin r) (Fin k) ℝ) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ :=
  Matrix.fromBlocks A11inv 0 (-(A21 * A11inv)) 1

theorem gamma1_mul_inv {k r : ℕ}
    (A11 A11inv : Matrix (Fin k) (Fin k) ℝ) (A21 : Matrix (Fin r) (Fin k) ℝ)
    (h1 : A11 * A11inv = 1) :
    gamma1 A11 A21 * gamma1Inv A11inv A21 = 1 := by
  simp only [gamma1, gamma1Inv, fromBlocks_multiply, h1, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, neg_zero, add_neg_cancel,
    fromBlocks_one]

theorem gamma1_inv_mul {k r : ℕ}
    (A11 A11inv : Matrix (Fin k) (Fin k) ℝ) (A21 : Matrix (Fin r) (Fin k) ℝ)
    (h2 : A11inv * A11 = 1) :
    gamma1Inv A11inv A21 * gamma1 A11 A21 = 1 := by
  simp only [gamma1, gamma1Inv, fromBlocks_multiply, h2, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_assoc,
    neg_add_cancel, fromBlocks_one]

/-- Exact first-block normalization `Γ₁⁻¹ [A₁₁; A₂₁] = [I_k; 0]`. -/
theorem gamma1_normalizes_A1 {k r : ℕ}
    (A11 A11inv : Matrix (Fin k) (Fin k) ℝ) (A21 : Matrix (Fin r) (Fin k) ℝ)
    (h2 : A11inv * A11 = 1) :
    gamma1Inv A11inv A21 * vstack A11 A21 = vstack (1 : Matrix (Fin k) (Fin k) ℝ) 0 := by
  ext (i | i) j
  · simp only [gamma1Inv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, vstack_inl, vstack_inr, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact congr_fun (congr_fun h2 i) j
  · simp only [gamma1Inv, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, vstack_inl, vstack_inr, Matrix.zero_apply]
    have h1 : ∑ x : Fin k, (-(A21 * A11inv)) i x * A11 x j = -(A21 * (A11inv * A11)) i j := by
      rw [← Matrix.mul_assoc]
      simp [Matrix.mul_apply, Finset.sum_neg_distrib]
    have h2' : ∑ x : Fin r, (1 : Matrix (Fin r) (Fin r) ℝ) i x * A21 x j = A21 i j := by
      simp [Matrix.one_apply]
    rw [h1, h2, Matrix.mul_one, h2', neg_add_cancel]

/-- Second gauge block matrix `Γ₂ = [[I_k, -Ξ], [0, I_r]]` and its explicit inverse
`Γ₂⁻¹ = [[I_k, Ξ], [0, I_r]]`. -/
def gamma2 {k r : ℕ} (Ξ : Matrix (Fin k) (Fin r) ℝ) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ :=
  Matrix.fromBlocks 1 (-Ξ) 0 1

def gamma2Inv {k r : ℕ} (Ξ : Matrix (Fin k) (Fin r) ℝ) :
    Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ :=
  Matrix.fromBlocks 1 Ξ 0 1

theorem gamma2_mul_inv {k r : ℕ} (Ξ : Matrix (Fin k) (Fin r) ℝ) :
    gamma2 Ξ * gamma2Inv Ξ = 1 := by
  simp [gamma2, gamma2Inv, fromBlocks_multiply, fromBlocks_one]

theorem gamma2_inv_mul {k r : ℕ} (Ξ : Matrix (Fin k) (Fin r) ℝ) :
    gamma2Inv Ξ * gamma2 Ξ = 1 := by
  simp [gamma2, gamma2Inv, fromBlocks_multiply, fromBlocks_one]

/-- Exact action of `Γ₂` on `E = [E₁, E₁ Ξ + J L]`: sends it to `[E₁, J L]`. -/
theorem gamma2_action_E {v k a r : ℕ}
    (E1 : Matrix (Fin v) (Fin k) ℝ) (J : Matrix (Fin v) (Fin a) ℝ)
    (Ξ : Matrix (Fin k) (Fin r) ℝ) (L : Matrix (Fin a) (Fin r) ℝ) :
    hstack E1 (E1 * Ξ + J * L) * gamma2 Ξ = hstack E1 (J * L) := by
  ext i (j | j)
  · simp [gamma2, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp only [gamma2, Matrix.mul_apply, Fintype.sum_sum_type, hstack_inl, hstack_inr,
      fromBlocks_apply₁₂, fromBlocks_apply₂₂]
    have h1 : ∑ x : Fin k, E1 i x * (-Ξ) x j = -(E1 * Ξ) i j := by
      simp [Matrix.mul_apply, Finset.sum_neg_distrib]
    have h2 : ∑ x : Fin r, (E1 * Ξ + J * L) i x * (1 : Matrix (Fin r) (Fin r) ℝ) x j =
        (E1 * Ξ) i j + (J * L) i j := by
      simp [Matrix.one_apply]
    rw [h1, h2]
    change -(E1 * Ξ) i j + ((E1 * Ξ) i j + (J * L) i j) = (J * L) i j
    ring

/-- Exact action of `Γ₂⁻¹` on `A = [[I_k, B], [0, D]]`: preserves the first block and shifts `B ↦ B + Ξ D`. -/
theorem gamma2_action_A {k r s : ℕ}
    (Ξ : Matrix (Fin k) (Fin r) ℝ) (B : Matrix (Fin k) (Fin s) ℝ) (D : Matrix (Fin r) (Fin s) ℝ) :
    gamma2Inv Ξ * Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) B 0 D =
    Matrix.fromBlocks 1 (B + Ξ * D) 0 D := by
  simp [gamma2Inv, fromBlocks_multiply]

/-! ## Section 4: Exact Comparison Normal Form, Dimension Counts, 3-Term Germ, and Hadamard Lemma -/

/-- Exact value-feature residual in normalized coordinates:
`[E₁, J L] [[I_k, B], [0, D]] - [E⁰, 0] = [E₁ - E⁰, (E₁ - E⁰) B + E⁰ B + J L D]`. -/
theorem normal_form_M_general {v k a r s : ℕ}
    (E1 E0 : Matrix (Fin v) (Fin k) ℝ) (J : Matrix (Fin v) (Fin a) ℝ)
    (L : Matrix (Fin a) (Fin r) ℝ) (B : Matrix (Fin k) (Fin s) ℝ) (D : Matrix (Fin r) (Fin s) ℝ) :
    hstack E1 (J * L) * Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) B 0 D -
      hstack E0 (0 : Matrix (Fin v) (Fin s) ℝ) =
    hstack (E1 - E0) ((E1 - E0) * B + E0 * B + J * (L * D)) := by
  ext i (j | j)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, hstack_inl, hstack_inr,
      fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.zero_apply, sub_zero]
    have h1 : ∑ x : Fin k, E1 i x * B x j = (E1 * B) i j := rfl
    have h2 : ∑ x : Fin r, (∑ y : Fin a, J i y * L y x) * D x j = (J * L * D) i j := rfl
    rw [h1, h2, Matrix.sub_mul, Matrix.mul_assoc]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring

/-- At `E₁ = E⁰`, multiplying the second block `E⁰ B + J L D` on the left by `R_tok = [E⁰, J]⁻¹`
extracts `[B; L D]` exactly. -/
theorem normal_form_M_at_E0 {v k a r s : ℕ}
    (E0 : Matrix (Fin v) (Fin k) ℝ) (J : Matrix (Fin v) (Fin a) ℝ)
    (Rtok : Matrix (Fin k ⊕ Fin a) (Fin v) ℝ)
    (hRtok : Rtok * hstack E0 J = 1)
    (L : Matrix (Fin a) (Fin r) ℝ) (B : Matrix (Fin k) (Fin s) ℝ) (D : Matrix (Fin r) (Fin s) ℝ) :
    Rtok * (E0 * B + J * (L * D)) = vstack B (L * D) := by
  have hcomb : E0 * B + J * (L * D) = hstack E0 J * vstack B (L * D) := by
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type]
  rw [hcomb, ← Matrix.mul_assoc, hRtok, Matrix.one_mul]

/-- Exact score-feature normal form at `E₁ = E⁰`:
with `L = [L₁; L̄]`, `R_tok [E⁰, J] = I`, `E⁰ᵀ C R_ctr = [I_k, 0]`, `Jᵀ C R_ctr = [[0, 0], [0, I_s]]`,
`R_tok (E Q Eᵀ C - E⁰ Q⁰ E⁰ᵀ C) R_ctr = [[Q₁₁ - Q⁰, X L̄ᵀ], [L Y, L Z L̄ᵀ]]`. -/
theorem normal_form_S_at_E0 {v k s r m : ℕ}
    (E0 : Matrix (Fin v) (Fin k) ℝ)
    (J : Matrix (Fin v) (Fin 1 ⊕ Fin s) ℝ)
    (C : Matrix (Fin v) (Fin m) ℝ)
    (Rtok : Matrix (Fin k ⊕ (Fin 1 ⊕ Fin s)) (Fin v) ℝ)
    (Rctr : Matrix (Fin m) (Fin k ⊕ Fin s) ℝ)
    (hRtok : Rtok * hstack E0 J = 1)
    (hE0C : E0ᵀ * C * Rctr = hstack (1 : Matrix (Fin k) (Fin k) ℝ) 0)
    (hJC : Jᵀ * C * Rctr = Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin k) ℝ) 0 0 1)
    (L1 : Matrix (Fin 1) (Fin r) ℝ) (Lbar : Matrix (Fin s) (Fin r) ℝ)
    (Q11 Q0 : Matrix (Fin k) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin r) ℝ) (Y : Matrix (Fin r) (Fin k) ℝ) (Z : Matrix (Fin r) (Fin r) ℝ) :
    let L : Matrix (Fin 1 ⊕ Fin s) (Fin r) ℝ := vstack L1 Lbar
    let E : Matrix (Fin v) (Fin k ⊕ Fin r) ℝ := hstack E0 (J * L)
    let Q : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := Matrix.fromBlocks Q11 X Y Z
    Rtok * (E * Q * Eᵀ * C - E0 * Q0 * E0ᵀ * C) * Rctr =
      Matrix.fromBlocks (Q11 - Q0) (X * Lbarᵀ) (L * Y) (L * Z * Lbarᵀ) := by
  intro L E Q
  have hRE : Rtok * E = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 L := by
    have hEfac : E = hstack E0 J * Matrix.fromBlocks 1 0 0 L := by
      ext i (j | j)
      · simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      · simp [E, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hEfac, ← Matrix.mul_assoc, hRtok, Matrix.one_mul]
  have hECR : Eᵀ * C * Rctr = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 Lbarᵀ := by
    have hEt : Eᵀ = vstack E0ᵀ (Lᵀ * Jᵀ) := by
      ext (i | i) j
      · simp [E, transpose_apply]
      · simp [E, transpose_apply, Matrix.mul_apply, mul_comm]
    have hEtC : Eᵀ * C * Rctr = vstack (E0ᵀ * C * Rctr) (Lᵀ * (Jᵀ * C * Rctr)) := by
      ext (i | i) j
      · change ((Eᵀ * C) * Rctr) (Sum.inl i) j = ((E0ᵀ * C) * Rctr) i j
        simp only [hEt, Matrix.mul_apply, vstack_inl]
      · change ((Eᵀ * C) * Rctr) (Sum.inr i) j = (Lᵀ * (Jᵀ * C * Rctr)) i j
        have h1 : ((Eᵀ * C) * Rctr) (Sum.inr i) j = ((Lᵀ * Jᵀ) * C * Rctr) i j := by
          simp only [hEt, Matrix.mul_apply, vstack_inr]
        rw [h1]
        simp [Matrix.mul_assoc]
    rw [hEtC, hE0C, hJC]
    have hLt : Lᵀ * Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin k) ℝ) 0 0 1 =
        hstack 0 Lbarᵀ := by
      ext i (j | j)
      · simp [L, Matrix.mul_apply, Fintype.sum_sum_type]
      · simp [L, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hLt]
    ext (i | i) (j | j) <;> simp
  have hRE0 : Rtok * E0 = vstack (1 : Matrix (Fin k) (Fin k) ℝ) 0 := by
    have hE0fac : E0 = hstack E0 J * vstack 1 0 := by
      ext i j
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hE0fac, ← Matrix.mul_assoc, hRtok, Matrix.one_mul]
  have hS1 : Rtok * (E * Q * Eᵀ * C) * Rctr =
      Matrix.fromBlocks Q11 (X * Lbarᵀ) (L * Y) (L * Z * Lbarᵀ) := by
    calc Rtok * (E * Q * Eᵀ * C) * Rctr
        = (Rtok * E) * Q * (Eᵀ * C * Rctr) := by simp [Matrix.mul_assoc]
      _ = Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℝ) 0 0 L *
          Matrix.fromBlocks Q11 X Y Z *
          Matrix.fromBlocks 1 0 0 Lbarᵀ := by rw [hRE, hECR]
      _ = Matrix.fromBlocks Q11 (X * Lbarᵀ) (L * Y) (L * Z * Lbarᵀ) := by
          simp [fromBlocks_multiply, Matrix.mul_assoc]
  have hS0 : Rtok * (E0 * Q0 * E0ᵀ * C) * Rctr =
      Matrix.fromBlocks Q0 (0 : Matrix (Fin k) (Fin s) ℝ) 0 0 := by
    calc Rtok * (E0 * Q0 * E0ᵀ * C) * Rctr
        = (Rtok * E0) * Q0 * (E0ᵀ * C * Rctr) := by simp [Matrix.mul_assoc]
      _ = vstack (1 : Matrix (Fin k) (Fin k) ℝ) 0 * Q0 *
          hstack 1 0 := by rw [hRE0, hE0C]
      _ = Matrix.fromBlocks Q0 0 0 0 := by
          ext (i | i) (j | j) <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [Matrix.mul_sub, Matrix.sub_mul, hS1, hS0]
  ext (i | i) (j | j) <;> simp

/-- Exact 4-term to 3-term germ simplification:
`‖L D‖_F² + ‖L Y‖_F² = ‖L [D | Y]‖_F²`. -/
theorem germ_four_to_three_terms {a r s k : ℕ}
    (L : Matrix (Fin a) (Fin r) ℝ) (D : Matrix (Fin r) (Fin s) ℝ) (Y : Matrix (Fin r) (Fin k) ℝ) :
    frobSq (L * D) + frobSq (L * Y) = frobSq (L * hstack D Y) := by
  simp only [frobSq, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp only [Matrix.mul_apply, hstack_inl, hstack_inr]

/-- Abstract Hadamard bi-Lipschitz elimination with explicit universal constants:
if `‖r‖² ≤ C² ‖x‖²`, then `‖x‖² + ‖g₀ + r‖²` is two-sided comparable to `‖x‖² + ‖g₀‖²`
with constants `1 / (2 (1 + C²))` and `2 (1 + C²)`. -/
theorem hadamard_comparison_bounds {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (g0 r : κ → ℝ) (C : ℝ)
    (hr : ∑ j : κ, (r j) ^ 2 ≤ C ^ 2 * ∑ i : ι, (x i) ^ 2) :
    let X := ∑ i : ι, (x i) ^ 2
    let G := ∑ j : κ, (g0 j) ^ 2
    let F := ∑ i : ι, (x i) ^ 2 + ∑ j : κ, (g0 j + r j) ^ 2
    (1 / (2 * (1 + C ^ 2))) * (X + G) ≤ F ∧ F ≤ (2 * (1 + C ^ 2)) * (X + G) := by
  intro X G F
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ ∑ j : κ, (r j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 < 1 + C ^ 2 := by linarith [sq_nonneg C]
  have hup_sum : ∑ j : κ, (g0 j + r j) ^ 2 ≤ 2 * G + 2 * ∑ j : κ, (r j) ^ 2 := by
    have : ∀ j : κ, (g0 j + r j) ^ 2 ≤ 2 * (g0 j) ^ 2 + 2 * (r j) ^ 2 := fun j => by
      nlinarith [sq_nonneg (g0 j - r j)]
    calc ∑ j : κ, (g0 j + r j) ^ 2
        ≤ ∑ j : κ, (2 * (g0 j) ^ 2 + 2 * (r j) ^ 2) := Finset.sum_le_sum fun j _ => this j
      _ = 2 * G + 2 * ∑ j : κ, (r j) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hlo_sum : G ≤ 2 * (∑ j : κ, (g0 j + r j) ^ 2) + 2 * ∑ j : κ, (r j) ^ 2 := by
    have : ∀ j : κ, (g0 j) ^ 2 ≤ 2 * (g0 j + r j) ^ 2 + 2 * (r j) ^ 2 := fun j => by
      nlinarith [sq_nonneg (g0 j + 2 * r j)]
    calc G ≤ ∑ j : κ, (2 * (g0 j + r j) ^ 2 + 2 * (r j) ^ 2) :=
          Finset.sum_le_sum fun j _ => this j
      _ = 2 * (∑ j : κ, (g0 j + r j) ^ 2) + 2 * ∑ j : κ, (r j) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS : 0 ≤ ∑ j : κ, (g0 j + r j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [one_div, inv_mul_le_iff₀ (by linarith)]
    dsimp only [X, G, F] at hX hG hup_sum hlo_sum ⊢
    nlinarith [sq_nonneg C]
  · dsimp only [X, G, F] at hX hG hup_sum hlo_sum ⊢
    nlinarith [sq_nonneg C]

/-- Exact dimension of the regular quadratic block `u = (E₁ - E⁰, B, Q₁₁ - Q⁰)`. -/
theorem dim_regular_block {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v - 1) :
    v * k + k * (v - 1 - k) + k * k = k * (2 * v - 1) := by
  have h2 : 1 ≤ 2 * v := by omega
  zify [hk, hv, h2]
  ring

/-- Exact total parameter count in the normalized coordinate chart. -/
theorem dim_total_parameter {v k r : ℕ} (hv : 1 ≤ v) (hk : k ≤ v - 1) :
    let e := k + r
    let s := v - 1 - k
    let a := v - k
    k * (2 * v - 1) + (a * r + r * s + k * r + r * k + r * r) + (e * k + k * r + e) =
      v * e + e * e + e * v := by
  intro e s a
  have h1 : k ≤ v := by omega
  have h3 : 1 ≤ 2 * v := by omega
  dsimp [e, s, a]
  zify [hk, h1, hv, h3]
  ring

/-- Universal ceiling dimension identity: regular block + full-rank germ codimension = `2 v (v - 1)`. -/
theorem universal_ceiling_dim {v k : ℕ} (hv : 1 ≤ v) (hk : k ≤ v - 1) :
    k * (2 * v - 1) + (v - k) * (v - 1) + k * (v - 1 - k) + (v - k) * (v - 1 - k) =
      2 * v * (v - 1) := by
  have h1 : k ≤ v := by omega
  have h3 : 1 ≤ 2 * v := by omega
  zify [hk, h1, hv, h3]
  ring

/-! ## Section 5: Submersion Regime (`k ≥ v`) and Exact `T = 2` vs `T ≥ 3` Collision Dichotomy -/

/-- In the wide-teacher regime `k ≥ v`, full row rank of `E⁰` (witnessed by right inverse `R_E`)
and full column rank of `(E⁰)ᵀ C` (witnessed by left inverse `R_Q`) make the linearized feature
map `(δA_top, δQ₁₁) ↦ (E⁰ δA_top, E⁰ δQ₁₁ (E⁰)ᵀ C)` surjective onto `ℝ^{v×(v-1)} × ℝ^{v×(v-1)}`. -/
theorem submersion_right_inverse_k_ge_v {v k m : ℕ}
    (E0 : Matrix (Fin v) (Fin k) ℝ)
    (C : Matrix (Fin v) (Fin m) ℝ)
    (RE : Matrix (Fin k) (Fin v) ℝ)
    (RQ : Matrix (Fin m) (Fin k) ℝ)
    (hRE : E0 * RE = 1)
    (hRQ : RQ * (E0ᵀ * C) = 1)
    (W1 W2 : Matrix (Fin v) (Fin m) ℝ) :
    let dA := RE * W1
    let dQ := RE * W2 * RQ
    E0 * dA = W1 ∧ E0 * dQ * E0ᵀ * C = W2 := by
  constructor
  · calc E0 * (RE * W1) = (E0 * RE) * W1 := by rw [Matrix.mul_assoc]
      _ = W1 := by rw [hRE, Matrix.one_mul]
  · calc E0 * (RE * W2 * RQ) * E0ᵀ * C
        = (E0 * RE) * W2 * (RQ * (E0ᵀ * C)) := by simp [Matrix.mul_assoc]
      _ = W2 := by rw [hRE, hRQ, Matrix.one_mul, Matrix.mul_one]

/-- When `E⁰` has full row rank (`E⁰ R_E = I_v`), the score-difference map
`Q₁₁ ↦ ((E⁰ Q₁₁ (E⁰)ᵀ)_{j,i} - (E⁰ Q₁₁ (E⁰)ᵀ)_{j,j})_{i ≠ j}` is surjective onto every
prescribed off-diagonal table `d : Fin v → Fin v → ℝ`. In particular, at `T = 2` with `c`
unordered colliding value-row pairs (`M_i⁰ = M_j⁰`), the surviving `2 v (v - 1) - 2 c`
feature coordinates form a submersion, giving `λ_{T=2} = v(v - 1) - c` vs `λ_{T≥3} = v(v - 1)`. -/
theorem collision_score_submersion_T2 {v k : ℕ}
    (E0 : Matrix (Fin v) (Fin k) ℝ) (RE : Matrix (Fin k) (Fin v) ℝ)
    (hRE : E0 * RE = 1)
    (d : Fin v → Fin v → ℝ) :
    let H : Matrix (Fin v) (Fin v) ℝ := Matrix.of fun j i => if j = i then 0 else d j i
    let Q11 : Matrix (Fin k) (Fin k) ℝ := RE * H * REᵀ
    ∀ j i : Fin v, i ≠ j →
      (E0 * Q11 * E0ᵀ) j i - (E0 * Q11 * E0ᵀ) j j = d j i := by
  intro H Q11 j i hij
  have hREt : REᵀ * E0ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hRE, Matrix.transpose_one]
  have hH : E0 * Q11 * E0ᵀ = H := by
    calc E0 * (RE * H * REᵀ) * E0ᵀ
        = (E0 * RE) * H * (REᵀ * E0ᵀ) := by simp [Matrix.mul_assoc]
      _ = H := by rw [hRE, hREt, Matrix.one_mul, Matrix.mul_one]
  rw [hH]
  simp only [H, of_apply, ↓reduceIte, sub_zero]
  rw [if_neg hij.symm]

/-! ## Section 6: Explicit Non-Vanishing Witnesses for `h(θ)` and Redundancy of `Sep` for `T ≥ 3` -/

/-- Pairwise centered-logit separation polynomial:
`Sep(E⁰, U⁰) = ∏_{i < j} ‖(E⁰_i - E⁰_j) U⁰ P‖₂²`. -/
noncomputable def sepPoly {v k : ℕ}
    (E0 : Matrix (Fin v) (Fin k) ℝ) (U0 : Matrix (Fin k) (Fin v) ℝ) : ℝ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin v × Fin v => p.1 < p.2),
    ∑ m : Fin v, ((E0 * U0 * centeringProj v) p.1 m - (E0 * U0 * centeringProj v) p.2 m) ^ 2

/-- Explicit witness `E⁰_* ∈ ℝ^{v×k}` for `1 ≤ k ≤ v - 1`:
rows `0..k-1` form `I_k`, and rows `k..v-1` are `(i - k + 2, 0, ..., 0)`. -/
def witnessE_le (v k : ℕ) : Matrix (Fin v) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if i.val < k then (if i.val = j.val then 1 else 0)
    else (if j.val = 0 then ((i.val - k + 2 : ℕ) : ℝ) else 0)

/-- Explicit witness `U⁰_* = [I_k | 0] ∈ ℝ^{k×v}` for `1 ≤ k ≤ v - 1`. -/
def witnessU_le (v k : ℕ) : Matrix (Fin k) (Fin v) ℝ :=
  Matrix.of fun j i => if j.val = i.val then 1 else 0

/-- Key kernel lemma: for `1 ≤ k ≤ v - 1`, `P E⁰_* x = 0` implies `x = 0`. -/
lemma witness_le_PE_injective {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k ≤ v - 1)
    (x : Fin k → ℝ) (hx : centeringProj v *ᵥ (witnessE_le v k *ᵥ x) = 0) :
    x = 0 := by
  set y : Fin v → ℝ := witnessE_le v k *ᵥ x
  set α : ℝ := (∑ i : Fin v, y i) / (v : ℝ)
  have hy_const : ∀ i : Fin v, y i = α := by
    intro i
    have h0 : (centeringProj v *ᵥ y) i = 0 := congr_fun hx i
    have hcalc : (centeringProj v *ᵥ y) i = y i - α := by
      simp only [Matrix.mulVec, dotProduct, centeringProj_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]
      dsimp [α]; ring
    linarith
  have hv_pos : 0 < v := by omega
  have hrow_lt : ∀ j : Fin k, y ⟨j.val, by omega⟩ = x j := by
    intro j
    change ∑ m : Fin k, witnessE_le v k ⟨j.val, by omega⟩ m * x m = x j
    simp only [witnessE_le, of_apply, j.isLt, ↓reduceIte]
    have hite : ∀ m : Fin k, (if j.val = m.val then (1 : ℝ) else 0) * x m =
        if j = m then x m else 0 := by
      intro m; by_cases h : j = m
      · subst h; simp
      · have hne : j.val ≠ m.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    simp_rw [hite]
    simp
  have hrow_k : y ⟨k, by omega⟩ = 2 * x ⟨0, by omega⟩ := by
    change ∑ m : Fin k, witnessE_le v k ⟨k, by omega⟩ m * x m = 2 * x ⟨0, by omega⟩
    simp only [witnessE_le, of_apply, lt_self_iff_false, ↓reduceIte, Nat.sub_self, zero_add]
    have hite : ∀ m : Fin k, (if m.val = 0 then ((2 : ℕ) : ℝ) else 0) * x m =
        if m = ⟨0, by omega⟩ then 2 * x m else 0 := by
      intro m; by_cases h : m = ⟨0, by omega⟩
      · subst h; norm_num
      · have hne : m.val ≠ 0 := fun hv => h (Fin.ext hv)
        simp [h, hne]
    simp_rw [hite]
    simp
  have h0_eq : x ⟨0, by omega⟩ = α := by
    rw [← hrow_lt ⟨0, by omega⟩, hy_const]
  have hk_eq : 2 * x ⟨0, by omega⟩ = α := by
    rw [← hrow_k, hy_const]
  have hα0 : α = 0 := by linarith
  ext j
  change x j = 0
  rw [← hrow_lt j, hy_const, hα0]

/-- For every `v ≥ 2` and `1 ≤ k ≤ v - 1`, `(E⁰_*)ᵀ P E⁰_*` is strictly positive definite,
hence `det ((E⁰_*)ᵀ P E⁰_*) > 0`. -/
theorem witness_le_E_gram_det_pos {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) :
    0 < ((witnessE_le v k)ᵀ * centeringProj v * witnessE_le v k).det := by
  have hv : 0 < v := by omega
  have hP2 := centeringProj_idempotent hv
  have hPt := centeringProj_transpose v
  have hpos : ((witnessE_le v k)ᵀ * centeringProj v * witnessE_le v k).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_mul, hPt, Matrix.mul_assoc]
    · intro x hx
      have hquad : star x ⬝ᵥ (((witnessE_le v k)ᵀ * centeringProj v * witnessE_le v k) *ᵥ x) =
          ∑ i : Fin v, ((centeringProj v *ᵥ (witnessE_le v k *ᵥ x)) i) ^ 2 := by
        have hP2' : (witnessE_le v k)ᵀ * centeringProj v * witnessE_le v k =
            (witnessE_le v k)ᵀ * (centeringProj v * centeringProj v) * witnessE_le v k := by
          rw [hP2]
        rw [hP2', star_trivial]
        have h1 : ((witnessE_le v k)ᵀ * (centeringProj v * centeringProj v) * witnessE_le v k) *ᵥ x =
            (witnessE_le v k)ᵀ *ᵥ (centeringProj v *ᵥ (centeringProj v *ᵥ (witnessE_le v k *ᵥ x))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.dotProduct_mulVec]
        have h2 : (witnessE_le v k *ᵥ x) ᵥ* centeringProj v =
            centeringProj v *ᵥ (witnessE_le v k *ᵥ x) := by
          conv_lhs => rw [← hPt]
          rw [Matrix.vecMul_transpose]
        rw [h2]
        simp only [dotProduct, sq]
      rw [hquad]
      have hne : centeringProj v *ᵥ (witnessE_le v k *ᵥ x) ≠ 0 :=
        fun h0 => hx (witness_le_PE_injective hk1 hkv x h0)
      obtain ⟨i₀, hi₀⟩ : ∃ i, (centeringProj v *ᵥ (witnessE_le v k *ᵥ x)) i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (f := fun i => ((centeringProj v *ᵥ (witnessE_le v k *ᵥ x)) i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
  exact hpos.det_pos

/-- For every `v ≥ 2` and `1 ≤ k ≤ v - 1`, `U⁰_* P (U⁰_*)ᵀ = I_k - (1/v) 1 1ᵀ` is strictly
positive definite, hence `det (U⁰_* P (U⁰_*)ᵀ) > 0`. -/
theorem witness_le_U_gram_det_pos {v k : ℕ} (hv : 1 ≤ v) (hkv : k ≤ v - 1) :
    0 < (witnessU_le v k * centeringProj v * (witnessU_le v k)ᵀ).det := by
  have hv0 : 0 < v := by omega
  have hP2 := centeringProj_idempotent hv0
  have hPt := centeringProj_transpose v
  have hpos : (witnessU_le v k * centeringProj v * (witnessU_le v k)ᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_mul, hPt, Matrix.mul_assoc]
    · intro x hx
      have hquad : star x ⬝ᵥ ((witnessU_le v k * centeringProj v * (witnessU_le v k)ᵀ) *ᵥ x) =
          ∑ i : Fin v, ((centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x)) i) ^ 2 := by
        have hP2' : witnessU_le v k * centeringProj v * (witnessU_le v k)ᵀ =
            witnessU_le v k * (centeringProj v * centeringProj v) * (witnessU_le v k)ᵀ := by
          rw [hP2]
        rw [hP2', star_trivial]
        have h1 : (witnessU_le v k * (centeringProj v * centeringProj v) * (witnessU_le v k)ᵀ) *ᵥ x =
            witnessU_le v k *ᵥ (centeringProj v *ᵥ (centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
        have h2 : x ᵥ* witnessU_le v k = (witnessU_le v k)ᵀ *ᵥ x := by
          rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        have h3 : ((witnessU_le v k)ᵀ *ᵥ x) ᵥ* centeringProj v =
            centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x) := by
          conv_lhs => rw [← hPt]
          rw [Matrix.vecMul_transpose]
        rw [h2, h3]
        simp only [dotProduct, sq]
      rw [hquad]
      have hne : centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x) ≠ 0 := by
        intro h0
        set y := (witnessU_le v k)ᵀ *ᵥ x
        set α := (∑ i : Fin v, y i) / (v : ℝ)
        have hy_const : ∀ i : Fin v, y i = α := by
          intro i
          have hi0 : (centeringProj v *ᵥ y) i = 0 := congr_fun h0 i
          have hcalc : (centeringProj v *ᵥ y) i = y i - α := by
            simp only [Matrix.mulVec, dotProduct, centeringProj_apply, sub_mul,
              Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
              Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
            dsimp [α]; ring
          linarith
        -- Coordinate k (which exists since k ≤ v - 1) has y k = 0, forcing α = 0
        have hyk : y ⟨k, by omega⟩ = 0 := by
          change ∑ j : Fin k, witnessU_le v k j ⟨k, by omega⟩ * x j = 0
          apply Finset.sum_eq_zero
          intro j _
          simp only [witnessU_le, of_apply, if_neg (Nat.ne_of_lt j.isLt), zero_mul]
        have hα0 : α = 0 := by rw [← hy_const ⟨k, by omega⟩, hyk]
        apply hx
        ext j
        change x j = 0
        have hyj : y ⟨j.val, by omega⟩ = x j := by
          change ∑ m : Fin k, witnessU_le v k m ⟨j.val, by omega⟩ * x m = x j
          simp only [witnessU_le, of_apply]
          have hite : ∀ m : Fin k, (if m.val = j.val then (1 : ℝ) else 0) * x m =
              if m = j then x m else 0 := by
            intro m; by_cases h : m = j
            · subst h; simp
            · have hne : m.val ≠ j.val := fun hv => h (Fin.ext hv)
              simp [h, hne]
          simp_rw [hite]; simp
        rw [← hyj, hy_const, hα0]
      obtain ⟨i₀, hi₀⟩ : ∃ i, (centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x)) i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum
          (f := fun i => ((centeringProj v *ᵥ ((witnessU_le v k)ᵀ *ᵥ x)) i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
  exact hpos.det_pos

/-- For every `v ≥ 2` and `1 ≤ k ≤ v - 1`, all `v` rows of `E⁰_* U⁰_* P` are pairwise distinct,
hence `Sep(E⁰_*, U⁰_*) > 0`. -/
theorem witness_le_sep_pos {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) :
    0 < sepPoly (witnessE_le v k) (witnessU_le v k) := by
  have hU_inj : ∀ r : Fin k → ℝ,
      (∀ m : Fin v, ((Matrix.of (fun _ : Fin 1 => r)) * witnessU_le v k * centeringProj v) 0 m = 0) →
      r = 0 := by
    intro r hr
    set z : Fin v → ℝ := (witnessU_le v k)ᵀ *ᵥ r
    have hz : centeringProj v *ᵥ z = 0 := by
      ext m
      have hm := hr m
      have hPt := centeringProj_transpose v
      have heq : ((Matrix.of (fun _ : Fin 1 => r)) * witnessU_le v k * centeringProj v) 0 m =
          (centeringProj v *ᵥ z) m := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, z, of_apply, transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro j _
        have hmj : centeringProj v m a = centeringProj v a m := by
          have := congr_fun (congr_fun hPt a) m
          simpa [transpose_apply] using this
        rw [hmj]; ring
      rw [← heq]; exact hm
    have hv : 0 < v := by omega
    set α := (∑ i : Fin v, z i) / (v : ℝ)
    have hz_const : ∀ i : Fin v, z i = α := by
      intro i
      have hi0 : (centeringProj v *ᵥ z) i = 0 := congr_fun hz i
      have hcalc : (centeringProj v *ᵥ z) i = z i - α := by
        simp only [Matrix.mulVec, dotProduct, centeringProj_apply, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        dsimp [α]; ring
      linarith
    have hzk : z ⟨k, by omega⟩ = 0 := by
      change ∑ j : Fin k, witnessU_le v k j ⟨k, by omega⟩ * r j = 0
      apply Finset.sum_eq_zero; intro j _
      simp only [witnessU_le, of_apply, if_neg (Nat.ne_of_lt j.isLt), zero_mul]
    have hα0 : α = 0 := by rw [← hz_const ⟨k, by omega⟩, hzk]
    ext j
    change r j = 0
    have hzj : z ⟨j.val, by omega⟩ = r j := by
      change ∑ m : Fin k, witnessU_le v k m ⟨j.val, by omega⟩ * r m = r j
      simp only [witnessU_le, of_apply]
      have hite : ∀ m : Fin k, (if m.val = j.val then (1 : ℝ) else 0) * r m =
          if m = j then r m else 0 := by
        intro m; by_cases h : m = j
        · subst h; simp
        · have hne : m.val ≠ j.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      simp_rw [hite]; simp
    rw [← hzj, hz_const, hα0]
  unfold sepPoly
  apply Finset.prod_pos
  intro ⟨i, j⟩ hp
  have hij : i < j := (Finset.mem_filter.mp hp).2
  have hrow_ne : ∃ c : Fin k, witnessE_le v k i c ≠ witnessE_le v k j c := by
    by_cases hi : i.val < k
    · by_cases hj : j.val < k
      · refine ⟨⟨i.val, hi⟩, ?_⟩
        simp only [witnessE_le, of_apply, hi, hj, ↓reduceIte]
        have hne : j.val ≠ i.val := Nat.ne_of_gt hij
        rw [if_neg hne]
        norm_num
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [witnessE_le, of_apply, hi, hj, ↓reduceIte]
        have hge2 : (2 : ℝ) ≤ ((j.val - k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j.val - k + 2 by omega)
        split_ifs <;> linarith
    · have hj : ¬ j.val < k := by omega
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [witnessE_le, of_apply, hi, hj, ↓reduceIte]
      have hne : i.val - k + 2 ≠ j.val - k + 2 := by omega
      exact_mod_cast hne
  have hdiff_ne : ∃ m : Fin v,
      (witnessE_le v k * witnessU_le v k * centeringProj v) i m ≠
      (witnessE_le v k * witnessU_le v k * centeringProj v) j m := by
    by_contra hall
    push Not at hall
    have hr0 := hU_inj (fun c => witnessE_le v k i c - witnessE_le v k j c) (fun m => by
      have hm := sub_eq_zero.mpr (hall m)
      have hlin : (Matrix.of (fun _ : Fin 1 => fun c => witnessE_le v k i c - witnessE_le v k j c) *
          witnessU_le v k * centeringProj v) 0 m =
          (witnessE_le v k * witnessU_le v k * centeringProj v) i m -
          (witnessE_le v k * witnessU_le v k * centeringProj v) j m := by
        simp only [Matrix.mul_apply, of_apply, sub_mul, Finset.sum_sub_distrib]
      rw [hlin]; exact hm)
    rcases hrow_ne with ⟨c, hc⟩
    have := congr_fun hr0 c
    exact hc (sub_eq_zero.mp this)
  rcases hdiff_ne with ⟨m₀, hm₀⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hm₀))
    (Finset.single_le_sum
      (f := fun m => ((witnessE_le v k * witnessU_le v k * centeringProj v) i m -
        (witnessE_le v k * witnessU_le v k * centeringProj v) j m) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m₀))

/-- Full non-vanishing of `h(θ)` in the regime `1 ≤ k ≤ v - 1` (all `v ≥ 2`). -/
theorem witness_le_h_pos {v k : ℕ} (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) :
    0 < sepPoly (witnessE_le v k) (witnessU_le v k) *
        ((witnessE_le v k)ᵀ * centeringProj v * witnessE_le v k).det *
        (witnessU_le v k * centeringProj v * (witnessU_le v k)ᵀ).det :=
  mul_pos (mul_pos (witness_le_sep_pos hk1 hkv) (witness_le_E_gram_det_pos hk1 hkv))
    (witness_le_U_gram_det_pos (by omega) hkv)

/-- Explicit witnesses for the wide-teacher regime `k ≥ v`:
`E⁰_* = [I_v | 0]` and `(U⁰_*)_{i, m} = i` if `m = 0` else `0`. -/
def witnessE_ge (v k : ℕ) : Matrix (Fin v) (Fin k) ℝ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

def witnessU_ge (v k : ℕ) : Matrix (Fin k) (Fin v) ℝ :=
  Matrix.of fun i m => if m.val = 0 then (i.val : ℝ) else 0

/-- Full non-vanishing of `h(θ)` in the regime `k ≥ v` (all `v ≥ 2`). -/
theorem witness_ge_h_pos {v k : ℕ} (hv : 2 ≤ v) (hvk : v ≤ k) :
    0 < sepPoly (witnessE_ge v k) (witnessU_ge v k) *
        (witnessE_ge v k * (witnessE_ge v k)ᵀ).det := by
  have hEEt : witnessE_ge v k * (witnessE_ge v k)ᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, witnessE_ge, transpose_apply, of_apply, Matrix.one_apply]
    have hterm : ∀ x : Fin k, (if i.val = x.val then (1 : ℝ) else 0) *
        (if j.val = x.val then (1 : ℝ) else 0) =
        if x = ⟨i.val, by omega⟩ then (if i = j then 1 else 0) else 0 := by
      intro x
      by_cases hx : x = ⟨i.val, by omega⟩
      · subst hx
        by_cases hij : i = j
        · subst hij; simp
        · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
          simp [hij, hne]
      · have hne : i.val ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [hx, hne]
    simp_rw [hterm]
    simp
  rw [hEEt, Matrix.det_one, mul_one]
  unfold sepPoly
  apply Finset.prod_pos
  intro ⟨i, j⟩ hp
  have hij : i < j := (Finset.mem_filter.mp hp).2
  have hEU : ∀ r m : Fin v, (witnessE_ge v k * witnessU_ge v k) r m =
      if m.val = 0 then (r.val : ℝ) else 0 := by
    intro r m
    simp only [Matrix.mul_apply, witnessE_ge, witnessU_ge, of_apply]
    have hterm : ∀ x : Fin k, (if r.val = x.val then (1 : ℝ) else 0) *
        (if m.val = 0 then (x.val : ℝ) else 0) =
        if x = ⟨r.val, by omega⟩ then (if m.val = 0 then (r.val : ℝ) else 0) else 0 := by
      intro x
      by_cases hx : x = ⟨r.val, by omega⟩
      · subst hx; simp
      · have hne : r.val ≠ x.val := fun h => hx (Fin.ext h.symm)
        simp [hx, hne]
    simp_rw [hterm]; simp
  let m0 : Fin v := ⟨0, by omega⟩
  have hval : ∀ r : Fin v, (witnessE_ge v k * witnessU_ge v k * centeringProj v) r m0 =
      (r.val : ℝ) * (1 - 1 / (v : ℝ)) := by
    intro r
    simp only [Matrix.mul_apply, hEU, centeringProj_apply]
    have hterm : ∀ x : Fin v, (if x.val = 0 then (r.val : ℝ) else 0) *
        ((if x = m0 then (1 : ℝ) else 0) - 1 / (v : ℝ)) =
        if x = m0 then (r.val : ℝ) * (1 - 1 / (v : ℝ)) else 0 := by
      intro x
      by_cases hx : x = m0
      · subst hx; simp [m0]
      · have hne : x.val ≠ 0 := fun h => hx (Fin.ext h)
        simp [hx, hne]
    simp_rw [hterm]; simp
  have hne : (witnessE_ge v k * witnessU_ge v k * centeringProj v) i m0 ≠
      (witnessE_ge v k * witnessU_ge v k * centeringProj v) j m0 := by
    rw [hval i, hval j]
    intro heq
    have h1 : (1 : ℝ) - 1 / (v : ℝ) ≠ 0 := by
      have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have hdiv : 1 / (v : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hij_r : (i.val : ℝ) = (j.val : ℝ) := mul_right_cancel₀ h1 heq
    have hij_n : i.val = j.val := by exact_mod_cast hij_r
    exact Nat.ne_of_lt hij hij_n
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    (Finset.single_le_sum
      (f := fun m => ((witnessE_ge v k * witnessU_ge v k * centeringProj v) i m -
        (witnessE_ge v k * witnessU_ge v k * centeringProj v) j m) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ m0))

/-- Redundancy of `Sep(θ)` for `T ≥ 3` when `1 ≤ k ≤ v - 1`:
if `det ((E⁰)ᵀ P E⁰) ≠ 0` and `det (U⁰ P (U⁰)ᵀ) ≠ 0`, then `P E⁰ U⁰ P ≠ 0`, so `M⁰ = E⁰ U⁰ P`
automatically has at least two distinct rows. -/
theorem nonconst_from_rank_conditions {v k : ℕ} (hv : 0 < v) (hk : 0 < k)
    (E0 : Matrix (Fin v) (Fin k) ℝ) (U0 : Matrix (Fin k) (Fin v) ℝ)
    (hE : ((E0ᵀ * centeringProj v * E0).det) ≠ 0)
    (hU : ((U0 * centeringProj v * U0ᵀ).det) ≠ 0) :
    ∃ i j : Fin v, ∃ m : Fin v,
      (E0 * U0 * centeringProj v) i m ≠ (E0 * U0 * centeringProj v) j m := by
  have hP2 := centeringProj_idempotent hv
  have hPEUP_ne : centeringProj v * E0 * U0 * centeringProj v ≠ 0 := by
    intro h0
    have hdet0 : ((E0ᵀ * centeringProj v * E0) * (U0 * centeringProj v * U0ᵀ)).det = 0 := by
      have hprod : (E0ᵀ * centeringProj v * E0) * (U0 * centeringProj v * U0ᵀ) = 0 := by
        calc (E0ᵀ * centeringProj v * E0) * (U0 * centeringProj v * U0ᵀ)
            = E0ᵀ * (centeringProj v * E0 * U0 * centeringProj v) * U0ᵀ := by
              simp [Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      rw [hprod, Matrix.det_zero]
    rw [Matrix.det_mul] at hdet0
    exact mul_ne_zero hE hU hdet0
  have hex : ∃ i m : Fin v, (centeringProj v * E0 * U0 * centeringProj v) i m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPEUP_ne (by ext i m; exact hall i m)
  rcases hex with ⟨i, m, him⟩
  have hrow_ne : ∃ j : Fin v,
      (E0 * U0 * centeringProj v) i m ≠ (E0 * U0 * centeringProj v) j m := by
    by_contra hall; push Not at hall
    set c := (E0 * U0 * centeringProj v) i m
    have hcalc : (centeringProj v * E0 * U0 * centeringProj v) i m = 0 := by
      have hassoc : (centeringProj v * E0 * U0 * centeringProj v) i m =
          (centeringProj v * (E0 * U0 * centeringProj v)) i m := by
        simp [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      have hcongr : ∑ x : Fin v, centeringProj v i x * (E0 * U0 * centeringProj v) x m =
          (∑ x : Fin v, centeringProj v i x) * c := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [(hall x).symm]
      rw [hcongr, centeringProj_mul_ones hv i, zero_mul]
    exact him hcalc
  rcases hrow_ne with ⟨j, hj⟩
  exact ⟨i, j, m, hj⟩

/-! ## Section 7: Rank-1 Matrix Determinant Lemma & Exact `(2, T, 2, 1)` Sublevel Volume -/

/-- Matrix Determinant Lemma for `I + a bᵀ` over `ℝ` (proved by `Finset` induction with zero
division): `det (I + a bᵀ) = 1 + ∑_i a_i b_i`. -/
theorem det_one_add_vecMulVec {r : ℕ} (a b : Fin r → ℝ) :
    ((1 : Matrix (Fin r) (Fin r) ℝ) + Matrix.vecMulVec a b).det =
      1 + ∑ i : Fin r, a i * b i := by
  let M : Finset (Fin r) → Matrix (Fin r) (Fin r) ℝ :=
    fun S => Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) + (if i ∈ S then a i * b j else 0)
  have hM : ∀ S : Finset (Fin r), (M S).det = 1 + ∑ i ∈ S, a i * b i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : M ∅ = 1 := by ext i j; simp [M, Matrix.one_apply]
      rw [h1, Matrix.det_one, Finset.sum_empty, add_zero]
    | @insert j S hj ih =>
      have hupd : M (insert j S) =
          (M S).updateRow j ((M S j) + (fun col => a j * b col)) := by
        ext i col
        by_cases hij : i = j
        · subst hij; simp [M, hj, Pi.add_apply]
        · simp [M, hij, Finset.mem_insert]
      rw [hupd, Matrix.det_updateRow_add]
      have hbase : (M S).updateRow j (M S j) = M S := Matrix.updateRow_eq_self (M S) j
      rw [hbase, ih, Finset.sum_insert hj]
      -- Compute det ((M S).updateRow j (a_j • b)) = a_j * b_j
      have hsmul : (M S).updateRow j (fun col => a j * b col) =
          (M S).updateRow j (a j • b) := rfl
      rw [hsmul, Matrix.det_updateRow_smul]
      -- Eliminate a_i * b from every row i ∈ S using row j = b
      have hclear : ∀ T : Finset (Fin r), j ∉ T →
          ((M T).updateRow j b).det = ((1 : Matrix (Fin r) (Fin r) ℝ).updateRow j b).det := by
        intro T hjt
        induction T using Finset.induction_on with
        | empty =>
          have h1 : M ∅ = 1 := by ext i col; simp [M, Matrix.one_apply]
          rw [h1]
        | @insert i T' hi ihT =>
          have hij : i ≠ j := fun h => hjt (h ▸ Finset.mem_insert_self i T')
          have hjT' : j ∉ T' := fun h => hjt (Finset.mem_insert_of_mem h)
          have hstep : (M (insert i T')).updateRow j b =
              ((M T').updateRow j b).updateRow i
                (((M T').updateRow j b) i + a i • ((M T').updateRow j b) j) := by
            ext r' col
            by_cases hri : r' = i
            · subst hri
              simp [M, hij, hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            · by_cases hrj : r' = j
              · subst hrj; simp [Matrix.updateRow_ne hij.symm]
              · simp [M, hri, hrj, Finset.mem_insert]
          rw [hstep, Matrix.det_updateRow_add_smul_self _ hij, ihT hjT']
      rw [hclear S hj]
      -- det (1.updateRow j b) = b j by direct Leibniz expansion
      have hdet_one_upd : ((1 : Matrix (Fin r) (Fin r) ℝ).updateRow j b).det = b j := by
        rw [Matrix.det_apply]
        have hzero : ∀ σ : Equiv.Perm (Fin r), σ ≠ 1 →
            Equiv.Perm.sign σ • ∏ i : Fin r,
              ((1 : Matrix (Fin r) (Fin r) ℝ).updateRow j b) (σ i) i = 0 := by
          intro σ hσ
          have hex : ∃ x : Fin r, σ x ≠ j ∧ σ x ≠ x := by
            have hne : ∃ y : Fin r, σ y ≠ y := by
              by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
            rcases hne with ⟨y, hy⟩
            by_cases hyj : σ y = j
            · have hjj_ne : σ j ≠ j := by
                intro hjj
                have hy_eq_j : y = j := σ.injective (hyj.trans hjj.symm)
                exact hy (hyj.trans hy_eq_j.symm)
              exact ⟨j, hjj_ne, hjj_ne⟩
            · exact ⟨y, hyj, hy⟩
          rcases hex with ⟨i, hσij, hσi⟩
          have hprod0 : ∏ x : Fin r,
              ((1 : Matrix (Fin r) (Fin r) ℝ).updateRow j b) (σ x) x = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            simp [Matrix.updateRow_ne hσij, hσi]
          rw [hprod0, smul_zero]
        rw [Finset.sum_eq_single 1 (fun σ _ hσ => hzero σ hσ) (fun h => absurd (Finset.mem_univ 1) h)]
        simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j,
            ((1 : Matrix (Fin r) (Fin r) ℝ).updateRow j b) i i = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          simp [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, mul_one]
        simp
      rw [hdet_one_upd]
      ring
  have hfull : M Finset.univ = (1 : Matrix (Fin r) (Fin r) ℝ) + Matrix.vecMulVec a b := by
    ext i j; simp [M, Matrix.one_apply, Matrix.vecMulVec]
  rw [← hfull, hM Finset.univ]

/-- Exact Rank-1 Matrix Determinant Lemma for `diag(d) + u uᵀ`:
`det (diag(d) + u uᵀ) = (∏_i d_i) (1 + ∑_i u_i² / d_i)` for every `d` with `∀ i, d_i ≠ 0`. -/
theorem matrix_det_lemma_diag {r : ℕ} (d u : Fin r → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d + Matrix.vecMulVec u u).det =
      (∏ i : Fin r, d i) * (1 + ∑ i : Fin r, (u i) ^ 2 / d i) := by
  have hfac : Matrix.diagonal d + Matrix.vecMulVec u u =
      Matrix.diagonal d * ((1 : Matrix (Fin r) (Fin r) ℝ) +
        Matrix.vecMulVec (fun i => u i / d i) u) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.vecMulVec_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
      have hdiv : d i * (u i / d i * u i) = u i * u i := by
        rw [← mul_assoc, mul_div_cancel₀ _ (hd i)]
      linarith
    · simp only [Matrix.diagonal_apply_ne _ hij, if_neg hij, zero_add]
      rw [← mul_assoc, mul_div_cancel₀ _ (hd i)]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, det_one_add_vecMulVec]
  congr 1; congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-- Exact sublevel volume for the smallest open instance `(v, T, e, k) = (2, T, 2, 1)`:
`4 ∫_0^1 min(1, √t / x) dx = 2 √t log(1/t) + 4 √t` for every `0 < t ≤ 1`. -/
theorem smallest_instance_exact_volume (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    4 * ((∫ _x in (0 : ℝ)..Real.sqrt t, (1 : ℝ)) +
         (∫ x in Real.sqrt t..1, Real.sqrt t / x)) =
      2 * Real.sqrt t * Real.log (1 / t) + 4 * Real.sqrt t := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hs_le : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
  have h1 : ∫ _x in (0 : ℝ)..Real.sqrt t, (1 : ℝ) = Real.sqrt t := by
    simp
  have h2 : ∫ x in Real.sqrt t..1, Real.sqrt t / x =
      Real.sqrt t * (Real.log 1 - Real.log (Real.sqrt t)) := by
    have hdiv : (fun x : ℝ => Real.sqrt t / x) = fun x => Real.sqrt t * x⁻¹ := by
      ext x; rw [div_eq_mul_inv]
    rw [hdiv, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hs_pos (by norm_num : (0 : ℝ) < 1),
      Real.log_div one_ne_zero (ne_of_gt hs_pos)]
  rw [h1, h2, Real.log_one, Real.log_sqrt (le_of_lt ht0), Real.log_div one_ne_zero (ne_of_gt ht0),
    Real.log_one]
  ring

/-- Exact codimension-1 (`k = v - 1`, all `v ≥ 2`, `r = k`) radial volume integral:
`∫_0^{√t} ρ^{k - 1} dρ + t^{k/2} ∫_{√t}^1 ρ^{-1} dρ = (1/2) t^{k/2} log(1/t) + (1/k) t^{k/2}`,
yielding `(λ_G, m_G) = (k/2, 2)` and `(Λ, M) = (v(v - 1), 2)`. -/
theorem codim1_radial_integral_eq {k : ℕ} (hk : 1 ≤ k) (t : ℝ) (ht0 : 0 < t) :
    (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (k - 1)) +
      (Real.sqrt t) ^ k * (∫ ρ in Real.sqrt t..1, ρ⁻¹) =
    (1 / 2 : ℝ) * (Real.sqrt t) ^ k * Real.log (1 / t) +
      (1 / (k : ℝ)) * (Real.sqrt t) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hpow : (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (k - 1)) = (Real.sqrt t) ^ k / (k : ℝ) := by
    rw [integral_pow]
    have hk1 : k - 1 + 1 = k := by omega
    have hk1r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
    rw [hk1, hk1r, zero_pow (by omega), sub_zero]
  rw [hpow, integral_inv_of_pos hs_pos (by norm_num : (0 : ℝ) < 1),
    Real.log_div one_ne_zero (ne_of_gt hs_pos), Real.log_one,
    Real.log_sqrt (le_of_lt ht0), Real.log_div one_ne_zero (ne_of_gt ht0), Real.log_one]
  ring

/-- Exact codimension-1 (`k = v - 1`, `1 ≤ r < k`) radial volume integral:
`∫_0^{√t} ρ^{r - 1} dρ + t^{k/2} ∫_{√t}^1 ρ^{r - k - 1} dρ = (k / (r (k - r))) t^{r/2} - (1 / (k - r)) t^{k/2}`,
yielding `(λ_G, m_G) = (r/2, 1)` and `(Λ, M) = (((v - 1)(2v - 1) + r)/2, 1)`. -/
theorem codim1_radial_integral_lt {r k : ℕ} (hr : 1 ≤ r) (hrk : r < k) (t : ℝ) (ht0 : 0 < t) :
    (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (r - 1)) +
      (Real.sqrt t) ^ k * (∫ ρ in Real.sqrt t..1, ρ ^ (((r : ℝ) - (k : ℝ)) - 1)) =
    ((k : ℝ) / ((r : ℝ) * ((k : ℝ) - (r : ℝ)))) * (Real.sqrt t) ^ r -
      (1 / ((k : ℝ) - (r : ℝ))) * (Real.sqrt t) ^ k := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hkr_pos : (0 : ℝ) < (k : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hrk
    linarith
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have h1 : (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (r - 1)) = (Real.sqrt t) ^ r / (r : ℝ) := by
    rw [integral_pow]
    have hr1 : r - 1 + 1 = r := by omega
    have hr1r : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr, Nat.cast_one]; ring
    rw [hr1, hr1r, zero_pow (by omega), sub_zero]
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (Real.sqrt t) 1 := by
    intro hmem
    rcases Set.mem_uIcc.mp hmem with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h2 : ∫ ρ in Real.sqrt t..1, ρ ^ (((r : ℝ) - (k : ℝ)) - 1) =
      (1 - (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ))) / ((r : ℝ) - (k : ℝ)) := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩), sub_add_cancel, Real.one_rpow]
  have hcomb : (Real.sqrt t) ^ k * (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ)) = (Real.sqrt t) ^ r := by
    rw [← Real.rpow_natCast (Real.sqrt t) k, ← Real.rpow_add hs_pos,
      add_sub_cancel, Real.rpow_natCast]
  rw [h1, h2]
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hkr_ne : (k : ℝ) - (r : ℝ) ≠ 0 := ne_of_gt hkr_pos
  have hrk_ne : (r : ℝ) - (k : ℝ) ≠ 0 := by linarith
  have hmul : (Real.sqrt t) ^ k * ((1 - (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ))) / ((r : ℝ) - (k : ℝ))) =
      ((Real.sqrt t) ^ r - (Real.sqrt t) ^ k) / ((k : ℝ) - (r : ℝ)) := by
    rw [mul_div_assoc', mul_sub, mul_one, hcomb]
    field_simp [hkr_ne, hrk_ne]
    ring
  rw [hmul]
  field_simp [hr_ne, hkr_ne]
  ring

/-- Exact codimension-1 (`k = v - 1`, `r > k`) radial volume integral:
`∫_0^{√t} ρ^{r - 1} dρ + t^{k/2} ∫_{√t}^1 ρ^{r - k - 1} dρ = (1 / (r - k)) t^{k/2} - (k / (r (r - k))) t^{r/2}`,
yielding `(λ_G, m_G) = (k/2, 1)` and exact saturation `(Λ, M) = (v(v - 1), 1)`. -/
theorem codim1_radial_integral_gt {r k : ℕ} (hk : 1 ≤ k) (hkr : k < r) (t : ℝ) (ht0 : 0 < t) :
    (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (r - 1)) +
      (Real.sqrt t) ^ k * (∫ ρ in Real.sqrt t..1, ρ ^ (((r : ℝ) - (k : ℝ)) - 1)) =
    (1 / ((r : ℝ) - (k : ℝ))) * (Real.sqrt t) ^ k -
      ((k : ℝ) / ((r : ℝ) * ((r : ℝ) - (k : ℝ)))) * (Real.sqrt t) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrk_pos : (0 : ℝ) < (r : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (r : ℝ) := by exact_mod_cast hkr
    linarith
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have h1 : (∫ ρ in (0 : ℝ)..Real.sqrt t, ρ ^ (r - 1)) = (Real.sqrt t) ^ r / (r : ℝ) := by
    rw [integral_pow]
    have hr1 : r - 1 + 1 = r := by omega
    have hr1_le : 1 ≤ r := by omega
    have hr1r : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by rw [Nat.cast_sub hr1_le, Nat.cast_one]; ring
    rw [hr1, hr1r, zero_pow (by omega), sub_zero]
  have h2 : ∫ ρ in Real.sqrt t..1, ρ ^ (((r : ℝ) - (k : ℝ)) - 1) =
      (1 - (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ))) / ((r : ℝ) - (k : ℝ)) := by
    rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
  have hcomb : (Real.sqrt t) ^ k * (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ)) = (Real.sqrt t) ^ r := by
    rw [← Real.rpow_natCast (Real.sqrt t) k, ← Real.rpow_add hs_pos,
      add_sub_cancel, Real.rpow_natCast]
  rw [h1, h2]
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hrk_ne : (r : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hrk_pos
  have hmul : (Real.sqrt t) ^ k * ((1 - (Real.sqrt t) ^ ((r : ℝ) - (k : ℝ))) / ((r : ℝ) - (k : ℝ))) =
      ((Real.sqrt t) ^ k - (Real.sqrt t) ^ r) / ((r : ℝ) - (k : ℝ)) := by
    rw [mul_div_assoc', mul_sub, mul_one, hcomb]
  rw [hmul]
  field_simp [hr_ne, hrk_ne]
  ring

/-! ## Section 8: Exact Sublevel-Volume Uniqueness and Regular-Block Shift Lemma -/

/-- Uniqueness of the local pair `(λ, m)` from two-sided asymptotic sublevel-volume comparability:
if `t^{λ₁} (log(1/t))^{m₁ - 1}` and `t^{λ₂} (log(1/t))^{m₂ - 1}` are bounded by constant multiples
of each other on `(0, t₀]`, then `λ₁ = λ₂` and `m₁ = m₂`. -/
theorem asymp_pair_unique {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (t₀ c₁ c₂ : ℝ) (ht₀ : 0 < t₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h12 : ∀ t, 0 < t → t ≤ t₀ →
      t ^ lam₁ * (Real.log (1 / t)) ^ m₁ ≤ c₂ * (t ^ lam₂ * (Real.log (1 / t)) ^ m₂))
    (h21 : ∀ t, 0 < t → t ≤ t₀ →
      t ^ lam₂ * (Real.log (1 / t)) ^ m₂ ≤ c₁ * (t ^ lam₁ * (Real.log (1 / t)) ^ m₁)) :
    lam₁ = lam₂ ∧ m₁ = m₂ := by
  -- Evaluate at t = exp(-u) for large u > 0: exp((λ₂ - λ₁) u) * u^{m₁} ≤ c₂ u^{m₂}
  have hbound : ∀ (a b : ℝ) (p q : ℕ) (C : ℝ), 0 < C →
      (∀ t, 0 < t → t ≤ t₀ → t ^ a * (Real.log (1 / t)) ^ p ≤ C * (t ^ b * (Real.log (1 / t)) ^ q)) →
      b ≤ a := by
    intro a b p q C hC hle
    by_contra hlt
    push Not at hlt
    set δ := b - a
    have hδ : 0 < δ := sub_pos.mpr hlt
    -- For u ≥ max(1, -log t₀) large enough, exp(δ u) > C * u^q
    have hlim : Filter.Tendsto (fun u : ℝ => u ^ q / Real.exp (δ * u)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => y ^ q * Real.exp (-y)) Filter.atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero q
      have h2 := h1.comp (Filter.tendsto_id.const_mul_atTop hδ)
      have h3 := h2.const_mul (1 / δ ^ q)
      rw [mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u _
      simp only [Function.comp_apply, id_eq, mul_pow, Real.exp_neg, one_div]
      field_simp [ne_of_gt (pow_pos hδ q)]
    have hev := (tendsto_order.mp hlim).2 (1 / (2 * C)) (by positivity)
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨U₀, hU₀⟩
    set u := max (max U₀ 1) (Real.log (1 / t₀) + 1)
    have hu1 : 1 ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
    have hu0 : 0 < u := by linarith
    have huU : U₀ ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht_le : Real.exp (-u) ≤ t₀ := by
      have hlog : Real.log (1 / t₀) ≤ u := by linarith [le_max_right (max U₀ 1) (Real.log (1 / t₀) + 1)]
      have hexp : 1 / t₀ ≤ Real.exp u := by
        calc 1 / t₀ = Real.exp (Real.log (1 / t₀)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp u := Real.exp_le_exp.mpr hlog
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos u)).mpr (by
        have := (div_le_iff₀ ht₀).mp hexp; linarith)
    have hspec := hle (Real.exp (-u)) (Real.exp_pos (-u)) ht_le
    have hlog_eq : Real.log (1 / Real.exp (-u)) = u := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_eq, ← Real.exp_mul, ← Real.exp_mul] at hspec
    have hup_pow : 1 ≤ u ^ p := one_le_pow₀ hu1
    have hlt_exp : u ^ q / Real.exp (δ * u) < 1 / (2 * C) := hU₀ u huU
    have hmul_lt : 2 * C * u ^ q < Real.exp (δ * u) := by
      have := (div_lt_div_iff₀ (Real.exp_pos (δ * u)) (by positivity : 0 < 2 * C)).mp hlt_exp
      linarith
    have hspec' : Real.exp (δ * u) * u ^ p ≤ C * u ^ q := by
      have heq : Real.exp (δ * u) * (Real.exp (-u * b)) = Real.exp (-u * a) := by
        rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
      have := mul_le_mul_of_nonneg_right hspec (le_of_lt (Real.exp_pos (u * b)))
      have hL : Real.exp (-u * a) * u ^ p * Real.exp (u * b) = Real.exp (δ * u) * u ^ p := by
        rw [mul_right_comm, ← Real.exp_add]; congr 2; dsimp [δ]; ring
      have hR : C * (Real.exp (-u * b) * u ^ q) * Real.exp (u * b) = C * u ^ q := by
        have : Real.exp (-u * b) * Real.exp (u * b) = 1 := by
          rw [← Real.exp_add]; simp
        calc C * (Real.exp (-u * b) * u ^ q) * Real.exp (u * b)
            = C * u ^ q * (Real.exp (-u * b) * Real.exp (u * b)) := by ring
          _ = C * u ^ q := by rw [this, mul_one]
      rw [hL, hR] at this
      exact this
    have h1 : Real.exp (δ * u) ≤ Real.exp (δ * u) * u ^ p :=
      le_mul_of_one_le_right (le_of_lt (Real.exp_pos _)) hup_pow
    have hq_nn : 0 ≤ C * u ^ q := mul_nonneg (le_of_lt hC) (pow_nonneg (le_of_lt hu0) q)
    linarith
  have hlam_eq : lam₁ = lam₂ :=
    le_antisymm (hbound lam₂ lam₁ m₂ m₁ c₁ hc₁ h21) (hbound lam₁ lam₂ m₁ m₂ c₂ hc₂ h12)
  subst hlam_eq
  refine ⟨rfl, ?_⟩
  have hm_le : ∀ (p q : ℕ) (C : ℝ), 0 < C →
      (∀ t, 0 < t → t ≤ t₀ → t ^ lam₁ * (Real.log (1 / t)) ^ p ≤ C * (t ^ lam₁ * (Real.log (1 / t)) ^ q)) →
      p ≤ q := by
    intro p q C hC hle
    by_contra hlt
    push Not at hlt
    set u := max (C + 2) (Real.log (1 / t₀) + 1)
    have huC : C + 2 ≤ u := le_max_left _ _
    have hu1 : 1 ≤ u := by linarith
    have ht_le : Real.exp (-u) ≤ t₀ := by
      have hlog : Real.log (1 / t₀) ≤ u := by linarith [le_max_right (C + 2) (Real.log (1 / t₀) + 1)]
      have hexp : 1 / t₀ ≤ Real.exp u := by
        calc 1 / t₀ = Real.exp (Real.log (1 / t₀)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp u := Real.exp_le_exp.mpr hlog
      rw [Real.exp_neg, inv_eq_one_div]
      exact (div_le_iff₀ (Real.exp_pos u)).mpr (by
        have := (div_le_iff₀ ht₀).mp hexp; linarith)
    have hspec := hle (Real.exp (-u)) (Real.exp_pos (-u)) ht_le
    have hlog_eq : Real.log (1 / Real.exp (-u)) = u := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog_eq] at hspec
    have hpos_pow : 0 < (Real.exp (-u)) ^ lam₁ := Real.rpow_pos_of_pos (Real.exp_pos (-u)) lam₁
    have hcancel : u ^ p ≤ C * u ^ q := by
      have : (Real.exp (-u)) ^ lam₁ * u ^ p ≤ (Real.exp (-u)) ^ lam₁ * (C * u ^ q) := by linarith
      exact le_of_mul_le_mul_left this hpos_pow
    have hpow_ge : u ^ (q + 1) ≤ u ^ p := pow_le_pow_right₀ hu1 hlt
    have hstep : C * u ^ q < u ^ (q + 1) := by
      rw [pow_succ]
      have hq_pos : 0 < u ^ q := pow_pos (by linarith) q
      nlinarith
    linarith
  exact le_antisymm (hm_le m₁ m₂ c₂ hc₂ h12) (hm_le m₂ m₁ c₁ hc₁ h21)

/-- Elementary logarithmic growth bound: for `λ > 0`, `m ≥ 1`, and `0 < ξ ≤ 1`,
`ξ^λ (1 + log(1/ξ))^{m - 1} ≤ (1 + m / λ)^{m - 1}`. -/
lemma rpow_mul_one_add_log_le {lam : ℝ} {m : ℕ} (hlam : 0 < lam) (hm : 1 ≤ m)
    {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ ^ lam * (1 + Real.log (1 / ξ)) ^ (m - 1) ≤ (1 + (m : ℝ) / lam) ^ (m - 1) := by
  set a : ℝ := lam / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ha : 0 < a := div_pos hlam hm_pos
  have hinv_ge : 1 ≤ (1 / ξ) ^ a := Real.one_le_rpow (one_le_div hξ0 |>.mpr hξ1) (le_of_lt ha)
  have hlog_bound : Real.log (1 / ξ) ≤ ((1 / ξ) ^ a) / a := by
    have h1 : Real.log ((1 / ξ) ^ a) ≤ (1 / ξ) ^ a - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow (by positivity)] at h1
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hbase : 1 + Real.log (1 / ξ) ≤ (1 + 1 / a) * (1 / ξ) ^ a := by
    have : 1 + ((1 / ξ) ^ a) / a ≤ (1 + 1 / a) * (1 / ξ) ^ a := by
      have : (1 + 1 / a) * (1 / ξ) ^ a - (1 + ((1 / ξ) ^ a) / a) = (1 / ξ) ^ a - 1 := by ring
      linarith
    linarith
  have hbase_nn : 0 ≤ 1 + Real.log (1 / ξ) := by
    have : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (one_le_div hξ0 |>.mpr hξ1)
    linarith
  have hpow : (1 + Real.log (1 / ξ)) ^ (m - 1) ≤
      ((1 + 1 / a) * (1 / ξ) ^ a) ^ (m - 1) :=
    pow_le_pow_left₀ hbase_nn hbase (m - 1)
  have h1a : 1 + 1 / a = 1 + (m : ℝ) / lam := by dsimp [a]; field_simp [ne_of_gt hlam, ne_of_gt hm_pos]
  rw [mul_pow, h1a] at hpow
  have hξ_pow : ξ ^ lam * ((1 / ξ) ^ a) ^ (m - 1) ≤ 1 := by
    rw [← Real.rpow_natCast ((1 / ξ) ^ a) (m - 1), ← Real.rpow_mul (by positivity : 0 ≤ 1 / ξ)]
    rw [one_div, Real.inv_rpow (le_of_lt hξ0), ← Real.rpow_neg (le_of_lt hξ0),
      ← Real.rpow_add hξ0]
    have hexp_nn : 0 ≤ lam + -(a * ((m - 1 : ℕ) : ℝ)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm1]; dsimp [a]; field_simp [ne_of_gt hm_pos]; linarith
    exact Real.rpow_le_one (le_of_lt hξ0) hξ1 hexp_nn
  have hM_nn : 0 ≤ (1 + (m : ℝ) / lam) ^ (m - 1) := by positivity
  calc ξ ^ lam * (1 + Real.log (1 / ξ)) ^ (m - 1)
      ≤ ξ ^ lam * ((1 + (m : ℝ) / lam) ^ (m - 1) * ((1 / ξ) ^ a) ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.rpow_pos_of_pos hξ0 lam))
    _ = (1 + (m : ℝ) / lam) ^ (m - 1) * (ξ ^ lam * ((1 / ξ) ^ a) ^ (m - 1)) := by ring
    _ ≤ (1 + (m : ℝ) / lam) ^ (m - 1) * 1 := mul_le_mul_of_nonneg_left hξ_pow hM_nn
    _ = (1 + (m : ℝ) / lam) ^ (m - 1) := mul_one _

/-- Exact regular-block shift (Lemma 7 / MAIS-A6 Lemma 2.4(i)):
if `V(t)` satisfies two-sided bounds `c₁ t^λ (log(1/t))^{m-1} ≤ V(t) ≤ c₂ t^λ (log(1/t))^{m-1}`
on `(0, t₀]`, then the convolved slice integral
`W(ε) = γ ε^γ ∫_0^1 (1 - ξ)^{γ - 1} V(ε ξ) dξ`
satisfies explicit two-sided bounds of exact order `ε^{λ + γ} (log(1/ε))^{m - 1}`
for all `0 < ε ≤ min(t₀, exp(-1))`. -/
theorem regular_block_convolve_bounds {γ lam : ℝ} {m : ℕ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hm : 1 ≤ m)
    {t₀ c₁ c₂ : ℝ} (ht₀ : 0 < t₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (V : ℝ → ℝ)
    (hV_nn : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hV_lo : ∀ t, 0 < t → t ≤ t₀ → c₁ * t ^ lam * (Real.log (1 / t)) ^ (m - 1) ≤ V t)
    (hV_hi : ∀ t, 0 < t → t ≤ t₀ → V t ≤ c₂ * t ^ lam * (Real.log (1 / t)) ^ (m - 1))
    (hInt : ∀ ε, 0 < ε → ε ≤ min t₀ (Real.exp (-1)) →
      IntervalIntegrable (fun ξ => (1 - ξ) ^ (γ - 1) * V (ε * ξ)) MeasureTheory.volume 0 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ ε, 0 < ε → ε ≤ min t₀ (Real.exp (-1)) →
        C₁ * ε ^ (lam + γ) * (Real.log (1 / ε)) ^ (m - 1) ≤
          γ * ε ^ γ * (∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ)) ∧
        γ * ε ^ γ * (∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ)) ≤
          C₂ * ε ^ (lam + γ) * (Real.log (1 / ε)) ^ (m - 1) := by
  let M : ℝ := (1 + (m : ℝ) / lam) ^ (m - 1)
  have hM : 0 < M := by positivity
  -- Exact integral: ∫_0^1 (1 - ξ)^{γ - 1} dξ = 1 / γ
  have hbeta1 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) = 1 / γ := by
    have hcomp : ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) = ∫ u in (0 : ℝ)..1, u ^ (γ - 1) := by
      have := intervalIntegral.integral_comp_sub_left (fun u => u ^ (γ - 1)) (1 : ℝ) (a := 0) (b := 1)
      simpa using this
    rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
    rw [sub_add_cancel, Real.one_rpow, Real.zero_rpow (ne_of_gt hγ), sub_zero]
  -- Exact lower integral on [1/4, 1/2]: ∫_{1/4}^{1/2} (1 - ξ)^{γ - 1} dξ = ((3/4)^γ - (1/2)^γ) / γ
  let c_low_int : ℝ := ((3 / 4 : ℝ) ^ γ - (1 / 2 : ℝ) ^ γ)
  have hc_low_pos : 0 < c_low_int := by
    dsimp [c_low_int]
    exact sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hγ)
  refine ⟨c₁ * (1 / 4 : ℝ) ^ lam * c_low_int, c₂ * M, by positivity, by positivity, ?_⟩
  intro ε hε0 hεle
  have hεt₀ : ε ≤ t₀ := le_trans hεle (min_le_left _ _)
  have hεe : ε ≤ Real.exp (-1) := le_trans hεle (min_le_right _ _)
  have hlogε_ge1 : 1 ≤ Real.log (1 / ε) := by
    have h1 : Real.exp 1 ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      calc Real.exp 1 * ε ≤ Real.exp 1 * Real.exp (-1) :=
            mul_le_mul_of_nonneg_left hεe (le_of_lt (Real.exp_pos 1))
        _ = 1 := by rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (1 / ε) := Real.log_le_log (Real.exp_pos 1) h1
  have hlogε_nn : 0 ≤ Real.log (1 / ε) := by linarith
  have hpow_add : ε ^ (lam + γ) = ε ^ γ * ε ^ lam := by
    rw [Real.rpow_add hε0, mul_comm]
  have hInt_f := hInt ε hε0 hεle
  constructor
  · -- Lower bound via subinterval [1/4, 1/2] ⊆ [0, 1]
    have hI01 : ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ) =
        (∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (1 - ξ) ^ (γ - 1) * V (ε * ξ)) +
        (∫ ξ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 - ξ) ^ (γ - 1) * V (ε * ξ)) +
        (∫ ξ in (1 / 2 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ)) := by
      have h0_14 : Set.uIcc (0 : ℝ) (1 / 4) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_right (by norm_num)
      have h14_12 : Set.uIcc (1 / 4 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
      have h0_12 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_right (by norm_num)
      have h12_1 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc_left (by norm_num)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hInt_f.mono_set h0_14) (hInt_f.mono_set h14_12)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hInt_f.mono_set h0_12) (hInt_f.mono_set h12_1)
      linarith
    have hnn1 : 0 ≤ ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (1 - ξ) ^ (γ - 1) * V (ε * ξ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun ξ hξ =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hξ.2]) _) (hV_nn _ (mul_nonneg (le_of_lt hε0) hξ.1))
    have hnn3 : 0 ≤ ∫ ξ in (1 / 2 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ) :=
      intervalIntegral.integral_nonneg (by norm_num) fun ξ hξ =>
        mul_nonneg (Real.rpow_nonneg (by linarith [hξ.2]) _) (hV_nn _ (mul_nonneg (le_of_lt hε0) (by linarith [hξ.1])))
    have hmid_int : ∫ ξ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 - ξ) ^ (γ - 1) = c_low_int / γ := by
      have hcomp : ∫ ξ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 - ξ) ^ (γ - 1) =
          ∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), u ^ (γ - 1) := by
        have := intervalIntegral.integral_comp_sub_left (fun u => u ^ (γ - 1)) (1 : ℝ)
          (a := 1 / 4) (b := 1 / 2)
        norm_num at this
        exact this
      rw [hcomp, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
      rw [sub_add_cancel]
    have hmid_le :
        (c₁ * (1 / 4 : ℝ) ^ lam * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) * (c_low_int / γ) ≤
        ∫ ξ in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 - ξ) ^ (γ - 1) * V (ε * ξ) := by
      rw [← hmid_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) ?_
        (hInt_f.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))) ?_
      · exact (ContinuousOn.intervalIntegrable (by
          apply ContinuousOn.mul continuousOn_const
          intro ξ hξ
          have h1ξ : (0 : ℝ) < 1 - ξ := by
            have := hξ.2; norm_num at this; linarith
          exact (ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id)
            (Or.inl (ne_of_gt h1ξ))).continuousWithinAt))
      · intro ξ hξ
        have hξ_pos : 0 < ξ := by linarith [hξ.1]
        have hεξ_pos : 0 < ε * ξ := mul_pos hε0 hξ_pos
        have hεξ_le : ε * ξ ≤ t₀ := by nlinarith [hξ.2]
        have hV1 := hV_lo (ε * ξ) hεξ_pos hεξ_le
        have hpow_le : (1 / 4 : ℝ) ^ lam * ε ^ lam ≤ (ε * ξ) ^ lam := by
          rw [Real.mul_rpow (le_of_lt hε0) (le_of_lt hξ_pos)]
          calc (1 / 4 : ℝ) ^ lam * ε ^ lam
              = ε ^ lam * (1 / 4 : ℝ) ^ lam := by ring
            _ ≤ ε ^ lam * ξ ^ lam :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by norm_num) hξ.1 (le_of_lt hlam))
                (le_of_lt (Real.rpow_pos_of_pos hε0 lam))
        have hlog_le : Real.log (1 / ε) ≤ Real.log (1 / (ε * ξ)) := by
          apply Real.log_le_log (by positivity)
          exact div_le_div_of_nonneg_left zero_le_one hεξ_pos (by nlinarith [hξ.2])
        have hlogp_le : (Real.log (1 / ε)) ^ (m - 1) ≤ (Real.log (1 / (ε * ξ))) ^ (m - 1) :=
          pow_le_pow_left₀ hlogε_nn hlog_le (m - 1)
        have hV_bound : c₁ * (1 / 4 : ℝ) ^ lam * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) ≤
            V (ε * ξ) := by
          calc c₁ * (1 / 4 : ℝ) ^ lam * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)
              = c₁ * ((1 / 4 : ℝ) ^ lam * ε ^ lam) * (Real.log (1 / ε)) ^ (m - 1) := by ring
            _ ≤ c₁ * (ε * ξ) ^ lam * (Real.log (1 / (ε * ξ))) ^ (m - 1) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hc₁)
                · exact hlogp_le
                · exact pow_nonneg hlogε_nn _
                · positivity
            _ ≤ V (ε * ξ) := hV1
        have h1ξ_nn : 0 ≤ (1 - ξ) ^ (γ - 1) := Real.rpow_nonneg (by linarith [hξ.2]) _
        nlinarith
    have htotal : (c₁ * (1 / 4 : ℝ) ^ lam * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) * (c_low_int / γ) ≤
        ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ γ * ε ^ γ)
    rw [hpow_add]
    have hsimp : γ * ε ^ γ *
        (c₁ * (1 / 4 : ℝ) ^ lam * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) * (c_low_int / γ)) =
        c₁ * (1 / 4 : ℝ) ^ lam * c_low_int * (ε ^ γ * ε ^ lam) * (Real.log (1 / ε)) ^ (m - 1) := by
      field_simp [ne_of_gt hγ]
    linarith
  · -- Upper bound on [0, 1] using rpow_mul_one_add_log_le
    have hint_beta : IntervalIntegrable (fun ξ : ℝ => (1 - ξ) ^ (γ - 1)) MeasureTheory.volume 0 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (γ - 1)) MeasureTheory.volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < γ - 1)
      have h2 := h1.comp_sub_left (1 : ℝ)
      norm_num at h2
      exact h2.symm
    have hle_int : ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) * V (ε * ξ) ≤
        (c₂ * M * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)) *
          ∫ ξ in (0 : ℝ)..1, (1 - ξ) ^ (γ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict (by norm_num) hInt_f
        (hint_beta.const_mul _) ?_
      have hne0 : ∀ᵐ ξ : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), ξ ≠ 0 := by
        apply MeasureTheory.ae_restrict_of_ae
        rw [MeasureTheory.ae_iff]
        simp
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc, hne0] with ξ hξ hξ_ne0
      have hξ0 : 0 < ξ := lt_of_le_of_ne hξ.1 hξ_ne0.symm
      have hξ1 : ξ ≤ 1 := hξ.2
      have hεξ0 : 0 < ε * ξ := mul_pos hε0 hξ0
      have hεξ_le : ε * ξ ≤ t₀ := by nlinarith
      have hV1 := hV_hi (ε * ξ) hεξ0 hεξ_le
      have hlog_split : Real.log (1 / (ε * ξ)) ≤ Real.log (1 / ε) * (1 + Real.log (1 / ξ)) := by
        have heq : Real.log (1 / (ε * ξ)) = Real.log (1 / ε) + Real.log (1 / ξ) := by
          rw [one_div, mul_inv, Real.log_mul (inv_ne_zero (ne_of_gt hε0)) (inv_ne_zero (ne_of_gt hξ0)),
            ← one_div, ← one_div]
        rw [heq]
        have hlogξ_nn : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (one_le_div hξ0 |>.mpr hξ1)
        nlinarith
      have hlog_nn : 0 ≤ Real.log (1 / (ε * ξ)) :=
        Real.log_nonneg (one_le_div hεξ0 |>.mpr (by
          have : ε ≤ 1 := le_trans hεe (by
            calc Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by norm_num)
              _ = 1 := Real.exp_zero)
          nlinarith))
      have hlogp : (Real.log (1 / (ε * ξ))) ^ (m - 1) ≤
          (Real.log (1 / ε)) ^ (m - 1) * (1 + Real.log (1 / ξ)) ^ (m - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hlog_nn hlog_split (m - 1)
      have hV_hi' : V (ε * ξ) ≤ c₂ * M * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) := by
        calc V (ε * ξ)
            ≤ c₂ * (ε * ξ) ^ lam * (Real.log (1 / (ε * ξ))) ^ (m - 1) := hV1
          _ = c₂ * ε ^ lam * (ξ ^ lam * (Real.log (1 / (ε * ξ))) ^ (m - 1)) := by
              rw [Real.mul_rpow (le_of_lt hε0) (le_of_lt hξ0)]; ring
          _ ≤ c₂ * ε ^ lam * (ξ ^ lam * ((Real.log (1 / ε)) ^ (m - 1) *
                (1 + Real.log (1 / ξ)) ^ (m - 1))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left hlogp (le_of_lt (Real.rpow_pos_of_pos hξ0 lam))
          _ = c₂ * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) *
                (ξ ^ lam * (1 + Real.log (1 / ξ)) ^ (m - 1)) := by ring
          _ ≤ c₂ * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) * M := by
              apply mul_le_mul_of_nonneg_left
                (rpow_mul_one_add_log_le hlam hm hξ0 hξ1) (by positivity)
          _ = c₂ * M * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) := by ring
      have h1ξ_nn : 0 ≤ (1 - ξ) ^ (γ - 1) := Real.rpow_nonneg (by linarith) _
      nlinarith
    rw [hbeta1] at hle_int
    have hmul := mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ γ * ε ^ γ)
    rw [hpow_add]
    have hsimp : γ * ε ^ γ * (c₂ * M * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) * (1 / γ)) =
        c₂ * M * (ε ^ γ * ε ^ lam) * (Real.log (1 / ε)) ^ (m - 1) := by
      field_simp [ne_of_gt hγ]
    linarith

end MAIS_O66


import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# MAIS-O70: Local Learning Coefficients and Minimizing Strata of Reduced-Rank Regression

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Lean 4.33.0 (`--trust=0`) companion to MAIS-A6, Problem 6.3. The file checks
rank and chart identities, real growth estimates and table formulas. Identifying
the defined pair with the regression germ and passing to a complex pole are
analytic arguments in the note.
-/

namespace ReducedRankLocalRLCT

open Matrix

/-! ### Block Concatenation & Frobenius Norm Helpers -/

def vcat {α β γ : Type*} (M₁ : Matrix α γ ℝ) (M₂ : Matrix β γ ℝ) : Matrix (α ⊕ β) γ ℝ :=
  Sum.elim M₁ M₂

def hcat {α β γ : Type*} (M₁ : Matrix α β ℝ) (M₂ : Matrix α γ ℝ) : Matrix α (β ⊕ γ) ℝ :=
  fun i => Sum.elim (M₁ i) (M₂ i)

@[simp] lemma vcat_inl {α β γ : Type*} (M₁ : Matrix α γ ℝ) (M₂ : Matrix β γ ℝ) (i : α) (j : γ) :
    vcat M₁ M₂ (Sum.inl i) j = M₁ i j := rfl

@[simp] lemma vcat_inr {α β γ : Type*} (M₁ : Matrix α γ ℝ) (M₂ : Matrix β γ ℝ) (i : β) (j : γ) :
    vcat M₁ M₂ (Sum.inr i) j = M₂ i j := rfl

@[simp] lemma hcat_inl {α β γ : Type*} (M₁ : Matrix α β ℝ) (M₂ : Matrix α γ ℝ) (i : α) (j : β) :
    hcat M₁ M₂ i (Sum.inl j) = M₁ i j := rfl

@[simp] lemma hcat_inr {α β γ : Type*} (M₁ : Matrix α β ℝ) (M₂ : Matrix α γ ℝ) (i : α) (j : γ) :
    hcat M₁ M₂ i (Sum.inr j) = M₂ i j := rfl

@[simp] lemma vcat_add {α β γ : Type*} (A₁ A₂ : Matrix α γ ℝ) (B₁ B₂ : Matrix β γ ℝ) :
    vcat A₁ B₁ + vcat A₂ B₂ = vcat (A₁ + A₂) (B₁ + B₂) := by
  ext i j; cases i <;> rfl

@[simp] lemma vcat_neg {α β γ : Type*} (A : Matrix α γ ℝ) (B : Matrix β γ ℝ) :
    -(vcat A B) = vcat (-A) (-B) := by
  ext i j; cases i <;> rfl

@[simp] lemma vcat_zero {α β γ : Type*} :
    vcat (0 : Matrix α γ ℝ) (0 : Matrix β γ ℝ) = 0 := by
  ext i j; cases i <;> rfl

@[simp] lemma vcat_mul {α β γ δ : Type*} [Fintype γ]
    (A : Matrix α γ ℝ) (B : Matrix β γ ℝ) (C : Matrix γ δ ℝ) :
    vcat A B * C = vcat (A * C) (B * C) := by
  ext i j; cases i <;> simp [Matrix.mul_apply]

@[simp] lemma hcat_mul_vcat {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (C : Matrix β δ ℝ) (D : Matrix γ δ ℝ) :
    hcat A B * vcat C D = A * C + B * D := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

@[simp] lemma fromBlocks_mul_vcat {α₁ α₂ β₁ β₂ γ : Type*} [Fintype β₁] [Fintype β₂]
    (A : Matrix α₁ β₁ ℝ) (B : Matrix α₁ β₂ ℝ) (C : Matrix α₂ β₁ ℝ) (D : Matrix α₂ β₂ ℝ)
    (X : Matrix β₁ γ ℝ) (Y : Matrix β₂ γ ℝ) :
    Matrix.fromBlocks A B C D * vcat X Y = vcat (A * X + B * Y) (C * X + D * Y) := by
  ext i j; cases i <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (A i j) ^ 2

theorem frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  calc
    ∑ i : m, ∑ j : n, ((A * B) i j) ^ 2
        = ∑ i : m, ∑ j : n, (∑ t : k, A i t * B t j) ^ 2 := by
          simp [Matrix.mul_apply]
    _ ≤ ∑ i : m, ∑ j : n, (∑ t : k, (A i t) ^ 2) * (∑ t : k, (B t j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t => A i t) (fun t => B t j)
    _ = (∑ i : m, ∑ t : k, (A i t) ^ 2) * (∑ t : k, ∑ j : n, (B t j) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]

theorem frobNormSq_sandwich {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P P_inv : Matrix m m ℝ) (R R_inv : Matrix n n ℝ) (E : Matrix m n ℝ)
    (hP : P_inv * P = 1) (hR : R * R_inv = 1) :
    frobNormSq (P * E * R) ≤ frobNormSq P * frobNormSq R * frobNormSq E ∧
    frobNormSq E ≤ frobNormSq P_inv * frobNormSq R_inv * frobNormSq (P * E * R) := by
  constructor
  · calc frobNormSq (P * E * R)
        ≤ frobNormSq (P * E) * frobNormSq R := frobNormSq_mul_le (P * E) R
      _ ≤ (frobNormSq P * frobNormSq E) * frobNormSq R :=
          mul_le_mul_of_nonneg_right (frobNormSq_mul_le P E) (frobNormSq_nonneg R)
      _ = frobNormSq P * frobNormSq R * frobNormSq E := by ring
  · have hE : P_inv * (P * E * R) * R_inv = E := by
      calc P_inv * (P * E * R) * R_inv
          = (P_inv * P) * E * (R * R_inv) := by simp [Matrix.mul_assoc]
        _ = (1 : Matrix m m ℝ) * E * (1 : Matrix n n ℝ) := by rw [hP, hR]
        _ = E := by rw [Matrix.one_mul, Matrix.mul_one]
    calc frobNormSq E
        = frobNormSq (P_inv * (P * E * R) * R_inv) := by rw [hE]
      _ ≤ frobNormSq (P_inv * (P * E * R)) * frobNormSq R_inv :=
          frobNormSq_mul_le (P_inv * (P * E * R)) R_inv
      _ ≤ (frobNormSq P_inv * frobNormSq (P * E * R)) * frobNormSq R_inv :=
          mul_le_mul_of_nonneg_right (frobNormSq_mul_le P_inv (P * E * R))
            (frobNormSq_nonneg R_inv)
      _ = frobNormSq P_inv * frobNormSq R_inv * frobNormSq (P * E * R) := by ring

theorem frobNormSq_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₁ n₂ ℝ) (C : Matrix m₂ n₁ ℝ) (D : Matrix m₂ n₂ ℝ) :
    frobNormSq (Matrix.fromBlocks A B C D) =
      frobNormSq A + frobNormSq B + frobNormSq C + frobNormSq D := by
  unfold frobNormSq
  simp [Fintype.sum_sum_type, Finset.sum_add_distrib]
  ring

theorem frobNormSq_vcat {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    frobNormSq (vcat A B) = frobNormSq A + frobNormSq B := by
  unfold frobNormSq
  simp [Fintype.sum_sum_type]

theorem frobNormSq_hcat {m n₁ n₂ : Type*} [Fintype m] [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    frobNormSq (hcat A B) = frobNormSq A + frobNormSq B := by
  unfold frobNormSq
  simp [Fintype.sum_sum_type, Finset.sum_add_distrib]

/-! ============================================================================
## Pillar 1: Feasibility, Sylvester's Rank Inequality, Canonical Form, GL Transitivity
============================================================================ -/

def Feasible (N M H r a b : ℕ) : Prop :=
  r ≤ a ∧ a ≤ N ∧ a ≤ H ∧ r ≤ b ∧ b ≤ M ∧ b ≤ H ∧ a + b ≤ H + r

theorem sylvester_rank_ineq {M H N : ℕ}
    (B : Matrix (Fin M) (Fin H) ℝ) (A : Matrix (Fin H) (Fin N) ℝ) :
    A.rank + B.rank ≤ H + (B * A).rank := by
  have hB : B.rank = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
  have hA : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  have hBA : (B * A).rank = Module.finrank ℝ (LinearMap.range (B * A).mulVecLin) := rfl
  let f : LinearMap.range A.mulVecLin →ₗ[ℝ] (Fin M → ℝ) :=
    B.mulVecLin.comp (LinearMap.range A.mulVecLin).subtype
  have h_rn := LinearMap.finrank_range_add_finrank_ker f
  have h_range_f : LinearMap.range f = LinearMap.range (B * A).mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, Submodule.coe_subtype,
      Subtype.exists]
    constructor
    · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by simp [Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨A.mulVecLin x, ⟨x, rfl⟩, by simp [Matrix.mulVec_mulVec]⟩
  have h_ker_le : Module.finrank ℝ (LinearMap.ker f) ≤
      Module.finrank ℝ (LinearMap.ker B.mulVecLin) := by
    let g : LinearMap.ker f →ₗ[ℝ] LinearMap.ker B.mulVecLin :=
      { toFun := fun v => ⟨v.1.1, v.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker B.mulVecLin => z.val) hxy
    exact LinearMap.finrank_le_finrank_of_injective hg
  have hB_rn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h_finH : Module.finrank ℝ (Fin H → ℝ) = H := Module.finrank_fin_fun ℝ
  rw [h_finH] at hB_rn
  rw [h_range_f] at h_rn
  rw [hA, hB, hBA]
  omega

theorem feasible_of_mul_eq {M H N : ℕ}
    (B : Matrix (Fin M) (Fin H) ℝ) (A : Matrix (Fin H) (Fin N) ℝ)
    (C : Matrix (Fin M) (Fin N) ℝ) (hBA : B * A = C) :
    Feasible N M H C.rank A.rank B.rank := by
  subst hBA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.rank_mul_le_right B A
  · exact Matrix.rank_le_width A
  · exact Matrix.rank_le_height A
  · exact Matrix.rank_mul_le_left B A
  · exact Matrix.rank_le_height B
  · exact Matrix.rank_le_width B
  · exact sylvester_rank_ineq B A

def canonicalA (r a' b' h n : ℕ) :
    Matrix ((Fin r ⊕ Fin a') ⊕ (Fin b' ⊕ Fin h)) ((Fin r ⊕ Fin a') ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 0 0

def canonicalB (r a' b' h p : ℕ) :
    Matrix ((Fin r ⊕ Fin b') ⊕ Fin p) ((Fin r ⊕ Fin a') ⊕ (Fin b' ⊕ Fin h)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 0)
    (Matrix.fromBlocks 0 0 (1 : Matrix (Fin b') (Fin b') ℝ) 0)
    0
    0

def canonicalC (r a' b' n p : ℕ) :
    Matrix ((Fin r ⊕ Fin b') ⊕ Fin p) ((Fin r ⊕ Fin a') ⊕ Fin n) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0 0)
    0 0 0

theorem canonicalB_mul_canonicalA (r a' b' h n p : ℕ) :
    canonicalB r a' b' h p * canonicalA r a' b' h n = canonicalC r a' b' n p := by
  unfold canonicalA canonicalB canonicalC
  rw [Matrix.fromBlocks_multiply]
  simp

theorem rank_fromBlocks_one_zero {α β δ : Type*}
    [Fintype α] [Fintype β] [Fintype δ] [DecidableEq α] :
    (Matrix.fromBlocks (1 : Matrix α α ℝ) (0 : Matrix α δ ℝ)
      (0 : Matrix β α ℝ) (0 : Matrix β δ ℝ)).rank = Fintype.card α := by
  let M : Matrix (α ⊕ β) (α ⊕ δ) ℝ := Matrix.fromBlocks 1 0 0 0
  let e : (α → ℝ) →ₗ[ℝ] LinearMap.range M.mulVecLin :=
    { toFun := fun v =>
        ⟨Sum.elim v 0, ⟨Sum.elim v 0, by
          ext x
          cases x with
          | inl i =>
            simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
          | inr j =>
            simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext x; cases x <;> simp
      map_smul' := fun c v => by
        apply Subtype.ext; ext x; cases x <;> simp }
  have he_bij : Function.Bijective e := by
    constructor
    · intro u v huv
      have h := congrArg Subtype.val huv
      ext i
      simpa [e] using congrFun h (Sum.inl i)
    · rintro ⟨y, ⟨x, rfl⟩⟩
      refine ⟨fun i => x (Sum.inl i), ?_⟩
      apply Subtype.ext
      ext z
      cases z with
      | inl i =>
        dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      | inr j =>
        dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (α → ℝ) :=
    (LinearEquiv.ofBijective e he_bij).symm.finrank_eq
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card α
  rw [hfin, Module.finrank_fintype_fun_eq_card]

theorem rank_canonicalA (r a' b' h n : ℕ) :
    (canonicalA r a' b' h n).rank = r + a' := by
  unfold canonicalA
  rw [rank_fromBlocks_one_zero]
  simp

theorem rank_canonicalC (r a' b' n p : ℕ) :
    (canonicalC r a' b' n p).rank = r := by
  let M := canonicalC r a' b' n p
  let e : (Fin r → ℝ) →ₗ[ℝ] LinearMap.range M.mulVecLin :=
    { toFun := fun v =>
        ⟨Sum.elim (Sum.elim v 0) 0, ⟨Sum.elim (Sum.elim v 0) 0, by
          ext x
          rcases x with (i | j) | k
          · simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
          · simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
          · simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext x; rcases x with (i | j) | k <;> simp
      map_smul' := fun c v => by
        apply Subtype.ext; ext x; rcases x with (i | j) | k <;> simp }
  have he_bij : Function.Bijective e := by
    constructor
    · intro u v huv
      have h := congrArg Subtype.val huv
      ext i
      simpa [e] using congrFun h (Sum.inl (Sum.inl i))
    · rintro ⟨y, ⟨x, rfl⟩⟩
      refine ⟨fun i => x (Sum.inl (Sum.inl i)), ?_⟩
      apply Subtype.ext
      ext z
      rcases z with (i | j) | k
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalC, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = r
  rw [(LinearEquiv.ofBijective e he_bij).symm.finrank_eq, Module.finrank_fin_fun]

theorem rank_canonicalB (r a' b' h p : ℕ) :
    (canonicalB r a' b' h p).rank = r + b' := by
  let M := canonicalB r a' b' h p
  let e : (Fin r ⊕ Fin b' → ℝ) →ₗ[ℝ] LinearMap.range M.mulVecLin :=
    { toFun := fun v =>
        ⟨Sum.elim v 0, ⟨Sum.elim (Sum.elim (v ∘ Sum.inl) 0) (Sum.elim (v ∘ Sum.inr) 0), by
          ext x
          rcases x with (i | j) | k
          · simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
          · simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
          · simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext x; rcases x with (i | j) | k <;> simp
      map_smul' := fun c v => by
        apply Subtype.ext; ext x; rcases x with (i | j) | k <;> simp }
  have he_bij : Function.Bijective e := by
    constructor
    · intro u v huv
      have h := congrArg Subtype.val huv
      ext x
      simpa [e] using congrFun h (Sum.inl x)
    · rintro ⟨y, ⟨x, rfl⟩⟩
      refine ⟨Sum.elim (fun i => x (Sum.inl (Sum.inl i)))
        (fun j => x (Sum.inr (Sum.inl j))), ?_⟩
      apply Subtype.ext
      ext z
      rcases z with (i | j) | k
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      · dsimp only [e, LinearMap.coe_mk, AddHom.coe_mk]
        simp [M, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change Module.finrank ℝ (LinearMap.range M.mulVecLin) = r + b'
  rw [(LinearEquiv.ofBijective e he_bij).symm.finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

/-- **GL-Orbit Transitivity on Every Rank Stratum.**
Every exact factorization `(A, B)` with `rank A = a`, `rank B = b`, `rank (B * A) = r` is
transformed into `(canonicalA, canonicalB, canonicalC)` by invertible matrices `P, Q, R`. -/
theorem exists_gl_equiv_canonical {M H N : ℕ}
    (B : Matrix (Fin M) (Fin H) ℝ) (A : Matrix (Fin H) (Fin N) ℝ) :
    let r := (B * A).rank
    let a := A.rank
    let b := B.rank
    let a' := a - r
    let b' := b - r
    let h := H + r - a - b
    let n := N - a
    let p := M - b
    ∃ (P : Matrix ((Fin r ⊕ Fin b') ⊕ Fin p) (Fin M) ℝ)
      (P_inv : Matrix (Fin M) ((Fin r ⊕ Fin b') ⊕ Fin p) ℝ)
      (Q : Matrix ((Fin r ⊕ Fin a') ⊕ (Fin b' ⊕ Fin h)) (Fin H) ℝ)
      (Q_inv : Matrix (Fin H) ((Fin r ⊕ Fin a') ⊕ (Fin b' ⊕ Fin h)) ℝ)
      (R : Matrix (Fin N) ((Fin r ⊕ Fin a') ⊕ Fin n) ℝ)
      (R_inv : Matrix ((Fin r ⊕ Fin a') ⊕ Fin n) (Fin N) ℝ),
      P * P_inv = 1 ∧ P_inv * P = 1 ∧
      Q * Q_inv = 1 ∧ Q_inv * Q = 1 ∧
      R * R_inv = 1 ∧ R_inv * R = 1 ∧
      Q * A * R = canonicalA r a' b' h n ∧
      P * B * Q_inv = canonicalB r a' b' h p ∧
      P * (B * A) * R = canonicalC r a' b' n p := by
  intro r a b a' b' h n p
  let fA : (Fin N → ℝ) →ₗ[ℝ] (Fin H → ℝ) := A.mulVecLin
  let fB : (Fin H → ℝ) →ₗ[ℝ] (Fin M → ℝ) := B.mulVecLin
  let imA : Submodule ℝ (Fin H → ℝ) := LinearMap.range fA
  let kerB : Submodule ℝ (Fin H → ℝ) := LinearMap.ker fB
  let V2 : Submodule ℝ (Fin H → ℝ) := imA ⊓ kerB
  -- Complement V1 of V2 inside imA
  obtain ⟨V1_sub, hV1_compl⟩ := Submodule.exists_isCompl (V2.comap imA.subtype)
  let V1 : Submodule ℝ (Fin H → ℝ) := V1_sub.map imA.subtype
  have hV1_le : V1 ≤ imA := by
    intro x hx; rcases hx with ⟨y, _, rfl⟩; exact y.2
  have hV1_inf_V2 : V1 ⊓ V2 = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rcases hx1 with ⟨y, hy1, rfl⟩
    have hy2 : y ∈ V2.comap imA.subtype := hx2
    have hy0 : y ∈ V2.comap imA.subtype ⊓ V1_sub := ⟨hy2, hy1⟩
    rw [hV1_compl.inf_eq_bot] at hy0
    have hyz : y = 0 := (Submodule.mem_bot ℝ).mp hy0
    simp [hyz]
  have hV1_sup_V2 : V1 ⊔ V2 = imA := by
    apply le_antisymm (sup_le hV1_le inf_le_left)
    intro x hx
    have hmem : (⟨x, hx⟩ : imA) ∈ V2.comap imA.subtype ⊔ V1_sub := by
      rw [hV1_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨v, hv, u, hu, huv⟩
    have hsum : (u : Fin H → ℝ) + (v : Fin H → ℝ) = x := by
      rw [add_comm]; exact congrArg Subtype.val huv
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ hv
  -- Complement V4 of V2 inside kerB
  obtain ⟨V4_sub, hV4_compl⟩ := Submodule.exists_isCompl (V2.comap kerB.subtype)
  let V4 : Submodule ℝ (Fin H → ℝ) := V4_sub.map kerB.subtype
  have hV4_le : V4 ≤ kerB := by
    intro x hx; rcases hx with ⟨y, _, rfl⟩; exact y.2
  have hV4_inf_V2 : V4 ⊓ V2 = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx4, hx2⟩
    rcases hx4 with ⟨y, hy4, rfl⟩
    have hy0 : y ∈ V2.comap kerB.subtype ⊓ V4_sub := ⟨hx2, hy4⟩
    rw [hV4_compl.inf_eq_bot] at hy0
    have hyz : y = 0 := (Submodule.mem_bot ℝ).mp hy0
    simp [hyz]
  have hV2_sup_V4 : V2 ⊔ V4 = kerB := by
    apply le_antisymm (sup_le inf_le_right hV4_le)
    intro x hx
    have hmem : (⟨x, hx⟩ : kerB) ∈ V2.comap kerB.subtype ⊔ V4_sub := by
      rw [hV4_compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨v, hv, u, hu, huv⟩
    have hsum : (v : Fin H → ℝ) + (u : Fin H → ℝ) = x := congrArg Subtype.val huv
    rw [← hsum]
    exact Submodule.add_mem_sup hv ⟨u, hu, rfl⟩
  have himA_inf_V4 : imA ⊓ V4 = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxa, hx4⟩
    have hx2 : x ∈ V2 := ⟨hxa, hV4_le hx4⟩
    have : x ∈ V4 ⊓ V2 := ⟨hx4, hx2⟩
    rw [hV4_inf_V2] at this
    exact this
  -- Complement V3 of (imA ⊔ V4) in (Fin H → ℝ)
  obtain ⟨V3, hV3_compl⟩ := Submodule.exists_isCompl (imA ⊔ V4)
  -- Direct sum equivalence ((V1 × V2) × (V3 × V4)) ≃ₗ[ℝ] (Fin H → ℝ)
  let sumH : ((↥V1 × ↥V2) × (↥V3 × ↥V4)) →ₗ[ℝ] (Fin H → ℝ) :=
    { toFun := fun v => (v.1.1 : Fin H → ℝ) + v.1.2 + v.2.1 + v.2.2
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hsumH_bij : Function.Bijective sumH := by
    constructor
    · intro x y hxy
      have hdiff : sumH (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hzero : ∀ z : (↥V1 × ↥V2) × (↥V3 × ↥V4), sumH z = 0 → z = 0 := by
        intro z hz
        rcases z with ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩
        dsimp only [sumH, LinearMap.coe_mk, AddHom.coe_mk] at hz
        have hv3_eq : (v3 : Fin H → ℝ) = -((v1 : Fin H → ℝ) + v2 + v4) := by
          exact eq_neg_of_add_eq_zero_left (by rw [← hz]; abel)
        have hv3_in : (v3 : Fin H → ℝ) ∈ imA ⊔ V4 := by
          rw [hv3_eq]
          exact Submodule.neg_mem _ (Submodule.add_mem_sup
            (Submodule.add_mem _ (hV1_le v1.2) v2.2.1) v4.2)
        have hv3_zero : (v3 : Fin H → ℝ) = 0 := by
          have : (v3 : Fin H → ℝ) ∈ (imA ⊔ V4) ⊓ V3 := ⟨hv3_in, v3.2⟩
          rw [hV3_compl.inf_eq_bot] at this
          exact (Submodule.mem_bot ℝ).mp this
        rw [hv3_zero, add_zero] at hz
        have hv4_eq : (v4 : Fin H → ℝ) = -((v1 : Fin H → ℝ) + v2) :=
          eq_neg_of_add_eq_zero_right hz
        have hv4_in : (v4 : Fin H → ℝ) ∈ imA := by
          rw [hv4_eq]
          exact Submodule.neg_mem _ (Submodule.add_mem _ (hV1_le v1.2) v2.2.1)
        have hv4_zero : (v4 : Fin H → ℝ) = 0 := by
          have : (v4 : Fin H → ℝ) ∈ imA ⊓ V4 := ⟨hv4_in, v4.2⟩
          rw [himA_inf_V4] at this
          exact (Submodule.mem_bot ℝ).mp this
        rw [hv4_zero, add_zero] at hz
        have hv1_eq : (v1 : Fin H → ℝ) = -(v2 : Fin H → ℝ) := eq_neg_of_add_eq_zero_left hz
        have hv1_zero : (v1 : Fin H → ℝ) = 0 := by
          have : (v1 : Fin H → ℝ) ∈ V1 ⊓ V2 := ⟨v1.2, by rw [hv1_eq]; exact Submodule.neg_mem _ v2.2⟩
          rw [hV1_inf_V2] at this
          exact (Submodule.mem_bot ℝ).mp this
        rw [hv1_zero, zero_add] at hz
        have hv2_zero : (v2 : Fin H → ℝ) = 0 := hz
        ext1 <;> ext1 <;> exact Subtype.ext (by assumption)
      exact sub_eq_zero.mp (hzero (x - y) hdiff)
    · intro w
      have hw : w ∈ (imA ⊔ V4) ⊔ V3 := by rw [hV3_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hw with ⟨u14, hu14, v3, hv3, hw1⟩
      rcases Submodule.mem_sup.mp hu14 with ⟨u12, hu12, v4, hv4, hw2⟩
      rw [← hV1_sup_V2] at hu12
      rcases Submodule.mem_sup.mp hu12 with ⟨v1, hv1, v2, hv2, hw3⟩
      refine ⟨((⟨v1, hv1⟩, ⟨v2, hv2⟩), (⟨v3, hv3⟩, ⟨v4, hv4⟩)), ?_⟩
      dsimp only [sumH, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw3, ← hw1, ← hw2]; abel
  let eSumH : ((↥V1 × ↥V2) × (↥V3 × ↥V4)) ≃ₗ[ℝ] (Fin H → ℝ) :=
    LinearEquiv.ofBijective sumH hsumH_bij
  -- Compute exact finranks of V1, V2, V3, V4
  have hV1_inf_kerB : V1 ⊓ kerB = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hxk⟩
    have : x ∈ V1 ⊓ V2 := ⟨hx1, ⟨hV1_le hx1, hxk⟩⟩
    rw [hV1_inf_V2] at this; exact this
  have hfin_V1 : Module.finrank ℝ V1 = r := by
    let g1 : ↥V1 →ₗ[ℝ] LinearMap.range (B * A).mulVecLin :=
      { toFun := fun v => ⟨fB v.1, by
          rcases hV1_le v.2 with ⟨x, hx⟩
          exact ⟨x, by simp [fB, fA, ← hx, Matrix.mulVec_mulVec]⟩⟩
        map_add' := fun u v => by apply Subtype.ext; simp
        map_smul' := fun c v => by apply Subtype.ext; simp }
    have hg1_bij : Function.Bijective g1 := by
      constructor
      · intro u v huv
        have hsub : fB (u.1 - v.1) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val huv)
        have hmem : u.1 - v.1 ∈ V1 ⊓ kerB := ⟨Submodule.sub_mem _ u.2 v.2, hsub⟩
        rw [hV1_inf_kerB] at hmem
        exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem))
      · rintro ⟨y, ⟨x, rfl⟩⟩
        have hAx : fA x ∈ V1 ⊔ V2 := by rw [hV1_sup_V2]; exact ⟨x, rfl⟩
        rcases Submodule.mem_sup.mp hAx with ⟨v1, hv1, v2, hv2, hsum⟩
        refine ⟨⟨v1, hv1⟩, Subtype.ext ?_⟩
        dsimp only [g1, LinearMap.coe_mk, AddHom.coe_mk]
        have hfv2 : fB v2 = 0 := hv2.2
        have hBAx : (B * A).mulVecLin x = fB (fA x) := by simp [fA, fB, Matrix.mulVec_mulVec]
        rw [hBAx, ← hsum, map_add, hfv2, add_zero]
    exact (LinearEquiv.ofBijective g1 hg1_bij).finrank_eq
  have hfin_imA : Module.finrank ℝ imA = a := rfl
  have hfin_V1_V2 : Module.finrank ℝ V1 + Module.finrank ℝ V2 = a := by
    have h0 := Submodule.finrank_sup_add_finrank_inf_eq V1 V2
    rw [hV1_sup_V2, hV1_inf_V2, finrank_bot, add_zero, hfin_imA] at h0
    exact h0.symm
  have hfin_V2 : Module.finrank ℝ V2 = a' := by
    have ha' : a' = a - r := rfl
    omega
  have hfin_kerB : Module.finrank ℝ kerB = H - b := by
    have h1 := LinearMap.finrank_range_add_finrank_ker fB
    have hH : Module.finrank ℝ (Fin H → ℝ) = H := Module.finrank_fin_fun ℝ
    have hb : Module.finrank ℝ (LinearMap.range fB) = b := rfl
    have hk : Module.finrank ℝ (LinearMap.ker fB) = Module.finrank ℝ kerB := rfl
    rw [hH, hb, hk] at h1
    omega
  have hfin_V2_V4 : Module.finrank ℝ V2 + Module.finrank ℝ V4 = H - b := by
    have h0 := Submodule.finrank_sup_add_finrank_inf_eq V2 V4
    rw [hV2_sup_V4, inf_comm, hV4_inf_V2, finrank_bot, add_zero, hfin_kerB] at h0
    exact h0.symm
  have hfeas := feasible_of_mul_eq B A (B * A) rfl
  have hfin_V4 : Module.finrank ℝ V4 = h := by
    rcases hfeas with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
    change Module.finrank ℝ V4 = H + r - a - b
    change Module.finrank ℝ V2 = a - r at hfin_V2
    omega
  have hfin_sumH : Module.finrank ℝ V1 + Module.finrank ℝ V2 +
      (Module.finrank ℝ V3 + Module.finrank ℝ V4) = H := by
    have h1 := eSumH.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_fin_fun] at h1
    exact h1
  have hfin_V3 : Module.finrank ℝ V3 = b' := by
    rcases hfeas with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
    change Module.finrank ℝ V3 = b - r
    change Module.finrank ℝ V2 = a - r at hfin_V2
    change Module.finrank ℝ V4 = H + r - a - b at hfin_V4
    omega
  -- Coordinate equivalences on V1, V2, V3, V4
  let e1 : ↥V1 ≃ₗ[ℝ] (Fin r → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [hfin_V1, Module.finrank_fin_fun])
  let e2 : ↥V2 ≃ₗ[ℝ] (Fin a' → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [hfin_V2, Module.finrank_fin_fun])
  let e3 : ↥V3 ≃ₗ[ℝ] (Fin b' → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [hfin_V3, Module.finrank_fin_fun])
  let e4 : ↥V4 ≃ₗ[ℝ] (Fin h → ℝ) := LinearEquiv.ofFinrankEq _ _ (by rw [hfin_V4, Module.finrank_fin_fun])
  let eH_prod : (Fin H → ℝ) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin a' → ℝ)) × ((Fin b' → ℝ) × (Fin h → ℝ)) :=
    eSumH.symm.trans ((e1.prodCongr e2).prodCongr (e3.prodCongr e4))
  let eH : (Fin H → ℝ) ≃ₗ[ℝ] ((Fin r ⊕ Fin a') ⊕ (Fin b' ⊕ Fin h) → ℝ) :=
    eH_prod.trans
      (((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin a') ℝ ℝ).symm.prodCongr
        (LinearEquiv.sumArrowLequivProdArrow (Fin b') (Fin h) ℝ ℝ).symm).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin r ⊕ Fin a') (Fin b' ⊕ Fin h) ℝ ℝ).symm)
  -- Construct eN using a complement Kc of ker fA in (Fin N → ℝ)
  obtain ⟨Kc, hKc_compl⟩ := Submodule.exists_isCompl (LinearMap.ker fA)
  let sumN : (↥Kc × ↥(LinearMap.ker fA)) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun v => (v.1 : Fin N → ℝ) + v.2
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hsumN_bij : Function.Bijective sumN := by
    constructor
    · intro x y hxy
      have hz : (x.1.1 - y.1.1) + (x.2.1 - y.2.1) = 0 := by
        have := congrArg (· - sumN y) hxy
        dsimp only [sumN, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [sub_self] at this; rw [← this]; abel
      have h1 : x.1.1 - y.1.1 ∈ Kc ⊓ LinearMap.ker fA := by
        refine ⟨Submodule.sub_mem _ x.1.2 y.1.2, ?_⟩
        have heq : x.1.1 - y.1.1 = -(x.2.1 - y.2.1) := eq_neg_of_add_eq_zero_left hz
        rw [heq]; exact Submodule.neg_mem _ (Submodule.sub_mem _ x.2.2 y.2.2)
      rw [inf_comm, hKc_compl.inf_eq_bot] at h1
      have h10 : x.1.1 - y.1.1 = 0 := (Submodule.mem_bot ℝ).mp h1
      rw [h10, zero_add] at hz
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h10)) (Subtype.ext (sub_eq_zero.mp hz))
    · intro x
      have hx : x ∈ LinearMap.ker fA ⊔ Kc := by rw [hKc_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, hsum⟩
      refine ⟨(⟨v, hv⟩, ⟨u, hu⟩), ?_⟩
      dsimp only [sumN, LinearMap.coe_mk, AddHom.coe_mk]
      rw [add_comm, hsum]
  let eSumN : (↥Kc × ↥(LinearMap.ker fA)) ≃ₗ[ℝ] (Fin N → ℝ) := LinearEquiv.ofBijective sumN hsumN_bij
  -- Linear isomorphism fA|_Kc : Kc ≃ₗ[ℝ] (V1 × V2)
  let fAKc_map : ↥Kc →ₗ[ℝ] (↥V1 × ↥V2) :=
    { toFun := fun v => (eSumH.symm (fA v.1)).1
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp }
  have hfA_proj2 : ∀ x : Fin N → ℝ, (eSumH.symm (fA x)).2 = 0 := by
    intro x
    have hmem : fA x ∈ V1 ⊔ V2 := by rw [hV1_sup_V2]; exact ⟨x, rfl⟩
    rcases Submodule.mem_sup.mp hmem with ⟨v1, hv1, v2, hv2, hsum⟩
    have heq : eSumH ((⟨v1, hv1⟩, ⟨v2, hv2⟩), (0, 0)) = fA x := by
      dsimp only [eSumH, LinearEquiv.ofBijective_apply, sumH, LinearMap.coe_mk, AddHom.coe_mk]
      simp [hsum]
    have hsym := congrArg eSumH.symm heq
    rw [eSumH.symm_apply_apply] at hsym
    exact (congrArg Prod.snd hsym).symm
  have hfAKc_bij : Function.Bijective fAKc_map := by
    constructor
    · intro u v huv
      have hsame : eSumH.symm (fA u.1) = eSumH.symm (fA v.1) :=
        Prod.ext huv (by rw [hfA_proj2, hfA_proj2])
      have hfuv : fA (u.1 - v.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (eSumH.symm.injective hsame)
      have hmem : u.1 - v.1 ∈ LinearMap.ker fA ⊓ Kc := ⟨hfuv, Submodule.sub_mem _ u.2 v.2⟩
      rw [hKc_compl.inf_eq_bot] at hmem
      exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hmem))
    · intro ⟨v1, v2⟩
      have hmem : (v1 : Fin H → ℝ) + v2 ∈ imA :=
        Submodule.add_mem _ (hV1_le v1.2) v2.2.1
      rcases hmem with ⟨x, hx⟩
      rcases eSumN.surjective x with ⟨⟨kc, k0⟩, hkc⟩
      refine ⟨kc, ?_⟩
      have hfA_kc : fA kc.1 = (v1 : Fin H → ℝ) + v2 := by
        have : fA x = fA kc.1 + fA k0.1 := by
          rw [← hkc]; dsimp only [eSumN, LinearEquiv.ofBijective_apply, sumN, LinearMap.coe_mk,
            AddHom.coe_mk]; rw [map_add]
        rw [k0.2, add_zero] at this
        rw [← this, hx]
      have heq : eSumH ((v1, v2), (0, 0)) = fA kc.1 := by
        dsimp only [eSumH, LinearEquiv.ofBijective_apply, sumH, LinearMap.coe_mk, AddHom.coe_mk]
        simp [hfA_kc]
      have hsym := congrArg eSumH.symm heq
      rw [eSumH.symm_apply_apply] at hsym
      exact (congrArg Prod.fst hsym).symm
  let eKc : ↥Kc ≃ₗ[ℝ] (↥V1 × ↥V2) := LinearEquiv.ofBijective fAKc_map hfAKc_bij
  have hfin_kerA : Module.finrank ℝ (LinearMap.ker fA) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker fA
    have hN : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun ℝ
    have ha : Module.finrank ℝ (LinearMap.range fA) = a := rfl
    rw [hN, ha] at h1
    change Module.finrank ℝ (LinearMap.ker fA) = N - a
    omega
  let eKerA : ↥(LinearMap.ker fA) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hfin_kerA, Module.finrank_fin_fun])
  let eN : ((Fin r ⊕ Fin a') ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    ((LinearEquiv.sumArrowLequivProdArrow (Fin r ⊕ Fin a') (Fin n) ℝ ℝ).trans
      (((LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin a') ℝ ℝ).trans
        ((e1.symm.prodCongr e2.symm).trans eKc.symm)).prodCongr eKerA.symm)).trans eSumN
  -- Construct eM using a complement Up of range fB in (Fin M → ℝ)
  obtain ⟨Up, hUp_compl⟩ := Submodule.exists_isCompl (LinearMap.range fB)
  let sumM : (↥(LinearMap.range fB) × ↥Up) →ₗ[ℝ] (Fin M → ℝ) :=
    { toFun := fun v => (v.1 : Fin M → ℝ) + v.2
      map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun c x => by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply, smul_add] }
  have hsumM_bij : Function.Bijective sumM := by
    constructor
    · intro x y hxy
      have hz : (x.1.1 - y.1.1) + (x.2.1 - y.2.1) = 0 := by
        have := congrArg (· - sumM y) hxy
        dsimp only [sumM, LinearMap.coe_mk, AddHom.coe_mk] at this
        rw [sub_self] at this; rw [← this]; abel
      have h1 : x.1.1 - y.1.1 ∈ LinearMap.range fB ⊓ Up := by
        refine ⟨Submodule.sub_mem _ x.1.2 y.1.2, ?_⟩
        have heq : x.1.1 - y.1.1 = -(x.2.1 - y.2.1) := eq_neg_of_add_eq_zero_left hz
        rw [heq]; exact Submodule.neg_mem _ (Submodule.sub_mem _ x.2.2 y.2.2)
      rw [hUp_compl.inf_eq_bot] at h1
      have h10 : x.1.1 - y.1.1 = 0 := (Submodule.mem_bot ℝ).mp h1
      rw [h10, zero_add] at hz
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h10)) (Subtype.ext (sub_eq_zero.mp hz))
    · intro x
      have hx : x ∈ LinearMap.range fB ⊔ Up := by rw [hUp_compl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, hsum⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hsum⟩
  let eSumM : (↥(LinearMap.range fB) × ↥Up) ≃ₗ[ℝ] (Fin M → ℝ) := LinearEquiv.ofBijective sumM hsumM_bij
  -- Linear isomorphism fB|_{V1 × V3} : (V1 × V3) ≃ₗ[ℝ] range fB
  let fB13 : (↥V1 × ↥V3) →ₗ[ℝ] ↥(LinearMap.range fB) :=
    { toFun := fun v => ⟨fB ((v.1 : Fin H → ℝ) + v.2), ⟨_, rfl⟩⟩
      map_add' := fun u v => by
        apply Subtype.ext; simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, ← map_add]
        congr 1; abel
      map_smul' := fun c v => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
        rw [← smul_add, map_smul] }
  have hfB13_bij : Function.Bijective fB13 := by
    constructor
    · intro u v huv
      have hker : (u.1.1 - v.1.1) + (u.2.1 - v.2.1) ∈ kerB := by
        show fB ((u.1.1 - v.1.1) + (u.2.1 - v.2.1)) = 0
        have heq : fB (u.1.1 + u.2.1) = fB (v.1.1 + v.2.1) := congrArg Subtype.val huv
        have : (u.1.1 - v.1.1) + (u.2.1 - v.2.1) = (u.1.1 + u.2.1) - (v.1.1 + v.2.1) := by abel
        rw [this, map_sub, heq, sub_self]
      rw [← hV2_sup_V4] at hker
      rcases Submodule.mem_sup.mp hker with ⟨v2, hv2, v4, hv4, hsum⟩
      let z0 : (↥V1 × ↥V2) × (↥V3 × ↥V4) :=
        ((⟨u.1.1 - v.1.1, Submodule.sub_mem _ u.1.2 v.1.2⟩, ⟨-v2, Submodule.neg_mem _ hv2⟩),
         (⟨u.2.1 - v.2.1, Submodule.sub_mem _ u.2.2 v.2.2⟩, ⟨-v4, Submodule.neg_mem _ hv4⟩))
      have hzero : eSumH z0 = 0 := by
        dsimp only [z0, eSumH, LinearEquiv.ofBijective_apply, sumH, LinearMap.coe_mk, AddHom.coe_mk]
        rw [show (u.1.1 - v.1.1) + (-v2) + (u.2.1 - v.2.1) + (-v4) =
          ((u.1.1 - v.1.1) + (u.2.1 - v.2.1)) - (v2 + v4) by abel, hsum, sub_self]
      have hall : z0 = 0 := eSumH.injective (by rw [hzero, map_zero])
      have h1 : u.1.1 - v.1.1 = 0 := congrArg (fun z : (↥V1 × ↥V2) × (↥V3 × ↥V4) => (z.1.1 : Fin H → ℝ)) hall
      have h3 : u.2.1 - v.2.1 = 0 := congrArg (fun z : (↥V1 × ↥V2) × (↥V3 × ↥V4) => (z.2.1 : Fin H → ℝ)) hall
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp h3))
    · rintro ⟨y, ⟨w, rfl⟩⟩
      rcases eSumH.surjective w with ⟨⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩, hw⟩
      refine ⟨(v1, v3), Subtype.ext ?_⟩
      dsimp only [fB13, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← hw]
      dsimp only [eSumH, LinearEquiv.ofBijective_apply, sumH, LinearMap.coe_mk, AddHom.coe_mk]
      have hv2 : fB v2.1 = 0 := v2.2.2
      have hv4 : fB v4.1 = 0 := hV4_le v4.2
      simp only [map_add, hv2, hv4, add_zero]
  let eB13 : (↥V1 × ↥V3) ≃ₗ[ℝ] ↥(LinearMap.range fB) := LinearEquiv.ofBijective fB13 hfB13_bij
  have hfin_Up : Module.finrank ℝ Up = p := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fB) Up
    rw [hUp_compl.sup_eq_top, hUp_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    have hb : Module.finrank ℝ (LinearMap.range fB) = b := rfl
    omega
  let eUp : ↥Up ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hfin_Up, Module.finrank_fin_fun])
  let eM : (Fin M → ℝ) ≃ₗ[ℝ] ((Fin r ⊕ Fin b') ⊕ Fin p → ℝ) :=
    eSumM.symm.trans
      (((eB13.symm.trans (e1.prodCongr e3)).trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin b') ℝ ℝ).symm).prodCongr eUp |>.trans
        (LinearEquiv.sumArrowLequivProdArrow (Fin r ⊕ Fin b') (Fin p) ℝ ℝ).symm)
  -- Convert linear equivalences to matrices
  let P := LinearMap.toMatrix' eM.toLinearMap
  let P_inv := LinearMap.toMatrix' eM.symm.toLinearMap
  let Q := LinearMap.toMatrix' eH.toLinearMap
  let Q_inv := LinearMap.toMatrix' eH.symm.toLinearMap
  let R := LinearMap.toMatrix' eN.toLinearMap
  let R_inv := LinearMap.toMatrix' eN.symm.toLinearMap
  have hQQ_l : Q_inv * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; simp
  have hQAR : Q * A * R = canonicalA r a' b' h n := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    ext i
    have hmul : Matrix.toLin' (Q * A * R) x = eH (fA (eN x)) := by
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      simp [Q, R, fA, Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
    rw [hmul]
    change eH (fA (eN x)) i = (canonicalA r a' b' h n).mulVec x i
    let xL : Fin r ⊕ Fin a' → ℝ := fun j => x (Sum.inl j)
    let xR : Fin n → ℝ := fun j => x (Sum.inr j)
    let v12 : ↥V1 × ↥V2 := (e1.symm (fun j => xL (Sum.inl j)), e2.symm (fun j => xL (Sum.inr j)))
    have hfA_eN : fA (eN x) = eSumH (v12, (0, 0)) := by
      have heN_eq : eN x = (eKc.symm v12 : Fin N → ℝ) + (eKerA.symm xR : Fin N → ℝ) := rfl
      rw [heN_eq, map_add, (eKerA.symm xR).2, add_zero]
      have h1 : (eSumH.symm (fA (eKc.symm v12).1)).1 = v12 := eKc.apply_symm_apply v12
      have h2 : (eSumH.symm (fA (eKc.symm v12).1)).2 = 0 := hfA_proj2 _
      have hfull : eSumH.symm (fA (eKc.symm v12).1) = (v12, (0, 0)) := Prod.ext h1 h2
      exact eSumH.symm.injective (by rw [hfull, eSumH.symm_apply_apply])
    rw [hfA_eN]
    rcases i with (i | i) | (i | i)
    · simp [eH, eH_prod, v12, xL, canonicalA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
    · simp [eH, eH_prod, v12, xL, canonicalA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.one_apply]
    · simp [eH, eH_prod, canonicalA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [eH, eH_prod, canonicalA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hPBQ : P * B * Q_inv = canonicalB r a' b' h p := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    ext i
    have hmul : Matrix.toLin' (P * B * Q_inv) y = eM (fB (eH.symm y)) := by
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
      simp [P, Q_inv, fB, Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
    rw [hmul]
    change eM (fB (eH.symm y)) i = (canonicalB r a' b' h p).mulVec y i
    let v1 : ↥V1 := e1.symm (fun j => y (Sum.inl (Sum.inl j)))
    let v2 : ↥V2 := e2.symm (fun j => y (Sum.inl (Sum.inr j)))
    let v3 : ↥V3 := e3.symm (fun j => y (Sum.inr (Sum.inl j)))
    let v4 : ↥V4 := e4.symm (fun j => y (Sum.inr (Sum.inr j)))
    have heHy : eH.symm y = (v1 : Fin H → ℝ) + v2 + v3 + v4 := rfl
    have hfB_eq : fB (eH.symm y) = eSumM (eB13 (v1, v3), 0) := by
      rw [heHy]
      have hv2 : fB v2.1 = 0 := v2.2.2
      have hv4 : fB v4.1 = 0 := hV4_le v4.2
      dsimp only [eSumM, LinearEquiv.ofBijective_apply, sumM, eB13, fB13,
        LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, hv2, hv4, ZeroMemClass.coe_zero, add_zero]
    rw [hfB_eq]
    rcases i with (i | i) | i
    · simp [eM, v1, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [eM, v3, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [eM, canonicalB, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  refine ⟨P, P_inv, Q, Q_inv, R, R_inv, ?_, ?_, ?_, hQQ_l, ?_, ?_, hQAR, hPBQ, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; simp
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; simp
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; simp
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; simp
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; simp
  · calc P * (B * A) * R = P * B * ((1 : Matrix (Fin H) (Fin H) ℝ) * A) * R := by
            rw [Matrix.one_mul, Matrix.mul_assoc P B A]
      _ = P * B * ((Q_inv * Q) * A) * R := by rw [hQQ_l]
      _ = (P * B * Q_inv) * (Q * A * R) := by simp [Matrix.mul_assoc]
      _ = canonicalB r a' b' h p * canonicalA r a' b' h n := by rw [hPBQ, hQAR]
      _ = canonicalC r a' b' n p := canonicalB_mul_canonicalA r a' b' h n p

/-! ============================================================================
## Pillar 2: Exact Analytic Block Gauge Reduction & Chart Bijection
============================================================================ -/

section BlockGaugeReduction

variable {α₁ α₂ β₂ γ ν μ : Type*}
  [Fintype α₁] [Fintype α₂] [Fintype β₂] [Fintype γ] [Fintype ν] [Fintype μ]
  [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ] [DecidableEq ν] [DecidableEq μ]

structure BlockA (α₁ α₂ β₂ γ ν : Type*) where
  UA : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ
  Atop3 : Matrix (α₁ ⊕ α₂) ν ℝ
  A3L : Matrix β₂ (α₁ ⊕ α₂) ℝ
  A4L : Matrix γ (α₁ ⊕ α₂) ℝ
  A33 : Matrix β₂ ν ℝ
  A43 : Matrix γ ν ℝ

structure BlockB (α₁ α₂ β₂ γ μ : Type*) where
  B1L : Matrix α₁ (α₁ ⊕ α₂) ℝ
  B2L : Matrix β₂ (α₁ ⊕ α₂) ℝ
  B3L : Matrix μ (α₁ ⊕ α₂) ℝ
  B13 : Matrix α₁ β₂ ℝ
  VB : Matrix β₂ β₂ ℝ
  B33 : Matrix μ β₂ ℝ
  B14 : Matrix α₁ γ ℝ
  B24 : Matrix β₂ γ ℝ
  B34 : Matrix μ γ ℝ

def BlockA.toMatrix (a : BlockA α₁ α₂ β₂ γ ν) :
    Matrix ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ((α₁ ⊕ α₂) ⊕ ν) ℝ :=
  Matrix.fromBlocks a.UA a.Atop3 (vcat a.A3L a.A4L) (vcat a.A33 a.A43)

def BlockB.toMatrix (b : BlockB α₁ α₂ β₂ γ μ) :
    Matrix ((α₁ ⊕ β₂) ⊕ μ) ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ℝ :=
  Matrix.fromBlocks
    (vcat b.B1L b.B2L)
    (Matrix.fromBlocks b.B13 b.B14 b.VB b.B24)
    b.B3L
    (hcat b.B33 b.B34)

def C_blk : Matrix ((α₁ ⊕ β₂) ⊕ μ) ((α₁ ⊕ α₂) ⊕ ν) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix α₁ α₁ ℝ) 0 0 0)
    0 0 0

def G_A (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    Matrix ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ℝ :=
  Matrix.fromBlocks 1 0 (vcat (-(a.A3L * UA_inv)) (-(a.A4L * UA_inv))) 1

def G_A_inv (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    Matrix ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ((α₁ ⊕ α₂) ⊕ (β₂ ⊕ γ)) ℝ :=
  Matrix.fromBlocks 1 0 (vcat (a.A3L * UA_inv) (a.A4L * UA_inv)) 1

def R_E (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    Matrix ((α₁ ⊕ α₂) ⊕ ν) ((α₁ ⊕ α₂) ⊕ ν) ℝ :=
  Matrix.fromBlocks 1 (-(UA_inv * a.Atop3)) 0 1

def P_E (b : BlockB α₁ α₂ β₂ γ μ) (VB_inv : Matrix β₂ β₂ ℝ) :
    Matrix ((α₁ ⊕ β₂) ⊕ μ) ((α₁ ⊕ β₂) ⊕ μ) ℝ :=
  Matrix.fromBlocks 1 0 (hcat 0 (-(b.B33 * VB_inv))) 1

omit [Fintype ν] [DecidableEq ν] in
theorem det_G_A (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    (G_A a UA_inv).det = 1 := by
  unfold G_A
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

omit [Fintype β₂] [Fintype γ] [DecidableEq β₂] [DecidableEq γ] in
theorem det_R_E (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    (R_E a UA_inv).det = 1 := by
  unfold R_E
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

omit [Fintype α₂] [Fintype γ] [DecidableEq α₂] [DecidableEq γ] in
theorem det_P_E (b : BlockB α₁ α₂ β₂ γ μ) (VB_inv : Matrix β₂ β₂ ℝ) :
    (P_E b VB_inv).det = 1 := by
  unfold P_E
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]

omit [Fintype ν] [DecidableEq ν] in
theorem G_A_inv_mul_G_A (a : BlockA α₁ α₂ β₂ γ ν) (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) :
    G_A_inv a UA_inv * G_A a UA_inv = 1 := by
  unfold G_A_inv G_A
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    vcat_add, add_neg_cancel, vcat_zero, Matrix.fromBlocks_one]

structure GaugeCoords (α₁ α₂ β₂ γ ν μ : Type*) where
  U11 : Matrix α₁ (α₁ ⊕ α₂) ℝ
  U21 : Matrix β₂ (α₁ ⊕ α₂) ℝ
  U31 : Matrix μ (α₁ ⊕ α₂) ℝ
  U12 : Matrix α₁ ν ℝ
  U22 : Matrix β₂ ν ℝ
  Y : Matrix μ γ ℝ
  X : Matrix γ ν ℝ
  UA : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ
  W2 : Matrix α₂ ν ℝ
  A3L : Matrix β₂ (α₁ ⊕ α₂) ℝ
  A4L : Matrix γ (α₁ ⊕ α₂) ℝ
  B13 : Matrix α₁ β₂ ℝ
  VB : Matrix β₂ β₂ ℝ
  B33 : Matrix μ β₂ ℝ
  B14 : Matrix α₁ γ ℝ
  B24 : Matrix β₂ γ ℝ

def projLeft : Matrix α₁ (α₁ ⊕ α₂) ℝ :=
  hcat (1 : Matrix α₁ α₁ ℝ) 0

def gaugeForward (a : BlockA α₁ α₂ β₂ γ ν) (b : BlockB α₁ α₂ β₂ γ μ)
    (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) (VB_inv : Matrix β₂ β₂ ℝ) :
    GaugeCoords α₁ α₂ β₂ γ ν μ :=
  let W := UA_inv * a.Atop3
  let W1 : Matrix α₁ ν ℝ := Matrix.submatrix W Sum.inl id
  let W2 : Matrix α₂ ν ℝ := Matrix.submatrix W Sum.inr id
  let A33_t := a.A33 - a.A3L * W
  let X := a.A43 - a.A4L * W
  let U11 := b.B1L * a.UA - projLeft
  let U21 := b.B2L * a.UA
  let U31 := b.B3L * a.UA - b.B33 * VB_inv * U21
  let U12 := W1 + b.B13 * A33_t + b.B14 * X
  let U22 := b.VB * A33_t + b.B24 * X
  let Y := b.B34 - b.B33 * VB_inv * b.B24
  { U11, U21, U31, U12, U22, Y, X,
    UA := a.UA, W2, A3L := a.A3L, A4L := a.A4L,
    B13 := b.B13, VB := b.VB, B33 := b.B33, B14 := b.B14, B24 := b.B24 }

def gaugeInverse (g : GaugeCoords α₁ α₂ β₂ γ ν μ)
    (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) (VB_inv : Matrix β₂ β₂ ℝ) :
    BlockA α₁ α₂ β₂ γ ν × BlockB α₁ α₂ β₂ γ μ :=
  let A33_t := VB_inv * (g.U22 - g.B24 * g.X)
  let W1 := g.U12 - g.B13 * A33_t - g.B14 * g.X
  let W := vcat W1 g.W2
  let Atop3 := g.UA * W
  let A33 := A33_t + g.A3L * W
  let A43 := g.X + g.A4L * W
  let B1L := (g.U11 + projLeft) * UA_inv
  let B2L := g.U21 * UA_inv
  let B3L := (g.U31 + g.B33 * VB_inv * g.U21) * UA_inv
  let B34 := g.Y + g.B33 * VB_inv * g.B24
  ( { UA := g.UA, Atop3, A3L := g.A3L, A4L := g.A4L, A33, A43 },
    { B1L, B2L, B3L, B13 := g.B13, VB := g.VB, B33 := g.B33,
      B14 := g.B14, B24 := g.B24, B34 } )

omit [Fintype ν] [Fintype μ] [DecidableEq γ] [DecidableEq ν] [DecidableEq μ] in
theorem gauge_chart_left_inv (a : BlockA α₁ α₂ β₂ γ ν) (b : BlockB α₁ α₂ β₂ γ μ)
    (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) (VB_inv : Matrix β₂ β₂ ℝ)
    (hUA_r : a.UA * UA_inv = 1) (hVB_l : VB_inv * b.VB = 1) :
    gaugeInverse (gaugeForward a b UA_inv VB_inv) UA_inv VB_inv = (a, b) := by
  have hW_split : vcat (Matrix.submatrix (UA_inv * a.Atop3) Sum.inl id)
      (Matrix.submatrix (UA_inv * a.Atop3) Sum.inr id) = UA_inv * a.Atop3 := by
    ext i j; cases i <;> rfl
  have hA33_t : VB_inv * (b.VB * (a.A33 - a.A3L * (UA_inv * a.Atop3)) +
      b.B24 * (a.A43 - a.A4L * (UA_inv * a.Atop3)) -
      b.B24 * (a.A43 - a.A4L * (UA_inv * a.Atop3))) =
      a.A33 - a.A3L * (UA_inv * a.Atop3) := by
    rw [add_sub_cancel_right, ← Matrix.mul_assoc, hVB_l, Matrix.one_mul]
  unfold gaugeInverse gaugeForward
  dsimp only
  rw [hA33_t]
  have hW1 : Matrix.submatrix (UA_inv * a.Atop3) Sum.inl id +
      b.B13 * (a.A33 - a.A3L * (UA_inv * a.Atop3)) +
      b.B14 * (a.A43 - a.A4L * (UA_inv * a.Atop3)) -
      b.B13 * (a.A33 - a.A3L * (UA_inv * a.Atop3)) -
      b.B14 * (a.A43 - a.A4L * (UA_inv * a.Atop3)) =
      Matrix.submatrix (UA_inv * a.Atop3) Sum.inl id := by abel
  rw [hW1, hW_split]
  refine Prod.ext ?_ ?_
  · cases a
    simp only [BlockA.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, hUA_r, Matrix.one_mul]
    · abel
    · abel
  · cases b
    simp only [BlockB.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_add_cancel, Matrix.mul_assoc, hUA_r, Matrix.mul_one]
    · rw [Matrix.mul_assoc, hUA_r, Matrix.mul_one]
    · rw [sub_add_cancel, Matrix.mul_assoc, hUA_r, Matrix.mul_one]
    · abel

omit [Fintype ν] [Fintype μ] [DecidableEq γ] [DecidableEq ν] [DecidableEq μ] in
theorem gauge_chart_right_inv (g : GaugeCoords α₁ α₂ β₂ γ ν μ)
    (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) (VB_inv : Matrix β₂ β₂ ℝ)
    (hUA_l : UA_inv * g.UA = 1) (hVB_r : g.VB * VB_inv = 1) :
    let ab := gaugeInverse g UA_inv VB_inv
    gaugeForward ab.1 ab.2 UA_inv VB_inv = g := by
  unfold gaugeForward gaugeInverse
  dsimp only
  have hW : UA_inv * (g.UA * vcat
      (g.U12 - g.B13 * (VB_inv * (g.U22 - g.B24 * g.X)) - g.B14 * g.X) g.W2) =
      vcat (g.U12 - g.B13 * (VB_inv * (g.U22 - g.B24 * g.X)) - g.B14 * g.X) g.W2 := by
    rw [← Matrix.mul_assoc, hUA_l, Matrix.one_mul]
  rw [hW]
  have hW1 : Matrix.submatrix
      (vcat (g.U12 - g.B13 * (VB_inv * (g.U22 - g.B24 * g.X)) - g.B14 * g.X) g.W2)
      Sum.inl id = g.U12 - g.B13 * (VB_inv * (g.U22 - g.B24 * g.X)) - g.B14 * g.X := by
    ext i j; rfl
  have hW2 : Matrix.submatrix
      (vcat (g.U12 - g.B13 * (VB_inv * (g.U22 - g.B24 * g.X)) - g.B14 * g.X) g.W2)
      Sum.inr id = g.W2 := by
    ext i j; rfl
  rw [hW1, hW2]
  rcases g with ⟨U11, U21, U31, U12, U22, Y, X, UA, W2, A3L, A4L, B13, VB, B33, B14, B24⟩
  dsimp only at hUA_l hVB_r ⊢
  simp only [GaugeCoords.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hUA_l, Matrix.mul_one, add_sub_cancel_right]
  · rw [Matrix.mul_assoc, hUA_l, Matrix.mul_one]
  · rw [Matrix.mul_assoc (U31 + B33 * VB_inv * U21), hUA_l, Matrix.mul_one,
      Matrix.mul_assoc U21, hUA_l, Matrix.mul_one, add_sub_cancel_right]
  · rw [add_sub_cancel_right, add_sub_cancel_right]; abel
  · rw [add_sub_cancel_right, add_sub_cancel_right, ← Matrix.mul_assoc, hVB_r, Matrix.one_mul,
      sub_add_cancel]
  · rw [add_sub_cancel_right]
  · rw [add_sub_cancel_right]

def reducedError (g : GaugeCoords α₁ α₂ β₂ γ ν μ) :
    Matrix ((α₁ ⊕ β₂) ⊕ μ) ((α₁ ⊕ α₂) ⊕ ν) ℝ :=
  Matrix.fromBlocks (vcat g.U11 g.U21) (vcat g.U12 g.U22) g.U31 (g.Y * g.X)

theorem block_gauge_reduction_exact (a : BlockA α₁ α₂ β₂ γ ν) (b : BlockB α₁ α₂ β₂ γ μ)
    (UA_inv : Matrix (α₁ ⊕ α₂) (α₁ ⊕ α₂) ℝ) (VB_inv : Matrix β₂ β₂ ℝ)
    (hUA_l : UA_inv * a.UA = 1) (hUA_r : a.UA * UA_inv = 1)
    (hVB_l : VB_inv * b.VB = 1) :
    let B := b.toMatrix * G_A a UA_inv
    P_E b VB_inv * (B * a.toMatrix - C_blk) * R_E a UA_inv =
      reducedError (gaugeForward a b UA_inv VB_inv) := by
  dsimp only
  set W := UA_inv * a.Atop3
  set A33_t := a.A33 - a.A3L * W
  set X := a.A43 - a.A4L * W
  have hUA_W : a.UA * W = a.Atop3 := by
    dsimp only [W]; rw [← Matrix.mul_assoc, hUA_r, Matrix.one_mul]
  have hprojW : projLeft * W = Matrix.submatrix W Sum.inl id := by
    ext i j
    simp [projLeft, hcat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hGA_A : G_A a UA_inv * a.toMatrix =
      Matrix.fromBlocks a.UA a.Atop3 0 (vcat A33_t X) := by
    unfold G_A BlockA.toMatrix
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, vcat_mul, vcat_add, Matrix.neg_mul,
      Matrix.mul_assoc, hUA_l, Matrix.mul_one, neg_add_cancel, vcat_zero]
    congr 1
    ext i j; cases i <;> simp [A33_t, X, W, sub_eq_add_neg, add_comm]
  rw [Matrix.mul_assoc (b.toMatrix), hGA_A]
  have hE : b.toMatrix * Matrix.fromBlocks a.UA a.Atop3 0 (vcat A33_t X) - C_blk =
      Matrix.fromBlocks
        (vcat (b.B1L * a.UA - projLeft) (b.B2L * a.UA))
        (vcat (b.B1L * a.Atop3 + b.B13 * A33_t + b.B14 * X)
              (b.B2L * a.Atop3 + b.VB * A33_t + b.B24 * X))
        (b.B3L * a.UA)
        (b.B3L * a.Atop3 + b.B33 * A33_t + b.B34 * X) := by
    unfold BlockB.toMatrix C_blk
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, vcat_mul, fromBlocks_mul_vcat, hcat_mul_vcat, vcat_add,
      add_assoc]
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [projLeft]
  rw [hE, Matrix.mul_assoc]
  have hER :
      Matrix.fromBlocks
        (vcat (b.B1L * a.UA - projLeft) (b.B2L * a.UA))
        (vcat (b.B1L * a.Atop3 + b.B13 * A33_t + b.B14 * X)
              (b.B2L * a.Atop3 + b.VB * A33_t + b.B24 * X))
        (b.B3L * a.UA)
        (b.B3L * a.Atop3 + b.B33 * A33_t + b.B34 * X) * R_E a UA_inv =
      Matrix.fromBlocks
        (vcat (b.B1L * a.UA - projLeft) (b.B2L * a.UA))
        (vcat (Matrix.submatrix W Sum.inl id + b.B13 * A33_t + b.B14 * X)
              (b.VB * A33_t + b.B24 * X))
        (b.B3L * a.UA)
        (b.B33 * A33_t + b.B34 * X) := by
    unfold R_E
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, vcat_mul, vcat_neg,
      vcat_add, Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : a.UA * (UA_inv * a.Atop3) = a.Atop3 := hUA_W
    have h2 : projLeft * (UA_inv * a.Atop3) = Matrix.submatrix W Sum.inl id := hprojW
    rw [h1, h2]
    congr 1
    · congr 1 <;> abel
    · abel
  rw [hER]
  unfold P_E reducedError gaugeForward
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, hcat_mul_vcat, Matrix.mul_add,
    Matrix.neg_mul]
  congr 1
  · abel
  · have hV1 : b.B33 * VB_inv * (b.VB * A33_t) = b.B33 * A33_t := by
      rw [Matrix.mul_assoc b.B33 VB_inv, ← Matrix.mul_assoc VB_inv b.VB, hVB_l, Matrix.one_mul]
    rw [hV1, Matrix.sub_mul, Matrix.mul_assoc (b.B33 * VB_inv) b.B24 X]
    abel

omit [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ]
     [DecidableEq ν] [DecidableEq μ] in
theorem frobNormSq_reducedError (g : GaugeCoords α₁ α₂ β₂ γ ν μ) :
    frobNormSq (reducedError g) =
      (frobNormSq g.U11 + frobNormSq g.U21 + frobNormSq g.U31 +
        frobNormSq g.U12 + frobNormSq g.U22) + frobNormSq (g.Y * g.X) := by
  unfold reducedError
  rw [frobNormSq_fromBlocks, frobNormSq_vcat, frobNormSq_vcat]
  ring

theorem regular_coord_count (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    r * a + (b - r) * a + (M - b) * a + r * (N - a) + (b - r) * (N - a) =
      M * a + b * N - a * b := by
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  zify [hra, haN, hrb, hbM, show a * b ≤ M * a + b * N by nlinarith]
  ring

end BlockGaugeReduction

/-! ============================================================================
## Pillar 3: Elementary Inductive Blow-Up Step, Integrals, and Asymptotic Calculus
============================================================================ -/

section ElementaryBlowUp

/-- Horizontal-block multiplication helper: `[a | B] * [[A₁, A₂], [A₃, A₄]]`. -/
lemma hcat_mul_fromBlocks {m k₁ k₂ n₁ n₂ : Type*} [Fintype k₁] [Fintype k₂]
    (a : Matrix m k₁ ℝ) (B : Matrix m k₂ ℝ)
    (A₁ : Matrix k₁ n₁ ℝ) (A₂ : Matrix k₁ n₂ ℝ)
    (A₃ : Matrix k₂ n₁ ℝ) (A₄ : Matrix k₂ n₂ ℝ) :
    hcat a B * Matrix.fromBlocks A₁ A₂ A₃ A₄ =
      hcat (a * A₁ + B * A₃) (a * A₂ + B * A₄) := by
  ext i j
  cases j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- **Exact Schur-Complement Identity of the Elementary Blow-Up.**
On the principal sector where `X₁₁ = x`, factoring `X = x • [[1, uᵀ], [v, X̃]]` yields
`Y * X = x • ([y₁' | Y₂ * X'] * [[1, uᵀ], [0, I]])`, with `y₁' = y₁ + Y₂ * v` and
`X' = X̃ - v * u`. -/
theorem blowup_matrix_identity {p h' n' : ℕ}
    (x : ℝ)
    (y₁ : Matrix (Fin p) Unit ℝ) (Y₂ : Matrix (Fin p) (Fin h') ℝ)
    (u : Matrix Unit (Fin n') ℝ) (v : Matrix (Fin h') Unit ℝ)
    (Xtilde : Matrix (Fin h') (Fin n') ℝ) :
    let Y : Matrix (Fin p) (Unit ⊕ Fin h') ℝ := hcat y₁ Y₂
    let X : Matrix (Unit ⊕ Fin h') (Unit ⊕ Fin n') ℝ :=
      x • Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) u v Xtilde
    let y₁' : Matrix (Fin p) Unit ℝ := y₁ + Y₂ * v
    let X' : Matrix (Fin h') (Fin n') ℝ := Xtilde - v * u
    let Ru : Matrix (Unit ⊕ Fin n') (Unit ⊕ Fin n') ℝ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) u 0 1
    Y * X = x • (hcat y₁' (Y₂ * X') * Ru) := by
  dsimp only
  rw [Matrix.mul_smul]
  congr 1
  rw [hcat_mul_fromBlocks, hcat_mul_fromBlocks]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.add_mul,
    Matrix.mul_assoc]
  congr 1
  abel

/-- **Uniform Two-Sided Frobenius Norm Bound on the Principal Blow-Up Sector.**
For every `u` with `‖u‖_∞ ≤ 1`,
`(1 / (2(n'+1))) (‖a‖² + ‖B‖²) ≤ ‖[a | B] * [[1, uᵀ], [0, I]]‖² ≤ 2(n'+1) (‖a‖² + ‖B‖²)`. -/
theorem blowup_frobNormSq_bounds {p n' : ℕ}
    (a : Matrix (Fin p) Unit ℝ) (B : Matrix (Fin p) (Fin n') ℝ)
    (u : Matrix Unit (Fin n') ℝ) (hu : ∀ j : Fin n', |u () j| ≤ 1) :
    let Ru : Matrix (Unit ⊕ Fin n') (Unit ⊕ Fin n') ℝ :=
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) u 0 1
    frobNormSq (hcat a B * Ru) ≤ (2 * (n' + 1) : ℝ) * (frobNormSq a + frobNormSq B) ∧
    frobNormSq a + frobNormSq B ≤ (2 * (n' + 1) : ℝ) * frobNormSq (hcat a B * Ru) := by
  dsimp only
  have hprod : hcat a B * Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) u 0 1 =
      hcat a (a * u + B) := by
    rw [hcat_mul_fromBlocks]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
  rw [hprod, frobNormSq_hcat]
  have hu_sq : frobNormSq u ≤ (n' : ℝ) := by
    unfold frobNormSq
    simp only [Fintype.sum_unique]
    calc ∑ j : Fin n', (u () j) ^ 2
        ≤ ∑ _j : Fin n', (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := hu j
          have hsq : |u () j| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (u () j)]
          simpa [sq_abs] using hsq
      _ = (n' : ℝ) := by simp
  have hau : frobNormSq (a * u) ≤ (n' : ℝ) * frobNormSq a := by
    calc frobNormSq (a * u)
        ≤ frobNormSq a * frobNormSq u := frobNormSq_mul_le a u
      _ ≤ frobNormSq a * (n' : ℝ) :=
          mul_le_mul_of_nonneg_left hu_sq (frobNormSq_nonneg a)
      _ = (n' : ℝ) * frobNormSq a := by ring
  have hadd_sq : ∀ (X Y : Matrix (Fin p) (Fin n') ℝ),
      frobNormSq (X + Y) ≤ 2 * frobNormSq X + 2 * frobNormSq Y := by
    intro X Y
    unfold frobNormSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.add_apply]
    nlinarith [sq_nonneg (X i j - Y i j)]
  have ha_nn : 0 ≤ frobNormSq a := frobNormSq_nonneg a
  have hB_nn : 0 ≤ frobNormSq B := frobNormSq_nonneg B
  have hAB_nn : 0 ≤ frobNormSq (a * u + B) := frobNormSq_nonneg (a * u + B)
  have hn_nn : (0 : ℝ) ≤ n' := Nat.cast_nonneg n'
  constructor
  · have h1 := hadd_sq (a * u) B
    nlinarith
  · have hB_eq : B = (a * u + B) + (-(a * u)) := by abel
    have hneg : frobNormSq (-(a * u)) = frobNormSq (a * u) := by
      unfold frobNormSq; simp
    have h2 : frobNormSq B ≤ 2 * frobNormSq (a * u + B) + 2 * frobNormSq (a * u) := by
      calc frobNormSq B = frobNormSq ((a * u + B) + (-(a * u))) := by rw [← hB_eq]
        _ ≤ 2 * frobNormSq (a * u + B) + 2 * frobNormSq (-(a * u)) := hadd_sq _ _
        _ = 2 * frobNormSq (a * u + B) + 2 * frobNormSq (a * u) := by rw [hneg]
    nlinarith

/-- **Exact 1D Blow-Up Pole Integral.**
For every `h, n : ℕ` and real `s > -(h * n) / 2`,
`∫ x in (0 : ℝ)..1, x ^ (2 * s + h * n - 1) = 1 / (2 * s + h * n)`. -/
theorem blowup_integral_1d (h n : ℕ) (s : ℝ) (hs : -(h * n : ℝ) / 2 < s) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * s + (h * n : ℝ) - 1) = 1 / (2 * s + (h * n : ℝ)) := by
  have hexp : (-1 : ℝ) < 2 * s + (h * n : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < 2 * s + (h * n : ℝ) := by linarith
  rw [integral_rpow (Or.inl hexp)]
  have h1 : (2 * s + (h * n : ℝ) - 1 + 1) = 2 * s + (h * n : ℝ) := by ring
  rw [h1, Real.one_rpow, Real.zero_rpow (ne_of_gt hpos), sub_zero]

/-- Two-sided real growth as `s ↓ -lam`. Meromorphic continuation and a Laurent
expansion are outside this predicate. -/
def HasZetaPole (f : ℝ → ℝ) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧
  ∃ δ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ s, -lam < s → s < -lam + δ →
    c₁ / (s + lam) ^ m ≤ f s ∧ f s ≤ c₂ / (s + lam) ^ m

/-- Two-sided comparability preserves `(lam, m)`. -/
theorem hasZetaPole_congr_bounds {f g : ℝ → ℝ} {lam : ℝ} {m : ℕ}
    (hf : HasZetaPole f lam m) (a₁ a₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hfg : ∀ s, -lam < s → a₁ * f s ≤ g s ∧ g s ≤ a₂ * f s) :
    HasZetaPole g lam m := by
  rcases hf with ⟨hm, δ, hδ, c₁, hc₁, c₂, hc₂, hbound⟩
  refine ⟨hm, δ, hδ, a₁ * c₁, mul_pos ha₁ hc₁, a₂ * c₂, mul_pos ha₂ hc₂, fun s hs1 hs2 => ?_⟩
  rcases hbound s hs1 hs2 with ⟨hf1, hf2⟩
  rcases hfg s hs1 with ⟨hg1, hg2⟩
  constructor
  · calc a₁ * c₁ / (s + lam) ^ m = a₁ * (c₁ / (s + lam) ^ m) := by ring
      _ ≤ a₁ * f s := mul_le_mul_of_nonneg_left hf1 (le_of_lt ha₁)
      _ ≤ g s := hg1
  · calc g s ≤ a₂ * f s := hg2
      _ ≤ a₂ * (c₂ / (s + lam) ^ m) := mul_le_mul_of_nonneg_left hf2 (le_of_lt ha₂)
      _ = a₂ * c₂ / (s + lam) ^ m := by ring

/-- Uniqueness of pole order `m` at a fixed real pole `-lam`. -/
theorem hasZetaPole_order_unique {f : ℝ → ℝ} {lam : ℝ} {m₁ m₂ : ℕ}
    (h1 : HasZetaPole f lam m₁) (h2 : HasZetaPole f lam m₂) : m₁ = m₂ := by
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  rcases h1 with ⟨_, δ₁, hδ₁, c₁, hc₁, c₂, hc₂, hb1⟩
  rcases h2 with ⟨_, δ₂, hδ₂, d₁, hd₁, d₂, hd₂, hb2⟩
  let t : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (1 / 2) (d₁ / (2 * c₂)))
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂))
      (lt_min (by norm_num) (div_pos hd₁ (by linarith)))
  have ht1 : t < δ₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have ht2 : t < δ₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have ht_le_half : t ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_ratio : t ≤ d₁ / (2 * c₂) := le_trans (min_le_right _ _) (min_le_right _ _)
  let s := -lam + t
  have hs1 : -lam < s := by dsimp [s]; linarith
  have h1s := (hb1 s hs1 (by dsimp [s]; linarith)).2
  have h2s := (hb2 s hs1 (by dsimp [s]; linarith)).1
  have hst : s + lam = t := by dsimp [s]; ring
  rw [hst] at h1s h2s
  have hle : d₁ / t ^ m₂ ≤ c₂ / t ^ m₁ := le_trans h2s h1s
  have htm2_pos : 0 < t ^ m₂ := pow_pos ht_pos m₂
  have htm1_pos : 0 < t ^ m₁ := pow_pos ht_pos m₁
  have hmul : d₁ * t ^ m₁ ≤ c₂ * t ^ m₂ := by
    have := (div_le_div_iff₀ htm2_pos htm1_pos).mp hle
    linarith
  have hdiff : 1 ≤ m₂ - m₁ := by omega
  have hpow : t ^ (m₂ - m₁) ≤ t := by
    have hsplit : m₂ - m₁ = (m₂ - m₁ - 1) + 1 := by omega
    rw [hsplit, pow_succ]
    have hle1 : t ^ (m₂ - m₁ - 1) ≤ 1 := pow_le_one₀ (le_of_lt ht_pos) (by linarith)
    nlinarith
  have hpow_eq : t ^ m₂ = t ^ m₁ * t ^ (m₂ - m₁) := by
    rw [← pow_add, show m₁ + (m₂ - m₁) = m₂ by omega]
  rw [hpow_eq] at hmul
  have hcancel : d₁ ≤ c₂ * t ^ (m₂ - m₁) := by
    nlinarith [htm1_pos]
  have hct : c₂ * t ≤ d₁ / 2 := by
    have := mul_le_mul_of_nonneg_left ht_le_ratio (le_of_lt hc₂)
    have heq : c₂ * (d₁ / (2 * c₂)) = d₁ / 2 := by field_simp
    linarith
  nlinarith

/-- **Pole-Multiplication Rule for the Inductive Blow-Up Step.**
Multiplying `(s + λ₁)⁻¹` by a function `J(s)` with pole `(λ₂, m₂)` that stays bounded between
positive constants on `(-λ₂, 0]` produces exact pole `(min λ₁ λ₂, m')` with
`m' = 1` if `λ₁ < λ₂`, `m₂` if `λ₁ > λ₂`, and `1 + m₂` if `λ₁ = λ₂`. -/
theorem hasZetaPole_mul_simple_pole {J : ℝ → ℝ} {lam₁ lam₂ : ℝ} {m₂ : ℕ}
    (hJ : HasZetaPole J lam₂ m₂)
    (hJ_reg : ∀ s₀, -lam₂ < s₀ → ∃ δ₀ > 0, ∃ b₁ > 0, ∃ b₂ > 0,
      ∀ s, s₀ < s → s < s₀ + δ₀ → b₁ ≤ J s ∧ J s ≤ b₂) :
    HasZetaPole (fun s => (1 / (s + lam₁)) * J s) (min lam₁ lam₂)
      (if lam₁ < lam₂ then 1 else if lam₂ < lam₁ then m₂ else 1 + m₂) := by
  by_cases hlt : lam₁ < lam₂
  · rw [if_pos hlt, min_eq_left (le_of_lt hlt)]
    rcases hJ_reg (-lam₁) (by linarith) with ⟨δ₀, hδ₀, b₁, hb₁, b₂, hb₂, hb⟩
    refine ⟨le_refl 1, δ₀, hδ₀, b₁, hb₁, b₂, hb₂, fun s hs1 hs2 => ?_⟩
    rcases hb s hs1 hs2 with ⟨h1, h2⟩
    have hpos : 0 < s + lam₁ := by linarith
    have hinv_nn : 0 ≤ 1 / (s + lam₁) := le_of_lt (one_div_pos.mpr hpos)
    simp only [pow_one]
    constructor
    · calc b₁ / (s + lam₁) = (1 / (s + lam₁)) * b₁ := by ring
        _ ≤ (1 / (s + lam₁)) * J s := mul_le_mul_of_nonneg_left h1 hinv_nn
    · calc (1 / (s + lam₁)) * J s ≤ (1 / (s + lam₁)) * b₂ := mul_le_mul_of_nonneg_left h2 hinv_nn
        _ = b₂ / (s + lam₁) := by ring
  · rw [if_neg hlt]
    by_cases hgt : lam₂ < lam₁
    · rw [if_pos hgt, min_eq_right (le_of_lt hgt)]
      rcases hJ with ⟨hm₂, δ, hδ, c₁, hc₁, c₂, hc₂, hb⟩
      let Δ := lam₁ - lam₂
      have hΔ : 0 < Δ := by dsimp [Δ]; linarith
      let δ' := min δ Δ
      have hδ' : 0 < δ' := lt_min hδ hΔ
      refine ⟨hm₂, δ', hδ', c₁ / (2 * Δ), div_pos hc₁ (by linarith), c₂ / Δ, div_pos hc₂ hΔ,
        fun s hs1 hs2 => ?_⟩
      have hs_δ : s < -lam₂ + δ := lt_of_lt_of_le hs2 (by linarith [min_le_left δ Δ])
      rcases hb s hs1 hs_δ with ⟨hJ1, hJ2⟩
      have hden1 : Δ < s + lam₁ := by dsimp [Δ]; linarith
      have hden2 : s + lam₁ < 2 * Δ := by
        have : s < -lam₂ + Δ := lt_of_lt_of_le hs2 (by linarith [min_le_right δ Δ])
        dsimp [Δ] at this ⊢; linarith
      have hinv1 : 1 / (2 * Δ) ≤ 1 / (s + lam₁) :=
        one_div_le_one_div_of_le (by linarith) (le_of_lt hden2)
      have hinv2 : 1 / (s + lam₁) ≤ 1 / Δ :=
        one_div_le_one_div_of_le hΔ (le_of_lt hden1)
      have hinv_nn : 0 ≤ 1 / (s + lam₁) := le_of_lt (one_div_pos.mpr (by linarith))
      have hpow_pos : 0 < (s + lam₂) ^ m₂ := pow_pos (by linarith) m₂
      constructor
      · calc c₁ / (2 * Δ) / (s + lam₂) ^ m₂
            = (1 / (2 * Δ)) * (c₁ / (s + lam₂) ^ m₂) := by ring
          _ ≤ (1 / (s + lam₁)) * (c₁ / (s + lam₂) ^ m₂) :=
              mul_le_mul_of_nonneg_right hinv1 (le_of_lt (div_pos hc₁ hpow_pos))
          _ ≤ (1 / (s + lam₁)) * J s :=
              mul_le_mul_of_nonneg_left hJ1 hinv_nn
      · calc (1 / (s + lam₁)) * J s
            ≤ (1 / (s + lam₁)) * (c₂ / (s + lam₂) ^ m₂) :=
              mul_le_mul_of_nonneg_left hJ2 hinv_nn
          _ ≤ (1 / Δ) * (c₂ / (s + lam₂) ^ m₂) :=
              mul_le_mul_of_nonneg_right hinv2 (le_of_lt (div_pos hc₂ hpow_pos))
          _ = c₂ / Δ / (s + lam₂) ^ m₂ := by ring
    · rw [if_neg hgt]
      have heq : lam₁ = lam₂ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [min_self]
      rcases hJ with ⟨hm₂, δ, hδ, c₁, hc₁, c₂, hc₂, hb⟩
      refine ⟨by omega, δ, hδ, c₁, hc₁, c₂, hc₂, fun s hs1 hs2 => ?_⟩
      rcases hb s hs1 hs2 with ⟨hJ1, hJ2⟩
      have hpos : 0 < s + lam₁ := by linarith
      have hinv_nn : 0 ≤ 1 / (s + lam₁) := le_of_lt (one_div_pos.mpr hpos)
      have hpow : (s + lam₁) ^ (1 + m₂) = (s + lam₁) * (s + lam₁) ^ m₂ := by
        rw [add_comm 1 m₂, pow_succ, mul_comm]
      rw [hpow]
      constructor
      · calc c₁ / ((s + lam₁) * (s + lam₁) ^ m₂)
            = (1 / (s + lam₁)) * (c₁ / (s + lam₁) ^ m₂) := by field_simp
          _ ≤ (1 / (s + lam₁)) * J s :=
              mul_le_mul_of_nonneg_left hJ1 hinv_nn
      · calc (1 / (s + lam₁)) * J s
            ≤ (1 / (s + lam₁)) * (c₂ / (s + lam₁) ^ m₂) :=
              mul_le_mul_of_nonneg_left hJ2 hinv_nn
          _ = c₂ / ((s + lam₁) * (s + lam₁) ^ m₂) := by field_simp

/-- Two-sided sublevel-volume asymptotic `V(t) ≍ t^lam * (log(1/t))^(m - 1)` as `t ↓ 0`. -/
def HasVolAsymp (V : ℝ → ℝ) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧
  ∃ t₀ > 0, t₀ < 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ t, 0 < t → t < t₀ →
    c₁ * t ^ lam * (Real.log (1 / t)) ^ (m - 1) ≤ V t ∧
    V t ≤ c₂ * t ^ lam * (Real.log (1 / t)) ^ (m - 1)

/-- **Uniqueness of Sublevel-Volume Pair `(lam, m)`.** -/
theorem hasVolAsymp_unique {V : ℝ → ℝ} {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (h1 : HasVolAsymp V lam₁ m₁) (h2 : HasVolAsymp V lam₂ m₂) :
    lam₁ = lam₂ ∧ m₁ = m₂ := by
  rcases h1 with ⟨hm₁, t₁, ht₁_pos, ht₁_lt, c₁, hc₁, c₂, hc₂, hb1⟩
  rcases h2 with ⟨hm₂, t₂, ht₂_pos, ht₂_lt, d₁, hd₁, d₂, hd₂, hb2⟩
  -- First prove lam₁ = lam₂ using (log x)^k / x^ε → 0
  have hlam : lam₁ = lam₂ := by
    by_contra hne
    wlog hlt : lam₁ < lam₂ generalizing lam₁ lam₂ m₁ m₂ c₁ c₂ d₁ d₂ t₁ t₂
    · exact this hm₂ t₂ ht₂_pos ht₂_lt d₁ hd₁ d₂ hd₂ hb2 hm₁ t₁ ht₁_pos ht₁_lt c₁ hc₁ c₂ hc₂ hb1
        (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    -- Let ε = lam₂ - lam₁ > 0. For x = 1/t → +∞, d₂ * (log x)^(m₂-1) / x^ε → 0,
    -- contradicting c₁ ≤ d₂ * (log x)^(m₂-1) / x^ε.
    set ε := lam₂ - lam₁
    have hε : 0 < ε := by dsimp [ε]; linarith
    have htend : Filter.Tendsto (fun y : ℝ => Real.log y ^ (m₂ - 1) / y)
        Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (m₂ - 1) one_ne_zero
    -- Substitute y = x^ε; log(x^ε) = ε * log x, so (log x)^(m₂-1) / x^ε = ε^(-(m₂-1)) * (log y)^(m₂-1) / y → 0
    have hev := (Metric.tendsto_atTop.mp htend) (c₁ * ε ^ (m₂ - 1) / (2 * d₂)) (by positivity)
    rcases hev with ⟨Y, hY⟩
    let M : ℝ := max (max (Real.exp 1) (max (2 / t₁) (2 / t₂))) ((max Y 2) ^ (1 / ε) + 1)
    have hM_gt_e : Real.exp 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le (Real.exp_pos 1) hM_gt_e
    have hM_gt_t1 : 2 / t₁ ≤ M :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hM_gt_t2 : 2 / t₂ ≤ M :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hM_gt_Y : (max Y 2) ^ (1 / ε) < M := by
      have : (max Y 2) ^ (1 / ε) + 1 ≤ M := le_max_right _ _
      linarith
    let t := 1 / M
    have ht_pos : 0 < t := one_div_pos.mpr hM_pos
    have ht_lt_t1 : t < t₁ := by
      dsimp [t]; rw [div_lt_iff₀ hM_pos]
      have : 2 ≤ t₁ * M := (div_le_iff₀ ht₁_pos).mp hM_gt_t1 |>.trans_eq (mul_comm M t₁)
      linarith
    have ht_lt_t2 : t < t₂ := by
      dsimp [t]; rw [div_lt_iff₀ hM_pos]
      have : 2 ≤ t₂ * M := (div_le_iff₀ ht₂_pos).mp hM_gt_t2 |>.trans_eq (mul_comm M t₂)
      linarith
    have h1t := (hb1 t ht_pos ht_lt_t1).1
    have h2t := (hb2 t ht_pos ht_lt_t2).2
    have hcmp : c₁ * t ^ lam₁ * (Real.log (1 / t)) ^ (m₁ - 1) ≤
        d₂ * t ^ lam₂ * (Real.log (1 / t)) ^ (m₂ - 1) := le_trans h1t h2t
    have h1divt : 1 / t = M := by dsimp [t]; field_simp
    rw [h1divt] at hcmp
    have hlogM_ge_1 : 1 ≤ Real.log M := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hM_gt_e
    have hlog_pow1 : 1 ≤ (Real.log M) ^ (m₁ - 1) := one_le_pow₀ hlogM_ge_1
    have hpow_ratio : t ^ lam₂ = t ^ lam₁ * M ^ (-ε) := by
      have hMeps : M ^ (-ε) = t ^ ε := by
        dsimp [t]; rw [one_div, Real.inv_rpow (le_of_lt hM_pos), Real.rpow_neg (le_of_lt hM_pos)]
      rw [hMeps, ← Real.rpow_add ht_pos]; congr 1; dsimp [ε]; ring
    rw [hpow_ratio] at hcmp
    have ht_pow_pos : 0 < t ^ lam₁ := Real.rpow_pos_of_pos ht_pos lam₁
    have hMeps_pos : 0 < M ^ ε := Real.rpow_pos_of_pos hM_pos ε
    have hlow : c₁ ≤ d₂ * (Real.log M) ^ (m₂ - 1) / M ^ ε := by
      have hstep : c₁ * 1 ≤ d₂ * M ^ (-ε) * (Real.log M) ^ (m₂ - 1) := by
        have hstep0 : c₁ * t ^ lam₁ * 1 ≤ c₁ * t ^ lam₁ * (Real.log M) ^ (m₁ - 1) :=
          mul_le_mul_of_nonneg_left hlog_pow1 (by positivity)
        have hstep1 := le_trans hstep0 hcmp
        nlinarith [ht_pow_pos]
      rw [Real.rpow_neg (le_of_lt hM_pos)] at hstep
      have heq : d₂ * (M ^ ε)⁻¹ * (Real.log M) ^ (m₂ - 1) =
          d₂ * (Real.log M) ^ (m₂ - 1) / M ^ ε := by ring
      linarith
    -- Now apply hY at y = M^ε ≥ max Y 2 ≥ Y
    have hy_ge : Y ≤ M ^ ε := by
      have hmax_pos : 0 < max Y 2 := lt_of_lt_of_le (by norm_num) (le_max_right Y 2)
      have hstep : max Y 2 = ((max Y 2) ^ (1 / ε)) ^ ε := by
        rw [← Real.rpow_mul (le_of_lt hmax_pos), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
      have hle : max Y 2 ≤ M ^ ε := by
        rw [hstep]
        exact Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hmax_pos _)) (le_of_lt hM_gt_Y)
          (le_of_lt hε)
      exact le_trans (le_max_left Y 2) hle
    have hy_bound := hY (M ^ ε) hy_ge
    rw [Real.dist_eq, sub_zero, Real.log_rpow hM_pos, mul_pow] at hy_bound
    have hnn : 0 ≤ ε ^ (m₂ - 1) * Real.log M ^ (m₂ - 1) / M ^ ε := by
      have : 0 ≤ Real.log M := by linarith
      positivity
    rw [abs_of_nonneg hnn] at hy_bound
    have hupper : d₂ * (Real.log M) ^ (m₂ - 1) / M ^ ε < c₁ / 2 := by
      have hεpow : 0 < ε ^ (m₂ - 1) := pow_pos hε _
      have hmul := mul_lt_mul_of_pos_left hy_bound (div_pos hd₂ hεpow)
      have hlhs : d₂ / ε ^ (m₂ - 1) * (ε ^ (m₂ - 1) * Real.log M ^ (m₂ - 1) / M ^ ε) =
          d₂ * Real.log M ^ (m₂ - 1) / M ^ ε := by field_simp
      have hrhs : d₂ / ε ^ (m₂ - 1) * (c₁ * ε ^ (m₂ - 1) / (2 * d₂)) = c₁ / 2 := by field_simp
      linarith
    linarith
  refine ⟨hlam, ?_⟩
  subst hlam
  by_contra hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂ c₁ c₂ d₁ d₂ t₁ t₂
  · exact this hm₂ t₂ ht₂_pos ht₂_lt d₁ hd₁ d₂ hd₂ hb2 hm₁ t₁ ht₁_pos ht₁_lt c₁ hc₁ c₂ hc₂ hb1
      (Ne.symm hne) (by omega)
  let L : ℝ := max (max 2 (2 * c₂ / d₁)) (max (Real.log (2 / t₁) + 1) (Real.log (2 / t₂) + 1))
  let t : ℝ := Real.exp (-L)
  have hL_ge2 : 2 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_ge_ratio : 2 * c₂ / d₁ ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht_pos : 0 < t := Real.exp_pos (-L)
  have ht_lt_t1 : t < t₁ := by
    have h1 : Real.log (2 / t₁) < L := by
      have := le_trans (le_max_left _ _) (le_max_right (max 2 (2 * c₂ / d₁))
        (max (Real.log (2 / t₁) + 1) (Real.log (2 / t₂) + 1)))
      linarith
    have h2 : 2 / t₁ < Real.exp L := by
      rw [← Real.exp_log (div_pos (by norm_num) ht₁_pos)]
      exact Real.exp_lt_exp.mpr h1
    dsimp [t]; rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp L := Real.exp_pos L
    have : 2 < t₁ * Real.exp L := (div_lt_iff₀ ht₁_pos).mp h2 |>.trans_eq (mul_comm _ _)
    rw [inv_lt_iff_one_lt_mul₀' hexp_pos]; linarith
  have ht_lt_t2 : t < t₂ := by
    have h1 : Real.log (2 / t₂) < L := by
      have := le_trans (le_max_right _ _) (le_max_right (max 2 (2 * c₂ / d₁))
        (max (Real.log (2 / t₁) + 1) (Real.log (2 / t₂) + 1)))
      linarith
    have h2 : 2 / t₂ < Real.exp L := by
      rw [← Real.exp_log (div_pos (by norm_num) ht₂_pos)]
      exact Real.exp_lt_exp.mpr h1
    dsimp [t]; rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp L := Real.exp_pos L
    have : 2 < t₂ * Real.exp L := (div_lt_iff₀ ht₂_pos).mp h2 |>.trans_eq (mul_comm _ _)
    rw [inv_lt_iff_one_lt_mul₀' hexp_pos]; linarith
  have h1t := (hb1 t ht_pos ht_lt_t1).2
  have h2t := (hb2 t ht_pos ht_lt_t2).1
  have hcmp : d₁ * t ^ lam₁ * (Real.log (1 / t)) ^ (m₂ - 1) ≤
      c₂ * t ^ lam₁ * (Real.log (1 / t)) ^ (m₁ - 1) := le_trans h2t h1t
  have hlogt : Real.log (1 / t) = L := by
    dsimp [t]; rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  rw [hlogt] at hcmp
  have htpow : 0 < t ^ lam₁ := Real.rpow_pos_of_pos ht_pos lam₁
  have hL_pos : 0 < L := by linarith
  have hLpow_pos : 0 < L ^ (m₁ - 1) := pow_pos hL_pos _
  have hpow_eq : L ^ (m₂ - 1) = L ^ (m₁ - 1) * L ^ (m₂ - m₁) := by
    rw [← pow_add, show m₁ - 1 + (m₂ - m₁) = m₂ - 1 by omega]
  rw [hpow_eq] at hcmp
  have hL_diff : L ≤ L ^ (m₂ - m₁) := by
    have hsplit : m₂ - m₁ = (m₂ - m₁ - 1) + 1 := by omega
    rw [hsplit, pow_succ]
    have hge1 : 1 ≤ L ^ (m₂ - m₁ - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcancel : d₁ * L ^ (m₂ - m₁) ≤ c₂ := by
    have h1 : d₁ * L ^ (m₂ - m₁) * (t ^ lam₁ * L ^ (m₁ - 1)) ≤
        c₂ * (t ^ lam₁ * L ^ (m₁ - 1)) := by linarith
    have hpos : 0 < t ^ lam₁ * L ^ (m₁ - 1) := mul_pos htpow hLpow_pos
    nlinarith
  have hdL : 2 * c₂ ≤ d₁ * L := by
    have := mul_le_mul_of_nonneg_left hL_ge_ratio (le_of_lt hd₁)
    have heq : d₁ * (2 * c₂ / d₁) = 2 * c₂ := by field_simp
    linarith
  nlinarith

/-- **Sum Rule for Sublevel Volumes of Independent Variables.**
If `V₁(t/2) * V₂(t/2) ≤ V(t) ≤ V₁(t) * V₂(t)` near `t = 0`, then
`HasVolAsymp V (lam₁ + lam₂) (m₁ + m₂ - 1)`. -/
theorem hasVolAsymp_sum_rule {V V₁ V₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ} {m₁ m₂ : ℕ}
    (h1 : HasVolAsymp V₁ lam₁ m₁) (h2 : HasVolAsymp V₂ lam₂ m₂)
    (hV : ∃ δ > 0, ∀ t, 0 < t → t < δ → V₁ (t / 2) * V₂ (t / 2) ≤ V t ∧ V t ≤ V₁ t * V₂ t) :
    HasVolAsymp V (lam₁ + lam₂) (m₁ + m₂ - 1) := by
  rcases h1 with ⟨hm₁, t₁, ht₁_pos, ht₁_lt, c₁, hc₁, c₂, hc₂, hb1⟩
  rcases h2 with ⟨hm₂, t₂, ht₂_pos, ht₂_lt, d₁, hd₁, d₂, hd₂, hb2⟩
  rcases hV with ⟨δ, hδ, hVb⟩
  let t₀ := min (min t₁ t₂) (min δ (1 / 4))
  have ht₀_pos : 0 < t₀ := lt_min (lt_min ht₁_pos ht₂_pos) (lt_min hδ (by norm_num))
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
  refine ⟨by omega, t₀, ht₀_pos, ht₀_lt1,
    c₁ * d₁ * (1 / 2) ^ (lam₁ + lam₂), by positivity,
    c₂ * d₂, mul_pos hc₂ hd₂, fun t ht_pos ht_lt => ?_⟩
  have ht_t1 : t < t₁ := lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht_t2 : t < t₂ := lt_of_lt_of_le ht_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht_δ : t < δ := lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_q : t < 1 / 4 := lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have ht2_pos : 0 < t / 2 := half_pos ht_pos
  rcases hVb t ht_pos ht_δ with ⟨hV_lo, hV_hi⟩
  have h1_lo := (hb1 (t / 2) ht2_pos (by linarith)).1
  have h2_lo := (hb2 (t / 2) ht2_pos (by linarith)).1
  have h1_hi := (hb1 t ht_pos ht_t1).2
  have h2_hi := (hb2 t ht_pos ht_t2).2
  have hlog_ge : Real.log (1 / t) ≤ Real.log (1 / (t / 2)) :=
    Real.log_le_log (by positivity) (by rw [div_le_div_iff₀ ht_pos ht2_pos]; linarith)
  have hlog_pos : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht_pos]; linarith)
  have hpow_exp : m₁ + m₂ - 1 - 1 = (m₁ - 1) + (m₂ - 1) := by omega
  rw [hpow_exp, pow_add, Real.rpow_add ht_pos]
  constructor
  · have hpow1 : (Real.log (1 / t)) ^ (m₁ - 1) ≤ (Real.log (1 / (t / 2))) ^ (m₁ - 1) :=
      pow_le_pow_left₀ hlog_pos hlog_ge _
    have hpow2 : (Real.log (1 / t)) ^ (m₂ - 1) ≤ (Real.log (1 / (t / 2))) ^ (m₂ - 1) :=
      pow_le_pow_left₀ hlog_pos hlog_ge _
    have hhalf : (t / 2) ^ lam₁ * (t / 2) ^ lam₂ =
        (1 / 2 : ℝ) ^ (lam₁ + lam₂) * (t ^ lam₁ * t ^ lam₂) := by
      have h1h : (t / 2) ^ lam₁ = (1 / 2 : ℝ) ^ lam₁ * t ^ lam₁ := by
        rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (le_of_lt ht_pos)]; simp
      have h2h : (t / 2) ^ lam₂ = (1 / 2 : ℝ) ^ lam₂ * t ^ lam₂ := by
        rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (le_of_lt ht_pos)]; simp
      rw [h1h, h2h, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    have hnn1 : 0 ≤ c₁ * (t / 2) ^ lam₁ * Real.log (1 / t) ^ (m₁ - 1) := by positivity
    have hnn2 : 0 ≤ d₁ * (t / 2) ^ lam₂ * Real.log (1 / t) ^ (m₂ - 1) := by positivity
    have h1' : c₁ * (t / 2) ^ lam₁ * Real.log (1 / t) ^ (m₁ - 1) ≤ V₁ (t / 2) :=
      le_trans (mul_le_mul_of_nonneg_left hpow1 (by positivity)) h1_lo
    have h2' : d₁ * (t / 2) ^ lam₂ * Real.log (1 / t) ^ (m₂ - 1) ≤ V₂ (t / 2) :=
      le_trans (mul_le_mul_of_nonneg_left hpow2 (by positivity)) h2_lo
    calc c₁ * d₁ * (1 / 2) ^ (lam₁ + lam₂) * (t ^ lam₁ * t ^ lam₂) *
          (Real.log (1 / t) ^ (m₁ - 1) * Real.log (1 / t) ^ (m₂ - 1))
        = c₁ * d₁ * ((1 / 2) ^ (lam₁ + lam₂) * (t ^ lam₁ * t ^ lam₂)) *
          (Real.log (1 / t) ^ (m₁ - 1) * Real.log (1 / t) ^ (m₂ - 1)) := by ring
      _ = (c₁ * (t / 2) ^ lam₁ * Real.log (1 / t) ^ (m₁ - 1)) *
          (d₁ * (t / 2) ^ lam₂ * Real.log (1 / t) ^ (m₂ - 1)) := by
            rw [← hhalf]; ring
      _ ≤ V₁ (t / 2) * V₂ (t / 2) := mul_le_mul h1' h2' hnn2 (le_trans hnn1 h1')
      _ ≤ V t := hV_lo
  · have hV1_nn : 0 ≤ V₁ t := le_trans (by positivity) (hb1 t ht_pos ht_t1).1
    have hV2_nn : 0 ≤ V₂ t := le_trans (by positivity) (hb2 t ht_pos ht_t2).1
    calc V t ≤ V₁ t * V₂ t := hV_hi
      _ ≤ (c₂ * t ^ lam₁ * Real.log (1 / t) ^ (m₁ - 1)) *
          (d₂ * t ^ lam₂ * Real.log (1 / t) ^ (m₂ - 1)) :=
          mul_le_mul h1_hi h2_hi hV2_nn (by positivity)
      _ = c₂ * d₂ * (t ^ lam₁ * t ^ lam₂) *
          (Real.log (1 / t) ^ (m₁ - 1) * Real.log (1 / t) ^ (m₂ - 1)) := by ring

end ElementaryBlowUp

/-! ============================================================================
## Pillar 4: Recursive Table, Exact 4-Case Closed Form, AW Recovery, Minimizing Strata
============================================================================ -/

section LocalTableAndMinimizingStrata

/-- Residual quadratic `c_t(p, n, h) = (h - t)(n - t) + p * t` on `0 ≤ t ≤ min h n`. -/
def ct (p n h t : ℕ) : ℕ := (h - t) * (n - t) + p * t

/-- Minimum of `c_t` over `0 ≤ t ≤ min h n`. -/
def minCt (p n h : ℕ) : ℕ :=
  ((Finset.range (min h n + 1)).image (ct p n h)).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)

/-- Multiplicity: count of integers `t ∈ [0, min h n]` attaining `minCt p n h`. -/
def multCt (p n h : ℕ) : ℕ :=
  ((Finset.range (min h n + 1)).filter (fun t => ct p n h t = minCt p n h)).card

/-- Exact blow-up shift identity `c_{t+1}(p, n+1, h+1) = p + c_t(p, n, h)`. -/
theorem ct_succ_shift (p n h t : ℕ) :
    ct p (n + 1) (h + 1) (t + 1) = p + ct p n h t := by
  unfold ct
  simp only [Nat.succ_sub_succ_eq_sub]
  ring

/-- Recursive blow-up pair `(2 * λ₀(p, n, h), m₀(p, n, h))` directly produced by the
inductive matrix blow-up (for `p, n, h ≥ 1`, and returning `(0, 1)` when `h = 0 ∨ n = 0`). -/
def blowupPair (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | _, 0 => (0, 1)
  | 1, h + 1 =>
    let lam1 := h + 1
    let lam2 := p
    if lam1 < lam2 then (lam1, 1)
    else if lam2 < lam1 then (lam2, 1)
    else (lam1, 2)
  | n + 1, 1 =>
    let lam1 := n + 1
    let lam2 := p
    if lam1 < lam2 then (lam1, 1)
    else if lam2 < lam1 then (lam2, 1)
    else (lam1, 2)
  | n + 2, h + 2 =>
    let sub := blowupPair p (n + 1) (h + 1)
    let lam1 := (h + 2) * (n + 2)
    let lam2 := p + sub.1
    if lam1 < lam2 then (lam1, 1)
    else if lam2 < lam1 then (lam2, sub.2)
    else (lam1, 1 + sub.2)

lemma minCt_le (p n h t : ℕ) (ht : t ≤ min h n) : minCt p n h ≤ ct p n h t := by
  unfold minCt
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)

lemma exists_eq_minCt (p n h : ℕ) : ∃ t ≤ min h n, ct p n h t = minCt p n h := by
  have hmem := Finset.min'_mem ((Finset.range (min h n + 1)).image (ct p n h))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  rcases Finset.mem_image.mp hmem with ⟨t, ht, hct⟩
  exact ⟨t, Nat.lt_succ_iff.mp (Finset.mem_range.mp ht), hct⟩

/-- Helper: splitting `range (k + 2)` into `{0}` and `{t + 1 | t ∈ range (k + 1)}`. -/
lemma minCt_succ_step (p n h : ℕ) :
    minCt p (n + 1) (h + 1) = min ((h + 1) * (n + 1)) (p + minCt p n h) := by
  apply le_antisymm
  · apply le_min
    · have h0 := minCt_le p (n + 1) (h + 1) 0 (Nat.zero_le _)
      simpa [ct] using h0
    · rcases exists_eq_minCt p n h with ⟨t, ht, hct⟩
      have h1 := minCt_le p (n + 1) (h + 1) (t + 1) (by omega)
      rw [ct_succ_shift, hct] at h1
      exact h1
  · rcases exists_eq_minCt p (n + 1) (h + 1) with ⟨t, ht, hct⟩
    rw [← hct]
    cases t with
    | zero =>
      simp only [ct, Nat.sub_zero, mul_zero, add_zero]
      exact min_le_left _ _
    | succ t' =>
      rw [ct_succ_shift]
      exact le_trans (min_le_right _ _) (Nat.add_le_add_left (minCt_le p n h t' (by omega)) p)

lemma multCt_succ_step (p n h : ℕ) :
    let m1 := (h + 1) * (n + 1)
    let m2 := p + minCt p n h
    multCt p (n + 1) (h + 1) =
      if m1 < m2 then 1 else if m2 < m1 then multCt p n h else 1 + multCt p n h := by
  dsimp only
  have hmin := minCt_succ_step p n h
  have hrange : Finset.range (min (h + 1) (n + 1) + 1) =
      insert 0 ((Finset.range (min h n + 1)).image Nat.succ) := by
    have hmin_eq : min (h + 1) (n + 1) = min h n + 1 := by omega
    rw [hmin_eq, Finset.range_add_one]
    ext x
    simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_image]
    cases x with
    | zero => simp
    | succ k =>
      constructor
      · intro hk; right; exact ⟨k, by omega, rfl⟩
      · rintro (h0 | ⟨a, ha, hka⟩)
        · omega
        · omega
  unfold multCt
  rw [hrange, Finset.filter_insert]
  have h0_not_mem : (0 : ℕ) ∉ (Finset.range (min h n + 1)).image Nat.succ := by
    simp
  have hct0 : ct p (n + 1) (h + 1) 0 = (h + 1) * (n + 1) := by simp [ct]
  have hfilter_img : ∀ v : ℕ,
      (((Finset.range (min h n + 1)).image Nat.succ).filter
        (fun t => ct p (n + 1) (h + 1) t = v)).card =
      ((Finset.range (min h n + 1)).filter
        (fun t => p + ct p n h t = v)).card := by
    intro v
    rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
    congr 1; ext t; simp [ct_succ_shift]
  by_cases hlt : (h + 1) * (n + 1) < p + minCt p n h
  · rw [if_pos hlt, hmin, min_eq_left (le_of_lt hlt), hct0, if_pos rfl,
      Finset.card_insert_of_notMem (fun hm => h0_not_mem (Finset.mem_filter.mp hm).1), hfilter_img]
    have hempty : ((Finset.range (min h n + 1)).filter
        (fun t => p + ct p n h t = (h + 1) * (n + 1))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht
      have hge := minCt_le p n h t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      omega
    rw [hempty]
  · rw [if_neg hlt]
    by_cases hgt : p + minCt p n h < (h + 1) * (n + 1)
    · rw [if_pos hgt, hmin, min_eq_right (le_of_lt hgt), hct0, if_neg (ne_of_gt hgt), hfilter_img]
      congr 1; ext t; simp
    · rw [if_neg hgt]
      have heq : (h + 1) * (n + 1) = p + minCt p n h := by omega
      rw [hmin, ← heq, min_self, hct0, if_pos rfl,
        Finset.card_insert_of_notMem (fun hm => h0_not_mem (Finset.mem_filter.mp hm).1),
        hfilter_img, heq]
      have hcard : ((Finset.range (min h n + 1)).filter
          (fun t => p + ct p n h t = p + minCt p n h)).card =
          ((Finset.range (min h n + 1)).filter (fun t => ct p n h t = minCt p n h)).card := by
        congr 1; ext t; simp
      rw [hcard]; omega

theorem blowupPair_eq_min (p : ℕ) :
    ∀ n h : ℕ, 1 ≤ n → 1 ≤ h → blowupPair p n h = (minCt p n h, multCt p n h) := by
  have hm_n0 : ∀ h' : ℕ, minCt p 0 h' = 0 ∧ multCt p 0 h' = 1 := by
    intro h'
    have h1 : minCt p 0 h' = 0 := by
      unfold minCt
      simp [ct]
    refine ⟨h1, ?_⟩
    unfold multCt
    simp [h1, ct]
    rw [Finset.filter_singleton]; simp
  have hm_h0 : ∀ n' : ℕ, minCt p n' 0 = 0 ∧ multCt p n' 0 = 1 := by
    intro n'
    have h1 : minCt p n' 0 = 0 := by
      unfold minCt
      simp [ct]
    refine ⟨h1, ?_⟩
    unfold multCt
    simp [h1, ct]
    rw [Finset.filter_singleton]; simp
  intro n
  induction n with
  | zero => intro h hn _; omega
  | succ n' ih =>
    intro h _ hh
    cases n' with
    | zero =>
      cases h with
      | zero => omega
      | succ h' =>
        have hmin := minCt_succ_step p 0 h'
        have hmult := multCt_succ_step p 0 h'
        rcases hm_n0 h' with ⟨hm0, hmu0⟩
        simp only [hm0, hmu0, add_zero, zero_add, mul_one] at hmin hmult
        unfold blowupPair
        dsimp only at hmult ⊢
        rw [hmin, hmult]
        by_cases h1 : h' + 1 < p
        · rw [if_pos h1, if_pos h1, min_eq_left (le_of_lt h1)]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : p < h' + 1
          · rw [if_pos h2, if_pos h2, min_eq_right (le_of_lt h2)]
          · rw [if_neg h2, if_neg h2, min_eq_left (by omega)]
    | succ n'' =>
      cases h with
      | zero => omega
      | succ h' =>
        cases h' with
        | zero =>
          have hmin := minCt_succ_step p (n'' + 1) 0
          have hmult := multCt_succ_step p (n'' + 1) 0
          rcases hm_h0 (n'' + 1) with ⟨hm0, hmu0⟩
          simp only [hm0, hmu0, add_zero, zero_add, one_mul] at hmin hmult
          unfold blowupPair
          dsimp only at hmult ⊢
          rw [hmin, hmult]
          by_cases h1 : n'' + 2 < p
          · rw [if_pos h1, if_pos h1, min_eq_left (le_of_lt h1)]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : p < n'' + 2
            · rw [if_pos h2, if_pos h2, min_eq_right (le_of_lt h2)]
            · rw [if_neg h2, if_neg h2, min_eq_left (by omega)]
        | succ h'' =>
          have hsub := ih (h'' + 1) (by omega) (by omega)
          have hmin := minCt_succ_step p (n'' + 1) (h'' + 1)
          have hmult := multCt_succ_step p (n'' + 1) (h'' + 1)
          have h2eq : (h'' + 1 + 1) * (n'' + 1 + 1) = (h'' + 2) * (n'' + 2) := rfl
          unfold blowupPair
          dsimp only at hmult ⊢
          rw [h2eq] at hmin hmult
          rw [hsub]
          dsimp only
          rw [hmin, hmult]
          by_cases h1 : (h'' + 2) * (n'' + 2) < p + minCt p (n'' + 1) (h'' + 1)
          · rw [if_pos h1, if_pos h1, min_eq_left (le_of_lt h1)]
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : p + minCt p (n'' + 1) (h'' + 1) < (h'' + 2) * (n'' + 2)
            · rw [if_pos h2, if_pos h2, min_eq_right (le_of_lt h2)]
            · rw [if_neg h2, if_neg h2, min_eq_left (le_of_not_gt h2)]

/-- Residual 4-case closed form for `(2 * λ₀(p, n, h), m₀(p, n, h))` in rational/integer form. -/
def residualFourCaseLambda (p n h : ℕ) : ℚ :=
  if h + n < p then ((h * n : ℕ) : ℚ) / 2
  else if h + p < n then ((p * h : ℕ) : ℚ) / 2
  else if n + p < h then ((p * n : ℕ) : ℚ) / 2
  else
    let num : ℤ := 2 * (h * p + h * n + p * n : ℤ) - (h : ℤ)^2 - (n : ℤ)^2 - (p : ℤ)^2
    if (p + n + h) % 2 = 0 then (num : ℚ) / 8 else ((num + 1 : ℤ) : ℚ) / 8

def residualFourCaseMult (p n h : ℕ) : ℕ :=
  if h + n < p then 1
  else if h + p < n then 1
  else if n + p < h then 1
  else if (p + n + h) % 2 = 0 then 1 else 2

/-- Core algebraic identity: `4 * c_t(p, n, h)` completed to a square around `h + n - p`. -/
lemma four_mul_ct_eq_sq (p n h t : ℕ) (ht : t ≤ min h n) :
    (4 * ct p n h t : ℤ) =
      (2 * (h * p + h * n + p * n : ℤ) - (h : ℤ)^2 - (n : ℤ)^2 - (p : ℤ)^2) +
      (2 * (t : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ))) ^ 2 := by
  have hth : t ≤ h := le_trans ht (min_le_left h n)
  have htn : t ≤ n := le_trans ht (min_le_right h n)
  unfold ct
  zify [hth, htn]
  ring

/-- **Exact 4-Case Evaluation of `(minCt p n h / 2, multCt p n h)` for ALL `p, n, h : ℕ`.** -/
theorem residualMin_eq_fourCase (p n h : ℕ) :
    ((minCt p n h : ℚ) / 2, multCt p n h) =
      (residualFourCaseLambda p n h, residualFourCaseMult p n h) := by
  unfold residualFourCaseLambda residualFourCaseMult
  -- Helper to pin down unique minimizer `t₀`
  have huniq : ∀ t₀ ≤ min h n, (∀ t ≤ min h n, t ≠ t₀ → ct p n h t₀ < ct p n h t) →
      minCt p n h = ct p n h t₀ ∧ multCt p n h = 1 := by
    intro t₀ ht₀ hstrict
    have hmin : minCt p n h = ct p n h t₀ := by
      apply le_antisymm (minCt_le p n h t₀ ht₀)
      rcases exists_eq_minCt p n h with ⟨t, ht, hct⟩
      rw [← hct]
      by_cases heq : t = t₀
      · rw [heq]
      · exact le_of_lt (hstrict t ht heq)
    refine ⟨hmin, ?_⟩
    unfold multCt
    have hset : (Finset.range (min h n + 1)).filter (fun t => ct p n h t = minCt p n h) = {t₀} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hct⟩
        by_contra hne
        have := hstrict t (Nat.lt_succ_iff.mp ht) hne
        omega
      · rintro rfl
        exact ⟨by omega, hmin.symm⟩
    rw [hset, Finset.card_singleton]
  -- Helper to pin down exact pair of minimizers `{t₀, t₀ + 1}`
  have hpair : ∀ t₀, t₀ + 1 ≤ min h n → ct p n h t₀ = ct p n h (t₀ + 1) →
      (∀ t ≤ min h n, t ≠ t₀ → t ≠ t₀ + 1 → ct p n h t₀ < ct p n h t) →
      minCt p n h = ct p n h t₀ ∧ multCt p n h = 2 := by
    intro t₀ ht₀ htie hstrict
    have hmin : minCt p n h = ct p n h t₀ := by
      apply le_antisymm (minCt_le p n h t₀ (by omega))
      rcases exists_eq_minCt p n h with ⟨t, ht, hct⟩
      rw [← hct]
      by_cases h1 : t = t₀
      · rw [h1]
      · by_cases h2 : t = t₀ + 1
        · rw [h2, htie]
        · exact le_of_lt (hstrict t ht h1 h2)
    refine ⟨hmin, ?_⟩
    unfold multCt
    have hset : (Finset.range (min h n + 1)).filter (fun t => ct p n h t = minCt p n h) =
        {t₀, t₀ + 1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hct⟩
        by_contra hne
        push Not at hne
        have := hstrict t (Nat.lt_succ_iff.mp ht) hne.1 hne.2
        omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, hmin.symm⟩
        · exact ⟨by omega, by rw [← htie, hmin]⟩
    rw [hset, Finset.card_pair (by omega)]
  by_cases hc1 : h + n < p
  · rw [if_pos hc1, if_pos hc1]
    have hu := huniq 0 (Nat.zero_le _) (fun t ht hne => by
      have hth : t ≤ h := le_trans ht (min_le_left h n)
      have htn : t ≤ n := le_trans ht (min_le_right h n)
      unfold ct
      simp only [Nat.sub_zero, mul_zero, add_zero]
      zify [hth, htn] at hc1 ⊢
      have htp : (1 : ℤ) ≤ t := by omega
      nlinarith)
    rcases hu with ⟨hmin, hmult⟩
    rw [hmin, hmult]; simp [ct]
  · rw [if_neg hc1, if_neg hc1]
    by_cases hc2 : h + p < n
    · rw [if_pos hc2, if_pos hc2]
      have hu := huniq h (by omega) (fun t ht hne => by
        have hth : t ≤ h := le_trans ht (min_le_left h n)
        have htn : t ≤ n := le_trans ht (min_le_right h n)
        have hhn : h ≤ n := by omega
        unfold ct
        simp only [Nat.sub_self, zero_mul, zero_add]
        zify [hth, htn, hhn] at hc2 ⊢
        have hlt : (t : ℤ) + 1 ≤ h := by omega
        nlinarith)
      rcases hu with ⟨hmin, hmult⟩
      rw [hmin, hmult]; simp [ct]
    · rw [if_neg hc2, if_neg hc2]
      by_cases hc3 : n + p < h
      · rw [if_pos hc3, if_pos hc3]
        have hu := huniq n (by omega) (fun t ht hne => by
          have hth : t ≤ h := le_trans ht (min_le_left h n)
          have htn : t ≤ n := le_trans ht (min_le_right h n)
          have hnh : n ≤ h := by omega
          unfold ct
          simp only [Nat.sub_self, mul_zero, zero_add]
          zify [hth, htn, hnh] at hc3 ⊢
          have hlt : (t : ℤ) + 1 ≤ n := by omega
          nlinarith)
        rcases hu with ⟨hmin, hmult⟩
        rw [hmin, hmult]; simp [ct]
      · rw [if_neg hc3, if_neg hc3]
        by_cases heven : (p + n + h) % 2 = 0
        · rw [if_pos heven, if_pos heven]
          let t₀ := (h + n - p) / 2
          have ht₀_eq : 2 * (t₀ : ℤ) = (h : ℤ) + (n : ℤ) - (p : ℤ) := by
            dsimp [t₀]; omega
          have ht₀_le : t₀ ≤ min h n := by dsimp [t₀]; omega
          have hu := huniq t₀ ht₀_le (fun t ht hne => by
            have h0 := four_mul_ct_eq_sq p n h t₀ ht₀_le
            have ht' := four_mul_ct_eq_sq p n h t ht
            have hnz : (2 * (t : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ))) ≠ 0 := by omega
            have hsq : 0 < (2 * (t : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ))) ^ 2 := sq_pos_of_ne_zero hnz
            rw [ht₀_eq, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
            omega)
          rcases hu with ⟨hmin, hmult⟩
          have h0 := four_mul_ct_eq_sq p n h t₀ ht₀_le
          rw [ht₀_eq, sub_self, zero_pow (by norm_num : 2 ≠ 0), add_zero] at h0
          rw [hmin, hmult]
          refine Prod.ext ?_ rfl
          have hq : (4 * (ct p n h t₀ : ℚ)) =
              ((2 * (h * p + h * n + p * n : ℤ) - (h : ℤ) ^ 2 - (n : ℤ) ^ 2 - (p : ℤ) ^ 2 : ℤ) : ℚ) := by
            exact_mod_cast h0
          linarith
        · rw [if_neg heven, if_neg heven]
          let t₀ := (h + n - p - 1) / 2
          have ht₀_eq : 2 * (t₀ : ℤ) = (h : ℤ) + (n : ℤ) - (p : ℤ) - 1 := by
            dsimp [t₀]; omega
          have ht₀_le : t₀ + 1 ≤ min h n := by dsimp [t₀]; omega
          have h0 := four_mul_ct_eq_sq p n h t₀ (by omega)
          have h1 := four_mul_ct_eq_sq p n h (t₀ + 1) ht₀_le
          have h0' : (4 * ct p n h t₀ : ℤ) =
              (2 * (h * p + h * n + p * n : ℤ) - (h : ℤ) ^ 2 - (n : ℤ) ^ 2 - (p : ℤ) ^ 2) + 1 := by
            rw [h0, show 2 * (t₀ : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ)) = -1 by omega]; ring
          have h1' : (4 * ct p n h (t₀ + 1) : ℤ) =
              (2 * (h * p + h * n + p * n : ℤ) - (h : ℤ) ^ 2 - (n : ℤ) ^ 2 - (p : ℤ) ^ 2) + 1 := by
            rw [h1, show 2 * ((t₀ + 1 : ℕ) : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ)) = 1 by omega]; ring
          have hp2 := hpair t₀ ht₀_le (by omega) (fun t ht hne1 hne2 => by
            have ht' := four_mul_ct_eq_sq p n h t ht
            set d : ℤ := 2 * (t : ℤ) - ((h : ℤ) + (n : ℤ) - (p : ℤ))
            have hd : 2 ≤ d ∨ d ≤ -2 := by dsimp [d]; omega
            have hsq : 4 ≤ d ^ 2 := by
              rcases hd with hge | hle
              · exact le_trans (by norm_num : (4 : ℤ) ≤ 2 * 2) (by rw [sq]; exact mul_le_mul hge hge (by norm_num) (by omega))
              · have hneg : 2 ≤ -d := by omega
                have h2 : 4 ≤ (-d) ^ 2 := le_trans (by norm_num : (4 : ℤ) ≤ 2 * 2)
                  (by rw [sq]; exact mul_le_mul hneg hneg (by norm_num) (by omega))
                simpa [neg_sq] using h2
            omega)
          rcases hp2 with ⟨hmin, hmult⟩
          rw [hmin, hmult]
          refine Prod.ext ?_ rfl
          have hq : (4 * (ct p n h t₀ : ℚ)) =
              ((2 * (h * p + h * n + p * n : ℤ) - (h : ℤ) ^ 2 - (n : ℤ) ^ 2 - (p : ℤ) ^ 2 + 1 : ℤ) : ℚ) := by
            exact_mod_cast h0'
          linarith

/-- Local learning coefficient from the minimization formula. -/
def localLambda (N M H r a b : ℕ) : ℚ :=
  ((M * a + b * N - a * b + minCt (M - b) (N - a) (H + r - a - b) : ℕ) : ℚ) / 2

/-- Local multiplicity from the minimization formula. -/
def localMult (N M H r a b : ℕ) : ℕ :=
  multCt (M - b) (N - a) (H + r - a - b)

/-- Direct 4-case closed form for `λ(w*)` in `(N, M, H, r, a, b)`. -/
def fourCaseLambda (N M H r a b : ℕ) : ℚ :=
  if N + H + r < M + 2 * a then
    (((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r)) : ℚ) / 2
  else if M + H + r < N + 2 * b then
    (((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r)) : ℚ) / 2
  else if M + N < H + r then
    ((M * N : ℕ) : ℚ) / 2
  else
    let num : ℤ := 2 * ((H + r : ℤ) * (M + N : ℤ)) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2
    if (M + N + H + r) % 2 = 0 then (num : ℚ) / 8 else ((num + 1 : ℤ) : ℚ) / 8

/-- Direct 4-case closed form for `m(w*)` in `(N, M, H, r, a, b)`. -/
def fourCaseMult (N M H r a b : ℕ) : ℕ :=
  if N + H + r < M + 2 * a then 1
  else if M + H + r < N + 2 * b then 1
  else if M + N < H + r then 1
  else if (M + N + H + r) % 2 = 0 then 1 else 2

/-- Global Aoyagi–Watanabe learning coefficient (Theorem 3.1 of MAIS-A6). -/
def awLambda (N M H r : ℕ) : ℚ :=
  if N + H < M + r then (((H * N : ℤ) - H * r + M * r) : ℚ) / 2
  else if M + H < N + r then (((H * M : ℤ) - H * r + N * r) : ℚ) / 2
  else if M + N < H + r then ((M * N : ℕ) : ℚ) / 2
  else
    let num : ℤ := 2 * ((H + r : ℤ) * (M + N : ℤ)) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2
    if (M + N + H + r) % 2 = 0 then (num : ℚ) / 8 else ((num + 1 : ℤ) : ℚ) / 8

/-- Global Aoyagi–Watanabe multiplicity (Theorem 3.1 of MAIS-A6). -/
def awMult (N M H r : ℕ) : ℕ :=
  if N + H < M + r then 1
  else if M + H < N + r then 1
  else if M + N < H + r then 1
  else if (M + N + H + r) % 2 = 0 then 1 else 2

/-- Universal stratum-independent quadratic `F_{N,M,H,r}(k)`. -/
def globalF (N M H r k : ℕ) : ℕ :=
  r * (M + N - r) + (H - r - k) * (N - r - k) + (M - r) * k

/-- **Universal Shift Identity:** for every feasible stratum `(a, b)` and every
`0 ≤ t ≤ min(H + r - a - b, N - a)`, `q + c_t(p, n, h) = F_{N,M,H,r}(a - r + t)`. -/
theorem ct_shift_identity (N M H r a b t : ℕ)
    (hf : Feasible N M H r a b) (ht : t ≤ min (H + r - a - b) (N - a)) :
    M * a + b * N - a * b + ct (M - b) (N - a) (H + r - a - b) t =
      globalF N M H r (a - r + t) := by
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  have h1 : t ≤ H + r - a - b := le_trans ht (min_le_left _ _)
  have h2 : t ≤ N - a := le_trans ht (min_le_right _ _)
  have h3 : a * b ≤ M * a + b * N := by nlinarith
  have h4 : r ≤ M + N := by omega
  have hrH : r ≤ H := by omega
  have hrN : r ≤ N := by omega
  have hrM : r ≤ M := by omega
  have h5 : a - r + t ≤ H - r := by omega
  have h6 : a - r + t ≤ N - r := by omega
  have haHr : a ≤ H + r := by omega
  have hbHr : b ≤ H + r - a := by omega
  unfold ct globalF
  zify [hra, haN, haH, hrb, hbM, hbH, hab, h1, h2, h3, h4, hrH, hrN, hrM, h5, h6, haHr, hbHr]
  ring

/-- **Mutual Exclusivity of the Three Boundary Regimes.** -/
theorem fourCase_disjoint (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    ¬(N + H + r < M + 2 * a ∧ M + H + r < N + 2 * b) ∧
    ¬(N + H + r < M + 2 * a ∧ M + N < H + r) ∧
    ¬(M + H + r < N + 2 * b ∧ M + N < H + r) := by
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  omega

/-- **Stratum Parity Invariance:** `(M - b) + (N - a) + (H + r - a - b) ≡ M + N + H + r (mod 2)`. -/
theorem parity_invariance (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    ((M - b) + (N - a) + (H + r - a - b)) % 2 = (M + N + H + r) % 2 := by
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  omega

/-- **Main Closed-Form Table Theorem:** for every feasible stratum `(a, b)`,
`(localLambda, localMult) = (fourCaseLambda, fourCaseMult)`. -/
theorem localPair_eq_fourCase (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    (localLambda N M H r a b, localMult N M H r a b) =
      (fourCaseLambda N M H r a b, fourCaseMult N M H r a b) := by
  have hres := residualMin_eq_fourCase (M - b) (N - a) (H + r - a - b)
  have hlam_res : (minCt (M - b) (N - a) (H + r - a - b) : ℚ) / 2 =
      residualFourCaseLambda (M - b) (N - a) (H + r - a - b) := congrArg Prod.fst hres
  have hmult_res : multCt (M - b) (N - a) (H + r - a - b) =
      residualFourCaseMult (M - b) (N - a) (H + r - a - b) := congrArg Prod.snd hres
  have hpar := parity_invariance N M H r a b hf
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  have hq_le : a * b ≤ M * a + b * N := by nlinarith
  have hcond1 : (H + r - a - b) + (N - a) < M - b ↔ N + H + r < M + 2 * a := by omega
  have hcond2 : (H + r - a - b) + (M - b) < N - a ↔ M + H + r < N + 2 * b := by omega
  have hcond3 : (N - a) + (M - b) < H + r - a - b ↔ M + N < H + r := by omega
  have hloc_split : localLambda N M H r a b =
      ((M * a + b * N - a * b : ℕ) : ℚ) / 2 +
      residualFourCaseLambda (M - b) (N - a) (H + r - a - b) := by
    unfold localLambda
    rw [← hlam_res]
    push_cast; ring
  have hq_cast : ((M * a + b * N - a * b : ℕ) : ℚ) =
      (M : ℚ) * a + (b : ℚ) * N - (a : ℚ) * b := by
    have : ((M * a + b * N - a * b : ℕ) : ℤ) = (M : ℤ) * a + b * N - a * b := by
      zify [hq_le]
    exact_mod_cast this
  refine Prod.ext ?_ ?_
  · rw [hloc_split]
    unfold residualFourCaseLambda fourCaseLambda
    simp only [hcond1, hcond2, hcond3, hpar]
    have haHr : a ≤ H + r := by omega
    have hbHr : b ≤ H + r - a := by omega
    split_ifs with c1 c2 c3 c4
    · rw [hq_cast]
      have h1 : (((H + r - a - b) * (N - a) : ℕ) : ℤ) = ((H : ℤ) + r - a - b) * (N - a) := by
        zify [haN, haHr, hbHr]
      have h1q : (((H + r - a - b) * (N - a) : ℕ) : ℚ) = ((H : ℚ) + r - a - b) * (N - a) := by
        exact_mod_cast h1
      rw [h1q]; push_cast; ring
    · rw [hq_cast]
      have h2 : (((M - b) * (H + r - a - b) : ℕ) : ℤ) = ((M : ℤ) - b) * (H + r - a - b) := by
        zify [hbM, haHr, hbHr]
      have h2q : (((M - b) * (H + r - a - b) : ℕ) : ℚ) = ((M : ℚ) - b) * (H + r - a - b) := by
        exact_mod_cast h2
      rw [h2q]; push_cast; ring
    · rw [hq_cast]
      have h3 : (((M - b) * (N - a) : ℕ) : ℤ) = ((M : ℤ) - b) * (N - a) := by
        zify [hbM, haN]
      have h3q : (((M - b) * (N - a) : ℕ) : ℚ) = ((M : ℚ) - b) * (N - a) := by
        exact_mod_cast h3
      rw [h3q]; push_cast; ring
    · rw [hq_cast]
      have hpz : ((M - b : ℕ) : ℚ) = (M : ℚ) - b := by
        have : ((M - b : ℕ) : ℤ) = (M : ℤ) - b := by zify [hbM]
        exact_mod_cast this
      have hnz : ((N - a : ℕ) : ℚ) = (N : ℚ) - a := by
        have : ((N - a : ℕ) : ℤ) = (N : ℤ) - a := by zify [haN]
        exact_mod_cast this
      have hhz : ((H + r - a - b : ℕ) : ℚ) = (H : ℚ) + r - a - b := by
        have : ((H + r - a - b : ℕ) : ℤ) = (H : ℤ) + r - a - b := by zify [haHr, hbHr]
        exact_mod_cast this
      push_cast; rw [hpz, hnz, hhz]; ring
    · rw [hq_cast]
      have hpz : ((M - b : ℕ) : ℚ) = (M : ℚ) - b := by
        have : ((M - b : ℕ) : ℤ) = (M : ℤ) - b := by zify [hbM]
        exact_mod_cast this
      have hnz : ((N - a : ℕ) : ℚ) = (N : ℚ) - a := by
        have : ((N - a : ℕ) : ℤ) = (N : ℤ) - a := by zify [haN]
        exact_mod_cast this
      have hhz : ((H + r - a - b : ℕ) : ℚ) = (H : ℚ) + r - a - b := by
        have : ((H + r - a - b : ℕ) : ℤ) = (H : ℤ) + r - a - b := by zify [haHr, hbHr]
        exact_mod_cast this
      push_cast; rw [hpz, hnz, hhz]; ring
  · unfold localMult fourCaseMult
    rw [hmult_res]
    unfold residualFourCaseMult
    simp only [hcond1, hcond2, hcond3, hpar]

lemma localLambda_eq_fourCase (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    localLambda N M H r a b = fourCaseLambda N M H r a b :=
  congrArg Prod.fst (localPair_eq_fourCase N M H r a b hf)

lemma localMult_eq_fourCase (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    localMult N M H r a b = fourCaseMult N M H r a b :=
  congrArg Prod.snd (localPair_eq_fourCase N M H r a b hf)

/-- **Transpose Duality:** swapping `(N, a) ↔ (M, b)` preserves `(λ, m)`. -/
theorem localPair_transpose (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    (localLambda N M H r a b, localMult N M H r a b) =
      (localLambda M N H r b a, localMult M N H r b a) := by
  have hft : Feasible M N H r b a := by
    rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
    exact ⟨hrb, hbM, hbH, hra, haN, haH, by omega⟩
  rw [localPair_eq_fourCase N M H r a b hf, localPair_eq_fourCase M N H r b a hft]
  have hd := fourCase_disjoint N M H r a b hf
  unfold fourCaseLambda fourCaseMult
  have hadd1 : M + N = N + M := Nat.add_comm M N
  have hadd2 : (M + N + H + r) % 2 = (N + M + H + r) % 2 := by rw [hadd1]
  by_cases c1 : N + H + r < M + 2 * a
  · have nc2 : ¬(M + H + r < N + 2 * b) := fun h => hd.1 ⟨c1, h⟩
    simp [c1, nc2]
  · by_cases c2 : M + H + r < N + 2 * b
    · simp [c1, c2]
    · by_cases c3 : M + N < H + r
      · have c3' : N + M < H + r := by omega
        simp only [c1, c2, c3, c3', ↓reduceIte]
        refine Prod.ext ?_ rfl
        rw [Nat.mul_comm]
      · have c3' : ¬(N + M < H + r) := by omega
        simp only [c1, c2, c3, c3', ↓reduceIte, hadd2]
        split_ifs <;> (refine Prod.ext ?_ rfl; push_cast; ring)

/-- Even global parity forces `m(w*) = 1` on every feasible stratum. -/
theorem even_sum_mult_eq_one (N M H r a b : ℕ) (hf : Feasible N M H r a b)
    (heven : (M + N + H + r) % 2 = 0) :
    localMult N M H r a b = 1 := by
  rw [localMult_eq_fourCase N M H r a b hf]
  unfold fourCaseMult; split_ifs <;> rfl

/-- Exact recovery of Aoyagi–Watanabe at the minimal-rank stratum `(a, b) = (r, r)`. -/
theorem localPair_at_rr_eq_aw (N M H r : ℕ) (hrN : r ≤ N) (hrM : r ≤ M) (hrH : r ≤ H) :
    (localLambda N M H r r r, localMult N M H r r r) = (awLambda N M H r, awMult N M H r) := by
  have hf : Feasible N M H r r r := ⟨le_refl r, hrN, hrH, le_refl r, hrM, hrH, by omega⟩
  rw [localPair_eq_fourCase N M H r r r hf]
  unfold fourCaseLambda fourCaseMult awLambda awMult
  have h1 : N + H + r < M + 2 * r ↔ N + H < M + r := by omega
  have h2 : M + H + r < N + 2 * r ↔ M + H < N + r := by omega
  simp only [h1, h2]
  split_ifs <;> (refine Prod.ext ?_ rfl; push_cast; ring)

/-- Exact squared-excess identity for Case (2) over the interior quadratic value. -/
lemma case2_excess_sq (N M H r a : ℕ) :
    (((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r)) : ℚ) / 2 =
      ((2 * ((H + r : ℤ) * (M + N : ℤ)) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 : ℤ) : ℚ) / 8 +
      (((2 * (a : ℤ) - (H + N - M + r) : ℤ) ^ 2 : ℤ) : ℚ) / 8 := by
  push_cast; ring

/-- Exact squared-excess identity for Case (3) over the interior quadratic value. -/
lemma case3_excess_sq (N M H r b : ℕ) :
    (((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r)) : ℚ) / 2 =
      ((2 * ((H + r : ℤ) * (M + N : ℤ)) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 : ℤ) : ℚ) / 8 +
      (((2 * (b : ℤ) - (H + M - N + r) : ℤ) ^ 2 : ℤ) : ℚ) / 8 := by
  push_cast; ring

/-- **Global Lower Bound:** every feasible stratum satisfies `λ(a, b) ≥ λ_AW(N, M, H, r)`. -/
theorem localLambda_ge_aw (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    awLambda N M H r ≤ localLambda N M H r a b := by
  rw [localLambda_eq_fourCase N M H r a b hf]
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  unfold fourCaseLambda awLambda
  by_cases aw2 : N + H < M + r
  · have c2 : N + H + r < M + 2 * a := by omega
    rw [if_pos aw2, if_pos c2]
    have hdiff : ((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r)) -
        ((H * N : ℤ) - H * r + M * r) =
        ((a : ℤ) - r) * (((a : ℤ) - r) + (M + r - N - H)) := by ring
    have hnn : (0 : ℤ) ≤ ((a : ℤ) - r) * (((a : ℤ) - r) + (M + r - N - H)) := by
      nlinarith
    have hle : ((H * N : ℤ) - H * r + M * r) ≤
        ((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r)) := by linarith
    have hq : (((H * N : ℤ) - H * r + M * r : ℤ) : ℚ) ≤
        (((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r) : ℤ) : ℚ) := by
      exact_mod_cast hle
    push_cast at hq ⊢; linarith
  · rw [if_neg aw2]
    by_cases aw3 : M + H < N + r
    · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
      have c3 : M + H + r < N + 2 * b := by omega
      rw [if_pos aw3, if_neg nc2, if_pos c3]
      have hdiff : ((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r)) -
          ((H * M : ℤ) - H * r + N * r) =
          ((b : ℤ) - r) * (((b : ℤ) - r) + (N + r - M - H)) := by ring
      have hnn : (0 : ℤ) ≤ ((b : ℤ) - r) * (((b : ℤ) - r) + (N + r - M - H)) := by
        nlinarith
      have hle : ((H * M : ℤ) - H * r + N * r) ≤
          ((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r)) := by linarith
      have hq : (((H * M : ℤ) - H * r + N * r : ℤ) : ℚ) ≤
          (((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r) : ℤ) : ℚ) := by
        exact_mod_cast hle
      push_cast at hq ⊢; linarith
    · rw [if_neg aw3]
      by_cases aw4 : M + N < H + r
      · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
        have nc3 : ¬(M + H + r < N + 2 * b) := by omega
        rw [if_pos aw4, if_neg nc2, if_neg nc3]
      · rw [if_neg aw4]
        by_cases c2 : N + H + r < M + 2 * a
        · rw [if_pos c2, case2_excess_sq]
          split_ifs with heven
          · have hsq : (0 : ℚ) ≤ (((2 * (a : ℤ) - (H + N - M + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
              positivity
            linarith
          · have hΔ : (1 : ℤ) ≤ 2 * (a : ℤ) - (H + N - M + r) := by omega
            have hsq : (1 : ℤ) ≤ (2 * (a : ℤ) - (H + N - M + r)) ^ 2 := by nlinarith
            have hsqq : (1 : ℚ) ≤ (((2 * (a : ℤ) - (H + N - M + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
              exact_mod_cast hsq
            push_cast at hsqq ⊢; linarith
        · rw [if_neg c2]
          by_cases c3 : M + H + r < N + 2 * b
          · rw [if_pos c3, case3_excess_sq]
            split_ifs with heven
            · have hsq : (0 : ℚ) ≤ (((2 * (b : ℤ) - (H + M - N + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
                positivity
              linarith
            · have hΔ : (1 : ℤ) ≤ 2 * (b : ℤ) - (H + M - N + r) := by omega
              have hsq : (1 : ℤ) ≤ (2 * (b : ℤ) - (H + M - N + r)) ^ 2 := by nlinarith
              have hsqq : (1 : ℚ) ≤ (((2 * (b : ℤ) - (H + M - N + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
                exact_mod_cast hsq
              push_cast at hsqq ⊢; linarith
          · rw [if_neg c3]

/-- **Multiplicity Upper Bound on Minimizing Strata:** whenever `λ(a, b) = λ_AW`,
`m(a, b) ≤ m_AW(N, M, H, r)`. -/
theorem localMult_le_aw_of_eq (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    localMult N M H r a b ≤ awMult N M H r := by
  rw [localMult_eq_fourCase N M H r a b hf]
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  unfold fourCaseMult awMult
  split_ifs <;> omega

/-- **Complete Characterization of ALL `λ`-Minimizing Strata (`S_λ`).** -/
theorem mem_lambdaMinStrata_iff (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    localLambda N M H r a b = awLambda N M H r ↔
      if N + H < M + r then a = r
      else if M + H < N + r then b = r
      else if M + N < H + r then True
      else if (M + N + H + r) % 2 = 0 then
        M + 2 * a ≤ N + H + r ∧ N + 2 * b ≤ M + H + r
      else
        M + 2 * a ≤ N + H + r + 1 ∧ N + 2 * b ≤ M + H + r + 1 := by
  rw [localLambda_eq_fourCase N M H r a b hf]
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  unfold fourCaseLambda awLambda
  by_cases aw2 : N + H < M + r
  · have c2 : N + H + r < M + 2 * a := by omega
    rw [if_pos aw2, if_pos aw2, if_pos c2]
    constructor
    · intro heq
      have hzeq : ((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r)) =
          ((H * N : ℤ) - H * r + M * r) := by
        have : (((H * N + N * r : ℤ) + (a : ℤ) * ((a : ℤ) - H - N + M - r) : ℤ) : ℚ) =
            (((H * N : ℤ) - H * r + M * r : ℤ) : ℚ) := by
          push_cast at heq ⊢; linarith
        exact_mod_cast this
      have hfac : ((a : ℤ) - r) * (((a : ℤ) - r) + (M + r - N - H)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
    · rintro rfl; push_cast; ring
  · rw [if_neg aw2, if_neg aw2]
    by_cases aw3 : M + H < N + r
    · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
      have c3 : M + H + r < N + 2 * b := by omega
      rw [if_pos aw3, if_pos aw3, if_neg nc2, if_pos c3]
      constructor
      · intro heq
        have hzeq : ((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r)) =
            ((H * M : ℤ) - H * r + N * r) := by
          have : (((H * M + M * r : ℤ) + (b : ℤ) * ((b : ℤ) - H - M + N - r) : ℤ) : ℚ) =
              (((H * M : ℤ) - H * r + N * r : ℤ) : ℚ) := by
            push_cast at heq ⊢; linarith
          exact_mod_cast this
        have hfac : ((b : ℤ) - r) * (((b : ℤ) - r) + (N + r - M - H)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
      · rintro rfl; push_cast; ring
    · rw [if_neg aw3, if_neg aw3]
      by_cases aw4 : M + N < H + r
      · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
        have nc3 : ¬(M + H + r < N + 2 * b) := by omega
        rw [if_pos aw4, if_pos aw4, if_neg nc2, if_neg nc3]
        simp
      · rw [if_neg aw4, if_neg aw4]
        by_cases heven : (M + N + H + r) % 2 = 0
        · rw [if_pos heven, if_pos heven]
          by_cases c2 : N + H + r < M + 2 * a
          · rw [if_pos c2, case2_excess_sq]
            have hΔ : (1 : ℤ) ≤ 2 * (a : ℤ) - (H + N - M + r) := by omega
            have hsq : (1 : ℤ) ≤ (2 * (a : ℤ) - (H + N - M + r)) ^ 2 := by nlinarith
            have hsqq : (1 : ℚ) ≤ (((2 * (a : ℤ) - (H + N - M + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
              exact_mod_cast hsq
            constructor <;> intro h <;> [linarith; omega]
          · rw [if_neg c2]
            by_cases c3 : M + H + r < N + 2 * b
            · rw [if_pos c3, case3_excess_sq]
              have hΔ : (1 : ℤ) ≤ 2 * (b : ℤ) - (H + M - N + r) := by omega
              have hsq : (1 : ℤ) ≤ (2 * (b : ℤ) - (H + M - N + r)) ^ 2 := by nlinarith
              have hsqq : (1 : ℚ) ≤ (((2 * (b : ℤ) - (H + M - N + r) : ℤ) ^ 2 : ℤ) : ℚ) := by
                exact_mod_cast hsq
              constructor <;> intro h <;> [linarith; omega]
            · rw [if_neg c3]
              constructor <;> intro _ <;> [omega; rfl]
        · rw [if_neg heven, if_neg heven]
          by_cases c2 : N + H + r < M + 2 * a
          · rw [if_pos c2, case2_excess_sq]
            have hΔ : (1 : ℤ) ≤ 2 * (a : ℤ) - (H + N - M + r) := by omega
            have hb_auto : N + 2 * b ≤ M + H + r + 1 := by omega
            constructor
            · intro heq
              have hsqq : (((2 * (a : ℤ) - (H + N - M + r) : ℤ) ^ 2 : ℤ) : ℚ) = 1 := by
                push_cast at heq ⊢; linarith
              have hsq : (2 * (a : ℤ) - (H + N - M + r)) ^ 2 = 1 := by exact_mod_cast hsqq
              have hΔ1 : 2 * (a : ℤ) - (H + N - M + r) = 1 := by nlinarith
              omega
            · intro ⟨ha1, _⟩
              have hΔ1 : 2 * (a : ℤ) - (H + N - M + r) = 1 := by omega
              rw [hΔ1]; push_cast; ring
          · rw [if_neg c2]
            by_cases c3 : M + H + r < N + 2 * b
            · rw [if_pos c3, case3_excess_sq]
              have hΔ : (1 : ℤ) ≤ 2 * (b : ℤ) - (H + M - N + r) := by omega
              have ha_auto : M + 2 * a ≤ N + H + r + 1 := by omega
              constructor
              · intro heq
                have hsqq : (((2 * (b : ℤ) - (H + M - N + r) : ℤ) ^ 2 : ℤ) : ℚ) = 1 := by
                  push_cast at heq ⊢; linarith
                have hsq : (2 * (b : ℤ) - (H + M - N + r)) ^ 2 = 1 := by exact_mod_cast hsqq
                have hΔ1 : 2 * (b : ℤ) - (H + M - N + r) = 1 := by nlinarith
                omega
              · intro ⟨_, hb1⟩
                have hΔ1 : 2 * (b : ℤ) - (H + M - N + r) = 1 := by omega
                rw [hΔ1]; push_cast; ring
            · rw [if_neg c3]
              constructor <;> intro _ <;> [omega; rfl]

/-- **Complete Characterization of ALL `(λ, m)`-Attaining Strata (`S_{λ, m}`).** -/
theorem mem_fullMinStrata_iff (N M H r a b : ℕ) (hf : Feasible N M H r a b) :
    (localLambda N M H r a b = awLambda N M H r ∧ localMult N M H r a b = awMult N M H r) ↔
      if N + H < M + r then a = r
      else if M + H < N + r then b = r
      else if M + N < H + r then True
      else M + 2 * a ≤ N + H + r ∧ N + 2 * b ≤ M + H + r := by
  rw [mem_lambdaMinStrata_iff N M H r a b hf, localMult_eq_fourCase N M H r a b hf]
  rcases hf with ⟨hra, haN, haH, hrb, hbM, hbH, hab⟩
  unfold fourCaseMult awMult
  by_cases aw2 : N + H < M + r
  · have c2 : N + H + r < M + 2 * a := by omega
    simp [aw2, c2]
  · by_cases aw3 : M + H < N + r
    · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
      have c3 : M + H + r < N + 2 * b := by omega
      simp [aw2, aw3, nc2, c3]
    · by_cases aw4 : M + N < H + r
      · have nc2 : ¬(N + H + r < M + 2 * a) := by omega
        have nc3 : ¬(M + H + r < N + 2 * b) := by omega
        simp [aw2, aw3, aw4, nc2, nc3]
      · simp only [aw2, aw3, aw4, ↓reduceIte]
        by_cases heven : (M + N + H + r) % 2 = 0
        · simp only [heven, ↓reduceIte]
          split_ifs <;> omega
        · simp only [heven, ↓reduceIte]
          split_ifs <;> omega

/-- **Boundary-Strip Multiplicity Drop Witnesses (Clarifying Remark `rem:conventions`).** -/
theorem boundary_strip_mult_drop :
    (Feasible 1 1 1 0 0 1 ∧
      localLambda 1 1 1 0 0 1 = awLambda 1 1 1 0 ∧
      localMult 1 1 1 0 0 1 = 1 ∧ awMult 1 1 1 0 = 2) ∧
    (Feasible 2 2 2 1 1 2 ∧
      localLambda 2 2 2 1 1 2 = awLambda 2 2 2 1 ∧
      localMult 2 2 2 1 1 2 = 1 ∧ awMult 2 2 2 1 = 2) := by
  have hf1 : Feasible 1 1 1 0 0 1 := by unfold Feasible; omega
  have hf2 : Feasible 2 2 2 1 1 2 := by unfold Feasible; omega
  refine ⟨⟨hf1, ?_, ?_, ?_⟩, ⟨hf2, ?_, ?_, ?_⟩⟩
  · rw [localLambda_eq_fourCase _ _ _ _ _ _ hf1]; norm_num [fourCaseLambda, awLambda]
  · rw [localMult_eq_fourCase _ _ _ _ _ _ hf1]; norm_num [fourCaseMult]
  · norm_num [awMult]
  · rw [localLambda_eq_fourCase _ _ _ _ _ _ hf2]; norm_num [fourCaseLambda, awLambda]
  · rw [localMult_eq_fourCase _ _ _ _ _ _ hf2]; norm_num [fourCaseMult]
  · norm_num [awMult]

/-- **Complete Starter Tables for `N = M = H = 2` (all rank strata for `r = 0, 1, 2`).** -/
theorem table_2x2x2_r0 :
    (awLambda 2 2 2 0, awMult 2 2 2 0) = (3 / 2, 1) ∧
    (localLambda 2 2 2 0 0 0, localMult 2 2 2 0 0 0) = (3 / 2, 1) ∧
    (localLambda 2 2 2 0 0 1, localMult 2 2 2 0 0 1) = (3 / 2, 1) ∧
    (localLambda 2 2 2 0 0 2, localMult 2 2 2 0 0 2) = (2, 1) ∧
    (localLambda 2 2 2 0 1 0, localMult 2 2 2 0 1 0) = (3 / 2, 1) ∧
    (localLambda 2 2 2 0 1 1, localMult 2 2 2 0 1 1) = (3 / 2, 1) ∧
    (localLambda 2 2 2 0 2 0, localMult 2 2 2 0 2 0) = (2, 1) := by
  have h00 : Feasible 2 2 2 0 0 0 := by unfold Feasible; omega
  have h01 : Feasible 2 2 2 0 0 1 := by unfold Feasible; omega
  have h02 : Feasible 2 2 2 0 0 2 := by unfold Feasible; omega
  have h10 : Feasible 2 2 2 0 1 0 := by unfold Feasible; omega
  have h11 : Feasible 2 2 2 0 1 1 := by unfold Feasible; omega
  have h20 : Feasible 2 2 2 0 2 0 := by unfold Feasible; omega
  rw [localPair_eq_fourCase _ _ _ _ _ _ h00, localPair_eq_fourCase _ _ _ _ _ _ h01,
      localPair_eq_fourCase _ _ _ _ _ _ h02, localPair_eq_fourCase _ _ _ _ _ _ h10,
      localPair_eq_fourCase _ _ _ _ _ _ h11, localPair_eq_fourCase _ _ _ _ _ _ h20]
  norm_num [awLambda, awMult, fourCaseLambda, fourCaseMult]

theorem table_2x2x2_r1 :
    (awLambda 2 2 2 1, awMult 2 2 2 1) = (2, 2) ∧
    (localLambda 2 2 2 1 1 1, localMult 2 2 2 1 1 1) = (2, 2) ∧
    (localLambda 2 2 2 1 1 2, localMult 2 2 2 1 1 2) = (2, 1) ∧
    (localLambda 2 2 2 1 2 1, localMult 2 2 2 1 2 1) = (2, 1) := by
  have h11 : Feasible 2 2 2 1 1 1 := by unfold Feasible; omega
  have h12 : Feasible 2 2 2 1 1 2 := by unfold Feasible; omega
  have h21 : Feasible 2 2 2 1 2 1 := by unfold Feasible; omega
  rw [localPair_eq_fourCase _ _ _ _ _ _ h11, localPair_eq_fourCase _ _ _ _ _ _ h12,
      localPair_eq_fourCase _ _ _ _ _ _ h21]
  norm_num [awLambda, awMult, fourCaseLambda, fourCaseMult]

theorem table_2x2x2_r2 :
    (awLambda 2 2 2 2, awMult 2 2 2 2) = (2, 1) ∧
    (localLambda 2 2 2 2 2 2, localMult 2 2 2 2 2 2) = (2, 1) := by
  have h22 : Feasible 2 2 2 2 2 2 := by unfold Feasible; omega
  rw [localPair_eq_fourCase _ _ _ _ _ _ h22]
  norm_num [awLambda, awMult, fourCaseLambda, fourCaseMult]

end LocalTableAndMinimizingStrata

end ReducedRankLocalRLCT

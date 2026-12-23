import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Tactic

/-!
# MAIS-O38: Sharp Polynomial & Universal Sample Complexity for Dictionary Uniqueness

Formal verification (Lean 4.33.0, Mathlib v4.33.0) of the core algebraic, combinatorial,
linear-algebraic, measure-theoretic, and transcendence pillars resolving MAIS-O38.
-/

open scoped BigOperators Matrix
open Finset

namespace MAIS_O38

/-! ## Section 1: Problem Definitions -/

/-- Support of a vector `x : Fin m → ℝ`. -/
noncomputable def support {m : ℕ} (x : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => x j ≠ 0

/-- A vector is `k`-sparse if at most `k` of its entries are nonzero. -/
def IsKSparse {m : ℕ} (k : ℕ) (x : Fin m → ℝ) : Prop :=
  (support x).card ≤ k

/-- Column `j` of a matrix `A : Matrix (Fin n) (Fin m) ℝ`. -/
def col {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) : Fin n → ℝ :=
  fun i => A i j

/-- Spark condition of order `k`: every subset of at most `2k` columns of `A` is
linearly independent over `ℝ`. -/
def SparkCondition {n m : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ 2 * k →
    LinearIndependent ℝ (fun j : S => col A j.1)

/-- Pairwise linear independence of distinct columns of `A` (the `k = 1` spark condition). -/
def PairwiseLinearIndependent {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ p q : Fin m, p ≠ q → ∀ α β : ℝ, α • col A p + β • col A q = 0 → α = 0 ∧ β = 0

/-- A dataset `{A x_1, ..., A x_N}` is uniquely coded at sparsity `k` if every rival
`B : Matrix (Fin n) (Fin m) ℝ` and `k`-sparse codes `x̄_1, ..., x̄_N` with `B *ᵥ x̄_i = A *ᵥ x_i`
arise from a column permutation `σ` and nonzero diagonal rescaling `d`. -/
def UniquelyCoded {n m N : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Fin N → Fin m → ℝ) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin m) ℝ) (Xbar : Fin N → Fin m → ℝ),
    (∀ i, IsKSparse k (Xbar i)) →
    (∀ i, B.mulVec (Xbar i) = A.mulVec (X i)) →
    ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
      (∀ j, d j ≠ 0) ∧
      (∀ j, col B j = d j • col A (σ j)) ∧
      (∀ i j, Xbar i j = (d j)⁻¹ * X i (σ j))

/-- Equivalence with matrix factorization `B = A * P * D` and `x̄_i = D⁻¹ * P⁻¹ * x_i`. -/
theorem uniquelyCoded_iff_matrix {n m N : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
    (X : Fin N → Fin m → ℝ) :
    UniquelyCoded k A X ↔
      ∀ (B : Matrix (Fin n) (Fin m) ℝ) (Xbar : Fin N → Fin m → ℝ),
        (∀ i, IsKSparse k (Xbar i)) →
        (∀ i, B.mulVec (Xbar i) = A.mulVec (X i)) →
        ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
          (∀ j, d j ≠ 0) ∧
          B = A * (Matrix.of fun r c => if r = σ c then d c else 0) ∧
          ∀ i, Xbar i = (Matrix.of fun r c => if σ r = c then (d r)⁻¹ else 0).mulVec (X i) := by
  constructor
  · intro h B Xbar hsp heq
    obtain ⟨σ, d, hd, hB, hX⟩ := h B Xbar hsp heq
    refine ⟨σ, d, hd, ?_, ?_⟩
    · ext r c
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hBc := congrFun (hB c) r
      simpa [col, Pi.smul_apply, smul_eq_mul, mul_comm] using hBc
    · intro i
      ext r
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hX i r
  · intro h B Xbar hsp heq
    obtain ⟨σ, d, hd, hB, hX⟩ := h B Xbar hsp heq
    refine ⟨σ, d, hd, ?_, ?_⟩
    · intro j
      ext r
      have hBr := congrFun (congrFun hB r) j
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hBr
      simpa [col, Pi.smul_apply, smul_eq_mul, mul_comm] using hBr
    · intro i j
      have hXi := congrFun (hX i) j
      simpa [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ] using hXi

lemma mulVec_eq_sum_col {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    A.mulVec x = ∑ j : Fin m, x j • col A j := by
  ext i
  simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, Pi.smul_apply, mul_comm]

lemma mulVec_eq_sum_support {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ)
    {S : Finset (Fin m)} (hS : support x ⊆ S) :
    A.mulVec x = ∑ j ∈ S, x j • col A j := by
  rw [mulVec_eq_sum_col]
  symm
  apply Finset.sum_subset (Finset.subset_univ S)
  intro j _ hj
  have hxj : x j = 0 := by
    by_contra hne
    exact hj (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
  simp [hxj]

lemma support_sub_subset {m : ℕ} (x y : Fin m → ℝ) :
    support (x - y) ⊆ support x ∪ support y := by
  intro j hj
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero] at hj
  simp only [Finset.mem_union, support, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  push Not at h
  exact hj (by rw [h.1, h.2])

/-! ## Section 2: Spark-`k` Linear Algebra -/

/-- Under the spark condition of order `k`, a `k`-sparse vector is uniquely determined
by its image under `A`. -/
theorem spark_unique_kSparse {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hspark : SparkCondition k A) {x y : Fin m → ℝ}
    (hx : IsKSparse k x) (hy : IsKSparse k y) (hxy : A.mulVec x = A.mulVec y) :
    x = y := by
  set S := support x ∪ support y
  have hScard : S.card ≤ 2 * k := by
    calc S.card ≤ (support x).card + (support y).card := Finset.card_union_le _ _
    _ ≤ k + k := add_le_add hx hy
    _ = 2 * k := by omega
  have hli := hspark S hScard
  have hzero : A.mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsum : ∑ j : S, (x j.1 - y j.1) • col A j.1 = 0 := by
    rw [← hzero, mulVec_eq_sum_support A (x - y) (support_sub_subset x y)]
    rw [← Finset.sum_attach S (fun j => (x - y) j • col A j)]
    rfl
  have hcoeff := Fintype.linearIndependent_iff.mp hli (fun j : S => x j.1 - y j.1) hsum
  ext j
  by_cases hj : j ∈ S
  · exact sub_eq_zero.mp (hcoeff ⟨j, hj⟩)
  · have hxj : x j = 0 := by
      by_contra hne
      exact hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
    have hyj : y j = 0 := by
      by_contra hne
      exact hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
    rw [hxj, hyj]

/-- Pairwise distinct `k`-sparse codes produce pairwise distinct samples under spark-`k`
(handling the unlabelled dataset reading). -/
theorem spark_distinct_samples {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hspark : SparkCondition k A) {x y : Fin m → ℝ}
    (hx : IsKSparse k x) (hy : IsKSparse k y) (hne : x ≠ y) :
    A.mulVec x ≠ A.mulVec y :=
  fun heq => hne (spark_unique_kSparse hspark hx hy heq)

/-- Span of the columns of `A` indexed by `S`. -/
def colSpan {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m)) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.image (col A) (S : Set (Fin m)))

lemma colSpan_eq_span_range {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m)) :
    colSpan A S = Submodule.span ℝ (Set.range (fun j : S => col A j.1)) := by
  rw [colSpan]
  congr 1
  ext v
  simp

lemma mem_colSpan_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m))
    (v : Fin n → ℝ) :
    v ∈ colSpan A S ↔ ∃ c : Fin m → ℝ, (∀ j, j ∉ S → c j = 0) ∧ v = ∑ j ∈ S, c j • col A j := by
  classical
  constructor
  · intro hv
    rw [colSpan_eq_span_range, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨g, rfl⟩ := hv
    refine ⟨fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0, ?_, ?_⟩
    · intro j hj; simp [hj]
    · rw [← Finset.sum_attach S (fun j => (if hj : j ∈ S then g ⟨j, hj⟩ else 0) • col A j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
  · rintro ⟨c, _, rfl⟩
    refine Submodule.sum_mem _ fun j hj => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

/-- Binary intersection of spans of two sets of size `≤ k` under spark-`k`. -/
theorem spark_colSpan_inf {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hspark : SparkCondition k A) {S T : Finset (Fin m)}
    (hS : S.card ≤ k) (hT : T.card ≤ k) :
    colSpan A S ⊓ colSpan A T = colSpan A (S ∩ T) := by
  classical
  apply le_antisymm
  · intro v hv
    have hvS : v ∈ colSpan A S := hv.1
    have hvT : v ∈ colSpan A T := hv.2
    rw [mem_colSpan_iff] at hvS hvT ⊢
    obtain ⟨c, hc0, hv1⟩ := hvS
    obtain ⟨d, hd0, hv2⟩ := hvT
    have hcx : IsKSparse k c := by
      refine le_trans (Finset.card_le_card ?_) hS
      intro j hj
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot
      exact hj (hc0 j hnot)
    have hdy : IsKSparse k d := by
      refine le_trans (Finset.card_le_card ?_) hT
      intro j hj
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot
      exact hj (hd0 j hnot)
    have hAc : A.mulVec c = v := by
      rw [mulVec_eq_sum_support A c (fun j hj => by
        simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hnot; exact hj (hc0 j hnot)), ← hv1]
    have hAd : A.mulVec d = v := by
      rw [mulVec_eq_sum_support A d (fun j hj => by
        simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_contra hnot; exact hj (hd0 j hnot)), ← hv2]
    have hcd : c = d := spark_unique_kSparse hspark hcx hdy (hAc.trans hAd.symm)
    refine ⟨c, ?_, ?_⟩
    · intro j hj
      rw [Finset.mem_inter, not_and_or] at hj
      rcases hj with hjS | hjT
      · exact hc0 j hjS
      · rw [hcd]; exact hd0 j hjT
    · rw [hv1]
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro j hjS hjnot
      have hjT : j ∉ T := fun h => hjnot (Finset.mem_inter.mpr ⟨hjS, h⟩)
      have : c j = 0 := by rw [hcd]; exact hd0 j hjT
      simp [this]
  · exact le_inf
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))

/-- Inductive intersection of spans over any nonempty family of subsets of size `≤ k`. -/
theorem spark_colSpan_iInf {n m k : ℕ} {ι : Type*} [DecidableEq ι]
    {A : Matrix (Fin n) (Fin m) ℝ} (hspark : SparkCondition k A)
    (G : Finset ι) (hG : G.Nonempty) (S : ι → Finset (Fin m))
    (hScard : ∀ t ∈ G, (S t).card ≤ k) :
    (⨅ t ∈ G, colSpan A (S t)) = colSpan A (G.inf' hG S) := by
  classical
  induction hG using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp
  | cons a s ha hs ih =>
    have ha_card : (S a).card ≤ k := hScard a (Finset.mem_cons_self a s)
    have hs_card : ∀ t ∈ s, (S t).card ≤ k := fun t ht =>
      hScard t (Finset.mem_cons_of_mem ht)
    have hinf_card : (s.inf' hs S).card ≤ k := by
      obtain ⟨t0, ht0⟩ := hs
      exact le_trans (Finset.card_le_card (Finset.inf'_le S ht0)) (hs_card t0 ht0)
    have hiInf : (⨅ t ∈ Finset.cons a s ha, colSpan A (S t)) =
        colSpan A (S a) ⊓ (⨅ t ∈ s, colSpan A (S t)) := by
      simp only [Finset.mem_cons, iInf_or, iInf_iInf_eq_left, iInf_inf_eq]
    rw [hiInf, Finset.inf'_cons, ih hs_card]
    exact spark_colSpan_inf hspark ha_card hinf_card

/-- Projection reduction: if the codes `X` span `ℝ^m`, uniqueness against rivals in
`im A` implies full uniqueness against all rivals `B ∈ ℝ^{n×m}` (no anchor vectors needed). -/
theorem proj_reduction_to_range {n m N : ℕ} {k : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} (hspark : SparkCondition k A)
    {X : Fin N → Fin m → ℝ}
    (hXsp : ∀ i, IsKSparse k (X i))
    (hspan : Submodule.span ℝ (Set.range X) = ⊤)
    (hrange : ∀ (Btilde : Matrix (Fin n) (Fin m) ℝ) (Xbar : Fin N → Fin m → ℝ),
      (∀ j, col Btilde j ∈ LinearMap.range A.mulVecLin) →
      (∀ i, IsKSparse k (Xbar i)) →
      (∀ i, Btilde.mulVec (Xbar i) = A.mulVec (X i)) →
      ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
        (∀ j, d j ≠ 0) ∧ (∀ j, col Btilde j = d j • col A (σ j))) :
    UniquelyCoded k A X := by
  intro B Xbar hXbar hBA
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range A.mulVecLin)
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (LinearMap.range A.mulVecLin).subtype.comp
    (Submodule.projectionOnto _ _ hQ)
  have hP_mem : ∀ v, P v ∈ LinearMap.range A.mulVecLin := fun v =>
    (Submodule.projectionOnto _ _ hQ v).2
  have hP_id : ∀ v ∈ LinearMap.range A.mulVecLin, P v = v := by
    intro v hv
    change ((Submodule.projectionOnto _ _ hQ) v : Fin n → ℝ) = v
    rw [Submodule.projectionOnto_apply_left hQ ⟨v, hv⟩]
  let Btilde : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c => P (col B c) r
  have hBt_col : ∀ j, col Btilde j = P (col B j) := fun j => rfl
  have hBt_range : ∀ j, col Btilde j ∈ LinearMap.range A.mulVecLin := fun j => by
    rw [hBt_col]; exact hP_mem _
  have hBt_eq : ∀ i, Btilde.mulVec (Xbar i) = A.mulVec (X i) := by
    intro i
    have h1 : Btilde.mulVec (Xbar i) = P (B.mulVec (Xbar i)) := by
      rw [mulVec_eq_sum_col, mulVec_eq_sum_col, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hBt_col]
    rw [h1, hBA i]
    exact hP_id _ ⟨X i, rfl⟩
  obtain ⟨σ, d, hd, hBt_cols⟩ := hrange Btilde Xbar hBt_range hXbar hBt_eq
  have hXbar_eq : ∀ i j, Xbar i j = (d j)⁻¹ * X i (σ j) := by
    intro i
    let y : Fin m → ℝ := fun u => d (σ.symm u) * Xbar i (σ.symm u)
    have hy_sp : IsKSparse k y := by
      have hcard : (support y).card ≤ (support (Xbar i)).card := by
        refine Finset.card_le_card_of_injOn (fun u => σ.symm u) ?_ ?_
        · intro u hu
          simp only [Finset.mem_coe, support, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          intro h0; exact hu (by simp [y, h0])
        · intro u _ v _ huv; exact σ.symm.injective huv
      exact le_trans hcard (hXbar i)
    have hAy : A.mulVec y = A.mulVec (X i) := by
      rw [← hBt_eq i, mulVec_eq_sum_col, mulVec_eq_sum_col]
      conv_lhs =>
        rw [← Equiv.sum_comp σ (fun j => y j • col A j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hBt_cols j, smul_smul]
      simp [y, mul_comm]
    have hyX : y = X i := spark_unique_kSparse hspark hy_sp (hXsp i) hAy
    intro j
    have h1 : y (σ j) = X i (σ j) := congrFun hyX (σ j)
    simp only [y, Equiv.symm_apply_apply] at h1
    rw [← h1, inv_mul_cancel_left₀ (hd j)]
  have hB_eq : B = Btilde := by
    let T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun x j => (d j)⁻¹ * x (σ j)
        map_add' := fun x y => by ext j; simp [mul_add]
        map_smul' := fun r x => by ext j; simp [mul_left_comm] }
    let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (B - Btilde).mulVecLin.comp T
    have hL_range : ∀ i, L (X i) = 0 := by
      intro i
      have hTX : T (X i) = Xbar i := by ext j; exact (hXbar_eq i j).symm
      change (B - Btilde).mulVec (T (X i)) = 0
      rw [hTX, Matrix.sub_mulVec, hBA i, hBt_eq i, sub_self]
    have hL_zero : L = 0 := by
      apply LinearMap.ext
      intro x
      have hx : x ∈ Submodule.span ℝ (Set.range X) := by rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
        (fun r a _ ha => by simp [ha]) hx
      rintro _ ⟨i, rfl⟩
      exact hL_range i
    ext r c
    have he := congrFun (congrArg (fun f => f (Pi.single (σ c) (d c))) hL_zero) r
    have hTe : T (Pi.single (σ c) (d c)) = Pi.single c 1 := by
      ext j
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hj : j = c
      · subst hj; simp [inv_mul_cancel₀ (hd j)]
      · have hne : σ j ≠ σ c := fun h => hj (σ.injective h)
        simp [hj, hne]
    change ((B - Btilde).mulVec (T (Pi.single (σ c) (d c)))) r = 0 at he
    simp only [hTe, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at he
    simpa [Matrix.sub_apply, sub_eq_zero] using he
  refine ⟨σ, d, hd, ?_, hXbar_eq⟩
  intro j
  rw [hB_eq]
  exact hBt_cols j

/-! ## Section 3: Cyclic-Window Combinatorics (Book Proof) -/

/-- The `t`-th cyclic window of length `k` on `ZMod m`. -/
def cyclicWindow (m k : ℕ) (t : ZMod m) : Finset (ZMod m) :=
  (Finset.range k).image (fun i : ℕ => t + (i : ZMod m))

/-- Canonical bijection `ZMod m → Fin m`. -/
def zmodToFin {m : ℕ} [NeZero m] (x : ZMod m) : Fin m := ⟨x.val, x.val_lt⟩

lemma zmodToFin_injective {m : ℕ} [NeZero m] : Function.Injective (@zmodToFin m _) := by
  intro a b h
  have hv : a.val = b.val := congrArg Fin.val h
  exact ZMod.val_injective m hv

@[simp] lemma zmodToFin_cast {m : ℕ} [NeZero m] (x : ZMod m) :
    ((zmodToFin x).1 : ZMod m) = x :=
  ZMod.natCast_zmod_val x

lemma card_cyclicWindow {m k : ℕ} [NeZero m] (hk : k ≤ m) (t : ZMod m) :
    (cyclicWindow m k t).card = k := by
  rw [cyclicWindow, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have h1 : (i : ZMod m) = (j : ZMod m) := add_left_cancel hij
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hk), Nat.mod_eq_of_lt (lt_of_lt_of_le hj hk)] at h1
  exact h1

/-- Any proper nonempty subset `E ⊂ ZMod m` strictly grows under `E ∪ (E + 1)`. -/
lemma cyclic_step_card {m : ℕ} [NeZero m] (E : Finset (ZMod m))
    (hne : E.Nonempty) (hproper : E.card < m) :
    E.card + 1 ≤ (E ∪ E.image (· + 1)).card := by
  have hex : ∃ x ∈ E, x + 1 ∉ E := by
    by_contra hall
    push Not at hall
    obtain ⟨x0, hx0⟩ := hne
    have hshift : ∀ r : ℕ, x0 + (r : ZMod m) ∈ E := by
      intro r
      induction r with
      | zero => simpa using hx0
      | succ r ih =>
        have := hall _ ih
        simpa [Nat.cast_succ, add_assoc] using this
    have hall_univ : Finset.univ ⊆ E := by
      intro y _
      have hy : x0 + ((y - x0).val : ZMod m) ∈ E := hshift (y - x0).val
      simpa [ZMod.natCast_zmod_val, add_sub_cancel] using hy
    have hcard : m ≤ E.card := by
      simpa [ZMod.card] using Finset.card_le_card hall_univ
    omega
  obtain ⟨x, hxE, hx1⟩ := hex
  have hsub : insert (x + 1) E ⊆ E ∪ E.image (· + 1) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyE
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxE, rfl⟩)
    · exact Finset.mem_union_left _ hyE
  calc E.card + 1 = (insert (x + 1) E).card := (Finset.card_insert_of_notMem hx1).symm
  _ ≤ (E ∪ E.image (· + 1)).card := Finset.card_le_card hsub

/-- Minkowski expansion on `ZMod m`: if `(B + {0, ..., r})` avoids a nonempty set `R`,
then `|B + {0, ..., r}| ≥ |B| + r`. -/
lemma cyclic_minkowski_card {m : ℕ} [NeZero m] (B R : Finset (ZMod m))
    (hB : B.Nonempty) (hR : R.Nonempty) :
    ∀ r : ℕ,
      (∀ b ∈ B, ∀ j ≤ r, b + (j : ZMod m) ∉ R) →
      B.card + r ≤
        (B.biUnion fun b => (Finset.range (r + 1)).image fun j : ℕ => b + (j : ZMod m)).card := by
  intro r
  induction r with
  | zero =>
    intro _
    have hsub : B ⊆ B.biUnion fun b =>
        (Finset.range 1).image fun j : ℕ => b + (j : ZMod m) := by
      intro b hb
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩
    have := Finset.card_le_card hsub; omega
  | succ r ih =>
    intro hdisj
    set E := B.biUnion fun b => (Finset.range (r + 1)).image fun j : ℕ => b + (j : ZMod m)
    set E' := B.biUnion fun b => (Finset.range (r + 2)).image fun j : ℕ => b + (j : ZMod m)
    have hdisj_r : ∀ b ∈ B, ∀ j ≤ r, b + (j : ZMod m) ∉ R := fun b hb j hj =>
      hdisj b hb j (Nat.le_succ_of_le hj)
    have hE_card : B.card + r ≤ E.card := ih hdisj_r
    have hE_ne : E.Nonempty := by
      obtain ⟨b, hb⟩ := hB
      exact ⟨b, Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩⟩
    have hE_proper : E.card < m := by
      obtain ⟨u, huR⟩ := hR
      have hu_not : u ∉ E := by
        intro huE
        rw [Finset.mem_biUnion] at huE
        obtain ⟨b, hb, hu2⟩ := huE
        rw [Finset.mem_image] at hu2
        obtain ⟨j, hj, rfl⟩ := hu2
        exact hdisj_r b hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) huR
      have hsub : E ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.subset_univ _, fun h => hu_not (by rw [h]; exact Finset.mem_univ u)⟩
      simpa [ZMod.card] using Finset.card_lt_card hsub
    have hstep : E.card + 1 ≤ (E ∪ E.image (· + 1)).card :=
      cyclic_step_card E hE_ne hE_proper
    have hsub : E ∪ E.image (· + 1) ⊆ E' := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyE | hyS
      · rw [Finset.mem_biUnion] at hyE ⊢
        obtain ⟨b, hb, hy2⟩ := hyE
        rw [Finset.mem_image] at hy2
        obtain ⟨j, hj, rfl⟩ := hy2
        exact ⟨b, hb, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), rfl⟩⟩
      · rw [Finset.mem_image] at hyS
        obtain ⟨z, hzE, rfl⟩ := hyS
        rw [Finset.mem_biUnion] at hzE ⊢
        obtain ⟨b, hb, hz2⟩ := hzE
        rw [Finset.mem_image] at hz2
        obtain ⟨j, hj, rfl⟩ := hz2
        refine ⟨b, hb, Finset.mem_image.mpr ⟨j + 1, ?_, ?_⟩⟩
        · exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj))
        · push_cast; ring
    have hle : (E ∪ E.image (· + 1)).card ≤ E'.card := Finset.card_le_card hsub
    omega

/-- **Book-proof cyclic-window intersection bound:** for every `1 ≤ k < m` and nonempty
`R, G ⊆ ZMod m` with `R ⊆ ⋂_{t ∈ G} S_t`, we have `|R| + |G| ≤ k + 1`. -/
theorem cyclic_window_inter_card_bound {m k : ℕ} [NeZero m] (hk : k < m)
    {R G : Finset (ZMod m)} (hR : R.Nonempty) (hG : G.Nonempty)
    (hsub : ∀ t ∈ G, R ⊆ cyclicWindow m k t) :
    R.card + G.card ≤ k + 1 := by
  let B : Finset (ZMod m) := G.image (fun t => t + (k : ZMod m))
  have hB_card : B.card = G.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
  have hB_ne : B.Nonempty := hG.image _
  set r := m - k - 1
  have hdisj : ∀ b ∈ B, ∀ j ≤ r, b + (j : ZMod m) ∉ R := by
    intro b hb j hj hmem
    rw [Finset.mem_image] at hb
    obtain ⟨t, htG, rfl⟩ := hb
    have hin := hsub t htG hmem
    rw [cyclicWindow, Finset.mem_image] at hin
    obtain ⟨i, hi, heq⟩ := hin
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hmod : ((k + j : ℕ) : ZMod m) = (i : ZMod m) := by
      have h1 : t + ((k + j : ℕ) : ZMod m) = t + (i : ZMod m) := by
        push_cast; rw [← add_assoc]; exact heq.symm
      exact add_left_cancel h1
    rw [ZMod.natCast_eq_natCast_iff'] at hmod
    have hkj_lt : k + j < m := by omega
    have hi_lt_m : i < m := lt_trans hi_lt hk
    rw [Nat.mod_eq_of_lt hkj_lt, Nat.mod_eq_of_lt hi_lt_m] at hmod
    omega
  set E := B.biUnion fun b => (Finset.range (r + 1)).image fun j : ℕ => b + (j : ZMod m)
  have hE_ge : B.card + r ≤ E.card := cyclic_minkowski_card B R hB_ne hR r hdisj
  have hE_disj : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro x hxE hxR
    rw [Finset.mem_biUnion] at hxE
    obtain ⟨b, hb, hx2⟩ := hxE
    rw [Finset.mem_image] at hx2
    obtain ⟨j, hj, rfl⟩ := hx2
    exact hdisj b hb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hxR
  have htot : E.card + R.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hE_disj]
    simpa [ZMod.card] using Finset.card_le_card (Finset.subset_univ (E ∪ R))
  omega

/-- Corollary: any element `u ∈ ZMod m` belongs to at most `k` cyclic windows of length `k`,
and if `|G| = k` then `|R| = 1`. -/
lemma cyclic_window_count_le_k {m k : ℕ} [NeZero m] (hk : k < m)
    {R G : Finset (ZMod m)} (hR : R.Nonempty) (hG : G.Nonempty)
    (hsub : ∀ t ∈ G, R ⊆ cyclicWindow m k t) :
    G.card ≤ k := by
  have h := cyclic_window_inter_card_bound hk hR hG hsub
  have hR1 : 1 ≤ R.card := Finset.one_le_card.mpr hR
  omega

/-- Any element `u ∈ ZMod m` lies in `k` cyclic windows, namely `{u - (k - 1), ..., u}`. -/
lemma mem_cyclicWindow_sub {m k : ℕ} [NeZero m] (t : ZMod m) {i : ℕ} (hi : i < k) :
    t + (i : ZMod m) ∈ cyclicWindow m k t :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- If `k ≥ 2` and `G` is a nonempty proper subset of `ZMod m` with `F = Gᶜ`, there is a
boundary window `t ∈ G` whose predecessor `t - 1 ∈ F`, and `t ∈ S_t ∩ S_{t - 1}`. -/
lemma cyclic_boundary_atom {m k : ℕ} [NeZero m] (hk2 : 2 ≤ k)
    {G : Finset (ZMod m)} (hGne : G.Nonempty) (hGlt : G.card < m) :
    ∃ t ∈ G, t - 1 ∉ G ∧ t ∈ cyclicWindow m k t ∧ t ∈ cyclicWindow m k (t - 1) := by
  have hex : ∃ x ∈ G, x - 1 ∉ G := by
    by_contra hall
    push Not at hall
    obtain ⟨x0, hx0⟩ := hGne
    have hshift : ∀ r : ℕ, x0 - (r : ZMod m) ∈ G := by
      intro r
      induction r with
      | zero => simpa using hx0
      | succ r ih =>
        have := hall _ ih
        simpa [Nat.cast_succ, sub_sub] using this
    have hall_univ : Finset.univ ⊆ G := by
      intro y _
      have hy : x0 - ((x0 - y).val : ZMod m) ∈ G := hshift (x0 - y).val
      simpa [ZMod.natCast_zmod_val, sub_sub_cancel] using hy
    have hcard : m ≤ G.card := by
      simpa [ZMod.card] using Finset.card_le_card hall_univ
    omega
  obtain ⟨t, htG, ht1⟩ := hex
  refine ⟨t, htG, ht1, ?_, ?_⟩
  · simpa using mem_cyclicWindow_sub (m := m) (k := k) t (by omega : 0 < k)
  · have h := mem_cyclicWindow_sub (m := m) (k := k) (t - 1) (by omega : 1 < k)
    simpa using h

/-- **Full cyclic-window uniqueness:** if every cyclic window `U_t = span(A_{S_t})` is
spanned by `k` columns `B_{T_t}` of `B`, then `B = A * P * D`. -/
theorem cyclic_window_full_uniqueness {n m k : ℕ} [NeZero m] (hk1 : 1 ≤ k) (hkm : k < m)
    {A B : Matrix (Fin n) (Fin m) ℝ} (hspark : SparkCondition k A)
    (T : ZMod m → Finset (Fin m))
    (hTcard : ∀ t, (T t).card ≤ k)
    (hspan : ∀ t, colSpan A ((cyclicWindow m k t).image zmodToFin) ≤ colSpan B (T t)) :
    ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → ℝ),
      (∀ j, d j ≠ 0) ∧ (∀ j, col B j = d j • col A (σ j)) := by
  classical
  -- Map cyclic window from ZMod m to Fin m via zmodToFin
  let win : ZMod m → Finset (Fin m) := fun t => (cyclicWindow m k t).image zmodToFin
  have hwin_card : ∀ t, (win t).card = k := fun t => by
    rw [Finset.card_image_of_injective _ (zmodToFin_injective), card_cyclicWindow hkm.le]
  -- Each T t has size exactly k and its columns are linearly independent (hence nonzero)
  have hT_exact : ∀ t, (T t).card = k ∧ LinearIndependent ℝ (fun j : T t => col B j.1) ∧
      colSpan B (T t) = colSpan A (win t) := by
    intro t
    have hliA : LinearIndependent ℝ (fun j : win t => col A j.1) :=
      hspark (win t) (by rw [hwin_card]; omega)
    have hdimA : Module.finrank ℝ (colSpan A (win t)) = k := by
      rw [colSpan_eq_span_range, finrank_span_eq_card hliA, Fintype.card_coe, hwin_card]
    have hdimB_le : Module.finrank ℝ (colSpan B (T t)) ≤ (T t).card := by
      rw [colSpan]
      calc Module.finrank ℝ (Submodule.span ℝ (Set.image (col B) (T t : Set (Fin m))))
          ≤ ((T t).image (col B)).card := by
            rw [← Finset.coe_image]; exact finrank_span_finset_le_card _
        _ ≤ (T t).card := Finset.card_image_le
    have hle : Module.finrank ℝ (colSpan A (win t)) ≤ Module.finrank ℝ (colSpan B (T t)) :=
      Submodule.finrank_mono (hspan t)
    have hcard_eq : (T t).card = k := by have := hTcard t; omega
    have hdimB_eq : Module.finrank ℝ (colSpan B (T t)) = (T t).card := by omega
    have hliB : LinearIndependent ℝ (fun j : T t => col B j.1) := by
      have hcard_fin : Fintype.card (T t) = Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : T t => col B j.1)) := by
        rw [← colSpan_eq_span_range, hdimB_eq, Fintype.card_coe]
      exact linearIndependent_iff_card_eq_finrank_span.mpr hcard_fin
    have heq : colSpan B (T t) = colSpan A (win t) := by
      exact (Submodule.eq_of_le_of_finrank_eq (hspan t) (by rw [hdimA, hdimB_eq, hcard_eq])).symm
    exact ⟨hcard_eq, hliB, heq⟩
  -- For each column j of B, let G_j = {t : j ∈ T t}
  let Gj : Fin m → Finset (ZMod m) := fun j => Finset.univ.filter fun t => j ∈ T t
  -- Every j with G_j nonempty has non-empty intersection R_j and |G_j| ≤ k
  have hGj_le : ∀ j, (Gj j).card ≤ k := by
    intro j
    by_cases hne : (Gj j).Nonempty
    · have hmem : col B j ∈ ⨅ t ∈ Gj j, colSpan A (win t) := by
        rw [Submodule.mem_iInf]
        intro t
        rw [Submodule.mem_iInf]
        intro ht
        have hjT : j ∈ T t := (Finset.mem_filter.mp ht).2
        rw [← (hT_exact t).2.2]
        exact Submodule.subset_span ⟨j, hjT, rfl⟩
      rw [spark_colSpan_iInf hspark (Gj j) hne win (fun t _ => (hwin_card t).le)] at hmem
      have hBj_ne : col B j ≠ 0 := by
        obtain ⟨t0, ht0⟩ := hne
        have hjT0 : j ∈ T t0 := (Finset.mem_filter.mp ht0).2
        exact (hT_exact t0).2.1.ne_zero ⟨j, hjT0⟩
      set Rfin := (Gj j).inf' hne win
      have hRfin_ne : Rfin.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, colSpan, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
          Submodule.mem_bot] at hmem
        exact hBj_ne hmem
      -- Pull Rfin back to ZMod m
      let Rz : Finset (ZMod m) := Rfin.image (fun u : Fin m => (u.1 : ZMod m))
      have hRz_ne : Rz.Nonempty := hRfin_ne.image _
      have hRz_sub : ∀ t ∈ Gj j, Rz ⊆ cyclicWindow m k t := by
        intro t ht u hu
        rw [Finset.mem_image] at hu
        obtain ⟨v, hvR, rfl⟩ := hu
        have hv_win : v ∈ win t := Finset.inf'_le win ht hvR
        rw [Finset.mem_image] at hv_win
        obtain ⟨w, hw, rfl⟩ := hv_win
        simpa using hw
      exact cyclic_window_count_le_k hkm hRz_ne hne hRz_sub
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  -- Double count: ∑ j, |Gj j| = ∑ t, |T t| = m * k
  have hsum_eq : ∑ j : Fin m, (Gj j).card = m * k := by
    have h1 : ∑ j : Fin m, (Gj j).card = ∑ t : ZMod m, (T t).card := by
      simp_rw [Gj, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp
    rw [h1]
    have h2 : ∑ t : ZMod m, (T t).card = ∑ _t : ZMod m, k :=
      Finset.sum_congr rfl fun t _ => (hT_exact t).1
    rw [h2, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  -- Therefore |Gj j| = k for every j
  have hGj_eq : ∀ j : Fin m, (Gj j).card = k := by
    intro j
    by_contra hne
    have hlt : (Gj j).card < k := lt_of_le_of_ne (hGj_le j) hne
    have hsum_lt : ∑ i : Fin m, (Gj i).card < ∑ _i : Fin m, k :=
      Finset.sum_lt_sum (fun i _ => hGj_le i) ⟨j, Finset.mem_univ j, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
    omega
  -- Hence every column B_j is a nonzero scalar multiple of a unique atom A_{σ(j)}
  have hcol_atom : ∀ j : Fin m, ∃ (u : Fin m) (c : ℝ), c ≠ 0 ∧ col B j = c • col A u := by
    intro j
    have hne : (Gj j).Nonempty := Finset.card_pos.mp (by rw [hGj_eq j]; omega)
    have hmem : col B j ∈ ⨅ t ∈ Gj j, colSpan A (win t) := by
      rw [Submodule.mem_iInf]; intro t; rw [Submodule.mem_iInf]; intro ht
      have hjT : j ∈ T t := (Finset.mem_filter.mp ht).2
      rw [← (hT_exact t).2.2]
      exact Submodule.subset_span ⟨j, hjT, rfl⟩
    rw [spark_colSpan_iInf hspark (Gj j) hne win (fun t _ => (hwin_card t).le)] at hmem
    have hBj_ne : col B j ≠ 0 := by
      obtain ⟨t0, ht0⟩ := hne
      exact (hT_exact t0).2.1.ne_zero ⟨j, (Finset.mem_filter.mp ht0).2⟩
    set Rfin := (Gj j).inf' hne win
    have hRfin_ne : Rfin.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, colSpan, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] at hmem
      exact hBj_ne hmem
    let Rz : Finset (ZMod m) := Rfin.image (fun u : Fin m => (u.1 : ZMod m))
    have hRz_card : Rz.card = Rfin.card := by
      refine Finset.card_image_of_injOn ?_
      intro a _ b _ hab
      rw [ZMod.natCast_eq_natCast_iff'] at hab
      rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hab
      exact Fin.ext hab
    have hRz_sub : ∀ t ∈ Gj j, Rz ⊆ cyclicWindow m k t := by
      intro t ht u hu
      rw [Finset.mem_image] at hu
      obtain ⟨v, hvR, rfl⟩ := hu
      have hv_win : v ∈ win t := Finset.inf'_le win ht hvR
      rw [Finset.mem_image] at hv_win
      obtain ⟨w, hw, rfl⟩ := hv_win
      simpa using hw
    have hbound := cyclic_window_inter_card_bound hkm (hRfin_ne.image _) hne hRz_sub
    have hRcard1 : Rfin.card = 1 := by
      have h1 : 1 ≤ Rfin.card := Finset.one_le_card.mpr hRfin_ne
      rw [hRz_card, hGj_eq j] at hbound
      omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hRcard1
    rw [hu_eq, colSpan, Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc_ne : c ≠ 0 := by
      intro h0; subst h0; simp at hc; exact hBj_ne hc.symm
    exact ⟨u, c, hc_ne, hc.symm⟩
  choose f d hd hcol using hcol_atom
  -- Show f : Fin m → Fin m is surjective (hence a bijection!)
  have hsurj : Function.Surjective f := by
    intro u
    let tu : ZMod m := (u.1 : ZMod m)
    have hu_win : u ∈ win tu := by
      refine Finset.mem_image.mpr ⟨tu, ?_, ?_⟩
      · simpa using mem_cyclicWindow_sub (m := m) (k := k) tu (by omega : 0 < k)
      · ext; simp [zmodToFin, tu, ZMod.val_natCast, Nat.mod_eq_of_lt u.2]
    have hau_mem : col A u ∈ colSpan B (T tu) := by
      rw [(hT_exact tu).2.2]
      exact Submodule.subset_span ⟨u, hu_win, rfl⟩
    rw [mem_colSpan_iff] at hau_mem
    obtain ⟨c, _, hau_eq⟩ := hau_mem
    -- Express col A u as a combination of {col A (f j) : j ∈ T tu}
    by_contra hnot
    push Not at hnot
    set S := insert u ((T tu).image f)
    have hScard : S.card ≤ 2 * k := by
      have h1 : ((T tu).image f).card ≤ (T tu).card := Finset.card_image_le
      have h2 : (T tu).card = k := (hT_exact tu).1
      calc S.card ≤ ((T tu).image f).card + 1 := Finset.card_insert_le _ _
      _ ≤ k + 1 := by omega
      _ ≤ 2 * k := by omega
    have hliS := hspark S hScard
    have hu_not_img : u ∉ (T tu).image f := by
      intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨j, _, hj⟩ := hmem
      exact hnot j hj
    -- Construct a nontrivial linear combination of S equal to 0
    let coeff : Fin m → ℝ := fun v =>
      if v = u then -1 else ∑ j ∈ (T tu).filter (fun j => f j = v), c j * d j
    have hsum0 : ∑ v : S, coeff v.1 • col A v.1 = 0 := by
      rw [Finset.sum_coe_sort S (fun v => coeff v • col A v)]
      rw [Finset.sum_insert hu_not_img]
      have hcu : coeff u = -1 := by simp [coeff]
      rw [hcu, neg_one_smul]
      have hrest : ∑ v ∈ (T tu).image f, coeff v • col A v = col A u := by
        rw [hau_eq]
        have hrew : ∑ j ∈ T tu, c j • col B j = ∑ j ∈ T tu, (c j * d j) • col A (f j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcol j, smul_smul]
        rw [hrew]
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (T tu).image f)
          (fun j hj => Finset.mem_image_of_mem f hj)]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvu : v ≠ u := fun h => hu_not_img (h ▸ hv)
        simp only [coeff, hvu, ↓reduceIte, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.mp hj).2]
      rw [hrest, neg_add_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hliS (fun v : S => coeff v.1) hsum0 ⟨u, Finset.mem_insert_self _ _⟩
    simp [coeff] at h0
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  exact ⟨Equiv.ofBijective f hbij, d, hd, hcol⟩

/-- **Sharp unused-column bound (`z ≤ s - 1` for `1 ≤ s < m`, `k ≥ 2`):**
if `B` spans a nonempty proper subset `G` of `m - s` cyclic windows (`1 ≤ s < m`),
then strictly fewer than `s` columns of `B` can be unused across `G`. -/
theorem cyclic_window_unused_bound {n m k : ℕ} [NeZero m] (hk2 : 2 ≤ k) (hkm : k < m)
    {A B : Matrix (Fin n) (Fin m) ℝ} (hspark : SparkCondition k A)
    (G : Finset (ZMod m)) (hGne : G.Nonempty) (hGlt : G.card < m)
    (T : ZMod m → Finset (Fin m))
    (hTcard : ∀ t ∈ G, (T t).card ≤ k)
    (hspan : ∀ t ∈ G, colSpan A ((cyclicWindow m k t).image zmodToFin) ≤ colSpan B (T t)) :
    (Finset.univ.filter fun j : Fin m => ∀ t ∈ G, j ∉ T t).card ≤ m - G.card - 1 := by
  classical
  let win : ZMod m → Finset (Fin m) := fun t => (cyclicWindow m k t).image zmodToFin
  have hwin_card : ∀ t, (win t).card = k := fun t => by
    rw [Finset.card_image_of_injective _ (zmodToFin_injective), card_cyclicWindow hkm.le]
  have hT_exact : ∀ t ∈ G, (T t).card = k ∧ LinearIndependent ℝ (fun j : T t => col B j.1) ∧
      colSpan B (T t) = colSpan A (win t) := by
    intro t ht
    have hliA : LinearIndependent ℝ (fun j : win t => col A j.1) :=
      hspark (win t) (by rw [hwin_card]; omega)
    have hdimA : Module.finrank ℝ (colSpan A (win t)) = k := by
      rw [colSpan_eq_span_range, finrank_span_eq_card hliA, Fintype.card_coe, hwin_card]
    have hdimB_le : Module.finrank ℝ (colSpan B (T t)) ≤ (T t).card := by
      rw [colSpan]
      calc Module.finrank ℝ (Submodule.span ℝ (Set.image (col B) (T t : Set (Fin m))))
          ≤ ((T t).image (col B)).card := by
            rw [← Finset.coe_image]; exact finrank_span_finset_le_card _
        _ ≤ (T t).card := Finset.card_image_le
    have hle : Module.finrank ℝ (colSpan A (win t)) ≤ Module.finrank ℝ (colSpan B (T t)) :=
      Submodule.finrank_mono (hspan t ht)
    have hcard_eq : (T t).card = k := by have := hTcard t ht; omega
    have hdimB_eq : Module.finrank ℝ (colSpan B (T t)) = (T t).card := by omega
    have hliB : LinearIndependent ℝ (fun j : T t => col B j.1) := by
      have hcard_fin : Fintype.card (T t) = Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : T t => col B j.1)) := by
        rw [← colSpan_eq_span_range, hdimB_eq, Fintype.card_coe]
      exact linearIndependent_iff_card_eq_finrank_span.mpr hcard_fin
    exact ⟨hcard_eq, hliB, (Submodule.eq_of_le_of_finrank_eq (hspan t ht) (by rw [hdimA, hdimB_eq, hcard_eq])).symm⟩
  let Gj : Fin m → Finset (ZMod m) := fun j => G.filter fun t => j ∈ T t
  let Z : Finset (Fin m) := Finset.univ.filter fun j => ∀ t ∈ G, j ∉ T t
  let U : Finset (Fin m) := Finset.univ.filter fun j => ∃ t ∈ G, j ∈ T t
  have hZU : Z.card + U.card = m := by
    have hdisj : Disjoint Z U := by
      rw [Finset.disjoint_left]
      intro j hjZ hjU
      obtain ⟨t, htG, hjT⟩ := (Finset.mem_filter.mp hjU).2
      exact (Finset.mem_filter.mp hjZ).2 t htG hjT
    have hunion : Z ∪ U = Finset.univ := by
      ext j; simp only [Finset.mem_union, Z, U, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ t ∈ G, j ∈ T t
      · exact Or.inr h
      · push Not at h; exact Or.inl h
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  -- Every j ∈ U has |Gj j| ≤ k
  have hGj_le : ∀ j ∈ U, (Gj j).card ≤ k := by
    intro j hjU
    obtain ⟨t0, ht0G, hjT0⟩ := (Finset.mem_filter.mp hjU).2
    have hne : (Gj j).Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0G, hjT0⟩⟩
    have hmem : col B j ∈ ⨅ t ∈ Gj j, colSpan A (win t) := by
      rw [Submodule.mem_iInf]; intro t; rw [Submodule.mem_iInf]; intro ht
      have htG : t ∈ G := (Finset.mem_filter.mp ht).1
      have hjT : j ∈ T t := (Finset.mem_filter.mp ht).2
      rw [← (hT_exact t htG).2.2]
      exact Submodule.subset_span ⟨j, hjT, rfl⟩
    rw [spark_colSpan_iInf hspark (Gj j) hne win (fun t _ => (hwin_card t).le)] at hmem
    have hBj_ne : col B j ≠ 0 := (hT_exact t0 ht0G).2.1.ne_zero ⟨j, hjT0⟩
    set Rfin := (Gj j).inf' hne win
    have hRfin_ne : Rfin.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, colSpan, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] at hmem
      exact hBj_ne hmem
    let Rz : Finset (ZMod m) := Rfin.image (fun u : Fin m => (u.1 : ZMod m))
    have hRz_sub : ∀ t ∈ Gj j, Rz ⊆ cyclicWindow m k t := by
      intro t ht u hu
      rw [Finset.mem_image] at hu
      obtain ⟨v, hvR, rfl⟩ := hu
      have hv_win : v ∈ win t := Finset.inf'_le win ht hvR
      rw [Finset.mem_image] at hv_win
      obtain ⟨w, hw, rfl⟩ := hv_win
      simpa using hw
    exact cyclic_window_count_le_k hkm (hRfin_ne.image _) hne hRz_sub
  -- Double count ∑_{j ∈ U} |Gj j| = G.card * k
  have hsum_eq : ∑ j ∈ U, (Gj j).card = G.card * k := by
    have h1 : ∑ j ∈ U, (Gj j).card = ∑ j : Fin m, (Gj j).card := by
      apply Finset.sum_subset (Finset.subset_univ U)
      intro j _ hjU
      have h0 : Gj j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact hjU (Finset.mem_filter.mpr ⟨Finset.mem_univ j, t, (Finset.mem_filter.mp ht).1,
          (Finset.mem_filter.mp ht).2⟩)
      simp [h0]
    rw [h1]
    have h2 : ∑ j : Fin m, (Gj j).card = ∑ t ∈ G, (T t).card := by
      simp_rw [Gj, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp
    rw [h2]
    have h3 : ∑ t ∈ G, (T t).card = ∑ _t ∈ G, k :=
      Finset.sum_congr rfl fun t ht => (hT_exact t ht).1
    rw [h3, Finset.sum_const, smul_eq_mul]
  -- So G.card ≤ U.card, i.e., Z.card ≤ m - G.card. Now rule out Z.card = m - G.card!
  have hGU : G.card ≤ U.card := by
    have hle : ∑ j ∈ U, (Gj j).card ≤ ∑ _j ∈ U, k := Finset.sum_le_sum hGj_le
    rw [hsum_eq, Finset.sum_const, smul_eq_mul] at hle
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  change Z.card ≤ m - G.card - 1
  by_contra hbig
  have hZeq : Z.card = m - G.card := by omega
  have hUeq : U.card = G.card := by omega
  -- Then every j ∈ U has |Gj j| = k
  have hGj_eq : ∀ j ∈ U, (Gj j).card = k := by
    intro j hjU
    by_contra hne
    have hlt : (Gj j).card < k := lt_of_le_of_ne (hGj_le j hjU) hne
    have hsum_lt : ∑ i ∈ U, (Gj i).card < ∑ _i ∈ U, k :=
      Finset.sum_lt_sum hGj_le ⟨j, hjU, hlt⟩
    rw [hsum_eq, Finset.sum_const, smul_eq_mul, hUeq] at hsum_lt
    omega
  -- Pick boundary window t0 ∈ G with t0 - 1 ∉ G and atom t0 ∈ S_{t0} ∩ S_{t0 - 1}
  obtain ⟨t0, ht0G, ht0_pred, ht0_in, ht0_in_pred⟩ := cyclic_boundary_atom hk2 hGne hGlt
  -- Every j ∈ T t0 belongs to U, has |Gj j| = k, so col B j = c_j • col A (u_j)
  -- where u_j is NOT t0 (because t0 - 1 ∉ G while t0 ∈ S_{t0 - 1}, so u_j can't lie in k windows of G if u_j = t0!)
  have hT0_atom : ∀ j ∈ T t0, ∃ (u : Fin m) (c : ℝ), u ≠ zmodToFin t0 ∧ col B j = c • col A u := by
    intro j hjT0
    have hjU : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ j, t0, ht0G, hjT0⟩
    have hne : (Gj j).Nonempty := ⟨t0, Finset.mem_filter.mpr ⟨ht0G, hjT0⟩⟩
    have hmem : col B j ∈ ⨅ t ∈ Gj j, colSpan A (win t) := by
      rw [Submodule.mem_iInf]; intro t; rw [Submodule.mem_iInf]; intro ht
      rw [← (hT_exact t (Finset.mem_filter.mp ht).1).2.2]
      exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp ht).2, rfl⟩
    rw [spark_colSpan_iInf hspark (Gj j) hne win (fun t _ => (hwin_card t).le)] at hmem
    have hBj_ne : col B j ≠ 0 := (hT_exact t0 ht0G).2.1.ne_zero ⟨j, hjT0⟩
    set Rfin := (Gj j).inf' hne win
    have hRfin_ne : Rfin.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, colSpan, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] at hmem
      exact hBj_ne hmem
    let Rz : Finset (ZMod m) := Rfin.image (fun u : Fin m => (u.1 : ZMod m))
    have hRz_card : Rz.card = Rfin.card := by
      refine Finset.card_image_of_injOn ?_
      intro a _ b _ hab
      rw [ZMod.natCast_eq_natCast_iff'] at hab
      rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hab
      exact Fin.ext hab
    have hRz_sub : ∀ t ∈ Gj j, Rz ⊆ cyclicWindow m k t := by
      intro t ht u hu
      rw [Finset.mem_image] at hu
      obtain ⟨v, hvR, rfl⟩ := hu
      have hv_win : v ∈ win t := Finset.inf'_le win ht hvR
      rw [Finset.mem_image] at hv_win
      obtain ⟨w, hw, rfl⟩ := hv_win
      simpa using hw
    have hbound := cyclic_window_inter_card_bound hkm (hRfin_ne.image _) hne hRz_sub
    have hRcard1 : Rfin.card = 1 := by
      have h1 : 1 ≤ Rfin.card := Finset.one_le_card.mpr hRfin_ne
      rw [hRz_card, hGj_eq j hjU] at hbound
      omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hRcard1
    rw [hu_eq, colSpan, Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hu_ne : u ≠ zmodToFin t0 := by
      intro heq
      subst heq
      -- Then t0 lies in every window of Gj j AND ALSO in S_{t0 - 1}, where t0 - 1 ∉ Gj j!
      have ht0_not_Gj : t0 - 1 ∉ Gj j := fun h => ht0_pred (Finset.mem_filter.mp h).1
      let G' := insert (t0 - 1) (Gj j)
      have hG'_sub : ∀ t ∈ G', ({t0} : Finset (ZMod m)) ⊆ cyclicWindow m k t := by
        intro t ht
        rw [Finset.singleton_subset_iff]
        rcases Finset.mem_insert.mp ht with rfl | htGj
        · exact ht0_in_pred
        · have ht0_Rz : t0 ∈ Rz := by
            refine Finset.mem_image.mpr ⟨zmodToFin t0, ?_, ?_⟩
            · rw [hu_eq]; exact Finset.mem_singleton_self _
            · simp
          exact hRz_sub t htGj ht0_Rz
      have hle_k := cyclic_window_count_le_k hkm (Finset.singleton_nonempty t0)
        (Finset.insert_nonempty _ _) hG'_sub
      rw [Finset.card_insert_of_notMem ht0_not_Gj, hGj_eq j hjU] at hle_k
      omega
    exact ⟨u, c, hu_ne, hc.symm⟩
  -- Now col A (zmodToFin t0) ∈ colSpan A (win t0) = colSpan B (T t0), contradicting spark-k!
  let u0 : Fin m := zmodToFin t0
  have hu0_mem : col A u0 ∈ colSpan B (T t0) := by
    rw [(hT_exact t0 ht0G).2.2]
    exact Submodule.subset_span ⟨u0, Finset.mem_image_of_mem zmodToFin ht0_in, rfl⟩
  rw [mem_colSpan_iff] at hu0_mem
  obtain ⟨α, _, hu0_eq⟩ := hu0_mem
  choose f d hne_u0 hcolB using fun j : T t0 => hT0_atom j.1 j.2
  set S := insert u0 ((T t0).attach.image f)
  have hScard : S.card ≤ 2 * k := by
    have h1 : ((T t0).attach.image f).card ≤ (T t0).attach.card := Finset.card_image_le
    have h2 : (T t0).attach.card = k := by rw [Finset.card_attach, (hT_exact t0 ht0G).1]
    calc S.card ≤ ((T t0).attach.image f).card + 1 := Finset.card_insert_le _ _
    _ ≤ k + 1 := by omega
    _ ≤ 2 * k := by omega
  have hu0_not_img : u0 ∉ (T t0).attach.image f := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨j, _, hj⟩ := hm
    exact hne_u0 j hj
  let coeff : Fin m → ℝ := fun v =>
    if v = u0 then -1
    else ∑ j ∈ (T t0).attach.filter (fun j => f j = v), α j.1 * d j
  have hsum0 : ∑ v : S, coeff v.1 • col A v.1 = 0 := by
    rw [Finset.sum_coe_sort S (fun v => coeff v • col A v)]
    rw [Finset.sum_insert hu0_not_img]
    have hcu : coeff u0 = -1 := by simp [coeff]
    rw [hcu, neg_one_smul]
    have hrest : ∑ v ∈ (T t0).attach.image f, coeff v • col A v = col A u0 := by
      rw [hu0_eq, ← Finset.sum_attach (T t0) (fun j => α j • col B j)]
      have hrew : ∑ j ∈ (T t0).attach, α j.1 • col B j.1 =
          ∑ j ∈ (T t0).attach, (α j.1 * d j) • col A (f j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcolB j, smul_smul]
      rw [hrew]
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (T t0).attach.image f)
        (fun j hj => Finset.mem_image_of_mem f hj)]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvu : v ≠ u0 := fun h => hu0_not_img (h ▸ hv)
      simp only [coeff, hvu, ↓reduceIte, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.mp hj).2]
    rw [hrest, neg_add_cancel]
  have h0 := Fintype.linearIndependent_iff.mp (hspark S hScard)
    (fun v : S => coeff v.1) hsum0 ⟨u0, Finset.mem_insert_self _ _⟩
  simp [coeff] at h0

/-! ## Section 4: Exact Parameter-Dimension Inequalities -/

/-- Fixed-rank dimension inequality (`2 ≤ k ≤ m - 2`, `N = m(d - 1) + 1`):
with `r_0 = d` and `r_t = d - 1` (`t ≠ 0`), every failure pattern `1 ≤ s ≤ m` with
`z ≤ s - 1` (for `s < m`) or `z ≤ m` (for `s = m`) has strictly smaller domain
dimension than codomain dimension. -/
theorem dim_bound_fixed_d {m k d s z : ℕ}
    (hk2 : 2 ≤ k) (hkm : k ≤ m - 2) (hd_lo : min (2 * k) m ≤ d)
    (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hz : s < m → z ≤ s - 1) (hzm : z ≤ s) :
    z * (d - 1 - k) + s * k <
      if s = m then m * (d - 1) + 1 else s * (d - 1) := by
  have hd_ge : k + 2 ≤ d := by
    rcases le_total (2 * k) m with h | h
    · rw [min_eq_left h] at hd_lo; omega
    · rw [min_eq_right h] at hd_lo; omega
  split_ifs with heq
  · rw [heq] at hzm ⊢
    have h1 : z * (d - 1 - k) ≤ m * (d - 1 - k) := Nat.mul_le_mul_right _ hzm
    have h2 : m * (d - 1 - k) + m * k = m * (d - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  · have hslt : s < m := lt_of_le_of_ne hsm heq
    have hz' : z ≤ s - 1 := hz hslt
    have h1 : z * (d - 1 - k) ≤ (s - 1) * (d - 1 - k) := Nat.mul_le_mul_right _ hz'
    have h2 : (s - 1) * (d - 1 - k) + (d - 1 - k) = s * (d - 1 - k) := by
      cases s with
      | zero => omega
      | succ s' => simp [Nat.succ_mul]
    have h3 : s * (d - 1 - k) + s * k = s * (d - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hpos : 1 ≤ d - 1 - k := by omega
    omega

/-- Uniform dimension inequality for `k = m - 1` (`N = m^2`). -/
theorem dim_bound_k_eq_m_sub_1 {m s : ℕ} (hm : 2 ≤ m) (hs1 : 1 ≤ s) :
    s * (m - 1) < s * m := by
  have : m - 1 < m := by omega
  exact Nat.mul_lt_mul_of_pos_left this (by omega)

/-- Universal dimension inequality (`2 ≤ k < m/2`, `N = m * (m^2 / 4 + k + 1)`):
works simultaneously for EVERY rank `d ∈ [2k, m]` and EVERY failure count `1 ≤ s ≤ m`. -/
theorem dim_bound_universal {m k d s z : ℕ}
    (hk2 : 2 ≤ k) (h2km : 2 * k < m) (hd_lo : 2 * k ≤ d) (hd_hi : d ≤ m)
    (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hz1 : s = 1 → z = 0) (hz : s < m → z ≤ s - 1) (hzm : z ≤ s) :
    d * (m - d) + (z * (d - 1 - k) + s * k) < s * (m * m / 4 + k + 1) := by
  have hquad : d * (m - d) ≤ m * m / 4 := by
    have h4 : 4 * (d * (m - d)) ≤ m * m := by
      zify [hd_hi]
      nlinarith [sq_nonneg (2 * (d : ℤ) - (m : ℤ))]
    omega
  by_cases hdm : d = m
  · rw [hdm]
    simp only [Nat.sub_self, mul_zero, zero_add]
    have h1 : z * (m - 1 - k) + s * k ≤ s * (m - 1) := by
      have hzle : z * (m - 1 - k) ≤ s * (m - 1 - k) := Nat.mul_le_mul_right _ hzm
      have hsum : s * (m - 1 - k) + s * k = s * (m - 1) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    have hm5 : 5 ≤ m := by omega
    have h4big : 4 * (m - 1) < m * m := by
      zify [(show 1 ≤ m by omega)]
      nlinarith
    have hbig : m - 1 < m * m / 4 + k + 1 := by omega
    calc z * (m - 1 - k) + s * k ≤ s * (m - 1) := h1
      _ < s * (m * m / 4 + k + 1) := Nat.mul_lt_mul_of_pos_left hbig (by omega)
  · have hdlt : d < m := lt_of_le_of_ne hd_hi hdm
    have hmd1 : 1 ≤ m - d := by omega
    by_cases hs_one : s = 1
    · rw [hs_one, hz1 hs_one]
      simp only [zero_mul, zero_add, one_mul]
      omega
    · by_cases hs_full : s = m
      · rw [hs_full] at hzm ⊢
        have h1 : z * (d - 1 - k) + m * k ≤ m * (d - 1) := by
          have hzle : z * (d - 1 - k) ≤ m * (d - 1 - k) := Nat.mul_le_mul_right _ hzm
          have hsum : m * (d - 1 - k) + m * k = m * (d - 1) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hstep : d * (m - d) + m * (d - 1) < m * (d * (m - d) + k + 1) := by
          have hmd_ge : d ≤ d * (m - d) := Nat.le_mul_of_pos_right d (by omega)
          zify [hd_hi, (show 1 ≤ d by omega)] at hmd_ge ⊢
          nlinarith
        have hmon : m * (d * (m - d) + k + 1) ≤ m * (m * m / 4 + k + 1) :=
          Nat.mul_le_mul_left m (by omega)
        omega
      · have hs2 : 2 ≤ s := by omega
        have hslt : s < m := lt_of_le_of_ne hsm hs_full
        have hz' : z ≤ s - 1 := hz hslt
        have h1 : z * (d - 1 - k) ≤ (s - 1) * (d - 1 - k) := Nat.mul_le_mul_right _ hz'
        have hdk : d - 1 - k + k = d - 1 := Nat.sub_add_cancel (by omega)
        have hstep : d * (m - d) + ((s - 1) * (d - 1 - k) + s * k) <
            s * (d * (m - d) + k + 1) := by
          have hmd_ge : d ≤ d * (m - d) := Nat.le_mul_of_pos_right d (by omega)
          zify [hd_hi, hs1, (show 1 ≤ d by omega), (show k ≤ d - 1 by omega)] at hmd_ge hdk ⊢
          nlinarith
        have hmon : s * (d * (m - d) + k + 1) ≤ s * (m * m / 4 + k + 1) :=
          Nat.mul_le_mul_left s (by omega)
        omega

/-! ## Section 5: Analytic & Algebraic Elimination Pillars -/

section Elimination

open MeasureTheory

/-- **Failed-sample rational parameterization:** if `A_{S_t} c ∈ span(B_{T'})` and
`[B_{T'} | -A_Q]_J` is an invertible square submatrix with `|Q| ≥ 1`, then the `Q`-entries
of `c` are uniquely determined by the inverse matrix applied to the remaining `|S_t \ Q| ≤ k - 1`
free entries of `c`. -/
theorem failed_sample_rational_param {n m r1 r2 : ℕ}
    {A B : Matrix (Fin n) (Fin m) ℝ}
    (T' : Fin r1 → Fin m) (Q : Fin r2 → Fin m) (R : Finset (Fin m))
    (J : Fin (r1 + r2) → Fin n)
    (N : Matrix (Fin (r1 + r2)) (Fin (r1 + r2)) ℝ)
    (hN_def : ∀ i : Fin (r1 + r2), ∀ j : Fin (r1 + r2),
      N i j = if h : j.1 < r1 then B (J i) (T' ⟨j.1, h⟩)
              else -A (J i) (Q ⟨j.1 - r1, by omega⟩))
    (hN_unit : IsUnit N.det)
    (c : Fin m → ℝ) (w : Fin r1 → ℝ)
    (hdecomp : ∑ a : Fin r1, w a • col B (T' a) =
      (∑ b : Fin r2, c (Q b) • col A (Q b)) + ∑ u ∈ R, c u • col A u) :
    let rhs : Fin (r1 + r2) → ℝ := fun i => ∑ u ∈ R, c u * A (J i) u
    let sol : Fin (r1 + r2) → ℝ := N⁻¹.mulVec rhs
    ∀ b : Fin r2, c (Q b) = sol ⟨r1 + b.1, by omega⟩ := by
  intro rhs sol b
  let z : Fin (r1 + r2) → ℝ := fun j =>
    if h : j.1 < r1 then w ⟨j.1, h⟩ else c (Q ⟨j.1 - r1, by omega⟩)
  have hNz : N.mulVec z = rhs := by
    ext i
    have hi := congrFun hdecomp (J i)
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, col] at hi
    simp only [Matrix.mulVec, dotProduct, hN_def, z, rhs]
    have hsplit :
        ∑ j : Fin (r1 + r2),
          (if h : j.1 < r1 then B (J i) (T' ⟨j.1, h⟩)
           else -A (J i) (Q ⟨j.1 - r1, by omega⟩)) *
          (if h : j.1 < r1 then w ⟨j.1, h⟩ else c (Q ⟨j.1 - r1, by omega⟩)) =
        (∑ a : Fin r1, B (J i) (T' a) * w a) +
        (∑ b' : Fin r2, -A (J i) (Q b') * c (Q b')) := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        simp [Fin.castAdd]
      · refine Finset.sum_congr rfl fun b' _ => ?_
        have hnot : ¬ (r1 + b'.1 < r1) := by omega
        have hsub : r1 + b'.1 - r1 = b'.1 := by omega
        simp [Fin.natAdd, hnot, hsub]
    rw [hsplit]
    have h1 : ∑ a : Fin r1, B (J i) (T' a) * w a = ∑ a : Fin r1, w a * B (J i) (T' a) :=
      Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h2 : ∑ b' : Fin r2, -A (J i) (Q b') * c (Q b') =
        -(∑ b' : Fin r2, c (Q b') * A (J i) (Q b')) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b' _ => by ring
    rw [h1, h2, hi]
    ring
  have hz_eq : z = sol := by
    dsimp only [sol]
    rw [← hNz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN_unit, Matrix.one_mulVec]
  have hnot : ¬ (r1 + b.1 < r1) := by omega
  have hsub : r1 + b.1 - r1 = b.1 := by omega
  have hzb := congrFun hz_eq ⟨r1 + b.1, by omega⟩
  simpa [z, hnot, hsub] using hzb

/-- **Hausdorff-measure null image (compact case):** the image of a compact set `K ⊆ ℝ^M`
under a Lipschitz map into `ℝ^D` with `M < D` has Lebesgue measure zero. -/
theorem volume_image_eq_zero_of_lipschitzOn_compact {M D : ℕ} (hMD : M < D)
    {K : Set (Fin M → ℝ)} (hK : IsCompact K)
    {f : (Fin M → ℝ) → (Fin D → ℝ)} {C : NNReal} (hf : LipschitzOnWith C f K) :
    volume (f '' K) = 0 := by
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hvolD : (volume : Measure (Fin D → ℝ)) = μH[(D : ℝ)] := by
    simpa [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin D)).symm
  have hvolM : (volume : Measure (Fin M → ℝ)) = μH[(M : ℝ)] := by
    simpa [Fintype.card_fin] using (MeasureTheory.hausdorffMeasure_pi_real (ι := Fin M)).symm
  rw [hvolD]
  have hle := hf.hausdorffMeasure_image_le hD_nonneg
  have hKM_ne_top : μH[(M : ℝ)] K ≠ ⊤ := by
    rw [← hvolM]
    exact hK.measure_lt_top.ne
  have hKD_zero : μH[(D : ℝ)] K = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (Nat.cast_lt.mpr hMD) K).resolve_right hKM_ne_top
  rw [hKD_zero, mul_zero] at hle
  exact le_antisymm hle (by simp)

/-- **Hausdorff-measure null image (locally Lipschitz):** any locally Lipschitz
(in particular `C¹` / rational) map `f : U ⊆ ℝ^M → ℝ^D` with `M < D` has Lebesgue-null image. -/
theorem volume_image_eq_zero_of_locallyLipschitz {M D : ℕ} (hMD : M < D)
    {U : Set (Fin M → ℝ)}
    {f : (Fin M → ℝ) → (Fin D → ℝ)}
    (hf : ∀ x ∈ U, ∃ r > 0, ∃ C : NNReal,
      LipschitzOnWith C f (Metric.closedBall x r)) :
    volume (f '' U) = 0 := by
  choose r hr C hLip using fun x : U => hf x.1 x.2
  have hopen : ∀ x : U, IsOpen (Metric.ball x.1 (r x)) := fun x => Metric.isOpen_ball
  have hcov : U ⊆ ⋃ x : U, Metric.ball x.1 (r x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball x.1 (r x)) hopen
  have hsub : f '' U ⊆ ⋃ x ∈ s, f '' Metric.closedBall x.1 (r x) := by
    rintro y ⟨x, hxU, rfl⟩
    have hx1 : x ∈ ⋃ a : U, Metric.ball a.1 (r a) := hcov hxU
    rw [← hs_cov, Set.mem_iUnion₂] at hx1
    obtain ⟨a, ha, hxa⟩ := hx1
    exact Set.mem_iUnion₂.mpr ⟨a, ha, ⟨x, Metric.ball_subset_closedBall hxa, rfl⟩⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff hs_count]
  intro a _
  exact volume_image_eq_zero_of_lipschitzOn_compact hMD (isCompact_closedBall a.1 (r a)) (hLip a)

/-- **Tonelli quantifier swap:** if a measurable bad set `E ⊆ α × β` has null `β`-slices
for `μ`-a.e. `a`, then for `ν`-a.e. `b` its `α`-slice is `μ`-null. -/
theorem tonelli_null_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E)
    (hslice : ∀ᵐ a ∂μ, ν (Prod.mk a ⁻¹' E) = 0) :
    ∀ᵐ b ∂ν, μ ((fun a => (a, b)) ⁻¹' E) = 0 := by
  have hprod0 : (μ.prod ν) E = 0 := by
    rw [Measure.prod_apply hE]
    exact lintegral_eq_zero_iff (measurable_measure_prodMk_left hE) |>.mpr hslice
  rw [Measure.prod_apply_symm hE] at hprod0
  exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hE)).mp hprod0

/-- **Transcendence-degree avoidance:** an algebraically independent tuple `c : Fin D → L`
over a field `K` cannot lie inside the subfield generated by `M < D` parameters `t : Fin M → L`. -/
theorem algebraicIndependent_not_subset_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {M D : ℕ} (hMD : M < D) (t : Fin M → L) (c : Fin D → L)
    (hc : AlgebraicIndependent K c) :
    ¬ (∀ i : Fin D, c i ∈ IntermediateField.adjoin K (Set.range t)) := by
  intro hmem
  let mat := AlgebraicIndependent.matroid K L
  have hc_indep : mat.Indep (Set.range c) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    change AlgebraicIndependent K (fun x : Set.range c => x.1)
    let e : Fin D ≃ Set.range c := Equiv.ofInjective c hc.injective
    have hcomp : (fun x : Set.range c => x.1) = c ∘ e.symm := by
      ext x; exact (Equiv.apply_ofInjective_symm hc.injective x).symm
    rw [hcomp]
    exact hc.comp e.symm e.symm.injective
  have hc_sub_clos : Set.range c ⊆ mat.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    have hi : c i ∈ IntermediateField.adjoin K (Set.range t) := hmem i
    rw [IntermediateField.mem_adjoin_iff] at hi
    obtain ⟨p, q, heq⟩ := hi
    set pv : L := MvPolynomial.aeval Subtype.val p
    set qv : L := MvPolynomial.aeval Subtype.val q
    have hmem_adjoin : ∀ r : MvPolynomial (Set.range t) K,
        MvPolynomial.aeval Subtype.val r ∈ Algebra.adjoin K (Set.range t) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add r1 r2 h1 h2 => simpa [map_add] using add_mem h1 h2
      | mul_X r1 x h1 => simpa [map_mul] using mul_mem h1 (Algebra.subset_adjoin x.2)
    have hp_mem : pv ∈ Algebra.adjoin K (Set.range t) := hmem_adjoin p
    have hq_mem : qv ∈ Algebra.adjoin K (Set.range t) := hmem_adjoin q
    change IsAlgebraic (Algebra.adjoin K (Set.range t)) (c i)
    by_cases hq0 : qv = 0
    · have hci0 : c i = 0 := by rw [heq, hq0, div_zero]
      rw [hci0]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨qv, hq_mem⟩ * Polynomial.X - Polynomial.C ⟨pv, hp_mem⟩, ?_, ?_⟩
      · intro h0
        have hcoeff := congrArg (fun f => Polynomial.coeff f 1) h0
        simp [Polynomial.coeff_C] at hcoeff
        exact hq0 (congrArg Subtype.val hcoeff)
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change qv * c i - pv = 0
        rw [heq, mul_div_cancel₀ _ hq0, sub_self]
  have hcard_le : (Set.range c).encard ≤ (Set.range t).encard := by
    have h1 : mat.eRk (Set.range c) ≤ mat.eRk (Set.range t) := by
      calc mat.eRk (Set.range c) ≤ mat.eRk (mat.closure (Set.range t)) :=
            mat.eRk_mono hc_sub_clos
        _ = mat.eRk (Set.range t) := mat.eRk_closure_eq (Set.range t)
    rw [hc_indep.eRk_eq_encard] at h1
    exact le_trans h1 (mat.eRk_le_encard (Set.range t))
  have hc_card : (Set.range c).encard = D := by
    rw [← Set.image_univ, hc.injective.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have ht_card : (Set.range t).encard ≤ M := by
    calc (Set.range t).encard ≤ (Set.univ : Set (Fin M)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le t Set.univ
      _ = M := by simp
  rw [hc_card] at hcard_le
  have hDM : (D : ENat) ≤ (M : ENat) := le_trans hcard_le ht_card
  exact absurd (ENat.natCast_le_natCast.mp hDM) (not_le_of_gt hMD)

end Elimination

/-! ## Section 6: Exact `k = 1`, Universal Lower Bounds, and Boundary Impossibility -/

/-- Under pairwise linear independence, `col A p ≠ 0` for all `p` when `m ≥ 2`. -/
lemma col_ne_zero_of_pairwise {n m : ℕ} (hm : 2 ≤ m) {A : Matrix (Fin n) (Fin m) ℝ}
    (hpli : PairwiseLinearIndependent A) (p : Fin m) : col A p ≠ 0 := by
  have hne : ∃ q : Fin m, q ≠ p := by
    by_cases hp : p.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = p.1 := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have hv : (0 : ℕ) = p.1 := congrArg Fin.val h; omega⟩
  obtain ⟨q, hqp⟩ := hne
  intro h0
  have hcomb : (1 : ℝ) • col A p + (0 : ℝ) • col A q = 0 := by simp [h0]
  have ⟨h1, _⟩ := hpli p q hqp.symm 1 0 hcomb
  norm_num at h1

/-- **Exact `k = 1` universal theorem (`N = m`):** the `m` standard basis codes
`e_0, ..., e_{m-1}` are universally uniquely coded for every `A` with pairwise linearly
independent columns (in particular every spark-`1` matrix `A`). -/
theorem k_eq_one_universal {n m : ℕ} (hm : 2 ≤ m) {A : Matrix (Fin n) (Fin m) ℝ}
    (hpli : PairwiseLinearIndependent A) :
    UniquelyCoded 1 A (fun i => Pi.single i (1 : ℝ)) := by
  intro B Xbar hXsp hBA
  -- For each i, A e_i = col A i = B *ᵥ Xbar i with Xbar i 1-sparse and col A i ≠ 0
  have hcol_match : ∀ i : Fin m, ∃ j : Fin m, ∃ c : ℝ,
      c ≠ 0 ∧ col A i = c • col B j ∧ Xbar i = Pi.single j c := by
    intro i
    have hAi : A.mulVec (Pi.single i 1) = col A i := by
      ext r; simp [Matrix.mulVec_single, col]
    have hBi : B.mulVec (Xbar i) = col A i := (hBA i).trans hAi
    have hne0 : (support (Xbar i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hX0 : Xbar i = 0 := by
        ext j; by_contra hxj
        have : j ∈ support (Xbar i) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
        rw [hempty] at this; exact Finset.notMem_empty j this
      rw [hX0, Matrix.mulVec_zero] at hBi
      exact col_ne_zero_of_pairwise hm hpli i hBi.symm
    have hcard1 : (support (Xbar i)).card = 1 := by
      have h1 : 1 ≤ (support (Xbar i)).card := Finset.one_le_card.mpr hne0
      have hle : (support (Xbar i)).card ≤ 1 := hXsp i
      omega
    obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
    have hxj_ne : Xbar i j ≠ 0 := by
      have : j ∈ support (Xbar i) := by rw [hj_eq]; exact Finset.mem_singleton_self j
      exact (Finset.mem_filter.mp this).2
    have hX_single : Xbar i = Pi.single j (Xbar i j) := by
      ext l
      by_cases hl : l = j
      · subst hl; simp
      · simp only [Pi.single_eq_of_ne hl]
        by_contra hxl
        have : l ∈ support (Xbar i) := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hxl⟩
        rw [hj_eq, Finset.mem_singleton] at this
        exact hl this
    refine ⟨j, Xbar i j, hxj_ne, ?_, hX_single⟩
    rw [← hBi, mulVec_eq_sum_support B (Xbar i) (by rw [hj_eq]), Finset.sum_singleton]
  choose τ c hc hcolA hXbar_eq using hcol_match
  -- τ : Fin m → Fin m is injective by pairwise linear independence of A
  have hτ_inj : Function.Injective τ := by
    intro i1 i2 heq
    by_contra hne
    have h1 := hcolA i1
    have h2 := hcolA i2
    rw [heq] at h1
    have hcomb : (c i2) • col A i1 + (-(c i1)) • col A i2 = 0 := by
      rw [h1, h2, smul_smul, smul_smul]
      ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    have ⟨h0, _⟩ := hpli i1 i2 hne (c i2) (-(c i1)) hcomb
    exact hc i2 h0
  have hτ_bij : Function.Bijective τ := ⟨hτ_inj, Finite.injective_iff_surjective.mp hτ_inj⟩
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective τ hτ_bij
  let σ : Equiv.Perm (Fin m) := e.symm
  let d : Fin m → ℝ := fun j => (c (σ j))⁻¹
  refine ⟨σ, d, fun j => inv_ne_zero (hc (σ j)), ?_, ?_⟩
  · intro j
    have h1 := hcolA (σ j)
    have hτs : τ (σ j) = j := e.apply_symm_apply j
    rw [hτs] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ (hc (σ j)), one_smul]
  · intro i j
    rw [hXbar_eq i]
    by_cases hj : j = τ i
    · subst hj
      have hσ : σ (τ i) = i := e.symm_apply_apply i
      simp [d, hσ, inv_inv]
    · have hne : σ j ≠ i := fun h => hj (by rw [← h]; exact (e.apply_symm_apply j).symm)
      simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hne]

/-- **Helper:** given two linearly independent columns `p ≠ q` of `A`, there exists a
nonzero `t ∈ ℝ` such that `col A q - t • col A p` is not a scalar multiple of any
column of `A`. -/
lemma exists_shear_off_columns {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {p q : Fin m}
    (hli : ∀ α β : ℝ, α • col A p + β • col A q = 0 → α = 0 ∧ β = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ (r : Fin m) (d : ℝ), col A q - t • col A p ≠ d • col A r := by
  -- For each r : Fin m, at most one t : ℝ satisfies ∃ d, col A q - t • col A p = d • col A r
  have hatmost : ∀ r : Fin m, Set.Subsingleton
      {t : ℝ | ∃ d : ℝ, col A q - t • col A p = d • col A r} := by
    intro r t1 ht1 t2 ht2
    obtain ⟨d1, hd1⟩ := ht1
    obtain ⟨d2, hd2⟩ := ht2
    by_contra hne
    -- Eliminate col A r: d2 • (col A q - t1 • col A p) - d1 • (col A q - t2 • col A p) = 0
    have hcomb : (d1 * t2 - d2 * t1) • col A p + (d2 - d1) • col A q = 0 := by
      have h1 : d2 • (col A q - t1 • col A p) = (d2 * d1) • col A r := by
        rw [hd1, smul_smul]
      have h2 : d1 • (col A q - t2 • col A p) = (d1 * d2) • col A r := by
        rw [hd2, smul_smul]
      have hsub : d2 • (col A q - t1 • col A p) - d1 • (col A q - t2 • col A p) = 0 := by
        rw [h1, h2, mul_comm d2 d1, sub_self]
      ext i
      have hi := congrFun hsub i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have ⟨hA, hB⟩ := hli (d1 * t2 - d2 * t1) (d2 - d1) hcomb
    have hd_eq : d1 = d2 := by linarith
    rw [hd_eq] at hA
    have hd2_zero : d2 = 0 := by
      have hfact : d2 * (t2 - t1) = 0 := by linarith
      rcases mul_eq_zero.mp hfact with h0 | h0
      · exact h0
      · exact absurd (sub_eq_zero.mp h0).symm hne
    rw [hd2_zero, zero_smul] at hd2
    have hcomb2 : (-t2) • col A p + (1 : ℝ) • col A q = 0 := by
      ext i
      have hi := congrFun hd2 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have ⟨_, h10⟩ := hli (-t2) 1 hcomb2
    norm_num at h10
  let bad : Set ℝ := {0} ∪ ⋃ r : Fin m, {t : ℝ | ∃ d : ℝ, col A q - t • col A p = d • col A r}
  have hbad_fin : bad.Finite :=
    (Set.finite_singleton 0).union (Set.finite_iUnion fun r => (hatmost r).finite)
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  refine ⟨t, ?_, ?_⟩
  · intro h0; exact ht.2 (Or.inl h0)
  · intro r d heq
    exact ht.2 (Or.inr (Set.mem_iUnion.mpr ⟨r, d, heq⟩))

/-- **Boundary Theorem (`k ≥ m`):** for every `m ≥ 2`, `k ≥ m`, and EVERY matrix `A`
having at least two linearly independent columns (no `n ≥ 2k` or full spark-`k` needed),
no finite list of `k`-sparse codes produces a uniquely coded dataset. -/
theorem boundary_k_ge_m {n m N k : ℕ} (hkm : m ≤ k)
    {A : Matrix (Fin n) (Fin m) ℝ}
    {p q : Fin m} (hpq : p ≠ q)
    (hli : ∀ α β : ℝ, α • col A p + β • col A q = 0 → α = 0 ∧ β = 0)
    (X : Fin N → Fin m → ℝ) :
    ¬ UniquelyCoded k A X := by
  intro huniq
  obtain ⟨t, ht0, hshear⟩ := exists_shear_off_columns hli
  -- Set B = A (I - t E_{pq}), Xbar i = (I + t E_{pq}) (X i)
  let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c =>
    if c = q then A r q - t * A r p else A r c
  let Xbar : Fin N → Fin m → ℝ := fun i j =>
    if j = p then X i p + t * X i q else X i j
  have hXbar_sp : ∀ i, IsKSparse k (Xbar i) := fun i => by
    calc (support (Xbar i)).card ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
      _ ≤ k := hkm
  have hBA : ∀ i, B.mulVec (Xbar i) = A.mulVec (X i) := by
    intro i
    ext r
    simp only [Matrix.mulVec, dotProduct, B, Xbar, Matrix.of_apply]
    have hsum : ∑ j : Fin m, (if j = q then A r q - t * A r p else A r j) *
        (if j = p then X i p + t * X i q else X i j) =
        ∑ j : Fin m, A r j * X i j +
        ∑ j : Fin m, (if j = p then t * A r p * X i q else if j = q then -t * A r p * X i q else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjp : j = p
      · rw [hjp]; simp [hpq]; ring
      · by_cases hjq : j = q
        · subst hjq
          simp [hjp]; ring
        · simp [hjp, hjq]
    rw [hsum]
    have hcancel : ∑ j : Fin m,
        (if j = p then t * A r p * X i q else if j = q then -t * A r p * X i q else 0) = 0 := by
      rw [Finset.sum_eq_add p q hpq]
      · simp [hpq.symm]
      · intro j _ h; simp [h.1, h.2]
      · intro h; exact absurd (Finset.mem_univ p) h
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [hcancel, add_zero]
  obtain ⟨σ, d, _, hB_cols, _⟩ := huniq B Xbar hXbar_sp hBA
  have hBq : col B q = col A q - t • col A p := by
    ext r; simp [col, B]
  exact hshear (σ q) (d q) (hBq.symm.trans (hB_cols q))

/-- **Universal Lower Bound (rank-1 perturbation):** for every `m ≥ 2`, `1 ≤ k < m`,
and EVERY matrix `A` with pairwise linearly independent columns, if `{A x_1, ..., A x_N}`
is uniquely coded, then for every coordinate `p : Fin m` the codes of exact support size `k`
missing `p` span `e_p^⊥` (hence number at least `m - 1`), yielding
`m * (m - 1) ≤ |I_k| * (m - k) ≤ N * (m - k)`. -/
theorem lower_bound_rank1_perturbation {n m N k : ℕ} (hm : 2 ≤ m)
    {A : Matrix (Fin n) (Fin m) ℝ} (hpli : PairwiseLinearIndependent A)
    (X : Fin N → Fin m → ℝ) (hXsp : ∀ i, IsKSparse k (X i))
    (huniq : UniquelyCoded k A X) :
    m * (m - 1) ≤ (Finset.univ.filter fun i : Fin N => (support (X i)).card = k).card * (m - k) := by
  classical
  let Ik : Finset (Fin N) := Finset.univ.filter fun i => (support (X i)).card = k
  let Ikp : Fin m → Finset (Fin N) := fun p => Ik.filter fun i => p ∉ support (X i)
  -- Step 1: For every p, |Ikp p| ≥ m - 1
  have hIkp_ge : ∀ p : Fin m, m - 1 ≤ (Ikp p).card := by
    intro p
    by_contra hlt
    push Not at hlt
    -- Consider the subspace V_p = {v : Fin m → ℝ | v p = 0 ∧ ∀ i ∈ Ikp p, v ⬝ᵥ X i = 0}
    -- Build the linear map L : {v : Fin m → ℝ // v p = 0} → (Ikp p → ℝ)
    let epPerp : Submodule ℝ (Fin m → ℝ) := LinearMap.ker (LinearMap.proj p)
    have hdim_ep : Module.finrank ℝ epPerp = m - 1 := by
      have hsurj : Function.Surjective (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) p) := by
        intro r; exact ⟨Pi.single p r, by simp⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) p)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi_fintype] at h1
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1
      change 1 + Module.finrank ℝ epPerp = m at h1
      omega
    let L : epPerp →ₗ[ℝ] (Ikp p → ℝ) :=
      { toFun := fun v i => v.1 ⬝ᵥ X i.1
        map_add' := fun u v => by ext i; exact add_dotProduct u.1 v.1 (X i.1)
        map_smul' := fun r v => by ext i; exact smul_dotProduct r v.1 (X i.1) }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [hdim_ep, Module.finrank_pi_fintype] at hle
      simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        smul_eq_mul, mul_one] at hle
      omega
    obtain ⟨⟨v, hv_p⟩, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hvp0 : v p = 0 := hv_p
    have hv_ortho : ∀ i ∈ Ikp p, v ⬝ᵥ X i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hv_ker) ⟨i, hi⟩
    have hv_nz : v ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    -- Pick q ≠ p with v q ≠ 0
    have hq_ex : ∃ q : Fin m, q ≠ p ∧ v q ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hv_nz
      ext j
      by_cases hjp : j = p
      · subst hjp; exact hvp0
      · exact hno j hjp
    obtain ⟨q, hqp, hvq⟩ := hq_ex
    -- Pick t ≠ 0 so that col A q - (t * v q) • col A p is not proportional to any column of A
    obtain ⟨s, hs0, hshear⟩ := exists_shear_off_columns (hpli p q hqp.symm)
    let t : ℝ := s / v q
    have htvq : t * v q = s := div_mul_cancel₀ s hvq
    -- Set B = A (I - t e_p v^T), Xbar i = (I + t e_p v^T) (X i)
    let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c => A r c - (t * v c) * A r p
    let Xbar : Fin N → Fin m → ℝ := fun i j =>
      if j = p then X i p + t * (v ⬝ᵥ X i) else X i j
    have hXbar_sp : ∀ i, IsKSparse k (Xbar i) := by
      intro i
      by_cases hp_in : p ∈ support (X i)
      · -- support(Xbar i) ⊆ support(X i)
        have hsub : support (Xbar i) ⊆ support (X i) := by
          intro j hj
          simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hjp : j = p
          · subst hjp; exact (Finset.mem_filter.mp hp_in).2
          · simpa [Xbar, hjp] using hj
        exact le_trans (Finset.card_le_card hsub) (hXsp i)
      · by_cases hcard_eq : (support (X i)).card = k
        · -- i ∈ Ikp p, so v ⬝ᵥ X i = 0, hence Xbar i = X i
          have hi_mem : i ∈ Ikp p := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcard_eq⟩, hp_in⟩
          have hdot0 : v ⬝ᵥ X i = 0 := hv_ortho i hi_mem
          have hXeq : Xbar i = X i := by
            ext j
            by_cases hjp : j = p
            · subst hjp; simp [Xbar, hdot0]
            · simp [Xbar, hjp]
          rw [hXeq]; exact hXsp i
        · -- |support(X i)| ≤ k - 1, and support(Xbar i) ⊆ insert p (support(X i))
          have hcard_lt : (support (X i)).card < k := lt_of_le_of_ne (hXsp i) hcard_eq
          have hsub : support (Xbar i) ⊆ insert p (support (X i)) := by
            intro j hj
            simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases hjp : j = p
            · rw [hjp]; exact Finset.mem_insert_self p _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
                simpa [Xbar, hjp] using hj⟩)
          calc (support (Xbar i)).card ≤ (insert p (support (X i))).card :=
                Finset.card_le_card hsub
            _ ≤ (support (X i)).card + 1 := Finset.card_insert_le _ _
            _ ≤ k := hcard_lt
    have hBA : ∀ i, B.mulVec (Xbar i) = A.mulVec (X i) := by
      intro i
      ext r
      change (∑ j : Fin m,
          (A r j - t * v j * A r p) * (if j = p then X i p + t * (v ⬝ᵥ X i) else X i j)) =
          ∑ j : Fin m, A r j * X i j
      have hterm : ∀ j : Fin m,
          (A r j - t * v j * A r p) * (if j = p then X i p + t * (v ⬝ᵥ X i) else X i j) =
          A r j * X i j + (if j = p then t * A r p * (v ⬝ᵥ X i) else 0) -
          t * A r p * (v j * X i j) := by
        intro j
        by_cases hjp : j = p
        · rw [hjp]; simp [hvp0]; ring
        · simp [hjp]; ring
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ j : Fin m, (if j = p then t * A r p * (v ⬝ᵥ X i) else 0) =
          t * A r p * (v ⬝ᵥ X i) := by
        rw [Finset.sum_ite_eq' Finset.univ p]; simp
      have h2 : ∑ j : Fin m, t * A r p * (v j * X i j) = t * A r p * (v ⬝ᵥ X i) := by
        rw [← Finset.mul_sum]; rfl
      rw [h1, h2, add_sub_cancel_right]
    obtain ⟨σ, d, _, hB_cols, _⟩ := huniq B Xbar hXbar_sp hBA
    have hBq : col B q = col A q - s • col A p := by
      ext r; change A r q - (t * v q) * A r p = A r q - s * A r p; rw [htvq]
    exact hshear (σ q) (d q) (hBq.symm.trans (hB_cols q))
  -- Step 2: Double count ∑_p |Ikp p| = |Ik| * (m - k)
  have hdouble : ∑ p : Fin m, (Ikp p).card = Ik.card * (m - k) := by
    have h1 : ∑ p : Fin m, (Ikp p).card = ∑ i ∈ Ik, (Finset.univ.filter fun p : Fin m => p ∉ support (X i)).card := by
      simp_rw [Ikp, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ i ∈ Ik, (Finset.univ.filter fun p : Fin m => p ∉ support (X i)).card = m - k := by
      intro i hi
      have hcard_k : (support (X i)).card = k := (Finset.mem_filter.mp hi).2
      have hcompl : (Finset.univ.filter fun p : Fin m => p ∉ support (X i)) = (support (X i))ᶜ := by
        ext p; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_k]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  calc m * (m - 1) = ∑ _p : Fin m, (m - 1) := by simp
    _ ≤ ∑ p : Fin m, (Ikp p).card := Finset.sum_le_sum fun p _ => hIkp_ge p
    _ = Ik.card * (m - k) := hdouble


/-- **Exact optimal certificate at `(m, k) = (3, 2)` (`N = 7 = m(m-1) + 1`):**
the 7 explicit integer 2-sparse codes
`{(0,1,1), (0,1,-1), (1,0,1), (1,0,-1), (1,2,0), (1,3,0), (1,5,0)}`
are universally uniquely coded for EVERY full-column-rank matrix `A ∈ ℝ^{n × 3}`. -/
def sevenCodes3 : Fin 7 → Fin 3 → ℝ :=
  ![![0, 1, 1], ![0, 1, -1], ![1, 0, 1], ![1, 0, -1], ![1, 2, 0], ![1, 3, 0], ![1, 5, 0]]

lemma isKSparse_two_of_zero {x : Fin 3 → ℝ} (z : Fin 3) (hz : x z = 0) :
    IsKSparse 2 x := by
  have hsub : support x ⊆ Finset.univ.erase z := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    intro hjeq; subst hjeq
    exact (Finset.mem_filter.mp hj).2 hz
  calc (support x).card ≤ (Finset.univ.erase z).card := Finset.card_le_card hsub
    _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]

lemma sevenCodes3_sparse (i : Fin 7) : IsKSparse 2 (sevenCodes3 i) := by
  fin_cases i
  · exact isKSparse_two_of_zero 0 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 0 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 1 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 1 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 2 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 2 (by simp [sevenCodes3])
  · exact isKSparse_two_of_zero 2 (by simp [sevenCodes3])

/-- Helper: if an invertible `3 × 3` matrix `M` maps all 7 vectors of `sevenCodes3` to
2-sparse vectors, then `M` is a monomial matrix. -/
lemma sevenCodes3_monomial {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det ≠ 0)
    (hsp : ∀ i : Fin 7, IsKSparse 2 (M.mulVec (sevenCodes3 i))) :
    ∃ (τ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ),
      (∀ r, c r ≠ 0) ∧ ∀ r j, M r j = if j = τ r then c r else 0 := by
  have hkill : ∀ i : Fin 7, ∃ r : Fin 3, (M.mulVec (sevenCodes3 i)) r = 0 := by
    intro i
    have hlt : (support (M.mulVec (sevenCodes3 i))).card < 3 :=
      lt_of_le_of_lt (hsp i) (by norm_num)
    have hne : (support (M.mulVec (sevenCodes3 i))) ≠ Finset.univ := fun heq => by
      rw [heq, Finset.card_univ, Fintype.card_fin] at hlt; omega
    obtain ⟨r, hr⟩ : ∃ r : Fin 3, r ∉ support (M.mulVec (sevenCodes3 i)) := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨r, ?_⟩
    by_contra hnz
    exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnz⟩)
  choose row hrow using hkill
  have h0 : M (row 0) 1 + M (row 0) 2 = 0 := by
    have := hrow 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h1 : M (row 1) 1 - M (row 1) 2 = 0 := by
    have := hrow 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h2 : M (row 2) 0 + M (row 2) 2 = 0 := by
    have := hrow 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h3 : M (row 3) 0 - M (row 3) 2 = 0 := by
    have := hrow 3; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h4 : M (row 4) 0 + 2 * M (row 4) 1 = 0 := by
    have := hrow 4; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h5 : M (row 5) 0 + 3 * M (row 5) 1 = 0 := by
    have := hrow 5; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have h6 : M (row 6) 0 + 5 * M (row 6) 1 = 0 := by
    have := hrow 6; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sevenCodes3] at this; linarith
  have hdet_exp : M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hrow_nz : ∀ r : Fin 3, ¬ (M r 0 = 0 ∧ M r 1 = 0 ∧ M r 2 = 0) := by
    intro r ⟨h0r, h1r, h2r⟩
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero r fun j => by
      fin_cases j
      · exact h0r
      · exact h1r
      · exact h2r)
  -- Helper: if M r2 0 = 0, M r2 1 = 0, and two other distinct rows p, q have M p 0 * M q 1 = M p 1 * M q 0, then det M = 0
  have hdet_zero_of_2x2 : ∀ (r2 p q : Fin 3),
      p ≠ r2 → q ≠ r2 → p ≠ q →
      M r2 0 = 0 → M r2 1 = 0 →
      M p 0 * M q 1 - M p 1 * M q 0 = 0 → False := by
    intro r2 p q hpr hqr hpq hr0 hr1 h22
    apply hdet; rw [hdet_exp]
    have hcases : (r2 = 0 ∨ r2 = 1 ∨ r2 = 2) ∧ (p = 0 ∨ p = 1 ∨ p = 2) ∧ (q = 0 ∨ q = 1 ∨ q = 2) := by
      refine ⟨by omega, by omega, by omega⟩
    rcases hcases with ⟨rfl | rfl | rfl, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
      first
      | exact absurd rfl hpr
      | exact absurd rfl hqr
      | exact absurd rfl hpq
      | (rw [hr0, hr1]; first
          | linear_combination M 0 2 * h22
          | linear_combination -(M 0 2 * h22)
          | linear_combination M 1 2 * h22
          | linear_combination -(M 1 2 * h22)
          | linear_combination M 2 2 * h22
          | linear_combination -(M 2 2 * h22))
  have hpair456 : ∀ r : Fin 3,
      ((row 4 = r ∧ row 5 = r) ∨ (row 4 = r ∧ row 6 = r) ∨ (row 5 = r ∧ row 6 = r)) →
      M r 0 = 0 ∧ M r 1 = 0 := by
    rintro r (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [ha] at h4; rw [hb] at h5; constructor <;> linarith
    · rw [ha] at h4; rw [hb] at h6; constructor <;> linarith
    · rw [ha] at h5; rw [hb] at h6; constructor <;> linarith
  by_cases hdup : row 4 = row 5 ∨ row 4 = row 6 ∨ row 5 = row 6
  · have hr2_ex : ∃ r2 : Fin 3, M r2 0 = 0 ∧ M r2 1 = 0 ∧ M r2 2 ≠ 0 := by
      rcases hdup with heq | heq | heq
      · have ⟨ha, hb⟩ := hpair456 (row 4) (Or.inl ⟨rfl, heq.symm⟩)
        exact ⟨row 4, ha, hb, fun hc => hrow_nz (row 4) ⟨ha, hb, hc⟩⟩
      · have ⟨ha, hb⟩ := hpair456 (row 4) (Or.inr (Or.inl ⟨rfl, heq.symm⟩))
        exact ⟨row 4, ha, hb, fun hc => hrow_nz (row 4) ⟨ha, hb, hc⟩⟩
      · have ⟨ha, hb⟩ := hpair456 (row 5) (Or.inr (Or.inr ⟨rfl, heq.symm⟩))
        exact ⟨row 5, ha, hb, fun hc => hrow_nz (row 5) ⟨ha, hb, hc⟩⟩
    obtain ⟨r2, hr20, hr21, hr22⟩ := hr2_ex
    have h0ne : row 0 ≠ r2 := fun heq => by rw [heq] at h0; exact hr22 (by linarith)
    have h1ne : row 1 ≠ r2 := fun heq => by rw [heq] at h1; exact hr22 (by linarith)
    have h2ne : row 2 ≠ r2 := fun heq => by rw [heq] at h2; exact hr22 (by linarith)
    have h3ne : row 3 ≠ r2 := fun heq => by rw [heq] at h3; exact hr22 (by linarith)
    -- Any row distinct from r2 and from a given row p ≠ r2 is uniquely determined
    have htwo : ∀ a b c : Fin 3, a ≠ r2 → b ≠ r2 → c ≠ r2 → a ≠ b → c = a ∨ c = b := by
      intro a b c ha hb hc hab; omega
    have h01 : row 0 = row 1 := by
      by_contra h01ne
      rcases htwo (row 0) (row 1) (row 2) h0ne h1ne h2ne h01ne with h20 | h21
      · rcases htwo (row 0) (row 1) (row 3) h0ne h1ne h3ne h01ne with h30 | h31
        · rw [h20] at h2; rw [h30] at h3
          exact hrow_nz (row 0) ⟨by linarith, by linarith, by linarith⟩
        · rw [h20] at h2; rw [h31] at h3
          exact hdet_zero_of_2x2 r2 (row 0) (row 1) h0ne h1ne h01ne hr20 hr21 (by
            have ha0 : M (row 0) 0 = -M (row 0) 2 := by linarith
            have ha1 : M (row 0) 1 = -M (row 0) 2 := by linarith
            have hb0 : M (row 1) 0 = M (row 1) 2 := by linarith
            have hb1 : M (row 1) 1 = M (row 1) 2 := by linarith
            rw [ha0, ha1, hb0, hb1]; ring)
      · rcases htwo (row 0) (row 1) (row 3) h0ne h1ne h3ne h01ne with h30 | h31
        · rw [h21] at h2; rw [h30] at h3
          exact hdet_zero_of_2x2 r2 (row 0) (row 1) h0ne h1ne h01ne hr20 hr21 (by
            have ha0 : M (row 0) 0 = M (row 0) 2 := by linarith
            have ha1 : M (row 0) 1 = -M (row 0) 2 := by linarith
            have hb0 : M (row 1) 0 = -M (row 1) 2 := by linarith
            have hb1 : M (row 1) 1 = M (row 1) 2 := by linarith
            rw [ha0, ha1, hb0, hb1]; ring)
        · rw [h21] at h2; rw [h31] at h3
          exact hrow_nz (row 1) ⟨by linarith, by linarith, by linarith⟩
    have hr0_1 : M (row 0) 1 = 0 := by rw [← h01] at h1; linarith
    have hr0_2 : M (row 0) 2 = 0 := by rw [← h01] at h1; linarith
    have hr0_0 : M (row 0) 0 ≠ 0 := fun h => hrow_nz (row 0) ⟨h, hr0_1, hr0_2⟩
    have h02 : row 0 ≠ row 2 := fun heq => by rw [← heq] at h2; exact hr0_0 (by linarith)
    have h03 : row 0 ≠ row 3 := fun heq => by rw [← heq] at h3; exact hr0_0 (by linarith)
    have h23 : row 2 = row 3 := by
      rcases htwo (row 0) (row 2) (row 3) h0ne h2ne h3ne h02 with h30 | h32
      · exact absurd h30.symm h03
      · exact h32.symm
    have hr1_0 : M (row 2) 0 = 0 := by rw [← h23] at h3; linarith
    have hr1_2 : M (row 2) 2 = 0 := by rw [← h23] at h3; linarith
    have hr1_1 : M (row 2) 1 ≠ 0 := fun h => hrow_nz (row 2) ⟨hr1_0, h, hr1_2⟩
    let f : Fin 3 → Fin 3 := fun r => if r = row 0 then 0 else if r = row 2 then 1 else 2
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab <;> omega
    let τ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    refine ⟨τ, fun r => M r (τ r), ?_, ?_⟩
    · intro r
      change M r (f r) ≠ 0
      dsimp only [f]
      split_ifs with h1r h2r
      · rw [h1r]; exact hr0_0
      · rw [h2r]; exact hr1_1
      · have hrr2 : r = r2 := by omega
        rw [hrr2]; exact hr22
    · intro r j
      change M r j = if j = f r then M r (f r) else 0
      dsimp only [f]
      split_ifs with h1r h2r h3r h4r h5r
      · rw [h1r, h2r]
      · rw [h1r]; fin_cases j
        · exact absurd rfl h2r
        · exact hr0_1
        · exact hr0_2
      · rw [h3r, h4r]
      · rw [h3r]; fin_cases j
        · exact hr1_0
        · exact absurd rfl h4r
        · exact hr1_2
      · rw [h5r]
      · have hrr2 : r = r2 := by omega
        rw [hrr2]; fin_cases j
        · exact hr20
        · exact hr21
        · exact absurd rfl h5r
  · exfalso
    clear hdet_exp hdet_zero_of_2x2 hpair456
    push Not at hdup
    obtain ⟨h45, h46, h56⟩ := hdup
    have hcontra : ∀ (r : Fin 3),
        (M r 0 + 2 * M r 1 = 0 ∨ M r 0 + 3 * M r 1 = 0 ∨ M r 0 + 5 * M r 1 = 0) →
        ¬ ((row 0 = r ∧ row 1 = r) ∨ (row 0 = r ∧ row 2 = r) ∨ (row 0 = r ∧ row 3 = r) ∨
           (row 1 = r ∧ row 2 = r) ∨ (row 1 = r ∧ row 3 = r) ∨ (row 2 = r ∧ row 3 = r)) := by
      intro r hlin hpair
      apply hrow_nz r
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha] at h0; rw [hb] at h1; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ha] at h0; rw [hb] at h2; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ha] at h0; rw [hb] at h3; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ha] at h1; rw [hb] at h2; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ha] at h1; rw [hb] at h3; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
      · rw [ha] at h2; rw [hb] at h3; rcases hlin with hl | hl | hl <;> exact ⟨by linarith, by linarith, by linarith⟩
    have hlin_all : ∀ r : Fin 3,
        M r 0 + 2 * M r 1 = 0 ∨ M r 0 + 3 * M r 1 = 0 ∨ M r 0 + 5 * M r 1 = 0 := by
      intro r
      have hcov : r = row 4 ∨ r = row 5 ∨ r = row 6 := by omega
      rcases hcov with rfl | rfl | rfl
      · exact Or.inl h4
      · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr h6)
    have hpig : row 0 = row 1 ∨ row 0 = row 2 ∨ row 0 = row 3 ∨
        row 1 = row 2 ∨ row 1 = row 3 ∨ row 2 = row 3 := by omega
    rcases hpig with h | h | h | h | h | h
    · exact hcontra (row 0) (hlin_all _) (Or.inl ⟨rfl, h.symm⟩)
    · exact hcontra (row 0) (hlin_all _) (Or.inr (Or.inl ⟨rfl, h.symm⟩))
    · exact hcontra (row 0) (hlin_all _) (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
    · exact hcontra (row 1) (hlin_all _) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
    · exact hcontra (row 1) (hlin_all _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))
    · exact hcontra (row 2) (hlin_all _) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩)))))

/-- **Theorem (`N*(3, 2) = 7` explicit integer certificate):** for EVERY `n` and EVERY
full-column-rank matrix `A ∈ ℝ^{n × 3}`, the 7 explicit integer codes `sevenCodes3`
form a uniquely coded dataset at sparsity `k = 2`. -/
theorem exact_m3_k2_seven_codes {n : ℕ} {A : Matrix (Fin n) (Fin 3) ℝ}
    (hinj : Function.Injective A.mulVecLin) :
    UniquelyCoded 2 A sevenCodes3 := by
  have hspark : SparkCondition 2 A := by
    intro S _
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let x : Fin 3 → ℝ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
    have hAx : A.mulVec x = 0 := by
      rw [mulVec_eq_sum_col]
      have hsub : ∑ j : Fin 3, x j • col A j = ∑ j ∈ S, x j • col A j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j _ hj; simp [x, hj]
      rw [hsub, ← Finset.sum_coe_sort S (fun j => x j • col A j)]
      convert hg using 2
      ext j; simp [x]
    have hx0 : x = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hAx)
    intro j
    have := congrFun hx0 j.1
    simpa [x, j.2] using this
  have hspan : Submodule.span ℝ (Set.range sevenCodes3) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : ∀ i : Fin 7, sevenCodes3 i ∈ Submodule.span ℝ (Set.range sevenCodes3) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    have hv : v = ((v 0) / 2) • sevenCodes3 2 + ((v 0) / 2) • sevenCodes3 3 +
        ((v 1 + v 2) / 2) • sevenCodes3 0 + ((v 1 - v 2) / 2) • sevenCodes3 1 := by
      ext j; fin_cases j <;> simp [sevenCodes3] <;> ring
    rw [hv]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (hmem 2)) (Submodule.smul_mem _ _ (hmem 3)))
      (Submodule.smul_mem _ _ (hmem 0))) (Submodule.smul_mem _ _ (hmem 1))
  apply proj_reduction_to_range hspark sevenCodes3_sparse hspan
  intro Btilde Xbar hrange hXbar hBt
  choose c hc using hrange
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r j => c j r
  have hBtilde_eq : Btilde = A * C := by
    ext r j
    have hj := congrFun (hc j) r
    simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, C, col] using hj.symm
  have hCX : ∀ i : Fin 7, C.mulVec (Xbar i) = sevenCodes3 i := by
    intro i
    apply hinj
    change A.mulVec (C.mulVec (Xbar i)) = A.mulVec (sevenCodes3 i)
    rw [Matrix.mulVec_mulVec, ← hBtilde_eq, hBt i]
  have hC_surj : Function.Surjective C.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Xbar i, hCX i⟩
  have hC_bij : Function.Bijective C.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hC_surj, hC_surj⟩
  let eC : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofBijective C.mulVecLin hC_bij
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' eC.symm.toLinearMap
  have hMC : M * C = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, M, Matrix.toLin'_toMatrix']
    exact eC.symm_apply_apply v
  have hCM : C * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, M, Matrix.toLin'_toMatrix']
    exact eC.apply_symm_apply v
  have hM_det : M.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hMC
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    norm_num at this
  have hMX : ∀ i : Fin 7, M.mulVec (sevenCodes3 i) = Xbar i := by
    intro i
    rw [← hCX i, Matrix.mulVec_mulVec, hMC, Matrix.one_mulVec]
  obtain ⟨τ, d, hd, hM_eq⟩ := sevenCodes3_monomial hM_det (fun i => by rw [hMX i]; exact hXbar i)
  let C' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j r => if j = τ r then (d r)⁻¹ else 0
  have hMC' : M * C' = 1 := by
    ext r s
    simp only [Matrix.mul_apply, hM_eq, C', Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [mul_inv_cancel₀ (hd r)]
    · have hne : τ r ≠ τ s := fun h => hrs (τ.injective h)
      simp [hrs, hne]
  have hC_eq : C = C' := by
    calc C = 1 * C := (Matrix.one_mul C).symm
      _ = (C * M) * C := by rw [hCM]
      _ = C * (M * C) := Matrix.mul_assoc C M C
      _ = C * (M * C') := by rw [hMC, hMC']
      _ = (C * M) * C' := (Matrix.mul_assoc C M C').symm
      _ = 1 * C' := by rw [hCM]
      _ = C' := Matrix.one_mul C'
  refine ⟨τ, fun j => (d j)⁻¹, fun j => inv_ne_zero (hd j), ?_⟩
  intro j
  ext r
  rw [hBtilde_eq, hC_eq]
  simp only [col, Matrix.mul_apply, C', Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm]


/-- **Dual-basis 2-swap identity (`m ≥ 4`, `k = m - 1`):**
for any bases `u` of `e_0^⊥` and `v` of `e_1^⊥` with dual vectors `wu` (in `e_0^⊥`)
and `wv` (in `e_1^⊥`), the 2-swap determinant
`D(a, b) = (wu a ⬝ᵥ v' b) * (wv b ⬝ᵥ u' a) - wu a i1 * wv b i0 * v b i0 * u a i1`
cannot vanish for all `(a, b)`, because summing over `a` forces `wv b i0 * v b i0 = 1/2`
for every `b`, and summing over `b` yields `1 = (m - 1) / 2`, contradicting `m ≥ 4`. -/
theorem dual_basis_swap_nonvanishing {m : ℕ} (hm : 4 ≤ m)
    (i0 i1 : Fin m) (h01 : i0 ≠ i1)
    (u v wu wv : Fin (m - 1) → Fin m → ℝ)
    (hwv1 : ∀ b, wv b i1 = 0)
    (hdual_u : ∀ y : Fin m → ℝ, y i0 = 0 → ∑ a, (wu a ⬝ᵥ y) • u a = y)
    (hdual_v : ∀ y : Fin m → ℝ, y i1 = 0 → ∑ b, (wv b ⬝ᵥ y) • v b = y)
    (hnorm_v : ∀ b, wv b ⬝ᵥ v b = 1) :
    let proj1 : (Fin m → ℝ) → (Fin m → ℝ) := fun x j => if j = i1 then 0 else x j
    let proj0 : (Fin m → ℝ) → (Fin m → ℝ) := fun x j => if j = i0 then 0 else x j
    ∃ a b : Fin (m - 1),
      (wu a ⬝ᵥ proj0 (v b)) * (wv b ⬝ᵥ proj1 (u a)) -
      wu a i1 * wv b i0 * v b i0 * u a i1 ≠ 0 := by
  intro proj1 proj0
  by_contra hall
  push Not at hall
  -- Sum identity: ∑ a, wu a i1 * u a i1 = 1 (applying hdual_u to e_{i1})
  have hsum_u1 : ∑ a : Fin (m - 1), wu a i1 * u a i1 = 1 := by
    have h := congrFun (hdual_u (Pi.single i1 1) (by simp [h01])) i1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one,
      Pi.single_eq_same] at h
    exact h
  -- Sum identity: ∑ b, wv b i0 * v b i0 = 1 (applying hdual_v to e_{i0})
  have hsum_v0 : ∑ b : Fin (m - 1), wv b i0 * v b i0 = 1 := by
    have h := congrFun (hdual_v (Pi.single i0 1) (by simp [h01.symm])) i0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct_single, mul_one,
      Pi.single_eq_same] at h
    exact h
  -- For each b, summing hall a b over a forces wv b i0 * v b i0 = 1 / 2
  have hhalf : ∀ b : Fin (m - 1), wv b i0 * v b i0 = 1 / 2 := by
    intro b
    have hsum_eq : ∑ a : Fin (m - 1), (wu a ⬝ᵥ proj0 (v b)) * (wv b ⬝ᵥ proj1 (u a)) =
        ∑ a : Fin (m - 1), wu a i1 * wv b i0 * v b i0 * u a i1 := by
      refine Finset.sum_congr rfl fun a _ => sub_eq_zero.mp (hall a b)
    -- RHS simplifies to wv b i0 * v b i0
    have hrhs : ∑ a : Fin (m - 1), wu a i1 * wv b i0 * v b i0 * u a i1 = wv b i0 * v b i0 := by
      have h1 : ∀ a, wu a i1 * wv b i0 * v b i0 * u a i1 = (wv b i0 * v b i0) * (wu a i1 * u a i1) :=
        fun a => by ring
      simp_rw [h1, ← Finset.mul_sum, hsum_u1, mul_one]
    -- LHS simplifies to wv b ⬝ᵥ proj0 (v b) = 1 - wv b i0 * v b i0
    have hlhs : ∑ a : Fin (m - 1), (wu a ⬝ᵥ proj0 (v b)) * (wv b ⬝ᵥ proj1 (u a)) =
        1 - wv b i0 * v b i0 := by
      have hrec : ∑ a : Fin (m - 1), (wu a ⬝ᵥ proj0 (v b)) • u a = proj0 (v b) :=
        hdual_u (proj0 (v b)) (by simp [proj0])
      -- Since wv b i1 = 0, wv b ⬝ᵥ proj1 (u a) = wv b ⬝ᵥ u a
      have hdot_u : ∀ a, wv b ⬝ᵥ proj1 (u a) = wv b ⬝ᵥ u a := by
        intro a
        simp only [dotProduct, proj1]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i1
        · subst hj; simp [hwv1 b]
        · simp [hj]
      simp_rw [hdot_u]
      have hlin : ∑ a : Fin (m - 1), (wu a ⬝ᵥ proj0 (v b)) * (wv b ⬝ᵥ u a) =
          wv b ⬝ᵥ (∑ a : Fin (m - 1), (wu a ⬝ᵥ proj0 (v b)) • u a) := by
        rw [dotProduct_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
      rw [hlin, hrec]
      -- Compute wv b ⬝ᵥ proj0 (v b) = wv b ⬝ᵥ v b - wv b i0 * v b i0 = 1 - wv b i0 * v b i0
      have hdiff : wv b ⬝ᵥ v b - wv b ⬝ᵥ proj0 (v b) = wv b i0 * v b i0 := by
        simp only [dotProduct, proj0, ← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin m, wv b j * v b j - wv b j * (if j = i0 then 0 else v b j) =
            if j = i0 then wv b i0 * v b i0 else 0 := by
          intro j
          by_cases hj : j = i0
          · subst hj; simp
          · simp [hj]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith [hnorm_v b]
    linarith
  -- Sum hhalf over all b : Fin (m - 1)
  have hsum_half : ∑ b : Fin (m - 1), wv b i0 * v b i0 = ((m - 1 : ℕ) : ℝ) / 2 := by
    simp_rw [hhalf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsum_v0] at hsum_half
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hsum_half
  linarith

/-- **3-cycle nonvanishing identity at `m = 3, k = 2`:**
in the harmonic case where all 2-swaps vanish (`x_1=(0,1,1), x_2=(0,1,-1), y_1=(1,0,λ),
y_2=(1,0,-λ), z_1=(1,μ,0), z_2=(1,-μ,0)` with `λ, μ ≠ 0`), the two 3-cycle plane-triple
determinants differ by `8 λ μ ≠ 0`, so at least one is invertible. -/
theorem three_cycle_swap_nonvanishing {lam mu : ℝ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    let d1 := -(lam ^ 2) + 4 * lam * mu + mu ^ 2
    let d2 := -(lam ^ 2) - 4 * lam * mu + mu ^ 2
    d1 ≠ 0 ∨ d2 ≠ 0 := by
  intro d1 d2
  by_contra h
  push Not at h
  have hdiff : d1 - d2 = 8 * lam * mu := by dsimp [d1, d2]; ring
  have h0 : 8 * lam * mu = 0 := by linarith [h.1, h.2]
  have hlm : lam * mu = 0 := by linarith
  rcases mul_eq_zero.mp hlm with hl | hm
  · exact hlam hl
  · exact hmu hm

end MAIS_O38

#print axioms MAIS_O38.uniquelyCoded_iff_matrix
#print axioms MAIS_O38.spark_unique_kSparse
#print axioms MAIS_O38.spark_distinct_samples
#print axioms MAIS_O38.spark_colSpan_iInf
#print axioms MAIS_O38.proj_reduction_to_range
#print axioms MAIS_O38.cyclic_window_inter_card_bound
#print axioms MAIS_O38.cyclic_window_full_uniqueness
#print axioms MAIS_O38.cyclic_window_unused_bound
#print axioms MAIS_O38.dim_bound_fixed_d
#print axioms MAIS_O38.dim_bound_k_eq_m_sub_1
#print axioms MAIS_O38.dim_bound_universal
#print axioms MAIS_O38.failed_sample_rational_param
#print axioms MAIS_O38.volume_image_eq_zero_of_locallyLipschitz
#print axioms MAIS_O38.tonelli_null_swap
#print axioms MAIS_O38.algebraicIndependent_not_subset_adjoin
#print axioms MAIS_O38.k_eq_one_universal
#print axioms MAIS_O38.boundary_k_ge_m
#print axioms MAIS_O38.lower_bound_rank1_perturbation
#print axioms MAIS_O38.exact_m3_k2_seven_codes
#print axioms MAIS_O38.dual_basis_swap_nonvanishing
#print axioms MAIS_O38.three_cycle_swap_nonvanishing

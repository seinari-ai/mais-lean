/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.TriStruct`.
Contains verbatim portions of Owen's code (about a quarter of the lines, including `LP`), with the namespace
renamed to `MAIS.O62.TriStructGen`. Changes and additions (modified by Seinari, Talya Klinger): `L0`, `Z2split` and `LH` generalized
from `n = 3` to `L0_gen` (any finite block type `κ` with `Fintype.card κ ≥ 2`, by induction on `Fintype.card κ`)
and `Z2split_gen`, `LH_gen` (over `Fin n`, `n ≥ 3`).
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# General-n trilinear rank & structure lemmas for `ℂⁿ` multiplication on a hyperplane

Generalizes Mitchell Owen's `TriStruct.lean` (n = 3) to arbitrary `n ≥ 2` by induction on `card κ`:
* `L0_gen`: Any `TriDec` on a subspace containing `ker φ` (where `φ` is nonzero on at least two
  coordinates of `κ`) has at least `3 * card κ` terms.
* `Z2split_gen`: For `3 ≤ n` and `z0 : Fin n → ℂ` nonzero on at least two coordinates `≠ b`,
  any `TriDec` on `ker (dual z0)` has `≥ 3n` terms, and at equality `3n`, splits into 3 pure
  terms in `b` and `3(n-1)` terms blind to `b`.
* `LH_gen`: For `3 ≤ n` and `z0 : Fin n → ℂ` nonzero on every coordinate, any `TriDec` on
  `ker (dual z0)` has `≥ 3n` terms, and at equality `3n`, every term is pure, 3 per block.
* `LP`: Directly from `TriStruct.lean` (already general in `n`).
-/
import Mathlib
import MAIS.O62.CMulRank
import MAIS.O62.TriRank

namespace MAIS.O62.TriStructGen

open MAIS.O62.CMulRank MAIS.O62.TriRank

section Helpers

variable {ι : Type*} {κ : Type} [Fintype κ] [DecidableEq κ] {M : Type*} [AddCommGroup M]
  [Module ℝ M]

lemma pure_comp_sgl_eq_zero' {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} {b b' : Fin n}
    (hf : CMulRank.Pure f b) (hb : b' ≠ b) : f.comp (sgl b') = 0 := by
  refine LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  exact hf _ (by simp [Ne.symm hb])

private lemma tri_restrE (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ) (u' v' : {b // b ≠ c} → ℂ)
    (m : LinearMap.ker (projE E c)) :
    tri u' v' (restrE E c m) = tri (ext0 c u') (ext0 c v') (E m) := by
  simp only [tri]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ c, ext0_apply_self, zero_mul, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ext0_apply_ne, ext0_apply_ne]
  rfl

private lemma TriDec.restrict0 {E : M →ₗ[ℝ] (κ → ℂ)} {S T : Finset ι}
    {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) (c : κ)
    (hTS : T ⊆ S) (hv : ∀ i ∈ S, i ∉ T → ∀ u' v', α i (ext0 c u') * β i (ext0 c v') = 0) :
    TriDec (restrE E c) T (fun i => (α i).comp (ext0 c)) (fun i => (β i).comp (ext0 c))
      (fun i => (γ i).comp (LinearMap.ker (projE E c)).subtype) := by
  intro u' v' m
  rw [tri_restrE, h]
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  symm
  apply Finset.sum_subset hTS
  intro i hi hiT
  rw [hv i hi hiT u' v', zero_mul]

private lemma ext0_single (c : κ) (b' : {b // b ≠ c}) (s : ℂ) :
    ext0 c (Pi.single b' s) = Pi.single b'.1 s := by
  obtain ⟨b', hb'⟩ := b'
  funext d
  by_cases hd : d = c
  · subst hd
    rw [ext0_apply_self, Pi.single_eq_of_ne (Ne.symm hb')]
  · rw [show d = (⟨d, hd⟩ : {b // b ≠ c}).1 from rfl, ext0_apply_ne]
    by_cases hdb : d = b'
    · subst hdb; simp
    · rw [Pi.single_eq_of_ne hdb, Pi.single_eq_of_ne]
      intro h; exact hdb (congrArg Subtype.val h)

private lemma projE_surj_of_phi (φ : (κ → ℂ) →ₗ[ℝ] ℝ) (E : M →ₗ[ℝ] (κ → ℂ))
    (hE : ∀ ζ, φ ζ = 0 → ∃ m, E m = ζ) {c d : κ} (hdc : d ≠ c) (hφd : φ.comp (sgl d) ≠ 0) :
    Function.Surjective (projE E c) := by
  intro w
  obtain ⟨y, hy⟩ := exists_ne_zero hφd
  have hy' : φ (Pi.single d y) ≠ 0 := hy
  set r : ℝ := -φ (Pi.single c w) / φ (Pi.single d y) with hr
  obtain ⟨m, hm⟩ := hE ((Pi.single c w : κ → ℂ) + r • (Pi.single d y : κ → ℂ)) (by
    rw [map_add, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hy', add_neg_cancel])
  refine ⟨m, ?_⟩
  show E m c = w
  rw [hm]
  simp [Ne.symm hdc]

private lemma dual_comp_sgl_ne {z0 : κ → ℂ} {d : κ} (hd : z0 d ≠ 0) :
    (dual z0).comp (sgl d) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun h0 (starRingEnd ℂ (z0 d))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.single_apply, dual_apply] at h1
  rw [Finset.sum_eq_single d] at h1
  · simp only [Pi.single_eq_same, Complex.conj_mul'] at h1
    rw [← Complex.ofReal_pow, Complex.ofReal_re, pow_eq_zero_iff (by norm_num), norm_eq_zero] at h1
    exact hd h1
  · intro e _ he; simp [he]
  · intro h; exact absurd (Finset.mem_univ d) h

private lemma restrE_onto_ker (φ : (κ → ℂ) →ₗ[ℝ] ℝ) (E : M →ₗ[ℝ] (κ → ℂ))
    (hE : ∀ ζ, φ ζ = 0 → ∃ m, E m = ζ) (c : κ) :
    ∀ ζ' : {b // b ≠ c} → ℂ, (φ.comp (ext0 c)) ζ' = 0 →
      ∃ m : LinearMap.ker (projE E c), restrE E c m = ζ' := by
  intro ζ' hζ'
  obtain ⟨m, hm⟩ := hE (ext0 c ζ') hζ'
  have hmk : m ∈ LinearMap.ker (projE E c) := by
    rw [LinearMap.mem_ker]
    show E m c = 0
    rw [hm, ext0_apply_self]
  refine ⟨⟨m, hmk⟩, ?_⟩
  funext b
  change E m b.1 = ζ' b
  rw [hm, ext0_apply_ne]

end Helpers

section L0Gen

variable {ι : Type*}

/-- **General L0**: for ANY finite type `κ` of cardinality `k ≥ 2`, if `φ : (κ → ℂ) →ₗ[ℝ] ℝ`
is nonzero on at least two distinct coordinates `a ≠ b`, and `E` surjects onto `ker φ`, then
any `TriDec E S α β γ` has at least `3 * k` terms. -/
theorem L0_gen : ∀ (k : ℕ), 2 ≤ k →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = k →
    ∀ (M : Type*) [AddCommGroup M] [Module ℝ M]
      (φ : (κ → ℂ) →ₗ[ℝ] ℝ) (a b : κ), a ≠ b →
      φ.comp (sgl a) ≠ 0 → φ.comp (sgl b) ≠ 0 →
      ∀ (E : M →ₗ[ℝ] (κ → ℂ)), (∀ ζ, φ ζ = 0 → ∃ m, E m = ζ) →
      ∀ {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ},
        TriDec E S α β γ → 3 * k ≤ S.card := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk
    by_cases hm2 : m = 1
    · -- Base case k = 2: direct call to TriRank.L0
      subst hm2
      intro κ _ _ hκ M _ _ φ a b hab hφa hφb E hE S α β γ h
      have hφall : ∀ d : κ, φ.comp (sgl d) ≠ 0 := by
        intro d
        have hpair : (Finset.univ : Finset κ) = {a, b} := by
          symm
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_pair hab, Finset.card_univ, hκ]
        have hd : d ∈ ({a, b} : Finset κ) := hpair ▸ Finset.mem_univ d
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      exact L0 hκ φ hφall E hE h
    · -- Inductive step: k = m + 1 ≥ 3, so m ≥ 2
      have hm_ge2 : 2 ≤ m := by omega
      intro κ _ _ hκ M _ _ φ a b hab hφa hφb E hE S α β γ h
      classical
      -- Pick a coordinate c distinct from both a and b (possible since card κ = m + 1 ≥ 3)
      have hne_ab : (Finset.univ.erase a |>.erase b : Finset κ).Nonempty := by
        apply Finset.card_pos.mp
        have e1 := Finset.card_erase_add_one (Finset.mem_univ a)
        have e2 := Finset.card_erase_add_one (s := Finset.univ.erase a)
          (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)
        rw [Finset.card_univ, hκ] at e1
        omega
      obtain ⟨c, hc⟩ := hne_ab
      simp only [Finset.mem_erase] at hc
      obtain ⟨hcb, hca, -⟩ := hc
      have hsurj : Function.Surjective (projE E c) :=
        projE_surj_of_phi φ E hE (Ne.symm hca) hφa
      have hcard_sub : Fintype.card {d : κ // d ≠ c} = m := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hκ]; omega
      have hφ'_a : (φ.comp (ext0 c)).comp (sgl (⟨a, Ne.symm hca⟩ : {d // d ≠ c})) ≠ 0 := by
        intro h0; apply hφa; ext s
        have := LinearMap.congr_fun h0 s
        simpa [ext0_single] using this
      have hφ'_b : (φ.comp (ext0 c)).comp (sgl (⟨b, Ne.symm hcb⟩ : {d // d ≠ c})) ≠ 0 := by
        intro h0; apply hφb; ext s
        have := LinearMap.congr_fun h0 s
        simpa [ext0_single] using this
      have hIH : ∀ (T : Finset ι) (α' β' : ι → ({d // d ≠ c} → ℂ) →ₗ[ℝ] ℝ)
          (γ' : ι → LinearMap.ker (projE E c) →ₗ[ℝ] ℝ),
          TriDec (restrE E c) T α' β' γ' → 3 * m ≤ T.card := fun T α' β' γ' hT =>
        ih hm_ge2 {d : κ // d ≠ c} hcard_sub (LinearMap.ker (projE E c)) (φ.comp (ext0 c)) ⟨a, Ne.symm hca⟩ ⟨b, Ne.symm hcb⟩
          (fun e => hab (congrArg Subtype.val e)) hφ'_a hφ'_b
          (restrE E c) (restrE_onto_ker φ E hE c) hT
      by_cases hmα : ∃ i ∈ S, (α i).comp (sgl c) ≠ 0 ∧ ∃ u0 : κ → ℂ, u0 c = 0 ∧ α i u0 ≠ 0
      · obtain ⟨i, hi, ha', u0, hu0c, hu0⟩ := hmα
        have := gq E c hsurj h (3 * m) hIH hi ha' hu0c hu0
        omega
      by_cases hmβ : ∃ i ∈ S, (β i).comp (sgl c) ≠ 0 ∧ ∃ v0 : κ → ℂ, v0 c = 0 ∧ β i v0 ≠ 0
      · obtain ⟨i, hi, hb', v0, hv0c, hv0⟩ := hmβ
        have := gq_swap E c hsurj h (3 * m) hIH hi hb' hv0c hv0
        omega
      push Not at hmα hmβ
      obtain ⟨T, hTS, hT3, hT⟩ := tri_three_le h c hsurj
      set K := S.filter (fun i => (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) with hK
      have hKS : K ⊆ S := Finset.filter_subset _ _
      have hKm : 3 * m ≤ K.card := by
        refine hIH K _ _ _ (TriDec.restrict0 h c hKS ?_)
        intro i hi hiK u' v'
        have hn : ¬((α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) := fun hc' =>
          hiK (Finset.mem_filter.mpr ⟨hi, hc'⟩)
        rw [not_and_or] at hn
        rcases hn with ha' | hb'
        · rw [hmα i hi ha' _ (ext0_apply_self c u'), zero_mul]
        · rw [hmβ i hi hb' _ (ext0_apply_self c v'), mul_zero]
      have hTK : Disjoint T K := by
        rw [Finset.disjoint_left]
        intro i hiT hiK
        exact (hT i hiT).1 (Finset.mem_filter.mp hiK).2.1
      have hcardTK : (T ∪ K).card = T.card + K.card := Finset.card_union_of_disjoint hTK
      have hle := Finset.card_le_card (Finset.union_subset hTS hKS)
      omega

end L0Gen

section StructGen

variable {ι : Type*} [DecidableEq ι]

private lemma ker_onto {n : ℕ} (z0 : Fin n → ℂ) :
    ∀ ζ : Fin n → ℂ, dual z0 ζ = 0 → ∃ m : LinearMap.ker (dual z0), m.1 = ζ :=
  fun ζ hζ => ⟨⟨ζ, hζ⟩, rfl⟩

private lemma ih_L0_gen {n : ℕ} (hn : 3 ≤ n) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E : M →ₗ[ℝ] (Fin n → ℂ)) (z0 : Fin n → ℂ) (c a b : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hza : z0 a ≠ 0) (hzb : z0 b ≠ 0)
    (hE : ∀ ζ, dual z0 ζ = 0 → ∃ m, E m = ζ) :
    ∀ (T : Finset ι) (α' β' : ι → ({d : Fin n // d ≠ c} → ℂ) →ₗ[ℝ] ℝ)
      (γ' : ι → LinearMap.ker (projE E c) →ₗ[ℝ] ℝ),
      TriDec (restrE E c) T α' β' γ' → 3 * (n - 1) ≤ T.card := by
  have hφa := dual_comp_sgl_ne hza
  have hφb := dual_comp_sgl_ne hzb
  have hcard_sub : Fintype.card {d : Fin n // d ≠ c} = n - 1 := by simp
  have hφ'_a : ((dual z0).comp (ext0 c)).comp (sgl (⟨a, hac⟩ : {d // d ≠ c})) ≠ 0 := by
    intro h0; apply hφa; ext s
    have := LinearMap.congr_fun h0 s
    simpa [ext0_single] using this
  have hφ'_b : ((dual z0).comp (ext0 c)).comp (sgl (⟨b, hbc⟩ : {d // d ≠ c})) ≠ 0 := by
    intro h0; apply hφb; ext s
    have := LinearMap.congr_fun h0 s
    simpa [ext0_single] using this
  intro T α' β' γ' hT
  exact L0_gen (n - 1) (by omega) {d : Fin n // d ≠ c} hcard_sub
    (LinearMap.ker (projE E c)) ((dual z0).comp (ext0 c)) ⟨a, hac⟩ ⟨b, hbc⟩
    (fun e => hab (congrArg Subtype.val e)) hφ'_a hφ'_b
    (restrE E c) (restrE_onto_ker (dual z0) E hE c) hT

/-- **General Z2 split**: for `3 ≤ n`, if `z0 : Fin n → ℂ` is nonzero on two distinct coordinates
`a ≠ b` both distinct from `c`, then any `TriDec` on `ker (dual z0)` has `≥ 3n` terms, and at
equality `3n`, splits into 3 pure terms in `c` and `3(n-1)` terms blind to `c`. -/
theorem Z2split_gen {n : ℕ} (hn : 3 ≤ n) (z0 : Fin n → ℂ) (c a b : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hza : z0 a ≠ 0) (hzb : z0 b ≠ 0)
    {S : Finset ι} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {γ : ι → LinearMap.ker (dual z0) →ₗ[ℝ] ℝ}
    (h : TriDec (LinearMap.ker (dual z0)).subtype S α β γ) :
    3 * n ≤ S.card ∧
      (S.card = 3 * n → ∃ J ⊆ S, J.card = 3 ∧
        (∀ i ∈ J, Pure (α i) c ∧ Pure (β i) c ∧ (α i).comp (sgl c) ≠ 0 ∧ (β i).comp (sgl c) ≠ 0) ∧
        ∀ i ∈ S, i ∉ J → (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) := by
  classical
  have hsurj : Function.Surjective (projE (LinearMap.ker (dual z0)).subtype c) :=
    projE_surj_of_phi (dual z0) _ (ker_onto z0) hac (dual_comp_sgl_ne hza)
  have hIH := ih_L0_gen (ι := ι) hn (LinearMap.ker (dual z0)).subtype z0 c a b hab hac hbc hza hzb
    (ker_onto z0)
  by_cases hmα : ∃ i ∈ S, (α i).comp (sgl c) ≠ 0 ∧ ∃ u0 : Fin n → ℂ, u0 c = 0 ∧ α i u0 ≠ 0
  · obtain ⟨i, hi, ha', u0, hu0c, hu0⟩ := hmα
    have := gq _ c hsurj h (3 * (n - 1)) hIH hi ha' hu0c hu0
    exact ⟨by omega, fun hS => by omega⟩
  by_cases hmβ : ∃ i ∈ S, (β i).comp (sgl c) ≠ 0 ∧ ∃ v0 : Fin n → ℂ, v0 c = 0 ∧ β i v0 ≠ 0
  · obtain ⟨i, hi, hb', v0, hv0c, hv0⟩ := hmβ
    have := gq_swap _ c hsurj h (3 * (n - 1)) hIH hi hb' hv0c hv0
    exact ⟨by omega, fun hS => by omega⟩
  push Not at hmα hmβ
  obtain ⟨T, hTS, hT3, hT⟩ := tri_three_le h c hsurj
  set K := S.filter (fun i => (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) with hK
  have hKS : K ⊆ S := Finset.filter_subset _ _
  have hKm : 3 * (n - 1) ≤ K.card := by
    refine hIH K _ _ _ (TriDec.restrict0 h c hKS ?_)
    intro i hi hiK u' v'
    have hn : ¬((α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) := fun hc' =>
      hiK (Finset.mem_filter.mpr ⟨hi, hc'⟩)
    rw [not_and_or] at hn
    rcases hn with ha' | hb'
    · rw [hmα i hi ha' _ (ext0_apply_self c u'), zero_mul]
    · rw [hmβ i hi hb' _ (ext0_apply_self c v'), mul_zero]
  have hTK : Disjoint T K := by
    rw [Finset.disjoint_left]
    intro i hiT hiK
    exact (hT i hiT).1 (Finset.mem_filter.mp hiK).2.1
  have hcardTK : (T ∪ K).card = T.card + K.card := Finset.card_union_of_disjoint hTK
  have hTKS : T ∪ K ⊆ S := Finset.union_subset hTS hKS
  have hle := Finset.card_le_card hTKS
  refine ⟨by omega, fun hS => ⟨T, hTS, by omega, ?_, ?_⟩⟩
  · intro i hi
    exact ⟨hmα i (hTS hi) (hT i hi).1, hmβ i (hTS hi) (hT i hi).2, (hT i hi).1, (hT i hi).2⟩
  · intro i hi hiT
    have hU : T ∪ K = S := Finset.eq_of_subset_of_card_le hTKS (by omega)
    rw [← hU, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact absurd hi hiT
    · exact (Finset.mem_filter.mp hi).2

/-- **General LH**: for `3 ≤ n` and `z0 : Fin n → ℂ` nonzero on every coordinate, any `TriDec` on
`ker (dual z0)` has `≥ 3n` terms, and at equality `3n`, every term is pure, 3 per block. -/
theorem LH_gen {n : ℕ} (hn : 3 ≤ n) (z0 : Fin n → ℂ) (hz0 : ∀ b, z0 b ≠ 0)
    {S : Finset ι} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {γ : ι → LinearMap.ker (dual z0) →ₗ[ℝ] ℝ}
    (h : TriDec (LinearMap.ker (dual z0)).subtype S α β γ) :
    3 * n ≤ S.card ∧
      (S.card = 3 * n → ∃ blk : ι → Fin n,
        (∀ i ∈ S, α i ≠ 0 ∧ β i ≠ 0 ∧ Pure (α i) (blk i) ∧ Pure (β i) (blk i)) ∧
        ∀ b, (S.filter (fun i => blk i = b)).card = 3) := by
  classical
  -- For every c : Fin n, there exist a ≠ b both ≠ c (since n ≥ 3)
  have hpair : ∀ c : Fin n, ∃ a b : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro c
    have hcard : 2 ≤ (Finset.univ.erase c : Finset (Fin n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase c).card)
    exact ⟨a, b, hab, (Finset.mem_erase.mp ha).1, (Finset.mem_erase.mp hb).1⟩
  have h3n : 3 * n ≤ S.card := by
    obtain ⟨a, b, hab, ha0, hb0⟩ := hpair ⟨0, by omega⟩
    exact (Z2split_gen hn z0 ⟨0, by omega⟩ a b hab ha0 hb0 (hz0 a) (hz0 b) h).1
  refine ⟨h3n, fun hS => ?_⟩
  -- For every c, Z2split_gen gives a pure triple T c of size 3!
  have hsplit : ∀ c : Fin n, ∃ T ⊆ S, T.card = 3 ∧
      (∀ i ∈ T, Pure (α i) c ∧ Pure (β i) c ∧ (α i).comp (sgl c) ≠ 0 ∧ (β i).comp (sgl c) ≠ 0) ∧
      ∀ i ∈ S, i ∉ T → (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0 := by
    intro c
    obtain ⟨a, b, hab, hac, hbc⟩ := hpair c
    exact (Z2split_gen hn z0 c a b hab hac hbc (hz0 a) (hz0 b) h).2 hS
  choose T hTS hT3 hTp hToff using hsplit
  have hdisj : ∀ i b b', i ∈ T b → i ∈ T b' → b = b' := by
    intro i b b' hb hb'
    by_contra hne
    exact (hTp b' i hb').2.2.1 (pure_comp_sgl_eq_zero' (hTp b i hb).1 (Ne.symm hne))
  obtain ⟨blk, hblk⟩ : ∃ blk : ι → Fin n, ∀ b i, i ∈ T b → blk i = b := by
    refine ⟨fun i => if hx : ∃ b, i ∈ T b then hx.choose else ⟨0, by omega⟩, fun b i hi => ?_⟩
    have hx : ∃ b, i ∈ T b := ⟨b, hi⟩
    simp only [dif_pos hx]
    exact hdisj i _ _ hx.choose_spec hi
  have hsub : ∀ b, T b ⊆ S.filter (fun i => blk i = b) := fun b i hi =>
    Finset.mem_filter.mpr ⟨hTS b hi, hblk b i hi⟩
  have hfib : S.card = ∑ b, (S.filter (fun i => blk i = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (blk i))
  have hle : ∀ b ∈ (Finset.univ : Finset (Fin n)), 3 ≤ (S.filter (fun i => blk i = b)).card :=
    fun b _ => by rw [← hT3 b]; exact Finset.card_le_card (hsub b)
  have heq : ∀ b, (S.filter (fun i => blk i = b)).card = 3 := by
    have hs : ∑ _b : Fin n, 3 = ∑ b, (S.filter (fun i => blk i = b)).card := by
      rw [← hfib, hS]; simp [mul_comm]
    intro b
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs b (Finset.mem_univ b)).symm
  have hTeq : ∀ b, T b = S.filter (fun i => blk i = b) := fun b =>
    Finset.eq_of_subset_of_card_le (hsub b) (by rw [heq b, hT3 b])
  refine ⟨blk, fun i hi => ?_, heq⟩
  have hiT : i ∈ T (blk i) := by rw [hTeq]; exact Finset.mem_filter.mpr ⟨hi, rfl⟩
  obtain ⟨hpa, hpb, ha, hb⟩ := hTp (blk i) i hiT
  exact ⟨fun h0 => ha (by rw [h0, LinearMap.zero_comp]),
    fun h0 => hb (by rw [h0, LinearMap.zero_comp]), hpa, hpb⟩

end StructGen

section LP

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma lp_aux {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : Dec Finset.univ α β w) (b : Fin n) (G : Finset ι) (hG : G.card = 3)
    (hGw : ∀ i, w i b ≠ 0 ↔ i ∈ G) : ∀ i ∈ G, Pure (α i) b := by
  intro i1 hi1 u0 hu0
  by_contra hne
  have hC : CDec (G.erase i1) (fun i => (α i).comp ((kill (α i1) u0).comp (sgl b)))
      (fun i => (β i).comp (sgl b)) (fun i => w i b) := by
    intro s t
    rw [h.toCDec' b ((kill (α i1) u0).comp (sgl b)) (sgl b)
      (fun s => by simp [kill_apply_ne _ hu0]) (fun t => by simp) s t]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_cases hii : i = i1
    · subst hii; simp [kill_self hne]
    · have hw : w i b = 0 := by
        by_contra hw
        exact hi (Finset.mem_erase.mpr ⟨hii, (hGw i).mp hw⟩)
      simp [hw]
  have := hC.three_le
  rw [Finset.card_erase_of_mem hi1, hG] at this
  omega

/-- **LP.** Exactly the three terms of `G` have `w i b ≠ 0` ⇒ they are pure in `b`. -/
theorem LP {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ} (h : IsDecomp α β w) (b : Fin n)
    (G : Finset ι) (hG : G.card = 3) (hGw : ∀ i, w i b ≠ 0 ↔ i ∈ G) :
    ∀ i ∈ G, Pure (α i) b ∧ Pure (β i) b := by
  intro i hi
  exact ⟨lp_aux h.toDec b G hG hGw i hi, lp_aux h.toDec.swap b G hG hGw i hi⟩

end LP

end MAIS.O62.TriStructGen

/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.TriRank`.
Changes (modified by Seinari): namespace `Philos.MAIS` renamed to `MAIS`.
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# Generalised Lemma Q (GQ) and L0 for `ℂ^κ` multiplication, in trilinear form
Interface stub, 2026-10-13. Blueprint job J1. Hand proof: PROOF-Hmin7-ge-12.md §2 (GQ, L0); spike C NOTES §2, §3a.
Under the trace form the tensor is the symmetric trilinear form `tri u v ζ = Re ∑_b u_b v_b ζ_b`; a
`CMulRank.IsDecomp` becomes `TriDec id univ α β (dual ∘ w)` (`toTriDec`). Restricting the third factor
is precomposition with `E : M → ℂ^κ`.
-/
import Mathlib
import MAIS.O62.CMulRank

namespace MAIS.O62.TriRank

open MAIS.O62.CMulRank

section Defs

variable {κ : Type} [Fintype κ]

/-- The trilinear form of `ℂ^κ` multiplication under the trace form: `Re ∑_b u_b v_b ζ_b`. -/
noncomputable def tri (u v ζ : κ → ℂ) : ℝ := (∑ b, u b * v b * ζ b).re

/-- The trace-form dual of a vector: the real functional `ζ ↦ Re ∑_b ζ_b z_b`. -/
noncomputable def dual (z : κ → ℂ) : (κ → ℂ) →ₗ[ℝ] ℝ where
  toFun ζ := (∑ b, ζ b * z b).re
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]

lemma dual_apply (z ζ : κ → ℂ) : dual z ζ = (∑ b, ζ b * z b).re := rfl

/-- `tri u v (E m) = ∑_{i ∈ S} αᵢ(u) βᵢ(v) γᵢ(m)`. -/
def TriDec {ι : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M] (E : M →ₗ[ℝ] (κ → ℂ))
    (S : Finset ι) (α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ) (γ : ι → M →ₗ[ℝ] ℝ) : Prop :=
  ∀ (u v : κ → ℂ) (m : M), tri u v (E m) = ∑ i ∈ S, α i u * β i v * γ i m

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Coordinate `c` of the third factor, `m ↦ (E m) c`. -/
noncomputable def projE (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ) : M →ₗ[ℝ] ℂ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) c).comp E

/-- On `ker (projE E c)`, the third factor read on the coordinates `≠ c`. -/
noncomputable def restrE [DecidableEq κ] (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ) :
    LinearMap.ker (projE E c) →ₗ[ℝ] ({b // b ≠ c} → ℂ) :=
  LinearMap.pi fun b => (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) b.1).comp
    (E.comp (LinearMap.ker (projE E c)).subtype)

end Defs

section Basic

variable {ι : Type*} {κ : Type} [Fintype κ] {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- `tri` against two vectors whose products vanish off the coordinate `c`. -/
private lemma tri_of_off {c : κ} {u v ζ : κ → ℂ} (h : ∀ b, b ≠ c → u b * v b = 0) :
    tri u v ζ = (u c * v c * ζ c).re := by
  rw [tri, Finset.sum_eq_single c]
  · intro b _ hb; rw [h b hb, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

omit [Fintype κ] in
private lemma restrE_apply [DecidableEq κ] (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ)
    (m : LinearMap.ker (projE E c)) (b : {b // b ≠ c}) : restrE E c m b = E m.1 b.1 := rfl

/-- Reading coordinate `c` of a `TriDec` along two maps `P, Q` that move coordinate `c` and whose
products vanish off `c` gives a decomposition of `ℂ` multiplication; the third factors come from
preimages `m1, m2` of `1` and `-I`. -/
private lemma TriDec.toCDec [DecidableEq κ] {E : M →ₗ[ℝ] (κ → ℂ)} {S : Finset ι}
    {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) (c : κ) {m1 m2 : M}
    (hm1 : E m1 c = 1) (hm2 : E m2 c = -Complex.I) (P Q : ℂ →ₗ[ℝ] (κ → ℂ))
    (hP : ∀ s, P s c = s) (hQ : ∀ t, Q t c = t) (hoff : ∀ s t b, b ≠ c → P s b * Q t b = 0) :
    CDec S (fun i => (α i).comp P) (fun i => (β i).comp Q)
      (fun i => (γ i m1 : ℂ) + (γ i m2 : ℂ) * Complex.I) := by
  intro s t
  have h1 := h (P s) (Q t) m1
  have h2 := h (P s) (Q t) m2
  rw [tri_of_off (hoff s t), hP, hQ, hm1, mul_one] at h1
  rw [tri_of_off (hoff s t), hP, hQ, hm2, mul_neg, Complex.neg_re, Complex.mul_I_re, neg_neg] at h2
  conv_lhs => rw [← Complex.re_add_im (s * t)]
  rw [h1, h2]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  ring

/-- **Restriction** to the coordinates `≠ c` along extensions `Ex`, `Fx` (port of `Dec.restrict`). -/
private lemma TriDec.restrict [DecidableEq κ] {E : M →ₗ[ℝ] (κ → ℂ)} {S T : Finset ι}
    {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) (c : κ)
    (Ex Fx : ({b // b ≠ c} → ℂ) →ₗ[ℝ] (κ → ℂ))
    (hE : ∀ u' (b : {b // b ≠ c}), Ex u' b.1 = u' b) (hF : ∀ v' (b : {b // b ≠ c}), Fx v' b.1 = v' b)
    (hTS : T ⊆ S) (hv : ∀ i ∈ S, i ∉ T → ∀ u' v', α i (Ex u') * β i (Fx v') = 0) :
    TriDec (restrE E c) T (fun i => (α i).comp Ex) (fun i => (β i).comp Fx)
      (fun i => (γ i).comp (LinearMap.ker (projE E c)).subtype) := by
  intro u' v' m
  have hmc : E m.1 c = 0 := LinearMap.mem_ker.mp m.2
  have key : tri u' v' (restrE E c m) = tri (Ex u') (Fx v') (E m.1) := by
    rw [tri, tri, Fintype.sum_eq_add_sum_subtype_ne (α := κ) _ c, hmc, mul_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [restrE_apply, hE, hF]
  rw [key, h]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply]
  symm
  apply Finset.sum_subset hTS
  intro i hi hiT
  rw [hv i hi hiT u' v', zero_mul]

lemma TriDec.swap {E : M →ₗ[ℝ] (κ → ℂ)} {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ}
    {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) : TriDec E S β α γ := by
  intro u v m
  have hs : tri u v (E m) = tri v u (E m) := by
    rw [tri, tri]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hs, h v u m]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma toTriDec {n : ℕ} {ι : Type*} [Fintype ι] {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {w : ι → Fin n → ℂ} (h : IsDecomp α β w) :
    TriDec (LinearMap.id) Finset.univ α β (fun i => dual (w i)) := by
  intro u v m
  have hD := h.toDec
  simp only [tri, LinearMap.id_apply, dual_apply]
  calc (∑ b, u b * v b * m b).re
      = (∑ b, ∑ i, ((α i u * β i v : ℝ) : ℂ) * (m b * w i b)).re := by
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hD u v b, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (((α i u * β i v : ℝ) : ℂ) * ∑ b, m b * w i b).re := by
        rw [Finset.sum_comm, Complex.re_sum]
        simp_rw [Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]

/-- Slice rank 2: a nonzero slice forces `≥ 2` terms. -/
lemma tri_two_le {E : M →ₗ[ℝ] (κ → ℂ)} {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ}
    {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) {m : M} {b : κ} (hm : E m b ≠ 0) :
    2 ≤ S.card := by
  classical
  have key : ∀ s t : ℂ, (s * t * E m b).re =
      ∑ i ∈ S, α i (Pi.single b s) * β i (Pi.single b t) * γ i m := by
    intro s t
    rw [← h, tri_of_off (c := b)]
    · simp
    · intro b' hb'; simp [hb']
  rcases S.eq_empty_or_nonempty with hS | ⟨i₁, hi₁⟩
  · have := key 1 (E m b)⁻¹
    simp [hS, hm] at this
  obtain ⟨s, hs0, hs⟩ := exists_ker ((α i₁).comp (sgl b))
  have hs' : α i₁ (Pi.single b s) = 0 := hs
  by_contra hlt
  push Not at hlt
  have he : S.erase i₁ = ∅ :=
    Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi₁]; omega)
  have := key s (s * E m b)⁻¹
  rw [← Finset.add_sum_erase S _ hi₁, he, Finset.sum_empty, add_zero, hs', zero_mul, zero_mul,
    show s * (s * E m b)⁻¹ * E m b = 1 by field_simp] at this
  simp at this

/-- `T_C` with an onto third factor has rank `≥ 3` (mirrors `CDec.three_le`). -/
lemma tri_three_le [DecidableEq κ] {E : M →ₗ[ℝ] (κ → ℂ)} {S : Finset ι}
    {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) (c : κ)
    (hc : Function.Surjective (projE E c)) :
    ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ i ∈ T, (α i).comp (sgl c) ≠ 0 ∧ (β i).comp (sgl c) ≠ 0 := by
  classical
  obtain ⟨m1, hm1⟩ := hc 1
  obtain ⟨m2, hm2⟩ := hc (-Complex.I)
  have hC := h.toCDec c (m1 := m1) (m2 := m2) hm1 hm2 (sgl c) (sgl c) (fun s => by simp)
    (fun t => by simp) (fun s t b hb => by simp [hb])
  refine ⟨S.filter (fun i => (α i).comp (sgl c) ≠ 0 ∧ (β i).comp (sgl c) ≠ 0),
    Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  apply hC.three_le_of_subset (Finset.filter_subset _ _)
  intro i hi hiT s t
  have h0 : (α i).comp (sgl c) = 0 ∨ (β i).comp (sgl c) = 0 := by
    by_contra hne
    push Not at hne
    exact hiT (Finset.mem_filter.mpr ⟨hi, hne⟩)
  rcases h0 with h0 | h0 <;> simp [h0]

end Basic

section GQ

variable {ι : Type*} {κ : Type} [Fintype κ] [DecidableEq κ] {M : Type*} [AddCommGroup M]
  [Module ℝ M]

/-- **Lemma GQ** (port of `CMulRank.lemmaQ` to `TriDec` with third factor `E`). -/
theorem gq (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ) (hc : Function.Surjective (projE E c))
    {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ)
    (m₀ : ℕ)
    (IH : ∀ (T : Finset ι) (α' β' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ)
      (γ' : ι → LinearMap.ker (projE E c) →ₗ[ℝ] ℝ), TriDec (restrE E c) T α' β' γ' → m₀ ≤ T.card)
    {j0 : ι} (hj0 : j0 ∈ S) (ha : (α j0).comp (sgl c) ≠ 0) {u0 : κ → ℂ} (hu0c : u0 c = 0)
    (hu0 : α j0 u0 ≠ 0) :
    m₀ + 4 ≤ S.card := by
  classical
  -- coordinate `c` of the decomposition, read along any map moving only coordinate `c`
  obtain ⟨m1, hm1⟩ := hc 1
  obtain ⟨m2, hm2⟩ := hc (-Complex.I)
  set z : ι → ℂ := fun i => (γ i m1 : ℂ) + (γ i m2 : ℂ) * Complex.I with hz
  have hC : ∀ P : ℂ →ₗ[ℝ] (κ → ℂ), (∀ s, P s c = s) →
      CDec S (fun i => (α i).comp P) (fun i => (β i).comp (sgl c)) z := fun P hP =>
    h.toCDec c (m1 := m1) (m2 := m2) hm1 hm2 P (sgl c) hP (fun t => by simp)
      (fun s t b hb => by simp [hb])
  have hC' : ∀ P : ℂ →ₗ[ℝ] (κ → ℂ), (∀ s, P s c = s) → ∀ s t : ℂ,
      s * t = ∑ i ∈ S, ((α i (P s) * β i (Pi.single c t) : ℝ) : ℂ) * z i :=
    fun P hP s t => hC P hP s t
  -- the functionals of `β` on coordinate `c`
  set bb : ι → ℂ →ₗ[ℝ] ℝ := fun i => (β i).comp (sgl c) with hbb
  have hbb_apply : ∀ i t, bb i t = β i (Pi.single c t) := fun i t => rfl
  -- Step 1: `e = single c s₀` with `α j0 e = 0`
  obtain ⟨s₀, hs₀, has₀⟩ := exists_ker ((α j0).comp (sgl c))
  set e : κ → ℂ := Pi.single c s₀ with he
  have hj0e : α j0 e = 0 := has₀
  have heoff : ∀ b, b ≠ c → e b = 0 := fun b hb => by simp [he, hb]
  -- Step 2: two distinct terms `x, x'` with `α x e ≠ 0`, `α x' e ≠ 0`
  obtain ⟨x, hxS, x', hx'S, hxx, hxe, hx'e⟩ :
      ∃ x ∈ S, ∃ x' ∈ S, x ≠ x' ∧ α x e ≠ 0 ∧ α x' e ≠ 0 := by
    have key : ∀ t, s₀ * t = ∑ i ∈ S.filter (fun i => α i e ≠ 0),
        ((α i e * β i (Pi.single c t) : ℝ) : ℂ) * z i := by
      intro t
      have := hC' (sgl c) (fun s => by simp) s₀ t
      change s₀ * t = ∑ i ∈ S, ((α i e * β i (Pi.single c t) : ℝ) : ℂ) * z i at this
      rw [this, Finset.sum_filter_of_ne]
      intro i _ hi hne
      apply hi
      simp [hne]
    have h2 := two_le_of_mul hs₀ _ (fun i t => α i e * β i (Pi.single c t)) z key
    obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (S.filter (fun i => α i e ≠ 0)).card)
    rw [Finset.mem_filter] at hx hx'
    exact ⟨x, hx.1, x', hx'.1, hxx, hx.2, hx'.2⟩
  clear_value e
  -- the map `s ↦ kill (α j0) u0 (single c s)`
  have hPk : ∀ s, ((kill (α j0) u0).comp (sgl c)) s c = s := fun s => by
    simp [kill_apply_ne _ hu0c]
  -- Step 3a: spanning
  have hspan : ∀ t : ℂ, t ≠ 0 → ∃ i ∈ S, i ≠ j0 ∧ bb i t ≠ 0 := by
    intro t ht
    by_contra hno
    push Not at hno
    have := hC' ((kill (α j0) u0).comp (sgl c)) hPk 1 t
    rw [one_mul] at this
    apply ht
    rw [this]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hij : i = j0
    · subst hij; simp [kill_self hu0]
    · have := hno i hi hij
      rw [hbb_apply] at this
      simp [this]
  -- Step 3b: the set `N` and `3 ≤ |N|`
  set N := (S.erase j0).filter (fun i => bb i ≠ 0) with hN
  have hNS : N ⊆ S := fun i hi => Finset.mem_of_mem_erase (Finset.mem_filter.mp hi).1
  have hN3 : 3 ≤ N.card := by
    have hc3 := hC ((kill (α j0) u0).comp (sgl c)) hPk
    apply hc3.three_le_of_subset hNS
    intro i hi hiN s t
    by_cases hij : i = j0
    · subst hij; simp [kill_self hu0]
    · have : bb i = 0 := by
        by_contra hb
        exact hiN (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij, hi⟩, hb⟩)
      simp only [LinearMap.comp_apply]
      rw [this, LinearMap.zero_apply, mul_zero]
  have memN : ∀ i, i ∈ N ↔ i ∈ S ∧ i ≠ j0 ∧ bb i ≠ 0 := by
    intro i; rw [hN, Finset.mem_filter, Finset.mem_erase]; tauto
  -- Step 4: an independent pair `(k,l)` in `N`, and a third element `m`
  obtain ⟨k, hk⟩ : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l, hlS, hlj0, hl⟩ := hspan (kerv (bb k)) (kerv_ne_zero ((memN k).mp hk).2.2)
  rw [apply_kerv, neg_ne_zero] at hl
  have hlN : l ∈ N := (memN l).mpr ⟨hlS, hlj0, ne_zero_of_det_right hl⟩
  obtain ⟨m, hm⟩ : ((N.erase k).erase l).Nonempty := by
    apply Finset.card_pos.mp
    have h1 := Finset.pred_card_le_card_erase (s := N) (a := k)
    have h2 := Finset.pred_card_le_card_erase (s := N.erase k) (a := l)
    omega
  simp only [Finset.mem_erase] at hm
  obtain ⟨hml, hmk, hmN⟩ := hm
  -- choose `j1, j2, j3`
  obtain ⟨j1, ⟨hj1S, hj1e⟩, j2, j3, hj23, hj21, hj31, hdet⟩ :
      ∃ j1, (j1 ∈ S ∧ α j1 e ≠ 0) ∧ ∃ j2 j3, ((j2 = k ∧ j3 = l) ∨ (j2 = m ∧ j3 = l) ∨
        (j2 = m ∧ j3 = k)) ∧ j2 ≠ j1 ∧ j3 ≠ j1 ∧ det (bb j2) (bb j3) ≠ 0 := by
    rcases det_third hl ((memN m).mp hmN).2.2 with h3 | h3
    · obtain ⟨j1, hj1, j2, j3, hj, h21, h31, hd⟩ :=
        pick (P := fun i j => det (bb i) (bb j) ≠ 0) (Q := fun i => i ∈ S ∧ α i e ≠ 0)
          hxx ⟨hxS, hxe⟩ ⟨hx'S, hx'e⟩ hl h3 hmk hml
      exact ⟨j1, hj1, j2, j3, by tauto, h21, h31, hd⟩
    · obtain ⟨j1, hj1, j2, j3, hj, h21, h31, hd⟩ :=
        pick (P := fun i j => det (bb i) (bb j) ≠ 0) (Q := fun i => i ∈ S ∧ α i e ≠ 0)
          hxx ⟨hxS, hxe⟩ ⟨hx'S, hx'e⟩ hl h3 hmk hml
      exact ⟨j1, hj1, j2, j3, by tauto, h21, h31, hd⟩
  have hj2N : j2 ∈ N := by rcases hj23 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hj3N : j3 ∈ N := by rcases hj23 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  obtain ⟨hj2S, hj20, -⟩ := (memN j2).mp hj2N
  obtain ⟨hj3S, hj30, -⟩ := (memN j3).mp hj3N
  have hj10 : j1 ≠ j0 := by rintro rfl; exact hj1e hj0e
  have hj23' : j2 ≠ j3 := by rintro rfl; exact hdet (det_self _)
  -- Step 5: the two extensions
  obtain ⟨sx, hsx⟩ := exists_ne_zero ha
  obtain ⟨Ex, hEx, hExk⟩ := two_kill c (α j0) (α j1) (Pi.single c sx) e hsx hj0e hj1e
    (fun b hb => by simp [hb]) heoff
  obtain ⟨Fx, hFx, hFxk⟩ := two_kill c (β j2) (β j3) (Pi.single c (kerv (bb j3)))
    (Pi.single c (kerv (bb j2)))
    (by rw [← hbb_apply, apply_kerv, det_comm, neg_neg]; exact hdet)
    (by rw [← hbb_apply, kerv_self])
    (by rw [← hbb_apply, apply_kerv, neg_ne_zero]; exact hdet)
    (fun b hb => by simp [hb]) (fun b hb => by simp [hb])
  -- restrict, dropping `j0, j1, j2, j3`
  set T := (((S.erase j0).erase j1).erase j2).erase j3 with hT
  have memT : ∀ i, i ∈ T ↔ i ≠ j3 ∧ i ≠ j2 ∧ i ≠ j1 ∧ i ≠ j0 ∧ i ∈ S := by
    intro i; simp only [hT, Finset.mem_erase]
  have hTS : T ⊆ S := fun i hi => ((memT i).mp hi).2.2.2.2
  have hR := h.restrict c Ex Fx hEx hFx hTS (by
    intro i hi hiT u' v'
    have : i = j3 ∨ i = j2 ∨ i = j1 ∨ i = j0 := by
      by_contra hne
      push Not at hne
      exact hiT ((memT i).mpr ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hi⟩)
    rcases this with rfl | rfl | rfl | rfl
    · rw [(hFxk v').2, mul_zero]
    · rw [(hFxk v').1, mul_zero]
    · rw [(hExk u').2, zero_mul]
    · rw [(hExk u').1, zero_mul])
  have hTc := IH T _ _ _ hR
  have hcard : T.card + 4 = S.card := by
    have hj32 : j3 ≠ j2 := Ne.symm hj23'
    have e1 := Finset.card_erase_add_one hj0
    have e2 := Finset.card_erase_add_one (s := S.erase j0) (a := j1)
      (by simp only [Finset.mem_erase]; tauto)
    have e3 := Finset.card_erase_add_one (s := (S.erase j0).erase j1) (a := j2)
      (by simp only [Finset.mem_erase]; tauto)
    have e4 := Finset.card_erase_add_one (s := ((S.erase j0).erase j1).erase j2) (a := j3)
      (by simp only [Finset.mem_erase]; tauto)
    rw [hT]
    omega
  omega

theorem gq_swap (E : M →ₗ[ℝ] (κ → ℂ)) (c : κ) (hc : Function.Surjective (projE E c))
    {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ)
    (m₀ : ℕ)
    (IH : ∀ (T : Finset ι) (α' β' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ)
      (γ' : ι → LinearMap.ker (projE E c) →ₗ[ℝ] ℝ), TriDec (restrE E c) T α' β' γ' → m₀ ≤ T.card)
    {j0 : ι} (hj0 : j0 ∈ S) (hb : (β j0).comp (sgl c) ≠ 0) {v0 : κ → ℂ} (hv0c : v0 c = 0)
    (hv0 : β j0 v0 ≠ 0) :
    m₀ + 4 ≤ S.card :=
  gq E c hc h.swap m₀ IH hj0 hb hv0c hv0

end GQ

section L0

variable {ι : Type*} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **L0 (third factor)**, via GQ + `tri_two_le` + `tri_three_le`. -/
theorem L0 {κ : Type} [Fintype κ] [DecidableEq κ] (hκ : Fintype.card κ = 2)
    (φ : (κ → ℂ) →ₗ[ℝ] ℝ) (hφ : ∀ b, φ.comp (sgl b) ≠ 0) (E : M →ₗ[ℝ] (κ → ℂ))
    (hE : ∀ ζ, φ ζ = 0 → ∃ m, E m = ζ) {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ}
    {γ : ι → M →ₗ[ℝ] ℝ} (h : TriDec E S α β γ) :
    6 ≤ S.card := by
  -- every coordinate has a partner
  have hother : ∀ c : κ, ∃ d, d ≠ c := by
    intro c
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card κ)
    by_cases hac : a = c
    · exact ⟨b, fun hbc => hab (hac.trans hbc.symm)⟩
    · exact ⟨a, hac⟩
  -- each coordinate of the third factor is onto `ℂ`
  have hsurj : ∀ c, Function.Surjective (projE E c) := by
    intro c w
    obtain ⟨d, hdc⟩ := hother c
    obtain ⟨y, hy⟩ := exists_ne_zero (hφ d)
    have hy' : φ (Pi.single d y) ≠ 0 := hy
    set r : ℝ := - φ (Pi.single c w) / φ (Pi.single d y) with hr
    obtain ⟨m, hm⟩ := hE ((Pi.single c w : κ → ℂ) + r • (Pi.single d y : κ → ℂ)) (by
      rw [map_add, map_smul, smul_eq_mul, hr, div_mul_cancel₀ _ hy', add_neg_cancel])
    refine ⟨m, ?_⟩
    show E m c = w
    rw [hm]
    simp [Ne.symm hdc]
  -- the restricted tensor has a nonzero slice, so rank `≥ 2`
  have hIH : ∀ c : κ, ∀ (T : Finset ι) (α' β' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ)
      (γ' : ι → LinearMap.ker (projE E c) →ₗ[ℝ] ℝ),
      TriDec (restrE E c) T α' β' γ' → 2 ≤ T.card := by
    intro c T α' β' γ' hT
    obtain ⟨d, hdc⟩ := hother c
    obtain ⟨y, hy0, hy⟩ := exists_ker (φ.comp (sgl d))
    obtain ⟨m, hm⟩ := hE (Pi.single d y) hy
    have hmk : m ∈ LinearMap.ker (projE E c) := by
      rw [LinearMap.mem_ker]
      show E m c = 0
      rw [hm]
      simp [Ne.symm hdc]
    refine tri_two_le hT (m := ⟨m, hmk⟩) (b := ⟨d, hdc⟩) ?_
    rw [restrE_apply, hm]
    simpa using hy0
  by_cases hmix : ∃ c, ∃ j0 ∈ S, (α j0).comp (sgl c) ≠ 0 ∧
      ∃ u0 : κ → ℂ, u0 c = 0 ∧ α j0 u0 ≠ 0
  · -- a mixed term: Lemma GQ
    obtain ⟨c, j0, hj0, ha, u0, hu0c, hu0⟩ := hmix
    have := gq E c (hsurj c) h 2 (hIH c) hj0 ha hu0c hu0
    omega
  · -- no mixed term: the two blocks use disjoint sets of at least three terms
    push Not at hmix
    obtain ⟨c, d, hcd⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card κ)
    obtain ⟨Tc, hTcS, hTc3, hTc⟩ := tri_three_le h c (hsurj c)
    obtain ⟨Td, hTdS, hTd3, hTd⟩ := tri_three_le h d (hsurj d)
    have hdisj : Disjoint Tc Td := by
      rw [Finset.disjoint_left]
      intro i hic hid
      apply (hTd i hid).1
      apply LinearMap.ext
      intro s
      rw [LinearMap.comp_apply, LinearMap.zero_apply]
      exact hmix c i (hTcS hic) (hTc i hic).1 _ (by simp [hcd])
    have hsub : Tc.disjUnion Td hdisj ⊆ S := by
      intro i hi
      rcases Finset.mem_disjUnion.mp hi with hi | hi
      · exact hTcS hi
      · exact hTdS hi
    have := Finset.card_le_card hsub
    rw [Finset.card_disjUnion] at this
    omega

end L0

end MAIS.O62.TriRank

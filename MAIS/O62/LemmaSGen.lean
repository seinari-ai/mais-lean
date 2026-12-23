/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.LemmaS`.
Contains verbatim portions of Owen's code (about 37% of the lines), with the namespace renamed to
`MAIS.O62.LemmaSGen`. Changes and additions (modified by Seinari, Talya Klinger): Lemma S generalized from `n = 3` to every `n ≥ 3`
with at most one excluded ("bad") coordinate (`lemmaS_allGood`, `lemmaS_good`).
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# General-n Lemma S with at most one excluded ("bad") coordinate

Generalizes Mitchell Owen's `LemmaS.lean` (n = 3) to arbitrary `n ≥ 3` with a predicate
`Good : Fin n → Prop` failing on at most one coordinate (and when one fails, `4 ≤ n`):
* `lemmaS_allGood`: For any `3 ≤ n`, a `(3n + 1)`-term `RankOneIndep` `IsDecomp` of `ℂⁿ`
  multiplication yields either two disjoint `PureTriple`s (`KillTCLGood`) or an isolated
  `PureTriple` (`KillISOGood`).
* `lemmaS_good`: Allowing at most one bad coordinate `c_bad` (when `4 ≤ n`), we still obtain
  `KillTCLGood Good` or `KillISOGood Good` (with the killed block(s) satisfying `Good`):
  in the only case where `Z2split_gen` lands on `c_bad`, the `c_bad`-pure triple `J` decouples
  completely (every `i ∉ J` is blind to `c_bad`, and every `i ∈ J` has `w i b' = 0` for `b' ≠ c_bad`),
  so stripping `J` and applying `lemmaS_allGood` to the remaining `n - 1 ≥ 3` good coordinates
  produces `KillTCLGood` or `KillISOGood` on `Fin n`.
-/
import Mathlib
import MAIS.O62.CMulRank
import MAIS.O62.TriRank
import MAIS.O62.TriStructGen

namespace MAIS.O62.LemmaSGen

open MAIS.O62.CMulRank MAIS.O62.TriRank MAIS.O62.TriStructGen

section Defs

variable {n : ℕ} {ι : Type*}

/-- Pure triple at `b`: three terms pure and nonzero on `b` that alone produce block `b`. -/
def PureTriple (α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) (w : ι → Fin n → ℂ) (J : Finset ι) (b : Fin n) :
    Prop :=
  J.card = 3 ∧
    (∀ i ∈ J, CMulRank.Pure (α i) b ∧ CMulRank.Pure (β i) b ∧
      (α i).comp (sgl b) ≠ 0 ∧ (β i).comp (sgl b) ≠ 0) ∧
    CDec J (fun i => (α i).comp (sgl b)) (fun i => (β i).comp (sgl b)) (fun i => w i b)

def KillTCLGood (Good : Fin n → Prop) (α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) (w : ι → Fin n → ℂ) :
    Prop :=
  ∃ (b b' : Fin n) (J J' : Finset ι), b ≠ b' ∧ Good b ∧ Good b' ∧ Disjoint J J' ∧
    PureTriple α β w J b ∧ PureTriple α β w J' b'

def KillISOGood (Good : Fin n → Prop) (α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) (w : ι → Fin n → ℂ) :
    Prop :=
  ∃ (c : Fin n) (J : Finset ι), Good c ∧ PureTriple α β w J c ∧
    ∀ i, (α i).comp (sgl c) ≠ 0 → (β i).comp (sgl c) ≠ 0 → i ∈ J

def RankOneIndep [Fintype ι] (α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ c : ι → ℝ, (∀ u v : Fin n → ℂ, ∑ i, c i * (α i u * β i v) = 0) → c = 0

end Defs

section Helpers

private lemma pure_apply_eq {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} {b : Fin n}
    (hf : CMulRank.Pure f b) (u : Fin n → ℂ) : f u = f (Pi.single b (u b)) := by
  have : f (u - Pi.single b (u b)) = 0 := hf _ (by simp)
  rwa [map_sub, sub_eq_zero] at this

private lemma pure_single_ne {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} {b b' : Fin n}
    (hf : CMulRank.Pure f b) (hb : b' ≠ b) (s : ℂ) : f (Pi.single b' s) = 0 :=
  hf _ (by simp [Ne.symm hb])

private lemma eq_sum_single {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℝ] ℝ) (u : Fin n → ℂ) :
    f u = ∑ b, f (Pi.single b (u b)) := by
  conv_lhs => rw [← Finset.univ_sum_single u]
  rw [map_sum]

private lemma comp_sgl_apply {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℝ] ℝ) (b : Fin n) (s : ℂ) :
    f.comp (sgl b) s = f (Pi.single b s) := by simp

private lemma comp_sgl_ne_of_pure {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} {b : Fin n}
    (hf : CMulRank.Pure f b) (h0 : f ≠ 0) : f.comp (sgl b) ≠ 0 := by
  intro hc
  apply h0
  refine LinearMap.ext fun u => ?_
  rw [pure_apply_eq hf u, ← comp_sgl_apply, hc]
  rfl

private lemma single_zero_of_comp {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} {b : Fin n}
    (hc : f.comp (sgl b) = 0) (s : ℂ) : f (Pi.single b s) = 0 := by
  rw [← comp_sgl_apply, hc]
  rfl

private lemma exists_comp_sgl_ne {n : ℕ} {f : (Fin n → ℂ) →ₗ[ℝ] ℝ} (h0 : f ≠ 0) :
    ∃ b, f.comp (sgl b) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h0
  refine LinearMap.ext fun u => ?_
  rw [eq_sum_single f u]
  simp [single_zero_of_comp (hc _)]

variable {ι : Type*} [Fintype ι]

private lemma isDecomp_swap {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) : IsDecomp β α w := by
  intro u v
  have := h v u
  simpa [mul_comm] using this

private lemma cdec_of {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (b : Fin n) (J : Finset ι)
    (hout : ∀ i ∉ J, ∀ s t : ℂ,
      ((α i (Pi.single b s) * β i (Pi.single b t) : ℝ) : ℂ) * w i b = 0) :
    CDec J (fun i => (α i).comp (sgl b)) (fun i => (β i).comp (sgl b)) (fun i => w i b) := by
  intro s t
  rw [h.toDec.toCDec b s t]
  symm
  apply Finset.sum_subset (Finset.subset_univ J)
  intro i _ hi
  simpa using hout i hi s t

omit [Fintype ι] in
private lemma cdec_ne [DecidableEq ι] {J : Finset ι} {a b : ι → ℂ →ₗ[ℝ] ℝ} {z : ι → ℂ}
    (h : CDec J a b z) (hJ : J.card = 3) {i : ι} (hi : i ∈ J) : a i ≠ 0 ∧ b i ≠ 0 := by
  have key : ∀ (P : ι → ℂ → ℂ → Prop), (∀ s t, P i s t → a i s * b i t = 0) →
      (∀ s t, P i s t) → False := by
    intro P hP hall
    have := CDec.three_le_of_subset h (Finset.erase_subset i J) (fun j hj hjT s t => by
      have hji : j = i := by
        by_contra hne
        exact hjT (Finset.mem_erase.2 ⟨hne, hj⟩)
      subst hji
      exact hP s t (hall s t))
    rw [Finset.card_erase_of_mem hi, hJ] at this
    omega
  refine ⟨fun h0 => key (fun _ _ _ => True) (fun s t _ => by simp [h0]) (fun _ _ => trivial),
    fun h0 => key (fun _ _ _ => True) (fun s t _ => by simp [h0]) (fun _ _ => trivial)⟩

private lemma triDec_erase [DecidableEq ι] {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {w : ι → Fin n → ℂ} (h : IsDecomp α β w) (i0 : ι) :
    TriDec (LinearMap.ker (dual (w i0))).subtype (Finset.univ.erase i0) α β
      (fun i => (dual (w i)).comp (LinearMap.ker (dual (w i0))).subtype) := by
  intro u v m
  have e : tri u v (m : Fin n → ℂ) = ∑ i, α i u * β i v * dual (w i) m := by
    simp only [tri, dual_apply]
    have hb : ∀ b, u b * v b * (m : Fin n → ℂ) b =
        ∑ i, ((α i u * β i v : ℝ) : ℂ) * ((m : Fin n → ℂ) b * w i b) := by
      intro b
      rw [h.toDec u v b, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hb]
    rw [Finset.sum_comm, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, Complex.re_ofReal_mul]
  simp only [Submodule.subtype_apply, LinearMap.comp_apply]
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), LinearMap.mem_ker.1 m.2, mul_zero,
    zero_add]

private lemma cross_zero {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (bs : Fin n) {i0 : ι} (hw : w i0 ≠ 0)
    (hcross : ∀ i, i ≠ i0 → ∀ (s : ℂ) (v : Fin n → ℂ), v bs = 0 →
      α i (Pi.single bs s) * β i v = 0)
    (s : ℂ) (v : Fin n → ℂ) (hv : v bs = 0) : α i0 (Pi.single bs s) * β i0 v = 0 := by
  have e := h (Pi.single bs s) v
  have lhs : (fun b : Fin n => (Pi.single bs s : Fin n → ℂ) b * v b) = 0 := by
    funext b
    by_cases hb : b = bs
    · subst hb; simp [hv]
    · simp [hb]
  rw [lhs, Finset.sum_eq_single i0 (fun i _ hi => by rw [hcross i hi s v hv, zero_smul])
    (fun h' => absurd (Finset.mem_univ i0) h')] at e
  exact (smul_eq_zero.mp e.symm).resolve_right hw

private lemma pure_of_cross {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (bs : Fin n) {i0 : ι} (hw : w i0 ≠ 0)
    (hcross : ∀ i, i ≠ i0 → ∀ (s : ℂ) (v : Fin n → ℂ), v bs = 0 →
      α i (Pi.single bs s) * β i v = 0)
    (ha : (α i0).comp (sgl bs) ≠ 0) : CMulRank.Pure (β i0) bs := by
  obtain ⟨s, hs⟩ : ∃ s, α i0 (Pi.single bs s) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (LinearMap.ext fun s => by rw [comp_sgl_apply, hc s]; rfl)
  intro v hv
  exact (mul_eq_zero.mp (cross_zero h bs hw hcross s v hv)).resolve_left hs

private lemma rel_zero [DecidableEq ι] {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {w : ι → Fin n → ℂ} (h : IsDecomp α β w) (hind : RankOneIndep α β) (P : Finset ι)
    (bs b : Fin n) (hb : b ≠ bs) (hP : ∀ i ∈ P, CMulRank.Pure (α i) bs ∧ CMulRank.Pure (β i) bs)
    (hout : ∀ i ∉ P, ∀ s : ℂ, α i (Pi.single bs s) = 0) : ∀ i ∈ P, w i b = 0 := by
  have key : ∀ (g : ℂ →ₗ[ℝ] ℝ), ∀ i ∈ P, g (w i b) = 0 := by
    intro g
    have hc := hind (fun i => if i ∈ P then g (w i b) else 0) (by
      intro u v
      have e := h.toDec (Pi.single bs (u bs)) (Pi.single bs (v bs)) b
      rw [Pi.single_apply, if_neg hb, zero_mul] at e
      have e2 := congrArg g e.symm
      simp only [← Complex.real_smul, map_sum, map_smul, smul_eq_mul, map_zero] at e2
      refine Eq.trans ?_ e2
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ P
      · rw [if_pos hi, ← pure_apply_eq (hP i hi).1, ← pure_apply_eq (hP i hi).2]
        ring
      · rw [if_neg hi, hout i hi, zero_mul, zero_mul, zero_mul])
    intro i hi
    have := congrFun hc i
    simpa [hi] using this
  intro i hi
  apply Complex.ext
  · simpa using key Complex.reLm i hi
  · simpa using key Complex.imLm i hi

private lemma ne_zero_of_indep [DecidableEq ι] {n : ℕ} {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    (hind : RankOneIndep α β) (i : ι) : α i ≠ 0 ∧ β i ≠ 0 := by
  have key : (∀ u v, α i u * β i v = 0) → False := by
    intro h0
    have := hind (fun j => if j = i then 1 else 0) (by
      intro u v
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, zero_mul])
        (fun h' => absurd (Finset.mem_univ i) h'), if_pos rfl, one_mul, h0])
    have := congrFun this i
    simp at this
  exact ⟨fun h0 => key (fun u v => by simp [h0]), fun h0 => key (fun u v => by simp [h0])⟩

end Helpers

section Cases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lemmaS_B1_good {n : ℕ} {Good : Fin n → Prop}
    (hgood2 : ∃ b b' : Fin n, b ≠ b' ∧ Good b ∧ Good b')
    {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * n + 1) {i0 : ι} (hw : w i0 = 0) :
    KillTCLGood Good α β w := by
  have h' : IsDecomp (fun i : {i // i ≠ i0} => α i.1) (fun i => β i.1) (fun i => w i.1) := by
    intro u v
    rw [h u v, Fintype.sum_eq_add_sum_subtype_ne _ i0, hw, smul_zero, zero_add]
  have hc' : Fintype.card {i // i ≠ i0} = 3 * n := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    omega
  obtain ⟨blk, hblk, hcnt⟩ := pure_of_card_eq h' hc'
  let J : Fin n → Finset ι := fun b =>
    (Finset.univ.filter (fun i => blk i = b)).map (Function.Embedding.subtype _)
  have hJ : ∀ b, PureTriple α β w (J b) b := by
    intro b
    have hcd := cdec_of h b (J b) (by
      intro i hi s t
      by_cases hi0 : i = i0
      · subst hi0; simp [hw]
      · have hb : blk ⟨i, hi0⟩ ≠ b := fun e =>
          hi (Finset.mem_map.2 ⟨⟨i, hi0⟩, by simp [e], rfl⟩)
        rw [pure_single_ne (hblk ⟨i, hi0⟩).2.2.1 (Ne.symm hb) s]
        simp)
    refine ⟨by simp [J, hcnt b], ?_, hcd⟩
    intro i hi
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    have hb : blk i' = b := (Finset.mem_filter.1 hi').2
    obtain ⟨ha, hb', hpa, hpb⟩ := hblk i'
    rw [hb] at hpa hpb
    exact ⟨hpa, hpb, comp_sgl_ne_of_pure hpa ha, comp_sgl_ne_of_pure hpb hb'⟩
  obtain ⟨b, b', hbb, hgb, hgb'⟩ := hgood2
  refine ⟨b, b', J b, J b', hbb, hgb, hgb', ?_, hJ b, hJ b'⟩
  rw [Finset.disjoint_map]
  refine Finset.disjoint_filter.2 fun i _ h1 h2 => hbb (h1.symm.trans h2)

theorem lemmaS_Z1_good {n : ℕ} {Good : Fin n → Prop}
    (hgood3 : ∀ b4 : Fin n, ∃ b b' : Fin n, b ≠ b' ∧ b ≠ b4 ∧ b' ≠ b4 ∧ Good b ∧ Good b')
    {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ} (h : IsDecomp α β w)
    (hcard : Fintype.card ι = 3 * n + 1)
    (hZ1 : ∀ i, ∃ b, w i b ≠ 0 ∧ ∀ b', b' ≠ b → w i b' = 0) :
    KillTCLGood Good α β w := by
  choose blk hblk using hZ1
  let G : Fin n → Finset ι := fun b => Finset.univ.filter (fun i => blk i = b)
  have hG : ∀ i b, w i b ≠ 0 ↔ i ∈ G b := by
    intro i b
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hne => ?_, fun e => e ▸ (hblk i).1⟩
    by_contra hc
    exact hne ((hblk i).2 b (Ne.symm hc))
  have hcd : ∀ b, CDec (G b) (fun i => (α i).comp (sgl b)) (fun i => (β i).comp (sgl b))
      (fun i => w i b) := fun b => cdec_of h b (G b) (fun i hi s t => by
    have : w i b = 0 := by
      by_contra hc
      exact hi ((hG i b).1 hc)
    simp [this])
  have h3 : ∀ b, 3 ≤ (G b).card := fun b => (hcd b).three_le
  have hsum : ∑ b : Fin n, (G b).card = 3 * n + 1 := by
    rw [← hcard, ← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (blk i))).symm
  have hex4 : ∃ b4 : Fin n, 4 ≤ (G b4).card := by
    by_contra hc
    push Not at hc
    have hle : ∑ b : Fin n, (G b).card ≤ ∑ _b : Fin n, 3 :=
      Finset.sum_le_sum fun b _ => by have := hc b; omega
    simp [mul_comm] at hle
    omega
  obtain ⟨b4, hb4⟩ := hex4
  have hrest3 : ∀ b : Fin n, b ≠ b4 → (G b).card = 3 := by
    intro b hb
    have hge : ∀ c ∈ (Finset.univ.erase b4 : Finset (Fin n)), 3 ≤ (G c).card := fun c _ => h3 c
    have hsum_er : ∑ c ∈ Finset.univ.erase b4, (G c).card = 3 * n + 1 - (G b4).card := by
      have := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun c => (G c).card)
        (Finset.mem_univ b4)
      omega
    have hsum_le : ∑ c ∈ Finset.univ.erase b4, (G c).card ≤ ∑ _c ∈ Finset.univ.erase b4, 3 := by
      rw [hsum_er, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b4),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : 1 ≤ n := Fin.pos b4
      omega
    have hsum_ge : ∑ _c ∈ Finset.univ.erase b4, 3 ≤ ∑ c ∈ Finset.univ.erase b4, (G c).card :=
      Finset.sum_le_sum hge
    have hsum_eq : ∑ _c ∈ Finset.univ.erase b4, 3 = ∑ c ∈ Finset.univ.erase b4, (G c).card :=
      le_antisymm hsum_ge hsum_le
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)).symm
  have hT : ∀ b, (G b).card = 3 → PureTriple α β w (G b) b := by
    intro b hb
    have hP := LP h b (G b) hb (fun i => hG i b)
    exact ⟨hb, fun i hi => ⟨(hP i hi).1, (hP i hi).2, (cdec_ne (hcd b) hb hi).1,
      (cdec_ne (hcd b) hb hi).2⟩, hcd b⟩
  have hdisj : ∀ b b', b ≠ b' → Disjoint (G b) (G b') := fun b b' hne =>
    Finset.disjoint_filter.2 fun i _ h1 h2 => hne (h1.symm.trans h2)
  obtain ⟨b, b', hbb, hbne, hb'ne, hgb, hgb'⟩ := hgood3 b4
  exact ⟨b, b', G b, G b', hbb, hgb, hgb', hdisj b b' hbb,
    hT b (hrest3 b hbne), hT b' (hrest3 b' hb'ne)⟩

theorem lemmaS_Zfull {n : ℕ} (hn : 3 ≤ n) {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * n + 1) (hind : RankOneIndep α β)
    {i0 : ι} (hfull : ∀ b, w i0 b ≠ 0) : False := by
  have hS : (Finset.univ.erase i0).card = 3 * n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  have hmemS : ∀ i, i ≠ i0 → i ∈ Finset.univ.erase i0 := fun i hi =>
    Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  obtain ⟨blk, hblk, -⟩ := (LH_gen hn (w i0) hfull (triDec_erase h i0)).2 hS
  have hw0 : w i0 ≠ 0 := fun e => hfull ⟨0, by omega⟩ (by rw [e]; rfl)
  have hne := ne_zero_of_indep hind i0
  have hcβ : ∀ bs, ∀ i, i ≠ i0 → ∀ (s : ℂ) (v : Fin n → ℂ), v bs = 0 →
      α i (Pi.single bs s) * β i v = 0 := by
    intro bs i hi s v hv
    obtain ⟨-, -, hpa, hpb⟩ := hblk i (hmemS i hi)
    by_cases e : blk i = bs
    · rw [← e] at hv; rw [hpb v hv, mul_zero]
    · rw [pure_single_ne hpa (Ne.symm e) s, zero_mul]
  have hcα : ∀ bs, ∀ i, i ≠ i0 → ∀ (s : ℂ) (u : Fin n → ℂ), u bs = 0 →
      β i (Pi.single bs s) * α i u = 0 := by
    intro bs i hi s u hu
    obtain ⟨-, -, hpa, hpb⟩ := hblk i (hmemS i hi)
    by_cases e : blk i = bs
    · rw [← e] at hu; rw [hpa u hu, mul_zero]
    · rw [pure_single_ne hpb (Ne.symm e) s, zero_mul]
  obtain ⟨bstar, hbstar⟩ := exists_comp_sgl_ne hne.1
  have hpβ : CMulRank.Pure (β i0) bstar := pure_of_cross h bstar hw0 (hcβ bstar) hbstar
  have hpα : CMulRank.Pure (α i0) bstar :=
    pure_of_cross (isDecomp_swap h) bstar hw0 (hcα bstar) (comp_sgl_ne_of_pure hpβ hne.2)
  have hex_ne : ∃ b : Fin n, b ≠ bstar := by
    have hne : (Finset.univ.erase bstar : Finset (Fin n)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (Finset.mem_univ bstar), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, (Finset.mem_erase.1 hb).1⟩
  obtain ⟨b, hb⟩ := hex_ne
  have := rel_zero h hind (insert i0 ((Finset.univ.erase i0).filter (fun i => blk i = bstar)))
    bstar b hb (by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hiF
      · exact ⟨hpα, hpβ⟩
      · obtain ⟨hiS, hbi⟩ := Finset.mem_filter.1 hiF
        obtain ⟨-, -, hpa, hpb⟩ := hblk i hiS
        exact ⟨hbi ▸ hpa, hbi ▸ hpb⟩)
    (by
      intro i hi s
      have hi0 : i ≠ i0 := fun e => hi (e ▸ Finset.mem_insert_self _ _)
      have hbi : blk i ≠ bstar := fun e =>
        hi (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hmemS i hi0, e⟩))
      exact pure_single_ne (hblk i (hmemS i hi0)).2.2.1 (Ne.symm hbi) s)
    i0 (Finset.mem_insert_self _ _)
  exact hfull b this

/-- **Z_mid extraction**: if `w i0 c = 0` and `w i0` is nonzero on two distinct coordinates `a ≠ b`
both `≠ c`, then there is a `PureTriple` `J` at `c` that completely decouples from all other
units and all other coordinates:
1. Every `i ∉ J` (including `i0`) satisfies `(α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0`.
2. Every `i ∈ J` satisfies `w i b' = 0` for all `b' ≠ c`. -/
theorem lemmaS_Zmid_extract {n : ℕ} (hn : 3 ≤ n) {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {w : ι → Fin n → ℂ} (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * n + 1)
    (hind : RankOneIndep α β) {i0 : ι} {c a b : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hc : w i0 c = 0) (ha : w i0 a ≠ 0) (hb : w i0 b ≠ 0) :
    ∃ J : Finset ι, PureTriple α β w J c ∧
      (∀ i, i ∉ J → (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0) ∧
      (∀ i ∈ J, ∀ b', b' ≠ c → w i b' = 0) := by
  have hS : (Finset.univ.erase i0).card = 3 * n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    omega
  have hmemS : ∀ i, i ≠ i0 → i ∈ Finset.univ.erase i0 := fun i hi =>
    Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  obtain ⟨J, hJS, hJc, hJp, hK⟩ :=
    (Z2split_gen hn (w i0) c a b hab hac hbc ha hb (triDec_erase h i0)).2 hS
  have hi0J : i0 ∉ J := fun hi => (Finset.mem_erase.1 (hJS hi)).1 rfl
  have hcd : CDec J (fun i => (α i).comp (sgl c)) (fun i => (β i).comp (sgl c))
      (fun i => w i c) := cdec_of h c J (by
    intro i hi s t
    by_cases hi0 : i = i0
    · subst hi0; simp [hc]
    · rw [single_zero_of_comp (hK i (hmemS i hi0) hi).1 s]; simp)
  have hw0 : w i0 ≠ 0 := fun e => ha (by rw [e]; rfl)
  have hne0 := ne_zero_of_indep hind i0
  have hcβ : ∀ i, i ≠ i0 → ∀ (s : ℂ) (v : Fin n → ℂ), v c = 0 →
      α i (Pi.single c s) * β i v = 0 := by
    intro i hi s v hv
    by_cases hiJ : i ∈ J
    · rw [(hJp i hiJ).2.1 v hv, mul_zero]
    · rw [single_zero_of_comp (hK i (hmemS i hi) hiJ).1 s, zero_mul]
  have hcα : ∀ i, i ≠ i0 → ∀ (s : ℂ) (u : Fin n → ℂ), u c = 0 →
      β i (Pi.single c s) * α i u = 0 := by
    intro i hi s u hu
    by_cases hiJ : i ∈ J
    · rw [(hJp i hiJ).1 u hu, mul_zero]
    · rw [single_zero_of_comp (hK i (hmemS i hi) hiJ).2 s, zero_mul]
  have hnotboth : ¬ ((α i0).comp (sgl c) ≠ 0 ∧ (β i0).comp (sgl c) ≠ 0) := by
    rintro ⟨hα0, hβ0⟩
    have hpβ : CMulRank.Pure (β i0) c := pure_of_cross h c hw0 hcβ hα0
    have hpα : CMulRank.Pure (α i0) c := pure_of_cross (isDecomp_swap h) c hw0 hcα hβ0
    have := rel_zero h hind (insert i0 J) c a hac (by
        intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hiJ
        · exact ⟨hpα, hpβ⟩
        · exact ⟨(hJp i hiJ).1, (hJp i hiJ).2.1⟩)
      (by
        intro i hi s
        have hi0 : i ≠ i0 := fun e => hi (e ▸ Finset.mem_insert_self _ _)
        have hiJ : i ∉ J := fun h' => hi (Finset.mem_insert_of_mem h')
        exact single_zero_of_comp (hK i (hmemS i hi0) hiJ).1 s)
      i0 (Finset.mem_insert_self _ _)
    exact ha this
  have hαi0 : (α i0).comp (sgl c) = 0 := by
    by_contra hα0
    have hβ0 : (β i0).comp (sgl c) = 0 := by
      by_contra hβne; exact hnotboth ⟨hα0, hβne⟩
    have hpβ : CMulRank.Pure (β i0) c := pure_of_cross h c hw0 hcβ hα0
    exact comp_sgl_ne_of_pure hpβ hne0.2 hβ0
  have hβi0 : (β i0).comp (sgl c) = 0 := by
    by_contra hβ0
    have hpα : CMulRank.Pure (α i0) c := pure_of_cross (isDecomp_swap h) c hw0 hcα hβ0
    exact comp_sgl_ne_of_pure hpα hne0.1 hαi0
  have hblind : ∀ i, i ∉ J → (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0 := by
    intro i hi
    by_cases hi0 : i = i0
    · subst hi0; exact ⟨hαi0, hβi0⟩
    · exact hK i (hmemS i hi0) hi
  have hJw : ∀ i ∈ J, ∀ b', b' ≠ c → w i b' = 0 := fun i hi b' hb' =>
    rel_zero h hind J c b' hb' (fun j hj => ⟨(hJp j hj).1, (hJp j hj).2.1⟩)
      (fun j hj s => single_zero_of_comp (hblind j hj).1 s) i hi
  exact ⟨J, ⟨hJc, hJp, hcd⟩, hblind, hJw⟩

/-- **All-good general-n Lemma S** (`3 ≤ n`, every coordinate allowed). -/
theorem lemmaS_allGood {n : ℕ} (hn : 3 ≤ n) {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ}
    {w : ι → Fin n → ℂ} (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * n + 1)
    (hind : RankOneIndep α β) :
    KillTCLGood (fun _ => True) α β w ∨ KillISOGood (fun _ => True) α β w := by
  by_cases hB1 : ∃ i0, w i0 = 0
  · obtain ⟨i0, hi0⟩ := hB1
    refine Or.inl (lemmaS_B1_good ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, trivial, trivial⟩
      h hcard hi0)
  push Not at hB1
  by_cases hZf : ∃ i0, ∀ b, w i0 b ≠ 0
  · obtain ⟨i0, hi0⟩ := hZf
    exact (lemmaS_Zfull hn h hcard hind hi0).elim
  push Not at hZf
  by_cases hZm : ∃ i0, ∃ a b : Fin n, a ≠ b ∧ w i0 a ≠ 0 ∧ w i0 b ≠ 0
  · obtain ⟨i0, a, b, hab, ha, hb⟩ := hZm
    obtain ⟨c, hc⟩ := hZf i0
    have hac : a ≠ c := fun e => ha (e ▸ hc)
    have hbc : b ≠ c := fun e => hb (e ▸ hc)
    obtain ⟨J, hJpt, hblind, -⟩ := lemmaS_Zmid_extract hn h hcard hind hab hac hbc hc ha hb
    refine Or.inr ⟨c, J, trivial, hJpt, fun i hα _ => ?_⟩
    by_contra hiJ
    exact hα (hblind i hiJ).1
  push Not at hZm
  have hgood3 : ∀ b4 : Fin n, ∃ b b' : Fin n, b ≠ b' ∧ b ≠ b4 ∧ b' ≠ b4 ∧ True ∧ True := by
    intro b4
    have hc : 1 < (Finset.univ.erase b4 : Finset (Fin n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b4), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp hc
    exact ⟨b, b', hbb, (Finset.mem_erase.1 hb).1, (Finset.mem_erase.1 hb').1, trivial, trivial⟩
  refine Or.inl (lemmaS_Z1_good hgood3 h hcard fun i => ?_)
  obtain ⟨b, hb⟩ : ∃ b, w i b ≠ 0 := by
    by_contra hc; push Not at hc; exact hB1 i (funext hc)
  refine ⟨b, hb, fun b' hb' => ?_⟩
  by_contra hb'0
  exact hb (hZm i b' b hb' hb'0)

/-! ### Peeling off a single bad coordinate `c : Fin (m + 1)` via `Fin.insertNth c 0` -/

private noncomputable def embedSA {m : ℕ} (c : Fin (m + 1)) :
    (Fin m → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) where
  toFun u := c.insertNth (0 : ℂ) u
  map_add' u v := by
    funext d
    refine c.succAboveCases ?_ ?_ d
    · simp
    · intro k; simp
  map_smul' r u := by
    funext d
    refine c.succAboveCases ?_ ?_ d
    · simp
    · intro k; simp

private def projSA {m : ℕ} (c : Fin (m + 1)) (u : Fin (m + 1) → ℂ) : Fin m → ℂ :=
  fun k => u (c.succAbove k)

private lemma embedSA_single {m : ℕ} (c : Fin (m + 1)) (k : Fin m) (s : ℂ) :
    embedSA c (Pi.single k s) = Pi.single (c.succAbove k) s := by
  funext d
  refine c.succAboveCases ?_ ?_ d
  · simp [embedSA, Fin.succAbove_ne]
  · intro j
    simp only [embedSA, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_succAbove]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne (fun e => hjk (c.succAbove_right_injective e))]

private lemma embedSA_comp_sgl {m : ℕ} (c : Fin (m + 1)) (f : (Fin (m + 1) → ℂ) →ₗ[ℝ] ℝ)
    (k : Fin m) : (f.comp (embedSA c)).comp (sgl k) = f.comp (sgl (c.succAbove k)) := by
  ext s
  simp [embedSA_single]

private lemma apply_embedSA_projSA {m : ℕ} (c : Fin (m + 1)) (f : (Fin (m + 1) → ℂ) →ₗ[ℝ] ℝ)
    (hf : f.comp (sgl c) = 0) (u : Fin (m + 1) → ℂ) : f (embedSA c (projSA c u)) = f u := by
  have hdiff : u - embedSA c (projSA c u) = Pi.single c (u c) := by
    funext d
    refine c.succAboveCases ?_ ?_ d
    · simp [embedSA]
    · intro k; simp [embedSA, projSA, Fin.succAbove_ne]
  have h0 : f (u - embedSA c (projSA c u)) = 0 := by
    rw [hdiff]; exact single_zero_of_comp hf (u c)
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

private lemma peel_bad {m : ℕ} (hm : 3 ≤ m) {Good : Fin (m + 1) → Prop} {c : Fin (m + 1)}
    (hgood_ne : ∀ b : Fin (m + 1), b ≠ c → Good b)
    {α β : ι → (Fin (m + 1) → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin (m + 1) → ℂ}
    (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * (m + 1) + 1) (hind : RankOneIndep α β)
    {J : Finset ι} (hJpt : PureTriple α β w J c)
    (hblind : ∀ i, i ∉ J → (α i).comp (sgl c) = 0 ∧ (β i).comp (sgl c) = 0)
    (hJw : ∀ i ∈ J, ∀ b', b' ≠ c → w i b' = 0) :
    KillTCLGood Good α β w ∨ KillISOGood Good α β w := by
  let ι' := {i : ι // i ∉ J}
  let α' : ι' → (Fin m → ℂ) →ₗ[ℝ] ℝ := fun i => (α i.1).comp (embedSA c)
  let β' : ι' → (Fin m → ℂ) →ₗ[ℝ] ℝ := fun i => (β i.1).comp (embedSA c)
  let w' : ι' → Fin m → ℂ := fun i k => w i.1 (c.succAbove k)
  have hcard' : Fintype.card ι' = 3 * m + 1 := by
    have h1 : Fintype.card ι' = Fintype.card ι - J.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [h1, hcard, hJpt.1]
    omega
  have hdec' : IsDecomp α' β' w' := by
    intro u' v'
    funext k
    have he := congrFun (h (embedSA c u') (embedSA c v')) (c.succAbove k)
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul] at he ⊢
    have hleft : (embedSA c u' (c.succAbove k)) * (embedSA c v' (c.succAbove k)) = u' k * v' k := by
      simp [embedSA]
    rw [← hleft, he]
    have hsub : ∑ i ∈ Finset.univ.filter (fun i => i ∉ J),
        ((α i (embedSA c u') * β i (embedSA c v') : ℝ) : ℂ) * w i (c.succAbove k) =
        ∑ i : ι', ((α' i u' * β' i v' : ℝ) : ℂ) * w' i k := by
      rw [Finset.sum_subtype (Finset.univ.filter (fun i => i ∉ J)) (p := fun i => i ∉ J)
        (fun _ => by simp)]
      rfl
    rw [← hsub]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hiJ : i ∈ J := by simpa using hi
    rw [hJw i hiJ (c.succAbove k) (c.succAbove_ne k), mul_zero]
  have hind' : RankOneIndep α' β' := by
    intro d hd
    have hd0 := hind (fun i => if hi : i ∉ J then d ⟨i, hi⟩ else 0) (by
      intro u v
      have h0 := hd (projSA c u) (projSA c v)
      have h1 : ∑ i : ι', d i * (α' i (projSA c u) * β' i (projSA c v)) =
          ∑ i : ι, (if hi : i ∉ J then d ⟨i, hi⟩ else 0) * (α i u * β i v) := by
        have hsub' : ∑ i ∈ Finset.univ.filter (fun i => i ∉ J),
            (if hi : i ∉ J then d ⟨i, hi⟩ else 0) * (α i u * β i v) =
            ∑ i : ι', d i * (α' i (projSA c u) * β' i (projSA c v)) := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun i => i ∉ J)) (p := fun i => i ∉ J)
            (fun _ => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos i.2]
          dsimp only [α', β', LinearMap.comp_apply]
          rw [apply_embedSA_projSA c (α i.1) (hblind i.1 i.2).1 u,
              apply_embedSA_projSA c (β i.1) (hblind i.1 i.2).2 v]
        rw [← hsub', Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∉ J
        · rw [if_pos hi]
        · rw [if_neg hi, dif_neg hi, zero_mul]
      rw [← h1, h0])
    funext i
    have := congrFun hd0 i.1
    simpa [i.2] using this
  -- Helper: lift a PureTriple on ι' at k : Fin m to a PureTriple on ι at c.succAbove k.
  have liftPT : ∀ (k : Fin m) (K : Finset ι'), PureTriple α' β' w' K k →
      PureTriple α β w (K.map (Function.Embedding.subtype _)) (c.succAbove k) := by
    intro k K ⟨hK3, hKp, hKC⟩
    refine ⟨by rw [Finset.card_map, hK3], ?_, ?_⟩
    · intro i hi
      obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨hpα', hpβ', hα', hβ'⟩ := hKp i' hi'
      rw [embedSA_comp_sgl c (α i'.1) k] at hα'
      rw [embedSA_comp_sgl c (β i'.1) k] at hβ'
      refine ⟨?_, ?_, hα', hβ'⟩
      · intro u hu
        dsimp only [Function.Embedding.coe_subtype]
        rw [← apply_embedSA_projSA c (α i'.1) (hblind i'.1 i'.2).1 u]
        exact hpα' (projSA c u) hu
      · intro v hv
        dsimp only [Function.Embedding.coe_subtype]
        rw [← apply_embedSA_projSA c (β i'.1) (hblind i'.1 i'.2).2 v]
        exact hpβ' (projSA c v) hv
    · intro s t
      have e := hKC s t
      rw [Finset.sum_map]
      simpa only [Function.Embedding.coe_subtype, α', β', w', embedSA_comp_sgl] using e
  rcases lemmaS_allGood hm hdec' hcard' hind' with
    ⟨k1, k2, K1, K2, hk12, -, -, hdisj, hPT1, hPT2⟩ | ⟨k, K, -, hPT, hact⟩
  · left
    refine ⟨c.succAbove k1, c.succAbove k2, K1.map (Function.Embedding.subtype _),
      K2.map (Function.Embedding.subtype _), fun e => hk12 (c.succAbove_right_injective e),
      hgood_ne _ (c.succAbove_ne k1), hgood_ne _ (c.succAbove_ne k2),
      (Finset.disjoint_map _).2 hdisj, liftPT k1 K1 hPT1, liftPT k2 K2 hPT2⟩
  · right
    refine ⟨c.succAbove k, K.map (Function.Embedding.subtype _), hgood_ne _ (c.succAbove_ne k),
      liftPT k K hPT, fun i hα hβ => ?_⟩
    by_cases hiJ : i ∈ J
    · exfalso
      exact hα (pure_comp_sgl_eq_zero' (hJpt.2.1 i hiJ).1 (c.succAbove_ne k))
    · have hα' : (α' ⟨i, hiJ⟩).comp (sgl k) ≠ 0 := by rwa [embedSA_comp_sgl]
      have hβ' : (β' ⟨i, hiJ⟩).comp (sgl k) ≠ 0 := by rwa [embedSA_comp_sgl]
      exact Finset.mem_map.2 ⟨⟨i, hiJ⟩, hact ⟨i, hiJ⟩ hα' hβ', rfl⟩

/-- **General-n Lemma S with at most one excluded coordinate**: for `3 ≤ n` and `Good : Fin n → Prop`
such that at most one coordinate fails `Good` (and when one fails, `4 ≤ n`), any `(3n + 1)`-term
`RankOneIndep` `IsDecomp` on `Fin n` yields `KillTCLGood Good` or `KillISOGood Good`. -/
theorem lemmaS_good {n : ℕ} (hn : 3 ≤ n) {Good : Fin n → Prop}
    (huniq : ∀ b₁ b₂ : Fin n, ¬ Good b₁ → ¬ Good b₂ → b₁ = b₂)
    (hbad4 : (∃ b : Fin n, ¬ Good b) → 4 ≤ n)
    {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (hcard : Fintype.card ι = 3 * n + 1) (hind : RankOneIndep α β) :
    KillTCLGood Good α β w ∨ KillISOGood Good α β w := by
  by_cases hall : ∀ b : Fin n, Good b
  · rcases lemmaS_allGood hn h hcard hind with
      ⟨b, b', J, J', hbb, -, -, hdisj, h1, h2⟩ | ⟨c, J, -, hPT, hact⟩
    · exact Or.inl ⟨b, b', J, J', hbb, hall b, hall b', hdisj, h1, h2⟩
    · exact Or.inr ⟨c, J, hall c, hPT, hact⟩
  · push Not at hall
    obtain ⟨cbad, hcbad⟩ := hall
    have hn4 : 4 ≤ n := hbad4 ⟨cbad, hcbad⟩
    have hgood_ne : ∀ b : Fin n, b ≠ cbad → Good b := fun b hb => by
      by_contra hnb; exact hb (huniq b cbad hnb hcbad)
    -- At least 2 good coordinates exist (n - 1 ≥ 3 ≥ 2), and for any b4, at least 2 good ≠ b4 exist.
    have hgood3 : ∀ b4 : Fin n, ∃ b b' : Fin n, b ≠ b' ∧ b ≠ b4 ∧ b' ≠ b4 ∧ Good b ∧ Good b' := by
      intro b4
      set S : Finset (Fin n) := (Finset.univ.erase b4).erase cbad
      have hSc : 1 < S.card := by
        have h1 : (Finset.univ.erase b4 : Finset (Fin n)).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b4), Finset.card_univ, Fintype.card_fin]
        have h2 : (Finset.univ.erase b4 : Finset (Fin n)).card - 1 ≤ S.card :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp hSc
      have hbc : b ≠ cbad := (Finset.mem_erase.1 hb).1
      have hbb4 : b ≠ b4 := (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1
      have hb'c : b' ≠ cbad := (Finset.mem_erase.1 hb').1
      have hb'b4 : b' ≠ b4 := (Finset.mem_erase.1 (Finset.mem_erase.1 hb').2).1
      exact ⟨b, b', hbb, hbb4, hb'b4, hgood_ne b hbc, hgood_ne b' hb'c⟩
    have hgood2 : ∃ b b' : Fin n, b ≠ b' ∧ Good b ∧ Good b' := by
      obtain ⟨b, b', hbb, -, -, hgb, hgb'⟩ := hgood3 cbad
      exact ⟨b, b', hbb, hgb, hgb'⟩
    by_cases hB1 : ∃ i0, w i0 = 0
    · obtain ⟨i0, hi0⟩ := hB1
      exact Or.inl (lemmaS_B1_good hgood2 h hcard hi0)
    push Not at hB1
    by_cases hZf : ∃ i0, ∀ b, w i0 b ≠ 0
    · obtain ⟨i0, hi0⟩ := hZf
      exact (lemmaS_Zfull hn h hcard hind hi0).elim
    push Not at hZf
    by_cases hZm : ∃ i0, ∃ a b : Fin n, a ≠ b ∧ w i0 a ≠ 0 ∧ w i0 b ≠ 0
    · obtain ⟨i0, a, b, hab, ha, hb⟩ := hZm
      by_cases hgood0 : ∃ c : Fin n, w i0 c = 0 ∧ Good c
      · obtain ⟨c, hc, hgc⟩ := hgood0
        have hac : a ≠ c := fun e => ha (e ▸ hc)
        have hbc : b ≠ c := fun e => hb (e ▸ hc)
        obtain ⟨J, hJpt, hblind, -⟩ := lemmaS_Zmid_extract hn h hcard hind hab hac hbc hc ha hb
        refine Or.inr ⟨c, J, hgc, hJpt, fun i hα _ => ?_⟩
        by_contra hiJ
        exact hα (hblind i hiJ).1
      · -- The only zero coordinate of `w i0` is `cbad`! Peel `cbad` via `Fin.succAbove`.
        obtain ⟨c, hc⟩ := hZf i0
        have hceq : c = cbad := by
          by_contra hne
          exact hgood0 ⟨c, hc, hgood_ne c hne⟩
        subst hceq
        have hac : a ≠ c := fun e => ha (e ▸ hc)
        have hbc : b ≠ c := fun e => hb (e ▸ hc)
        obtain ⟨J, hJpt, hblind, hJw⟩ := lemmaS_Zmid_extract hn h hcard hind hab hac hbc hc ha hb
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact peel_bad (m := m) (by omega) hgood_ne h hcard hind hJpt hblind hJw
    push Not at hZm
    refine Or.inl (lemmaS_Z1_good hgood3 h hcard fun i => ?_)
    obtain ⟨b, hb⟩ : ∃ b, w i b ≠ 0 := by
      by_contra hc; push Not at hc; exact hB1 i (funext hc)
    refine ⟨b, hb, fun b' hb' => ?_⟩
    by_contra hb'0
    exact hb (hZm i b' b hb' hb'0)

end Cases

end MAIS.O62.LemmaSGen

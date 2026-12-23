/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.CMulRank`.
Changes (modified by Seinari): namespace `Philos.MAIS` renamed to `MAIS`.
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# The real rank of `ℂⁿ` multiplication, and its minimal decompositions

Statements fixed by the interface stub of 2026-10-12; proofs complete.
Blueprint: `docs/working/plan-o62-lower-bound-lean.md`, Module 1.

## Proof structure

The helpers work over an arbitrary finite block type `κ` and a `Finset` of terms, so that
dropping terms is `Finset.erase`/`Finset.filter` and dropping a block is the subtype
`{b // b ≠ c}`.

* `CDec.three_le` — base case: complex multiplication has real rank `≥ 3`.
* `Dec.restrict` — restriction to the blocks `≠ c` along extensions that only move coordinate `c`.
* `two_kill` — such an extension landing in the kernel of two given functionals
  (two rank-one projections, in place of the blueprint's Cramer's rule).
* `lemmaQ` — Lemma Q: a mixed term costs four terms on restriction, `|S| ≥ 3(n-1) + 4`.
* `gen` — `|S| ≥ 3n` by induction on `n`.
* `card_ge`, `pure_of_card_eq` — the interface.
-/
import Mathlib

namespace MAIS.O62.CMulRank

section Helpers

universe u

open Complex

/-! ### Real functionals on `ℂ` -/

/-- A real-linear functional on `ℂ` is determined by its values at `1` and `I`. -/
lemma fnl_apply (f : ℂ →ₗ[ℝ] ℝ) (s : ℂ) : f s = s.re * f 1 + s.im * f I := by
  conv_lhs => rw [← Complex.re_add_im s]
  rw [show (s.re : ℂ) + s.im * I = s.re • (1:ℂ) + s.im • I by simp [Complex.real_smul]]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The kernel vector `f(I) − f(1)·I` of a real functional on `ℂ`. -/
noncomputable def kerv (f : ℂ →ₗ[ℝ] ℝ) : ℂ := (f I : ℂ) - (f 1 : ℂ) * I

lemma kerv_re (f : ℂ →ₗ[ℝ] ℝ) : (kerv f).re = f I := by simp [kerv]
lemma kerv_im (f : ℂ →ₗ[ℝ] ℝ) : (kerv f).im = - f 1 := by simp [kerv]

/-- The `2 × 2` determinant of two real functionals on `ℂ`. -/
noncomputable def det (f g : ℂ →ₗ[ℝ] ℝ) : ℝ := f 1 * g I - f I * g 1

lemma apply_kerv (f g : ℂ →ₗ[ℝ] ℝ) : g (kerv f) = - det f g := by
  rw [fnl_apply, kerv_re, kerv_im, det]; ring

lemma kerv_self (f : ℂ →ₗ[ℝ] ℝ) : f (kerv f) = 0 := by
  rw [apply_kerv, det]; ring

lemma fnl_eq_zero {f : ℂ →ₗ[ℝ] ℝ} (h1 : f 1 = 0) (hI : f I = 0) : f = 0 := by
  ext s; rw [fnl_apply, h1, hI]; simp

lemma kerv_ne_zero {f : ℂ →ₗ[ℝ] ℝ} (hf : f ≠ 0) : kerv f ≠ 0 := by
  intro h
  apply hf
  apply fnl_eq_zero
  · have := congrArg Complex.im h; rw [kerv_im] at this; simpa using this
  · have := congrArg Complex.re h; rw [kerv_re] at this; simpa using this

lemma ne_zero_of_det_left {f g : ℂ →ₗ[ℝ] ℝ} (h : det f g ≠ 0) : f ≠ 0 := by
  rintro rfl; simp [det] at h

lemma ne_zero_of_det_right {f g : ℂ →ₗ[ℝ] ℝ} (h : det f g ≠ 0) : g ≠ 0 := by
  rintro rfl; simp [det] at h

lemma det_self (f : ℂ →ₗ[ℝ] ℝ) : det f f = 0 := by simp [det]; ring

/-- If `k, l` are independent and `m ≠ 0`, then `m` is independent of `k` or of `l`. -/
lemma det_third {k l m : ℂ →ₗ[ℝ] ℝ} (hkl : det k l ≠ 0) (hm : m ≠ 0) :
    det m l ≠ 0 ∨ det m k ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [det] at h1 h2 hkl
  apply hm
  apply fnl_eq_zero
  · have : m 1 * (k 1 * l I - k I * l 1) = 0 := by linear_combination k 1 * h1 - l 1 * h2
    exact (mul_eq_zero.mp this).resolve_right hkl
  · have : m I * (k 1 * l I - k I * l 1) = 0 := by linear_combination k I * h1 - l I * h2
    exact (mul_eq_zero.mp this).resolve_right hkl

lemma exists_ker (f : ℂ →ₗ[ℝ] ℝ) : ∃ s : ℂ, s ≠ 0 ∧ f s = 0 := by
  by_cases h : f = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  · exact ⟨kerv f, kerv_ne_zero h, kerv_self f⟩

lemma exists_ne_zero {f : ℂ →ₗ[ℝ] ℝ} (hf : f ≠ 0) : ∃ s : ℂ, f s ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (LinearMap.ext h)

/-- `ℂ` is not contained in a real line. -/
lemma not_line (z : ℂ) : ¬ ∀ x : ℂ, ∃ r : ℝ, x = r * z := by
  intro h
  obtain ⟨r, hr⟩ := h 1
  obtain ⟨r', hr'⟩ := h I
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hz : z = ((r⁻¹ : ℝ) : ℂ) := by
    rw [eq_inv_of_mul_eq_one_right hr.symm]; push_cast; rfl
  rw [hz] at hr'
  have := congrArg Complex.im hr'
  simp at this

variable {ι : Type u}

/-- The core of the base case: a map `t ↦ s₀ t` with `s₀ ≠ 0` is onto `ℂ`, so it cannot factor
through at most one real direction. -/
lemma two_le_of_mul {s₀ : ℂ} (hs : s₀ ≠ 0) (T : Finset ι) (f : ι → ℂ → ℝ) (z : ι → ℂ)
    (h : ∀ t, s₀ * t = ∑ i ∈ T, (f i t : ℂ) * z i) : 2 ≤ T.card := by
  by_contra hT
  push Not at hT
  rcases Nat.lt_succ_iff.mp hT |>.lt_or_eq with h0 | h1
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have := h 1
    rw [hT0] at this
    simp [hs] at this
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    apply not_line (z i)
    intro x
    refine ⟨f i (x / s₀), ?_⟩
    have := h (x / s₀)
    rw [Finset.sum_singleton, mul_div_cancel₀ _ hs] at this
    exact this

/-- A real bilinear decomposition of complex multiplication over the terms `S`. -/
def CDec (S : Finset ι) (a b : ι → ℂ →ₗ[ℝ] ℝ) (z : ι → ℂ) : Prop :=
  ∀ s t : ℂ, s * t = ∑ i ∈ S, ((a i s * b i t : ℝ) : ℂ) * z i

/-- **Base case.** Complex multiplication has real rank at least 3. -/
lemma CDec.three_le {S : Finset ι} {a b : ι → ℂ →ₗ[ℝ] ℝ} {z : ι → ℂ} (h : CDec S a b z) :
    3 ≤ S.card := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨i₁, hi₁⟩
  · have := h 1 1; simp [hS] at this
  obtain ⟨s, hs0, hs⟩ := exists_ker (a i₁)
  have key : ∀ t, s * t = ∑ i ∈ S.erase i₁, ((a i s * b i t : ℝ) : ℂ) * z i := by
    intro t
    rw [h s t, ← Finset.add_sum_erase S _ hi₁, hs]
    simp
  have := two_le_of_mul hs0 (S.erase i₁) (fun i t => a i s * b i t) z key
  rw [Finset.card_erase_of_mem hi₁] at this
  omega

/-- Base case, restricted to a subset of the terms outside which every term vanishes. -/
lemma CDec.three_le_of_subset {S T : Finset ι} {a b : ι → ℂ →ₗ[ℝ] ℝ} {z : ι → ℂ}
    (h : CDec S a b z) (hTS : T ⊆ S) (hv : ∀ i ∈ S, i ∉ T → ∀ s t, a i s * b i t = 0) :
    3 ≤ T.card := by
  apply CDec.three_le (a := a) (b := b) (z := z)
  intro s t
  rw [h s t]
  symm
  apply Finset.sum_subset hTS
  intro i hi hiT
  simp [hv i hi hiT s t]

/-! ### Decompositions over a general finite block type -/

section Blocks

variable {κ : Type}

/-- Coordinatewise form of a decomposition over the terms `S`, for a general block type `κ`. -/
def Dec (S : Finset ι) (α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ) (w : ι → κ → ℂ) : Prop :=
  ∀ (u v : κ → ℂ) (b : κ), u b * v b = ∑ i ∈ S, ((α i u * β i v : ℝ) : ℂ) * w i b

lemma Dec.swap {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ} (h : Dec S α β w) :
    Dec S β α w := by
  intro u v b
  rw [mul_comm, h v u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (α i v)]

lemma Dec.mono {S T : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ} (h : Dec S α β w)
    (hTS : T ⊆ S) (hv : ∀ i ∈ S, i ∉ T → ∀ u v, α i u * β i v = 0) : Dec T α β w := by
  intro u v b
  rw [h u v b]
  symm
  apply Finset.sum_subset hTS
  intro i hi hiT
  simp [hv i hi hiT u v]

/-- `Pi.single c` as a real-linear map. -/
noncomputable abbrev sgl [DecidableEq κ] (c : κ) : ℂ →ₗ[ℝ] (κ → ℂ) := LinearMap.single ℝ (fun _ : κ => ℂ) c

/-- Restricting a decomposition to the single coordinate `c` gives a decomposition of `ℂ`
multiplication. -/
lemma Dec.toCDec [DecidableEq κ] {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ} (h : Dec S α β w)
    (c : κ) : CDec S (fun i => (α i).comp (sgl c)) (fun i => (β i).comp (sgl c)) (fun i => w i c) := by
  intro s t
  have := h (Pi.single c s) (Pi.single c t) c
  simpa using this

/-- Extension by zero at the coordinate `c`. -/
noncomputable def ext0 [DecidableEq κ] (c : κ) : ({b // b ≠ c} → ℂ) →ₗ[ℝ] (κ → ℂ) where
  toFun u' b := if h : b = c then 0 else u' ⟨b, h⟩
  map_add' u v := by funext b; by_cases h : b = c <;> simp [h]
  map_smul' r u := by funext b; by_cases h : b = c <;> simp [h]

lemma ext0_apply_ne [DecidableEq κ] (c : κ) (u' : {b // b ≠ c} → ℂ) (b : {b // b ≠ c}) : ext0 c u' b.1 = u' b := by
  simp [ext0, b.2]

lemma ext0_apply_self [DecidableEq κ] (c : κ) (u' : {b // b ≠ c} → ℂ) : ext0 c u' c = 0 := by
  simp [ext0]

/-- The projection `u ↦ u − (f u / f x) x` onto `ker f` along `x`. -/
noncomputable def kill (f : (κ → ℂ) →ₗ[ℝ] ℝ) (x : κ → ℂ) : (κ → ℂ) →ₗ[ℝ] (κ → ℂ) :=
  LinearMap.id - ((f x)⁻¹ • f).smulRight x

lemma kill_apply (f : (κ → ℂ) →ₗ[ℝ] ℝ) (x u : κ → ℂ) :
    kill f x u = u - ((f x)⁻¹ * f u) • x := by
  simp [kill]

lemma kill_self {f : (κ → ℂ) →ₗ[ℝ] ℝ} {x : κ → ℂ} (hx : f x ≠ 0) (u : κ → ℂ) :
    f (kill f x u) = 0 := by
  rw [kill_apply, map_sub, map_smul, smul_eq_mul]
  field_simp
  ring

lemma kill_other (f g : (κ → ℂ) →ₗ[ℝ] ℝ) {x : κ → ℂ} (hg : g x = 0) (u : κ → ℂ) :
    g (kill f x u) = g u := by
  simp [kill_apply, hg]

lemma kill_apply_ne (f : (κ → ℂ) →ₗ[ℝ] ℝ) {x : κ → ℂ} {b : κ} (hx : x b = 0) (u : κ → ℂ) :
    kill f x u b = u b := by
  simp [kill_apply, hx]

/-- An extension of `{b // b ≠ c} → ℂ` into `κ → ℂ`, changing only coordinate `c`, that lands in
`ker f ∩ ker g`. -/
lemma two_kill [DecidableEq κ] (c : κ) (f g : (κ → ℂ) →ₗ[ℝ] ℝ) (x y : κ → ℂ) (hx : f x ≠ 0) (hfy : f y = 0)
    (hy : g y ≠ 0) (hxc : ∀ b, b ≠ c → x b = 0) (hyc : ∀ b, b ≠ c → y b = 0) :
    ∃ E : ({b // b ≠ c} → ℂ) →ₗ[ℝ] (κ → ℂ),
      (∀ u' (b : {b // b ≠ c}), E u' b.1 = u' b) ∧ ∀ u', f (E u') = 0 ∧ g (E u') = 0 := by
  refine ⟨(kill g y).comp ((kill f x).comp (ext0 c)), ?_, ?_⟩
  · intro u' b
    simp only [LinearMap.comp_apply]
    rw [kill_apply_ne _ (hyc _ b.2), kill_apply_ne _ (hxc _ b.2), ext0_apply_ne]
  · intro u'
    simp only [LinearMap.comp_apply]
    exact ⟨by rw [kill_other _ _ hfy, kill_self hx], kill_self hy _⟩

/-- **Restriction.** Restrict a decomposition to the coordinates `≠ c` along extensions `E`, `F`;
the terms outside `T` are assumed to vanish there. -/
lemma Dec.restrict {S T : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ}
    (h : Dec S α β w) (c : κ) (E F : ({b // b ≠ c} → ℂ) →ₗ[ℝ] (κ → ℂ))
    (hE : ∀ u' (b : {b // b ≠ c}), E u' b.1 = u' b) (hF : ∀ v' (b : {b // b ≠ c}), F v' b.1 = v' b)
    (hTS : T ⊆ S) (hv : ∀ i ∈ S, i ∉ T → ∀ u' v', α i (E u') * β i (F v') = 0) :
    Dec T (fun i => (α i).comp E) (fun i => (β i).comp F) (fun i b => w i b.1) := by
  intro u' v' b
  rw [← hE u' b, ← hF v' b, h (E u') (F v') b.1]
  simp only [LinearMap.comp_apply]
  symm
  apply Finset.sum_subset hTS
  intro i hi hiT
  simp [hv i hi hiT u' v']

lemma Dec.toCDec' {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ} (h : Dec S α β w)
    (c : κ) (E F : ℂ →ₗ[ℝ] (κ → ℂ)) (hE : ∀ s, E s c = s) (hF : ∀ t, F t c = t) :
    CDec S (fun i => (α i).comp E) (fun i => (β i).comp F) (fun i => w i c) := by
  intro s t
  have := h (E s) (F t) c
  rw [hE, hF] at this
  exact this

lemma det_comm (f g : ℂ →ₗ[ℝ] ℝ) : det g f = - det f g := by simp only [det]; ring

/-- Combinatorial step of Lemma Q: from two independent pairs `(k,l)`, `(m,q)` with `m ∉ {k,l}`,
and two distinct candidates `x, x'`, some candidate avoids one of the pairs. -/
lemma pick {P : ι → ι → Prop} {Q : ι → Prop} {k l m q x x' : ι} (hxx : x ≠ x') (hQx : Q x)
    (hQx' : Q x') (hkl : P k l) (hmq : P m q) (hmk : m ≠ k) (hml : m ≠ l) :
    ∃ j1, Q j1 ∧ ∃ j2 j3, ((j2 = k ∧ j3 = l) ∨ (j2 = m ∧ j3 = q)) ∧ j2 ≠ j1 ∧ j3 ≠ j1 ∧
      P j2 j3 := by
  have key : ∀ y, Q y → y ≠ q → ∃ j1, Q j1 ∧ ∃ j2 j3, ((j2 = k ∧ j3 = l) ∨ (j2 = m ∧ j3 = q)) ∧
      j2 ≠ j1 ∧ j3 ≠ j1 ∧ P j2 j3 := by
    intro y hy hyq
    by_cases h1 : y ≠ k ∧ y ≠ l
    · exact ⟨y, hy, k, l, Or.inl ⟨rfl, rfl⟩, Ne.symm h1.1, Ne.symm h1.2, hkl⟩
    by_cases h2 : y ≠ m
    · exact ⟨y, hy, m, q, Or.inr ⟨rfl, rfl⟩, Ne.symm h2, Ne.symm hyq, hmq⟩
    exfalso
    push Not at h1 h2
    subst h2
    exact hml (h1 hmk)
  by_cases hx : x = q
  · exact key x' hQx' (fun h => hxx (hx.trans h.symm))
  · exact key x hQx hx

/-- **Lemma Q (mixed term).** If `α j0` sees coordinate `c` and also something off `c`, then
four terms can be removed while restricting to the coordinates `≠ c`. -/
lemma lemmaQ [Fintype κ] [DecidableEq κ] {S : Finset ι} {α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ} {w : ι → κ → ℂ}
    (h : Dec S α β w) (c : κ)
    (IH : ∀ (T : Finset ι) (α' β' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ) (w' : ι → {b // b ≠ c} → ℂ),
      Dec T α' β' w' → 3 * Fintype.card {b // b ≠ c} ≤ T.card)
    {j0 : ι} (hj0 : j0 ∈ S) (ha : (α j0).comp (sgl c) ≠ 0) {u0 : κ → ℂ} (hu0c : u0 c = 0)
    (hu0 : α j0 u0 ≠ 0) :
    3 * Fintype.card {b // b ≠ c} + 4 ≤ S.card := by
  classical
  -- the functionals of `β` on coordinate `c`
  set bb : ι → ℂ →ₗ[ℝ] ℝ := fun i => (β i).comp (sgl c) with hbb
  have hbb_apply : ∀ i t, bb i t = β i (Pi.single c t) := fun i t => rfl
  -- Step 1: `e = single c s₀` with `α j0 e = 0`
  obtain ⟨s₀, hs₀, has₀⟩ := exists_ker ((α j0).comp (sgl c))
  set e : κ → ℂ := Pi.single c s₀ with he
  have hj0e : α j0 e = 0 := has₀
  have hec : e c = s₀ := by simp [he]
  have heoff : ∀ b, b ≠ c → e b = 0 := fun b hb => by simp [he, hb]
  clear_value e
  -- Step 2: two distinct terms `x, x'` with `α x e ≠ 0`, `α x' e ≠ 0`
  obtain ⟨x, hxS, x', hx'S, hxx, hxe, hx'e⟩ :
      ∃ x ∈ S, ∃ x' ∈ S, x ≠ x' ∧ α x e ≠ 0 ∧ α x' e ≠ 0 := by
    have key : ∀ t, s₀ * t = ∑ i ∈ S.filter (fun i => α i e ≠ 0),
        ((α i e * β i (Pi.single c t) : ℝ) : ℂ) * w i c := by
      intro t
      have := h e (Pi.single c t) c
      rw [hec, Pi.single_eq_same] at this
      rw [this, Finset.sum_filter_of_ne]
      intro i _ hi hne
      apply hi
      simp [hne]
    have h2 := two_le_of_mul hs₀ _ (fun i t => α i e * β i (Pi.single c t)) (fun i => w i c) key
    obtain ⟨x, hx, x', hx', hxx⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (S.filter (fun i => α i e ≠ 0)).card)
    rw [Finset.mem_filter] at hx hx'
    exact ⟨x, hx.1, x', hx'.1, hxx, hx.2, hx'.2⟩
  -- Step 3a: spanning
  have hspan : ∀ t : ℂ, t ≠ 0 → ∃ i ∈ S, i ≠ j0 ∧ bb i t ≠ 0 := by
    intro t ht
    by_contra hno
    push Not at hno
    have := h (kill (α j0) u0 (Pi.single c 1)) (Pi.single c t) c
    rw [kill_apply_ne _ hu0c, Pi.single_eq_same, Pi.single_eq_same, one_mul] at this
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
    have hc := h.toCDec' c ((kill (α j0) u0).comp (sgl c)) (sgl c)
      (fun s => by simp [kill_apply_ne _ hu0c]) (fun t => by simp)
    apply hc.three_le_of_subset hNS
    intro i hi hiN s t
    by_cases hij : i = j0
    · subst hij; simp [kill_self hu0]
    · have : bb i = 0 := by
        by_contra hb
        exact hiN (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hij, hi⟩, hb⟩)
      have ht : β i (sgl c t) = 0 := by
        show bb i t = 0
        rw [this]; rfl
      simp only [LinearMap.comp_apply]
      rw [ht, mul_zero]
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
  obtain ⟨E, hE, hEk⟩ := two_kill c (α j0) (α j1) (Pi.single c sx) e hsx hj0e hj1e
    (fun b hb => by simp [hb]) heoff
  obtain ⟨F, hF, hFk⟩ := two_kill c (β j2) (β j3) (Pi.single c (kerv (bb j3)))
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
  have hR := h.restrict c E F hE hF hTS (by
    intro i hi hiT u' v'
    have : i = j3 ∨ i = j2 ∨ i = j1 ∨ i = j0 := by
      by_contra hne
      push Not at hne
      exact hiT ((memT i).mpr ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hi⟩)
    rcases this with rfl | rfl | rfl | rfl
    · rw [(hFk v').2, mul_zero]
    · rw [(hFk v').1, mul_zero]
    · rw [(hEk u').2, zero_mul]
    · rw [(hEk u').1, zero_mul])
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

end Blocks

/-- **Rank lower bound, general block type**, by induction on the number of blocks. -/
theorem gen (m : ℕ) : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = m →
    ∀ (S : Finset ι) (α β : ι → (κ → ℂ) →ₗ[ℝ] ℝ) (w : ι → κ → ℂ), Dec S α β w → 3 * m ≤ S.card := by
  induction m with
  | zero => intros; simp
  | succ m ih =>
    intro κ _ _ hκ S α β w h
    classical
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨c⟩ := this
    have hcard : Fintype.card {b // b ≠ c} = m := by simp [hκ]
    have IH : ∀ (T : Finset ι) (α' β' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ)
        (w' : ι → {b // b ≠ c} → ℂ), Dec T α' β' w' → 3 * Fintype.card {b // b ≠ c} ≤ T.card :=
      fun T α' β' w' h' => hcard ▸ ih _ hcard T α' β' w' h'
    by_cases hmix : ∃ j0 ∈ S, (α j0).comp (sgl c) ≠ 0 ∧ ∃ u0 : κ → ℂ, u0 c = 0 ∧ α j0 u0 ≠ 0
    · obtain ⟨j0, hj0, ha, u0, hu0c, hu0⟩ := hmix
      have := lemmaQ h c IH hj0 ha hu0c hu0
      omega
    · push Not at hmix
      have h3 : 3 ≤ (S.filter (fun i => (α i).comp (sgl c) ≠ 0)).card := by
        apply (h.toCDec c).three_le_of_subset (Finset.filter_subset _ _)
        intro i hi hiP s t
        have h0 : (α i).comp (sgl c) = 0 := by
          by_contra hne
          exact hiP (Finset.mem_filter.mpr ⟨hi, hne⟩)
        simp [h0]
      have hR := h.restrict c (ext0 c) (ext0 c) (ext0_apply_ne c) (ext0_apply_ne c)
        (Finset.filter_subset (fun i => ¬ (α i).comp (sgl c) ≠ 0) S) (by
          intro i hi hiT u' v'
          have hP : (α i).comp (sgl c) ≠ 0 := by
            intro hne
            exact hiT (Finset.mem_filter.mpr ⟨hi, not_not.mpr hne⟩)
          rw [hmix i hi hP _ (ext0_apply_self c u'), zero_mul])
      have h4 := IH _ _ _ _ hR
      have hsplit := Finset.card_filter_add_card_filter_not (s := S)
        (fun i => (α i).comp (sgl c) ≠ 0)
      omega

end Helpers

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A real bilinear decomposition, of length `card ι`, of componentwise complex multiplication
`(u, v) ↦ u ⊙ v` on `ℂⁿ` (viewed as a real vector space). -/
def IsDecomp (α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) (w : ι → Fin n → ℂ) : Prop :=
  ∀ u v : Fin n → ℂ, (fun b => u b * v b) = ∑ i, (α i u * β i v) • w i

/-- The real functional `f` on `ℂⁿ` only sees coordinate `b`. -/
def Pure (f : (Fin n → ℂ) →ₗ[ℝ] ℝ) (b : Fin n) : Prop :=
  ∀ u : Fin n → ℂ, u b = 0 → f u = 0

lemma IsDecomp.toDec {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ} (h : IsDecomp α β w) :
    Dec Finset.univ α β w := by
  intro u v b
  have := congrFun (h u v) b
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul] at this
  exact this

/-- **Rank lower bound.** Every real bilinear decomposition of `ℂⁿ` multiplication has at least
`3n` terms. -/
theorem card_ge {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ} (h : IsDecomp α β w) :
    3 * n ≤ Fintype.card ι := by
  have := gen n (Fin n) (Fintype.card_fin n) Finset.univ α β w h.toDec
  simpa using this

/-- **Minimal decompositions are direct sums.** In a decomposition with exactly `3n` terms, every
term is nonzero and pure in a single block (the same block for `α` and `β`), with exactly three
terms per block. -/
theorem pure_of_card_eq {α β : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ} {w : ι → Fin n → ℂ}
    (h : IsDecomp α β w) (hc : Fintype.card ι = 3 * n) :
    ∃ blk : ι → Fin n,
      (∀ i, α i ≠ 0 ∧ β i ≠ 0 ∧ Pure (α i) (blk i) ∧ Pure (β i) (blk i)) ∧
      ∀ b, (Finset.univ.filter (fun i => blk i = b)).card = 3 := by
  classical
  have hD : Dec Finset.univ α β w := h.toDec
  have hgen : ∀ (S : Finset ι) (α' β' : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ) (w' : ι → Fin n → ℂ),
      Dec S α' β' w' → 3 * n ≤ S.card := gen n (Fin n) (Fintype.card_fin n)
  -- no term is zero
  have hdrop : ∀ (α' β' : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ), Dec Finset.univ α' β' w →
      ∀ i, α' i ≠ 0 := by
    intro α' β' hD' i h0
    have := hgen (Finset.univ.erase i) α' β' w (hD'.mono (Finset.erase_subset _ _) (by
      intro j _ hj u v
      have : j = i := by simpa using hj
      subst this
      simp [h0]))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc] at this
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have hαne : ∀ i, α i ≠ 0 := hdrop α β hD
  have hβne : ∀ i, β i ≠ 0 := hdrop β α hD.swap
  -- no term is mixed
  have hpure : ∀ (α' β' : ι → (Fin n → ℂ) →ₗ[ℝ] ℝ), Dec Finset.univ α' β' w →
      (∀ i, α' i ≠ 0) → ∀ i, ∃ b, Pure (α' i) b := by
    intro α' β' hD' hne i
    by_contra hnp
    push Not at hnp
    obtain ⟨u, hu⟩ : ∃ u, α' i u ≠ 0 := by
      by_contra hz
      push Not at hz
      exact hne i (LinearMap.ext hz)
    have hsum : α' i u = ∑ c, α' i (Pi.single c (u c)) := by
      conv_lhs => rw [← Finset.univ_sum_single u]
      rw [map_sum]
    rw [hsum] at hu
    obtain ⟨c, -, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have ha : (α' i).comp (sgl c) ≠ 0 := by
      intro h0
      apply hc0
      have := LinearMap.congr_fun h0 (u c)
      simpa using this
    have hnc := hnp c
    simp only [Pure] at hnc
    push Not at hnc
    obtain ⟨u0, hu0c, hu0⟩ := hnc
    have hcard : Fintype.card {b // b ≠ c} = n - 1 := by simp
    have IH : ∀ (T : Finset ι) (α'' β'' : ι → ({b // b ≠ c} → ℂ) →ₗ[ℝ] ℝ)
        (w'' : ι → {b // b ≠ c} → ℂ), Dec T α'' β'' w'' →
          3 * Fintype.card {b // b ≠ c} ≤ T.card :=
      fun T α'' β'' w'' h' => gen _ _ rfl T α'' β'' w'' h'
    have := lemmaQ hD' c IH (Finset.mem_univ i) ha hu0c hu0
    rw [hcard, Finset.card_univ, hc] at this
    have : 0 < n := Fin.pos c
    omega
  choose bα hbα using hpure α β hD hαne
  choose bβ hbβ using hpure β α hD.swap hβne
  -- a pure functional vanishes on the other blocks
  have hoff : ∀ (f : (Fin n → ℂ) →ₗ[ℝ] ℝ) (b b' : Fin n), Pure f b → b' ≠ b →
      ∀ s : ℂ, f (sgl b' s) = 0 := by
    intro f b b' hf hb s
    exact hf _ (by simp [Ne.symm hb])
  -- the fibre of `b` contains at least three terms pure on `b` in both factors
  have hT3 : ∀ b, 3 ≤ (Finset.univ.filter (fun i => bα i = b ∧ bβ i = b)).card := by
    intro b
    apply (hD.toCDec b).three_le_of_subset (Finset.filter_subset _ _)
    intro i _ hiT s t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hiT
    simp only [LinearMap.comp_apply]
    rcases hiT with h1 | h1
    · rw [hoff _ _ _ (hbα i) (Ne.symm h1), zero_mul]
    · rw [hoff _ _ _ (hbβ i) (Ne.symm h1), mul_zero]
  have hsub : ∀ b, Finset.univ.filter (fun i => bα i = b ∧ bβ i = b) ⊆
      Finset.univ.filter (fun i => bα i = b) := by
    intro b i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1⟩
  have hfib : Fintype.card ι = ∑ b, (Finset.univ.filter (fun i => bα i = b)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (bα i))
  have heq : ∀ b, (Finset.univ.filter (fun i => bα i = b)).card = 3 := by
    have hle : ∀ b ∈ (Finset.univ : Finset (Fin n)),
        3 ≤ (Finset.univ.filter (fun i => bα i = b)).card :=
      fun b _ => (hT3 b).trans (Finset.card_le_card (hsub b))
    have hs : ∑ b : Fin n, 3 = ∑ b, (Finset.univ.filter (fun i => bα i = b)).card := by
      rw [← hfib, hc]; simp [mul_comm]
    intro b
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hs b (Finset.mem_univ b)).symm
  have hall : ∀ b, Finset.univ.filter (fun i => bα i = b ∧ bβ i = b) =
      Finset.univ.filter (fun i => bα i = b) := by
    intro b
    apply Finset.eq_of_subset_of_card_le (hsub b)
    rw [heq b]
    exact hT3 b
  refine ⟨bα, fun i => ⟨hαne i, hβne i, hbα i, ?_⟩, heq⟩
  have hi : i ∈ Finset.univ.filter (fun j => bα j = bα i) := by simp
  rw [← hall] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [← hi]
  exact hbβ i

end MAIS.O62.CMulRank

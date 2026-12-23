/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.Hmin7CaseA`.
Changes (modified by Seinari): namespace `Philos.MAIS` renamed to `MAIS`; generalized from `p = 7` to every odd
`p ≥ 7` with a choice of good frequency pair (Talya Klinger).
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# Case A (a relation d with d j0 = 0, d i1 ≠ 0). Blueprint job J5. Hand proof §3.
-/
import Mathlib
import MAIS.O62.CMulRank
import MAIS.O62.LowerBound
import MAIS.O62.FitTools

namespace MAIS.O62.CaseAGen

open Finset ComplexConjugate
open MAIS.O62.CMulRank MAIS.O62.LowerBound MAIS.O62.FitTools

section CaseA

variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
  {n : ℕ} {j0 i1 : Fin H} {d : Fin H → ℝ}


/-- The step-3 data with `i1` killed by the relation `d`. -/
private lemma decData_kill (h : IsExactFitP p H x y V) (hdz : ZeroData x y d) :
    DecData (fun j => F (x j)) (fun j => F (y j))
      (fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j) := by
  intro c k l hk hl
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
    Finset.sum_sub_distrib]
  rw [fit_z_data h c k l hk hl]
  have : ∑ j, (zv V j0 i1 c : ℂ) / (d i1) * (d j) * (F (x j) k * F (y j) l) =
      (zv V j0 i1 c : ℂ) / (d i1) * ∑ j, (d j : ℂ) * (F (x j) k * F (y j) l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this, hdz k l hk hl, mul_zero, sub_zero]

private lemma card_ne3 {j0 i1 i2 : Fin H} (h1 : i1 ≠ j0) (h2 : i2 ≠ j0) (h3 : i2 ≠ i1) :
    Fintype.card {j : Fin H // j ≠ j0 ∧ j ≠ i1 ∧ j ≠ i2} + 3 = H := by
  rw [Fintype.card_subtype]
  have : Finset.univ.filter (fun j : Fin H => j ≠ j0 ∧ j ≠ i1 ∧ j ≠ i2) =
      ((Finset.univ.erase j0).erase i1).erase i2 := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]; tauto
  rw [this]
  have e1 := Finset.card_erase_add_one (Finset.mem_univ j0)
  have e2 := Finset.card_erase_add_one (s := Finset.univ.erase j0) (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i1⟩)
  have e3 := Finset.card_erase_add_one (s := (Finset.univ.erase j0).erase i1)
    (Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ i2⟩⟩)
  rw [Finset.card_univ, Fintype.card_fin] at e1
  omega

lemma caseA_kernel (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d)
    (d' : Fin H → ℝ) (hd'0 : d' j0 = 0) (hd'z : ZeroData x y d') :
    ∃ μ : ℝ, ∀ j, d' j = μ * d j := by
  have hne : i1 ≠ j0 := fun e => hd1 (e ▸ hd0)
  refine ⟨d' i1 / d i1, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨i2, hi2⟩ := hc
  set e : Fin H → ℝ := fun j => d' j - d' i1 / d i1 * d j with he
  have he0 : e j0 = 0 := by simp [he, hd0, hd'0]
  have he1 : e i1 = 0 := by simp only [he]; field_simp; ring
  have he2 : e i2 ≠ 0 := by simp only [he]; exact sub_ne_zero.mpr hi2
  have hez : ZeroData x y e := by
    intro k l hk hl
    simp only [he, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
      Finset.sum_sub_distrib, hd'z k l hk hl]
    have : ∑ j, (d' i1 : ℂ) / (d i1) * (d j) * (F (x j) k * F (y j) l) =
        (d' i1 : ℂ) / (d i1) * ∑ j, (d j : ℂ) * (F (x j) k * F (y j) l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, hdz k l hk hl, mul_zero, sub_zero]
  have h2 : i2 ≠ j0 := fun e' => he2 (e' ▸ he0)
  have h3 : i2 ≠ i1 := fun e' => he2 (e' ▸ he1)
  set z' : Fin H → ZMod p → ℝ := fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j with hz'
  have hz'd : DecData (fun j => F (x j)) (fun j => F (y j)) z' := decData_kill h hdz
  have hz'' : DecData (fun j => F (x j)) (fun j => F (y j))
      (fun j c => z' j c - z' i2 c / e i2 * e j) := by
    intro c k l hk hl
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, sub_mul,
      Finset.sum_sub_distrib]
    rw [hz'd c k l hk hl]
    have : ∑ j, (z' i2 c : ℂ) / (e i2) * (e j) * (F (x j) k * F (y j) l) =
        (z' i2 c : ℂ) / (e i2) * ∑ j, (e j : ℂ) * (F (x j) k * F (y j) l) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [this, hez k l hk hl, mul_zero, sub_zero]
  have h0 : ∀ j c, ¬ (j ≠ j0 ∧ j ≠ i1 ∧ j ≠ i2) →
      (fun j c => z' j c - z' i2 c / e i2 * e j) j c = 0 := by
    intro j c hj
    by_cases e0 : j = j0
    · subst e0; simp [hz', zv_self hj0, hd0, he0]
    by_cases e1 : j = i1
    · subst e1; simp only [hz', he1]; field_simp; ring
    have e2 : j = i2 := by tauto
    subst e2; simp only; field_simp; ring
  have hr := decData_restrict (fun j => j ≠ j0 ∧ j ≠ i1 ∧ j ≠ i2) hz'' h0
  have := decData_card hpn (fun j : {j : Fin H // j ≠ j0 ∧ j ≠ i1 ∧ j ≠ i2} => F (x j.1))
    (fun j => F (y j.1)) (fun j k => F_neg _ _) _ hr
  have hc3 := card_ne3 hne h2 h3
  clear hr hz'' h0 hz'd hez h
  omega

lemma caseA_pure (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d) :
    ∃ blk : {j : Fin H // j ≠ j0 ∧ j ≠ i1} → Fin n,
      (∀ i k, k ≠ 0 → F (x i.1) k ≠ 0 → k = fr (blk i) ∨ k = -fr (blk i)) ∧
      (∀ i k, k ≠ 0 → F (y i.1) k ≠ 0 → k = fr (blk i) ∨ k = -fr (blk i)) ∧
      ∀ b, (Finset.univ.filter (fun i => blk i = b)).card = 3 := by
  have hne : i1 ≠ j0 := fun e => hd1 (e ▸ hd0)
  have h0 : ∀ j c, ¬ (j ≠ j0 ∧ j ≠ i1) →
      (fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j) j c = 0 := by
    intro j c hj
    by_cases e : j = j0
    · subst e; simp [zv_self hj0, hd0]
    · have e' : j = i1 := by tauto
      subst e'; simp only; field_simp; ring
  have hd := decData_restrict (fun j => j ≠ j0 ∧ j ≠ i1) (decData_kill h hdz) h0
  have hB := bridge hpn (fun j : {j : Fin H // j ≠ j0 ∧ j ≠ i1} => F (x j.1)) (fun j => F (y j.1))
    (fun j k => F_neg _ _) _ hd
  have hH2 : 2 ≤ H := by
    have : (j0 : ℕ) ≠ i1 := fun e => hne (Fin.ext e).symm
    have := j0.2; have := i1.2; omega
  have hcard : Fintype.card {j : Fin H // j ≠ j0 ∧ j ≠ i1} = 3 * n := by
    have := card_ge hB
    rw [card_ne_ne hne] at this ⊢
    clear hB hd h
    omega
  obtain ⟨blk, hblk, h3⟩ := pure_of_card_eq hB hcard
  exact ⟨blk, fun i k hk hX => pure_freq hpn _ (fun k => F_neg _ _) _ (hblk i).2.2.1 hk hX,
    fun i k hk hY => pure_freq hpn _ (fun k => F_neg _ _) _ (hblk i).2.2.2 hk hY, h3⟩

lemma caseA_sup (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d)
    (j : Fin H) {k l : ZMod p} (hk : k ≠ 0) (hl : l ≠ 0) (hne : F (x j) k * F (y j) l ≠ 0) :
    k = l ∨ k = -l := by
  obtain ⟨blk, hX, hY, -⟩ := caseA_pure hpn hH h hj0 hd0 hd1 hdz
  have hother : ∀ j, j ≠ j0 → j ≠ i1 → ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 →
      F (x j) k * F (y j) l ≠ 0 → k = l ∨ k = -l := by
    intro j hj hj' k l hk hl hne
    have hx := hX ⟨j, hj, hj'⟩ k hk (left_ne_zero_of_mul hne)
    have hy := hY ⟨j, hj, hj'⟩ l hl (right_ne_zero_of_mul hne)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hx.trans hy.symm)
    · exact Or.inr (by rw [hx, hy, neg_neg])
    · exact Or.inr (by rw [hx, hy])
    · exact Or.inl (hx.trans hy.symm)
  by_contra hc
  have hz : ∀ j, j ≠ j0 → j ≠ i1 → F (x j) k * F (y j) l = 0 := by
    intro j hj hj'
    by_contra hz
    exact hc (hother j hj hj' k l hk hl hz)
  have hi1 : F (x i1) k * F (y i1) l = 0 := by
    have hsum := hdz k l hk hl
    rw [Finset.sum_eq_single i1] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hd1)
    · intro i _ hi
      by_cases e : i = j0
      · rw [e, hd0]; simp
      · rw [hz i e hi, mul_zero]
    · simp
  have hj0' : F (x j0) k * F (y j0) l = 0 := by
    have hsum := fit_w_data h hk hl
    rw [Finset.sum_eq_single j0] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hj0)
    · intro i _ hi
      by_cases e : i = i1
      · rw [e, hi1, mul_zero]
      · rw [hz i hi e, mul_zero]
    · simp
  by_cases e : j = j0
  · rw [e] at hne; exact hne hj0'
  by_cases e' : j = i1
  · rw [e'] at hne; exact hne hi1
  exact hne (hz j e e')

lemma caseA_pureAt (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d)
    (j : Fin H) (b : Fin n) (hP : F (x j) (fr b) * F (y j) (fr b) ≠ 0) :
    PureAt x y j (fr b) := by
  constructor
  · intro k' hk' hX
    exact caseA_sup hpn hH h hj0 hd0 hd1 hdz j hk' (fr_ne_zero hpn b)
      (mul_ne_zero hX (right_ne_zero_of_mul hP))
  · intro l' hl' hY
    rcases caseA_sup hpn hH h hj0 hd0 hd1 hdz j (fr_ne_zero hpn b) hl'
      (mul_ne_zero (left_ne_zero_of_mul hP) hY) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, neg_neg])


private lemma im_ch_neg_fr_ne_zero (hpn : p = 2 * n + 1) (b : Fin n) :
    (ch (-(fr b * 1) : ZMod p)).im ≠ 0 := by
  intro h0
  have h1 := Complex.conj_eq_iff_im.mpr h0
  rw [← ch_neg, neg_neg] at h1
  exact fr_ne_neg hpn b b (by simpa using ch_injective h1)

/-- If `∑ a_j N_j = 0` with `a_i ≠ 0` and every other `N_j` with `a_j ≠ 0` is on the real line
`ℝ ε`, then so is `N_i`. -/
private lemma line_extend (N : Fin H → ℂ) (ε : ℂ) (a : Fin H → ℝ) (i : Fin H) (hai : a i ≠ 0)
    (hsum : ∑ j, (a j : ℂ) * N j = 0)
    (hl : ∀ j, j ≠ i → a j ≠ 0 → ∃ t : ℝ, N j = t * ε) : ∃ t : ℝ, N i = t * ε := by
  have hT : ∀ j, ∃ t : ℝ, j ≠ i → (a j : ℂ) * N j = (a j * t : ℝ) * ε := by
    intro j
    by_cases hj : j ≠ i ∧ a j ≠ 0
    · obtain ⟨t, ht⟩ := hl j hj.1 hj.2
      exact ⟨t, fun _ => by rw [ht]; push_cast; ring⟩
    · refine ⟨0, fun hji => ?_⟩
      have : a j = 0 := by tauto
      simp [this]
  choose T hT using hT
  refine ⟨-(∑ j ∈ Finset.univ.erase i, a j * T j) / a i, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl (fun j hj => hT j (Finset.ne_of_mem_erase hj)), ← Finset.sum_mul] at hsum
  have hai' : (a i : ℂ) ≠ 0 := by exact_mod_cast hai
  push_cast at hsum ⊢
  field_simp
  linear_combination hsum

lemma caseA_line (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d) (b : Fin n) :
    ∃ ε : ℂ, ∀ j, ∃ t : ℝ, F (x j) (fr b) * F (y j) (-fr b) = t * ε := by
  have hne : i1 ≠ j0 := fun e => hd1 (e ▸ hd0)
  obtain ⟨blk, hX, -, h3⟩ := caseA_pure hpn hH h hj0 hd0 hd1 hdz
  have h1 := fr_ne_zero hpn b
  have hm1 : (-fr b : ZMod p) ≠ 0 := neg_ne_zero.mpr h1
  have hm := fr_ne_neg hpn b b
  have hX1 : ∀ i : {j : Fin H // j ≠ j0 ∧ j ≠ i1}, blk i ≠ b → F (x i.1) (fr b) = 0 := by
    intro i hi
    by_contra hc
    rcases hX i (fr b) h1 hc with e | e
    · exact hi (fr_inj hpn e).symm
    · exact fr_ne_neg hpn b (blk i) e
  set z' : Fin H → ZMod p → ℝ := fun j c => zv V j0 j c - zv V j0 i1 c / d i1 * d j with hz'
  have hzd : DecData (fun j => F (x j)) (fun j => F (y j)) z' := decData_kill h hdz
  have hz0 : ∀ c, z' j0 c = 0 := fun c => by simp [hz', zv_self hj0, hd0]
  have hz1 : ∀ c, z' i1 c = 0 := fun c => by simp only [hz']; field_simp; ring
  have transfer : ∀ f : Fin H → ℂ, f j0 = 0 → f i1 = 0 →
      (∀ i : {j : Fin H // j ≠ j0 ∧ j ≠ i1}, blk i ≠ b → f i.1 = 0) →
      ∑ t : {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b}, f t.1.1 = ∑ j, f j := by
    intro f hf0 hf1 hf
    rw [sum_subtype_of_zero (fun i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} => blk i = b) (fun i => f i.1) hf]
    refine sum_subtype_of_zero (fun j => j ≠ j0 ∧ j ≠ i1) f (fun j hj => ?_)
    by_cases e : j = j0
    · rw [e, hf0]
    · have e' : j = i1 := by tauto
      rw [e', hf1]
  have hT : Fintype.card {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b} = 3 := by
    rw [Fintype.card_subtype]; exact h3 b
  have hzN : ∀ c, ∑ t : {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b},
      (z' t.1.1 c : ℂ) * (F (x t.1.1) (fr b) * F (y t.1.1) (-fr b)) = 0 := by
    intro c
    rw [transfer (fun j => (z' j c : ℂ) * (F (x j) (fr b) * F (y j) (-fr b)))
      (by simp [hz0]) (by simp [hz1]) (fun i hi => by simp [hX1 i hi]),
      hzd c (fr b) (-fr b) h1 hm1, if_neg hm]
  have hzP : ∀ c, ∑ t : {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b},
      (z' t.1.1 c : ℂ) * (F (x t.1.1) (fr b) * F (y t.1.1) (fr b)) =
        (p : ℂ) / 2 * ch (-(fr b * c)) := by
    intro c
    rw [transfer (fun j => (z' j c : ℂ) * (F (x j) (fr b) * F (y j) (fr b)))
      (by simp [hz0]) (by simp [hz1]) (fun i hi => by simp [hX1 i hi]),
      hzd c (fr b) (fr b) h1 h1, if_pos rfl]
  have hind : ∀ s u : ℝ, s • (fun t : {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b} =>
      z' t.1.1 0) + u • (fun t => z' t.1.1 1) = 0 → s = 0 ∧ u = 0 := by
    intro s u hsu
    have e : ∑ t : {i : {j : Fin H // j ≠ j0 ∧ j ≠ i1} // blk i = b},
        ((s * z' t.1.1 0 + u * z' t.1.1 1 : ℝ) : ℂ) *
          (F (x t.1.1) (fr b) * F (y t.1.1) (fr b)) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrFun hsu t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this, Complex.ofReal_zero, zero_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, hzP] at e
    simp only [mul_zero, neg_zero, ch_zero, mul_one] at e
    have him := congrArg Complex.im e
    have hch := im_ch_neg_fr_ne_zero hpn b
    simp only [mul_one] at hch
    simp [Complex.mul_im] at him
    have hu : u = 0 := by
      rcases him with h | h | h
      · exact h
      · exact absurd h (NeZero.ne p)
      · exact absurd h hch
    subst hu
    refine ⟨?_, rfl⟩
    have hre := congrArg Complex.re e
    simp at hre
    rcases hre with h | h
    · exact h
    · exact absurd h (NeZero.ne p)
  obtain ⟨ε, hε⟩ := line_of_kernel hT (fun t => F (x t.1.1) (fr b) * F (y t.1.1) (-fr b)) _ _
    (hzN 0) (hzN 1) hind
  refine ⟨ε, ?_⟩
  have hrest : ∀ j, j ≠ j0 → j ≠ i1 → ∃ t : ℝ, F (x j) (fr b) * F (y j) (-fr b) = t * ε := by
    intro j hj hj'
    by_cases hb : blk ⟨j, hj, hj'⟩ = b
    · obtain ⟨c, hc⟩ := hε (Pi.single ⟨⟨j, hj, hj'⟩, hb⟩ 1)
      refine ⟨c, ?_⟩
      rw [← hc, Finset.sum_eq_single ⟨⟨j, hj, hj'⟩, hb⟩]
      · simp
      · intro t _ ht; simp [ht]
      · simp
    · refine ⟨0, ?_⟩
      rw [hX1 ⟨j, hj, hj'⟩ hb]; simp
  have hi1 : ∃ t : ℝ, F (x i1) (fr b) * F (y i1) (-fr b) = t * ε := by
    refine line_extend (fun j => F (x j) (fr b) * F (y j) (-fr b)) ε d i1 hd1
      (hdz (fr b) (-fr b) h1 hm1) (fun j hj hdj => ?_)
    have hj0' : j ≠ j0 := fun e => hdj (e ▸ hd0)
    exact hrest j hj0' hj
  have hall : ∀ j, j ≠ j0 → ∃ t : ℝ, F (x j) (fr b) * F (y j) (-fr b) = t * ε := by
    intro j hj
    by_cases e : j = i1
    · rw [e]; exact hi1
    · exact hrest j hj e
  intro j
  by_cases e : j = j0
  · rw [e]
    exact line_extend (fun j => F (x j) (fr b) * F (y j) (-fr b)) ε (wv V) j0 hj0
      (fit_w_data h h1 hm1) (fun j hj _ => hall j hj)
  · exact hall j e

lemma caseA_psi (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2) (h : IsExactFitP p H x y V)
    (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d)
    (v : Fin H → ℝ) (hv : OffZero x y v) :
    ∃ μ : ℝ, ∀ k, k ≠ 0 →
      ∑ j, (v j : ℂ) * coef (unitT x y j) k 0 = μ * ∑ j, (d j : ℂ) * coef (unitT x y j) k 0 ∧
      ∑ j, (v j : ℂ) * coef (unitT x y j) 0 k = μ * ∑ j, (d j : ℂ) * coef (unitT x y j) 0 k := by
  obtain ⟨γ, hγ⟩ := offZero_sub_span h v hv
  set u : Fin H → ℝ := fun j => v j - ∑ c, γ c * V c j with hu
  set lam : ℝ := u j0 / wv V j0 with hlam
  set d' : Fin H → ℝ := fun j => u j - lam * wv V j with hd'
  have hd'0 : d' j0 = 0 := by simp only [hd', hlam]; field_simp; ring
  have hd'z : ZeroData x y d' := by
    intro k l hk hl
    have e : ∀ j, (d' j : ℂ) * (F (x j) k * F (y j) l) = (u j : ℂ) * (F (x j) k * F (y j) l) -
        (lam : ℂ) * ((wv V j : ℂ) * (F (x j) k * F (y j) l)) := by
      intro j; simp only [hd']; push_cast; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hγ k l hk hl, fit_w_data h hk hl]
    ring
  obtain ⟨μ, hμ⟩ := caseA_kernel hpn hH h hj0 hd0 hd1 hdz d' hd'0 hd'z
  have hv' : ∀ j, v j = (∑ c, (γ c + lam) * V c j) + μ * d j := by
    intro j
    have e1 := hμ j
    have e2 : ∑ c, (γ c + lam) * V c j = ∑ c, γ c * V c j + lam * wv V j := by
      simp only [wv, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [hd', hu] at e1
    linarith
  have hzero : ∀ k l : ZMod p, k ≠ l →
      ∑ j, ((∑ c, (γ c + lam) * V c j : ℝ) : ℂ) * coef (unitT x y j) k l = 0 := by
    intro k l hkl
    have e1 := coef_lincomb (x := x) (y := y) (fun j => ∑ c, (γ c + lam) * V c j) k l
    beta_reduce at e1
    rw [← e1]
    have e2 : (fun a b => ∑ j, (∑ c, (γ c + lam) * V c j) * unitT x y j a b) =
        fun a b => (fun t => γ t + lam) (a + b) := by
      funext a b
      have := fit_comb_fun h (fun t => γ t + lam) a b
      beta_reduce at this
      exact this
    rw [e2]
    exact coef_fun_sum (fun t => γ t + lam) hkl
  have hsplit : ∀ k l : ZMod p, ∑ j, (v j : ℂ) * coef (unitT x y j) k l =
      ∑ j, ((∑ c, (γ c + lam) * V c j : ℝ) : ℂ) * coef (unitT x y j) k l +
        μ * ∑ j, (d j : ℂ) * coef (unitT x y j) k l := by
    intro k l
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hv' j]; push_cast; ring
  refine ⟨μ, fun k hk => ⟨?_, ?_⟩⟩
  · rw [hsplit, hzero k 0 hk, zero_add]
  · rw [hsplit, hzero 0 k (Ne.symm hk), zero_add]

lemma caseA_witness (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2)
    (h : IsExactFitP p H x y V) (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0)
    (hdz : ZeroData x y d) (b : Fin n) (hgb : GoodFreq (p := p) b) :
    ∃ v : Fin H → ℝ, OffZero x y v ∧ (∀ j, v j ≠ 0 → PureAt x y j (fr b)) ∧
      (∑ j, (v j : ℂ) * coef (unitT x y j) (2 * fr b) 0 ≠ 0 ∨
        ∑ j, (v j : ℂ) * coef (unitT x y j) 0 (2 * fr b) ≠ 0) := by
  have hk := fr_ne_zero hpn b
  obtain ⟨h2, h3, h4⟩ := hgb
  by_contra hc
  push Not at hc
  obtain ⟨ε, hε⟩ := caseA_line hpn hH h hj0 hd0 hd1 hdz b
  apply no_fit_of_line h hk h2
  intro j js hPj hPs
  have hpj := caseA_pureAt hpn hH h hj0 hd0 hd1 hdz j b hPj
  have hps := caseA_pureAt hpn hH h hj0 hd0 hd1 hdz js b hPs
  obtain ⟨a, ha⟩ := hε j
  obtain ⟨c, hc'⟩ := hε js
  have hNs : F (x js) (fr b) * F (y js) (-fr b) ≠ 0 := by
    rw [F_neg (y js)]
    exact mul_ne_zero (left_ne_zero_of_mul hPs) (by simpa using right_ne_zero_of_mul hPs)
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hNs; rw [hc']; simp
  have hN : (c : ℂ) * (F (x j) (fr b) * F (y j) (-fr b)) =
      a * (F (x js) (fr b) * F (y js) (-fr b)) := by
    rw [ha, hc']; ring
  have hoff := offZero_pair hpj hps c a hN
  have hsupp : ∀ i, (fun i => (if i = j then c else 0) - (if i = js then a else 0)) i ≠ 0 →
      PureAt x y i (fr b) := by
    intro i hi
    by_cases e : i = j
    · rw [e]; exact hpj
    by_cases e' : i = js
    · rw [e']; exact hps
    simp [e, e'] at hi
  obtain ⟨hA, hB⟩ := hc _ hoff hsupp
  have hvsum : ∀ G : Fin H → ℂ, ∑ i, (((if i = j then c else 0) - (if i = js then a else 0) : ℝ) : ℂ) *
      G i = c * G j - a * G js := by
    intro G
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
  rw [hvsum] at hA hB
  rw [coef_unit_sq hk h2 h3 h4 hpj.1, coef_unit_sq hk h2 h3 h4 hps.1] at hA
  simp only [coef_unit_swap (x := x) (y := y)] at hB
  rw [coef_unit_sq (x := y) (y := x) (j := j) hk h2 h3 h4 hpj.2,
    coef_unit_sq (x := y) (y := x) (j := js) hk h2 h3 h4 hps.2] at hB
  exact pair_real (s := a) hc0 (by linear_combination hA) (by linear_combination hB)

lemma caseA_hit (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2)
    (h : IsExactFitP p H x y V) (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0)
    (hdz : ZeroData x y d) (b : Fin n) (hgb : GoodFreq (p := p) b) :
    ∑ j, (d j : ℂ) * coef (unitT x y j) (2 * fr b) 0 ≠ 0 ∨
      ∑ j, (d j : ℂ) * coef (unitT x y j) 0 (2 * fr b) ≠ 0 := by
  obtain ⟨v, hv, -, hw⟩ := caseA_witness hpn hH h hj0 hd0 hd1 hdz b hgb
  have h2 : (2 : ZMod p) * fr b ≠ 0 := hgb.1
  obtain ⟨μ, hμ⟩ := caseA_psi hpn hH h hj0 hd0 hd1 hdz v hv
  obtain ⟨e1, e2⟩ := hμ _ h2
  by_contra hc
  push Not at hc
  rw [e1, e2, hc.1, hc.2] at hw
  simp at hw

lemma caseA_coord (hpn : p = 2 * n + 1) (hH : H ≤ 3 * n + 2)
    (h : IsExactFitP p H x y V) (hj0 : wv V j0 ≠ 0) (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0)
    (hdz : ZeroData x y d) (b : Fin n) (hgb : GoodFreq (p := p) b) {k : ZMod p} (hk : k ≠ 0)
    (h1 : k ≠ fr b) (h2 : k ≠ -fr b) (h3 : k ≠ 2 * fr b) (h4 : k ≠ -(2 * fr b)) :
    ∑ j, (d j : ℂ) * coef (unitT x y j) k 0 = 0 ∧ ∑ j, (d j : ℂ) * coef (unitT x y j) 0 k = 0 := by
  obtain ⟨v, hv, hpure, hw⟩ := caseA_witness hpn hH h hj0 hd0 hd1 hdz b hgb
  have h2b : (2 : ZMod p) * fr b ≠ 0 := hgb.1
  obtain ⟨μ, hμ⟩ := caseA_psi hpn hH h hj0 hd0 hd1 hdz v hv
  obtain ⟨e1, e2⟩ := hμ _ h2b
  have hμ0 : (μ : ℂ) ≠ 0 := by
    intro h0; rw [e1, e2, h0] at hw; simp at hw
  obtain ⟨f1, f2⟩ := hμ k hk
  have z1 : ∑ j, (v j : ℂ) * coef (unitT x y j) k 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hvj : v j = 0
    · simp [hvj]
    · rw [coef_unit_supp (hpure j hvj).1 hk h1 h2 h3 h4, mul_zero]
  have z2 : ∑ j, (v j : ℂ) * coef (unitT x y j) 0 k = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hvj : v j = 0
    · simp [hvj]
    · rw [coef_unit_swap, coef_unit_supp (x := y) (y := x) (hpure j hvj).2 hk h1 h2 h3 h4, mul_zero]
  rw [z1] at f1
  rw [z2] at f2
  exact ⟨(mul_eq_zero.mp f1.symm).resolve_left hμ0, (mul_eq_zero.mp f2.symm).resolve_left hμ0⟩

end CaseA

private lemma zmod_nat_ne_zero {p m : ℕ} (hm0 : 0 < m) (hmp : m < p) : (m : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt hm0 hmp h

/-- **Case A exclusion for ALL odd `p ≥ 7`** (composite included) at width `H ≤ (3p + 1)/2`. -/
theorem caseA_false_gen {p H n : ℕ} [NeZero p] (hpn : p = 2 * n + 1) (hp7 : 7 ≤ p)
    (hH : H ≤ 3 * n + 2) {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}
    (h : IsExactFitP p H x y V) {j0 i1 : Fin H} (hj0 : wv V j0 ≠ 0) {d : Fin H → ℝ}
    (hd0 : d j0 = 0) (hd1 : d i1 ≠ 0) (hdz : ZeroData x y d) : False := by
  have hn3 : 3 ≤ n := by omega
  by_cases hp9 : p = 9
  · subst hp9
    have hn4 : n = 4 := by omega
    subst hn4
    have hgb0 : GoodFreq (p := 9) (0 : Fin 4) := by refine ⟨?_, ?_, ?_⟩ <;> decide
    have hgb3 : GoodFreq (p := 9) (3 : Fin 4) := by refine ⟨?_, ?_, ?_⟩ <;> decide
    have hhit := caseA_hit (n := 4) rfl hH h hj0 hd0 hd1 hdz (0 : Fin 4) hgb0
    have hcoord := caseA_coord (n := 4) rfl hH h hj0 hd0 hd1 hdz (3 : Fin 4) hgb3
      (k := 2 * fr (0 : Fin 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
    rcases hhit with h1 | h1
    · exact h1 hcoord.1
    · exact h1 hcoord.2
  · by_cases hp7eq : p = 7
    · subst hp7eq
      have hn3' : n = 3 := by omega
      subst hn3'
      have hgb0 : GoodFreq (p := 7) (0 : Fin 3) := by refine ⟨?_, ?_, ?_⟩ <;> decide
      have hgb2 : GoodFreq (p := 7) (2 : Fin 3) := by refine ⟨?_, ?_, ?_⟩ <;> decide
      have hhit := caseA_hit (n := 3) rfl hH h hj0 hd0 hd1 hdz (0 : Fin 3) hgb0
      have hcoord := caseA_coord (n := 3) rfl hH h hj0 hd0 hd1 hdz (2 : Fin 3) hgb2
        (k := 2 * fr (0 : Fin 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases hhit with h1 | h1
      · exact h1 hcoord.1
      · exact h1 hcoord.2
    · have hp11 : 11 ≤ p := by omega
      let b0 : Fin n := ⟨0, by omega⟩
      let b2 : Fin n := ⟨2, by omega⟩
      have hfr0 : (fr b0 : ZMod p) = 1 := by simp [fr, b0]
      have hfr2 : (fr b2 : ZMod p) = 3 := by simp [fr, b2]
      have hgb0 : GoodFreq (p := p) b0 := by
        rw [GoodFreq, hfr0]
        refine ⟨?_, ?_, ?_⟩
        · simpa using zmod_nat_ne_zero (p := p) (m := 2) (by omega) (by omega)
        · simpa using zmod_nat_ne_zero (p := p) (m := 3) (by omega) (by omega)
        · simpa using zmod_nat_ne_zero (p := p) (m := 4) (by omega) (by omega)
      have hgb2 : GoodFreq (p := p) b2 := by
        rw [GoodFreq, hfr2]
        refine ⟨?_, ?_, ?_⟩
        · rw [← show ((6 : ℕ) : ZMod p) = 2 * 3 by norm_num]
          exact zmod_nat_ne_zero (p := p) (m := 6) (by omega) (by omega)
        · rw [← show ((9 : ℕ) : ZMod p) = 3 * 3 by norm_num]
          exact zmod_nat_ne_zero (p := p) (m := 9) (by omega) (by omega)
        · intro h12
          have h12' : ((12 : ℕ) : ZMod p) = 0 := by
            rw [show ((12 : ℕ) : ZMod p) = 4 * 3 by norm_num]; exact h12
          rw [ZMod.natCast_eq_zero_iff] at h12'
          obtain ⟨q, hq⟩ := h12'
          have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
          rcases this with rfl | rfl | hq2
          · omega
          · omega
          · nlinarith
      have hhit := caseA_hit hpn hH h hj0 hd0 hd1 hdz b0 hgb0
      have hcoord := caseA_coord hpn hH h hj0 hd0 hd1 hdz b2 hgb2 (k := 2 * fr b0)
        (by rw [hfr0]; simpa using zmod_nat_ne_zero (p := p) (m := 2) (by omega) (by omega))
        (by rw [hfr0, hfr2]; intro e; apply zmod_nat_ne_zero (p := p) (m := 1) (by omega) (by omega); push_cast; linear_combination -e)
        (by rw [hfr0, hfr2]; intro e; apply zmod_nat_ne_zero (p := p) (m := 5) (by omega) (by omega); rw [show ((5 : ℕ) : ZMod p) = 2 * 1 + 3 by norm_num]; linear_combination e)
        (by rw [hfr0, hfr2]; intro e; apply zmod_nat_ne_zero (p := p) (m := 4) (by omega) (by omega); rw [show ((4 : ℕ) : ZMod p) = 2 * 3 - 2 * 1 by norm_num]; linear_combination -e)
        (by rw [hfr0, hfr2]; intro e; apply zmod_nat_ne_zero (p := p) (m := 8) (by omega) (by omega); rw [show ((8 : ℕ) : ZMod p) = 2 * 1 + 2 * 3 by norm_num]; linear_combination e)
      rcases hhit with h1 | h1
      · exact h1 hcoord.1
      · exact h1 hcoord.2

end MAIS.O62.CaseAGen

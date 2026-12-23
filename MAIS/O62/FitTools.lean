/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62.FitTools`.
Changes (modified by Seinari): namespace `Philos.MAIS` renamed to `MAIS`; added `GoodFreq` and replaced the
primality hypotheses of `tcl` and `iso` by `GoodFreq` hypotheses on the frequencies used (general odd `p`).
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# Fit-level tools (general p): A/B-parts, S ⊆ span{V_c} + Rel, TCL, ISO. Blueprint job J4.
-/
import Mathlib
import MAIS.O62.CMulRank
import MAIS.O62.LowerBound

namespace MAIS.O62.FitTools

open Finset ComplexConjugate
open MAIS.O62.CMulRank MAIS.O62.LowerBound

section Defs

variable {p : ℕ} [NeZero p] {H : ℕ}

noncomputable def coef (f : ZMod p → ZMod p → ℝ) (k l : ZMod p) : ℂ :=
  ∑ a, ∑ b, (f a b : ℂ) * (ch (-(k * a)) * ch (-(l * b)))

def unitT (x y : Fin H → ZMod p → ℝ) (j : Fin H) : ZMod p → ZMod p → ℝ :=
  fun a b => (x j a + y j b) ^ 2

def ZeroData (x y : Fin H → ZMod p → ℝ) (d : Fin H → ℝ) : Prop :=
  ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → ∑ j, (d j : ℂ) * (F (x j) k * F (y j) l) = 0

def OffZero (x y : Fin H → ZMod p → ℝ) (v : Fin H → ℝ) : Prop :=
  ∀ k l : ZMod p, k ≠ 0 → l ≠ 0 → k ≠ l → ∑ j, (v j : ℂ) * (F (x j) k * F (y j) l) = 0

def PureAt (x y : Fin H → ZMod p → ℝ) (j : Fin H) (k : ZMod p) : Prop :=
  (∀ k', k' ≠ 0 → F (x j) k' ≠ 0 → k' = k ∨ k' = -k) ∧
    (∀ l', l' ≠ 0 → F (y j) l' ≠ 0 → l' = k ∨ l' = -k)

def Live (x y : Fin H → ZMod p → ℝ) (j : Fin H) (k : ZMod p) : Prop :=
  F (x j) k ≠ 0 ∧ F (y j) k ≠ 0

def SpansDiag (x y : Fin H → ZMod p → ℝ) (J : Finset (Fin H)) (k : ZMod p) : Prop :=
  ∀ c : ZMod p, ∃ ζ : Fin H → ℝ, (∀ j, j ∉ J → ζ j = 0) ∧
    ∑ j, (ζ j : ℂ) * (F (x j) k * F (y j) k) = (p : ℂ) / 2 * ch (-(k * c)) ∧
    ∑ j, (ζ j : ℂ) * (F (x j) k * F (y j) (-k)) = 0

def CaseB (x y : Fin H → ZMod p → ℝ) (j0 : Fin H) : Prop :=
  ∀ d : Fin H → ℝ, d j0 = 0 → ZeroData x y d → d = 0

end Defs

section Coef

variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ}

lemma coef_lincomb (v : Fin H → ℝ) (k l : ZMod p) :
    coef (fun a b => ∑ j, v j * unitT x y j a b) k l = ∑ j, (v j : ℂ) * coef (unitT x y j) k l := by
  simp only [coef, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

lemma coef_fun_sum (g : ZMod p → ℝ) {k l : ZMod p} (hkl : k ≠ l) :
    coef (fun a b => g (a + b)) k l = 0 := by
  have e : ∀ a : ZMod p, ∑ b, ((g (a + b) : ℝ) : ℂ) * (ch (-(k * a)) * ch (-(l * b))) =
      (∑ c, (g c : ℂ) * ch (-(l * c))) * ch ((l - k) * a) := by
    intro a
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun b => ?_
    simp only [Equiv.coe_addLeft]
    rw [← ch_add, mul_assoc, ← ch_add]
    congr 2; ring
  simp only [coef]
  simp_rw [e]
  rw [← Finset.mul_sum, sum_ch_mul, if_neg (sub_ne_zero.mpr (Ne.symm hkl)), mul_zero]

lemma coef_unit_swap (j : Fin H) (l : ZMod p) :
    coef (unitT x y j) 0 l = coef (unitT y x j) l 0 := by
  simp only [coef, unitT]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [zero_mul, neg_zero, ch_zero]
  push_cast; ring

private lemma j4a_supp3 {f : ZMod p → ℝ} {k0 : ZMod p}
    (hX : ∀ k', k' ≠ 0 → F f k' ≠ 0 → k' = k0 ∨ k' = -k0) {m : ZMod p} (hm : F f m ≠ 0) :
    m = 0 ∨ m = k0 ∨ m = -k0 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · exact Or.inr (hX m h0 hm)

lemma coef_unit_supp {j : Fin H} {k0 : ZMod p}
    (hX : ∀ k', k' ≠ 0 → F (x j) k' ≠ 0 → k' = k0 ∨ k' = -k0) {k : ZMod p} (hk : k ≠ 0)
    (h1 : k ≠ k0) (h2 : k ≠ -k0) (h3 : k ≠ 2 * k0) (h4 : k ≠ -(2 * k0)) :
    coef (unitT x y j) k 0 = 0 := by
  have hXk : F (x j) k = 0 := by
    by_contra hc
    rcases hX k hk hc with e | e
    exacts [h1 e, h2 e]
  simp only [coef, unitT]
  rw [unit_coeff, sum_ch_neg_mul, sum_ch_neg_mul, if_pos rfl, if_neg hk, hXk, zero_mul,
    mul_zero, zero_mul, add_zero, add_zero, mul_comm, conv_sq]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_contra hz
  rcases j4a_supp3 hX (left_ne_zero_of_mul hz) with e | e | e <;>
    rcases j4a_supp3 hX (right_ne_zero_of_mul hz) with f | f | f <;>
    first
    | exact hk (by linear_combination e + f)
    | exact h1 (by linear_combination e + f)
    | exact h2 (by linear_combination e + f)
    | exact h3 (by linear_combination e + f)
    | exact h4 (by linear_combination e + f)

lemma coef_unit_sq {j : Fin H} {k0 : ZMod p} (hk0 : k0 ≠ 0) (h2 : (2 : ZMod p) * k0 ≠ 0)
    (h3 : (3 : ZMod p) * k0 ≠ 0) (h4 : (4 : ZMod p) * k0 ≠ 0)
    (hX : ∀ k', k' ≠ 0 → F (x j) k' ≠ 0 → k' = k0 ∨ k' = -k0) :
    coef (unitT x y j) (2 * k0) 0 = F (x j) k0 ^ 2 := by
  have hX2 : F (x j) (2 * k0) = 0 := by
    by_contra hc
    rcases hX _ h2 hc with e | e
    · exact hk0 (by linear_combination e)
    · exact h3 (by linear_combination e)
  simp only [coef, unitT]
  rw [unit_coeff, sum_ch_neg_mul, sum_ch_neg_mul, if_pos rfl, if_neg h2, hX2, zero_mul,
    mul_zero, zero_mul, add_zero, add_zero, mul_comm, conv_sq]
  rw [Finset.sum_eq_single k0]
  · rw [show (2 : ZMod p) * k0 - k0 = k0 by ring, sq]
  · intro m _ hm
    by_contra hz
    rcases j4a_supp3 hX (left_ne_zero_of_mul hz) with e | e | e <;>
      rcases j4a_supp3 hX (right_ne_zero_of_mul hz) with f | f | f <;>
      first
      | exact hm e
      | exact hk0 (by linear_combination e + f)
      | exact h2 (by linear_combination e + f)
      | exact h3 (by linear_combination e + f)
      | exact h4 (by linear_combination e + f)
  · simp

variable {V : ZMod p → Fin H → ℝ}

lemma fit_comb_fun (h : IsExactFitP p H x y V) (γ : ZMod p → ℝ) (a b : ZMod p) :
    ∑ j, (∑ c, γ c * V c j) * unitT x y j a b = γ (a + b) := by
  simp only [unitT, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, h a b]
  simp [mul_ite, Finset.sum_ite_eq]

end Coef

section Span

variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

/-- The read-out combination `γ_c = Re((2/p²) ∑ₘ πₘ e(mc))` for a conjugate-symmetric `π`
has bilinear data `π_k` at `(k, k)`. Generalises `gam_sum`. -/
private lemma j4a_gam_sum (π : ZMod p → ℂ) (hπ : ∀ m, π (-m) = conj (π m)) (k : ZMod p) :
    ∑ c, (((2 / (p : ℝ) ^ 2 * (∑ m, π m * ch (m * c)).re : ℝ)) : ℂ) *
      ((p : ℂ) / 2 * ch (-(k * c))) = π k := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have e : ∀ c : ZMod p, (((2 / (p : ℝ) ^ 2 * (∑ m, π m * ch (m * c)).re : ℝ)) : ℂ) *
      ((p : ℂ) / 2 * ch (-(k * c))) =
      1 / (2 * p) * (∑ m, π m * ch ((m - k) * c) + ∑ m, conj (π m) * ch ((-m - k) * c)) := by
    intro c
    have h1 : (∑ m, π m * ch (m * c)) * ch (-(k * c)) = ∑ m, π m * ch ((m - k) * c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_assoc, ← ch_add]; congr 2; ring
    have h2 : conj (∑ m, π m * ch (m * c)) * ch (-(k * c)) =
        ∑ m, conj (π m) * ch ((-m - k) * c) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, ← ch_neg, mul_assoc, ← ch_add]; congr 2; ring
    rw [← h1, ← h2]
    push_cast
    rw [Complex.re_eq_add_conj]
    field_simp
  simp_rw [e]
  have hA : ∑ c : ZMod p, ∑ m, π m * ch ((m - k) * c) = p * π k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ch_mul, sub_eq_zero, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  have hB : ∑ c : ZMod p, ∑ m, conj (π m) * ch ((-m - k) * c) = p * π k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_ch_mul, sub_eq_zero, neg_eq_iff_eq_neg, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [← hπ, neg_neg, mul_comm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hA, hB]
  field_simp
  ring

lemma offZero_sub_span (h : IsExactFitP p H x y V) (v : Fin H → ℝ) (hv : OffZero x y v) :
    ∃ γ : ZMod p → ℝ, ZeroData x y (fun j => v j - ∑ c, γ c * V c j) := by
  set π : ZMod p → ℂ := fun k => if k = 0 then 0 else
    ∑ j, (v j : ℂ) * (F (x j) k * F (y j) k) with hπdef
  have hπ : ∀ m, π (-m) = conj (π m) := by
    intro m
    by_cases hm : m = 0
    · simp [hπdef, hm]
    · simp [hπdef, hm, F_neg, map_sum]
  set γ : ZMod p → ℝ := fun c => 2 / (p : ℝ) ^ 2 * (∑ m, π m * ch (m * c)).re with hγ
  refine ⟨γ, ?_⟩
  intro k l hk hl
  have e : ∀ j, (((v j - ∑ c, γ c * V c j : ℝ)) : ℂ) * (F (x j) k * F (y j) l) =
      (v j : ℂ) * (F (x j) k * F (y j) l) -
        ∑ c, (γ c : ℂ) * ((V c j : ℂ) * (F (x j) k * F (y j) l)) := by
    intro j
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun j c => (γ c : ℂ) * ((V c j : ℂ) * _))]
  simp_rw [← Finset.mul_sum, fit_F1 h _ hk hl]
  by_cases hkl : k = l
  · subst hkl
    simp only [if_true]
    rw [j4a_gam_sum π hπ k]
    simp [hπdef, hk]
  · simp only [if_neg hkl, mul_zero, Finset.sum_const_zero, sub_zero]
    exact hv k l hk hl hkl

lemma caseB_span (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0)
    (hB : CaseB x y j0) (v : Fin H → ℝ) (hv : OffZero x y v) :
    ∃ γ : ZMod p → ℝ, ∀ j, v j = ∑ c, γ c * V c j := by
  obtain ⟨γ, hγ⟩ := offZero_sub_span h v hv
  set u : Fin H → ℝ := fun j => v j - ∑ c, γ c * V c j with hu
  set lam : ℝ := u j0 / wv V j0 with hlam
  have hd := hB (fun j => u j - lam * wv V j) (by simp only [hlam]; field_simp; ring) (by
    intro k l hk hl
    have e : ∀ j, (((u j - lam * wv V j : ℝ)) : ℂ) * (F (x j) k * F (y j) l) =
        (u j : ℂ) * (F (x j) k * F (y j) l) - lam * ((wv V j : ℂ) * (F (x j) k * F (y j) l)) := by
      intro j; push_cast; ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, fit_w_data h hk hl, mul_zero, sub_zero]
    exact hγ k l hk hl)
  refine ⟨fun c => γ c + lam, fun j => ?_⟩
  have hj := congrFun hd j
  simp only [Pi.zero_apply, hu, wv] at hj
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

lemma offZero_pair {j js : Fin H} {k : ZMod p} (hj : PureAt x y j k) (hjs : PureAt x y js k)
    (r s : ℝ) (hN : (r : ℂ) * (F (x j) k * F (y j) (-k)) = s * (F (x js) k * F (y js) (-k))) :
    OffZero x y (fun i => (if i = j then r else 0) - (if i = js then s else 0)) := by
  intro k1 l1 hk1 hl1 hkl
  have hvsum : ∀ G : Fin H → ℂ, ∑ i, ((((if i = j then r else 0) - (if i = js then s else 0) : ℝ)) :
      ℂ) * G i = r * G j - s * G js := by
    intro G
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
  rw [hvsum (fun i => F (x i) k1 * F (y i) l1)]
  by_cases hA : k1 = k ∧ l1 = -k
  · obtain ⟨rfl, rfl⟩ := hA
    rw [hN, sub_self]
  by_cases hA' : k1 = -k ∧ l1 = k
  · obtain ⟨rfl, rfl⟩ := hA'
    have := congrArg conj hN
    simp only [map_mul, Complex.conj_ofReal, ← F_neg, neg_neg] at this
    linear_combination this
  have hz : ∀ i, PureAt x y i k → F (x i) k1 * F (y i) l1 = 0 := by
    intro i hi
    by_contra hc
    rcases hi.1 k1 hk1 (left_ne_zero_of_mul hc) with e | e <;>
      rcases hi.2 l1 hl1 (right_ne_zero_of_mul hc) with f | f
    · exact hkl (e.trans f.symm)
    · exact hA ⟨e, f⟩
    · exact hA' ⟨e, f⟩
    · exact hkl (e.trans f.symm)
  rw [hz j hj, hz js hjs]; ring

lemma caseB_square (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0)
    (hB : CaseB x y j0) {k : ZMod p} (hk : k ≠ 0) (h2 : (2 : ZMod p) * k ≠ 0)
    (h3 : (3 : ZMod p) * k ≠ 0) (h4 : (4 : ZMod p) * k ≠ 0) {j js : Fin H}
    (hj : PureAt x y j k) (hjs : PureAt x y js k) (r s : ℝ)
    (hN : (r : ℂ) * (F (x j) k * F (y j) (-k)) = s * (F (x js) k * F (y js) (-k))) :
    (r : ℂ) * F (x j) k ^ 2 = s * F (x js) k ^ 2 ∧ (r : ℂ) * F (y j) k ^ 2 = s * F (y js) k ^ 2 := by
  set v : Fin H → ℝ := fun i => (if i = j then r else 0) - (if i = js then s else 0) with hvdef
  have hv : OffZero x y v := offZero_pair hj hjs r s hN
  obtain ⟨γ, hγ⟩ := caseB_span h hj0 hB v hv
  have hfun : (fun a b => ∑ i, v i * unitT x y i a b) = fun a b => γ (a + b) := by
    funext a b
    rw [← fit_comb_fun h γ a b]
    exact Finset.sum_congr rfl fun i _ => by rw [hγ i]
  have hvsum : ∀ G : Fin H → ℂ, ∑ i, (v i : ℂ) * G i = r * G j - s * G js := by
    intro G
    simp only [hvdef, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
  have key : ∀ k1 l1 : ZMod p, k1 ≠ l1 →
      (r : ℂ) * coef (unitT x y j) k1 l1 - s * coef (unitT x y js) k1 l1 = 0 := by
    intro k1 l1 hne
    rw [← hvsum (fun i => coef (unitT x y i) k1 l1), ← coef_lincomb v, hfun, coef_fun_sum _ hne]
  constructor
  · have e := key (2 * k) 0 h2
    rw [coef_unit_sq hk h2 h3 h4 hj.1, coef_unit_sq hk h2 h3 h4 hjs.1] at e
    linear_combination e
  · have e := key 0 (2 * k) (Ne.symm h2)
    rw [coef_unit_swap, coef_unit_swap, coef_unit_sq (x := y) (y := x) hk h2 h3 h4 hj.2,
      coef_unit_sq (x := y) (y := x) hk h2 h3 h4 hjs.2] at e
    linear_combination e

end Span

section Kills

variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {V : ZMod p → Fin H → ℝ}

lemma pair_real {r s : ℝ} (hr : r ≠ 0) {A B A' B' : ℂ} (hA : (r : ℂ) * A ^ 2 = s * A' ^ 2)
    (hB : (r : ℂ) * B ^ 2 = s * B' ^ 2) : ∃ t : ℝ, A * B = t * (A' * B') := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hsq : ((r : ℂ) * (A * B)) ^ 2 = ((s : ℂ) * (A' * B')) ^ 2 := by
    linear_combination ((r : ℂ) * A ^ 2) * hB + ((s : ℂ) * B' ^ 2) * hA
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
  · refine ⟨s / r, ?_⟩
    push_cast
    field_simp
    linear_combination e
  · refine ⟨-s / r, ?_⟩
    push_cast
    field_simp
    linear_combination e

private lemma j4a_im_ch_ne_zero {k : ZMod p} (h2k : (2 : ZMod p) * k ≠ 0) : (ch (-k)).im ≠ 0 := by
  intro h0
  have h1 := Complex.conj_eq_iff_im.mpr h0
  rw [← ch_neg, neg_neg] at h1
  exact h2k (by linear_combination ch_injective h1)

lemma no_fit_of_line (h : IsExactFitP p H x y V) {k : ZMod p} (hk : k ≠ 0)
    (h2k : (2 : ZMod p) * k ≠ 0)
    (hline : ∀ j js : Fin H, F (x j) k * F (y j) k ≠ 0 → F (x js) k * F (y js) k ≠ 0 →
      ∃ t : ℝ, F (x j) k * F (y j) k = t * (F (x js) k * F (y js) k)) :
    False := by
  have F11 : ∀ c : ZMod p, ∑ j, (V c j : ℂ) * (F (x j) k * F (y j) k) =
      (p : ℂ) / 2 * ch (-(k * c)) := fun c => by
    rw [fit_F1 h c hk hk, if_pos rfl]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  obtain ⟨js, hjs⟩ : ∃ js, F (x js) k * F (y js) k ≠ 0 := by
    by_contra hc
    push Not at hc
    have := F11 0
    simp [hc, ch_zero] at this
    exact hp0 (by linear_combination (-2 : ℂ) * this)
  have ht : ∀ j, ∃ t : ℝ, F (x j) k * F (y j) k = t * (F (x js) k * F (y js) k) := by
    intro j
    by_cases hj : F (x j) k * F (y j) k = 0
    · exact ⟨0, by rw [hj]; simp⟩
    · exact hline j js hj hjs
  choose t ht using ht
  have hT : ∀ c : ZMod p, (p : ℂ) / 2 * ch (-(k * c)) =
      ((∑ j, V c j * t j : ℝ) : ℂ) * (F (x js) k * F (y js) k) := by
    intro c
    rw [← F11, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ht j]; push_cast; ring
  have e0 := hT 0
  have e1 := hT 1
  simp only [mul_zero, neg_zero, ch_zero, mul_one] at e0 e1
  set T0 := ∑ j, V 0 j * t j
  set T1 := ∑ j, V 1 j * t j
  set P := F (x js) k * F (y js) k
  have him0 := congrArg Complex.im e0
  have hre0 := congrArg Complex.re e0
  simp [Complex.mul_im, Complex.mul_re] at him0 hre0
  have hPim : P.im = 0 := by
    rcases him0 with h | h
    · rw [h] at hre0; simp at hre0; exact absurd hre0 (NeZero.ne p)
    · exact h
  have him1 := congrArg Complex.im e1
  simp [Complex.mul_im, hPim] at him1
  rcases him1 with h | h
  · exact NeZero.ne p h
  · exact j4a_im_ch_ne_zero h2k h

lemma collinear_of_spansDiag {k : ZMod p} (h2k : (2 : ZMod p) * k ≠ 0) {J : Finset (Fin H)}
    (hJ : J.card = 3) (hlive : ∀ j ∈ J, Live x y j k) (hS : SpansDiag x y J k) :
    ∃ ε : ℂ, ∀ j ∈ J, ∃ t : ℝ, t ≠ 0 ∧ F (x j) k * F (y j) (-k) = t * ε := by
  classical
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  -- `e(-k)` is not real, because `k ≠ -k`
  have him : (ch (-(k * 1))).im ≠ 0 := by
    intro h0
    have h1 := Complex.conj_eq_iff_im.mpr h0
    rw [← ch_neg, neg_neg] at h1
    have h2 := ch_injective h1
    apply h2k
    linear_combination h2
  -- sums over `Fin H` of functions vanishing off `J` are sums over the subtype `J`
  have hsub : ∀ f : Fin H → ℂ, (∀ j, j ∉ J → f j = 0) → ∑ t : J, f t.1 = ∑ j, f j := by
    intro f hf
    rw [Finset.sum_coe_sort J f]
    exact Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => hf j hj)
  obtain ⟨ζ0, hζ0, hP0, hN0⟩ := hS 0
  obtain ⟨ζ1, hζ1, hP1, hN1⟩ := hS 1
  have hT : Fintype.card J = 3 := by rw [Fintype.card_coe]; exact hJ
  have hA : ∑ t : J, (ζ0 t.1 : ℂ) * (F (x t.1) k * F (y t.1) (-k)) = 0 := by
    rw [hsub (fun j => (ζ0 j : ℂ) * (F (x j) k * F (y j) (-k))) (fun j hj => by simp [hζ0 j hj]),
      hN0]
  have hB : ∑ t : J, (ζ1 t.1 : ℂ) * (F (x t.1) k * F (y t.1) (-k)) = 0 := by
    rw [hsub (fun j => (ζ1 j : ℂ) * (F (x j) k * F (y j) (-k))) (fun j hj => by simp [hζ1 j hj]),
      hN1]
  have hind : ∀ s u : ℝ, s • (fun t : J => ζ0 t.1) + u • (fun t : J => ζ1 t.1) = 0 →
      s = 0 ∧ u = 0 := by
    intro s u hsu
    have e : ∑ t : J, ((s * ζ0 t.1 + u * ζ1 t.1 : ℝ) : ℂ) * (F (x t.1) k * F (y t.1) k) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have := congrFun hsu t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [this, Complex.ofReal_zero, zero_mul]
    have e0 : ∑ t : J, (ζ0 t.1 : ℂ) * (F (x t.1) k * F (y t.1) k) = (p : ℂ) / 2 * ch (-(k * 0)) := by
      rw [hsub (fun j => (ζ0 j : ℂ) * (F (x j) k * F (y j) k)) (fun j hj => by simp [hζ0 j hj]),
        hP0]
    have e1 : ∑ t : J, (ζ1 t.1 : ℂ) * (F (x t.1) k * F (y t.1) k) = (p : ℂ) / 2 * ch (-(k * 1)) := by
      rw [hsub (fun j => (ζ1 j : ℂ) * (F (x j) k * F (y j) k)) (fun j hj => by simp [hζ1 j hj]),
        hP1]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, e0, e1] at e
    simp only [mul_zero, neg_zero, ch_zero, mul_one] at e
    have hu : u = 0 := by
      have h' := congrArg Complex.im e
      simp [Complex.mul_im] at h'
      rcases h' with h' | h' | h'
      · exact h'
      · exact absurd h' (NeZero.ne p)
      · exact absurd h' (by simpa using him)
    subst hu
    refine ⟨?_, rfl⟩
    have h' := congrArg Complex.re e
    simp at h'
    rcases h' with h' | h'
    · exact h'
    · exact absurd h' (NeZero.ne p)
  obtain ⟨ε, hε⟩ := line_of_kernel hT (fun t : J => F (x t.1) k * F (y t.1) (-k)) _ _ hA hB hind
  refine ⟨ε, fun j hj => ?_⟩
  obtain ⟨c, hc⟩ := hε (Pi.single ⟨j, hj⟩ 1)
  have hNj : F (x j) k * F (y j) (-k) = c * ε := by
    rw [← hc, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro t _ ht; simp [ht]
    · simp
  refine ⟨c, ?_, hNj⟩
  rintro rfl
  obtain ⟨hX, hY⟩ := hlive j hj
  rw [Complex.ofReal_zero, zero_mul, F_neg] at hNj
  rcases mul_eq_zero.mp hNj with h0 | h0
  · exact hX h0
  · exact hY (by simpa using h0)

lemma rank_count {V' W : Type*} [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V']
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (L : V' →ₗ[ℝ] W) (K : Submodule ℝ V')
    (E : Submodule ℝ W) (hKE : ∀ v ∈ K, L v ∈ E) :
    Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ K ≤
      Module.finrank ℝ V' + Module.finrank ℝ E := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker (L.domRestrict K)
  have h3 : Module.finrank ℝ (LinearMap.range (L.domRestrict K)) ≤ Module.finrank ℝ E := by
    apply Submodule.finrank_mono
    rintro _ ⟨v, rfl⟩
    exact hKE v.1 v.2
  -- `ker (L|_K)` embeds into `ker L` through the inclusion `K ↪ V'`
  have h4 : Module.finrank ℝ (LinearMap.ker (L.domRestrict K)) ≤
      Module.finrank ℝ (LinearMap.ker L) := by
    let f : LinearMap.ker (L.domRestrict K) →ₗ[ℝ] LinearMap.ker L :=
      (K.subtype.comp (LinearMap.ker (L.domRestrict K)).subtype).codRestrict (LinearMap.ker L)
        (fun v => LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2))
    refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
    intro u v huv
    have := congrArg (fun w : LinearMap.ker L => (w : V')) huv
    simp only [f, LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
    exact Subtype.ext (Subtype.ext this)
  omega

omit [NeZero p] in
/-- `k = fr b` and its multiples `2k, 3k, 4k` are nonzero for a prime `p ≥ 5`. -/
private lemma j4b_kfacts {n : ℕ} (hpn : p = 2 * n + 1) (hprime : p.Prime) (hp5 : 5 ≤ p)
    (b : Fin n) :
    (fr b : ZMod p) ≠ 0 ∧ (2 : ZMod p) * fr b ≠ 0 ∧ (3 : ZMod p) * fr b ≠ 0 ∧
      (4 : ZMod p) * fr b ≠ 0 := by
  have := Fact.mk hprime
  have h0 := fr_ne_zero hpn b
  exact ⟨h0, mul_ne_zero (two_ne_zero' hp5) h0, mul_ne_zero (three_ne_zero' hp5) h0,
    mul_ne_zero (four_ne_zero' hp5) h0⟩

/-- Two pure units whose off-parts lie on one real line through `ε` have real-proportional
`P` (via `caseB_square` and `pair_real`). -/
private lemma j4b_P_pair (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0)
    (hB : CaseB x y j0) {k : ZMod p} (hk : k ≠ 0) (h2 : (2 : ZMod p) * k ≠ 0)
    (h3 : (3 : ZMod p) * k ≠ 0) (h4 : (4 : ZMod p) * k ≠ 0) {j js : Fin H}
    (hj : PureAt x y j k) (hjs : PureAt x y js k) {ε : ℂ} {t ts : ℝ} (hts : ts ≠ 0)
    (hN : F (x j) k * F (y j) (-k) = t * ε) (hNs : F (x js) k * F (y js) (-k) = ts * ε) :
    ∃ a : ℝ, F (x j) k * F (y j) k = a * (F (x js) k * F (y js) k) := by
  have hN' : (ts : ℂ) * (F (x j) k * F (y j) (-k)) = t * (F (x js) k * F (y js) (-k)) := by
    rw [hN, hNs]; ring
  obtain ⟨hx, hy⟩ := caseB_square h hj0 hB hk h2 h3 h4 hj hjs ts t hN'
  exact pair_real hts hx hy

/-- TCL/ISO step 2: on a live pure triple spanning `D_k`, all `P_j` lie on one real line `ℝη`. -/
private lemma j4b_line_J (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0)
    (hB : CaseB x y j0) {k : ZMod p} (hk : k ≠ 0) (h2 : (2 : ZMod p) * k ≠ 0)
    (h3 : (3 : ZMod p) * k ≠ 0) (h4 : (4 : ZMod p) * k ≠ 0) {J : Finset (Fin H)}
    (hJ : J.card = 3) (hJp : ∀ j ∈ J, PureAt x y j k ∧ Live x y j k) (hS : SpansDiag x y J k) :
    ∃ η : ℂ, η ≠ 0 ∧ ∀ j ∈ J, ∃ a : ℝ, F (x j) k * F (y j) k = a * η := by
  obtain ⟨ε, hε⟩ := collinear_of_spansDiag h2 hJ (fun j hj => (hJp j hj).2) hS
  obtain ⟨j1, hj1⟩ : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t1, ht1, hN1⟩ := hε j1 hj1
  refine ⟨F (x j1) k * F (y j1) k, mul_ne_zero (hJp j1 hj1).2.1 (hJp j1 hj1).2.2, fun j hj => ?_⟩
  obtain ⟨t, -, hN⟩ := hε j hj
  exact j4b_P_pair h hj0 hB hk h2 h3 h4 (hJp j hj).1 (hJp j1 hj1).1 ht1 hN hN1

/-- A unit pure of class `b` has `P^{b''} = 0` for every other class `b''`. -/
private lemma j4b_P_zero {n : ℕ} (hpn : p = 2 * n + 1) {j : Fin H} {b b'' : Fin n}
    (hj : PureAt x y j (fr b)) (hb : b'' ≠ b) :
    F (x j) (fr b'') * F (y j) (fr b'') = 0 := by
  by_contra hc
  rcases hj.1 (fr b'') (fr_ne_zero hpn b'') (left_ne_zero_of_mul hc) with e | e
  · exact hb (fr_inj hpn e)
  · exact fr_ne_neg hpn b'' b e

/-- The read-out map `γ ↦ (P_b(∑_c γ_c V_c))_b`, written through (F1) as a Fourier sum. -/
private noncomputable def j4b_L (n : ℕ) : (ZMod p → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun γ b := ∑ c, (γ c : ℂ) * ((p : ℂ) / 2 * ch (-((fr b : ZMod p) * c)))
  map_add' γ δ := by
    funext b
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r γ := by
    funext b
    simp [Finset.mul_sum, mul_assoc]

private lemma j4b_L_apply (n : ℕ) (γ : ZMod p → ℝ) (b : Fin n) :
    j4b_L n γ b = ∑ c, (γ c : ℂ) * ((p : ℂ) / 2 * ch (-((fr b : ZMod p) * c))) := rfl

/-- (F1) turns the Fourier sum of `γ` into the `P`-sum of `v = ∑_c γ_c V_c`. -/
private lemma j4b_L_eq (h : IsExactFitP p H x y V) {k : ZMod p} (hk : k ≠ 0) (γ : ZMod p → ℝ)
    (v : Fin H → ℝ) (hγ : ∀ i, v i = ∑ c, γ c * V c i) :
    ∑ c, (γ c : ℂ) * ((p : ℂ) / 2 * ch (-(k * c))) =
      ∑ i, (v i : ℂ) * (F (x i) k * F (y i) k) := by
  simp_rw [hγ]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hF := fit_F1 h c hk hk
  rw [if_pos rfl] at hF
  rw [← hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `gam_sum` at frequency `m` in place of `1`. -/
private lemma j4b_gam_sum (π : ℂ) (m k : ZMod p) :
    ∑ c, ((4 / (p : ℝ) ^ 2 * (π * ch (m * c)).re : ℝ) : ℂ) * ((p : ℂ) / 2 * ch (-(k * c))) =
      (if m = k then π else 0) + (if -m = k then conj π else 0) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have e : ∀ c : ZMod p,
      ((4 / (p : ℝ) ^ 2 * (π * ch (m * c)).re : ℝ) : ℂ) * ((p : ℂ) / 2 * ch (-(k * c))) =
        1 / (p : ℂ) * (π * ch ((m - k) * c) + conj π * ch ((-m - k) * c)) := by
    intro c
    rw [show ch ((m - k) * c) = ch (m * c) * ch (-(k * c)) by rw [← ch_add]; congr 1; ring,
      show ch ((-m - k) * c) = ch (-(m * c)) * ch (-(k * c)) by rw [← ch_add]; congr 1; ring]
    push_cast
    rw [Complex.re_eq_add_conj, map_mul, ← ch_neg]
    field_simp
    ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_ch_mul,
    sum_ch_mul]
  have e1 : (m - k = 0) ↔ m = k := sub_eq_zero
  have e2 : (-m - k = 0) ↔ -m = k := sub_eq_zero
  simp only [e1, e2]
  split_ifs <;> field_simp <;> ring

/-- (F2) The read-out map is onto `ℂⁿ`. -/
private lemma j4b_L_surj {n : ℕ} (hpn : p = 2 * n + 1) :
    Function.Surjective (j4b_L (p := p) n) := by
  intro z
  refine ⟨fun c => ∑ b, 4 / (p : ℝ) ^ 2 * (z b * ch ((fr b : ZMod p) * c)).re, ?_⟩
  funext b0
  rw [j4b_L_apply]
  have e : ∀ c : ZMod p,
      (((∑ b, 4 / (p : ℝ) ^ 2 * (z b * ch ((fr b : ZMod p) * c)).re : ℝ)) : ℂ) *
        ((p : ℂ) / 2 * ch (-((fr b0 : ZMod p) * c))) =
      ∑ b, ((4 / (p : ℝ) ^ 2 * (z b * ch ((fr b : ZMod p) * c)).re : ℝ) : ℂ) *
        ((p : ℂ) / 2 * ch (-((fr b0 : ZMod p) * c))) := by
    intro c
    rw [Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [j4b_gam_sum]
  rw [Finset.sum_add_distrib]
  have hfi : ∀ b : Fin n, ((fr b : ZMod p) = fr b0) ↔ b = b0 :=
    fun b => ⟨fr_inj hpn, fun e => e ▸ rfl⟩
  have hneg : ∀ b : Fin n, ¬ (-(fr b : ZMod p) = fr b0) :=
    fun b e => fr_ne_neg hpn b0 b e.symm
  simp only [hfi, hneg, if_false, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The read-out of `γ` whose unit vector is `r e_j − s e_js`, with `j, js` pure of class `b`
and `P^b_j = aη`, `P^b_js = a'η`: it is a real multiple of `η` placed at `b`. -/
private lemma j4b_L_pair {n : ℕ} (hpn : p = 2 * n + 1) (h : IsExactFitP p H x y V) {b : Fin n}
    {j js : Fin H} (hj : PureAt x y j (fr b)) (hjs : PureAt x y js (fr b)) {η : ℂ} {a a' : ℝ}
    (ha : F (x j) (fr b) * F (y j) (fr b) = a * η)
    (ha' : F (x js) (fr b) * F (y js) (fr b) = a' * η) (r s : ℝ) (γ : ZMod p → ℝ)
    (hγ : ∀ i, (if i = j then r else 0) - (if i = js then s else 0) = ∑ c, γ c * V c i) :
    j4b_L n γ = (r * a - s * a') • Pi.single b η := by
  funext b''
  rw [j4b_L_apply, j4b_L_eq h (fr_ne_zero hpn b'') γ
    (fun i => (if i = j then r else 0) - (if i = js then s else 0)) hγ]
  have hsum : ∀ P : Fin H → ℂ,
      ∑ i, (((if i = j then r else 0) - (if i = js then s else 0) : ℝ) : ℂ) * P i =
        r * P j - s * P js := by
    intro P
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
  rw [hsum (fun i => F (x i) (fr b'') * F (y i) (fr b''))]
  by_cases hb : b'' = b
  · subst hb
    rw [ha, ha']
    simp only [Pi.smul_apply, Pi.single_eq_same, Complex.real_smul]
    push_cast
    ring
  · rw [j4b_P_zero hpn hj hb, j4b_P_zero hpn hjs hb]
    simp [hb]

-- `hbb : b ≠ b'` is part of the interface but unused: the count also fails when `b = b'`.
set_option linter.unusedVariables false in
def GoodFreq {n : ℕ} (b : Fin n) : Prop :=
  (2 : ZMod p) * fr b ≠ 0 ∧ (3 : ZMod p) * fr b ≠ 0 ∧ (4 : ZMod p) * fr b ≠ 0

theorem tcl {n : ℕ} (hpn : p = 2 * n + 1)
    (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0) (hB : CaseB x y j0)
    {b b' : Fin n} (hbb : b ≠ b') (hgb : GoodFreq (p := p) b) (hgb' : GoodFreq (p := p) b')
    {J J' : Finset (Fin H)} (hdisj : Disjoint J J')
    (hJ : J.card = 3) (hJ' : J'.card = 3)
    (hJp : ∀ j ∈ J, PureAt x y j (fr b) ∧ Live x y j (fr b))
    (hJ'p : ∀ j ∈ J', PureAt x y j (fr b') ∧ Live x y j (fr b'))
    (hS : SpansDiag x y J (fr b)) (hS' : SpansDiag x y J' (fr b')) :
    False := by
  classical
  have hk : (fr b : ZMod p) ≠ 0 := fr_ne_zero hpn b
  obtain ⟨h2, h3, h4⟩ := hgb
  have hk' : (fr b' : ZMod p) ≠ 0 := fr_ne_zero hpn b'
  obtain ⟨h2', h3', h4'⟩ := hgb'
  obtain ⟨η, -, hJη⟩ := j4b_line_J h hj0 hB hk h2 h3 h4 hJ hJp hS
  obtain ⟨η', -, hJη'⟩ := j4b_line_J h hj0 hB hk' h2' h3' h4' hJ' hJ'p hS'
  obtain ⟨ε, hε⟩ := collinear_of_spansDiag h2 hJ (fun j hj => (hJp j hj).2) hS
  obtain ⟨ε', hε'⟩ := collinear_of_spansDiag h2' hJ' (fun j hj => (hJ'p j hj).2) hS'
  have hdj : ∀ j ∈ J, j ∉ J' := fun j hj => Finset.disjoint_left.mp hdisj hj
  obtain ⟨j1, j2, j3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hJ
  obtain ⟨i1, i2, i3, g12, g13, g23, rfl⟩ := Finset.card_eq_three.mp hJ'
  have m1 : j1 ∈ ({j1, j2, j3} : Finset (Fin H)) := by simp
  have m2 : j2 ∈ ({j1, j2, j3} : Finset (Fin H)) := by simp
  have m3 : j3 ∈ ({j1, j2, j3} : Finset (Fin H)) := by simp
  have n1 : i1 ∈ ({i1, i2, i3} : Finset (Fin H)) := by simp
  have n2 : i2 ∈ ({i1, i2, i3} : Finset (Fin H)) := by simp
  have n3 : i3 ∈ ({i1, i2, i3} : Finset (Fin H)) := by simp
  obtain ⟨t1, ht1, hN1⟩ := hε j1 m1
  obtain ⟨t2, -, hN2⟩ := hε j2 m2
  obtain ⟨t3, -, hN3⟩ := hε j3 m3
  obtain ⟨s1, hs1, hM1⟩ := hε' i1 n1
  obtain ⟨s2, -, hM2⟩ := hε' i2 n2
  obtain ⟨s3, -, hM3⟩ := hε' i3 n3
  -- four vectors of `K_b ⊕ K_b'`, each in `S = span{V_c}` (graph property)
  obtain ⟨γ1, hγ1⟩ := caseB_span h hj0 hB _
    (offZero_pair (hJp j1 m1).1 (hJp j2 m2).1 t2 t1 (by rw [hN1, hN2]; ring))
  obtain ⟨γ2, hγ2⟩ := caseB_span h hj0 hB _
    (offZero_pair (hJp j1 m1).1 (hJp j3 m3).1 t3 t1 (by rw [hN1, hN3]; ring))
  obtain ⟨γ3, hγ3⟩ := caseB_span h hj0 hB _
    (offZero_pair (hJ'p i1 n1).1 (hJ'p i2 n2).1 s2 s1 (by rw [hM1, hM2]; ring))
  obtain ⟨γ4, hγ4⟩ := caseB_span h hj0 hB _
    (offZero_pair (hJ'p i1 n1).1 (hJ'p i3 n3).1 s3 s1 (by rw [hM1, hM3]; ring))
  obtain ⟨a1, ha1⟩ := hJη j1 m1
  obtain ⟨a2, ha2⟩ := hJη j2 m2
  obtain ⟨a3, ha3⟩ := hJη j3 m3
  obtain ⟨c1, hc1⟩ := hJη' i1 n1
  obtain ⟨c2, hc2⟩ := hJη' i2 n2
  obtain ⟨c3, hc3⟩ := hJη' i3 n3
  -- `E = ℝη_b ⊕ ℝη_b'` contains the read-out of all four
  let E : Submodule ℝ (Fin n → ℂ) := Submodule.span ℝ (Set.range ![Pi.single b η, Pi.single b' η'])
  have hE1 : Pi.single b η ∈ E := Submodule.subset_span ⟨0, by simp⟩
  have hE2 : Pi.single b' η' ∈ E := Submodule.subset_span ⟨1, by simp⟩
  have hL1 : j4b_L n γ1 ∈ E := by
    rw [j4b_L_pair hpn h (hJp j1 m1).1 (hJp j2 m2).1 ha1 ha2 t2 t1 γ1 hγ1]
    exact E.smul_mem _ hE1
  have hL2 : j4b_L n γ2 ∈ E := by
    rw [j4b_L_pair hpn h (hJp j1 m1).1 (hJp j3 m3).1 ha1 ha3 t3 t1 γ2 hγ2]
    exact E.smul_mem _ hE1
  have hL3 : j4b_L n γ3 ∈ E := by
    rw [j4b_L_pair hpn h (hJ'p i1 n1).1 (hJ'p i2 n2).1 hc1 hc2 s2 s1 γ3 hγ3]
    exact E.smul_mem _ hE2
  have hL4 : j4b_L n γ4 ∈ E := by
    rw [j4b_L_pair hpn h (hJ'p i1 n1).1 (hJ'p i3 n3).1 hc1 hc3 s3 s1 γ4 hγ4]
    exact E.smul_mem _ hE2
  let K : Submodule ℝ (ZMod p → ℝ) := Submodule.span ℝ (Set.range ![γ1, γ2, γ3, γ4])
  have hKE : ∀ v ∈ K, j4b_L n v ∈ E := by
    have hle : K ≤ E.comap (j4b_L n) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hL1
      · exact hL2
      · exact hL3
      · exact hL4
    exact fun v hv => hle hv
  -- the four vectors are independent: test at `j2, j3, i2, i3`
  have hli : LinearIndependent ℝ ![γ1, γ2, γ3, γ4] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc : ∀ c, g 0 * γ1 c + g 1 * γ2 c + g 2 * γ3 c + g 3 * γ4 c = 0 := by
      intro c
      have := congrFun hg c
      simpa [Fin.sum_univ_four, add_assoc] using this
    have key : ∀ j, g 0 * ((if j = j1 then t2 else 0) - (if j = j2 then t1 else 0)) +
        g 1 * ((if j = j1 then t3 else 0) - (if j = j3 then t1 else 0)) +
        g 2 * ((if j = i1 then s2 else 0) - (if j = i2 then s1 else 0)) +
        g 3 * ((if j = i1 then s3 else 0) - (if j = i3 then s1 else 0)) = 0 := by
      intro j
      rw [hγ1 j, hγ2 j, hγ3 j, hγ4 j]
      have e : g 0 * ∑ c, γ1 c * V c j + g 1 * ∑ c, γ2 c * V c j + g 2 * ∑ c, γ3 c * V c j +
          g 3 * ∑ c, γ4 c * V c j =
          ∑ c, (g 0 * γ1 c + g 1 * γ2 c + g 2 * γ3 c + g 3 * γ4 c) * V c j := by
        simp only [Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [e]
      simp [hc]
    have d2 := hdj j2 m2
    have d3 := hdj j3 m3
    have d1' := hdj j1 m1
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at d2 d3 d1'
    have e0 := key j2
    have e1 := key j3
    have e2 := key i2
    have e3 := key i3
    simp [Ne.symm h12, h23, d2.1, d2.2.1, d2.2.2] at e0
    simp [Ne.symm h13, Ne.symm h23, d3.1, d3.2.1, d3.2.2] at e1
    simp [Ne.symm d1'.2.1, Ne.symm d2.2.1, Ne.symm d3.2.1, Ne.symm g12, g23] at e2
    simp [Ne.symm d1'.2.2, Ne.symm d2.2.2, Ne.symm d3.2.2, Ne.symm g13, Ne.symm g23] at e3
    intro i
    fin_cases i
    · exact (e0.resolve_right ht1)
    · exact (e1.resolve_right ht1)
    · exact (e2.resolve_right hs1)
    · exact (e3.resolve_right hs1)
  have hK : Module.finrank ℝ K = 4 := by
    have h' := finrank_span_eq_card hli
    rw [Fintype.card_fin] at h'
    exact h'
  have hE : Module.finrank ℝ E ≤ 2 := by
    have h' := finrank_range_le_card (R := ℝ) ![(Pi.single b η : Fin n → ℂ), Pi.single b' η']
    rw [Fintype.card_fin] at h'
    exact h'
  have hR : Module.finrank ℝ (LinearMap.range (j4b_L (p := p) n)) = 2 * n := by
    rw [LinearMap.range_eq_top.mpr (j4b_L_surj hpn), finrank_top, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have hV : Module.finrank ℝ (ZMod p → ℝ) = 2 * n + 1 := by
    rw [Module.finrank_fintype_fun_eq_card, ZMod.card, hpn]
  have := rank_count (j4b_L n) K E hKE
  omega

theorem iso {n : ℕ} (hpn : p = 2 * n + 1)
    (h : IsExactFitP p H x y V) {j0 : Fin H} (hj0 : wv V j0 ≠ 0) (hB : CaseB x y j0)
    {c : Fin n} (hgc : GoodFreq (p := p) c) {J : Finset (Fin H)} (hJ : J.card = 3)
    (hJp : ∀ j ∈ J, PureAt x y j (fr c) ∧ Live x y j (fr c)) (hS : SpansDiag x y J (fr c))
    (hact : ∀ j, j ≠ j0 → F (x j) (fr c) * F (y j) (fr c) ≠ 0 → j ∈ J) :
    False := by
  have hk : (fr c : ZMod p) ≠ 0 := fr_ne_zero hpn c
  obtain ⟨h2, h3, h4⟩ := hgc
  obtain ⟨η, -, hJη⟩ := j4b_line_J h hj0 hB hk h2 h3 h4 hJ hJp hS
  -- every unit other than `j0` has `P^c ∈ ℝη` (inactive ones have `P^c = 0`)
  have hoff : ∀ j, j ≠ j0 → ∃ a : ℝ, F (x j) (fr c) * F (y j) (fr c) = a * η := by
    intro j hj
    by_cases hP : F (x j) (fr c) * F (y j) (fr c) = 0
    · exact ⟨0, by rw [hP]; simp⟩
    · exact hJη j (hact j hj hP)
  -- and so does `j0`, from `P(w) = 0` (F2) and `w_{j0} ≠ 0`
  have hall : ∀ j, ∃ a : ℝ, F (x j) (fr c) * F (y j) (fr c) = a * η := by
    intro j
    by_cases hj : j = j0
    · rw [hj]
      choose! a ha using hoff
      have hw := fit_w_data h hk hk
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hw
      have hs : ∑ i ∈ Finset.univ.erase j0, (wv V i : ℂ) * (F (x i) (fr c) * F (y i) (fr c)) =
          ((∑ i ∈ Finset.univ.erase j0, wv V i * a i : ℝ) : ℂ) * η := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ha i (Finset.ne_of_mem_erase hi)]
        ring
      rw [hs] at hw
      have hw0 : (wv V j0 : ℂ) ≠ 0 := by exact_mod_cast hj0
      refine ⟨-(∑ i ∈ Finset.univ.erase j0, wv V i * a i) / wv V j0, ?_⟩
      rw [Complex.ofReal_div, Complex.ofReal_neg, div_mul_eq_mul_div, eq_div_iff hw0]
      linear_combination hw
    · exact hoff j hj
  choose a ha using hall
  refine no_fit_of_line h hk h2 fun j js _ hPjs => ?_
  have has : (a js : ℂ) ≠ 0 := by
    intro e
    apply hPjs
    rw [ha js, e, zero_mul]
  refine ⟨a j / a js, ?_⟩
  rw [ha j, ha js]
  push_cast
  field_simp

end Kills

end MAIS.O62.FitTools

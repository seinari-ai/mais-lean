/-
Adapted from Mitchell Owen's Lean 4 formalization of `H_min(5) = 8`, `H_min(7) = 12` and `H_min(p) ≥ (3p+1)/2`
(MAIS issue #2, attachment `mais-o62-followup-v2.zip`), module `Philos.MAIS.O62Hmin7`
(Owen's proof of `H_min(7) ≥ 12`). About 58% of the lines of this file come from that module.
Retained from `O62Hmin7`, with the namespace renamed to `MAIS.O62LowerBound2`: the whole `section Translate`
(`bfun_single`, `bfun_sgl`, `re_re_sum`, `sep4`, `sum_push`, `sum_re_weight`, `indep_of_caseB`,
`pureAt_of_pure`, `live_of_comp`, `comp_of_active`, `spansDiag_of_CDec`) and the structure of the main argument.
Changes and additions (modified by Seinari, Talya Klinger): Owen's `caseB_false`, `no_fit_eleven`, `no_fit_seven` (for `p = 7`) are
generalized to every odd `p ≥ 7` (`caseB_false_gen`, `no_fit_3n_plus_2`, `no_fit_general_exactFitP`) using
`GoodFreq`, `CaseAGen` and `LemmaSGen`; new: `section GoodFreqFacts`, the bridge `isExactFitP_of_fits` to
`MAIS.O62Upper.Fits`, and the corollaries `no_fit_general`, `hmin_ge_three_halves_plus_three`,
`not_fits_nine_fourteen`, `hmin_nine_ge_fifteen`, `hmin_nine_bracket`, `not_fits_seven_eleven`.
Owen's code is used under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS
repository, from https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666.
References in the comments below to blueprint, hand-proof, spike or experiment files are to that project.
-/
/-
# MAIS-O62: General lower bound `H_min(p) ≥ (3p + 3)/2` for ALL odd `p ≥ 7` (composite included)

Generalizes Mitchell Owen's `H_min(7) ≥ 12` proof to every odd `p ≥ 7` (including composite moduli
such as `p = 9, 15, ...`), improving the general odd-`p` lower bound from `(3p + 1)/2` to `(3p + 3)/2`.

Main results (0 `sorry`, standard axioms only):
* `no_fit_general_exactFitP`: For every odd `p ≥ 7` and `2 * H ≤ 3 * p + 1`, `¬ IsExactFitP p H x y V`.
* `no_fit_general`: For every odd `p ≥ 7` and `2 * H ≤ 3 * p + 1`, `¬ Fits p H` (using the
  exact fit predicate `Fits` of MAIS-O62, defined in `O62Upper.lean`).
* `hmin_ge_three_halves_plus_three`: `7 ≤ p → Odd p → Fits p H → 3 * p + 3 ≤ 2 * H`.
* `not_fits_nine_fourteen`: `¬ Fits 9 14` (hence `H_min(9) ≥ 15`).
* `hmin_nine_bracket`: `Fits 9 16 ∧ ¬ Fits 9 14` (narrowing `H_min(9)` to `{15, 16}`).
* `not_fits_seven_eleven`: `¬ Fits 7 11` (recovering `H_min(7) ≥ 12`).
-/
import Mathlib
import MAIS.O62.CMulRank
import MAIS.O62.LowerBound
import MAIS.O62.FitTools
import MAIS.O62.CaseAGen
import MAIS.O62.LemmaSGen
import MAIS.O62.O62Upper

namespace MAIS.O62LowerBound2

open Finset ComplexConjugate
open MAIS.O62.CMulRank MAIS.O62.LowerBound MAIS.O62.FitTools
  MAIS.O62.CaseAGen MAIS.O62.LemmaSGen MAIS.O62Upper

section Translate

private lemma bfun_single {p : ℕ} {n : ℕ} {ι : Type*} (X : ι → ZMod p → ℂ) (i : ι) (b : Fin n)
    (s : ℂ) : bfun (n := n) X i (Pi.single b s) = (s * X i (fr b)).re := by
  simp only [bfun, reFun_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private lemma bfun_sgl {p : ℕ} {n : ℕ} {ι : Type*} (X : ι → ZMod p → ℂ) (i : ι) (b : Fin n)
    (s : ℂ) : (bfun (n := n) X i).comp (sgl b) s = (s * X i (fr b)).re := by
  rw [LinearMap.comp_apply, LinearMap.single_apply]
  exact bfun_single X i b s

private lemma re_re_sum {ι : Type*} (S : Finset ι) (X Y w : ι → ℂ) (s t : ℂ) :
    ∑ i ∈ S, (((s * X i).re * (t * Y i).re : ℝ) : ℂ) * w i =
      (s * t * ∑ i ∈ S, w i * (X i * Y i) + s * conj t * ∑ i ∈ S, w i * (X i * conj (Y i)) +
        conj s * t * ∑ i ∈ S, w i * (conj (X i) * Y i) +
        conj s * conj t * ∑ i ∈ S, w i * (conj (X i) * conj (Y i))) / 4 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, Complex.re_eq_add_conj, Complex.re_eq_add_conj]
  simp only [map_mul]
  ring

private lemma sep4 {K P Q R T : ℂ}
    (h : ∀ s t : ℂ, s * t * K = s * t * P + s * conj t * Q + conj s * t * R + conj s * conj t * T) :
    P = K ∧ Q = 0 ∧ R = 0 ∧ T = 0 := by
  have e1 := h 1 1
  have e2 := h 1 Complex.I
  have e3 := h Complex.I 1
  have e4 := h Complex.I Complex.I
  simp only [map_one, Complex.conj_I, one_mul, mul_one, mul_neg, neg_mul, Complex.I_mul_I,
    neg_neg] at e1 e2 e3 e4
  have e2' : K = P - Q + R - T := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination e2
  have e3' : K = P + Q - R - T := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(e1 + e2' + e3' - e4) / 4
  · linear_combination (-e1 + e2' - e3' - e4) / 4
  · linear_combination (-e1 - e2' + e3' - e4) / 4
  · linear_combination (-e1 + e2' + e3' + e4) / 4

private lemma sum_push {H : ℕ} {j0 : Fin H} (J : Finset {j : Fin H // j ≠ j0})
    (a : {j : Fin H // j ≠ j0} → ℝ) (G : Fin H → ℂ) :
    ∑ j, (((∑ i ∈ J, if i.1 = j then a i else 0 : ℝ)) : ℂ) * G j = ∑ i ∈ J, (a i : ℂ) * G i.1 := by
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private lemma sum_re_weight {ι : Type*} (S : Finset ι) (lam : ℂ) (w A B : ι → ℂ) :
    ∑ i ∈ S, (((lam * w i).re : ℝ) : ℂ) * (A i * B i) =
      (lam * ∑ i ∈ S, w i * (A i * B i) +
        conj lam * conj (∑ i ∈ S, w i * (conj (A i) * conj (B i)))) / 2 := by
  rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_eq_add_conj]
  simp only [map_mul, Complex.conj_conj]
  ring

variable {p : ℕ} [NeZero p] {H : ℕ} {x y : Fin H → ZMod p → ℝ} {n : ℕ} {j0 : Fin H}

lemma indep_of_caseB (hpn : p = 2 * n + 1) (hB : CaseB x y j0) :
    RankOneIndep (n := n) (bfun (fun j : {j : Fin H // j ≠ j0} => F (x j.1)))
      (bfun (fun j : {j : Fin H // j ≠ j0} => F (y j.1))) := by
  classical
  intro c hc
  set d : Fin H → ℝ := fun j => if h : j = j0 then 0 else c ⟨j, h⟩ with hd_def
  have hdj0 : d j0 = 0 := by simp [hd_def]
  have hcomp : ∀ b b' : Fin n,
      ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (F (x i.1) (fr b) * F (y i.1) (fr b')) = 0 ∧
      ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (F (x i.1) (fr b) * conj (F (y i.1) (fr b'))) = 0 ∧
      ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (conj (F (x i.1) (fr b)) * F (y i.1) (fr b')) = 0 ∧
      ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) *
        (conj (F (x i.1) (fr b)) * conj (F (y i.1) (fr b'))) = 0 := by
    intro b b'
    have key := sep4 (K := 0)
      (P := ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (F (x i.1) (fr b) * F (y i.1) (fr b')))
      (Q := ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (F (x i.1) (fr b) * conj (F (y i.1) (fr b'))))
      (R := ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (conj (F (x i.1) (fr b)) * F (y i.1) (fr b')))
      (T := ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) *
        (conj (F (x i.1) (fr b)) * conj (F (y i.1) (fr b')))) (fun s t => by
      have h0 := congrArg (fun r : ℝ => (r : ℂ)) (hc (Pi.single b s) (Pi.single b' t))
      simp only [bfun_single, Complex.ofReal_sum, Complex.ofReal_zero] at h0
      have h1 := re_re_sum Finset.univ (fun i : {j : Fin H // j ≠ j0} => F (x i.1) (fr b))
        (fun i => F (y i.1) (fr b')) (fun i => (c i : ℂ)) s t
      have h2 : ∑ i : {j : Fin H // j ≠ j0},
          (((s * F (x i.1) (fr b)).re * (t * F (y i.1) (fr b')).re : ℝ) : ℂ) * (c i : ℂ) = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      rw [h2] at h1
      linear_combination 4 * h1)
    exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2⟩
  have hZ : ZeroData x y d := by
    intro k l hk hl
    rw [← sum_subtype_of_zero (fun j => j ≠ j0)
      (fun j => (d j : ℂ) * (F (x j) k * F (y j) l))
      (fun j hj => by rw [not_not] at hj; subst hj; rw [hdj0, Complex.ofReal_zero, zero_mul])]
    have hdc : ∀ i : {j : Fin H // j ≠ j0}, d i.1 = c i := fun i => by simp [hd_def, i.2]
    have hsum : ∀ k l : ZMod p, ∑ i : {j : Fin H // j ≠ j0},
        (d i.1 : ℂ) * (F (x i.1) k * F (y i.1) l) =
        ∑ i : {j : Fin H // j ≠ j0}, (c i : ℂ) * (F (x i.1) k * F (y i.1) l) :=
      fun k l => Finset.sum_congr rfl fun i _ => by rw [hdc]
    rw [hsum]
    obtain ⟨b, hb⟩ := exists_fr hpn hk
    obtain ⟨b', hb'⟩ := exists_fr hpn hl
    obtain ⟨h1, h2, h3, h4⟩ := hcomp b b'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> (try simp only [F_neg]) <;> assumption
  have hd0 := hB d hdj0 hZ
  funext i
  have := congrFun hd0 i.1
  simpa [hd_def, i.2] using this

lemma pureAt_of_pure (hpn : p = 2 * n + 1) (i : {j : Fin H // j ≠ j0}) (b : Fin n)
    (hx : MAIS.O62.CMulRank.Pure (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) i) b)
    (hy : MAIS.O62.CMulRank.Pure (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (y j.1)) i) b) :
    PureAt x y i.1 (fr b) :=
  ⟨fun _ hk hG => pure_freq hpn (F (x i.1)) (F_neg _) b hx hk hG,
    fun _ hk hG => pure_freq hpn (F (y i.1)) (F_neg _) b hy hk hG⟩

lemma live_of_comp (i : {j : Fin H // j ≠ j0}) (b : Fin n)
    (hx : (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) i).comp (sgl b) ≠ 0)
    (hy : (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (y j.1)) i).comp (sgl b) ≠ 0) :
    Live x y i.1 (fr b) := by
  refine ⟨fun h0 => hx ?_, fun h0 => hy ?_⟩ <;>
  · ext s
    rw [bfun_sgl]
    simp [h0]

lemma comp_of_active (i : {j : Fin H // j ≠ j0}) (b : Fin n)
    (hP : F (x i.1) (fr b) * F (y i.1) (fr b) ≠ 0) :
    (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) i).comp (sgl b) ≠ 0 ∧
      (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (y j.1)) i).comp (sgl b) ≠ 0 := by
  have key : ∀ G : ZMod p → ℂ, G (fr b) ≠ 0 →
      (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => if j = i then G else 0) i).comp (sgl b)
        ≠ 0 := by
    intro G hG h0
    have := LinearMap.congr_fun h0 (conj (G (fr b)))
    rw [bfun_sgl, LinearMap.zero_apply, if_pos rfl, mul_comm, Complex.mul_conj,
      Complex.ofReal_re] at this
    exact hG (Complex.normSq_eq_zero.mp this)
  have hx := left_ne_zero_of_mul hP
  have hy := right_ne_zero_of_mul hP
  refine ⟨fun h0 => key _ hx ?_, fun h0 => key _ hy ?_⟩ <;>
  · ext s
    have := LinearMap.congr_fun h0 s
    rw [bfun_sgl] at this ⊢
    simpa using this

lemma spansDiag_of_CDec (J : Finset {j : Fin H // j ≠ j0}) (b : Fin n)
    (w : {j : Fin H // j ≠ j0} → Fin n → ℂ)
    (hC : CDec J (fun i => (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (x j.1)) i).comp
        (sgl b))
      (fun i => (bfun (n := n) (fun j : {j : Fin H // j ≠ j0} => F (y j.1)) i).comp (sgl b))
      (fun i => w i b)) :
    SpansDiag x y (J.map (Function.Embedding.subtype _)) (fr b) := by
  classical
  set P := ∑ i ∈ J, w i b * (F (x i.1) (fr b) * F (y i.1) (fr b)) with hP_def
  set Q := ∑ i ∈ J, w i b * (F (x i.1) (fr b) * conj (F (y i.1) (fr b))) with hQ_def
  set R := ∑ i ∈ J, w i b * (conj (F (x i.1) (fr b)) * F (y i.1) (fr b)) with hR_def
  set T := ∑ i ∈ J, w i b * (conj (F (x i.1) (fr b)) * conj (F (y i.1) (fr b))) with hT_def
  have key := sep4 (K := 4) (P := P) (Q := Q) (R := R) (T := T) (fun s t => by
    have h0 := hC s t
    simp only [bfun_sgl] at h0
    have h1 := re_re_sum J (fun i : {j : Fin H // j ≠ j0} => F (x i.1) (fr b))
      (fun i => F (y i.1) (fr b)) (fun i => w i b) s t
    rw [← h0] at h1
    linear_combination 4 * h1)
  obtain ⟨hP, hQ, hR, hT⟩ := key
  intro c
  set lam : ℂ := (p : ℂ) / 4 * ch (-(fr b * c)) with hlam
  refine ⟨fun j => ∑ i ∈ J, if i.1 = j then (lam * w i b).re else 0, ?_, ?_, ?_⟩
  · intro j hj
    refine Finset.sum_eq_zero fun i hi => if_neg fun e => hj ?_
    exact Finset.mem_map.mpr ⟨i, hi, e⟩
  · rw [sum_push J (fun i => (lam * w i b).re) (fun j => F (x j) (fr b) * F (y j) (fr b)),
      sum_re_weight, ← hP_def, ← hT_def, hP, hT, map_zero, mul_zero, add_zero, hlam]
    ring
  · simp_rw [F_neg]
    rw [sum_push J (fun i => (lam * w i b).re)
        (fun j => F (x j) (fr b) * conj (F (y j) (fr b))),
      sum_re_weight]
    simp only [Complex.conj_conj]
    rw [← hQ_def, ← hR_def, hQ, hR, map_zero, mul_zero, mul_zero, add_zero, zero_div]

end Translate

section GoodFreqFacts

/-- For odd `p = 2n + 1`, `¬ GoodFreq b` forces `3 * (b.1 + 1) = p`. -/
private lemma eq_p_of_not_goodFreq {p n : ℕ} (hpn : p = 2 * n + 1) (b : Fin n)
    (hnb : ¬ GoodFreq (p := p) b) : 3 * (b.1 + 1) = p := by
  have h2 : (2 : ZMod p) * fr b ≠ 0 := by
    intro h0
    have h0' : ((2 * (b.1 + 1) : ℕ) : ZMod p) = 0 := by
      simpa [fr, Nat.cast_mul, Nat.cast_add] using h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h0'
  have h4 : (4 : ZMod p) * fr b ≠ 0 := by
    intro h0
    have h0' : ((4 * (b.1 + 1) : ℕ) : ZMod p) = 0 := by
      simpa [fr, Nat.cast_mul, Nat.cast_add] using h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have hcop : Nat.Coprime p 4 := by
      have h2c : Nat.Coprime p 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h2c.mul_right h2c
    have hdvd : p ∣ b.1 + 1 := hcop.dvd_of_dvd_mul_left h0'
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have h3 : (3 : ZMod p) * fr b = 0 := by
    by_contra h3ne
    exact hnb ⟨h2, h3ne, h4⟩
  have h3' : ((3 * (b.1 + 1) : ℕ) : ZMod p) = 0 := by
    simpa [fr, Nat.cast_mul, Nat.cast_add] using h3
  rw [ZMod.natCast_eq_zero_iff] at h3'
  obtain ⟨q, hq⟩ := h3'
  have hq1 : q = 1 := by
    have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
    rcases this with rfl | rfl | hq2
    · omega
    · rfl
    · nlinarith [b.2]
  subst hq1
  omega

private lemma goodFreq_uniq {p n : ℕ} (hpn : p = 2 * n + 1) :
    ∀ b₁ b₂ : Fin n, ¬ GoodFreq (p := p) b₁ → ¬ GoodFreq (p := p) b₂ → b₁ = b₂ := by
  intro b₁ b₂ h1 h2
  have e1 := eq_p_of_not_goodFreq hpn b₁ h1
  have e2 := eq_p_of_not_goodFreq hpn b₂ h2
  exact Fin.ext (by omega)

private lemma goodFreq_bad_ge_four {p n : ℕ} (hpn : p = 2 * n + 1) (hp7 : 7 ≤ p) :
    (∃ b : Fin n, ¬ GoodFreq (p := p) b) → 4 ≤ n := by
  rintro ⟨b, hb⟩
  have e := eq_p_of_not_goodFreq hpn b hb
  omega

end GoodFreqFacts

section Main

theorem caseB_false_gen {p n : ℕ} [NeZero p] (hpn : p = 2 * n + 1) (hp7 : 7 ≤ p)
    {x y : Fin (3 * n + 2) → ZMod p → ℝ} {V : ZMod p → Fin (3 * n + 2) → ℝ}
    (h : IsExactFitP p (3 * n + 2) x y V) {j0 : Fin (3 * n + 2)} (hj0 : wv V j0 ≠ 0)
    (hB : CaseB x y j0) : False := by
  have hn3 : 3 ≤ n := by omega
  have h0 : ∀ j c, ¬ (j ≠ j0) → zv V j0 j c = 0 := by
    intro j c hj
    rw [not_not] at hj
    subst hj
    exact zv_self hj0 c
  have hd := decData_restrict (fun j => j ≠ j0) (fit_z_data (j0 := j0) h) h0
  have hBr := bridge (n := n) hpn (fun j : {j : Fin (3 * n + 2) // j ≠ j0} => F (x j.1))
    (fun j => F (y j.1)) (fun j k => F_neg _ _) _ hd
  have hcard : Fintype.card {j : Fin (3 * n + 2) // j ≠ j0} = 3 * n + 1 := by
    rw [card_ne]; omega
  have hind := indep_of_caseB (n := n) hpn hB
  rcases lemmaS_good (Good := GoodFreq (p := p)) hn3 (goodFreq_uniq hpn)
      (goodFreq_bad_ge_four hpn hp7) hBr hcard hind with
    ⟨b, b', J, J', hbb, hgb, hgb', hdisj, ⟨hJ3, hJp, hJC⟩, ⟨hJ'3, hJ'p, hJ'C⟩⟩ |
    ⟨c, J, hgc, ⟨hJ3, hJp, hJC⟩, hact⟩
  · refine tcl (n := n) hpn h hj0 hB hbb hgb hgb'
      (J := J.map (Function.Embedding.subtype _)) (J' := J'.map (Function.Embedding.subtype _))
      ((Finset.disjoint_map _).mpr hdisj) (by rw [Finset.card_map, hJ3])
      (by rw [Finset.card_map, hJ'3]) ?_ ?_ (spansDiag_of_CDec J b _ hJC)
      (spansDiag_of_CDec J' b' _ hJ'C)
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨h1, h2, h3, h4⟩ := hJp i hi
      exact ⟨pureAt_of_pure hpn i b h1 h2, live_of_comp i b h3 h4⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨h1, h2, h3, h4⟩ := hJ'p i hi
      exact ⟨pureAt_of_pure hpn i b' h1 h2, live_of_comp i b' h3 h4⟩
  · refine iso (n := n) hpn h hj0 hB hgc
      (J := J.map (Function.Embedding.subtype _)) (by rw [Finset.card_map, hJ3]) ?_
      (spansDiag_of_CDec J c _ hJC) ?_
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨h1, h2, h3, h4⟩ := hJp i hi
      exact ⟨pureAt_of_pure hpn i c h1 h2, live_of_comp i c h3 h4⟩
    · intro j hj hP
      obtain ⟨h1, h2⟩ := comp_of_active (n := n) ⟨j, hj⟩ c hP
      exact Finset.mem_map.mpr ⟨⟨j, hj⟩, hact _ h1 h2, rfl⟩

/-- No exact fit of width `3n + 2` exists for odd `p = 2n + 1 ≥ 7`. -/
theorem no_fit_3n_plus_2 {p n : ℕ} [NeZero p] (hpn : p = 2 * n + 1) (hp7 : 7 ≤ p)
    (x y : Fin (3 * n + 2) → ZMod p → ℝ) (V : ZMod p → Fin (3 * n + 2) → ℝ) :
    ¬ IsExactFitP p (3 * n + 2) x y V := by
  intro h
  obtain ⟨j0, hj0⟩ := fit_exists_j0 h
  by_cases hB : CaseB x y j0
  · exact caseB_false_gen hpn hp7 h hj0 hB
  · unfold CaseB at hB
    push Not at hB
    obtain ⟨d, hd0, hdz, hd⟩ := hB
    obtain ⟨i1, hi1⟩ : ∃ i1, d i1 ≠ 0 := by
      by_contra hc; push Not at hc; exact hd (funext hc)
    exact caseA_false_gen hpn hp7 le_rfl h hj0 hd0 hi1 hdz

/-- **Main lower bound (in `IsExactFitP` form).** For every odd `p ≥ 7` (composite included) and
every width `H` with `2 * H ≤ 3 * p + 1` (i.e., `H ≤ (3p + 1)/2`), no exact fit exists. -/
theorem no_fit_general_exactFitP (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) (H : ℕ)
    (hH : 2 * H ≤ 3 * p + 1) (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ) :
    ¬ IsExactFitP p H x y V := by
  intro h
  obtain ⟨n, hpn⟩ := hodd
  have : NeZero p := ⟨by omega⟩
  rcases Nat.lt_or_ge H (3 * n + 2) with hlt | hge
  · exact no_fit p (by omega) ⟨n, hpn⟩ H (by omega) x y V h
  · have hHeq : H = 3 * n + 2 := by omega
    subst hHeq
    exact no_fit_3n_plus_2 hpn hp x y V h

/-- Bridge from `MAIS.O62Upper.Fits` to `IsExactFitP`. -/
lemma isExactFitP_of_fits {p H : ℕ} (h : Fits p H) :
    ∃ (x y : Fin H → ZMod p → ℝ) (V : ZMod p → Fin H → ℝ), IsExactFitP p H x y V := by
  rcases h with ⟨u, v, w, hfit⟩
  exact ⟨u, v, fun c j => w j c, fun a b c => hfit a b c⟩

/-- **Main lower bound (in `Fits` form).** For every odd `p ≥ 7` (composite included),
no quadratic network of width `H ≤ (3p + 1)/2` computes addition mod `p` exactly. -/
theorem no_fit_general (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) (H : ℕ)
    (hH : 2 * H ≤ 3 * p + 1) : ¬ Fits p H := by
  intro h
  obtain ⟨x, y, V, hfit⟩ := isExactFitP_of_fits h
  exact no_fit_general_exactFitP p hp hodd H hH x y V hfit

/-- Equivalent inequality form: `H_min(p) ≥ (3p + 3)/2` for every odd `p ≥ 7`. -/
theorem hmin_ge_three_halves_plus_three (p : ℕ) (hp : 7 ≤ p) (hodd : Odd p) (H : ℕ)
    (h : Fits p H) : 3 * p + 3 ≤ 2 * H := by
  by_contra hc
  obtain ⟨n, rfl⟩ := hodd
  exact no_fit_general (2 * n + 1) hp ⟨n, rfl⟩ H (by omega) h

/-- At `p = 9`, no width-14 fit exists (`H_min(9) ≥ 15`). -/
theorem not_fits_nine_fourteen : ¬ Fits 9 14 :=
  no_fit_general 9 (by norm_num) ⟨4, by norm_num⟩ 14 (by norm_num)

/-- Every exact fit at `p = 9` has width at least `15`. -/
theorem hmin_nine_ge_fifteen (H : ℕ) (h : Fits 9 H) : 15 ≤ H := by
  have := hmin_ge_three_halves_plus_three 9 (by norm_num) ⟨4, by norm_num⟩ H h
  omega

/-- Complete machine-checked bracket at `p = 9`: `15 ≤ H_min(9) ≤ 16`. -/
theorem hmin_nine_bracket : Fits 9 16 ∧ ¬ Fits 9 14 :=
  ⟨fits_nine_sixteen, not_fits_nine_fourteen⟩

/-- Recovers Owen's `H_min(7) ≥ 12` as a special case. -/
theorem not_fits_seven_eleven : ¬ Fits 7 11 :=
  no_fit_general 7 (by norm_num) ⟨3, by norm_num⟩ 11 (by norm_num)

end Main

end MAIS.O62LowerBound2

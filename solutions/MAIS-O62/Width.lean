/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/

import Mathlib

noncomputable section

namespace Width
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev MP (ι : Type) := MvPolynomial ι ℤ
abbrev Evaluator (x : ι → ℝ) : MP ι →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x
abbrev atR (s : ℝ) : Polynomial ℤ →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) s

def mon (x : ι → ℝ) (d : ι →₀ ℕ) : ℝ := ∏ i, x i ^ d i

omit [DecidableEq ι] in
lemma mon_add (x : ι → ℝ) (a b : ι →₀ ℕ) : mon x (a+b) = mon x a * mon x b := by
  simp only [mon, Finsupp.add_apply, pow_add, prod_mul_distrib]

omit [DecidableEq ι] in
lemma mon_single (x : ι → ℝ) (i : ι) (k : ℕ) : mon x (Finsupp.single i k) = x i ^ k := by
  unfold mon
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

omit [DecidableEq ι] in
lemma eval_expansion (x : ι → ℝ) (f : MP ι) :
    Evaluator x f = ∑ d ∈ f.support, (↑(coeff d f) : ℝ) * mon x d := by
  change eval₂ (Int.castRingHom ℝ) x f = _
  rw [eval₂_eq]
  refine sum_congr rfl ?_
  intro d _
  exact congrArg ((↑(coeff d f) : ℝ) * ·) (Finsupp.prod_fintype d (fun i k => x i ^ k) (by simp))

omit [Fintype ι] in
lemma low_partials (f : MP ι) (i : ι) : (pderiv i f).totalDegree ≤ f.totalDegree := by
  have hid : (∑ d ∈ f.support, monomial d (coeff d f)) = f := by
    ext e
    rw [coeff_sum]
    by_cases h : e ∈ f.support
    · simp [coeff_monomial, h]
    · simp [coeff_monomial, h, notMem_support_iff.mp h]
  conv_lhs => rw [← hid, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  exact (Finsupp.degree_mono (tsub_le_self (a:=d) (b:=Finsupp.single i 1))).trans (le_totalDegree hd)

omit [DecidableEq ι] in
lemma eval_continuous (f : MP ι) : Continuous (fun x : ι → ℝ => Evaluator x f) := by
  simp only [eval_expansion, mon]; fun_prop

omit [Fintype ι] in
lemma eval_diff (x : ι → ℝ) (i : ι) (f : MP ι) :
    HasDerivAt (fun t : ℝ => Evaluator (Function.update x i t) f)
      (Evaluator x (pderiv i f)) (x i) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [Evaluator]; exact hasDerivAt_const _ _
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | mul_X f j hf =>
    have h : HasDerivAt (fun t : ℝ => Function.update x i t j) (if j = i then 1 else 0) (x i) := by
      by_cases hj : j = i
      · subst j; simpa using (hasDerivAt_id' (x i))
      · simp [hj]; exact hasDerivAt_const _ _
    simpa only [pderiv_mul, map_add, map_mul, pderiv_X, Pi.single_apply, apply_ite (Evaluator x),
      map_zero, map_one, eval₂Hom_X', Function.update_eq_self, Evaluator] using hf.fun_mul h

end Width

namespace Width
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Box (ι : Type) := ι → Fin 7
abbrev Vec (ι : Type) := Box ι → Polynomial ℤ

def digits (a : Box ι) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a i).val

def pair (s : ℝ) (x : ι → ℝ) (v : Vec ι) := ∑ a, atR s (v a) * mon x (digits a)

lemma pair_sum {α : Type} (s : ℝ) (x : ι → ℝ) (I : Finset α) (v : α → Vec ι) :
    pair s x (∑ k ∈ I, v k) = ∑ k ∈ I, pair s x (v k) := by
  unfold pair; simp only [Finset.sum_apply, map_sum, sum_mul]; rw [sum_comm]

lemma pair_smul (s : ℝ) (x : ι → ℝ) (a : Polynomial ℤ) (v : Vec ι) :
    pair s x (a • v) = atR s a * pair s x v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]

lemma pair_add (s : ℝ) (x : ι → ℝ) (v w : Vec ι) :
    pair s x (v+w) = pair s x v + pair s x w := by
  simp only [pair, Pi.add_apply, map_add, add_mul, sum_add_distrib]

lemma pair_single (s : ℝ) (x : ι → ℝ) (a : Box ι) :
    pair s x (Pi.single a 1) = mon x (digits a) := by
  simp [pair, Pi.single_apply]

def Critical (f : MP ι) (s : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, x i ^ 7 = -s * Evaluator x (pderiv i f)

/-- A depth-limited fractional-free reduction.  Depth ≥ total degree suffices. -/
def reduce (f : MP ι) : ℕ → (ι →₀ ℕ) → Vec ι
  | 0, d => if h : ∀ i, d i < 7 then Pi.single (fun i => ⟨d i, h i⟩) 1 else 0
  | b+1, d =>
      if h : ∀ i, d i < 7 then Pi.single (fun i => ⟨d i, h i⟩) 1 else
      let i := Classical.choose (not_forall.mp h)
      let g := pderiv i f
      (-Polynomial.X : Polynomial ℤ) • ∑ u ∈ g.support,
        Polynomial.C (coeff u g) • reduce f b (d - Finsupp.single i 7 + u)

lemma pair_small (f : MP ι) (s : ℝ) (x : ι → ℝ) (d : ι →₀ ℕ) (b : ℕ)
    (h : ∀ i, d i < 7) : pair s x (reduce f b d) = mon x d := by
  have hk : digits (fun i => ⟨d i, h i⟩) = d := by ext; simp [digits]
  cases b <;> rw [reduce, dif_pos h, pair_single, hk]

lemma pair_reduce (f : MP ι) (hf : f.totalDegree ≤ 6) (s : ℝ) (x : ι → ℝ)
    (hx : Critical f s x) (b : ℕ) (d : ι →₀ ℕ) (hd : Finsupp.degree d ≤ b) :
    pair s x (reduce f b d) = mon x d := by
  induction b generalizing d with
  | zero =>
    refine pair_small f s x d _ fun i => ?_
    have hi := Finsupp.degree_mono (Finsupp.single_le_iff.mpr (le_refl (d i)))
    rw [Finsupp.degree_single] at hi; omega
  | succ b ih =>
    by_cases h : ∀ i, d i < 7
    · exact pair_small f s x d _ h
    let i := Classical.choose (not_forall.mp h)
    have h7 : 7 ≤ d i := le_of_not_gt (Classical.choose_spec (not_forall.mp h))
    let a := d - Finsupp.single i 7
    have hadd : a + Finsupp.single i 7 = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h7)
    have hdeg := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single] at hdeg
    let g := pderiv i f
    have hall : ∀ u ∈ g.support, pair s x (reduce f b (a+u)) = mon x (a+u) := by
      intro u hu; apply ih; rw [map_add]
      have hdg : Finsupp.degree u ≤ 6 := (le_totalDegree hu).trans ((low_partials f i).trans hf)
      omega
    rw [reduce, dif_neg h]
    change pair s x ((-Polynomial.X : Polynomial ℤ) • ∑ u ∈ g.support,
      Polynomial.C (coeff u g) • reduce f b (a + u)) = _
    rw [pair_smul, pair_sum, map_neg]
    have hs : atR s Polynomial.X = s := Polynomial.eval₂_X (Int.castRingHom ℝ) s
    rw [hs]
    conv_rhs => rw [← hadd, mon_add, mon_single, hx i, eval_expansion]
    rw [mul_left_comm (mon x a), mul_sum _ _ (mon x a)]
    refine congrArg ((-s) * ·) (sum_congr rfl ?_)
    intro u hu
    rw [pair_smul, hall u hu, mon_add]
    have hc : atR s (Polynomial.C (coeff u g)) = (↑(coeff u g) : ℝ) := Polynomial.eval₂_C (Int.castRingHom ℝ) s
    rw [hc, mul_left_comm]

end Width

namespace Width
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (x : ι → ℝ) := 1 + ∑ i, x i ^ 8

def energy (f : MP ι) (s : ℝ) (x : ι → ℝ) := mass x + 8*s*Evaluator x f

/-- Each row expands the corresponding box monomial times the energy. -/
def linearize (f : MP ι) : Matrix (Box ι) (Box ι) (Polynomial ℤ) := Matrix.of fun a =>
  let r := fun d => reduce f (Finsupp.degree d) d
  let t := digits a
  Pi.single a 1 + (∑ i, r (t + Finsupp.single i 8)) +
    (8 * Polynomial.X : Polynomial ℤ) • ∑ d ∈ f.support, Polynomial.C (coeff d f) • r (t+d)

lemma row_value (f : MP ι) (hf : f.totalDegree ≤ 6) (s : ℝ) (x : ι → ℝ)
    (hx : Critical f s x) (a : Box ι) :
    pair s x (linearize f a) = energy f s x * mon x (digits a) := by
  let t := digits a
  let r := fun d => reduce f (Finsupp.degree d) d
  have hr (d) : pair s x (r d) = mon x d := pair_reduce f hf s x hx _ _ le_rfl
  have hs : atR s Polynomial.X = s := Polynomial.eval₂_X (Int.castRingHom ℝ) s
  have hc (z : ℤ) : atR s (Polynomial.C z) = (z : ℝ) := Polynomial.eval₂_C (Int.castRingHom ℝ) s
  change pair s x (Pi.single a 1 + (∑ i, r (t + Finsupp.single i 8)) +
    (8 * Polynomial.X : Polynomial ℤ) • ∑ d ∈ f.support, Polynomial.C (coeff d f) • r (t+d)) = _
  simp only [pair_add, pair_single, pair_smul, map_mul, map_ofNat, hs, pair_sum, hc, hr,
    mon_add, mon_single, energy, mass, eval_expansion, t]
  rw [← mul_sum]
  have heq : (∑ d ∈ f.support, (↑(coeff d f) : ℝ) * (mon x (digits a) * mon x d)) =
      mon x (digits a) * ∑ d ∈ f.support, (↑(coeff d f) : ℝ) * mon x d := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [heq]; ring

abbrev BP := Polynomial (Polynomial ℤ)

def relation (f : MP ι) : BP := Polynomial.Bivariate.swap (linearize f).charpoly

lemma relation_ne (f : MP ι) : relation f ≠ 0 := by
  exact (map_ne_zero_iff _ (Polynomial.Bivariate.swap.injective)).mpr
    (linearize f).charpoly_monic.ne_zero

abbrev plug (y s : ℝ) : BP →+* ℝ := Polynomial.eval₂RingHom (atR y) s

lemma plug_swap (y s : ℝ) (p : BP) : plug y s (Polynomial.Bivariate.swap p) = plug s y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial k a =>
    rw [Polynomial.Bivariate.swap_monomial]
    have hs : plug y s (a.map Polynomial.C) = atR s a := by
      change Polynomial.eval₂ (atR y) s _ = _
      rw [Polynomial.eval₂_map]
      have heq : (atR y).comp Polynomial.C = Int.castRingHom ℝ := Subsingleton.elim _ _
      rw [heq]; rfl
    rw [map_mul, hs, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
    change _ * Polynomial.eval₂ _ _ _ = Polynomial.eval₂ _ _ _ * _
    simp [plug, atR, Polynomial.eval₂_pow]

lemma energy_root (f : MP ι) (hf : f.totalDegree ≤ 6) (s : ℝ) (x : ι → ℝ)
    (hx : Critical f s x) : plug (energy f s x) s (relation f) = 0 := by
  rw [relation, plug_swap]
  let y := energy f s x
  let M := (linearize f).map (atR s)
  let v : Box ι → ℝ := fun a => mon x (digits a)
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h (fun _ => 0)
    simp [v, digits, mon] at h0
  have he : M.mulVec v = y • v := by
    ext a; exact row_value f hf s x hx a
  change Polynomial.eval₂ (atR s) y _ = _
  rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  by_contra hn
  have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hn))
  apply hv; apply hinj
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, Matrix.one_mulVec, he, sub_self]

#print axioms energy_root
end Width

namespace Width
open Finset Polynomial

/-- Height on a radius-R interval. -/
def height (q : ℤ[X]) (R : ℕ) := ∑ i ∈ range (q.natDegree+1), (q.coeff i).natAbs * R^i

def barrier (p : BP) := 2 + height p.leadingCoeff 1

def cutoff (p : BP) (R : ℕ) := 1 + ∑ i ∈ range p.natDegree, height (p.coeff i) R

lemma abs_cast_int (z : ℤ) : |(z:ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma atR_bound (q : ℤ[X]) (R : ℕ) (y : ℝ) (hy : |y| ≤ R) : |atR y q| ≤ height q R := by
  change |eval₂ (Int.castRingHom ℝ) y q| ≤ _
  rw [eval₂_eq_sum_range, height, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, Nat.cast_mul, Nat.cast_pow, Int.coe_castRingHom, abs_cast_int]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy i) (Nat.cast_nonneg _)

lemma leading_dominates (n : ℕ) (a : ℕ → ℝ) (x : ℝ) (hx : 1 ≤ x)
    (ha : 1 ≤ |a n|) (hs : (∑ i ∈ range n, |a i|) + 1 ≤ x) :
    1 ≤ |∑ i ∈ range (n+1), a i * x^i| := by
  cases n with
  | zero => simpa using ha
  | succ n =>
    have h0 : 0 ≤ x := by linarith
    have h1 : 1 ≤ x^n := one_le_pow₀ hx
    have h2 : |∑ i ∈ range (n+1), a i * x^i| ≤ (x-1) * x^n := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply le_trans (b:=(∑ i ∈ range (n+1), |a i|) * x^n)
      · rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_pow, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Nat.le_of_lt_succ (mem_range.mp hi)))
          (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : x^(n+1) ≤ |a (n+1) * x^(n+1)| := by
      rw [abs_mul, abs_pow, abs_of_nonneg h0]
      exact le_mul_of_one_le_left (pow_nonneg h0 _) ha
    rw [sum_range_succ, add_comm]
    have hab := abs_sub_abs_le_abs_sub (a (n+1) * x^(n+1)) (-(∑ i ∈ range (n+1), a i * x^i))
    rw [abs_neg, sub_neg_eq_add] at hab
    rw [pow_succ] at h3 -- replace both appearances below by the expanded power
    rw [pow_succ] at hab ⊢
    linarith

lemma barrier_bound (p : BP) (hp : p ≠ 0) (y : ℝ) (hy : (barrier p : ℝ) ≤ y) :
    1 ≤ |atR y p.leadingCoeff| := by
  let q := p.leadingCoeff
  have hq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have hz : 1 ≤ |(q.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  change 1 ≤ |eval₂ (Int.castRingHom ℝ) y q|
  rw [eval₂_eq_sum_range]
  simp only [Int.coe_castRingHom]
  have hy' : 2 + (height q 1 : ℝ) ≤ y := by simpa [barrier, q] using hy
  refine leading_dominates _ _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) (height q 1)]) ?_ ?_
  · simpa using hz
  · simp only [height, one_pow, mul_one, Nat.cast_add, Nat.cast_sum, sum_range_succ] at hy'
    simp only [abs_cast_int]
    linarith [Nat.cast_nonneg (α:=ℝ) (q.coeff q.natDegree).natAbs]

theorem gap (p : BP) (hp : p ≠ 0) (R : ℕ) (y s : ℝ) (h1 : (barrier p : ℝ) ≤ y)
    (h2 : y ≤ R) (hs : (cutoff p R : ℝ) ≤ s) : plug y s p ≠ 0 := by
  have h0 : 0 ≤ y := (Nat.cast_nonneg _).trans h1
  rw [cutoff, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hs
  have hsum : (∑ i ∈ range p.natDegree, |atR y (p.coeff i)|) + 1 ≤ s := by
    refine le_trans ?_ hs
    rw [add_comm]
    exact add_le_add_right (sum_le_sum fun i _ => atR_bound _ _ _ (by rwa [abs_of_nonneg h0])) _
  have hs1 : 1 ≤ s := (le_add_of_nonneg_left (by positivity)).trans hsum
  have h := leading_dominates p.natDegree (fun i => atR y (p.coeff i)) s hs1
    (by simpa only [coeff_natDegree] using barrier_bound p hp y h1) hsum
  change eval₂ (atR y) s p ≠ 0
  rw [eval₂_eq_sum_range]
  intro he; rw [he, abs_zero] at h; norm_num at h

end Width

namespace Width
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Nonneg (f : MP ι) := ∀ x, 0 ≤ Evaluator x f

def Disk (ι : Type) (a : ℝ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Icc (-a) a}

omit [Fintype ι] [DecidableEq ι] in
lemma compact_disk (a : ℝ) : IsCompact (Disk ι a) := isCompact_pi_infinite (fun _ => isCompact_Icc)

omit [Fintype ι] [DecidableEq ι] in
lemma disk_origin {a : ℝ} (ha : 0 ≤ a) : (0 : ι → ℝ) ∈ Disk ι a :=
  fun _ => ⟨neg_nonpos.mpr ha,ha⟩

omit [DecidableEq ι] in
lemma mass_one (x : ι → ℝ) : 1 ≤ mass x := le_add_of_nonneg_right (by positivity)

omit [DecidableEq ι] in
lemma mass_box (x : ι → ℝ) (i : ι) : |x i| ≤ mass x := by
  rcases le_total |x i| 1 with h|h
  · exact h.trans (mass_one _)
  refine (le_self_pow₀ h (show (8:ℕ) ≠ 0 by decide)).trans ?_
  rw [Even.pow_abs (by decide : Even 8)]
  unfold mass
  exact (single_le_sum (f:=fun i => x i ^ 8) (fun _ _ => by positivity) (mem_univ i)).trans
    (le_add_of_nonneg_left (by norm_num))

omit [DecidableEq ι] in
lemma mass_le_energy (f : MP ι) (hf : Nonneg f) {s : ℝ} (hs : 0 ≤ s) (x : ι → ℝ) :
    mass x ≤ energy f s x := by
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hf x))

omit [DecidableEq ι] in
lemma exists_global_min (f : MP ι) (hf : Nonneg f) {s : ℝ} (hs : 0 ≤ s) :
    ∃ x, ∀ y, energy f s x ≤ energy f s y := by
  let a := energy f s 0
  have ha : 0 ≤ a := (zero_le_one.trans (mass_one _)).trans (mass_le_energy f hf hs 0)
  have hcont : Continuous (energy f s) := by
    have he := eval_continuous f
    unfold energy mass; fun_prop
  obtain ⟨x,_,hx⟩ := (compact_disk (ι:=ι) a).exists_isMinOn ⟨0,disk_origin ha⟩ hcont.continuousOn
  refine ⟨x,fun y => ?_⟩
  rcases le_total a (energy f s y) with hy|hy
  · exact (hx (disk_origin ha)).trans hy
  · apply hx
    exact fun i => abs_le.mp ((mass_box y i).trans ((mass_le_energy f hf hs y).trans hy))

lemma mass_diff (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun t : ℝ => mass (Function.update x i t)) (8 * x i ^ 7) (x i) := by
  have h (j : ι) : HasDerivAt (fun t : ℝ => (Function.update x i t j)^8)
      (if j=i then 8 * x i ^ 7 else 0) (x i) := by
    by_cases hj : j=i
    · subst j
      simpa using (hasDerivAt_id' (x i)).fun_pow 8
    · simp [hj]; exact hasDerivAt_const _ _
  have hh := (HasDerivAt.fun_sum (u:=univ) (fun j _ => h j)).const_add 1
  simpa [mass] using hh

lemma critical_min (f : MP ι) (s : ℝ) (x : ι → ℝ) (hx : ∀ y, energy f s x ≤ energy f s y) :
    Critical f s x := by
  intro i
  have h0 : IsMinOn (fun t => energy f s (Function.update x i t)) Set.univ (x i) := by
    intro t _; simp only [Function.update_eq_self]; exact hx _
  have hd := (mass_diff x i).fun_add ((eval_diff x i f).const_mul (8*s))
  have heq := (h0.isLocalMin (Filter.univ_mem)).hasDerivAt_eq_zero hd
  linarith

lemma minimal_root (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6) {s : ℝ} (hs : 0 ≤ s) :
    ∃ x, (∀ y, energy f s x ≤ energy f s y) ∧ plug (energy f s x) s (relation f) = 0 := by
  obtain ⟨x,hx⟩ := exists_global_min f hf hs
  exact ⟨x,hx,energy_root f hd s x (critical_min f s x hx)⟩

end Width

namespace Width
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def A (f : MP ι) := barrier (relation f)
def S (f : MP ι) := cutoff (relation f) (2*A f)

lemma A_big (f : MP ι) : 2 ≤ (A f : ℝ) := by
  simp [A, barrier]

lemma S_big (f : MP ι) : 1 ≤ (S f : ℝ) := by
  simp [S, cutoff]; positivity

omit [DecidableEq ι] in
lemma E_mono (f : MP ι) (hf : Nonneg f) {s t : ℝ} (hst : s ≤ t) (x : ι → ℝ) :
    energy f s x ≤ energy f t x := by
  unfold energy
  gcongr; exact hf x

lemma min_improve (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6) {s : ℝ}
    (hs : (S f : ℝ) ≤ s) {x : ι → ℝ} (hx : energy f s x ≤ 2 * (A f : ℝ)) :
    ∃ z, energy f s z < A f := by
  obtain ⟨z,hz,he⟩ := minimal_root f hf hd ((zero_le_one.trans (S_big f)).trans hs)
  refine ⟨z,lt_of_not_ge fun h => ?_⟩
  exact gap _ (relation_ne f) (2*A f) (energy f s z) s h
    (by push_cast; exact (hz x).trans hx) hs he

lemma small_of_zero (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6) {w : ι → ℝ}
    (hw : Evaluator w f = 0) : ∃ x, energy f (S f) x < A f := by
  obtain ⟨R,hR⟩ := exists_nat_ge (mass w)
  let s := (S f : ℝ) + cutoff (relation f) R
  have hs : (S f : ℝ) ≤ s := le_add_of_nonneg_right (by positivity)
  obtain ⟨z,hz,he⟩ := minimal_root f hf hd ((zero_le_one.trans (S_big f)).trans hs)
  refine ⟨z,lt_of_le_of_lt (E_mono f hf hs z) (lt_of_not_ge fun h => ?_)⟩
  have hw' : energy f s w = mass w := by simp [energy,hw]
  exact gap _ (relation_ne f) R (energy f s z) s h
    ((hz w).trans (hw'.le.trans hR)) (le_add_of_nonneg_left (by positivity)) he

lemma propagate (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6)
    (h : ∃ x, energy f (S f) x ≤ 2 * (A f : ℝ)) (n : ℕ) :
    ∃ x, energy f ((S f : ℝ) + n) x < A f := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    simpa using min_improve f hf hd le_rfl hx
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    have hs : (S f : ℝ) ≤ (S f : ℝ) + n := le_add_of_nonneg_right (by positivity)
    have ht : (S f : ℝ) + ↑(n+1) ≤ 2 * ((S f : ℝ)+n) := by
      push_cast; linarith [S_big f, Nat.cast_nonneg (α:=ℝ) n]
    refine min_improve f hf hd (le_add_of_nonneg_right (by positivity))
      ((E_mono f hf ht x).trans ?_)
    unfold energy at *
    linarith [mass_one x]

lemma zero_of_small (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6)
    (h : ∃ x, energy f (S f) x ≤ 2 * (A f : ℝ)) : ∃ z, Evaluator z f = 0 := by
  let a := (A f : ℝ)
  obtain ⟨z,_,hz⟩ := (compact_disk (ι:=ι) a).exists_isMinOn
    ⟨0,disk_origin (Nat.cast_nonneg _)⟩ (eval_continuous f).continuousOn
  refine ⟨z,le_antisymm (le_of_not_gt fun hpos => ?_) (hf _)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (a / (Evaluator z f))
  have hn' := (div_lt_iff₀ hpos).mp hn
  obtain ⟨x,hx⟩ := propagate f hf hd h n
  have hm := mass_le_energy f hf (show 0 ≤ (S f : ℝ)+n by positivity) x
  have hbox : x ∈ Disk ι a := fun i => abs_le.mp ((mass_box x i).trans (hm.trans hx.le))
  have hv : (n : ℝ) * Evaluator z f ≤ (8 * ((S f : ℝ)+n)) * Evaluator x f :=
    mul_le_mul (by linarith [S_big f, Nat.cast_nonneg (α:=ℝ) n]) (hz hbox) (hf z) (by positivity)
  change energy _ _ _ < a at hx
  unfold energy at hx; linarith [mass_one x]

/-- A factor-two decision window; the reverse implication rules out escape to infinity. -/
theorem window (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6) :
    (∃ z, Evaluator z f = 0) ↔ ∃ x, energy f (S f) x ≤ 2 * (A f : ℝ) := by
  refine ⟨?_,zero_of_small f hf hd⟩
  rintro ⟨z,hz⟩
  obtain ⟨x,hx⟩ := small_of_zero f hf hd hz
  exact ⟨x,by linarith [A_big f]⟩

#print axioms window
end Width

namespace Width
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma prod_bound (x : ι → ℝ) (d : ι →₀ ℕ) (I : Finset ι) {R : ℝ} (hx : ∀ i, |x i| ≤ R) :
    |∏ i ∈ I, x i ^ d i| ≤ R ^ (∑ i ∈ I, d i) := by
  rw [abs_prod, ← prod_pow_eq_pow_sum]
  refine prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

omit [Fintype ι] in
lemma prod_change (x y : ι → ℝ) (d : ι →₀ ℕ) {R e : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hxy : ∀ i, |x i-y i| ≤ e) (I : Finset ι) :
    |(∏ i ∈ I, x i ^ d i)-(∏ i ∈ I, y i ^ d i)| ≤
      e * ↑(∑ i ∈ I,d i) * R^(∑ i ∈ I,d i) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, Nat.cast_add, pow_add]
    have hh : |x i ^ d i - y i ^ d i| ≤ e * ↑(d i) * R ^ d i := by
      refine (abs_pow_sub_pow_le _ _ _).trans (mul_le_mul (by gcongr; exact hxy _) ?_
        (by positivity) (by positivity))
      exact (pow_le_pow_left₀ (by positivity) (max_le (hx _) (hy _)) _).trans
        (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    have hxp : |x i ^ d i| ≤ R ^ d i := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx _) _
    have hi1 := mul_le_mul hxp ih (abs_nonneg _) (by positivity)
    have hi2 := mul_le_mul hh (prod_bound y d I hy) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hi1 hi2
    have ht := add_le_add hi1 hi2
    refine le_trans ?_ (le_trans ht (le_of_eq (by ring)))
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring

omit [DecidableEq ι] in
lemma mon_change (x y : ι → ℝ) (d : ι →₀ ℕ) {R e : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hxy : ∀ i, |x i-y i| ≤ e) :
    |mon x d - mon y d| ≤ e * ↑(Finsupp.degree d) * R ^ Finsupp.degree d := by
  classical
  rw [Finsupp.degree_eq_sum]; exact prod_change x y d hR he hx hy hxy univ

/-- A coefficient bound for changes in sup norm. -/
def charge (q : MP ι) (R : ℕ) := ∑ d ∈ q.support, (coeff d q).natAbs * Finsupp.degree d * R ^ Finsupp.degree d

omit [DecidableEq ι] in
lemma eval_change (q : MP ι) (x y : ι → ℝ) (R : ℕ) {e : ℝ} (hR : 1 ≤ (R : ℝ)) (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ R) (hy : ∀ i, |y i| ≤ R) (hxy : ∀ i, |x i-y i| ≤ e) :
    |Evaluator x q - Evaluator y q| ≤ e * (charge q R : ℝ) := by
  rw [eval_expansion, eval_expansion, ← sum_sub_distrib, charge, Nat.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← mul_sub, abs_mul, abs_cast_int, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mon_change x y d hR he hx hy hxy) (by positivity)) ?_
  exact le_of_eq (by ring)

end Width

namespace Width
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def score (f : MP ι) : MP ι := 1 + (∑ i, (X i)^8) + 8 * (S f : MP ι) * f

def denom (f : MP ι) := charge (score f) (A f + 1) + 1

def rad (f : MP ι) : ℤ := ((A f : ℤ)+1) * denom f

def grid (f : MP ι) := Fintype.piFinset (fun _ : ι => Icc (-(rad f)) (rad f))

def readQ (f : MP ι) (n : ι → ℤ) : ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (fun i => (n i : ℚ)/denom f) (score f)

def passed (f : MP ι) := (grid f).filter (fun n => readQ f n ≤ 2 * (A f : ℚ))

lemma score_eq (f : MP ι) (x : ι → ℝ) : Evaluator x (score f) = energy f (S f) x := by
  simp only [score, mass, energy, map_add, map_sum, map_mul, map_natCast, map_ofNat, map_one, map_pow, Evaluator, eval₂Hom_X']

lemma rational_real (f : MP ι) (n : ι → ℤ) :
    (readQ f n : ℝ) = energy f (S f) (fun i => (n i : ℝ) / denom f) := by
  rw [← score_eq]; unfold readQ
  generalize score f = q
  induction q using MvPolynomial.induction_on with
  | C a => simp [Evaluator]
  | add a b ha hb => simp only [map_add, Rat.cast_add, ha, hb]
  | mul_X a i ha => simp only [map_mul, Rat.cast_mul, ha, eval₂Hom_X', Rat.cast_div,
      Rat.cast_intCast, Rat.cast_natCast, Evaluator]

lemma denom_pos (f : MP ι) : 1 ≤ (denom f : ℝ) := by
  simp [denom]

lemma approximate (f : MP ι) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ A f) :
    ∃ n ∈ grid f, |(readQ f n : ℝ) - energy f (S f) x| ≤ 1 := by
  let D := (denom f : ℝ)
  let n := fun i => ⌊x i * D⌋
  let y := fun i => (n i : ℝ)/D
  have hd : 1 ≤ D := denom_pos f
  have hd0 : 0 < D := by linarith
  have he : 0 ≤ 1/D := by positivity
  have he1 : 1/D ≤ 1 := by rwa [div_le_iff₀ hd0,one_mul]
  have hxy (i : ι) : |y i - x i| ≤ 1/D := by
    unfold y n
    rw [div_sub' hd0.ne', abs_div, abs_of_pos hd0]
    apply div_le_div_of_nonneg_right _ hd0.le
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (x i * D),Int.lt_floor_add_one (x i * D)]
  have hy (i : ι) : |y i| ≤ (↑(A f + 1) : ℝ) := by
    have ht := (abs_sub_abs_le_abs_sub (y i) (x i)).trans (hxy i)
    push_cast; linarith [hx i]
  refine ⟨n, Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp ?_), ?_⟩
  · have h := hy i
    dsimp [y] at h
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0] at h
    unfold rad
    dsimp [D] at h
    exact_mod_cast h
  · rw [rational_real, ← score_eq, ← score_eq]
    refine le_trans (eval_change _ y x (A f+1) (by push_cast; linarith [A_big f]) he hy
      (fun i => by push_cast; linarith [hx i]) hxy) ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd0, one_mul]
    simp [D,denom]

theorem finite_test (f : MP ι) (hf : Nonneg f) (hd : f.totalDegree ≤ 6) :
    (∃ z, Evaluator z f = 0) ↔ (passed f).Nonempty := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx⟩ := small_of_zero f hf hd hz
    obtain ⟨n,hn,he⟩ := approximate f x fun i =>
      (mass_box x i).trans ((mass_le_energy f hf (Nat.cast_nonneg _) x).trans hx.le)
    have h : (readQ f n : ℝ) ≤ 2 * (A f : ℝ) := by linarith [(abs_le.mp he).2, A_big f]
    exact ⟨n,mem_filter.mpr ⟨hn,by exact_mod_cast h⟩⟩
  · rintro ⟨n,hn⟩
    have h := (mem_filter.mp hn).2
    apply zero_of_small f hf hd
    refine ⟨(fun i => (n i : ℝ)/denom f), ?_⟩
    rw [← rational_real]; exact_mod_cast h

#print axioms finite_test
end Width

namespace Width
open Finset MvPolynomial
variable {p h : ℕ} [NeZero p]

abbrev Parameters (p h : ℕ) := Fin h × Fin 3 × ZMod p

def Fit (p h : ℕ) [NeZero p] : Prop := ∃ u v w : Fin h → ZMod p → ℝ,
    ∀ a b c, (∑ j, w j c * (u j a + v j b)^2) = if a+b=c then 1 else 0

def residue (p h : ℕ) [NeZero p] (a b c : ZMod p) : MP (Parameters p h) :=
  ∑ j : Fin h, X (j,2,c) * (X (j,0,a)+X (j,1,b))^2 - (if a+b=c then 1 else 0)

def loss (p h : ℕ) [NeZero p] : MP (Parameters p h) :=
  ∑ a, ∑ b, ∑ c, (residue p h a b c)^2

lemma residue_degree (a b c : ZMod p) : (residue p h a b c).totalDegree ≤ 3 := by
  apply (totalDegree_sub _ _).trans; apply max_le
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have hl := totalDegree_pow (X (j,(0:Fin 3),a) + X (j,1,b) : MP (Parameters p h)) 2
    have hr := totalDegree_add (X (j,(0:Fin 3),a) : MP (Parameters p h)) (X (j,1,b))
    rw [totalDegree_X, totalDegree_X] at hr
    omega
  · split <;> simp

lemma loss_degree : (loss p h).totalDegree ≤ 6 := by
  unfold loss
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (residue_degree a b c))

lemma loss_nonneg : Nonneg (loss p h) := by
  intro x; simp only [loss,map_sum,map_pow]; positivity

lemma loss_zero (x : Parameters p h → ℝ) : Evaluator x (loss p h) = 0 ↔
    ∀ a b c, (∑ j, x (j,2,c) * (x (j,0,a) + x (j,1,b))^2) = if a+b=c then 1 else 0 := by
  simp only [loss,map_sum,map_pow]
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  simp only [mem_univ, forall_true_left]
  apply forall_congr'; intro a
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  simp only [mem_univ, forall_true_left]
  apply forall_congr'; intro b
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  simp only [mem_univ, forall_true_left,
    sq_eq_zero_iff, residue, map_sub, map_sum, map_mul, map_pow, map_add, apply_ite (Evaluator x),
    map_one, map_zero, sub_eq_zero, Evaluator, eval₂Hom_X']

lemma loss_characterization : Fit p h ↔ ∃ x, Evaluator x (loss p h) = 0 := by
  constructor
  · rintro ⟨u,v,w,hfit⟩
    let x : Parameters p h → ℝ := fun (j,k,i) => if k=0 then u j i else if k=1 then v j i else w j i
    refine ⟨x, (loss_zero _).mpr ?_⟩
    simpa [x] using hfit
  · rintro ⟨x,hx⟩
    exact ⟨fun j a => x (j,0,a),fun j b => x (j,1,b),fun j c => x (j,2,c),(loss_zero _).mp hx⟩

theorem width_test : Fit p h ↔ (passed (loss p h)).Nonempty := by
  rw [loss_characterization, finite_test _ loss_nonneg loss_degree]

lemma pad_one (hf : Fit p h) : Fit p (h+1) := by
  obtain ⟨u,v,w,hw⟩ := hf
  refine ⟨Fin.cons 0 u,Fin.cons 0 v,Fin.cons 0 w,fun a b c => ?_⟩
  rw [Fin.sum_univ_succ]; simpa using hw a b c

lemma pad {k : ℕ} (hf : Fit p h) (hhk : h ≤ k) : Fit p k := by
  induction k, hhk using Nat.le_induction with
  | base => exact hf
  | succ n _ ih => exact pad_one ih

end Width

namespace Width
open Finset AddChar ZMod
variable {p : ℕ} [NeZero p]

/-- One representative of each nonzero pair. -/
def plus (p : ℕ) [NeZero p] := univ.filter fun k : ZMod p => k.val < (-k).val

lemma half_sum (ho : Odd p) (f : ZMod p → ℝ) (h : ∀ k, f (-k) = f k) :
    (∑ k, f k) = f 0 + 2 * ∑ k : plus p, f k := by
  have neq (k : ZMod p) (hk : k ≠ 0) : k.val ≠ (-k).val := by
    have : NeZero k := ⟨hk⟩
    rw [val_neg_of_ne_zero]
    obtain ⟨n,hn⟩ := ho; have := val_lt k; omega
  let g : ZMod p → ℝ := fun k => if k.val < (-k).val then f k else 0
  have he (k : ZMod p) : f k = (if k=0 then f 0 else 0) + g k + g (-k) := by
    by_cases hk : k=0
    · simp [hk,g]
    · rcases lt_or_gt_of_ne (neq k hk) with hl|hl
      · simp [g,hk,hl,hl.not_gt]
      · simp [g,hk,hl,hl.not_gt,h]
  have hz := sum_congr (s₁:=univ) rfl (fun k _ => he k)
  have hn : ∑ k, g (-k) = ∑ k, g k := Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => rfl
  have hs : (∑ k : plus p, f k) = ∑ k, g k := by
    rw [← Finset.sum_filter]; exact (sum_subtype (plus p) (fun _ => Iff.rfl) f).symm
  rw [hz, sum_add_distrib, sum_add_distrib, hn,hs]
  simp; ring

lemma half_card (ho : Odd p) : p = 1 + 2 * Fintype.card (plus p) := by
  have h := half_sum ho (fun _ => 1) (by simp)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ZMod.card] at h
  exact_mod_cast h

lemma paired (ho : Odd p) (t : ZMod p) :
    1 + 2 * ∑ k : plus p, (stdAddChar (k.val * t)).re = if t=0 then (p:ℝ) else 0 := by
  have h := half_sum ho (fun k => (stdAddChar (k*t)).re) (by
    intro k; rw [neg_mul, map_neg_eq_conj, Complex.conj_re])
  rw [← Complex.re_sum, sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card, zero_mul,
    map_zero_eq_one, Complex.one_re] at h
  rw [← h]; split <;> simp

end Width

namespace Width
open Finset AddChar ZMod
variable {p : ℕ} [NeZero p]

abbrev Token (p : ℕ) [NeZero p] := Option (plus p × (Bool × Bool))

def phase (k : plus p) (a : ZMod p) := stdAddChar (k.val * a)

def uF : Token p → ZMod p → ℝ
  | none, _ => 1
  | some (k,i,j), a => if i=j then (phase k a).re else (phase k a).im

def vF : Token p → ZMod p → ℝ
  | none, _ => 0
  | some (k,i,j), b => if j then (phase k b).re else if i then -(phase k b).im else (phase k b).im

def wF (t : Token p) (c : ZMod p) : ℝ := match t with
  | none => 1 - ∑ k : plus p, 2*((phase k c).re + (phase k c).im)
  | some (k,i,_) => if i then (phase k c).re else (phase k c).im

lemma norm_phase (k : plus p) (a : ZMod p) : (phase k a).re^2 + (phase k a).im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,phase,AddChar.norm_apply,one_pow]

lemma four_squares (k : plus p) (a b c : ZMod p) :
    (∑ i : Bool × Bool, wF (some (k,i)) c * (uF (some (k,i)) a + vF (some (k,i)) b)^2) =
      2*((phase k c).re + (phase k c).im) + 2 * (phase k (a+b-c)).re := by
  have hphase : phase k (a+b-c) = phase k a * phase k b * (starRingEnd ℂ) (phase k c) := by
    simp only [phase, sub_eq_add_neg, mul_add, mul_neg, map_add_eq_mul, map_neg_eq_conj]
  rw [hphase]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,wF,uF,vF,if_true,if_false, Bool.false_eq_true,
    Bool.true_eq_false, Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linear_combination ((phase k c).re+(phase k c).im)*(norm_phase k a) +
    ((phase k c).re+(phase k c).im)*(norm_phase k b)

lemma fourier_sum (ho : Odd p) (a b c : ZMod p) :
    (∑ t : Token p, wF t c * (uF t a + vF t b)^2) = if a+b=c then (p:ℝ) else 0 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [four_squares, sum_add_distrib]
  change (1 - ∑ k : plus p, 2*((phase k c).re + (phase k c).im)) * ((1:ℝ) + 0)^2 + _ = _
  have h := paired ho (a+b-c)
  simp only [sub_eq_zero] at h
  rw [← h]
  unfold phase; rw [mul_sum]; ring

theorem upper (ho : Odd p) : Fit p (2*p-1) := by
  have he : Fintype.card (Token p) = 2*p-1 := by
    simp only [Token,Fintype.card_option,Fintype.card_prod,Fintype.card_bool]
    have := half_card ho; omega
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨fun j => uF (e j),fun j => vF (e j),fun j c => wF (e j) c / p,fun a b c => ?_⟩
  rw [Fintype.sum_equiv e _ (fun t => (wF t c / p) * (uF t a + vF t b)^2) (fun _ => rfl)]
  simp only [div_mul_eq_mul_div,← sum_div,fourier_sum ho]
  split <;> simp [NeZero.ne p]

#print axioms upper
end Width

namespace Width
open Finset
variable {p h : ℕ} [NeZero p]

/-- Finite arithmetic on the modulus. The filter counts precisely the failures. -/
def answer (p : ℕ) [NeZero p] := ((range (2*p-1)).filter (fun k => (passed (loss p k)).card = 0)).card

def Hmin (p : ℕ) [NeZero p] := sInf {k : ℕ | Fit p k}

theorem fit_iff_min (ho : Odd p) : Fit p h ↔ Hmin p ≤ h := by
  constructor
  · exact fun hh => Nat.sInf_le (s:={k | Fit p k}) hh
  · exact fun hh => pad (Nat.sInf_mem (s:={k | Fit p k}) ⟨_,upper ho⟩) hh

theorem Hmin_eq (ho : Odd p) : Hmin p = answer p := by
  have hu : Hmin p ≤ 2*p-1 := (fit_iff_min ho).mp (upper ho)
  have hr : ((range (2*p-1)).filter (fun k => (passed (loss p k)).card = 0)) = range (Hmin p) := by
    ext k
    have he : Hmin p ≤ k ↔ 0 < (passed (loss p k)).card := by
      rw [← fit_iff_min ho, width_test, Finset.card_pos]
    rw [mem_filter,mem_range,mem_range]; omega
  rw [answer, hr, card_range]

theorem exact_width (ho : Odd p) : Fit p h ↔ answer p ≤ h := by
  rw [← Hmin_eq ho, fit_iff_min ho]

#print axioms Hmin_eq
#print axioms exact_width
end Width

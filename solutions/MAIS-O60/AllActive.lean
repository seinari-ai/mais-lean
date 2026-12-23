/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/

import Mathlib

/-! An all-active chamber for the rectified addition flow. -/
noncomputable section
open Set Real Filter Topology MeasureTheory ProbabilityTheory
namespace AdditionFlow

abbrev Table (p : ℕ) := ZMod p → ℝ
abbrev State (p : ℕ) := Table p × Table p × Table p
variable {p : ℕ} [NeZero p]

def energy (w : Table p) : ℝ := ∑ c, w c ^ 2

def soft (w : Table p) (s : ℝ) (c : ZMod p) : ℝ :=
  exp (s * w c) / ∑ i, exp (s * w i)

def response (w : Table p) (s : ℝ) := ∑ c, soft w s c * w c

def speed (p : ℕ) : ℝ := 1 / (p : ℝ)^2

def slip (x : State p) (a b : ZMod p) :=
  x.2.2 (a + b) - response x.2.2 (x.1 a + x.2.1 b)

def du (x : State p) (a : ZMod p) := speed p * ∑ b, slip x a b

def dv (x : State p) (b : ZMod p) := speed p * ∑ a, slip x a b

def dw (x : State p) (c : ZMod p) := speed p * ∑ a, ∑ b,
  (x.1 a + x.2.1 b) * ((if c = a+b then 1 else 0) - soft x.2.2 (x.1 a + x.2.1 b) c)

lemma partition_pos (w : Table p) (s : ℝ) : 0 < ∑ i, exp (s * w i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

lemma sum_soft (w : Table p) (s : ℝ) : ∑ i, soft w s i = 1 := by
  unfold soft
  rw [← Finset.sum_div, div_self (partition_pos w s).ne']

lemma response_lower (w : Table p) {s : ℝ} (hs : 0 ≤ s) :
    (∑ i, w i) / Fintype.card (ZMod p) ≤ response w s := by
  have hmon : ∀ i j, w i ≤ w j → soft w s i ≤ soft w s j := by
    intro i j h
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hs))
      (partition_pos w s).le
  have hpair (i j : ZMod p) : soft w s i * w j + soft w s j * w i ≤
      soft w s i * w i + soft w s j * w j := by
    rcases le_total (w i) (w j) with h|h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hmon i j h)) (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hmon j i h)) (sub_nonneg.mpr h)]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_soft,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul] at h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (ZMod p))]
  unfold response
  have ht : (∑ i, soft w s i * ((Fintype.card (ZMod p) : ℝ) * w i)) =
       Fintype.card (ZMod p) * ∑ i, soft w s i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [ht] at h
  linarith

def AllOn (x : State p) := ∀ a b, 0 < x.1 a + x.2.1 b

lemma drift_nonpos (x : State p) (hx : AllOn x) :
    (∀ a, du x a ≤ 0) ∧ (∀ b, dv x b ≤ 0) := by
  have h (f : Equiv.Perm (ZMod p)) (s : Table p) (hs : ∀ i, 0 < s i) :
      speed p * ∑ i, (x.2.2 (f i) - response x.2.2 (s i)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by unfold speed; positivity)
    rw [Finset.sum_sub_distrib, Equiv.sum_comp f, sub_nonpos]
    have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ => response_lower x.2.2 (hs i).le
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _
      (by positivity : (Fintype.card (ZMod p) : ℝ) ≠ 0)] at h'
    exact h'
  exact ⟨fun a => h (Equiv.addLeft a) (fun b => x.1 a + x.2.1 b) (hx a),
    fun b => h (Equiv.addRight b) (fun a => x.1 a + x.2.1 b) (fun a => hx a b)⟩

lemma balance (x : State p) :
    (∑ c, x.2.2 c * dw x c) = (∑ a, x.1 a * du x a) + ∑ b, x.2.1 b * dv x b := by
  have one (a b : ZMod p) : (∑ c, x.2.2 c * (speed p * ((x.1 a + x.2.1 b) *
      ((if c = a+b then 1 else 0) - soft x.2.2 (x.1 a + x.2.1 b) c)))) =
      x.1 a * (speed p * slip x a b) + x.2.1 b * (speed p * slip x a b) := by
    simp only [← mul_assoc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold slip response
    rw [show (∑ c, x.2.2 c * speed p * (x.1 a + x.2.1 b) * soft x.2.2 (x.1 a + x.2.1 b) c) =
      (∑ c, soft x.2.2 (x.1 a + x.2.1 b) c * x.2.2 c) * speed p * (x.1 a + x.2.1 b) by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun c _ => by ring)]
    ring
  unfold dw du dv
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c a => ∑ b,
       x.2.2 c * (speed p * ((x.1 a + x.2.1 b) * ((if c = a+b then 1 else 0) -
         soft x.2.2 (x.1 a + x.2.1 b) c)))),
    Finset.sum_comm (f := fun b a => x.2.1 b * (speed p * slip x a b)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun b _ => one a b)

def Safe (x : State p) : Prop := (∀ a, 1 < x.1 a) ∧ (∀ b, 1 < x.2.1 b)

omit [NeZero p] in
lemma safe_allOn {x : State p} (h : Safe x) : AllOn x :=
  fun a b => add_pos (by linarith [h.1 a]) (by linarith [h.2 b])

def de (x : State p) := ∑ c, 2 * x.2.2 c * dw x c

lemma energy_drift (x : State p) (hx : Safe x) :
    de x ≤ 0 ∧ (∀ a, de x ≤ du x a) ∧ (∀ b, de x ≤ dv x b) := by
  obtain ⟨h,k⟩ := drift_nonpos x (safe_allOn hx)
  have aux {a v : Table p} (ha : ∀ i, 1 < a i) (hv : ∀ i, v i ≤ 0) :
      (∑ i, a i * v i) ≤ 0 ∧ (∀ i, (∑ j, a j * v j) ≤ v i) := by
    have l (i : ZMod p) : a i * v i ≤ v i := by nlinarith [ha i, hv i]
    have q (i : ZMod p) (_ : i ∈ Finset.univ) := (l i).trans (hv i)
    refine ⟨Finset.sum_nonpos q, fun i => ?_⟩
    have m := Finset.single_le_sum (s := Finset.univ) (f := fun j => -(a j * v j))
      (fun j hj => neg_nonneg.mpr (q j hj)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at m
    exact le_trans (neg_le_neg_iff.mp m) (l i)
  obtain ⟨hx₀,hx₁⟩ := aux hx.1 h
  obtain ⟨hy₀,hy₁⟩ := aux hx.2 k
  unfold de
  simp only [mul_assoc, ← Finset.mul_sum, balance]
  exact ⟨by linarith, fun a => by linarith [hx₁ a], fun b => by linarith [hy₁ b]⟩


/-- We impose the smooth equation inside the all-active chamber and continuity
    everywhere. Every Clarke selection satisfies these conditions. Time is
    extended constantly to negative reals. -/
structure Path (x : ℝ → State p) : Prop where
  cont : Continuous x
  u : ∀ t, 0 < t → AllOn (x t) → ∀ a,
    HasDerivAt (fun z => (x z).1 a) (du (x t) a) t
  v : ∀ t, 0 < t → AllOn (x t) → ∀ b,
    HasDerivAt (fun z => (x z).2.1 b) (dv (x t) b) t
  w : ∀ t, 0 < t → AllOn (x t) → ∀ c,
    HasDerivAt (fun z => (x z).2.2 c) (dw (x t) c) t

def Basin (y : State p) := (∀ a, 2 < y.1 a) ∧ (∀ b, 2 < y.2.1 b) ∧
  energy y.2.2 < 1 ∧ y.1 1 < 4 ∧ y.1 2 < 4 ∧ y.1 3 < 4 ∧ 16 < y.1 0

lemma energy_nonneg (w : Table p) : 0 ≤ energy w :=
  Finset.sum_nonneg fun i _ => sq_nonneg (w i)

lemma energy_cont : Continuous (energy (p := p)) := by unfold energy; fun_prop

lemma open_guard (f : State p → Table p) (h : Continuous f) (b : ℝ) :
    IsOpen {y | ∀ i, b < f y i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp h)

lemma safe_open : IsOpen {y : State p | Safe y} :=
  (open_guard _ continuous_fst _).and (open_guard _ continuous_snd.fst _)

lemma basin_open : IsOpen {y : State p | Basin y} := by
  refine (open_guard _ continuous_fst _).and ((open_guard _ continuous_snd.fst _).and ?_)
  refine (isOpen_lt (energy_cont.comp continuous_snd.snd) continuous_const).and ?_
  repeat' first | apply IsOpen.and | apply isOpen_lt <;> fun_prop

lemma basin_safe {y : State p} (h : Basin y) : Safe y :=
  ⟨fun a => by linarith [h.1 a], fun b => by linarith [h.2.1 b]⟩

lemma de_along {x : ℝ → State p} (h : Path x) {t : ℝ} (ht : 0 < t) (ho : AllOn (x t)) :
    HasDerivAt (fun z => energy (x z).2.2) (de (x t)) t := by
  have a := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (h.w t ht ho c).fun_pow 2)
  simpa [energy, de] using a

lemma comparison {T : ℝ} (ht : 0 ≤ T) {f d : ℝ → ℝ} (h : Continuous f)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Ioo 0 T, d t ≤ 0) : f T ≤ f 0 := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc 0 T) h.continuousOn
    _ _ (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  · intro t h'
    rw [interior_Icc] at h'
    exact (hd t h').hasDerivWithinAt
  · rwa [interior_Icc]

lemma input_estimate {T : ℝ} (ht : 0 ≤ T) {f d e r : ℝ → ℝ} (h : Continuous f)
    (he : Continuous e) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt f (d t) t)
    (hr : ∀ t ∈ Ioo 0 T, HasDerivAt e (r t) t)
    (hs : ∀ t ∈ Ioo 0 T, r t ≤ d t ∧ d t ≤ 0) (h₀ : e 0 < 1) (hT : 0 ≤ e T) :
    f 0 - 1 < f T ∧ f T ≤ f 0 := by
  have h' := comparison ht (d := fun t => r t - d t) (he.sub h)
    (fun t h' => (hr t h').sub (hd t h')) (fun t h' => sub_nonpos.mpr (hs t h').1)
  exact ⟨by simp only [Pi.sub_apply] at h'; linarith, comparison ht h hd (fun t h' => (hs t h').2)⟩

def Controlled (x y : State p) :=
  (∀ a, x.1 a - 1 < y.1 a ∧ y.1 a ≤ x.1 a) ∧
  (∀ b, x.2.1 b - 1 < y.2.1 b ∧ y.2.1 b ≤ x.2.1 b) ∧ energy y.2.2 ≤ energy x.2.2

lemma controlled_until {x : ℝ → State p} (h : Path x) (hb : Basin (x 0)) {T : ℝ}
    (ht : 0 ≤ T) (hs : ∀ t ∈ Ioo 0 T, Safe (x t)) : Controlled (x 0) (x T) := by
  have he : Continuous fun t => energy (x t).2.2 := energy_cont.comp h.cont.snd.snd
  have hr : ∀ t ∈ Ioo 0 T, HasDerivAt (fun z => energy (x z).2.2) (de (x t)) t :=
    fun t ht => de_along h ht.1 (safe_allOn (hs t ht))
  refine ⟨fun a => input_estimate ht (d := fun t => du (x t) a)
    ((continuous_apply a).comp h.cont.fst) he (fun t ht => h.u t ht.1 (safe_allOn (hs t ht)) a)
    hr (fun t ht => ⟨(energy_drift _ (hs t ht)).2.1 a,
      (drift_nonpos _ (safe_allOn (hs t ht))).1 a⟩) hb.2.2.1 (energy_nonneg _),
    fun b => input_estimate ht (d := fun t => dv (x t) b)
    ((continuous_apply b).comp h.cont.snd.fst) he (fun t ht => h.v t ht.1 (safe_allOn (hs t ht)) b)
    hr (fun t ht => ⟨(energy_drift _ (hs t ht)).2.2 b,
      (drift_nonpos _ (safe_allOn (hs t ht))).2 b⟩) hb.2.2.1 (energy_nonneg _),
    comparison ht he hr (fun t ht => (energy_drift _ (hs t ht)).1)⟩

lemma guard_preserved {x y : State p} (hb : Basin x) (hc : Controlled x y) : Safe y :=
  ⟨fun a => by linarith [(hc.1 a).1, hb.1 a], fun b => by linarith [(hc.2.1 b).1, hb.2.1 b]⟩

theorem invariant {x : ℝ → State p} (h : Path x) (hb : Basin (x 0)) {T : ℝ} (ht : 0 ≤ T) :
    Safe (x T) ∧ Controlled (x 0) (x T) := by
  have hall : ∀ t ∈ Icc 0 T, Safe (x t) := by
    by_contra! bad
    obtain ⟨b,hb',hbad⟩ := bad
    let s := Icc 0 T ∩ (x ⁻¹' {y | Safe y})ᶜ
    have hk : IsCompact s := isCompact_Icc.inter_right (safe_open.preimage h.cont).isClosed_compl
    obtain ⟨u, hu, hmin⟩ := hk.exists_isLeast ⟨b,hb',hbad⟩
    have good : ∀ t ∈ Ioo 0 u, Safe (x t) := by
      intro t ht
      by_contra h'
      exact ht.2.not_ge (hmin (show t ∈ s from ⟨⟨ht.1.le, ht.2.le.trans hu.1.2⟩, h'⟩))
    exact hu.2 (guard_preserved hb (controlled_until h hb hu.1.1 good))
  exact ⟨hall T (right_mem_Icc.mpr ht), controlled_until h hb ht
    (fun t h' => hall t (Ioo_subset_Icc_self h'))⟩


def radius (y : State p) := √(energy y.1 + energy y.2.1 + energy y.2.2)

def test (u : Table p) : ℝ := u 0 - u 3 - 3 * |u 1 - u 2|

lemma norm_mono {x y : State p} (h : Safe y) (hc : Controlled x y) :
    0 < radius y ∧ radius y ≤ radius x := by
  have le {a b : Table p} (k : ∀ i, 1 < b i) (m : ∀ i, a i - 1 < b i ∧ b i ≤ a i) :
      energy b ≤ energy a :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith [k i]) (m i).2 2
  have hp : 0 < energy y.1 := Finset.sum_pos (fun a _ =>
    pow_pos (show 0 < y.1 a by linarith [h.1 a]) _) Finset.univ_nonempty
  exact ⟨Real.sqrt_pos.mpr (by linarith [energy_nonneg y.2.1, energy_nonneg y.2.2]),
    sqrt_le_sqrt (add_le_add (add_le_add (le h.1 hc.1) (le h.2 hc.2.1)) hc.2.2)⟩

lemma uniform_test {x y : State p} (hb : Basin x) (hc : Controlled x y) :
    1 / radius x ≤ test (p := p) (fun i => y.1 i / radius y) := by
  have hy := guard_preserved hb hc
  obtain ⟨hr,hrr⟩ := norm_mono hy hc
  obtain ⟨_,_,_,h₁,h₂,h₃,h₀⟩ := hb
  have bound : |y.1 1 - y.1 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [(hc.1 1).2, (hc.1 2).2, hy.1 1, hy.1 2]
  unfold test
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hr, ← mul_div_assoc, ← sub_div]
  exact (one_div_le_one_div_of_le hr hrr).trans
    (div_le_div_of_nonneg_right (by linarith [(hc.1 0).1, (hc.1 3).2]) hr.le)

def wave (d a b t : ℝ) (k : ℕ) := d + a * cos (k * t) + b * sin (k * t)

lemma wave_identity (d a b t : ℝ) : wave d a b t 0 - wave d a b t 3 =
    (1 + 2 * cos t) * (wave d a b t 1 - wave d a b t 2) := by
  norm_num [wave, cos_three_mul, sin_three_mul, cos_two_mul, sin_two_mul]
  linear_combination 4 * b * sin t * Real.sin_sq_add_cos_sq t

lemma wave_bound (d a b t : ℝ) : wave d a b t 0 - wave d a b t 3 ≤
    3 * |wave d a b t 1 - wave d a b t 2| := by
  rw [wave_identity]
  have hc : |1 + 2 * cos t| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp (abs_cos_le_one t)]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _))

/-- Even the frequency may be chosen anew for each tolerance, from the real line. -/
def Approx (u : Table p) := ∀ ε : ℝ, 0 < ε → ∃ d a b t : ℝ,
    ∀ k : ℕ, k ≤ 3 → |u k - wave d a b t k| ≤ ε

omit [NeZero p] in
lemma approx_test {u : Table p} (ha : Approx u) : test u ≤ 0 := by
  by_contra! h
  obtain ⟨d,a,b,t,h'⟩ := ha (test u / 9) (by positivity)
  have g₀ := abs_le.mp (h' 0 (by decide))
  have g₁ := abs_le.mp (h' 1 (by decide))
  have g₂ := abs_le.mp (h' 2 (by decide))
  have g₃ := abs_le.mp (h' 3 (by decide))
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at g₀ g₁ g₂ g₃
  have hdiff : |wave d a b t 1 - wave d a b t 2| ≤ |u 1 - u 2| + 2 * (test u / 9) := by
    rw [abs_le]; constructor <;> linarith [le_abs_self (u 1 - u 2), neg_le_abs (u 1 - u 2)]
  unfold test at *
  linarith [wave_bound d a b t]

/-- Energy residual condition implied by purity of a triple. M may be any
    finite bound on the centered energy of all three tables together. -/
def Spectral (u : Table p) := ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∃ d a b t : ℝ,
    energy (p := p) (fun i => u i - wave d a b t i.val) ≤ δ * M

lemma spectral_approx (hp : 5 ≤ p) {u : Table p} (h : Spectral u) : Approx u := by
  obtain ⟨M,hM,h⟩ := h
  intro ε hε
  obtain ⟨d,a,b,t,h⟩ := h (ε^2 / (M+1)) (by positivity)
  refine ⟨d,a,b,t,fun k hk => ?_⟩
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : ZMod p => (u i - wave d a b t i.val)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (k : ZMod p))
  have h' := hle.trans h
  rw [ZMod.val_natCast_of_lt (by omega : k < p)] at h'
  have q := h'.trans (show ε^2 / (M+1) * M ≤ ε^2 by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < M + 1)]
    nlinarith [sq_nonneg ε])
  exact (sq_le_sq.mp q).trans (le_of_eq (abs_of_pos hε))

def Returns (x : ℝ → State p) := ∃ u : Table p, Spectral u ∧ ∀ a,
    Tendsto (fun t => (x t).1 a / radius (x t)) atTop (𝓝 (u a))

theorem no_spectral_limit (hp : 5 ≤ p) {x : ℝ → State p} (h : Path x) (hb : Basin (x 0)) :
    ¬ Returns x := by
  rintro ⟨u,hu,ht⟩
  have lim : Tendsto (fun t => test (p := p) (fun i => (x t).1 i / radius (x t))) atTop
      (𝓝 (test u)) := ((ht 0).sub (ht 3)).sub (((ht 1).sub (ht 2)).abs.const_mul 3)
  have htest := ge_of_tendsto lim ((eventually_ge_atTop 0).mono fun t ht =>
    uniform_test hb (invariant h hb ht).2)
  have hpos := (norm_mono (basin_safe hb) (invariant h hb le_rfl).2).1
  exact (one_div_pos.mpr hpos).not_ge (htest.trans (approx_test (spectral_approx hp hu)))

def gaussianTable (p : ℕ) [NeZero p] : Measure (Table p) :=
  Measure.pi fun _ : ZMod p => gaussianReal 0 1

def init (p : ℕ) [NeZero p] : Measure (State p) :=
  (gaussianTable p).prod ((gaussianTable p).prod (gaussianTable p))

lemma basin_nonempty (hp : 5 ≤ p) : {y : State p | Basin y}.Nonempty := by
  have nz (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
    intro h
    have hv := ZMod.val_natCast_of_lt hkp
    rw [h,ZMod.val_zero] at hv
    omega
  have h₁ : (1 : ZMod p) ≠ 0 := by simpa using nz 1 (by omega) (by omega)
  have h₂ : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by omega) (by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by omega) (by omega)
  refine ⟨(fun i => if i = 0 then 17 else 3, fun _ => 3, fun _ => 0), ?_⟩
  simp only [mem_ofPred_eq, Basin, energy]
  refine ⟨fun i => by split <;> norm_num, fun _ => by norm_num, ?_⟩
  norm_num [h₁,h₂,h₃]

theorem positive_gaussian_mass (hp : 5 ≤ p) : 0 < init p {y | Basin y} := by
  let hi : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  let hj : (gaussianTable p).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure (fun _ : ZMod p => gaussianReal 0 1)
  let hk : IsProbabilityMeasure (gaussianTable p) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ZMod p => gaussianReal 0 1))
  let hpair : ((gaussianTable p).prod (gaussianTable p)).IsOpenPosMeasure :=
    @Measure.prod.instIsOpenPosMeasure _ _ _ _ _ _ hj _ _ hj inferInstance
  let hfull : (init p).IsOpenPosMeasure :=
    @Measure.prod.instIsOpenPosMeasure _ _ _ _ _ _ hj _ _ hpair inferInstance
  exact basin_open.measure_pos (init p) (basin_nonempty hp)

def Active (y : State p) := ∃ a b, 0 < y.1 a + y.2.1 b

/-- Contradicts the almost-sure conditional claim for *each* trajectory selection,
    even if it is specified up to a null set. -/
theorem refutation (hp : 5 ≤ p) (select : State p → ℝ → State p)
    (h : ∀ᵐ y ∂init p, Active y → Path (select y) ∧ select y 0 = y) :
    ¬ (∀ᵐ y ∂init p, Active y → Returns (select y)) := by
  intro hs
  have bad : ∀ᵐ y ∂init p, ¬ Basin y := by
    filter_upwards [h,hs] with y hy ht
    intro hb
    have ha : Active y := ⟨0,0,safe_allOn (basin_safe hb) 0 0⟩
    obtain ⟨hp',h₀⟩ := hy ha
    exact no_spectral_limit hp hp' (by rwa [h₀]) (ht ha)
  rw [ae_iff] at bad
  simp only [not_not] at bad
  exact (positive_gaussian_mass hp).ne' bad

#print axioms refutation
end AdditionFlow

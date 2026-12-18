/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# MAIS-O88: sign structure of the exact coin-line policy gradient

The definitions `input`, `pre`, `logit`, `hit`, `ret`, `step` transcribe the model of
MAIS-O88 / MAIS-A8 Problem 6.3.

Main results (all for every length `L`, diversity `0 ≤ e ≤ 1`, step `η`, width `m`):

* `ret_mono_left` / `ret_anti_right`: the return is monotone in each logit at a state left of its
  coin and antitone at a state right of its coin.  Hence (`deriv_nonneg_left`, `deriv_nonpos_right`)
  the logit derivatives used by `step` have the sign of `c - p`.
* `step_coin_minus_player`: in one exact policy-gradient step, the "coin minus player" hidden
  weight `w (j,3) - w (j,2)` of every unit moves in the direction of that unit's readout sign.
  This is the monotone quantity behind the positive-diversity analysis.
* `ret_le_floor_pos`: if every logit right of its coin is nonnegative, the return is at most the
  return of the policy that is perfect left of the coin and fair right of it (failure floor `D₊`);
  `ret_le_floor_neg` is the mirror statement for nonpositive logits left of the coin (floor `D₋`).
-/

open Real

noncomputable section
namespace MAIS.CoinSign

abbrev Net (m : ℕ) := Fin m × Fin 4 → ℝ
abbrev Table := ℕ → ℕ → ℝ
variable {m : ℕ}

def input (p c : ℕ) (i : Fin 4) : ℝ := if i = 1 then 1 else if i = 2 then p else c
def pre (w : Net m) (j : Fin m) (p c : ℕ) :=
  ∑ i : Fin 4, if i = 0 then 0 else w (j,i) * input p c i
def logit (w : Net m) : Table := fun p c => ∑ j, w (j,0) * max 0 (pre w j p c)

def hit (L : ℕ) (f : Table) : ℕ → Table
  | 0 => fun p c => if p = c then 1 else 0
  | k+1 => fun p c => if p = c then 1 else
      let q := 1 / (1 + Real.exp (-f p c))
      q * hit L f k (min L (p+1)) c + (1-q) * hit L f k (p-1) c

def ret (L : ℕ) (e : ℚ) (f : Table) : ℝ :=
  (∑ p ∈ Finset.range (L+1), ∑ c ∈ Finset.range (L+1),
    ((if c = L then 1 - (e:ℝ) else 0) + (if c = 0 then 0 else (e:ℝ) / L)) *
    hit L f (2*L) p c) / (L+1:ℝ)

def step (L : ℕ) (e : ℚ) (η : ℝ) (w : Net m) : Net m := fun ji =>
  let f := logit w
  w ji + η * ∑ p ∈ Finset.range (L+1), ∑ c ∈ Finset.range (L+1),
    let d := deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else f x y)) (f p c)
    let u := pre w ji.1 p c
    d * (if ji.2 = 0 then max 0 u else if 0 < u then w (ji.1,0) * input p c ji.2 else 0)

/-! ### The walk with an arbitrary table of right-move probabilities -/

def hitQ (L : ℕ) (Q : Table) : ℕ → Table
  | 0 => fun p c => if p = c then 1 else 0
  | k+1 => fun p c => if p = c then 1 else
      Q p c * hitQ L Q k (min L (p+1)) c + (1 - Q p c) * hitQ L Q k (p-1) c

lemma hitQ_zero (L : ℕ) (Q : Table) (s c : ℕ) : hitQ L Q 0 s c = if s = c then 1 else 0 := rfl

lemma hitQ_succ (L : ℕ) (Q : Table) (k s c : ℕ) : hitQ L Q (k+1) s c =
    if s = c then 1 else
      Q s c * hitQ L Q k (min L (s+1)) c + (1 - Q s c) * hitQ L Q k (s-1) c := rfl

def sig (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

lemma sig_pos (z : ℝ) : 0 < sig z := by unfold sig; positivity

lemma sig_le_one (z : ℝ) : sig z ≤ 1 := by
  unfold sig
  rw [div_le_one (by positivity)]
  linarith [Real.exp_pos (-z)]

lemma sig_mono : Monotone sig := by
  intro a b hab
  unfold sig
  apply one_div_le_one_div_of_le (by positivity)
  have : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

lemma half_le_sig {z : ℝ} (hz : 0 ≤ z) : 1/2 ≤ sig z := by
  have := sig_mono hz
  have h0 : sig 0 = 1/2 := by unfold sig; norm_num
  linarith

lemma sig_le_half {z : ℝ} (hz : z ≤ 0) : sig z ≤ 1/2 := by
  have := sig_mono hz
  have h0 : sig 0 = 1/2 := by unfold sig; norm_num
  linarith

lemma hit_eq (L : ℕ) (f : Table) : ∀ k, hit L f k = hitQ L (fun p c => sig (f p c)) k
  | 0 => rfl
  | k+1 => by
      funext p c
      simp only [hit, hitQ, hit_eq L f k, sig]

section walk
variable (L : ℕ) (Q : Table) (c : ℕ)

/-- `Q` is a probability at every position for coin `c`. -/
def Prob : Prop := ∀ p, 0 ≤ Q p c ∧ Q p c ≤ 1

variable {L Q c}

lemma hitQ_bounds (hQ : Prob Q c) : ∀ k s, 0 ≤ hitQ L Q k s c ∧ hitQ L Q k s c ≤ 1 := by
  intro k
  induction k with
  | zero => intro s; rw [hitQ_zero]; split_ifs <;> norm_num
  | succ k ih =>
    intro s
    rw [hitQ_succ]
    split_ifs with h
    · norm_num
    · obtain ⟨q0, q1⟩ := hQ s
      obtain ⟨a0, a1⟩ := ih (min L (s+1))
      obtain ⟨b0, b1⟩ := ih (s-1)
      constructor
      · have : 0 ≤ 1 - Q s c := by linarith
        positivity
      · nlinarith

lemma hitQ_mono_k (hQ : Prob Q c) : ∀ k s, hitQ L Q k s c ≤ hitQ L Q (k+1) s c := by
  intro k
  induction k with
  | zero =>
    intro s
    rw [hitQ_succ, hitQ_zero]
    split_ifs with h
    · exact le_rfl
    · obtain ⟨q0, q1⟩ := hQ s
      have a0 := (hitQ_bounds (L := L) hQ 0 (min L (s+1))).1
      have b0 := (hitQ_bounds (L := L) hQ 0 (s-1)).1
      have : 0 ≤ 1 - Q s c := by linarith
      positivity
  | succ k ih =>
    intro s
    rw [hitQ_succ L Q k s c, hitQ_succ L Q (k+1) s c]
    split_ifs with h
    · exact le_rfl
    · obtain ⟨q0, q1⟩ := hQ s
      have h1 := ih (min L (s+1))
      have h2 := ih (s-1)
      have : 0 ≤ 1 - Q s c := by linarith
      nlinarith

/-- Left of the coin, being closer to the coin is better. -/
lemma hitQ_left_mono (hQ : Prob Q c) (hc : c ≤ L) :
    ∀ k s, s < c → hitQ L Q k s c ≤ hitQ L Q k (s+1) c := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hne : s ≠ c := by omega
    rw [hitQ_zero, if_neg hne]
    exact (hitQ_bounds hQ 0 _).1
  | succ k ih =>
    intro s hs
    have hne : s ≠ c := by omega
    have hmin : min L (s+1) = s+1 := by omega
    have hA : hitQ L Q (k+1) s c ≤ hitQ L Q k (s+1) c := by
      rw [hitQ_succ, if_neg hne, hmin]
      have hB : hitQ L Q k (s-1) c ≤ hitQ L Q k (s+1) c := by
        rcases Nat.eq_zero_or_pos s with h0 | hpos
        · subst h0; simpa using ih 0 hs
        · have e1 := ih (s-1) (by omega)
          have e2 := ih s hs
          rw [Nat.sub_add_cancel hpos] at e1
          linarith
      obtain ⟨q0, q1⟩ := hQ s
      nlinarith
    exact hA.trans (hitQ_mono_k hQ k (s+1))

/-- Right of the coin, being closer to the coin is better. -/
lemma hitQ_right_mono (hQ : Prob Q c) :
    ∀ k s, c < s → s ≤ L → hitQ L Q k s c ≤ hitQ L Q k (s-1) c := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    have hne : s ≠ c := by omega
    rw [hitQ_zero, if_neg hne]
    exact (hitQ_bounds hQ 0 _).1
  | succ k ih =>
    intro s hs hsL
    have hne : s ≠ c := by omega
    have hA : hitQ L Q (k+1) s c ≤ hitQ L Q k (s-1) c := by
      rw [hitQ_succ, if_neg hne]
      have hB : hitQ L Q k (min L (s+1)) c ≤ hitQ L Q k (s-1) c := by
        rcases Nat.lt_or_ge s L with hlt | hge
        · have hmin : min L (s+1) = s+1 := by omega
          rw [hmin]
          have e1 := ih (s+1) (by omega) (by omega)
          have e2 := ih s hs hsL
          simp only [Nat.add_sub_cancel] at e1
          linarith
        · have hmin : min L (s+1) = s := by omega
          rw [hmin]
          exact ih s hs hsL
      obtain ⟨q0, q1⟩ := hQ s
      nlinarith
    exact hA.trans (hitQ_mono_k hQ k (s-1))

/-- Comparison: raising right-move probabilities left of the coin and lowering them right of the
coin can only help, from every start in `0..L`. -/
lemma hitQ_compare {Q' : Table} (hQ : Prob Q c) (hQ' : Prob Q' c) (hc : c ≤ L)
    (hl : ∀ p, p < c → Q p c ≤ Q' p c) (hr : ∀ p, c < p → Q' p c ≤ Q p c) :
    ∀ k s, s ≤ L → hitQ L Q k s c ≤ hitQ L Q' k s c := by
  intro k
  induction k with
  | zero => intro s _; rw [hitQ_zero, hitQ_zero]
  | succ k ih =>
    intro s hs
    rw [hitQ_succ L Q k s c, hitQ_succ L Q' k s c]
    split_ifs with h
    · exact le_rfl
    · have iA := ih (min L (s+1)) (min_le_left _ _)
      have iB := ih (s-1) (by omega)
      obtain ⟨q0, q1⟩ := hQ s
      obtain ⟨r0, r1⟩ := hQ' s
      rcases Nat.lt_or_gt_of_ne h with hlt | hgt
      · have hmin : min L (s+1) = s+1 := by omega
        rw [hmin] at iA ⊢
        have hBA : hitQ L Q k (s-1) c ≤ hitQ L Q k (s+1) c := by
          rcases Nat.eq_zero_or_pos s with h0 | hpos
          · subst h0; simpa using hitQ_left_mono hQ hc k 0 hlt
          · have e1 := hitQ_left_mono hQ hc k (s-1) (by omega)
            have e2 := hitQ_left_mono hQ hc k s hlt
            rw [Nat.sub_add_cancel hpos] at e1
            linarith
        have hq := hl s hlt
        nlinarith
      · have hBA : hitQ L Q k (min L (s+1)) c ≤ hitQ L Q k (s-1) c := by
          rcases Nat.lt_or_ge s L with hlt | hge
          · have hmin : min L (s+1) = s+1 := by omega
            rw [hmin]
            have e1 := hitQ_right_mono (L := L) hQ k (s+1) (by omega) (by omega)
            have e2 := hitQ_right_mono (L := L) hQ k s hgt hs
            simp only [Nat.add_sub_cancel] at e1
            linarith
          · have hmin : min L (s+1) = s := by omega
            rw [hmin]
            exact hitQ_right_mono hQ k s hgt hs
        have hq := hr s hgt
        nlinarith

end walk

/-- The walk for coin `c` only reads the table at coin `c`. -/
lemma hitQ_congr {L c : ℕ} {Q Q' : Table} (h : ∀ p, Q p c = Q' p c) :
    ∀ k s, hitQ L Q k s c = hitQ L Q' k s c := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; rw [hitQ_succ, hitQ_succ, h s, ih, ih]

/-! ### Consequences for the exact return -/

/-- Coin weights are nonnegative. -/
lemma weight_nonneg {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (c : ℕ) :
    0 ≤ (if c = L then 1 - (e:ℝ) else 0) + (if c = 0 then 0 else (e:ℝ) / L) := by
  have h0 : (0:ℝ) ≤ e := by exact_mod_cast he0
  have h1 : (e:ℝ) ≤ 1 := by exact_mod_cast he1
  have : (0:ℝ) ≤ (e:ℝ) / L := div_nonneg h0 (Nat.cast_nonneg L)
  split_ifs <;> linarith

/-- Generic monotonicity of `ret` from a pointwise comparison of the walks. -/
lemma ret_le_of_hit_le {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {f g : Table}
    (h : ∀ p ∈ Finset.range (L+1), ∀ c ∈ Finset.range (L+1),
      hit L f (2*L) p c ≤ hit L g (2*L) p c) : ret L e f ≤ ret L e g := by
  unfold ret
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro p hp
  apply Finset.sum_le_sum; intro c hc
  exact mul_le_mul_of_nonneg_left (h p hp c hc) (weight_nonneg he0 he1 c)

def upd (f : Table) (p0 c0 : ℕ) (z : ℝ) : Table := fun x y => if x = p0 ∧ y = c0 then z else f x y

lemma prob_sig (f : Table) (c : ℕ) : Prob (fun p c => sig (f p c)) c :=
  fun _ => ⟨(sig_pos _).le, sig_le_one _⟩

/-- The return is monotone in a logit left of its coin. -/
theorem ret_mono_left {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table) {p0 c0 : ℕ}
    (hpc : p0 < c0) : Monotone (fun z => ret L e (upd f p0 c0 z)) := by
  intro z1 z2 hz
  apply ret_le_of_hit_le he0 he1
  intro p hp c hc
  rw [hit_eq, hit_eq]
  have hcL : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  by_cases hcc : c = c0
  · subst hcc
    apply hitQ_compare (prob_sig _ c) (prob_sig _ c) hcL _ _ (2*L) p hpL
    · intro x _
      by_cases hx : x = p0
      · subst hx; simp only [upd, true_and, if_true]; exact sig_mono hz
      · simp [upd, hx]
    · intro x hx
      have : x ≠ p0 := by omega
      simp [upd, this]
  · apply le_of_eq
    apply hitQ_congr
    intro x
    simp [upd, hcc]

/-- The return is antitone in a logit right of its coin. -/
theorem ret_anti_right {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table) {p0 c0 : ℕ}
    (hpc : c0 < p0) : Antitone (fun z => ret L e (upd f p0 c0 z)) := by
  intro z1 z2 hz
  apply ret_le_of_hit_le he0 he1
  intro p hp c hc
  rw [hit_eq, hit_eq]
  have hcL : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  by_cases hcc : c = c0
  · subst hcc
    apply hitQ_compare (prob_sig _ c) (prob_sig _ c) hcL _ _ (2*L) p hpL
    · intro x hx
      have : x ≠ p0 := by omega
      simp [upd, this]
    · intro x _
      by_cases hx : x = p0
      · subst hx; simp only [upd, true_and, if_true]; exact sig_mono hz
      · simp [upd, hx]
  · apply le_of_eq
    apply hitQ_congr
    intro x
    simp [upd, hcc]

theorem deriv_nonneg_left {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table) {p c : ℕ}
    (hpc : p < c) (z : ℝ) :
    0 ≤ deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else f x y)) z :=
  (ret_mono_left (L := L) he0 he1 f hpc).deriv_nonneg

theorem deriv_nonpos_right {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table) {p c : ℕ}
    (hpc : c < p) (z : ℝ) :
    deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else f x y)) z ≤ 0 :=
  (ret_anti_right (L := L) he0 he1 f hpc).deriv_nonpos

/-- Every logit derivative times the signed displacement `c - p` is nonnegative. -/
theorem deriv_mul_disp_nonneg {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table) (p c : ℕ)
    (z : ℝ) :
    0 ≤ deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else f x y)) z *
      ((c:ℝ) - p) := by
  rcases lt_trichotomy p c with h | h | h
  · have : (p:ℝ) < c := by exact_mod_cast h
    exact mul_nonneg (deriv_nonneg_left he0 he1 f h z) (by linarith)
  · subst h; simp
  · have : (c:ℝ) < p := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (deriv_nonpos_right he0 he1 f h z) (by linarith)

/-- **Coin-minus-player monotonicity.**  In one exact policy-gradient step every unit's hidden
weight on the coin minus its hidden weight on the player position moves in the direction of the
unit's readout sign (weakly).  There is no assumption on width, step size or the other units. -/
theorem step_coin_minus_player (L : ℕ) {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (w : Net m) (j : Fin m) :
    (0 ≤ w (j,0) → w (j,3) - w (j,2) ≤ step L e η w (j,3) - step L e η w (j,2)) ∧
    (w (j,0) ≤ 0 → step L e η w (j,3) - step L e η w (j,2) ≤ w (j,3) - w (j,2)) := by
  -- the increment, written as a single double sum
  have key : step L e η w (j,3) - step L e η w (j,2) - (w (j,3) - w (j,2)) =
      η * w (j,0) * ∑ p ∈ Finset.range (L+1), ∑ c ∈ Finset.range (L+1),
        (if 0 < pre w j p c then
          deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else logit w x y)) (logit w p c) *
            ((c:ℝ) - p) else 0) := by
    simp only [step, input]
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    simp only [h30, h31, h32, h20, h21, if_false, if_true]
    have hab : ∀ A B S T : ℝ, A + S - (B + T) - (A - B) = S - T := by intros; ring
    rw [hab, ← mul_sub, mul_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  have hS : 0 ≤ ∑ p ∈ Finset.range (L+1), ∑ c ∈ Finset.range (L+1),
        (if 0 < pre w j p c then
          deriv (fun z : ℝ => ret L e (fun x y => if x=p ∧ y=c then z else logit w x y)) (logit w p c) *
            ((c:ℝ) - p) else 0) := by
    apply Finset.sum_nonneg; intro p _
    apply Finset.sum_nonneg; intro c _
    split_ifs
    · exact deriv_mul_disp_nonneg he0 he1 (logit w) p c _
    · exact le_rfl
  constructor
  · intro ha
    have : 0 ≤ η * w (j,0) * _ := mul_nonneg (mul_nonneg hη ha) hS
    linarith
  · intro ha
    have : η * w (j,0) * _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη ha) hS
    linarith

/-! ### Failure floors -/

/-- Perfect left of the coin, fair right of it. -/
def Qpos : Table := fun p c => if p < c then 1 else 1/2
/-- Fair left of the coin, perfect right of it. -/
def Qneg : Table := fun p c => if c < p then 0 else 1/2

def retQ (L : ℕ) (e : ℚ) (Q : Table) : ℝ :=
  (∑ p ∈ Finset.range (L+1), ∑ c ∈ Finset.range (L+1),
    ((if c = L then 1 - (e:ℝ) else 0) + (if c = 0 then 0 else (e:ℝ) / L)) *
    hitQ L Q (2*L) p c) / (L+1:ℝ)

lemma prob_Qpos (c : ℕ) : Prob Qpos c := by
  intro p; unfold Qpos; split_ifs <;> norm_num
lemma prob_Qneg (c : ℕ) : Prob Qneg c := by
  intro p; unfold Qneg; split_ifs <;> norm_num

/-- **Floor `D₊`.** Nonnegative logits at every state right of its coin cap the return at the
return of the perfect-left/fair-right policy (so failure is at least `D₊ = 1 - retQ Qpos`). -/
theorem ret_le_floor_pos {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table)
    (hf : ∀ p c, c < p → 0 ≤ f p c) : ret L e f ≤ retQ L e Qpos := by
  unfold ret retQ
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro p hp
  apply Finset.sum_le_sum; intro c hc
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg he0 he1 c)
  rw [hit_eq]
  have hcL : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  apply hitQ_compare (prob_sig f c) (prob_Qpos c) hcL _ _ (2*L) p hpL
  · intro x hx; simp only [Qpos, hx, if_true]; exact sig_le_one _
  · intro x hx
    have : ¬ x < c := by omega
    simp only [Qpos, this, if_false]; exact half_le_sig (hf x c hx)

/-- **Floor `D₋`.** Nonpositive logits at every state left of its coin cap the return at the
return of the fair-left/perfect-right policy. -/
theorem ret_le_floor_neg {L : ℕ} {e : ℚ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (f : Table)
    (hf : ∀ p c, p < c → f p c ≤ 0) : ret L e f ≤ retQ L e Qneg := by
  unfold ret retQ
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro p hp
  apply Finset.sum_le_sum; intro c hc
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg he0 he1 c)
  rw [hit_eq]
  have hcL : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  apply hitQ_compare (prob_sig f c) (prob_Qneg c) hcL _ _ (2*L) p hpL
  · intro x hx
    have : ¬ c < x := by omega
    simp only [Qneg, this, if_false]; exact sig_le_half (hf x c hx)
  · intro x hx; simp only [Qneg, hx, if_true]; exact (sig_pos _).le

end MAIS.CoinSign

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two changing sets of minimal interventions. Scores are divided by 4/3.
The comparison type includes every binary DAG on X,Y. Tests are necessary
subfamilies of the full mixtures; their sufficiency proves identification. -/

namespace Chambers
noncomputable section

def rowOK (x : ℝ) : Prop := 1/4 ≤ x ∧ x ≤ 3/4
def edgeOK (x y : ℝ) : Prop := rowOK x ∧ rowOK y ∧ (1/4 ≤ x-y ∨ 1/4 ≤ y-x)

inductive Model where
  | roots (p r : ℝ)
  | xy (p r₀ r₁ : ℝ)
  | yx (r p₀ p₁ : ℝ)

open Model

def valid : Model → Prop
  | roots p r => rowOK p ∧ rowOK r
  | xy p a b => rowOK p ∧ edgeOK a b
  | yx r a b => rowOK r ∧ edgeOK a b

/-- Common optimal actions along a segment. Nonnegative homogeneous coordinates
include the endpoints and avoid an irrelevant normalization. -/
def Seg (a b c d : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ (u*a + v*b) * (u*c + v*d)

/-- Opposite true endpoint signs force proportionality, allowing rival ties. -/
theorem det {a b c d : ℝ} (ha : 0 < a) (hb : b < 0) (h : Seg a b c d) :
    0 ≤ c ∧ d ≤ 0 ∧ a*d = b*c := by
  have hc : 0 ≤ c := by
    by_contra! e
    have z := h 1 0 (by norm_num) (by norm_num)
    simp at z
    exact (not_lt_of_ge z) (mul_neg_of_pos_of_neg ha e)
  have hd : d ≤ 0 := by
    by_contra! e
    have z := h 0 1 (by norm_num) (by norm_num)
    simp at z
    exact (not_lt_of_ge z) (mul_neg_of_neg_of_pos hb e)
  have e := h (-b-d) (a+c) (by linarith) (by linarith)
  have z : (a*d - b*c)^2 = 0 := by nlinarith [sq_nonneg (a*d - b*c)]
  exact ⟨hc, hd, sub_eq_zero.mp (sq_eq_zero_iff.mp z)⟩

def t (p : ℝ) := 1/3 + 2/9*p

/-- Empty-mask scores of pinning X to 0, pinning X to 1, and doing nothing. -/
def xScores : Model → ℝ × ℝ × ℝ
  | roots p r => (r-1/3, r-5/9, r-t p)
  | xy p a b => (a-1/3, b-5/9, (1-p)*(a-1/3)+p*(b-5/9))
  | yx r a b => (r-1/3, r-5/9, r-t ((1-r)*a+r*b))

def xTests (p r : ℝ) (m : Model) : Prop :=
  Seg (r-1/3) (r-5/9) (xScores m).1 (xScores m).2.1 ∧
  Seg (r-1/3) (r-t p) (xScores m).1 (xScores m).2.2

def P (p : ℝ) := 1/4 < p ∧ p < 3/10
def High (r : ℝ) := 1/3 < r ∧ r < 3/8
def Low (r : ℝ) := 1/4 < r ∧ r < 1/3

private theorem reconstruct {p r q s : ℝ} (hp : P p) (hr : High r)
    (h₁ : Seg (r-1/3) (r-5/9) (s-1/3) (s-5/9))
    (h₂ : Seg (r-1/3) (r-t p) (s-1/3) (s-t q)) : s = r ∧ q = p := by
  unfold P at hp; unfold High at hr
  have ha : 0 < r-1/3 := by linarith
  have e := (det ha (by linarith) h₁).2.2
  have eq : s = r := by linarith
  subst s
  have f := (det ha (by unfold t; linarith) h₂).2.2
  rw [mul_comm (r - t p)] at f
  have g := mul_left_cancel₀ ha.ne' f
  unfold t at g
  exact ⟨rfl, by linarith⟩

/-- An X→Y rival would have two rows strictly less than 1/4 apart. -/
private theorem no_xy {a b r : ℝ} (hr : High r) (he : edgeOK a b)
    (h : Seg (r-1/3) (r-5/9) (a-1/3) (b-5/9)) : False := by
  unfold High at hr
  obtain ⟨ha, hb, e⟩ := det (by linarith) (by linarith) h
  let s := (a - 1/3) / (r - 1/3)
  have hpos : 0 < r-1/3 := by linarith
  have hs : 0 ≤ s := div_nonneg ha hpos.le
  have ea : s * (r-1/3) = a - 1/3 := div_mul_cancel₀ _ hpos.ne'
  have eb : s * (r-5/9) = b - 5/9 := by
    apply mul_left_cancel₀ hpos.ne'
    rw [e, show (r - 1/3)*(s*(r - 5/9)) = (r - 5/9)*(s*(r - 1/3)) by ring, ea]
  obtain ⟨_, ⟨hb₁,_⟩, hsep⟩ := he
  have hs2 : s < 2 := by nlinarith [mul_le_mul_of_nonneg_right hr.2.le hs]
  rcases hsep with hsep | hsep <;> linarith

/-- A Y→X rival would have too large a marginal probability of X. -/
private theorem no_yx {p r a b : ℝ} (hp : P p) (hr : High r) (he : edgeOK a b)
    (e : (1-r)*a+r*b = p) : False := by
  unfold P at hp; unfold High at hr
  obtain ⟨⟨ha,_⟩, ⟨hb,_⟩, hsep⟩ := he
  rcases hsep with hsep | hsep
  · nlinarith [mul_le_mul_of_nonneg_left hsep (by linarith : 0 ≤ 1-r)]
  · nlinarith [mul_le_mul_of_nonneg_left hsep (by linarith : 0 ≤ r)]

theorem identify_X {p r : ℝ} (hp : P p) (hr : High r) (m : Model)
    (hm : valid m) (h : xTests p r m) : m = roots p r := by
  cases m with
  | roots q s =>
    obtain ⟨e, f⟩ := reconstruct (q:=q) (s:=s) hp hr h.1 h.2
    rw [e, f]
  | xy q a b => exact (no_xy (a:=a) (b:=b) hr hm.2 h.1).elim
  | yx s a b =>
    obtain ⟨e, f⟩ := reconstruct (q:=(1-s)*a+s*b) (s:=s) hp hr h.1 h.2
    subst s
    exact (no_yx hp hr hm.2 f).elim

/-- The visible X=1 row on the two hard Y endpoints. -/
def yPins (p a b : ℝ) : Prop := Seg (p*(1-5/9)) (p*(-5/9)) (b*(1-5/9)) (a*(-5/9))

/-- For roots and X→Y the X law is invariant under intervening on Y.
The empty-mask endpoints recover the X marginal. In each visible slice,
compare the natural task with each endpoint. -/
def rowTests (w r s z : ℝ) : Prop :=
  Seg (w*(1-z)) (w*(r-z)) (w*(1-z)) (w*(s-z)) ∧
  Seg (w*(r-z)) (w*(-z)) (w*(s-z)) (w*(-z))

def yTests (p r : ℝ) : Model → Prop
  | yx _ a b => yPins p a b
  | roots q s => Seg (1-t p) (-t p) (1-t q) (-t q) ∧
      (q = p → rowTests (1-p) r s (1/3))
  | xy q a b => Seg (1-t p) (-t p) (1-t q) (-t q) ∧
      (q = p → rowTests (1-p) r a (1/3) ∧ rowTests p r b (5/9))

private theorem recover_row {w r s z : ℝ} (hw : 0 < w) (hz : 0 < z) (hz' : z < 1)
    (hne : r ≠ z) (h : rowTests w r s z) : s = r := by
  rcases lt_or_gt_of_ne hne with e | e
  · have hp : 0 < w*(1-z) := mul_pos hw (by linarith)
    have hd := (det hp (mul_neg_of_pos_of_neg hw (sub_neg.mpr e)) h.1).2.2
    rw [mul_comm (w*(r-z))] at hd
    have eq := mul_left_cancel₀ hw.ne' (mul_left_cancel₀ hp.ne' hd)
    linarith
  · have hn : w*(-z) < 0 := mul_neg_of_pos_of_neg hw (by linarith)
    have hd := (det (mul_pos hw (sub_pos.mpr e)) hn h.2).2.2
    rw [mul_comm (w*(-z))] at hd
    have eq := mul_left_cancel₀ hw.ne' (mul_right_cancel₀ hn.ne hd)
    linarith

private theorem natural_p {p q : ℝ} (hp : P p) (h : Seg (1-t p) (-t p) (1-t q) (-t q)) :
    q = p := by
  unfold P at hp
  have e := (det (by unfold t; linarith) (by unfold t; linarith) h).2.2
  unfold t at e
  linarith

theorem identify_Y {p r : ℝ} (hp : P p) (hr : Low r ∨ High r) (m : Model)
    (hm : valid m) (h : yTests p r m) : m = roots p r := by
  have hp0 : 0 < p := by linarith [hp.1]
  have hp1 : 0 < 1-p := by linarith [hp.2]
  have h0 : r ≠ 1/3 := by rcases hr with h | h; exact h.2.ne; exact h.1.ne'
  have h1 : r ≠ 5/9 := by rcases hr with h | h <;> linarith [h.2]
  cases m with
  | roots q s =>
    have eq := natural_p (q:=q) hp h.1
    have e := recover_row hp1 (by norm_num) (by norm_num) h0 (h.2 eq)
    rw [eq, e]
  | xy q a b =>
    have eq := natural_p (q:=q) hp h.1
    have ea := recover_row hp1 (by norm_num) (by norm_num) h0 (h.2 eq).1
    have eb := recover_row hp0 (by norm_num) (by norm_num) h1 (h.2 eq).2
    rcases hm.2.2.2 with h' | h' <;> exfalso <;> linarith
  | yx s a b =>
    change yPins p a b at h
    unfold yPins at h
    have e := (det (by linarith) (by linarith) h).2.2
    have f : p*a = p*b := by linarith
    have e' := mul_left_cancel₀ hp0.ne' f
    rcases hm.2.2.2 with h' | h' <;> exfalso <;> linarith

/-- A common constant-zero policy for every X mixture and both masks. -/
def zeroWorks (mass a b : ℝ) :=
  (1-mass)*(a-1/3) ≤ 0 ∧ mass*(b-5/9) ≤ 0 ∧
  (1-mass)*(a-1/3) + mass*(b-5/9) ≤ 0

private theorem zeros {mass a b : ℝ} (hm : 0 ≤ mass) (hm' : mass ≤ 1)
    (ha : a ≤ 1/3) (hb : b ≤ 5/9) : zeroWorks mass a b := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm') (sub_nonpos.mpr ha)
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hb)
  exact ⟨h₁, h₂, add_nonpos h₁ h₂⟩

theorem ambiguity_X {p r : ℝ} (hp : P p) (hr : Low r) :
    valid (roots p r) ∧ valid (xy p (13/50) (27/50)) ∧
    ∀ mass : ℝ, 0 ≤ mass → mass ≤ 1 →
      zeroWorks mass r r ∧ zeroWorks mass (13/50) (27/50) := by
  unfold P at hp; unfold Low at hr
  have h : rowOK p := by constructor <;> linarith
  refine ⟨⟨h, by constructor <;> linarith⟩, ⟨h, ?_⟩, ?_⟩
  · norm_num [edgeOK, rowOK]
  · intro m h₀ h₁
    exact ⟨zeros h₀ h₁ hr.2.le (by linarith), zeros h₀ h₁ (by norm_num) (by norm_num)⟩

/-- With no environmental intervention, two different X marginals in the
same chamber share every optimal-action sign. -/
theorem masking {p q r : ℝ} (hp : P p) (hq : P q) (hr : Low r ∨ High r) :
    0 ≤ ((1-p)*(r-1/3))*((1-q)*(r-1/3)) ∧ 0 ≤ (p*(r-5/9))*(q*(r-5/9)) ∧
    0 ≤ (r-t p)*(r-t q) := by
  unfold P at hp hq
  have h : r < 3/8 := by rcases hr with h | h <;> linarith [h.2]
  constructor
  · rw [mul_mul_mul_comm, ← sq]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  constructor
  · rw [mul_mul_mul_comm, ← sq]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  · unfold t; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

#print axioms det
#print axioms identify_X
#print axioms identify_Y
#print axioms ambiguity_X
#print axioms masking

end
end Chambers

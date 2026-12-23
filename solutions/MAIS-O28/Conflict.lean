import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! MAIS-O28: balancing indivisible exceptions and bounding a conflict interval. -/

namespace Conflict

/-- `h` bad vertices of common mass `a` and divisible bad mass `c`.
`x` is the amount of divisible mass charged to the first model. -/
def Split (h : ℕ) (a c κ : ℝ) : Prop :=
  ∃ i j : ℕ, i + j = h ∧ ∃ x : ℝ, 0 ≤ x ∧ x ≤ c ∧
    (i : ℝ) * a + x ≤ κ ∧ (j : ℝ) * a + (c - x) ≤ κ

/-- The two obstructions are the larger pile of indivisible atoms and the total mass. -/
theorem split_iff (h : ℕ) (a c κ : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Split h a c κ ↔ max ((((h + 1) / 2 : ℕ) : ℝ) * a) (((h : ℝ) * a + c) / 2) ≤ κ := by
  rw [max_le_iff]
  constructor
  · rintro ⟨i, j, rfl, x, hx, hxc, hi, hj⟩
    constructor
    · have e : (i + j + 1) / 2 ≤ i ∨ (i + j + 1) / 2 ≤ j := by omega
      rcases e with e | e
      · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) ha) (by linarith)
      · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) ha) (by linarith)
    · rw [Nat.cast_add, add_mul]; linarith
  · rintro ⟨hbig, htot⟩
    let i := h / 2
    let j := (h + 1) / 2
    have hij : i + j = h := by unfold i j; omega
    have hi : (i : ℝ) * a ≤ κ := by
      apply le_trans _ hbig
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold i; omega)) ha
    have hj : (j : ℝ) * a ≤ κ := hbig
    have he : (i : ℝ) * a + (j : ℝ) * a = (h : ℝ) * a := by
      rw [← add_mul, ← Nat.cast_add, hij]
    refine ⟨i, j, hij, min c (κ - i * a), le_min hc (by linarith), min_le_left _ _, ?_, ?_⟩
    · linarith [min_le_right c (κ - i * a)]
    · rcases min_choice c (κ - i * a) with e | e <;> rw [e] <;> linarith

/-- If opposite signed gaps both exceed twice the tolerance, no action
probability can satisfy both regret constraints at this observation. -/
theorem opposite (x y p δ : ℝ) (hd : 0 ≤ δ)
    (hx : x < -2 * δ) (hy : 2 * δ < y) :
    δ < (-x) * p ∨ δ < y * (1 - p) := by
  rcases le_total p (1/2 : ℝ) with h | h
  · right
    have h' : 0 < 1 - p := by linarith
    nlinarith [mul_lt_mul_of_pos_right hy h']
  · left
    have h' : 0 < p := by linarith
    nlinarith [mul_lt_mul_of_pos_right hx h']

/-- Mix an unknown gap with the common hard gap `-b`. -/
def mix (x b q : ℝ) := (1 - q) * x - q * b

noncomputable def lower (v b δ : ℝ) := (v + 2 * δ) / (v + b)
noncomputable def upper (y b δ : ℝ) := (y - 2 * δ) / (y + b)

theorem window (x y v b q δ : ℝ) (hd : 0 ≤ δ) (hb : 0 < b)
    (hv : 0 ≤ v) (hxv : x ≤ v) (hy : 0 ≤ y)
    (hl : lower v b δ < q) (hu : q < upper y b δ) :
    0 < q ∧ q < 1 ∧ mix x b q < -2 * δ ∧ 2 * δ < mix y b q := by
  have hvb : 0 < v + b := by linarith
  have hyb : 0 < y + b := by linarith
  have hq : 0 < q := lt_of_le_of_lt (div_nonneg (by linarith) hvb.le) hl
  have hq' : q < 1 := lt_trans hu ((div_lt_iff₀ hyb).mpr (by linarith))
  have h₁ := (div_lt_iff₀ hvb).mp hl
  have h₂ := (lt_div_iff₀ hyb).mp hu
  unfold mix
  exact ⟨hq, hq', by nlinarith [mul_le_mul_of_nonneg_left hxv (sub_nonneg.mpr hq'.le)],
    by linarith⟩

/-- Reflect and interchange the two endpoints if needed. -/
theorem orient (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ y ∧ y - x ≤ 2 * (y - max x 0) ∨
    0 ≤ -x ∧ y - x ≤ 2 * (-x - max (-y) 0) := by
  rcases le_total x 0 with hx | hx
  · rcases le_total y 0 with hy | hy
    · right; rw [max_eq_left (by linarith : 0 ≤ -y)]; constructor <;> linarith
    · rw [max_eq_right hx, max_eq_right (by linarith : -y ≤ 0)]
      rcases le_total (-x) y with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · left; rw [max_eq_left hx]; constructor <;> linarith

/-- Width at most `s` gives a quantitative bound even when the interval is empty. -/
theorem gap_bound (d y v b δ s lam : ℝ) (hd : 0 ≤ δ) (hs : 0 ≤ s) (hd0 : 0 ≤ d)
    (hl : 0 < lam) (hlb : lam ≤ b) (hb : b ≤ 1) (hv : 0 ≤ v)
    (hy : y ≤ 1) (hdv : d ≤ 2 * (y - v))
    (width : upper y b δ - lower v b δ ≤ s) :
    lam * d ≤ 8 * s + 16 * δ := by
  have hyv : v ≤ y := by linarith
  have hp : 0 < y + b := by linarith
  have hp' : 0 < v + b := by linarith
  have hw := mul_le_mul_of_nonneg_right width (mul_pos hp hp').le
  have e : (upper y b δ - lower v b δ) * ((y + b) * (v + b)) =
      b * (y - v) - 2 * δ * (v + y + 2 * b) := by
    unfold upper lower; field_simp; ring
  rw [e] at hw
  have h4 : (y + b) * (v + b) ≤ 4 := by
    nlinarith [mul_le_mul (by linarith : y + b ≤ 2) (by linarith : v + b ≤ 2)
      hp'.le (by norm_num : (0 : ℝ) ≤ 2)]
  have w4 : s * ((y + b) * (v + b)) ≤ s * 4 := mul_le_mul_of_nonneg_left h4 hs
  have e4 : 2 * δ * (v + y + 2 * b) ≤ 2 * δ * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hlb hd0, mul_le_mul_of_nonneg_left hdv (by linarith : 0 ≤ b)]

#print axioms split_iff
#print axioms opposite
#print axioms window
#print axioms orient
#print axioms gap_bound

end Conflict

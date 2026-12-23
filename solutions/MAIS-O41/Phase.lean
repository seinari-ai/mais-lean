import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Proofs for the phase diagram and the strict global / local boundary gap in MAIS-O41. -/
namespace Phase
open Real
noncomputable section

/-- The smaller coefficient of the two true rays beats the angle error. -/
theorem merge_strength (t p : ℝ) (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t < π / 2) (ht0 : 0 < t) :
    1 - cos p ≤ sin p / sin (2*t) ∧ sin p / sin (2*t) ≤ sin (2*t-p) / sin (2*t) := by
  have sp := sin_nonneg_of_nonneg_of_le_pi hp (by linarith)
  have cp := cos_nonneg_of_mem_Icc (x := p) ⟨by linarith, by linarith⟩
  have hs := sin_pos_of_pos_of_lt_pi (x := 2*t) (by linarith) (by linarith)
  have h : 1 - cos p ≤ sin p := by
    nlinarith [sin_sq_add_cos_sq p, mul_nonneg sp cp]
  constructor
  · apply (le_div_iff₀ hs).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (cos_le_one p))
      (sub_nonneg.mpr (sin_le_one (2*t)))]
  · apply div_le_div_of_nonneg_right _ hs.le
    apply sub_nonneg.mp
    rw [sin_sub_sin, show (2*t-p-p)/2 = t-p by ring, show (2*t-p+p)/2 = t by ring]
    have h₁ := sin_nonneg_of_nonneg_of_le_pi (x := t-p) (by linarith) (by linarith)
    have h₂ := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith, by linarith⟩
    positivity

/-- Identity (6); L encodes the activation equality via the half-angle formula. -/
theorem activation_identity (t y L : ℝ)
    (hl : L * (cos y - cos t) = 2*cos t*sin y*(sin t-sin y)) :
    (sin y^3 - sin t*cos y^2)*(cos (t-y)-L) + sin y*sin (t-y)^2 =
      (sin y - cos y*sin (t+y))*(1-L-cos y*(cos y-cos t)) -
      (1-cos (t-y))*sin y*cos (t+y) := by
  rw [cos_sub, sin_sub, sin_add, cos_add]
  linear_combination
    (-cos y^2*sin t - cos y*sin y*cos t - L*sin y + sin y^2*sin t + sin y*sin t^2 +
      sin y*cos t^2) * sin_sq_add_cos_sq y +
    (-cos y^2*sin y + sin y) * sin_sq_add_cos_sq t + cos y*sin y * hl

/-- The bracket is nonnegative on both angular pieces of the late branch. -/
theorem late_bracket (s k v L : ℝ) (hs : s^2 + k^2 = 1) (hk : 0 < k)
    (hv : 0 ≤ v) (hvk : v ≤ k)
    (hl : L ≤ 2*v*k) (hr : L*k ≤ 2*v*s^2) :
    0 ≤ 1-L-k*(k-v) := by
  by_cases he : k^2 ≤ s^2
  · nlinarith
  · have h : 0 ≤ (k-v)*s^2 + v*(k^2-s^2) := by
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hvk) (sq_nonneg _))
        (mul_nonneg hv (sub_nonneg.mpr (le_of_not_ge he)))
    apply nonneg_of_mul_nonneg_left _ hk
    nlinarith [congrArg (· * k) hs]

/-- The late support branch has strictly negative logarithmic derivative. -/
theorem late_exclusion (t y L : ℝ)
    (hl : L * (cos y - cos t) = 2*cos t*sin y*(sin t-sin y))
    (hD : 0 ≤ sin y - cos y*sin (t+y)) (hy : 0 < sin y)
    (hB : 0 ≤ 1-L-cos y*(cos y-cos t)) (hc : cos (t+y) < 0)
    (hq : cos (t-y) < 1) :
    0 < (sin y^3 - sin t*cos y^2)*(cos (t-y)-L) + sin y*sin (t-y)^2 := by
  rw [activation_identity t y L hl]
  have h := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hq) hy) hc
  exact sub_pos.mpr (h.trans_le (mul_nonneg hD hB))

/-- Polynomial identity for the sign after substituting the two-active guard in (8). -/
theorem cross_sign (x y : ℝ) (h : 1 + cos (x+y) ≠ 0) :
    (cos x + cos y)*(sin (x+y)/(1+cos (x+y))) - sin y*(2-cos (x+y)) =
      cos y*sin (x+y) - sin y := by
  field_simp
  rw [sin_add, cos_add]
  linear_combination (-cos y*sin x*cos x + sin y*sin x^2) * sin_sq_add_cos_sq y +
    sin y * sin_sq_add_cos_sq x

/-- The objective lines are encoded by their two solo costs and their joint saving. -/
def score (A b P Q V : ℝ) : ℝ := (A-b)*P + b*Q - V

theorem slope_order (A b b₀ P Q V P₀ Q₀ V₀ : ℝ) (hb : b < b₀)
    (h : score A b P Q V ≤ score A b P₀ Q₀ V₀)
    (h₀ : score A b₀ P₀ Q₀ V₀ ≤ score A b₀ P Q V) :
    Q₀ - P₀ ≤ Q - P := by
  unfold score at *
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hb)
  linarith

/-- Equation (7) excludes every inward left displacement at an earlier b. -/
theorem no_return (A b b₀ P Q V Q₀ V₀ Vleft Vright : ℝ) (hb : b < b₀) (hp : 0 ≤ P)
    (h : score A b P Q V ≤ score A b 0 Q₀ V₀)
    (h₀ : score A b₀ 0 Q₀ V₀ ≤ score A b₀ P Q V)
    (hleft : score A b₀ 0 Q₀ V₀ ≤ score A b₀ P Q₀ Vleft)
    (hright : score A b P Q V ≤ score A b 0 Q Vright)
    (hdec : Q₀ < Q → V-Vright ≤ Vleft-V₀) : P = 0 ∧ Q₀ ≤ Q := by
  have hd := slope_order _ _ _ _ _ _ _ _ _ hb h h₀
  refine ⟨?_, by linarith⟩
  by_contra hn
  have hpos := lt_of_le_of_ne hp (Ne.symm hn)
  have hc := hdec (by linarith)
  unfold score at hleft hright
  linarith [mul_pos (sub_pos.mpr hb) hpos]

theorem recovery_cut (A b P Q V : ℝ) (h : P < Q) :
    0 ≤ score A b P Q V ↔ (V-A*P)/(Q-P) ≤ b := by
  rw [div_le_iff₀ (sub_pos.mpr h)]
  unfold score
  constructor <;> intro he <;> linarith

/-- Rational certificates for the support jump. R = √3. -/
def C (X : ℝ) := (1-X^2)/(1+X^2)
def S (X : ℝ) := 2*X/(1+X^2)
def solo (R X : ℝ) := (1/4 - ((R*C X+S X-1)/2)^2)/2
def f (R Y : ℝ) := 679/2000*solo R Y - 3/20*(R*C Y-1/2)^2
def f' (R Y : ℝ) := -(679/2000)*((R*C Y+S Y-1)/2)*((C Y-R*S Y)/2)
  + 3/10*R*(R*C Y-1/2)*S Y
def joint (R X Y : ℝ) := 3/2 - R/2*(1+X*Y)/(1-X*Y) +
  (1+X^2)*(1+Y^2)/(8*(1-X*Y)^2)
def two (R X Y : ℝ) := 721/2000*solo R X + 679/2000*solo R Y - 3/10*joint R X Y

private theorem root_bounds (R : ℝ) (hr : 0 < R) (hr2 : R^2 = 3) :
    17320508075/10000000000 < R ∧ R < 17320508076/10000000000 := by
  constructor <;> nlinarith

theorem jump_bounds (R : ℝ) (hr : 0 < R) (hr2 : R^2 = 3) :
    let Y := (457:ℝ)/10000
    let U := (209:ℝ)/1000
    let V := (119:ℝ)/1000;
    -210855/1000000 < f R Y ∧ f R Y < -210853/1000000 ∧
    0 < f' R Y ∧ f' R Y < 20/1000000 ∧
    R*S Y - 1/2*((2-R)+Y)/(1-(2-R)*Y) < -7/10000 ∧
    23/100 < R*S V - 1/2*(U+V)/(1-U*V) ∧
    two R U V < -210920/1000000 := by
  obtain ⟨lo,hi⟩ := root_bounds R hr hr2
  dsimp only
  have den : 0 < 1-(2-R)*(457/10000) := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [f,solo,C,S]; nlinarith
  · norm_num [f,solo,C,S]; nlinarith
  · norm_num [f',C,S]; nlinarith
  · norm_num [f',C,S]; nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ den]
    norm_num [S]; nlinarith
  · norm_num [S]; linarith
  · norm_num [two,solo,C,S,joint]; nlinarith

theorem support_gap (R y₀ y v : ℝ) (hr : 0 < R) (hr2 : R^2 = 3)
    (hy : 0 ≤ y) (hy₀ : y₀ < 1)
    (ht : f R (457/10000) + f' R (457/10000)*(y-y₀) ≤ v) :
    two R (209/1000) (119/1000) < v := by
  obtain ⟨h,_,h₁,h₂,_,_,h₃⟩ := jump_bounds R hr hr2
  linarith [mul_pos h₁ (show 0 < y-y₀+1 by linarith)]

#print axioms merge_strength
#print axioms activation_identity
#print axioms late_bracket
#print axioms late_exclusion
#print axioms cross_sign
#print axioms slope_order
#print axioms no_return
#print axioms recovery_cut
#print axioms jump_bounds
#print axioms support_gap
end
end Phase

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer margin certificate and estimates for the C5 frequency calculation. -/
namespace Frequency

def u₁ : Fin 5 → ℤ := ![-6,6,-4,1,3]
def u₂ : Fin 5 → ℤ := ![-6,3,1,-4,6]
def v₁ : Fin 5 → ℤ := ![-4,1,3,-6,6]
def v₂ : Fin 5 → ℤ := ![1,-4,6,-6,3]
def w₁ : Fin 5 → ℤ := ![3,-2,4,1,-7]
def w₂ : Fin 5 → ℤ := ![-2,3,-7,1,4]
def f (a b c : Fin 5) : ℤ := (u₁ a + v₁ b)^2 * w₁ c + (u₂ a + v₂ b)^2 * w₂ c

set_option maxHeartbeats 2000000 in
theorem table_margin : ∀ a b c : Fin 5, c ≠ a+b → 4 ≤ f a b (a+b) - f a b c := by
  decide +kernel

theorem sharp_margin : ∃ a b c : Fin 5, c ≠ a+b ∧ f a b (a+b) - f a b c = 4 := by
  decide +kernel

def energy (a : Fin 5) : ℤ := u₁ a^2 + v₁ a^2 + w₁ a^2 + u₂ a^2 + v₂ a^2 + w₂ a^2

theorem norm_sq : energy 0 + energy 1 + energy 2 + energy 3 + energy 4 = 550 := by
  decide +kernel

theorem box : (2:ℝ) * ((24.002)^2 * 0.002 + 22 * 0.002 * 48.002) < 7 ∧
    (2:ℝ)^3 * 4 - 7 = 25 ∧ 8 * ((10:ℝ)^9)⁻¹ < (19 / (47:ℝ)^3)^2 := by
  norm_num

/-- A negative gradient trajectory on a homogeneous cubic table, with residual p.
The two hypotheses come from Euler's identity and energy dissipation. -/
theorem margin_mono (r g p dr dg : ℝ) (hp : 0 < p) (hr : 0 < r) (hg : 0 < g)
    (he : 3*g*p ≤ r*dr) (hd : dr^2 ≤ p*dg) : 0 ≤ dg*r-3*g*dr := by
  have hdr : 0 < dr := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) he) hr.le
  apply nonneg_of_mul_nonneg_left _ hp
  linarith [mul_le_mul_of_nonneg_left hd hr.le, mul_le_mul_of_nonneg_right he hdr.le]

/-- Fourth-moment comparison (5) after the two-block estimate. -/
theorem product_lower (u v z D E : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : v ≤ z)
    (hd : (u+z)^2 ≤ D) (he : D - 4*u*v + 5/4*v^2 - 3/4*z^2 ≤ E) : D/9 ≤ E := by
  have hz0 := hv.trans hz
  have h : 0 ≤ (z-v)*(5*(z+v)+64*u) := mul_nonneg (sub_nonneg.mpr hz) (by positivity)
  linarith [sq_nonneg (5*v-4*u)]

/-- Sixth-moment estimate (9) after bounding the degree-five term. -/
theorem sixth_upper (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^3 + 15*a^2*b + (141/4)*a*b^2 + 7*b^3 ≤ 6*(a+2*b)*(a+b)^2 := by
  have h : 0 ≤ 5*a^3 + b*(3*a-b)^2 + 3/4*a*b^2 + 4*b^3 := by positivity
  linarith

/-- Sign of the two weighted moments controlling the common phase. -/
theorem rotated_estimate (T U L : ℝ) (hU : 0 ≤ U)
    (h : T - 2*U ≤ 0.051*T) (hl : 0.997*L ≤ T-U) :
    1.04*T ≤ 2.3*U ∧ 1.04*L ≤ 1.2*U := by
  constructor <;> linarith

/-- Same-frequency contradiction, using the product moment and point evaluation. -/
theorem common_exclusion (κ z W M m q : ℝ) (hk : 0 < κ) (hm : 0 < m)
    (hM : 0 ≤ M) (h1 : κ ≤ 0.17*z) (h2 : z^3 ≤ 25*W)
    (h3 : W ≤ 2.3*κ^2*M^2*m) (h4 : M ≤ 0.30) (h5 : m ≤ 0.10)
    (h6 : M ≤ 5*m) (h7 : m*q ≤ 81*1.2*M^2*κ^2)
    (h8 : κ ≤ 0.17*(κ^2*M+10*q)) : False := by
  have hM2 : M^2*m ≤ 0.009 := by
    have hM' : M^2 ≤ 0.09 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hM' hm.le]
  have hc : κ^3 ≤ (0.17*z)^3 := pow_le_pow_left₀ hk.le h1 3
  have hs : κ ≤ 0.0026 := by
    apply le_of_mul_le_mul_right _ (show 0 < κ^2 by positivity)
    linarith [mul_le_mul_of_nonneg_left hM2 (sq_nonneg κ), sq_nonneg κ]
  have hM3 : M^2 ≤ 1.5*m := by nlinarith
  have hq : q ≤ 145.8*κ^2 := by
    apply le_of_mul_le_mul_left _ hm
    linarith [mul_le_mul_of_nonneg_right hM3 (sq_nonneg κ)]
  linarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg κ),
    mul_le_mul_of_nonneg_right hs hk.le]

/-- Normalized mean over the two additive harmonics. -/
theorem cross_deficit (s x y : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : s^2 = 2) :
    s*(x+y) < 0.92 * ((1-x*y)^2+(x+y)^2) := by
  have hs' : s < 1.415 := by nlinarith
  have hw : 0 ≤ x+y := by positivity
  by_cases hh : 2 ≤ x+y
  · nlinarith [mul_le_mul_of_nonneg_right hs'.le hw, sq_nonneg (1-x*y)]
  have ha : 0 ≤ 1-(x+y)^2/4 := by nlinarith
  have hb : 1-(x+y)^2/4 ≤ 1-x*y := by nlinarith [sq_nonneg (x-y)]
  have hc := pow_le_pow_left₀ ha hb 2
  have hd : 0 < 0.92*(1+(x+y)^2/4)^2 - 1.415*(x+y) := by
    have h : 0 ≤ (x+y-1.155)^2 * ((x+y)^2+2*1.155*(x+y)+3*1.155^2) := by positivity
    have h' : 0 ≤ (x+y-1.154)^2 := sq_nonneg _
    linarith [sq_nonneg (x+y-1.153), sq_nonneg (x+y-1.156)]
  linarith [mul_le_mul_of_nonneg_right hs'.le hw]

theorem distinct_exclusion (p a b c : ℝ) (hc : 0 ≤ c) (hp : 0.08 < p)
    (ha : p ≤ 3/8*6*a) (hb : p ≤ 3/8*6*b) (hab : a*b ≤ 0.098^2*c^3)
    (hc' : c ≤ 1/2) : False := by
  have h0 : 0 < 3/8*6*a := by linarith
  have h1 := mul_le_mul ha hb (by linarith : 0 ≤ p) h0.le
  linarith [pow_le_pow_left₀ hc hc' 3, mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 0.08) hp]

#print axioms table_margin
#print axioms sharp_margin
#print axioms norm_sq
#print axioms box
#print axioms margin_mono
#print axioms product_lower
#print axioms sixth_upper
#print axioms rotated_estimate
#print axioms common_exclusion
#print axioms cross_deficit
#print axioms distinct_exclusion
end Frequency

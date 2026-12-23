/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Real
noncomputable section
namespace Dynamics

/-- h is the bisector amplitude divided by √2, z is the negative outer bias. -/
def H (h z : ℝ) := h * (5 / 24 - (max (1 - z / h) 0)^2 * (2 + z / h) / 3)
def U (u z : ℝ) := 4*z - 8*u/3
def Z (h u z : ℝ) := u - 2*z + (max (h-z) 0)^2/h

theorem factor (r : ℝ) : (5/24 - (1-r)^2 * (2+r)/3) =
    (r - 1/2) * (11 - 2*r - 4*r^2) / 12 := by ring

theorem H_sign {h z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) :
    (H h z < 0 ↔ z < h/2) ∧ (H h z = 0 ↔ z = h/2) ∧ (0 < H h z ↔ h/2 < z) := by
  unfold H
  by_cases he : z ≤ h
  · have hl := (div_le_one hh).mpr he
    have hn := div_nonneg hz hh.le
    have hc : 0 < 11 - 2*(z/h) - 4*(z/h)^2 := by nlinarith
    rw [max_eq_left (sub_nonneg.mpr hl), factor]
    have hval : h * ((z / h - 1 / 2) * (11 - 2 * (z / h) - 4 * (z / h) ^ 2) / 12) =
        (z - h/2) * ((11 - 2 * (z / h) - 4 * (z / h) ^ 2) / 12) := by
      field_simp
    rw [hval]
    have hp := div_pos hc (show (0:ℝ) < 12 by norm_num)
    rw [show ((z - h/2) * ((11 - 2 * (z / h) - 4 * (z / h) ^ 2) / 12) < 0) ↔ z < h/2 from by
      constructor
      · intro hneg; by_contra! hhg; exact not_lt.mpr (mul_nonneg (sub_nonneg.mpr hhg) hp.le) hneg
      · intro hneg; exact mul_neg_of_neg_of_pos (sub_neg.mpr hneg) hp]
    rw [mul_eq_zero, mul_pos_iff_of_pos_right hp]
    simp [ne_of_gt hp, sub_pos, sub_eq_zero]
  · have he' := lt_of_not_ge he
    have hn : 1 ≤ z / h := (one_le_div hh).mpr he'.le
    rw [max_eq_right (sub_nonpos.mpr hn)]
    constructor
    · constructor <;> intro h0 <;> nlinarith
    · constructor <;> constructor <;> intro h0 <;> nlinarith

/-- Two scaled ray points trap the entire fast flow: all six face signs. -/
theorem ray_box {a b h u z : ℝ} (ha : 0 < a) (hl : a ≤ h) (hr : h ≤ b)
    (hul : 3*a/4 ≤ u) (hur : u ≤ 3*b/4) (hzl : a/2 ≤ z) (hzr : z ≤ b/2) :
    (h = a → 0 ≤ H h z) ∧ (h = b → H h z ≤ 0) ∧
    (u = 3*a/4 → 0 ≤ U u z) ∧ (u = 3*b/4 → U u z ≤ 0) ∧
    (z = a/2 → 0 ≤ Z h u z) ∧ (z = b/2 → Z h u z ≤ 0) := by
  have hh := ha.trans_le hl
  have hs := H_sign hh (show 0 ≤ z by linarith)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h0; exact not_lt.mp (fun he => by linarith [hs.1.mp he])
  · intro h0; exact not_lt.mp (fun he => by linarith [hs.2.2.mp he])
  · unfold U; intro h0; linarith
  · unfold U; intro h0; linarith
  · intro h0
    unfold Z
    rw [max_eq_left (by linarith)]
    have hx : a/4 ≤ (h-z)^2/h := by rw [le_div_iff₀ hh]; nlinarith
    linarith
  · intro h0
    unfold Z
    have hx : (max (h-z) 0)^2/h ≤ b/4 := by
      rw [div_le_iff₀ hh]
      rcases le_total 0 (h-z) with ht|ht
      · rw [max_eq_left ht]; nlinarith [mul_nonneg ht (sub_nonneg.mpr hr)]
      · rw [max_eq_right ht]; nlinarith
    linarith

theorem fast_stationary {h u z : ℝ} (hh : 0 < h) (hz : 0 ≤ z) :
    (H h z = 0 ∧ U u z = 0 ∧ Z h u z = 0) ↔ (u = 3*h/4 ∧ z = h/2) := by
  have hs := (H_sign hh hz).2.1
  constructor
  · rintro ⟨h₁,h₂,_⟩
    have hz' := hs.mp h₁
    unfold U at h₂; exact ⟨by linarith,hz'⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨hs.mpr h₂,by unfold U; linarith,?_⟩
    rw [Z,h₁,h₂,max_eq_left (by linarith)]
    field_simp; ring

theorem branch_coefficient : Real.sqrt 2 / 2 * (8/11) * (16 * Real.sqrt 2 / 5)^2 =
    2048 * Real.sqrt 2 / 275 := by
  have h : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow,mul_pow,h]; ring

theorem ray_metric : 1 + (1/2)*(3/(4*Real.sqrt 2))^2 + 2*(1/(2*Real.sqrt 2))^2 = 89/64 := by
  have h : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow,mul_pow,h,div_pow,mul_pow,h]; norm_num

theorem self_integral {u z : ℝ} (hu : 0 < 1 + u) :
    let t := z/(1+u)
    t^3/3 + u^2*(1-t^3)/3 - u*z*(1-t^2) + z^2*(1-t) =
      u^2/3-u*z+z^2-(2+u)*z^3/(3*(1+u)^2) := by
  dsimp; field_simp; ring

/-- In the open band changing the encoder moves the output toward the target. -/
theorem band_direction {x β c w u : ℝ} (hu : 0 < u) :
    let g := c - u*(w+β)
    let dw := -x/u - w
    let db := c/u - β
    2*(g-x)*(-u*(dw+db)) = -2*(g-x)^2 := by
  dsimp; field_simp; ring

theorem escape_gain {μ c x h u : ℝ} (ha : x ≤ μ / 8) (hc : μ/2 ≤ c)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hsmall : u*h ≤ μ / 8) :
    (c-u*h-x)^2 ≤ (c-x)^2 - (μ/2)*(u*h) := by
  have hu' := mul_nonneg hu hh
  nlinarith [mul_nonneg (show 0 ≤ 2*(c-x) - u*h - μ/2 by linarith) hu']

theorem speed_energy {a b d B : ℝ} (ha : 0 < a)
    (hd : d ≤ -a*B^2 + b*B) : d ≤ -a*B^2/2 + b^2/(2*a) := by
  rw [add_comm (-a*B^2/2), ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a*B-b),mul_le_mul_of_nonneg_right hd ha.le]

end Dynamics
#print axioms Dynamics.factor
#print axioms Dynamics.H_sign
#print axioms Dynamics.ray_box
#print axioms Dynamics.fast_stationary
#print axioms Dynamics.branch_coefficient
#print axioms Dynamics.ray_metric
#print axioms Dynamics.self_integral
#print axioms Dynamics.band_direction
#print axioms Dynamics.escape_gain
#print axioms Dynamics.speed_energy

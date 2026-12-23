import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
O76. Algebra used in the crossing proof and the finite continuation contract.
The stochastic estimates and convergence theorem are proved in the notes.
-/
namespace MAIS.O76

/-- `g = xy - label₁`, `u = z(1+x+y) - label₂`. -/
def step (x y z e g u : ℝ) := x - e * (y * g + z * u)

theorem difference (x y z e g u : ℝ) :
    step x y z e g u - step y x z e g u = (x-y) * (1+e*g) := by
  unfold step; ring

theorem signKept (x y z e g u : ℝ) (h : 0 < 1+e*g) :
    (step x y z e g u > step y x z e g u ↔ x > y) ∧
    (step x y z e g u = step y x z e g u ↔ x = y) := by
  constructor
  · change step y x z e g u < step x y z e g u ↔ y < x
    rw [← sub_pos, difference, mul_pos_iff_of_pos_right h, sub_pos]
  · rw [← sub_eq_zero, difference, mul_eq_zero, or_iff_left h.ne', sub_eq_zero]

/-- Exact compensation of the quadratic observable by the normal energy. -/
theorem balance (x y z e g u h : ℝ) :
    h * (step x y z e g u ^ 2 - step y x z e g u ^ 2 - (x^2-y^2)) =
      -h * e^2 * g^2 * (x^2-y^2) + (x-y) * (1+e*g) *
        ((z-e*h*u)^2 - z^2 - e^2*h^2*u^2) := by
  unfold step; ring

/-- For p=xy, d=x-y and w=x²-y², the leading term in the cone estimate. -/
theorem coneIdentity (x y : ℝ) :
    4 * (x-y)^2 * (x*y) = (x^2-y^2)^2 - (x-y)^4 := by ring

/-- The derivative of D² has a nonnegative second-order remainder. -/
theorem coneStep (x y c : ℝ) :
    (x-y)^2 * (1+c*(x*y))^2 - (x-y)^2 ≥
      c/2 * ((x^2-y^2)^2 - (x-y)^4) := by
  rw [← coneIdentity]
  nlinarith only [sq_nonneg ((x-y)*c*(x*y))]

/-- The three inputs +, -, fresh require three distinct future rays
(negative y, negative x, origin, respectively). Enumerate input and matching
output in that order. The reconstruction forces an injective carrier. -/
theorem minimum (C : Type) [Fintype C] (encode : Fin 3 → C)
    (decode : C → Fin 3) (ok : ∀ i, decode (encode i) = i) :
    3 ≤ Fintype.card C := by
  have hinj : Function.Injective encode := Function.LeftInverse.injective ok
  simpa using Fintype.card_le_of_injective encode hinj

theorem sufficient : ∃ enc dec : Fin 3 → Fin 3, ∀ i, dec (enc i) = i :=
  ⟨id, id, fun _ => rfl⟩

/-- Blending two scalar factorizations of one gives a positive product gap. -/
theorem blendGap (u v a : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ((a*u+(1-a)*v)*(a/u+(1-a)/v) - 1) * (u*v) = a*(1-a)*(u-v)^2 := by
  have hu' : a/u*u = a := div_mul_cancel₀ _ hu
  have hv' : (1-a)/v*v = 1-a := div_mul_cancel₀ _ hv
  calc
    _ = (a*u+(1-a)*v) * ((a/u*u)*v + ((1-a)/v*v)*u) - u*v := by ring
    _ = _ := by rw [hu', hv']; ring

/-- Consecutive prices with equal total, different squared totals. -/
theorem clocks (e : ℝ) : e+e = 2*e+0 ∧ (2*e)^2+0^2 = 2*(e^2+e^2) := by
  constructor <;> ring

end MAIS.O76

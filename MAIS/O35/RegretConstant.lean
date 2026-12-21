/-
Copyright (c) 2026 Seinari.
Authors: Sara's part of Seinari's AI-assisted research group (Talya and Sara);
ported to this repository by Talya Klinger
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/-!
# MAIS-O35: the regret floor on the parity box

Scalar certificates for the exact regret-floor constant `7δ/(4(1+δ)^2)` on the
three-probability parity box of MAIS-O35.  The mathematics (the overlap radius law, the
geometric-mean threshold and the finite-budget refinement) and these certificates come from
Sara's part of Seinari's AI-assisted research group.

Two models are *ambiguous at regret `δ`* on a question whose expected action gaps have
opposite signs `-x < 0 < y` when one action law is admissible for both, which happens if and
only if `x*y/(x+y) ≤ δ`.  For a child probability `p` (other coordinates fixed) every pure
intervention profile has gap affine in `p`, bounded by one in absolute value even at `p = 0`.
Write the two child probabilities as `b*s^2 < b` with `0 < s < 1`.

* `affine_bound`: every affine gap `a*p + c` with intercept `c ≥ -1` that takes the values
  `-x` at `b*s^2` and `y` at `b` satisfies `x*y/(x+y) ≤ (1-s)/(1+s)`.
* `attain`: the gap `w*(2p-1) - (1-w)` with `w = 1/(2bs)`, a mixture of the coordinate
  reading `2p-1` with the constant `-1`, attains this value; its threshold is at the
  geometric mean `b*s = √(b*s^2 * b)`.
* `inverse`: `(1-s)/(1+s) ≤ δ` if and only if half the probability width,
  `(b - b*s^2)/2`, is at most `2*b*δ/(1+δ)^2`.

At the child endpoint `b = 7/8` the last bound is the floor `7δ/(4(1+δ)^2)`.
-/

namespace MAIS.O35.RegretConstant

variable {s b x y δ : ℝ}

/-- At the probabilities `b*s^2` and `b`, an affine gap whose value at probability zero is at
least `-1` obeys the overlap inequality. The gap is oriented to take the values `-x` and `y`. -/
theorem affine_bound (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hy : 0 < y)
    {a c : ℝ} (h0 : -1 ≤ c) (hl : a*(b*s^2)+c = -x) (hr : a*b+c = y) :
    x*y/(x+y) ≤ (1-s)/(1+s) := by
  have he : x+s^2*y ≤ 1-s^2 := by
    linarith only [hl, congrArg (s^2 * ·) hr,
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-s^2 by nlinarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+s by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (add_pos hx hy).le, sq_nonneg (x-s*y)]

/-- Mixing the coordinate reading `2p-1` at weight `1/(2bs)` with the constant `-1` attains the
bound of `affine_bound`. -/
theorem attain (hs : 0 < s) (hs' : s < 1) (hb : 0 < b) (ht : 1 ≤ 2*b*s) :
    let w := 1/(2*b*s)
    let g := fun p : ℝ => w*(2*p-1)-(1-w)
    0 < w ∧ w ≤ 1 ∧ g (b*s^2) = -(1-s) ∧ g b = (1-s)/s ∧
    (1-s)*((1-s)/s)/((1-s)+(1-s)/s) = (1-s)/(1+s) := by
  have hp : 0 < 1-s := by linarith
  have hn : 0 < (1-s)+(1-s)/s := by positivity
  dsimp
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ht, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [div_eq_div_iff hn.ne' (by positivity)]
    field_simp; ring

/-- Inverting the overlap threshold at the endpoint `b`: half the probability width is at most
`2bδ/(1+δ)^2` exactly when the threshold is at most `δ`. -/
theorem inverse (hd : 0 ≤ δ) (hl : 0 < s) (hu : δ < 1) (hb : 0 < b) :
    (1-s)/(1+s) ≤ δ ↔ (b-b*s^2)/2 ≤ 2*b*δ/(1+δ)^2 := by
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hp : 0 < b * (1-δ+s*(1+δ)) := mul_pos hb (add_pos (sub_pos.mpr hu) (by positivity))
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · intro h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]

end MAIS.O35.RegretConstant

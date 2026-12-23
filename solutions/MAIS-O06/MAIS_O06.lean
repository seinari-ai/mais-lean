import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O6: Geometric Simplicity vs. Legible Mechanisms in Modular Addition

Component lemmas for MAIS-A6, Conjecture 4.9: the explicit mixed fit at width
8, arithmetic for its width-9 padding, interpolation and trigonometric identities,
the singular single-frequency fit and 34 kernel directions at p = 5, H = 9,
and scalar sublevel bounds. Analytic reductions and comparisons between fits
are in the proof note. The global large-width result is cited there from issue 21.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
-/

namespace MAIS_O06

open Real Complex

/-! ## Section 1: Exact Quadratic Integer Rings `ℤ[√5]` and `ℤ[√2]` -/

/-- Elements `a + b√5` of `ℤ[√5]`. -/
structure Z5 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0⟩
def one : Z5 := ⟨1, 0⟩
def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def sq (x : Z5) : Z5 := mul x x

instance : Zero Z5 := ⟨zero⟩
instance : One Z5 := ⟨one⟩
instance : Add Z5 := ⟨add⟩
instance : Neg Z5 := ⟨neg⟩
instance : Sub Z5 := ⟨sub⟩
instance : Mul Z5 := ⟨mul⟩

noncomputable def toReal (x : Z5) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5

lemma toReal_zero : (0 : Z5).toReal = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5 = 0
  norm_num

lemma toReal_add (x y : Z5) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  push_cast; ring

lemma toReal_mul (x y : Z5) : (x * y).toReal = x.toReal * y.toReal := by
  change ((x.a * y.a + 5 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  push_cast
  calc
    (x.a : ℝ) * y.a + 5 * x.b * y.b + (x.a * y.b + x.b * y.a) * Real.sqrt 5
        = (x.a : ℝ) * y.a + (Real.sqrt 5 * Real.sqrt 5) * x.b * y.b +
            (x.a * y.b + x.b * y.a) * Real.sqrt 5 := by rw [h5]
    _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5) := by ring

lemma toReal_sq (x : Z5) : (Z5.sq x).toReal = x.toReal ^ 2 := by
  rw [Z5.sq, show Z5.mul x x = x * x from rfl, toReal_mul, _root_.sq]

lemma toReal_sum_list (l : List Z5) :
    (l.foldl (· + ·) 0).toReal = (l.map Z5.toReal).sum := by
  have aux : ∀ (acc : Z5) (xs : List Z5),
      (xs.foldl (· + ·) acc).toReal = acc.toReal + (xs.map Z5.toReal).sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, toReal_add]
      ring
  rw [aux, toReal_zero, zero_add]

end Z5

/-- Elements `a + b√2` of `ℤ[√2]`. -/
structure Z2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Z2

def zero : Z2 := ⟨0, 0⟩
def one : Z2 := ⟨1, 0⟩
def add (x y : Z2) : Z2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Z2) : Z2 := ⟨-x.a, -x.b⟩
def sub (x y : Z2) : Z2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : Z2) : Z2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def smulInt (k : ℤ) (x : Z2) : Z2 := ⟨k * x.a, k * x.b⟩

instance : Zero Z2 := ⟨zero⟩
instance : One Z2 := ⟨one⟩
instance : Add Z2 := ⟨add⟩
instance : Neg Z2 := ⟨neg⟩
instance : Sub Z2 := ⟨sub⟩
instance : Mul Z2 := ⟨mul⟩

noncomputable def toReal (x : Z2) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

lemma toReal_zero : (0 : Z2).toReal = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 2 = 0
  norm_num

lemma toReal_add (x y : Z2) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 2 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) + ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
  push_cast; ring

lemma toReal_mul (x y : Z2) : (x * y).toReal = x.toReal * y.toReal := by
  change ((x.a * y.a + 2 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 2 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  push_cast
  calc
    (x.a : ℝ) * y.a + 2 * x.b * y.b + (x.a * y.b + x.b * y.a) * Real.sqrt 2
        = (x.a : ℝ) * y.a + (Real.sqrt 2 * Real.sqrt 2) * x.b * y.b +
            (x.a * y.b + x.b * y.a) * Real.sqrt 2 := by rw [h2]
    _ = ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 2) := by ring

lemma toReal_smulInt (k : ℤ) (x : Z2) : (Z2.smulInt k x).toReal = (k : ℝ) * x.toReal := by
  change ((k * x.a : ℤ) : ℝ) + ((k * x.b : ℤ) : ℝ) * Real.sqrt 2 =
    (k : ℝ) * ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2)
  push_cast; ring

lemma toReal_sum_list (l : List Z2) :
    (l.foldl (· + ·) 0).toReal = (l.map Z2.toReal).sum := by
  have aux : ∀ (acc : Z2) (xs : List Z2),
      (xs.foldl (· + ·) acc).toReal = acc.toReal + (xs.map Z2.toReal).sum := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, toReal_add]
      ring
  rw [aux, toReal_zero, zero_add]

end Z2

/-! ## Section 2: Exact `ℤ[√5]` Width-8 Mixed-Frequency Fit `W*_bal ∈ W_0(5, 8)` -/

/-- Scaled `40 * X` table of the gauge-balanced width-8 fit `W*_bal` over `ℤ[√5]`. -/
def WstarX40 : Array (Array Z5) :=
  #[
    #[⟨0, 0⟩, ⟨10, -10⟩, ⟨20, 0⟩, ⟨-20, 0⟩, ⟨-10, 10⟩],
    #[⟨-40, 0⟩, ⟨40, 0⟩, ⟨80, -40⟩, ⟨80, -40⟩, ⟨40, 0⟩],
    #[⟨-40, 0⟩, ⟨200, -80⟩, ⟨40, 0⟩, ⟨-520, 240⟩, ⟨-80, 40⟩],
    #[⟨-20, 0⟩, ⟨-20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨0, -20⟩],
    #[⟨-20, 0⟩, ⟨100, -40⟩, ⟨20, 0⟩, ⟨40, -20⟩, ⟨60, -40⟩],
    #[⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩],
    #[⟨-20, 0⟩, ⟨-20, 0⟩, ⟨-40, 20⟩, ⟨20, 0⟩, ⟨-40, 20⟩],
    #[⟨15, 0⟩, ⟨-5, -10⟩, ⟨25, 0⟩, ⟨30, 5⟩, ⟨-15, -20⟩]
  ]

/-- Scaled `40 * Y` table of the gauge-balanced width-8 fit `W*_bal` over `ℤ[√5]`. -/
def WstarY40 : Array (Array Z5) :=
  #[
    #[⟨-20, 0⟩, ⟨-10, 10⟩, ⟨0, 0⟩, ⟨10, -10⟩, ⟨20, 0⟩],
    #[⟨-80, 40⟩, ⟨-40, 0⟩, ⟨40, 0⟩, ⟨-40, 0⟩, ⟨-80, 40⟩],
    #[⟨-160, 80⟩, ⟨280, -120⟩, ⟨320, -160⟩, ⟨560, -240⟩, ⟨400, -160⟩],
    #[⟨20, 4⟩, ⟨0, -16⟩, ⟨-20, 4⟩, ⟨-20, 4⟩, ⟨20, 4⟩],
    #[⟨-40, 20⟩, ⟨-20, 0⟩, ⟨-100, 40⟩, ⟨20, 0⟩, ⟨-60, 40⟩],
    #[⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨20, 0⟩],
    #[⟨-20, 0⟩, ⟨40, -20⟩, ⟨20, 0⟩, ⟨20, 0⟩, ⟨40, -20⟩],
    #[⟨10, 15⟩, ⟨-35, -10⟩, ⟨-5, 10⟩, ⟨-25, 0⟩, ⟨5, 10⟩]
  ]

/-- Scaled `160 * V` table (`5 × 8`) of the gauge-balanced width-8 fit `W*_bal` over `ℤ[√5]`. -/
def WstarV160 : Array (Array Z5) :=
  #[
    #[⟨0, -32⟩, ⟨35, 15⟩, ⟨18, 8⟩, ⟨-200, 0⟩, ⟨60, 28⟩, ⟨-160, 0⟩, ⟨40, 0⟩, ⟨2688, -1152⟩],
    #[⟨80, 16⟩, ⟨-15, -5⟩, ⟨-7, -3⟩, ⟨100, 20⟩, ⟨0, 0⟩, ⟨170, -70⟩, ⟨40, 40⟩, ⟨-1792, 768⟩],
    #[⟨-80, -16⟩, ⟨-15, -5⟩, ⟨18, 8⟩, ⟨0, 40⟩, ⟨-60, -28⟩, ⟨-10, 30⟩, ⟨40, 0⟩, ⟨1408, -640⟩],
    #[⟨0, 32⟩, ⟨35, 15⟩, ⟨18, 8⟩, ⟨0, -40⟩, ⟨-40, -16⟩, ⟨-10, -30⟩, ⟨-60, -20⟩, ⟨-512, 256⟩],
    #[⟨0, 0⟩, ⟨-40, -20⟩, ⟨-47, -21⟩, ⟨100, -20⟩, ⟨40, 16⟩, ⟨170, 70⟩, ⟨-60, -20⟩, ⟨-1792, 768⟩]
  ]

def wstarXEntry (j : Fin 8) (a : Fin 5) : Z5 := (WstarX40.getD j.val #[]).getD a.val 0
def wstarYEntry (j : Fin 8) (b : Fin 5) : Z5 := (WstarY40.getD j.val #[]).getD b.val 0
def wstarVEntry (c : Fin 5) (j : Fin 8) : Z5 := (WstarV160.getD c.val #[]).getD j.val 0

/-- Scaled integer evaluation `256000 * f_{W*_bal}(a, b)_c` in `ℤ[√5]`. -/
def wstarEvalScaled (c a b : Fin 5) : Z5 :=
  ((List.finRange 8).map fun j =>
    wstarVEntry c j * Z5.sq (wstarXEntry j a + wstarYEntry j b)).foldl (· + ·) 0

/-- All 125 modular-addition fit equations hold identically in `ℤ[√5]`. -/
theorem wstarEvalScaled_exact :
    ∀ c a b : Fin 5,
      wstarEvalScaled c a b = if (a.val + b.val) % 5 = c.val then ⟨256000, 0⟩ else ⟨0, 0⟩ := by
  decide

/-- Real-valued parameters of `W*_bal ∈ ℝ^{120}`. -/
noncomputable def WstarX (j : Fin 8) (a : Fin 5) : ℝ := (wstarXEntry j a).toReal / 40
noncomputable def WstarY (j : Fin 8) (b : Fin 5) : ℝ := (wstarYEntry j b).toReal / 40
noncomputable def WstarV (c : Fin 5) (j : Fin 8) : ℝ := (wstarVEntry c j).toReal / 160

/-- Exact fit theorem over `ℝ`: `W*_bal ∈ W_0(5, 8)` satisfies all 125 equations identically. -/
theorem Wstar_bal_exact_fit (c a b : Fin 5) :
    ((List.finRange 8).map fun j =>
      WstarV c j * (WstarX j a + WstarY j b) ^ 2).sum =
      if (a.val + b.val) % 5 = c.val then (1 : ℝ) else 0 := by
  have hZ := wstarEvalScaled_exact c a b
  have hR := congrArg Z5.toReal hZ
  rw [wstarEvalScaled, Z5.toReal_sum_list] at hR
  have hmap :
      ((List.finRange 8).map fun j => WstarV c j * (WstarX j a + WstarY j b) ^ 2).sum =
        (((List.finRange 8).map fun j =>
          wstarVEntry c j * Z5.sq (wstarXEntry j a + wstarYEntry j b)).map Z5.toReal).sum / 256000 := by
    rw [List.map_map]
    have hterm : ∀ j : Fin 8,
        WstarV c j * (WstarX j a + WstarY j b) ^ 2 =
          (Z5.toReal (wstarVEntry c j * Z5.sq (wstarXEntry j a + wstarYEntry j b))) / 256000 := by
      intro j
      simp only [WstarV, WstarX, WstarY, Z5.toReal_mul, Z5.toReal_sq, Z5.toReal_add]
      ring
    have hdiv : ∀ (l : List (Fin 8)) (g : Fin 8 → ℝ),
        (l.map fun j => g j / 256000).sum = (l.map g).sum / 256000 := by
      intro l g
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih, add_div]
    calc
      ((List.finRange 8).map fun j => WstarV c j * (WstarX j a + WstarY j b) ^ 2).sum
          = ((List.finRange 8).map fun j =>
              (Z5.toReal (wstarVEntry c j * Z5.sq (wstarXEntry j a + wstarYEntry j b))) / 256000).sum := by
            congr 1; apply List.map_congr_left; intro j _; exact hterm j
      _ = ((List.finRange 8).map fun j =>
            Z5.toReal (wstarVEntry c j * Z5.sq (wstarXEntry j a + wstarYEntry j b))).sum / 256000 :=
            hdiv _ _
  rw [hmap, hR]
  split_ifs <;> norm_num [Z5.toReal]

/-- Exact integer norm-squared accumulator `25600 * ‖W*_bal‖²` in `ℤ[√5]`. -/
def wstarNormSqScaled : Z5 :=
  let sx := ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun a =>
    ⟨16, 0⟩ * Z5.sq (wstarXEntry j a)).foldl (· + ·) 0
  let sy := ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun b =>
    ⟨16, 0⟩ * Z5.sq (wstarYEntry j b)).foldl (· + ·) 0
  let sv := ((List.finRange 5).flatMap fun c => (List.finRange 8).map fun j =>
    Z5.sq (wstarVEntry c j)).foldl (· + ·) 0
  sx + sy + sv

theorem wstarNormSqScaled_val : wstarNormSqScaled = ⟨65542160, -28766880⟩ := by
  decide

/-- Exact Euclidean norm squared of `W*_bal` over `ℝ`. -/
noncomputable def WstarNormSq : ℝ :=
  ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun a => WstarX j a ^ 2).sum +
  ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun b => WstarY j b ^ 2).sum +
  ((List.finRange 5).flatMap fun c => (List.finRange 8).map fun j => WstarV c j ^ 2).sum

theorem Wstar_bal_norm_sq_eq :
    WstarNormSq = (819277 : ℝ) / 320 - (179793 : ℝ) / 160 * Real.sqrt 5 := by
  have hZ := congrArg Z5.toReal wstarNormSqScaled_val
  have hdiv : ∀ (l : List Z5), (l.map fun z => z.toReal / 25600).sum = (l.map Z5.toReal).sum / 25600 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp [ih, add_div]
  have h1 : ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun a => WstarX j a ^ 2).sum =
      (((List.finRange 8).flatMap fun j => (List.finRange 5).map fun a =>
        (⟨16, 0⟩ : Z5) * Z5.sq (wstarXEntry j a)).foldl (· + ·) 0).toReal / 25600 := by
    rw [Z5.toReal_sum_list, ← hdiv, List.map_flatMap]
    congr 1; apply List.flatMap_congr; intro j _
    rw [List.map_map]; apply List.map_congr_left; intro a _
    rw [Function.comp_apply, WstarX, Z5.toReal_mul, Z5.toReal_sq]
    have h16 : (⟨16, 0⟩ : Z5).toReal = 16 := by simp [Z5.toReal]
    rw [h16]; ring
  have h2 : ((List.finRange 8).flatMap fun j => (List.finRange 5).map fun b => WstarY j b ^ 2).sum =
      (((List.finRange 8).flatMap fun j => (List.finRange 5).map fun b =>
        (⟨16, 0⟩ : Z5) * Z5.sq (wstarYEntry j b)).foldl (· + ·) 0).toReal / 25600 := by
    rw [Z5.toReal_sum_list, ← hdiv, List.map_flatMap]
    congr 1; apply List.flatMap_congr; intro j _
    rw [List.map_map]; apply List.map_congr_left; intro b _
    rw [Function.comp_apply, WstarY, Z5.toReal_mul, Z5.toReal_sq]
    have h16 : (⟨16, 0⟩ : Z5).toReal = 16 := by simp [Z5.toReal]
    rw [h16]; ring
  have h3 : ((List.finRange 5).flatMap fun c => (List.finRange 8).map fun j => WstarV c j ^ 2).sum =
      (((List.finRange 5).flatMap fun c => (List.finRange 8).map fun j =>
        Z5.sq (wstarVEntry c j)).foldl (· + ·) 0).toReal / 25600 := by
    rw [Z5.toReal_sum_list, ← hdiv, List.map_flatMap]
    congr 1; apply List.flatMap_congr; intro c _
    rw [List.map_map]; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, WstarV, Z5.toReal_sq]
    ring
  rw [WstarNormSq, h1, h2, h3]
  have hsum : wstarNormSqScaled.toReal =
      (((List.finRange 8).flatMap fun j => (List.finRange 5).map fun a =>
        (⟨16, 0⟩ : Z5) * Z5.sq (wstarXEntry j a)).foldl (· + ·) 0).toReal +
      (((List.finRange 8).flatMap fun j => (List.finRange 5).map fun b =>
        (⟨16, 0⟩ : Z5) * Z5.sq (wstarYEntry j b)).foldl (· + ·) 0).toReal +
      (((List.finRange 5).flatMap fun c => (List.finRange 8).map fun j =>
        Z5.sq (wstarVEntry c j)).foldl (· + ·) 0).toReal := by
    simp only [wstarNormSqScaled, Z5.toReal_add]
  have hZ' : wstarNormSqScaled.toReal = (65542160 : ℝ) + (-28766880 : ℝ) * Real.sqrt 5 := by
    simpa [Z5.toReal] using hZ
  linarith

/-- Strict interiority in the MAIS-O6 ball of radius `R_5 = 1 + √(451/10)`:
    `‖W*_bal‖² < 47.6 < 59.44 < R_5²`. -/
theorem Wstar_bal_in_R5_ball :
    WstarNormSq < (1 + Real.sqrt ((451 : ℝ) / 10)) ^ 2 := by
  rw [Wstar_bal_norm_sq_eq]
  have h5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h451_lo : (671 : ℝ) / 100 < Real.sqrt ((451 : ℝ) / 10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-- Non-single-frequency witness on unit `j = 2` of `W*_bal`:
    On `ℤ/5ℤ`, every vector `v ∈ F_0 + F_1` satisfies
    `v(1) + v(4) - 2 v(0) = ((√5 - 1)/2) * (v(2) + v(3) - 2 v(0))` (since
    `cos(2π/5) - 1 = (√5 - 5)/4` and `cos(4π/5) - 1 = (-√5 - 5)/4`, ratio `(3 - √5)/2`,
    equivalently `2(v(1)+v(4)-2v(0)) - (3 - √5)(v(2)+v(3)-2v(0)) = 0`), while every
    `v ∈ F_0 + F_2` satisfies `2(v(1)+v(4)-2v(0)) - (3 + √5)(v(2)+v(3)-2v(0)) = 0`.
    Both linear functionals are strictly nonzero on `WstarX 2`. -/
def unit2TestF1 : Z5 :=
  let v0 := wstarXEntry 2 0
  let d1 := wstarXEntry 2 1 + wstarXEntry 2 4 - (⟨2, 0⟩ : Z5) * v0
  let d2 := wstarXEntry 2 2 + wstarXEntry 2 3 - (⟨2, 0⟩ : Z5) * v0
  (⟨2, 0⟩ : Z5) * d1 - (⟨3, -1⟩ : Z5) * d2

def unit2TestF2 : Z5 :=
  let v0 := wstarXEntry 2 0
  let d1 := wstarXEntry 2 1 + wstarXEntry 2 4 - (⟨2, 0⟩ : Z5) * v0
  let d2 := wstarXEntry 2 2 + wstarXEntry 2 3 - (⟨2, 0⟩ : Z5) * v0
  (⟨2, 0⟩ : Z5) * d1 - (⟨3, 1⟩ : Z5) * d2

theorem unit2TestF1_val : unit2TestF1 = ⟨2800, -1200⟩ := by decide
theorem unit2TestF2_val : unit2TestF2 = ⟨400, -400⟩ := by decide

theorem Wstar_bal_unit2_not_single_freq :
    unit2TestF1.toReal ≠ 0 ∧ unit2TestF2.toReal ≠ 0 := by
  rw [unit2TestF1_val, unit2TestF2_val]
  have h5_lo : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5_hi : Real.sqrt 5 < (23 : ℝ) / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · simp only [Z5.toReal]; norm_num; linarith
  · simp only [Z5.toReal]; norm_num; linarith

/-! ## Section 3: Exact Closed-Form 22-Dimensional Smooth Family `Ψ_22 : U ⊂ ℝ²² → W_0(5, 8)` -/

/-- Euler–Jacobi / Lagrange moment identities for the mixed triple `(a_i, b_i, s_i)` with
    arbitrary distinct nonzero real ratios `t₁, t₂, t₃`:
    - `∑ a_i = C_a`, `∑ a_i t_i = 0`, `∑ a_i t_i² = 0`,
    - `∑ b_i = 0`, `∑ b_i t_i = 0`, `∑ b_i t_i² = C_b`,
    - `∑ a_i s_i = 0`, `∑ a_i s_i t_i = C_a C_s P`, `∑ a_i s_i t_i² = 0`,
    - `∑ b_i s_i = C_b C_s`, `∑ b_i s_i t_i = 0`. -/
theorem lagrange_mixed_triple_moments
    (t₁ t₂ t₃ C_a C_b C_s : ℝ)
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₃ : t₃ ≠ 0)
    (h12 : t₁ - t₂ ≠ 0) (h23 : t₂ - t₃ ≠ 0) (h31 : t₃ - t₁ ≠ 0) :
    let P := t₁ * t₂ * t₃
    let e₁ := t₁ + t₂ + t₃
    let q₁ := (t₁ - t₂) * (t₁ - t₃)
    let q₂ := (t₂ - t₁) * (t₂ - t₃)
    let q₃ := (t₃ - t₁) * (t₃ - t₂)
    let a₁ := C_a * P / (t₁ * q₁)
    let a₂ := C_a * P / (t₂ * q₂)
    let a₃ := C_a * P / (t₃ * q₃)
    let b₁ := C_b / q₁
    let b₂ := C_b / q₂
    let b₃ := C_b / q₃
    let s₁ := C_s * t₁ * (t₁ - e₁)
    let s₂ := C_s * t₂ * (t₂ - e₁)
    let s₃ := C_s * t₃ * (t₃ - e₁)
    (a₁ + a₂ + a₃ = C_a) ∧
    (a₁ * t₁ + a₂ * t₂ + a₃ * t₃ = 0) ∧
    (a₁ * t₁ ^ 2 + a₂ * t₂ ^ 2 + a₃ * t₃ ^ 2 = 0) ∧
    (b₁ + b₂ + b₃ = 0) ∧
    (b₁ * t₁ + b₂ * t₂ + b₃ * t₃ = 0) ∧
    (b₁ * t₁ ^ 2 + b₂ * t₂ ^ 2 + b₃ * t₃ ^ 2 = C_b) ∧
    (a₁ * s₁ + a₂ * s₂ + a₃ * s₃ = 0) ∧
    (a₁ * s₁ * t₁ + a₂ * s₂ * t₂ + a₃ * s₃ * t₃ = C_a * C_s * P) ∧
    (a₁ * s₁ * t₁ ^ 2 + a₂ * s₂ * t₂ ^ 2 + a₃ * s₃ * t₃ ^ 2 = 0) ∧
    (b₁ * s₁ + b₂ * s₂ + b₃ * s₃ = C_b * C_s) ∧
    (b₁ * s₁ * t₁ + b₂ * s₂ * t₂ + b₃ * s₃ * t₃ = 0) := by
  have h21 : t₂ - t₁ ≠ 0 := by intro h; exact h12 (by linarith)
  have h13 : t₁ - t₃ ≠ 0 := by intro h; exact h31 (by linarith)
  have h32 : t₃ - t₂ ≠ 0 := by intro h; exact h23 (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (field_simp [ht₁, ht₂, ht₃, h12, h21, h23, h32, h31, h13]; ring)

/-- Five complex scalar identities used in the first output channel of Ψ₂₂. -/
theorem psi22_c1_channel_exact
    (φX1 φX2 φY1 φY2 σ : ℝ)
    (hσ : σ ≠ 0)
    (hsin_v1 : Real.sin (2 * φY1 - φY2) ≠ 0)
    (hsin_2th : Real.sin (2 * (-(φX1 + φY1) + (φX2 + φY2) / 2 + Real.pi / 2)) ≠ 0) :
    let S₁ := φX1 + φY1
    let S₂ := φX2 + φY2
    let φV1 := -S₁ + S₂ - Real.pi / 2
    let θ₄ := -S₁ + S₂ / 2 + Real.pi / 2
    let θ₆ := θ₄ + Real.pi / 2
    let u₁ := 2 * φX1 - φX2
    let v₁ := 2 * φY1 - φY2
    let ρ₁ := σ * Real.sin u₁ / Real.sin v₁
    let Caρ1 := -1 / (20 * Real.sin (2 * θ₄))
    let A₄ := -(Caρ1 / σ) * Real.cos θ₄
    let A₆ := -(Caρ1 / σ) * Real.sin θ₄
    let twoCsP := -Real.sin (2 * θ₄) / Real.sin v₁
    -- (1) Bilinear (1, -1) = 0 (and identically (-1, 1) = 0, (+1, +1) = 0):
    ((σ * A₄ : ℂ) * Complex.exp (-Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (-Complex.I * θ₆) + (Caρ1 : ℂ) = 0) ∧
    ((σ * A₄ : ℂ) * Complex.exp (Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (Complex.I * θ₆) + (Caρ1 : ℂ) = 0) ∧
    -- (2) Bilinear (-1, -1) = 1/5:
    (2 * ((σ * A₄ : ℂ) * Complex.exp (-3 * Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (-3 * Complex.I * θ₆) + (Caρ1 : ℂ)) *
      Complex.exp (Complex.I * (φV1 - S₁)) = (1 : ℂ) / 5) ∧
    -- (3) Axis (+2, 0) = 0 (scaled by 1/Ca):
    (((-(ρ₁ / σ) * Real.cos θ₄ : ℂ) * Complex.exp (Complex.I * θ₄) +
      (-(ρ₁ / σ) * Real.sin θ₄ : ℂ) * Complex.exp (Complex.I * θ₆) + 1) *
      Complex.exp (Complex.I * u₁) + (twoCsP : ℂ) = 0) ∧
    -- (4) Axis (0, +2) = 0 (scaled by 1/(Ca * ρ1²)):
    (((-(σ / ρ₁) * Real.cos θ₄ : ℂ) * Complex.exp (Complex.I * θ₄) +
      (-(σ / ρ₁) * Real.sin θ₄ : ℂ) * Complex.exp (Complex.I * θ₆) + 1) *
      Complex.exp (Complex.I * v₁) + (twoCsP * (σ / ρ₁) : ℂ) = 0 ∨ ρ₁ = 0) := by
  intro S₁ S₂ φV1 θ₄ θ₆ u₁ v₁ ρ₁ Caρ1 A₄ A₆ twoCsP
  have hθ6_c : Real.cos θ₆ = -Real.sin θ₄ := Real.cos_add_pi_div_two θ₄
  have hθ6_s : Real.sin θ₆ = Real.cos θ₄ := Real.sin_add_pi_div_two θ₄
  have h2th_eq : 2 * θ₄ = Real.pi - (u₁ + v₁) := by
    simp only [θ₄, S₁, S₂, u₁, v₁]; ring
  have hphase : φV1 - S₁ - 2 * θ₄ = -3 * Real.pi / 2 := by
    simp only [φV1, θ₄, S₁, S₂]; ring
  have h1 : (σ * A₄ : ℂ) * Complex.exp (-Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (-Complex.I * θ₆) + (Caρ1 : ℂ) = 0 := by
    have hA4 : σ * A₄ = -Caρ1 * Real.cos θ₄ := by simp only [A₄]; field_simp [hσ]
    have hA6 : σ * A₆ = -Caρ1 * Real.sin θ₄ := by simp only [A₆]; field_simp [hσ]
    rw [show -Complex.I * (θ₄ : ℂ) = ↑(-θ₄) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        show -Complex.I * (θ₆ : ℂ) = ↑(-θ₆) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg, hθ6_c, hθ6_s]
    have hcs : (Real.cos θ₄ : ℂ) ^ 2 + (Real.sin θ₄ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ₄
    have hA4c : (σ * A₄ : ℂ) = (-Caρ1 * Real.cos θ₄ : ℂ) := by exact_mod_cast hA4
    have hA6c : (σ * A₆ : ℂ) = (-Caρ1 * Real.sin θ₄ : ℂ) := by exact_mod_cast hA6
    rw [hA4c, hA6c]
    push_cast at hcs ⊢
    linear_combination -(Caρ1 : ℂ) * hcs
  have h2 : (σ * A₄ : ℂ) * Complex.exp (Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (Complex.I * θ₆) + (Caρ1 : ℂ) = 0 := by
    have hA4 : σ * A₄ = -Caρ1 * Real.cos θ₄ := by simp only [A₄]; field_simp [hσ]
    have hA6 : σ * A₆ = -Caρ1 * Real.sin θ₄ := by simp only [A₆]; field_simp [hσ]
    rw [show Complex.I * (θ₄ : ℂ) = (θ₄ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        show Complex.I * (θ₆ : ℂ) = (θ₆ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [hθ6_c, hθ6_s]
    have hcs : (Real.cos θ₄ : ℂ) ^ 2 + (Real.sin θ₄ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ₄
    have hA4c : (σ * A₄ : ℂ) = (-Caρ1 * Real.cos θ₄ : ℂ) := by exact_mod_cast hA4
    have hA6c : (σ * A₆ : ℂ) = (-Caρ1 * Real.sin θ₄ : ℂ) := by exact_mod_cast hA6
    rw [hA4c, hA6c]
    push_cast at hcs ⊢
    linear_combination -(Caρ1 : ℂ) * hcs
  have h3 : 2 * ((σ * A₄ : ℂ) * Complex.exp (-3 * Complex.I * θ₄) -
      (σ * A₆ : ℂ) * Complex.exp (-3 * Complex.I * θ₆) + (Caρ1 : ℂ)) *
      Complex.exp (Complex.I * (φV1 - S₁)) = (1 : ℂ) / 5 := by
    have hA4c : (σ * A₄ : ℂ) = (-Caρ1 * Real.cos θ₄ : ℂ) := by
      exact_mod_cast (show σ * A₄ = -Caρ1 * Real.cos θ₄ by simp only [A₄]; field_simp [hσ])
    have hA6c : (σ * A₆ : ℂ) = (-Caρ1 * Real.sin θ₄ : ℂ) := by
      exact_mod_cast (show σ * A₆ = -Caρ1 * Real.sin θ₄ by simp only [A₆]; field_simp [hσ])
    have hexp6 : Complex.exp (-3 * Complex.I * (θ₆ : ℂ)) = Complex.I * Complex.exp (-3 * Complex.I * (θ₄ : ℂ)) := by
      rw [show -3 * Complex.I * (θ₆ : ℂ) = (-3 * Complex.I * (θ₄ : ℂ)) + ((-3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        simp only [θ₆]; push_cast; ring]
      rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hc : Real.cos (-3 * Real.pi / 2) = 0 := by
        rw [show -3 * Real.pi / 2 = -(Real.pi / 2) - Real.pi by ring, Real.cos_sub_pi, Real.cos_neg, Real.cos_pi_div_two, neg_zero]
      have hs : Real.sin (-3 * Real.pi / 2) = 1 := by
        rw [show -3 * Real.pi / 2 = -(Real.pi / 2) - Real.pi by ring, Real.sin_sub_pi, Real.sin_neg, Real.sin_pi_div_two, neg_neg]
      rw [hc, hs]; push_cast; ring
    have hpair : (σ * A₄ : ℂ) * Complex.exp (-3 * Complex.I * θ₄) -
        (σ * A₆ : ℂ) * Complex.exp (-3 * Complex.I * θ₆) =
        -(Caρ1 : ℂ) * Complex.exp (-4 * Complex.I * θ₄) := by
      rw [hA4c, hA6c, hexp6]
      have hfactor : Complex.exp (-4 * Complex.I * (θ₄ : ℂ)) =
          Complex.exp (-(θ₄ : ℂ) * Complex.I) * Complex.exp (-3 * Complex.I * (θ₄ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hfactor, show -(θ₄ : ℂ) * Complex.I = ↑(-θ₄) * Complex.I by push_cast; ring, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [hpair]
    have hdiff : (-(Caρ1 : ℂ) * Complex.exp (-4 * Complex.I * θ₄) + (Caρ1 : ℂ)) =
        (Caρ1 : ℂ) * (2 * Complex.I * (Real.sin (2 * θ₄) : ℂ) * Complex.exp (-2 * Complex.I * θ₄)) := by
      have h1e : Complex.exp (2 * Complex.I * (θ₄ : ℂ)) - Complex.exp (-2 * Complex.I * (θ₄ : ℂ)) =
          2 * Complex.I * (Real.sin (2 * θ₄) : ℂ) := by
        rw [show 2 * Complex.I * (θ₄ : ℂ) = ↑(2 * θ₄) * Complex.I by push_cast; ring, Complex.exp_mul_I,
            show -2 * Complex.I * (θ₄ : ℂ) = ↑(-(2 * θ₄)) * Complex.I by push_cast; ring, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Real.cos_neg, Real.sin_neg]; push_cast; ring
      have hmul : (Complex.exp (2 * Complex.I * (θ₄ : ℂ)) - Complex.exp (-2 * Complex.I * (θ₄ : ℂ))) *
          Complex.exp (-2 * Complex.I * (θ₄ : ℂ)) = 1 - Complex.exp (-4 * Complex.I * (θ₄ : ℂ)) := by
        rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
        have hz : 2 * Complex.I * (θ₄ : ℂ) + -2 * Complex.I * (θ₄ : ℂ) = 0 := by ring
        have h4 : -2 * Complex.I * (θ₄ : ℂ) + -2 * Complex.I * (θ₄ : ℂ) = -4 * Complex.I * (θ₄ : ℂ) := by ring
        rw [hz, h4, Complex.exp_zero]
      rw [← h1e, hmul]; ring
    rw [hdiff]
    have hcomb : Complex.exp (-2 * Complex.I * (θ₄ : ℂ)) * Complex.exp (Complex.I * ((φV1 - S₁ : ℝ) : ℂ)) = Complex.I := by
      rw [← Complex.exp_add]
      have ha : -2 * Complex.I * (θ₄ : ℂ) + Complex.I * ((φV1 - S₁ : ℝ) : ℂ) =
          ((-3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        have hp : ((φV1 - S₁ - 2 * θ₄ : ℝ) : ℂ) = ((-3 * Real.pi / 2 : ℝ) : ℂ) := by exact_mod_cast hphase
        push_cast at hp ⊢; linear_combination Complex.I * hp
      rw [ha, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hc : Real.cos (-3 * Real.pi / 2) = 0 := by
        rw [show -3 * Real.pi / 2 = -(Real.pi / 2) - Real.pi by ring, Real.cos_sub_pi, Real.cos_neg, Real.cos_pi_div_two, neg_zero]
      have hs : Real.sin (-3 * Real.pi / 2) = 1 := by
        rw [show -3 * Real.pi / 2 = -(Real.pi / 2) - Real.pi by ring, Real.sin_sub_pi, Real.sin_neg, Real.sin_pi_div_two, neg_neg]
      rw [hc, hs]; push_cast; ring
    have hsin_c : (Real.sin (2 * θ₄) : ℂ) ≠ 0 := by exact_mod_cast hsin_2th
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      2 * ((Caρ1 : ℂ) * (2 * Complex.I * (Real.sin (2 * θ₄) : ℂ) * Complex.exp (-2 * Complex.I * θ₄))) *
          Complex.exp (Complex.I * (φV1 - S₁))
          = 4 * (Caρ1 : ℂ) * (Real.sin (2 * θ₄) : ℂ) * Complex.I *
              (Complex.exp (-2 * Complex.I * θ₄) * Complex.exp (Complex.I * ((φV1 - S₁ : ℝ) : ℂ))) := by
            push_cast; ring
      _ = 4 * (Caρ1 : ℂ) * (Real.sin (2 * θ₄) : ℂ) * (Complex.I * Complex.I) := by rw [hcomb]; ring
      _ = -4 * (Caρ1 : ℂ) * (Real.sin (2 * θ₄) : ℂ) := by rw [hI2]; ring
      _ = (1 : ℂ) / 5 := by
            simp only [Caρ1]; push_cast at hsin_c ⊢; field_simp [hsin_c]; ring
  have hquad_plus : ∀ r : ℂ,
      (-r * (Real.cos θ₄ : ℂ) * Complex.exp (Complex.I * θ₄) +
       -r * (Real.sin θ₄ : ℂ) * Complex.exp (Complex.I * θ₆)) =
      -r * Complex.exp (2 * Complex.I * θ₄) := by
    intro r
    have h1e : Complex.exp (Complex.I * (θ₆ : ℂ)) = Complex.I * Complex.exp (Complex.I * (θ₄ : ℂ)) := by
      rw [show Complex.I * (θ₆ : ℂ) = Complex.I * (θ₄ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        simp only [θ₆]; push_cast; ring]
      rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have h2e : Complex.exp (2 * Complex.I * (θ₄ : ℂ)) =
        Complex.exp ((θ₄ : ℂ) * Complex.I) * Complex.exp (Complex.I * (θ₄ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [h1e, h2e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have h4 : (((-(ρ₁ / σ) * Real.cos θ₄ : ℂ) * Complex.exp (Complex.I * θ₄) +
      (-(ρ₁ / σ) * Real.sin θ₄ : ℂ) * Complex.exp (Complex.I * θ₆) + 1) *
      Complex.exp (Complex.I * u₁) + (twoCsP : ℂ) = 0) := by
    rw [hquad_plus ((ρ₁ : ℂ) / (σ : ℂ))]
    have hrat : (ρ₁ : ℂ) / (σ : ℂ) = (Real.sin u₁ : ℂ) / (Real.sin v₁ : ℂ) := by
      have h : ρ₁ / σ = Real.sin u₁ / Real.sin v₁ := by simp only [ρ₁]; field_simp [hσ]
      exact_mod_cast h
    have h2th_u : 2 * θ₄ + u₁ = Real.pi - v₁ := by linarith [h2th_eq]
    have hsin2th : Real.sin (2 * θ₄) = Real.sin (u₁ + v₁) := by rw [h2th_eq, Real.sin_pi_sub]
    have hexp_u : Complex.exp (2 * Complex.I * (θ₄ : ℂ)) * Complex.exp (Complex.I * (u₁ : ℂ)) =
        -Complex.exp (↑(-v₁) * Complex.I) := by
      rw [← Complex.exp_add]
      have ha : 2 * Complex.I * (θ₄ : ℂ) + Complex.I * (u₁ : ℂ) =
          ((Real.pi - v₁ : ℝ) : ℂ) * Complex.I := by
        have h : ((2 * θ₄ + u₁ : ℝ) : ℂ) = ((Real.pi - v₁ : ℝ) : ℂ) := by exact_mod_cast h2th_u
        push_cast at h ⊢; linear_combination Complex.I * h
      rw [ha, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [add_mul, one_mul, mul_assoc, hexp_u,
        show Complex.I * (u₁ : ℂ) = (u₁ : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg, twoCsP, hrat, hsin2th, Real.sin_add]
    have hsv : (Real.sin v₁ : ℂ) ≠ 0 := by exact_mod_cast hsin_v1
    push_cast at hsv ⊢
    field_simp [hsv]
    ring
  have h5 : (((-(σ / ρ₁) * Real.cos θ₄ : ℂ) * Complex.exp (Complex.I * θ₄) +
      (-(σ / ρ₁) * Real.sin θ₄ : ℂ) * Complex.exp (Complex.I * θ₆) + 1) *
      Complex.exp (Complex.I * v₁) + (twoCsP * (σ / ρ₁) : ℂ) = 0 ∨ ρ₁ = 0) := by
    by_cases hρ : ρ₁ = 0
    · exact Or.inr hρ
    · left
      rw [hquad_plus ((σ : ℂ) / (ρ₁ : ℂ))]
      have hsin_u1 : Real.sin u₁ ≠ 0 := by
        intro hz; apply hρ; simp [ρ₁, hz]
      have hrat : (σ : ℂ) / (ρ₁ : ℂ) = (Real.sin v₁ : ℂ) / (Real.sin u₁ : ℂ) := by
        have h : σ / ρ₁ = Real.sin v₁ / Real.sin u₁ := by
          simp only [ρ₁]; field_simp [hσ, hsin_v1, hsin_u1]
        exact_mod_cast h
      have h2th_v : 2 * θ₄ + v₁ = Real.pi - u₁ := by linarith [h2th_eq]
      have hsin2th : Real.sin (2 * θ₄) = Real.sin (u₁ + v₁) := by rw [h2th_eq, Real.sin_pi_sub]
      have hexp_v : Complex.exp (2 * Complex.I * (θ₄ : ℂ)) * Complex.exp (Complex.I * (v₁ : ℂ)) =
          -Complex.exp (↑(-u₁) * Complex.I) := by
        rw [← Complex.exp_add]
        have ha : 2 * Complex.I * (θ₄ : ℂ) + Complex.I * (v₁ : ℂ) =
            ((Real.pi - u₁ : ℝ) : ℂ) * Complex.I := by
          have h : ((2 * θ₄ + v₁ : ℝ) : ℂ) = ((Real.pi - u₁ : ℝ) : ℂ) := by exact_mod_cast h2th_v
          push_cast at h ⊢; linear_combination Complex.I * h
        rw [ha, Complex.exp_mul_I, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_neg, Real.sin_neg]; push_cast; ring
      rw [add_mul, one_mul, mul_assoc, hexp_v,
          show Complex.I * (v₁ : ℂ) = (v₁ : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_neg, Real.sin_neg, twoCsP, hrat, hsin2th, Real.sin_add]
      have hsu : (Real.sin u₁ : ℂ) ≠ 0 := by exact_mod_cast hsin_u1
      have hsv : (Real.sin v₁ : ℂ) ≠ 0 := by exact_mod_cast hsin_v1
      push_cast at hsu hsv ⊢
      field_simp [hsu, hsv]
      ring
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Arithmetic of the padding bound after the dimension and rank calculations. -/
theorem Wstar_padded_beats_fourier :
    ((120 - 22 : ℚ) / 2) + ((2 * 5 - 1 : ℚ) / 4) = 205 / 4 ∧
    (205 : ℚ) / 4 < 105 / 2 := by
  norm_num

/-! ## Section 4: Singular Single-Frequency Family `w^{sing}_{2p-1}(α)` & Refutation of (C2) -/

/-- Exact pair identity 1–2 for `w^{sing}_{2p-1}(α)`. -/
theorem wSing_pair12_id (u v α : ℝ) :
    (Real.cos (u - α) + Real.sin (v - α)) ^ 2 + (Real.sin (u - α) + Real.cos (v - α)) ^ 2 =
      2 + 2 * Real.sin (u + v - 2 * α) := by
  have hc1 := Real.cos_sq_add_sin_sq (u - α)
  have hc2 := Real.cos_sq_add_sin_sq (v - α)
  have hs : Real.sin (u + v - 2 * α) = Real.sin ((u - α) + (v - α)) := by congr 1; ring
  rw [hs, Real.sin_add]
  nlinarith

/-- Exact pair identity 3–4 for `w^{sing}_{2p-1}(α)`. -/
theorem wSing_pair34_id (u v α : ℝ) :
    (Real.cos (u - α - Real.pi / 4) + Real.sin (v - α - Real.pi / 4)) ^ 2 +
      (Real.sin (u - α - Real.pi / 4) + Real.cos (v - α - Real.pi / 4)) ^ 2 =
      2 - 2 * Real.cos (u + v - 2 * α) := by
  have h := wSing_pair12_id u v (α + Real.pi / 4)
  have hs : Real.sin (u + v - 2 * (α + Real.pi / 4)) = -Real.cos (u + v - 2 * α) := by
    rw [show u + v - 2 * (α + Real.pi / 4) = (u + v - 2 * α) - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two]
  have h1 : u - (α + Real.pi / 4) = u - α - Real.pi / 4 := by ring
  have h2 : v - (α + Real.pi / 4) = v - α - Real.pi / 4 := by ring
  rw [h1, h2, hs] at h
  linarith

/-- Exact alternating bilinear-free linear relation for every frequency `k` of `w^{sing}_{2p-1}(α)`:
    `n_{k,1} - n_{k,2} - n_{k,3} + n_{k,4} = (cos(2u - 2α) - sin(2u - 2α)) - (cos(2v - 2α) - sin(2v - 2α))`.
    This creates `(p - 1)/2` universal extra kernel directions on unit `0` for every odd `p ≥ 3`. -/
theorem wSing_alternating_relation (u v α : ℝ) :
    (Real.cos (u - α) + Real.sin (v - α)) ^ 2 -
    (Real.sin (u - α) + Real.cos (v - α)) ^ 2 -
    (Real.cos (u - α - Real.pi / 4) + Real.sin (v - α - Real.pi / 4)) ^ 2 +
    (Real.sin (u - α - Real.pi / 4) + Real.cos (v - α - Real.pi / 4)) ^ 2 =
      (Real.cos (2 * u - 2 * α) - Real.sin (2 * u - 2 * α)) -
      (Real.cos (2 * v - 2 * α) - Real.sin (2 * v - 2 * α)) := by
  have hcos2 : ∀ t : ℝ, Real.cos t ^ 2 - Real.sin t ^ 2 = Real.cos (2 * t) := fun t => by
    rw [Real.cos_two_mul']
  have hshift_cos : ∀ t : ℝ, Real.cos (2 * (t - Real.pi / 4)) = Real.sin (2 * t) := fun t => by
    rw [show 2 * (t - Real.pi / 4) = 2 * t - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have hshift_sin : ∀ x y : ℝ,
      Real.cos (x - Real.pi / 4) * Real.sin (y - Real.pi / 4) -
      Real.sin (x - Real.pi / 4) * Real.cos (y - Real.pi / 4) =
      Real.cos x * Real.sin y - Real.sin x * Real.cos y := fun x y => by
    have h1 : Real.sin (y - x) = Real.sin ((y - Real.pi / 4) - (x - Real.pi / 4)) := by congr 1; ring
    rw [Real.sin_sub, Real.sin_sub] at h1
    linarith
  have hdiff12 :
      (Real.cos (u - α) + Real.sin (v - α)) ^ 2 - (Real.sin (u - α) + Real.cos (v - α)) ^ 2 =
      Real.cos (2 * (u - α)) - Real.cos (2 * (v - α)) +
      2 * (Real.cos (u - α) * Real.sin (v - α) - Real.sin (u - α) * Real.cos (v - α)) := by
    have hu := hcos2 (u - α); have hv := hcos2 (v - α); linarith
  have hdiff34 :
      (Real.cos (u - α - Real.pi / 4) + Real.sin (v - α - Real.pi / 4)) ^ 2 -
      (Real.sin (u - α - Real.pi / 4) + Real.cos (v - α - Real.pi / 4)) ^ 2 =
      Real.sin (2 * (u - α)) - Real.sin (2 * (v - α)) +
      2 * (Real.cos (u - α) * Real.sin (v - α) - Real.sin (u - α) * Real.cos (v - α)) := by
    have hu := hcos2 ((u - α) - Real.pi / 4)
    have hv := hcos2 ((v - α) - Real.pi / 4)
    have hsu := hshift_cos (u - α); have hsv := hshift_cos (v - α)
    have hcr := hshift_sin (u - α) (v - α)
    have h1 : u - α - Real.pi / 4 = (u - α) - Real.pi / 4 := by ring
    have h2 : v - α - Real.pi / 4 = (v - α) - Real.pi / 4 := by ring
    rw [h1, h2]
    linarith
  have hu2 : 2 * (u - α) = 2 * u - 2 * α := by ring
  have hv2 : 2 * (v - α) = 2 * v - 2 * α := by ring
  rw [hu2, hv2] at hdiff12 hdiff34
  linarith

/-- Pair-shift expansion, including its nonconstant univariate error. -/
theorem wSing_shift_branch_exact (s u v : ℝ) :
    (s + Real.cos u + Real.sin v) ^ 2 + (-s + Real.sin u + Real.cos v) ^ 2 =
      2 + 2 * Real.sin (u + v) + 2 * s ^ 2 +
      2 * s * ((Real.cos u - Real.sin u) - (Real.cos v - Real.sin v)) := by
  have hc1 := Real.cos_sq_add_sin_sq u
  have hc2 := Real.cos_sq_add_sin_sq v
  rw [Real.sin_add]
  nlinarith

/-- Multiplication table `2 * M_mul[i][j][k]` of the real Fourier basis
    `[1, cos(ωa), sin(ωa), cos(2ωa), sin(2ωa)]` on `ℤ/5ℤ`. -/
def Mmul2 : Fin 5 → Fin 5 → Fin 5 → ℤ
  | 0, j, k => if j = k then 2 else 0
  | i, 0, k => if i = k then 2 else 0
  | 1, 1, k => if k = 0 ∨ k = 3 then 1 else 0
  | 2, 2, k => if k = 0 then 1 else if k = 3 then -1 else 0
  | 1, 2, k => if k = 4 then 1 else 0
  | 2, 1, k => if k = 4 then 1 else 0
  | 3, 3, k => if k = 0 ∨ k = 1 then 1 else 0
  | 4, 4, k => if k = 0 then 1 else if k = 1 then -1 else 0
  | 3, 4, k => if k = 2 then -1 else 0
  | 4, 3, k => if k = 2 then -1 else 0
  | 1, 3, k => if k = 1 ∨ k = 3 then 1 else 0
  | 3, 1, k => if k = 1 ∨ k = 3 then 1 else 0
  | 2, 4, k => if k = 1 then 1 else if k = 3 then -1 else 0
  | 4, 2, k => if k = 1 then 1 else if k = 3 then -1 else 0
  | 1, 4, k => if k = 2 then 1 else if k = 4 then -1 else 0
  | 4, 1, k => if k = 2 then 1 else if k = 4 then -1 else 0
  | 2, 3, k => if k = 2 ∨ k = 4 then -1 else 0
  | 3, 2, k => if k = 2 ∨ k = 4 then -1 else 0
  | _, _, _ => 0

/-- Scaled `2 * Xf` coordinates of `w^{sing}_9` (`α₁ = 0, α₂ = 3π/4`) in `ℤ[√2]`. -/
def wSingX2 : Fin 9 → Fin 5 → Z2
  | 0, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨2, 0⟩
  | 2, 2 => ⟨2, 0⟩
  | 3, 1 => ⟨0, 1⟩
  | 3, 2 => ⟨0, 1⟩
  | 4, 1 => ⟨0, -1⟩
  | 4, 2 => ⟨0, 1⟩
  | 5, 3 => ⟨0, -1⟩
  | 5, 4 => ⟨0, 1⟩
  | 6, 3 => ⟨0, -1⟩
  | 6, 4 => ⟨0, -1⟩
  | 7, 3 => ⟨-2, 0⟩
  | 8, 4 => ⟨-2, 0⟩
  | _, _ => 0

/-- Scaled `2 * Yf` coordinates of `w^{sing}_9` (`α₁ = 0, α₂ = 3π/4`) in `ℤ[√2]`. -/
def wSingY2 : Fin 9 → Fin 5 → Z2
  | 0, 0 => ⟨1, 0⟩
  | 1, 2 => ⟨2, 0⟩
  | 2, 1 => ⟨2, 0⟩
  | 3, 1 => ⟨0, -1⟩
  | 3, 2 => ⟨0, 1⟩
  | 4, 1 => ⟨0, 1⟩
  | 4, 2 => ⟨0, 1⟩
  | 5, 3 => ⟨0, -1⟩
  | 5, 4 => ⟨0, -1⟩
  | 6, 3 => ⟨0, -1⟩
  | 6, 4 => ⟨0, 1⟩
  | 7, 4 => ⟨-2, 0⟩
  | 8, 3 => ⟨-2, 0⟩
  | _, _ => 0

/-- Scaled `5 * Vf` coordinates of `w^{sing}_9` (`α₁ = 0, α₂ = 3π/4`) in `ℤ[√2]`. -/
def wSingV5 : Fin 9 → Fin 5 → Z2
  | 0, 0 => ⟨1, 0⟩
  | 0, 1 => ⟨2, 0⟩
  | 0, 2 => ⟨-2, 0⟩
  | 0, 3 => ⟨-2, 0⟩
  | 0, 4 => ⟨-2, 0⟩
  | 1, 2 => ⟨1, 0⟩
  | 2, 2 => ⟨1, 0⟩
  | 3, 1 => ⟨-1, 0⟩
  | 4, 1 => ⟨-1, 0⟩
  | 5, 3 => ⟨1, 0⟩
  | 6, 3 => ⟨1, 0⟩
  | 7, 4 => ⟨1, 0⟩
  | 8, 4 => ⟨1, 0⟩
  | _, _ => 0

/-- Scaled `8 * n_j(ma, mb)` in the Fourier basis of `ℤ/5ℤ`, in `ℤ[√2]`. -/
def wSingN8 (j : Fin 9) (ma mb : Fin 5) : Z2 :=
  let x2 := if mb = 0 then
    ((List.finRange 5).flatMap fun p1 => (List.finRange 5).map fun p2 =>
      Z2.smulInt (Mmul2 p1 p2 ma) (wSingX2 j p1 * wSingX2 j p2)).foldl (· + ·) 0
    else 0
  let y2 := if ma = 0 then
    ((List.finRange 5).flatMap fun p1 => (List.finRange 5).map fun p2 =>
      Z2.smulInt (Mmul2 p1 p2 mb) (wSingY2 j p1 * wSingY2 j p2)).foldl (· + ·) 0
    else 0
  let xy := Z2.smulInt 4 (wSingX2 j ma * wSingY2 j mb)
  x2 + y2 + xy

/-- Target `40 * δ_{a+b}` in the real Fourier basis `[1, c1, s1, c2, s2]`:
    `δ_{a+b}(c) = (1/5) + (2/5)(c1(c)(c1(a)c1(b)-s1(a)s1(b)) + s1(c)(s1(a)c1(b)+c1(a)s1(b))
                              + c2(c)(c2(a)c2(b)-s2(a)s2(b)) + s2(c)(s2(a)c2(b)+c2(a)s2(b)))`. -/
def targetF40 : Fin 5 → Fin 5 → Fin 5 → Z2
  | 0, 0, 0 => ⟨8, 0⟩
  | 1, 1, 1 => ⟨16, 0⟩
  | 1, 2, 2 => ⟨-16, 0⟩
  | 2, 2, 1 => ⟨16, 0⟩
  | 2, 1, 2 => ⟨16, 0⟩
  | 3, 3, 3 => ⟨16, 0⟩
  | 3, 4, 4 => ⟨-16, 0⟩
  | 4, 4, 3 => ⟨16, 0⟩
  | 4, 3, 4 => ⟨16, 0⟩
  | _, _, _ => 0

/-- Exact Fourier-basis verification of all 125 equations for `w^{sing}_9 ∈ W_0^{sf}(5, 9)`. -/
theorem wSing_p5_exact_fit :
    ∀ mc ma mb : Fin 5,
      ((List.finRange 9).map fun j => wSingV5 j mc * wSingN8 j ma mb).foldl (· + ·) 0 =
        targetF40 mc ma mb := by
  decide

/-- Exact Euclidean norm squared of `w^{sing}_9` equals `‖w^F_9‖² = 451/10 < R_5²`.
    In physical space, `‖1‖² = 5` and `‖c_k‖² = ‖s_k‖² = 5/2`, so the Fourier-basis metric
    weight is `w_0 = 5`, `w_m = 5/2` (`m ≥ 1`). -/
def metricWeight2 : Fin 5 → ℤ
  | 0 => 10
  | _ => 5

theorem wSing_p5_norm_sq_scaled :
    let sx := ((List.finRange 9).flatMap fun j => (List.finRange 5).map fun m =>
      Z2.smulInt (25 * metricWeight2 m) (wSingX2 j m * wSingX2 j m)).foldl (· + ·) 0
    let sy := ((List.finRange 9).flatMap fun j => (List.finRange 5).map fun m =>
      Z2.smulInt (25 * metricWeight2 m) (wSingY2 j m * wSingY2 j m)).foldl (· + ·) 0
    let sv := ((List.finRange 9).flatMap fun j => (List.finRange 5).map fun m =>
      Z2.smulInt (4 * metricWeight2 m) (wSingV5 j m * wSingV5 j m)).foldl (· + ·) 0
    sx + sy + sv = ⟨9020, 0⟩ := by
  decide

theorem wSing_p5_norm_sq_eq_fourier : (9020 : ℚ) / 200 = 451 / 10 := by norm_num

/-- Fast sparse lookup equivalent to `wSingN8`, proved identical on all `9 × 5 × 5 = 225` triples. -/
def wSingN8Fast : Fin 9 → Fin 5 → Fin 5 → Z2
  | 0, 0, 0 => ⟨8, 0⟩
  | 1, 0, 0 => ⟨8, 0⟩
  | 1, 0, 3 => ⟨-4, 0⟩
  | 1, 1, 2 => ⟨16, 0⟩
  | 1, 3, 0 => ⟨4, 0⟩
  | 2, 0, 0 => ⟨8, 0⟩
  | 2, 0, 3 => ⟨4, 0⟩
  | 2, 2, 1 => ⟨16, 0⟩
  | 2, 3, 0 => ⟨-4, 0⟩
  | 3, 0, 0 => ⟨8, 0⟩
  | 3, 0, 4 => ⟨-4, 0⟩
  | 3, 1, 1 => ⟨-8, 0⟩
  | 3, 1, 2 => ⟨8, 0⟩
  | 3, 2, 1 => ⟨-8, 0⟩
  | 3, 2, 2 => ⟨8, 0⟩
  | 3, 4, 0 => ⟨4, 0⟩
  | 4, 0, 0 => ⟨8, 0⟩
  | 4, 0, 4 => ⟨4, 0⟩
  | 4, 1, 1 => ⟨-8, 0⟩
  | 4, 1, 2 => ⟨-8, 0⟩
  | 4, 2, 1 => ⟨8, 0⟩
  | 4, 2, 2 => ⟨8, 0⟩
  | 4, 4, 0 => ⟨-4, 0⟩
  | 5, 0, 0 => ⟨8, 0⟩
  | 5, 0, 2 => ⟨-4, 0⟩
  | 5, 2, 0 => ⟨4, 0⟩
  | 5, 3, 3 => ⟨8, 0⟩
  | 5, 3, 4 => ⟨8, 0⟩
  | 5, 4, 3 => ⟨-8, 0⟩
  | 5, 4, 4 => ⟨-8, 0⟩
  | 6, 0, 0 => ⟨8, 0⟩
  | 6, 0, 2 => ⟨4, 0⟩
  | 6, 2, 0 => ⟨-4, 0⟩
  | 6, 3, 3 => ⟨8, 0⟩
  | 6, 3, 4 => ⟨-8, 0⟩
  | 6, 4, 3 => ⟨8, 0⟩
  | 6, 4, 4 => ⟨-8, 0⟩
  | 7, 0, 0 => ⟨8, 0⟩
  | 7, 0, 1 => ⟨-4, 0⟩
  | 7, 1, 0 => ⟨4, 0⟩
  | 7, 3, 4 => ⟨16, 0⟩
  | 8, 0, 0 => ⟨8, 0⟩
  | 8, 0, 1 => ⟨4, 0⟩
  | 8, 1, 0 => ⟨-4, 0⟩
  | 8, 4, 3 => ⟨16, 0⟩
  | _, _, _ => 0

theorem wSingN8_eq_fast : ∀ j ma mb, wSingN8 j ma mb = wSingN8Fast j ma mb := by decide

/-- Scaled `40 * (df_{w^{sing}_9} · v)` evaluated on a sparse tangent vector
    `v = [(colIdx, coeff)]` in `ℤ[√2]`, where `colIdx = 15*j + {0..4: dx, 5..9: dy, 10..14: dv}`. -/
def evalJcol40 (mc ma mb : Fin 5) (col : ℕ) (val : Z2) : Z2 :=
  let j_n := col / 15
  let loc := col % 15
  if h : j_n < 9 then
    let j : Fin 9 := ⟨j_n, h⟩
    if h1 : loc < 5 then
      let v := wSingV5 j mc
      if v == 0 then 0 else
      let m : Fin 5 := ⟨loc, h1⟩
      if mb != 0 && m != ma then 0 else
      let tx := if mb = 0 then
        ((List.finRange 5).map fun p1 =>
          Z2.smulInt (4 * Mmul2 m p1 ma) (wSingX2 j p1)).foldl (· + ·) 0
        else 0
      let ty := if m = ma then Z2.smulInt 8 (wSingY2 j mb) else 0
      v * (tx + ty) * val
    else if h2 : loc < 10 then
      let v := wSingV5 j mc
      if v == 0 then 0 else
      let m : Fin 5 := ⟨loc - 5, by omega⟩
      if ma != 0 && m != mb then 0 else
      let ty := if ma = 0 then
        ((List.finRange 5).map fun p1 =>
          Z2.smulInt (4 * Mmul2 m p1 mb) (wSingY2 j p1)).foldl (· + ·) 0
        else 0
      let tx := if m = mb then Z2.smulInt 8 (wSingX2 j ma) else 0
      v * (tx + ty) * val
    else
      let m : Fin 5 := ⟨loc - 10, by have : loc < 15 := Nat.mod_lt col (by norm_num); omega⟩
      if m = mc then Z2.smulInt 5 (wSingN8Fast j ma mb) * val else 0
  else 0

def evalJvec40 (mc ma mb : Fin 5) (entries : List (ℕ × Z2)) : Z2 :=
  (entries.map fun e => evalJcol40 mc ma mb e.1 e.2).foldl (· + ·) 0

/-- The 34 explicit sparse kernel vectors `(freeCol, diagScale, sparseEntries)` of `df_{w^{sing}_9}`
    over `ℤ[√2]` (244 total nonzero entries across 34 columns). -/
def wSingKer34 : List (ℕ × ℤ × List (ℕ × Z2)) :=
[
  (5, 1, [(0, ⟨-1, 0⟩), (5, ⟨1, 0⟩)]),
  (14, 4, [(0, ⟨5, 0⟩), (10, ⟨-2, 0⟩), (11, ⟨-4, 0⟩), (12, ⟨4, 0⟩), (13, ⟨4, 0⟩), (14, ⟨4, 0⟩)]),
  (20, 1, [(15, ⟨-1, 0⟩), (20, ⟨1, 0⟩)]),
  (27, 2, [(16, ⟨-5, 0⟩), (22, ⟨-5, 0⟩), (27, ⟨2, 0⟩)]),
  (35, 1, [(30, ⟨-1, 0⟩), (35, ⟨1, 0⟩)]),
  (36, 1, [(16, ⟨-1, 0⟩), (22, ⟨1, 0⟩), (32, ⟨-1, 0⟩), (36, ⟨1, 0⟩)]),
  (37, 1, [(17, ⟨-1, 0⟩), (21, ⟨-1, 0⟩), (31, ⟨1, 0⟩), (37, ⟨1, 0⟩)]),
  (42, 2, [(16, ⟨-5, 0⟩), (22, ⟨5, 0⟩), (32, ⟨-10, 0⟩), (42, ⟨2, 0⟩)]),
  (50, 1, [(45, ⟨-1, 0⟩), (50, ⟨1, 0⟩)]),
  (56, 4, [(46, ⟨0, 5⟩), (47, ⟨0, 5⟩), (51, ⟨0, -5⟩), (52, ⟨0, 5⟩), (56, ⟨4, 0⟩)]),
  (62, 5, [(11, ⟨0, -2⟩), (26, ⟨0, 1⟩), (41, ⟨0, 1⟩), (46, ⟨5, 0⟩), (47, ⟨-5, 0⟩), (61, ⟨5, 0⟩), (62, ⟨5, 0⟩)]),
  (65, 1, [(60, ⟨-1, 0⟩), (65, ⟨1, 0⟩)]),
  (66, 5, [(11, ⟨0, -2⟩), (26, ⟨0, 1⟩), (41, ⟨0, 1⟩), (47, ⟨-5, 0⟩), (52, ⟨5, 0⟩), (61, ⟨5, 0⟩), (66, ⟨5, 0⟩)]),
  (67, 1, [(47, ⟨-1, 0⟩), (51, ⟨-1, 0⟩), (61, ⟨1, 0⟩), (67, ⟨1, 0⟩)]),
  (71, 4, [(11, ⟨8, 0⟩), (26, ⟨-4, 0⟩), (41, ⟨-4, 0⟩), (46, ⟨0, -5⟩), (47, ⟨0, 15⟩), (51, ⟨0, 5⟩), (52, ⟨0, -5⟩), (61, ⟨0, -20⟩), (71, ⟨4, 0⟩)]),
  (72, 1, [(12, ⟨-2, 0⟩), (17, ⟨-5, 0⟩), (31, ⟨5, 0⟩), (57, ⟨1, 0⟩), (72, ⟨1, 0⟩)]),
  (74, 4, [(3, ⟨5, 0⟩), (4, ⟨-5, 0⟩), (8, ⟨-5, 0⟩), (9, ⟨5, 0⟩), (11, ⟨8, 0⟩), (12, ⟨8, 0⟩), (17, ⟨20, 0⟩), (22, ⟨20, 0⟩), (25, ⟨-2, 0⟩), (26, ⟨-8, 0⟩), (28, ⟨4, 0⟩), (29, ⟨4, 0⟩), (31, ⟨-20, 0⟩), (32, ⟨-20, 0⟩), (40, ⟨2, 0⟩), (43, ⟨-4, 0⟩), (44, ⟨-4, 0⟩), (46, ⟨0, -10⟩), (47, ⟨0, 10⟩), (51, ⟨0, 10⟩), (52, ⟨0, -10⟩), (55, ⟨2, 0⟩), (57, ⟨-8, 0⟩), (58, ⟨-4, 0⟩), (59, ⟨-4, 0⟩), (61, ⟨0, -20⟩), (70, ⟨-2, 0⟩), (73, ⟨4, 0⟩), (74, ⟨4, 0⟩)]),
  (80, 1, [(75, ⟨-1, 0⟩), (80, ⟨1, 0⟩)]),
  (88, 4, [(78, ⟨0, 5⟩), (79, ⟨0, -5⟩), (83, ⟨0, 5⟩), (84, ⟨0, 5⟩), (88, ⟨4, 0⟩)]),
  (95, 1, [(90, ⟨-1, 0⟩), (95, ⟨1, 0⟩)]),
  (98, 1, [(78, ⟨-1, 0⟩), (84, ⟨1, 0⟩), (94, ⟨-1, 0⟩), (98, ⟨1, 0⟩)]),
  (99, 1, [(79, ⟨-1, 0⟩), (83, ⟨-1, 0⟩), (93, ⟨1, 0⟩), (99, ⟨1, 0⟩)]),
  (103, 4, [(78, ⟨0, 5⟩), (79, ⟨0, -5⟩), (83, ⟨0, -5⟩), (84, ⟨0, -5⟩), (93, ⟨0, 10⟩), (94, ⟨0, 10⟩), (103, ⟨4, 0⟩)]),
  (110, 1, [(105, ⟨-1, 0⟩), (110, ⟨1, 0⟩)]),
  (119, 2, [(108, ⟨5, 0⟩), (114, ⟨5, 0⟩), (119, ⟨2, 0⟩)]),
  (120, 10, [(3, ⟨5, 0⟩), (4, ⟨-5, 0⟩), (8, ⟨-5, 0⟩), (9, ⟨5, 0⟩), (11, ⟨8, 0⟩), (12, ⟨8, 0⟩), (17, ⟨20, 0⟩), (22, ⟨20, 0⟩), (25, ⟨-2, 0⟩), (26, ⟨-8, 0⟩), (28, ⟨4, 0⟩), (31, ⟨-20, 0⟩), (32, ⟨-20, 0⟩), (40, ⟨2, 0⟩), (43, ⟨-4, 0⟩), (46, ⟨0, -10⟩), (47, ⟨0, 10⟩), (51, ⟨0, 10⟩), (52, ⟨0, -10⟩), (55, ⟨2, 0⟩), (57, ⟨-8, 0⟩), (58, ⟨-4, 0⟩), (61, ⟨0, -20⟩), (70, ⟨-2, 0⟩), (73, ⟨4, 0⟩), (105, ⟨-10, 0⟩), (120, ⟨10, 0⟩)]),
  (123, 10, [(0, ⟨5, 0⟩), (10, ⟨-2, 0⟩), (11, ⟨-4, 0⟩), (12, ⟨4, 0⟩), (13, ⟨4, 0⟩), (89, ⟨2, 0⟩), (104, ⟨2, 0⟩), (109, ⟨-10, 0⟩), (123, ⟨10, 0⟩)]),
  (125, 10, [(3, ⟨5, 0⟩), (4, ⟨-5, 0⟩), (8, ⟨-5, 0⟩), (9, ⟨5, 0⟩), (11, ⟨8, 0⟩), (12, ⟨8, 0⟩), (17, ⟨20, 0⟩), (22, ⟨20, 0⟩), (25, ⟨-2, 0⟩), (26, ⟨-8, 0⟩), (28, ⟨4, 0⟩), (31, ⟨-20, 0⟩), (32, ⟨-20, 0⟩), (40, ⟨2, 0⟩), (43, ⟨-4, 0⟩), (46, ⟨0, -10⟩), (47, ⟨0, 10⟩), (51, ⟨0, 10⟩), (52, ⟨0, -10⟩), (55, ⟨2, 0⟩), (57, ⟨-8, 0⟩), (58, ⟨-4, 0⟩), (61, ⟨0, -20⟩), (70, ⟨-2, 0⟩), (73, ⟨4, 0⟩), (105, ⟨-10, 0⟩), (125, ⟨10, 0⟩)]),
  (128, 1, [(108, ⟨-1, 0⟩), (114, ⟨1, 0⟩), (124, ⟨-1, 0⟩), (128, ⟨1, 0⟩)]),
  (129, 10, [(0, ⟨-5, 0⟩), (10, ⟨2, 0⟩), (11, ⟨4, 0⟩), (12, ⟨-4, 0⟩), (13, ⟨-4, 0⟩), (89, ⟨-2, 0⟩), (104, ⟨-2, 0⟩), (113, ⟨-10, 0⟩), (129, ⟨10, 0⟩)]),
  (131, 4, [(1, ⟨5, 0⟩), (2, ⟨-5, 0⟩), (6, ⟨-5, 0⟩), (7, ⟨5, 0⟩), (13, ⟨-8, 0⟩), (15, ⟨10, 0⟩), (30, ⟨-10, 0⟩), (78, ⟨0, 10⟩), (79, ⟨0, 10⟩), (83, ⟨0, 10⟩), (84, ⟨0, 10⟩), (85, ⟨2, 0⟩), (86, ⟨4, 0⟩), (89, ⟨-4, 0⟩), (93, ⟨0, -20⟩), (100, ⟨-2, 0⟩), (101, ⟨-4, 0⟩), (104, ⟨4, 0⟩), (114, ⟨-20, 0⟩), (115, ⟨-2, 0⟩), (116, ⟨-4, 0⟩), (118, ⟨8, 0⟩), (124, ⟨20, 0⟩), (130, ⟨2, 0⟩), (131, ⟨4, 0⟩)]),
  (132, 2, [(15, ⟨5, 0⟩), (30, ⟨-5, 0⟩), (87, ⟨2, 0⟩), (102, ⟨-2, 0⟩), (117, ⟨-2, 0⟩), (132, ⟨2, 0⟩)]),
  (133, 2, [(13, ⟨-4, 0⟩), (78, ⟨0, 5⟩), (79, ⟨0, 5⟩), (93, ⟨0, -5⟩), (94, ⟨0, 5⟩), (118, ⟨2, 0⟩), (133, ⟨2, 0⟩)]),
  (134, 2, [(108, ⟨5, 0⟩), (114, ⟨-5, 0⟩), (124, ⟨10, 0⟩), (134, ⟨2, 0⟩)])
]

theorem wSingKer34_length : wSingKer34.length = 34 := by decide

set_option maxHeartbeats 800000 in
/-- Every one of the 34 explicit vectors in `wSingKer34` lies in `ker(df_{w^{sing}_9})`
    on all 125 Fourier modes (exact `ℤ[√2]` verification, zero rounding). -/
theorem wSing_p5_ker34_annihilates :
    wSingKer34.all (fun col =>
      (List.finRange 5).all fun mc =>
        (List.finRange 5).all fun ma =>
          (List.finRange 5).all fun mb =>
            evalJvec40 mc ma mb col.2.2 == 0) = true := by
  decide

/-- The 34 vectors are linearly independent: restricting the `135 × 34` matrix to its 34
    distinguished free-column coordinates produces a strictly positive diagonal matrix
    (`diag(scale_i) ≠ 0`, zero off-diagonal). Hence `nullity(df_{w^{sing}_9}) ≥ 34` and
    `rank(df_{w^{sing}_9}) ≤ 135 - 34 = 101 < 103 < 105`, refuting Condition (C2). -/
theorem wSing_p5_ker34_indep_diag :
    (List.finRange 34).all (fun i =>
      let ci := wSingKer34[i.val]'(by rw [wSingKer34_length]; exact i.isLt)
      (List.finRange 34).all fun j =>
        let cj := wSingKer34[j.val]'(by rw [wSingKer34_length]; exact j.isLt)
        let entry := (cj.2.2.filter (fun e => e.1 == ci.1)).map Prod.snd |>.foldl (· + ·) 0
        if i == j then entry == ⟨ci.2.1, 0⟩ && ci.2.1 > 0 else entry == 0) = true := by
  decide

theorem wSing_p5_rank_refutes_C2 : (135 - 34 : ℕ) = 101 ∧ (101 : ℚ) / 2 < 205 / 4 := by
  norm_num

/-! ## Section 5: Scalar sublevel integrals for products -/

/-- Two interval integrals for `min(1, δ/x)²`, split at `x = δ`. -/
theorem integral_min_sq_le (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ _x in (0 : ℝ)..δ, (1 : ℝ)) + (∫ x in δ..1, (δ / x) ^ 2) = 2 * δ - δ ^ 2 ∧
    2 * δ - δ ^ 2 ≤ 2 * δ := by
  have h1 : ∫ _x in (0 : ℝ)..δ, (1 : ℝ) = δ := by simp
  have h2 : ∫ x in δ..1, (δ / x) ^ 2 = δ - δ ^ 2 := by
    have hrew : ∀ x ∈ Set.uIcc δ 1, (δ / x) ^ 2 = δ ^ 2 * x ^ (-2 : ℤ) := by
      intro x _
      rw [div_pow, div_eq_mul_inv, zpow_neg, show (x ^ (2 : ℤ)) = x ^ (2 : ℕ) by rfl]
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul]
    have hzero : (0 : ℝ) ∉ Set.uIcc δ 1 := by
      rw [Set.uIcc_of_le hδ1]; intro h; linarith [h.1]
    rw [integral_zpow (Or.inr ⟨by norm_num, hzero⟩)]
    norm_num
    field_simp [ne_of_gt hδ0]
    ring
  rw [h1, h2]
  constructor
  · ring
  · nlinarith

/-- Two interval integrals for `min(1, δ/x)`, split at `x = δ`. -/
theorem integral_min_eq (δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    (∫ _x in (0 : ℝ)..δ, (1 : ℝ)) + (∫ x in δ..1, δ / x) = δ * (1 + Real.log (1 / δ)) := by
  have h1 : ∫ _x in (0 : ℝ)..δ, (1 : ℝ) = δ := by simp
  have h2 : ∫ x in δ..1, δ / x = δ * Real.log (1 / δ) := by
    have hrew : ∀ x ∈ Set.uIcc δ 1, δ / x = δ * x⁻¹ := fun x _ => div_eq_mul_inv δ x
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hδ0 (by norm_num), Real.log_div (by norm_num) (ne_of_gt hδ0),
        Real.log_one, zero_sub]
  rw [h1, h2]; ring

/-! ## Section 6: Exact 3-Unit Harmonic Obstruction & General Odd-`p` Width-Deficit Bounds -/

/-- Exact complex trigonometric identity for 3-unit single-frequency harmonic cancellation:
    `∑_cyc sin(a₃ - a₂) e^{3 i a₁} = -4 e^{i(a₁+a₂+a₃)} sin(a₁ - a₂) sin(a₂ - a₃) sin(a₃ - a₁)`. -/
theorem three_unit_harmonic_identity (a₁ a₂ a₃ : ℝ) :
    (Real.sin (a₃ - a₂) : ℂ) * Complex.exp (3 * Complex.I * a₁) +
    (Real.sin (a₁ - a₃) : ℂ) * Complex.exp (3 * Complex.I * a₂) +
    (Real.sin (a₂ - a₁) : ℂ) * Complex.exp (3 * Complex.I * a₃) =
      -4 * Complex.exp (Complex.I * (a₁ + a₂ + a₃)) *
        (Real.sin (a₁ - a₂) : ℂ) * (Real.sin (a₂ - a₃) : ℂ) * (Real.sin (a₃ - a₁) : ℂ) := by
  have hsin : ∀ x : ℝ, (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x)) / (2 * Complex.I) := fun x => by
    rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring, Complex.exp_mul_I,
        show -Complex.I * (x : ℂ) = ↑(-x) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Real.cos_neg, Real.sin_neg]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp [hI]; ring
  set z₁ : ℂ := Complex.exp (Complex.I * a₁)
  set z₂ : ℂ := Complex.exp (Complex.I * a₂)
  set z₃ : ℂ := Complex.exp (Complex.I * a₃)
  have hz₁ : z₁ ≠ 0 := Complex.exp_ne_zero _
  have hz₂ : z₂ ≠ 0 := Complex.exp_ne_zero _
  have hz₃ : z₃ ≠ 0 := Complex.exp_ne_zero _
  have hpow3 : ∀ a : ℝ, Complex.exp (3 * Complex.I * a) = Complex.exp (Complex.I * a) ^ 3 := fun a => by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hsum : Complex.exp (Complex.I * ((a₁ : ℂ) + (a₂ : ℂ) + (a₃ : ℂ))) = z₁ * z₂ * z₃ := by
    simp only [z₁, z₂, z₃, ← Complex.exp_add]; congr 1; ring
  have hdiff : ∀ x y : ℝ, (Real.sin (x - y) : ℂ) =
      (Complex.exp (Complex.I * x) / Complex.exp (Complex.I * y) -
       Complex.exp (Complex.I * y) / Complex.exp (Complex.I * x)) / (2 * Complex.I) := fun x y => by
    rw [hsin (x - y), ← Complex.exp_sub, ← Complex.exp_sub]
    congr 2 <;> (push_cast; ring)
  rw [hpow3 a₁, hpow3 a₂, hpow3 a₃, hsum,
      hdiff a₃ a₂, hdiff a₁ a₃, hdiff a₂ a₁, hdiff a₁ a₂, hdiff a₂ a₃, hdiff a₃ a₁]
  change ((z₃ / z₂ - z₂ / z₃) / (2 * Complex.I)) * z₁ ^ 3 +
         ((z₁ / z₃ - z₃ / z₁) / (2 * Complex.I)) * z₂ ^ 3 +
         ((z₂ / z₁ - z₁ / z₂) / (2 * Complex.I)) * z₃ ^ 3 =
         -4 * (z₁ * z₂ * z₃) *
           ((z₁ / z₂ - z₂ / z₁) / (2 * Complex.I)) *
           ((z₂ / z₃ - z₃ / z₂) / (2 * Complex.I)) *
           ((z₃ / z₁ - z₁ / z₃) / (2 * Complex.I))
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hz₁, hz₂, hz₃, hI]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Nonvanishing of the 3-unit harmonic sum whenever the three angles are pairwise non-collinear. -/
theorem three_unit_harmonic_ne_zero (a₁ a₂ a₃ : ℝ)
    (h12 : Real.sin (a₁ - a₂) ≠ 0) (h23 : Real.sin (a₂ - a₃) ≠ 0) (h31 : Real.sin (a₃ - a₁) ≠ 0) :
    (Real.sin (a₃ - a₂) : ℂ) * Complex.exp (3 * Complex.I * a₁) +
    (Real.sin (a₁ - a₃) : ℂ) * Complex.exp (3 * Complex.I * a₂) +
    (Real.sin (a₂ - a₁) : ℂ) * Complex.exp (3 * Complex.I * a₃) ≠ 0 := by
  rw [three_unit_harmonic_identity]
  apply mul_ne_zero
  · apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · exact Complex.exp_ne_zero _
      · exact_mod_cast h12
    · exact_mod_cast h23
  · exact_mod_cast h31

/-- General odd-`p` width-deficit bound: for every odd `p ≥ 5` and deficit `k ≥ 2`,
    padding a width-`(2p - 1 - k)` exact fit with `k` dead units strictly beats `λ(w^F_{2p-1})`. -/
theorem width_deficit_beats_fourier (p k : ℚ) (hp : 5 ≤ p) (hk : 2 ≤ k) :
    (3 * p - 2) * (2 * p - 1 - k) / 2 + k * (2 * p - 1) / 4 <
      (6 * p ^ 2 - 10 * p + 3) / 2 := by
  nlinarith

end MAIS_O06

#print axioms MAIS_O06.Wstar_bal_exact_fit
#print axioms MAIS_O06.Wstar_bal_norm_sq_eq
#print axioms MAIS_O06.Wstar_bal_in_R5_ball
#print axioms MAIS_O06.Wstar_bal_unit2_not_single_freq
#print axioms MAIS_O06.lagrange_mixed_triple_moments
#print axioms MAIS_O06.psi22_c1_channel_exact
#print axioms MAIS_O06.Wstar_padded_beats_fourier
#print axioms MAIS_O06.wSing_pair12_id
#print axioms MAIS_O06.wSing_pair34_id
#print axioms MAIS_O06.wSing_alternating_relation
#print axioms MAIS_O06.wSing_shift_branch_exact
#print axioms MAIS_O06.wSing_p5_exact_fit
#print axioms MAIS_O06.wSing_p5_norm_sq_scaled
#print axioms MAIS_O06.wSing_p5_ker34_annihilates
#print axioms MAIS_O06.wSing_p5_ker34_indep_diag
#print axioms MAIS_O06.wSing_p5_rank_refutes_C2
#print axioms MAIS_O06.integral_min_sq_le
#print axioms MAIS_O06.integral_min_eq
#print axioms MAIS_O06.three_unit_harmonic_identity
#print axioms MAIS_O06.three_unit_harmonic_ne_zero
#print axioms MAIS_O06.width_deficit_beats_fourier

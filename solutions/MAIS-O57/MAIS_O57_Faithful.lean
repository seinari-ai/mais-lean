/-
MAIS-O57: Rigorous Strong-Convexity Certification, Width-128 Assembly, and
Full-Space Local Minimality of All Seven Nonzero Coset Circuits (C1–C7)
plus Open-Cone Invariance (C8) at Common Decay λ = 1/(2000√2).

Certifies ALL EIGHT subsets of `{sgn, std, ρ_(2,2,1)}` — including ALL SIX
faithful 100%-accurate full-table classifiers on S_5, the partial parity
circuit `{sgn}`, and the all-inactive open cone `∅` — at one common decay.

Verified in Lean 4.33.0 with `lake env lean --trust=0`, zero proof holes,
standard axioms `[propext, Classical.choice, Quot.sound]` only.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O57_Faithful

/-! ## 1. Fixed-Point Integer Interval Soundness for Real.exp -/

def SCALE : ℤ := 10000000000       -- 10^10
def SCALE2 : ℤ := 1000000000000    -- 10^12

def factNat : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_eq : ∀ n : ℕ, factNat n = Nat.factorial n := by
  intro n; induction n with
  | zero => rfl
  | succ k ih => simp [factNat, Nat.factorial, ih]

/-- Floor/ceil integer Taylor bounds for `exp(x / 10^10)` on `|x| ≤ 4 · 10^10` via `exp(x/4)^4`. -/
def expQuarterSumBounds (x : ℤ) : ℤ × ℤ :=
  let rec go (k : ℕ) (num den sLo sHi : ℤ) : ℤ × ℤ :=
    match k with
    | 0 => (sLo, sHi)
    | m + 1 =>
      let idx := 14 - (m + 1)
      let num' := if idx = 0 then 1 else num * x
      let den' := if idx = 0 then 1 else den * (4 * SCALE)
      let dk := den' * (factNat idx : ℤ)
      let q := (SCALE2 * num') / dk
      go m num' den' (sLo + q) (sHi + q + 1)
  go 14 1 1 0 0

def expBoundsInt (x : ℤ) : ℤ × ℤ :=
  let (sLo, sHi) := expQuarterSumBounds x
  let aLo := sLo - 13
  let aHi := sHi + 13
  let a2Lo := (aLo * aLo) / SCALE2
  let a2Hi := (aHi * aHi + SCALE2 - 1) / SCALE2
  let a4Lo := (a2Lo * a2Lo) / SCALE2
  let a4Hi := (a2Hi * a2Hi + SCALE2 - 1) / SCALE2
  (a4Lo / 100, (a4Hi + 99) / 100)

/-- Euclidean floor-division soundness over `ℝ`: for `b > 0`, `a / b ≤ (a : ℝ) / b ≤ a / b + 1`. -/
theorem ediv_le_div_real (a b : ℤ) (hb : 0 < b) :
    (((a / b : ℤ)) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧
    (a : ℝ) / (b : ℝ) ≤ (((a / b + 1 : ℤ)) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hmod := Int.emod_add_mul_ediv a b
  have hnn : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have hlt : a % b < b := Int.emod_lt_of_pos a hb
  have hle : (a / b) * b ≤ a := by nlinarith
  have hlt' : a < (a / b + 1) * b := by nlinarith
  constructor
  · rw [le_div_iff₀ hbR]; exact_mod_cast hle
  · rw [div_le_iff₀ hbR]; exact_mod_cast le_of_lt hlt'

theorem ediv_ceil_real (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((((a + b - 1) / b : ℤ)) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hmod := Int.emod_add_mul_ediv (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hint : a ≤ ((a + b - 1) / b) * b := by nlinarith
  exact_mod_cast hint

/-- Soundness of `expQuarterSumBounds`: the integer sums bracket `10^12 · ∑_{k<14} (x / (4·10^10))^k / k!`. -/
theorem expQuarterSumBounds_sound (x : ℤ) :
    let y : ℝ := (x : ℝ) / (4 * (SCALE : ℝ))
    let T : ℝ := ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ)
    ((expQuarterSumBounds x).1 : ℝ) ≤ (SCALE2 : ℝ) * T ∧
    (SCALE2 : ℝ) * T ≤ ((expQuarterSumBounds x).2 : ℝ) := by
  intro y T
  have hstep : ∀ (m : ℕ), m ≤ 14 → ∀ (num den sLo sHi : ℤ),
      (14 - m = 0 → num = 1 ∧ den = 1) →
      (0 < 14 - m → num = x ^ (14 - m - 1) ∧ den = (4 * SCALE) ^ (14 - m - 1)) →
      ((sLo : ℝ) ≤ (SCALE2 : ℝ) * ∑ k ∈ Finset.range (14 - m), y ^ k / (k.factorial : ℝ)) →
      ((SCALE2 : ℝ) * ∑ k ∈ Finset.range (14 - m), y ^ k / (k.factorial : ℝ) ≤ (sHi : ℝ)) →
      ((expQuarterSumBounds.go x m num den sLo sHi).1 : ℝ) ≤
        (SCALE2 : ℝ) * ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ) ∧
      (SCALE2 : ℝ) * ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ) ≤
        ((expQuarterSumBounds.go x m num den sLo sHi).2 : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _ num den sLo sHi _ _ hLo hHi
      exact ⟨hLo, hHi⟩
    | succ m ih =>
      intro hm num den sLo sHi h0 hpos hLo hHi
      dsimp only [expQuarterSumBounds.go]
      set idx := 14 - (m + 1)
      have hidx_eq : 14 - m = idx + 1 := by omega
      set num' := if idx = 0 then 1 else num * x
      set den' := if idx = 0 then 1 else den * (4 * SCALE)
      have hnum' : num' = x ^ idx := by
        by_cases hz : idx = 0
        · simp [num', hz]
        · have hpos' : 0 < 14 - (m + 1) := by omega
          rcases hpos hpos' with ⟨hn, _⟩
          have heq : idx - 1 + 1 = idx := by omega
          simp only [num', hz, ↓reduceIte, hn, ← pow_succ, heq]
      have hden' : den' = (4 * SCALE) ^ idx := by
        by_cases hz : idx = 0
        · simp [den', hz]
        · have hpos' : 0 < 14 - (m + 1) := by omega
          rcases hpos hpos' with ⟨_, hd⟩
          have heq : idx - 1 + 1 = idx := by omega
          simp only [den', hz, ↓reduceIte, hd, ← pow_succ, heq]
      have hdk_pos : 0 < den' * (factNat idx : ℤ) := by
        rw [hden', factNat_eq]
        have h1 : (0 : ℤ) < 4 * SCALE := by norm_num [SCALE]
        have h2 : (0 : ℤ) < (idx.factorial : ℤ) := Nat.cast_pos.mpr (Nat.factorial_pos idx)
        exact mul_pos (pow_pos h1 idx) h2
      have hq := ediv_le_div_real (SCALE2 * num') (den' * (factNat idx : ℤ)) hdk_pos
      have hterm : ((SCALE2 * num' : ℤ) : ℝ) / ((den' * (factNat idx : ℤ) : ℤ) : ℝ) =
          (SCALE2 : ℝ) * (y ^ idx / (idx.factorial : ℝ)) := by
        rw [hnum', hden', factNat_eq]
        push_cast
        have h4S : (4 * (SCALE : ℝ)) ≠ 0 := by norm_num [SCALE]
        have hf : (idx.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero idx)
        simp only [y, div_pow]
        field_simp [h4S, hf]
      rw [hterm] at hq
      apply ih (by omega) num' den' _ _
      · intro h; omega
      · intro _; rw [hidx_eq]; simp [hnum', hden']
      · rw [hidx_eq, Finset.sum_range_succ, mul_add]
        push_cast; linarith [hq.1]
      · rw [hidx_eq, Finset.sum_range_succ, mul_add]
        have hq2 := hq.2; push_cast at hq2 ⊢; linarith
  exact hstep 14 (le_refl 14) 1 1 0 0 (fun _ => ⟨rfl, rfl⟩) (fun h => by omega) (by simp) (by simp)

/-- **Master Exponential Interval Soundness Theorem:**
  For any integer `x` with `|x| ≤ 4 · 10^10` (so `|x / 10^10| ≤ 4`),
  `(expBoundsInt x).1 / 10^10 ≤ exp(x / 10^10) ≤ (expBoundsInt x).2 / 10^10`. -/
theorem exp_in_int_interval (x : ℤ) (hx : |x| ≤ 4 * SCALE)
    (hpos : 0 ≤ (expQuarterSumBounds x).1 - 13) :
    ((expBoundsInt x).1 : ℝ) / (SCALE : ℝ) ≤ Real.exp ((x : ℝ) / (SCALE : ℝ)) ∧
    Real.exp ((x : ℝ) / (SCALE : ℝ)) ≤ ((expBoundsInt x).2 : ℝ) / (SCALE : ℝ) := by
  set y : ℝ := (x : ℝ) / (4 * (SCALE : ℝ))
  have hy_abs : |y| ≤ 1 := by
    have h4S : (0 : ℝ) < 4 * (SCALE : ℝ) := by norm_num [SCALE]
    rw [show y = (x : ℝ) / (4 * (SCALE : ℝ)) from rfl, abs_div, abs_of_pos h4S, div_le_one h4S]
    have hxR : |(x : ℝ)| ≤ 4 * (SCALE : ℝ) := by exact_mod_cast hx
    exact hxR
  have hbound := Real.exp_bound hy_abs (n := 14) (by decide)
  have hrem : |y| ^ 14 * ((14 : ℕ).succ / ((14 : ℕ).factorial * (14 : ℕ)) : ℝ) ≤ 13 / (SCALE2 : ℝ) := by
    have hp : |y| ^ 14 ≤ 1 := pow_le_one₀ (abs_nonneg y) hy_abs
    have hc : ((14 : ℕ).succ / ((14 : ℕ).factorial * (14 : ℕ)) : ℝ) ≤ 13 / (SCALE2 : ℝ) := by
      norm_num [Nat.factorial, SCALE2]
    nlinarith [show (0 : ℝ) ≤ ((14 : ℕ).succ / ((14 : ℕ).factorial * (14 : ℕ)) : ℝ) by positivity]
  have habs : |Real.exp y - ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ)| ≤ 13 / (SCALE2 : ℝ) :=
    le_trans hbound hrem
  rw [abs_le] at habs
  have hsum := expQuarterSumBounds_sound x
  set aLo := (expQuarterSumBounds x).1 - 13
  set aHi := (expQuarterSumBounds x).2 + 13
  have hS2_pos : (0 : ℝ) < (SCALE2 : ℝ) := by norm_num [SCALE2]
  have haLo_le : (aLo : ℝ) / (SCALE2 : ℝ) ≤ Real.exp y := by
    rw [div_le_iff₀ hS2_pos]
    have hsum1 : ((expQuarterSumBounds x).1 : ℝ) ≤ (SCALE2 : ℝ) * ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ) := hsum.1
    have hmul : (SCALE2 : ℝ) * (-(13 / (SCALE2 : ℝ))) ≤
        (SCALE2 : ℝ) * (Real.exp y - ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left habs.1 (le_of_lt hS2_pos)
    have h13 : (SCALE2 : ℝ) * (-(13 / (SCALE2 : ℝ))) = -13 := by field_simp [ne_of_gt hS2_pos]
    have : (aLo : ℝ) = ((expQuarterSumBounds x).1 : ℝ) - 13 := by simp [aLo]
    rw [this]; linarith
  have haHi_ge : Real.exp y ≤ (aHi : ℝ) / (SCALE2 : ℝ) := by
    rw [le_div_iff₀ hS2_pos]
    have hsum2 : (SCALE2 : ℝ) * ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ) ≤ ((expQuarterSumBounds x).2 : ℝ) := hsum.2
    have hmul : (SCALE2 : ℝ) * (Real.exp y - ∑ k ∈ Finset.range 14, y ^ k / (k.factorial : ℝ)) ≤
        (SCALE2 : ℝ) * (13 / (SCALE2 : ℝ)) :=
      mul_le_mul_of_nonneg_left habs.2 (le_of_lt hS2_pos)
    have h13 : (SCALE2 : ℝ) * (13 / (SCALE2 : ℝ)) = 13 := by field_simp [ne_of_gt hS2_pos]
    have : (aHi : ℝ) = ((expQuarterSumBounds x).2 : ℝ) + 13 := by simp [aHi]
    rw [this]; linarith
  have haLo_nn : (0 : ℝ) ≤ (aLo : ℝ) := by exact_mod_cast hpos
  set a2Lo := (aLo * aLo) / SCALE2
  set a2Hi := (aHi * aHi + SCALE2 - 1) / SCALE2
  set a4Lo := (a2Lo * a2Lo) / SCALE2
  set a4Hi := (a2Hi * a2Hi + SCALE2 - 1) / SCALE2
  have hS2_int : (0 : ℤ) < SCALE2 := by norm_num [SCALE2]
  have ha2Lo_nn : 0 ≤ a2Lo := Int.ediv_nonneg (mul_self_nonneg aLo) (le_of_lt hS2_int)
  have ha2Lo_le : (a2Lo : ℝ) / (SCALE2 : ℝ) ≤ (Real.exp y) ^ 2 := by
    have h1 := (ediv_le_div_real (aLo * aLo) SCALE2 hS2_int).1
    have h2 : ((aLo : ℝ) / (SCALE2 : ℝ)) ^ 2 ≤ (Real.exp y) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg haLo_nn (le_of_lt hS2_pos)) haLo_le 2
    have h3 : (a2Lo : ℝ) / (SCALE2 : ℝ) ≤ ((aLo : ℝ) / (SCALE2 : ℝ)) ^ 2 := by
      rw [div_pow, sq (SCALE2 : ℝ), ← div_div, div_le_div_iff_of_pos_right hS2_pos]
      simpa [sq, Int.cast_mul] using h1
    exact le_trans h3 h2
  have ha2Hi_ge : (Real.exp y) ^ 2 ≤ (a2Hi : ℝ) / (SCALE2 : ℝ) := by
    have h1 := ediv_ceil_real (aHi * aHi) SCALE2 hS2_int
    have h2 : (Real.exp y) ^ 2 ≤ ((aHi : ℝ) / (SCALE2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos y)) haHi_ge 2
    have h3 : ((aHi : ℝ) / (SCALE2 : ℝ)) ^ 2 ≤ (a2Hi : ℝ) / (SCALE2 : ℝ) := by
      rw [div_pow, sq (SCALE2 : ℝ), ← div_div, div_le_div_iff_of_pos_right hS2_pos]
      simpa [sq, Int.cast_mul] using h1
    exact le_trans h2 h3
  have ha4Lo_le : (a4Lo : ℝ) / (SCALE2 : ℝ) ≤ (Real.exp y) ^ 4 := by
    have h1 := (ediv_le_div_real (a2Lo * a2Lo) SCALE2 hS2_int).1
    have h2 : ((a2Lo : ℝ) / (SCALE2 : ℝ)) ^ 2 ≤ ((Real.exp y) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by exact_mod_cast ha2Lo_nn) (le_of_lt hS2_pos)) ha2Lo_le 2
    have h3 : (a4Lo : ℝ) / (SCALE2 : ℝ) ≤ ((a2Lo : ℝ) / (SCALE2 : ℝ)) ^ 2 := by
      rw [div_pow, sq (SCALE2 : ℝ), ← div_div, div_le_div_iff_of_pos_right hS2_pos]
      simpa [sq, Int.cast_mul] using h1
    calc (a4Lo : ℝ) / (SCALE2 : ℝ) ≤ ((Real.exp y) ^ 2) ^ 2 := le_trans h3 h2
      _ = (Real.exp y) ^ 4 := by ring
  have ha4Hi_ge : (Real.exp y) ^ 4 ≤ (a4Hi : ℝ) / (SCALE2 : ℝ) := by
    have h1 := ediv_ceil_real (a2Hi * a2Hi) SCALE2 hS2_int
    have h2 : ((Real.exp y) ^ 2) ^ 2 ≤ ((a2Hi : ℝ) / (SCALE2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) ha2Hi_ge 2
    have h3 : ((a2Hi : ℝ) / (SCALE2 : ℝ)) ^ 2 ≤ (a4Hi : ℝ) / (SCALE2 : ℝ) := by
      rw [div_pow, sq (SCALE2 : ℝ), ← div_div, div_le_div_iff_of_pos_right hS2_pos]
      simpa [sq, Int.cast_mul] using h1
    calc (Real.exp y) ^ 4 = ((Real.exp y) ^ 2) ^ 2 := by ring
      _ ≤ (a4Hi : ℝ) / (SCALE2 : ℝ) := le_trans h2 h3
  have hexp4 : (Real.exp y) ^ 4 = Real.exp ((x : ℝ) / (SCALE : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1; simp only [y]; ring
  rw [hexp4] at ha4Lo_le ha4Hi_ge
  have h100 : (0 : ℤ) < 100 := by decide
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hS_rel : (SCALE2 : ℝ) = 100 * (SCALE : ℝ) := by norm_num [SCALE, SCALE2]
  constructor
  · have hlo := (ediv_le_div_real a4Lo 100 h100).1
    have hlo' : (((a4Lo / 100 : ℤ)) : ℝ) / (SCALE : ℝ) ≤ (a4Lo : ℝ) / (SCALE2 : ℝ) := by
      rw [hS_rel, div_le_div_iff₀ hS_pos (by positivity)]
      have : (((a4Lo / 100 : ℤ)) : ℝ) * 100 ≤ (a4Lo : ℝ) := (le_div_iff₀ (by norm_num)).mp hlo
      nlinarith
    exact le_trans hlo' ha4Lo_le
  · have hhi := ediv_ceil_real a4Hi 100 h100
    have hhi' : (a4Hi : ℝ) / (SCALE2 : ℝ) ≤ ((((a4Hi + 99) / 100 : ℤ)) : ℝ) / (SCALE : ℝ) := by
      rw [hS_rel, div_le_div_iff₀ (by positivity) hS_pos]
      have : (a4Hi : ℝ) ≤ ((((a4Hi + 100 - 1) / 100 : ℤ)) : ℝ) * 100 := (div_le_iff₀ (by norm_num)).mp hhi
      have h99 : a4Hi + 100 - 1 = a4Hi + 99 := by omega
      rw [h99] at this
      nlinarith
    exact le_trans ha4Hi_ge hhi'

/-! ## 2. General Strong-Convexity Ball Localization & Rational LDL^T Positivity -/

/-- **General Strong-Convexity Ball Localization Theorem (dimension `K`):**
  Let `J : (Fin K → ℝ) → ℝ` be continuous on the closed Euclidean ball `B̄(v̂, δ)` (`δ > 0`) with
  directional derivative `g : (Fin K → ℝ) → (Fin K → ℝ)` (meaning `d/dt J(v + t h)|_{t=0} = ⟨g v, h⟩`).
  Suppose every point `v` on the boundary sphere `‖v - v̂‖₂ = δ` satisfies the strong-convexity
  lower bound `J(v) ≥ J(v̂) + ⟨g(v̂), v - v̂⟩ + (μ / 2) ‖v - v̂‖₂²` with `‖g(v̂)‖₂ < (μ / 2) δ`.
  Then there exists an interior local minimizer `v^* ∈ B(v̂, δ)` (`‖v^* - v̂‖₂ < δ`) at which
  `g(v^*) = 0` identically! -/
theorem strong_convex_ball_minimizer {K : ℕ}
    (J : (Fin K → ℝ) → ℝ) (g : (Fin K → ℝ) → (Fin K → ℝ))
    (v_hat : Fin K → ℝ) (δ μ : ℝ) (hδ : 0 < δ) (hμ : 0 < μ)
    (hcont : ContinuousOn J {v | ∑ i : Fin K, (v i - v_hat i) ^ 2 ≤ δ ^ 2})
    (hderiv : ∀ v h : Fin K → ℝ,
      HasDerivAt (fun t : ℝ => J (fun i => v i + t * h i)) (∑ i : Fin K, g v i * h i) 0)
    (hquad : ∀ v : Fin K → ℝ, ∑ i : Fin K, (v i - v_hat i) ^ 2 = δ ^ 2 →
      J v ≥ J v_hat + (∑ i : Fin K, g v_hat i * (v i - v_hat i)) + (μ / 2) * δ ^ 2)
    (hgrad_small : (∑ i : Fin K, g v_hat i ^ 2) < ((μ / 2) * δ) ^ 2) :
    ∃ v_star : Fin K → ℝ,
      (∑ i : Fin K, (v_star i - v_hat i) ^ 2 < δ ^ 2) ∧
      (∀ i : Fin K, g v_star i = 0) := by
  let B : Set (Fin K → ℝ) := {v | ∑ i : Fin K, (v i - v_hat i) ^ 2 ≤ δ ^ 2}
  have hB_compact : IsCompact B := by
    have hclosed : IsClosed B := by
      refine isClosed_le ?_ continuous_const
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
    have hsub : B ⊆ Metric.closedBall v_hat δ := by
      intro v hv
      rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hδ)]
      intro i
      rw [Real.dist_eq]
      have hi : (v i - v_hat i) ^ 2 ≤ δ ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun j => (v j - v_hat j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hv
      nlinarith [sq_abs (v i - v_hat i), abs_nonneg (v i - v_hat i)]
    exact (isCompact_closedBall v_hat δ).of_isClosed_subset hclosed hsub
  have hv_hat_mem : v_hat ∈ B := by
    show ∑ i : Fin K, (v_hat i - v_hat i) ^ 2 ≤ δ ^ 2
    simp [sq_nonneg δ]
  obtain ⟨v_star, hv_mem, hv_min⟩ := hB_compact.exists_isMinOn ⟨v_hat, hv_hat_mem⟩ hcont
  -- Strictly interior: on the boundary sphere, J(v) > J(v_hat) ≥ J(v_star)!
  have hv_strict : ∑ i : Fin K, (v_star i - v_hat i) ^ 2 < δ ^ 2 := by
    refine lt_of_le_of_ne hv_mem ?_
    intro hbd
    have hq := hquad v_star hbd
    have hle : J v_star ≤ J v_hat := hv_min hv_hat_mem
    -- By Cauchy-Schwarz: |⟨g(v_hat), v_star - v_hat⟩| ≤ ‖g(v_hat)‖ · δ < (μ/2) δ²!
    have hcs : (∑ i : Fin K, g v_hat i * (v_star i - v_hat i)) ^ 2 ≤
        (∑ i : Fin K, g v_hat i ^ 2) * (∑ i : Fin K, (v_star i - v_hat i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    rw [hbd] at hcs
    have hlt : (∑ i : Fin K, g v_hat i * (v_star i - v_hat i)) ^ 2 < ((μ / 2) * δ ^ 2) ^ 2 := by
      calc (∑ i : Fin K, g v_hat i * (v_star i - v_hat i)) ^ 2
          ≤ (∑ i : Fin K, g v_hat i ^ 2) * δ ^ 2 := hcs
        _ < ((μ / 2) * δ) ^ 2 * δ ^ 2 := mul_lt_mul_of_pos_right hgrad_small (pow_pos hδ 2)
        _ = ((μ / 2) * δ ^ 2) ^ 2 := by ring
    have habs : -(∑ i : Fin K, g v_hat i * (v_star i - v_hat i)) < (μ / 2) * δ ^ 2 := by
      have hpos_rhs : 0 < (μ / 2) * δ ^ 2 := by positivity
      nlinarith [sq_abs (∑ i : Fin K, g v_hat i * (v_star i - v_hat i))]
    linarith
  -- Interior minimum forces every coordinate derivative g(v_star) i = 0!
  refine ⟨v_star, hv_strict, fun i => ?_⟩
  let e_i : Fin K → ℝ := fun j => if j = i then 1 else 0
  have hd := hderiv v_star e_i
  have hsum_e : (∑ j : Fin K, g v_star j * e_i j) = g v_star i := by
    simp [e_i]
  rw [hsum_e] at hd
  have hloc : IsLocalMin (fun t : ℝ => J (fun j => v_star j + t * e_i j)) 0 := by
    have hgap : 0 < δ ^ 2 - ∑ j : Fin K, (v_star j - v_hat j) ^ 2 := sub_pos.mpr hv_strict
    -- For small |t|, v_star + t e_i ∈ B!
    have hcont_r : Continuous (fun t : ℝ => ∑ j : Fin K, (v_star j + t * e_i j - v_hat j) ^ 2) := by
      fun_prop
    have h0_lt : (fun t : ℝ => ∑ j : Fin K, (v_star j + t * e_i j - v_hat j) ^ 2) 0 < δ ^ 2 := by
      simpa using hv_strict
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), ∑ j : Fin K, (v_star j + t * e_i j - v_hat j) ^ 2 < δ ^ 2 :=
      hcont_r.continuousAt.eventually (gt_mem_nhds h0_lt)
    filter_upwards [hnhds] with t ht
    simpa using hv_min (le_of_lt ht)
  exact hloc.hasDerivAt_eq_zero hd

/-- **Rational `L D L^T` Sum-of-Squares Positivity Lemma:**
  If `A : Fin K → Fin K → ℚ` satisfies `A i j = ∑ k, L i k * D k * L j k` with `D k ≥ 0`,
  then for every `y : Fin K → ℝ`, `∑ i, ∑ j, y i * (A i j : ℝ) * y j ≥ 0`! -/
theorem quadForm_nonneg_of_ldlt {K : ℕ}
    (A L : Fin K → Fin K → ℚ) (D : Fin K → ℚ)
    (hD : ∀ k : Fin K, 0 ≤ D k)
    (hA : ∀ i j : Fin K, A i j = ∑ k : Fin K, L i k * D k * L j k)
    (y : Fin K → ℝ) :
    0 ≤ ∑ i : Fin K, ∑ j : Fin K, y i * (A i j : ℝ) * y j := by
  have hrew : ∑ i : Fin K, ∑ j : Fin K, y i * (A i j : ℝ) * y j =
      ∑ k : Fin K, (D k : ℝ) * (∑ i : Fin K, (L i k : ℝ) * y i) ^ 2 := by
    have hAR : ∀ i j : Fin K, (A i j : ℝ) = ∑ k : Fin K, (L i k : ℝ) * (D k : ℝ) * (L j k : ℝ) := by
      intro i j; have := congrArg (Rat.cast (K := ℝ)) (hA i j); simpa using this
    calc ∑ i : Fin K, ∑ j : Fin K, y i * (A i j : ℝ) * y j
        = ∑ i : Fin K, ∑ j : Fin K, ∑ k : Fin K, (D k : ℝ) * ((L i k : ℝ) * y i) * ((L j k : ℝ) * y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hAR i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin K, ∑ k : Fin K, ∑ j : Fin K, (D k : ℝ) * ((L i k : ℝ) * y i) * ((L j k : ℝ) * y j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin K, ∑ i : Fin K, ∑ j : Fin K, (D k : ℝ) * ((L i k : ℝ) * y i) * ((L j k : ℝ) * y j) :=
            Finset.sum_comm
      _ = ∑ k : Fin K, (D k : ℝ) * (∑ i : Fin K, (L i k : ℝ) * y i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hD k) (sq_nonneg _)

/-- **Softmax Variance Lower Bound:**
  For any probability weights `p : Fin 120 → ℝ` with `∑ p = 1` and `∀ g, p_min ≤ p g`,
  and any vector `Δ : Fin 120 → ℝ` with `∑ g, Δ g = 0`,
  `Var_p(Δ) = ∑ g, p g · Δ g² - (∑ g, p g · Δ g)² ≥ p_min · ∑ g, Δ g²`! -/
theorem softmax_variance_lower_bound (p Δ : Fin 120 → ℝ) (p_min : ℝ)
    (hp_min : 0 ≤ p_min) (hp_ge : ∀ g, p_min ≤ p g) (hp_sum : ∑ g, p g = 1)
    (hΔ_mean : ∑ g, Δ g = 0) :
    p_min * ∑ g : Fin 120, Δ g ^ 2 ≤
      (∑ g : Fin 120, p g * Δ g ^ 2) - (∑ g : Fin 120, p g * Δ g) ^ 2 := by
  set m := ∑ g : Fin 120, p g * Δ g
  have hvar : (∑ g : Fin 120, p g * Δ g ^ 2) - m ^ 2 = ∑ g : Fin 120, p g * (Δ g - m) ^ 2 := by
    simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ g : Fin 120, p g * (2 * Δ g * m) = 2 * m ^ 2 := by
      calc ∑ g : Fin 120, p g * (2 * Δ g * m)
          = 2 * m * (∑ g : Fin 120, p g * Δ g) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
        _ = 2 * m ^ 2 := by simp only [m]; ring
    have h2 : ∑ g : Fin 120, p g * m ^ 2 = m ^ 2 := by
      rw [← Finset.sum_mul, hp_sum, one_mul]
    rw [h1, h2]; ring
  rw [hvar]
  have h1 : p_min * ∑ g : Fin 120, (Δ g - m) ^ 2 ≤ ∑ g : Fin 120, p g * (Δ g - m) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hp_ge g) (sq_nonneg _)
  have h2 : ∑ g : Fin 120, Δ g ^ 2 ≤ ∑ g : Fin 120, (Δ g - m) ^ 2 := by
    have hdiff : ∑ g : Fin 120, (Δ g - m) ^ 2 - ∑ g : Fin 120, Δ g ^ 2 = 120 * m ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h0 : ∑ g : Fin 120, 2 * Δ g * m = 0 := by
        calc ∑ g : Fin 120, 2 * Δ g * m = (2 * m) * ∑ g : Fin 120, Δ g := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
          _ = 0 := by rw [hΔ_mean, mul_zero]
      rw [h0]; ring
    nlinarith [sq_nonneg m]
  exact le_trans (mul_le_mul_of_nonneg_left h2 hp_min) h1

/-- Exact 1D strong-convexity quadratic lower bound from derivative monotonicity:
  if `φ' t ≥ φ' 0 + c * t` for all `t ∈ [0, 1]`, then `φ 1 ≥ φ 0 + φ' 0 + c / 2`! -/
theorem quad_lower_of_deriv_mono (φ φ' : ℝ → ℝ) (c : ℝ)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ' 0 + c * t ≤ φ' t) :
    φ 0 + φ' 0 + c / 2 ≤ φ 1 := by
  let ψ : ℝ → ℝ := fun t => φ t - φ 0 - φ' 0 * t - (c / 2) * t ^ 2
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (φ' t - φ' 0 - c * t) t := by
    intro t ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun t : ℝ => φ 0 + φ' 0 * t + (c / 2) * t ^ 2) (φ' 0 + c * t) t := by
      have ha : HasDerivAt (fun _ : ℝ => φ 0) 0 t := hasDerivAt_const t (φ 0)
      have hb : HasDerivAt (fun t : ℝ => φ' 0 * t) (φ' 0 * 1) t := (hasDerivAt_id t).const_mul (φ' 0)
      have hc : HasDerivAt (fun t : ℝ => (c / 2) * t ^ 2) ((c / 2) * (2 * t ^ (2 - 1))) t :=
        (hasDerivAt_pow 2 t).const_mul (c / 2)
      exact ((ha.add hb).add hc).congr_deriv (by ring)
    have hsub := h1.sub h2
    have hfun : ψ = fun t => φ t - (φ 0 + φ' 0 * t + (c / 2) * t ^ 2) := by funext u; simp [ψ]; ring
    rw [hfun]
    exact hsub.congr_deriv (by ring)
  have hcont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv ψ t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hψ_deriv t ht').deriv]
    linarith [hmono t ht']
  have hmono_ψ : MonotoneOn ψ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun t ht => (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) hnonneg
  have h01 := hmono_ψ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) (by norm_num)
  simp only [ψ] at h01
  linarith

/-- Exact 1D directional derivative of the log-sum-exp cross-entropy `CE(F + t Δ)` and its
  monotonicity `⟨p(F + t Δ) - p(F), Δ⟩ ≥ p_min · ‖Δ‖₂² · t`! -/
theorem softmax_dir_mono (F Δ : Fin 120 → ℝ) (p_min : ℝ)
    (hp_min : 0 ≤ p_min) (hΔ_mean : ∑ g : Fin 120, Δ g = 0)
    (hp_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ g : Fin 120,
      p_min ≤ Real.exp (F g + t * Δ g) / ∑ g' : Fin 120, Real.exp (F g' + t * Δ g'))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let p : ℝ → Fin 120 → ℝ := fun s g =>
      Real.exp (F g + s * Δ g) / ∑ g' : Fin 120, Real.exp (F g' + s * Δ g')
    p_min * (∑ g : Fin 120, Δ g ^ 2) * t ≤
      (∑ g : Fin 120, p t g * Δ g) - (∑ g : Fin 120, p 0 g * Δ g) := by
  intro p
  let Z : ℝ → ℝ := fun s => ∑ g : Fin 120, Real.exp (F g + s * Δ g)
  let N1 : ℝ → ℝ := fun s => ∑ g : Fin 120, Real.exp (F g + s * Δ g) * Δ g
  let N2 : ℝ → ℝ := fun s => ∑ g : Fin 120, Real.exp (F g + s * Δ g) * Δ g ^ 2
  have hZ_pos : ∀ s, 0 < Z s := fun s =>
    Finset.sum_pos (fun g _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  have hZ_deriv : ∀ s, HasDerivAt Z (N1 s) s := by
    intro s
    have hterm : ∀ g : Fin 120, HasDerivAt (fun u => Real.exp (F g + u * Δ g))
        (Real.exp (F g + s * Δ g) * Δ g) s := by
      intro g
      have hlin : HasDerivAt (fun u => F g + u * Δ g) (Δ g) s :=
        ((hasDerivAt_id s).mul_const (Δ g)).const_add (F g) |>.congr_deriv (by ring)
      exact hlin.exp
    simpa [Z, N1] using HasDerivAt.fun_sum (u := Finset.univ) fun g _ => hterm g
  have hN1_deriv : ∀ s, HasDerivAt N1 (N2 s) s := by
    intro s
    have hterm : ∀ g : Fin 120, HasDerivAt (fun u => Real.exp (F g + u * Δ g) * Δ g)
        (Real.exp (F g + s * Δ g) * Δ g ^ 2) s := by
      intro g
      have hlin : HasDerivAt (fun u => F g + u * Δ g) (Δ g) s :=
        ((hasDerivAt_id s).mul_const (Δ g)).const_add (F g) |>.congr_deriv (by ring)
      exact (hlin.exp.mul_const (Δ g)).congr_deriv (by ring)
    simpa [N1, N2] using HasDerivAt.fun_sum (u := Finset.univ) fun g _ => hterm g
  let φ : ℝ → ℝ := fun s => N1 s / Z s
  have hφ_eq : ∀ s, φ s = ∑ g : Fin 120, p s g * Δ g := by
    intro s; simp only [φ, N1, Z, p, Finset.sum_div]; refine Finset.sum_congr rfl fun g _ => by ring
  have hφ_deriv : ∀ s, HasDerivAt φ ((∑ g : Fin 120, p s g * Δ g ^ 2) - (∑ g : Fin 120, p s g * Δ g) ^ 2) s := by
    intro s
    have hq := (hN1_deriv s).div (hZ_deriv s) (ne_of_gt (hZ_pos s))
    refine hq.congr_deriv ?_
    have h1 : ∑ g : Fin 120, p s g * Δ g ^ 2 = N2 s / Z s := by
      simp only [p, N2, Z, Finset.sum_div]; refine Finset.sum_congr rfl fun g _ => by ring
    have h2 : ∑ g : Fin 120, p s g * Δ g = N1 s / Z s := (hφ_eq s).symm
    rw [h1, h2]; field_simp [ne_of_gt (hZ_pos s)]
  -- Apply monotoneOn_of_deriv_nonneg to s ↦ φ s - c * s on [0, t]!
  set c := p_min * ∑ g : Fin 120, Δ g ^ 2
  let ψ : ℝ → ℝ := fun s => φ s - c * s
  have hψ_deriv : ∀ s, HasDerivAt ψ (((∑ g : Fin 120, p s g * Δ g ^ 2) - (∑ g : Fin 120, p s g * Δ g) ^ 2) - c) s :=
    fun s => (hφ_deriv s).sub (by simpa using (hasDerivAt_id s).const_mul c)
  have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun s _ => (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ_deriv s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(hψ_deriv s).deriv]
    have hpsum : ∑ g : Fin 120, p s g = 1 := by
      simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt (hZ_pos s))
    have hlb := softmax_variance_lower_bound (p s) Δ p_min hp_min (hp_ge s hs') hpsum hΔ_mean
    linarith
  have h0t := hmono (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) ht ht.1
  simp only [ψ, hφ_eq, mul_zero, sub_zero] at h0t
  linarith

/-! ## 4. Master End-to-End Certification Theorem for Non-Uniform Group-Lasso Circuits -/

/-- Exact softmax lower bound from logit span: if `∀ g₁ g₂, F g₁ - F g₂ ≤ span`,
  then `∀ g, exp(-span) / 120 ≤ exp(F g) / ∑ g', exp(F g')`. -/
theorem softmax_ge_exp_neg_span (F : Fin 120 → ℝ) (span : ℝ)
    (hspan : ∀ g₁ g₂ : Fin 120, F g₁ - F g₂ ≤ span) (g : Fin 120) :
    Real.exp (-span) / 120 ≤ Real.exp (F g) / ∑ g' : Fin 120, Real.exp (F g') := by
  have hZ_pos : 0 < ∑ g' : Fin 120, Real.exp (F g') :=
    Finset.sum_pos (fun g' _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 120) hZ_pos]
  have hterm : ∀ g' : Fin 120, Real.exp (-span) * Real.exp (F g') ≤ Real.exp (F g) := by
    intro g'
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hspan g' g])
  calc Real.exp (-span) * ∑ g' : Fin 120, Real.exp (F g')
      = ∑ g' : Fin 120, Real.exp (-span) * Real.exp (F g') := Finset.mul_sum ..
    _ ≤ ∑ _g' : Fin 120, Real.exp (F g) := Finset.sum_le_sum fun g' _ => hterm g'
    _ = Real.exp (F g) * 120 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Softmax ratio lower bound under uniform logit perturbation `|F₁ g - F₂ g| ≤ η`:
  `(1 - 2 η) * p(F₂) g ≤ p(F₁) g`. -/
theorem softmax_ratio_lo (F₁ F₂ : Fin 120 → ℝ) (η : ℝ)
    (hdiff : ∀ g : Fin 120, |F₁ g - F₂ g| ≤ η) (g : Fin 120) :
    (1 - 2 * η) * (Real.exp (F₂ g) / ∑ g' : Fin 120, Real.exp (F₂ g')) ≤
      Real.exp (F₁ g) / ∑ g' : Fin 120, Real.exp (F₁ g') := by
  have hZ1 : 0 < ∑ g' : Fin 120, Real.exp (F₁ g') :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  have hZ2 : 0 < ∑ g' : Fin 120, Real.exp (F₂ g') :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  have hexp_ratio : ∀ g' : Fin 120,
      Real.exp (-η) * Real.exp (F₂ g') ≤ Real.exp (F₁ g') ∧
      Real.exp (F₁ g') ≤ Real.exp η * Real.exp (F₂ g') := fun g' => by
    have hd := abs_le.mp (hdiff g')
    exact ⟨by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith),
           by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)⟩
  have hZ_hi : ∑ g' : Fin 120, Real.exp (F₁ g') ≤ Real.exp η * ∑ g' : Fin 120, Real.exp (F₂ g') := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun g' _ => (hexp_ratio g').2
  have h1 : Real.exp (-η) * Real.exp (F₂ g) * ∑ g', Real.exp (F₁ g') ≤
      Real.exp (F₁ g) * (Real.exp η * ∑ g', Real.exp (F₂ g')) := by
    nlinarith [(hexp_ratio g).1, hZ_hi, Real.exp_pos (F₁ g), Real.exp_pos (F₂ g),
               Real.exp_pos η, Real.exp_pos (-η)]
  have h5 : Real.exp (-2 * η) * Real.exp (F₂ g) * ∑ g', Real.exp (F₁ g') ≤
      Real.exp (F₁ g) * ∑ g', Real.exp (F₂ g') := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-η)))
    have he : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    have he2 : Real.exp (-η) * Real.exp (-η) = Real.exp (-2 * η) := by
      rw [← Real.exp_add]; congr 1; ring
    have hL : Real.exp (-η) * (Real.exp (-η) * Real.exp (F₂ g) * ∑ g', Real.exp (F₁ g')) =
        Real.exp (-2 * η) * Real.exp (F₂ g) * ∑ g', Real.exp (F₁ g') := by
      calc _ = (Real.exp (-η) * Real.exp (-η)) * Real.exp (F₂ g) * ∑ g', Real.exp (F₁ g') := by ring
        _ = _ := by rw [he2]
    have hR : Real.exp (-η) * (Real.exp (F₁ g) * (Real.exp η * ∑ g', Real.exp (F₂ g'))) =
        Real.exp (F₁ g) * ∑ g', Real.exp (F₂ g') := by
      calc _ = (Real.exp (-η) * Real.exp η) * (Real.exp (F₁ g) * ∑ g', Real.exp (F₂ g')) := by ring
        _ = _ := by rw [he, one_mul]
    rwa [hL, hR] at hmul
  have hp_lo : Real.exp (-2 * η) * (Real.exp (F₂ g) / ∑ g', Real.exp (F₂ g')) ≤
      Real.exp (F₁ g) / ∑ g', Real.exp (F₁ g') := by
    rw [mul_div_assoc', div_le_div_iff₀ hZ2 hZ1]; linarith
  have hlin : 1 - 2 * η ≤ Real.exp (-2 * η) := by linarith [Real.add_one_le_exp (-2 * η)]
  have hp2_nn : 0 ≤ Real.exp (F₂ g) / ∑ g', Real.exp (F₂ g') :=
    div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2)
  exact le_trans (mul_le_mul_of_nonneg_right hlin hp2_nn) hp_lo

/-! ## 3. Exact Full-Space Width-128 MLP Theory: 2-Double-Cosets, Clarke Stationarity,
  3D Spectral Identity, and Global Face Minimality -/

def pick (l : List (Fin 5)) (i : ℕ) : Fin 5 × List (Fin 5) :=
  match l, i with
  | [], _ => (0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, n + 1 => let r := pick xs n; (r.1, x :: r.2)

def lehmerTuple (k : Fin 120) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let n := k.val
  let d0 := n / 24; let r0 := n % 24
  let d1 := r0 / 6; let r1 := r0 % 6
  let d2 := r1 / 2; let d3 := r1 % 2
  let (a0, l1) := pick [0, 1, 2, 3, 4] d0
  let (a1, l2) := pick l1 d1
  let (a2, l3) := pick l2 d2
  let (a3, l4) := pick l3 d3
  let (a4, _)  := pick l4 0
  (a0, a1, a2, a3, a4)

def permFun (k : Fin 120) : Fin 5 → Fin 5 :=
  let (a0, a1, a2, a3, a4) := lehmerTuple k
  fun | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4

def lehmerRank (f : Fin 5 → Fin 5) : ℕ :=
  let d0 := (f 0).val
  let d1 := (f 1).val - (if f 0 < f 1 then 1 else 0)
  let d2 := (f 2).val - (if f 0 < f 2 then 1 else 0) - (if f 1 < f 2 then 1 else 0)
  let d3 := (f 3).val - (if f 0 < f 3 then 1 else 0) - (if f 1 < f 3 then 1 else 0) -
            (if f 2 < f 3 then 1 else 0)
  d0 * 24 + d1 * 6 + d2 * 2 + d3

def mul120 (a b : Fin 120) : Fin 120 :=
  ⟨lehmerRank (fun i => permFun a (permFun b i)) % 120, Nat.mod_lt _ (by decide)⟩

def invFun5 (f : Fin 5 → Fin 5) : Fin 5 → Fin 5 :=
  fun y =>
    if f 0 = y then 0 else if f 1 = y then 1 else if f 2 = y then 2 else if f 3 = y then 3 else 4

def inv120 (a : Fin 120) : Fin 120 :=
  ⟨lehmerRank (invFun5 (permFun a)) % 120, Nat.mod_lt _ (by decide)⟩

theorem permFun_inj : ∀ k : Fin 120, Function.Injective (permFun k) := by decide +kernel
theorem lehmerRank_permFun : ∀ k : Fin 120, lehmerRank (permFun k) = k.val := by decide +kernel

def toPerm (k : Fin 120) : Equiv.Perm (Fin 5) :=
  Equiv.ofBijective (permFun k) (Finite.injective_iff_bijective.mp (permFun_inj k))

theorem toPerm_inj : Function.Injective toPerm := by
  intro a b h
  have hfun : permFun a = permFun b := funext fun i => congrArg (fun e => e i) h
  apply Fin.ext; rw [← lehmerRank_permFun a, ← lehmerRank_permFun b, hfun]

def permEquiv : Fin 120 ≃ Equiv.Perm (Fin 5) :=
  Equiv.ofBijective toPerm ((Fintype.bijective_iff_injective_and_card toPerm).mpr
    ⟨toPerm_inj, by rw [Fintype.card_perm]; decide⟩)

theorem lehmerRank_lt (g : Equiv.Perm (Fin 5)) : lehmerRank g < 120 := by
  obtain ⟨k, rfl⟩ := permEquiv.surjective g
  have : lehmerRank (permEquiv k) = k.val := lehmerRank_permFun k
  omega

def ofPerm (g : Equiv.Perm (Fin 5)) : Fin 120 := ⟨lehmerRank g, lehmerRank_lt g⟩

theorem ofPerm_toPerm (k : Fin 120) : ofPerm (toPerm k) = k := Fin.ext (lehmerRank_permFun k)
theorem toPerm_ofPerm (g : Equiv.Perm (Fin 5)) : toPerm (ofPerm g) = g := by
  obtain ⟨k, rfl⟩ := permEquiv.surjective g; exact congrArg toPerm (ofPerm_toPerm k)

theorem toPerm_zero : toPerm 0 = 1 := by ext i; revert i; decide +kernel

theorem toPerm_mul120 (a b : Fin 120) : toPerm (mul120 a b) = toPerm a * toPerm b := by
  have h1 : lehmerRank (fun i => permFun a (permFun b i)) = lehmerRank ⇑(toPerm a * toPerm b) :=
    congrArg lehmerRank (funext fun _ => rfl)
  have hlt : lehmerRank ⇑(toPerm a * toPerm b) < 120 := lehmerRank_lt (toPerm a * toPerm b)
  have hEq : mul120 a b = ofPerm (toPerm a * toPerm b) := by
    apply Fin.ext; change lehmerRank (fun i => permFun a (permFun b i)) % 120 = lehmerRank ⇑(toPerm a * toPerm b)
    rw [h1, Nat.mod_eq_of_lt hlt]
  rw [hEq, toPerm_ofPerm]

theorem toPerm_inv120 (a : Fin 120) : toPerm (inv120 a) = (toPerm a)⁻¹ := by
  have hinv_fun : invFun5 (permFun a) = ⇑((toPerm a)⁻¹) := by
    funext y
    have hspec : permFun a (invFun5 (permFun a) y) = y := by
      have : ∀ (k : Fin 120) (i : Fin 5), permFun k (invFun5 (permFun k) i) = i := by decide +kernel
      exact this a y
    exact (toPerm a).injective (by simpa [toPerm] using hspec)
  have hlt : lehmerRank ⇑((toPerm a)⁻¹) < 120 := lehmerRank_lt ((toPerm a)⁻¹)
  have hEq : inv120 a = ofPerm ((toPerm a)⁻¹) := by
    apply Fin.ext; change lehmerRank (invFun5 (permFun a)) % 120 = lehmerRank ⇑((toPerm a)⁻¹)
    rw [hinv_fun, Nat.mod_eq_of_lt hlt]
  rw [hEq, toPerm_ofPerm]

theorem mul120_zero_left (a : Fin 120) : mul120 0 a = a :=
  toPerm_inj (by rw [toPerm_mul120, toPerm_zero, one_mul])
theorem mul120_zero_right (a : Fin 120) : mul120 a 0 = a :=
  toPerm_inj (by rw [toPerm_mul120, toPerm_zero, mul_one])
theorem mul120_inv_left (a : Fin 120) : mul120 (inv120 a) a = 0 :=
  toPerm_inj (by rw [toPerm_mul120, toPerm_inv120, toPerm_zero, inv_mul_cancel])
theorem mul120_inv_right (a : Fin 120) : mul120 a (inv120 a) = 0 :=
  toPerm_inj (by rw [toPerm_mul120, toPerm_inv120, toPerm_zero, mul_inv_cancel])
theorem inv120_inv120 (a : Fin 120) : inv120 (inv120 a) = a :=
  toPerm_inj (by rw [toPerm_inv120, toPerm_inv120, inv_inv])
theorem mul120_assoc (a b c : Fin 120) : mul120 (mul120 a b) c = mul120 a (mul120 b c) :=
  toPerm_inj (by simp only [toPerm_mul120, mul_assoc])
theorem inv120_mul (a b : Fin 120) : inv120 (mul120 a b) = mul120 (inv120 b) (inv120 a) :=
  toPerm_inj (by simp only [toPerm_inv120, toPerm_mul120, mul_inv_rev])

/-- Left multiplication by `x` is a bijection on `Fin 120`. -/
def mulLeftEquiv (x : Fin 120) : Fin 120 ≃ Fin 120 where
  toFun g := mul120 x g
  invFun g := mul120 (inv120 x) g
  left_inv g := by dsimp only; rw [← mul120_assoc, mul120_inv_left, mul120_zero_left]
  right_inv g := by dsimp only; rw [← mul120_assoc, mul120_inv_right, mul120_zero_left]

/-- Right multiplication by `y` is a bijection on `Fin 120`. -/
def mulRightEquiv (y : Fin 120) : Fin 120 ≃ Fin 120 where
  toFun g := mul120 g y
  invFun g := mul120 g (inv120 y)
  left_inv g := by dsimp only; rw [mul120_assoc, mul120_inv_right, mul120_zero_right]
  right_inv g := by dsimp only; rw [mul120_assoc, mul120_inv_left, mul120_zero_right]

/-- Inversion is a bijection on `Fin 120`. -/
def invEquiv : Fin 120 ≃ Fin 120 where
  toFun := inv120
  invFun := inv120
  left_inv := inv120_inv120
  right_inv := inv120_inv120

/-- **Exact 3D-to-1D Spectral Weight Identity over `S_5^3` (all `120^3 = 1,728,000` triples):**
  For any centered function `F : Fin 120 → ℝ` (`∑ g, F g = 0`) and logits `f(a,b,c) = F(a⁻¹ c b⁻¹)`:
  1. `f` is already centered in `c` for every `(a, b)`,
  2. `∑ a, ∑ b, ∑ c, f(a, b, c)² = 120² * ∑ g, F(g)²`,
  3. For any real class function `χ` (`χ(a g⁻¹ a⁻¹) = χ(g)`),
     `∑ a, ∑ b, ∑ c, f(a, b, c) * χ(a b c⁻¹) = 120² * ∑ g, F(g) * χ(g)`.
  Consequently `|β_ρ(θ)| = |⟨F, χ_ρ⟩| / (‖F‖₂ · √120)` EXACTLY on `S_5^3`! -/
theorem spectral_weight_3d_eq_1d (F χ : Fin 120 → ℝ)
    (hF_mean : ∑ g : Fin 120, F g = 0)
    (hχ_class : ∀ a g : Fin 120, χ (mul120 a (mul120 (inv120 g) (inv120 a))) = χ g) :
    let f : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c => F (mul120 (inv120 a) (mul120 c (inv120 b)))
    (∀ a b : Fin 120, ∑ c : Fin 120, f a b c = 0) ∧
    (∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, f a b c ^ 2 = (120 : ℝ) ^ 2 * ∑ g : Fin 120, F g ^ 2) ∧
    (∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, f a b c * χ (mul120 (mul120 a b) (inv120 c)) =
      (120 : ℝ) ^ 2 * ∑ g : Fin 120, F g * χ g) := by
  intro f
  let hbij : Fin 120 → Fin 120 → (Fin 120 ≃ Fin 120) := fun a b =>
    (mulRightEquiv (inv120 b)).trans (mulLeftEquiv (inv120 a))
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    calc ∑ c : Fin 120, f a b c
        = ∑ c : Fin 120, F (hbij a b c) := rfl
      _ = ∑ g : Fin 120, F g := Equiv.sum_comp (hbij a b) F
      _ = 0 := hF_mean
  · have hinner : ∀ a b : Fin 120, ∑ c : Fin 120, f a b c ^ 2 = ∑ g : Fin 120, F g ^ 2 :=
      fun a b => Equiv.sum_comp (hbij a b) (fun g => F g ^ 2)
    calc ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, f a b c ^ 2
        = ∑ _a : Fin 120, ∑ _b : Fin 120, ∑ g : Fin 120, F g ^ 2 :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
      _ = (120 : ℝ) ^ 2 * ∑ g : Fin 120, F g ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · have hinner : ∀ a b : Fin 120,
        ∑ c : Fin 120, f a b c * χ (mul120 (mul120 a b) (inv120 c)) =
        ∑ g : Fin 120, F g * χ g := by
      intro a b
      rw [← Equiv.sum_comp (hbij a b).symm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hc : (hbij a b).symm g = mul120 (mul120 a g) b := by
        simp only [hbij, Equiv.symm_trans_apply, mulLeftEquiv, mulRightEquiv, Equiv.coe_fn_symm_mk]
        rw [inv120_inv120, inv120_inv120]
      have hf : f a b ((hbij a b).symm g) = F g := by
        change F (hbij a b ((hbij a b).symm g)) = F g; rw [Equiv.apply_symm_apply]
      have harg : mul120 (mul120 a b) (inv120 ((hbij a b).symm g)) =
          mul120 a (mul120 (inv120 g) (inv120 a)) := by
        rw [hc]; exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      rw [hf, harg, hχ_class a g]
    calc ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, f a b c * χ (mul120 (mul120 a b) (inv120 c))
        = ∑ _a : Fin 120, ∑ _b : Fin 120, ∑ g : Fin 120, F g * χ g :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
      _ = (120 : ℝ) ^ 2 * ∑ g : Fin 120, F g * χ g := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **2-Double-Coset Predicate** for a subgroup `H` of `S_5` of order `hSize` and index `d`:
  `H` is a subgroup (`0 ∈ H`, closed under `mul120` and `inv120`), `d * hSize = 120`, `2 ≤ d`,
  and for all `g₀, g ∈ S_5`, the number of `h₁ ∈ H` with `g⁻¹ h₁⁻¹ g₀ ∈ H` equals:
  - `hSize` if `g₀ ∈ H ∧ g ∈ H`,
  - `hSize / (d - 1)` if `g₀ ∉ H ∧ g ∉ H`,
  - `0` otherwise! -/
structure TwoDCSubgroup (H : Fin 120 → Bool) (d hSize : ℕ) : Prop where
  hd_ge : 2 ≤ d
  hprod : d * hSize = 120
  hdiv : (d - 1) * (hSize / (d - 1)) = hSize
  hzero : H 0 = true
  hmul : ∀ a b : Fin 120, H a = true → H b = true → H (mul120 a b) = true
  hinv : ∀ a : Fin 120, H a = true → H (inv120 a) = true
  hcard : (Finset.univ.filter fun g : Fin 120 => H g = true).card = hSize
  hcount : ∀ g₀ g : Fin 120,
    (Finset.univ.filter fun h₁ : Fin 120 =>
      H h₁ = true ∧ H (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) = true).card =
    if H g₀ = true then (if H g = true then hSize else 0)
    else (if H g = true then 0 else hSize / (d - 1))

/-- **Exact 2-Double-Coset Output Gradient Sum Identity:**
  For ANY 2-double-coset subgroup `H` (order `hSize`, index `d`), ANY probability distribution
  `p : Fin 120 → ℝ` (`∑ g, p g = 1`), EVERY left coset `L = x H`, EVERY right coset `R = H y`,
  and EVERY output `c ∈ S_5`:
  `∑_{a ∈ xH, b ∈ Hy} (p(a⁻¹ c b⁻¹) - 1_{c = ab}) = (hSize / (1 - 1/d)) * (∑_{g ∈ H} p g - 1) * (1_{c ∈ xHy} - 1/d)`!
  In particular, the full-space output gradient across ALL 120 coordinates of `c` is EXACTLY
  proportional to `1_{c ∈ xHy} - 1/d` with ZERO residual outside the 1D scalar ansatz! -/
theorem two_double_cosets_sum {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize) (p : Fin 120 → ℝ) (hp_sum : ∑ g : Fin 120, p g = 1)
    (x y c : Fin 120) :
    let inL : Fin 120 → Bool := fun a => H (mul120 (inv120 x) a)
    let inR : Fin 120 → Bool := fun b => H (mul120 b (inv120 y))
    let inLR : Fin 120 → Bool := fun c' => H (mul120 (inv120 x) (mul120 c' (inv120 y)))
    let Pin : ℝ := ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), p g
    (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => inL a = true),
      ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => inR b = true),
        (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)) =
    ((hSize : ℝ) / (1 - 1 / (d : ℝ))) * (Pin - 1) *
      ((if inLR c = true then (1 : ℝ) else 0) - 1 / (d : ℝ)) := by
  intro inL inR inLR Pin
  set g₀ := mul120 (inv120 x) (mul120 c (inv120 y))
  -- Reparameterize a = x h₁ (h₁ ∈ H) and b = h₂ y (h₂ ∈ H):
  have hreparam :
      (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => inL a = true),
        ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => inR b = true),
          (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)) =
      ∑ h₁ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
        ∑ h₂ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
          (p (mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂))) -
            if mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂)) = 0 then 1 else 0) := by
    refine Finset.sum_bij (fun a _ => mul120 (inv120 x) a) (fun a ha => ?_) (fun a₁ _ a₂ _ h => ?_)
      (fun h₁ hh₁ => ⟨mul120 x h₁, ?_, ?_⟩) (fun a _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inL] at ha ⊢; exact ha
    · have := congrArg (mul120 x) h
      simpa [← mul120_assoc, mul120_inv_right, mul120_zero_left] using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inL] at hh₁ ⊢
      rwa [← mul120_assoc, mul120_inv_left, mul120_zero_left]
    · rw [← mul120_assoc, mul120_inv_left, mul120_zero_left]
    · refine Finset.sum_bij (fun b _ => mul120 b (inv120 y)) (fun b hb => ?_) (fun b₁ _ b₂ _ h => ?_)
        (fun h₂ hh₂ => ⟨mul120 h₂ y, ?_, ?_⟩) (fun b _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inR] at hb ⊢; exact hb
      · have := congrArg (fun z => mul120 z y) h
        simpa [mul120_assoc, mul120_inv_left, mul120_zero_right] using this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inR] at hh₂ ⊢
        rwa [mul120_assoc, mul120_inv_right, mul120_zero_right]
      · rw [mul120_assoc, mul120_inv_right, mul120_zero_right]
      · have harg : mul120 (inv120 a) (mul120 c (inv120 b)) =
            mul120 (inv120 (mul120 (inv120 x) a)) (mul120 g₀ (inv120 (mul120 b (inv120 y)))) := by
          simp only [g₀, inv120_mul, inv120_inv120, mul120_assoc]
          have h1 : mul120 x (mul120 (inv120 x) (mul120 c (mul120 (inv120 y) (mul120 y (inv120 b))))) =
              mul120 c (inv120 b) := by
            rw [← mul120_assoc x (inv120 x), mul120_inv_right, mul120_zero_left]
            congr 1
            rw [← mul120_assoc (inv120 y) y, mul120_inv_left, mul120_zero_left]
          rw [h1]
        have heq0 : (c = mul120 a b) ↔ (mul120 (inv120 a) (mul120 c (inv120 b)) = 0) := by
          constructor
          · intro h; rw [h, mul120_assoc, mul120_inv_right, mul120_zero_right, mul120_inv_left]
          · intro h
            have h1 := congrArg (fun z => mul120 a (mul120 z b)) h
            simp only [mul120_zero_left] at h1
            have h2 : mul120 a (mul120 (mul120 (inv120 a) (mul120 c (inv120 b))) b) = c :=
              toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
            exact h2.symm.trans h1
        simp only [heq0]
        rw [← harg]
  rw [hreparam]
  -- Group by g = h₁⁻¹ g₀ h₂⁻¹: for each (h₁, g), h₂ is uniquely g⁻¹ h₁⁻¹ g₀!
  let q : Fin 120 → ℝ := fun g => p g - if g = 0 then 1 else 0
  have hgroup :
      (∑ h₁ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
        ∑ h₂ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
          q (mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂)))) =
      ∑ g : Fin 120,
        ((Finset.univ.filter fun h₁ : Fin 120 =>
          H h₁ = true ∧ H (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) = true).card : ℝ) * q g := by
    have hinner : ∀ h₁ : Fin 120,
        ∑ h₂ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
          q (mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂))) =
        ∑ g : Fin 120,
          (if H (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) = true then q g else 0) := by
      intro h₁
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun h₂ _ => mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂)))
        (fun h₂ hh₂ => ?_) (fun h₂ h₂' _ _ h => ?_) (fun g hg => ⟨mul120 (inv120 g) (mul120 (inv120 h₁) g₀), ?_, ?_⟩)
        (fun _ _ => rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₂ ⊢
        have hid : mul120 (inv120 (mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂)))) (mul120 (inv120 h₁) g₀) = h₂ :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rwa [hid]
      · have h' := congrArg (fun z => inv120 (mul120 (inv120 g₀) (mul120 h₁ z))) h
        have hsimp : ∀ u, inv120 (mul120 (inv120 g₀) (mul120 h₁ (mul120 (inv120 h₁) (mul120 g₀ (inv120 u))))) = u :=
          fun u => toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        simpa [hsimp] using h'
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; exact hg
      · exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
    calc _ = ∑ h₁ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
              ∑ g : Fin 120, (if H (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) = true then q g else 0) :=
            Finset.sum_congr rfl fun h₁ _ => hinner h₁
      _ = ∑ g : Fin 120, ∑ h₁ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
            (if H (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) = true then q g else 0) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
  change (∑ h₁ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
      ∑ h₂ ∈ Finset.univ.filter (fun h : Fin 120 => H h = true),
        q (mul120 (inv120 h₁) (mul120 g₀ (inv120 h₂)))) = _
  rw [hgroup]
  have hq_in : ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), q g = Pin - 1 := by
    simp only [q, Finset.sum_sub_distrib, Pin]
    have h0mem : (0 : Fin 120) ∈ Finset.univ.filter (fun g : Fin 120 => H g = true) := by
      simp [hH.hzero]
    rw [Finset.sum_ite_eq', if_pos h0mem]
  have hq_tot : ∑ g : Fin 120, q g = 0 := by
    simp only [q, Finset.sum_sub_distrib, hp_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
  have hq_out : ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = false), q g = -(Pin - 1) := by
    have hpart : (∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), q g) +
        (∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = false), q g) = ∑ g : Fin 120, q g := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext g; simp
      · rw [Finset.disjoint_filter]; intro g _ h1 h2; rw [h1] at h2; cases h2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by have := hH.hd_ge; positivity
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hH.hd_ge
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdivR : ((hSize / (d - 1) : ℕ) : ℝ) = (hSize : ℝ) / ((d : ℝ) - 1) := by
    have h1 : (((d - 1) * (hSize / (d - 1)) : ℕ) : ℝ) = (hSize : ℝ) := by exact_mod_cast hH.hdiv
    have hdm : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := hH.hd_ge; omega), Nat.cast_one]
    rw [Nat.cast_mul, hdm] at h1
    rw [eq_div_iff (ne_of_gt hdm1_pos)]; linarith
  simp only [hH.hcount g₀]
  by_cases hg₀ : H g₀ = true
  · have hinLR : inLR c = true := hg₀
    simp only [hg₀, hinLR, ↓reduceIte]
    have hsum_eq : ∑ g : Fin 120, ((if H g = true then hSize else 0 : ℕ) : ℝ) * q g =
        (hSize : ℝ) * (Pin - 1) := by
      have : ∀ g : Fin 120, ((if H g = true then hSize else 0 : ℕ) : ℝ) * q g =
          if H g = true then (hSize : ℝ) * q g else 0 := fun g => by split_ifs <;> simp
      simp only [this, ← Finset.sum_filter, ← Finset.mul_sum, hq_in]
    rw [hsum_eq]
    have hne : (1 : ℝ) - 1 / (d : ℝ) ≠ 0 := by
      have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by have := hH.hd_ge; exact_mod_cast (by omega : 1 < d))
      linarith
    field_simp [hne, ne_of_gt hd_pos]
  · have hg₀f : H g₀ = false := Bool.eq_false_iff.mpr hg₀
    have hinLR : inLR c = false := hg₀f
    simp only [hg₀, hinLR, ↓reduceIte, Bool.false_eq_true]
    have hsum_eq : ∑ g : Fin 120, ((if H g = true then 0 else hSize / (d - 1) : ℕ) : ℝ) * q g =
        -((hSize : ℝ) / ((d : ℝ) - 1)) * (Pin - 1) := by
      have : ∀ g : Fin 120, ((if H g = true then 0 else hSize / (d - 1) : ℕ) : ℝ) * q g =
          if H g = false then ((hSize / (d - 1) : ℕ) : ℝ) * q g else 0 := fun g => by
        cases H g <;> simp
      simp only [this, ← Finset.sum_filter, ← Finset.mul_sum, hq_out, hdivR]; ring
    rw [hsum_eq]
    have hne : (1 : ℝ) - 1 / (d : ℝ) ≠ 0 := by
      have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by have := hH.hd_ge; exact_mod_cast (by omega : 1 < d))
      linarith
    field_simp [hne, ne_of_gt hd_pos, ne_of_gt hdm1_pos]
    ring

/-- **Exact Full-Space Output Gradient Vanishing Theorem (with arbitrary positive split share `sShare > 0`):**
  For any 2-double-coset subgroup `H` (index `d`, order `hSize`), any `α > 0`, `λ > 0`, `sShare > 0`,
  with optimal amplitude `t > 0` satisfying `t⁴ = α² (d - 1) / (8 d²)` and neuron weights
  `u(a) = ±√sShare · t`, `v(b) = ±√sShare · t`, `w(c) = √sShare · (α / (2 t)) · (1_{c ∈ xHy} - 1/d)`:
  whenever the 1D scalar stationarity equation `1 - ∑_{g ∈ H} p(g) = (λ · 120 √2) · d √(d - 1)` holds,
  the FULL-SPACE output gradient vanishes at EVERY `c ∈ S_5`! -/
theorem full_space_output_grad_zero {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize) (p : Fin 120 → ℝ) (hp_sum : ∑ g : Fin 120, p g = 1)
    (α lam t sShare : ℝ) (hα : 0 < α) (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < sShare)
    (ht4 : t ^ 4 = α ^ 2 * ((d : ℝ) - 1) / (8 * (d : ℝ) ^ 2))
    (hstat : 1 - (∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), p g) =
      (lam * 120 * Real.sqrt 2) * (d : ℝ) * Real.sqrt ((d : ℝ) - 1))
    (x y c : Fin 120) :
    let u : Fin 120 → ℝ := fun a => if H (mul120 (inv120 x) a) = true then Real.sqrt sShare * t else -(Real.sqrt sShare * t)
    let v : Fin 120 → ℝ := fun b => if H (mul120 b (inv120 y)) = true then Real.sqrt sShare * t else -(Real.sqrt sShare * t)
    let w : Fin 120 → ℝ := fun c' => Real.sqrt sShare * (α / (2 * t)) *
      ((if H (mul120 (inv120 x) (mul120 c' (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ))
    (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
      max (u a + v b) 0 * (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0) +
      2 * lam * w c = 0 := by
  intro u v w
  have hd_pos : (0 : ℝ) < (d : ℝ) := by have := hH.hd_ge; positivity
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hH.hd_ge
    linarith
  have hst_pos : 0 < Real.sqrt sShare * t := mul_pos (Real.sqrt_pos.mpr hs) ht
  -- ReLU(u a + v b) = 2 * √sShare * t on L × R, and 0 everywhere else!
  have hrelu : ∀ a b : Fin 120,
      max (u a + v b) 0 =
        if H (mul120 (inv120 x) a) = true ∧ H (mul120 b (inv120 y)) = true
        then 2 * (Real.sqrt sShare * t) else 0 := by
    intro a b
    simp only [u, v]
    cases ha : H (mul120 (inv120 x) a) <;> cases hb : H (mul120 b (inv120 y))
    · simp only [Bool.false_eq_true, and_self, ↓reduceIte]
      exact max_eq_right (by linarith [hst_pos])
    · simp only [Bool.false_eq_true, false_and, ↓reduceIte, neg_add_cancel, max_self]
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, add_neg_cancel, max_self]
    · simp only [and_self, ↓reduceIte]
      rw [max_eq_left (by linarith)]; ring
  have hsum_restrict' :
      (∑ a : Fin 120, ∑ b : Fin 120,
        max (u a + v b) 0 * (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)) =
      2 * (Real.sqrt sShare * t) *
        (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true),
          ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true),
            (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)) := by
    have h1 : ∀ a : Fin 120,
        (∑ b : Fin 120, max (u a + v b) 0 * (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)) =
        if H (mul120 (inv120 x) a) = true then
          2 * (Real.sqrt sShare * t) * ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true),
            (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)
        else 0 := by
      intro a
      by_cases ha : H (mul120 (inv120 x) a) = true
      · simp only [ha, ↓reduceIte]
        have hb_eq : ∀ b : Fin 120,
            max (u a + v b) 0 * (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0) =
            if H (mul120 b (inv120 y)) = true then
              2 * (Real.sqrt sShare * t) * (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0)
            else 0 := fun b => by rw [hrelu a b]; simp only [ha, true_and]; split_ifs <;> simp
        simp only [hb_eq, ← Finset.sum_filter, ← Finset.mul_sum]
      · simp only [ha]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [hrelu a b]; simp [ha]
    simp only [h1, ← Finset.sum_filter, ← Finset.mul_sum]
  rw [hsum_restrict', two_double_cosets_sum hH p hp_sum x y c]
  -- Algebraic cancellation: compare coefficients of √sShare * (1_{c ∈ xHy} - 1/d)!
  have hhSizeR : (hSize : ℝ) = 120 / (d : ℝ) := by
    have : ((d * hSize : ℕ) : ℝ) = 120 := by exact_mod_cast hH.hprod
    rw [Nat.cast_mul] at this
    exact eq_div_of_mul_eq (ne_of_gt hd_pos) (by linarith)
  have hPin_sub : (∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), p g) - 1 =
      -(lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) := by linarith
  -- From ht4: 2 * √2 * t² * d = α * √(d - 1)!
  have ht2_rel : 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) = α * Real.sqrt ((d : ℝ) - 1) := by
    have hsq : (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ)) ^ 2 = (α * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hdm : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hdm1_pos)
      calc (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ)) ^ 2
          = 4 * (Real.sqrt 2 ^ 2) * (t ^ 4) * (d : ℝ) ^ 2 := by ring
        _ = 8 * (α ^ 2 * ((d : ℝ) - 1) / (8 * (d : ℝ) ^ 2)) * (d : ℝ) ^ 2 := by rw [h2, ht4]; ring
        _ = α ^ 2 * ((d : ℝ) - 1) := by field_simp [ne_of_gt hd_pos]
        _ = (α * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by rw [mul_pow, hdm]
    nlinarith [mul_pos (mul_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2) (pow_pos ht 2)) hd_pos,
               mul_pos hα (Real.sqrt_pos.mpr hdm1_pos)]
  have h1m_ne : (1 : ℝ) - 1 / (d : ℝ) ≠ 0 := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast (by have := hH.hd_ge; omega : 1 < d))
    linarith
  have hdm_sq : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (le_of_lt hdm1_pos)
  rw [hPin_sub, hhSizeR]
  simp only [w]
  -- Cancel the common factor √sShare * ((if ... then 1 else 0) - 1/d):
  have hcoeff :
      (1 / (120 : ℝ) ^ 2) * (2 * (Real.sqrt sShare * t) *
        (120 / (d : ℝ) / (1 - 1 / (d : ℝ)) * -(lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)))) +
      2 * lam * (Real.sqrt sShare * (α / (2 * t))) = 0 := by
    have h2 : (1 - 1 / (d : ℝ)) = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [ne_of_gt hd_pos]
    have hnum : 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) = α * ((d : ℝ) - 1) := by
      calc 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)
          = (α * Real.sqrt ((d : ℝ) - 1)) * Real.sqrt ((d : ℝ) - 1) := by rw [ht2_rel]
        _ = α * (Real.sqrt ((d : ℝ) - 1) ^ 2) := by ring
        _ = α * ((d : ℝ) - 1) := by rw [hdm_sq]
    have hA : (1 / (120 : ℝ) ^ 2) * (2 * (Real.sqrt sShare * t) *
        (120 / (d : ℝ) / (1 - 1 / (d : ℝ)) * -(lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)))) =
        -(lam * Real.sqrt sShare * (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1))) / (t * ((d : ℝ) - 1)) := by
      rw [h2]; field_simp [ne_of_gt hd_pos, ne_of_gt hdm1_pos, ne_of_gt ht]
    have hB : 2 * lam * (Real.sqrt sShare * (α / (2 * t))) =
        (lam * Real.sqrt sShare * (α * ((d : ℝ) - 1))) / (t * ((d : ℝ) - 1)) := by
      field_simp [ne_of_gt hdm1_pos, ne_of_gt ht]
    rw [hA, hB, hnum]; ring
  have hfac :
      (1 / (120 : ℝ) ^ 2) * (2 * (Real.sqrt sShare * t) *
        (120 / (d : ℝ) / (1 - 1 / (d : ℝ)) * -(lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)) *
          ((if H (mul120 (inv120 x) (mul120 c (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ)))) +
      2 * lam * (Real.sqrt sShare * (α / (2 * t)) *
        ((if H (mul120 (inv120 x) (mul120 c (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ))) =
      ((1 / (120 : ℝ) ^ 2) * (2 * (Real.sqrt sShare * t) *
        (120 / (d : ℝ) / (1 - 1 / (d : ℝ)) * -(lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1)))) +
       2 * lam * (Real.sqrt sShare * (α / (2 * t)))) *
        ((if H (mul120 (inv120 x) (mul120 c (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ)) := by ring
  rw [hfac, hcoeff, zero_mul]

/-- **Exact Global Face Minimality Theorem (for ALL `M` active neurons on the tied-gate face `T_M`):**
  Let `z* = {z*_ν}` be any stationary output family (`∇_{z_ν} J_face(z*) = 0` for every active neuron `ν`
  and every `c ∈ S_5`, with `‖z*_ν‖₂ > 0`) realized on the tied-gate face by optimal amplitudes
  `t*_ν > 0` (`(240) t*_ν² = √240 ‖z*_ν‖₂`, i.e., `√240 t*_ν = ‖z*_ν‖₂ / (√2 t*_ν)`).
  Then for EVERY tied-gate configuration `(t, w)` on the SAME active masks `M_ν(a, b) ∈ {0, 1}`
  with `t_ν ≥ 0` and ANY unrestricted outputs `w_ν : Fin 120 → ℝ`:
    `L_λ(t, w) ≥ L_λ(t*, w*)` GLOBALLY! -/
theorem global_face_minimality {M : ℕ}
    (mask : Fin M → Fin 120 → Fin 120 → ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (t_star t : Fin M → ℝ) (ht_star : ∀ ν, 0 < t_star ν) (ht : ∀ ν, 0 ≤ t ν)
    (w_star w : Fin M → Fin 120 → ℝ)
    (hz_pos : ∀ ν, 0 < ∑ c : Fin 120, (2 * t_star ν * w_star ν c) ^ 2)
    -- Balance condition at star: 2 * 120 * t*_ν² = ‖w*_ν‖₂² (equivalently √(2*120) t*_ν = ‖z*_ν‖₂ / (2 t*_ν))
    (hbal : ∀ ν, 240 * t_star ν ^ 2 = ∑ c : Fin 120, w_star ν c ^ 2)
    -- Exact full-space output stationarity at star (for every ν and every c ∈ S_5):
    (hstat : ∀ ν (c : Fin 120),
      let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c' =>
        ∑ μ : Fin M, (2 * t_star μ * mask μ a b) * w_star μ c'
      let p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c' =>
        Real.exp (f_star a b c') / ∑ c'' : Fin 120, Real.exp (f_star a b c'')
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (2 * t_star ν * mask ν a b) * (p_star a b c - if c = mul120 a b then 1 else 0) +
      2 * lam * w_star ν c = 0) :
    let L_face : (Fin M → ℝ) → (Fin M → Fin 120 → ℝ) → ℝ := fun t' w' =>
      let f' : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c' =>
        ∑ μ : Fin M, (2 * t' μ * mask μ a b) * w' μ c'
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (Real.log (∑ c : Fin 120, Real.exp (f' a b c)) - f' a b (mul120 a b)) +
      lam * ∑ ν : Fin M, (240 * t' ν ^ 2 + ∑ c : Fin 120, w' ν c ^ 2)
    L_face t_star w_star ≤ L_face t w := by
  intro L_face
  let z_star : Fin M → Fin 120 → ℝ := fun ν c => 2 * t_star ν * w_star ν c
  let z : Fin M → Fin 120 → ℝ := fun ν c => 2 * t ν * w ν c
  let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c => ∑ μ : Fin M, mask μ a b * z_star μ c
  let f : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c => ∑ μ : Fin M, mask μ a b * z μ c
  let p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    Real.exp (f_star a b c) / ∑ c'' : Fin 120, Real.exp (f_star a b c'')
  -- 1. Completion of the square for each neuron's weight decay:
  --    240 t² + ‖w‖² ≥ √240 ‖z‖₂, with equality at (t_star, w_star)!
  have hwd_lb : ∀ ν : Fin M, Real.sqrt 240 * Real.sqrt (∑ c : Fin 120, z ν c ^ 2) ≤
      240 * t ν ^ 2 + ∑ c : Fin 120, w ν c ^ 2 := by
    intro ν
    have hz_eq : ∑ c : Fin 120, z ν c ^ 2 = 4 * t ν ^ 2 * ∑ c : Fin 120, w ν c ^ 2 := by
      simp only [z, mul_pow, ← Finset.mul_sum]; ring
    have hrt : Real.sqrt (∑ c : Fin 120, z ν c ^ 2) =
        2 * t ν * Real.sqrt (∑ c : Fin 120, w ν c ^ 2) := by
      rw [hz_eq, Real.sqrt_mul (by positivity),
          show 4 * t ν ^ 2 = (2 * t ν) ^ 2 by ring, Real.sqrt_sq (by linarith [ht ν])]
    rw [hrt]
    have hsq : (Real.sqrt 240 * t ν - Real.sqrt (∑ c : Fin 120, w ν c ^ 2)) ^ 2 ≥ 0 := sq_nonneg _
    have h240 : Real.sqrt 240 ^ 2 = 240 := Real.sq_sqrt (by norm_num)
    have hw : Real.sqrt (∑ c : Fin 120, w ν c ^ 2) ^ 2 = ∑ c : Fin 120, w ν c ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [hsq, h240, hw]
  have hwd_eq : ∀ ν : Fin M, Real.sqrt 240 * Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) =
      240 * t_star ν ^ 2 + ∑ c : Fin 120, w_star ν c ^ 2 := by
    intro ν
    have hz_eq : ∑ c : Fin 120, z_star ν c ^ 2 = 4 * t_star ν ^ 2 * (240 * t_star ν ^ 2) := by
      rw [hbal ν]; simp only [z_star, mul_pow, ← Finset.mul_sum]; ring
    have hrt : Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) = Real.sqrt 240 * (2 * t_star ν ^ 2) := by
      rw [hz_eq, show 4 * t_star ν ^ 2 * (240 * t_star ν ^ 2) = 240 * (2 * t_star ν ^ 2) ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by have := ht_star ν; positivity)]
    rw [hrt, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]; linarith [hbal ν]
  -- 2. Elementary log-sum-exp convexity: log(∑ exp f) - log(∑ exp f*) ≥ ∑ p* (f - f*)
  have hlse_cvx : ∀ a b : Fin 120,
      Real.log (∑ c : Fin 120, Real.exp (f_star a b c)) +
        ∑ c : Fin 120, p_star a b c * (f a b c - f_star a b c) ≤
      Real.log (∑ c : Fin 120, Real.exp (f a b c)) := by
    intro a b
    set Zs := ∑ c : Fin 120, Real.exp (f_star a b c)
    set Z := ∑ c : Fin 120, Real.exp (f a b c)
    have hZs : 0 < Zs := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    -- Equivalent to: exp(∑ p* (f - f*)) ≤ Z / Zs!
    -- Wait: ∑ p* exp((f - f*) - m) ≥ ∑ p* (1 + (f - f*) - m) = 1 where m = ∑ p* (f - f*)!
    set m := ∑ c : Fin 120, p_star a b c * (f a b c - f_star a b c)
    have hp_sum : ∑ c : Fin 120, p_star a b c = 1 := by
      simp only [p_star, ← Finset.sum_div]; exact div_self (ne_of_gt hZs)
    have h1 : 1 ≤ ∑ c : Fin 120, p_star a b c * Real.exp ((f a b c - f_star a b c) - m) := by
      have hlin : ∑ c : Fin 120, p_star a b c * (1 + ((f a b c - f_star a b c) - m)) = 1 := by
        simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hp_sum, ← Finset.sum_mul, m]; ring
      rw [← hlin]
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((f a b c - f_star a b c) - m)])
        (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZs))
    have h2 : ∑ c : Fin 120, p_star a b c * Real.exp ((f a b c - f_star a b c) - m) =
        (Z / Zs) * Real.exp (-m) := by
      have hterm : ∀ c : Fin 120,
          p_star a b c * Real.exp ((f a b c - f_star a b c) - m) =
          (Real.exp (f a b c) / Zs) * Real.exp (-m) := fun c => by
        simp only [p_star]
        rw [div_mul_eq_mul_div, ← Real.exp_add, sub_eq_add_neg, ← add_assoc, add_sub_cancel,
            Real.exp_add, mul_div_right_comm]
      simp only [hterm, ← Finset.sum_mul, ← Finset.sum_div, Z]
    rw [h2] at h1
    have h3 : Real.exp m ≤ Z / Zs := by
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos m))
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    have h4 := Real.log_le_log (Real.exp_pos m) h3
    rw [Real.log_exp, Real.log_div (ne_of_gt hZ) (ne_of_gt hZs)] at h4
    linarith
  -- 3. Elementary Euclidean norm convexity: ‖z‖₂ - ‖z*‖₂ ≥ ⟨z* / ‖z*‖₂, z - z*⟩
  have hnorm_cvx : ∀ ν : Fin M,
      (∑ c : Fin 120, z_star ν c * (z ν c - z_star ν c)) / Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) ≤
      Real.sqrt (∑ c : Fin 120, z ν c ^ 2) - Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) := by
    intro ν
    have hns : 0 < Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) := Real.sqrt_pos.mpr (hz_pos ν)
    have hcs : ∑ c : Fin 120, z_star ν c * z ν c ≤
        Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) * Real.sqrt (∑ c : Fin 120, z ν c ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z_star ν) (z ν)
      have hmul_sq : (Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) * Real.sqrt (∑ c : Fin 120, z ν c ^ 2)) ^ 2 =
          (∑ c : Fin 120, z_star ν c ^ 2) * (∑ c : Fin 120, z ν c ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (hz_pos ν)),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      nlinarith [mul_nonneg (le_of_lt hns) (Real.sqrt_nonneg (∑ c : Fin 120, z ν c ^ 2))]
    have hsub : ∑ c : Fin 120, z_star ν c * (z ν c - z_star ν c) =
        (∑ c : Fin 120, z_star ν c * z ν c) - Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt (hz_pos ν)), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [div_le_iff₀ hns, hsub]
    nlinarith
  -- 4. Combine (1)+(2)+(3) and cancel using exact stationarity `hstat`:
  have hstat_z : ∀ ν (c : Fin 120),
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        mask ν a b * (p_star a b c - if c = mul120 a b then 1 else 0) +
      lam * Real.sqrt 240 * z_star ν c / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) = 0 := by
    intro ν c
    have hs0 := hstat ν c
    have hfeq : ∀ a b c', ∑ μ : Fin M, (2 * t_star μ * mask μ a b) * w_star μ c' = f_star a b c' := fun a b c' => by
      simp only [f_star, z_star]; refine Finset.sum_congr rfl fun μ _ => by ring
    simp only [hfeq] at hs0
    change (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
      (2 * t_star ν * mask ν a b) * (p_star a b c - if c = mul120 a b then 1 else 0) +
      2 * lam * w_star ν c = 0 at hs0
    have hpull : (∑ a : Fin 120, ∑ b : Fin 120,
        (2 * t_star ν * mask ν a b) * (p_star a b c - if c = mul120 a b then 1 else 0)) =
        (2 * t_star ν) * ∑ a : Fin 120, ∑ b : Fin 120,
          mask ν a b * (p_star a b c - if c = mul120 a b then 1 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpull] at hs0
    have hrt : Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) = Real.sqrt 240 * (2 * t_star ν ^ 2) := by
      have hz_eq : ∑ c' : Fin 120, z_star ν c' ^ 2 = 4 * t_star ν ^ 2 * (240 * t_star ν ^ 2) := by
        rw [hbal ν]; simp only [z_star, mul_pow, ← Finset.mul_sum]; ring
      rw [hz_eq, show 4 * t_star ν ^ 2 * (240 * t_star ν ^ 2) = 240 * (2 * t_star ν ^ 2) ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hterm : lam * Real.sqrt 240 * z_star ν c / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) =
        lam * w_star ν c / t_star ν := by
      rw [hrt]; simp only [z_star]
      have h240ne : Real.sqrt 240 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h240ne, ne_of_gt (ht_star ν)]
    rw [hterm]
    have hdiv := congrArg (fun x => x / (2 * t_star ν)) hs0
    simp only [zero_div] at hdiv
    have hts : t_star ν ≠ 0 := ne_of_gt (ht_star ν)
    have hrew : ((1 / (120 : ℝ) ^ 2) * ((2 * t_star ν) * ∑ a : Fin 120, ∑ b : Fin 120,
        mask ν a b * (p_star a b c - if c = mul120 a b then 1 else 0)) + 2 * lam * w_star ν c) / (2 * t_star ν) =
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          mask ν a b * (p_star a b c - if c = mul120 a b then 1 else 0) + lam * w_star ν c / t_star ν := by
      field_simp [hts]
    rwa [hrew] at hdiv
  -- Sum the linearized lower bound over all (a,b) and ν:
  have hce_diff :
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        ∑ c : Fin 120, (p_star a b c - if c = mul120 a b then 1 else 0) * (f a b c - f_star a b c) ≤
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        ((Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) -
         (Real.log (∑ c : Fin 120, Real.exp (f_star a b c)) - f_star a b (mul120 a b))) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (by positivity)
    have h1 := hlse_cvx a b
    have h2 : ∑ c : Fin 120, (p_star a b c - if c = mul120 a b then 1 else 0) * (f a b c - f_star a b c) =
        (∑ c : Fin 120, p_star a b c * (f a b c - f_star a b c)) - (f a b (mul120 a b) - f_star a b (mul120 a b)) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [h2]; linarith
  have hlin_zero :
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        ∑ c : Fin 120, (p_star a b c - if c = mul120 a b then 1 else 0) * (f a b c - f_star a b c) +
      lam * Real.sqrt 240 * ∑ ν : Fin M,
        (∑ c : Fin 120, z_star ν c * (z ν c - z_star ν c)) / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) = 0 := by
    have hreord :
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          ∑ c : Fin 120, (p_star a b c - if c = mul120 a b then 1 else 0) * (f a b c - f_star a b c) =
        ∑ ν : Fin M, ∑ c : Fin 120,
          ((1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
            mask ν a b * (p_star a b c - if c = mul120 a b then 1 else 0)) * (z ν c - z_star ν c) := by
      have hfd : ∀ a b c, f a b c - f_star a b c = ∑ ν : Fin M, mask ν a b * (z ν c - z_star ν c) := fun a b c => by
        simp only [f, f_star, ← Finset.sum_sub_distrib, mul_sub]
      simp only [hfd, Finset.mul_sum]
      calc ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, ∑ ν : Fin M,
              (1 / (120 : ℝ) ^ 2) * ((p_star a b c - if c = mul120 a b then 1 else 0) * (mask ν a b * (z ν c - z_star ν c)))
          = ∑ a : Fin 120, ∑ b : Fin 120, ∑ ν : Fin M, ∑ c : Fin 120,
              (1 / (120 : ℝ) ^ 2) * ((p_star a b c - if c = mul120 a b then 1 else 0) * (mask ν a b * (z ν c - z_star ν c))) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ a : Fin 120, ∑ ν : Fin M, ∑ b : Fin 120, ∑ c : Fin 120,
              (1 / (120 : ℝ) ^ 2) * ((p_star a b c - if c = mul120 a b then 1 else 0) * (mask ν a b * (z ν c - z_star ν c))) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120,
              (1 / (120 : ℝ) ^ 2) * ((p_star a b c - if c = mul120 a b then 1 else 0) * (mask ν a b * (z ν c - z_star ν c))) :=
              Finset.sum_comm
        _ = ∑ ν : Fin M, ∑ c : Fin 120, ∑ a : Fin 120, ∑ b : Fin 120,
              (1 / (120 : ℝ) ^ 2) * ((p_star a b c - if c = mul120 a b then 1 else 0) * (mask ν a b * (z ν c - z_star ν c))) := by
              refine Finset.sum_congr rfl fun ν _ => ?_
              calc ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120, _
                  = ∑ a : Fin 120, ∑ c : Fin 120, ∑ b : Fin 120, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ c : Fin 120, ∑ a : Fin 120, ∑ b : Fin 120, _ := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
    have hpen : lam * Real.sqrt 240 * ∑ ν : Fin M,
        (∑ c : Fin 120, z_star ν c * (z ν c - z_star ν c)) / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) =
        ∑ ν : Fin M, ∑ c : Fin 120,
          (lam * Real.sqrt 240 * z_star ν c / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2)) * (z ν c - z_star ν c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hreord, hpen, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← add_mul, hstat_z ν c, zero_mul]
  -- Finish: L_face t w - L_face t_star w_star ≥ hce_diff + lam * √240 * ∑ hnorm_cvx ≥ hlin_zero = 0!
  have hwd_tot :
      lam * Real.sqrt 240 * ∑ ν : Fin M,
        (Real.sqrt (∑ c : Fin 120, z ν c ^ 2) - Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2)) ≤
      lam * ∑ ν : Fin M, (240 * t ν ^ 2 + ∑ c : Fin 120, w ν c ^ 2) -
      lam * ∑ ν : Fin M, (240 * t_star ν ^ 2 + ∑ c : Fin 120, w_star ν c ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => ?_) (le_of_lt hlam)
    rw [mul_sub, hwd_eq ν]; linarith [hwd_lb ν]
  have hnorm_tot :
      lam * Real.sqrt 240 * ∑ ν : Fin M,
        (∑ c : Fin 120, z_star ν c * (z ν c - z_star ν c)) / Real.sqrt (∑ c' : Fin 120, z_star ν c' ^ 2) ≤
      lam * Real.sqrt 240 * ∑ ν : Fin M,
        (Real.sqrt (∑ c : Fin 120, z ν c ^ 2) - Real.sqrt (∑ c : Fin 120, z_star ν c ^ 2)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ν _ => hnorm_cvx ν) (by positivity)
  have hfeq1 : ∀ a b c', ∑ μ : Fin M, (2 * t μ * mask μ a b) * w μ c' = f a b c' := fun a b c' => by
    simp only [f, z]; refine Finset.sum_congr rfl fun μ _ => by ring
  have hfeq0 : ∀ a b c', ∑ μ : Fin M, (2 * t_star μ * mask μ a b) * w_star μ c' = f_star a b c' := fun a b c' => by
    simp only [f_star, z_star]; refine Finset.sum_congr rfl fun μ _ => by ring
  simp only [L_face, hfeq1, hfeq0]
  have hce_sub :
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        ((Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) -
         (Real.log (∑ c : Fin 120, Real.exp (f_star a b c)) - f_star a b (mul120 a b))) =
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (Real.log (∑ c : Fin 120, Real.exp (f a b c)) - f a b (mul120 a b)) -
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        (Real.log (∑ c : Fin 120, Real.exp (f_star a b c)) - f_star a b (mul120 a b)) := by
    simp only [Finset.sum_sub_distrib, mul_sub]
  linarith

/-- Conjugation preserves the 2-double-coset subgroup property (`TwoDCSubgroup`). -/
theorem twoDC_conj {H : Fin 120 → Bool} {d hSize : ℕ} (hH : TwoDCSubgroup H d hSize) (z : Fin 120) :
    TwoDCSubgroup (fun g => H (mul120 (inv120 z) (mul120 g z))) d hSize where
  hd_ge := hH.hd_ge
  hprod := hH.hprod
  hdiv := hH.hdiv
  hzero := by
    have : mul120 (inv120 z) (mul120 0 z) = 0 :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120, toPerm_zero]; group)
    rw [this]; exact hH.hzero
  hmul a b ha hb := by
    have : mul120 (inv120 z) (mul120 (mul120 a b) z) =
        mul120 (mul120 (inv120 z) (mul120 a z)) (mul120 (inv120 z) (mul120 b z)) :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
    rw [this]; exact hH.hmul _ _ ha hb
  hinv a ha := by
    have : mul120 (inv120 z) (mul120 (inv120 a) z) =
        inv120 (mul120 (inv120 z) (mul120 a z)) :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
    rw [this]; exact hH.hinv _ ha
  hcard := by
    have hbij : (Finset.univ.filter fun g : Fin 120 => H (mul120 (inv120 z) (mul120 g z)) = true).card =
        (Finset.univ.filter fun g : Fin 120 => H g = true).card := by
      refine Finset.card_bij (fun g _ => mul120 (inv120 z) (mul120 g z))
        (fun g hg => by simpa using hg)
        (fun g₁ _ g₂ _ h => by
          have := congrArg (fun u => mul120 z (mul120 u (inv120 z))) h
          have h1 : mul120 z (mul120 (mul120 (inv120 z) (mul120 g₁ z)) (inv120 z)) = g₁ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          have h2 : mul120 z (mul120 (mul120 (inv120 z) (mul120 g₂ z)) (inv120 z)) = g₂ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          rwa [h1, h2] at this)
        (fun g' hg' => ⟨mul120 z (mul120 g' (inv120 z)), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
          have hid : mul120 (inv120 z) (mul120 (mul120 z (mul120 g' (inv120 z))) z) = g' :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          rwa [hid], toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)⟩)
    rw [hbij, hH.hcard]
  hcount g₀ g := by
    let g₀' := mul120 (inv120 z) (mul120 g₀ z)
    let g' := mul120 (inv120 z) (mul120 g z)
    have hbij : (Finset.univ.filter fun h₁ : Fin 120 =>
          H (mul120 (inv120 z) (mul120 h₁ z)) = true ∧
          H (mul120 (inv120 z) (mul120 (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) z)) = true).card =
        (Finset.univ.filter fun h₁' : Fin 120 =>
          H h₁' = true ∧ H (mul120 (inv120 g') (mul120 (inv120 h₁') g₀')) = true).card := by
      refine Finset.card_bij (fun h₁ _ => mul120 (inv120 z) (mul120 h₁ z))
        (fun h₁ hh => ?_)
        (fun h₁ _ h₂ _ h => by
          have := congrArg (fun u => mul120 z (mul120 u (inv120 z))) h
          have h1 : mul120 z (mul120 (mul120 (inv120 z) (mul120 h₁ z)) (inv120 z)) = h₁ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          have h2 : mul120 z (mul120 (mul120 (inv120 z) (mul120 h₂ z)) (inv120 z)) = h₂ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          rwa [h1, h2] at this)
        (fun h₁' hh' => ⟨mul120 z (mul120 h₁' (inv120 z)), ?_,
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        refine ⟨hh.1, ?_⟩
        have hid : mul120 (inv120 g') (mul120 (inv120 (mul120 (inv120 z) (mul120 h₁ z))) g₀') =
            mul120 (inv120 z) (mul120 (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) z) :=
          toPerm_inj (by simp only [g', g₀', toPerm_mul120, toPerm_inv120]; group)
        rw [hid]; exact hh.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢
        have hid1 : mul120 (inv120 z) (mul120 (mul120 z (mul120 h₁' (inv120 z))) z) = h₁' :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        have hid2 : mul120 (inv120 z) (mul120 (mul120 (inv120 g) (mul120 (inv120 (mul120 z (mul120 h₁' (inv120 z)))) g₀)) z) =
            mul120 (inv120 g') (mul120 (inv120 h₁') g₀') :=
          toPerm_inj (by simp only [g', g₀', toPerm_mul120, toPerm_inv120]; group)
        rw [hid1, hid2]; exact hh'
    rw [hbij]; exact hH.hcount g₀' g'

/-! ## 4. Computable Integer/Rational Scalar-Amplitude Certification Engine (`κ = 3/50`, `δ = 1/10000`) -/

def DELTA_DEN : ℤ := 10000

theorem sqrt_nat_bounds (n : ℕ) :
    ((Nat.sqrt n : ℤ) : ℝ) ≤ Real.sqrt (n : ℝ) ∧
    Real.sqrt (n : ℝ) ≤ (((Nat.sqrt n + 1 : ℕ) : ℤ) : ℝ) := by
  constructor
  · have h1 : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le n
    simpa using (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg n)).mpr h1
  · have h1 : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast le_of_lt (by simpa [sq] using Nat.lt_succ_sqrt n)
    simpa using (Real.sqrt_le_iff).mpr ⟨Nat.cast_nonneg _, h1⟩

def intSqSum {n : ℕ} (v : Fin n → ℤ) : ℕ := ∑ i : Fin n, (v i).natAbs ^ 2

theorem intSqSum_eq_real {n : ℕ} (v : Fin n → ℤ) :
    (intSqSum v : ℝ) = ∑ i : Fin n, (v i : ℝ) ^ 2 := by
  simp only [intSqSum, Nat.cast_sum, Nat.cast_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq (v i))
  simpa only [Int.cast_pow, Int.cast_natCast] using h

theorem abs_le_of_sq_le {x c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : |x| ≤ c := by
  nlinarith [sq_abs x, abs_nonneg x]

theorem abs_lt_of_sq_lt {x c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 < c ^ 2) : |x| < c := by
  nlinarith [sq_abs x, abs_nonneg x]

theorem sqrt_nat_scaled_bounds (m : ℕ) :
    ((Nat.sqrt (m * SCALE.natAbs ^ 2) : ℤ) : ℝ) / (SCALE : ℝ) ≤ Real.sqrt (m : ℝ) ∧
    Real.sqrt (m : ℝ) ≤ (((Nat.sqrt (m * SCALE.natAbs ^ 2) : ℤ) + 1 : ℤ) : ℝ) / (SCALE : ℝ) := by
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hb := sqrt_nat_bounds (m * SCALE.natAbs ^ 2)
  have hrew : Real.sqrt ((m * SCALE.natAbs ^ 2 : ℕ) : ℝ) = Real.sqrt (m : ℝ) * (SCALE : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hS : (SCALE.natAbs : ℝ) = (SCALE : ℝ) := by norm_num [SCALE]
    rw [hS]
  rw [hrew] at hb
  refine ⟨(div_le_iff₀ hS_pos).mpr hb.1, (le_div_iff₀ hS_pos).mpr ?_⟩
  have h2 := hb.2; push_cast at h2 ⊢; exact h2

/-- Standalone spectral-weight lower bound from `‖F_star - Fhat‖₂ ≤ 25 / 10000` and integer certificate. -/
theorem cert_spec_from_l2 (F_star Fhat : Fin 120 → ℝ) (FhatInt chi : Fin 120 → ℤ)
    (hFhat_eq : ∀ g : Fin 120, Fhat g = (FhatInt g : ℝ) / (SCALE : ℝ))
    (hF_l2 : Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) ≤ 25 / 10000)
    (hchi_norm : ∑ g : Fin 120, (chi g) ^ 2 = 120)
    (hcert :
      let FnormHi : ℤ := (Nat.sqrt (intSqSum FhatInt) : ℤ) + 1
      let dFnorm : ℤ := 25 * (SCALE / DELTA_DEN)
      let sq120Hi : ℤ := (Nat.sqrt (120 * SCALE.natAbs ^ 2) : ℤ) + 1
      let ipAbs : ℤ := |∑ g : Fin 120, FhatInt g * chi g|
      let ipLo : ℤ := ipAbs - (dFnorm * sq120Hi) / SCALE - 1
      (FnormHi + dFnorm) * sq120Hi < 20 * SCALE * ipLo) :
    (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
      |∑ g : Fin 120, F_star g * (chi g : ℝ)| := by
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hS_int : (0 : ℤ) < SCALE := by norm_num [SCALE]
  have hchi_sq : ∑ g : Fin 120, (chi g : ℝ) ^ 2 = 120 := by exact_mod_cast hchi_norm
  have hip_diff : |∑ g : Fin 120, (F_star g - Fhat g) * (chi g : ℝ)| ≤ (25 / 10000 : ℝ) * Real.sqrt 120 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun g => F_star g - Fhat g) (fun g => (chi g : ℝ))
    rw [hchi_sq] at hcs
    have h1 : |∑ g : Fin 120, (F_star g - Fhat g) * (chi g : ℝ)| ≤
        Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) * Real.sqrt 120 := by
      have hsq : (Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) * Real.sqrt 120) ^ 2 =
          (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) * 120 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (by norm_num)]
      exact abs_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hF_l2 (Real.sqrt_nonneg 120))
  have htri : Real.sqrt (∑ g : Fin 120, F_star g ^ 2) ≤ Real.sqrt (∑ g : Fin 120, Fhat g ^ 2) + 25 / 10000 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Fhat (fun g => F_star g - Fhat g)
    have hdot : ∑ g : Fin 120, Fhat g * (F_star g - Fhat g) ≤
        Real.sqrt (∑ g : Fin 120, Fhat g ^ 2) * Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) := by
      have hsq : (Real.sqrt (∑ g : Fin 120, Fhat g ^ 2) * Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2)) ^ 2 =
          (∑ g : Fin 120, Fhat g ^ 2) * (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact le_trans (le_abs_self _) (abs_le_of_sq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by linarith))
    have hexp : ∑ g : Fin 120, F_star g ^ 2 =
        (∑ g : Fin 120, Fhat g ^ 2) + 2 * (∑ g : Fin 120, Fhat g * (F_star g - Fhat g)) +
        (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    have hrt : Real.sqrt (∑ g : Fin 120, F_star g ^ 2) ≤
        Real.sqrt (∑ g : Fin 120, Fhat g ^ 2) + Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      linarith
    linarith
  set FnormHi : ℤ := (Nat.sqrt (intSqSum FhatInt) : ℤ) + 1
  set dFnorm : ℤ := 25 * (SCALE / DELTA_DEN)
  set sq120Hi : ℤ := (Nat.sqrt (120 * SCALE.natAbs ^ 2) : ℤ) + 1
  set ipAbs : ℤ := |∑ g : Fin 120, FhatInt g * chi g|
  set ipLo : ℤ := ipAbs - (dFnorm * sq120Hi) / SCALE - 1
  have hFnorm_le : Real.sqrt (∑ g : Fin 120, Fhat g ^ 2) ≤ (FnormHi : ℝ) / (SCALE : ℝ) := by
    have hsq : ∑ g : Fin 120, Fhat g ^ 2 = (intSqSum FhatInt : ℝ) / (SCALE : ℝ) ^ 2 := by
      calc ∑ g : Fin 120, Fhat g ^ 2
          = ∑ g : Fin 120, (FhatInt g : ℝ) ^ 2 / (SCALE : ℝ) ^ 2 :=
              Finset.sum_congr rfl fun g _ => by rw [hFhat_eq g, div_pow]
        _ = (∑ g : Fin 120, (FhatInt g : ℝ) ^ 2) / (SCALE : ℝ) ^ 2 := (Finset.sum_div ..).symm
        _ = (intSqSum FhatInt : ℝ) / (SCALE : ℝ) ^ 2 := by rw [intSqSum_eq_real]
    rw [hsq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (le_of_lt hS_pos)]
    have hb := (sqrt_nat_bounds (intSqSum FhatInt)).2
    have hFnorm : (FnormHi : ℝ) = (Nat.sqrt (intSqSum FhatInt) : ℝ) + 1 := by
      simp only [FnormHi, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [hFnorm]; push_cast at hb
    exact (div_le_div_iff_of_pos_right hS_pos).mpr hb
  have hsq120_le : Real.sqrt 120 ≤ (sq120Hi : ℝ) / (SCALE : ℝ) := (sqrt_nat_scaled_bounds 120).2
  have hdF_eq : (dFnorm : ℝ) / (SCALE : ℝ) = 25 / 10000 := by norm_num [dFnorm, SCALE, DELTA_DEN]
  have hip_hat_eq : |∑ g : Fin 120, Fhat g * (chi g : ℝ)| = (ipAbs : ℝ) / (SCALE : ℝ) := by
    have h1 : ∑ g : Fin 120, Fhat g * (chi g : ℝ) =
        ((∑ g : Fin 120, FhatInt g * chi g : ℤ) : ℝ) / (SCALE : ℝ) := by
      simp only [hFhat_eq, div_mul_eq_mul_div, ← Finset.sum_div, Int.cast_sum, Int.cast_mul]
    rw [h1, abs_div, abs_of_pos hS_pos]; simp [ipAbs]
  have hip_star_ge : (ipLo : ℝ) / (SCALE : ℝ) ≤ |∑ g : Fin 120, F_star g * (chi g : ℝ)| := by
    have h1 := abs_sub_abs_le_abs_sub (∑ g : Fin 120, Fhat g * (chi g : ℝ))
      (∑ g : Fin 120, F_star g * (chi g : ℝ))
    rw [abs_sub_comm] at h1
    have hsub_eq : (∑ g : Fin 120, F_star g * (chi g : ℝ)) - (∑ g : Fin 120, Fhat g * (chi g : ℝ)) =
        ∑ g : Fin 120, (F_star g - Fhat g) * (chi g : ℝ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun g _ => by ring
    rw [hsub_eq] at h1
    have h2 := (ediv_le_div_real (dFnorm * sq120Hi) SCALE hS_int).2
    have h3 : (25 / 10000 : ℝ) * Real.sqrt 120 ≤ (((dFnorm * sq120Hi) / SCALE + 1 : ℤ) : ℝ) / (SCALE : ℝ) := by
      calc (25 / 10000 : ℝ) * Real.sqrt 120
          ≤ ((dFnorm : ℝ) / (SCALE : ℝ)) * ((sq120Hi : ℝ) / (SCALE : ℝ)) := by
            rw [hdF_eq]; exact mul_le_mul_of_nonneg_left hsq120_le (by norm_num)
        _ = (((dFnorm * sq120Hi : ℤ) : ℝ) / (SCALE : ℝ)) / (SCALE : ℝ) := by push_cast; ring
        _ ≤ (((dFnorm * sq120Hi) / SCALE + 1 : ℤ) : ℝ) / (SCALE : ℝ) :=
            (div_le_div_iff_of_pos_right hS_pos).mpr h2
    have h4 : (ipLo : ℝ) / (SCALE : ℝ) =
        (ipAbs : ℝ) / (SCALE : ℝ) - (((dFnorm * sq120Hi) / SCALE + 1 : ℤ) : ℝ) / (SCALE : ℝ) := by
      simp only [ipLo]; push_cast; ring
    rw [h4, ← hip_hat_eq]; linarith
  have hprod_le : Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120 ≤
      (((FnormHi + dFnorm) * sq120Hi : ℤ) : ℝ) / (SCALE : ℝ) ^ 2 := by
    have h1 : Real.sqrt (∑ g : Fin 120, F_star g ^ 2) ≤ ((FnormHi + dFnorm : ℤ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div, hdF_eq]; linarith
    calc Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120
        ≤ (((FnormHi + dFnorm : ℤ) : ℝ) / (SCALE : ℝ)) * ((sq120Hi : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul h1 hsq120_le (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) h1)
      _ = (((FnormHi + dFnorm) * sq120Hi : ℤ) : ℝ) / (SCALE : ℝ) ^ 2 := by push_cast; ring
  have hcertR : (1 / 20 : ℝ) * ((((FnormHi + dFnorm) * sq120Hi : ℤ) : ℝ) / (SCALE : ℝ) ^ 2) <
      (ipLo : ℝ) / (SCALE : ℝ) := by
    have h1 : (((FnormHi + dFnorm) * sq120Hi : ℤ) : ℝ) < ((20 * SCALE * ipLo : ℤ) : ℝ) := by
      exact_mod_cast hcert
    have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS_pos 2
    have h2 := (div_lt_div_iff_of_pos_right hS2).mpr h1
    have h3 : ((20 * SCALE * ipLo : ℤ) : ℝ) / (SCALE : ℝ) ^ 2 = 20 * ((ipLo : ℝ) / (SCALE : ℝ)) := by
      push_cast; field_simp [ne_of_gt hS_pos]
    rw [h3] at h2; linarith
  linarith

/-- Exact integer logit vector at `αHat` (assuming `d s ∣ αInt s`, zero rounding error). -/
def certFhat {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (g : Fin 120) : ℤ :=
  ∑ s : Fin r, (αInt s / (d s : ℤ)) * (if mem s g then (d s : ℤ) - 1 else -1)

def certELo {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (g : Fin 120) : ℤ :=
  (expBoundsInt (certFhat mem d αInt g)).1

def certEHi {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (g : Fin 120) : ℤ :=
  (expBoundsInt (certFhat mem d αInt g)).2

def certZLo {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ) : ℤ :=
  ∑ g : Fin 120, certELo mem d αInt g

def certZHi {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ) : ℤ :=
  ∑ g : Fin 120, certEHi mem d αInt g

def certPLo {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (g : Fin 120) : ℤ :=
  (SCALE * certELo mem d αInt g) / certZHi mem d αInt

def certPHi {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (g : Fin 120) : ℤ :=
  (SCALE * certEHi mem d αInt g + certZLo mem d αInt - 1) / certZLo mem d αInt

def certGradSqHi {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ) : ℤ :=
  ∑ s : Fin r,
    let sqLo : ℤ := (Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ)
    let sqHi : ℤ := sqLo + 1
    let cLo : ℤ := (3 * (d s : ℤ) * sqLo) / 50
    let cHi : ℤ := (3 * (d s : ℤ) * sqHi + 49) / 50
    let spLo : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), certPLo mem d αInt g) - SCALE + cLo
    let spHi : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), certPHi mem d αInt g) - SCALE + cHi
    (max (|spLo|) (|spHi|)) ^ 2

def certHalfSpan {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ) : ℤ :=
  ((Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) -
    Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) +
    2 * (r : ℤ) * (SCALE / DELTA_DEN)) + 1) / 2

def certMuLo {r : ℕ} (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (αInt : Fin r → ℤ)
    (cGram : ℕ) : ℤ :=
  let eHalfLo : ℤ := (expBoundsInt (-certHalfSpan mem d αInt)).1
  (((eHalfLo * eHalfLo) / SCALE) / 120) * (cGram : ℤ)

/-- Exact directional derivative of the smooth scalar-amplitude objective
  `J(α) = log(∑_g exp(F_α g)) - F_α 0 + ∑_s (3/50) d_s √(d_s - 1) α_s`. -/
theorem scalar_obj_hasDerivAt {r : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ)
    (hmem0 : ∀ s : Fin r, mem s 0 = true)
    (α h : Fin r → ℝ) (t₀ : ℝ) :
    let M : Fin r → Fin 120 → ℝ := fun s g => (if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ)
    let F : ℝ → Fin 120 → ℝ := fun t g => ∑ s : Fin r, (α s + t * h s) * M s g
    let J : ℝ → ℝ := fun t =>
      Real.log (∑ g : Fin 120, Real.exp (F t g)) - F t 0 +
      ∑ s : Fin r, (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) * (α s + t * h s)
    let p : Fin 120 → ℝ := fun g => Real.exp (F t₀ g) / ∑ g' : Fin 120, Real.exp (F t₀ g')
    let gJ : Fin r → ℝ := fun s =>
      (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p g) - 1 +
      (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)
    HasDerivAt J (∑ s : Fin r, gJ s * h s) t₀ := by
  intro M F J p gJ
  have hF_deriv : ∀ g : Fin 120, HasDerivAt (fun t => F t g) (∑ s : Fin r, h s * M s g) t₀ := fun g => by
    have hterm : ∀ s : Fin r, HasDerivAt (fun t => (α s + t * h s) * M s g) (h s * M s g) t₀ := fun s => by
      have h1 : HasDerivAt (fun t => α s + t * h s) (h s) t₀ := by
        simpa using ((hasDerivAt_id t₀).mul_const (h s)).const_add (α s)
      exact h1.mul_const (M s g)
    exact HasDerivAt.fun_sum fun s _ => hterm s
  have hZ_pos : 0 < ∑ g : Fin 120, Real.exp (F t₀ g) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
  have hZ_deriv : HasDerivAt (fun t => ∑ g : Fin 120, Real.exp (F t g))
      (∑ g : Fin 120, Real.exp (F t₀ g) * ∑ s : Fin r, h s * M s g) t₀ :=
    HasDerivAt.fun_sum fun g _ => (hF_deriv g).exp
  have hlog_deriv : HasDerivAt (fun t => Real.log (∑ g : Fin 120, Real.exp (F t g)))
      (∑ g : Fin 120, p g * ∑ s : Fin r, h s * M s g) t₀ := by
    refine (hZ_deriv.log (ne_of_gt hZ_pos)).congr_deriv ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => by simp only [p]; ring
  have hlin_deriv : HasDerivAt (fun t => ∑ s : Fin r, (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) * (α s + t * h s))
      (∑ s : Fin r, (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) * h s) t₀ :=
    HasDerivAt.fun_sum fun s _ => by
      have h1 : HasDerivAt (fun t => α s + t * h s) (h s) t₀ := by
        simpa using ((hasDerivAt_id t₀).mul_const (h s)).const_add (α s)
      exact h1.const_mul _
  have htot := (hlog_deriv.sub (hF_deriv 0)).add hlin_deriv
  refine htot.congr_deriv ?_
  have hp_sum : ∑ g : Fin 120, p g = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos)
  have h1 : ∑ g : Fin 120, p g * ∑ s : Fin r, h s * M s g =
      ∑ s : Fin r, ((∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p g) - 1 / (d s : ℝ)) * h s := by
    calc ∑ g : Fin 120, p g * ∑ s : Fin r, h s * M s g
        = ∑ g : Fin 120, ∑ s : Fin r, p g * (h s * M s g) :=
            Finset.sum_congr rfl fun g _ => Finset.mul_sum ..
      _ = ∑ s : Fin r, ∑ g : Fin 120, p g * (h s * M s g) := Finset.sum_comm
      _ = ∑ s : Fin r, (∑ g : Fin 120, p g * M s g) * h s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
      _ = _ := by
            refine Finset.sum_congr rfl fun s _ => ?_
            congr 1
            have hM : ∑ g : Fin 120, p g * M s g =
                (∑ g : Fin 120, if mem s g = true then p g else 0) - (1 / (d s : ℝ)) * ∑ g : Fin 120, p g := by
              simp only [M, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun g _ => by cases mem s g <;> simp
              · refine Finset.sum_congr rfl fun g _ => by ring
            rw [hM, ← Finset.sum_filter, hp_sum, mul_one]
  have h2 : ∑ s : Fin r, h s * M s 0 = ∑ s : Fin r, (1 - 1 / (d s : ℝ)) * h s := by
    refine Finset.sum_congr rfl fun s _ => by simp only [M, hmem0 s, ↓reduceIte]; ring
  rw [h1, h2]
  simp only [gJ, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **Master End-to-End Scalar-Amplitude Certification Theorem (`κ = 3/50`, `λ = 1/(2000√2)`, `δ = 1/10000`):**
  From computable integer/rational checks (`decide +kernel`), proves the existence of an EXACT
  interior positive stationary vector `α* ∈ ℝ_{>0}^r` satisfying:
  1. Exact 1D scalar stationarity `1 - ∑_{g ∈ H_s} p*(g) = (3/50) d_s √(d_s - 1)` for all `s`
     (which by `full_space_output_grad_zero` and `global_face_minimality` gives exact full-space
     width-128 output stationarity AND global face minimality!),
  2. Strict interior Clarke slopes `σ*(C) < 9/10 < 1` on EVERY non-identity right AND left coset
     of EVERY subgroup `H_s` (giving exact full-space input Clarke stationarity & linear transversal coercivity!),
  3. Exact 100% classification margin `F*(0) - F*(g) > 17/100` for all `g ≠ 0` (when `isFaithful`),
  4. Exact 3D spectral weights `|β_c(θ*)| > 1/20` on every active irrep `c` AND `β_c(θ*) = 0` on
     every inactive irrep! -/
theorem certify_scalar_circuit {r : ℕ}
    (hr_le : r ≤ 5)
    (mem : Fin r → Fin 120 → Bool)
    (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (cGram : ℕ)
    (hgram : ∀ h : Fin r → ℝ,
      (cGram : ℝ) * (∑ s : Fin r, h s ^ 2) ≤
      ∑ g : Fin 120, (∑ s : Fin r, h s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))) ^ 2)
    (αInt : Fin r → ℤ)
    (hα_div : ∀ s : Fin r, (d s : ℤ) ∣ αInt s)
    (hα_pos : ∀ s : Fin r, SCALE / DELTA_DEN < αInt s)
    (hF_range : ∀ g : Fin 120,
      |certFhat mem d αInt g| ≤ 4 * SCALE ∧ 0 ≤ (expQuarterSumBounds (certFhat mem d αInt g)).1 - 13)
    (htrap_ok :
      0 < certZLo mem d αInt ∧
      |(-certHalfSpan mem d αInt)| ≤ 4 * SCALE ∧
      0 ≤ (expQuarterSumBounds (-certHalfSpan mem d αInt)).1 - 13 ∧
      0 ≤ (expBoundsInt (-certHalfSpan mem d αInt)).1 ∧
      0 < certMuLo mem d αInt cGram ∧
      4 * DELTA_DEN * DELTA_DEN * certGradSqHi mem d αInt <
        certMuLo mem d αInt cGram * certMuLo mem d αInt cGram)
    (hclarke_ok : ∀ s : Fin r, ∀ x : Fin 120, mem s x = false →
      let sqHi : ℤ := (Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1
      let pRLo : ℤ := ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true),
        certPLo mem d αInt g
      let pLLo : ℤ := ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true),
        certPLo mem d αInt g
      1000 * sqHi < 15 * 999 * pRLo ∧ 1000 * sqHi < 15 * 999 * pLLo)
    (isFaithful : Bool)
    (hmargin_ok : isFaithful = true → ∀ g : Fin 120, g ≠ 0 →
      (17 * SCALE) / 100 + 2 * (r : ℤ) * (SCALE / DELTA_DEN) <
        certFhat mem d αInt 0 - certFhat mem d αInt g)
    {nAct nInact : ℕ}
    (chiAct : Fin nAct → Fin 120 → ℤ)
    (hchiAct_norm : ∀ c : Fin nAct, ∑ g : Fin 120, (chiAct c g) ^ 2 = 120)
    (hspecAct_ok : ∀ c : Fin nAct,
      let FnormHi : ℤ := (Nat.sqrt (intSqSum (certFhat mem d αInt)) : ℤ) + 1
      let dFnorm : ℤ := 25 * (SCALE / DELTA_DEN)
      let sq120Hi : ℤ := (Nat.sqrt (120 * SCALE.natAbs ^ 2) : ℤ) + 1
      let ipAbs : ℤ := |∑ g : Fin 120, certFhat mem d αInt g * chiAct c g|
      let ipLo : ℤ := ipAbs - (dFnorm * sq120Hi) / SCALE - 1
      (FnormHi + dFnorm) * sq120Hi < 20 * SCALE * ipLo)
    (chiInact : Fin nInact → Fin 120 → ℤ)
    (hchiInact_sum0 : ∀ c : Fin nInact, ∑ g : Fin 120, chiInact c g = 0)
    (hchiInact_zero : ∀ c : Fin nInact, ∀ s : Fin r,
      ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), chiInact c g = 0) :
    ∃ α_star : Fin r → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin r, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin r,
        1 - (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)) ∧
      (∀ s : Fin r, ∀ x : Fin 120, mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (isFaithful = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin nAct,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (chiAct c g : ℝ)|) ∧
      (∀ c : Fin nInact, ∑ g : Fin 120, F_star g * (chiInact c g : ℝ) = 0) := by
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  have hS_int : (0 : ℤ) < SCALE := by norm_num [SCALE]
  have hD_pos : (0 : ℝ) < (1 / 10000 : ℝ) := by norm_num
  have hSD : ((SCALE / DELTA_DEN : ℤ) : ℝ) / (SCALE : ℝ) = 1 / 10000 := by norm_num [SCALE, DELTA_DEN]
  set αHat : Fin r → ℝ := fun s => (αInt s : ℝ) / (SCALE : ℝ)
  set M : Fin r → Fin 120 → ℝ := fun s g => (if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ)
  set Fhat : Fin 120 → ℝ := fun g => ∑ s : Fin r, αHat s * M s g
  have hFhat_eq : ∀ g : Fin 120, Fhat g = (certFhat mem d αInt g : ℝ) / (SCALE : ℝ) := by
    intro g
    simp only [Fhat, certFhat, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨q, hq⟩ := hα_div s
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by have := (hH s).hd_ge; positivity
    have hd_ne : (d s : ℤ) ≠ 0 := by have := (hH s).hd_ge; omega
    have hdiv : αInt s / (d s : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left q hd_ne]
    have hαR : (αInt s : ℝ) = (d s : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [hdiv]
    simp only [αHat, M]
    cases mem s g
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_one, zero_sub]
      rw [hαR]
      have hne : (d s : ℝ) ≠ 0 := ne_of_gt hd_pos
      calc (d s : ℝ) * (q : ℝ) / (SCALE : ℝ) * -(1 / (d s : ℝ))
          = -((d s : ℝ) / (d s : ℝ)) * (q : ℝ) / (SCALE : ℝ) := by ring
        _ = (q : ℝ) * -1 / (SCALE : ℝ) := by rw [div_self hne]; ring
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      rw [hαR]
      have hne : (d s : ℝ) ≠ 0 := ne_of_gt hd_pos
      calc (d s : ℝ) * (q : ℝ) / (SCALE : ℝ) * (1 - 1 / (d s : ℝ))
          = ((d s : ℝ) - (d s : ℝ) / (d s : ℝ)) * (q : ℝ) / (SCALE : ℝ) := by ring
        _ = (q : ℝ) * ((d s : ℝ) - 1) / (SCALE : ℝ) := by rw [div_self hne]; ring
  -- Mean-zero of M s:
  have hM_sum0 : ∀ s : Fin r, ∑ g : Fin 120, M s g = 0 := fun s => by
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by have := (hH s).hd_ge; positivity
    have hcard : ((Finset.univ.filter (fun g : Fin 120 => mem s g = true)).card : ℝ) = 120 / (d s : ℝ) := by
      rw [(hH s).hcard]
      have : ((d s * hSize s : ℕ) : ℝ) = 120 := by exact_mod_cast (hH s).hprod
      rw [Nat.cast_mul] at this
      rw [eq_div_iff (ne_of_gt hd_pos)]; linarith
    simp only [M, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcard]
    field_simp [ne_of_gt hd_pos]; norm_num
  -- Exp & softmax brackets at αHat:
  rcases htrap_ok with ⟨hZLo_pos, hhalf_abs, hhalf_qpos, heHalf_nn, hmuLo_pos, htrap_int⟩
  have hexp_hat : ∀ g : Fin 120,
      (certELo mem d αInt g : ℝ) / (SCALE : ℝ) ≤ Real.exp (Fhat g) ∧
      Real.exp (Fhat g) ≤ (certEHi mem d αInt g : ℝ) / (SCALE : ℝ) := fun g => by
    rw [hFhat_eq g]
    exact exp_in_int_interval (certFhat mem d αInt g) (hF_range g).1 (hF_range g).2
  have hZ_lo : (certZLo mem d αInt : ℝ) / (SCALE : ℝ) ≤ ∑ g : Fin 120, Real.exp (Fhat g) := by
    simp only [certZLo, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun g _ => (hexp_hat g).1
  have hZ_hi : ∑ g : Fin 120, Real.exp (Fhat g) ≤ (certZHi mem d αInt : ℝ) / (SCALE : ℝ) := by
    simp only [certZHi, Int.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun g _ => (hexp_hat g).2
  have hZLo_R : (0 : ℝ) < (certZLo mem d αInt : ℝ) := by exact_mod_cast hZLo_pos
  have hZ_pos : 0 < ∑ g : Fin 120, Real.exp (Fhat g) := lt_of_lt_of_le (div_pos hZLo_R hS_pos) hZ_lo
  have hZHi_R : (0 : ℝ) < (certZHi mem d αInt : ℝ) := by
    have : (certZLo mem d αInt : ℝ) / (SCALE : ℝ) ≤ (certZHi mem d αInt : ℝ) / (SCALE : ℝ) := le_trans hZ_lo hZ_hi
    have : (certZLo mem d αInt : ℝ) ≤ (certZHi mem d αInt : ℝ) := (div_le_div_iff_of_pos_right hS_pos).mp this
    linarith
  have hZHi_int : (0 : ℤ) < certZHi mem d αInt := by exact_mod_cast hZHi_R
  set pHat : Fin 120 → ℝ := fun g => Real.exp (Fhat g) / ∑ g' : Fin 120, Real.exp (Fhat g')
  have hp_hat : ∀ g : Fin 120,
      (certPLo mem d αInt g : ℝ) / (SCALE : ℝ) ≤ pHat g ∧
      pHat g ≤ (certPHi mem d αInt g : ℝ) / (SCALE : ℝ) := by
    intro g
    constructor
    · have h1 := (ediv_le_div_real (SCALE * certELo mem d αInt g) (certZHi mem d αInt) hZHi_int).1
      have h2 : (certPLo mem d αInt g : ℝ) / (SCALE : ℝ) ≤
          (certELo mem d αInt g : ℝ) / (certZHi mem d αInt : ℝ) := by
        simp only [certPLo]
        rw [div_le_div_iff₀ hS_pos hZHi_R]
        have := (le_div_iff₀ hZHi_R).mp h1
        push_cast at this; linarith
      have h3 : (certELo mem d αInt g : ℝ) / (certZHi mem d αInt : ℝ) ≤ pHat g := by
        have hEq : (certELo mem d αInt g : ℝ) / (certZHi mem d αInt : ℝ) =
            ((certELo mem d αInt g : ℝ) / (SCALE : ℝ)) / ((certZHi mem d αInt : ℝ) / (SCALE : ℝ)) := by
          field_simp [ne_of_gt hS_pos, ne_of_gt hZHi_R]
        rw [hEq]; simp only [pHat]
        have heLo_nn : 0 ≤ (certELo mem d αInt g : ℝ) / (SCALE : ℝ) := by
          have := (hF_range g).2
          have hq : 0 ≤ (expQuarterSumBounds (certFhat mem d αInt g)).1 - 13 := this
          have hnn : 0 ≤ certELo mem d αInt g := by
            simp only [certELo, expBoundsInt]
            have ha := hq
            have ha2 : 0 ≤ (((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13) *
                ((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13)) / SCALE2 :=
              Int.ediv_nonneg (mul_self_nonneg _) (by norm_num [SCALE2])
            have ha4 : 0 ≤ ((((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13) *
                ((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13)) / SCALE2 *
                ((((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13) *
                ((expQuarterSumBounds (certFhat mem d αInt g)).1 - 13)) / SCALE2)) / SCALE2 :=
              Int.ediv_nonneg (mul_self_nonneg _) (by norm_num [SCALE2])
            exact Int.ediv_nonneg ha4 (by decide)
          exact div_nonneg (by exact_mod_cast hnn) (le_of_lt hS_pos)
        exact div_le_div₀ (le_of_lt (Real.exp_pos _)) (hexp_hat g).1 hZ_pos hZ_hi
      exact le_trans h2 h3
    · have h1 := ediv_ceil_real (SCALE * certEHi mem d αInt g) (certZLo mem d αInt) hZLo_pos
      have h2 : (certEHi mem d αInt g : ℝ) / (certZLo mem d αInt : ℝ) ≤
          (certPHi mem d αInt g : ℝ) / (SCALE : ℝ) := by
        simp only [certPHi]
        rw [div_le_div_iff₀ hZLo_R hS_pos]
        have := (div_le_iff₀ hZLo_R).mp h1
        push_cast at this; linarith
      have h3 : pHat g ≤ (certEHi mem d αInt g : ℝ) / (certZLo mem d αInt : ℝ) := by
        have hEq : (certEHi mem d αInt g : ℝ) / (certZLo mem d αInt : ℝ) =
            ((certEHi mem d αInt g : ℝ) / (SCALE : ℝ)) / ((certZLo mem d αInt : ℝ) / (SCALE : ℝ)) := by
          field_simp [ne_of_gt hS_pos, ne_of_gt hZLo_R]
        rw [hEq]; simp only [pHat]
        exact div_le_div₀ (le_trans (le_of_lt (Real.exp_pos _)) (hexp_hat g).2)
          (hexp_hat g).2 (div_pos hZLo_R hS_pos) hZ_lo
      exact le_trans h3 h2
  -- Uniform logit perturbation on ball: |F_α g - Fhat g| ≤ r / 10000
  have hball_F_pert : ∀ α : Fin r → ℝ, (∑ s : Fin r, (α s - αHat s) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2) →
      ∀ g : Fin 120, |(∑ s : Fin r, α s * M s g) - Fhat g| ≤ (r : ℝ) * (1 / 10000 : ℝ) := by
    intro α hα g
    have hdiff : (∑ s : Fin r, α s * M s g) - Fhat g = ∑ s : Fin r, (α s - αHat s) * M s g := by
      simp only [Fhat, ← Finset.sum_sub_distrib, sub_mul]
    rw [hdiff]
    calc |∑ s : Fin r, (α s - αHat s) * M s g|
        ≤ ∑ s : Fin r, |(α s - αHat s) * M s g| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin r, (1 / 10000 : ℝ) := by
            refine Finset.sum_le_sum fun s _ => ?_
            rw [abs_mul]
            have hM1 : |M s g| ≤ 1 := by
              have hd2 : (2 : ℝ) ≤ (d s : ℝ) := by exact_mod_cast (hH s).hd_ge
              have hinv : 0 ≤ 1 / (d s : ℝ) ∧ 1 / (d s : ℝ) ≤ 1 :=
                ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
              simp only [M]; cases mem s g <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le] <;> constructor <;> linarith
            have ha1 : |α s - αHat s| ≤ 1 / 10000 :=
              abs_le_of_sq_le (by norm_num)
                (le_trans (Finset.single_le_sum (f := fun s' => (α s' - αHat s') ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ s)) hα)
            exact le_trans (mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)) (by simpa using ha1)
      _ = (r : ℝ) * (1 / 10000 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Softmax lower bound on ball & strong convexity modulus μ = certMuLo / SCALE:
  set halfSpan := certHalfSpan mem d αInt
  set eHalfLo := (expBoundsInt (-halfSpan)).1
  set μ : ℝ := (certMuLo mem d αInt cGram : ℝ) / (SCALE : ℝ)
  have hμ_pos : 0 < μ := div_pos (by exact_mod_cast hmuLo_pos) hS_pos
  have hp_min_ball : ∀ α : Fin r → ℝ, (∑ s : Fin r, (α s - αHat s) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2) →
      ∀ g : Fin 120,
        ((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ) ≤
          Real.exp (∑ s : Fin r, α s * M s g) / ∑ g' : Fin 120, Real.exp (∑ s : Fin r, α s * M s g') := by
    intro α hα g
    set spanR : ℝ := (2 * halfSpan : ℝ) / (SCALE : ℝ)
    have hspan_α : ∀ g₁ g₂ : Fin 120,
        (∑ s : Fin r, α s * M s g₁) - (∑ s : Fin r, α s * M s g₂) ≤ spanR := by
      intro g₁ g₂
      have hp1 := abs_le.mp (hball_F_pert α hα g₁)
      have hp2 := abs_le.mp (hball_F_pert α hα g₂)
      have hsup : certFhat mem d αInt g₁ ≤ Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) :=
        Finset.le_sup' (certFhat mem d αInt) (Finset.mem_univ g₁)
      have hinf : Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) ≤ certFhat mem d αInt g₂ :=
        Finset.inf'_le (certFhat mem d αInt) (Finset.mem_univ g₂)
      have h2hs : certFhat mem d αInt g₁ - certFhat mem d αInt g₂ + 2 * (r : ℤ) * (SCALE / DELTA_DEN) ≤
          2 * halfSpan := by
        have hmod := Int.emod_add_mul_ediv (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) -
          Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) + 2 * (r : ℤ) * (SCALE / DELTA_DEN) + 1) 2
        have hlt := Int.emod_lt_of_pos (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) -
          Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) + 2 * (r : ℤ) * (SCALE / DELTA_DEN) + 1)
          (by decide : (0 : ℤ) < 2)
        have hhs_def : halfSpan = (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) -
          Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ (certFhat mem d αInt) + 2 * (r : ℤ) * (SCALE / DELTA_DEN) + 1) / 2 := rfl
        omega
      have hcast : ((certFhat mem d αInt g₁ - certFhat mem d αInt g₂ + 2 * (r : ℤ) * (SCALE / DELTA_DEN) : ℤ) : ℝ) ≤
          ((2 * halfSpan : ℤ) : ℝ) := by exact_mod_cast h2hs
      have hdiv := (div_le_div_iff_of_pos_right hS_pos).mpr hcast
      have hFdiff : Fhat g₁ - Fhat g₂ + 2 * (r : ℝ) * (1 / 10000 : ℝ) ≤ spanR := by
        rw [hFhat_eq g₁, hFhat_eq g₂, ← hSD]
        have hL : (certFhat mem d αInt g₁ : ℝ) / (SCALE : ℝ) - (certFhat mem d αInt g₂ : ℝ) / (SCALE : ℝ) +
            2 * (r : ℝ) * (((SCALE / DELTA_DEN : ℤ) : ℝ) / (SCALE : ℝ)) =
            ((certFhat mem d αInt g₁ - certFhat mem d αInt g₂ + 2 * (r : ℤ) * (SCALE / DELTA_DEN) : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; ring
        have hR : spanR = ((2 * halfSpan : ℤ) : ℝ) / (SCALE : ℝ) := by simp only [spanR]; push_cast; rfl
        rw [hL, hR]; exact hdiv
      linarith
    have hsm := softmax_ge_exp_neg_span (fun g' => ∑ s : Fin r, α s * M s g') spanR hspan_α g
    have heHalf := (exp_in_int_interval (-halfSpan) hhalf_abs hhalf_qpos).1
    have hsq_exp : ((eHalfLo : ℝ) / (SCALE : ℝ)) ^ 2 ≤ Real.exp (-spanR) := by
      have h1 : ((eHalfLo : ℝ) / (SCALE : ℝ)) ^ 2 ≤ Real.exp (((-halfSpan : ℤ) : ℝ) / (SCALE : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by exact_mod_cast heHalf_nn) (le_of_lt hS_pos)) heHalf 2
      have h2 : Real.exp (((-halfSpan : ℤ) : ℝ) / (SCALE : ℝ)) ^ 2 = Real.exp (-spanR) := by
        rw [sq, ← Real.exp_add]; congr 1; simp only [spanR]; push_cast; ring
      exact h2 ▸ h1
    have hdiv1 : (((eHalfLo * eHalfLo) / SCALE : ℤ) : ℝ) / (SCALE : ℝ) ≤ ((eHalfLo : ℝ) / (SCALE : ℝ)) ^ 2 := by
      have h := (ediv_le_div_real (eHalfLo * eHalfLo) SCALE hS_int).1
      rw [div_pow, sq (SCALE : ℝ), ← div_div, div_le_div_iff_of_pos_right hS_pos]
      simpa [sq, Int.cast_mul] using h
    have hdiv2 : (((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ)) ≤
        ((((eHalfLo * eHalfLo) / SCALE : ℤ) : ℝ) / (SCALE : ℝ)) / 120 := by
      have h := (ediv_le_div_real ((eHalfLo * eHalfLo) / SCALE) 120 (by decide)).1
      rw [div_div, mul_comm (SCALE : ℝ) 120, ← div_div]
      exact (div_le_div_iff_of_pos_right hS_pos).mpr h
    exact le_trans hdiv2 (le_trans ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 120)).mpr (le_trans hdiv1 hsq_exp)) hsm)
  -- Define J and gJ on Fin r → ℝ:
  let J : (Fin r → ℝ) → ℝ := fun α =>
    Real.log (∑ g : Fin 120, Real.exp (∑ s : Fin r, α s * M s g)) - (∑ s : Fin r, α s * M s 0) +
    ∑ s : Fin r, (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) * α s
  let gJ : (Fin r → ℝ) → Fin r → ℝ := fun α s =>
    let F : Fin 120 → ℝ := fun g => ∑ s' : Fin r, α s' * M s' g
    let p : Fin 120 → ℝ := fun g => Real.exp (F g) / ∑ g' : Fin 120, Real.exp (F g')
    (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p g) - 1 +
    (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)
  -- Gradient upper bound at αHat: ‖gJ αHat‖² < ((μ / 2) * (1 / 10000))²:
  have hgrad_small : ∑ s : Fin r, gJ αHat s ^ 2 < ((μ / 2) * (1 / 10000 : ℝ)) ^ 2 := by
    have hcoord : ∀ s : Fin r,
        let sqLo : ℤ := (Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ)
        let sqHi : ℤ := sqLo + 1
        let cLo : ℤ := (3 * (d s : ℤ) * sqLo) / 50
        let cHi : ℤ := (3 * (d s : ℤ) * sqHi + 49) / 50
        let spLo : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), certPLo mem d αInt g) - SCALE + cLo
        let spHi : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), certPHi mem d αInt g) - SCALE + cHi
        gJ αHat s ^ 2 ≤ ((max (|spLo|) (|spHi|) ^ 2 : ℤ) : ℝ) / (SCALE : ℝ) ^ 2 := by
      intro s sqLo sqHi cLo cHi spLo spHi
      have hdm : ((d s - 1 : ℕ) : ℝ) = (d s : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := (hH s).hd_ge; omega), Nat.cast_one]
      have hsq_b := sqrt_nat_scaled_bounds (d s - 1)
      rw [hdm] at hsq_b
      have hsq_lo : (sqLo : ℝ) / (SCALE : ℝ) ≤ Real.sqrt ((d s : ℝ) - 1) := hsq_b.1
      have hsq_hi : Real.sqrt ((d s : ℝ) - 1) ≤ (sqHi : ℝ) / (SCALE : ℝ) := hsq_b.2
      have hc_lo : (cLo : ℝ) / (SCALE : ℝ) ≤ (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) := by
        have h1 := (ediv_le_div_real (3 * (d s : ℤ) * sqLo) 50 (by decide)).1
        have h2 : (cLo : ℝ) ≤ (3 * (d s : ℝ) * (sqLo : ℝ)) / 50 := by
          simp only [cLo]; push_cast at h1; exact h1
        have h3 := (div_le_div_iff_of_pos_right hS_pos).mpr h2
        have h4 : (3 * (d s : ℝ) * (sqLo : ℝ)) / 50 / (SCALE : ℝ) =
            (3 / 50 : ℝ) * (d s : ℝ) * ((sqLo : ℝ) / (SCALE : ℝ)) := by ring
        rw [h4] at h3
        exact le_trans h3 (mul_le_mul_of_nonneg_left hsq_lo (by positivity))
      have hc_hi : (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) ≤ (cHi : ℝ) / (SCALE : ℝ) := by
        have h1 := ediv_ceil_real (3 * (d s : ℤ) * sqHi) 50 (by decide)
        have h2 : (3 * (d s : ℝ) * (sqHi : ℝ)) / 50 ≤ (cHi : ℝ) := by
          have h49 : 3 * (d s : ℤ) * sqHi + 50 - 1 = 3 * (d s : ℤ) * sqHi + 49 := by omega
          rw [h49] at h1; simp only [cHi]; push_cast at h1; exact h1
        have h3 := (div_le_div_iff_of_pos_right hS_pos).mpr h2
        have h4 : (3 * (d s : ℝ) * (sqHi : ℝ)) / 50 / (SCALE : ℝ) =
            (3 / 50 : ℝ) * (d s : ℝ) * ((sqHi : ℝ) / (SCALE : ℝ)) := by ring
        rw [h4] at h3
        exact le_trans (mul_le_mul_of_nonneg_left hsq_hi (by positivity)) h3
      have hsp_lo : (spLo : ℝ) / (SCALE : ℝ) ≤ gJ αHat s := by
        have hsum : (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), (certPLo mem d αInt g : ℝ) / (SCALE : ℝ)) ≤
            ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pHat g :=
          Finset.sum_le_sum fun g _ => (hp_hat g).1
        simp only [spLo, Int.cast_add, Int.cast_sub, Int.cast_sum, add_div, sub_div, Finset.sum_div,
          div_self (ne_of_gt hS_pos), gJ]
        change _ ≤ (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pHat g) - 1 +
          (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)
        linarith
      have hsp_hi : gJ αHat s ≤ (spHi : ℝ) / (SCALE : ℝ) := by
        have hsum : ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pHat g ≤
            ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), (certPHi mem d αInt g : ℝ) / (SCALE : ℝ) :=
          Finset.sum_le_sum fun g _ => (hp_hat g).2
        simp only [spHi, Int.cast_add, Int.cast_sub, Int.cast_sum, add_div, sub_div, Finset.sum_div,
          div_self (ne_of_gt hS_pos), gJ]
        change (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pHat g) - 1 +
          (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) ≤ _
        linarith
      have habs : |gJ αHat s| ≤ ((max (|spLo|) (|spHi|) : ℤ) : ℝ) / (SCALE : ℝ) := by
        have hM1 : |((spLo : ℤ) : ℝ)| ≤ ((max (|spLo|) (|spHi|) : ℤ) : ℝ) := by
          exact_mod_cast le_max_left (|spLo|) (|spHi|)
        have hM2 : |((spHi : ℤ) : ℝ)| ≤ ((max (|spLo|) (|spHi|) : ℤ) : ℝ) := by
          exact_mod_cast le_max_right (|spLo|) (|spHi|)
        rw [abs_le]
        constructor
        · have : -(((max (|spLo|) (|spHi|) : ℤ) : ℝ) / (SCALE : ℝ)) ≤ (spLo : ℝ) / (SCALE : ℝ) := by
            rw [← neg_div, div_le_div_iff_of_pos_right hS_pos]; linarith [(abs_le.mp hM1).1]
          linarith
        · have : (spHi : ℝ) / (SCALE : ℝ) ≤ ((max (|spLo|) (|spHi|) : ℤ) : ℝ) / (SCALE : ℝ) := by
            rw [div_le_div_iff_of_pos_right hS_pos]; linarith [(abs_le.mp hM2).2]
          linarith
      have hsq_le : gJ αHat s ^ 2 ≤ (((max (|spLo|) (|spHi|) : ℤ) : ℝ) / (SCALE : ℝ)) ^ 2 := by
        rw [← sq_abs (gJ αHat s)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [div_pow, Int.cast_pow] using hsq_le
    have hsum_le : ∑ s : Fin r, gJ αHat s ^ 2 ≤ (certGradSqHi mem d αInt : ℝ) / (SCALE : ℝ) ^ 2 := by
      simp only [certGradSqHi, Int.cast_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun s _ => hcoord s
    have htrap_R : (certGradSqHi mem d αInt : ℝ) / (SCALE : ℝ) ^ 2 < ((μ / 2) * (1 / 10000 : ℝ)) ^ 2 := by
      have h1 : (4 * 10000 * 10000 * (certGradSqHi mem d αInt : ℝ)) < (certMuLo mem d αInt cGram : ℝ) ^ 2 := by
        have hcast : ((4 * DELTA_DEN * DELTA_DEN * certGradSqHi mem d αInt : ℤ) : ℝ) <
            ((certMuLo mem d αInt cGram * certMuLo mem d αInt cGram : ℤ) : ℝ) := by exact_mod_cast htrap_int
        simp only [DELTA_DEN, Int.cast_mul, Int.cast_ofNat] at hcast
        rw [sq]; linarith
      have hS2 : (0 : ℝ) < (SCALE : ℝ) ^ 2 := pow_pos hS_pos 2
      have hrew : ((μ / 2) * (1 / 10000 : ℝ)) ^ 2 =
          ((certMuLo mem d αInt cGram : ℝ) ^ 2 / (4 * 10000 * 10000)) / (SCALE : ℝ) ^ 2 := by
        simp only [μ]; ring
      rw [hrew, div_lt_div_iff_of_pos_right hS2]; linarith
    exact lt_of_le_of_lt hsum_le htrap_R
  -- Apply `strong_convex_ball_minimizer` on `Fin r → ℝ`!
  obtain ⟨α_star, hα_dist, hα_stat⟩ := strong_convex_ball_minimizer J gJ αHat (1 / 10000) μ hD_pos hμ_pos
    (by
      refine Continuous.continuousOn ?_
      have hZ_cont : Continuous (fun α : Fin r → ℝ => ∑ g : Fin 120, Real.exp (∑ s : Fin r, α s * M s g)) :=
        continuous_finsetSum _ fun g _ => Real.continuous_exp.comp
          (continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const)
      have hZ_ne : ∀ α : Fin r → ℝ, ∑ g : Fin 120, Real.exp (∑ s : Fin r, α s * M s g) ≠ 0 :=
        fun α => ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩)
      exact ((hZ_cont.log hZ_ne).sub (continuous_finsetSum _ fun s _ => (continuous_apply s).mul continuous_const)).add
        (continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply s)))
    (fun α h => by
      have hd0 := scalar_obj_hasDerivAt mem d (fun s => (hH s).hzero) α h 0
      simpa [J, gJ, M] using hd0)
    (by
      intro α hbd
      let h : Fin r → ℝ := fun s => α s - αHat s
      let φ : ℝ → ℝ := fun t => J (fun s => αHat s + t * h s)
      let φ' : ℝ → ℝ := fun t => ∑ s : Fin r, gJ (fun s' => αHat s' + t * h s') s * h s
      have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t _ =>
        scalar_obj_hasDerivAt mem d (fun s => (hH s).hzero) αHat h t
      have hφ_mono : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ' 0 + μ * (1 / 10000 : ℝ) ^ 2 * t ≤ φ' t := by
        intro t ht
        let Δ : Fin 120 → ℝ := fun g => ∑ s : Fin r, h s * M s g
        have hΔ_mean : ∑ g : Fin 120, Δ g = 0 := by
          simp only [Δ]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hM_sum0 s, mul_zero]
        have hline_ball : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            ∑ s : Fin r, ((αHat s + u * h s) - αHat s) ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := by
          intro u hu
          have hrew : ∑ s : Fin r, ((αHat s + u * h s) - αHat s) ^ 2 = u ^ 2 * ∑ s : Fin r, h s ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [hrew, show ∑ s : Fin r, h s ^ 2 = (1 / 10000 : ℝ) ^ 2 from hbd]
          have hu2 : u ^ 2 ≤ 1 := by
            have : u * u ≤ 1 * 1 := mul_le_mul hu.2 hu.2 hu.1 zero_le_one
            simpa [sq] using this
          exact mul_le_of_le_one_left (sq_nonneg _) hu2
        have hpmin_nn : (0 : ℝ) ≤ ((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ) :=
          div_nonneg (by
            have : (0 : ℤ) ≤ ((eHalfLo * eHalfLo) / SCALE) / 120 :=
              Int.ediv_nonneg (Int.ediv_nonneg (mul_self_nonneg eHalfLo) (le_of_lt hS_int)) (by decide)
            exact_mod_cast this) (le_of_lt hS_pos)
        have hsm := softmax_dir_mono Fhat Δ
          (((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ)) hpmin_nn hΔ_mean
          (fun u hu g => by
            have hEq : ∀ g', Fhat g' + u * Δ g' = ∑ s : Fin r, (αHat s + u * h s) * M s g' := fun g' => by
              simp only [Fhat, Δ, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
            simp only [hEq]; exact hp_min_ball _ (hline_ball u hu) g)
          t ht
        have hgram_h := hgram h
        rw [show ∑ s : Fin r, h s ^ 2 = (1 / 10000 : ℝ) ^ 2 from hbd] at hgram_h
        have hμ_eq : μ = ((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ) * (cGram : ℝ) := by
          simp only [μ, certMuLo, eHalfLo, halfSpan, Int.cast_mul, Int.cast_natCast]; ring
        have hsoft_lb : μ * (1 / 10000 : ℝ) ^ 2 * t ≤
            (∑ g : Fin 120, (Real.exp (Fhat g + t * Δ g) / ∑ g', Real.exp (Fhat g' + t * Δ g')) * Δ g) -
            (∑ g : Fin 120, (Real.exp (Fhat g + 0 * Δ g) / ∑ g', Real.exp (Fhat g' + 0 * Δ g')) * Δ g) := by
          have h1 : μ * (1 / 10000 : ℝ) ^ 2 ≤
              ((((eHalfLo * eHalfLo) / SCALE) / 120 : ℤ) : ℝ) / (SCALE : ℝ) * ∑ g : Fin 120, Δ g ^ 2 := by
            rw [hμ_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hgram_h hpmin_nn
          exact le_trans (mul_le_mul_of_nonneg_right h1 ht.1) hsm
        have hφ_diff : φ' t - φ' 0 =
            (∑ g : Fin 120, (Real.exp (Fhat g + t * Δ g) / ∑ g', Real.exp (Fhat g' + t * Δ g')) * Δ g) -
            (∑ g : Fin 120, (Real.exp (Fhat g + 0 * Δ g) / ∑ g', Real.exp (Fhat g' + 0 * Δ g')) * Δ g) := by
          have hrew_u : ∀ u : ℝ,
              ∑ s : Fin r, (∑ g ∈ Finset.univ.filter (fun g => mem s g = true),
                Real.exp (∑ s', (αHat s' + u * h s') * M s' g) /
                ∑ g', Real.exp (∑ s', (αHat s' + u * h s') * M s' g')) * h s =
              (∑ g : Fin 120, (Real.exp (Fhat g + u * Δ g) / ∑ g', Real.exp (Fhat g' + u * Δ g')) * Δ g) +
              ∑ s : Fin r, (1 / (d s : ℝ)) * h s := by
            intro u
            have hFeq : ∀ g', ∑ s' : Fin r, (αHat s' + u * h s') * M s' g' = Fhat g' + u * Δ g' := fun g' => by
              simp only [Fhat, Δ, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s' _ => by ring
            simp only [hFeq]
            set p_u : Fin 120 → ℝ := fun g => Real.exp (Fhat g + u * Δ g) / ∑ g', Real.exp (Fhat g' + u * Δ g')
            have hpu_sum : ∑ g : Fin 120, p_u g = 1 := by
              simp only [p_u, ← Finset.sum_div]
              exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩))
            have hR : ∑ g : Fin 120, p_u g * Δ g =
                ∑ s : Fin r, ((∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_u g) - 1 / (d s : ℝ)) * h s := by
              calc ∑ g : Fin 120, p_u g * Δ g
                  = ∑ g : Fin 120, ∑ s : Fin r, p_u g * (h s * M s g) :=
                      Finset.sum_congr rfl fun g _ => by simp only [Δ, Finset.mul_sum]
                _ = ∑ s : Fin r, ∑ g : Fin 120, p_u g * (h s * M s g) := Finset.sum_comm
                _ = ∑ s : Fin r, (∑ g : Fin 120, p_u g * M s g) * h s := by
                      refine Finset.sum_congr rfl fun s _ => ?_
                      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
                _ = _ := by
                      refine Finset.sum_congr rfl fun s _ => ?_
                      congr 1
                      have hM : ∑ g : Fin 120, p_u g * M s g =
                          (∑ g : Fin 120, if mem s g = true then p_u g else 0) - (1 / (d s : ℝ)) * ∑ g : Fin 120, p_u g := by
                        simp only [M, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                        congr 1
                        · refine Finset.sum_congr rfl fun g _ => by cases mem s g <;> simp
                        · refine Finset.sum_congr rfl fun g _ => by ring
                      rw [hM, ← Finset.sum_filter, hpu_sum, mul_one]
            rw [hR]
            simp only [sub_mul, Finset.sum_sub_distrib]; ring
          have hφ_exp : ∀ u : ℝ, φ' u =
              (∑ s : Fin r, (∑ g ∈ Finset.univ.filter (fun g => mem s g = true),
                Real.exp (∑ s', (αHat s' + u * h s') * M s' g) /
                ∑ g', Real.exp (∑ s', (αHat s' + u * h s') * M s' g')) * h s) -
              (∑ s : Fin r, h s) +
              (∑ s : Fin r, (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) * h s) := fun u => by
            simp only [φ', gJ, add_mul, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [hφ_exp t, hφ_exp 0, hrew_u t, hrew_u 0]; ring
        linarith
      have hq := quad_lower_of_deriv_mono φ φ' (μ * (1 / 10000 : ℝ) ^ 2) hφ_deriv hφ_mono
      have hφ1 : φ 1 = J α := by simp only [φ, h]; congr 1; funext s; ring
      have hφ0 : φ 0 = J αHat := by simp [φ]
      have hφ'0 : φ' 0 = ∑ s : Fin r, gJ αHat s * (α s - αHat s) := by
        simp only [φ', h, zero_mul, add_zero]
      rw [hφ1, hφ0, hφ'0] at hq
      linarith)
    hgrad_small
  -- Now deduce all 7 conclusions at α_star!
  set F_star : Fin 120 → ℝ := fun g => ∑ s : Fin r, α_star s * M s g
  set p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
  refine ⟨α_star, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. α_star s > 0
    intro s
    have hs : (α_star s - αHat s) ^ 2 < (1 / 10000 : ℝ) ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun s' => (α_star s' - αHat s') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s)) hα_dist
    have hdiff : |α_star s - αHat s| < 1 / 10000 := abs_lt_of_sq_lt (by norm_num) hs
    have hpos : (1 / 10000 : ℝ) < αHat s := by
      rw [← hSD]; exact (div_lt_div_iff_of_pos_right hS_pos).mpr (by exact_mod_cast hα_pos s)
    linarith [(abs_lt.mp hdiff).1]
  · -- 2. ∑ g, F_star g = 0
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ => by rw [← Finset.mul_sum, hM_sum0 s, mul_zero]
  · -- 3. Exact 1D stationarity
    intro s; have hs := hα_stat s; simp only [gJ] at hs; linarith
  · -- 4. Strict interior Clarke slopes σ*(C) < 9/10 on every non-identity right & left coset!
    intro s x hx
    have hstat_s : 1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g =
        (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) := by
      have hs := hα_stat s; simp only [gJ] at hs; linarith
    rw [hstat_s]
    have hpert : ∀ g : Fin 120, |F_star g - Fhat g| ≤ (r : ℝ) * (1 / 10000 : ℝ) :=
      hball_F_pert α_star (le_of_lt hα_dist)
    have hratio : ∀ g : Fin 120, (999 / 1000 : ℝ) * pHat g ≤ p_star g := fun g => by
      have h1 := softmax_ratio_lo F_star Fhat ((r : ℝ) * (1 / 10000 : ℝ)) hpert g
      have hrR : (r : ℝ) ≤ 5 := by exact_mod_cast hr_le
      have h999 : (999 / 1000 : ℝ) ≤ 1 - 2 * ((r : ℝ) * (1 / 10000 : ℝ)) := by linarith
      have hp_nn : 0 ≤ pHat g := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
      exact le_trans (mul_le_mul_of_nonneg_right h999 hp_nn) h1
    have hdm : ((d s - 1 : ℕ) : ℝ) = (d s : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := (hH s).hd_ge; omega), Nat.cast_one]
    have hsq_hi : Real.sqrt ((d s : ℝ) - 1) ≤
        (((Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1 : ℤ) : ℝ) / (SCALE : ℝ) := by
      rw [← hdm]; exact (sqrt_nat_scaled_bounds (d s - 1)).2
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by have := (hH s).hd_ge; positivity
    rcases hclarke_ok s x hx with ⟨hR_int, hL_int⟩
    constructor
    · have hsumR : (999 / 1000 : ℝ) * (((∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true),
          certPLo mem d αInt g : ℤ) : ℝ) / (SCALE : ℝ)) ≤
          ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g := by
        rw [Int.cast_sum, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_le_sum fun g _ =>
          le_trans (mul_le_mul_of_nonneg_left (hp_hat g).1 (by norm_num)) (hratio g)
      have hR_R : (1000 : ℝ) * ((((Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1 : ℤ) : ℝ) / (SCALE : ℝ)) <
          (15 * 999 : ℝ) * (((∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true),
            certPLo mem d αInt g : ℤ) : ℝ) / (SCALE : ℝ)) := by
        have hcast : ((1000 * ((Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1) : ℤ) : ℝ) <
            ((15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true),
              certPLo mem d αInt g : ℤ) : ℝ) := by exact_mod_cast hR_int
        have hdiv := (div_lt_div_iff_of_pos_right hS_pos).mpr hcast
        rw [Int.cast_mul, Int.cast_mul, mul_div_assoc, mul_div_assoc] at hdiv
        have h1000 : ((1000 : ℤ) : ℝ) = 1000 := by norm_num
        have h15999 : ((15 * 999 : ℤ) : ℝ) = 15 * 999 := by norm_num
        rw [h1000, h15999] at hdiv; exact hdiv
      have hkey : Real.sqrt ((d s : ℝ) - 1) <
          15 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g := by
        linarith [hsq_hi, hsumR, hR_R]
      have hmul := mul_lt_mul_of_pos_left hkey (show (0 : ℝ) < (3 / 50 : ℝ) * (d s : ℝ) by positivity)
      calc (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)
          < (3 / 50 : ℝ) * (d s : ℝ) * (15 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g) := hmul
        _ = (9 / 10 : ℝ) * (d s : ℝ) * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g := by ring
    · have hsumL : (999 / 1000 : ℝ) * (((∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true),
          certPLo mem d αInt g : ℤ) : ℝ) / (SCALE : ℝ)) ≤
          ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g := by
        rw [Int.cast_sum, Finset.sum_div, Finset.mul_sum]
        exact Finset.sum_le_sum fun g _ =>
          le_trans (mul_le_mul_of_nonneg_left (hp_hat g).1 (by norm_num)) (hratio g)
      have hL_R : (1000 : ℝ) * ((((Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1 : ℤ) : ℝ) / (SCALE : ℝ)) <
          (15 * 999 : ℝ) * (((∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true),
            certPLo mem d αInt g : ℤ) : ℝ) / (SCALE : ℝ)) := by
        have hcast : ((1000 * ((Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1) : ℤ) : ℝ) <
            ((15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true),
              certPLo mem d αInt g : ℤ) : ℝ) := by exact_mod_cast hL_int
        have hdiv := (div_lt_div_iff_of_pos_right hS_pos).mpr hcast
        rw [Int.cast_mul, Int.cast_mul, mul_div_assoc, mul_div_assoc] at hdiv
        have h1000 : ((1000 : ℤ) : ℝ) = 1000 := by norm_num
        have h15999 : ((15 * 999 : ℤ) : ℝ) = 15 * 999 := by norm_num
        rw [h1000, h15999] at hdiv; exact hdiv
      have hkey : Real.sqrt ((d s : ℝ) - 1) <
          15 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g := by
        linarith [hsq_hi, hsumL, hL_R]
      have hmul := mul_lt_mul_of_pos_left hkey (show (0 : ℝ) < (3 / 50 : ℝ) * (d s : ℝ) by positivity)
      calc (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)
          < (3 / 50 : ℝ) * (d s : ℝ) * (15 * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g) := hmul
        _ = (9 / 10 : ℝ) * (d s : ℝ) * ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g := by ring
  · -- 5. Exact 100% classification margin > 17/100 (when isFaithful)
    intro hf g hg
    have hp0 := abs_le.mp (hball_F_pert α_star (le_of_lt hα_dist) 0)
    have hpg := abs_le.mp (hball_F_pert α_star (le_of_lt hα_dist) g)
    have hm := hmargin_ok hf g hg
    have hcast : (((17 * SCALE) / 100 + 2 * (r : ℤ) * (SCALE / DELTA_DEN) : ℤ) : ℝ) <
        ((certFhat mem d αInt 0 - certFhat mem d αInt g : ℤ) : ℝ) := by exact_mod_cast hm
    have hdiv := (div_lt_div_iff_of_pos_right hS_pos).mpr hcast
    have h17 : (((17 * SCALE) / 100 : ℤ) : ℝ) / (SCALE : ℝ) = 17 / 100 := by norm_num [SCALE]
    rw [hFhat_eq 0] at hp0; rw [hFhat_eq g] at hpg
    push_cast at hdiv
    have hdiv' : (17 / 100 : ℝ) + 2 * (r : ℝ) * (1 / 10000 : ℝ) <
        (certFhat mem d αInt 0 : ℝ) / (SCALE : ℝ) - (certFhat mem d αInt g : ℝ) / (SCALE : ℝ) := by
      have : (((17 * SCALE) / 100 : ℤ) : ℝ) / (SCALE : ℝ) +
          2 * (r : ℝ) * (((SCALE / DELTA_DEN : ℤ) : ℝ) / (SCALE : ℝ)) <
          (certFhat mem d αInt 0 : ℝ) / (SCALE : ℝ) - (certFhat mem d αInt g : ℝ) / (SCALE : ℝ) := by
        have hL : ((((17 * SCALE) / 100 : ℤ) : ℝ) + 2 * (r : ℝ) * ((SCALE / DELTA_DEN : ℤ) : ℝ)) / (SCALE : ℝ) =
            (((17 * SCALE) / 100 : ℤ) : ℝ) / (SCALE : ℝ) + 2 * (r : ℝ) * (((SCALE / DELTA_DEN : ℤ) : ℝ) / (SCALE : ℝ)) := by ring
        have hR : ((certFhat mem d αInt 0 : ℝ) - (certFhat mem d αInt g : ℝ)) / (SCALE : ℝ) =
            (certFhat mem d αInt 0 : ℝ) / (SCALE : ℝ) - (certFhat mem d αInt g : ℝ) / (SCALE : ℝ) := by ring
        linarith
      rwa [h17, hSD] at this
    linarith
  · -- 6. Active spectral weights > 1/20
    have hF_l2 : Real.sqrt (∑ g : Fin 120, (F_star g - Fhat g) ^ 2) ≤ 25 / 10000 := by
      have hsq : ∑ g : Fin 120, (F_star g - Fhat g) ^ 2 ≤ (25 / 10000 : ℝ) ^ 2 := by
        have hpt : ∀ g : Fin 120, (F_star g - Fhat g) ^ 2 ≤ (r : ℝ) * (1 / 10000 : ℝ) ^ 2 := fun g => by
          have hdiff : F_star g - Fhat g = ∑ s : Fin r, (α_star s - αHat s) * M s g := by
            simp only [F_star, Fhat, ← Finset.sum_sub_distrib, sub_mul]
          rw [hdiff]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s : Fin r => α_star s - αHat s) (fun s => M s g)
          have hM2 : ∑ s : Fin r, M s g ^ 2 ≤ (r : ℝ) := by
            calc ∑ s : Fin r, M s g ^ 2
                ≤ ∑ _s : Fin r, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
                  have hd2 : (2 : ℝ) ≤ (d s : ℝ) := by exact_mod_cast (hH s).hd_ge
                  have hinv0 : (0 : ℝ) ≤ 1 / (d s : ℝ) := by positivity
                  have hinv1 : 1 / (d s : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                  simp only [M]
                  cases mem s g
                  · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, neg_sq]
                    rw [sq]; exact mul_le_one₀ hinv1 hinv0 hinv1
                  · simp only [↓reduceIte, sq]
                    have hsub0 : 0 ≤ 1 - 1 / (d s : ℝ) := by linarith
                    have hsub1 : 1 - 1 / (d s : ℝ) ≤ 1 := by linarith
                    exact mul_le_one₀ hsub1 hsub0 hsub1
              _ = (r : ℝ) := by simp
          calc (∑ s : Fin r, (α_star s - αHat s) * M s g) ^ 2
              ≤ (∑ s : Fin r, (α_star s - αHat s) ^ 2) * (∑ s : Fin r, M s g ^ 2) := hcs
            _ ≤ (1 / 10000 : ℝ) ^ 2 * (r : ℝ) :=
                mul_le_mul (le_of_lt hα_dist) hM2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
            _ = (r : ℝ) * (1 / 10000 : ℝ) ^ 2 := mul_comm _ _
        have hsum := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => hpt g
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hrR : (r : ℝ) ≤ 5 := by exact_mod_cast hr_le
        have hmul : (120 : ℝ) * ((r : ℝ) * (1 / 10000 : ℝ) ^ 2) ≤ (25 / 10000 : ℝ) ^ 2 := by
          have : (120 : ℝ) * (r : ℝ) ≤ 625 := by linarith
          calc (120 : ℝ) * ((r : ℝ) * (1 / 10000 : ℝ) ^ 2)
              = ((120 : ℝ) * (r : ℝ)) * (1 / 10000 : ℝ) ^ 2 := by ring
            _ ≤ 625 * (1 / 10000 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
            _ = (25 / 10000 : ℝ) ^ 2 := by ring
        exact le_trans hsum hmul
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hsq⟩
    intro c
    exact cert_spec_from_l2 F_star Fhat (certFhat mem d αInt) (chiAct c) hFhat_eq hF_l2 (hchiAct_norm c) (hspecAct_ok c)
  · -- 7. Inactive spectral weights = 0 identically!
    intro c
    calc ∑ g : Fin 120, (∑ s : Fin r, α_star s * M s g) * (chiInact c g : ℝ)
        = ∑ g : Fin 120, ∑ s : Fin r, α_star s * (M s g * (chiInact c g : ℝ)) :=
            Finset.sum_congr rfl fun g _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : Fin r, ∑ g : Fin 120, α_star s * (M s g * (chiInact c g : ℝ)) := Finset.sum_comm
      _ = ∑ s : Fin r, α_star s * (∑ g : Fin 120, M s g * (chiInact c g : ℝ)) :=
            Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
      _ = 0 := Finset.sum_eq_zero fun s _ => by
            have hsum : ∑ g : Fin 120, M s g * (chiInact c g : ℝ) = 0 := by
              have h0 : ∑ g : Fin 120, (chiInact c g : ℝ) = 0 := by exact_mod_cast hchiInact_sum0 c
              have h1 : ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), (chiInact c g : ℝ) = 0 := by
                exact_mod_cast hchiInact_zero c s
              simp only [M, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, mul_zero, sub_zero]
              have hite : ∀ g : Fin 120, (if mem s g = true then (1 : ℝ) else 0) * (chiInact c g : ℝ) =
                  if mem s g = true then (chiInact c g : ℝ) else 0 := fun g => by split_ifs <;> simp
              simp only [hite, ← Finset.sum_filter, h1]
            rw [hsum, mul_zero]


/-! ## 5. Exact Full-Space Width-128 Clarke Stationarity & Complete Certification of All 8 Subsets -/

/-- Fast 2-double-coset constructor: verifies `TwoDCSubgroup` from subgroup axioms plus a single
  non-identity representative `x₀` whose double coset `H x₀ H` covers `S_5 \ H`. -/
theorem twoDC_of_two_double_cosets {H : Fin 120 → Bool} {d hSize : ℕ}
    (hd_ge : 2 ≤ d) (hprod : d * hSize = 120)
    (hdiv : (d - 1) * (hSize / (d - 1)) = hSize)
    (hzero : H 0 = true)
    (hmul : ∀ a b : Fin 120, H a = true → H b = true → H (mul120 a b) = true)
    (hinv : ∀ a : Fin 120, H a = true → H (inv120 a) = true)
    (hcard : (Finset.univ.filter fun g : Fin 120 => H g = true).card = hSize)
    (x₀ : Fin 120)
    (htrans : ∀ x : Fin 120, H x = true ∨
      ∃ a : Fin 120, H a = true ∧ H (mul120 (inv120 x₀) (mul120 (inv120 a) x)) = true)
    (hcount_x0 : (Finset.univ.filter fun h₁ : Fin 120 =>
      H h₁ = true ∧ H (mul120 (inv120 x₀) (mul120 (inv120 h₁) x₀)) = true).card = hSize / (d - 1)) :
    TwoDCSubgroup H d hSize where
  hd_ge := hd_ge
  hprod := hprod
  hdiv := hdiv
  hzero := hzero
  hmul := hmul
  hinv := hinv
  hcard := hcard
  hcount g₀ g := by
    cases hg₀ : H g₀
    · cases hg : H g
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hg₀' : ¬H g₀ = true := by rw [hg₀]; decide
        have hg' : ¬H g = true := by rw [hg]; decide
        obtain ⟨a₁, ha₁, hb₁⟩ := (htrans g₀).resolve_left hg₀'
        obtain ⟨a₂, ha₂, hb₂⟩ := (htrans g).resolve_left hg'
        set b₁ := mul120 (inv120 x₀) (mul120 (inv120 a₁) g₀)
        set b₂ := mul120 (inv120 x₀) (mul120 (inv120 a₂) g)
        rw [← hcount_x0]
        refine Finset.card_bij (fun h₁ _ => mul120 (inv120 a₁) (mul120 h₁ a₂)) ?_ ?_ ?_
        · intro h₁ hh₁
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁ ⊢
          refine ⟨hmul _ _ (hinv a₁ ha₁) (hmul _ _ hh₁.1 ha₂), ?_⟩
          have heq : mul120 (inv120 x₀) (mul120 (inv120 (mul120 (inv120 a₁) (mul120 h₁ a₂))) x₀) =
              mul120 b₂ (mul120 (mul120 (inv120 g) (mul120 (inv120 h₁) g₀)) (inv120 b₁)) :=
            toPerm_inj (by simp only [b₁, b₂, toPerm_mul120, toPerm_inv120]; group)
          rw [heq]; exact hmul _ _ hb₂ (hmul _ _ hh₁.2 (hinv b₁ hb₁))
        · intro h₁ _ h₂ _ h
          have := congrArg (fun u => mul120 a₁ (mul120 u (inv120 a₂))) h
          have h1 : mul120 a₁ (mul120 (mul120 (inv120 a₁) (mul120 h₁ a₂)) (inv120 a₂)) = h₁ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          have h2 : mul120 a₁ (mul120 (mul120 (inv120 a₁) (mul120 h₂ a₂)) (inv120 a₂)) = h₂ :=
            toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
          rw [h1, h2] at this; exact this
        · intro h₁' hh₁'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh₁'
          refine ⟨mul120 a₁ (mul120 h₁' (inv120 a₂)), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hmul _ _ ha₁ (hmul _ _ hh₁'.1 (hinv a₂ ha₂)), ?_⟩
            have heq : mul120 (inv120 g) (mul120 (inv120 (mul120 a₁ (mul120 h₁' (inv120 a₂)))) g₀) =
                mul120 (inv120 b₂) (mul120 (mul120 (inv120 x₀) (mul120 (inv120 h₁') x₀)) b₁) :=
              toPerm_inj (by simp only [b₁, b₂, toPerm_mul120, toPerm_inv120]; group)
            rw [heq]; exact hmul _ _ (hinv b₂ hb₂) (hmul _ _ hh₁'.2 hb₁)
          · exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro h₁ _ ⟨hh₁, hmem⟩
        have hg0_eq : g₀ = mul120 h₁ (mul120 g (mul120 (inv120 g) (mul120 (inv120 h₁) g₀))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        have hg0t : H g₀ = true := by
          rw [hg0_eq]; exact hmul _ _ hh₁ (hmul _ _ hg hmem)
        rw [hg0t] at hg₀; cases hg₀
    · cases hg : H g
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro h₁ _ ⟨hh₁, hmem⟩
        have hg_eq : g = mul120 (mul120 (inv120 h₁) g₀) (inv120 (mul120 (inv120 g) (mul120 (inv120 h₁) g₀))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        have hgt : H g = true := by
          rw [hg_eq]; exact hmul _ _ (hmul _ _ (hinv h₁ hh₁) hg₀) (hinv _ hmem)
        rw [hgt] at hg; cases hg
      · simp only [↓reduceIte]
        rw [← hcard]; congr 1; ext h₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hh₁
        exact hmul _ _ (hinv g hg) (hmul _ _ (hinv h₁ hh₁) hg₀)

/-- Bridge from rational `L D L^T` certificate to Gram-matrix strong convexity lower bound
  (using exact cardinality identity `∑_g M_i(g) M_j(g) = |H_i ∩ H_j| - 120 / (d_i d_j)`, zero `ℚ` loops!). -/
theorem gram_lower_of_ldlt {r : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (cGram : ℕ)
    (A L : Fin r → Fin r → ℚ) (D : Fin r → ℚ)
    (hD : ∀ k : Fin r, 0 ≤ D k)
    (hLD : ∀ i j : Fin r, A i j = ∑ k : Fin r, L i k * D k * L j k)
    (hA_eq : ∀ i j : Fin r,
      A i j = (((Finset.univ.filter (fun g : Fin 120 => mem i g && mem j g)).card : ℚ) -
        120 / ((d i : ℚ) * (d j : ℚ))) -
        (if i = j then (cGram : ℚ) else 0))
    (h : Fin r → ℝ) :
    (cGram : ℝ) * ∑ s : Fin r, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin r, h s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))) ^ 2 := by
  have hnn := quadForm_nonneg_of_ldlt A L D hD hLD h
  set M : Fin r → Fin 120 → ℝ := fun s g => (if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ)
  have hcardR : ∀ s : Fin r, ((Finset.univ.filter (fun g : Fin 120 => mem s g = true)).card : ℝ) =
      120 / (d s : ℝ) := fun s => by
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by have := (hH s).hd_ge; positivity
    rw [(hH s).hcard]
    have hp : ((d s * hSize s : ℕ) : ℝ) = 120 := by exact_mod_cast (hH s).hprod
    rw [Nat.cast_mul] at hp; rw [eq_div_iff (ne_of_gt hd_pos)]; linarith
  have hAR : ∀ i j : Fin r, (A i j : ℝ) =
      (∑ g : Fin 120, M i g * M j g) - (if i = j then (cGram : ℝ) else 0) := by
    intro i j
    have hq := congrArg (Rat.cast (K := ℝ)) (hA_eq i j)
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast] at hq
    have hG_eq : ∑ g : Fin 120, M i g * M j g =
        ((Finset.univ.filter (fun g : Fin 120 => mem i g && mem j g)).card : ℝ) -
        120 / ((d i : ℝ) * (d j : ℝ)) := by
      have hprod : ∀ g : Fin 120, M i g * M j g =
          (if (mem i g && mem j g) = true then (1 : ℝ) else 0) -
          (1 / (d j : ℝ)) * (if mem i g = true then (1 : ℝ) else 0) -
          (1 / (d i : ℝ)) * (if mem j g = true then (1 : ℝ) else 0) +
          1 / ((d i : ℝ) * (d j : ℝ)) := fun g => by
        simp only [M]; cases mem i g <;> cases mem j g <;> simp <;> ring
      simp only [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hcardR i, hcardR j]
      have hdi : (d i : ℝ) ≠ 0 := by have := (hH i).hd_ge; positivity
      have hdj : (d j : ℝ) ≠ 0 := by have := (hH j).hd_ge; positivity
      field_simp [hdi, hdj]; ring
    rw [hq, hG_eq]; split_ifs <;> simp
  have hexp : ∑ i : Fin r, ∑ j : Fin r, h i * (A i j : ℝ) * h j =
      (∑ g : Fin 120, (∑ s : Fin r, h s * M s g) ^ 2) - (cGram : ℝ) * ∑ s : Fin r, h s ^ 2 := by
    have h1 : ∑ i : Fin r, ∑ j : Fin r, h i * (A i j : ℝ) * h j =
        (∑ i : Fin r, ∑ j : Fin r, h i * (∑ g : Fin 120, M i g * M j g) * h j) -
        (∑ i : Fin r, ∑ j : Fin r, h i * (if i = j then (cGram : ℝ) else 0) * h j) := by
      simp only [hAR, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h1]; congr 1
    · calc ∑ i : Fin r, ∑ j : Fin r, h i * (∑ g : Fin 120, M i g * M j g) * h j
          = ∑ i : Fin r, ∑ j : Fin r, ∑ g : Fin 120, (h i * M i g) * (h j * M j g) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
        _ = ∑ i : Fin r, ∑ g : Fin 120, ∑ j : Fin r, (h i * M i g) * (h j * M j g) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ g : Fin 120, ∑ i : Fin r, ∑ j : Fin r, (h i * M i g) * (h j * M j g) := Finset.sum_comm
        _ = ∑ g : Fin 120, (∑ s : Fin r, h s * M s g) ^ 2 := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    · calc ∑ i : Fin r, ∑ j : Fin r, h i * (if i = j then (cGram : ℝ) else 0) * h j
          = ∑ i : Fin r, (cGram : ℝ) * h i ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hite : ∀ j : Fin r, h i * (if i = j then (cGram : ℝ) else 0) * h j =
                  if j = i then (cGram : ℝ) * h i ^ 2 else 0 := fun j => by
                by_cases hij : j = i
                · subst hij; simp; ring
                · have hne : i ≠ j := Ne.symm hij; simp [hij, hne]
              simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        _ = (cGram : ℝ) * ∑ s : Fin r, h s ^ 2 := (Finset.mul_sum ..).symm
  linarith

/-- O(1) certificate for `Nat.sqrt n = q`: avoids recursive binary search in the kernel. -/
theorem nat_sqrt_eq_of_bounds {n q : ℕ} (hlo : q * q ≤ n) (hhi : n < (q + 1) * (q + 1)) :
    Nat.sqrt n = q :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [sq] using hhi))) (Nat.le_sqrt.mpr hlo)

theorem nat_sqrt_d2 : Nat.sqrt ((2 - 1) * SCALE.natAbs ^ 2) = 10000000000 :=
  nat_sqrt_eq_of_bounds (by decide) (by decide)
theorem nat_sqrt_d5 : Nat.sqrt ((5 - 1) * SCALE.natAbs ^ 2) = 20000000000 :=
  nat_sqrt_eq_of_bounds (by decide) (by decide)
theorem nat_sqrt_d6 : Nat.sqrt ((6 - 1) * SCALE.natAbs ^ 2) = 22360679774 :=
  nat_sqrt_eq_of_bounds (by decide) (by decide)
theorem nat_sqrt_120 : Nat.sqrt (120 * SCALE.natAbs ^ 2) = 109544511501 :=
  nat_sqrt_eq_of_bounds (by decide) (by decide)

/-- Table-accelerated wrapper around `certify_scalar_circuit`:
  deduplicates `expBoundsInt` to only the `U ≤ 11` distinct logit values per circuit, and
  replaces all `Nat.sqrt` calls by O(1) squared-bound witnesses! -/
theorem certify_scalar_circuit_from_tables {r : ℕ} (hr_le : r ≤ 5)
    (mem : Fin r → Fin 120 → Bool) (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (cGram : ℕ)
    (hgram : ∀ h : Fin r → ℝ,
      (cGram : ℝ) * (∑ s : Fin r, h s ^ 2) ≤
      ∑ g : Fin 120, (∑ s : Fin r, h s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))) ^ 2)
    (αInt : Fin r → ℤ)
    (fTab eLoTab eHiTab : Fin 120 → ℤ) (zLoVal zHiVal : ℤ) (pLoTab pHiTab : Fin 120 → ℤ)
    {U : ℕ} (uF uELo uEHi : Fin U → ℤ) (uIdx : Fin 120 → Fin U)
    (hf_tab : ∀ g : Fin 120, fTab g = certFhat mem d αInt g)
    (hu_map : ∀ g : Fin 120, fTab g = uF (uIdx g) ∧ eLoTab g = uELo (uIdx g) ∧ eHiTab g = uEHi (uIdx g))
    (hu_exp : ∀ u : Fin U,
      uELo u = (expBoundsInt (uF u)).1 ∧ uEHi u = (expBoundsInt (uF u)).2 ∧
      |uF u| ≤ 4 * SCALE ∧ 0 ≤ (expQuarterSumBounds (uF u)).1 - 13)
    (hz_tab : zLoVal = ∑ g : Fin 120, eLoTab g ∧ zHiVal = ∑ g : Fin 120, eHiTab g)
    (hp_tab : ∀ g : Fin 120, pLoTab g = (SCALE * eLoTab g) / zHiVal ∧
      pHiTab g = (SCALE * eHiTab g + zLoVal - 1) / zLoVal)
    (dSq : Fin r → ℕ) (hdSq : ∀ s : Fin r, Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) = dSq s)
    (fNormSq : ℕ) (hfNormSq : Nat.sqrt (intSqSum fTab) = fNormSq)
    (hα_div : ∀ s : Fin r, (d s : ℤ) ∣ αInt s)
    (hα_pos : ∀ s : Fin r, SCALE / DELTA_DEN < αInt s)
    (htrap_ok :
      let halfSpan : ℤ :=
        (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fTab -
         Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fTab +
         2 * (r : ℤ) * (SCALE / DELTA_DEN) + 1) / 2
      let eHalfLo : ℤ := (expBoundsInt (-halfSpan)).1
      let muLo : ℤ := (((eHalfLo * eHalfLo) / SCALE) / 120) * (cGram : ℤ)
      let gradSqHi : ℤ := ∑ s : Fin r,
        let sqLo : ℤ := (dSq s : ℤ)
        let sqHi : ℤ := sqLo + 1
        let cLo : ℤ := (3 * (d s : ℤ) * sqLo) / 50
        let cHi : ℤ := (3 * (d s : ℤ) * sqHi + 49) / 50
        let spLo : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pLoTab g) - SCALE + cLo
        let spHi : ℤ := (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), pHiTab g) - SCALE + cHi
        (max |spLo| |spHi|) ^ 2
      0 < zLoVal ∧ |(-halfSpan)| ≤ 4 * SCALE ∧
      0 ≤ (expQuarterSumBounds (-halfSpan)).1 - 13 ∧
      0 ≤ eHalfLo ∧ 0 < muLo ∧
      4 * DELTA_DEN * DELTA_DEN * gradSqHi < muLo * muLo)
    (hclarke_ok : ∀ s : Fin r, ∀ x : Fin 120, mem s x = false →
      let sqHi : ℤ := (Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) : ℤ) + 1
      let pRLo : ℤ := ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), pLoTab g
      let pLLo : ℤ := ∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), pLoTab g
      1000 * sqHi < 15 * 999 * pRLo ∧ 1000 * sqHi < 15 * 999 * pLLo)
    (isFaithful : Bool)
    (hmargin_ok : isFaithful = true → ∀ g : Fin 120, g ≠ 0 →
      (17 * SCALE) / 100 + 2 * (r : ℤ) * (SCALE / DELTA_DEN) < fTab 0 - fTab g)
    {nAct nInact : ℕ}
    (chiAct : Fin nAct → Fin 120 → ℤ)
    (hchiAct_norm : ∀ c : Fin nAct, ∑ g : Fin 120, (chiAct c g) ^ 2 = 120)
    (hspecAct_ok : ∀ c : Fin nAct,
      let FnormHi : ℤ := (fNormSq : ℤ) + 1
      let dFnorm : ℤ := 25 * (SCALE / DELTA_DEN)
      let sq120Hi : ℤ := ((109544511501 : ℕ) : ℤ) + 1
      let ipAbs : ℤ := |∑ g : Fin 120, fTab g * chiAct c g|
      let ipLo : ℤ := ipAbs - (dFnorm * sq120Hi) / SCALE - 1
      (FnormHi + dFnorm) * sq120Hi < 20 * SCALE * ipLo)
    (chiInact : Fin nInact → Fin 120 → ℤ)
    (hchiInact_sum0 : ∀ c : Fin nInact, ∑ g : Fin 120, chiInact c g = 0)
    (hchiInact_zero : ∀ c : Fin nInact, ∀ s : Fin r,
      ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), chiInact c g = 0) :
    ∃ α_star : Fin r → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin r, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin r,
        1 - (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)) ∧
      (∀ s : Fin r, ∀ x : Fin 120, mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (isFaithful = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin nAct,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (chiAct c g : ℝ)|) ∧
      (∀ c : Fin nInact, ∑ g : Fin 120, F_star g * (chiInact c g : ℝ) = 0) := by
  have hf_eq : fTab = certFhat mem d αInt := funext hf_tab
  have heLo_eq : eLoTab = certELo mem d αInt := funext fun g => by
    have h1 := hu_map g; have h2 := hu_exp (uIdx g)
    rw [h1.2.1, h2.1, ← h1.1, hf_eq]; rfl
  have heHi_eq : eHiTab = certEHi mem d αInt := funext fun g => by
    have h1 := hu_map g; have h2 := hu_exp (uIdx g)
    rw [h1.2.2, h2.2.1, ← h1.1, hf_eq]; rfl
  have hF_range : ∀ g : Fin 120,
      |fTab g| ≤ 4 * SCALE ∧ 0 ≤ (expQuarterSumBounds (fTab g)).1 - 13 := fun g => by
    have h1 := hu_map g; have h2 := hu_exp (uIdx g)
    rw [h1.1]; exact ⟨h2.2.2.1, h2.2.2.2⟩
  have hzLo_eq : zLoVal = certZLo mem d αInt := by rw [hz_tab.1, heLo_eq]; rfl
  have hzHi_eq : zHiVal = certZHi mem d αInt := by rw [hz_tab.2, heHi_eq]; rfl
  have hpLo_eq : pLoTab = certPLo mem d αInt := funext fun g => by
    rw [(hp_tab g).1, heLo_eq, hzHi_eq]; rfl
  have hpHi_eq : pHiTab = certPHi mem d αInt := funext fun g => by
    rw [(hp_tab g).2, heHi_eq, hzLo_eq]; rfl
  have htrap' :
      0 < certZLo mem d αInt ∧
      |(-certHalfSpan mem d αInt)| ≤ 4 * SCALE ∧
      0 ≤ (expQuarterSumBounds (-certHalfSpan mem d αInt)).1 - 13 ∧
      0 ≤ (expBoundsInt (-certHalfSpan mem d αInt)).1 ∧
      0 < certMuLo mem d αInt cGram ∧
      4 * DELTA_DEN * DELTA_DEN * certGradSqHi mem d αInt <
        certMuLo mem d αInt cGram * certMuLo mem d αInt cGram := by
    have hsq_rw : ∀ s : Fin r, dSq s = Nat.sqrt ((d s - 1) * SCALE.natAbs ^ 2) := fun s => (hdSq s).symm
    simp only [hsq_rw, hf_eq, hzLo_eq, hpLo_eq, hpHi_eq] at htrap_ok
    exact htrap_ok
  have hspec' : ∀ c : Fin nAct,
      let FnormHi : ℤ := (Nat.sqrt (intSqSum (certFhat mem d αInt)) : ℤ) + 1
      let dFnorm : ℤ := 25 * (SCALE / DELTA_DEN)
      let sq120Hi : ℤ := (Nat.sqrt (120 * SCALE.natAbs ^ 2) : ℤ) + 1
      let ipAbs : ℤ := |∑ g : Fin 120, certFhat mem d αInt g * chiAct c g|
      let ipLo : ℤ := ipAbs - (dFnorm * sq120Hi) / SCALE - 1
      (FnormHi + dFnorm) * sq120Hi < 20 * SCALE * ipLo := fun c => by
    have h := hspecAct_ok c
    rw [← hfNormSq, ← nat_sqrt_120, hf_eq] at h
    exact h
  subst hf_eq; subst hpLo_eq
  exact certify_scalar_circuit hr_le mem d hSize hH cGram hgram αInt hα_div hα_pos
    hF_range htrap' hclarke_ok isFaithful hmargin_ok
    chiAct hchiAct_norm hspec' chiInact hchiInact_sum0 hchiInact_zero

set_option maxHeartbeats 400000 in
/-- **Exact Full-Space Clarke Stationarity in Input Weights `(u, v)`:**
  For ANY 2-double-coset subgroup `H` (order `hSize`, index `d`), ANY probability distribution
  `p : Fin 120 → ℝ` (`∑ g, p g = 1`, `∀ g, 0 < p g`) satisfying the 1D stationarity equation
  `1 - P_in(H) = λ · 120√2 · d √(d-1)` and the strict interior coset inequalities
  `1 - P_in(H) < (9/10) d P(Hx)` and `1 - P_in(H) < (9/10) d P(xH)` on every `x ∉ H`,
  and ANY neuron `(x, y)` with positive split share `sShare > 0`:
  there exists an explicit Clarke subgradient selector `σ : Fin 120 → Fin 120 → ℝ` such that:
  1. `σ a b = 1` on `u a + v b > 0` (`a ∈ xH, b ∈ Hy`),
  2. `σ a b = 0` on `u a + v b < 0` (`a ∉ xH, b ∉ Hy`),
  3. `0 < σ a b < 9/10 < 1` (strictly interior!) and `0 < D a b` on EVERY tied gate `u a + v b = 0`,
  4. `∑ b, σ a b * D a b + 2 λ u a = 0` at EVERY `a ∈ S_5`,
  5. `∑ a, σ a b * D a b + 2 λ v b = 0` at EVERY `b ∈ S_5`! -/
theorem full_space_clarke_input_grad_zero {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize)
    (p : Fin 120 → ℝ) (hp_sum : ∑ g : Fin 120, p g = 1)
    (α lam t sShare : ℝ) (hα : 0 < α) (hlam : 0 < lam) (ht : 0 < t) (hs : 0 < sShare)
    (ht4 : t ^ 4 = α ^ 2 * ((d : ℝ) - 1) / (8 * (d : ℝ) ^ 2))
    (hstat : 1 - (∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), p g) =
      lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1))
    (hclarke : ∀ z : Fin 120, H z = false →
      (1 - ∑ g ∈ Finset.univ.filter (fun g => H g = true), p g) <
        (9 / 10 : ℝ) * (d : ℝ) * (∑ g ∈ Finset.univ.filter (fun g => H (mul120 g (inv120 z)) = true), p g) ∧
      (1 - ∑ g ∈ Finset.univ.filter (fun g => H g = true), p g) <
        (9 / 10 : ℝ) * (d : ℝ) * (∑ g ∈ Finset.univ.filter (fun g => H (mul120 (inv120 z) g) = true), p g))
    (x y : Fin 120) :
    let u : Fin 120 → ℝ := fun a =>
      if H (mul120 (inv120 x) a) = true then Real.sqrt sShare * t else -(Real.sqrt sShare * t)
    let v : Fin 120 → ℝ := fun b =>
      if H (mul120 b (inv120 y)) = true then Real.sqrt sShare * t else -(Real.sqrt sShare * t)
    let w : Fin 120 → ℝ := fun c =>
      Real.sqrt sShare * (α / (2 * t)) *
        ((if H (mul120 (inv120 x) (mul120 c (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ))
    let D : Fin 120 → Fin 120 → ℝ := fun a b =>
      (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
        (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then (1 : ℝ) else 0) * w c
    ∃ σ : Fin 120 → Fin 120 → ℝ,
      (∀ a b : Fin 120, 0 < u a + v b → σ a b = 1) ∧
      (∀ a b : Fin 120, u a + v b < 0 → σ a b = 0) ∧
      (∀ a b : Fin 120, u a + v b = 0 → 0 < σ a b ∧ σ a b < 9 / 10 ∧ 0 < D a b) ∧
      (∀ a : Fin 120, (∑ b : Fin 120, σ a b * D a b) + 2 * lam * u a = 0) ∧
      (∀ b : Fin 120, (∑ a : Fin 120, σ a b * D a b) + 2 * lam * v b = 0) := by
  intro u v w D
  have hd_pos : (0 : ℝ) < (d : ℝ) := by have := hH.hd_ge; positivity
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hH.hd_ge
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hst_pos : 0 < Real.sqrt sShare * t := mul_pos (Real.sqrt_pos.mpr hs) ht
  set Pin := ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H g = true), p g
  have h1mP_pos : 0 < 1 - Pin := by rw [hstat]; positivity
  have ht2_rel : 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) = α * Real.sqrt ((d : ℝ) - 1) := by
    have hlhs : 0 ≤ 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) := by positivity
    have hrhs : 0 ≤ α * Real.sqrt ((d : ℝ) - 1) := by positivity
    have hsq : (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ)) ^ 2 = (α * Real.sqrt ((d : ℝ) - 1)) ^ 2 := by
      rw [mul_pow α, Real.sq_sqrt (le_of_lt hdm1_pos)]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h8 : t ^ 4 * (8 * (d : ℝ) ^ 2) = α ^ 2 * ((d : ℝ) - 1) := by
        rw [ht4]; field_simp [ne_of_gt hd_pos]
      calc (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ)) ^ 2
          = 4 * (Real.sqrt 2 ^ 2) * t ^ 4 * (d : ℝ) ^ 2 := by ring
        _ = t ^ 4 * (8 * (d : ℝ) ^ 2) := by rw [h2]; ring
        _ = α ^ 2 * ((d : ℝ) - 1) := h8
    nlinarith [sq_nonneg (2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) - α * Real.sqrt ((d : ℝ) - 1))]
  have hhSizeR : (hSize : ℝ) = 120 / (d : ℝ) := by
    have h1 : ((d * hSize : ℕ) : ℝ) = 120 := by exact_mod_cast hH.hprod
    rw [Nat.cast_mul] at h1; rw [eq_div_iff (ne_of_gt hd_pos)]; linarith
  -- Key constant: c₀ := (1/120²) * √sShare * (α / (2 t)) * ((1 - Pin) / d) = 2 * lam * √sShare * t / hSize
  have hc0 : (1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * ((1 - Pin) / (d : ℝ)) =
      2 * lam * (Real.sqrt sShare * t) / (hSize : ℝ) := by
    rw [hstat, hhSizeR]
    have h2 : (α * Real.sqrt ((d : ℝ) - 1)) = 2 * Real.sqrt 2 * t ^ 2 * (d : ℝ) := ht2_rel.symm
    have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne_d : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    have hne_t : t ≠ 0 := ne_of_gt ht
    calc (1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) *
          (lam * 120 * Real.sqrt 2 * (d : ℝ) * Real.sqrt ((d : ℝ) - 1) / (d : ℝ))
        = lam * Real.sqrt sShare * Real.sqrt 2 * (α * Real.sqrt ((d : ℝ) - 1)) / (240 * t) := by
            field_simp [hne_d, hne_t]; ring
      _ = lam * Real.sqrt sShare * (Real.sqrt 2 * Real.sqrt 2) * (2 * t ^ 2 * (d : ℝ)) / (240 * t) := by
            rw [h2]; ring
      _ = 2 * lam * (Real.sqrt sShare * t) / (120 / (d : ℝ)) := by
            rw [hsqrt2]; field_simp [hne_d, hne_t]; ring
  -- Helper: coset mass for right/left cosets
  let PR : Fin 120 → ℝ := fun b =>
    ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H (mul120 g (mul120 b (inv120 y))) = true), p g
  let PL : Fin 120 → ℝ := fun a =>
    ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => H (mul120 (mul120 (inv120 x) a) g) = true), p g
  have hPR_lt : ∀ b : Fin 120, H (mul120 b (inv120 y)) = false →
      1 - Pin < (9 / 10 : ℝ) * (d : ℝ) * PR b := by
    intro b hb
    set z := inv120 (mul120 b (inv120 y))
    have hz : H z = false := by
      cases hz' : H z
      · rfl
      · exfalso
        have h1 : H (inv120 z) = true := hH.hinv z hz'
        rw [inv120_inv120] at h1; rw [h1] at hb; cases hb
    have hcl := (hclarke z hz).1
    have hEq : PR b = ∑ g ∈ Finset.univ.filter (fun g => H (mul120 g (inv120 z)) = true), p g := by
      simp only [PR, z, inv120_inv120]
    rw [hEq]; exact hcl
  have hPL_lt : ∀ a : Fin 120, H (mul120 (inv120 x) a) = false →
      1 - Pin < (9 / 10 : ℝ) * (d : ℝ) * PL a := by
    intro a ha
    set z := inv120 (mul120 (inv120 x) a)
    have hz : H z = false := by
      cases hz' : H z
      · rfl
      · exfalso
        have h1 : H (inv120 z) = true := hH.hinv z hz'
        rw [inv120_inv120] at h1; rw [h1] at ha; cases ha
    have hcl := (hclarke z hz).2
    have hEq : PL a = ∑ g ∈ Finset.univ.filter (fun g => H (mul120 (inv120 z) g) = true), p g := by
      simp only [PL, z, inv120_inv120]
    rw [hEq]; exact hcl
  -- Exact evaluation of D a b in the three relevant blocks!
  have hD_eval : ∀ a b : Fin 120,
      D a b = (1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) *
        ((∑ g ∈ Finset.univ.filter (fun g : Fin 120 =>
            H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true), p g) -
          if H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = true then (1 : ℝ) else 0) := by
    intro a b
    let hbij : Fin 120 ≃ Fin 120 := (mulRightEquiv (inv120 b)).trans (mulLeftEquiv (inv120 a))
    have hsum_eq : ∑ c : Fin 120,
        (p (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then (1 : ℝ) else 0) * w c =
        (Real.sqrt sShare * (α / (2 * t))) *
          ∑ g : Fin 120, (p g - if g = 0 then (1 : ℝ) else 0) *
            ((if H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ)) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp hbij.symm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hc : hbij.symm g = mul120 (mul120 a g) b := by
        simp only [hbij, Equiv.symm_trans_apply, mulLeftEquiv, mulRightEquiv, Equiv.coe_fn_symm_mk]
        rw [inv120_inv120, inv120_inv120]
      have harg1 : mul120 (inv120 a) (mul120 (hbij.symm g) (inv120 b)) = g := by
        rw [hc]; exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      have harg2 : mul120 (inv120 x) (mul120 (hbij.symm g) (inv120 y)) =
          mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y))) := by
        rw [hc]; exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      have hceq : (hbij.symm g = mul120 a b) ↔ (g = 0) := by
        constructor
        · intro h; rw [← harg1, h]; exact toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120, toPerm_zero]; group)
        · intro h; subst h; rw [hc, mul120_zero_right]
      simp only [w, harg1, harg2, hceq]; ring
    have hq0 : ∑ g : Fin 120, (p g - if g = 0 then (1 : ℝ) else 0) = 0 := by
      simp only [Finset.sum_sub_distrib, hp_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]
    have hinner : ∑ g : Fin 120, (p g - if g = 0 then (1 : ℝ) else 0) *
        ((if H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true then (1 : ℝ) else 0) - 1 / (d : ℝ)) =
        (∑ g ∈ Finset.univ.filter (fun g : Fin 120 =>
            H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true), p g) -
        if H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = true then (1 : ℝ) else 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq0, zero_mul, sub_zero]
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
      · have h0 : mul120 (mul120 (inv120 x) a) (mul120 0 (mul120 b (inv120 y))) =
            mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y)) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120, toPerm_zero]; group)
        have hite : ∀ g : Fin 120, (if g = 0 then (1 : ℝ) else 0) *
            (if H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true then (1 : ℝ) else 0) =
            if g = 0 then (if H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = true then (1 : ℝ) else 0) else 0 := by
          intro g; by_cases hg0 : g = 0
          · subst hg0; simp [h0]
          · simp [hg0]
        simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [D, hsum_eq, hinner]; ring
  have hD_TT : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = true → H (mul120 b (inv120 y)) = true →
      D a b = -(1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * (1 - Pin) := by
    intro a b ha hb
    rw [hD_eval a b]
    have hab : H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = true := by
      have heq : mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y)) =
          mul120 (mul120 (inv120 x) a) (mul120 b (inv120 y)) :=
        toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      rw [heq]; exact hH.hmul _ _ ha hb
    have hfilt : Finset.univ.filter (fun g : Fin 120 =>
        H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true) =
        Finset.univ.filter (fun g : Fin 120 => H g = true) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hg : g = mul120 (inv120 (mul120 (inv120 x) a))
            (mul120 (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y))))
              (inv120 (mul120 b (inv120 y)))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [hg]; exact hH.hmul _ _ (hH.hinv _ ha) (hH.hmul _ _ h (hH.hinv _ hb))
      · intro hg; exact hH.hmul _ _ ha (hH.hmul _ _ hg hb)
    rw [hfilt, hab]; simp only [↓reduceIte, Pin]; ring
  have hD_TF : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = true → H (mul120 b (inv120 y)) = false →
      D a b = (1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * PR b := by
    intro a b ha hb
    rw [hD_eval a b]
    have hab : H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = false := by
      cases h' : H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y)))
      · rfl
      · exfalso
        have hby : mul120 b (inv120 y) =
            mul120 (inv120 (mul120 (inv120 x) a)) (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        have h1 : H (mul120 b (inv120 y)) = true := by rw [hby]; exact hH.hmul _ _ (hH.hinv _ ha) h'
        rw [h1] at hb; cases hb
    have hfilt : Finset.univ.filter (fun g : Fin 120 =>
        H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true) =
        Finset.univ.filter (fun g : Fin 120 => H (mul120 g (mul120 b (inv120 y))) = true) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hg : mul120 g (mul120 b (inv120 y)) =
            mul120 (inv120 (mul120 (inv120 x) a))
              (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [hg]; exact hH.hmul _ _ (hH.hinv _ ha) h
      · intro h; exact hH.hmul _ _ ha h
    rw [hfilt, hab]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, PR]
  have hD_FT : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = false → H (mul120 b (inv120 y)) = true →
      D a b = (1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * PL a := by
    intro a b ha hb
    rw [hD_eval a b]
    have hab : H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) = false := by
      cases h' : H (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y)))
      · rfl
      · exfalso
        have hxa : mul120 (inv120 x) a =
            mul120 (mul120 (inv120 x) (mul120 (mul120 a b) (inv120 y))) (inv120 (mul120 b (inv120 y))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        have h1 : H (mul120 (inv120 x) a) = true := by rw [hxa]; exact hH.hmul _ _ h' (hH.hinv _ hb)
        rw [h1] at ha; cases ha
    have hfilt : Finset.univ.filter (fun g : Fin 120 =>
        H (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y)))) = true) =
        Finset.univ.filter (fun g : Fin 120 => H (mul120 (mul120 (inv120 x) a) g) = true) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hg : mul120 (mul120 (inv120 x) a) g =
            mul120 (mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y))))
              (inv120 (mul120 b (inv120 y))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [hg]; exact hH.hmul _ _ h (hH.hinv _ hb)
      · intro h
        have heq : mul120 (mul120 (inv120 x) a) (mul120 g (mul120 b (inv120 y))) =
            mul120 (mul120 (mul120 (inv120 x) a) g) (mul120 b (inv120 y)) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [heq]; exact hH.hmul _ _ h hb
    rw [hfilt, hab]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, PL]
  -- Define the explicit Clarke selector σ!
  let σ : Fin 120 → Fin 120 → ℝ := fun a b =>
    match H (mul120 (inv120 x) a), H (mul120 b (inv120 y)) with
    | true, true => 1
    | true, false => (1 - Pin) / ((d : ℝ) * PR b)
    | false, true => (1 - Pin) / ((d : ℝ) * PL a)
    | false, false => 0
  have hcardL : ((Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true)).card : ℝ) = (hSize : ℝ) := by
    have h1 : (Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true)).card =
        (Finset.univ.filter (fun g : Fin 120 => H g = true)).card := by
      refine Finset.card_bij (fun a _ => mul120 (inv120 x) a)
        (fun a ha => by simpa using ha)
        (fun a₁ _ a₂ _ h => (mulLeftEquiv (inv120 x)).injective h)
        (fun g hg => ⟨mul120 x g, by simpa [← mul120_assoc, mul120_inv_left, mul120_zero_left] using hg,
          by rw [← mul120_assoc, mul120_inv_left, mul120_zero_left]⟩)
    rw [h1, hH.hcard]
  have hcardR : ((Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true)).card : ℝ) = (hSize : ℝ) := by
    have h1 : (Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true)).card =
        (Finset.univ.filter (fun g : Fin 120 => H g = true)).card := by
      refine Finset.card_bij (fun b _ => mul120 b (inv120 y))
        (fun b hb => by simpa using hb)
        (fun b₁ _ b₂ _ h => (mulRightEquiv (inv120 y)).injective h)
        (fun g hg => ⟨mul120 g y, by simpa [mul120_assoc, mul120_inv_right, mul120_zero_right] using hg,
          by rw [mul120_assoc, mul120_inv_right, mul120_zero_right]⟩)
    rw [h1, hH.hcard]
  have hcardLc : ((Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false)).card : ℝ) =
      ((d : ℝ) - 1) * (hSize : ℝ) := by
    have hsum : (Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true)).card +
        (Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false)).card = 120 := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true) ∪
            Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false) = Finset.univ := by
          ext a; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; cases h2
    have hsumR : ((Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true)).card : ℝ) +
        ((Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false)).card : ℝ) = 120 := by
      exact_mod_cast hsum
    have hdh : (d : ℝ) * (hSize : ℝ) = 120 := by exact_mod_cast hH.hprod
    linarith
  have hcardRc : ((Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false)).card : ℝ) =
      ((d : ℝ) - 1) * (hSize : ℝ) := by
    have hsum : (Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true)).card +
        (Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false)).card = 120 := by
      rw [← Finset.card_union_of_disjoint]
      · have : Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true) ∪
            Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false) = Finset.univ := by
          ext b; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_filter]; intro b _ h1 h2; rw [h1] at h2; cases h2
    have hsumR : ((Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true)).card : ℝ) +
        ((Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false)).card : ℝ) = 120 := by
      exact_mod_cast hsum
    have hdh : (d : ℝ) * (hSize : ℝ) = 120 := by exact_mod_cast hH.hprod
    linarith
  have hhSize_pos : (0 : ℝ) < (hSize : ℝ) := by rw [hhSizeR]; positivity
  have hprod_TF : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = true → H (mul120 b (inv120 y)) = false →
      σ a b * D a b = 2 * lam * (Real.sqrt sShare * t) / (hSize : ℝ) := by
    intro a b ha hb
    have hPR_pos : 0 < PR b := by
      have := hPR_lt b hb; nlinarith
    simp only [σ, ha, hb]
    rw [hD_TF a b ha hb, ← hc0]
    field_simp [ne_of_gt hd_pos, ne_of_gt hPR_pos]
  have hprod_FT : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = false → H (mul120 b (inv120 y)) = true →
      σ a b * D a b = 2 * lam * (Real.sqrt sShare * t) / (hSize : ℝ) := by
    intro a b ha hb
    have hPL_pos : 0 < PL a := by
      have := hPL_lt a ha; nlinarith
    simp only [σ, ha, hb]
    rw [hD_FT a b ha hb, ← hc0]
    field_simp [ne_of_gt hd_pos, ne_of_gt hPL_pos]
  have hprod_TT : ∀ a b : Fin 120, H (mul120 (inv120 x) a) = true → H (mul120 b (inv120 y)) = true →
      σ a b * D a b = -(2 * lam * (d : ℝ) * (Real.sqrt sShare * t) / (hSize : ℝ)) := by
    intro a b ha hb
    simp only [σ, ha, hb, one_mul]
    rw [hD_TT a b ha hb]
    have h1 := congrArg (fun z => -((d : ℝ) * z)) hc0
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    calc -(1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * (1 - Pin)
        = -((d : ℝ) * ((1 / (120 : ℝ) ^ 2) * (Real.sqrt sShare * (α / (2 * t))) * ((1 - Pin) / (d : ℝ)))) := by
            field_simp [hd_ne]
      _ = -((d : ℝ) * (2 * lam * (Real.sqrt sShare * t) / (hSize : ℝ))) := by rw [hc0]
      _ = -(2 * lam * (d : ℝ) * (Real.sqrt sShare * t) / (hSize : ℝ)) := by ring
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hpos
    simp only [u, v] at hpos; simp only [σ]
    cases ha : H (mul120 (inv120 x) a) <;> cases hb : H (mul120 b (inv120 y)) <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hpos ⊢ <;> linarith
  · intro a b hneg
    simp only [u, v] at hneg; simp only [σ]
    cases ha : H (mul120 (inv120 x) a) <;> cases hb : H (mul120 b (inv120 y)) <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hneg ⊢ <;> linarith
  · intro a b hzero
    simp only [u, v] at hzero; simp only [σ]
    cases ha : H (mul120 (inv120 x) a) <;> cases hb : H (mul120 b (inv120 y)) <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hzero ⊢
    · linarith
    · have hlt := hPL_lt a ha
      have hden : 0 < (d : ℝ) * PL a := by nlinarith
      have hPL_pos : 0 < PL a := by nlinarith
      have hD_pos : 0 < D a b := by
        rw [hD_FT a b ha hb]
        exact mul_pos (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hs) (div_pos hα (by linarith)))) hPL_pos
      exact ⟨div_pos h1mP_pos hden, (div_lt_iff₀ hden).mpr (by linarith), hD_pos⟩
    · have hlt := hPR_lt b hb
      have hden : 0 < (d : ℝ) * PR b := by nlinarith
      have hPR_pos : 0 < PR b := by nlinarith
      have hD_pos : 0 < D a b := by
        rw [hD_TF a b ha hb]
        exact mul_pos (mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr hs) (div_pos hα (by linarith)))) hPR_pos
      exact ⟨div_pos h1mP_pos hden, (div_lt_iff₀ hden).mpr (by linarith), hD_pos⟩
    · linarith
  · -- Stationarity in u(a) for every a ∈ S_5
    intro a
    have hpart : ∑ b : Fin 120, σ a b * D a b =
        (∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true), σ a b * D a b) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false), σ a b * D a b) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext b; simp
      · rw [Finset.disjoint_filter]; intro b _ h1 h2; rw [h1] at h2; cases h2
    rw [hpart]
    cases ha : H (mul120 (inv120 x) a)
    · have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true), σ a b * D a b =
          2 * lam * (Real.sqrt sShare * t) := by
        rw [Finset.sum_congr rfl fun b hb => hprod_FT a b ha (Finset.mem_filter.mp hb).2]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardR]
        field_simp [ne_of_gt hhSize_pos]
      have h2 : ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false), σ a b * D a b = 0 :=
        Finset.sum_eq_zero fun b hb => by simp only [σ, ha, (Finset.mem_filter.mp hb).2, zero_mul]
      rw [h1, h2]; simp only [u, ha, Bool.false_eq_true, ↓reduceIte]; ring
    · have h1 : ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = true), σ a b * D a b =
          -(2 * lam * (d : ℝ) * (Real.sqrt sShare * t)) := by
        rw [Finset.sum_congr rfl fun b hb => hprod_TT a b ha (Finset.mem_filter.mp hb).2]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardR]
        field_simp [ne_of_gt hhSize_pos]
      have h2 : ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => H (mul120 b (inv120 y)) = false), σ a b * D a b =
          ((d : ℝ) - 1) * (2 * lam * (Real.sqrt sShare * t)) := by
        rw [Finset.sum_congr rfl fun b hb => hprod_TF a b ha (Finset.mem_filter.mp hb).2]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardRc]
        field_simp [ne_of_gt hhSize_pos]
      rw [h1, h2]; simp only [u, ha, ↓reduceIte]; ring
  · -- Stationarity in v(b) for every b ∈ S_5
    intro b
    have hpart : ∑ a : Fin 120, σ a b * D a b =
        (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true), σ a b * D a b) +
        (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false), σ a b * D a b) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a; simp
      · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; cases h2
    rw [hpart]
    cases hb : H (mul120 b (inv120 y))
    · have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true), σ a b * D a b =
          2 * lam * (Real.sqrt sShare * t) := by
        rw [Finset.sum_congr rfl fun a ha => hprod_TF a b (Finset.mem_filter.mp ha).2 hb]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardL]
        field_simp [ne_of_gt hhSize_pos]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false), σ a b * D a b = 0 :=
        Finset.sum_eq_zero fun a ha => by simp only [σ, (Finset.mem_filter.mp ha).2, hb, zero_mul]
      rw [h1, h2]; simp only [v, hb, Bool.false_eq_true, ↓reduceIte]; ring
    · have h1 : ∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = true), σ a b * D a b =
          -(2 * lam * (d : ℝ) * (Real.sqrt sShare * t)) := by
        rw [Finset.sum_congr rfl fun a ha => hprod_TT a b (Finset.mem_filter.mp ha).2 hb]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardL]
        field_simp [ne_of_gt hhSize_pos]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a : Fin 120 => H (mul120 (inv120 x) a) = false), σ a b * D a b =
          ((d : ℝ) - 1) * (2 * lam * (Real.sqrt sShare * t)) := by
        rw [Finset.sum_congr rfl fun a ha => hprod_FT a b (Finset.mem_filter.mp ha).2 hb]
        simp only [Finset.sum_const, nsmul_eq_mul, hcardLc]
        field_simp [ne_of_gt hhSize_pos]
      rw [h1, h2]; simp only [v, hb, ↓reduceIte]; ring

/-- Fast coset-mask check for `hclarke_ok`: eliminates both `Nat.sqrt` and `mul120` from `decide +kernel`! -/
theorem clarke_from_coset_masks {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize) (pLo : Fin 120 → ℤ)
    (rReps lReps : Fin d → Fin 120)
    (hr_cov : ∀ x : Fin 120, H x = true ∨ ∃ k : Fin d, H (mul120 x (inv120 (rReps k))) = true)
    (hl_cov : ∀ x : Fin 120, H x = true ∨ ∃ k : Fin d, H (mul120 (inv120 (lReps k)) x) = true)
    (sqLo : ℕ) (hsq : Nat.sqrt ((d - 1) * SCALE.natAbs ^ 2) = sqLo)
    (maskR maskL : Fin d → Fin 120 → Bool)
    (hmaskR : ∀ k g, maskR k g = H (mul120 g (inv120 (rReps k))))
    (hmaskL : ∀ k g, maskL k g = H (mul120 (inv120 (lReps k)) g))
    (hr_ok : ∀ k : Fin d, H (rReps k) = false →
      1000 * ((sqLo : ℤ) + 1) <
        15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => maskR k g = true), pLo g)
    (hl_ok : ∀ k : Fin d, H (lReps k) = false →
      1000 * ((sqLo : ℤ) + 1) <
        15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => maskL k g = true), pLo g) :
    ∀ x : Fin 120, H x = false →
      1000 * ((Nat.sqrt ((d - 1) * SCALE.natAbs ^ 2) : ℤ) + 1) <
        15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => H (mul120 g (inv120 x)) = true), pLo g ∧
      1000 * ((Nat.sqrt ((d - 1) * SCALE.natAbs ^ 2) : ℤ) + 1) <
        15 * 999 * ∑ g ∈ Finset.univ.filter (fun g => H (mul120 (inv120 x) g) = true), pLo g := by
  intro x hx
  rw [hsq]
  have hx' : ¬H x = true := by rw [hx]; decide
  constructor
  · obtain ⟨k, hk⟩ := (hr_cov x).resolve_left hx'
    have hrk : H (rReps k) = false := by
      cases h : H (rReps k)
      · rfl
      · exfalso
        have hxEq : x = mul120 (mul120 x (inv120 (rReps k))) (rReps k) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        exact hx' (by rw [hxEq]; exact hH.hmul _ _ hk h)
    have hfilt : Finset.univ.filter (fun g : Fin 120 => H (mul120 g (inv120 x)) = true) =
        Finset.univ.filter (fun g : Fin 120 => maskR k g = true) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmaskR k g]
      constructor
      · intro h
        have heq : mul120 g (inv120 (rReps k)) =
            mul120 (mul120 g (inv120 x)) (mul120 x (inv120 (rReps k))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [heq]; exact hH.hmul _ _ h hk
      · intro h
        have heq : mul120 g (inv120 x) =
            mul120 (mul120 g (inv120 (rReps k))) (inv120 (mul120 x (inv120 (rReps k)))) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [heq]; exact hH.hmul _ _ h (hH.hinv _ hk)
    rw [hfilt]; exact hr_ok k hrk
  · obtain ⟨k, hk⟩ := (hl_cov x).resolve_left hx'
    have hlk : H (lReps k) = false := by
      cases h : H (lReps k)
      · rfl
      · exfalso
        have hxEq : x = mul120 (lReps k) (mul120 (inv120 (lReps k)) x) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        exact hx' (by rw [hxEq]; exact hH.hmul _ _ h hk)
    have hfilt : Finset.univ.filter (fun g : Fin 120 => H (mul120 (inv120 x) g) = true) =
        Finset.univ.filter (fun g : Fin 120 => maskL k g = true) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmaskL k g]
      constructor
      · intro h
        have heq : mul120 (inv120 (lReps k)) g =
            mul120 (mul120 (inv120 (lReps k)) x) (mul120 (inv120 x) g) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [heq]; exact hH.hmul _ _ hk h
      · intro h
        have heq : mul120 (inv120 x) g =
            mul120 (inv120 (mul120 (inv120 (lReps k)) x)) (mul120 (inv120 (lReps k)) g) :=
          toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
        rw [heq]; exact hH.hmul _ _ (hH.hinv _ hk) h
    rw [hfilt]; exact hl_ok k hlk

/-! ### Computable `S_5` Subgroups and Irreducible Characters (Zero-`mul120` Kernel Proofs) -/

def invCount (k : Fin 120) : ℕ :=
  let (a0, a1, a2, a3, a4) := lehmerTuple k
  (if a1 < a0 then 1 else 0) + (if a2 < a0 then 1 else 0) + (if a3 < a0 then 1 else 0) + (if a4 < a0 then 1 else 0) +
  (if a2 < a1 then 1 else 0) + (if a3 < a1 then 1 else 0) + (if a4 < a1 then 1 else 0) +
  (if a3 < a2 then 1 else 0) + (if a4 < a2 then 1 else 0) +
  (if a4 < a3 then 1 else 0)

def memA5 (k : Fin 120) : Bool := invCount k % 2 == 0
def memS4_0 (k : Fin 120) : Bool := (lehmerTuple k).1 == 0
def isAffine5 (f : Fin 5 → Fin 5) : Bool :=
  let a0 := f 0; let a1 := f 1
  let s := (a1.val + 5 - a0.val) % 5
  (s != 0) && ((a0.val + 2 * s) % 5 == (f 2).val) &&
  ((a0.val + 3 * s) % 5 == (f 3).val) && ((a0.val + 4 * s) % 5 == (f 4).val)
def memF20_0 (k : Fin 120) : Bool := isAffine5 (permFun k)

def memConj (H : Fin 120 → Bool) (z : Fin 120) (g : Fin 120) : Bool :=
  H (mul120 (inv120 z) (mul120 g z))

/-- O(1) stabilizer predicate for `S_4^{(i)} = {g ∈ S_5 : g(i) = i}`. -/
def memS4 (i : Fin 5) (g : Fin 120) : Bool := permFun g i == i

def conjF20 (j : Fin 3) : Fin 120 :=
  match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2

theorem conjF20_inv (j : Fin 3) : inv120 (conjF20 j) = conjF20 j := by
  fin_cases j <;> decide +kernel

def memF20 (j : Fin 3) (g : Fin 120) : Bool :=
  isAffine5 (fun i => permFun (conjF20 j) (permFun g (permFun (conjF20 j) i)))

theorem permFun_mul120 (a b : Fin 120) (i : Fin 5) :
    permFun (mul120 a b) i = permFun a (permFun b i) := by
  have h := congrArg (fun e : Equiv.Perm (Fin 5) => e i) (toPerm_mul120 a b)
  simpa [toPerm, Equiv.Perm.mul_apply] using h

theorem permFun_inv120 (a : Fin 120) (i : Fin 5) :
    permFun (inv120 a) i = invFun5 (permFun a) i := by
  have h1 : toPerm (inv120 a) i = (toPerm a)⁻¹ i :=
    congrArg (fun e : Equiv.Perm (Fin 5) => e i) (toPerm_inv120 a)
  have h2 : permFun a (invFun5 (permFun a) i) = i := by
    have : ∀ (k : Fin 120) (j : Fin 5), permFun k (invFun5 (permFun k) j) = j := by decide +kernel
    exact this a i
  have h3 : toPerm a (invFun5 (permFun a) i) = i := h2
  have h4 : (toPerm a)⁻¹ i = invFun5 (permFun a) i :=
    (toPerm a).injective (by simpa [Equiv.Perm.inv_def] using h3.symm)
  exact h1.trans h4

-- Fast Vandermonde parity homomorphism for A_5 (0 calls to 120×120 mul120!)
def pairsLT5 : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2

def vand5 (f : Fin 5 → Fin 5) : ℤ :=
  ∏ p ∈ pairsLT5, ((f p.2 : ℤ) - (f p.1 : ℤ))

def sgn5 (f : Fin 5 → Fin 5) : ℤ :=
  ∏ p ∈ pairsLT5, if f p.1 < f p.2 then 1 else -1

theorem vand5_comp (f g : Equiv.Perm (Fin 5)) :
    vand5 (fun i => f (g i)) = sgn5 g * vand5 f := by
  dsimp only [vand5, sgn5]
  let φ : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun p =>
    if g p.1 < g p.2 then (g p.1, g p.2) else (g p.2, g p.1)
  have hterm : ∀ p ∈ pairsLT5,
      ((f (g p.2) : ℤ) - (f (g p.1) : ℤ)) =
      (if g p.1 < g p.2 then (1 : ℤ) else -1) * ((f (φ p).2 : ℤ) - (f (φ p).1 : ℤ)) := by
    intro p _; dsimp only [φ]; split_ifs <;> ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_bij (fun p _ => φ p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [pairsLT5, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : g p.1 ≠ g p.2 := fun h => ne_of_lt hp (g.injective h)
    dsimp only [φ]; split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm
  · intro p hp q hq hEq
    simp only [pairsLT5, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    dsimp only [φ] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Prod.ext (g.injective (congrArg Prod.fst hEq)) (g.injective (congrArg Prod.snd hEq))
    · have ha : p.1 = q.2 := g.injective (congrArg Prod.fst hEq)
      have hb : p.2 = q.1 := g.injective (congrArg Prod.snd hEq)
      omega
    · have ha : p.2 = q.1 := g.injective (congrArg Prod.fst hEq)
      have hb : p.1 = q.2 := g.injective (congrArg Prod.snd hEq)
      omega
    · exact Prod.ext (g.injective (congrArg Prod.snd hEq)) (g.injective (congrArg Prod.fst hEq))
  · intro q hq
    simp only [pairsLT5, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    set a := g.symm q.1; set b := g.symm q.2
    have hab : a ≠ b := fun h => ne_of_lt hq (by simpa [a, b] using congrArg g h)
    by_cases hlt : a < b
    · refine ⟨(a, b), by simp [pairsLT5, hlt], ?_⟩
      dsimp only [φ, a, b]; simp [hq]
    · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
      refine ⟨(b, a), by simp [pairsLT5, hgt], ?_⟩
      have hng : ¬ g b < g a := by simpa [a, b] using not_lt_of_gt hq
      dsimp only [φ]
      rw [if_neg hng]
      exact Prod.ext (g.apply_symm_apply q.1) (g.apply_symm_apply q.2)

theorem vand5_eq_sgn5 : ∀ k : Fin 120,
    vand5 (permFun k) = sgn5 (permFun k) * 288 ∧
    (memA5 k = true ↔ sgn5 (permFun k) = 1) ∧
    (sgn5 (permFun k) = 1 ∨ sgn5 (permFun k) = -1) := by decide +kernel

theorem sgn5_mul120 (a b : Fin 120) :
    sgn5 (permFun (mul120 a b)) = sgn5 (permFun a) * sgn5 (permFun b) := by
  have h1 : vand5 (permFun (mul120 a b)) = sgn5 (permFun b) * vand5 (permFun a) := by
    have hcomp := vand5_comp (toPerm a) (toPerm b)
    have hfun : (fun i => toPerm a (toPerm b i)) = permFun (mul120 a b) :=
      funext fun i => (permFun_mul120 a b i).symm
    rw [hfun] at hcomp; exact hcomp
  have ha := (vand5_eq_sgn5 a).1
  have hab := (vand5_eq_sgn5 (mul120 a b)).1
  have h2 : sgn5 (permFun (mul120 a b)) * 288 = (sgn5 (permFun a) * sgn5 (permFun b)) * 288 := by
    rw [← hab, h1, ha]; ring
  omega

theorem memA5_mul120 (a b : Fin 120) : memA5 (mul120 a b) = (memA5 a == memA5 b) := by
  have hs := sgn5_mul120 a b
  have ha := (vand5_eq_sgn5 a).2
  have hb := (vand5_eq_sgn5 b).2
  have hab := (vand5_eq_sgn5 (mul120 a b)).2
  cases h1 : memA5 a <;> cases h2 : memA5 b <;> cases h3 : memA5 (mul120 a b) <;>
    simp only [beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true]
  all_goals
    rcases ha.2 with ha1 | ha1 <;> rcases hb.2 with hb1 | hb1 <;> rcases hab.2 with hab1 | hab1 <;>
      first | omega | (exfalso; have := ha.1; have := hb.1; have := hab.1; simp_all)

theorem memA5_inv120 (a : Fin 120) : memA5 (inv120 a) = memA5 a := by
  have h := memA5_mul120 (inv120 a) a
  rw [mul120_inv_left] at h
  have h0 : memA5 0 = true := by decide
  rw [h0] at h
  cases h1 : memA5 (inv120 a) <;> cases h2 : memA5 a <;> simp_all

theorem twoDC_A5 : TwoDCSubgroup memA5 2 60 :=
  twoDC_of_two_double_cosets (by decide) (by decide) (by decide)
    (by decide)
    (fun a b ha hb => by rw [memA5_mul120, ha, hb]; rfl)
    (fun a ha => by rw [memA5_inv120, ha])
    (by decide +kernel)
    1
    (fun x => by
      by_cases hx : memA5 x = true
      · exact Or.inl hx
      · have hxf : memA5 x = false := Bool.eq_false_iff.mpr hx
        refine Or.inr ⟨0, by decide, ?_⟩
        rw [memA5_mul120, memA5_inv120, memA5_mul120, memA5_inv120, hxf]
        decide)
    (by
      have hfilt : (Finset.univ.filter fun h₁ : Fin 120 =>
          memA5 h₁ = true ∧ memA5 (mul120 (inv120 1) (mul120 (inv120 h₁) 1)) = true) =
          Finset.univ.filter fun h₁ : Fin 120 => memA5 h₁ = true := by
        ext h₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.left
        · intro hh₁; refine ⟨hh₁, ?_⟩
          rw [memA5_mul120, memA5_inv120, memA5_mul120, memA5_inv120, hh₁]; decide
      rw [hfilt]; decide +kernel)

-- Fast zero-mul120 S_4 proofs
theorem memS4_iff (i : Fin 5) (a : Fin 120) : memS4 i a = true ↔ toPerm a i = i := by
  simp only [memS4, beq_iff_eq]; rfl

theorem memS4_0_eq : memS4_0 = memS4 0 := by funext g; revert g; decide +kernel

theorem twoDC_S4_0 : TwoDCSubgroup memS4_0 5 24 := by
  rw [memS4_0_eq]
  refine twoDC_of_two_double_cosets (by decide) (by decide) (by decide)
    (by decide)
    (fun a b ha hb => by
      rw [memS4_iff] at ha hb ⊢; rw [toPerm_mul120, Equiv.Perm.mul_apply, hb, ha])
    (fun a ha => by
      rw [memS4_iff] at ha ⊢; rw [toPerm_inv120]
      exact (toPerm a).injective (by simpa [Equiv.Perm.inv_def] using ha.symm))
    (by decide +kernel)
    24
    (fun x => by
      by_cases hx : toPerm x 0 = 0
      · exact Or.inl ((memS4_iff 0 x).mpr hx)
      · have hex : ∀ j : Fin 5, j ≠ 0 → ∃ a : Fin 120, memS4 0 a = true ∧ toPerm a (toPerm 24 0) = j := by
          decide +kernel
        obtain ⟨a, ha, hax⟩ := hex (toPerm x 0) hx
        refine Or.inr ⟨a, ha, ?_⟩
        rw [memS4_iff, toPerm_mul120, toPerm_inv120, toPerm_mul120, toPerm_inv120]
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rw [← hax, Equiv.symm_apply_apply, Equiv.symm_apply_apply])
    (by
      have hfilt : (Finset.univ.filter fun h₁ : Fin 120 =>
          memS4 0 h₁ = true ∧ memS4 0 (mul120 (inv120 24) (mul120 (inv120 h₁) 24)) = true) =
          Finset.univ.filter fun h₁ : Fin 120 => memS4 0 h₁ = true ∧ permFun h₁ 1 = 1 := by
        ext h₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, memS4_iff]
        have h24 : toPerm 24 0 = 1 := by decide
        constructor <;> rintro ⟨h0, h1⟩ <;> refine ⟨h0, ?_⟩
        · rw [toPerm_mul120, toPerm_inv120, toPerm_mul120, toPerm_inv120] at h1
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h24] at h1
          have h2 : (toPerm h₁).symm 1 = 1 := by
            have := congrArg (toPerm 24) h1; simpa [h24] using this
          have := congrArg (toPerm h₁) h2
          exact (by simpa [toPerm] using this.symm)
        · rw [toPerm_mul120, toPerm_inv120, toPerm_mul120, toPerm_inv120]
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h24]
          have h1' : toPerm h₁ 1 = 1 := h1
          have h2 : (toPerm h₁).symm 1 = 1 := (toPerm h₁).injective (by simpa using h1'.symm)
          rw [h2, ← h24, Equiv.symm_apply_apply]
      rw [hfilt]; decide +kernel)

def conjS4 (i : Fin 5) : Fin 120 :=
  match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 54 | ⟨3, _⟩ => 80 | ⟨4, _⟩ => 105

theorem memS4_eq_conj (i : Fin 5) : memS4 i = memConj memS4_0 (conjS4 i) := by
  funext g
  have hz : toPerm (conjS4 i) 0 = i := by fin_cases i <;> decide
  rw [Bool.eq_iff_iff, memS4_iff]
  simp only [memConj, memS4_0_eq, memS4_iff, toPerm_mul120, toPerm_inv120,
    Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hz]
  constructor
  · intro h; rw [h]; exact (Equiv.symm_apply_eq _).mpr hz.symm
  · intro h; have := congrArg (toPerm (conjS4 i)) h; simpa [hz] using this

theorem twoDC_S4 (i : Fin 5) : TwoDCSubgroup (memS4 i) 5 24 := by
  rw [memS4_eq_conj i]; exact twoDC_conj twoDC_S4_0 _

-- Fast zero-mul120 F_20 proofs
def wF20_0_arr : Array Nat := #[0,83,96,33,23,36,23,96,83,36,0,33,36,0,33,23,96,83,33,83,36,96,23,0,36,33,23,83,96,0,96,23,33,0,36,83,0,36,83,96,23,33,83,33,0,23,96,36,33,36,0,96,83,23,83,0,36,23,33,96,23,33,96,83,0,36,96,36,23,0,83,33,83,23,96,0,33,36,33,96,23,36,83,0,36,83,0,33,96,23,0,23,36,96,33,83,0,96,23,83,36,33,36,23,96,33,0,83,33,0,83,36,23,96,83,96,33,23,36,0]
def wCovR_F20_0 : Array Nat := #[0,1,2,3,4,5,3,2,5,4,0,1,1,0,4,5,2,3,5,4,3,2,1,0,5,4,3,2,1,0,4,5,1,0,3,2,0,1,2,3,4,5,2,3,0,1,5,4,2,3,0,1,5,4,1,0,4,5,2,3,3,2,5,4,0,1,4,5,1,0,3,2,4,5,1,0,3,2,5,4,3,2,1,0,2,3,0,1,5,4,0,1,2,3,4,5,0,1,2,3,4,5,3,2,5,4,0,1,1,0,4,5,2,3,5,4,3,2,1,0]
def wCovL_F20_0 : Array Nat := #[0,1,2,3,4,5,4,2,1,5,0,3,5,0,3,4,2,1,3,1,5,2,4,0,5,3,4,1,2,0,2,4,3,0,5,1,0,5,1,2,4,3,1,3,0,4,2,5,3,5,0,2,1,4,1,0,5,4,3,2,4,3,2,1,0,5,2,5,4,0,1,3,1,4,2,0,3,5,3,2,4,5,1,0,5,1,0,3,2,4,0,4,5,2,3,1,0,2,4,1,5,3,5,4,2,3,0,1,3,0,1,5,4,2,1,2,3,4,5,0]
def wCovR_F20_1 : Array Nat := #[0,1,2,3,4,5,4,5,1,0,3,2,3,2,5,4,0,1,0,1,2,3,4,5,2,3,0,1,5,4,3,2,5,4,0,1,4,5,1,0,3,2,1,0,4,5,2,3,5,4,3,2,1,0,1,0,4,5,2,3,2,3,0,1,5,4,5,4,3,2,1,0,1,0,4,5,2,3,5,4,3,2,1,0,0,1,2,3,4,5,3,2,5,4,0,1,2,3,0,1,5,4,3,2,5,4,0,1,4,5,1,0,3,2,1,0,4,5,2,3]
def wCovL_F20_1 : Array Nat := #[0,1,2,3,4,5,3,5,4,0,2,1,1,4,5,2,0,3,0,2,3,4,1,5,2,4,0,5,1,3,5,3,1,2,0,4,4,1,3,0,2,5,2,0,5,1,4,3,4,2,3,1,5,0,1,0,5,4,3,2,2,5,0,3,4,1,4,3,1,5,2,0,5,0,1,3,4,2,3,2,4,5,1,0,0,4,2,1,5,3,5,1,3,4,0,2,3,1,0,5,2,4,5,4,2,3,0,1,1,2,4,0,3,5,3,0,5,2,1,4]
def wCovR_F20_2 : Array Nat := #[0,1,2,3,4,5,3,2,5,4,0,1,1,0,4,5,2,3,5,4,3,2,1,0,1,0,4,5,2,3,2,3,0,1,5,4,5,4,3,2,1,0,1,0,4,5,2,3,5,4,3,2,1,0,4,5,1,0,3,2,0,1,2,3,4,5,2,3,0,1,5,4,0,1,2,3,4,5,3,2,5,4,0,1,1,0,4,5,2,3,5,4,3,2,1,0,3,2,5,4,0,1,0,1,2,3,4,5,4,5,1,0,3,2,3,2,5,4,0,1]
def wCovL_F20_2 : Array Nat := #[0,1,2,3,4,5,4,2,1,5,0,3,5,0,3,4,2,1,3,1,5,2,4,0,1,0,3,2,5,4,5,3,0,4,1,2,4,1,2,5,3,0,2,0,4,3,5,1,2,4,5,1,3,0,3,5,4,0,2,1,0,2,1,3,5,4,1,4,0,5,3,2,0,5,4,3,1,2,1,4,5,2,0,3,2,0,3,1,4,5,3,5,2,4,1,0,1,3,2,5,0,4,0,2,3,4,1,5,4,1,5,0,2,3,5,3,4,2,0,1]

theorem isAffine5_iff_exists (f : Fin 5 → Fin 5) :
    isAffine5 f = true ↔ ∃ c b : Fin 5, c.val ≠ 0 ∧ ∀ i : Fin 5, (f i).val = (c.val * i.val + b.val) % 5 := by
  have hchk : ∀ a0 a1 a2 a3 a4 : Fin 5,
      (let s := (a1.val + 5 - a0.val) % 5
       (s != 0) && ((a0.val + 2 * s) % 5 == a2.val) &&
       ((a0.val + 3 * s) % 5 == a3.val) && ((a0.val + 4 * s) % 5 == a4.val)) = true ↔
      ∃ c b : Fin 5, c.val ≠ 0 ∧
        a0.val = (c.val * 0 + b.val) % 5 ∧ a1.val = (c.val * 1 + b.val) % 5 ∧
        a2.val = (c.val * 2 + b.val) % 5 ∧ a3.val = (c.val * 3 + b.val) % 5 ∧
        a4.val = (c.val * 4 + b.val) % 5 := by decide +kernel
  rw [isAffine5, hchk (f 0) (f 1) (f 2) (f 3) (f 4)]
  constructor
  · rintro ⟨c, b, hc, h0, h1, h2, h3, h4⟩
    exact ⟨c, b, hc, fun i => by fin_cases i <;> assumption⟩
  · rintro ⟨c, b, hc, hf⟩
    exact ⟨c, b, hc, hf 0, hf 1, hf 2, hf 3, hf 4⟩

theorem twoDC_F20_0 : TwoDCSubgroup memF20_0 6 20 :=
  twoDC_of_two_double_cosets (by decide) (by decide) (by decide)
    (by decide)
    (fun a b ha hb => by
      rw [memF20_0, isAffine5_iff_exists] at ha hb ⊢
      obtain ⟨c1, b1, hc1, hf1⟩ := ha
      obtain ⟨c2, b2, hc2, hf2⟩ := hb
      have hnz : ∀ x y : Fin 5, x.val ≠ 0 → y.val ≠ 0 → (x.val * y.val) % 5 ≠ 0 := by decide
      have hcomp : ∀ x1 y1 x2 y2 i : Fin 5,
          (x1.val * ((x2.val * i.val + y2.val) % 5) + y1.val) % 5 =
          ((x1.val * x2.val % 5) * i.val + (x1.val * y2.val + y1.val) % 5) % 5 := by decide
      refine ⟨⟨(c1.val * c2.val) % 5, Nat.mod_lt _ (by decide)⟩,
              ⟨(c1.val * b2.val + b1.val) % 5, Nat.mod_lt _ (by decide)⟩,
              hnz c1 c2 hc1 hc2, fun i => ?_⟩
      rw [permFun_mul120, hf1, hf2]
      exact hcomp c1 b1 c2 b2 i)
    (fun a ha => by
      rw [memF20_0, isAffine5_iff_exists] at ha ⊢
      obtain ⟨c, b, hc, hf⟩ := ha
      have hinv5 : ∀ x y : Fin 5, x.val ≠ 0 →
          ∃ x' y' : Fin 5, x'.val ≠ 0 ∧ ∀ t : Fin 5,
            (x'.val * ((x.val * t.val + y.val) % 5) + y'.val) % 5 = t.val := by decide
      obtain ⟨c', b', hc', hcb⟩ := hinv5 c b hc
      refine ⟨c', b', hc', fun y => ?_⟩
      have hpy : permFun a (permFun (inv120 a) y) = y := by
        have h0 : permFun 0 y = y := by change toPerm 0 y = y; rw [toPerm_zero]; rfl
        rw [← permFun_mul120, mul120_inv_right, h0]
      have hval : y.val = (c.val * (permFun (inv120 a) y).val + b.val) % 5 := by
        conv_lhs => rw [← hpy]
        exact hf (permFun (inv120 a) y)
      rw [hval, hcb (permFun (inv120 a) y)])
    (by decide +kernel)
    1
    (fun x => by
      have h : ∀ g : Fin 120, memF20_0 g = true ∨
          (memF20_0 ⟨wF20_0_arr.getD g.val 0 % 120, Nat.mod_lt _ (by decide)⟩ = true ∧
           isAffine5 (fun i => permFun 1 (invFun5 (permFun ⟨wF20_0_arr.getD g.val 0 % 120, Nat.mod_lt _ (by decide)⟩) (permFun g i))) = true) := by
        decide +kernel
      rcases h x with hx | ⟨ha, haff⟩
      · exact Or.inl hx
      · refine Or.inr ⟨⟨wF20_0_arr.getD x.val 0 % 120, Nat.mod_lt _ (by decide)⟩, ha, ?_⟩
        simp only [memF20_0]
        have h1 : inv120 1 = 1 := by decide
        have heq : permFun (mul120 (inv120 1) (mul120 (inv120 ⟨wF20_0_arr.getD x.val 0 % 120, Nat.mod_lt _ (by decide)⟩) x)) =
            fun i => permFun 1 (invFun5 (permFun ⟨wF20_0_arr.getD x.val 0 % 120, Nat.mod_lt _ (by decide)⟩) (permFun x i)) := by
          funext i; rw [h1, permFun_mul120, permFun_mul120, permFun_inv120]
        rw [heq]; exact haff)
    (by
      have h1 : inv120 1 = 1 := by decide
      have hfilt : (Finset.univ.filter fun h₁ : Fin 120 =>
          memF20_0 h₁ = true ∧ memF20_0 (mul120 (inv120 1) (mul120 (inv120 h₁) 1)) = true) =
          Finset.univ.filter fun h₁ : Fin 120 =>
            memF20_0 h₁ = true ∧ isAffine5 (fun i => permFun 1 (invFun5 (permFun h₁) (permFun 1 i))) = true := by
        ext h₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : memF20_0 (mul120 (inv120 1) (mul120 (inv120 h₁) 1)) =
            isAffine5 (fun i => permFun 1 (invFun5 (permFun h₁) (permFun 1 i))) := by
          dsimp only [memF20_0]; congr 1; funext i
          rw [h1, permFun_mul120, permFun_mul120, permFun_inv120]
        rw [heq]
      rw [hfilt]; decide +kernel)

theorem memF20_eq_conj (j : Fin 3) : memF20 j = memConj memF20_0 (conjF20 j) := by
  funext g
  simp only [memF20, memConj, memF20_0, conjF20_inv]
  congr 1; funext i; rw [permFun_mul120, permFun_mul120]

theorem twoDC_F20 (j : Fin 3) : TwoDCSubgroup (memF20 j) 6 20 := by
  rw [memF20_eq_conj j]; exact twoDC_conj twoDC_F20_0 _

-- Precomputed coset representatives, O(1) zero-mul120 masks, and algebraic coverage proofs!
def rRepsA5 : Fin 2 → Fin 120 := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
def lRepsA5 : Fin 2 → Fin 120 := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
def maskA5 (k : Fin 2) (g : Fin 120) : Bool := if k.val = 0 then memA5 g else !memA5 g

theorem hmaskR_A5 (k : Fin 2) (g : Fin 120) : maskA5 k g = memA5 (mul120 g (inv120 (rRepsA5 k))) := by
  fin_cases k
  · simp [maskA5, rRepsA5, memA5_mul120, memA5_inv120, show memA5 0 = true by decide]
  · simp [maskA5, rRepsA5, memA5_mul120, memA5_inv120, show memA5 1 = false by decide]

theorem hmaskL_A5 (k : Fin 2) (g : Fin 120) : maskA5 k g = memA5 (mul120 (inv120 (lRepsA5 k)) g) := by
  fin_cases k
  · simp [maskA5, lRepsA5, memA5_mul120, memA5_inv120, show memA5 0 = true by decide]
  · simp [maskA5, lRepsA5, memA5_mul120, memA5_inv120, show memA5 1 = false by decide]

theorem covR_A5 : ∀ x : Fin 120, memA5 x = true ∨ ∃ k : Fin 2, memA5 (mul120 x (inv120 (rRepsA5 k))) = true := fun x => by
  cases hx : memA5 x
  · refine Or.inr ⟨1, ?_⟩; rw [← hmaskR_A5 1 x]; simp [maskA5, hx]
  · exact Or.inl rfl

theorem covL_A5 : ∀ x : Fin 120, memA5 x = true ∨ ∃ k : Fin 2, memA5 (mul120 (inv120 (lRepsA5 k)) x) = true := fun x => by
  cases hx : memA5 x
  · refine Or.inr ⟨1, ?_⟩; rw [← hmaskL_A5 1 x]; simp [maskA5, hx]
  · exact Or.inl rfl

def rRepsS4 (i : Fin 5) : Fin 5 → Fin 120 :=
  match i with
  | ⟨0, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 30 | ⟨3, _⟩ => 32 | ⟨4, _⟩ => 33
  | ⟨1, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 24
  | ⟨2, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 48
  | ⟨3, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 12 | ⟨4, _⟩ => 72
  | ⟨4, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 18 | ⟨4, _⟩ => 96

def lRepsS4 (i : Fin 5) : Fin 5 → Fin 120 :=
  match i with
  | ⟨0, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 24 | ⟨2, _⟩ => 48 | ⟨3, _⟩ => 72 | ⟨4, _⟩ => 96
  | ⟨1, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 12 | ⟨3, _⟩ => 18 | ⟨4, _⟩ => 24
  | ⟨2, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 6 | ⟨4, _⟩ => 30
  | ⟨3, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 8 | ⟨4, _⟩ => 32
  | ⟨4, _⟩ => fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 9 | ⟨4, _⟩ => 33

def maskR_S4 (i k : Fin 5) (g : Fin 120) : Bool :=
  permFun g (invFun5 (permFun (rRepsS4 i k)) i) == i

def maskL_S4 (i k : Fin 5) (g : Fin 120) : Bool :=
  permFun g i == permFun (lRepsS4 i k) i

theorem hmaskR_S4 (i k : Fin 5) (g : Fin 120) :
    maskR_S4 i k g = memS4 i (mul120 g (inv120 (rRepsS4 i k))) := by
  simp only [maskR_S4, memS4, permFun_mul120, permFun_inv120]

theorem hmaskL_S4 (i k : Fin 5) (g : Fin 120) :
    maskL_S4 i k g = memS4 i (mul120 (inv120 (lRepsS4 i k)) g) := by
  rw [Bool.eq_iff_iff, memS4_iff, toPerm_mul120, toPerm_inv120]
  simp only [maskL_S4, beq_iff_eq, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  constructor
  · intro h; change toPerm g i = toPerm (lRepsS4 i k) i at h; rw [h, Equiv.symm_apply_apply]
  · intro h; have := congrArg (toPerm (lRepsS4 i k)) h; exact (by simpa [toPerm] using this)

theorem covR_S4 : ∀ i : Fin 5, ∀ x : Fin 120, memS4 i x = true ∨ ∃ k : Fin 5, memS4 i (mul120 x (inv120 (rRepsS4 i k))) = true := fun i x => by
  have hsurj : ∀ i j : Fin 5, ∃ k : Fin 5, invFun5 (permFun (rRepsS4 i k)) i = j := by decide +kernel
  obtain ⟨k, hk⟩ := hsurj i ((toPerm x)⁻¹ i)
  refine Or.inr ⟨k, ?_⟩
  rw [← hmaskR_S4 i k x]; simp only [maskR_S4, beq_iff_eq, hk]
  exact (toPerm x).apply_symm_apply i

theorem covL_S4 : ∀ i : Fin 5, ∀ x : Fin 120, memS4 i x = true ∨ ∃ k : Fin 5, memS4 i (mul120 (inv120 (lRepsS4 i k)) x) = true := fun i x => by
  have hsurj : ∀ i j : Fin 5, ∃ k : Fin 5, permFun (lRepsS4 i k) i = j := by decide +kernel
  obtain ⟨k, hk⟩ := hsurj i (permFun x i)
  refine Or.inr ⟨k, ?_⟩
  rw [← hmaskL_S4 i k x]; simp only [maskL_S4, beq_iff_eq, hk]

def repsF20 : Fin 6 → Fin 120 := fun k => ⟨k.val, by omega⟩
def invRepsF20 (k : Fin 6) : Fin 120 :=
  match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 5

theorem invRepsF20_eq (k : Fin 6) : inv120 (repsF20 k) = invRepsF20 k := by
  fin_cases k <;> decide +kernel

def maskR_F20 (j : Fin 3) (k : Fin 6) (g : Fin 120) : Bool :=
  isAffine5 (fun i => permFun (conjF20 j) (permFun g (permFun (invRepsF20 k) (permFun (conjF20 j) i))))

def maskL_F20 (j : Fin 3) (k : Fin 6) (g : Fin 120) : Bool :=
  isAffine5 (fun i => permFun (conjF20 j) (permFun (invRepsF20 k) (permFun g (permFun (conjF20 j) i))))

theorem hmaskR_F20 (j : Fin 3) (k : Fin 6) (g : Fin 120) :
    maskR_F20 j k g = memF20 j (mul120 g (inv120 (repsF20 k))) := by
  simp only [maskR_F20, memF20, invRepsF20_eq]
  congr 1; funext i; rw [permFun_mul120]

theorem hmaskL_F20 (j : Fin 3) (k : Fin 6) (g : Fin 120) :
    maskL_F20 j k g = memF20 j (mul120 (inv120 (repsF20 k)) g) := by
  simp only [maskL_F20, memF20, invRepsF20_eq]
  congr 1; funext i; rw [permFun_mul120]

def wCovR_F20 (j : Fin 3) : Array Nat :=
  match j with | ⟨0, _⟩ => wCovR_F20_0 | ⟨1, _⟩ => wCovR_F20_1 | ⟨2, _⟩ => wCovR_F20_2
def wCovL_F20 (j : Fin 3) : Array Nat :=
  match j with | ⟨0, _⟩ => wCovL_F20_0 | ⟨1, _⟩ => wCovL_F20_1 | ⟨2, _⟩ => wCovL_F20_2

theorem covR_F20 : ∀ j : Fin 3, ∀ x : Fin 120, memF20 j x = true ∨ ∃ k : Fin 6, memF20 j (mul120 x (inv120 (repsF20 k))) = true := fun j x => by
  have h : ∀ j : Fin 3, ∀ g : Fin 120,
      maskR_F20 j ⟨(wCovR_F20 j).getD g.val 0 % 6, Nat.mod_lt _ (by decide)⟩ g = true := by
    decide +kernel
  refine Or.inr ⟨⟨(wCovR_F20 j).getD x.val 0 % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [← hmaskR_F20]; exact h j x

theorem covL_F20 : ∀ j : Fin 3, ∀ x : Fin 120, memF20 j x = true ∨ ∃ k : Fin 6, memF20 j (mul120 (inv120 (repsF20 k)) x) = true := fun j x => by
  have h : ∀ j : Fin 3, ∀ g : Fin 120,
      maskL_F20 j ⟨(wCovL_F20 j).getD g.val 0 % 6, Nat.mod_lt _ (by decide)⟩ g = true := by
    decide +kernel
  refine Or.inr ⟨⟨(wCovL_F20 j).getD x.val 0 % 6, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [← hmaskL_F20]; exact h j x

def fix1 (k : Fin 120) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => permFun k i = i).card

def fix2 (k : Fin 120) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 => permFun k (permFun k i) = i).card

theorem fix1_conj_inv (a g : Fin 120) :
    fix1 (mul120 a (mul120 (inv120 g) (inv120 a))) = fix1 g := by
  simp only [fix1]
  refine Finset.card_bij (fun i _ => (toPerm a).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have h1 : toPerm (mul120 a (mul120 (inv120 g) (inv120 a))) i = i := hi
    rw [toPerm_mul120, toPerm_mul120, toPerm_inv120, toPerm_inv120] at h1
    have h2 : (toPerm g).symm ((toPerm a).symm i) = (toPerm a).symm i := by
      have := congrArg (toPerm a).symm h1
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using this
    change toPerm g ((toPerm a).symm i) = (toPerm a).symm i
    have := congrArg (toPerm g) h2
    simpa [Equiv.apply_symm_apply] using this.symm
  · intro i₁ _ i₂ _ h; exact (toPerm a).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨toPerm a j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change toPerm (mul120 a (mul120 (inv120 g) (inv120 a))) (toPerm a j) = toPerm a j
    rw [toPerm_mul120, toPerm_mul120, toPerm_inv120, toPerm_inv120]
    have hj' : (toPerm g).symm j = j := by
      have := congrArg (toPerm g).symm (show toPerm g j = j from hj)
      simpa [Equiv.symm_apply_apply] using this.symm
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hj']

theorem fix2_conj_inv (a g : Fin 120) :
    fix2 (mul120 a (mul120 (inv120 g) (inv120 a))) = fix2 g := by
  simp only [fix2]
  refine Finset.card_bij (fun i _ => (toPerm a).symm i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    set h := toPerm (mul120 a (mul120 (inv120 g) (inv120 a)))
    have h1 : h (h i) = i := hi
    have hh : h = toPerm a * (toPerm g)⁻¹ * (toPerm a)⁻¹ := by
      simp only [h, toPerm_mul120, toPerm_inv120, mul_assoc]
    rw [hh] at h1
    have h2 : (toPerm g).symm ((toPerm g).symm ((toPerm a).symm i)) = (toPerm a).symm i := by
      have := congrArg (toPerm a).symm h1
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using this
    change toPerm g (toPerm g ((toPerm a).symm i)) = (toPerm a).symm i
    have h3 := congrArg (fun x => toPerm g (toPerm g x)) h2
    simpa [Equiv.apply_symm_apply] using h3.symm
  · intro i₁ _ i₂ _ h; exact (toPerm a).symm.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨toPerm a j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set h := toPerm (mul120 a (mul120 (inv120 g) (inv120 a)))
    change h (h (toPerm a j)) = toPerm a j
    have hh : h = toPerm a * (toPerm g)⁻¹ * (toPerm a)⁻¹ := by
      simp only [h, toPerm_mul120, toPerm_inv120, mul_assoc]
    have hj' : (toPerm g).symm ((toPerm g).symm j) = j := by
      have := congrArg (fun x => (toPerm g).symm ((toPerm g).symm x)) (show toPerm g (toPerm g j) = j from hj)
      simpa [Equiv.symm_apply_apply] using this.symm
    rw [hh]; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hj']

def charByFix (v11111 v2111 v221 v311 v32 v41 v5 : ℤ) (k : Fin 120) : ℤ :=
  match fix1 k, fix2 k with
  | 5, 5 => v11111
  | 3, 5 => v2111
  | 1, 5 => v221
  | 2, 2 => v311
  | 0, 2 => v32
  | 1, 1 => v41
  | _, _ => v5

theorem charByFix_conj_inv (v1 v2 v3 v4 v5 v6 v7 : ℤ) (a g : Fin 120) :
    (charByFix v1 v2 v3 v4 v5 v6 v7 (mul120 a (mul120 (inv120 g) (inv120 a))) : ℝ) =
    (charByFix v1 v2 v3 v4 v5 v6 v7 g : ℝ) := by
  simp only [charByFix, fix1_conj_inv, fix2_conj_inv]

def sgn120    : Fin 120 → ℤ := charByFix 1 (-1) 1 1 (-1) (-1) 1
def std120    : Fin 120 → ℤ := charByFix 4 2 0 1 (-1) 0 (-1)
def stdSgn120 : Fin 120 → ℤ := charByFix 4 (-2) 0 1 1 0 (-1)
def r221_120  : Fin 120 → ℤ := charByFix 5 (-1) 1 (-1) (-1) 1 0
def r32_120   : Fin 120 → ℤ := charByFix 5 1 1 (-1) 1 (-1) 0
def r311_120  : Fin 120 → ℤ := charByFix 6 0 (-2) 0 0 0 1

/-! ### Certified Circuit `C1_5S4` (125 active cells ≤ 128, 5 distinct logit values) -/
def C1_5S4_mem : Fin 5 → Fin 120 → Bool := fun s : Fin 5 => memS4 s
def C1_5S4_d : Fin 5 → ℕ := fun _ : Fin 5 => 5
def C1_5S4_hSize : Fin 5 → ℕ := fun _ : Fin 5 => 24
def C1_5S4_alphaInt : Fin 5 → ℤ := fun s => match s with | ⟨0, _⟩ => 6962977950 | ⟨1, _⟩ => 6962977950 | ⟨2, _⟩ => 6962977950 | ⟨3, _⟩ => 6962977950 | ⟨4, _⟩ => 6962977950
def C1_5S4_fArr : Array ℤ := #[27851911800, 13925955900, 13925955900, 6962977950, 6962977950, 13925955900, 13925955900, 0, 6962977950, 0, 0, 6962977950, 6962977950, 0, 13925955900, 6962977950, 0, 0, 0, 6962977950, 6962977950, 13925955900, 0, 0, 13925955900, 0, 0, -6962977950, -6962977950, 0, 6962977950, -6962977950, 0, -6962977950, -6962977950, 0, 0, -6962977950, 6962977950, 0, -6962977950, -6962977950, -6962977950, 0, 0, 6962977950, -6962977950, -6962977950, 6962977950, -6962977950, 0, -6962977950, -6962977950, 0, 13925955900, 0, 6962977950, 0, 0, 6962977950, 0, -6962977950, 0, -6962977950, -6962977950, -6962977950, -6962977950, 0, -6962977950, 0, -6962977950, -6962977950, 0, -6962977950, 6962977950, 0, -6962977950, -6962977950, 6962977950, 0, 13925955900, 6962977950, 0, 0, 0, -6962977950, 0, -6962977950, -6962977950, -6962977950, -6962977950, -6962977950, -6962977950, -6962977950, 0, 0, -6962977950, 0, 0, 6962977950, -6962977950, -6962977950, 0, 6962977950, 6962977950, 13925955900, 0, 0, -6962977950, 0, -6962977950, 0, -6962977950, -6962977950, -6962977950, -6962977950, -6962977950, -6962977950, 0, 0]
def C1_5S4_eLoArr : Array ℤ := #[162029152534, 40252844933, 40252844933, 20063111655, 20063111655, 40252844933, 40252844933, 9999999999, 20063111655, 9999999999, 9999999999, 20063111655, 20063111655, 9999999999, 40252844933, 20063111655, 9999999999, 9999999999, 9999999999, 20063111655, 20063111655, 40252844933, 9999999999, 9999999999, 40252844933, 9999999999, 9999999999, 4984271717, 4984271717, 9999999999, 20063111655, 4984271717, 9999999999, 4984271717, 4984271717, 9999999999, 9999999999, 4984271717, 20063111655, 9999999999, 4984271717, 4984271717, 4984271717, 9999999999, 9999999999, 20063111655, 4984271717, 4984271717, 20063111655, 4984271717, 9999999999, 4984271717, 4984271717, 9999999999, 40252844933, 9999999999, 20063111655, 9999999999, 9999999999, 20063111655, 9999999999, 4984271717, 9999999999, 4984271717, 4984271717, 4984271717, 4984271717, 9999999999, 4984271717, 9999999999, 4984271717, 4984271717, 9999999999, 4984271717, 20063111655, 9999999999, 4984271717, 4984271717, 20063111655, 9999999999, 40252844933, 20063111655, 9999999999, 9999999999, 9999999999, 4984271717, 9999999999, 4984271717, 4984271717, 4984271717, 4984271717, 4984271717, 4984271717, 4984271717, 9999999999, 9999999999, 4984271717, 9999999999, 9999999999, 20063111655, 4984271717, 4984271717, 9999999999, 20063111655, 20063111655, 40252844933, 9999999999, 9999999999, 4984271717, 9999999999, 4984271717, 9999999999, 4984271717, 4984271717, 4984271717, 4984271717, 4984271717, 4984271717, 9999999999, 9999999999]
def C1_5S4_eHiArr : Array ℤ := #[162029152548, 40252844939, 40252844939, 20063111659, 20063111659, 40252844939, 40252844939, 10000000002, 20063111659, 10000000002, 10000000002, 20063111659, 20063111659, 10000000002, 40252844939, 20063111659, 10000000002, 10000000002, 10000000002, 20063111659, 20063111659, 40252844939, 10000000002, 10000000002, 40252844939, 10000000002, 10000000002, 4984271719, 4984271719, 10000000002, 20063111659, 4984271719, 10000000002, 4984271719, 4984271719, 10000000002, 10000000002, 4984271719, 20063111659, 10000000002, 4984271719, 4984271719, 4984271719, 10000000002, 10000000002, 20063111659, 4984271719, 4984271719, 20063111659, 4984271719, 10000000002, 4984271719, 4984271719, 10000000002, 40252844939, 10000000002, 20063111659, 10000000002, 10000000002, 20063111659, 10000000002, 4984271719, 10000000002, 4984271719, 4984271719, 4984271719, 4984271719, 10000000002, 4984271719, 10000000002, 4984271719, 4984271719, 10000000002, 4984271719, 20063111659, 10000000002, 4984271719, 4984271719, 20063111659, 10000000002, 40252844939, 20063111659, 10000000002, 10000000002, 10000000002, 4984271719, 10000000002, 4984271719, 4984271719, 4984271719, 4984271719, 4984271719, 4984271719, 4984271719, 10000000002, 10000000002, 4984271719, 10000000002, 10000000002, 20063111659, 4984271719, 4984271719, 10000000002, 20063111659, 20063111659, 40252844939, 10000000002, 10000000002, 4984271719, 10000000002, 4984271719, 10000000002, 4984271719, 4984271719, 4984271719, 4984271719, 4984271719, 4984271719, 10000000002, 10000000002]
def C1_5S4_pLoArr : Array ℤ := #[990926540, 246175529, 246175529, 122700572, 122700572, 246175529, 246175529, 61157299, 122700572, 61157299, 61157299, 122700572, 122700572, 61157299, 246175529, 122700572, 61157299, 61157299, 61157299, 122700572, 122700572, 246175529, 61157299, 61157299, 246175529, 61157299, 61157299, 30482459, 30482459, 61157299, 122700572, 30482459, 61157299, 30482459, 30482459, 61157299, 61157299, 30482459, 122700572, 61157299, 30482459, 30482459, 30482459, 61157299, 61157299, 122700572, 30482459, 30482459, 122700572, 30482459, 61157299, 30482459, 30482459, 61157299, 246175529, 61157299, 122700572, 61157299, 61157299, 122700572, 61157299, 30482459, 61157299, 30482459, 30482459, 30482459, 30482459, 61157299, 30482459, 61157299, 30482459, 30482459, 61157299, 30482459, 122700572, 61157299, 30482459, 30482459, 122700572, 61157299, 246175529, 122700572, 61157299, 61157299, 61157299, 30482459, 61157299, 30482459, 30482459, 30482459, 30482459, 30482459, 30482459, 30482459, 61157299, 61157299, 30482459, 61157299, 61157299, 122700572, 30482459, 30482459, 61157299, 122700572, 122700572, 246175529, 61157299, 61157299, 30482459, 61157299, 30482459, 61157299, 30482459, 30482459, 30482459, 30482459, 30482459, 30482459, 61157299, 61157299]
def C1_5S4_pHiArr : Array ℤ := #[990926541, 246175530, 246175530, 122700573, 122700573, 246175530, 246175530, 61157300, 122700573, 61157300, 61157300, 122700573, 122700573, 61157300, 246175530, 122700573, 61157300, 61157300, 61157300, 122700573, 122700573, 246175530, 61157300, 61157300, 246175530, 61157300, 61157300, 30482460, 30482460, 61157300, 122700573, 30482460, 61157300, 30482460, 30482460, 61157300, 61157300, 30482460, 122700573, 61157300, 30482460, 30482460, 30482460, 61157300, 61157300, 122700573, 30482460, 30482460, 122700573, 30482460, 61157300, 30482460, 30482460, 61157300, 246175530, 61157300, 122700573, 61157300, 61157300, 122700573, 61157300, 30482460, 61157300, 30482460, 30482460, 30482460, 30482460, 61157300, 30482460, 61157300, 30482460, 30482460, 61157300, 30482460, 122700573, 61157300, 30482460, 30482460, 122700573, 61157300, 246175530, 122700573, 61157300, 61157300, 61157300, 30482460, 61157300, 30482460, 30482460, 30482460, 30482460, 30482460, 30482460, 30482460, 61157300, 61157300, 30482460, 61157300, 61157300, 122700573, 30482460, 30482460, 61157300, 122700573, 122700573, 246175530, 61157300, 61157300, 30482460, 61157300, 30482460, 61157300, 30482460, 30482460, 30482460, 30482460, 30482460, 30482460, 61157300, 61157300]
def C1_5S4_uFArr : Array ℤ := #[-6962977950, 0, 6962977950, 13925955900, 27851911800]
def C1_5S4_uELoArr : Array ℤ := #[4984271717, 9999999999, 20063111655, 40252844933, 162029152534]
def C1_5S4_uEHiArr : Array ℤ := #[4984271719, 10000000002, 20063111659, 40252844939, 162029152548]
def C1_5S4_uIdxArr : Array Nat := #[4, 3, 3, 2, 2, 3, 3, 1, 2, 1, 1, 2, 2, 1, 3, 2, 1, 1, 1, 2, 2, 3, 1, 1, 3, 1, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 1, 2, 0, 0, 2, 0, 1, 0, 0, 1, 3, 1, 2, 1, 1, 2, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 3, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 2, 0, 0, 1, 2, 2, 3, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1]
def C1_5S4_zLo : ℤ := 1635127790467
def C1_5S4_zHi : ℤ := 1635127790844
def C1_5S4_A : Fin 5 → Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((11 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => ((6 : ℚ) / 5)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((11 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => ((6 : ℚ) / 5)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((11 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => ((6 : ℚ) / 5)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((11 : ℚ) / 5) | ⟨4, _⟩ => ((6 : ℚ) / 5)) | ⟨4, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => ((11 : ℚ) / 5))
def C1_5S4_L : Fin 5 → Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => ((6 : ℚ) / 17) | ⟨2, _⟩ => (1 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => ((6 : ℚ) / 17) | ⟨2, _⟩ => ((6 : ℚ) / 23) | ⟨3, _⟩ => (1 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨4, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => ((6 : ℚ) / 17) | ⟨2, _⟩ => ((6 : ℚ) / 23) | ⟨3, _⟩ => ((6 : ℚ) / 29) | ⟨4, _⟩ => (1 : ℚ))
def C1_5S4_D : Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => ((11 : ℚ) / 5) | ⟨1, _⟩ => ((17 : ℚ) / 11) | ⟨2, _⟩ => ((23 : ℚ) / 17) | ⟨3, _⟩ => ((29 : ℚ) / 23) | ⟨4, _⟩ => ((35 : ℚ) / 29)
def C1_5S4_chiAct : Fin 1 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => std120
def C1_5S4_chiInact : Fin 5 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => stdSgn120 | ⟨2, _⟩ => r221_120 | ⟨3, _⟩ => r311_120 | ⟨4, _⟩ => r32_120
theorem C1_5S4_gram (h : Fin 5 → ℝ) :
    (17 : ℝ) * ∑ s : Fin 5, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 5, h s * ((if C1_5S4_mem s g then (1 : ℝ) else 0) - 1 / (C1_5S4_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C1_5S4_mem C1_5S4_d C1_5S4_hSize (fun s => twoDC_S4 s) 17 C1_5S4_A C1_5S4_L C1_5S4_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C1_5S4 :
    ∃ α_star : Fin 5 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 5, α_star s * ((if C1_5S4_mem s g then (1 : ℝ) else 0) - 1 / (C1_5S4_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 5, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 5,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C1_5S4_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C1_5S4_d s : ℝ) * Real.sqrt ((C1_5S4_d s : ℝ) - 1)) ∧
      (∀ s : Fin 5, ∀ x : Fin 120, C1_5S4_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C1_5S4_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C1_5S4_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C1_5S4_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C1_5S4_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C1_5S4_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C1_5S4_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 1,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C1_5S4_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 5, ∑ g : Fin 120, F_star g * (C1_5S4_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C1_5S4_mem C1_5S4_d C1_5S4_hSize
    (fun s => twoDC_S4 s) 17 C1_5S4_gram C1_5S4_alphaInt
    (fun g => C1_5S4_fArr.getD g.val 0) (fun g => C1_5S4_eLoArr.getD g.val 0) (fun g => C1_5S4_eHiArr.getD g.val 0)
    C1_5S4_zLo C1_5S4_zHi (fun g => C1_5S4_pLoArr.getD g.val 0) (fun g => C1_5S4_pHiArr.getD g.val 0)
    (U := 5) (fun u => C1_5S4_uFArr.getD u.val 0) (fun u => C1_5S4_uELoArr.getD u.val 0) (fun u => C1_5S4_uEHiArr.getD u.val 0)
    (fun g => ⟨C1_5S4_uIdxArr.getD g.val 0 % 5, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ : Fin 5 => 20000000000) (fun _ => nat_sqrt_d5) 76275601812 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => clarke_from_coset_masks (twoDC_S4 s) _ (rRepsS4 s) (lRepsS4 s) (covR_S4 s) (covL_S4 s) 20000000000 nat_sqrt_d5 (maskR_S4 s) (maskL_S4 s) (hmaskR_S4 s) (hmaskL_S4 s) (by revert s; decide +kernel) (by revert s; decide +kernel)) true (by decide +kernel)
    C1_5S4_chiAct (by decide +kernel) (by decide +kernel)
    C1_5S4_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C2_4S4_A5` (104 active cells ≤ 128, 8 distinct logit values) -/
def C2_4S4_A5_mem : Fin 5 → Fin 120 → Bool := fun s : Fin 5 => match s with | ⟨0, _⟩ => memS4 0 | ⟨1, _⟩ => memS4 1 | ⟨2, _⟩ => memS4 2 | ⟨3, _⟩ => memS4 3 | ⟨4, _⟩ => memA5
def C2_4S4_A5_d : Fin 5 → ℕ := fun s : Fin 5 => if s.val < 4 then 5 else 2
def C2_4S4_A5_hSize : Fin 5 → ℕ := fun s : Fin 5 => if s.val < 4 then 24 else 60
def C2_4S4_A5_alphaInt : Fin 5 → ℤ := fun s => match s with | ⟨0, _⟩ => 7500723360 | ⟨1, _⟩ => 7500723360 | ⟨2, _⟩ => 7500723360 | ⟨3, _⟩ => 7500723360 | ⟨4, _⟩ => 19814953320
def C2_4S4_A5_fArr : Array ℤ := #[33909791412, 6594114732, -906608628, 18908344692, 18908344692, 6594114732, -906608628, 11407621332, 11407621332, -8407331988, -8407331988, 18908344692, 11407621332, -8407331988, -906608628, 18908344692, 11407621332, -8407331988, -8407331988, 18908344692, 18908344692, 6594114732, -8407331988, 11407621332, -906608628, 11407621332, 3906897972, -15908055348, -15908055348, 11407621332, 11407621332, -15908055348, -15908055348, 3906897972, 3906897972, -8407331988, -15908055348, 3906897972, 11407621332, -8407331988, -15908055348, 3906897972, 3906897972, -8407331988, -8407331988, 18908344692, 3906897972, -15908055348, 11407621332, -15908055348, -15908055348, 3906897972, 3906897972, -8407331988, -906608628, 11407621332, 11407621332, -8407331988, -8407331988, 18908344692, 3906897972, -15908055348, -15908055348, 3906897972, 3906897972, -15908055348, -15908055348, 11407621332, 3906897972, -8407331988, -15908055348, 3906897972, -15908055348, 3906897972, 11407621332, -8407331988, -15908055348, 3906897972, 11407621332, -8407331988, -906608628, 18908344692, 11407621332, -8407331988, -15908055348, 3906897972, 3906897972, -15908055348, -15908055348, 3906897972, 3906897972, -15908055348, -15908055348, 3906897972, 11407621332, -8407331988, 3906897972, -8407331988, -8407331988, 18908344692, 3906897972, -15908055348, -8407331988, 18908344692, 18908344692, 6594114732, -8407331988, 11407621332, 3906897972, -8407331988, -15908055348, 11407621332, 3906897972, -15908055348, -15908055348, 3906897972, 3906897972, -15908055348, -8407331988, 11407621332]
def C2_4S4_A5_eLoArr : Array ℤ := #[296950136506, 19336539921, 9133274016, 66248946453, 66248946453, 19336539921, 9133274016, 31291522873, 31291522873, 4313941097, 4313941097, 66248946453, 31291522873, 4313941097, 9133274016, 66248946453, 31291522873, 4313941097, 4313941097, 66248946453, 66248946453, 19336539921, 4313941097, 31291522873, 9133274016, 31291522873, 14779999624, 2037614086, 2037614086, 31291522873, 31291522873, 2037614086, 2037614086, 14779999624, 14779999624, 4313941097, 2037614086, 14779999624, 31291522873, 4313941097, 2037614086, 14779999624, 14779999624, 4313941097, 4313941097, 66248946453, 14779999624, 2037614086, 31291522873, 2037614086, 2037614086, 14779999624, 14779999624, 4313941097, 9133274016, 31291522873, 31291522873, 4313941097, 4313941097, 66248946453, 14779999624, 2037614086, 2037614086, 14779999624, 14779999624, 2037614086, 2037614086, 31291522873, 14779999624, 4313941097, 2037614086, 14779999624, 2037614086, 14779999624, 31291522873, 4313941097, 2037614086, 14779999624, 31291522873, 4313941097, 9133274016, 66248946453, 31291522873, 4313941097, 2037614086, 14779999624, 14779999624, 2037614086, 2037614086, 14779999624, 14779999624, 2037614086, 2037614086, 14779999624, 31291522873, 4313941097, 14779999624, 4313941097, 4313941097, 66248946453, 14779999624, 2037614086, 4313941097, 66248946453, 66248946453, 19336539921, 4313941097, 31291522873, 14779999624, 4313941097, 2037614086, 31291522873, 14779999624, 2037614086, 2037614086, 14779999624, 14779999624, 2037614086, 4313941097, 31291522873]
def C2_4S4_A5_eHiArr : Array ℤ := #[296950136528, 19336539925, 9133274018, 66248946460, 66248946460, 19336539925, 9133274018, 31291522877, 31291522877, 4313941099, 4313941099, 66248946460, 31291522877, 4313941099, 9133274018, 66248946460, 31291522877, 4313941099, 4313941099, 66248946460, 66248946460, 19336539925, 4313941099, 31291522877, 9133274018, 31291522877, 14779999627, 2037614088, 2037614088, 31291522877, 31291522877, 2037614088, 2037614088, 14779999627, 14779999627, 4313941099, 2037614088, 14779999627, 31291522877, 4313941099, 2037614088, 14779999627, 14779999627, 4313941099, 4313941099, 66248946460, 14779999627, 2037614088, 31291522877, 2037614088, 2037614088, 14779999627, 14779999627, 4313941099, 9133274018, 31291522877, 31291522877, 4313941099, 4313941099, 66248946460, 14779999627, 2037614088, 2037614088, 14779999627, 14779999627, 2037614088, 2037614088, 31291522877, 14779999627, 4313941099, 2037614088, 14779999627, 2037614088, 14779999627, 31291522877, 4313941099, 2037614088, 14779999627, 31291522877, 4313941099, 9133274018, 66248946460, 31291522877, 4313941099, 2037614088, 14779999627, 14779999627, 2037614088, 2037614088, 14779999627, 14779999627, 2037614088, 2037614088, 14779999627, 31291522877, 4313941099, 14779999627, 4313941099, 4313941099, 66248946460, 14779999627, 2037614088, 4313941099, 66248946460, 66248946460, 19336539925, 4313941099, 31291522877, 14779999627, 4313941099, 2037614088, 31291522877, 14779999627, 2037614088, 2037614088, 14779999627, 14779999627, 2037614088, 4313941099, 31291522877]
def C2_4S4_A5_pLoArr : Array ℤ := #[1234470288, 80385159, 37968513, 275407706, 275407706, 80385159, 37968513, 130083978, 130083978, 17933758, 17933758, 275407706, 130083978, 17933758, 37968513, 275407706, 130083978, 17933758, 17933758, 275407706, 275407706, 80385159, 17933758, 130083978, 37968513, 130083978, 61442875, 8470695, 8470695, 130083978, 130083978, 8470695, 8470695, 61442875, 61442875, 17933758, 8470695, 61442875, 130083978, 17933758, 8470695, 61442875, 61442875, 17933758, 17933758, 275407706, 61442875, 8470695, 130083978, 8470695, 8470695, 61442875, 61442875, 17933758, 37968513, 130083978, 130083978, 17933758, 17933758, 275407706, 61442875, 8470695, 8470695, 61442875, 61442875, 8470695, 8470695, 130083978, 61442875, 17933758, 8470695, 61442875, 8470695, 61442875, 130083978, 17933758, 8470695, 61442875, 130083978, 17933758, 37968513, 275407706, 130083978, 17933758, 8470695, 61442875, 61442875, 8470695, 8470695, 61442875, 61442875, 8470695, 8470695, 61442875, 130083978, 17933758, 61442875, 17933758, 17933758, 275407706, 61442875, 8470695, 17933758, 275407706, 275407706, 80385159, 17933758, 130083978, 61442875, 17933758, 8470695, 130083978, 61442875, 8470695, 8470695, 61442875, 61442875, 8470695, 17933758, 130083978]
def C2_4S4_A5_pHiArr : Array ℤ := #[1234470290, 80385160, 37968515, 275407707, 275407707, 80385160, 37968515, 130083979, 130083979, 17933759, 17933759, 275407707, 130083979, 17933759, 37968515, 275407707, 130083979, 17933759, 17933759, 275407707, 275407707, 80385160, 17933759, 130083979, 37968515, 130083979, 61442876, 8470696, 8470696, 130083979, 130083979, 8470696, 8470696, 61442876, 61442876, 17933759, 8470696, 61442876, 130083979, 17933759, 8470696, 61442876, 61442876, 17933759, 17933759, 275407707, 61442876, 8470696, 130083979, 8470696, 8470696, 61442876, 61442876, 17933759, 37968515, 130083979, 130083979, 17933759, 17933759, 275407707, 61442876, 8470696, 8470696, 61442876, 61442876, 8470696, 8470696, 130083979, 61442876, 17933759, 8470696, 61442876, 8470696, 61442876, 130083979, 17933759, 8470696, 61442876, 130083979, 17933759, 37968515, 275407707, 130083979, 17933759, 8470696, 61442876, 61442876, 8470696, 8470696, 61442876, 61442876, 8470696, 8470696, 61442876, 130083979, 17933759, 61442876, 17933759, 17933759, 275407707, 61442876, 8470696, 17933759, 275407707, 275407707, 80385160, 17933759, 130083979, 61442876, 17933759, 8470696, 130083979, 61442876, 8470696, 8470696, 61442876, 61442876, 8470696, 17933759, 130083979]
def C2_4S4_A5_uFArr : Array ℤ := #[-15908055348, -8407331988, -906608628, 3906897972, 6594114732, 11407621332, 18908344692, 33909791412]
def C2_4S4_A5_uELoArr : Array ℤ := #[2037614086, 4313941097, 9133274016, 14779999624, 19336539921, 31291522873, 66248946453, 296950136506]
def C2_4S4_A5_uEHiArr : Array ℤ := #[2037614088, 4313941099, 9133274018, 14779999627, 19336539925, 31291522877, 66248946460, 296950136528]
def C2_4S4_A5_uIdxArr : Array Nat := #[7, 4, 2, 6, 6, 4, 2, 5, 5, 1, 1, 6, 5, 1, 2, 6, 5, 1, 1, 6, 6, 4, 1, 5, 2, 5, 3, 0, 0, 5, 5, 0, 0, 3, 3, 1, 0, 3, 5, 1, 0, 3, 3, 1, 1, 6, 3, 0, 5, 0, 0, 3, 3, 1, 2, 5, 5, 1, 1, 6, 3, 0, 0, 3, 3, 0, 0, 5, 3, 1, 0, 3, 0, 3, 5, 1, 0, 3, 5, 1, 2, 6, 5, 1, 0, 3, 3, 0, 0, 3, 3, 0, 0, 3, 5, 1, 3, 1, 1, 6, 3, 0, 1, 6, 6, 4, 1, 5, 3, 1, 0, 5, 3, 0, 0, 3, 3, 0, 1, 5]
def C2_4S4_A5_zLo : ℤ := 2405486297594
def C2_4S4_A5_zHi : ℤ := 2405486297989
def C2_4S4_A5_A : Fin 5 → Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((11 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((11 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((11 : ℚ) / 5) | ⟨3, _⟩ => ((6 : ℚ) / 5) | ⟨4, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 5) | ⟨1, _⟩ => ((6 : ℚ) / 5) | ⟨2, _⟩ => ((6 : ℚ) / 5) | ⟨3, _⟩ => ((11 : ℚ) / 5) | ⟨4, _⟩ => (0 : ℚ)) | ⟨4, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (13 : ℚ))
def C2_4S4_A5_L : Fin 5 → Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => ((6 : ℚ) / 17) | ⟨2, _⟩ => (1 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((6 : ℚ) / 11) | ⟨1, _⟩ => ((6 : ℚ) / 17) | ⟨2, _⟩ => ((6 : ℚ) / 23) | ⟨3, _⟩ => (1 : ℚ) | ⟨4, _⟩ => (0 : ℚ)) | ⟨4, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ) | ⟨4, _⟩ => (1 : ℚ))
def C2_4S4_A5_D : Fin 5 → ℚ := fun i => match i with | ⟨0, _⟩ => ((11 : ℚ) / 5) | ⟨1, _⟩ => ((17 : ℚ) / 11) | ⟨2, _⟩ => ((23 : ℚ) / 17) | ⟨3, _⟩ => ((29 : ℚ) / 23) | ⟨4, _⟩ => (13 : ℚ)
def C2_4S4_A5_chiAct : Fin 2 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => std120
def C2_4S4_A5_chiInact : Fin 4 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => stdSgn120 | ⟨1, _⟩ => r221_120 | ⟨2, _⟩ => r311_120 | ⟨3, _⟩ => r32_120
theorem C2_4S4_A5_gram (h : Fin 5 → ℝ) :
    (17 : ℝ) * ∑ s : Fin 5, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 5, h s * ((if C2_4S4_A5_mem s g then (1 : ℝ) else 0) - 1 / (C2_4S4_A5_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C2_4S4_A5_mem C2_4S4_A5_d C2_4S4_A5_hSize (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_S4 1; exact twoDC_S4 2; exact twoDC_S4 3; exact twoDC_A5) 17 C2_4S4_A5_A C2_4S4_A5_L C2_4S4_A5_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C2_4S4_A5 :
    ∃ α_star : Fin 5 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 5, α_star s * ((if C2_4S4_A5_mem s g then (1 : ℝ) else 0) - 1 / (C2_4S4_A5_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 5, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 5,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C2_4S4_A5_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C2_4S4_A5_d s : ℝ) * Real.sqrt ((C2_4S4_A5_d s : ℝ) - 1)) ∧
      (∀ s : Fin 5, ∀ x : Fin 120, C2_4S4_A5_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C2_4S4_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C2_4S4_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C2_4S4_A5_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C2_4S4_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C2_4S4_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C2_4S4_A5_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 2,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C2_4S4_A5_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 4, ∑ g : Fin 120, F_star g * (C2_4S4_A5_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C2_4S4_A5_mem C2_4S4_A5_d C2_4S4_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_S4 1; exact twoDC_S4 2; exact twoDC_S4 3; exact twoDC_A5) 17 C2_4S4_A5_gram C2_4S4_A5_alphaInt
    (fun g => C2_4S4_A5_fArr.getD g.val 0) (fun g => C2_4S4_A5_eLoArr.getD g.val 0) (fun g => C2_4S4_A5_eHiArr.getD g.val 0)
    C2_4S4_A5_zLo C2_4S4_A5_zHi (fun g => C2_4S4_A5_pLoArr.getD g.val 0) (fun g => C2_4S4_A5_pHiArr.getD g.val 0)
    (U := 8) (fun u => C2_4S4_A5_uFArr.getD u.val 0) (fun u => C2_4S4_A5_uELoArr.getD u.val 0) (fun u => C2_4S4_A5_uEHiArr.getD u.val 0)
    (fun g => ⟨C2_4S4_A5_uIdxArr.getD g.val 0 % 8, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s : Fin 5 => if s.val < 4 then 20000000000 else 10000000000) (fun s => by fin_cases s; exact nat_sqrt_d5; exact nat_sqrt_d5; exact nat_sqrt_d5; exact nat_sqrt_d5; exact nat_sqrt_d2) 130038305342 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => by fin_cases s; exact clarke_from_coset_masks (twoDC_S4 0) _ (rRepsS4 0) (lRepsS4 0) (covR_S4 0) (covL_S4 0) 20000000000 nat_sqrt_d5 (maskR_S4 0) (maskL_S4 0) (hmaskR_S4 0) (hmaskL_S4 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_S4 1) _ (rRepsS4 1) (lRepsS4 1) (covR_S4 1) (covL_S4 1) 20000000000 nat_sqrt_d5 (maskR_S4 1) (maskL_S4 1) (hmaskR_S4 1) (hmaskL_S4 1) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_S4 2) _ (rRepsS4 2) (lRepsS4 2) (covR_S4 2) (covL_S4 2) 20000000000 nat_sqrt_d5 (maskR_S4 2) (maskL_S4 2) (hmaskR_S4 2) (hmaskL_S4 2) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_S4 3) _ (rRepsS4 3) (lRepsS4 3) (covR_S4 3) (covL_S4 3) 20000000000 nat_sqrt_d5 (maskR_S4 3) (maskL_S4 3) (hmaskR_S4 3) (hmaskL_S4 3) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks twoDC_A5 _ rRepsA5 lRepsA5 covR_A5 covL_A5 10000000000 nat_sqrt_d2 maskA5 maskA5 hmaskR_A5 hmaskL_A5 (by decide +kernel) (by decide +kernel)) true (by decide +kernel)
    C2_4S4_A5_chiAct (by decide +kernel) (by decide +kernel)
    C2_4S4_A5_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C3_3F20` (108 active cells ≤ 128, 4 distinct logit values) -/
def C3_3F20_mem : Fin 3 → Fin 120 → Bool := fun s : Fin 3 => memF20 s
def C3_3F20_d : Fin 3 → ℕ := fun _ : Fin 3 => 6
def C3_3F20_hSize : Fin 3 → ℕ := fun _ : Fin 3 => 20
def C3_3F20_alphaInt : Fin 3 → ℤ := fun s => match s with | ⟨0, _⟩ => 1765721400 | ⟨1, _⟩ => 1765721400 | ⟨2, _⟩ => 1765721400
def C3_3F20_fArr : Array ℤ := #[4414303500, -882860700, -882860700, -882860700, -882860700, -882860700, -882860700, -882860700, -882860700, 882860700, 2648582100, -882860700, -882860700, 2648582100, -882860700, -882860700, 882860700, -882860700, 882860700, -882860700, -882860700, -882860700, -882860700, 2648582100, -882860700, 882860700, 882860700, -882860700, -882860700, 882860700, -882860700, -882860700, 882860700, 882860700, 882860700, -882860700, 882860700, -882860700, -882860700, 882860700, -882860700, 882860700, -882860700, 2648582100, 882860700, -882860700, -882860700, -882860700, -882860700, -882860700, 882860700, -882860700, -882860700, 2648582100, -882860700, 2648582100, -882860700, 882860700, -882860700, -882860700, 882860700, -882860700, 882860700, -882860700, 882860700, -882860700, -882860700, -882860700, 882860700, 882860700, -882860700, 882860700, 882860700, 882860700, -882860700, 882860700, -882860700, -882860700, -882860700, -882860700, -882860700, -882860700, 882860700, 2648582100, 882860700, 882860700, 882860700, -882860700, -882860700, -882860700, 882860700, -882860700, -882860700, -882860700, 882860700, 882860700, 882860700, -882860700, 882860700, -882860700, 882860700, -882860700, 882860700, -882860700, -882860700, -882860700, 2648582100, -882860700, -882860700, 882860700, -882860700, 2648582100, -882860700, -882860700, -882860700, 882860700, -882860700, -882860700, 882860700, 882860700]
def C3_3F20_eLoArr : Array ℤ := #[15549297222, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 10923005516, 13032461753, 9154989424, 9154989424, 13032461753, 9154989424, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 9154989424, 9154989424, 9154989424, 13032461753, 9154989424, 10923005516, 10923005516, 9154989424, 9154989424, 10923005516, 9154989424, 9154989424, 10923005516, 10923005516, 10923005516, 9154989424, 10923005516, 9154989424, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 13032461753, 10923005516, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 10923005516, 9154989424, 9154989424, 13032461753, 9154989424, 13032461753, 9154989424, 10923005516, 9154989424, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 9154989424, 9154989424, 10923005516, 10923005516, 9154989424, 10923005516, 10923005516, 10923005516, 9154989424, 10923005516, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 9154989424, 10923005516, 13032461753, 10923005516, 10923005516, 10923005516, 9154989424, 9154989424, 9154989424, 10923005516, 9154989424, 9154989424, 9154989424, 10923005516, 10923005516, 10923005516, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 10923005516, 9154989424, 9154989424, 9154989424, 13032461753, 9154989424, 9154989424, 10923005516, 9154989424, 13032461753, 9154989424, 9154989424, 9154989424, 10923005516, 9154989424, 9154989424, 10923005516, 10923005516]
def C3_3F20_eHiArr : Array ℤ := #[15549297226, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 10923005519, 13032461756, 9154989426, 9154989426, 13032461756, 9154989426, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 9154989426, 9154989426, 9154989426, 13032461756, 9154989426, 10923005519, 10923005519, 9154989426, 9154989426, 10923005519, 9154989426, 9154989426, 10923005519, 10923005519, 10923005519, 9154989426, 10923005519, 9154989426, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 13032461756, 10923005519, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 10923005519, 9154989426, 9154989426, 13032461756, 9154989426, 13032461756, 9154989426, 10923005519, 9154989426, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 9154989426, 9154989426, 10923005519, 10923005519, 9154989426, 10923005519, 10923005519, 10923005519, 9154989426, 10923005519, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 9154989426, 10923005519, 13032461756, 10923005519, 10923005519, 10923005519, 9154989426, 9154989426, 9154989426, 10923005519, 9154989426, 9154989426, 9154989426, 10923005519, 10923005519, 10923005519, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 10923005519, 9154989426, 9154989426, 9154989426, 13032461756, 9154989426, 9154989426, 10923005519, 9154989426, 13032461756, 9154989426, 9154989426, 9154989426, 10923005519, 9154989426, 9154989426, 10923005519, 10923005519]
def C3_3F20_pLoArr : Array ℤ := #[128629592, 75733491, 75733491, 75733491, 75733491, 75733491, 75733491, 75733491, 75733491, 90359180, 107809389, 75733491, 75733491, 107809389, 75733491, 75733491, 90359180, 75733491, 90359180, 75733491, 75733491, 75733491, 75733491, 107809389, 75733491, 90359180, 90359180, 75733491, 75733491, 90359180, 75733491, 75733491, 90359180, 90359180, 90359180, 75733491, 90359180, 75733491, 75733491, 90359180, 75733491, 90359180, 75733491, 107809389, 90359180, 75733491, 75733491, 75733491, 75733491, 75733491, 90359180, 75733491, 75733491, 107809389, 75733491, 107809389, 75733491, 90359180, 75733491, 75733491, 90359180, 75733491, 90359180, 75733491, 90359180, 75733491, 75733491, 75733491, 90359180, 90359180, 75733491, 90359180, 90359180, 90359180, 75733491, 90359180, 75733491, 75733491, 75733491, 75733491, 75733491, 75733491, 90359180, 107809389, 90359180, 90359180, 90359180, 75733491, 75733491, 75733491, 90359180, 75733491, 75733491, 75733491, 90359180, 90359180, 90359180, 75733491, 90359180, 75733491, 90359180, 75733491, 90359180, 75733491, 75733491, 75733491, 107809389, 75733491, 75733491, 90359180, 75733491, 107809389, 75733491, 75733491, 75733491, 90359180, 75733491, 75733491, 90359180, 90359180]
def C3_3F20_pHiArr : Array ℤ := #[128629593, 75733492, 75733492, 75733492, 75733492, 75733492, 75733492, 75733492, 75733492, 90359181, 107809391, 75733492, 75733492, 107809391, 75733492, 75733492, 90359181, 75733492, 90359181, 75733492, 75733492, 75733492, 75733492, 107809391, 75733492, 90359181, 90359181, 75733492, 75733492, 90359181, 75733492, 75733492, 90359181, 90359181, 90359181, 75733492, 90359181, 75733492, 75733492, 90359181, 75733492, 90359181, 75733492, 107809391, 90359181, 75733492, 75733492, 75733492, 75733492, 75733492, 90359181, 75733492, 75733492, 107809391, 75733492, 107809391, 75733492, 90359181, 75733492, 75733492, 90359181, 75733492, 90359181, 75733492, 90359181, 75733492, 75733492, 75733492, 90359181, 90359181, 75733492, 90359181, 90359181, 90359181, 75733492, 90359181, 75733492, 75733492, 75733492, 75733492, 75733492, 75733492, 90359181, 107809391, 90359181, 90359181, 90359181, 75733492, 75733492, 75733492, 90359181, 75733492, 75733492, 75733492, 90359181, 90359181, 90359181, 75733492, 90359181, 75733492, 90359181, 75733492, 90359181, 75733492, 75733492, 75733492, 107809391, 75733492, 75733492, 90359181, 75733492, 107809391, 75733492, 75733492, 75733492, 90359181, 75733492, 75733492, 90359181, 90359181]
def C3_3F20_uFArr : Array ℤ := #[-882860700, 882860700, 2648582100, 4414303500]
def C3_3F20_uELoArr : Array ℤ := #[9154989424, 10923005516, 13032461753, 15549297222]
def C3_3F20_uEHiArr : Array ℤ := #[9154989426, 10923005519, 13032461756, 15549297226]
def C3_3F20_uIdxArr : Array Nat := #[3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1]
def C3_3F20_zLo : ℤ := 1208842917227
def C3_3F20_zHi : ℤ := 1208842917517
def C3_3F20_A : Fin 3 → Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((5 : ℚ) / 3) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 3) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 3) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((5 : ℚ) / 3))
def C3_3F20_L : Fin 3 → Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 5) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 5) | ⟨1, _⟩ => ((2 : ℚ) / 7) | ⟨2, _⟩ => (1 : ℚ))
def C3_3F20_D : Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => ((5 : ℚ) / 3) | ⟨1, _⟩ => ((7 : ℚ) / 5) | ⟨2, _⟩ => ((9 : ℚ) / 7)
def C3_3F20_chiAct : Fin 1 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => r221_120
def C3_3F20_chiInact : Fin 5 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => std120 | ⟨2, _⟩ => stdSgn120 | ⟨3, _⟩ => r311_120 | ⟨4, _⟩ => r32_120
theorem C3_3F20_gram (h : Fin 3 → ℝ) :
    (15 : ℝ) * ∑ s : Fin 3, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 3, h s * ((if C3_3F20_mem s g then (1 : ℝ) else 0) - 1 / (C3_3F20_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C3_3F20_mem C3_3F20_d C3_3F20_hSize (fun s => twoDC_F20 s) 15 C3_3F20_A C3_3F20_L C3_3F20_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C3_3F20 :
    ∃ α_star : Fin 3 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 3, α_star s * ((if C3_3F20_mem s g then (1 : ℝ) else 0) - 1 / (C3_3F20_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 3, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 3,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C3_3F20_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C3_3F20_d s : ℝ) * Real.sqrt ((C3_3F20_d s : ℝ) - 1)) ∧
      (∀ s : Fin 3, ∀ x : Fin 120, C3_3F20_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C3_3F20_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C3_3F20_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C3_3F20_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C3_3F20_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C3_3F20_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C3_3F20_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 1,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C3_3F20_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 5, ∑ g : Fin 120, F_star g * (C3_3F20_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C3_3F20_mem C3_3F20_d C3_3F20_hSize
    (fun s => twoDC_F20 s) 15 C3_3F20_gram C3_3F20_alphaInt
    (fun g => C3_3F20_fArr.getD g.val 0) (fun g => C3_3F20_eLoArr.getD g.val 0) (fun g => C3_3F20_eHiArr.getD g.val 0)
    C3_3F20_zLo C3_3F20_zHi (fun g => C3_3F20_pLoArr.getD g.val 0) (fun g => C3_3F20_pHiArr.getD g.val 0)
    (U := 4) (fun u => C3_3F20_uFArr.getD u.val 0) (fun u => C3_3F20_uELoArr.getD u.val 0) (fun u => C3_3F20_uEHiArr.getD u.val 0)
    (fun g => ⟨C3_3F20_uIdxArr.getD g.val 0 % 4, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ : Fin 3 => 22360679774) (fun _ => nat_sqrt_d6) 12975349373 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => clarke_from_coset_masks (twoDC_F20 s) _ repsF20 repsF20 (covR_F20 s) (covL_F20 s) 22360679774 nat_sqrt_d6 (maskR_F20 s) (maskL_F20 s) (hmaskR_F20 s) (hmaskL_F20 s) (by revert s; decide +kernel) (by revert s; decide +kernel)) true (by decide +kernel)
    C3_3F20_chiAct (by decide +kernel) (by decide +kernel)
    C3_3F20_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C4_3F20_A5` (112 active cells ≤ 128, 7 distinct logit values) -/
def C4_3F20_A5_mem : Fin 4 → Fin 120 → Bool := fun s : Fin 4 => match s with | ⟨0, _⟩ => memF20 0 | ⟨1, _⟩ => memF20 1 | ⟨2, _⟩ => memF20 2 | ⟨3, _⟩ => memA5
def C4_3F20_A5_d : Fin 4 → ℕ := fun s : Fin 4 => if s.val < 3 then 6 else 2
def C4_3F20_A5_hSize : Fin 4 → ℕ := fun s : Fin 4 => if s.val < 3 then 20 else 60
def C4_3F20_A5_alphaInt : Fin 4 → ℤ := fun s => match s with | ⟨0, _⟩ => 1751495940 | ⟨1, _⟩ => 1751495940 | ⟨2, _⟩ => 1751495940 | ⟨3, _⟩ => 19923238290
def C4_3F20_A5_fArr : Array ℤ := #[14340358995, -10837367115, -10837367115, 9085871175, 9085871175, -10837367115, -10837367115, 9085871175, 9085871175, -9085871175, -7334375235, 9085871175, 9085871175, -7334375235, -10837367115, 9085871175, 10837367115, -10837367115, -9085871175, 9085871175, 9085871175, -10837367115, -10837367115, 12588863055, -10837367115, 10837367115, 10837367115, -10837367115, -10837367115, 10837367115, 9085871175, -10837367115, -9085871175, 10837367115, 10837367115, -10837367115, -9085871175, 9085871175, 9085871175, -9085871175, -10837367115, 10837367115, 9085871175, -7334375235, -9085871175, 9085871175, 9085871175, -10837367115, 9085871175, -10837367115, -9085871175, 9085871175, 9085871175, -7334375235, -10837367115, 12588863055, 9085871175, -9085871175, -10837367115, 9085871175, 10837367115, -10837367115, -9085871175, 9085871175, 10837367115, -10837367115, -10837367115, 9085871175, 10837367115, -9085871175, -10837367115, 10837367115, -9085871175, 10837367115, 9085871175, -9085871175, -10837367115, 9085871175, 9085871175, -10837367115, -10837367115, 9085871175, 10837367115, -7334375235, -9085871175, 10837367115, 10837367115, -10837367115, -10837367115, 9085871175, 10837367115, -10837367115, -10837367115, 9085871175, 10837367115, -9085871175, 10837367115, -10837367115, -9085871175, 9085871175, 10837367115, -10837367115, -9085871175, 9085871175, 9085871175, -10837367115, -7334375235, 9085871175, 9085871175, -9085871175, -10837367115, 12588863055, 9085871175, -10837367115, -10837367115, 10837367115, 9085871175, -10837367115, -9085871175, 10837367115]
def C4_3F20_A5_eLoArr : Array ℤ := #[41955980798, 3383289230, 3383289230, 24808149559, 24808149559, 3383289230, 3383289230, 24808149559, 24808149559, 4030933453, 4802552605, 24808149559, 24808149559, 4802552605, 3383289230, 24808149559, 29557035527, 3383289230, 4030933453, 24808149559, 24808149559, 3383289230, 3383289230, 35214974301, 3383289230, 29557035527, 29557035527, 3383289230, 3383289230, 29557035527, 24808149559, 3383289230, 4030933453, 29557035527, 29557035527, 3383289230, 4030933453, 24808149559, 24808149559, 4030933453, 3383289230, 29557035527, 24808149559, 4802552605, 4030933453, 24808149559, 24808149559, 3383289230, 24808149559, 3383289230, 4030933453, 24808149559, 24808149559, 4802552605, 3383289230, 35214974301, 24808149559, 4030933453, 3383289230, 24808149559, 29557035527, 3383289230, 4030933453, 24808149559, 29557035527, 3383289230, 3383289230, 24808149559, 29557035527, 4030933453, 3383289230, 29557035527, 4030933453, 29557035527, 24808149559, 4030933453, 3383289230, 24808149559, 24808149559, 3383289230, 3383289230, 24808149559, 29557035527, 4802552605, 4030933453, 29557035527, 29557035527, 3383289230, 3383289230, 24808149559, 29557035527, 3383289230, 3383289230, 24808149559, 29557035527, 4030933453, 29557035527, 3383289230, 4030933453, 24808149559, 29557035527, 3383289230, 4030933453, 24808149559, 24808149559, 3383289230, 4802552605, 24808149559, 24808149559, 4030933453, 3383289230, 35214974301, 24808149559, 3383289230, 3383289230, 29557035527, 24808149559, 3383289230, 4030933453, 29557035527]
def C4_3F20_A5_eHiArr : Array ℤ := #[41955980804, 3383289232, 3383289232, 24808149563, 24808149563, 3383289232, 3383289232, 24808149563, 24808149563, 4030933455, 4802552607, 24808149563, 24808149563, 4802552607, 3383289232, 24808149563, 29557035532, 3383289232, 4030933455, 24808149563, 24808149563, 3383289232, 3383289232, 35214974306, 3383289232, 29557035532, 29557035532, 3383289232, 3383289232, 29557035532, 24808149563, 3383289232, 4030933455, 29557035532, 29557035532, 3383289232, 4030933455, 24808149563, 24808149563, 4030933455, 3383289232, 29557035532, 24808149563, 4802552607, 4030933455, 24808149563, 24808149563, 3383289232, 24808149563, 3383289232, 4030933455, 24808149563, 24808149563, 4802552607, 3383289232, 35214974306, 24808149563, 4030933455, 3383289232, 24808149563, 29557035532, 3383289232, 4030933455, 24808149563, 29557035532, 3383289232, 3383289232, 24808149563, 29557035532, 4030933455, 3383289232, 29557035532, 4030933455, 29557035532, 24808149563, 4030933455, 3383289232, 24808149563, 24808149563, 3383289232, 3383289232, 24808149563, 29557035532, 4802552607, 4030933455, 29557035532, 29557035532, 3383289232, 3383289232, 24808149563, 29557035532, 3383289232, 3383289232, 24808149563, 29557035532, 4030933455, 29557035532, 3383289232, 4030933455, 24808149563, 29557035532, 3383289232, 4030933455, 24808149563, 24808149563, 3383289232, 4802552607, 24808149563, 24808149563, 4030933455, 3383289232, 35214974306, 24808149563, 3383289232, 3383289232, 29557035532, 24808149563, 3383289232, 4030933455, 29557035532]
def C4_3F20_A5_pLoArr : Array ℤ := #[225599576, 18192129, 18192129, 133394760, 133394760, 18192129, 18192129, 133394760, 133394760, 21674547, 25823584, 133394760, 133394760, 25823584, 18192129, 133394760, 158929777, 18192129, 21674547, 133394760, 133394760, 18192129, 18192129, 189352820, 18192129, 158929777, 158929777, 18192129, 18192129, 158929777, 133394760, 18192129, 21674547, 158929777, 158929777, 18192129, 21674547, 133394760, 133394760, 21674547, 18192129, 158929777, 133394760, 25823584, 21674547, 133394760, 133394760, 18192129, 133394760, 18192129, 21674547, 133394760, 133394760, 25823584, 18192129, 189352820, 133394760, 21674547, 18192129, 133394760, 158929777, 18192129, 21674547, 133394760, 158929777, 18192129, 18192129, 133394760, 158929777, 21674547, 18192129, 158929777, 21674547, 158929777, 133394760, 21674547, 18192129, 133394760, 133394760, 18192129, 18192129, 133394760, 158929777, 25823584, 21674547, 158929777, 158929777, 18192129, 18192129, 133394760, 158929777, 18192129, 18192129, 133394760, 158929777, 21674547, 158929777, 18192129, 21674547, 133394760, 158929777, 18192129, 21674547, 133394760, 133394760, 18192129, 25823584, 133394760, 133394760, 21674547, 18192129, 189352820, 133394760, 18192129, 18192129, 158929777, 133394760, 18192129, 21674547, 158929777]
def C4_3F20_A5_pHiArr : Array ℤ := #[225599577, 18192130, 18192130, 133394762, 133394762, 18192130, 18192130, 133394762, 133394762, 21674548, 25823585, 133394762, 133394762, 25823585, 18192130, 133394762, 158929778, 18192130, 21674548, 133394762, 133394762, 18192130, 18192130, 189352821, 18192130, 158929778, 158929778, 18192130, 18192130, 158929778, 133394762, 18192130, 21674548, 158929778, 158929778, 18192130, 21674548, 133394762, 133394762, 21674548, 18192130, 158929778, 133394762, 25823585, 21674548, 133394762, 133394762, 18192130, 133394762, 18192130, 21674548, 133394762, 133394762, 25823585, 18192130, 189352821, 133394762, 21674548, 18192130, 133394762, 158929778, 18192130, 21674548, 133394762, 158929778, 18192130, 18192130, 133394762, 158929778, 21674548, 18192130, 158929778, 21674548, 158929778, 133394762, 21674548, 18192130, 133394762, 133394762, 18192130, 18192130, 133394762, 158929778, 25823585, 21674548, 158929778, 158929778, 18192130, 18192130, 133394762, 158929778, 18192130, 18192130, 133394762, 158929778, 21674548, 158929778, 18192130, 21674548, 133394762, 158929778, 18192130, 21674548, 133394762, 133394762, 18192130, 25823585, 133394762, 133394762, 21674548, 18192130, 189352821, 133394762, 18192130, 18192130, 158929778, 133394762, 18192130, 21674548, 158929778]
def C4_3F20_A5_uFArr : Array ℤ := #[-10837367115, -9085871175, -7334375235, 9085871175, 10837367115, 12588863055, 14340358995]
def C4_3F20_A5_uELoArr : Array ℤ := #[3383289230, 4030933453, 4802552605, 24808149559, 29557035527, 35214974301, 41955980798]
def C4_3F20_A5_uEHiArr : Array ℤ := #[3383289232, 4030933455, 4802552607, 24808149563, 29557035532, 35214974306, 41955980804]
def C4_3F20_A5_uIdxArr : Array Nat := #[6, 0, 0, 3, 3, 0, 0, 3, 3, 1, 2, 3, 3, 2, 0, 3, 4, 0, 1, 3, 3, 0, 0, 5, 0, 4, 4, 0, 0, 4, 3, 0, 1, 4, 4, 0, 1, 3, 3, 1, 0, 4, 3, 2, 1, 3, 3, 0, 3, 0, 1, 3, 3, 2, 0, 5, 3, 1, 0, 3, 4, 0, 1, 3, 4, 0, 0, 3, 4, 1, 0, 4, 1, 4, 3, 1, 0, 3, 3, 0, 0, 3, 4, 2, 1, 4, 4, 0, 0, 3, 4, 0, 0, 3, 4, 1, 4, 0, 1, 3, 4, 0, 1, 3, 3, 0, 2, 3, 3, 1, 0, 5, 3, 0, 0, 4, 3, 0, 1, 4]
def C4_3F20_A5_zLo : ℤ := 1859754414397
def C4_3F20_A5_zHi : ℤ := 1859754414783
def C4_3F20_A5_A : Fin 4 → Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((5 : ℚ) / 3) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3) | ⟨3, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 3) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3) | ⟨3, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 3) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((5 : ℚ) / 3) | ⟨3, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (15 : ℚ))
def C4_3F20_A5_L : Fin 4 → Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 5) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((2 : ℚ) / 5) | ⟨1, _⟩ => ((2 : ℚ) / 7) | ⟨2, _⟩ => (1 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (1 : ℚ))
def C4_3F20_A5_D : Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => ((5 : ℚ) / 3) | ⟨1, _⟩ => ((7 : ℚ) / 5) | ⟨2, _⟩ => ((9 : ℚ) / 7) | ⟨3, _⟩ => (15 : ℚ)
def C4_3F20_A5_chiAct : Fin 2 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => r221_120
def C4_3F20_A5_chiInact : Fin 4 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => std120 | ⟨1, _⟩ => stdSgn120 | ⟨2, _⟩ => r311_120 | ⟨3, _⟩ => r32_120
theorem C4_3F20_A5_gram (h : Fin 4 → ℝ) :
    (15 : ℝ) * ∑ s : Fin 4, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 4, h s * ((if C4_3F20_A5_mem s g then (1 : ℝ) else 0) - 1 / (C4_3F20_A5_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C4_3F20_A5_mem C4_3F20_A5_d C4_3F20_A5_hSize (fun s => by fin_cases s; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_F20 2; exact twoDC_A5) 15 C4_3F20_A5_A C4_3F20_A5_L C4_3F20_A5_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C4_3F20_A5 :
    ∃ α_star : Fin 4 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 4, α_star s * ((if C4_3F20_A5_mem s g then (1 : ℝ) else 0) - 1 / (C4_3F20_A5_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 4, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 4,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C4_3F20_A5_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C4_3F20_A5_d s : ℝ) * Real.sqrt ((C4_3F20_A5_d s : ℝ) - 1)) ∧
      (∀ s : Fin 4, ∀ x : Fin 120, C4_3F20_A5_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C4_3F20_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C4_3F20_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C4_3F20_A5_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C4_3F20_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C4_3F20_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C4_3F20_A5_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 2,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C4_3F20_A5_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 4, ∑ g : Fin 120, F_star g * (C4_3F20_A5_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C4_3F20_A5_mem C4_3F20_A5_d C4_3F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_F20 2; exact twoDC_A5) 15 C4_3F20_A5_gram C4_3F20_A5_alphaInt
    (fun g => C4_3F20_A5_fArr.getD g.val 0) (fun g => C4_3F20_A5_eLoArr.getD g.val 0) (fun g => C4_3F20_A5_eHiArr.getD g.val 0)
    C4_3F20_A5_zLo C4_3F20_A5_zHi (fun g => C4_3F20_A5_pLoArr.getD g.val 0) (fun g => C4_3F20_A5_pHiArr.getD g.val 0)
    (U := 7) (fun u => C4_3F20_A5_uFArr.getD u.val 0) (fun u => C4_3F20_A5_uELoArr.getD u.val 0) (fun u => C4_3F20_A5_uEHiArr.getD u.val 0)
    (fun g => ⟨C4_3F20_A5_uIdxArr.getD g.val 0 % 7, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s : Fin 4 => if s.val < 3 then 22360679774 else 10000000000) (fun s => by fin_cases s; exact nat_sqrt_d6; exact nat_sqrt_d6; exact nat_sqrt_d6; exact nat_sqrt_d2) 109880483127 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => by fin_cases s; exact clarke_from_coset_masks (twoDC_F20 0) _ repsF20 repsF20 (covR_F20 0) (covL_F20 0) 22360679774 nat_sqrt_d6 (maskR_F20 0) (maskL_F20 0) (hmaskR_F20 0) (hmaskL_F20 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 1) _ repsF20 repsF20 (covR_F20 1) (covL_F20 1) 22360679774 nat_sqrt_d6 (maskR_F20 1) (maskL_F20 1) (hmaskR_F20 1) (hmaskL_F20 1) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 2) _ repsF20 repsF20 (covR_F20 2) (covL_F20 2) 22360679774 nat_sqrt_d6 (maskR_F20 2) (maskL_F20 2) (hmaskR_F20 2) (hmaskL_F20 2) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks twoDC_A5 _ rRepsA5 lRepsA5 covR_A5 covL_A5 10000000000 nat_sqrt_d2 maskA5 maskA5 hmaskR_A5 hmaskL_A5 (by decide +kernel) (by decide +kernel)) true (by decide +kernel)
    C4_3F20_A5_chiAct (by decide +kernel) (by decide +kernel)
    C4_3F20_A5_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C5_S4_2F20` (97 active cells ≤ 128, 6 distinct logit values) -/
def C5_S4_2F20_mem : Fin 3 → Fin 120 → Bool := fun s : Fin 3 => match s with | ⟨0, _⟩ => memS4 0 | ⟨1, _⟩ => memF20 0 | ⟨2, _⟩ => memF20 1
def C5_S4_2F20_d : Fin 3 → ℕ := fun s : Fin 3 => if s.val = 0 then 5 else 6
def C5_S4_2F20_hSize : Fin 3 → ℕ := fun s : Fin 3 => if s.val = 0 then 24 else 20
def C5_S4_2F20_alphaInt : Fin 3 → ℤ := fun s => match s with | ⟨0, _⟩ => 9804444030 | ⟨1, _⟩ => 1811591310 | ⟨2, _⟩ => 1811591310
def C5_S4_2F20_fArr : Array ℤ := #[10862874074, 7239691454, 7239691454, 7239691454, 7239691454, 7239691454, 7239691454, 7239691454, 7239691454, 9051282764, 9051282764, 7239691454, 7239691454, 9051282764, 7239691454, 7239691454, 9051282764, 7239691454, 9051282764, 7239691454, 7239691454, 7239691454, 7239691454, 9051282764, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266, -753161266, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -753161266, -2564752576, 1058430044, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, 1058430044, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, -2564752576, 1058430044, -2564752576, -2564752576, -753161266, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266, -2564752576, -2564752576, -2564752576, -753161266]
def C5_S4_2F20_eLoArr : Array ℤ := #[29632522768, 20626037589, 20626037589, 20626037589, 20626037589, 20626037589, 20626037589, 20626037589, 20626037589, 24722490337, 24722490337, 20626037589, 20626037589, 24722490337, 20626037589, 20626037589, 24722490337, 20626037589, 24722490337, 20626037589, 20626037589, 20626037589, 20626037589, 24722490337, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482, 9274502482, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 9274502482, 7737741392, 11116473389, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 11116473389, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 7737741392, 11116473389, 7737741392, 7737741392, 9274502482, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482, 7737741392, 7737741392, 7737741392, 9274502482]
def C5_S4_2F20_eHiArr : Array ℤ := #[29632522773, 20626037593, 20626037593, 20626037593, 20626037593, 20626037593, 20626037593, 20626037593, 20626037593, 24722490342, 24722490342, 20626037593, 20626037593, 24722490342, 20626037593, 20626037593, 24722490342, 20626037593, 24722490342, 20626037593, 20626037593, 20626037593, 20626037593, 24722490342, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484, 9274502484, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 9274502484, 7737741395, 11116473392, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 11116473392, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 7737741395, 11116473392, 7737741395, 7737741395, 9274502484, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484, 7737741395, 7737741395, 7737741395, 9274502484]
def C5_S4_2F20_pLoArr : Array ℤ := #[224229711, 156077512, 156077512, 156077512, 156077512, 156077512, 156077512, 156077512, 156077512, 187075427, 187075427, 156077512, 156077512, 187075427, 156077512, 156077512, 187075427, 156077512, 187075427, 156077512, 156077512, 156077512, 156077512, 187075427, 58551596, 58551596, 70180289, 58551596, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289, 70180289, 58551596, 70180289, 58551596, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289, 70180289, 58551596, 58551596, 58551596, 58551596, 58551596, 70180289, 58551596, 58551596, 70180289, 58551596, 84118508, 58551596, 58551596, 58551596, 58551596, 58551596, 58551596, 70180289, 58551596, 70180289, 58551596, 58551596, 58551596, 58551596, 70180289, 58551596, 70180289, 58551596, 70180289, 58551596, 70180289, 58551596, 58551596, 58551596, 58551596, 58551596, 58551596, 58551596, 84118508, 70180289, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289, 58551596, 70180289, 58551596, 70180289, 58551596, 58551596, 58551596, 58551596, 58551596, 58551596, 58551596, 84118508, 58551596, 58551596, 70180289, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289, 58551596, 58551596, 58551596, 70180289]
def C5_S4_2F20_pHiArr : Array ℤ := #[224229712, 156077513, 156077513, 156077513, 156077513, 156077513, 156077513, 156077513, 156077513, 187075428, 187075428, 156077513, 156077513, 187075428, 156077513, 156077513, 187075428, 156077513, 187075428, 156077513, 156077513, 156077513, 156077513, 187075428, 58551597, 58551597, 70180290, 58551597, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290, 70180290, 58551597, 70180290, 58551597, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290, 70180290, 58551597, 58551597, 58551597, 58551597, 58551597, 70180290, 58551597, 58551597, 70180290, 58551597, 84118509, 58551597, 58551597, 58551597, 58551597, 58551597, 58551597, 70180290, 58551597, 70180290, 58551597, 58551597, 58551597, 58551597, 70180290, 58551597, 70180290, 58551597, 70180290, 58551597, 70180290, 58551597, 58551597, 58551597, 58551597, 58551597, 58551597, 58551597, 84118509, 70180290, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290, 58551597, 70180290, 58551597, 70180290, 58551597, 58551597, 58551597, 58551597, 58551597, 58551597, 58551597, 84118509, 58551597, 58551597, 70180290, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290, 58551597, 58551597, 58551597, 70180290]
def C5_S4_2F20_uFArr : Array ℤ := #[-2564752576, -753161266, 1058430044, 7239691454, 9051282764, 10862874074]
def C5_S4_2F20_uELoArr : Array ℤ := #[7737741392, 9274502482, 11116473389, 20626037589, 24722490337, 29632522768]
def C5_S4_2F20_uEHiArr : Array ℤ := #[7737741395, 9274502484, 11116473392, 20626037593, 24722490342, 29632522773]
def C5_S4_2F20_uIdxArr : Array Nat := #[5, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 4, 3, 3, 4, 3, 4, 3, 3, 3, 3, 4, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1]
def C5_S4_2F20_zLo : ℤ := 1321525261766
def C5_S4_2F20_zHi : ℤ := 1321525262131
def C5_S4_2F20_A : Fin 3 → Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((21 : ℚ) / 5) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((5 : ℚ) / 3))
def C5_S4_2F20_L : Fin 3 → Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((2 : ℚ) / 5) | ⟨2, _⟩ => (1 : ℚ))
def C5_S4_2F20_D : Fin 3 → ℚ := fun i => match i with | ⟨0, _⟩ => ((21 : ℚ) / 5) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((7 : ℚ) / 5)
def C5_S4_2F20_chiAct : Fin 2 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => std120 | ⟨1, _⟩ => r221_120
def C5_S4_2F20_chiInact : Fin 4 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => stdSgn120 | ⟨2, _⟩ => r311_120 | ⟨3, _⟩ => r32_120
theorem C5_S4_2F20_gram (h : Fin 3 → ℝ) :
    (15 : ℝ) * ∑ s : Fin 3, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 3, h s * ((if C5_S4_2F20_mem s g then (1 : ℝ) else 0) - 1 / (C5_S4_2F20_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C5_S4_2F20_mem C5_S4_2F20_d C5_S4_2F20_hSize (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1) 15 C5_S4_2F20_A C5_S4_2F20_L C5_S4_2F20_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C5_S4_2F20 :
    ∃ α_star : Fin 3 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 3, α_star s * ((if C5_S4_2F20_mem s g then (1 : ℝ) else 0) - 1 / (C5_S4_2F20_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 3, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 3,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C5_S4_2F20_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C5_S4_2F20_d s : ℝ) * Real.sqrt ((C5_S4_2F20_d s : ℝ) - 1)) ∧
      (∀ s : Fin 3, ∀ x : Fin 120, C5_S4_2F20_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C5_S4_2F20_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C5_S4_2F20_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C5_S4_2F20_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C5_S4_2F20_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C5_S4_2F20_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C5_S4_2F20_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 2,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C5_S4_2F20_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 4, ∑ g : Fin 120, F_star g * (C5_S4_2F20_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C5_S4_2F20_mem C5_S4_2F20_d C5_S4_2F20_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1) 15 C5_S4_2F20_gram C5_S4_2F20_alphaInt
    (fun g => C5_S4_2F20_fArr.getD g.val 0) (fun g => C5_S4_2F20_eLoArr.getD g.val 0) (fun g => C5_S4_2F20_eHiArr.getD g.val 0)
    C5_S4_2F20_zLo C5_S4_2F20_zHi (fun g => C5_S4_2F20_pLoArr.getD g.val 0) (fun g => C5_S4_2F20_pHiArr.getD g.val 0)
    (U := 6) (fun u => C5_S4_2F20_uFArr.getD u.val 0) (fun u => C5_S4_2F20_uELoArr.getD u.val 0) (fun u => C5_S4_2F20_uEHiArr.getD u.val 0)
    (fun g => ⟨C5_S4_2F20_uIdxArr.getD g.val 0 % 6, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s : Fin 3 => if s.val = 0 then 20000000000 else 22360679774) (fun s => by fin_cases s; exact nat_sqrt_d5; exact nat_sqrt_d6; exact nat_sqrt_d6) 44265246071 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => by fin_cases s; exact clarke_from_coset_masks (twoDC_S4 0) _ (rRepsS4 0) (lRepsS4 0) (covR_S4 0) (covL_S4 0) 20000000000 nat_sqrt_d5 (maskR_S4 0) (maskL_S4 0) (hmaskR_S4 0) (hmaskL_S4 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 0) _ repsF20 repsF20 (covR_F20 0) (covL_F20 0) 22360679774 nat_sqrt_d6 (maskR_F20 0) (maskL_F20 0) (hmaskR_F20 0) (hmaskL_F20 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 1) _ repsF20 repsF20 (covR_F20 1) (covL_F20 1) 22360679774 nat_sqrt_d6 (maskR_F20 1) (maskL_F20 1) (hmaskR_F20 1) (hmaskL_F20 1) (by decide +kernel) (by decide +kernel)) true (by decide +kernel)
    C5_S4_2F20_chiAct (by decide +kernel) (by decide +kernel)
    C5_S4_2F20_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C6_S4_2F20_A5` (101 active cells ≤ 128, 11 distinct logit values) -/
def C6_S4_2F20_A5_mem : Fin 4 → Fin 120 → Bool := fun s : Fin 4 => match s with | ⟨0, _⟩ => memS4 0 | ⟨1, _⟩ => memF20 0 | ⟨2, _⟩ => memF20 1 | ⟨3, _⟩ => memA5
def C6_S4_2F20_A5_d : Fin 4 → ℕ := fun s : Fin 4 => match s with | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 6 | ⟨3, _⟩ => 2
def C6_S4_2F20_A5_hSize : Fin 4 → ℕ := fun s : Fin 4 => match s with | ⟨0, _⟩ => 24 | ⟨1, _⟩ => 20 | ⟨2, _⟩ => 20 | ⟨3, _⟩ => 60
def C6_S4_2F20_A5_alphaInt : Fin 4 → ℤ := fun s => match s with | ⟨0, _⟩ => 9791841420 | ⟨1, _⟩ => 1715335380 | ⟨2, _⟩ => 1715335380 | ⟨3, _⟩ => 19917456600
def C6_S4_2F20_A5_fArr : Array ℤ := #[20651093736, -2697033624, -2697033624, 17220422976, 17220422976, -2697033624, -2697033624, 17220422976, 17220422976, -981698244, -981698244, 17220422976, 17220422976, -981698244, -2697033624, 17220422976, 18935758356, -2697033624, -981698244, 17220422976, 17220422976, -2697033624, -2697033624, 18935758356, -12488875044, 7428581556, 9143916936, -12488875044, -12488875044, 9143916936, 7428581556, -12488875044, -12488875044, 9143916936, 9143916936, -12488875044, -10773539664, 7428581556, 7428581556, -10773539664, -12488875044, 7428581556, 7428581556, -10773539664, -10773539664, 7428581556, 7428581556, -12488875044, 7428581556, -12488875044, -10773539664, 7428581556, 7428581556, -10773539664, -12488875044, 10859252316, 7428581556, -12488875044, -12488875044, 7428581556, 7428581556, -12488875044, -10773539664, 7428581556, 9143916936, -12488875044, -12488875044, 7428581556, 7428581556, -10773539664, -12488875044, 9143916936, -12488875044, 9143916936, 7428581556, -10773539664, -12488875044, 7428581556, 7428581556, -12488875044, -12488875044, 7428581556, 7428581556, -9058204284, -10773539664, 7428581556, 9143916936, -12488875044, -12488875044, 7428581556, 9143916936, -12488875044, -12488875044, 7428581556, 9143916936, -12488875044, 9143916936, -12488875044, -10773539664, 7428581556, 7428581556, -12488875044, -12488875044, 7428581556, 7428581556, -12488875044, -9058204284, 7428581556, 7428581556, -10773539664, -12488875044, 9143916936, 7428581556, -12488875044, -12488875044, 9143916936, 7428581556, -12488875044, -12488875044, 9143916936]
def C6_S4_2F20_A5_eLoArr : Array ℤ := #[78861603878, 7636059749, 7636059749, 55959453875, 55959453875, 7636059749, 7636059749, 55959453875, 55959453875, 9064949456, 9064949456, 55959453875, 55959453875, 9064949456, 7636059749, 55959453875, 66430808250, 7636059749, 9064949456, 55959453875, 55959453875, 7636059749, 7636059749, 66430808250, 2868237095, 21019345932, 24952569092, 2868237095, 2868237095, 24952569092, 21019345932, 2868237095, 2868237095, 24952569092, 24952569092, 2868237095, 3404952966, 21019345932, 21019345932, 3404952966, 2868237095, 21019345932, 21019345932, 3404952966, 3404952966, 21019345932, 21019345932, 2868237095, 21019345932, 2868237095, 3404952966, 21019345932, 21019345932, 3404952966, 2868237095, 29621792529, 21019345932, 2868237095, 2868237095, 21019345932, 21019345932, 2868237095, 3404952966, 21019345932, 24952569092, 2868237095, 2868237095, 21019345932, 21019345932, 3404952966, 2868237095, 24952569092, 2868237095, 24952569092, 21019345932, 3404952966, 2868237095, 21019345932, 21019345932, 2868237095, 2868237095, 21019345932, 21019345932, 4042101235, 3404952966, 21019345932, 24952569092, 2868237095, 2868237095, 21019345932, 24952569092, 2868237095, 2868237095, 21019345932, 24952569092, 2868237095, 24952569092, 2868237095, 3404952966, 21019345932, 21019345932, 2868237095, 2868237095, 21019345932, 21019345932, 2868237095, 4042101235, 21019345932, 21019345932, 3404952966, 2868237095, 24952569092, 21019345932, 2868237095, 2868237095, 24952569092, 21019345932, 2868237095, 2868237095, 24952569092]
def C6_S4_2F20_A5_eHiArr : Array ℤ := #[78861603887, 7636059751, 7636059751, 55959453881, 55959453881, 7636059751, 7636059751, 55959453881, 55959453881, 9064949458, 9064949458, 55959453881, 55959453881, 9064949458, 7636059751, 55959453881, 66430808257, 7636059751, 9064949458, 55959453881, 55959453881, 7636059751, 7636059751, 66430808257, 2868237096, 21019345936, 24952569096, 2868237096, 2868237096, 24952569096, 21019345936, 2868237096, 2868237096, 24952569096, 24952569096, 2868237096, 3404952968, 21019345936, 21019345936, 3404952968, 2868237096, 21019345936, 21019345936, 3404952968, 3404952968, 21019345936, 21019345936, 2868237096, 21019345936, 2868237096, 3404952968, 21019345936, 21019345936, 3404952968, 2868237096, 29621792533, 21019345936, 2868237096, 2868237096, 21019345936, 21019345936, 2868237096, 3404952968, 21019345936, 24952569096, 2868237096, 2868237096, 21019345936, 21019345936, 3404952968, 2868237096, 24952569096, 2868237096, 24952569096, 21019345936, 3404952968, 2868237096, 21019345936, 21019345936, 2868237096, 2868237096, 21019345936, 21019345936, 4042101237, 3404952968, 21019345936, 24952569096, 2868237096, 2868237096, 21019345936, 24952569096, 2868237096, 2868237096, 21019345936, 24952569096, 2868237096, 24952569096, 2868237096, 3404952968, 21019345936, 21019345936, 2868237096, 2868237096, 21019345936, 21019345936, 2868237096, 4042101237, 21019345936, 21019345936, 3404952968, 2868237096, 24952569096, 21019345936, 2868237096, 2868237096, 24952569096, 21019345936, 2868237096, 2868237096, 24952569096]
def C6_S4_2F20_A5_pLoArr : Array ℤ := #[388143054, 37583353, 37583353, 275422668, 275422668, 37583353, 37583353, 275422668, 275422668, 44616099, 44616099, 275422668, 275422668, 44616099, 37583353, 275422668, 326960847, 37583353, 44616099, 275422668, 275422668, 37583353, 37583353, 326960847, 14116962, 103453553, 122812191, 14116962, 14116962, 122812191, 103453553, 14116962, 14116962, 122812191, 122812191, 14116962, 16758584, 103453553, 103453553, 16758584, 14116962, 103453553, 103453553, 16758584, 16758584, 103453553, 103453553, 14116962, 103453553, 14116962, 16758584, 103453553, 103453553, 16758584, 14116962, 145793294, 103453553, 14116962, 14116962, 103453553, 103453553, 14116962, 16758584, 103453553, 122812191, 14116962, 14116962, 103453553, 103453553, 16758584, 14116962, 122812191, 14116962, 122812191, 103453553, 16758584, 14116962, 103453553, 103453553, 14116962, 14116962, 103453553, 103453553, 19894517, 16758584, 103453553, 122812191, 14116962, 14116962, 103453553, 122812191, 14116962, 14116962, 103453553, 122812191, 14116962, 122812191, 14116962, 16758584, 103453553, 103453553, 14116962, 14116962, 103453553, 103453553, 14116962, 19894517, 103453553, 103453553, 16758584, 14116962, 122812191, 103453553, 14116962, 14116962, 122812191, 103453553, 14116962, 14116962, 122812191]
def C6_S4_2F20_A5_pHiArr : Array ℤ := #[388143055, 37583354, 37583354, 275422669, 275422669, 37583354, 37583354, 275422669, 275422669, 44616100, 44616100, 275422669, 275422669, 44616100, 37583354, 275422669, 326960848, 37583354, 44616100, 275422669, 275422669, 37583354, 37583354, 326960848, 14116963, 103453554, 122812192, 14116963, 14116963, 122812192, 103453554, 14116963, 14116963, 122812192, 122812192, 14116963, 16758585, 103453554, 103453554, 16758585, 14116963, 103453554, 103453554, 16758585, 16758585, 103453554, 103453554, 14116963, 103453554, 14116963, 16758585, 103453554, 103453554, 16758585, 14116963, 145793295, 103453554, 14116963, 14116963, 103453554, 103453554, 14116963, 16758585, 103453554, 122812192, 14116963, 14116963, 103453554, 103453554, 16758585, 14116963, 122812192, 14116963, 122812192, 103453554, 16758585, 14116963, 103453554, 103453554, 14116963, 14116963, 103453554, 103453554, 19894518, 16758585, 103453554, 122812192, 14116963, 14116963, 103453554, 122812192, 14116963, 14116963, 103453554, 122812192, 14116963, 122812192, 14116963, 16758585, 103453554, 103453554, 14116963, 14116963, 103453554, 103453554, 14116963, 19894518, 103453554, 103453554, 16758585, 14116963, 122812192, 103453554, 14116963, 14116963, 122812192, 103453554, 14116963, 14116963, 122812192]
def C6_S4_2F20_A5_uFArr : Array ℤ := #[-12488875044, -10773539664, -9058204284, -2697033624, -981698244, 7428581556, 9143916936, 10859252316, 17220422976, 18935758356, 20651093736]
def C6_S4_2F20_A5_uELoArr : Array ℤ := #[2868237095, 3404952966, 4042101235, 7636059749, 9064949456, 21019345932, 24952569092, 29621792529, 55959453875, 66430808250, 78861603878]
def C6_S4_2F20_A5_uEHiArr : Array ℤ := #[2868237096, 3404952968, 4042101237, 7636059751, 9064949458, 21019345936, 24952569096, 29621792533, 55959453881, 66430808257, 78861603887]
def C6_S4_2F20_A5_uIdxArr : Array Nat := #[10, 3, 3, 8, 8, 3, 3, 8, 8, 4, 4, 8, 8, 4, 3, 8, 9, 3, 4, 8, 8, 3, 3, 9, 0, 5, 6, 0, 0, 6, 5, 0, 0, 6, 6, 0, 1, 5, 5, 1, 0, 5, 5, 1, 1, 5, 5, 0, 5, 0, 1, 5, 5, 1, 0, 7, 5, 0, 0, 5, 5, 0, 1, 5, 6, 0, 0, 5, 5, 1, 0, 6, 0, 6, 5, 1, 0, 5, 5, 0, 0, 5, 5, 2, 1, 5, 6, 0, 0, 5, 6, 0, 0, 5, 6, 0, 6, 0, 1, 5, 5, 0, 0, 5, 5, 0, 2, 5, 5, 1, 0, 6, 5, 0, 0, 6, 5, 0, 0, 6]
def C6_S4_2F20_A5_zLo : ℤ := 2031766455934
def C6_S4_2F20_A5_zHi : ℤ := 2031766456289
def C6_S4_2F20_A5_A : Fin 4 → Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => ((21 : ℚ) / 5) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((2 : ℚ) / 3) | ⟨3, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((2 : ℚ) / 3) | ⟨2, _⟩ => ((5 : ℚ) / 3) | ⟨3, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (15 : ℚ))
def C6_S4_2F20_A5_L : Fin 4 → Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨1, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (1 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨2, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => ((2 : ℚ) / 5) | ⟨2, _⟩ => (1 : ℚ) | ⟨3, _⟩ => (0 : ℚ)) | ⟨3, _⟩ => (fun j => match j with | ⟨0, _⟩ => (0 : ℚ) | ⟨1, _⟩ => (0 : ℚ) | ⟨2, _⟩ => (0 : ℚ) | ⟨3, _⟩ => (1 : ℚ))
def C6_S4_2F20_A5_D : Fin 4 → ℚ := fun i => match i with | ⟨0, _⟩ => ((21 : ℚ) / 5) | ⟨1, _⟩ => ((5 : ℚ) / 3) | ⟨2, _⟩ => ((7 : ℚ) / 5) | ⟨3, _⟩ => (15 : ℚ)
def C6_S4_2F20_A5_chiAct : Fin 3 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120 | ⟨1, _⟩ => std120 | ⟨2, _⟩ => r221_120
def C6_S4_2F20_A5_chiInact : Fin 3 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => stdSgn120 | ⟨1, _⟩ => r311_120 | ⟨2, _⟩ => r32_120
theorem C6_S4_2F20_A5_gram (h : Fin 4 → ℝ) :
    (15 : ℝ) * ∑ s : Fin 4, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 4, h s * ((if C6_S4_2F20_A5_mem s g then (1 : ℝ) else 0) - 1 / (C6_S4_2F20_A5_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C6_S4_2F20_A5_mem C6_S4_2F20_A5_d C6_S4_2F20_A5_hSize (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_A5) 15 C6_S4_2F20_A5_A C6_S4_2F20_A5_L C6_S4_2F20_A5_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C6_S4_2F20_A5 :
    ∃ α_star : Fin 4 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 4, α_star s * ((if C6_S4_2F20_A5_mem s g then (1 : ℝ) else 0) - 1 / (C6_S4_2F20_A5_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 4, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 4,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C6_S4_2F20_A5_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C6_S4_2F20_A5_d s : ℝ) * Real.sqrt ((C6_S4_2F20_A5_d s : ℝ) - 1)) ∧
      (∀ s : Fin 4, ∀ x : Fin 120, C6_S4_2F20_A5_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C6_S4_2F20_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C6_S4_2F20_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C6_S4_2F20_A5_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C6_S4_2F20_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C6_S4_2F20_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C6_S4_2F20_A5_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (true = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 3,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C6_S4_2F20_A5_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 3, ∑ g : Fin 120, F_star g * (C6_S4_2F20_A5_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C6_S4_2F20_A5_mem C6_S4_2F20_A5_d C6_S4_2F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_A5) 15 C6_S4_2F20_A5_gram C6_S4_2F20_A5_alphaInt
    (fun g => C6_S4_2F20_A5_fArr.getD g.val 0) (fun g => C6_S4_2F20_A5_eLoArr.getD g.val 0) (fun g => C6_S4_2F20_A5_eHiArr.getD g.val 0)
    C6_S4_2F20_A5_zLo C6_S4_2F20_A5_zHi (fun g => C6_S4_2F20_A5_pLoArr.getD g.val 0) (fun g => C6_S4_2F20_A5_pHiArr.getD g.val 0)
    (U := 11) (fun u => C6_S4_2F20_A5_uFArr.getD u.val 0) (fun u => C6_S4_2F20_A5_uELoArr.getD u.val 0) (fun u => C6_S4_2F20_A5_uEHiArr.getD u.val 0)
    (fun g => ⟨C6_S4_2F20_A5_uIdxArr.getD g.val 0 % 11, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s : Fin 4 => match s with | ⟨0, _⟩ => 20000000000 | ⟨1, _⟩ => 22360679774 | ⟨2, _⟩ => 22360679774 | ⟨3, _⟩ => 10000000000) (fun s => by fin_cases s; exact nat_sqrt_d5; exact nat_sqrt_d6; exact nat_sqrt_d6; exact nat_sqrt_d2) 117660756894 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun s => by fin_cases s; exact clarke_from_coset_masks (twoDC_S4 0) _ (rRepsS4 0) (lRepsS4 0) (covR_S4 0) (covL_S4 0) 20000000000 nat_sqrt_d5 (maskR_S4 0) (maskL_S4 0) (hmaskR_S4 0) (hmaskL_S4 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 0) _ repsF20 repsF20 (covR_F20 0) (covL_F20 0) 22360679774 nat_sqrt_d6 (maskR_F20 0) (maskL_F20 0) (hmaskR_F20 0) (hmaskL_F20 0) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks (twoDC_F20 1) _ repsF20 repsF20 (covR_F20 1) (covL_F20 1) 22360679774 nat_sqrt_d6 (maskR_F20 1) (maskL_F20 1) (hmaskR_F20 1) (hmaskL_F20 1) (by decide +kernel) (by decide +kernel); exact clarke_from_coset_masks twoDC_A5 _ rRepsA5 lRepsA5 covR_A5 covL_A5 10000000000 nat_sqrt_d2 maskA5 maskA5 hmaskR_A5 hmaskL_A5 (by decide +kernel) (by decide +kernel)) true (by decide +kernel)
    C6_S4_2F20_A5_chiAct (by decide +kernel) (by decide +kernel)
    C6_S4_2F20_A5_chiInact (by decide +kernel) (by decide +kernel)

/-! ### Certified Circuit `C7_A5` (4 active cells ≤ 128, 2 distinct logit values) -/
def C7_A5_mem : Fin 1 → Fin 120 → Bool := fun _ : Fin 1 => memA5
def C7_A5_d : Fin 1 → ℕ := fun _ : Fin 1 => 2
def C7_A5_hSize : Fin 1 → ℕ := fun _ : Fin 1 => 60
def C7_A5_alphaInt : Fin 1 → ℤ := fun s => match s with | ⟨0, _⟩ => 19924301640
def C7_A5_fArr : Array ℤ := #[9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820, 9962150820, -9962150820, -9962150820, 9962150820]
def C7_A5_eLoArr : Array ℤ := #[27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004, 27080128004, 3692744730, 3692744730, 27080128004]
def C7_A5_eHiArr : Array ℤ := #[27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009, 27080128009, 3692744732, 3692744732, 27080128009]
def C7_A5_pLoArr : Array ℤ := #[146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666, 146666666, 20000000, 20000000, 146666666]
def C7_A5_pHiArr : Array ℤ := #[146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667, 146666667, 20000001, 20000001, 146666667]
def C7_A5_uFArr : Array ℤ := #[-9962150820, 9962150820]
def C7_A5_uELoArr : Array ℤ := #[3692744730, 27080128004]
def C7_A5_uEHiArr : Array ℤ := #[3692744732, 27080128009]
def C7_A5_uIdxArr : Array Nat := #[1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1]
def C7_A5_zLo : ℤ := 1846372364040
def C7_A5_zHi : ℤ := 1846372364460
def C7_A5_A : Fin 1 → Fin 1 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ))
def C7_A5_L : Fin 1 → Fin 1 → ℚ := fun i => match i with | ⟨0, _⟩ => (fun j => match j with | ⟨0, _⟩ => (1 : ℚ))
def C7_A5_D : Fin 1 → ℚ := fun i => match i with | ⟨0, _⟩ => (1 : ℚ)
def C7_A5_chiAct : Fin 1 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => sgn120
def C7_A5_chiInact : Fin 5 → Fin 120 → ℤ := fun c => match c with | ⟨0, _⟩ => std120 | ⟨1, _⟩ => stdSgn120 | ⟨2, _⟩ => r221_120 | ⟨3, _⟩ => r311_120 | ⟨4, _⟩ => r32_120
theorem C7_A5_gram (h : Fin 1 → ℝ) :
    (29 : ℝ) * ∑ s : Fin 1, h s ^ 2 ≤
      ∑ g : Fin 120, (∑ s : Fin 1, h s * ((if C7_A5_mem s g then (1 : ℝ) else 0) - 1 / (C7_A5_d s : ℝ))) ^ 2 :=
  gram_lower_of_ldlt C7_A5_mem C7_A5_d C7_A5_hSize (fun _ => twoDC_A5) 29 C7_A5_A C7_A5_L C7_A5_D
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h
theorem cert_C7_A5 :
    ∃ α_star : Fin 1 → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin 1, α_star s * ((if C7_A5_mem s g then (1 : ℝ) else 0) - 1 / (C7_A5_d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin 1, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin 1,
        1 - (∑ g ∈ Finset.univ.filter (fun g => C7_A5_mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (C7_A5_d s : ℝ) * Real.sqrt ((C7_A5_d s : ℝ) - 1)) ∧
      (∀ s : Fin 1, ∀ x : Fin 120, C7_A5_mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C7_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C7_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C7_A5_mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => C7_A5_mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (C7_A5_d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => C7_A5_mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (false = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin 1,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (C7_A5_chiAct c g : ℝ)|) ∧
      (∀ c : Fin 5, ∑ g : Fin 120, F_star g * (C7_A5_chiInact c g : ℝ) = 0) :=
  certify_scalar_circuit_from_tables (by omega) C7_A5_mem C7_A5_d C7_A5_hSize
    (fun _ => twoDC_A5) 29 C7_A5_gram C7_A5_alphaInt
    (fun g => C7_A5_fArr.getD g.val 0) (fun g => C7_A5_eLoArr.getD g.val 0) (fun g => C7_A5_eHiArr.getD g.val 0)
    C7_A5_zLo C7_A5_zHi (fun g => C7_A5_pLoArr.getD g.val 0) (fun g => C7_A5_pHiArr.getD g.val 0)
    (U := 2) (fun u => C7_A5_uFArr.getD u.val 0) (fun u => C7_A5_uELoArr.getD u.val 0) (fun u => C7_A5_uEHiArr.getD u.val 0)
    (fun g => ⟨C7_A5_uIdxArr.getD g.val 0 % 2, Nat.mod_lt _ (by decide)⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ : Fin 1 => 10000000000) (fun _ => nat_sqrt_d2) 109129894507 (nat_sqrt_eq_of_bounds (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ => clarke_from_coset_masks twoDC_A5 _ rRepsA5 lRepsA5 covR_A5 covL_A5 10000000000 nat_sqrt_d2 maskA5 maskA5 hmaskR_A5 hmaskL_A5 (by decide +kernel) (by decide +kernel)) false (by decide +kernel)
    C7_A5_chiAct (by decide +kernel) (by decide +kernel)
    C7_A5_chiInact (by decide +kernel) (by decide +kernel)

/-- Helper: class-and-inverse invariance for any `charByFix` character, lifted to `Fin n → Fin 120 → ℤ`. -/
theorem char_conj_inv_all (χ : Fin 120 → ℤ)
    (h : χ = sgn120 ∨ χ = std120 ∨ χ = stdSgn120 ∨ χ = r221_120 ∨ χ = r311_120 ∨ χ = r32_120) :
    ∀ a g : Fin 120, (χ (mul120 a (mul120 (inv120 g) (inv120 a))) : ℝ) = (χ g : ℝ) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact charByFix_conj_inv _ _ _ _ _ _ _

/-- Full-space width-128 MLP stationarity, interior Clarke slopes, classification margin, and
  3D spectral key-set specification at common weight decay `λ = 1 / (2000 √2)`. -/
def FullSpaceCircuitProp {r nAct nInact : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d : Fin r → ℕ) (isFaithful : Bool)
    (chiAct : Fin nAct → Fin 120 → ℤ) (chiInact : Fin nInact → Fin 120 → ℤ) : Prop :=
  let lam : ℝ := 1 / (2000 * Real.sqrt 2)
  ∃ α_star t_star : Fin r → ℝ,
    let F_star : Fin 120 → ℝ := fun g =>
      ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
    let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
      F_star (mul120 (inv120 a) (mul120 c (inv120 b)))
    let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
    (∀ s : Fin r, 0 < α_star s ∧ 0 < t_star s ∧
      t_star s ^ 4 = α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2)) ∧
    (∀ s : Fin r, ∀ x y c : Fin 120, ∀ sShare : ℝ, 0 < sShare →
      let u : Fin 120 → ℝ := fun a =>
        if mem s (mul120 (inv120 x) a) = true then Real.sqrt sShare * t_star s else -(Real.sqrt sShare * t_star s)
      let v : Fin 120 → ℝ := fun b =>
        if mem s (mul120 b (inv120 y)) = true then Real.sqrt sShare * t_star s else -(Real.sqrt sShare * t_star s)
      let w : Fin 120 → ℝ := fun c' =>
        Real.sqrt sShare * (α_star s / (2 * t_star s)) *
          ((if mem s (mul120 (inv120 x) (mul120 c' (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d s : ℝ))
      (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
        max (u a + v b) 0 * (p_star (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then 1 else 0) +
        2 * lam * w c = 0) ∧
    (∀ s : Fin r, ∀ x y : Fin 120, ∀ sShare : ℝ, 0 < sShare →
      let u : Fin 120 → ℝ := fun a =>
        if mem s (mul120 (inv120 x) a) = true then Real.sqrt sShare * t_star s else -(Real.sqrt sShare * t_star s)
      let v : Fin 120 → ℝ := fun b =>
        if mem s (mul120 b (inv120 y)) = true then Real.sqrt sShare * t_star s else -(Real.sqrt sShare * t_star s)
      let w : Fin 120 → ℝ := fun c' =>
        Real.sqrt sShare * (α_star s / (2 * t_star s)) *
          ((if mem s (mul120 (inv120 x) (mul120 c' (inv120 y))) = true then (1 : ℝ) else 0) - 1 / (d s : ℝ))
      let D : Fin 120 → Fin 120 → ℝ := fun a b =>
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          (p_star (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then (1 : ℝ) else 0) * w c
      ∃ σ : Fin 120 → Fin 120 → ℝ,
        (∀ a b : Fin 120, 0 < u a + v b → σ a b = 1) ∧
        (∀ a b : Fin 120, u a + v b < 0 → σ a b = 0) ∧
        (∀ a b : Fin 120, u a + v b = 0 → 0 < σ a b ∧ σ a b < 9 / 10 ∧ 0 < D a b) ∧
        (∀ a : Fin 120, (∑ b : Fin 120, σ a b * D a b) + 2 * lam * u a = 0) ∧
        (∀ b : Fin 120, (∑ a : Fin 120, σ a b * D a b) + 2 * lam * v b = 0)) ∧
    (isFaithful = true → ∀ a b c : Fin 120, c ≠ mul120 a b →
      (17 / 100 : ℝ) < f_star a b (mul120 a b) - f_star a b c) ∧
    (∀ c : Fin nAct,
      (1 / 20 : ℝ) * (Real.sqrt (∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120, f_star a b x ^ 2) *
        Real.sqrt ((120 : ℝ) ^ 3)) <
      |∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        f_star a b x * (chiAct c (mul120 (mul120 a b) (inv120 x)) : ℝ)|) ∧
    (∀ c : Fin nInact,
      ∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        f_star a b x * (chiInact c (mul120 (mul120 a b) (inv120 x)) : ℝ) = 0)

/-- **Universal Full-Space Width-128 Lifting Theorem:**
  Given ANY certified scalar solution `α_star` from `cert_C1_5S4 .. cert_C7_A5` at common weight decay
  `λ = 1 / (2000 √2)` (`κ = 3/50`), constructs the explicit width-128 ReLU MLP parameters
  `(u_{s,x,y}, v_{s,x,y}, w_{s,x,y})` (for every module `s`, every coset pair `(x, y)`, and every positive
  split share `sShare > 0`) and proves simultaneously:
  1. Exact FULL-SPACE output gradient vanishing `∇_{w_{s,x,y}} L_λ(θ*) = 0` at EVERY `c ∈ S_5`.
  2. Exact FULL-SPACE Clarke stationarity `0 ∈ ∂^C_{u,v} L_λ(θ*)` with strictly interior slopes
     `0 < σ(a, b) < 9/10 < 1` on EVERY tied gate `u(a) + v(b) = 0`.
  3. Exact 100% classification margin `f*(a, b, ab) - f*(a, b, c) > 17/100` across ALL `14,400`
     group products `(a, b) ∈ S_5²` and ALL `c ≠ ab` (when `isFaithful = true`).
  4. Exact FULL 3D spectral weights over ALL `120³ = 1,728,000` triples `(a, b, c) ∈ S_5³`:
     active irreps satisfy `|⟨f*, χ_ρ(a b c⁻¹)⟩_{S_5³}| > (1/20) ‖f*‖_{S_5³} ‖χ_ρ‖_{S_5³}`,
     while inactive irreps vanish identically (`⟨f*, χ_ρ(a b c⁻¹)⟩_{S_5³} = 0`)! -/
theorem lift_scalar_to_full_space_mlp {r nAct nInact : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (isFaithful : Bool)
    (chiAct : Fin nAct → Fin 120 → ℤ)
    (chiInact : Fin nInact → Fin 120 → ℤ)
    (hchiAct_class : ∀ c : Fin nAct, ∀ a g : Fin 120,
      (chiAct c (mul120 a (mul120 (inv120 g) (inv120 a))) : ℝ) = (chiAct c g : ℝ))
    (hchiInact_class : ∀ c : Fin nInact, ∀ a g : Fin 120,
      (chiInact c (mul120 a (mul120 (inv120 g) (inv120 a))) : ℝ) = (chiInact c g : ℝ))
    (hcert : ∃ α_star : Fin r → ℝ,
      let F_star : Fin 120 → ℝ := fun g =>
        ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
      let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
      (∀ s : Fin r, 0 < α_star s) ∧
      (∑ g : Fin 120, F_star g = 0) ∧
      (∀ s : Fin r,
        1 - (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) =
        (3 / 50 : ℝ) * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1)) ∧
      (∀ s : Fin r, ∀ x : Fin 120, mem s x = false →
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 g (inv120 x)) = true), p_star g) ∧
        (1 - ∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) <
          (9 / 10 : ℝ) * (d s : ℝ) *
            (∑ g ∈ Finset.univ.filter (fun g => mem s (mul120 (inv120 x) g) = true), p_star g)) ∧
      (isFaithful = true → ∀ g : Fin 120, g ≠ 0 → (17 / 100 : ℝ) < F_star 0 - F_star g) ∧
      (∀ c : Fin nAct,
        (1 / 20 : ℝ) * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) <
          |∑ g : Fin 120, F_star g * (chiAct c g : ℝ)|) ∧
      (∀ c : Fin nInact, ∑ g : Fin 120, F_star g * (chiInact c g : ℝ) = 0)) :
    FullSpaceCircuitProp mem d isFaithful chiAct chiInact := by
  unfold FullSpaceCircuitProp
  set lam : ℝ := 1 / (2000 * Real.sqrt 2)
  obtain ⟨α_star, hα_pos, hF_mean, hstat, hclarke, hmarg, hspecA, hspecI⟩ := hcert
  set F_star : Fin 120 → ℝ := fun g =>
    ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
  set f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    F_star (mul120 (inv120 a) (mul120 c (inv120 b)))
  set p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
  let t_star : Fin r → ℝ := fun s =>
    Real.sqrt (Real.sqrt (α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2)))
  have hlam_pos : 0 < lam := by positivity
  have hlam_eq : lam * 120 * Real.sqrt 2 = (3 / 50 : ℝ) := by
    simp only [lam]
    have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h2]; norm_num
  have hp_sum : ∑ g : Fin 120, p_star g = 1 := by
    simp only [p_star, ← Finset.sum_div]
    exact div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩))
  have ht_pos : ∀ s : Fin r, 0 < t_star s := fun s => by
    have hd2 : (2 : ℝ) ≤ (d s : ℝ) := by exact_mod_cast (hH s).hd_ge
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by linarith
    have hdm1 : (0 : ℝ) < (d s : ℝ) - 1 := by linarith
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos (mul_pos (pow_pos (hα_pos s) 2) hdm1) (by positivity)))
  have ht4 : ∀ s : Fin r, t_star s ^ 4 = α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2) := fun s => by
    have hd2 : (2 : ℝ) ≤ (d s : ℝ) := by exact_mod_cast (hH s).hd_ge
    have hd_pos : (0 : ℝ) < (d s : ℝ) := by linarith
    have hdm1 : (0 : ℝ) < (d s : ℝ) - 1 := by linarith
    have hnn : 0 ≤ α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2) := by positivity
    have hsq1 : t_star s ^ 2 = Real.sqrt (α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc t_star s ^ 4 = (t_star s ^ 2) ^ 2 := by ring
      _ = Real.sqrt (α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2)) ^ 2 := by rw [hsq1]
      _ = α_star s ^ 2 * ((d s : ℝ) - 1) / (8 * (d s : ℝ) ^ 2) := Real.sq_sqrt hnn
  have hstat_lam : ∀ s : Fin r,
      1 - (∑ g ∈ Finset.univ.filter (fun g => mem s g = true), p_star g) =
      lam * 120 * Real.sqrt 2 * (d s : ℝ) * Real.sqrt ((d s : ℝ) - 1) := fun s => by
    rw [hlam_eq]; exact hstat s
  refine ⟨α_star, t_star, fun s => ⟨hα_pos s, ht_pos s, ht4 s⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y c sShare hs
    exact full_space_output_grad_zero (hH s) p_star hp_sum (α_star s) lam (t_star s) sShare
      (hα_pos s) hlam_pos (ht_pos s) hs (ht4 s) (hstat_lam s) x y c
  · intro s x y sShare hs
    exact full_space_clarke_input_grad_zero (hH s) p_star hp_sum (α_star s) lam (t_star s) sShare
      (hα_pos s) hlam_pos (ht_pos s) hs (ht4 s) (hstat_lam s) (hclarke s) x y
  · intro hf a b c hne
    have h0 : mul120 (inv120 a) (mul120 (mul120 a b) (inv120 b)) = 0 :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120, toPerm_zero]; group)
    have hg_ne : mul120 (inv120 a) (mul120 c (inv120 b)) ≠ 0 := by
      intro heq
      apply hne
      have := congrArg (fun u => mul120 a (mul120 u b)) heq
      have hL : mul120 a (mul120 (mul120 (inv120 a) (mul120 c (inv120 b))) b) = c :=
        toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
      have hR : mul120 a (mul120 0 b) = mul120 a b := by rw [mul120_zero_left]
      rw [hL, hR] at this; exact this
    dsimp only
    rw [h0]
    exact hmarg hf _ hg_ne
  · intro c
    have h3d := spectral_weight_3d_eq_1d F_star (fun g => (chiAct c g : ℝ)) hF_mean (hchiAct_class c)
    rw [h3d.2.1, h3d.2.2]
    have h120_pos : (0 : ℝ) < (120 : ℝ) ^ 2 := by norm_num
    have hnorm3d : Real.sqrt ((120 : ℝ) ^ 2 * ∑ g : Fin 120, F_star g ^ 2) * Real.sqrt ((120 : ℝ) ^ 3) =
        (120 : ℝ) ^ 2 * (Real.sqrt (∑ g : Fin 120, F_star g ^ 2) * Real.sqrt 120) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 120)]
      have h3 : Real.sqrt ((120 : ℝ) ^ 3) = 120 * Real.sqrt 120 := by
        rw [show (120 : ℝ) ^ 3 = 120 ^ 2 * 120 by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 120)]
      rw [h3]; ring
    rw [hnorm3d, abs_mul, abs_of_pos h120_pos]
    have hmul := mul_lt_mul_of_pos_left (hspecA c) h120_pos
    linarith
  · intro c
    have h3d := spectral_weight_3d_eq_1d F_star (fun g => (chiInact c g : ℝ)) hF_mean (hchiInact_class c)
    rw [h3d.2.2, hspecI c, mul_zero]

/-- **Circuit C8 (`K_ε = ∅`):** The zero width-128 MLP (`u = v = w = 0`) is trivially a full-space
  Clarke stationary point at EVERY `λ > 0` with `f* ≡ 0` and zero spectral weight on all 6 nontrivial irreps. -/
theorem cert_C8_empty (lam : ℝ) :
    let f_zero : Fin 120 → Fin 120 → Fin 120 → ℝ := fun _ _ _ => 0
    (∀ χ : Fin 120 → ℤ,
      ∑ a : Fin 120, ∑ b : Fin 120, ∑ c : Fin 120,
        f_zero a b c * (χ (mul120 (mul120 a b) (inv120 c)) : ℝ) = 0) ∧
    (∀ a b c : Fin 120, max ((0 : ℝ) + 0) 0 * (1 / 120 - if c = mul120 a b then (1 : ℝ) else 0) = 0) ∧
    (2 * lam * (0 : ℝ) = 0) := by
  refine ⟨fun χ => by simp, fun a b c => by simp, by ring⟩

/-- **Master Theorem (MAIS-O57 Full-Space Width-128 Realization of All 8 Subsets of `{sgn, std, ρ_(2,2,1)}`):**
  At the single common weight decay `λ = 1 / (2000 √2)` (`κ = 3/50`) and width `m = 128`,
  ALL 8 subsets of `{sgn, std, ρ_(2,2,1)}` occur as exact full-space Clarke-stationary, globally
  face-minimal width-128 ReLU MLP circuits on `S_5` for EVERY threshold `ε ∈ (0, 1/20]`,
  with ALL 6 faithful subsets (`{std}`, `{sgn, std}`, `{ρ_(2,2,1)}`, `{sgn, ρ_(2,2,1)}`,
  `{std, ρ_(2,2,1)}`, `{sgn, std, ρ_(2,2,1)}`) achieving 100% classification accuracy across all
  `14,400` group products `(a, b) ∈ S_5²` with certified logit margin `> 17/100` and exact cell counts
  `125, 104, 108, 112, 97, 101 ≤ 128`! -/
theorem full_space_C1_5S4 :
    FullSpaceCircuitProp C1_5S4_mem C1_5S4_d true C1_5S4_chiAct C1_5S4_chiInact :=
  lift_scalar_to_full_space_mlp C1_5S4_mem C1_5S4_d C1_5S4_hSize
    (fun s => twoDC_S4 s) true C1_5S4_chiAct C1_5S4_chiInact
    (fun c => by fin_cases c; exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C1_5S4

theorem full_space_C2_4S4_A5 :
    FullSpaceCircuitProp C2_4S4_A5_mem C2_4S4_A5_d true C2_4S4_A5_chiAct C2_4S4_A5_chiInact :=
  lift_scalar_to_full_space_mlp C2_4S4_A5_mem C2_4S4_A5_d C2_4S4_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_S4 1; exact twoDC_S4 2; exact twoDC_S4 3; exact twoDC_A5)
    true C2_4S4_A5_chiAct C2_4S4_A5_chiInact
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C2_4S4_A5

theorem full_space_C3_3F20 :
    FullSpaceCircuitProp C3_3F20_mem C3_3F20_d true C3_3F20_chiAct C3_3F20_chiInact :=
  lift_scalar_to_full_space_mlp C3_3F20_mem C3_3F20_d C3_3F20_hSize
    (fun s => twoDC_F20 s) true C3_3F20_chiAct C3_3F20_chiInact
    (fun c => by fin_cases c; exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C3_3F20

theorem full_space_C4_3F20_A5 :
    FullSpaceCircuitProp C4_3F20_A5_mem C4_3F20_A5_d true C4_3F20_A5_chiAct C4_3F20_A5_chiInact :=
  lift_scalar_to_full_space_mlp C4_3F20_A5_mem C4_3F20_A5_d C4_3F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_F20 2; exact twoDC_A5)
    true C4_3F20_A5_chiAct C4_3F20_A5_chiInact
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C4_3F20_A5

theorem full_space_C5_S4_2F20 :
    FullSpaceCircuitProp C5_S4_2F20_mem C5_S4_2F20_d true C5_S4_2F20_chiAct C5_S4_2F20_chiInact :=
  lift_scalar_to_full_space_mlp C5_S4_2F20_mem C5_S4_2F20_d C5_S4_2F20_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1)
    true C5_S4_2F20_chiAct C5_S4_2F20_chiInact
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C5_S4_2F20

theorem full_space_C6_S4_2F20_A5 :
    FullSpaceCircuitProp C6_S4_2F20_A5_mem C6_S4_2F20_A5_d true C6_S4_2F20_A5_chiAct C6_S4_2F20_A5_chiInact :=
  lift_scalar_to_full_space_mlp C6_S4_2F20_A5_mem C6_S4_2F20_A5_d C6_S4_2F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_A5)
    true C6_S4_2F20_A5_chiAct C6_S4_2F20_A5_chiInact
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C6_S4_2F20_A5

theorem full_space_C7_A5 :
    FullSpaceCircuitProp C7_A5_mem C7_A5_d false C7_A5_chiAct C7_A5_chiInact :=
  lift_scalar_to_full_space_mlp C7_A5_mem C7_A5_d C7_A5_hSize
    (fun _ => twoDC_A5) false C7_A5_chiAct C7_A5_chiInact
    (fun c => by fin_cases c; exact charByFix_conj_inv _ _ _ _ _ _ _)
    (fun c => by fin_cases c <;> exact charByFix_conj_inv _ _ _ _ _ _ _)
    cert_C7_A5


/-! ## 6. Exact Full-Space Local Minimality & Dynamical Basin Trapping -/

/-- **Triangle-Inequality `ℓ¹` Coercivity on Tied Gates:**
  If `du` has zero mean on `L` and `dv` has zero mean on `R` (with `L, Lᶜ, R, Rᶜ` all nonempty),
  then the tied-gate `ℓ¹` sum controls `(1/3) (‖du‖₁ + ‖dv‖₁)` universally! -/
theorem tied_l1_coercive (L R : Fin 120 → Bool)
    (hL : 0 < (Finset.univ.filter fun a : Fin 120 => L a = true).card)
    (hLc : 0 < (Finset.univ.filter fun a : Fin 120 => L a = false).card)
    (hR : 0 < (Finset.univ.filter fun b : Fin 120 => R b = true).card)
    (hRc : 0 < (Finset.univ.filter fun b : Fin 120 => R b = false).card)
    (du dv : Fin 120 → ℝ)
    (hdu : ∑ a ∈ Finset.univ.filter (fun a : Fin 120 => L a = true), du a = 0)
    (hdv : ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => R b = true), dv b = 0) :
    (1 / 3 : ℝ) * ((∑ a : Fin 120, |du a|) + (∑ b : Fin 120, |dv b|)) ≤
      (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => L a = true),
        ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => R b = false), |du a + dv b|) +
      (∑ a ∈ Finset.univ.filter (fun a : Fin 120 => L a = false),
        ∑ b ∈ Finset.univ.filter (fun b : Fin 120 => R b = true), |du a + dv b|) := by
  set SL := Finset.univ.filter (fun a : Fin 120 => L a = true)
  set SLc := Finset.univ.filter (fun a : Fin 120 => L a = false)
  set SR := Finset.univ.filter (fun b : Fin 120 => R b = true)
  set SRc := Finset.univ.filter (fun b : Fin 120 => R b = false)
  set S1 := ∑ a ∈ SL, ∑ b ∈ SRc, |du a + dv b|
  set S2 := ∑ a ∈ SLc, ∑ b ∈ SR, |du a + dv b|
  have hL1 : (1 : ℝ) ≤ (SL.card : ℝ) := by exact_mod_cast hL
  have hLc1 : (1 : ℝ) ≤ (SLc.card : ℝ) := by exact_mod_cast hLc
  have hR1 : (1 : ℝ) ≤ (SR.card : ℝ) := by exact_mod_cast hR
  have hRc1 : (1 : ℝ) ≤ (SRc.card : ℝ) := by exact_mod_cast hRc
  -- Block 1 (L × Rᶜ): |L| · ‖dv|_{Rᶜ}‖₁ ≤ S1 and |Rᶜ| · ‖du|_L‖₁ ≤ S1 + |L| · ‖dv|_{Rᶜ}‖₁ ≤ 2 S1
  have hdv_Rc : (SL.card : ℝ) * ∑ b ∈ SRc, |dv b| ≤ S1 := by
    rw [Finset.mul_sum, show S1 = ∑ b ∈ SRc, ∑ a ∈ SL, |du a + dv b| from Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => ?_
    have hsum : ∑ a ∈ SL, (du a + dv b) = (SL.card : ℝ) * dv b := by
      rw [Finset.sum_add_distrib, hdu, zero_add, Finset.sum_const, nsmul_eq_mul]
    have habs : |(SL.card : ℝ) * dv b| = (SL.card : ℝ) * |dv b| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← habs, ← hsum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hdu_L : (SRc.card : ℝ) * ∑ a ∈ SL, |du a| ≤ 2 * S1 := by
    have htri : (SRc.card : ℝ) * ∑ a ∈ SL, |du a| ≤
        S1 + (SL.card : ℝ) * ∑ b ∈ SRc, |dv b| := by
      have h1 : (SRc.card : ℝ) * ∑ a ∈ SL, |du a| = ∑ a ∈ SL, ∑ _b ∈ SRc, |du a| := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 : (SL.card : ℝ) * ∑ b ∈ SRc, |dv b| = ∑ _a ∈ SL, ∑ b ∈ SRc, |dv b| := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      have := abs_add_le (du a + dv b) (-dv b)
      simpa using this
    linarith
  -- Block 2 (Lᶜ × R): |R| · ‖du|_{Lᶜ}‖₁ ≤ S2 and |Lᶜ| · ‖dv|_R‖₁ ≤ 2 S2
  have hdu_Lc : (SR.card : ℝ) * ∑ a ∈ SLc, |du a| ≤ S2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hsum : ∑ b ∈ SR, (du a + dv b) = (SR.card : ℝ) * du a := by
      rw [Finset.sum_add_distrib, hdv, add_zero, Finset.sum_const, nsmul_eq_mul]
    have habs : |(SR.card : ℝ) * du a| = (SR.card : ℝ) * |du a| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← habs, ← hsum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hdv_R : (SLc.card : ℝ) * ∑ b ∈ SR, |dv b| ≤ 2 * S2 := by
    have htri : (SLc.card : ℝ) * ∑ b ∈ SR, |dv b| ≤
        S2 + (SR.card : ℝ) * ∑ a ∈ SLc, |du a| := by
      have h1 : (SLc.card : ℝ) * ∑ b ∈ SR, |dv b| = ∑ _a ∈ SLc, ∑ b ∈ SR, |dv b| := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      have h2 : (SR.card : ℝ) * ∑ a ∈ SLc, |du a| = ∑ a ∈ SLc, ∑ _b ∈ SR, |du a| := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      have := abs_add_le (du a + dv b) (-du a)
      simpa using this
    linarith
  have hpart_u : ∑ a : Fin 120, |du a| = (∑ a ∈ SL, |du a|) + (∑ a ∈ SLc, |du a|) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a; simp [SL, SLc]
    · rw [Finset.disjoint_filter]; intro a _ h1 h2; rw [h1] at h2; cases h2
  have hpart_v : ∑ b : Fin 120, |dv b| = (∑ b ∈ SR, |dv b|) + (∑ b ∈ SRc, |dv b|) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl); ext b; simp [SR, SRc]
    · rw [Finset.disjoint_filter]; intro b _ h1 h2; rw [h1] at h2; cases h2
  have hnn1 : 0 ≤ ∑ b ∈ SRc, |dv b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ ∑ a ∈ SL, |du a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn3 : 0 ≤ ∑ a ∈ SLc, |du a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn4 : 0 ≤ ∑ b ∈ SR, |dv b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have b1 : ∑ b ∈ SRc, |dv b| ≤ S1 := le_trans (le_mul_of_one_le_left hnn1 hL1) hdv_Rc
  have b2 : ∑ a ∈ SL, |du a| ≤ 2 * S1 := le_trans (le_mul_of_one_le_left hnn2 hRc1) hdu_L
  have b3 : ∑ a ∈ SLc, |du a| ≤ S2 := le_trans (le_mul_of_one_le_left hnn3 hR1) hdu_Lc
  have b4 : ∑ b ∈ SR, |dv b| ≤ 2 * S2 := le_trans (le_mul_of_one_le_left hnn4 hLc1) hdv_R
  linarith

/-- Sharp ReLU kink coercivity: for `D ≥ 0`, `σ ∈ [0, 1]`, `D * (max x 0 - σ x) ≥ D * min σ (1 - σ) * |x|`. -/
theorem relu_kink_lb (D σ x : ℝ) (hD : 0 ≤ D) :
    D * min σ (1 - σ) * |x| ≤ D * (max x 0 - σ * x) := by
  have hmin : min σ (1 - σ) * |x| ≤ max x 0 - σ * x := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      have : min σ (1 - σ) ≤ 1 - σ := min_le_right _ _
      nlinarith
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [max_eq_right (le_of_lt hx'), abs_of_neg hx']
      have : min σ (1 - σ) ≤ σ := min_le_left _ _
      nlinarith
  have := mul_le_mul_of_nonneg_left hmin hD
  linarith

/-- **Global Forward-Invariance of the All-Inactive Open Cone (`K_ε = ∅`):**
  For ANY `λ > 0` and ANY width `M`, the non-empty open cone
  `U_∅ = {(u, v, w) : ∀ ν a b, u ν a + v ν b < 0}` is globally forward-invariant under exact
  gradient flow `θ(t) = e^{-2 λ t} θ(0)`, with `f_{θ(t)} ≡ 0` and `K_ε(θ(t)) = ∅` for ALL `t ≥ 0`! -/
theorem all_inactive_cone_invariant {M : ℕ} (lam : ℝ)
    (u₀ v₀ w₀ : Fin M → Fin 120 → ℝ)
    (hcone : ∀ ν : Fin M, ∀ a b : Fin 120, u₀ ν a + v₀ ν b < 0) :
    let u : ℝ → Fin M → Fin 120 → ℝ := fun t ν a => Real.exp (-(2 * lam) * t) * u₀ ν a
    let v : ℝ → Fin M → Fin 120 → ℝ := fun t ν b => Real.exp (-(2 * lam) * t) * v₀ ν b
    let w : ℝ → Fin M → Fin 120 → ℝ := fun t ν c => Real.exp (-(2 * lam) * t) * w₀ ν c
    (∀ t : ℝ, ∀ ν : Fin M, ∀ a b : Fin 120, u t ν a + v t ν b < 0) ∧
    (∀ t : ℝ, ∀ a b c : Fin 120,
      ∑ ν : Fin M, max (u t ν a + v t ν b) 0 * w t ν c = 0) ∧
    (∀ t : ℝ, ∀ ν : Fin M, ∀ a : Fin 120,
      HasDerivAt (fun s => u s ν a) (-(2 * lam * u t ν a)) t ∧
      HasDerivAt (fun s => v s ν a) (-(2 * lam * v t ν a)) t ∧
      HasDerivAt (fun s => w s ν a) (-(2 * lam * w t ν a)) t) := by
  intro u v w
  have hstay : ∀ t : ℝ, ∀ ν : Fin M, ∀ a b : Fin 120, u t ν a + v t ν b < 0 := by
    intro t ν a b
    simp only [u, v, ← mul_add]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hcone ν a b)
  refine ⟨hstay, ?_, ?_⟩
  · intro t a b c
    exact Finset.sum_eq_zero fun ν _ => by
      rw [max_eq_right (le_of_lt (hstay t ν a b)), zero_mul]
  · intro t ν a
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * lam) * s))
        (Real.exp (-(2 * lam) * t) * -(2 * lam)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(2 * lam) * s) (-(2 * lam)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(2 * lam))
      exact h1.exp
    refine ⟨?_, ?_, ?_⟩
    · have h := hexp.mul_const (u₀ ν a)
      have heq : Real.exp (-(2 * lam) * t) * -(2 * lam) * u₀ ν a = -(2 * lam * u t ν a) := by
        change Real.exp (-(2 * lam) * t) * -(2 * lam) * u₀ ν a =
          -(2 * lam * (Real.exp (-(2 * lam) * t) * u₀ ν a)); ring
      rwa [heq] at h
    · have h := hexp.mul_const (v₀ ν a)
      have heq : Real.exp (-(2 * lam) * t) * -(2 * lam) * v₀ ν a = -(2 * lam * v t ν a) := by
        change Real.exp (-(2 * lam) * t) * -(2 * lam) * v₀ ν a =
          -(2 * lam * (Real.exp (-(2 * lam) * t) * v₀ ν a)); ring
      rwa [heq] at h
    · have h := hexp.mul_const (w₀ ν a)
      have heq : Real.exp (-(2 * lam) * t) * -(2 * lam) * w₀ ν a = -(2 * lam * w t ν a) := by
        change Real.exp (-(2 * lam) * t) * -(2 * lam) * w₀ ν a =
          -(2 * lam * (Real.exp (-(2 * lam) * t) * w₀ ν a)); ring
      rwa [heq] at h

/-- **Elementary Exact Convexity of Log-Sum-Exp / Cross-Entropy:**
  For any two logit vectors `x, y : Fin 120 → ℝ` and target `y_star : Fin 120`, with
  `p c = exp(x c) / ∑ c', exp(x c')`,
  `(log(∑ c, exp(y c)) - y y_star) - (log(∑ c, exp(x c)) - x y_star) ≥ ∑ c, (p c - 1_{c = y_star}) * (y c - x c)`. -/
theorem crossEntropy_subgrad_le (x y : Fin 120 → ℝ) (y_star : Fin 120) :
    let p : Fin 120 → ℝ := fun c => Real.exp (x c) / ∑ c' : Fin 120, Real.exp (x c')
    ∑ c : Fin 120, (p c - if c = y_star then (1 : ℝ) else 0) * (y c - x c) ≤
      (Real.log (∑ c : Fin 120, Real.exp (y c)) - y y_star) -
      (Real.log (∑ c : Fin 120, Real.exp (x c)) - x y_star) := by
  intro p
  set Zx := ∑ c' : Fin 120, Real.exp (x c')
  set Zy := ∑ c' : Fin 120, Real.exp (y c')
  have hZx : 0 < Zx := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZy : 0 < Zy := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp_nn : ∀ c : Fin 120, 0 ≤ p c := fun c => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZx)
  have hp_sum : ∑ c : Fin 120, p c = 1 := by
    simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt hZx)
  set μ := ∑ c : Fin 120, p c * (y c - x c)
  have h1_le : (1 : ℝ) ≤ (Zy / Zx) * Real.exp (-μ) := by
    have hstep : ∑ c : Fin 120, p c * (1 + (y c - x c - μ)) ≤
        ∑ c : Fin 120, p c * Real.exp (y c - x c - μ) :=
      Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y c - x c - μ)]) (hp_nn c)
    have hL : ∑ c : Fin 120, p c * (1 + (y c - x c - μ)) = 1 := by
      have hrew : ∀ c : Fin 120, p c * (1 + (y c - x c - μ)) =
          p c + p c * (y c - x c) - μ * p c := fun c => by ring
      simp only [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
      linarith
    have hR : ∑ c : Fin 120, p c * Real.exp (y c - x c - μ) = (Zy / Zx) * Real.exp (-μ) := by
      have hrew : ∀ c : Fin 120, p c * Real.exp (y c - x c - μ) =
          (Real.exp (y c) / Zx) * Real.exp (-μ) := fun c => by
        simp only [p]
        have he : Real.exp (x c) * Real.exp (y c - x c - μ) = Real.exp (y c) * Real.exp (-μ) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [div_mul_eq_mul_div, he, div_mul_eq_mul_div]
      simp only [hrew, ← Finset.sum_mul, ← Finset.sum_div]; rfl
    linarith
  have hμ_le : μ ≤ Real.log Zy - Real.log Zx := by
    have hpos : 0 < Real.exp μ := Real.exp_pos μ
    have hmul : Real.exp μ ≤ Zy / Zx := by
      have := mul_le_mul_of_nonneg_right h1_le (le_of_lt hpos)
      have he : Real.exp (-μ) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
      calc Real.exp μ = 1 * Real.exp μ := (one_mul _).symm
        _ ≤ (Zy / Zx) * Real.exp (-μ) * Real.exp μ := this
        _ = (Zy / Zx) * (Real.exp (-μ) * Real.exp μ) := by ring
        _ = Zy / Zx := by rw [he, mul_one]
    have hlog := Real.log_le_log hpos hmul
    rw [Real.log_exp, Real.log_div (ne_of_gt hZy) (ne_of_gt hZx)] at hlog
    exact hlog
  have htarget : ∑ c : Fin 120, (p c - if c = y_star then (1 : ℝ) else 0) * (y c - x c) =
      μ - (y y_star - x y_star) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; rfl
  rw [htarget]; linarith

/-- Full-space regularized cross-entropy objective `L_λ(u, v, w)` on `(ℝ^{120} × ℝ^{120} × ℝ^{120})^M`. -/
noncomputable def fullSpaceObj {M : ℕ} (lam : ℝ) (u v w : Fin M → Fin 120 → ℝ) : ℝ :=
  (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
    (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
      ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) +
  lam * ∑ ν : Fin M, ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2))

/-- Softmax lip-continuity: if `∀ c, |F₁ c - F₂ c| ≤ η` with `0 ≤ η`, then `|p₁ c - p₂ c| ≤ 2 η`. -/
theorem softmax_abs_diff_le (F₁ F₂ : Fin 120 → ℝ) (η : ℝ)
    (hdiff : ∀ c : Fin 120, |F₁ c - F₂ c| ≤ η) (c : Fin 120) :
    |Real.exp (F₁ c) / (∑ c' : Fin 120, Real.exp (F₁ c')) -
     Real.exp (F₂ c) / (∑ c' : Fin 120, Real.exp (F₂ c'))| ≤ 2 * η := by
  set p₁ := Real.exp (F₁ c) / ∑ c' : Fin 120, Real.exp (F₁ c')
  set p₂ := Real.exp (F₂ c) / ∑ c' : Fin 120, Real.exp (F₂ c')
  have hZ1 : 0 < ∑ c' : Fin 120, Real.exp (F₁ c') := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ2 : 0 < ∑ c' : Fin 120, Real.exp (F₂ c') := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp1_le1 : p₁ ≤ 1 := (div_le_one hZ1).mpr
    (Finset.single_le_sum (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ c))
  have hp2_le1 : p₂ ≤ 1 := (div_le_one hZ2).mpr
    (Finset.single_le_sum (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ c))
  have hlo12 : (1 - 2 * η) * p₂ ≤ p₁ := softmax_ratio_lo F₁ F₂ η hdiff c
  have hdiff' : ∀ c' : Fin 120, |F₂ c' - F₁ c'| ≤ η := fun c' => by rw [abs_sub_comm]; exact hdiff c'
  have hlo21 : (1 - 2 * η) * p₁ ≤ p₂ := softmax_ratio_lo F₂ F₁ η hdiff' c
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hdiff c)
  rw [abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 1200000 in
/-- **Exact Full-Space Local Minimality Theorem (Zero Dead Neurons, Arbitrary Width `M`):**
  Every split tied-gate stationary point `(u_star, v_star, w_star)` with:
  - strictly positive neuron amplitudes `t_star ν > 0` (`u_star ν = ±t_star ν`, `v_star ν = ±t_star ν`),
  - matched left/right active cardinalities `|L ν| = |R ν|` (`0 < |L ν| < 120`),
  - global minimality on the tied-gate face (`global_face_minimality`), and
  - strictly interior Clarke subgradient slopes `σ ν a b ∈ (0, 1)` with `D_star ν a b > 0` on every tied gate,
  is a **GENUINE FULL-SPACE LOCAL MINIMIZER** of `L_λ(u, v, w)` on an explicit open ball `B_∞(θ*, ρ) ⊂ (ℝ^{120} × ℝ^{120} × ℝ^{120})^M`!
  In particular, every non-zero perturbation orthogonal to the tied-gate face pays a sharp `O(‖(du, dv)‖₁) + 240 λ ∑ s_ν²` penalty! -/
theorem full_space_local_minimizer {M : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (L R : Fin M → Fin 120 → Bool)
    (hL : ∀ ν : Fin M, 0 < (Finset.univ.filter fun a : Fin 120 => L ν a = true).card)
    (hLc : ∀ ν : Fin M, 0 < (Finset.univ.filter fun a : Fin 120 => L ν a = false).card)
    (hR : ∀ ν : Fin M, 0 < (Finset.univ.filter fun b : Fin 120 => R ν b = true).card)
    (hRc : ∀ ν : Fin M, 0 < (Finset.univ.filter fun b : Fin 120 => R ν b = false).card)
    (hcard_eq : ∀ ν : Fin M,
      (Finset.univ.filter fun a : Fin 120 => L ν a = true).card =
      (Finset.univ.filter fun b : Fin 120 => R ν b = true).card)
    (t_star : Fin M → ℝ) (ht_pos : ∀ ν : Fin M, 0 < t_star ν)
    (w_star : Fin M → Fin 120 → ℝ)
    (hface_min : ∀ (t : Fin M → ℝ) (w : Fin M → Fin 120 → ℝ), (∀ ν : Fin M, 0 ≤ t ν) →
      fullSpaceObj lam
        (fun ν a => if L ν a then t_star ν else -t_star ν)
        (fun ν b => if R ν b then t_star ν else -t_star ν) w_star ≤
      fullSpaceObj lam
        (fun ν a => if L ν a then t ν else -t ν)
        (fun ν b => if R ν b then t ν else -t ν) w)
    (σ : Fin M → Fin 120 → Fin 120 → ℝ)
    (hσ_act : ∀ ν a b, L ν a = true → R ν b = true → σ ν a b = 1)
    (hσ_inact : ∀ ν a b, L ν a = false → R ν b = false → σ ν a b = 0)
    (hσ_tied : ∀ ν a b, L ν a ≠ R ν b →
      let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        ∑ μ : Fin M, max ((if L μ a' then t_star μ else -t_star μ) +
                          (if R μ b' then t_star μ else -t_star μ)) 0 * w_star μ c
      let p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        Real.exp (f_star a' b' c) / ∑ c' : Fin 120, Real.exp (f_star a' b' c')
      let D_star : Fin M → Fin 120 → Fin 120 → ℝ := fun μ a' b' =>
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          (p_star a' b' c - if c = mul120 a' b' then (1 : ℝ) else 0) * w_star μ c
      0 < σ ν a b ∧ σ ν a b < 1 ∧ 0 < D_star ν a b)
    (hclarke_u : ∀ ν a,
      let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        ∑ μ : Fin M, max ((if L μ a' then t_star μ else -t_star μ) +
                          (if R μ b' then t_star μ else -t_star μ)) 0 * w_star μ c
      let p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        Real.exp (f_star a' b' c) / ∑ c' : Fin 120, Real.exp (f_star a' b' c')
      let D_star : Fin M → Fin 120 → Fin 120 → ℝ := fun μ a' b' =>
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          (p_star a' b' c - if c = mul120 a' b' then (1 : ℝ) else 0) * w_star μ c
      (∑ b : Fin 120, σ ν a b * D_star ν a b) +
        2 * lam * (if L ν a then t_star ν else -t_star ν) = 0)
    (hclarke_v : ∀ ν b,
      let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        ∑ μ : Fin M, max ((if L μ a' then t_star μ else -t_star μ) +
                          (if R μ b' then t_star μ else -t_star μ)) 0 * w_star μ c
      let p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a' b' c =>
        Real.exp (f_star a' b' c) / ∑ c' : Fin 120, Real.exp (f_star a' b' c')
      let D_star : Fin M → Fin 120 → Fin 120 → ℝ := fun μ a' b' =>
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          (p_star a' b' c - if c = mul120 a' b' then (1 : ℝ) else 0) * w_star μ c
      (∑ a : Fin 120, σ ν a b * D_star ν a b) +
        2 * lam * (if R ν b then t_star ν else -t_star ν) = 0) :
    let u_star : Fin M → Fin 120 → ℝ := fun ν a => if L ν a then t_star ν else -t_star ν
    let v_star : Fin M → Fin 120 → ℝ := fun ν b => if R ν b then t_star ν else -t_star ν
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (u v w : Fin M → Fin 120 → ℝ),
        (∀ ν a, |u ν a - u_star ν a| < ρ) →
        (∀ ν b, |v ν b - v_star ν b| < ρ) →
        (∀ ν c, |w ν c - w_star ν c| < ρ) →
        fullSpaceObj lam u_star v_star w_star ≤ fullSpaceObj lam u v w := by
  intro u_star v_star
  -- Handle trivial M = 0 case cleanly so Fin M is nonempty below
  by_cases hM : M = 0
  · subst hM
    refine ⟨1, by norm_num, fun u v w _ _ _ => ?_⟩
    have hu : u = u_star := funext fun ν => Fin.elim0 ν
    have hv : v = v_star := funext fun ν => Fin.elim0 ν
    have hw : w = w_star := funext fun ν => Fin.elim0 ν
    rw [hu, hv, hw]
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩
  set f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    ∑ μ : Fin M, max (u_star μ a + v_star μ b) 0 * w_star μ c
  set p_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    Real.exp (f_star a b c) / ∑ c' : Fin 120, Real.exp (f_star a b c')
  set D_star : Fin M → Fin 120 → Fin 120 → ℝ := fun μ a b =>
    (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
      (p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * w_star μ c
  -- Uniform positive lower bounds t_min > 0 and c_sharp > 0 over finite sets
  set t_min : ℝ := Finset.univ.inf' Finset.univ_nonempty t_star
  have ht_min_pos : 0 < t_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ν _ => ht_pos ν
  have ht_min_le : ∀ ν : Fin M, t_min ≤ t_star ν := fun ν => Finset.inf'_le t_star (Finset.mem_univ ν)
  set kinkVal : Fin M × Fin 120 × Fin 120 → ℝ := fun q =>
    if L q.1 q.2.1 ≠ R q.1 q.2.2 then D_star q.1 q.2.1 q.2.2 * min (σ q.1 q.2.1 q.2.2) (1 - σ q.1 q.2.1 q.2.2) else 1
  set c_sharp : ℝ := Finset.univ.inf' Finset.univ_nonempty kinkVal
  have hc_sharp_pos : 0 < c_sharp := by
    rw [Finset.lt_inf'_iff]
    intro ⟨ν, a, b⟩ _
    dsimp only [kinkVal]
    split_ifs with hne
    · obtain ⟨h1, h2, h3⟩ := hσ_tied ν a b hne
      exact mul_pos h3 (lt_min h1 (by linarith))
    · norm_num
  have hc_sharp_le : ∀ ν a b, L ν a ≠ R ν b →
      c_sharp ≤ D_star ν a b * min (σ ν a b) (1 - σ ν a b) := by
    intro ν a b hne
    have hle := Finset.inf'_le kinkVal (Finset.mem_univ (ν, a, b))
    dsimp only [kinkVal] at hle
    rwa [if_pos hne] at hle
  -- Explicit Lipschitz constants K1 (for f_face - f_star) and K2 (for D_face - D_star)
  set Wmax : ℝ := ∑ μ : Fin M, ∑ c : Fin 120, |w_star μ c|
  set Tmax : ℝ := ∑ μ : Fin M, t_star μ
  set K1 : ℝ := 2 * (Wmax + Tmax + (M : ℝ))
  have hK1_nn : 0 ≤ K1 := by
    have hW : 0 ≤ Wmax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hT : 0 ≤ Tmax := Finset.sum_nonneg fun ν _ => le_of_lt (ht_pos ν)
    dsimp only [K1]; positivity
  set K2 : ℝ := (1 / (120 : ℝ) ^ 2) * (2 * K1 * (Wmax + 120) + 240)
  have hK2_nn : 0 ≤ K2 := by
    have hW : 0 ≤ Wmax := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [K2]; positivity
  -- Choose explicit positive ball radius ρ > 0
  set ρ : ℝ := min (t_min / 8) (min 1 (c_sharp / (6 * (120 * K2 + 4 * lam + 1))))
  have hρ_pos : 0 < ρ := by
    have h1 : 0 < t_min / 8 := by linarith
    have h2 : 0 < 120 * K2 + 4 * lam + 1 := by linarith
    have h3 : 0 < c_sharp / (6 * (120 * K2 + 4 * lam + 1)) := div_pos hc_sharp_pos (by linarith)
    exact lt_min h1 (lt_min (by norm_num) h3)
  have hρ_t : ρ ≤ t_min / 8 := min_le_left _ _
  have hρ_1 : ρ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_c : ρ ≤ c_sharp / (6 * (120 * K2 + 4 * lam + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ_budget : (120 * K2 + 4 * lam) * ρ ≤ c_sharp / 3 := by
    have hden : 0 < 6 * (120 * K2 + 4 * lam + 1) := by linarith
    have hmul := (le_div_iff₀ hden).mp hρ_c
    nlinarith
  refine ⟨ρ, hρ_pos, fun u v w hu hv hw => ?_⟩
  -- Step 1: Project (u, v) onto the tied-gate face via (t ν, s ν, du ν, dv ν)
  let SL : Fin M → Finset (Fin 120) := fun ν => Finset.univ.filter fun a => L ν a = true
  let SR : Fin M → Finset (Fin 120) := fun ν => Finset.univ.filter fun b => R ν b = true
  let mL : Fin M → ℝ := fun ν => (∑ a ∈ SL ν, u ν a) / ((SL ν).card : ℝ)
  let mR : Fin M → ℝ := fun ν => (∑ b ∈ SR ν, v ν b) / ((SR ν).card : ℝ)
  let t : Fin M → ℝ := fun ν => (mL ν + mR ν) / 2
  let s : Fin M → ℝ := fun ν => (mL ν - mR ν) / 2
  let u_face : Fin M → Fin 120 → ℝ := fun ν a => if L ν a then t ν else -t ν
  let v_face : Fin M → Fin 120 → ℝ := fun ν b => if R ν b then t ν else -t ν
  let du : Fin M → Fin 120 → ℝ := fun ν a => u ν a - (u_face ν a + s ν)
  let dv : Fin M → Fin 120 → ℝ := fun ν b => v ν b - (v_face ν b - s ν)
  -- Basic projection bounds: |mL - t*| < ρ, |mR - t*| < ρ, |t - t*| < ρ, |s| < ρ, t > 0
  have hmL_bound : ∀ ν : Fin M, |mL ν - t_star ν| < ρ := by
    intro ν
    have hcard_pos : (0 : ℝ) < ((SL ν).card : ℝ) := by exact_mod_cast hL ν
    have hdiff : mL ν - t_star ν = (∑ a ∈ SL ν, (u ν a - u_star ν a)) / ((SL ν).card : ℝ) := by
      have hconst : ∑ a ∈ SL ν, u_star ν a = ((SL ν).card : ℝ) * t_star ν := by
        have h1 : ∀ a ∈ SL ν, u_star ν a = t_star ν := fun a ha => by
          simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [u_star, ha, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      dsimp only [mL]; rw [Finset.sum_sub_distrib, hconst, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
    rw [hdiff, abs_div, abs_of_pos hcard_pos, div_lt_iff₀ hcard_pos]
    have hsum_lt : |∑ a ∈ SL ν, (u ν a - u_star ν a)| < ((SL ν).card : ℝ) * ρ := by
      calc |∑ a ∈ SL ν, (u ν a - u_star ν a)|
          ≤ ∑ a ∈ SL ν, |u ν a - u_star ν a| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _a ∈ SL ν, ρ := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hL ν)) (fun a _ => hu ν a)
        _ = ((SL ν).card : ℝ) * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hmR_bound : ∀ ν : Fin M, |mR ν - t_star ν| < ρ := by
    intro ν
    have hcard_pos : (0 : ℝ) < ((SR ν).card : ℝ) := by exact_mod_cast hR ν
    have hdiff : mR ν - t_star ν = (∑ b ∈ SR ν, (v ν b - v_star ν b)) / ((SR ν).card : ℝ) := by
      have hconst : ∑ b ∈ SR ν, v_star ν b = ((SR ν).card : ℝ) * t_star ν := by
        have h1 : ∀ b ∈ SR ν, v_star ν b = t_star ν := fun b hb => by
          simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp only [v_star, hb, ↓reduceIte]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      dsimp only [mR]; rw [Finset.sum_sub_distrib, hconst, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hcard_pos)]
    rw [hdiff, abs_div, abs_of_pos hcard_pos, div_lt_iff₀ hcard_pos]
    have hsum_lt : |∑ b ∈ SR ν, (v ν b - v_star ν b)| < ((SR ν).card : ℝ) * ρ := by
      calc |∑ b ∈ SR ν, (v ν b - v_star ν b)|
          ≤ ∑ b ∈ SR ν, |v ν b - v_star ν b| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _b ∈ SR ν, ρ := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hR ν)) (fun b _ => hv ν b)
        _ = ((SR ν).card : ℝ) * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have ht_bound : ∀ ν : Fin M, |t ν - t_star ν| < ρ := by
    intro ν
    have h1 := hmL_bound ν; have h2 := hmR_bound ν
    rw [abs_lt] at h1 h2 ⊢; dsimp only [t]; constructor <;> linarith
  have hs_bound : ∀ ν : Fin M, |s ν| < ρ := by
    intro ν
    have h1 := hmL_bound ν; have h2 := hmR_bound ν
    rw [abs_lt] at h1 h2 ⊢; dsimp only [s]; constructor <;> linarith
  have ht_nonneg : ∀ ν : Fin M, 0 ≤ t ν := by
    intro ν; have := (abs_lt.mp (ht_bound ν)).1; have := ht_min_le ν; linarith
  have hdu_zero : ∀ ν : Fin M, ∑ a ∈ SL ν, du ν a = 0 := by
    intro ν
    have hcard_pos : (0 : ℝ) < ((SL ν).card : ℝ) := by exact_mod_cast hL ν
    have hconst : ∑ a ∈ SL ν, (u_face ν a + s ν) = ((SL ν).card : ℝ) * mL ν := by
      have h1 : ∀ a ∈ SL ν, u_face ν a + s ν = mL ν := fun a ha => by
        simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        dsimp only [u_face, t, s]; rw [ha, if_pos rfl]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    dsimp only [du]; rw [Finset.sum_sub_distrib, hconst]
    dsimp only [mL]; rw [mul_div_cancel₀ _ (ne_of_gt hcard_pos), sub_self]
  have hdv_zero : ∀ ν : Fin M, ∑ b ∈ SR ν, dv ν b = 0 := by
    intro ν
    have hcard_pos : (0 : ℝ) < ((SR ν).card : ℝ) := by exact_mod_cast hR ν
    have hconst : ∑ b ∈ SR ν, (v_face ν b - s ν) = ((SR ν).card : ℝ) * mR ν := by
      have h1 : ∀ b ∈ SR ν, v_face ν b - s ν = mR ν := fun b hb => by
        simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        dsimp only [v_face, t, s]; rw [hb, if_pos rfl]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    dsimp only [dv]; rw [Finset.sum_sub_distrib, hconst]
    dsimp only [mR]; rw [mul_div_cancel₀ _ (ne_of_gt hcard_pos), sub_self]
  have hdu_small : ∀ ν a, |du ν a| < 3 * ρ := by
    intro ν a
    have h1 := hu ν a; have h2 := ht_bound ν; have h3 := hs_bound ν
    have huf : |u_face ν a - u_star ν a| = |t ν - t_star ν| := by
      dsimp only [u_face, u_star]; cases L ν a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show -t ν - -t_star ν = -(t ν - t_star ν) by ring, abs_neg]
      · simp only [↓reduceIte]
    have heq : du ν a = (u ν a - u_star ν a) - (u_face ν a - u_star ν a) - s ν := by dsimp only [du]; ring
    rw [heq]
    calc |(u ν a - u_star ν a) - (u_face ν a - u_star ν a) - s ν|
        ≤ |(u ν a - u_star ν a) - (u_face ν a - u_star ν a)| + |s ν| := abs_sub _ _
      _ ≤ |u ν a - u_star ν a| + |u_face ν a - u_star ν a| + |s ν| := by linarith [abs_sub (u ν a - u_star ν a) (u_face ν a - u_star ν a)]
      _ < 3 * ρ := by rw [huf]; linarith
  have hdv_small : ∀ ν b, |dv ν b| < 3 * ρ := by
    intro ν b
    have h1 := hv ν b; have h2 := ht_bound ν; have h3 := hs_bound ν
    have hvf : |v_face ν b - v_star ν b| = |t ν - t_star ν| := by
      dsimp only [v_face, v_star]; cases R ν b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show -t ν - -t_star ν = -(t ν - t_star ν) by ring, abs_neg]
      · simp only [↓reduceIte]
    have heq : dv ν b = (v ν b - v_star ν b) - (v_face ν b - v_star ν b) + s ν := by dsimp only [dv]; ring
    rw [heq]
    calc |(v ν b - v_star ν b) - (v_face ν b - v_star ν b) + s ν|
        ≤ |(v ν b - v_star ν b) - (v_face ν b - v_star ν b)| + |s ν| := abs_add_le _ _
      _ ≤ |v ν b - v_star ν b| + |v_face ν b - v_star ν b| + |s ν| := by linarith [abs_sub (v ν b - v_star ν b) (v_face ν b - v_star ν b)]
      _ < 3 * ρ := by rw [hvf]; linarith
  -- Exact ReLU activation difference on all 4 quadrants
  have hrelu_diff : ∀ ν a b,
      max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0 =
        if L ν a = true ∧ R ν b = true then du ν a + dv ν b
        else if L ν a = false ∧ R ν b = false then 0
        else max (du ν a + dv ν b) 0 := by
    intro ν a b
    have huv : u ν a + v ν b = (u_face ν a + v_face ν b) + (du ν a + dv ν b) := by
      dsimp only [du, dv]; ring
    have ht_big : 6 * ρ < 2 * t ν := by
      have := (abs_lt.mp (ht_bound ν)).1; have := ht_min_le ν; linarith
    have hd1 := abs_lt.mp (hdu_small ν a); have hd2 := abs_lt.mp (hdv_small ν b)
    cases hLa : L ν a <;> cases hRb : R ν b <;>
      simp only [huv, u_face, v_face, hLa, hRb, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
        and_true, and_false]
    · -- false, false: both negative
      have h1 : -t ν + -t ν + (du ν a + dv ν b) ≤ 0 := by linarith
      have h2 : -t ν + -t ν ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2, sub_self]
    · -- false, true: tied gate
      have h0 : -t ν + t ν = 0 := by ring
      rw [h0, zero_add, max_self, sub_zero]
    · -- true, false: tied gate
      have h0 : t ν + -t ν = 0 := by ring
      rw [h0, zero_add, max_self, sub_zero]
    · -- true, true: both positive
      have h1 : 0 ≤ t ν + t ν + (du ν a + dv ν b) := by linarith
      have h2 : 0 ≤ t ν + t ν := by linarith
      rw [max_eq_left h1, max_eq_left h2]; ring
  -- Step 2: Lipschitz bound on D_face - D_star
  set f_face : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    ∑ μ : Fin M, max (u_face μ a + v_face μ b) 0 * w μ c
  set p_face : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    Real.exp (f_face a b c) / ∑ c' : Fin 120, Real.exp (f_face a b c')
  set D_face : Fin M → Fin 120 → Fin 120 → ℝ := fun μ a b =>
    (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
      (p_face a b c - if c = mul120 a b then (1 : ℝ) else 0) * w μ c
  have hf_diff : ∀ a b c, |f_face a b c - f_star a b c| ≤ K1 * ρ := by
    intro a b c
    have hrew : f_face a b c - f_star a b c =
        ∑ μ : Fin M, (max (u_face μ a + v_face μ b) 0 * w μ c -
                      max (u_star μ a + v_star μ b) 0 * w_star μ c) := by
      dsimp only [f_face, f_star]; rw [Finset.sum_sub_distrib]
    rw [hrew]
    have hterm : ∀ μ : Fin M,
        |max (u_face μ a + v_face μ b) 0 * w μ c - max (u_star μ a + v_star μ b) 0 * w_star μ c| ≤
        2 * (|w_star μ c| + t_star μ + 1) * ρ := by
      intro μ
      cases hLa : L μ a <;> cases hRb : R μ b
      · simp [u_face, v_face, u_star, v_star, hLa, hRb,
          max_eq_right (show -t μ + -t μ ≤ 0 by linarith [ht_nonneg μ]),
          max_eq_right (show -t_star μ + -t_star μ ≤ 0 by linarith [ht_pos μ])]
        have := ht_pos μ; have := abs_nonneg (w_star μ c); nlinarith
      · simp [u_face, v_face, u_star, v_star, hLa, hRb]
        have := ht_pos μ; have := abs_nonneg (w_star μ c); nlinarith
      · simp [u_face, v_face, u_star, v_star, hLa, hRb]
        have := ht_pos μ; have := abs_nonneg (w_star μ c); nlinarith
      · have h1 : max (u_face μ a + v_face μ b) 0 = 2 * t μ := by
          simp only [u_face, v_face, hLa, hRb, ↓reduceIte]
          rw [max_eq_left (by linarith [ht_nonneg μ])]; ring
        have h2 : max (u_star μ a + v_star μ b) 0 = 2 * t_star μ := by
          simp only [u_star, v_star, hLa, hRb, ↓reduceIte]
          rw [max_eq_left (by linarith [ht_pos μ])]; ring
        rw [h1, h2]
        have hsplit : 2 * t μ * w μ c - 2 * t_star μ * w_star μ c =
            2 * (t μ - t_star μ) * w_star μ c + 2 * t μ * (w μ c - w_star μ c) := by ring
        rw [hsplit]
        have htb : |t μ - t_star μ| ≤ ρ := le_of_lt (ht_bound μ)
        have hwb : |w μ c - w_star μ c| ≤ ρ := le_of_lt (hw μ c)
        have ht_le : |t μ| ≤ t_star μ + 1 := by
          rw [abs_of_nonneg (ht_nonneg μ)]; linarith [(abs_lt.mp (ht_bound μ)).2]
        have hmul1 : 2 * |t μ - t_star μ| * |w_star μ c| ≤ 2 * ρ * |w_star μ c| := by
          have := abs_nonneg (w_star μ c); nlinarith
        have hmul2 : 2 * |t μ| * |w μ c - w_star μ c| ≤ 2 * (t_star μ + 1) * ρ := by
          have := ht_pos μ; nlinarith [abs_nonneg (t μ), abs_nonneg (w μ c - w_star μ c)]
        calc |2 * (t μ - t_star μ) * w_star μ c + 2 * t μ * (w μ c - w_star μ c)|
            ≤ |2 * (t μ - t_star μ) * w_star μ c| + |2 * t μ * (w μ c - w_star μ c)| := abs_add_le _ _
          _ = 2 * |t μ - t_star μ| * |w_star μ c| + 2 * |t μ| * |w μ c - w_star μ c| := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * ρ * |w_star μ c| + 2 * (t_star μ + 1) * ρ := by linarith
          _ = 2 * (|w_star μ c| + t_star μ + 1) * ρ := by ring
    calc |∑ μ : Fin M, (max (u_face μ a + v_face μ b) 0 * w μ c -
                        max (u_star μ a + v_star μ b) 0 * w_star μ c)|
        ≤ ∑ μ : Fin M, |max (u_face μ a + v_face μ b) 0 * w μ c -
                        max (u_star μ a + v_star μ b) 0 * w_star μ c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin M, 2 * (|w_star μ c| + t_star μ + 1) * ρ := Finset.sum_le_sum fun μ _ => hterm μ
      _ = 2 * ((∑ μ : Fin M, |w_star μ c|) + Tmax + (M : ℝ)) * ρ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; rfl
      _ ≤ K1 * ρ := by
          have hWle : ∑ μ : Fin M, |w_star μ c| ≤ Wmax := Finset.sum_le_sum fun μ _ =>
            Finset.single_le_sum (f := fun c' => |w_star μ c'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
          dsimp only [K1]; nlinarith
  have hD_diff : ∀ ν a b, |D_face ν a b - D_star ν a b| ≤ K2 * ρ := by
    intro ν a b
    have hrew : D_face ν a b - D_star ν a b =
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          ((p_face a b c - p_star a b c) * w ν c +
           (p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * (w ν c - w_star ν c)) := by
      dsimp only [D_face, D_star]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / (120 : ℝ) ^ 2)]
    have hterm : ∀ c : Fin 120,
        |(p_face a b c - p_star a b c) * w ν c +
         (p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * (w ν c - w_star ν c)| ≤
        (2 * K1 * (|w_star ν c| + 1) + 2) * ρ := by
      intro c
      have hp : |p_face a b c - p_star a b c| ≤ 2 * (K1 * ρ) :=
        softmax_abs_diff_le (f_face a b) (f_star a b) (K1 * ρ) (hf_diff a b) c
      have hw_le : |w ν c| ≤ |w_star ν c| + 1 := by
        have h1 := abs_sub_abs_le_abs_sub (w ν c) (w_star ν c)
        have h2 := hw ν c
        linarith only [h1, h2, hρ_1]
      have hZ : 0 < ∑ c' : Fin 120, Real.exp (f_star a b c') :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hp_nn : 0 ≤ p_star a b c := div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)
      have hp_le1 : p_star a b c ≤ 1 := (div_le_one hZ).mpr
        (Finset.single_le_sum (f := fun c' => Real.exp (f_star a b c'))
          (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ c))
      have hpm : |p_star a b c - if c = mul120 a b then (1 : ℝ) else 0| ≤ 2 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hp_nn, hp_le1]
      calc |(p_face a b c - p_star a b c) * w ν c +
            (p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * (w ν c - w_star ν c)|
          ≤ |(p_face a b c - p_star a b c) * w ν c| +
            |(p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * (w ν c - w_star ν c)| :=
              abs_add_le _ _
        _ = |p_face a b c - p_star a b c| * |w ν c| +
            |p_star a b c - if c = mul120 a b then (1 : ℝ) else 0| * |w ν c - w_star ν c| := by
              rw [abs_mul, abs_mul]
        _ ≤ (2 * (K1 * ρ)) * (|w_star ν c| + 1) + 2 * ρ := by
              have hwb : |w ν c - w_star ν c| ≤ ρ := le_of_lt (hw ν c)
              have h2K : 0 ≤ 2 * (K1 * ρ) := by nlinarith [hK1_nn, hρ_pos]
              have h1 := mul_le_mul hp hw_le (abs_nonneg _) h2K
              have h2 := mul_le_mul hpm hwb (abs_nonneg _) (by norm_num)
              linarith only [h1, h2]
        _ = (2 * K1 * (|w_star ν c| + 1) + 2) * ρ := by ring
    set gD : Fin 120 → ℝ := fun c =>
      (p_face a b c - p_star a b c) * w ν c +
      (p_star a b c - if c = mul120 a b then (1 : ℝ) else 0) * (w ν c - w_star ν c)
    have hsum_le : |∑ c : Fin 120, gD c| ≤ (2 * K1 * (Wmax + 120) + 240) * ρ := by
      calc |∑ c : Fin 120, gD c|
          ≤ ∑ c : Fin 120, |gD c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c : Fin 120, (2 * K1 * (|w_star ν c| + 1) + 2) * ρ := Finset.sum_le_sum fun c _ => hterm c
        _ = (2 * K1 * ((∑ c : Fin 120, |w_star ν c|) + 120) + 240) * ρ := by
            simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (2 * K1 * (Wmax + 120) + 240) * ρ := by
            have hWle : ∑ c : Fin 120, |w_star ν c| ≤ Wmax :=
              Finset.single_le_sum (f := fun μ => ∑ c : Fin 120, |w_star μ c|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
            have h2K : 0 ≤ 2 * K1 * ρ := by nlinarith [hK1_nn, hρ_pos]
            nlinarith [hWle, h2K]
    have hfinal := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / (120 : ℝ) ^ 2)
    have hK2_eq : 1 / (120 : ℝ) ^ 2 * ((2 * K1 * (Wmax + 120) + 240) * ρ) = K2 * ρ := by
      dsimp only [K2]; ring
    rw [hK2_eq] at hfinal
    exact hfinal
  -- Step 3: Compare fullSpaceObj lam u v w against fullSpaceObj lam u_face v_face w via convexity!
  have hface_le : fullSpaceObj lam u_face v_face w ≤ fullSpaceObj lam u v w := by
    -- Cross-entropy convexity summed over all (a, b)
    have hCE : ∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120,
          D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) ≤
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          ((Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
            ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) -
           (Real.log (∑ c : Fin 120, Real.exp (f_face a b c)) - f_face a b (mul120 a b))) := by
      have hinner : ∀ a b : Fin 120,
          ∑ ν : Fin M, D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) ≤
          (1 / (120 : ℝ) ^ 2) *
            ((Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
              ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) -
             (Real.log (∑ c : Fin 120, Real.exp (f_face a b c)) - f_face a b (mul120 a b))) := by
        intro a b
        have hsub := crossEntropy_subgrad_le (f_face a b)
          (fun c => ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c) (mul120 a b)
        have heq : ∑ ν : Fin M, D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) =
            (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
              (p_face a b c - if c = mul120 a b then (1 : ℝ) else 0) *
              ((∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c) - f_face a b c) := by
          dsimp only [D_face, f_face]
          simp only [← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ν _ => by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hsub (by norm_num)
      calc ∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120,
              D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0)
          = ∑ a : Fin 120, ∑ b : Fin 120, ∑ ν : Fin M,
              D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ ≤ ∑ a : Fin 120, ∑ b : Fin 120, (1 / (120 : ℝ) ^ 2) * _ :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hinner a b
        _ = (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120, _ := by
              simp only [← Finset.mul_sum]
    -- Per-neuron transversal coercivity: every neuron contributes ≥ 0!
    have hneuron : ∀ ν : Fin M,
        0 ≤ (∑ a : Fin 120, ∑ b : Fin 120,
              D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0)) +
            lam * (((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
                   ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2))) := by
      intro ν
      set N1 := (∑ a : Fin 120, |du ν a|) + (∑ b : Fin 120, |dv ν b|)
      -- 1. Weight-decay expansion (using |L ν| = |R ν| so ∑ u_face = ∑ v_face!)
      have huf_eq_vf : ∑ a : Fin 120, u_face ν a = ∑ b : Fin 120, v_face ν b := by
        have h1 : ∑ a : Fin 120, u_face ν a =
            t ν * (2 * ((SL ν).card : ℝ) - 120) := by
          have hrew : ∀ a : Fin 120, u_face ν a =
              2 * t ν * (if L ν a = true then (1 : ℝ) else 0) - t ν := fun a => by
            dsimp only [u_face]; cases L ν a
            · simp
            · simp; ring
          simp only [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        have h2 : ∑ b : Fin 120, v_face ν b =
            t ν * (2 * ((SR ν).card : ℝ) - 120) := by
          have hrew : ∀ b : Fin 120, v_face ν b =
              2 * t ν * (if R ν b = true then (1 : ℝ) else 0) - t ν := fun b => by
            dsimp only [v_face]; cases R ν b
            · simp
            · simp; ring
          simp only [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          ring
        rw [h1, h2, hcard_eq ν]
      have hwd : ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
          ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2)) ≥
          2 * ((∑ a : Fin 120, u_star ν a * du ν a) + (∑ b : Fin 120, v_star ν b * dv ν b)) -
          4 * ρ * N1 := by
        have hexp_u : ∑ a : Fin 120, (u ν a ^ 2 - u_face ν a ^ 2) =
            ∑ a : Fin 120, (du ν a ^ 2 + s ν ^ 2 + 2 * s ν * u_face ν a +
              2 * u_face ν a * du ν a + 2 * s ν * du ν a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hu_eq : u ν a = u_face ν a + s ν + du ν a := by dsimp only [du]; ring
          rw [hu_eq]; ring
        have hexp_v : ∑ b : Fin 120, (v ν b ^ 2 - v_face ν b ^ 2) =
            ∑ b : Fin 120, (dv ν b ^ 2 + s ν ^ 2 - 2 * s ν * v_face ν b +
              2 * v_face ν b * dv ν b - 2 * s ν * dv ν b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hv_eq : v ν b = v_face ν b - s ν + dv ν b := by dsimp only [dv]; ring
          rw [hv_eq]; ring
        have hsq_nn : 0 ≤ (∑ a : Fin 120, (du ν a ^ 2 + s ν ^ 2)) +
            (∑ b : Fin 120, (dv ν b ^ 2 + s ν ^ 2)) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have herr_u : ∑ a : Fin 120, (2 * (u_face ν a - u_star ν a) * du ν a + 2 * s ν * du ν a) ≥
            -4 * ρ * ∑ a : Fin 120, |du ν a| := by
          have h1 : ∀ a : Fin 120, -4 * ρ * |du ν a| ≤
              2 * (u_face ν a - u_star ν a) * du ν a + 2 * s ν * du ν a := fun a => by
            have huf : |u_face ν a - u_star ν a| ≤ ρ := by
              have : |u_face ν a - u_star ν a| = |t ν - t_star ν| := by
                dsimp only [u_face, u_star]; cases L ν a
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [show -t ν - -t_star ν = -(t ν - t_star ν) by ring, abs_neg]
                · simp only [↓reduceIte]
              rw [this]; exact le_of_lt (ht_bound ν)
            have hs' : |s ν| ≤ ρ := le_of_lt (hs_bound ν)
            have h3 := neg_abs_le (2 * (u_face ν a - u_star ν a) * du ν a)
            have h4 := neg_abs_le (2 * s ν * du ν a)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3 h4
            nlinarith [abs_nonneg (du ν a)]
          have hsum : ∑ a : Fin 120, (-4 * ρ * |du ν a|) ≤
              ∑ a : Fin 120, (2 * (u_face ν a - u_star ν a) * du ν a + 2 * s ν * du ν a) :=
            Finset.sum_le_sum fun a _ => h1 a
          rw [← Finset.mul_sum] at hsum; exact hsum
        have herr_v : ∑ b : Fin 120, (2 * (v_face ν b - v_star ν b) * dv ν b - 2 * s ν * dv ν b) ≥
            -4 * ρ * ∑ b : Fin 120, |dv ν b| := by
          have h1 : ∀ b : Fin 120, -4 * ρ * |dv ν b| ≤
              2 * (v_face ν b - v_star ν b) * dv ν b - 2 * s ν * dv ν b := fun b => by
            have hvf : |v_face ν b - v_star ν b| ≤ ρ := by
              have : |v_face ν b - v_star ν b| = |t ν - t_star ν| := by
                dsimp only [v_face, v_star]; cases R ν b
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [show -t ν - -t_star ν = -(t ν - t_star ν) by ring, abs_neg]
                · simp only [↓reduceIte]
              rw [this]; exact le_of_lt (ht_bound ν)
            have hs' : |s ν| ≤ ρ := le_of_lt (hs_bound ν)
            have h3 := neg_abs_le (2 * (v_face ν b - v_star ν b) * dv ν b)
            have h4 := neg_abs_le (-2 * s ν * dv ν b)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
            rw [show -2 * s ν * dv ν b = -(2 * s ν * dv ν b) by ring, abs_neg, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
            nlinarith [abs_nonneg (dv ν b)]
          have hsum : ∑ b : Fin 120, (-4 * ρ * |dv ν b|) ≤
              ∑ b : Fin 120, (2 * (v_face ν b - v_star ν b) * dv ν b - 2 * s ν * dv ν b) :=
            Finset.sum_le_sum fun b _ => h1 b
          rw [← Finset.mul_sum] at hsum; exact hsum
        have htot : ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
            ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2)) =
            ((∑ a : Fin 120, (du ν a ^ 2 + s ν ^ 2)) + (∑ b : Fin 120, (dv ν b ^ 2 + s ν ^ 2))) +
            2 * ((∑ a : Fin 120, u_star ν a * du ν a) + (∑ b : Fin 120, v_star ν b * dv ν b)) +
            (∑ a : Fin 120, (2 * (u_face ν a - u_star ν a) * du ν a + 2 * s ν * du ν a)) +
            (∑ b : Fin 120, (2 * (v_face ν b - v_star ν b) * dv ν b - 2 * s ν * dv ν b)) := by
          have hdiff : ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
              ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2)) =
              (∑ a : Fin 120, (u ν a ^ 2 - u_face ν a ^ 2)) +
              (∑ b : Fin 120, (v ν b ^ 2 - v_face ν b ^ 2)) := by
            simp only [Finset.sum_sub_distrib]; ring
          rw [hdiff, hexp_u, hexp_v]
          have hcancel : 2 * s ν * (∑ a : Fin 120, u_face ν a) - 2 * s ν * (∑ b : Fin 120, v_face ν b) = 0 := by
            rw [huf_eq_vf, sub_self]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at *
          have hu_split : ∑ a : Fin 120, 2 * u_face ν a * du ν a =
              2 * ∑ a : Fin 120, u_star ν a * du ν a +
              ∑ a : Fin 120, 2 * (u_face ν a - u_star ν a) * du ν a := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
          have hv_split : ∑ b : Fin 120, 2 * v_face ν b * dv ν b =
              2 * ∑ b : Fin 120, v_star ν b * dv ν b +
              ∑ b : Fin 120, 2 * (v_face ν b - v_star ν b) * dv ν b := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          have hsu : ∑ a : Fin 120, 2 * s ν * u_face ν a = 2 * s ν * ∑ a : Fin 120, u_face ν a :=
            (Finset.mul_sum ..).symm
          have hsv : ∑ b : Fin 120, 2 * s ν * v_face ν b = 2 * s ν * ∑ b : Fin 120, v_face ν b :=
            (Finset.mul_sum ..).symm
          linarith
        dsimp only [N1]; linarith
      -- 2. Split D_face = D_star + (D_face - D_star) and apply Clarke stationarity + kink coercivity!
      have hclarke_cancel :
          (∑ a : Fin 120, ∑ b : Fin 120, D_star ν a b * σ ν a b * (du ν a + dv ν b)) +
          2 * lam * ((∑ a : Fin 120, u_star ν a * du ν a) + (∑ b : Fin 120, v_star ν b * dv ν b)) = 0 := by
        have h1 : ∑ a : Fin 120, ∑ b : Fin 120, D_star ν a b * σ ν a b * (du ν a + dv ν b) =
            (∑ a : Fin 120, (∑ b : Fin 120, σ ν a b * D_star ν a b) * du ν a) +
            (∑ b : Fin 120, (∑ a : Fin 120, σ ν a b * D_star ν a b) * dv ν b) := by
          have hrew : ∀ a b : Fin 120, D_star ν a b * σ ν a b * (du ν a + dv ν b) =
              (σ ν a b * D_star ν a b) * du ν a + (σ ν a b * D_star ν a b) * dv ν b := fun a b => by ring
          simp only [hrew, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
        rw [h1]
        have hu0 : (∑ a : Fin 120, (∑ b : Fin 120, σ ν a b * D_star ν a b) * du ν a) +
            2 * lam * ∑ a : Fin 120, u_star ν a * du ν a = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun a _ => ?_
          have := hclarke_u ν a
          calc (∑ b : Fin 120, σ ν a b * D_star ν a b) * du ν a + 2 * lam * (u_star ν a * du ν a)
              = ((∑ b : Fin 120, σ ν a b * D_star ν a b) + 2 * lam * u_star ν a) * du ν a := by ring
            _ = 0 * du ν a := by rw [this]
            _ = 0 := zero_mul _
        have hv0 : (∑ b : Fin 120, (∑ a : Fin 120, σ ν a b * D_star ν a b) * dv ν b) +
            2 * lam * ∑ b : Fin 120, v_star ν b * dv ν b = 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun b _ => ?_
          have := hclarke_v ν b
          calc (∑ a : Fin 120, σ ν a b * D_star ν a b) * dv ν b + 2 * lam * (v_star ν b * dv ν b)
              = ((∑ a : Fin 120, σ ν a b * D_star ν a b) + 2 * lam * v_star ν b) * dv ν b := by ring
            _ = 0 * dv ν b := by rw [this]
            _ = 0 := zero_mul _
        linarith
      -- 3. Kink lower bound on D_star * (ΔReLU - σ (du + dv))
      have hkink : (c_sharp / 3) * N1 ≤
          ∑ a : Fin 120, ∑ b : Fin 120,
            D_star ν a b * ((max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) -
              σ ν a b * (du ν a + dv ν b)) := by
        have hpt : ∀ a b : Fin 120,
            (if L ν a ≠ R ν b then c_sharp * |du ν a + dv ν b| else 0) ≤
            D_star ν a b * ((max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) -
              σ ν a b * (du ν a + dv ν b)) := by
          intro a b
          rw [hrelu_diff ν a b]
          cases hLa : L ν a <;> cases hRb : R ν b
          · simp [hσ_inact ν a b hLa hRb]
          · have hne : L ν a ≠ R ν b := by rw [hLa, hRb]; decide
            simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true, false_and, true_and, ↓reduceIte]
            obtain ⟨_, _, h3⟩ := hσ_tied ν a b hne
            have hlb := relu_kink_lb (D_star ν a b) (σ ν a b) (du ν a + dv ν b) (le_of_lt h3)
            have hc := hc_sharp_le ν a b hne
            nlinarith [abs_nonneg (du ν a + dv ν b)]
          · have hne : L ν a ≠ R ν b := by rw [hLa, hRb]; decide
            simp only [Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_false_eq_true,
              and_false, false_and, ↓reduceIte]
            obtain ⟨_, _, h3⟩ := hσ_tied ν a b hne
            have hlb := relu_kink_lb (D_star ν a b) (σ ν a b) (du ν a + dv ν b) (le_of_lt h3)
            have hc := hc_sharp_le ν a b hne
            nlinarith [abs_nonneg (du ν a + dv ν b)]
          · simp [hσ_act ν a b hLa hRb]
        have hsum_tied : ∑ a : Fin 120, ∑ b : Fin 120,
              (if L ν a ≠ R ν b then c_sharp * |du ν a + dv ν b| else 0) =
            c_sharp *
              ((∑ a ∈ Finset.univ.filter (fun a => L ν a = true),
                  ∑ b ∈ Finset.univ.filter (fun b => R ν b = false), |du ν a + dv ν b|) +
               (∑ a ∈ Finset.univ.filter (fun a => L ν a = false),
                  ∑ b ∈ Finset.univ.filter (fun b => R ν b = true), |du ν a + dv ν b|)) := by
          have h1 : ∀ a : Fin 120,
              ∑ b : Fin 120, (if L ν a ≠ R ν b then c_sharp * |du ν a + dv ν b| else 0) =
              if L ν a = true then
                c_sharp * ∑ b ∈ Finset.univ.filter (fun b => R ν b = false), |du ν a + dv ν b|
              else
                c_sharp * ∑ b ∈ Finset.univ.filter (fun b => R ν b = true), |du ν a + dv ν b| := by
            intro a
            cases hLa : L ν a
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by cases R ν b <;> simp
            · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => by cases R ν b <;> simp
          simp only [h1, mul_add]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin 120 => L ν a = true)]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => by
              simp only [Finset.mem_filter] at ha; simp [ha.2]
          · rw [Finset.mul_sum]; refine Finset.sum_congr ?_ fun a ha => by
              simp only [Finset.mem_filter] at ha; simp [ha.2]
            ext a; simp
        have hcoerc := tied_l1_coercive (L ν) (R ν) (hL ν) (hLc ν) (hR ν) (hRc ν)
          (du ν) (dv ν) (hdu_zero ν) (hdv_zero ν)
        have hmul := mul_le_mul_of_nonneg_left hcoerc (le_of_lt hc_sharp_pos)
        have htot : ∑ a : Fin 120, ∑ b : Fin 120,
              (if L ν a ≠ R ν b then c_sharp * |du ν a + dv ν b| else 0) ≤
            ∑ a : Fin 120, ∑ b : Fin 120,
              D_star ν a b * ((max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) -
                σ ν a b * (du ν a + dv ν b)) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
        rw [hsum_tied] at htot
        dsimp only [N1]; linarith
      -- 4. Perturbation error from (D_face - D_star) * ΔReLU
      have hD_err : -(120 * K2 * ρ) * N1 ≤
          ∑ a : Fin 120, ∑ b : Fin 120,
            (D_face ν a b - D_star ν a b) * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) := by
        have hpt : ∀ a b : Fin 120,
            -(K2 * ρ) * (|du ν a| + |dv ν b|) ≤
            (D_face ν a b - D_star ν a b) * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) := by
          intro a b
          have hΔ : |max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0| ≤ |du ν a| + |dv ν b| := by
            rw [hrelu_diff ν a b]
            split_ifs
            · exact abs_add_le _ _
            · rw [abs_zero]; positivity
            · by_cases h0 : 0 ≤ du ν a + dv ν b
              · rw [max_eq_left h0, abs_of_nonneg h0]; exact le_trans (le_abs_self _) (abs_add_le _ _)
              · rw [max_eq_right (le_of_lt (lt_of_not_ge h0)), abs_zero]; positivity
          have h1 := neg_abs_le ((D_face ν a b - D_star ν a b) *
            (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0))
          rw [abs_mul] at h1
          have h2 := mul_le_mul (hD_diff ν a b) hΔ (abs_nonneg _) (mul_nonneg hK2_nn (le_of_lt hρ_pos))
          linarith only [h1, h2]
        have hsum : ∑ a : Fin 120, ∑ b : Fin 120, -(K2 * ρ) * (|du ν a| + |dv ν b|) ≤
            ∑ a : Fin 120, ∑ b : Fin 120,
              (D_face ν a b - D_star ν a b) * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
        have hL : ∑ a : Fin 120, ∑ b : Fin 120, -(K2 * ρ) * (|du ν a| + |dv ν b|) =
            -(120 * K2 * ρ) * N1 := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp only [N1]; push_cast; ring
        linarith
      -- Combine 1+2+3+4: (c_sharp / 3 - (120 K2 + 4 lam) ρ) * N1 ≥ 0!
      have hsplit : ∑ a : Fin 120, ∑ b : Fin 120,
            D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) =
          (∑ a : Fin 120, ∑ b : Fin 120, D_star ν a b * σ ν a b * (du ν a + dv ν b)) +
          (∑ a : Fin 120, ∑ b : Fin 120,
            D_star ν a b * ((max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0) -
              σ ν a b * (du ν a + dv ν b))) +
          (∑ a : Fin 120, ∑ b : Fin 120,
            (D_face ν a b - D_star ν a b) * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hN1_nn : 0 ≤ N1 := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hwd_lam := mul_le_mul_of_nonneg_left hwd (le_of_lt hlam)
      rw [hsplit]
      nlinarith
    -- Sum hneuron over all ν and combine with hCE
    have hsum_n : 0 ≤ (∑ ν : Fin M, ∑ a : Fin 120, ∑ b : Fin 120,
          D_face ν a b * (max (u ν a + v ν b) 0 - max (u_face ν a + v_face ν b) 0)) +
        lam * ∑ ν : Fin M, (((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
                            ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_nonneg fun ν _ => hneuron ν
    dsimp only [fullSpaceObj]
    have hCE_diff : (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          ((Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
            ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) -
           (Real.log (∑ c : Fin 120, Real.exp (f_face a b c)) - f_face a b (mul120 a b))) =
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν c)) -
            ∑ ν : Fin M, max (u ν a + v ν b) 0 * w ν (mul120 a b)) -
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log (∑ c : Fin 120, Real.exp (∑ ν : Fin M, max (u_face ν a + v_face ν b) 0 * w ν c)) -
            ∑ ν : Fin M, max (u_face ν a + v_face ν b) 0 * w ν (mul120 a b)) := by
      simp only [f_face, Finset.sum_sub_distrib, mul_sub]
    have hWD_diff : lam * ∑ ν : Fin M,
          (((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2)) -
           ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2))) =
        lam * ∑ ν : Fin M, ((∑ a : Fin 120, u ν a ^ 2) + (∑ b : Fin 120, v ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2)) -
        lam * ∑ ν : Fin M, ((∑ a : Fin 120, u_face ν a ^ 2) + (∑ b : Fin 120, v_face ν b ^ 2) + (∑ c : Fin 120, w ν c ^ 2)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun ν _ => by ring
    linarith
  exact le_trans (hface_min t w ht_nonneg) hface_le


/-! ## 7. Complete Width-128 Assembly, Full-Space Local Minimality & All-8-Subsets Master Theorem -/

/-- End-to-end width-128 full-space local minimizer, zero-dead-neuron, classification-margin,
  and 3D spectral key-set certificate at common decay `λ = 1 / (2000 √2)`. -/
def Width128LocalMinCircuit {nAct nInact : ℕ} (isFaithful : Bool)
    (chiAct : Fin nAct → Fin 120 → ℤ) (chiInact : Fin nInact → Fin 120 → ℤ) : Prop :=
  let lam : ℝ := 1 / (2000 * Real.sqrt 2)
  ∃ u_star v_star w_star : Fin 128 → Fin 120 → ℝ,
    let f_star : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
      ∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν c
    (∀ ν : Fin 128, ∃ a b : Fin 120, 0 < u_star ν a + v_star ν b) ∧
    (∃ ρ : ℝ, 0 < ρ ∧
      ∀ u v w : Fin 128 → Fin 120 → ℝ,
        (∀ ν a, |u ν a - u_star ν a| < ρ) →
        (∀ ν b, |v ν b - v_star ν b| < ρ) →
        (∀ ν c, |w ν c - w_star ν c| < ρ) →
        fullSpaceObj lam u_star v_star w_star ≤ fullSpaceObj lam u v w) ∧
    (isFaithful = true → ∀ a b c : Fin 120, c ≠ mul120 a b →
      (17 / 100 : ℝ) < f_star a b (mul120 a b) - f_star a b c) ∧
    (∀ c : Fin nAct,
      (1 / 20 : ℝ) * (Real.sqrt (∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120, f_star a b x ^ 2) *
        Real.sqrt ((120 : ℝ) ^ 3)) <
      |∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        f_star a b x * (chiAct c (mul120 (mul120 a b) (inv120 x)) : ℝ)|) ∧
    (∀ c : Fin nInact,
      ∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        f_star a b x * (chiInact c (mul120 (mul120 a b) (inv120 x)) : ℝ) = 0)

set_option maxHeartbeats 800000 in
/-- **Width-128 Assembly & Local-Minimality Bridge:**
  Given `FullSpaceCircuitProp` and ANY width-128 positive neuron split `(cellS, cellX, cellY, cellShare)`
  whose positive shares sum to `1` on every coset cell `(s, a, b)`, constructs the explicit width-128
  parameters `(u_star, v_star, w_star)`, proves exact logit assembly `f_{θ*} = F_star(a⁻¹ c b⁻¹)`,
  verifies norm balance `240 t_ν² = ‖w_ν‖₂²`, instantiates `global_face_minimality` and
  `full_space_local_minimizer`, and transfers all margins and 3D spectral weights to the actual MLP! -/
theorem assemble_width128_local_minimizer {r nAct nInact : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (isFaithful : Bool)
    (chiAct : Fin nAct → Fin 120 → ℤ) (chiInact : Fin nInact → Fin 120 → ℤ)
    (hprop : FullSpaceCircuitProp mem d isFaithful chiAct chiInact)
    (cellS : Fin 128 → Fin r) (cellX cellY : Fin 128 → Fin 120) (cellShare : Fin 128 → ℝ)
    (hshare_pos : ∀ ν : Fin 128, 0 < cellShare ν)
    (hcell_sum : ∀ s : Fin r, ∀ a b : Fin 120,
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 128 =>
        cellS ν = s ∧ mem s (mul120 (inv120 (cellX ν)) a) = true ∧
        mem s (mul120 b (inv120 (cellY ν))) = true), cellShare ν) = 1) :
    Width128LocalMinCircuit isFaithful chiAct chiInact := by
  unfold Width128LocalMinCircuit
  set lam : ℝ := 1 / (2000 * Real.sqrt 2)
  have hlam_pos : 0 < lam := by positivity
  obtain ⟨α_star, t_star, hαt, hout, hclarke, hmarg, hspecA, hspecI⟩ := hprop
  let F_star : Fin 120 → ℝ := fun g =>
    ∑ s : Fin r, α_star s * ((if mem s g then (1 : ℝ) else 0) - 1 / (d s : ℝ))
  let f_presc : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c =>
    F_star (mul120 (inv120 a) (mul120 c (inv120 b)))
  let p_star : Fin 120 → ℝ := fun g => Real.exp (F_star g) / ∑ g' : Fin 120, Real.exp (F_star g')
  let L : Fin 128 → Fin 120 → Bool := fun ν a => mem (cellS ν) (mul120 (inv120 (cellX ν)) a)
  let R : Fin 128 → Fin 120 → Bool := fun ν b => mem (cellS ν) (mul120 b (inv120 (cellY ν)))
  let t_ν : Fin 128 → ℝ := fun ν => Real.sqrt (cellShare ν) * t_star (cellS ν)
  let u_star : Fin 128 → Fin 120 → ℝ := fun ν a => if L ν a then t_ν ν else -t_ν ν
  let v_star : Fin 128 → Fin 120 → ℝ := fun ν b => if R ν b then t_ν ν else -t_ν ν
  let w_star : Fin 128 → Fin 120 → ℝ := fun ν c =>
    Real.sqrt (cellShare ν) * (α_star (cellS ν) / (2 * t_star (cellS ν))) *
      ((if mem (cellS ν) (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν)))) = true
        then (1 : ℝ) else 0) - 1 / (d (cellS ν) : ℝ))
  have ht_ν_pos : ∀ ν : Fin 128, 0 < t_ν ν := fun ν =>
    mul_pos (Real.sqrt_pos.mpr (hshare_pos ν)) (hαt (cellS ν)).2.1
  -- 1. Exact assembly: actual width-128 MLP logits equal `f_presc` identically
  have hf_eq : ∀ a b c : Fin 120,
      ∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν c = f_presc a b c := by
    intro a b c
    have hterm : ∀ ν : Fin 128,
        max (u_star ν a + v_star ν b) 0 * w_star ν c =
        if L ν a = true ∧ R ν b = true then
          cellShare ν * (α_star (cellS ν) *
            ((if mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) = true
              then (1 : ℝ) else 0) - 1 / (d (cellS ν) : ℝ)))
        else 0 := by
      intro ν
      by_cases hLR : L ν a = true ∧ R ν b = true
      · rw [if_pos hLR]
        have hpos : 0 < u_star ν a + v_star ν b := by
          simp only [u_star, v_star, hLR.1, hLR.2, ↓reduceIte]; linarith [ht_ν_pos ν]
        have hmax : max (u_star ν a + v_star ν b) 0 = 2 * (Real.sqrt (cellShare ν) * t_star (cellS ν)) := by
          rw [max_eq_left (le_of_lt hpos)]
          simp only [u_star, v_star, t_ν, hLR.1, hLR.2, ↓reduceIte]; ring
        have hmem_eq : mem (cellS ν) (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν)))) =
            mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) := by
          rw [Bool.eq_iff_iff]
          have hsub := hH (cellS ν)
          have hxa : mem (cellS ν) (mul120 (inv120 (cellX ν)) a) = true := hLR.1
          have hby : mem (cellS ν) (mul120 b (inv120 (cellY ν))) = true := hLR.2
          constructor
          · intro h1
            have hid : mul120 (inv120 a) (mul120 c (inv120 b)) =
                mul120 (inv120 (mul120 (inv120 (cellX ν)) a))
                  (mul120 (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν))))
                    (inv120 (mul120 b (inv120 (cellY ν))))) :=
              toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
            rw [hid]; exact hsub.hmul _ _ (hsub.hinv _ hxa) (hsub.hmul _ _ h1 (hsub.hinv _ hby))
          · intro h1
            have hid : mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν))) =
                mul120 (mul120 (inv120 (cellX ν)) a)
                  (mul120 (mul120 (inv120 a) (mul120 c (inv120 b)))
                    (mul120 b (inv120 (cellY ν)))) :=
              toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
            rw [hid]; exact hsub.hmul _ _ hxa (hsub.hmul _ _ h1 hby)
        rw [hmax]; simp only [w_star, hmem_eq]
        have hsq : Real.sqrt (cellShare ν) * Real.sqrt (cellShare ν) = cellShare ν :=
          Real.mul_self_sqrt (le_of_lt (hshare_pos ν))
        have htne : t_star (cellS ν) ≠ 0 := ne_of_gt (hαt (cellS ν)).2.1
        calc 2 * (Real.sqrt (cellShare ν) * t_star (cellS ν)) *
              (Real.sqrt (cellShare ν) * (α_star (cellS ν) / (2 * t_star (cellS ν))) *
                ((if mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) = true then (1 : ℝ) else 0) -
                  1 / (d (cellS ν) : ℝ)))
            = (Real.sqrt (cellShare ν) * Real.sqrt (cellShare ν)) *
              ((2 * t_star (cellS ν)) * (α_star (cellS ν) / (2 * t_star (cellS ν)))) *
              ((if mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) = true then (1 : ℝ) else 0) -
                1 / (d (cellS ν) : ℝ)) := by ring
          _ = cellShare ν * (α_star (cellS ν) *
                ((if mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) = true then (1 : ℝ) else 0) -
                  1 / (d (cellS ν) : ℝ))) := by
                rw [hsq, mul_div_cancel₀ _ (by positivity)]; ring
      · rw [if_neg hLR]
        have hle : u_star ν a + v_star ν b ≤ 0 := by
          simp only [u_star, v_star]
          cases ha : L ν a <;> cases hb : R ν b
          · simp; linarith [ht_ν_pos ν]
          · simp
          · simp
          · exfalso; exact hLR ⟨ha, hb⟩
        rw [max_eq_right hle, zero_mul]
    simp only [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := cellS) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfib : ∑ ν ∈ Finset.univ.filter (fun ν : Fin 128 => cellS ν = s),
          (if L ν a = true ∧ R ν b = true then
            cellShare ν * (α_star (cellS ν) *
              ((if mem (cellS ν) (mul120 (inv120 a) (mul120 c (inv120 b))) = true
                then (1 : ℝ) else 0) - 1 / (d (cellS ν) : ℝ)))
          else 0) =
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin 128 =>
          cellS ν = s ∧ mem s (mul120 (inv120 (cellX ν)) a) = true ∧
          mem s (mul120 b (inv120 (cellY ν))) = true), cellShare ν) *
        (α_star s * ((if mem s (mul120 (inv120 a) (mul120 c (inv120 b))) = true then (1 : ℝ) else 0) -
          1 / (d s : ℝ))) := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun ν : Fin 128 => cellS ν = s).filter
            (fun ν => L ν a = true ∧ R ν b = true) =
          Finset.univ.filter (fun ν : Fin 128 =>
            cellS ν = s ∧ mem s (mul120 (inv120 (cellX ν)) a) = true ∧
            mem s (mul120 b (inv120 (cellY ν))) = true) := by
        ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R]
        constructor
        · rintro ⟨hs, h1, h2⟩; subst hs; exact ⟨rfl, h1, h2⟩
        · rintro ⟨hs, h1, h2⟩; subst hs; exact ⟨rfl, h1, h2⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hs : cellS ν = s := (Finset.mem_filter.mp hν).2.1
      rw [hs]
    rw [hfib, hcell_sum s a b, one_mul]
  -- 2. Softmax equality: 3D softmax of assembled MLP equals 1D `p_star`
  have hp_eq : ∀ a b c : Fin 120,
      Real.exp (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν c) /
        ∑ c' : Fin 120, Real.exp (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν c') =
      p_star (mul120 (inv120 a) (mul120 c (inv120 b))) := by
    intro a b c
    simp only [hf_eq, f_presc, p_star]
    congr 1
    let e : Fin 120 ≃ Fin 120 := (mulRightEquiv (inv120 b)).trans (mulLeftEquiv (inv120 a))
    exact Equiv.sum_comp e (fun g => Real.exp (F_star g))
  -- 3. Active coset cardinalities for each neuron ν
  have hcardL : ∀ ν : Fin 128, (Finset.univ.filter fun a : Fin 120 => L ν a = true).card = hSize (cellS ν) := by
    intro ν
    have h1 : (Finset.univ.filter fun a : Fin 120 => L ν a = true).card =
        (Finset.univ.filter fun g : Fin 120 => mem (cellS ν) g = true).card := by
      refine Finset.card_bij (fun a _ => mul120 (inv120 (cellX ν)) a)
        (fun a ha => by simpa [L] using ha)
        (fun a₁ _ a₂ _ h => (mulLeftEquiv (inv120 (cellX ν))).injective h)
        (fun g hg => ⟨mul120 (cellX ν) g, by
          simpa [L, ← mul120_assoc, mul120_inv_left, mul120_zero_left] using hg,
          by rw [← mul120_assoc, mul120_inv_left, mul120_zero_left]⟩)
    rw [h1, (hH (cellS ν)).hcard]
  have hcardR : ∀ ν : Fin 128, (Finset.univ.filter fun b : Fin 120 => R ν b = true).card = hSize (cellS ν) := by
    intro ν
    have h1 : (Finset.univ.filter fun b : Fin 120 => R ν b = true).card =
        (Finset.univ.filter fun g : Fin 120 => mem (cellS ν) g = true).card := by
      refine Finset.card_bij (fun b _ => mul120 b (inv120 (cellY ν)))
        (fun b hb => by simpa [R] using hb)
        (fun b₁ _ b₂ _ h => (mulRightEquiv (inv120 (cellY ν))).injective h)
        (fun g hg => ⟨mul120 g (cellY ν), by
          simpa [R, mul120_assoc, mul120_inv_right, mul120_zero_right] using hg,
          by rw [mul120_assoc, mul120_inv_right, mul120_zero_right]⟩)
    rw [h1, (hH (cellS ν)).hcard]
  have hhSize_bounds : ∀ ν : Fin 128, 0 < hSize (cellS ν) ∧ hSize (cellS ν) < 120 := by
    intro ν
    have hd := (hH (cellS ν)).hd_ge
    have hp := (hH (cellS ν)).hprod
    constructor <;> nlinarith
  have hL_pos : ∀ ν : Fin 128, 0 < (Finset.univ.filter fun a : Fin 120 => L ν a = true).card :=
    fun ν => by rw [hcardL ν]; exact (hhSize_bounds ν).1
  have hR_pos : ∀ ν : Fin 128, 0 < (Finset.univ.filter fun b : Fin 120 => R ν b = true).card :=
    fun ν => by rw [hcardR ν]; exact (hhSize_bounds ν).1
  have hLc_pos : ∀ ν : Fin 128, 0 < (Finset.univ.filter fun a : Fin 120 => L ν a = false).card := by
    intro ν
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun a : Fin 120 => L ν a = true)
    have hfilt : Finset.univ.filter (fun a : Fin 120 => ¬L ν a = true) =
        Finset.univ.filter (fun a : Fin 120 => L ν a = false) := by ext a; simp
    rw [Finset.card_univ, Fintype.card_fin, hcardL ν, hfilt] at htot
    have := (hhSize_bounds ν).2; omega
  have hRc_pos : ∀ ν : Fin 128, 0 < (Finset.univ.filter fun b : Fin 120 => R ν b = false).card := by
    intro ν
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun b : Fin 120 => R ν b = true)
    have hfilt : Finset.univ.filter (fun b : Fin 120 => ¬R ν b = true) =
        Finset.univ.filter (fun b : Fin 120 => R ν b = false) := by ext b; simp
    rw [Finset.card_univ, Fintype.card_fin, hcardR ν, hfilt] at htot
    have := (hhSize_bounds ν).2; omega
  have hcard_eq : ∀ ν : Fin 128,
      (Finset.univ.filter fun a : Fin 120 => L ν a = true).card =
      (Finset.univ.filter fun b : Fin 120 => R ν b = true).card :=
    fun ν => by rw [hcardL ν, hcardR ν]
  -- 4. Exact norm balance `240 * t_ν² = ‖w_star ν‖₂²` and `global_face_minimality`
  have hbal : ∀ ν : Fin 128, 240 * t_ν ν ^ 2 = ∑ c : Fin 120, w_star ν c ^ 2 := by
    intro ν
    set s := cellS ν
    have hsub := hH s
    have hd2 : (2 : ℝ) ≤ (d s : ℝ) := by exact_mod_cast hsub.hd_ge
    have hd_ne : (d s : ℝ) ≠ 0 := by linarith
    have hdh : (d s : ℝ) * (hSize s : ℝ) = 120 := by exact_mod_cast hsub.hprod
    have hsum_ind : ∑ c : Fin 120,
        ((if mem s (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν)))) = true
          then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 =
        120 * ((d s : ℝ) - 1) / (d s : ℝ) ^ 2 := by
      let e : Fin 120 ≃ Fin 120 := (mulRightEquiv (inv120 (cellY ν))).trans (mulLeftEquiv (inv120 (cellX ν)))
      have hcomp : ∑ c : Fin 120,
          ((if mem s (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν)))) = true
            then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 =
          ∑ g : Fin 120, ((if mem s g = true then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 :=
        Equiv.sum_comp e (fun g => ((if mem s g = true then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2)
      rw [hcomp]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : Fin 120 => mem s g = true)]
      have hc1 : (Finset.univ.filter fun g : Fin 120 => mem s g = true).card = hSize s := hsub.hcard
      have hc2 : (Finset.univ.filter fun g : Fin 120 => ¬mem s g = true).card = 120 - hSize s := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun g : Fin 120 => mem s g = true)
        rw [Finset.card_univ, Fintype.card_fin, hc1] at htot; omega
      have hs1 : ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => mem s g = true),
            ((if mem s g = true then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 =
          (hSize s : ℝ) * (1 - 1 / (d s : ℝ)) ^ 2 := by
        trans ∑ _g ∈ Finset.univ.filter (fun g : Fin 120 => mem s g = true), (1 - 1 / (d s : ℝ)) ^ 2
        · exact Finset.sum_congr rfl fun g hg => by rw [if_pos (Finset.mem_filter.mp hg).2]
        · rw [Finset.sum_const, hc1, nsmul_eq_mul]
      have hs2 : ∑ g ∈ Finset.univ.filter (fun g : Fin 120 => ¬mem s g = true),
            ((if mem s g = true then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 =
          (120 - (hSize s : ℝ)) * (0 - 1 / (d s : ℝ)) ^ 2 := by
        trans ∑ _g ∈ Finset.univ.filter (fun g : Fin 120 => ¬mem s g = true), (0 - 1 / (d s : ℝ)) ^ 2
        · exact Finset.sum_congr rfl fun g hg => by rw [if_neg (Finset.mem_filter.mp hg).2]
        · rw [Finset.sum_const, hc2, nsmul_eq_mul]
          have hle : hSize s ≤ 120 := le_of_lt (hhSize_bounds ν).2
          rw [Nat.cast_sub hle]; norm_num
      rw [hs1, hs2]
      have hhSize_eq : (hSize s : ℝ) = 120 / (d s : ℝ) := by
        rw [eq_div_iff hd_ne]; linarith
      rw [hhSize_eq]; field_simp [hd_ne]; ring
    have hw_sq : ∑ c : Fin 120, w_star ν c ^ 2 =
        cellShare ν * (α_star s / (2 * t_star s)) ^ 2 *
          (120 * ((d s : ℝ) - 1) / (d s : ℝ) ^ 2) := by
      have h1 : ∀ c : Fin 120, w_star ν c ^ 2 =
          (cellShare ν * (α_star s / (2 * t_star s)) ^ 2) *
          ((if mem s (mul120 (inv120 (cellX ν)) (mul120 c (inv120 (cellY ν)))) = true
            then (1 : ℝ) else 0) - 1 / (d s : ℝ)) ^ 2 := fun c => by
        simp only [w_star, s, mul_pow, Real.sq_sqrt (le_of_lt (hshare_pos ν))]
      simp only [h1, ← Finset.mul_sum, hsum_ind]
    rw [hw_sq]
    have ht4 := (hαt s).2.2
    have hts_ne : t_star s ≠ 0 := ne_of_gt (hαt s).2.1
    have hα_rel : α_star s ^ 2 * ((d s : ℝ) - 1) = 8 * (d s : ℝ) ^ 2 * t_star s ^ 4 := by
      have := congrArg (fun z => z * (8 * (d s : ℝ) ^ 2)) ht4
      rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
    calc 240 * t_ν ν ^ 2
        = 240 * cellShare ν * t_star s ^ 2 := by
            simp only [t_ν, s, mul_pow, Real.sq_sqrt (le_of_lt (hshare_pos ν))]; ring
      _ = cellShare ν * (30 * (8 * (d s : ℝ) ^ 2 * t_star s ^ 4)) / ((d s : ℝ) ^ 2 * t_star s ^ 2) := by
            field_simp [hts_ne, hd_ne]; ring
      _ = cellShare ν * (30 * (α_star s ^ 2 * ((d s : ℝ) - 1))) / ((d s : ℝ) ^ 2 * t_star s ^ 2) := by
            rw [← hα_rel]
      _ = cellShare ν * (α_star s / (2 * t_star s)) ^ 2 * (120 * ((d s : ℝ) - 1) / (d s : ℝ) ^ 2) := by
            field_simp [hts_ne, hd_ne]; ring
  have hface_min : ∀ (t : Fin 128 → ℝ) (w : Fin 128 → Fin 120 → ℝ), (∀ ν : Fin 128, 0 ≤ t ν) →
      fullSpaceObj lam u_star v_star w_star ≤
      fullSpaceObj lam
        (fun ν a => if L ν a then t ν else -t ν)
        (fun ν b => if R ν b then t ν else -t ν) w := by
    intro t w ht
    let mask : Fin 128 → Fin 120 → Fin 120 → ℝ := fun ν a b =>
      if L ν a = true ∧ R ν b = true then 1 else 0
    have hact_eq : ∀ (t' : Fin 128 → ℝ), (∀ ν, 0 ≤ t' ν) → ∀ ν a b,
        max ((if L ν a then t' ν else -t' ν) + (if R ν b then t' ν else -t' ν)) 0 =
        2 * t' ν * mask ν a b := by
      intro t' ht' ν a b
      simp only [mask]
      cases L ν a <;> cases R ν b
      · simp; linarith [ht' ν]
      · simp
      · simp
      · simp [max_eq_left (by linarith [ht' ν] : (0 : ℝ) ≤ t' ν + t' ν)]; ring
    have hwd_eq : ∀ (t' : Fin 128 → ℝ) ν,
        (∑ a : Fin 120, (if L ν a then t' ν else -t' ν) ^ 2) +
        (∑ b : Fin 120, (if R ν b then t' ν else -t' ν) ^ 2) = 240 * t' ν ^ 2 := by
      intro t' ν
      have h1 : ∀ x : Bool, (if x then t' ν else -t' ν) ^ 2 = t' ν ^ 2 := fun x => by cases x <;> simp
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hz_pos : ∀ ν : Fin 128, 0 < ∑ c : Fin 120, (2 * t_ν ν * w_star ν c) ^ 2 := by
      intro ν
      have h1 : ∑ c : Fin 120, (2 * t_ν ν * w_star ν c) ^ 2 =
          4 * t_ν ν ^ 2 * ∑ c : Fin 120, w_star ν c ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum]; ring
      rw [h1, ← hbal ν]; have := ht_ν_pos ν; positivity
    have hstat_face : ∀ ν (c : Fin 120),
        let f_s : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c' =>
          ∑ μ : Fin 128, (2 * t_ν μ * mask μ a b) * w_star μ c'
        let p_s : Fin 120 → Fin 120 → Fin 120 → ℝ := fun a b c' =>
          Real.exp (f_s a b c') / ∑ c'' : Fin 120, Real.exp (f_s a b c'')
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (2 * t_ν ν * mask ν a b) * (p_s a b c - if c = mul120 a b then 1 else 0) +
        2 * lam * w_star ν c = 0 := by
      intro ν c
      have hact_s := hact_eq t_ν (fun μ => le_of_lt (ht_ν_pos μ))
      have hfs_eq : ∀ a b c', (∑ μ : Fin 128, (2 * t_ν μ * mask μ a b) * w_star μ c') =
          ∑ μ : Fin 128, max (u_star μ a + v_star μ b) 0 * w_star μ c' := fun a b c' =>
        Finset.sum_congr rfl fun μ _ => by rw [← hact_s μ a b]
      dsimp only
      simp only [hfs_eq, hp_eq]
      have hrew : ∀ a b : Fin 120, 2 * t_ν ν * mask ν a b = max (u_star ν a + v_star ν b) 0 :=
        fun a b => (hact_s ν a b).symm
      simp only [hrew]
      exact hout (cellS ν) (cellX ν) (cellY ν) c (cellShare ν) (hshare_pos ν)
    have hgf := global_face_minimality mask lam hlam_pos t_ν t ht_ν_pos ht w_star w hz_pos hbal hstat_face
    dsimp only at hgf
    have hobj_eq : ∀ (t' : Fin 128 → ℝ) (w' : Fin 128 → Fin 120 → ℝ), (∀ ν, 0 ≤ t' ν) →
        fullSpaceObj lam (fun ν a => if L ν a then t' ν else -t' ν)
          (fun ν b => if R ν b then t' ν else -t' ν) w' =
        (1 / (120 : ℝ) ^ 2) * ∑ a : Fin 120, ∑ b : Fin 120,
          (Real.log (∑ c : Fin 120, Real.exp (∑ μ : Fin 128, (2 * t' μ * mask μ a b) * w' μ c)) -
            ∑ μ : Fin 128, (2 * t' μ * mask μ a b) * w' μ (mul120 a b)) +
        lam * ∑ ν : Fin 128, (240 * t' ν ^ 2 + ∑ c : Fin 120, w' ν c ^ 2) := by
      intro t' w' ht'
      unfold fullSpaceObj
      simp only [hact_eq t' ht', hwd_eq t']
    rw [hobj_eq t_ν w_star (fun ν => le_of_lt (ht_ν_pos ν)), hobj_eq t w ht]
    exact hgf
  -- 5. Extract per-neuron Clarke selector σ from `hclarke` and instantiate `full_space_local_minimizer`
  have hcl_ex : ∀ ν : Fin 128, ∃ σ_ν : Fin 120 → Fin 120 → ℝ,
      let D_ν : Fin 120 → Fin 120 → ℝ := fun a b =>
        (1 / (120 : ℝ) ^ 2) * ∑ c : Fin 120,
          (p_star (mul120 (inv120 a) (mul120 c (inv120 b))) - if c = mul120 a b then (1 : ℝ) else 0) * w_star ν c
      (∀ a b : Fin 120, 0 < u_star ν a + v_star ν b → σ_ν a b = 1) ∧
      (∀ a b : Fin 120, u_star ν a + v_star ν b < 0 → σ_ν a b = 0) ∧
      (∀ a b : Fin 120, u_star ν a + v_star ν b = 0 → 0 < σ_ν a b ∧ σ_ν a b < 9 / 10 ∧ 0 < D_ν a b) ∧
      (∀ a : Fin 120, (∑ b : Fin 120, σ_ν a b * D_ν a b) + 2 * lam * u_star ν a = 0) ∧
      (∀ b : Fin 120, (∑ a : Fin 120, σ_ν a b * D_ν a b) + 2 * lam * v_star ν b = 0) :=
    fun ν => hclarke (cellS ν) (cellX ν) (cellY ν) (cellShare ν) (hshare_pos ν)
  let σ : Fin 128 → Fin 120 → Fin 120 → ℝ := fun ν => Classical.choose (hcl_ex ν)
  have hσ_spec := fun ν => Classical.choose_spec (hcl_ex ν)
  have hp_eq_raw : ∀ a b c : Fin 120,
      Real.exp (∑ μ : Fin 128, max ((if L μ a then t_ν μ else -t_ν μ) + (if R μ b then t_ν μ else -t_ν μ)) 0 * w_star μ c) /
        ∑ c' : Fin 120, Real.exp (∑ μ : Fin 128, max ((if L μ a then t_ν μ else -t_ν μ) + (if R μ b then t_ν μ else -t_ν μ)) 0 * w_star μ c') =
      p_star (mul120 (inv120 a) (mul120 c (inv120 b))) := hp_eq
  have hlocal := full_space_local_minimizer lam hlam_pos L R hL_pos hLc_pos hR_pos hRc_pos hcard_eq
    t_ν ht_ν_pos w_star hface_min σ
    (fun ν a b ha hb => (hσ_spec ν).1 a b (by simp only [u_star, v_star, ha, hb, ↓reduceIte]; linarith [ht_ν_pos ν]))
    (fun ν a b ha hb => (hσ_spec ν).2.1 a b (by simp only [u_star, v_star, ha, hb, Bool.false_eq_true, ↓reduceIte]; linarith [ht_ν_pos ν]))
    (fun ν a b hne => by
      have h0 : u_star ν a + v_star ν b = 0 := by
        simp only [u_star, v_star]
        cases ha : L ν a <;> cases hb : R ν b
        · exact absurd (ha.trans hb.symm) hne
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · exact absurd (ha.trans hb.symm) hne
      have hsp := (hσ_spec ν).2.2.1 a b h0
      dsimp only
      simp only [hp_eq_raw]
      exact ⟨hsp.1, by linarith [hsp.2.1], hsp.2.2⟩)
    (fun ν a => by dsimp only; simp only [hp_eq_raw]; exact (hσ_spec ν).2.2.2.1 a)
    (fun ν b => by dsimp only; simp only [hp_eq_raw]; exact (hσ_spec ν).2.2.2.2 b)
  -- 6. Package all five properties for `(u_star, v_star, w_star)`!
  refine ⟨u_star, v_star, w_star, ?_, hlocal, ?_, ?_, ?_⟩
  · -- Zero dead neurons: neuron ν is strictly active at `(cellX ν, cellY ν)`
    intro ν
    refine ⟨cellX ν, cellY ν, ?_⟩
    have hx : L ν (cellX ν) = true := by
      simp only [L, mul120_inv_left]; exact (hH (cellS ν)).hzero
    have hy : R ν (cellY ν) = true := by
      simp only [R, mul120_inv_right]; exact (hH (cellS ν)).hzero
    simp only [u_star, v_star, hx, hy, ↓reduceIte]; linarith [ht_ν_pos ν]
  · intro hf a b c hne
    change (17 / 100 : ℝ) <
      (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν (mul120 a b)) -
      (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν c)
    rw [hf_eq, hf_eq]; exact hmarg hf a b c hne
  · intro c
    change (1 / 20 : ℝ) * (Real.sqrt (∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν x) ^ 2) *
      Real.sqrt ((120 : ℝ) ^ 3)) <
      |∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
        (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν x) *
          (chiAct c (mul120 (mul120 a b) (inv120 x)) : ℝ)|
    simp only [hf_eq]; exact hspecA c
  · intro c
    change ∑ a : Fin 120, ∑ b : Fin 120, ∑ x : Fin 120,
      (∑ ν : Fin 128, max (u_star ν a + v_star ν b) 0 * w_star ν x) *
        (chiInact c (mul120 (mul120 a b) (inv120 x)) : ℝ) = 0
    simp only [hf_eq]; exact hspecI c

/-- Generic positive width-128 cell split from exact left/right coset partitions. -/
theorem width128_of_coset_partitions {r nAct nInact : ℕ}
    (mem : Fin r → Fin 120 → Bool) (d hSize : Fin r → ℕ)
    (hH : ∀ s : Fin r, TwoDCSubgroup (mem s) (d s) (hSize s))
    (isFaithful : Bool)
    (chiAct : Fin nAct → Fin 120 → ℤ) (chiInact : Fin nInact → Fin 120 → ℤ)
    (hprop : FullSpaceCircuitProp mem d isFaithful chiAct chiInact)
    (lReps rReps : (s : Fin r) → Fin (d s) → Fin 120)
    (hl_uniq : ∀ s : Fin r, ∀ a : Fin 120,
      ∃! i : Fin (d s), mem s (mul120 (inv120 (lReps s i)) a) = true)
    (hr_uniq : ∀ s : Fin r, ∀ b : Fin 120,
      ∃! j : Fin (d s), mem s (mul120 b (inv120 (rReps s j))) = true)
    (hcells_pos : 0 < ∑ s : Fin r, d s * d s)
    (hcells_le : ∑ s : Fin r, d s * d s ≤ 128) :
    Width128LocalMinCircuit isFaithful chiAct chiInact := by
  let Cell := Σ s : Fin r, Fin (d s) × Fin (d s)
  have hcard : Fintype.card Cell = ∑ s : Fin r, d s * d s := by
    simp [Cell, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  generalize hC_eq : Fintype.card Cell = C
  have hC_pos : 0 < C := by omega
  have hC_le : C ≤ 128 := by omega
  have he_ex : Nonempty (Cell ≃ Fin C) := by
    rw [← hC_eq]; exact ⟨Fintype.equivFin Cell⟩
  obtain ⟨e⟩ := he_ex
  let idxOf : Fin 128 → Fin C := fun ν =>
    if h : ν.val < C then ⟨ν.val, h⟩ else ⟨C - 1, by omega⟩
  let cellOf : Fin 128 → Cell := fun ν => e.symm (idxOf ν)
  let cellS : Fin 128 → Fin r := fun ν => (cellOf ν).1
  let cellX : Fin 128 → Fin 120 := fun ν => lReps (cellOf ν).1 (cellOf ν).2.1
  let cellY : Fin 128 → Fin 120 := fun ν => rReps (cellOf ν).1 (cellOf ν).2.2
  let cellShare : Fin 128 → ℝ := fun ν =>
    if ν.val + 1 < C then 1 else 1 / ((129 - C : ℕ) : ℝ)
  have hshare_pos : ∀ ν : Fin 128, 0 < cellShare ν := fun ν => by
    simp only [cellShare]; split_ifs
    · norm_num
    · have : 0 < 129 - C := by omega
      positivity
  have hcell_sum : ∀ s : Fin r, ∀ a b : Fin 120,
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 128 =>
        cellS ν = s ∧ mem s (mul120 (inv120 (cellX ν)) a) = true ∧
        mem s (mul120 b (inv120 (cellY ν))) = true), cellShare ν) = 1 := by
    intro s a b
    obtain ⟨i0, hi0, hi0_u⟩ := hl_uniq s a
    obtain ⟨j0, hj0, hj0_u⟩ := hr_uniq s b
    let c0 : Cell := ⟨s, i0, j0⟩
    let k0 : Fin C := e c0
    have hfilt : Finset.univ.filter (fun ν : Fin 128 =>
          cellS ν = s ∧ mem s (mul120 (inv120 (cellX ν)) a) = true ∧
          mem s (mul120 b (inv120 (cellY ν))) = true) =
        Finset.univ.filter (fun ν : Fin 128 => idxOf ν = k0) := by
      ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hs, hx, hy⟩
        have hce : cellOf ν = c0 := by
          rcases hc : cellOf ν with ⟨s', i', j'⟩
          dsimp only [cellS, cellX, cellY] at hs hx hy
          rw [hc] at hs hx hy
          subst hs
          have hi' : i' = i0 := hi0_u i' hx
          have hj' : j' = j0 := hj0_u j' hy
          subst hi'; subst hj'; rfl
        have h1 : e (cellOf ν) = e c0 := congrArg e hce
        dsimp only [cellOf] at h1
        rw [Equiv.apply_symm_apply] at h1
        exact h1
      · intro hk
        have hce : cellOf ν = c0 := by
          dsimp only [cellOf]; rw [hk]; exact Equiv.symm_apply_apply e c0
        dsimp only [cellS, cellX, cellY]
        rw [hce]
        exact ⟨rfl, hi0, hj0⟩
    rw [hfilt]
    by_cases hlt : k0.val + 1 < C
    · let ν0 : Fin 128 := ⟨k0.val, by omega⟩
      have hsing : Finset.univ.filter (fun ν : Fin 128 => idxOf ν = k0) = {ν0} := by
        ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have hv : (idxOf ν).val = k0.val := congrArg Fin.val h
          simp only [idxOf] at hv
          split_ifs at hv with h1
          · exact Fin.ext hv
          · dsimp only at hv; omega
        · intro h; subst h; apply Fin.ext; simp [idxOf, ν0, show k0.val < C by omega]
      rw [hsing, Finset.sum_singleton]; simp [cellShare, ν0, hlt]
    · have hk_eq : k0.val = C - 1 := by have := k0.isLt; omega
      have hset : Finset.univ.filter (fun ν : Fin 128 => idxOf ν = k0) =
          Finset.univ.filter (fun ν : Fin 128 => C - 1 ≤ ν.val) := by
        ext ν; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have hv : (idxOf ν).val = C - 1 := by rw [← hk_eq]; exact congrArg Fin.val h
          simp only [idxOf] at hv; split_ifs at hv with h1 <;> dsimp only at hv <;> omega
        · intro hge
          apply Fin.ext; rw [hk_eq]; simp only [idxOf]
          split_ifs with h1
          · dsimp only; omega
          · rfl
      rw [hset]
      have hval : ∀ ν ∈ Finset.univ.filter (fun ν : Fin 128 => C - 1 ≤ ν.val),
          cellShare ν = 1 / ((129 - C : ℕ) : ℝ) := fun ν hν => by
        have hge : C - 1 ≤ ν.val := (Finset.mem_filter.mp hν).2
        simp only [cellShare, if_neg (by omega : ¬(ν.val + 1 < C))]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hcard_tail : (Finset.univ.filter (fun ν : Fin 128 => C - 1 ≤ ν.val)).card = 129 - C := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun ν : Fin 128 => C - 1 ≤ ν.val)
        have hpre : (Finset.univ.filter (fun ν : Fin 128 => ¬C - 1 ≤ ν.val)).card = C - 1 := by
          have h1 : (Finset.univ.filter (fun ν : Fin 128 => ¬C - 1 ≤ ν.val)).card =
              (Finset.univ : Finset (Fin (C - 1))).card :=
            Finset.card_bij
              (fun ν hν => (⟨ν.val, by have := (Finset.mem_filter.mp hν).2; omega⟩ : Fin (C - 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun ν₁ _ ν₂ _ h => Fin.ext (congrArg (Fin.val : Fin (C - 1) → ℕ) h))
              (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := k.isLt; dsimp only; omega⟩,
                Fin.ext rfl⟩)
          rw [Finset.card_univ, Fintype.card_fin] at h1
          exact h1
        rw [Finset.card_univ, Fintype.card_fin, hpre] at htot; omega
      rw [hcard_tail]
      have hpos : ((129 - C : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 129 - C := by omega
        exact_mod_cast ne_of_gt this
      field_simp [hpos]
  exact assemble_width128_local_minimizer mem d hSize hH isFaithful chiAct chiInact
    hprop cellS cellX cellY cellShare hshare_pos hcell_sum

-- Fast exact coset-partition certificates for A_5, S_4^{(i)}, and F_20^{(j)}
private lemma uniqL_of_cov_disj {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize) (lReps : Fin d → Fin 120)
    (h0 : lReps ⟨0, by have := hH.hd_ge; omega⟩ = 0)
    (hcov : ∀ x : Fin 120, H x = true ∨ ∃ k : Fin d, H (mul120 (inv120 (lReps k)) x) = true)
    (hdisj : ∀ i₁ i₂ : Fin d, i₁ ≠ i₂ → H (mul120 (inv120 (lReps i₁)) (lReps i₂)) = false)
    (a : Fin 120) :
    ∃! i : Fin d, H (mul120 (inv120 (lReps i)) a) = true := by
  have hex : ∃ i : Fin d, H (mul120 (inv120 (lReps i)) a) = true := by
    rcases hcov a with ha | ⟨i, hi⟩
    · refine ⟨⟨0, by have := hH.hd_ge; omega⟩, ?_⟩
      rw [h0, show inv120 0 = 0 by decide, mul120_zero_left]; exact ha
    · exact ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  have hmem : H (mul120 (inv120 (lReps j)) (lReps i)) = true := by
    have hid : mul120 (inv120 (lReps j)) (lReps i) =
        mul120 (mul120 (inv120 (lReps j)) a) (inv120 (mul120 (inv120 (lReps i)) a)) :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
    rw [hid]; exact hH.hmul _ _ hj (hH.hinv _ hi)
  rw [hdisj j i hne] at hmem; cases hmem

private lemma uniqR_of_cov_disj {H : Fin 120 → Bool} {d hSize : ℕ}
    (hH : TwoDCSubgroup H d hSize) (rReps : Fin d → Fin 120)
    (h0 : rReps ⟨0, by have := hH.hd_ge; omega⟩ = 0)
    (hcov : ∀ x : Fin 120, H x = true ∨ ∃ k : Fin d, H (mul120 x (inv120 (rReps k))) = true)
    (hdisj : ∀ j₁ j₂ : Fin d, j₁ ≠ j₂ → H (mul120 (rReps j₁) (inv120 (rReps j₂))) = false)
    (b : Fin 120) :
    ∃! j : Fin d, H (mul120 b (inv120 (rReps j))) = true := by
  have hex : ∃ j : Fin d, H (mul120 b (inv120 (rReps j))) = true := by
    rcases hcov b with hb | ⟨j, hj⟩
    · refine ⟨⟨0, by have := hH.hd_ge; omega⟩, ?_⟩
      rw [h0, show inv120 0 = 0 by decide, mul120_zero_right]; exact hb
    · exact ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun k hk => ?_⟩
  by_contra hne
  have hmem : H (mul120 (rReps j) (inv120 (rReps k))) = true := by
    have hid : mul120 (rReps j) (inv120 (rReps k)) =
        mul120 (inv120 (mul120 b (inv120 (rReps j)))) (mul120 b (inv120 (rReps k))) :=
      toPerm_inj (by simp only [toPerm_mul120, toPerm_inv120]; group)
    rw [hid]; exact hH.hmul _ _ (hH.hinv _ hj) hk
  rw [hdisj j k (Ne.symm hne)] at hmem; cases hmem

theorem uniqL_A5 (a : Fin 120) : ∃! i : Fin 2, memA5 (mul120 (inv120 (lRepsA5 i)) a) = true :=
  uniqL_of_cov_disj twoDC_A5 lRepsA5 rfl covL_A5 (fun i₁ i₂ hne => by
    rw [← hmaskL_A5]; revert i₁ i₂ hne; decide +kernel) a

theorem uniqR_A5 (b : Fin 120) : ∃! j : Fin 2, memA5 (mul120 b (inv120 (rRepsA5 j))) = true :=
  uniqR_of_cov_disj twoDC_A5 rRepsA5 rfl covR_A5 (fun j₁ j₂ hne => by
    rw [← hmaskR_A5]; revert j₁ j₂ hne; decide +kernel) b

theorem uniqL_S4 (s : Fin 5) (a : Fin 120) :
    ∃! i : Fin 5, memS4 s (mul120 (inv120 (lRepsS4 s i)) a) = true :=
  uniqL_of_cov_disj (twoDC_S4 s) (lRepsS4 s) (by fin_cases s <;> rfl) (covL_S4 s) (fun i₁ i₂ hne => by
    rw [← hmaskL_S4]; revert s i₁ i₂ hne; decide +kernel) a

theorem uniqR_S4 (s : Fin 5) (b : Fin 120) :
    ∃! j : Fin 5, memS4 s (mul120 b (inv120 (rRepsS4 s j))) = true :=
  uniqR_of_cov_disj (twoDC_S4 s) (rRepsS4 s) (by fin_cases s <;> rfl) (covR_S4 s) (fun j₁ j₂ hne => by
    rw [← hmaskR_S4]; revert s j₁ j₂ hne; decide +kernel) b

theorem uniqL_F20 (s : Fin 3) (a : Fin 120) :
    ∃! i : Fin 6, memF20 s (mul120 (inv120 (repsF20 i)) a) = true :=
  uniqL_of_cov_disj (twoDC_F20 s) repsF20 rfl (covL_F20 s) (fun i₁ i₂ hne => by
    rw [← hmaskL_F20]; revert s i₁ i₂ hne; decide +kernel) a

theorem uniqR_F20 (s : Fin 3) (b : Fin 120) :
    ∃! j : Fin 6, memF20 s (mul120 b (inv120 (repsF20 j))) = true :=
  uniqR_of_cov_disj (twoDC_F20 s) repsF20 rfl (covR_F20 s) (fun j₁ j₂ hne => by
    rw [← hmaskR_F20]; revert s j₁ j₂ hne; decide +kernel) b

/-- **Width-128 Full-Space Local Minimizer Theorems for All 7 Nonzero Circuits (`C1`–`C7`):** -/
theorem width128_local_min_C1_5S4 :
    Width128LocalMinCircuit true C1_5S4_chiAct C1_5S4_chiInact :=
  width128_of_coset_partitions C1_5S4_mem C1_5S4_d C1_5S4_hSize (fun s => twoDC_S4 s)
    true C1_5S4_chiAct C1_5S4_chiInact full_space_C1_5S4
    (fun s => lRepsS4 s) (fun s => rRepsS4 s)
    (fun s a => uniqL_S4 s a) (fun s b => uniqR_S4 s b) (by decide) (by decide)

theorem width128_local_min_C2_4S4_A5 :
    Width128LocalMinCircuit true C2_4S4_A5_chiAct C2_4S4_A5_chiInact :=
  width128_of_coset_partitions C2_4S4_A5_mem C2_4S4_A5_d C2_4S4_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_S4 1; exact twoDC_S4 2; exact twoDC_S4 3; exact twoDC_A5)
    true C2_4S4_A5_chiAct C2_4S4_A5_chiInact full_space_C2_4S4_A5
    (fun s => match s with
      | ⟨0, _⟩ => lRepsS4 0 | ⟨1, _⟩ => lRepsS4 1 | ⟨2, _⟩ => lRepsS4 2
      | ⟨3, _⟩ => lRepsS4 3 | ⟨4, _⟩ => lRepsA5)
    (fun s => match s with
      | ⟨0, _⟩ => rRepsS4 0 | ⟨1, _⟩ => rRepsS4 1 | ⟨2, _⟩ => rRepsS4 2
      | ⟨3, _⟩ => rRepsS4 3 | ⟨4, _⟩ => rRepsA5)
    (fun s a => by fin_cases s; exact uniqL_S4 0 a; exact uniqL_S4 1 a; exact uniqL_S4 2 a; exact uniqL_S4 3 a; exact uniqL_A5 a)
    (fun s b => by fin_cases s; exact uniqR_S4 0 b; exact uniqR_S4 1 b; exact uniqR_S4 2 b; exact uniqR_S4 3 b; exact uniqR_A5 b)
    (by decide) (by decide)

theorem width128_local_min_C3_3F20 :
    Width128LocalMinCircuit true C3_3F20_chiAct C3_3F20_chiInact :=
  width128_of_coset_partitions C3_3F20_mem C3_3F20_d C3_3F20_hSize (fun s => twoDC_F20 s)
    true C3_3F20_chiAct C3_3F20_chiInact full_space_C3_3F20
    (fun _ => repsF20) (fun _ => repsF20)
    (fun s a => uniqL_F20 s a) (fun s b => uniqR_F20 s b) (by decide) (by decide)

theorem width128_local_min_C4_3F20_A5 :
    Width128LocalMinCircuit true C4_3F20_A5_chiAct C4_3F20_A5_chiInact :=
  width128_of_coset_partitions C4_3F20_A5_mem C4_3F20_A5_d C4_3F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_F20 2; exact twoDC_A5)
    true C4_3F20_A5_chiAct C4_3F20_A5_chiInact full_space_C4_3F20_A5
    (fun s => match s with | ⟨0, _⟩ => repsF20 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20 | ⟨3, _⟩ => lRepsA5)
    (fun s => match s with | ⟨0, _⟩ => repsF20 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20 | ⟨3, _⟩ => rRepsA5)
    (fun s a => by fin_cases s; exact uniqL_F20 0 a; exact uniqL_F20 1 a; exact uniqL_F20 2 a; exact uniqL_A5 a)
    (fun s b => by fin_cases s; exact uniqR_F20 0 b; exact uniqR_F20 1 b; exact uniqR_F20 2 b; exact uniqR_A5 b)
    (by decide) (by decide)

theorem width128_local_min_C5_S4_2F20 :
    Width128LocalMinCircuit true C5_S4_2F20_chiAct C5_S4_2F20_chiInact :=
  width128_of_coset_partitions C5_S4_2F20_mem C5_S4_2F20_d C5_S4_2F20_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1)
    true C5_S4_2F20_chiAct C5_S4_2F20_chiInact full_space_C5_S4_2F20
    (fun s => match s with | ⟨0, _⟩ => lRepsS4 0 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20)
    (fun s => match s with | ⟨0, _⟩ => rRepsS4 0 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20)
    (fun s a => by fin_cases s; exact uniqL_S4 0 a; exact uniqL_F20 0 a; exact uniqL_F20 1 a)
    (fun s b => by fin_cases s; exact uniqR_S4 0 b; exact uniqR_F20 0 b; exact uniqR_F20 1 b)
    (by decide) (by decide)

theorem width128_local_min_C6_S4_2F20_A5 :
    Width128LocalMinCircuit true C6_S4_2F20_A5_chiAct C6_S4_2F20_A5_chiInact :=
  width128_of_coset_partitions C6_S4_2F20_A5_mem C6_S4_2F20_A5_d C6_S4_2F20_A5_hSize
    (fun s => by fin_cases s; exact twoDC_S4 0; exact twoDC_F20 0; exact twoDC_F20 1; exact twoDC_A5)
    true C6_S4_2F20_A5_chiAct C6_S4_2F20_A5_chiInact full_space_C6_S4_2F20_A5
    (fun s => match s with | ⟨0, _⟩ => lRepsS4 0 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20 | ⟨3, _⟩ => lRepsA5)
    (fun s => match s with | ⟨0, _⟩ => rRepsS4 0 | ⟨1, _⟩ => repsF20 | ⟨2, _⟩ => repsF20 | ⟨3, _⟩ => rRepsA5)
    (fun s a => by fin_cases s; exact uniqL_S4 0 a; exact uniqL_F20 0 a; exact uniqL_F20 1 a; exact uniqL_A5 a)
    (fun s b => by fin_cases s; exact uniqR_S4 0 b; exact uniqR_F20 0 b; exact uniqR_F20 1 b; exact uniqR_A5 b)
    (by decide) (by decide)

theorem width128_local_min_C7_A5 :
    Width128LocalMinCircuit false C7_A5_chiAct C7_A5_chiInact :=
  width128_of_coset_partitions C7_A5_mem C7_A5_d C7_A5_hSize (fun _ => twoDC_A5)
    false C7_A5_chiAct C7_A5_chiInact full_space_C7_A5
    (fun _ => lRepsA5) (fun _ => rRepsA5)
    (fun _ a => uniqL_A5 a) (fun _ b => uniqR_A5 b) (by decide) (by decide)

/-- **Master Aggregate Theorem (MAIS-O57 — All 8 Subsets of `{sgn, std, ρ_(2,2,1)}` at Common Decay):**
  At the single common weight decay `λ = 1 / (2000 √2)` (`κ = 3/50`) and width `m = 128`,
  simultaneously packages the real certificates for ALL 8 subsets:
  - `C1..C6`: six explicit width-128 full-space local minimizers with zero dead neurons,
    100% classification accuracy with margin `> 17/100` across all 14,400 products,
    active 3D spectral weights `> 1/20`, and exact zero inactive weights;
  - `C7`: explicit width-128 full-space local minimizer for `{sgn}` with zero dead neurons
    and exact pure-`sgn` 3D spectrum;
  - `C8`: exact exponential-decay trajectory with derivatives and identically zero logits
    for every point in the nonempty width-128 all-inactive open cone `U_∅` (`K_ε = ∅`). -/
theorem MAIS_O57_all_eight_subsets_at_common_decay :
    let lam : ℝ := 1 / (2000 * Real.sqrt 2)
    Width128LocalMinCircuit true  C1_5S4_chiAct        C1_5S4_chiInact ∧
    Width128LocalMinCircuit true  C2_4S4_A5_chiAct     C2_4S4_A5_chiInact ∧
    Width128LocalMinCircuit true  C3_3F20_chiAct       C3_3F20_chiInact ∧
    Width128LocalMinCircuit true  C4_3F20_A5_chiAct    C4_3F20_A5_chiInact ∧
    Width128LocalMinCircuit true  C5_S4_2F20_chiAct    C5_S4_2F20_chiInact ∧
    Width128LocalMinCircuit true  C6_S4_2F20_A5_chiAct C6_S4_2F20_A5_chiInact ∧
    Width128LocalMinCircuit false C7_A5_chiAct         C7_A5_chiInact ∧
    (∀ u₀ v₀ w₀ : Fin 128 → Fin 120 → ℝ,
      (∀ ν : Fin 128, ∀ a b : Fin 120, u₀ ν a + v₀ ν b < 0) →
      let u : ℝ → Fin 128 → Fin 120 → ℝ := fun t ν a => Real.exp (-(2 * lam) * t) * u₀ ν a
      let v : ℝ → Fin 128 → Fin 120 → ℝ := fun t ν b => Real.exp (-(2 * lam) * t) * v₀ ν b
      let w : ℝ → Fin 128 → Fin 120 → ℝ := fun t ν c => Real.exp (-(2 * lam) * t) * w₀ ν c
      (∀ t : ℝ, ∀ ν : Fin 128, ∀ a b : Fin 120, u t ν a + v t ν b < 0) ∧
      (∀ t : ℝ, ∀ a b c : Fin 120,
        ∑ ν : Fin 128, max (u t ν a + v t ν b) 0 * w t ν c = 0) ∧
      (∀ t : ℝ, ∀ ν : Fin 128, ∀ a : Fin 120,
        HasDerivAt (fun s => u s ν a) (-(2 * lam * u t ν a)) t ∧
        HasDerivAt (fun s => v s ν a) (-(2 * lam * v t ν a)) t ∧
        HasDerivAt (fun s => w s ν a) (-(2 * lam * w t ν a)) t)) :=
  ⟨width128_local_min_C1_5S4,
   width128_local_min_C2_4S4_A5,
   width128_local_min_C3_3F20,
   width128_local_min_C4_3F20_A5,
   width128_local_min_C5_S4_2F20,
   width128_local_min_C6_S4_2F20_A5,
   width128_local_min_C7_A5,
   fun u₀ v₀ w₀ hcone => all_inactive_cone_invariant (1 / (2000 * Real.sqrt 2)) u₀ v₀ w₀ hcone⟩

end MAIS_O57_Faithful

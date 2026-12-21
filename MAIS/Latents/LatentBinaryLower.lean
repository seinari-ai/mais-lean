/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Certified Binary 2×2 Lower Bound for Stochastic-to-Deterministic Natural Latents

This file formalizes a rigorous, certificate-free lower bound on the binary 2×2
natural-latent constant `C_2` (and hence on the universal constant `C_*` in
`SumBound` below), proving:

  `C_2 > 18176 / 10000 = 1.8176`

via the explicit rational symmetric binary law `p = [[89, 11], [11, 89]] / 200`
and explicit two-component stochastic latent `q+ = [[169, 11], [11, 9]] / 200`,
`q- = [[9, 11], [11, 169]] / 200`.

Every logarithm inequality is proved from scratch using elementary calculus
(`2u + (2/3)u^3 ≤ log((1+u)/(1-u)) ≤ 2u + (2/3)u^3 / (1-u^2)` for `0 ≤ u < 1`)
and Machin-like prime decompositions; no `native_decide` and no `sorry` are used.
-/

open scoped BigOperators
open Real Finset

noncomputable section
namespace MAIS.LatentBinaryLower

/-! ### 1. Problem Definitions (the sum-of-errors problem, entropies in nats) -/

abbrev Law (n : ℕ) := {p : Fin n → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

def H {n : ℕ} {A : Type} [DecidableEq A] (p : Law n) (f : Fin n → A) : ℝ :=
  -∑ i, p.val i * Real.log (∑ j, if f j = f i then p.val j else 0)

def cond {n : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Law n) (f : Fin n → A) (g : Fin n → B) : ℝ :=
  H p (fun i => (f i, g i)) - H p g

structure Joint (a b : ℕ) where
  n : ℕ
  p : Law n
  x : Fin n → Fin a
  y : Fin n → Fin b
  w : Fin n → Fin n

def obs {a b : ℕ} (J : Joint a b) (i : Fin J.n) := (J.x i, J.y i)

def sep {a b : ℕ} (J : Joint a b) : ℝ :=
  cond J.p J.x J.w + cond J.p J.y J.w - cond J.p (obs J) J.w

def detCost {a b : ℕ} (J : Joint a b) (g : Fin a × Fin b → Fin (a * b)) : ℝ :=
  let v := fun i => g (obs J i)
  cond J.p J.x v + cond J.p J.y v - cond J.p (obs J) v +
    cond J.p v J.x + cond J.p v J.y

def stochCost {a b : ℕ} (J : Joint a b) : ℝ :=
  sep J + cond J.p J.w J.x + cond J.p J.w J.y - 2 * cond J.p J.w (obs J)

/-- The sum-of-errors bound with constant `C`: for every finite joint law of `(X, Y, W)`, some
deterministic code `g(X, Y)` has deterministic error at most `C` times the stochastic error of `W`. -/
def SumBound (C : ℝ) : Prop :=
  ∀ a b : ℕ, ∀ J : Joint a b,
    ∃ g : Fin a × Fin b → Fin (a * b), detCost J g ≤ C * stochCost J

/-- Binary 2×2 specialization `C_2 ≤ C`. -/
def BinarySumBound (C : ℝ) : Prop :=
  ∀ J : Joint 2 2, ∃ g : Fin 2 × Fin 2 → Fin 4, detCost J g ≤ C * stochCost J

/-! ### 2. Elementary Calculus Bounds for `Real.log ((1 + u) / (1 - u))` -/

private lemma hasDerivAt_log_ratio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h2 : (0 : ℝ) < 1 - u := by linarith
  have hnum : HasDerivAt (fun t => 1 + t) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
  have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t))
      ((1 * (1 - u) - (1 + u) * (-1)) / (1 - u) ^ 2) u :=
    hnum.fun_div hden h2.ne'
  have hlog := hdiv.log (div_pos h1 h2).ne'
  convert hlog using 1
  have hne : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp [h1.ne', h2.ne', hne]
  ring

private lemma log_ratio_lower {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u + 2 / 3 * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - (2 * t + 2 / 3 * t ^ 3)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 4 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have h1 := hasDerivAt_log_ratio ht0 ht1
    have h2 : HasDerivAt (fun x : ℝ => 2 * x + 2 / 3 * x ^ 3) (2 + 2 * t ^ 2) t := by
      have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) (2 * t ^ 2) t :=
        ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
      exact ha.fun_add hb
    exact (h1.fun_sub h2).congr_deriv (by
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hne]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hu1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1]
      positivity
  have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma log_ratio_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun t => 2 * t + 2 / 3 * t ^ 3 / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have h1 := hasDerivAt_log_ratio ht0 ht1
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hnum : HasDerivAt (fun x : ℝ => (2 / 3 : ℝ) * x ^ 3) (2 * t ^ 2) t :=
      ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
      ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hq := hnum.fun_div hden hden_pos.ne'
    exact ((hlin.fun_add hq).fun_sub h1).congr_deriv (by field_simp [hden_pos.ne']; ring)
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      positivity
  have hle := hmono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  rw [hf0] at hle
  dsimp only [f] at hle
  linarith

private lemma log_frac_bounds {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    let u := (a - b) / (a + b)
    2 * u + 2 / 3 * u ^ 3 ≤ Real.log (a / b) ∧
    Real.log (a / b) ≤ 2 * u + 2 / 3 * u ^ 3 / (1 - u ^ 2) := by
  intro u
  have hapb : 0 < a + b := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hapb.le
  have hu1 : u < 1 := by
    rw [div_lt_one hapb]; linarith
  have heq : (1 + u) / (1 - u) = a / b := by
    simp only [u]
    field_simp [hapb.ne', hb.ne']
    ring
  rw [← heq]
  exact ⟨log_ratio_lower hu0 hu1, log_ratio_upper hu0 hu1⟩

/-! ### 3. Prime Logarithm Enclosures -/

private lemma log_16_15 :
    (64538507 / 1000000000 : ℝ) ≤ Real.log (16 / 15) ∧
    Real.log (16 / 15) ≤ 64538531 / 1000000000 := by
  have ⟨h1, h2⟩ := log_frac_bounds (a := (16 : ℝ)) (b := 15) (by norm_num) (by norm_num)
  norm_num at h1 h2
  constructor <;> linarith

private lemma log_25_24 :
    (40821993 / 1000000000 : ℝ) ≤ Real.log (25 / 24) ∧
    Real.log (25 / 24) ≤ 40821996 / 1000000000 := by
  have ⟨h1, h2⟩ := log_frac_bounds (a := (25 : ℝ)) (b := 24) (by norm_num) (by norm_num)
  norm_num at h1 h2
  constructor <;> linarith

private lemma log_81_80 :
    (12422519 / 1000000000 : ℝ) ≤ Real.log (81 / 80) ∧
    Real.log (81 / 80) ≤ 12422521 / 1000000000 := by
  have ⟨h1, h2⟩ := log_frac_bounds (a := (81 : ℝ)) (b := 80) (by norm_num) (by norm_num)
  norm_num at h1 h2
  constructor <;> linarith

private lemma log_2_bounds :
    (69314707 / 100000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 69314727 / 100000000 := by
  have h1 := log_16_15; have h2 := log_25_24; have h3 := log_81_80
  have hr1 : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have hr2 : Real.log ((25 : ℝ) / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow,
        show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  have hr3 : Real.log ((81 : ℝ) / 80) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow,
        show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma log_3_bounds :
    (109861211 / 100000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 109861242 / 100000000 := by
  have h1 := log_16_15; have h2 := log_25_24; have h3 := log_81_80
  have hr1 : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have hr2 : Real.log ((25 : ℝ) / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow,
        show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  have hr3 : Real.log ((81 : ℝ) / 80) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow,
        show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma log_5_bounds :
    (160943766 / 100000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 160943810 / 100000000 := by
  have h1 := log_16_15; have h2 := log_25_24; have h3 := log_81_80
  have hr1 : Real.log ((16 : ℝ) / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow,
        show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  have hr2 : Real.log ((25 : ℝ) / 24) = 2 * Real.log 5 - 3 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow,
        show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  have hr3 : Real.log ((81 : ℝ) / 80) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow,
        show (80 : ℝ) = 2 ^ 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma log_7_bounds :
    (194590980 / 100000000 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 194591040 / 100000000 := by
  have h2 := log_2_bounds; have h5 := log_5_bounds
  have ⟨hr1, hr2⟩ := log_frac_bounds (a := (50 : ℝ)) (b := 49) (by norm_num) (by norm_num)
  norm_num at hr1 hr2
  have hid : Real.log ((50 : ℝ) / 49) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  constructor <;> linarith

private lemma log_11_bounds :
    (239789485 / 100000000 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 239789560 / 100000000 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have ⟨hr1, hr2⟩ := log_frac_bounds (a := (121 : ℝ)) (b := 120) (by norm_num) (by norm_num)
  norm_num at hr1 hr2
  have hid : Real.log ((121 : ℝ) / 120) = 2 * Real.log 11 - 3 * Real.log 2 - Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow,
        show (120 : ℝ) = 2 ^ 3 * (3 * 5) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  constructor <;> linarith

private lemma log_13_bounds :
    (256494890 / 100000000 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 256494970 / 100000000 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h7 := log_7_bounds
  have ⟨hr1, hr2⟩ := log_frac_bounds (a := (169 : ℝ)) (b := 168) (by norm_num) (by norm_num)
  norm_num at hr1 hr2
  have hid : Real.log ((169 : ℝ) / 168) = 2 * Real.log 13 - 3 * Real.log 2 - Real.log 3 - Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (169 : ℝ) = 13 ^ 2 by norm_num, Real.log_pow,
        show (168 : ℝ) = 2 ^ 3 * (3 * 7) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    push_cast; ring
  constructor <;> linarith

private lemma log_37_bounds :
    (361091690 / 100000000 : ℝ) ≤ Real.log 37 ∧ Real.log 37 ≤ 361091870 / 100000000 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds; have h11 := log_11_bounds
  have ⟨hr1, hr2⟩ := log_frac_bounds (a := (111 : ℝ)) (b := 110) (by norm_num) (by norm_num)
  norm_num at hr1 hr2
  have hid : Real.log ((111 : ℝ) / 110) = Real.log 3 + Real.log 37 - Real.log 2 - Real.log 5 - Real.log 11 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (111 : ℝ) = 3 * 37 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        show (110 : ℝ) = 2 * (5 * 11) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    ring
  constructor <;> linarith

private lemma log_89_bounds :
    (448863560 / 100000000 : ℝ) ≤ Real.log 89 ∧ Real.log 89 ≤ 448863700 / 100000000 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have ⟨hr1, hr2⟩ := log_frac_bounds (a := (90 : ℝ)) (b := 89) (by norm_num) (by norm_num)
  norm_num at hr1 hr2
  have hid : Real.log ((90 : ℝ) / 89) = Real.log 2 + 2 * Real.log 3 + Real.log 5 - Real.log 89 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (90 : ℝ) = 2 * (3 ^ 2 * 5) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  constructor <;> linarith

/-! ### 4. The Explicit Binary 2×2 Witness -/

def witnessP : Law 8 :=
  ⟨![169 / 400, 11 / 400, 11 / 400, 9 / 400, 9 / 400, 11 / 400, 11 / 400, 169 / 400],
   by
     refine ⟨fun i => ?_, ?_⟩
     · fin_cases i <;> norm_num
     · simp [Fin.sum_univ_eight]; norm_num⟩

def witness : Joint 2 2 where
  n := 8
  p := witnessP
  x := ![0, 0, 1, 1, 0, 0, 1, 1]
  y := ![0, 1, 0, 1, 0, 1, 0, 1]
  w := ![0, 0, 0, 0, 1, 1, 1, 1]

private lemma H_eq_of_iff {n : ℕ} {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Law n) (f : Fin n → A) (g : Fin n → B)
    (h : ∀ i j, f j = f i ↔ g j = g i) : H p f = H p g := by
  unfold H
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : f j = f i
  · rw [if_pos hij, if_pos ((h i j).mp hij)]
  · rw [if_neg hij, if_neg (mt (h i j).mpr hij)]

private lemma detCost_eq_of_iff (g₁ g₂ : Fin 2 × Fin 2 → Fin 4)
    (h : ∀ a b, g₁ a = g₁ b ↔ g₂ a = g₂ b) :
    detCost witness g₁ = detCost witness g₂ := by
  unfold detCost cond
  have hv : ∀ i j : Fin 8, g₁ (obs witness j) = g₁ (obs witness i) ↔
      g₂ (obs witness j) = g₂ (obs witness i) := fun i j => h _ _
  have hxv : H witness.p (fun i => (witness.x i, g₁ (obs witness i))) =
      H witness.p (fun i => (witness.x i, g₂ (obs witness i))) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, hv i j]
  have hyv : H witness.p (fun i => (witness.y i, g₁ (obs witness i))) =
      H witness.p (fun i => (witness.y i, g₂ (obs witness i))) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, hv i j]
  have hxyv : H witness.p (fun i => (obs witness i, g₁ (obs witness i))) =
      H witness.p (fun i => (obs witness i, g₂ (obs witness i))) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, hv i j]
  have hvx : H witness.p (fun i => (g₁ (obs witness i), witness.x i)) =
      H witness.p (fun i => (g₂ (obs witness i), witness.x i)) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, hv i j]
  have hvy : H witness.p (fun i => (g₁ (obs witness i), witness.y i)) =
      H witness.p (fun i => (g₂ (obs witness i), witness.y i)) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, hv i j]
  have hv0 : H witness.p (fun i => g₁ (obs witness i)) =
      H witness.p (fun i => g₂ (obs witness i)) :=
    H_eq_of_iff _ _ _ hv
  linarith

def mkCode (c00 c01 c10 c11 : Fin 4) : Fin 2 × Fin 2 → Fin 4
  | (0, 0) => c00
  | (0, 1) => c01
  | (1, 0) => c10
  | (1, 1) => c11

private lemma exists_canonical_code (g : Fin 2 × Fin 2 → Fin 4) :
    ∃ g' ∈ ([
      mkCode 0 0 0 0, mkCode 0 0 0 1, mkCode 0 0 1 0, mkCode 0 0 1 1, mkCode 0 0 1 2,
      mkCode 0 1 0 0, mkCode 0 1 0 1, mkCode 0 1 0 2, mkCode 0 1 1 0, mkCode 0 1 1 1,
      mkCode 0 1 1 2, mkCode 0 1 2 0, mkCode 0 1 2 1, mkCode 0 1 2 2, mkCode 0 1 2 3
    ] : List (Fin 2 × Fin 2 → Fin 4)),
    ∀ a b, g a = g b ↔ g' a = g' b := by
  let a0 := g (0, 0); let a1 := g (0, 1); let a2 := g (1, 0); let a3 := g (1, 1)
  have check : ∀ c0 c1 c2 c3 : Fin 4,
      (a0 = a1 ↔ c0 = c1) → (a0 = a2 ↔ c0 = c2) → (a0 = a3 ↔ c0 = c3) →
      (a1 = a2 ↔ c1 = c2) → (a1 = a3 ↔ c1 = c3) → (a2 = a3 ↔ c2 = c3) →
      ∀ x y : Fin 2 × Fin 2, g x = g y ↔ mkCode c0 c1 c2 c3 x = mkCode c0 c1 c2 c3 y := by
    intro c0 c1 c2 c3 h01 h02 h03 h12 h13 h23 ⟨x1, x2⟩ ⟨y1, y2⟩
    fin_cases x1 <;> fin_cases x2 <;> fin_cases y1 <;> fin_cases y2 <;>
      simp only [mkCode, a0, a1, a2, a3] at * <;>
      first | exact Iff.rfl | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
            | exact eq_comm.trans (h01.trans eq_comm)
            | exact eq_comm.trans (h02.trans eq_comm)
            | exact eq_comm.trans (h03.trans eq_comm)
            | exact eq_comm.trans (h12.trans eq_comm)
            | exact eq_comm.trans (h13.trans eq_comm)
            | exact eq_comm.trans (h23.trans eq_comm)
  by_cases h01 : a0 = a1 <;> by_cases h02 : a0 = a2 <;> by_cases h03 : a0 = a3
  · refine ⟨mkCode 0 0 0 0, by simp, check 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · refine ⟨mkCode 0 0 0 1, by simp, check 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · refine ⟨mkCode 0 0 1 0, by simp, check 0 0 1 0 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · by_cases h23 : a2 = a3
    · refine ⟨mkCode 0 0 1 1, by simp, check 0 0 1 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
    · refine ⟨mkCode 0 0 1 2, by simp, check 0 0 1 2 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · refine ⟨mkCode 0 1 0 0, by simp, check 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · by_cases h13 : a1 = a3
    · refine ⟨mkCode 0 1 0 1, by simp, check 0 1 0 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
    · refine ⟨mkCode 0 1 0 2, by simp, check 0 1 0 2 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · by_cases h12 : a1 = a2
    · refine ⟨mkCode 0 1 1 0, by simp, check 0 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
    · refine ⟨mkCode 0 1 2 0, by simp, check 0 1 2 0 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
  · by_cases h12 : a1 = a2
    · by_cases h13 : a1 = a3
      · refine ⟨mkCode 0 1 1 1, by simp, check 0 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
      · refine ⟨mkCode 0 1 1 2, by simp, check 0 1 1 2 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
    · by_cases h13 : a1 = a3
      · refine ⟨mkCode 0 1 2 1, by simp, check 0 1 2 1 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
      · by_cases h23 : a2 = a3
        · refine ⟨mkCode 0 1 2 2, by simp, check 0 1 2 2 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind
        · refine ⟨mkCode 0 1 2 3, by simp, check 0 1 2 3 ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> grind

/-! ### 5. Fast 4-Term Collapse and Exact Evaluation -/

private lemma log_factor_helpers :
    Real.log (169 / 400 : ℝ) = 2 * Real.log 13 - 4 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (11 / 400 : ℝ) = Real.log 11 - 4 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (9 / 400 : ℝ) = 2 * Real.log 3 - 4 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (89 / 200 : ℝ) = Real.log 89 - 3 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (11 / 200 : ℝ) = Real.log 11 - 3 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (9 / 20 : ℝ) = 2 * Real.log 3 - 2 * Real.log 2 - Real.log 5 ∧
    Real.log (1 / 20 : ℝ) = -2 * Real.log 2 - Real.log 5 ∧
    Real.log (1 / 2 : ℝ) = -Real.log 2 ∧
    Real.log (111 / 200 : ℝ) = Real.log 3 + Real.log 37 - 3 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (189 / 200 : ℝ) = 3 * Real.log 3 + Real.log 7 - 3 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (89 / 100 : ℝ) = Real.log 89 - 2 * Real.log 2 - 2 * Real.log 5 ∧
    Real.log (11 / 100 : ℝ) = Real.log 11 - 2 * Real.log 2 - 2 * Real.log 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (169 : ℝ) = 13 ^ 2 by norm_num, Real.log_pow,
        show (400 : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (400 : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
        show (400 : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow,
        show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (111 : ℝ) = 3 * 37 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (189 : ℝ) = 3 ^ 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring
  · rw [Real.log_div (by norm_num) (by norm_num),
        show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]; push_cast; ring

private lemma sum_obs_eq {A : Type} [DecidableEq A] (F : Fin 2 × Fin 2 → A) (a : A) :
    (∑ j : Fin 8, if F (obs witness j) = a then witness.p.val j else 0) =
    (if F (0, 0) = a then (89 / 200 : ℝ) else 0) +
    (if F (0, 1) = a then (11 / 200 : ℝ) else 0) +
    (if F (1, 0) = a then (11 / 200 : ℝ) else 0) +
    (if F (1, 1) = a then (89 / 200 : ℝ) else 0) := by
  simp only [Fin.sum_univ_eight, obs, witness, witnessP, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  by_cases h00 : F (0, 0) = a <;> by_cases h01 : F (0, 1) = a <;>
    by_cases h10 : F (1, 0) = a <;> by_cases h11 : F (1, 1) = a <;>
    simp only [h00, h01, h10, h11, ite_true, ite_false] <;> norm_num

private lemma H_witness_obs {A : Type} [DecidableEq A] (F : Fin 2 × Fin 2 → A) :
    H witness.p (fun i => F (obs witness i)) =
    -((89 / 200 : ℝ) * Real.log ((if F (0, 0) = F (0, 0) then 89 / 200 else 0) +
        (if F (0, 1) = F (0, 0) then 11 / 200 else 0) +
        (if F (1, 0) = F (0, 0) then 11 / 200 else 0) +
        (if F (1, 1) = F (0, 0) then 89 / 200 else 0)) +
      (11 / 200 : ℝ) * Real.log ((if F (0, 0) = F (0, 1) then 89 / 200 else 0) +
        (if F (0, 1) = F (0, 1) then 11 / 200 else 0) +
        (if F (1, 0) = F (0, 1) then 11 / 200 else 0) +
        (if F (1, 1) = F (0, 1) then 89 / 200 else 0)) +
      (11 / 200 : ℝ) * Real.log ((if F (0, 0) = F (1, 0) then 89 / 200 else 0) +
        (if F (0, 1) = F (1, 0) then 11 / 200 else 0) +
        (if F (1, 0) = F (1, 0) then 11 / 200 else 0) +
        (if F (1, 1) = F (1, 0) then 89 / 200 else 0)) +
      (89 / 200 : ℝ) * Real.log ((if F (0, 0) = F (1, 1) then 89 / 200 else 0) +
        (if F (0, 1) = F (1, 1) then 11 / 200 else 0) +
        (if F (1, 0) = F (1, 1) then 11 / 200 else 0) +
        (if F (1, 1) = F (1, 1) then 89 / 200 else 0))) := by
  unfold H
  change -(∑ i : Fin 8, witness.p.val i * Real.log (∑ j : Fin 8,
      if F (obs witness j) = F (obs witness i) then witness.p.val j else 0)) = _
  simp_rw [sum_obs_eq]
  rw [Fin.sum_univ_eight]
  have hobs : obs witness (0 : Fin 8) = (0, 0) ∧ obs witness (1 : Fin 8) = (0, 1) ∧
      obs witness (2 : Fin 8) = (1, 0) ∧ obs witness (3 : Fin 8) = (1, 1) ∧
      obs witness (4 : Fin 8) = (0, 0) ∧ obs witness (5 : Fin 8) = (0, 1) ∧
      obs witness (6 : Fin 8) = (1, 0) ∧ obs witness (7 : Fin 8) = (1, 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp : witness.p.val (0 : Fin 8) = 169 / 400 ∧ witness.p.val (1 : Fin 8) = 11 / 400 ∧
      witness.p.val (2 : Fin 8) = 11 / 400 ∧ witness.p.val (3 : Fin 8) = 9 / 400 ∧
      witness.p.val (4 : Fin 8) = 9 / 400 ∧ witness.p.val (5 : Fin 8) = 11 / 400 ∧
      witness.p.val (6 : Fin 8) = 11 / 400 ∧ witness.p.val (7 : Fin 8) = 169 / 400 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hobs.1, hobs.2.1, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2.1, hobs.2.2.2.2.2.1,
      hobs.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2,
      hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]
  linarith

private lemma detCost_obs_eq (g : Fin 2 × Fin 2 → Fin 4) :
    detCost witness g =
    2 * H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q.1, g q)) (obs witness i)) +
    2 * H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q.2, g q)) (obs witness i)) -
    H witness.p (fun i => g (obs witness i)) -
    H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q, g q)) (obs witness i)) -
    H witness.p (fun i => (fun q : Fin 2 × Fin 2 => q.1) (obs witness i)) -
    H witness.p (fun i => (fun q : Fin 2 × Fin 2 => q.2) (obs witness i)) := by
  unfold detCost cond
  dsimp only
  have h1 : H witness.p (fun i => (g (obs witness i), witness.x i)) =
      H witness.p (fun i => (witness.x i, g (obs witness i))) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, and_comm]
  have h2 : H witness.p (fun i => (g (obs witness i), witness.y i)) =
      H witness.p (fun i => (witness.y i, g (obs witness i))) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, and_comm]
  rw [h1, h2]
  change _ = 2 * H witness.p (fun i => (witness.x i, g (obs witness i))) +
    2 * H witness.p (fun i => (witness.y i, g (obs witness i))) -
    H witness.p (fun i => g (obs witness i)) -
    H witness.p (fun i => (obs witness i, g (obs witness i))) -
    H witness.p witness.x - H witness.p witness.y
  ring

private lemma H_witness_x : H witness.p (fun i => (fun q : Fin 2 × Fin 2 => q.1) (obs witness i)) = Real.log 2 := by
  rw [H_witness_obs]
  have ⟨_, _, _, _, _, _, _, hl8, _, _, _, _⟩ := log_factor_helpers
  simp only [Fin.reduceEq, ite_true, ite_false]
  norm_num [hl8]; ring

private lemma H_witness_y : H witness.p (fun i => (fun q : Fin 2 × Fin 2 => q.2) (obs witness i)) = Real.log 2 := by
  rw [H_witness_obs]
  have ⟨_, _, _, _, _, _, _, hl8, _, _, _, _⟩ := log_factor_helpers
  simp only [Fin.reduceEq, ite_true, ite_false]
  norm_num [hl8]; ring

private lemma H_witness_obs_pair (g : Fin 2 × Fin 2 → Fin 4) :
    H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q, g q)) (obs witness i)) =
    -(89 / 100 : ℝ) * Real.log (89 / 200) - (11 / 100 : ℝ) * Real.log (11 / 200) := by
  have h := H_witness_obs (fun q : Fin 2 × Fin 2 => (q, g q))
  simp only [Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
  rw [h]; norm_num; ring

private lemma H_witness_w : H witness.p witness.w = Real.log 2 := by
  unfold H witness witnessP
  have ⟨_, _, _, _, _, _, _, hl8, _, _, _, _⟩ := log_factor_helpers
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  norm_num [hl8]; ring

private lemma H_witness_xw : H witness.p (fun i => (witness.x i, witness.w i)) =
    -(9 / 10 : ℝ) * Real.log (9 / 20) - (1 / 10 : ℝ) * Real.log (1 / 20) := by
  unfold H witness witnessP
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  norm_num; ring

private lemma H_witness_yw : H witness.p (fun i => (witness.y i, witness.w i)) =
    -(9 / 10 : ℝ) * Real.log (9 / 20) - (1 / 10 : ℝ) * Real.log (1 / 20) := by
  unfold H witness witnessP
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  norm_num; ring

private lemma H_witness_xyw : H witness.p (fun i => (obs witness i, witness.w i)) =
    -(169 / 200 : ℝ) * Real.log (169 / 400) - (11 / 100 : ℝ) * Real.log (11 / 400) -
    (9 / 200 : ℝ) * Real.log (9 / 400) := by
  unfold H obs witness witnessP
  simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
  norm_num; ring

private lemma H_witness_xy : H witness.p (obs witness) =
    -(89 / 100 : ℝ) * Real.log (89 / 200) - (11 / 100 : ℝ) * Real.log (11 / 200) := by
  have h := H_witness_obs (fun q : Fin 2 × Fin 2 => q)
  simp only [Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false] at h
  rw [h]; norm_num; ring

private lemma stochCost_witness_lt : stochCost witness < 190640 / 1000000 := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have h11 := log_11_bounds; have h13 := log_13_bounds; have h89 := log_89_bounds
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, _, _, _, _, _⟩ := log_factor_helpers
  have hwx : H witness.p (fun i => (witness.w i, witness.x i)) = H witness.p (fun i => (witness.x i, witness.w i)) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, and_comm]
  have hwy : H witness.p (fun i => (witness.w i, witness.y i)) = H witness.p (fun i => (witness.y i, witness.w i)) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, and_comm]
  have hwxy : H witness.p (fun i => (witness.w i, obs witness i)) = H witness.p (fun i => (obs witness i, witness.w i)) :=
    H_eq_of_iff _ _ _ fun i j => by simp [Prod.mk.injEq, and_comm]
  have hst : stochCost witness =
      2 * H witness.p (fun i => (witness.x i, witness.w i)) +
      2 * H witness.p (fun i => (witness.y i, witness.w i)) -
      3 * H witness.p (fun i => (obs witness i, witness.w i)) -
      H witness.p witness.w + 2 * H witness.p (obs witness) -
      H witness.p witness.x - H witness.p witness.y := by
    unfold stochCost sep cond
    rw [hwx, hwy, hwxy]; ring
  rw [hst, H_witness_xw, H_witness_yw, H_witness_xyw, H_witness_w, H_witness_xy]
  have hx : H witness.p witness.x = Real.log 2 := H_witness_x
  have hy : H witness.p witness.y = Real.log 2 := H_witness_y
  rw [hx, hy, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  linarith

private lemma detCost_canonical_gt (g : Fin 2 × Fin 2 → Fin 4)
    (hg : g ∈ ([
      mkCode 0 0 0 0, mkCode 0 0 0 1, mkCode 0 0 1 0, mkCode 0 0 1 1, mkCode 0 0 1 2,
      mkCode 0 1 0 0, mkCode 0 1 0 1, mkCode 0 1 0 2, mkCode 0 1 1 0, mkCode 0 1 1 1,
      mkCode 0 1 1 2, mkCode 0 1 2 0, mkCode 0 1 2 1, mkCode 0 1 2 2, mkCode 0 1 2 3
    ] : List (Fin 2 × Fin 2 → Fin 4))) :
    (346513 / 1000000 : ℝ) < detCost witness g := by
  have h2 := log_2_bounds; have h3 := log_3_bounds; have h5 := log_5_bounds
  have h7 := log_7_bounds; have h11 := log_11_bounds; have h37 := log_37_bounds
  have h89 := log_89_bounds
  have ⟨_, _, _, hl4, hl5, _, _, hl8, hl9, hl10, hl11, hl12⟩ := log_factor_helpers
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  have hstep : ∀ g : Fin 2 × Fin 2 → Fin 4,
      detCost witness g =
      2 * H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q.1, g q)) (obs witness i)) +
      2 * H witness.p (fun i => (fun q : Fin 2 × Fin 2 => (q.2, g q)) (obs witness i)) -
      H witness.p (fun i => g (obs witness i)) -
      (-(89 / 100 : ℝ) * Real.log (89 / 200) - (11 / 100 : ℝ) * Real.log (11 / 200)) -
      Real.log 2 - Real.log 2 := fun g => by
    rw [detCost_obs_eq, H_witness_obs_pair, H_witness_x, H_witness_y]
  have hcase : ∀ c00 c01 c10 c11 : Fin 4,
      detCost witness (mkCode c00 c01 c10 c11) =
      2 * (-((89 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (0, c00) then 89 / 200 else 0) +
          (if ((0 : Fin 2), c01) = (0, c00) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c10) = (0, c00) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (0, c00) then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (0, c01) then 89 / 200 else 0) +
          (if ((0 : Fin 2), c01) = (0, c01) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c10) = (0, c01) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (0, c01) then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (1, c10) then 89 / 200 else 0) +
          (if ((0 : Fin 2), c01) = (1, c10) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c10) = (1, c10) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (1, c10) then 89 / 200 else 0)) +
        (89 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (1, c11) then 89 / 200 else 0) +
          (if ((0 : Fin 2), c01) = (1, c11) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c10) = (1, c11) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (1, c11) then 89 / 200 else 0)))) +
      2 * (-((89 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (0, c00) then 89 / 200 else 0) +
          (if ((1 : Fin 2), c01) = (0, c00) then 11 / 200 else 0) +
          (if ((0 : Fin 2), c10) = (0, c00) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (0, c00) then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (1, c01) then 89 / 200 else 0) +
          (if ((1 : Fin 2), c01) = (1, c01) then 11 / 200 else 0) +
          (if ((0 : Fin 2), c10) = (1, c01) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (1, c01) then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (0, c10) then 89 / 200 else 0) +
          (if ((1 : Fin 2), c01) = (0, c10) then 11 / 200 else 0) +
          (if ((0 : Fin 2), c10) = (0, c10) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (0, c10) then 89 / 200 else 0)) +
        (89 / 200 : ℝ) * Real.log ((if ((0 : Fin 2), c00) = (1, c11) then 89 / 200 else 0) +
          (if ((1 : Fin 2), c01) = (1, c11) then 11 / 200 else 0) +
          (if ((0 : Fin 2), c10) = (1, c11) then 11 / 200 else 0) +
          (if ((1 : Fin 2), c11) = (1, c11) then 89 / 200 else 0)))) -
      (-((89 / 200 : ℝ) * Real.log ((if c00 = c00 then 89 / 200 else 0) +
          (if c01 = c00 then 11 / 200 else 0) +
          (if c10 = c00 then 11 / 200 else 0) +
          (if c11 = c00 then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if c00 = c01 then 89 / 200 else 0) +
          (if c01 = c01 then 11 / 200 else 0) +
          (if c10 = c01 then 11 / 200 else 0) +
          (if c11 = c01 then 89 / 200 else 0)) +
        (11 / 200 : ℝ) * Real.log ((if c00 = c10 then 89 / 200 else 0) +
          (if c01 = c10 then 11 / 200 else 0) +
          (if c10 = c10 then 11 / 200 else 0) +
          (if c11 = c10 then 89 / 200 else 0)) +
        (89 / 200 : ℝ) * Real.log ((if c00 = c11 then 89 / 200 else 0) +
          (if c01 = c11 then 11 / 200 else 0) +
          (if c10 = c11 then 11 / 200 else 0) +
          (if c11 = c11 then 89 / 200 else 0)))) -
      (-(89 / 100 : ℝ) * Real.log (89 / 200) - (11 / 100 : ℝ) * Real.log (11 / 200)) -
      Real.log 2 - Real.log 2 := by
    intro c00 c01 c10 c11
    rw [hstep, H_witness_obs (fun q => (q.1, mkCode c00 c01 c10 c11 q)),
        H_witness_obs (fun q => (q.2, mkCode c00 c01 c10 c11 q)),
        H_witness_obs (mkCode c00 c01 c10 c11)]
    rfl
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [hcase]
    simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false]
    norm_num [hl4, hl5, hl8, hl9, hl10, hl11, hl12, Real.log_one]
    linarith

/-! ### 6. Main Certified Lower-Bound Theorems -/

/-- Every deterministic code on `witness` has score strictly exceeding
    `(18176 / 10000) * stochCost witness`. -/
theorem witness_ratio_gt (g : Fin 2 × Fin 2 → Fin 4) :
    (18176 / 10000 : ℝ) * stochCost witness < detCost witness g := by
  obtain ⟨g', hg', hiff⟩ := exists_canonical_code g
  rw [detCost_eq_of_iff g g' hiff]
  have hdet := detCost_canonical_gt g' hg'
  have hsto := stochCost_witness_lt
  linarith

/-- Binary 2×2 lower bound: `C_2 > 18176 / 10000 = 1.8176`. -/
theorem binary_lower_bound_18176 : ¬ BinarySumBound (18176 / 10000) := by
  intro h
  obtain ⟨g, hg⟩ := h witness
  linarith [witness_ratio_gt g]

/-- General `SumBound` refutation at `C = 18176 / 10000`, already on binary 2×2. -/
theorem sumBound_false_18176 : ¬ SumBound (18176 / 10000) := by
  intro h
  exact binary_lower_bound_18176 (fun J => h 2 2 J)

end MAIS.LatentBinaryLower

/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib

/-!
# MAIS-O35: the analytic core of the noisy error exponent

Natural logarithms throughout.  For a binary symmetric channel with flip probability `z`
and a Gallager parameter `ρ ≥ 0` put `α = 1/(1+ρ)`,

  `E0 ρ z = ρ log 2 - (1+ρ) log (z^α + (1-z)^α)`.

For the three-parameter causal box of MAIS-O35, the question is whether the worst-case expected
max-coordinate error exponent is `E0 (1/3) z = log 2/3 - (4/3) log (z^(3/4) + (1-z)^(3/4))`.
This file proves the finite-dimensional facts that both directions of that exponent use:

* `variational_identity`: `kl q z + ρ·cap q = E0 ρ z + (1+ρ)·kl q (tilt ρ z)`, so
  `E0 ρ z = min_q [kl q z + ρ·cap q]` (`E0_le`, `E0_eq_at_tilt`), with minimiser
  `tilt ρ z = z^α/(z^α+(1-z)^α)`.  This is the "channel change to `q`" optimisation of the
  channel-change converse (`D(q‖z) + (log 2 - h(q))/3` at `ρ = 1/3`).
* `fair_average`: `((2(1-z))^α + (2z)^α)/2 = exp(-α·E0 ρ z)`, the one-answer factor of the
  fair-transcript potential `∫ f^α`.
* `fairPow_eq`: for an arbitrary adaptive tree of arbitrary yes/no questions over a finite
  parameter set, the fair-transcript average of `∑ f^α` at the leaves is exactly
  `((u^α+v^α)/2)^n ∑ f^α` (`u = 2(1-z)`, `v = 2z`).  This is the exact identity behind the
  converse (it holds for every adaptive policy, not only halfspace cuts).
* `E0_third_lt_half_chernoff`: `E0 (1/3) z < D/2` with `D = -log(2√(z(1-z)))`, the strict
  slack the attainability proof needs to protect distant pairs.
* `E0_lt_shannon`: `E0 ρ z < ρ·(log 2 - h(z))`, the strict loss against the Shannon
  prediction, for `0<ρ`, `0<z<1`, `z ≠ 1/2`.
* `timeshare_lt`: `E0 1 z / 3 < E0 (1/3) z`: running the optimal scalar procedure on each
  coordinate in a fixed schedule is strictly worse than the joint exponent.
-/

open Real

namespace MAIS.O35

noncomputable section

/-- Binary relative entropy `D(q‖p)` in nats. -/
def kl (q p : ℝ) : ℝ := q * log (q / p) + (1 - q) * log ((1 - q) / (1 - p))

/-- Binary entropy in nats. -/
def ent (q : ℝ) : ℝ := -(q * log q) - (1 - q) * log (1 - q)

/-- Capacity of a binary symmetric channel with flip probability `q`, in nats. -/
def cap (q : ℝ) : ℝ := log 2 - ent q

/-- `z^α + (1-z)^α` with `α = 1/(1+ρ)`. -/
def S (ρ z : ℝ) : ℝ := z ^ (1 / (1 + ρ)) + (1 - z) ^ (1 / (1 + ρ))

/-- Gallager's function for the binary symmetric channel. -/
def E0 (ρ z : ℝ) : ℝ := ρ * log 2 - (1 + ρ) * log (S ρ z)

/-- The tilted flip probability that minimises `kl q z + ρ cap q`. -/
def tilt (ρ z : ℝ) : ℝ := z ^ (1 / (1 + ρ)) / S ρ z

/-- Chernoff information between the two answer laws `Bern(z)` and `Bern(1-z)`. -/
def Dch (z : ℝ) : ℝ := -log (2 * sqrt (z * (1 - z)))

/-! ### Relative entropy is nonnegative -/

theorem kl_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ kl q p := by
  unfold kl
  have h1 := log_le_sub_one_of_pos (div_pos hp0 hq0)
  have h2 := log_le_sub_one_of_pos (div_pos (sub_pos.2 hp1) (sub_pos.2 hq1))
  rw [log_div hp0.ne' hq0.ne'] at h1
  rw [log_div (sub_pos.2 hp1).ne' (sub_pos.2 hq1).ne'] at h2
  rw [log_div hq0.ne' hp0.ne', log_div (sub_pos.2 hq1).ne' (sub_pos.2 hp1).ne']
  have e1 : q * (p / q - 1) = p - q := by field_simp
  have e2 : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by
    have : (1 - q) ≠ 0 := (sub_pos.2 hq1).ne'
    field_simp; ring
  have k1 := mul_le_mul_of_nonneg_left h1 hq0.le
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hq1).le
  rw [e1] at k1; rw [e2] at k2
  nlinarith

theorem kl_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hqp : q ≠ p) : 0 < kl q p := by
  unfold kl
  have hne : p / q ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hq0.ne'] at h; exact hqp h.symm
  have h1 := log_lt_sub_one_of_pos (div_pos hp0 hq0) hne
  have h2 := log_le_sub_one_of_pos (div_pos (sub_pos.2 hp1) (sub_pos.2 hq1))
  rw [log_div hp0.ne' hq0.ne'] at h1
  rw [log_div (sub_pos.2 hp1).ne' (sub_pos.2 hq1).ne'] at h2
  rw [log_div hq0.ne' hp0.ne', log_div (sub_pos.2 hq1).ne' (sub_pos.2 hp1).ne']
  have e1 : q * (p / q - 1) = p - q := by field_simp
  have e2 : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by
    have : (1 - q) ≠ 0 := (sub_pos.2 hq1).ne'
    field_simp; ring
  have k1 := mul_lt_mul_of_pos_left h1 hq0
  have k2 := mul_le_mul_of_nonneg_left h2 (sub_pos.2 hq1).le
  rw [e1] at k1; rw [e2] at k2
  nlinarith

theorem kl_self {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : kl q q = 0 := by
  unfold kl
  rw [div_self hq0.ne', div_self (sub_pos.2 hq1).ne']
  simp

/-- Capacity is a relative entropy against the fair coin, hence nonnegative. -/
theorem cap_eq_kl_half {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : cap q = kl q (1 / 2) := by
  unfold cap ent kl
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have e1 : q / (1 / 2) = 2 * q := by field_simp
  have e2 : (1 - q) / (1 - 1 / 2) = 2 * (1 - q) := by field_simp; ring
  rw [e1, e2, log_mul h2 hq0.ne', log_mul h2 (sub_pos.2 hq1).ne']
  ring

theorem cap_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ cap q := by
  rw [cap_eq_kl_half hq0 hq1]; exact kl_nonneg hq0 hq1 (by norm_num) (by norm_num)

/-! ### The variational formula for `E0` -/

section tilt

variable {ρ z : ℝ}

theorem S_pos (hz0 : 0 < z) (hz1 : z < 1) : 0 < S ρ z := by
  unfold S
  have := rpow_pos_of_pos hz0 (1 / (1 + ρ))
  have := rpow_pos_of_pos (sub_pos.2 hz1) (1 / (1 + ρ))
  linarith

theorem tilt_pos (hz0 : 0 < z) (hz1 : z < 1) : 0 < tilt ρ z :=
  div_pos (rpow_pos_of_pos hz0 _) (S_pos hz0 hz1)

theorem one_sub_tilt (hz0 : 0 < z) (hz1 : z < 1) :
    1 - tilt ρ z = (1 - z) ^ (1 / (1 + ρ)) / S ρ z := by
  have hS := S_pos (ρ := ρ) hz0 hz1
  unfold tilt
  field_simp
  unfold S; ring

theorem tilt_lt_one (hz0 : 0 < z) (hz1 : z < 1) : tilt ρ z < 1 := by
  have h := one_sub_tilt (ρ := ρ) hz0 hz1
  have : 0 < (1 - z) ^ (1 / (1 + ρ)) / S ρ z :=
    div_pos (rpow_pos_of_pos (sub_pos.2 hz1) _) (S_pos hz0 hz1)
  linarith

/-- The exact decomposition behind the channel-change converse. -/
theorem variational_identity (hρ : 0 ≤ ρ) (hz0 : 0 < z) (hz1 : z < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    kl q z + ρ * cap q = E0 ρ z + (1 + ρ) * kl q (tilt ρ z) := by
  have hS := S_pos (ρ := ρ) hz0 hz1
  have ht0 := tilt_pos (ρ := ρ) hz0 hz1
  have ht1 := tilt_lt_one (ρ := ρ) hz0 hz1
  have hlt : log (tilt ρ z) = (1 / (1 + ρ)) * log z - log (S ρ z) := by
    unfold tilt
    rw [log_div (rpow_pos_of_pos hz0 _).ne' hS.ne', log_rpow hz0]
  have hl1t : log (1 - tilt ρ z) = (1 / (1 + ρ)) * log (1 - z) - log (S ρ z) := by
    rw [one_sub_tilt hz0 hz1, log_div (rpow_pos_of_pos (sub_pos.2 hz1) _).ne' hS.ne',
      log_rpow (sub_pos.2 hz1)]
  have hα : (1 + ρ) * (1 / (1 + ρ)) = 1 := by
    have : (1 + ρ) ≠ 0 := by linarith
    field_simp
  unfold kl cap ent E0
  rw [log_div hq0.ne' hz0.ne', log_div (sub_pos.2 hq1).ne' (sub_pos.2 hz1).ne',
    log_div hq0.ne' ht0.ne', log_div (sub_pos.2 hq1).ne' (sub_pos.2 ht1).ne', hlt, hl1t]
  linear_combination (q * log z + (1 - q) * log (1 - z)) * hα

theorem E0_le (hρ : 0 ≤ ρ) (hz0 : 0 < z) (hz1 : z < 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    E0 ρ z ≤ kl q z + ρ * cap q := by
  rw [variational_identity hρ hz0 hz1 hq0 hq1]
  have := kl_nonneg hq0 hq1 (tilt_pos (ρ := ρ) hz0 hz1) (tilt_lt_one (ρ := ρ) hz0 hz1)
  have : 0 ≤ 1 + ρ := by linarith
  nlinarith

theorem E0_eq_at_tilt (hρ : 0 ≤ ρ) (hz0 : 0 < z) (hz1 : z < 1) :
    E0 ρ z = kl (tilt ρ z) z + ρ * cap (tilt ρ z) := by
  rw [variational_identity hρ hz0 hz1 (tilt_pos hz0 hz1) (tilt_lt_one hz0 hz1),
    kl_self (tilt_pos hz0 hz1) (tilt_lt_one hz0 hz1)]
  ring

theorem E0_mono {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) (hz0 : 0 < z) (hz1 : z < 1) :
    E0 ρ₁ z ≤ E0 ρ₂ z := by
  have h2 : 0 ≤ ρ₂ := le_trans h0 h12
  have ht0 := tilt_pos (ρ := ρ₂) hz0 hz1
  have ht1 := tilt_lt_one (ρ := ρ₂) hz0 hz1
  have a := E0_le h0 hz0 hz1 ht0 ht1
  have b := E0_eq_at_tilt h2 hz0 hz1
  have c := cap_nonneg ht0 ht1
  nlinarith

/-- The tilt differs from `z` unless `z = 1/2` (for `ρ > 0`). -/
theorem tilt_ne (hρ : 0 < ρ) (hz0 : 0 < z) (hz1 : z < 1) (hz : z ≠ 1 / 2) :
    tilt ρ z ≠ z := by
  intro h
  have hS := S_pos (ρ := ρ) hz0 hz1
  set a := 1 / (1 + ρ) with ha
  have h1 : z ^ a = z * S ρ z := by
    unfold tilt at h; field_simp at h; linarith
  have h2 : (1 - z) ^ a = (1 - z) * S ρ z := by
    have := one_sub_tilt (ρ := ρ) hz0 hz1
    rw [h] at this; field_simp at this; linarith
  -- z^(a-1) = S = (1-z)^(a-1)
  have hz0' : z ≠ 0 := hz0.ne'
  have hz1' : (1 - z) ≠ 0 := (sub_pos.2 hz1).ne'
  have e1 : z ^ (a - 1) = S ρ z := by
    rw [rpow_sub_one hz0', h1]; field_simp
  have e2 : (1 - z) ^ (a - 1) = S ρ z := by
    rw [rpow_sub_one hz1', h2]; field_simp
  have ha1 : a - 1 ≠ 0 := by
    have : a < 1 := by
      rw [ha, div_lt_one (by linarith)]; linarith
    linarith
  have : z = 1 - z := by
    have := congrArg (fun t => t ^ (1 / (a - 1))) (e1.trans e2.symm)
    rwa [← rpow_mul hz0.le, ← rpow_mul (sub_pos.2 hz1).le, mul_one_div_cancel ha1,
      rpow_one, rpow_one] at this
  exact hz (by linarith)

/-- Strict loss against the Shannon prediction `ρ·C(z)`. -/
theorem E0_lt_shannon (hρ : 0 < ρ) (hz0 : 0 < z) (hz1 : z < 1) (hz : z ≠ 1 / 2) :
    E0 ρ z < ρ * cap z := by
  have hid := variational_identity hρ.le hz0 hz1 hz0 hz1
  rw [kl_self hz0 hz1] at hid
  have := kl_pos hz0 hz1 (tilt_pos (ρ := ρ) hz0 hz1) (tilt_lt_one (ρ := ρ) hz0 hz1)
    (Ne.symm (tilt_ne hρ hz0 hz1 hz))
  nlinarith

/-- Splitting the budget into three fixed scalar searches is strictly worse. -/
theorem timeshare_lt (hz0 : 0 < z) (hz1 : z < 1) (hz : z ≠ 1 / 2) :
    E0 1 z / 3 < E0 (1 / 3) z := by
  have ht0 := tilt_pos (ρ := 1 / 3) hz0 hz1
  have ht1 := tilt_lt_one (ρ := 1 / 3) hz0 hz1
  have a := E0_eq_at_tilt (ρ := 1 / 3) (by norm_num) hz0 hz1
  have b := E0_le (ρ := 1) (by norm_num) hz0 hz1 ht0 ht1
  have c := kl_pos ht0 ht1 hz0 hz1 (tilt_ne (by norm_num) hz0 hz1 hz)
  nlinarith

end tilt

/-! ### One fair answer multiplies `∑ f^α` by `exp(-α E0)` -/

theorem fair_average {ρ z : ℝ} (hρ : 0 ≤ ρ) (hz0 : 0 < z) (hz1 : z < 1) :
    ((2 * (1 - z)) ^ (1 / (1 + ρ)) + (2 * z) ^ (1 / (1 + ρ))) / 2
      = exp (-(1 / (1 + ρ)) * E0 ρ z) := by
  have hS := S_pos (ρ := ρ) hz0 hz1
  set a := 1 / (1 + ρ) with ha
  have hα : a * (1 + ρ) = 1 := by
    rw [ha]; have : (1 + ρ) ≠ 0 := by linarith
    field_simp
  rw [mul_rpow (by norm_num) (sub_pos.2 hz1).le, mul_rpow (by norm_num) hz0.le]
  have : -a * E0 ρ z = log (S ρ z) + (a - 1) * log 2 := by
    unfold E0
    linear_combination (log (S ρ z) - log 2) * hα
  rw [this, exp_add, exp_log hS]
  have h2 : exp ((a - 1) * log 2) = (2 : ℝ) ^ a / 2 := by
    rw [mul_comm, ← rpow_def_of_pos (by norm_num : (0:ℝ) < 2), rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
  rw [h2]
  unfold S
  ring

/-! ### The scalar comparison `E0 1 < D/2` and the slack `E0 (1/3) < D/2` -/

theorem E0_one_lt_half_chernoff {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hz : z ≠ 1 / 2) :
    E0 1 z < Dch z / 2 := by
  have hz1' : 0 < 1 - z := sub_pos.2 hz1
  set a := sqrt z with ha
  set b := sqrt (1 - z) with hb
  have ha0 : 0 < a := sqrt_pos.2 hz0
  have hb0 : 0 < b := sqrt_pos.2 hz1'
  have haa : a * a = z := mul_self_sqrt hz0.le
  have hbb : b * b = 1 - z := mul_self_sqrt hz1'.le
  have hab : sqrt (z * (1 - z)) = a * b := by rw [ha, hb, sqrt_mul hz0.le]
  have hS : S 1 z = a + b := by
    unfold S
    norm_num
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
  -- 2ab < 1 because z ≠ 1/2
  have h2ab : 2 * (a * b) < 1 := by
    have : 0 < (a - b) ^ 2 := by
      have : a ≠ b := by
        intro h; apply hz
        have h' : a * a = b * b := by rw [h]
        linarith
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.2 this)))
    nlinarith
  have hp : 0 < 2 * (a * b) := by positivity
  set w := sqrt (2 * (a * b)) with hw
  have hw0 : 0 < w := sqrt_pos.2 hp
  have hww : w * w = 2 * (a * b) := mul_self_sqrt hp.le
  have hw1 : w < 1 := by nlinarith
  -- (a+b)^2 = 1 + 2ab and 1 + w^2 > 2w
  have hsq : (a + b) * (a + b) = 1 + w * w := by nlinarith
  have key : 2 * w < (a + b) * (a + b) := by nlinarith
  unfold E0 Dch
  rw [hS, hab]
  have l1 : log ((a + b) * (a + b)) = 2 * log (a + b) := by
    rw [log_mul (by positivity) (by positivity)]; ring
  have l2 : log (2 * (a * b)) = 2 * log w := by
    rw [← hww, log_mul hw0.ne' hw0.ne']; ring
  have l3 : log (2 * w) < log ((a + b) * (a + b)) := log_lt_log (by positivity) key
  rw [log_mul (by norm_num) hw0.ne'] at l3
  nlinarith

theorem E0_third_lt_half_chernoff {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hz : z ≠ 1 / 2) :
    E0 (1 / 3) z < Dch z / 2 :=
  lt_of_le_of_lt (E0_mono (by norm_num) (by norm_num) hz0 hz1) (E0_one_lt_half_chernoff hz0 hz1 hz)

/-! ### The exact converse identity for arbitrary adaptive question trees -/

/-- Depth-`n` adaptive trees of arbitrary yes/no questions about a parameter in `Ω`. -/
inductive QTree (Ω : Type*) : ℕ → Type _
  | leaf : QTree Ω 0
  | node {n : ℕ} (Q : Ω → Bool) (k : Bool → QTree Ω n) : QTree Ω (n + 1)

/-- Likelihood factor of one answer relative to a fair coin: `2(1-z)` if the answer equals
the noiseless answer, `2z` otherwise. -/
def mult (z : ℝ) (b c : Bool) : ℝ := if b = c then 2 * (1 - z) else 2 * z

/-- Average over fair answer bits of `∑ₓ f(x)^α` at the leaves, `f` the transcript
likelihood relative to fair bits. -/
def fairPow {Ω : Type*} [Fintype Ω] (z α : ℝ) : {n : ℕ} → QTree Ω n → (Ω → ℝ) → ℝ
  | _, .leaf, f => ∑ x, f x ^ α
  | _, .node Q k, f => (1 / 2) * ∑ b : Bool, fairPow z α (k b) (fun x => f x * mult z b (Q x))

theorem mult_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (b c : Bool) : 0 ≤ mult z b c := by
  unfold mult; split_ifs <;> linarith

theorem sum_mult_rpow (z α : ℝ) (c : Bool) :
    ∑ b : Bool, mult z b c ^ α = (2 * (1 - z)) ^ α + (2 * z) ^ α := by
  cases c <;> simp [mult, add_comm]

theorem fairPow_eq {Ω : Type*} [Fintype Ω] {z α : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ {n : ℕ} (T : QTree Ω n) (f : Ω → ℝ), (∀ x, 0 ≤ f x) →
      fairPow z α T f = (((2 * (1 - z)) ^ α + (2 * z) ^ α) / 2) ^ n * ∑ x, f x ^ α := by
  intro n T
  induction T with
  | leaf => intro f _; simp [fairPow]
  | @node n Q k ih =>
    intro f hf
    simp only [fairPow]
    have hstep : ∀ b, fairPow z α (k b) (fun x => f x * mult z b (Q x))
        = (((2 * (1 - z)) ^ α + (2 * z) ^ α) / 2) ^ n
            * ∑ x, f x ^ α * mult z b (Q x) ^ α := by
      intro b
      rw [ih b _ (fun x => mul_nonneg (hf x) (mult_nonneg hz0 hz1 _ _))]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [mul_rpow (hf x) (mult_nonneg hz0 hz1 _ _)]
    simp only [hstep, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ x, ∑ b : Bool, f x ^ α * mult z b (Q x) ^ α
        = f x ^ α * ((2 * (1 - z)) ^ α + (2 * z) ^ α) := by
      intro x; rw [← Finset.mul_sum, sum_mult_rpow]
    simp only [this, ← Finset.sum_mul]
    rw [pow_succ]
    ring

end

end MAIS.O35

/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# MAIS-O90: the zero-diversity probe logit under finite-width NTK gradient descent

Model (MAIS-A8, Remark 1.1 and Problem 7.3).  A two-layer ReLU network in the neural-tangent
parameterization, `f(v) = m^{-1/2} ∑_j a_j relu(u_j ⬝ v)` with `u_j ∈ ℝ³`, is trained by full-batch
gradient descent with step `η` on the weighted logistic loss `∑_i ω_i log(1 + exp(-f(x_i)))`,
where every label is `+1` (the zero-diversity coin line).  The backpropagation convention
`relu'(0) = 0` makes the update the explicit map `step` below:

* `a_j ← a_j + (η/√m) ∑_i r_i relu(u_j ⬝ x_i)`,
* `u_j ← u_j + (η/√m) a_j ∑_i r_i 1{u_j ⬝ x_i > 0} x_i`,

with residuals `r_i = ω_i / (1 + exp f(x_i)) = -ω_i ℓ'(f(x_i))` evaluated at the current
parameters (simultaneous update).

We work with arbitrary training inputs `x_i` and a probe `z` whose coordinates are nonnegative
and whose first (bias) coordinate equals `1`; the coin line, with `x_p = (1, p, L)` and
`z = (1, ⌈L/2⌉, 0)`, is an instance.

Main results, for every width `m ≥ 1`, every step `η > 0`, all weights `ω_i > 0`, and every
initialization:

* `neuron_probe_mono`: in one step, every neuron's probe contribution `a_j relu(u_j ⬝ z)` is
  nondecreasing (for any nonnegative residuals).
* `probe_mono`: hence the probe logit is nondecreasing along the trajectory.
* `S_unbounded`: the cumulative residual `∑_{t<k} ∑_i r_i(t)` is unbounded.
* `probe_tendsto_atTop`: if some neuron starts *anchored* (`a_j > 0` and all three coordinates of
  `u_j` positive), the probe logit tends to `+∞`.

This is a machine check of the deterministic core of the argument posted for MAIS-O86 in
Math-for-AI-Safety/MAIS issue #28 by @26david26 (see also #26 and @tdupu’s comment on #28).
-/

open Real Finset Filter

noncomputable section
namespace MAIS.O90.NTKProbe

/-- Dot product on `ℝ³`. -/
def dot (u v : Fin 3 → ℝ) : ℝ := ∑ k, u k * v k

/-- The rectifier. -/
def relu (t : ℝ) : ℝ := max t 0

/-- Backpropagation derivative of the rectifier, with `relu'(0) = 0`. -/
def drelu (t : ℝ) : ℝ := if 0 < t then 1 else 0

structure Params (m : ℕ) where
  a : Fin m → ℝ
  u : Fin m → Fin 3 → ℝ

variable {m n : ℕ}

/-- The NTK-parameterized network. -/
def net (θ : Params m) (v : Fin 3 → ℝ) : ℝ :=
  (1 / Real.sqrt m) * ∑ j, θ.a j * relu (dot (θ.u j) v)

/-- Residual `-ω_i ℓ'(f(x_i))` of the logistic loss at a `+1` label. -/
def resid (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ : Params m) (i : Fin n) : ℝ :=
  ω i / (1 + Real.exp (net θ (x i)))

/-- One full-batch gradient step with the given residuals (simultaneous update). -/
def stepWith (c : ℝ) (x : Fin n → Fin 3 → ℝ) (r : Fin n → ℝ) (θ : Params m) : Params m where
  a j := θ.a j + c * ∑ i, r i * relu (dot (θ.u j) (x i))
  u j k := θ.u j k + c * θ.a j * ∑ i, r i * drelu (dot (θ.u j) (x i)) * x i k

/-- One exact gradient-descent step on the logistic loss. -/
def step (η : ℝ) (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ : Params m) : Params m :=
  stepWith (η / Real.sqrt m) x (resid x ω θ) θ

/-- The trajectory from `θ₀`. -/
def traj (η : ℝ) (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ₀ : Params m) : ℕ → Params m
  | 0 => θ₀
  | k + 1 => step η x ω (traj η x ω θ₀ k)

lemma relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_right _ _

lemma relu_mono {s t : ℝ} (h : s ≤ t) : relu s ≤ relu t := max_le_max h le_rfl

lemma le_relu (t : ℝ) : t ≤ relu t := le_max_left _ _

lemma drelu_nonneg (t : ℝ) : 0 ≤ drelu t := by unfold drelu; split_ifs <;> norm_num

lemma drelu_le_one (t : ℝ) : drelu t ≤ 1 := by unfold drelu; split_ifs <;> norm_num

lemma resid_pos (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ} (hω : ∀ i, 0 < ω i) (θ : Params m)
    (i : Fin n) : 0 < resid x ω θ i := by
  unfold resid; have := hω i; positivity

/-- The probe preactivation after a step: `u' ⬝ z = u ⬝ z + c a ∑ r_i drelu_i (x_i ⬝ z)`. -/
lemma dot_stepWith (c : ℝ) (x : Fin n → Fin 3 → ℝ) (r : Fin n → ℝ) (θ : Params m) (j : Fin m)
    (z : Fin 3 → ℝ) :
    dot ((stepWith c x r θ).u j) z =
      dot (θ.u j) z + c * θ.a j * ∑ i, r i * drelu (dot (θ.u j) (x i)) * dot (x i) z := by
  simp only [dot, stepWith, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Per-neuron monotonicity.**  If all residuals are nonnegative, the step size is
nonnegative, and every training input has nonnegative inner product with the probe, then the
neuron's probe contribution `a relu(u ⬝ z)` does not decrease in one step. -/
theorem neuron_probe_mono {c : ℝ} (hc : 0 ≤ c) (x : Fin n → Fin 3 → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Params m) (j : Fin m) {z : Fin 3 → ℝ}
    (hxz : ∀ i, 0 ≤ dot (x i) z) :
    θ.a j * relu (dot (θ.u j) z) ≤
      (stepWith c x r θ).a j * relu (dot ((stepWith c x r θ).u j) z) := by
  set s := ∑ i, r i * drelu (dot (θ.u j) (x i)) * dot (x i) z with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hr i) (drelu_nonneg _)) (hxz i)
  have hA : θ.a j ≤ (stepWith c x r θ).a j := by
    simp only [stepWith]
    have : 0 ≤ ∑ i, r i * relu (dot (θ.u j) (x i)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (relu_nonneg _)
    nlinarith
  rw [dot_stepWith, ← hs]
  set A := (stepWith c x r θ).a j
  set a := θ.a j
  set p := dot (θ.u j) z
  -- `A relu(p + c a s) ≥ a relu(p + c a s) ≥ a relu p`
  have h1 : a * relu (p + c * a * s) ≤ A * relu (p + c * a * s) :=
    mul_le_mul_of_nonneg_right hA (relu_nonneg _)
  have h2 : a * relu p ≤ a * relu (p + c * a * s) := by
    rcases le_total 0 a with ha | ha
    · exact mul_le_mul_of_nonneg_left (relu_mono (by nlinarith [mul_nonneg hc ha])) ha
    · exact mul_le_mul_of_nonpos_left
        (relu_mono (by nlinarith [mul_nonneg hc (neg_nonneg.mpr ha)])) ha
  linarith

/-- **The probe logit is nondecreasing** along every trajectory, at every width and step size,
whenever all train–probe inner products are nonnegative. -/
theorem probe_mono {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (θ₀ : Params m) {z : Fin 3 → ℝ} (hxz : ∀ i, 0 ≤ dot (x i) z) (k : ℕ) :
    net (traj η x ω θ₀ k) z ≤ net (traj η x ω θ₀ (k + 1)) z := by
  simp only [traj, step, net]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun j _ => neuron_probe_mono (by positivity) x
    (fun i => (resid_pos x hω _ i).le) _ j hxz

theorem probe_monotone {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (θ₀ : Params m) {z : Fin 3 → ℝ} (hxz : ∀ i, 0 ≤ dot (x i) z) :
    Monotone fun k => net (traj η x ω θ₀ k) z :=
  monotone_nat_of_le_succ (probe_mono hη x hω θ₀ hxz)

/-- Each neuron's probe contribution is nondecreasing along the trajectory. -/
theorem neuron_contrib_ge_init {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (θ₀ : Params m) {z : Fin 3 → ℝ} (hxz : ∀ i, 0 ≤ dot (x i) z)
    (j : Fin m) (k : ℕ) :
    θ₀.a j * relu (dot (θ₀.u j) z) ≤
      (traj η x ω θ₀ k).a j * relu (dot ((traj η x ω θ₀ k).u j) z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine ih.trans ?_
    exact neuron_probe_mono (by positivity) x (fun i => (resid_pos x hω _ i).le) _ j hxz


/-! ## Divergence of the cumulative residual -/

/-- ℓ¹ size of one neuron. -/
def nrm (θ : Params m) (j : Fin m) : ℝ := |θ.a j| + ∑ l, |θ.u j l|

/-- Total ℓ¹ size of the parameters. -/
def N (θ : Params m) : ℝ := ∑ j, nrm θ j

/-- A bound on the input sizes. -/
def Xb (x : Fin n → Fin 3 → ℝ) : ℝ := ∑ i, ∑ l, |x i l|

lemma nrm_nonneg (θ : Params m) (j : Fin m) : 0 ≤ nrm θ j := by
  unfold nrm; positivity

lemma N_nonneg (θ : Params m) : 0 ≤ N θ := Finset.sum_nonneg fun j _ => nrm_nonneg θ j

lemma Xb_nonneg (x : Fin n → Fin 3 → ℝ) : 0 ≤ Xb x := by unfold Xb; positivity

lemma row_le_Xb (x : Fin n → Fin 3 → ℝ) (i : Fin n) : ∑ l, |x i l| ≤ Xb x :=
  Finset.single_le_sum (f := fun i => ∑ l, |x i l|) (fun i _ => by positivity) (Finset.mem_univ i)

lemma abs_dot_le (u v : Fin 3 → ℝ) : |dot u v| ≤ (∑ l, |u l|) * ∑ l, |v l| := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun l => |v l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    (abs_nonneg _)

lemma abs_relu_le (t : ℝ) : |relu t| ≤ |t| := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h]; simp

lemma abs_relu_dot_le (u : Fin 3 → ℝ) (x : Fin n → Fin 3 → ℝ) (i : Fin n) :
    |relu (dot u (x i))| ≤ (∑ l, |u l|) * Xb x :=
  (abs_relu_le _).trans ((abs_dot_le _ _).trans
    (mul_le_mul_of_nonneg_left (row_le_Xb x i) (by positivity)))

/-- One step grows each neuron's size by at most the factor `1 + c Xb ∑ r`. -/
lemma nrm_stepWith_le {c : ℝ} (hc : 0 ≤ c) (x : Fin n → Fin 3 → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Params m) (j : Fin m) :
    nrm (stepWith c x r θ) j ≤ nrm θ j * (1 + c * Xb x * ∑ i, r i) := by
  set U := ∑ l, |θ.u j l| with hU
  have hX := Xb_nonneg x
  have ha : |(stepWith c x r θ).a j| ≤ |θ.a j| + c * (∑ i, r i) * (U * Xb x) := by
    simp only [stepWith]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_nonneg (hr i)]
    exact mul_le_mul_of_nonneg_left (abs_relu_dot_le _ x i) (hr i)
  have hu : ∑ l, |(stepWith c x r θ).u j l| ≤ U + c * |θ.a j| * ((∑ i, r i) * Xb x) := by
    simp only [stepWith]
    have key : ∀ l, |θ.u j l + c * θ.a j * ∑ i, r i * drelu (dot (θ.u j) (x i)) * x i l| ≤
        |θ.u j l| + c * |θ.a j| * ∑ i, r i * |x i l| := by
      intro l
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hr i), abs_of_nonneg (drelu_nonneg _)]
      calc r i * drelu (dot (θ.u j) (x i)) * |x i l|
          = (r i * |x i l|) * drelu (dot (θ.u j) (x i)) := by ring
        _ ≤ (r i * |x i l|) * 1 :=
          mul_le_mul_of_nonneg_left (drelu_le_one _) (mul_nonneg (hr i) (abs_nonneg _))
        _ = r i * |x i l| := by ring
    refine (Finset.sum_le_sum fun l _ => key l).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row_le_Xb x i) (hr i)
  unfold nrm
  rw [← hU]
  have hR : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr i
  nlinarith [abs_nonneg (θ.a j), mul_nonneg (mul_nonneg hc hR) hX,
    show 0 ≤ U from by positivity]

lemma N_stepWith_le {c : ℝ} (hc : 0 ≤ c) (x : Fin n → Fin 3 → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) (θ : Params m) :
    N (stepWith c x r θ) ≤ N θ * (1 + c * Xb x * ∑ i, r i) := by
  unfold N; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => nrm_stepWith_le hc x hr θ j

/-- The network value at a training input is bounded by `Xb · N²`. -/
lemma net_le (θ : Params m) (x : Fin n → Fin 3 → ℝ) (i : Fin n) :
    net θ (x i) ≤ Xb x * N θ ^ 2 := by
  have hs : 0 ≤ 1 / Real.sqrt m := by positivity
  have hs1 : 1 / Real.sqrt m ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · rw [div_le_one (by positivity)]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast h)
  have hsum : |∑ j, θ.a j * relu (dot (θ.u j) (x i))| ≤ Xb x * N θ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j, |θ.a j * relu (dot (θ.u j) (x i))| ≤ Xb x * (nrm θ j * N θ) := by
      intro j
      rw [abs_mul]
      have h1 := abs_relu_dot_le (θ.u j) x i
      have h2 : |θ.a j| ≤ nrm θ j := by unfold nrm; linarith [show 0 ≤ ∑ l, |θ.u j l| by positivity]
      have h3 : ∑ l, |θ.u j l| ≤ N θ := by
        have : ∑ l, |θ.u j l| ≤ nrm θ j := by unfold nrm; linarith [abs_nonneg (θ.a j)]
        exact this.trans (Finset.single_le_sum (f := fun j => nrm θ j)
          (fun j _ => nrm_nonneg θ j) (Finset.mem_univ j))
      have hX := Xb_nonneg x
      calc |θ.a j| * |relu (dot (θ.u j) (x i))| ≤ nrm θ j * ((∑ l, |θ.u j l|) * Xb x) :=
            mul_le_mul h2 h1 (abs_nonneg _) (nrm_nonneg θ j)
        _ ≤ nrm θ j * (N θ * Xb x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hX) (nrm_nonneg θ j)
        _ = Xb x * (nrm θ j * N θ) := by ring
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_mul]; unfold N; ring
  unfold net
  have hpos : 0 ≤ Xb x * N θ ^ 2 := by have := Xb_nonneg x; positivity
  calc 1 / Real.sqrt m * ∑ j, θ.a j * relu (dot (θ.u j) (x i))
      ≤ 1 / Real.sqrt m * (Xb x * N θ ^ 2) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsum) hs
    _ ≤ Xb x * N θ ^ 2 := by nlinarith

/-- Total residual at step `k`. -/
def R (η : ℝ) (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ₀ : Params m) (k : ℕ) : ℝ :=
  ∑ i, resid x ω (traj η x ω θ₀ k) i

/-- Cumulative residual before step `k`. -/
def S (η : ℝ) (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ₀ : Params m) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range k, R η x ω θ₀ t

lemma N_traj_le {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (θ₀ : Params m) (k : ℕ) :
    N (traj η x ω θ₀ k) ≤
      N θ₀ * Real.exp ((η / Real.sqrt m) * Xb x * S η x ω θ₀ k) := by
  induction k with
  | zero => simp [traj, S]
  | succ k ih =>
    have hc : 0 ≤ η / Real.sqrt m := by positivity
    have step1 := N_stepWith_le hc x (fun i => (resid_pos x hω (traj η x ω θ₀ k) i).le)
      (traj η x ω θ₀ k)
    have hexp := Real.add_one_le_exp ((η / Real.sqrt m) * Xb x * R η x ω θ₀ k)
    have hN := N_nonneg (traj η x ω θ₀ k)
    have hR : 0 ≤ R η x ω θ₀ k :=
      Finset.sum_nonneg fun i _ => (resid_pos x hω _ i).le
    have hX := Xb_nonneg x
    change N (step η x ω (traj η x ω θ₀ k)) ≤ _
    unfold step
    calc N (stepWith (η / Real.sqrt m) x (resid x ω (traj η x ω θ₀ k)) (traj η x ω θ₀ k))
        ≤ N (traj η x ω θ₀ k) * (1 + η / Real.sqrt m * Xb x * R η x ω θ₀ k) := step1
      _ ≤ N θ₀ * Real.exp (η / Real.sqrt m * Xb x * S η x ω θ₀ k) *
            Real.exp (η / Real.sqrt m * Xb x * R η x ω θ₀ k) := by
          apply mul_le_mul ih (by linarith) (by nlinarith [mul_nonneg (mul_nonneg hc hX) hR]) (mul_nonneg (N_nonneg _) (Real.exp_pos _).le)
      _ = N θ₀ * Real.exp (η / Real.sqrt m * Xb x * S η x ω θ₀ (k + 1)) := by
          rw [mul_assoc, ← Real.exp_add]; unfold S; rw [Finset.sum_range_succ]; ring_nf

/-- **The cumulative residual is unbounded**, for every step size, width and initialization.
No descent property is used: if it stayed bounded, the parameters would stay bounded, so every
residual would stay above a fixed positive constant. -/
theorem S_unbounded {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hn : 0 < n) (θ₀ : Params m) (B : ℝ) :
    ∃ k, B < S η x ω θ₀ k := by
  by_contra hcon
  push Not at hcon
  set F := Xb x * (N θ₀ * Real.exp ((η / Real.sqrt m) * Xb x * max B 0)) ^ 2
  set ρ := ∑ i, ω i / (1 + Real.exp F)
  have hρ : 0 < ρ := Finset.sum_pos (fun i _ => by have := hω i; positivity)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hRk : ∀ k, ρ ≤ R η x ω θ₀ k := by
    intro k
    refine Finset.sum_le_sum fun i _ => ?_
    unfold resid
    have hN := N_traj_le hη x hω θ₀ k
    have hc : 0 ≤ η / Real.sqrt m * Xb x := mul_nonneg (by positivity) (Xb_nonneg x)
    have hSk : S η x ω θ₀ k ≤ max B 0 := (hcon k).trans (le_max_left _ _)
    have hN' : N (traj η x ω θ₀ k) ≤ N θ₀ * Real.exp ((η / Real.sqrt m) * Xb x * max B 0) :=
      hN.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hSk hc)) (N_nonneg θ₀))
    have hf : net (traj η x ω θ₀ k) (x i) ≤ F :=
      (net_le _ x i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (N_nonneg _) hN' 2) (Xb_nonneg x))
    have := hω i
    gcongr
  have hlin : ∀ k : ℕ, (k : ℝ) * ρ ≤ S η x ω θ₀ k := by
    intro k
    induction k with
    | zero => simp [S]
    | succ k ih =>
      unfold S at ih ⊢; rw [Finset.sum_range_succ]; push_cast
      linarith [hRk k]
  obtain ⟨k, hk⟩ := exists_nat_gt (B / ρ)
  have := hlin k
  have : B < k * ρ := by rwa [div_lt_iff₀ hρ] at hk
  linarith [hcon k]

/-! ## An anchored neuron drives the probe logit to `+∞` -/

section Anchored

variable {η : ℝ} (x : Fin n → Fin 3 → ℝ) {ω : Fin n → ℝ} (θ₀ : Params m) (j : Fin m)

/-- Along the trajectory, an anchored neuron keeps `a_j ≥ a_j(0)` and `u_j ≥ u_j(0)`
coordinatewise. -/
lemma anchored_inv (hη : 0 ≤ η) (hω : ∀ i, 0 < ω i) (hx : ∀ i l, 0 ≤ x i l)
    (ha : 0 < θ₀.a j) (k : ℕ) :
    θ₀.a j ≤ (traj η x ω θ₀ k).a j ∧ ∀ l, θ₀.u j l ≤ (traj η x ω θ₀ k).u j l := by
  induction k with
  | zero => exact ⟨le_rfl, fun _ => le_rfl⟩
  | succ k ih =>
    obtain ⟨iha, ihu⟩ := ih
    set θ := traj η x ω θ₀ k
    have hc : 0 ≤ η / Real.sqrt m := by positivity
    have hr : ∀ i, 0 ≤ resid x ω θ i := fun i => (resid_pos x hω θ i).le
    change θ₀.a j ≤ (step η x ω θ).a j ∧ ∀ l, θ₀.u j l ≤ (step η x ω θ).u j l
    simp only [step, stepWith]
    refine ⟨?_, fun l => ?_⟩
    · have : 0 ≤ ∑ i, resid x ω θ i * relu (dot (θ.u j) (x i)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hr i) (relu_nonneg _)
      nlinarith
    · have : 0 ≤ ∑ i, resid x ω θ i * drelu (dot (θ.u j) (x i)) * x i l :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hr i) (drelu_nonneg _)) (hx i l)
      have h1 : 0 ≤ η / Real.sqrt m * θ.a j := mul_nonneg hc (by linarith)
      nlinarith [ihu l, mul_nonneg h1 this]

lemma dot_ge_first (hx : ∀ l, 0 ≤ v l) (hv0 : v 0 = 1) (u : Fin 3 → ℝ) (hu : ∀ l, 0 ≤ u l) :
    u 0 ≤ dot u v := by
  unfold dot
  rw [Fin.sum_univ_three, hv0]
  nlinarith [mul_nonneg (hu 1) (hx 1), mul_nonneg (hu 2) (hx 2)]

/-- An anchored neuron's output weight grows at least linearly in the cumulative residual. -/
lemma anchored_a_ge (hη : 0 ≤ η) (hω : ∀ i, 0 < ω i) (hx : ∀ i l, 0 ≤ x i l)
    (hx0 : ∀ i, x i 0 = 1) (ha : 0 < θ₀.a j) (hu : ∀ l, 0 ≤ θ₀.u j l) (k : ℕ) :
    θ₀.a j + (η / Real.sqrt m) * θ₀.u j 0 * S η x ω θ₀ k ≤ (traj η x ω θ₀ k).a j := by
  induction k with
  | zero => simp [S, traj]
  | succ k ih =>
    set θ := traj η x ω θ₀ k
    have hc : 0 ≤ η / Real.sqrt m := by positivity
    obtain ⟨-, hinv⟩ := anchored_inv x θ₀ j hη hω hx ha k
    have huk : ∀ l, 0 ≤ θ.u j l := fun l => (hu l).trans (hinv l)
    have hdot : ∀ i, θ₀.u j 0 ≤ relu (dot (θ.u j) (x i)) := fun i =>
      ((hinv 0).trans (dot_ge_first (hx i) (hx0 i) _ huk)).trans (le_relu _)
    have hsum : θ₀.u j 0 * R η x ω θ₀ k ≤ ∑ i, resid x ω θ i * relu (dot (θ.u j) (x i)) := by
      unfold R; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hdot i) (resid_pos x hω θ i).le
    change _ ≤ (step η x ω θ).a j
    simp only [step, stepWith]
    have hS : S η x ω θ₀ (k + 1) = S η x ω θ₀ k + R η x ω θ₀ k := by
      unfold S; rw [Finset.sum_range_succ]
    rw [hS]
    nlinarith [mul_le_mul_of_nonneg_left hsum hc]

/-- **Main theorem.**  Let every training input and the probe have nonnegative coordinates with
first (bias) coordinate `1`.  If some neuron starts anchored (`a_j > 0`, `u_j(0) > 0` and the
other two coordinates of `u_j` nonnegative), then for every step size `η > 0` and every width the
probe logit tends to `+∞`. -/
theorem probe_tendsto_atTop (hη : 0 < η) (hω : ∀ i, 0 < ω i) (hn : 0 < n)
    (hx : ∀ i l, 0 ≤ x i l) (hx0 : ∀ i, x i 0 = 1) {z : Fin 3 → ℝ} (hz : ∀ l, 0 ≤ z l)
    (hz0 : z 0 = 1) (ha : 0 < θ₀.a j) (hu0 : 0 < θ₀.u j 0) (hu : ∀ l, 0 ≤ θ₀.u j l) :
    Tendsto (fun k => net (traj η x ω θ₀ k) z) atTop atTop := by
  have hm : 0 < m := Fin.pos j
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hxz : ∀ i, 0 ≤ dot (x i) z := fun i =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hx i l) (hz l)
  -- the other neurons contribute at least their initial values
  set C := ∑ l ∈ Finset.univ.erase j, θ₀.a l * relu (dot (θ₀.u l) z)
  set δ := θ₀.u j 0
  have hc : 0 < η / Real.sqrt m := div_pos hη hsq
  have hlow : ∀ k, (1 / Real.sqrt m) * (C + δ * (θ₀.a j + (η / Real.sqrt m) * δ *
      S η x ω θ₀ k)) ≤ net (traj η x ω θ₀ k) z := by
    intro k
    unfold net
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : C ≤ ∑ l ∈ Finset.univ.erase j, (traj η x ω θ₀ k).a l *
        relu (dot ((traj η x ω θ₀ k).u l) z) :=
      Finset.sum_le_sum fun l _ => neuron_contrib_ge_init hη.le x hω θ₀ hxz l k
    obtain ⟨-, hinv⟩ := anchored_inv x θ₀ j hη.le hω hx ha k
    have huk : ∀ l, 0 ≤ (traj η x ω θ₀ k).u j l := fun l => (hu l).trans (hinv l)
    have hdz : δ ≤ relu (dot ((traj η x ω θ₀ k).u j) z) :=
      ((hinv 0).trans (dot_ge_first hz hz0 _ huk)).trans (le_relu _)
    have haj := anchored_a_ge x θ₀ j hη.le hω hx hx0 ha hu k
    have hS0 : 0 ≤ S η x ω θ₀ k :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => (resid_pos x hω _ i).le
    have hA0 : 0 ≤ θ₀.a j + (η / Real.sqrt m) * δ * S η x ω θ₀ k := by positivity
    have : δ * (θ₀.a j + (η / Real.sqrt m) * δ * S η x ω θ₀ k) ≤
        (traj η x ω θ₀ k).a j * relu (dot ((traj η x ω θ₀ k).u j) z) := by
      rw [mul_comm]
      exact mul_le_mul haj hdz hu0.le (hA0.trans haj)
    linarith
  -- the lower bound is an increasing affine function of the unbounded `S`
  rw [Filter.tendsto_atTop]
  intro b
  have hκ : 0 < (1 / Real.sqrt m) * δ * (η / Real.sqrt m) * δ := by positivity
  obtain ⟨k₀, hk₀⟩ := S_unbounded hη.le x hω hn θ₀
    ((b - (1 / Real.sqrt m) * (C + δ * θ₀.a j)) / ((1 / Real.sqrt m) * δ * (η / Real.sqrt m) * δ))
  rw [Filter.eventually_atTop]
  refine ⟨k₀, fun k hk => ?_⟩
  have hSmono : S η x ω θ₀ k₀ ≤ S η x ω θ₀ k := by
    unfold S
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
      fun t _ _ => Finset.sum_nonneg fun i _ => (resid_pos x hω _ i).le
  rw [div_lt_iff₀ hκ] at hk₀
  refine le_trans ?_ (hlow k)
  nlinarith [hSmono, hκ]

end Anchored

/-! ## The residual is the logistic-loss derivative, and the coin-line instance -/

/-- The logistic loss `ℓ(t) = log(1 + e^{-t})` has derivative `-1/(1 + e^t)`, so
`resid = -ω ℓ'(f)`. The paper identifies `step` with the simultaneous backpropagation update. -/
theorem logistic_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Real.log (1 + Real.exp (-s))) (-(1 / (1 + Real.exp t))) t := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have := ((hasDerivAt_neg t).exp).const_add 1
    simpa using this
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  have := h1.log hpos.ne'
  convert this using 1
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  field_simp
  nlinarith [Real.exp_pos t, Real.exp_pos (-t), he]

/-- Coin-line training inputs `x_p = (1, p, L)`. -/
def coinX (L : ℕ) (p : Fin L) : Fin 3 → ℝ := ![1, (p : ℝ), (L : ℝ)]

/-- The probe `(1, p*, 0)`; MAIS-A8 uses `p* = ⌈L/2⌉`. -/
def coinZ (pstar : ℕ) : Fin 3 → ℝ := ![1, (pstar : ℝ), 0]

/-- **Coin line, zero diversity.**  For every `L ≥ 1`, width `m`, step `η > 0`, probe position
`p*`, and every initialization: the probe logit is nondecreasing in `k`, and if some neuron starts
with all four coordinates `a_j, u_j` positive, it tends to `+∞`.  (The training weights are the
uniform weights `1/L` of the population cloning loss.) -/
theorem coin_line (L : ℕ) (hL : 0 < L) {η : ℝ} (hη : 0 < η) (pstar : ℕ) (θ₀ : Params m) :
    Monotone (fun k => net (traj η (coinX L) (fun _ => 1 / (L : ℝ)) θ₀ k) (coinZ pstar)) ∧
    ∀ j, 0 < θ₀.a j → (∀ l, 0 < θ₀.u j l) →
      Tendsto (fun k => net (traj η (coinX L) (fun _ => 1 / (L : ℝ)) θ₀ k) (coinZ pstar))
        atTop atTop := by
  have hω : ∀ _ : Fin L, (0 : ℝ) < 1 / (L : ℝ) := fun _ => by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hx : ∀ (i : Fin L) (l : Fin 3), 0 ≤ coinX L i l := by
    intro i l; fin_cases l <;> simp [coinX]
  have hz : ∀ l : Fin 3, 0 ≤ coinZ pstar l := by
    intro l; fin_cases l <;> simp [coinZ]
  have hxz : ∀ i, 0 ≤ dot (coinX L i) (coinZ pstar) := fun i =>
    Finset.sum_nonneg fun l _ => mul_nonneg (hx i l) (hz l)
  refine ⟨probe_monotone hη.le _ hω θ₀ hxz, fun j ha hu => ?_⟩
  exact probe_tendsto_atTop (coinX L) θ₀ j hη hω hL hx (fun i => by simp [coinX]) hz
    (by simp [coinZ]) ha (hu 0) (fun l => (hu l).le)

/-! ## The NTK family is a member of the standard family

MAIS-A8's standard family uses `f(v) = ∑_j a_j relu(u_j ⬝ v)` with all weights `N(0, σ²)`.
Rescaling every NTK parameter by `s = m^{-1/4}` (so `s² = m^{-1/2}`) maps the NTK trajectory
with step `η` exactly onto the standard trajectory with `σ = m^{-1/4}` and step `η/√m`. -/

/-- The standard (unnormalized) network. -/
def netStd (θ : Params m) (v : Fin 3 → ℝ) : ℝ := ∑ j, θ.a j * relu (dot (θ.u j) v)

/-- Standard-parameterization residuals. -/
def residStd (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ : Params m) (i : Fin n) : ℝ :=
  ω i / (1 + Real.exp (netStd θ (x i)))

/-- Standard-parameterization trajectory with step `η'`. -/
def trajStd (η' : ℝ) (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ₀ : Params m) : ℕ → Params m
  | 0 => θ₀
  | k + 1 => stepWith η' x (residStd x ω (trajStd η' x ω θ₀ k)) (trajStd η' x ω θ₀ k)

/-- Multiply every parameter by `s`. -/
def scale (s : ℝ) (θ : Params m) : Params m where
  a j := s * θ.a j
  u j l := s * θ.u j l

lemma dot_scale (s : ℝ) (u v : Fin 3 → ℝ) : dot (fun l => s * u l) v = s * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma relu_smul {s : ℝ} (hs : 0 < s) (t : ℝ) : relu (s * t) = s * relu t := by
  unfold relu
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, max_eq_left (mul_nonneg hs.le h)]
  · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs.le h), mul_zero]

lemma drelu_smul {s : ℝ} (hs : 0 < s) (t : ℝ) : drelu (s * t) = drelu t := by
  unfold drelu
  by_cases h : 0 < t
  · rw [if_pos h, if_pos (mul_pos hs h)]
  · rw [if_neg h, if_neg]; intro h'; exact h (pos_of_mul_pos_right h' hs.le)

lemma netStd_scale {s : ℝ} (hs : 0 < s) (θ : Params m) (v : Fin 3 → ℝ) :
    netStd (scale s θ) v = s ^ 2 * netStd θ v := by
  unfold netStd scale
  simp only [dot_scale, relu_smul hs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- One step commutes with rescaling, at the same step size and residuals. -/
lemma scale_stepWith {s : ℝ} (hs : 0 < s) (c : ℝ) (x : Fin n → Fin 3 → ℝ) (r : Fin n → ℝ)
    (θ : Params m) : scale s (stepWith c x r θ) = stepWith c x r (scale s θ) := by
  unfold scale stepWith
  congr 1
  · funext j
    simp only [dot_scale, relu_smul hs, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring
  · funext j l
    simp only [dot_scale, drelu_smul hs, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => by ring

/-- **NTK = standard family with `σ = m^{-1/4}` and step `η/√m`.**  If `s > 0` and
`s² = 1/√m`, then rescaling the NTK trajectory by `s` gives the standard trajectory with step
`η/√m` from the rescaled initialization, and the two networks agree at every input. -/
theorem ntk_eq_std {s : ℝ} (hs : 0 < s) (hs2 : s ^ 2 = 1 / Real.sqrt m) (η : ℝ)
    (x : Fin n → Fin 3 → ℝ) (ω : Fin n → ℝ) (θ₀ : Params m) (k : ℕ) :
    scale s (traj η x ω θ₀ k) = trajStd (η / Real.sqrt m) x ω (scale s θ₀) k ∧
    ∀ v, netStd (scale s (traj η x ω θ₀ k)) v = net (traj η x ω θ₀ k) v := by
  have hnet : ∀ (θ : Params m) v, netStd (scale s θ) v = net θ v := by
    intro θ v; rw [netStd_scale hs, hs2]; rfl
  refine ⟨?_, fun v => hnet _ v⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change scale s (step η x ω (traj η x ω θ₀ k)) = stepWith (η / Real.sqrt m) x
      (residStd x ω (trajStd (η / Real.sqrt m) x ω (scale s θ₀) k))
      (trajStd (η / Real.sqrt m) x ω (scale s θ₀) k)
    rw [← ih]
    unfold step
    rw [scale_stepWith hs]
    congr 1
    funext i
    unfold resid residStd
    rw [hnet]

/-! ## Positive diversity: the coin-minus-player weight follows the readout sign

At `ε > 0` the labels are `y_i = sign(c_i - p_i)` and the signed residuals are
`r_i = y_i ω_i σ(-y_i f(x_i))`, so `r_i (c_i - p_i) ≥ 0` for every training state.  In one
step, the hidden weight `u_{j,c} - u_{j,p}` of every unit then moves in the direction of the
unit's readout sign `a_j`.  (The same structure appears for policy gradient in MAIS-O88.) -/

theorem coin_minus_player_step (c : ℝ) (hc : 0 ≤ c) (x : Fin n → Fin 3 → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i * (x i 2 - x i 1)) (θ : Params m) (j : Fin m) :
    ∃ g ≥ 0, ((stepWith c x r θ).u j 2 - (stepWith c x r θ).u j 1) =
      (θ.u j 2 - θ.u j 1) + θ.a j * g := by
  refine ⟨c * ∑ i, r i * drelu (dot (θ.u j) (x i)) * (x i 2 - x i 1), ?_, ?_⟩
  · exact mul_nonneg hc (Finset.sum_nonneg fun i _ => by
      have := hr i; have := drelu_nonneg (dot (θ.u j) (x i))
      calc (0:ℝ) ≤ drelu (dot (θ.u j) (x i)) * (r i * (x i 2 - x i 1)) := by positivity
        _ = _ := by ring)
  · simp only [stepWith]
    simp only [Finset.mul_sum]
    have h : ∑ i, θ.a j * (c * (r i * drelu (dot (θ.u j) (x i)) * (x i 2 - x i 1))) =
        ∑ i, c * θ.a j * (r i * drelu (dot (θ.u j) (x i)) * x i 2) -
        ∑ i, c * θ.a j * (r i * drelu (dot (θ.u j) (x i)) * x i 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]; ring

end MAIS.O90.NTKProbe

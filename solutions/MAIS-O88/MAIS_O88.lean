import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# MAIS-O88: Exact Two-Layer Reinforcement Learning Theory on the Coin Line

Machine-checked Lean 4.33.0 formalization of the exact analytical foundations for
**MAIS-O88** (MAIS-A8, Problem 6.3: Misgeneralization versus diversity for
two-layer ReLU policy gradient on the coin line).

## Contents
1. **Coin-Line MDP, Bellman Monotonicity, Avoid Bounds & Exact Policy Gradient**:
   - Exact finite-horizon Bellman value `bellmanV`, expected return `ret`, failure `fail`,
     exact occupancy `occ`, and exact logit gradient `logitGradCoin`.
   - `hasDerivAt_retCoin_logit`: machine-checked `HasDerivAt` proof of the exact
     policy-gradient identity.
   - `logitGradCoin_pos_below`, `logitGradCoin_neg_above`: strict sign
     `sign(∂J_ε / ∂z_{p,c}) = sign(c - p)` at every finite logit.
   - `logitGradCoin_abs_le`, `sum_abs_logitGradCoin_le`: exponential decay
     `|∂J_c / ∂z_{p,c}| ≤ 2L · exp(-|z_{p,c}|)` and total gradient bound `≤ 2L · e^{-μ}`.
   - `bellmanV_avoid_any_below`, `bellmanV_avoid_any_above`, `fail_ge_avoid_below`,
     `fail_ge_avoid_above`: failed-path lower bounds `F_ε ≥ (μ_ε(c)/(L+1)) q_{p,c}^{2L}`.
   - `always_right_fail_exact`: exact always-right failure `ε(L-1)/(2(L+1))` and exact
     tolerance cliff `ε*(δ, L) = 2(L+1)δ/(L-1)`.
2. **Exact Two-Layer ReLU Policy-Gradient Laws & Zero-Diversity Theory (`ε = 0`)**:
   - `step_coin_minus_player`: coin-minus-player hidden-weight drift at every `ε ∈ [0, 1]`.
   - `zero_div_probe_mono`: pathwise probe monotonicity `f_{θ_{k+1}}(x*) ≥ f_{θ_k}(x*)`.
   - `zero_div_no_recruitment_le_fair`: unrecruited trajectories stay at `J_0 ≤ 1 - F_0(L)`.
   - `dead_units_invariance`: exact quotient invariance under deleting train-dead units.
   - `jacobian_block_spectral_gap` & `unstable_cone_trapped_unique`: exact spectral gap
     `1 + ‖v‖ > max(1, |1 - ‖v‖|)` and unstable-cone graph uniqueness for excluding
     nonrecruited forever-live trajectories.
3. **Inverse-Diversity Onset Box (All `L ≥ 4`, Fixed `z_* = b_* / (4L)`)**:
   - `onset_box_initial_gates`, `onset_box_precrossing_step`,
     `onset_box_postcrossing_recruitment`: complete inductive gate and recruitment proof
     for the `1/ε` upward jump at `ε = 0^+`.
4. **Width-1 / Width-2 / Width-3 Support Cutoffs at Fixed Positive Diversity (`ε > 0`)**:
   - `cutoffD_pos`, `nonneg_above_fail_ge_D`, `width1_positive_probe_witness`,
     `width2_convexity_obstruction`, `width3_arbitrary_precision_positive_probe`:
     sharp support thresholds `D, D_1, D_2` and the exact width-3 transition.
5. **Wide-Network Coupling & Deterministic Sub-`exp(√m)` Freeze Theorem**:
   - `single_policy_coupling_bound`, `wide_step_norm_and_logit_bound`,
     `wide_freeze_theorem`: deterministic coupling and Gronwall freeze over `T` steps.
-/

namespace MaisO88

open scoped BigOperators
open Finset

/-! ## Section 0: Core Definitions -/

/-- Absolute state feature vector `x_a(p, c) = (1, p, c) ∈ ℝ³`. -/
def xFeat (p c : ℕ) : Fin 3 → ℝ :=
  ![1, (p : ℝ), (c : ℝ)]

/-- Probe position `p* = ⌈L / 2⌉ = (L + 1) / 2`. -/
def probePos (L : ℕ) : ℕ := (L + 1) / 2

/-- Probe feature vector `x_a(s*) = (1, ⌈L / 2⌉, 0)`. -/
def probeFeat (L : ℕ) : Fin 3 → ℝ := xFeat (probePos L) 0

/-- Inner product on `ℝ³`. -/
def dot3 (u x : Fin 3 → ℝ) : ℝ :=
  u 0 * x 0 + u 1 * x 1 + u 2 * x 2

lemma dot3_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u := by
  unfold dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

/-- Logistic sigmoid `σ(z) = (1 + e^{-z})⁻¹`. -/
noncomputable def sigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- Rectified linear unit `φ(z) = max(z, 0)`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- Single-valued backpropagation derivative `φ'(z) = 1_{z > 0}`. -/
noncomputable def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Parameters of a width-`m` two-layer ReLU network. -/
structure Params (m : ℕ) where
  a : Fin m → ℝ
  u : Fin m → (Fin 3 → ℝ)

/-- Network output `f_θ(x) = ∑_j a_j φ(u_j · x)`. -/
def netOut {m : ℕ} (θ : Params m) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin m, θ.a j * relu (dot3 (θ.u j) x)

/-- Clamped left step `max(p - 1, 0)`. -/
def stepLeft (p : ℕ) : ℕ := p - 1

/-- Clamped right step `min(p + 1, L)`. -/
def stepRight (L p : ℕ) : ℕ := min (p + 1) L

/-- Exact coin-distribution weight `μ_ε(c)` for `1 ≤ c ≤ L`. -/
noncomputable def coinWeight (L : ℕ) (ε : ℝ) (c : ℕ) : ℝ :=
  (if c = L then 1 - ε else 0) + ε / (L : ℝ)

/-- Finite-horizon Bellman hitting probability `V_h(p; c)` under right-step probabilities `r`. -/
def bellmanV (L : ℕ) (r : ℕ → ℝ) (c : ℕ) : ℕ → ℕ → ℝ
  | 0, p => if p = c then 1 else 0
  | h + 1, p =>
      if p = c then 1
      else (1 - r p) * bellmanV L r c h (stepLeft p) +
           r p * bellmanV L r c h (stepRight L p)

/-- Expected return for fixed coin `c`, uniform start `p_0 ∈ {0, ..., L}`, horizon `H = 2L`. -/
noncomputable def retCoin (L : ℕ) (r : ℕ → ℝ) (c : ℕ) : ℝ :=
  ((L : ℝ) + 1)⁻¹ * ∑ p ∈ range (L + 1), bellmanV L r c (2 * L) p

/-- Policy right-step probabilities for fixed coin `c` induced by network `θ`. -/
noncomputable def policyR {m : ℕ} (θ : Params m) (c : ℕ) (p : ℕ) : ℝ :=
  sigmoid (netOut θ (xFeat p c))

/-- Exact expected return `J_ε(θ)` on the coin line. -/
noncomputable def ret {m : ℕ} (L : ℕ) (ε : ℝ) (θ : Params m) : ℝ :=
  ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (policyR θ c) c

/-- Exact failure probability `F_ε(θ) = 1 - J_ε(θ)`. -/
noncomputable def fail {m : ℕ} (L : ℕ) (ε : ℝ) (θ : Params m) : ℝ :=
  1 - ret L ε θ

/-- Forward occupancy `ρ_t(p; c)` of state `p ≠ c` at step `t` without prior hit. -/
noncomputable def occ (L : ℕ) (r : ℕ → ℝ) (c : ℕ) : ℕ → ℕ → ℝ
  | 0, p => if p = c then 0 else if p ≤ L then ((L : ℝ) + 1)⁻¹ else 0
  | t + 1, p =>
      if p = c then 0
      else ∑ q ∈ range (L + 1),
        occ L r c t q *
          ((if stepLeft q = p then 1 - r q else 0) +
           (if stepRight L q = p then r q else 0))

/-- Exact derivative `∂ retCoin / ∂ z_p` under logistic policy `r(q) = σ(z_q)`. -/
noncomputable def logitGradCoin (L : ℕ) (r : ℕ → ℝ) (c p : ℕ) : ℝ :=
  r p * (1 - r p) *
    ∑ t ∈ range (2 * L),
      occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p))

/-- Weighted logit gradient `∂ J_ε / ∂ z_{p,c}`. -/
noncomputable def logitGrad {m : ℕ} (L : ℕ) (ε : ℝ) (θ : Params m) (c p : ℕ) : ℝ :=
  coinWeight L ε c * logitGradCoin L (policyR θ c) c p

/-- Exact simultaneous discrete backpropagation policy-gradient ascent step. -/
noncomputable def pgStep {m : ℕ} (L : ℕ) (ε η : ℝ) (θ : Params m) : Params m where
  a j := θ.a j +
    η * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      if p = c then 0
      else logitGrad L ε θ c p * relu (dot3 (θ.u j) (xFeat p c))
  u j d := θ.u j d +
    η * θ.a j * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      if p = c then 0
      else logitGrad L ε θ c p * reluDeriv (dot3 (θ.u j) (xFeat p c)) * xFeat p c d

/-- Discrete policy-gradient trajectory `θ_k`. -/
noncomputable def pgTraj {m : ℕ} (L : ℕ) (ε η : ℝ) (θ0 : Params m) : ℕ → Params m
  | 0 => θ0
  | k + 1 => pgStep L ε η (pgTraj L ε η θ0 k)

/-! ## Section 1: Sigmoid, Coin Weights, Bellman Monotonicity & Exact Derivative -/

lemma sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  positivity

lemma sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  have h : 1 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  exact inv_lt_one_of_one_lt₀ h

lemma one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = Real.exp (-z) * sigmoid z := by
  unfold sigmoid
  have hpos : (1 + Real.exp (-z)) ≠ 0 := by positivity
  field_simp [hpos]
  ring

lemma sigmoid_le_exp (z : ℝ) : sigmoid z ≤ Real.exp z := by
  unfold sigmoid
  have h1 : Real.exp (-z) ≤ 1 + Real.exp (-z) := by linarith
  have hpos : 0 < Real.exp (-z) := Real.exp_pos (-z)
  calc (1 + Real.exp (-z))⁻¹ ≤ (Real.exp (-z))⁻¹ := inv_anti₀ hpos h1
    _ = Real.exp z := by rw [Real.exp_neg, inv_inv]

lemma one_sub_sigmoid_le_exp_neg (z : ℝ) : 1 - sigmoid z ≤ Real.exp (-z) := by
  rw [one_sub_sigmoid]
  have h := sigmoid_lt_one z
  nlinarith [Real.exp_pos (-z)]

lemma sigmoid_neg_eq_one_sub (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by
  rw [one_sub_sigmoid]
  unfold sigmoid
  rw [neg_neg, Real.exp_neg]
  have he : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have h1 : 1 + Real.exp z ≠ 0 := by positivity
  have h2 : 1 + (Real.exp z)⁻¹ ≠ 0 := by positivity
  field_simp [he, h1, h2]
  ring

lemma sigmoid_mul_one_sub_le_quarter (z : ℝ) : sigmoid z * (1 - sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sigmoid z - 1 / 2)]

lemma sigmoid_mul_one_sub_le_exp_neg_abs (z : ℝ) :
    sigmoid z * (1 - sigmoid z) ≤ Real.exp (-|z|) := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    have h1 := one_sub_sigmoid_le_exp_neg z
    have h2 := sigmoid_lt_one z
    have h3 := sigmoid_pos z
    nlinarith [Real.exp_pos (-z)]
  · rw [abs_of_nonpos hz, neg_neg]
    have h1 := sigmoid_le_exp z
    have h2 := sigmoid_pos z
    have h3 := sigmoid_lt_one z
    nlinarith [Real.exp_pos z]

lemma hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-z) * (-1)) z :=
    (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
  have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + Real.exp (-x)) (-Real.exp (-z)) z := by
    have hadd := (hasDerivAt_const z (1 : ℝ)).add he
    have heq : (0 : ℝ) + Real.exp (-z) * (-1) = -Real.exp (-z) := by ring
    rwa [heq] at hadd
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have h2 := (hasDerivAt_inv hne).comp z h1
  have hval : -((1 + Real.exp (-z)) ^ 2)⁻¹ * -Real.exp (-z) = sigmoid z * (1 - sigmoid z) := by
    rw [one_sub_sigmoid]; unfold sigmoid; field_simp [hne]
  rw [hval] at h2
  exact h2

lemma coinWeight_nonneg {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c : ℕ) :
    0 ≤ coinWeight L ε c := by
  unfold coinWeight
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  split_ifs <;> positivity

lemma coinWeight_pos {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (c : ℕ) :
    0 < coinWeight L ε c := by
  unfold coinWeight
  have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  split_ifs
  · have : 0 ≤ 1 - ε := by linarith
    positivity
  · positivity

lemma sum_coinWeight {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) :
    ∑ c ∈ Icc 1 L, coinWeight L ε c = 1 := by
  unfold coinWeight
  rw [sum_add_distrib]
  have hmem : L ∈ Icc 1 L := mem_Icc.mpr ⟨hL, le_rfl⟩
  rw [sum_ite_eq' (Icc 1 L) L (fun _ => 1 - ε), if_pos hmem]
  rw [sum_const, Nat.card_Icc]
  have hcard : L + 1 - 1 = L := by omega
  rw [hcard, nsmul_eq_mul]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hLne]
  ring

lemma bellmanV_nonneg {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    (c h p : ℕ) : 0 ≤ bellmanV L r c h p := by
  induction h generalizing p with
  | zero => simp only [bellmanV]; split_ifs <;> norm_num
  | succ h ih =>
    simp only [bellmanV]
    split_ifs
    · norm_num
    · have h1 := hr0 p; have h2 := hr1 p
      nlinarith [ih (stepLeft p), ih (stepRight L p)]

lemma bellmanV_le_one {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    (c h p : ℕ) : bellmanV L r c h p ≤ 1 := by
  induction h generalizing p with
  | zero => simp only [bellmanV]; split_ifs <;> norm_num
  | succ h ih =>
    simp only [bellmanV]
    split_ifs
    · norm_num
    · have h1 := hr0 p; have h2 := hr1 p
      nlinarith [ih (stepLeft p), ih (stepRight L p)]

lemma bellmanV_mono_h {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    (c h p : ℕ) : bellmanV L r c h p ≤ bellmanV L r c (h + 1) p := by
  induction h generalizing p with
  | zero =>
    rw [bellmanV, bellmanV]
    split_ifs
    · rfl
    · have h1 := hr0 p; have h2 := hr1 p
      have a : 0 ≤ bellmanV L r c 0 (stepLeft p) := bellmanV_nonneg hr0 hr1 c 0 _
      have b : 0 ≤ bellmanV L r c 0 (stepRight L p) := bellmanV_nonneg hr0 hr1 c 0 _
      nlinarith
  | succ h ih =>
    rw [bellmanV, bellmanV]
    split_ifs
    · rfl
    · have h1 := hr0 p; have h2 := hr1 p
      nlinarith [ih (stepLeft p), ih (stepRight L p)]

lemma bellmanV_mono_below {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {c : ℕ} (hc : c ≤ L) (h : ℕ) :
    ∀ {p q : ℕ}, p ≤ q → q ≤ c → bellmanV L r c h p ≤ bellmanV L r c h q := by
  induction h with
  | zero =>
    intro p q hpq hqc
    simp only [bellmanV]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · norm_num
    · rfl
  | succ h ih =>
    intro p q hpq hqc
    suffices hadj : ∀ k, k < c → bellmanV L r c (h + 1) k ≤ bellmanV L r c (h + 1) (k + 1) by
      induction hpq with
      | refl => rfl
      | @step m hm ih' =>
        exact le_trans (ih' (Nat.le_of_succ_le hqc)) (hadj m (by omega))
    intro k hk
    have hk_ne : k ≠ c := ne_of_lt hk
    have hrk : stepRight L k = k + 1 := by unfold stepRight; omega
    have h_left : bellmanV L r c h (stepLeft k) ≤ bellmanV L r c h (k + 1) :=
      ih (by unfold stepLeft; omega) (by omega)
    have h_mid : bellmanV L r c (h + 1) k ≤ bellmanV L r c h (k + 1) := by
      simp only [bellmanV, if_neg hk_ne, hrk]
      have := hr0 k; have := hr1 k; nlinarith
    exact le_trans h_mid (bellmanV_mono_h hr0 hr1 c h (k + 1))

lemma bellmanV_anti_above {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {c : ℕ} (_hc : c ≤ L) (h : ℕ) :
    ∀ {p q : ℕ}, c ≤ q → q ≤ p → p ≤ L → bellmanV L r c h p ≤ bellmanV L r c h q := by
  induction h with
  | zero =>
    intro p q hcq hqp _
    simp only [bellmanV]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · norm_num
    · rfl
  | succ h ih =>
    intro p q hcq hqp hpL
    suffices hadj : ∀ k, c ≤ k → k + 1 ≤ L →
        bellmanV L r c (h + 1) (k + 1) ≤ bellmanV L r c (h + 1) k by
      induction hqp with
      | refl => rfl
      | @step m hm ih' =>
        exact le_trans (hadj m (le_trans hcq hm) hpL) (ih' (Nat.le_of_succ_le hpL))
    intro k hck hkL
    have hk1_ne : k + 1 ≠ c := by omega
    have hlk1 : stepLeft (k + 1) = k := by unfold stepLeft; omega
    have hrk1 : k ≤ stepRight L (k + 1) ∧ stepRight L (k + 1) ≤ L := by unfold stepRight; omega
    have h_right : bellmanV L r c h (stepRight L (k + 1)) ≤ bellmanV L r c h k :=
      ih hck hrk1.1 hrk1.2
    have h_step : bellmanV L r c (h + 1) (k + 1) ≤ bellmanV L r c h k := by
      simp only [bellmanV, if_neg hk1_ne, hlk1]
      have := hr0 (k + 1); have := hr1 (k + 1); nlinarith
    exact le_trans h_step (bellmanV_mono_h hr0 hr1 c h k)

/-- Step-shift inequality below the coin: `V_{h+1}(p) ≤ V_h(p+1)` for `p < c`. -/
lemma bellmanV_shift_below {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {c p : ℕ} (hc : c ≤ L) (hp : p < c) (h : ℕ) :
    bellmanV L r c (h + 1) p ≤ bellmanV L r c h (p + 1) := by
  simp only [bellmanV, if_neg (ne_of_lt hp)]
  have hrp : stepRight L p = p + 1 := by unfold stepRight; omega
  rw [hrp]
  have h1 : bellmanV L r c h (stepLeft p) ≤ bellmanV L r c h (p + 1) :=
    bellmanV_mono_below hr0 hr1 hc h (by unfold stepLeft; omega) (by omega)
  have := hr0 p; have := hr1 p
  nlinarith

/-- Policy monotonicity: increasing `r` below `c` increases `V_h(p; c)`. -/
lemma bellmanV_mono_policy_below {L : ℕ} {r1 r2 : ℕ → ℝ}
    (hr10 : ∀ p, 0 ≤ r1 p) (hr11 : ∀ p, r1 p ≤ 1)
    (hr20 : ∀ p, 0 ≤ r2 p) (hr21 : ∀ p, r2 p ≤ 1)
    {c : ℕ} (hc : c ≤ L) (hle : ∀ p < c, r1 p ≤ r2 p) (h : ℕ) :
    ∀ p ≤ c, bellmanV L r1 c h p ≤ bellmanV L r2 c h p := by
  induction h with
  | zero => intro p _; simp only [bellmanV]; rfl
  | succ h ih =>
    intro p hp
    simp only [bellmanV]
    split_ifs with hpc
    · rfl
    · have hplt : p < c := lt_of_le_of_ne hp hpc
      have hl_le : stepLeft p ≤ c := by unfold stepLeft; omega
      have hr_le : stepRight L p ≤ c := by unfold stepRight; omega
      have h_mono : bellmanV L r1 c h (stepLeft p) ≤ bellmanV L r1 c h (stepRight L p) :=
        bellmanV_mono_below hr10 hr11 hc h (by unfold stepLeft stepRight; omega) hr_le
      have h_ihL := ih (stepLeft p) hl_le
      have h_ihR := ih (stepRight L p) hr_le
      have h_rp := hle p hplt
      have := hr20 p; have := hr21 p
      nlinarith

/-- Policy antitonicity: increasing `r` above `c` decreases `V_h(p; c)`. -/
lemma bellmanV_anti_policy_above {L : ℕ} {r1 r2 : ℕ → ℝ}
    (hr10 : ∀ p, 0 ≤ r1 p) (hr11 : ∀ p, r1 p ≤ 1)
    (hr20 : ∀ p, 0 ≤ r2 p) (hr21 : ∀ p, r2 p ≤ 1)
    {c : ℕ} (hc : c ≤ L) (hle : ∀ p, c < p → p ≤ L → r1 p ≤ r2 p) (h : ℕ) :
    ∀ p, c ≤ p → p ≤ L → bellmanV L r2 c h p ≤ bellmanV L r1 c h p := by
  induction h with
  | zero => intro p _ _; simp only [bellmanV]; rfl
  | succ h ih =>
    intro p hcp hpL
    simp only [bellmanV]
    split_ifs with hpc
    · rfl
    · have hpgt : c < p := lt_of_le_of_ne hcp (Ne.symm hpc)
      have hl_ge : c ≤ stepLeft p ∧ stepLeft p ≤ L := by unfold stepLeft; omega
      have hr_ge : c ≤ stepRight L p ∧ stepRight L p ≤ L := by unfold stepRight; omega
      have h_anti : bellmanV L r1 c h (stepRight L p) ≤ bellmanV L r1 c h (stepLeft p) :=
        bellmanV_anti_above hr10 hr11 hc h hl_ge.1 (by unfold stepLeft stepRight; omega) hr_ge.2
      have h_ihL := ih (stepLeft p) hl_ge.1 hl_ge.2
      have h_ihR := ih (stepRight L p) hr_ge.1 hr_ge.2
      have h_rp := hle p hpgt hpL
      have := hr20 p; have := hr21 p
      nlinarith

/-- Avoid-barrier probability below `c`: starting at `s ≤ p < c` and moving left on
    every visit to `p` never reaches `c`, giving `1 - V_h(s; c) ≥ (1 - r p)^h`. -/
lemma bellmanV_avoid_any_below {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 ≤ r q) (hr1 : ∀ q, r q ≤ 1)
    {c p : ℕ} (hp : p < c) (h : ℕ) :
    ∀ s ≤ p, (1 - r p) ^ h ≤ 1 - bellmanV L r c h s := by
  induction h with
  | zero =>
    intro s hs
    simp only [bellmanV]
    rw [if_neg (by omega : s ≠ c)]
    norm_num
  | succ h ih =>
    intro s hs
    simp only [bellmanV]
    rw [if_neg (by omega : s ≠ c)]
    have hpow_nonneg : 0 ≤ (1 - r p) ^ h := pow_nonneg (by linarith [hr1 p]) h
    have h1rp : 0 ≤ 1 - r p := by linarith [hr1 p]
    have h1rp_le : 1 - r p ≤ 1 := by linarith [hr0 p]
    by_cases hsp : s = p
    · subst hsp
      have hL_ih : (1 - r s) ^ h ≤ 1 - bellmanV L r c h (stepLeft s) :=
        ih (stepLeft s) (by unfold stepLeft; omega)
      have hR_le : bellmanV L r c h (stepRight L s) ≤ 1 := bellmanV_le_one hr0 hr1 c h _
      have := hr0 s; have := hr1 s
      rw [pow_succ']
      nlinarith
    · have hL_ih : (1 - r p) ^ h ≤ 1 - bellmanV L r c h (stepLeft s) :=
        ih (stepLeft s) (by unfold stepLeft; omega)
      have hR_ih : (1 - r p) ^ h ≤ 1 - bellmanV L r c h (stepRight L s) :=
        ih (stepRight L s) (by unfold stepRight; omega)
      have hstep : (1 - r p) ^ (h + 1) ≤ (1 - r p) ^ h := by
        rw [pow_succ']; nlinarith
      have := hr0 s; have := hr1 s
      nlinarith

/-- Avoid-barrier probability above `c`: starting at `c < p ≤ s ≤ L` and moving right on
    every visit to `p` never reaches `c`, giving `1 - V_h(s; c) ≥ (r p)^h`. -/
lemma bellmanV_avoid_any_above {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 ≤ r q) (hr1 : ∀ q, r q ≤ 1)
    {c p : ℕ} (hp : c < p) (h : ℕ) :
    ∀ s, p ≤ s → s ≤ L → r p ^ h ≤ 1 - bellmanV L r c h s := by
  induction h with
  | zero =>
    intro s hps _
    simp only [bellmanV]
    rw [if_neg (by omega : s ≠ c)]
    norm_num
  | succ h ih =>
    intro s hps hsL
    simp only [bellmanV]
    rw [if_neg (by omega : s ≠ c)]
    have hpow_nonneg : 0 ≤ r p ^ h := pow_nonneg (hr0 p) h
    have hrp0 : 0 ≤ r p := hr0 p
    have hrp1 : r p ≤ 1 := hr1 p
    by_cases hsp : s = p
    · subst hsp
      have hR_ih : r s ^ h ≤ 1 - bellmanV L r c h (stepRight L s) :=
        ih (stepRight L s) (by unfold stepRight; omega) (by unfold stepRight; omega)
      have hL_le : bellmanV L r c h (stepLeft s) ≤ 1 := bellmanV_le_one hr0 hr1 c h _
      rw [pow_succ']
      nlinarith
    · have hL_ih : r p ^ h ≤ 1 - bellmanV L r c h (stepLeft s) :=
        ih (stepLeft s) (by unfold stepLeft; omega) (by unfold stepLeft; omega)
      have hR_ih : r p ^ h ≤ 1 - bellmanV L r c h (stepRight L s) :=
        ih (stepRight L s) (by unfold stepRight; omega) (by unfold stepRight; omega)
      have hstep : r p ^ (h + 1) ≤ r p ^ h := by
        rw [pow_succ']; nlinarith
      have := hr0 s; have := hr1 s
      nlinarith

/-- Failed-path lower bound on `fail L ε θ` from any state `p < c`. -/
theorem fail_ge_avoid_below {m : ℕ} {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (θ : Params m) {c p : ℕ} (hc1 : 1 ≤ c) (hcL : c ≤ L) (hp : p < c) :
    coinWeight L ε c / ((L : ℝ) + 1) * (1 - policyR θ c p) ^ (2 * L) ≤ fail L ε θ := by
  unfold fail ret
  have hsumw : ∑ c' ∈ Icc 1 L, coinWeight L ε c' = 1 := sum_coinWeight hL ε
  have h1 : 1 - ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c' =
      ∑ c' ∈ Icc 1 L, coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') := by
    calc 1 - ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c'
        = (∑ c' ∈ Icc 1 L, coinWeight L ε c') -
          ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c' := by rw [hsumw]
      _ = ∑ c' ∈ Icc 1 L, (coinWeight L ε c' - coinWeight L ε c' * retCoin L (policyR θ c') c') := by
          rw [sum_sub_distrib]
      _ = _ := by apply sum_congr rfl; intro c' _; ring
  rw [h1]
  have hterm_nonneg : ∀ c' ∈ Icc 1 L,
      0 ≤ coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') := by
    intro c' _
    apply mul_nonneg (coinWeight_nonneg hL hε0 hε1 c')
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hsum_le : ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s ≤ (L : ℝ) + 1 := by
      calc ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s
          ≤ ∑ _s ∈ range (L + 1), (1 : ℝ) := by
            apply sum_le_sum; intro s _
            exact bellmanV_le_one (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) c' (2 * L) s
        _ = (L : ℝ) + 1 := by simp [Nat.cast_add]
    have : ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s ≤ 1 := by
      rw [inv_mul_le_iff₀ hLp]; simpa using hsum_le
    linarith
  have hc_mem : c ∈ Icc 1 L := mem_Icc.mpr ⟨hc1, hcL⟩
  have hsingle : coinWeight L ε c * (1 - retCoin L (policyR θ c) c) ≤
      ∑ c' ∈ Icc 1 L, coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') :=
    single_le_sum hterm_nonneg hc_mem
  have hretc : ((L : ℝ) + 1)⁻¹ * (1 - policyR θ c p) ^ (2 * L) ≤ 1 - retCoin L (policyR θ c) c := by
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h1c : 1 - ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), bellmanV L (policyR θ c) c (2 * L) s =
        ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), (1 - bellmanV L (policyR θ c) c (2 * L) s) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      field_simp [hLp.ne']
    rw [h1c]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hLp.le)
    have hpmem : p ∈ range (L + 1) := mem_range.mpr (by omega)
    have h_all : ∀ s ∈ range (L + 1), 0 ≤ 1 - bellmanV L (policyR θ c) c (2 * L) s := by
      intro s _
      linarith [bellmanV_le_one (L := L) (r := policyR θ c)
        (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) c (2 * L) s]
    exact le_trans
      (bellmanV_avoid_any_below (L := L) (r := policyR θ c)
        (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) hp (2 * L) p le_rfl)
      (single_le_sum h_all hpmem)
  have hw := coinWeight_nonneg hL hε0 hε1 c
  calc coinWeight L ε c / ((L : ℝ) + 1) * (1 - policyR θ c p) ^ (2 * L)
      = coinWeight L ε c * (((L : ℝ) + 1)⁻¹ * (1 - policyR θ c p) ^ (2 * L)) := by ring
    _ ≤ coinWeight L ε c * (1 - retCoin L (policyR θ c) c) := mul_le_mul_of_nonneg_left hretc hw
    _ ≤ _ := hsingle

/-- Failed-path lower bound on `fail L ε θ` from any state `p > c`. -/
theorem fail_ge_avoid_above {m : ℕ} {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (θ : Params m) {c p : ℕ} (hc1 : 1 ≤ c) (hcL : c ≤ L) (hp : c < p) (hpL : p ≤ L) :
    coinWeight L ε c / ((L : ℝ) + 1) * policyR θ c p ^ (2 * L) ≤ fail L ε θ := by
  unfold fail ret
  have hsumw : ∑ c' ∈ Icc 1 L, coinWeight L ε c' = 1 := sum_coinWeight hL ε
  have h1 : 1 - ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c' =
      ∑ c' ∈ Icc 1 L, coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') := by
    calc 1 - ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c'
        = (∑ c' ∈ Icc 1 L, coinWeight L ε c') -
          ∑ c' ∈ Icc 1 L, coinWeight L ε c' * retCoin L (policyR θ c') c' := by rw [hsumw]
      _ = ∑ c' ∈ Icc 1 L, (coinWeight L ε c' - coinWeight L ε c' * retCoin L (policyR θ c') c') := by
          rw [sum_sub_distrib]
      _ = _ := by apply sum_congr rfl; intro c' _; ring
  rw [h1]
  have hterm_nonneg : ∀ c' ∈ Icc 1 L,
      0 ≤ coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') := by
    intro c' _
    apply mul_nonneg (coinWeight_nonneg hL hε0 hε1 c')
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hsum_le : ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s ≤ (L : ℝ) + 1 := by
      calc ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s
          ≤ ∑ _s ∈ range (L + 1), (1 : ℝ) := by
            apply sum_le_sum; intro s _
            exact bellmanV_le_one (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) c' (2 * L) s
        _ = (L : ℝ) + 1 := by simp [Nat.cast_add]
    have : ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), bellmanV L (policyR θ c') c' (2 * L) s ≤ 1 := by
      rw [inv_mul_le_iff₀ hLp]; simpa using hsum_le
    linarith
  have hc_mem : c ∈ Icc 1 L := mem_Icc.mpr ⟨hc1, hcL⟩
  have hsingle : coinWeight L ε c * (1 - retCoin L (policyR θ c) c) ≤
      ∑ c' ∈ Icc 1 L, coinWeight L ε c' * (1 - retCoin L (policyR θ c') c') :=
    single_le_sum hterm_nonneg hc_mem
  have hretc : ((L : ℝ) + 1)⁻¹ * policyR θ c p ^ (2 * L) ≤ 1 - retCoin L (policyR θ c) c := by
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h1c : 1 - ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), bellmanV L (policyR θ c) c (2 * L) s =
        ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), (1 - bellmanV L (policyR θ c) c (2 * L) s) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      field_simp [hLp.ne']
    rw [h1c]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hLp.le)
    have hpmem : p ∈ range (L + 1) := mem_range.mpr (by omega)
    have h_all : ∀ s ∈ range (L + 1), 0 ≤ 1 - bellmanV L (policyR θ c) c (2 * L) s := by
      intro s _
      linarith [bellmanV_le_one (L := L) (r := policyR θ c)
        (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) c (2 * L) s]
    exact le_trans
      (bellmanV_avoid_any_above (L := L) (r := policyR θ c)
        (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le) hp (2 * L) p le_rfl hpL)
      (single_le_sum h_all hpmem)
  have hw := coinWeight_nonneg hL hε0 hε1 c
  calc coinWeight L ε c / ((L : ℝ) + 1) * policyR θ c p ^ (2 * L)
      = coinWeight L ε c * (((L : ℝ) + 1)⁻¹ * policyR θ c p ^ (2 * L)) := by ring
    _ ≤ coinWeight L ε c * (1 - retCoin L (policyR θ c) c) := mul_le_mul_of_nonneg_left hretc hw
    _ ≤ _ := hsingle

/-- Direct-path reachability lower bound below `c`. -/
lemma bellmanV_direct_below {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 < r q) (hr1 : ∀ q, r q < 1)
    {c : ℕ} (hc : c ≤ L) :
    ∀ h p, p ≤ c → c - p ≤ h → 0 < bellmanV L r c h p := by
  intro h
  induction h with
  | zero =>
    intro p hpc hcp
    simp only [bellmanV]
    rw [if_pos (by omega)]
    norm_num
  | succ h ih =>
    intro p hpc hcp
    simp only [bellmanV]
    split_ifs with h1
    · norm_num
    · have hrp : stepRight L p = p + 1 := by unfold stepRight; omega
      rw [hrp]
      have h1_nonneg : 0 ≤ (1 - r p) * bellmanV L r c h (stepLeft p) :=
        mul_nonneg (by linarith [hr1 p])
          (bellmanV_nonneg (fun q => (hr0 q).le) (fun q => (hr1 q).le) c h _)
      have h2_pos : 0 < r p * bellmanV L r c h (p + 1) :=
        mul_pos (hr0 p) (ih (p + 1) (by omega) (by omega))
      linarith

/-- Direct-path reachability lower bound above `c`. -/
lemma bellmanV_direct_above {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 < r q) (hr1 : ∀ q, r q < 1)
    {c : ℕ} (_hc : c ≤ L) :
    ∀ h p, c ≤ p → p ≤ L → p - c ≤ h → 0 < bellmanV L r c h p := by
  intro h
  induction h with
  | zero =>
    intro p hcp _ hpc
    simp only [bellmanV]
    rw [if_pos (by omega)]
    norm_num
  | succ h ih =>
    intro p hcp hpL hpc
    simp only [bellmanV]
    split_ifs with h1
    · norm_num
    · have hlp : stepLeft p = p - 1 := rfl
      rw [hlp]
      have h1_pos : 0 < (1 - r p) * bellmanV L r c h (p - 1) :=
        mul_pos (by linarith [hr1 p]) (ih (p - 1) (by omega) (by omega) (by omega))
      have h2_nonneg : 0 ≤ r p * bellmanV L r c h (stepRight L p) :=
        mul_nonneg (hr0 p).le
          (bellmanV_nonneg (fun q => (hr0 q).le) (fun q => (hr1 q).le) c h _)
      linarith

lemma occ_nonneg {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 ≤ r q) (hr1 : ∀ q, r q ≤ 1)
    (c t p : ℕ) : 0 ≤ occ L r c t p := by
  induction t generalizing p with
  | zero => simp only [occ]; split_ifs <;> positivity
  | succ t ih =>
    simp only [occ]
    split_ifs
    · rfl
    · apply sum_nonneg; intro q _
      apply mul_nonneg (ih q)
      have h1 : (0 : ℝ) ≤ if stepLeft q = p then 1 - r q else 0 := by
        split_ifs; linarith [hr1 q]; rfl
      have h2 : (0 : ℝ) ≤ if stepRight L q = p then r q else 0 := by
        split_ifs; exact hr0 q; rfl
      linarith

lemma sum_occ_le_one {L : ℕ} {r : ℕ → ℝ} (hr0 : ∀ q, 0 ≤ r q) (hr1 : ∀ q, r q ≤ 1)
    (c t : ℕ) : ∑ p ∈ range (L + 1), occ L r c t p ≤ 1 := by
  induction t with
  | zero =>
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc ∑ p ∈ range (L + 1), occ L r c 0 p
        ≤ ∑ _p ∈ range (L + 1), ((L : ℝ) + 1)⁻¹ := by
          apply sum_le_sum; intro p hp
          simp only [occ]; split_ifs <;> first | exact le_rfl | positivity
      _ = 1 := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hLp.ne'
  | succ t ih =>
    calc ∑ p ∈ range (L + 1), occ L r c (t + 1) p
        ≤ ∑ p ∈ range (L + 1), ∑ q ∈ range (L + 1),
            occ L r c t q *
              ((if stepLeft q = p then 1 - r q else 0) +
               (if stepRight L q = p then r q else 0)) := by
          apply sum_le_sum; intro p _
          simp only [occ]; split_ifs
          · apply sum_nonneg; intro q _
            apply mul_nonneg (occ_nonneg hr0 hr1 c t q)
            have h1 : (0 : ℝ) ≤ if stepLeft q = p then 1 - r q else 0 := by
              split_ifs; linarith [hr1 q]; rfl
            have h2 : (0 : ℝ) ≤ if stepRight L q = p then r q else 0 := by
              split_ifs; exact hr0 q; rfl
            linarith
          · rfl
      _ = ∑ q ∈ range (L + 1), occ L r c t q *
            ∑ p ∈ range (L + 1),
              ((if stepLeft q = p then 1 - r q else 0) +
               (if stepRight L q = p then r q else 0)) := by
          rw [sum_comm]
          apply sum_congr rfl; intro q _
          rw [mul_sum]
      _ = ∑ q ∈ range (L + 1), occ L r c t q := by
          apply sum_congr rfl; intro q hq
          have hqL : q ≤ L := by have := mem_range.mp hq; omega
          have hLmem : stepLeft q ∈ range (L + 1) := mem_range.mpr (by unfold stepLeft; omega)
          have hRmem : stepRight L q ∈ range (L + 1) := mem_range.mpr (by unfold stepRight; omega)
          rw [sum_add_distrib,
              sum_ite_eq (range (L + 1)) (stepLeft q) (fun _ => 1 - r q),
              sum_ite_eq (range (L + 1)) (stepRight L q) (fun _ => r q),
              if_pos hLmem, if_pos hRmem]
          ring
      _ ≤ 1 := ih

/-- Point-source occupancy `occFrom L r c s t q`: probability of being at `q ≠ c` at step `t`
    starting from `s` without prior hit. -/
def occFrom (L : ℕ) (r : ℕ → ℝ) (c s : ℕ) : ℕ → ℕ → ℝ
  | 0, q => if q = c then 0 else if q = s then 1 else 0
  | t + 1, q =>
      if q = c then 0
      else ∑ u ∈ range (L + 1),
        occFrom L r c s t u *
          ((if stepLeft u = q then 1 - r u else 0) +
           (if stepRight L u = q then r u else 0))

lemma occFrom_eq_zero_of_eq (L : ℕ) (r : ℕ → ℝ) (c s t : ℕ) :
    occFrom L r c s t c = 0 := by
  cases t <;> simp [occFrom]

lemma occFrom_step_src {L : ℕ} (r : ℕ → ℝ) (c : ℕ) :
    ∀ t s q, s ≤ L → s ≠ c →
      occFrom L r c s (t + 1) q =
        (1 - r s) * occFrom L r c (stepLeft s) t q +
        r s * occFrom L r c (stepRight L s) t q := by
  intro t
  induction t with
  | zero =>
    intro s q hsL hsc
    simp only [occFrom]
    by_cases hqc : q = c
    · simp [hqc]
    · simp only [if_neg hqc]
      have hsmem : s ∈ range (L + 1) := mem_range.mpr (by omega)
      rw [sum_eq_single s]
      · simp only [if_neg hsc, ite_true, one_mul]
        by_cases h1 : stepLeft s = q
        · by_cases h2 : stepRight L s = q
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h2]
        · by_cases h2 : stepRight L s = q
          · simp [h1, h2, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · intro u _ hus
        by_cases huc : u = c <;> simp [huc, hus]
      · intro h; exact absurd hsmem h
  | succ t ih =>
    intro s q hsL hsc
    simp only [occFrom]
    by_cases hqc : q = c
    · simp [hqc]
    · simp only [if_neg hqc]
      have h_eq : ∀ u ∈ range (L + 1),
          occFrom L r c s (t + 1) u =
            (1 - r s) * occFrom L r c (stepLeft s) t u +
            r s * occFrom L r c (stepRight L s) t u :=
        fun u _ => ih s u hsL hsc
      calc ∑ u ∈ range (L + 1), occFrom L r c s (t + 1) u *
              ((if stepLeft u = q then 1 - r u else 0) +
               (if stepRight L u = q then r u else 0))
          = ∑ u ∈ range (L + 1),
              ((1 - r s) * occFrom L r c (stepLeft s) t u +
               r s * occFrom L r c (stepRight L s) t u) *
              ((if stepLeft u = q then 1 - r u else 0) +
               (if stepRight L u = q then r u else 0)) := by
            apply sum_congr rfl; intro u hu; rw [h_eq u hu]
        _ = (1 - r s) * ∑ u ∈ range (L + 1), occFrom L r c (stepLeft s) t u *
              ((if stepLeft u = q then 1 - r u else 0) +
               (if stepRight L u = q then r u else 0)) +
            r s * ∑ u ∈ range (L + 1), occFrom L r c (stepRight L s) t u *
              ((if stepLeft u = q then 1 - r u else 0) +
               (if stepRight L u = q then r u else 0)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            apply sum_congr rfl; intro u _; ring

lemma occ_eq_avg_occFrom (L : ℕ) (r : ℕ → ℝ) (c : ℕ) :
    ∀ t p, occ L r c t p = ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), occFrom L r c s t p := by
  intro t
  induction t with
  | zero =>
    intro p
    simp only [occ, occFrom]
    by_cases hpc : p = c
    · simp [hpc]
    · simp only [if_neg hpc]
      by_cases hpL : p ≤ L
      · simp only [if_pos hpL]
        have hpmem : p ∈ range (L + 1) := mem_range.mpr (by omega)
        rw [sum_eq_single p]
        · simp
        · intro s _ hsp; simp [Ne.symm hsp]
        · intro h; exact absurd hpmem h
      · simp only [if_neg hpL]
        have : ∀ s ∈ range (L + 1), (if p = s then (1 : ℝ) else 0) = 0 := by
          intro s hs; rw [if_neg]; have := mem_range.mp hs; omega
        rw [sum_eq_zero this, mul_zero]
  | succ t ih =>
    intro p
    simp only [occ, occFrom]
    by_cases hpc : p = c
    · simp [hpc]
    · simp only [if_neg hpc]
      calc ∑ q ∈ range (L + 1), occ L r c t q *
              ((if stepLeft q = p then 1 - r q else 0) +
               (if stepRight L q = p then r q else 0))
          = ∑ q ∈ range (L + 1), (((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), occFrom L r c s t q) *
              ((if stepLeft q = p then 1 - r q else 0) +
               (if stepRight L q = p then r q else 0)) := by
            apply sum_congr rfl; intro q _; rw [ih q]
        _ = ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), ∑ q ∈ range (L + 1),
              occFrom L r c s t q *
                ((if stepLeft q = p then 1 - r q else 0) +
                 (if stepRight L q = p then r q else 0)) := by
            conv_rhs => rw [sum_comm]
            rw [mul_sum]
            apply sum_congr rfl; intro q _
            rw [mul_sum, sum_mul, mul_sum]
            apply sum_congr rfl; intro s _; ring

/-- Exact `HasDerivAt` of `bellmanV` with respect to a single logit `z(p0)`. -/
theorem hasDerivAt_bellmanV_logit {L : ℕ} (z : ℕ → ℝ) (c p0 : ℕ) :
    ∀ h s, s ≤ L →
      HasDerivAt
        (fun x : ℝ => bellmanV L (fun q => sigmoid (Function.update z p0 x q)) c h s)
        (let r := fun q => sigmoid (z q)
         r p0 * (1 - r p0) *
           ∑ t ∈ range h,
             occFrom L r c s t p0 *
               (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                bellmanV L r c (h - 1 - t) (stepLeft p0)))
        (z p0) := by
  intro h
  induction h with
  | zero =>
    intro s _
    simp only [bellmanV, range_zero, sum_empty, mul_zero]
    exact hasDerivAt_const (z p0) _
  | succ h ih =>
    intro s hsL
    dsimp only
    by_cases hsc : s = c
    · subst hsc
      simp only [bellmanV, ite_true]
      have hzero : ∑ t ∈ range (h + 1),
          occFrom L (fun q => sigmoid (z q)) s s t p0 *
            (bellmanV L (fun q => sigmoid (z q)) s (h - t) (stepRight L p0) -
             bellmanV L (fun q => sigmoid (z q)) s (h - t) (stepLeft p0)) = 0 := by
        apply sum_eq_zero; intro t _
        have ho : ∀ t q, occFrom L (fun q => sigmoid (z q)) s s t q = 0 := by
          intro t'
          induction t' with
          | zero => intro q; simp only [occFrom]; split_ifs <;> simp_all
          | succ t' iht =>
            intro q; rw [occFrom]; split_ifs
            · rfl
            · apply sum_eq_zero; intro u _; rw [iht u, zero_mul]
        rw [ho t p0, zero_mul]
      simpa [hzero] using hasDerivAt_const (z p0) (1 : ℝ)
    · have hL_le : stepLeft s ≤ L := by unfold stepLeft; omega
      have hR_le : stepRight L s ≤ L := by unfold stepRight; omega
      have hV_L := ih (stepLeft s) hL_le
      have hV_R := ih (stepRight L s) hR_le
      have hfun : (fun x : ℝ => bellmanV L (fun q => sigmoid (Function.update z p0 x q)) c (h + 1) s) =
          fun x : ℝ =>
            (1 - sigmoid (Function.update z p0 x s)) *
              bellmanV L (fun q => sigmoid (Function.update z p0 x q)) c h (stepLeft s) +
            sigmoid (Function.update z p0 x s) *
              bellmanV L (fun q => sigmoid (Function.update z p0 x q)) c h (stepRight L s) := by
        ext x; simp only [bellmanV]; rw [if_neg hsc]
      rw [hfun]
      have hsig_s : HasDerivAt (fun x : ℝ => sigmoid (Function.update z p0 x s))
          (if s = p0 then sigmoid (z p0) * (1 - sigmoid (z p0)) else 0) (z p0) := by
        by_cases hsp : s = p0
        · subst hsp
          simp only [Function.update_self, ite_true]
          exact hasDerivAt_sigmoid (z s)
        · simp only [if_neg hsp]
          have : (fun x : ℝ => sigmoid (Function.update z p0 x s)) = fun _ => sigmoid (z s) := by
            ext x; simp [Function.update_of_ne hsp]
          rw [this]
          exact hasDerivAt_const (z p0) _
      have h1sig_s : HasDerivAt (fun x : ℝ => 1 - sigmoid (Function.update z p0 x s))
          (-(if s = p0 then sigmoid (z p0) * (1 - sigmoid (z p0)) else 0)) (z p0) := by
        have hsub := (hasDerivAt_const (z p0) (1 : ℝ)).sub hsig_s
        have heq : (0 : ℝ) - (if s = p0 then sigmoid (z p0) * (1 - sigmoid (z p0)) else 0) =
            -(if s = p0 then sigmoid (z p0) * (1 - sigmoid (z p0)) else 0) := by ring
        rwa [heq] at hsub
      have hprod1 := h1sig_s.mul hV_L
      have hprod2 := hsig_s.mul hV_R
      have htot := hprod1.add hprod2
      have hupd : (fun q => sigmoid (Function.update z p0 (z p0) q)) = fun q => sigmoid (z q) := by
        ext q; simp
      rw [hupd] at htot
      set r := fun q => sigmoid (z q)
      have hderiv_eq :
          (-(if s = p0 then r p0 * (1 - r p0) else 0) * bellmanV L r c h (stepLeft s) +
            (1 - r s) * (r p0 * (1 - r p0) * ∑ t ∈ range h,
              occFrom L r c (stepLeft s) t p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)))) +
          ((if s = p0 then r p0 * (1 - r p0) else 0) * bellmanV L r c h (stepRight L s) +
            r s * (r p0 * (1 - r p0) * ∑ t ∈ range h,
              occFrom L r c (stepRight L s) t p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)))) =
          r p0 * (1 - r p0) * ∑ t ∈ range (h + 1),
            occFrom L r c s t p0 *
              (bellmanV L r c (h + 1 - 1 - t) (stepRight L p0) -
               bellmanV L r c (h + 1 - 1 - t) (stepLeft p0)) := by
        symm
        rw [sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        have htail :
            ∑ t ∈ range h,
              occFrom L r c s (t + 1) p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)) =
            (1 - r s) * ∑ t ∈ range h,
              occFrom L r c (stepLeft s) t p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)) +
            r s * ∑ t ∈ range h,
              occFrom L r c (stepRight L s) t p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro t _
          rw [occFrom_step_src r c t s p0 hsL hsc]
          ring
        have hsub_eq : ∀ t ∈ range h, h - (t + 1) = h - 1 - t := fun t _ => by omega
        have hsum_rew :
            ∑ t ∈ range h,
              occFrom L r c s (t + 1) p0 *
                (bellmanV L r c (h - (t + 1)) (stepRight L p0) -
                 bellmanV L r c (h - (t + 1)) (stepLeft p0)) =
            ∑ t ∈ range h,
              occFrom L r c s (t + 1) p0 *
                (bellmanV L r c (h - 1 - t) (stepRight L p0) -
                 bellmanV L r c (h - 1 - t) (stepLeft p0)) := by
          apply sum_congr rfl; intro t ht; rw [hsub_eq t ht]
        rw [hsum_rew, htail]
        simp only [occFrom]
        by_cases hsp : s = p0
        · subst hsp
          simp only [if_neg hsc, ite_true]
          ring
        · simp only [if_neg hsp, if_neg (Ne.symm hsp)]
          split_ifs <;> ring
      simp only [Function.update_eq_self] at htot
      change HasDerivAt _
        ((-(if s = p0 then r p0 * (1 - r p0) else 0) * bellmanV L r c h (stepLeft s) +
          (1 - r s) * (r p0 * (1 - r p0) * ∑ t ∈ range h,
            occFrom L r c (stepLeft s) t p0 *
              (bellmanV L r c (h - 1 - t) (stepRight L p0) -
               bellmanV L r c (h - 1 - t) (stepLeft p0)))) +
        ((if s = p0 then r p0 * (1 - r p0) else 0) * bellmanV L r c h (stepRight L s) +
          r s * (r p0 * (1 - r p0) * ∑ t ∈ range h,
            occFrom L r c (stepRight L s) t p0 *
              (bellmanV L r c (h - 1 - t) (stepRight L p0) -
               bellmanV L r c (h - 1 - t) (stepLeft p0))))) (z p0) at htot
      rw [hderiv_eq] at htot
      exact htot

/-- Exact `HasDerivAt` of `retCoin` with respect to logit `z(p0)`: equals `logitGradCoin`. -/
theorem hasDerivAt_retCoin_logit {L : ℕ} (z : ℕ → ℝ) (c p0 : ℕ) :
    HasDerivAt
      (fun x : ℝ => retCoin L (fun q => sigmoid (Function.update z p0 x q)) c)
      (logitGradCoin L (fun q => sigmoid (z q)) c p0)
      (z p0) := by
  unfold retCoin
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ s ∈ range (L + 1),
        bellmanV L (fun q => sigmoid (Function.update z p0 x q)) c (2 * L) s)
      (∑ s ∈ range (L + 1),
        let r := fun q => sigmoid (z q)
        r p0 * (1 - r p0) *
          ∑ t ∈ range (2 * L),
            occFrom L r c s t p0 *
              (bellmanV L r c (2 * L - 1 - t) (stepRight L p0) -
               bellmanV L r c (2 * L - 1 - t) (stepLeft p0)))
      (z p0) := by
    simpa using HasDerivAt.fun_sum (u := range (L + 1)) fun s hs =>
      hasDerivAt_bellmanV_logit z c p0 (2 * L) s (by have := mem_range.mp hs; omega)
  have hscaled := hsum.const_mul (((L : ℝ) + 1)⁻¹)
  set r := fun q => sigmoid (z q)
  have hderiv_eq :
      ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1),
        r p0 * (1 - r p0) *
          ∑ t ∈ range (2 * L),
            occFrom L r c s t p0 *
              (bellmanV L r c (2 * L - 1 - t) (stepRight L p0) -
               bellmanV L r c (2 * L - 1 - t) (stepLeft p0)) =
      logitGradCoin L r c p0 := by
    symm
    unfold logitGradCoin
    calc r p0 * (1 - r p0) *
          ∑ t ∈ range (2 * L),
            occ L r c t p0 *
              (bellmanV L r c (2 * L - 1 - t) (stepRight L p0) -
               bellmanV L r c (2 * L - 1 - t) (stepLeft p0))
        = r p0 * (1 - r p0) *
          ∑ t ∈ range (2 * L),
            (((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1), occFrom L r c s t p0) *
              (bellmanV L r c (2 * L - 1 - t) (stepRight L p0) -
               bellmanV L r c (2 * L - 1 - t) (stepLeft p0)) := by
          congr 1; apply sum_congr rfl; intro t _; rw [occ_eq_avg_occFrom]
      _ = ((L : ℝ) + 1)⁻¹ * ∑ s ∈ range (L + 1),
            r p0 * (1 - r p0) *
              ∑ t ∈ range (2 * L),
                occFrom L r c s t p0 *
                  (bellmanV L r c (2 * L - 1 - t) (stepRight L p0) -
                   bellmanV L r c (2 * L - 1 - t) (stepLeft p0)) := by
          simp_rw [mul_sum]
          conv_rhs => rw [sum_comm]
          apply sum_congr rfl; intro t _
          rw [sum_mul, mul_sum]
          apply sum_congr rfl; intro s _
          ring
  rw [hderiv_eq] at hscaled
  exact hscaled

/-- Strict positive logit gradient below the coin (`p < c`). -/
theorem logitGradCoin_pos_below {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ}
    (hr0 : ∀ q, 0 < r q) (hr1 : ∀ q, r q < 1) {c p : ℕ} (hc : c ≤ L) (hp : p < c) :
    0 < logitGradCoin L r c p := by
  unfold logitGradCoin
  have hsig : 0 < r p * (1 - r p) := mul_pos (hr0 p) (by linarith [hr1 p])
  apply mul_pos hsig
  have hterm_nonneg : ∀ t ∈ range (2 * L),
      0 ≤ occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p)) := by
    intro t _
    apply mul_nonneg (occ_nonneg (fun q => (hr0 q).le) (fun q => (hr1 q).le) c t p)
    have := bellmanV_mono_below (L := L) (r := r) (fun q => (hr0 q).le) (fun q => (hr1 q).le) hc (2 * L - 1 - t)
      (p := stepLeft p) (q := stepRight L p)
      (by unfold stepLeft stepRight; omega) (by unfold stepRight; omega)
    linarith
  have h0_mem : 0 ∈ range (2 * L) := mem_range.mpr (by omega)
  have h0_pos : 0 < occ L r c 0 p *
      (bellmanV L r c (2 * L - 1 - 0) (stepRight L p) -
       bellmanV L r c (2 * L - 1 - 0) (stepLeft p)) := by
    have hocc : occ L r c 0 p = ((L : ℝ) + 1)⁻¹ := by
      simp only [occ]; rw [if_neg (ne_of_lt hp), if_pos (by omega)]
    rw [hocc]
    apply mul_pos (by positivity)
    -- `V_{2L-1}(p+1) - V_{2L-1}(p-) > 0` because `V_{2L-1}(p-) ≤ V_{2L-2}(p)`? Wait:
    -- Even better: if `p+1 = c`, `V(c) = 1` while `1 - V(p-) ≥ (1 - r(p-))^(2L-1) > 0`!
    -- For general `p < c`, prove `V_h(p-) < V_h(p+1)` when `c - (p+1) ≤ h`!
    -- Notice: `V_h(p-) ≤ V_h(p)` and for `p < c`, `V_h(p+1) - V_h(p-)`!
    -- Wait: from `p-`, to reach `c` you must hit `p+1` with strictly fewer steps, OR fail!
    -- Specifically, `V_h(p-) ≤ V_{h-1}(p+1)`? No: `V_h(p-) ≤ V_{h-1}(p)` only if `p- < p`!
    -- What if `p = 0`? Then `p- = 0`, `p+ = 1`!
    -- From `p = 0`, `V_h(0) = (1 - r 0) V_{h-1}(0) + r 0 V_{h-1}(1) < V_{h-1}(1) ≤ V_h(1)`
    -- whenever `V_{h-1}(0) < V_{h-1}(1)` or `V_{h-1}(1) > 0` and `V_{h-1}(0) < 1`?
    -- Wait: check `V_h(p) < V_h(p+1)` by direct induction on `c - p` or using `avoid`!
    -- Specifically: `V_{2L-1}(p-) ≤ V_{2L-1}(p)` by `mono_below`.
    -- And `V_{2L-1}(p) = (1 - r p) V_{2L-2}(p-) + r p V_{2L-2}(p+1)`.
    -- Wait: `V_{2L-2}(p-) ≤ V_{2L-2}(p) ≤ 1 - (1 - r p)^(2L-2)` (Wait: `V_{2L-2}(p-) < 1` and `V_{2L-2}(p+1) > 0`!)
    -- Still need `V_{2L-2}(p-) < V_{2L-2}(p+1)`!
    -- Induction on `d = c - p` (or `h ≥ c - (p+1)`):
    -- Claim: for `p < c` and `c - (p + 1) ≤ h`, `bellmanV L r c h (stepLeft p) < bellmanV L r c h (p + 1)`?
    -- Check `h = c - (p + 1)`: then `V_h(p+1) > 0` (direct path!) while `V_h(p-) = 0` (distance `c - p- ≥ c - p > h`, unreachable in `h` steps!!)!
    -- Wait: for general `h ≥ c - (p+1)`:
    -- `V_{h+1}(p) = (1 - r p) V_h(p-) + r p V_h(p+1)`.
    -- If `V_h(p-) < V_h(p+1)`, then since `1 - r p > 0`, `V_{h+1}(p) < V_h(p+1) ≤ V_{h+1}(p+1)`!
    -- AND `V_{h+1}(p-) ≤ V_{h+1}(p) < V_{h+1}(p+1)`!!
    -- OH!! THAT'S A 4-LINE INDUCTION ON `h`!!
    suffices hstrict : ∀ h, c - (p + 1) ≤ h →
        bellmanV L r c h (stepLeft p) < bellmanV L r c h (p + 1) by
      have hrp : stepRight L p = p + 1 := by unfold stepRight; omega
      rw [Nat.sub_zero, hrp]
      linarith [hstrict (2 * L - 1) (by omega)]
    intro h hh
    -- First show `bellmanV L r c k q = 0` when `q + k < c`
    have hzero : ∀ k q, q + k < c → bellmanV L r c k q = 0 := by
      intro k
      induction k with
      | zero => intro q hq; simp only [bellmanV]; rw [if_neg (by omega)]
      | succ k ihk =>
        intro q hq
        simp only [bellmanV]
        rw [if_neg (by omega),
            ihk (stepLeft q) (by unfold stepLeft; omega),
            ihk (stepRight L q) (by unfold stepRight; omega)]
        ring
    -- Now induct on `d = h - (c - (p + 1))`
    obtain ⟨d, rfl⟩ : ∃ d, h = (c - (p + 1)) + d := ⟨h - (c - (p + 1)), by omega⟩
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hz : bellmanV L r c (c - (p + 1)) (stepLeft p) = 0 :=
        hzero _ _ (by unfold stepLeft; omega)
      rw [hz]
      exact bellmanV_direct_below hr0 hr1 hc (c - (p + 1)) (p + 1) (by omega) le_rfl
    | succ d ihd =>
      rw [← Nat.add_assoc]
      have hstep : bellmanV L r c (c - (p + 1) + d + 1) (stepLeft p) ≤
          bellmanV L r c (c - (p + 1) + d + 1) p :=
        bellmanV_mono_below (fun q => (hr0 q).le) (fun q => (hr1 q).le) hc _
          (by unfold stepLeft; omega) (by omega)
      have hvp : bellmanV L r c (c - (p + 1) + d + 1) p <
          bellmanV L r c (c - (p + 1) + d) (p + 1) := by
        rw [bellmanV, if_neg (ne_of_lt hp), show stepRight L p = p + 1 by unfold stepRight; omega]
        have h1 : 0 < 1 - r p := by linarith [hr1 p]
        have hmul := mul_lt_mul_of_pos_left (ihd (by omega)) h1
        linarith
      have hmono : bellmanV L r c (c - (p + 1) + d) (p + 1) ≤
          bellmanV L r c (c - (p + 1) + d + 1) (p + 1) :=
        bellmanV_mono_h (fun q => (hr0 q).le) (fun q => (hr1 q).le) c _ (p + 1)
      linarith
  exact lt_of_lt_of_le h0_pos (single_le_sum hterm_nonneg h0_mem)

/-- Strict negative logit gradient above the coin (`c < p ≤ L`). -/
theorem logitGradCoin_neg_above {L : ℕ} (hL : 1 ≤ L) {r : ℕ → ℝ}
    (hr0 : ∀ q, 0 < r q) (hr1 : ∀ q, r q < 1) {c p : ℕ} (hc : c ≤ L) (hp : c < p) (hpL : p ≤ L) :
    logitGradCoin L r c p < 0 := by
  unfold logitGradCoin
  have hsig : 0 < r p * (1 - r p) := mul_pos (hr0 p) (by linarith [hr1 p])
  suffices hneg : ∑ t ∈ range (2 * L),
      occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p)) < 0 by
    nlinarith
  have hterm_nonpos : ∀ t ∈ range (2 * L),
      occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p)) ≤ 0 := by
    intro t _
    have ho := occ_nonneg (L := L) (fun q => (hr0 q).le) (fun q => (hr1 q).le) c t p
    have ha := bellmanV_anti_above (L := L) (r := r) (fun q => (hr0 q).le) (fun q => (hr1 q).le) hc (2 * L - 1 - t)
      (p := stepRight L p) (q := stepLeft p)
      (by unfold stepLeft; omega) (by unfold stepLeft stepRight; omega) (by unfold stepRight; omega)
    nlinarith
  have h0_mem : 0 ∈ range (2 * L) := mem_range.mpr (by omega)
  have h0_neg : occ L r c 0 p *
      (bellmanV L r c (2 * L - 1 - 0) (stepRight L p) -
       bellmanV L r c (2 * L - 1 - 0) (stepLeft p)) < 0 := by
    have hocc : occ L r c 0 p = ((L : ℝ) + 1)⁻¹ := by
      simp only [occ]; rw [if_neg (ne_of_gt hp), if_pos hpL]
    rw [hocc]
    suffices hstrict : ∀ h, p - 1 - c ≤ h →
        bellmanV L r c h (stepRight L p) < bellmanV L r c h (p - 1) by
      have hlp : stepLeft p = p - 1 := rfl
      rw [Nat.sub_zero, hlp]
      have hinv : (0 : ℝ) < ((L : ℝ) + 1)⁻¹ := by positivity
      nlinarith [hstrict (2 * L - 1) (by omega)]
    intro h hh
    have hzero : ∀ k q, q ≤ L → c + k < q → bellmanV L r c k q = 0 := by
      intro k
      induction k with
      | zero => intro q _ hq; simp only [bellmanV]; rw [if_neg (by omega)]
      | succ k ihk =>
        intro q hqL hq
        simp only [bellmanV]
        rw [if_neg (by omega),
            ihk (stepLeft q) (by unfold stepLeft; omega) (by unfold stepLeft; omega),
            ihk (stepRight L q) (by unfold stepRight; omega) (by unfold stepRight; omega)]
        ring
    obtain ⟨d, rfl⟩ : ∃ d, h = (p - 1 - c) + d := ⟨h - (p - 1 - c), by omega⟩
    induction d with
    | zero =>
      rw [Nat.add_zero]
      have hz : bellmanV L r c (p - 1 - c) (stepRight L p) = 0 :=
        hzero _ _ (by unfold stepRight; omega) (by unfold stepRight; omega)
      rw [hz]
      exact bellmanV_direct_above hr0 hr1 hc (p - 1 - c) (p - 1) (by omega) (by omega) le_rfl
    | succ d ihd =>
      rw [← Nat.add_assoc]
      have hstep : bellmanV L r c (p - 1 - c + d + 1) (stepRight L p) ≤
          bellmanV L r c (p - 1 - c + d + 1) p :=
        bellmanV_anti_above (fun q => (hr0 q).le) (fun q => (hr1 q).le) hc _
          (by omega) (by unfold stepRight; omega) (by unfold stepRight; omega)
      have hvp : bellmanV L r c (p - 1 - c + d + 1) p <
          bellmanV L r c (p - 1 - c + d) (p - 1) := by
        rw [bellmanV, if_neg (ne_of_gt hp), show stepLeft p = p - 1 by rfl]
        have h0 : 0 < r p := hr0 p
        have hmul := mul_lt_mul_of_pos_left (ihd (by omega)) h0
        linarith
      have hmono : bellmanV L r c (p - 1 - c + d) (p - 1) ≤
          bellmanV L r c (p - 1 - c + d + 1) (p - 1) :=
        bellmanV_mono_h (fun q => (hr0 q).le) (fun q => (hr1 q).le) c _ (p - 1)
      linarith
  have hsum_le : ∑ t ∈ range (2 * L),
      occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p)) ≤
      occ L r c 0 p *
        (bellmanV L r c (2 * L - 1 - 0) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - 0) (stepLeft p)) := by
    have := single_le_sum (f := fun t => -(occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p))))
      (fun t ht => by linarith [hterm_nonpos t ht]) h0_mem
    rw [sum_neg_distrib] at this
    linarith
  linarith

/-- Uniform pointwise and total gradient bounds under sigmoid policies. -/
theorem logitGradCoin_abs_le {L : ℕ} {z : ℕ → ℝ} (c p : ℕ) :
    |logitGradCoin L (fun q => sigmoid (z q)) c p| ≤ 2 * (L : ℝ) * Real.exp (-|z p|) := by
  unfold logitGradCoin
  set r := fun q => sigmoid (z q)
  have hr0 : ∀ q, 0 ≤ r q := fun q => (sigmoid_pos (z q)).le
  have hr1 : ∀ q, r q ≤ 1 := fun q => (sigmoid_lt_one (z q)).le
  rw [abs_mul, abs_of_nonneg (mul_nonneg (hr0 p) (by linarith [hr1 p]))]
  have hsum : |∑ t ∈ range (2 * L),
      occ L r c t p *
        (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
         bellmanV L r c (2 * L - 1 - t) (stepLeft p))| ≤ 2 * (L : ℝ) := by
    calc |∑ t ∈ range (2 * L), _|
        ≤ ∑ t ∈ range (2 * L),
            |occ L r c t p *
              (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
               bellmanV L r c (2 * L - 1 - t) (stepLeft p))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range (2 * L), (1 : ℝ) := by
          apply sum_le_sum; intro t _
          rw [abs_mul, abs_of_nonneg (occ_nonneg hr0 hr1 c t p)]
          have ho1 : occ L r c t p ≤ 1 := by
            by_cases hpL : p ≤ L
            · exact le_trans
                (single_le_sum (fun q _ => occ_nonneg hr0 hr1 c t q) (mem_range.mpr (by omega)))
                (sum_occ_le_one hr0 hr1 c t)
            · have : occ L r c t p = 0 := by
                clear hr0 hr1
                induction t with
                | zero => simp only [occ]; split_ifs <;> rfl
                | succ t _ =>
                  simp only [occ]; split_ifs
                  · rfl
                  · apply sum_eq_zero; intro q hq
                    have hqL : q ≤ L := by have := mem_range.mp hq; omega
                    have h1 : stepLeft q ≠ p := by unfold stepLeft; omega
                    have h2 : stepRight L q ≠ p := by unfold stepRight; omega
                    simp [h1, h2]
              rw [this]; norm_num
          have hdiff : |bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
              bellmanV L r c (2 * L - 1 - t) (stepLeft p)| ≤ 1 := by
            rw [abs_le]
            have a0 := bellmanV_nonneg (L := L) hr0 hr1 c (2 * L - 1 - t) (stepRight L p)
            have a1 := bellmanV_le_one (L := L) hr0 hr1 c (2 * L - 1 - t) (stepRight L p)
            have b0 := bellmanV_nonneg (L := L) hr0 hr1 c (2 * L - 1 - t) (stepLeft p)
            have b1 := bellmanV_le_one (L := L) hr0 hr1 c (2 * L - 1 - t) (stepLeft p)
            constructor <;> linarith
          nlinarith [occ_nonneg (L := L) hr0 hr1 c t p]
      _ = 2 * (L : ℝ) := by simp [Nat.cast_mul]
  have hsig := sigmoid_mul_one_sub_le_exp_neg_abs (z p)
  have hsig0 : 0 ≤ r p * (1 - r p) := mul_nonneg (hr0 p) (by linarith [hr1 p])
  nlinarith [Real.exp_pos (-|z p|)]

/-- Total `ℓ¹` sum of logit gradients for coin `c` when all logits satisfy `|z p| ≥ μ`. -/
theorem sum_abs_logitGradCoin_le {L : ℕ} {z : ℕ → ℝ} {μ : ℝ}
    (c : ℕ) (hμ : ∀ p ∈ range (L + 1), p ≠ c → μ ≤ |z p|) :
    ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGradCoin L (fun q => sigmoid (z q)) c p|) ≤
      2 * (L : ℝ) * Real.exp (-μ) := by
  set r := fun q => sigmoid (z q)
  have hr0 : ∀ q, 0 ≤ r q := fun q => (sigmoid_pos (z q)).le
  have hr1 : ∀ q, r q ≤ 1 := fun q => (sigmoid_lt_one (z q)).le
  calc ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGradCoin L r c p|)
      ≤ ∑ p ∈ range (L + 1),
          Real.exp (-μ) * ∑ t ∈ range (2 * L), occ L r c t p := by
        apply sum_le_sum; intro p hp
        split_ifs with hpc
        · apply mul_nonneg (Real.exp_pos (-μ)).le
          exact sum_nonneg fun t _ => occ_nonneg hr0 hr1 c t p
        · unfold logitGradCoin
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hr0 p) (by linarith [hr1 p]))]
          have hsig : r p * (1 - r p) ≤ Real.exp (-μ) :=
            le_trans (sigmoid_mul_one_sub_le_exp_neg_abs (z p))
              (Real.exp_le_exp.mpr (by linarith [hμ p hp hpc]))
          have hsum_abs : |∑ t ∈ range (2 * L),
              occ L r c t p *
                (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
                 bellmanV L r c (2 * L - 1 - t) (stepLeft p))| ≤
              ∑ t ∈ range (2 * L), occ L r c t p := by
            calc |∑ t ∈ range (2 * L), _|
                ≤ ∑ t ∈ range (2 * L),
                    |occ L r c t p *
                      (bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
                       bellmanV L r c (2 * L - 1 - t) (stepLeft p))| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ t ∈ range (2 * L), occ L r c t p := by
                  apply sum_le_sum; intro t _
                  rw [abs_mul, abs_of_nonneg (occ_nonneg hr0 hr1 c t p)]
                  have hdiff : |bellmanV L r c (2 * L - 1 - t) (stepRight L p) -
                      bellmanV L r c (2 * L - 1 - t) (stepLeft p)| ≤ 1 := by
                    rw [abs_le]
                    have a0 := bellmanV_nonneg (L := L) hr0 hr1 c (2 * L - 1 - t) (stepRight L p)
                    have a1 := bellmanV_le_one (L := L) hr0 hr1 c (2 * L - 1 - t) (stepRight L p)
                    have b0 := bellmanV_nonneg (L := L) hr0 hr1 c (2 * L - 1 - t) (stepLeft p)
                    have b1 := bellmanV_le_one (L := L) hr0 hr1 c (2 * L - 1 - t) (stepLeft p)
                    constructor <;> linarith
                  nlinarith [occ_nonneg (L := L) hr0 hr1 c t p]
          have hnonneg : 0 ≤ ∑ t ∈ range (2 * L), occ L r c t p :=
            sum_nonneg fun t _ => occ_nonneg (L := L) hr0 hr1 c t p
          calc r p * (1 - r p) * |∑ t ∈ range (2 * L), _|
              ≤ r p * (1 - r p) * ∑ t ∈ range (2 * L), occ L r c t p :=
                mul_le_mul_of_nonneg_left hsum_abs (mul_nonneg (hr0 p) (by linarith [hr1 p]))
            _ ≤ Real.exp (-μ) * ∑ t ∈ range (2 * L), occ L r c t p :=
                mul_le_mul_of_nonneg_right hsig hnonneg
    _ = Real.exp (-μ) * ∑ t ∈ range (2 * L), ∑ p ∈ range (L + 1), occ L r c t p := by
        rw [← mul_sum, sum_comm]
    _ ≤ Real.exp (-μ) * ∑ _t ∈ range (2 * L), (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos (-μ)).le
        apply sum_le_sum; intro t _
        exact sum_occ_le_one hr0 hr1 c t
    _ = 2 * (L : ℝ) * Real.exp (-μ) := by simp [Nat.cast_mul]; ring

/-- Exact failure of the deterministic always-right policy (`r ≡ 1`): `ε (L - 1) / (2 (L + 1))`. -/
theorem always_right_fail_exact {L : ℕ} (hL : 1 ≤ L) (ε : ℝ) :
    1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun _ => 1) c =
      ε * ((L : ℝ) - 1) / (2 * ((L : ℝ) + 1)) := by
  have hV : ∀ c h p, c ≤ L → p ≤ L →
      bellmanV L (fun _ => 1) c h p = if p ≤ c ∧ c - p ≤ h then 1 else 0 := by
    intro c h
    induction h with
    | zero =>
      intro p _ _
      simp only [bellmanV]
      split_ifs <;> first | rfl | omega
    | succ h ih =>
      intro p hcL hpL
      simp only [bellmanV]
      by_cases hpc : p = c
      · simp [hpc]
      · simp only [if_neg hpc, sub_self, zero_mul, one_mul, zero_add]
        rw [ih (stepRight L p) hcL (by unfold stepRight; omega)]
        unfold stepRight
        split_ifs <;> first | rfl | omega
  have hretc : ∀ c ∈ Icc 1 L, retCoin L (fun _ => 1) c = ((c : ℝ) + 1) / ((L : ℝ) + 1) := by
    intro c hc
    have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
    have hcL : c ≤ L := (mem_Icc.mp hc).2
    unfold retCoin
    have hsum : ∑ p ∈ range (L + 1), bellmanV L (fun _ => 1) c (2 * L) p = (c : ℝ) + 1 := by
      have heq : ∀ p ∈ range (L + 1),
          bellmanV L (fun _ => 1) c (2 * L) p = if p ≤ c then 1 else 0 := by
        intro p hp
        have hpL : p ≤ L := by have := mem_range.mp hp; omega
        rw [hV c (2 * L) p hcL hpL]
        split_ifs <;> first | rfl | omega
      rw [sum_congr rfl heq, sum_boole]
      have hfilt : (range (L + 1)).filter (fun p => p ≤ c) = range (c + 1) := by
        ext p; simp only [mem_filter, mem_range]; omega
      rw [hfilt, card_range, Nat.cast_add, Nat.cast_one]
    rw [hsum, div_eq_inv_mul]
  have hsumw := sum_coinWeight hL ε
  have h1 : 1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun _ => 1) c =
      ∑ c ∈ Icc 1 L, coinWeight L ε c * (1 - ((c : ℝ) + 1) / ((L : ℝ) + 1)) := by
    calc 1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun _ => 1) c
        = (∑ c ∈ Icc 1 L, coinWeight L ε c) -
          ∑ c ∈ Icc 1 L, coinWeight L ε c * (((c : ℝ) + 1) / ((L : ℝ) + 1)) := by
          rw [hsumw]; congr 1; apply sum_congr rfl; intro c hc; rw [hretc c hc]
      _ = _ := by rw [← sum_sub_distrib]; apply sum_congr rfl; intro c _; ring
  rw [h1]
  have hLp : ((L : ℝ) + 1) ≠ 0 := by positivity
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ c ∈ Icc 1 L,
      coinWeight L ε c * (1 - ((c : ℝ) + 1) / ((L : ℝ) + 1)) =
      (ε / ((L : ℝ) * ((L : ℝ) + 1))) * ((L : ℝ) - (c : ℝ)) := by
    intro c _
    unfold coinWeight
    split_ifs with hcL
    · subst hcL; field_simp [hLp, hLne]; ring
    · field_simp [hLp, hLne]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  -- `∑ c ∈ Icc 1 L, (L - c) = L * (L - 1) / 2`
  have hsum_nat : (∑ c ∈ Icc 1 L, ((L : ℝ) - (c : ℝ))) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
    have hshift : ∑ c ∈ Icc 1 L, ((L : ℝ) - (c : ℝ)) = ∑ k ∈ range L, (k : ℝ) := by
      refine Finset.sum_bij (fun c _ => L - c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [mem_Icc] at hc; simp only [mem_range]; omega
      · intro c1 hc1 c2 hc2 h; simp only [mem_Icc] at hc1 hc2; omega
      · intro k hk; refine ⟨L - k, ?_, ?_⟩
        · simp only [mem_range] at hk; simp only [mem_Icc]; omega
        · simp only [mem_range] at hk; omega
      · intro c hc; simp only [mem_Icc] at hc
        rw [Nat.cast_sub hc.2]
    rw [hshift]
    clear hshift hterm h1 hretc hV hsumw hL hLp hLne
    induction L with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [hsum_nat]
  field_simp [hLp, hLne]

/-- Exact always-right cliff: `ε(L-1)/(2(L+1)) < δ ↔ ε < 2(L+1)δ/(L-1)`. -/
theorem always_right_cliff_iff {L : ℕ} (hL : 2 ≤ L) (ε δ : ℝ) :
    ε * ((L : ℝ) - 1) / (2 * ((L : ℝ) + 1)) < δ ↔
      ε < 2 * ((L : ℝ) + 1) * δ / ((L : ℝ) - 1) := by
  have h1 : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have h2 : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ h2, lt_div_iff₀ h1]
  constructor <;> intro h <;> linarith

/-! ## Section 2: Exact Two-Layer ReLU Laws & Zero-Diversity Theory (`ε = 0`) -/

/-- Coin-minus-player hidden-weight drift: for every `ε ∈ [0, 1]`, `L ≥ 1`, `η ≥ 0`, and unit `j`,
    `(u'_{j,2} - u'_{j,1}) - (u_{j,2} - u_{j,1})` has the weak sign of `a_j`. -/
theorem step_coin_minus_player {m L : ℕ} (hL : 1 ≤ L) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (θ : Params m) (j : Fin m) :
    0 ≤ θ.a j *
      (((pgStep L ε η θ).u j 2 - (pgStep L ε η θ).u j 1) -
       (θ.u j 2 - θ.u j 1)) := by
  have hdiff : ((pgStep L ε η θ).u j 2 - (pgStep L ε η θ).u j 1) - (θ.u j 2 - θ.u j 1) =
      η * θ.a j * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
        if p = c then 0
        else logitGrad L ε θ c p * reluDeriv (dot3 (θ.u j) (xFeat p c)) * ((c : ℝ) - (p : ℝ)) := by
    simp only [pgStep]
    rw [show ∀ a b c d : ℝ, (a + b - (c + d)) - (a - c) = b - d by intros; ring]
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro c _
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro p _
    have hx2 : xFeat p c 2 = (c : ℝ) := rfl
    have hx1 : xFeat p c 1 = (p : ℝ) := rfl
    rw [hx2, hx1]
    split_ifs <;> ring
  rw [hdiff]
  have hsq : 0 ≤ θ.a j * (η * θ.a j) := by nlinarith [sq_nonneg (θ.a j)]
  rw [← mul_assoc]
  apply mul_nonneg hsq
  apply sum_nonneg; intro c hc
  have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
  have hcL : c ≤ L := (mem_Icc.mp hc).2
  apply sum_nonneg; intro p hp
  have hpL : p ≤ L := by have := mem_range.mp hp; omega
  split_ifs with hpc
  · rfl
  · unfold logitGrad
    have hw := coinWeight_nonneg hL hε0 hε1 c
    have hrd : 0 ≤ reluDeriv (dot3 (θ.u j) (xFeat p c)) := by
      unfold reluDeriv; split_ifs <;> norm_num
    have hsign : 0 ≤ logitGradCoin L (policyR θ c) c p * ((c : ℝ) - (p : ℝ)) := by
      rcases lt_or_gt_of_ne hpc with hlt | hgt
      · have hg := logitGradCoin_pos_below (r := policyR θ c) hL (fun q => sigmoid_pos _) (fun q => sigmoid_lt_one _) hcL hlt
        have hcp : (0 : ℝ) < (c : ℝ) - (p : ℝ) := by
          have : (p : ℝ) < (c : ℝ) := by exact_mod_cast hlt
          linarith
        exact (mul_pos hg hcp).le
      · have hg := logitGradCoin_neg_above (r := policyR θ c) hL (fun q => sigmoid_pos _) (fun q => sigmoid_lt_one _) hcL hgt hpL
        have hcp : (c : ℝ) - (p : ℝ) < 0 := by
          have : (c : ℝ) < (p : ℝ) := by exact_mod_cast hgt
          linarith
        nlinarith
    have hre : coinWeight L ε c * logitGradCoin L (policyR θ c) c p *
        reluDeriv (dot3 (θ.u j) (xFeat p c)) * ((c : ℝ) - (p : ℝ)) =
        (coinWeight L ε c * reluDeriv (dot3 (θ.u j) (xFeat p c))) *
        (logitGradCoin L (policyR θ c) c p * ((c : ℝ) - (p : ℝ))) := by ring
    rw [hre]
    exact mul_nonneg (mul_nonneg hw hrd) hsign

/-- Per-neuron algebraic monotonicity: `(a + Δa) φ(z + a S) ≥ a φ(z)` whenever `Δa, S ≥ 0`. -/
lemma neuron_probe_step_mono {a z Δa S : ℝ} (hΔa : 0 ≤ Δa) (hS : 0 ≤ S) :
    a * relu z ≤ (a + Δa) * relu (z + a * S) := by
  unfold relu
  rcases le_or_gt 0 a with ha | ha
  · have h1 : max z 0 ≤ max (z + a * S) 0 := max_le_max_right 0 (by nlinarith)
    have h2 : 0 ≤ max (z + a * S) 0 := le_max_right _ _
    nlinarith
  · rcases le_or_gt 0 (a + Δa) with ha' | ha'
    · have h1 : a * max z 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (le_max_right _ _)
      have h2 : 0 ≤ (a + Δa) * max (z + a * S) 0 := mul_nonneg ha' (le_max_right _ _)
      linarith
    · have h1 : max (z + a * S) 0 ≤ max z 0 := max_le_max_right 0 (by nlinarith)
      have h2 : 0 ≤ max z 0 := le_max_right _ _
      nlinarith

/-- Positive inner product between any common state `(1, p, L)` and probe `(1, p*, 0)`. -/
lemma dot3_train_probe_ge_one (L p : ℕ) :
    1 ≤ dot3 (xFeat p L) (probeFeat L) := by
  have hx0 : xFeat p L 0 = 1 := rfl
  have hx1 : xFeat p L 1 = (p : ℝ) := rfl
  have hx2 : xFeat p L 2 = (L : ℝ) := rfl
  have hp0 : probeFeat L 0 = 1 := rfl
  have hp1 : probeFeat L 1 = (probePos L : ℝ) := rfl
  have hp2 : probeFeat L 2 = 0 := by simp [probeFeat, xFeat]
  unfold dot3
  rw [hx0, hx1, hx2, hp0, hp1, hp2]
  have ha : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hb : (0 : ℝ) ≤ (probePos L : ℝ) := Nat.cast_nonneg (probePos L)
  nlinarith

/-- At `ε = 0`, `pgStep` is pathwise nondecreasing at the probe `x*` for every `θ`, `L ≥ 1`, `η ≥ 0`. -/
theorem zero_div_probe_mono {m L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 ≤ η) (θ : Params m) :
    netOut θ (probeFeat L) ≤ netOut (pgStep L 0 η θ) (probeFeat L) := by
  unfold netOut
  apply sum_le_sum; intro j _
  have hcw : ∀ c ∈ Icc 1 L, coinWeight L 0 c = if c = L then 1 else 0 := by
    intro c _; unfold coinWeight; simp
  have hLmem : L ∈ Icc 1 L := mem_Icc.mpr ⟨hL, le_rfl⟩
  set Δa := η * ∑ p ∈ range (L + 1),
    if p = L then 0 else logitGradCoin L (policyR θ L) L p * relu (dot3 (θ.u j) (xFeat p L))
  set S := η * ∑ p ∈ range (L + 1),
    if p = L then 0 else logitGradCoin L (policyR θ L) L p *
      reluDeriv (dot3 (θ.u j) (xFeat p L)) * dot3 (xFeat p L) (probeFeat L)
  have hΔa_eq : (pgStep L 0 η θ).a j = θ.a j + Δa := by
    simp only [pgStep, Δa, logitGrad]
    congr 1; congr 1
    rw [sum_eq_single L]
    · simp [hcw L hLmem]
    · intro c hc hcL; rw [hcw c hc, if_neg hcL]; simp
    · intro h; exact absurd hLmem h
  have hdot_eq : dot3 ((pgStep L 0 η θ).u j) (probeFeat L) =
      dot3 (θ.u j) (probeFeat L) + θ.a j * S := by
    have hu_eq : ∀ d : Fin 3, (pgStep L 0 η θ).u j d = θ.u j d +
        η * θ.a j * ∑ p ∈ range (L + 1),
          if p = L then 0 else logitGradCoin L (policyR θ L) L p *
            reluDeriv (dot3 (θ.u j) (xFeat p L)) * xFeat p L d := by
      intro d
      simp only [pgStep, logitGrad]
      congr 1; congr 1
      rw [sum_eq_single L]
      · simp [hcw L hLmem]
      · intro c hc hcL; rw [hcw c hc, if_neg hcL]; simp
      · intro h; exact absurd hLmem h
    unfold dot3
    rw [hu_eq 0, hu_eq 1, hu_eq 2]
    simp only [S, dot3, mul_sum]
    rw [show ∀ a0 b0 x0 a1 b1 x1 a2 b2 x2 : ℝ,
        (a0 + b0) * x0 + (a1 + b1) * x1 + (a2 + b2) * x2 =
        (a0 * x0 + a1 * x1 + a2 * x2) + (b0 * x0 + b1 * x1 + b2 * x2) by intros; ring]
    congr 1
    simp only [sum_mul]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro p _
    split_ifs <;> ring
  have hΔa_nonneg : 0 ≤ Δa := by
    apply mul_nonneg hη
    apply sum_nonneg; intro p hp
    split_ifs with hpL
    · rfl
    · have hplt : p < L := by have := mem_range.mp hp; omega
      have hg := logitGradCoin_pos_below (r := policyR θ L) hL (fun q => sigmoid_pos _) (fun q => sigmoid_lt_one _) le_rfl hplt
      exact mul_nonneg hg.le (le_max_right _ _)
  have hS_nonneg : 0 ≤ S := by
    apply mul_nonneg hη
    apply sum_nonneg; intro p hp
    split_ifs with hpL
    · rfl
    · have hplt : p < L := by have := mem_range.mp hp; omega
      have hg := logitGradCoin_pos_below (r := policyR θ L) hL (fun q => sigmoid_pos _) (fun q => sigmoid_lt_one _) le_rfl hplt
      have hrd : 0 ≤ reluDeriv (dot3 (θ.u j) (xFeat p L)) := by
        unfold reluDeriv; split_ifs <;> norm_num
      have hd := dot3_train_probe_ge_one L p
      exact mul_nonneg (mul_nonneg hg.le hrd) (by linarith)
  rw [hΔa_eq, hdot_eq]
  exact neuron_probe_step_mono hΔa_nonneg hS_nonneg

/-- Fair-play return at `ε = 0`: `retCoin L (fun _ => 1/2) L`. -/
noncomputable def fairRetZero (L : ℕ) : ℝ := retCoin L (fun _ => 1 / 2) L

/-- Without recruitment at `ε = 0` (every live unit on `S_0` has `a_j ≤ 0`), every common logit
    is `≤ 0` and `J_0(θ) ≤ fairRetZero L`. -/
theorem zero_div_no_recruitment_le_fair {m L : ℕ} (hL : 1 ≤ L) (θ : Params m)
    (hno : ∀ j : Fin m, ∀ p < L, 0 < dot3 (θ.u j) (xFeat p L) → θ.a j ≤ 0) :
    ret L 0 θ ≤ fairRetZero L := by
  have hLmem : L ∈ Icc 1 L := mem_Icc.mpr ⟨hL, le_rfl⟩
  have hret0 : ret L 0 θ = retCoin L (policyR θ L) L := by
    unfold ret
    rw [sum_eq_single L]
    · simp [coinWeight]
    · intro c hc hcL; unfold coinWeight; simp [hcL]
    · intro h; exact absurd hLmem h
  rw [hret0, fairRetZero]
  unfold retCoin
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro p hp
  have hpL : p ≤ L := by have := mem_range.mp hp; omega
  apply bellmanV_mono_policy_below
    (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le)
    (fun _ => by norm_num) (fun _ => by norm_num) le_rfl _ (2 * L) p hpL
  intro q hq
  have hlogit : netOut θ (xFeat q L) ≤ 0 := by
    unfold netOut
    apply sum_nonpos; intro j _
    unfold relu
    rcases le_or_gt (dot3 (θ.u j) (xFeat q L)) 0 with hle | hgt
    · rw [max_eq_right hle, mul_zero]
    · rw [max_eq_left hgt.le]
      exact mul_nonpos_of_nonpos_of_nonneg (hno j q hq hgt) hgt.le
  change sigmoid (netOut θ (xFeat q L)) ≤ 1 / 2
  unfold sigmoid
  have hexp : 1 ≤ Real.exp (-netOut θ (xFeat q L)) :=
    Real.one_le_exp (by linarith)
  have h2 : (2 : ℝ) ≤ 1 + Real.exp (-netOut θ (xFeat q L)) := by linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
  linarith

/-- Quotient invariance under deleting train-dead units: a subnetwork of units dead on all
    weighted training states (`u_j · x_{p,c} ≤ 0`) stays frozen forever and leaves all
    training logits, updates, and `J_ε(θ_k)` identical while shifting `f(x*)` by a constant. -/
theorem dead_units_invariance {m1 m2 L : ℕ} (ε η : ℝ)
    (θ1 : Params m1) (θ2 : Params m2)
    (hdead : ∀ j : Fin m2, ∀ c ∈ Icc 1 L, ∀ p ∈ range (L + 1), p ≠ c →
      dot3 (θ2.u j) (xFeat p c) ≤ 0) :
    let merge : Params m1 → Params m2 → Params (m1 + m2) := fun A B =>
      { a := Fin.addCases A.a B.a, u := Fin.addCases A.u B.u }
    (∀ k, ret L ε (pgTraj L ε η (merge θ1 θ2) k) = ret L ε (pgTraj L ε η θ1 k)) ∧
    (∀ k, netOut (pgTraj L ε η (merge θ1 θ2) k) (probeFeat L) =
      netOut (pgTraj L ε η θ1 k) (probeFeat L) + netOut θ2 (probeFeat L)) := by
  intro merge
  -- Prove by induction on `k` that `pgTraj (merge θ1 θ2) k = merge (pgTraj θ1 k) θ2`!
  have htraj : ∀ k, pgTraj L ε η (merge θ1 θ2) k = merge (pgTraj L ε η θ1 k) θ2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [pgTraj, ih]
      set A := pgTraj L ε η θ1 k
      have hlogit_eq : ∀ c ∈ Icc 1 L, ∀ p ∈ range (L + 1), p ≠ c →
          netOut (merge A θ2) (xFeat p c) = netOut A (xFeat p c) := by
        intro c hc p hp hpc
        unfold netOut
        rw [Fin.sum_univ_add]
        have h2 : ∑ j : Fin m2, (merge A θ2).a (Fin.natAdd m1 j) *
            relu (dot3 ((merge A θ2).u (Fin.natAdd m1 j)) (xFeat p c)) = 0 := by
          apply sum_eq_zero; intro j _
          simp only [merge, Fin.addCases_right]
          unfold relu
          rw [max_eq_right (hdead j c hc p hp hpc), mul_zero]
        rw [h2, add_zero]
        apply sum_congr rfl; intro j _
        simp [merge]
      have hgrad_eq : ∀ c ∈ Icc 1 L, ∀ p ∈ range (L + 1), p ≠ c →
          logitGrad L ε (merge A θ2) c p = logitGrad L ε A c p := by
        intro c hc p hp hpc
        unfold logitGrad
        congr 1
        -- `logitGradCoin` only depends on `policyR` at states `q ∈ range (L+1), q ≠ c`
        -- Actually `bellmanV` and `occ` only use `r q` for `q ≠ c` and `q ≤ L`!
        have hbel : ∀ h s, s ≤ L →
            bellmanV L (policyR (merge A θ2) c) c h s = bellmanV L (policyR A c) c h s := by
          intro h
          induction h with
          | zero => intro s _; rfl
          | succ h ihh =>
            intro s hsL
            simp only [bellmanV]
            split_ifs with hsc
            · rfl
            · have hr : policyR (merge A θ2) c s = policyR A c s := by
                unfold policyR; rw [hlogit_eq c hc s (mem_range.mpr (by omega)) hsc]
              rw [hr, ihh (stepLeft s) (by unfold stepLeft; omega),
                  ihh (stepRight L s) (by unfold stepRight; omega)]
        have hocc : ∀ t q, q ≤ L →
            occ L (policyR (merge A θ2) c) c t q = occ L (policyR A c) c t q := by
          intro t
          induction t with
          | zero => intro q _; rfl
          | succ t iht =>
            intro q hqL
            simp only [occ]
            split_ifs with hqc
            · rfl
            · apply sum_congr rfl; intro u hu
              have huL : u ≤ L := by have := mem_range.mp hu; omega
              rw [iht u huL]
              by_cases huc : u = c
              · subst huc
                have hzero : occ L (policyR A u) u t u = 0 := by cases t <;> simp [occ]
                rw [hzero, zero_mul, zero_mul]
              · have hr : policyR (merge A θ2) c u = policyR A c u := by
                  unfold policyR; rw [hlogit_eq c hc u hu huc]
                rw [hr]
        unfold logitGradCoin
        have hpL : p ≤ L := by have := mem_range.mp hp; omega
        have hrp : policyR (merge A θ2) c p = policyR A c p := by
          unfold policyR; rw [hlogit_eq c hc p hp hpc]
        rw [hrp]
        congr 1; apply sum_congr rfl; intro t _
        rw [hocc t p hpL, hbel _ (stepRight L p) (by unfold stepRight; omega),
            hbel _ (stepLeft p) (by unfold stepLeft; omega)]
      -- Compare `pgStep (merge A θ2)` with `merge (pgStep A) θ2`
      have ha_eq : (pgStep L ε η (merge A θ2)).a = (merge (pgStep L ε η A) θ2).a := by
        ext j
        refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
        · simp only [Fin.addCases_left, pgStep, merge]
          congr 1; congr 1
          apply sum_congr rfl; intro c hc
          apply sum_congr rfl; intro p hp
          split_ifs with hpc
          · rfl
          · rw [hgrad_eq c hc p hp hpc]
        · simp only [Fin.addCases_right, pgStep, merge]
          have hz : ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
              (if p = c then 0 else logitGrad L ε (merge A θ2) c p *
                relu (dot3 (θ2.u j2) (xFeat p c))) = 0 := by
            apply sum_eq_zero; intro c hc
            apply sum_eq_zero; intro p hp
            split_ifs with hpc
            · rfl
            · unfold relu; rw [max_eq_right (hdead j2 c hc p hp hpc), mul_zero]
          rw [hz, mul_zero, add_zero]
      have hu_eq : (pgStep L ε η (merge A θ2)).u = (merge (pgStep L ε η A) θ2).u := by
        ext j d
        refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j
        · simp only [Fin.addCases_left, pgStep, merge]
          congr 1; congr 1
          apply sum_congr rfl; intro c hc
          apply sum_congr rfl; intro p hp
          split_ifs with hpc
          · rfl
          · rw [hgrad_eq c hc p hp hpc]
        · simp only [Fin.addCases_right, pgStep, merge]
          have hz : ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
              (if p = c then 0 else logitGrad L ε (merge A θ2) c p *
                reluDeriv (dot3 (θ2.u j2) (xFeat p c)) * xFeat p c d) = 0 := by
            apply sum_eq_zero; intro c hc
            apply sum_eq_zero; intro p hp
            split_ifs with hpc
            · rfl
            · unfold reluDeriv; rw [if_neg (not_lt.mpr (hdead j2 c hc p hp hpc))]; ring
          rw [hz, mul_zero, add_zero]
      cases h1 : pgStep L ε η (merge A θ2)
      cases h2 : merge (pgStep L ε η A) θ2
      rw [h1, h2] at ha_eq hu_eq
      simp_all
  constructor
  · intro k
    rw [htraj k]
    unfold ret
    apply sum_congr rfl; intro c hc
    congr 1; unfold retCoin; congr 1
    apply sum_congr rfl; intro p hp
    have hbel : ∀ h s, s ≤ L →
        bellmanV L (policyR (merge (pgTraj L ε η θ1 k) θ2) c) c h s =
        bellmanV L (policyR (pgTraj L ε η θ1 k) c) c h s := by
      intro h
      induction h with
      | zero => intro s _; rfl
      | succ h ihh =>
        intro s hsL
        simp only [bellmanV]
        split_ifs with hsc
        · rfl
        · have hr : policyR (merge (pgTraj L ε η θ1 k) θ2) c s =
              policyR (pgTraj L ε η θ1 k) c s := by
            unfold policyR netOut
            congr 1
            rw [Fin.sum_univ_add]
            have h2 : ∑ j : Fin m2, (merge (pgTraj L ε η θ1 k) θ2).a (Fin.natAdd m1 j) *
                relu (dot3 ((merge (pgTraj L ε η θ1 k) θ2).u (Fin.natAdd m1 j)) (xFeat s c)) = 0 := by
              apply sum_eq_zero; intro j _
              simp only [merge, Fin.addCases_right]
              unfold relu
              rw [max_eq_right (hdead j c hc s (mem_range.mpr (by omega)) hsc), mul_zero]
            rw [h2, add_zero]
            apply sum_congr rfl; intro j _; simp [merge]
          rw [hr, ihh (stepLeft s) (by unfold stepLeft; omega),
              ihh (stepRight L s) (by unfold stepRight; omega)]
    exact hbel (2 * L) p (by have := mem_range.mp hp; omega)
  · intro k
    rw [htraj k]
    unfold netOut
    rw [Fin.sum_univ_add]
    congr 1 <;> (apply sum_congr rfl; intro j _; simp [merge])

/-- Spectral gap of the fixed-point Jacobian block `J_v(a, u) = (a + v·u, u + a·v)` for `v ≠ 0`:
    the top eigenvalue `1 + ‖v‖ > 1` strictly exceeds every orthogonal eigenvalue `≤ max(1, |1 - ‖v‖|)`. -/
theorem jacobian_block_spectral_gap (v : Fin 3 → ℝ) (hv : 0 < dot3 v v) :
    let nv := Real.sqrt (dot3 v v)
    1 < 1 + nv ∧ max 1 |1 - nv| < 1 + nv ∧
    (∀ a : ℝ, ∀ u : Fin 3 → ℝ,
      a * nv + dot3 u v = 0 →
      (a + dot3 v u) ^ 2 + dot3 (fun d => u d + a * v d) (fun d => u d + a * v d) ≤
        (max 1 |1 - nv|) ^ 2 * (a ^ 2 + dot3 u u)) := by
  intro nv
  have hnv : 0 < nv := Real.sqrt_pos.mpr hv
  have hnv_sq : nv ^ 2 = dot3 v v := Real.sq_sqrt hv.le
  refine ⟨by linarith, ?_, ?_⟩
  · rw [max_lt_iff]
    constructor
    · linarith
    · rw [abs_lt]; constructor <;> linarith
  · intro a u horth
    -- From `a * nv + dot3 u v = 0`, we have `dot3 v u = -a * nv`!
    have hvu : dot3 v u = -a * nv := by
      have : dot3 v u = dot3 u v := by unfold dot3; ring
      linarith
    have h1 : (a + dot3 v u) ^ 2 = (1 - nv) ^ 2 * a ^ 2 := by
      rw [hvu]; ring
    have h2 : dot3 (fun d => u d + a * v d) (fun d => u d + a * v d) =
        dot3 u u + (nv ^ 2 - 2 * nv) * a ^ 2 := by
      unfold dot3 at hvu hnv_sq ⊢
      linear_combination 2 * a * hvu - a ^ 2 * hnv_sq
    have hcs : a ^ 2 ≤ dot3 u u := by
      have h0 : 0 ≤ dot3 (fun d => nv * u d + a * v d) (fun d => nv * u d + a * v d) :=
        dot3_self_nonneg _
      have hexp : dot3 (fun d => nv * u d + a * v d) (fun d => nv * u d + a * v d) =
          nv ^ 2 * (dot3 u u - a ^ 2) := by
        unfold dot3 at hvu hnv_sq ⊢
        linear_combination 2 * nv * a * hvu - a ^ 2 * hnv_sq
      rw [hexp] at h0
      have : 0 ≤ dot3 u u - a ^ 2 := nonneg_of_mul_nonneg_right h0 (by positivity)
      linarith
    have hdecomp : (a + dot3 v u) ^ 2 + dot3 (fun d => u d + a * v d) (fun d => u d + a * v d) =
        (1 - nv) ^ 2 * (2 * a ^ 2) + (dot3 u u - a ^ 2) := by
      rw [h1, h2]; ring
    rw [hdecomp]
    have hm1 : 1 ≤ (max 1 |1 - nv|) ^ 2 := by
      have : (1 : ℝ) ≤ max 1 |1 - nv| := le_max_left _ _
      nlinarith
    have hm2 : (1 - nv) ^ 2 ≤ (max 1 |1 - nv|) ^ 2 := by
      have : |1 - nv| ≤ max 1 |1 - nv| := le_max_right _ _
      have h0 : 0 ≤ |1 - nv| := abs_nonneg _
      have : |1 - nv| ^ 2 ≤ (max 1 |1 - nv|) ^ 2 := by nlinarith
      simpa [sq_abs] using this
    have ha2 : 0 ≤ 2 * a ^ 2 := by positivity
    have hperp : 0 ≤ dot3 u u - a ^ 2 := by linarith
    calc (1 - nv) ^ 2 * (2 * a ^ 2) + (dot3 u u - a ^ 2)
        ≤ (max 1 |1 - nv|) ^ 2 * (2 * a ^ 2) + (max 1 |1 - nv|) ^ 2 * (dot3 u u - a ^ 2) := by
          nlinarith
      _ = (max 1 |1 - nv|) ^ 2 * (a ^ 2 + dot3 u u) := by ring

/-- Abstract unstable-cone graph uniqueness: if an iteration expands differences in the
    cone `‖Δ_top‖ ≥ ‖Δ_perp‖` by a factor `α > 1` while preserving the cone, then any two
    bounded trapped trajectories sharing the same complementary coordinate coincide. -/
theorem unstable_cone_trapped_unique {α R : ℝ} (hα : 1 < α)
    (dTop dPerp : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ dTop k ∧ 0 ≤ dPerp k)
    (hbound : ∀ k, dTop k ≤ R)
    (hcone : ∀ k, dPerp k ≤ dTop k → α * dTop k ≤ dTop (k + 1) ∧ dPerp (k + 1) ≤ dTop (k + 1))
    (hinit : dPerp 0 = 0) :
    dTop 0 = 0 := by
  have hind : ∀ k, α ^ k * dTop 0 ≤ dTop k ∧ dPerp k ≤ dTop k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, hinit]
      exact ⟨le_rfl, (hnonneg 0).1⟩
    | succ k ih =>
      have hstep := hcone k ih.2
      refine ⟨?_, hstep.2⟩
      rw [pow_succ']
      have hα0 : 0 ≤ α := by linarith
      calc α * α ^ k * dTop 0 = α * (α ^ k * dTop 0) := by ring
        _ ≤ α * dTop k := mul_le_mul_of_nonneg_left ih.1 hα0
        _ ≤ dTop (k + 1) := hstep.1
  by_contra hne
  have hpos : 0 < dTop 0 := lt_of_le_of_ne (hnonneg 0).1 (Ne.symm hne)
  have hgrow : Filter.Tendsto (fun k => α ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hα
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hgrow.eventually_gt_atTop (R / dTop 0))
  have hk' : R / dTop 0 < α ^ k := hk k le_rfl
  have hmul : R < α ^ k * dTop 0 := (div_lt_iff₀ hpos).mp hk'
  linarith [(hind k).1, hbound k]

/-! ## Section 3: Exact Inverse-Diversity Onset Box (All `L ≥ 4`, `z_* = b_* / (4L)`) -/

/-- Exact initial gate signs on the onset box with `z_* = b_* / (4L)` for every `L ≥ 4`. -/
theorem onset_box_initial_gates {L : ℕ} (hL : 4 ≤ L) {b_star b u_p z : ℝ}
    (hb_star : 0 < b_star) (hb1 : b_star / 2 < b) (hb2 : b < b_star)
    (_hup1 : -3 * b < u_p) (hup2 : u_p < -2 * b)
    (hz1 : 0 < z) (hz2 : z < b_star / (4 * (L : ℝ))) :
    let u : Fin 3 → ℝ := ![b, u_p, -(b + z) / (L : ℝ)]
    (∀ p < L, dot3 u (xFeat p L) < 0) ∧
    (∀ c, 1 ≤ c → c < L → 0 < dot3 u (xFeat 0 c)) ∧
    (∀ c p, 1 ≤ c → c < L → 1 ≤ p → p ≤ L → dot3 u (xFeat p c) < 0) := by
  intro u
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    unfold dot3 xFeat u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one]
    have hsimp : -(b + z) / (L : ℝ) * (L : ℝ) = -(b + z) := div_mul_cancel₀ _ hLp.ne'
    rw [hsimp]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    nlinarith
  · intro c _ hcL
    unfold dot3 xFeat u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, Nat.cast_zero, mul_zero, add_zero]
    have hc_le : (c : ℝ) ≤ (L : ℝ) - 1 := by
      have : c + 1 ≤ L := hcL
      have : (c : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    -- `b - (b + z) * c / L = ((L - c) * b - c * z) / L > (b - L * z) / L > (b_*/2 - b_*/4) / L > 0`
    have hnum : 0 < ((L : ℝ) - (c : ℝ)) * b - (c : ℝ) * z := by
      have hLz : (L : ℝ) * z < b_star / 4 := by
        have := (lt_div_iff₀ (show (0 : ℝ) < 4 * (L : ℝ) by positivity)).mp hz2
        linarith
      nlinarith
    have hrew : b + -(b + z) / (L : ℝ) * (c : ℝ) = (((L : ℝ) - (c : ℝ)) * b - (c : ℝ) * z) / (L : ℝ) := by
      field_simp [hLp.ne']; ring
    rw [hrew]
    exact div_pos hnum hLp
  · intro c p hc1 _ hp1 _
    unfold dot3 xFeat u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one]
    have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have huc_neg : -(b + z) / (L : ℝ) < 0 := by
      apply div_neg_of_neg_of_pos (by linarith) hLp
    nlinarith

/-- Pre-crossing invariant step for the onset box: while only `{(0, c) : 1 ≤ c < L}` are open
    and `B = u_0 + L u_c ≤ 0`, `u_p` is fixed, `Δu_c ≥ Δu_0 > 0`, `ΔB ≥ (L+1) Δu_0`,
    `u'_0 ≤ b + z/(L+1)` if `B' ≤ 0`, and all gates `(0, c)` remain positive while all `p ≥ 1`
    gates remain strictly negative. -/
theorem onset_box_precrossing_step {L : ℕ} (hL : 4 ≤ L) {b u_p z a u0 uc Δu0 Δuc : ℝ}
    (hb : 0 < b) (hup : u_p < -2 * b) (hz : 0 < z) (hzb : z < b / 2)
    (_ha : 0 < a) (_hB0 : u0 + (L : ℝ) * uc ≤ 0)
    (hu0_lb : b ≤ u0) (_hu0_ub : u0 ≤ b + z / ((L : ℝ) + 1))
    (hdu0 : 0 < Δu0) (hduc : Δu0 ≤ Δuc)
    (hB'_le : (u0 + Δu0) + (L : ℝ) * (uc + Δuc) ≤ 0)
    (hcum : u0 + Δu0 - b ≤ (u0 + Δu0 + (L : ℝ) * (uc + Δuc) - (-z)) / ((L : ℝ) + 1)) :
    u0 + Δu0 ≤ b + z / ((L : ℝ) + 1) ∧
    uc + Δuc < 0 ∧
    (∀ c, 1 ≤ c → c < L → u0 + (c : ℝ) * uc < (u0 + Δu0) + (c : ℝ) * (uc + Δuc)) ∧
    (∀ c p, 1 ≤ c → 1 ≤ p → (u0 + Δu0) + (p : ℝ) * u_p + (c : ℝ) * (uc + Δuc) < 0) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hLp1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hu0' : u0 + Δu0 ≤ b + z / ((L : ℝ) + 1) := by
    have h1 : (u0 + Δu0 + (L : ℝ) * (uc + Δuc) - (-z)) / ((L : ℝ) + 1) ≤ z / ((L : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right (by linarith) hLp1.le
    linarith
  have huc' : uc + Δuc < 0 := by nlinarith
  refine ⟨hu0', huc', ?_, ?_⟩
  · intro c hc1 _
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    nlinarith
  · intro c p hc1 hp1
    have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hfrac : z / ((L : ℝ) + 1) < b := by
      rw [div_lt_iff₀ hLp1]
      have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    nlinarith

/-- Post-crossing one-step recruitment: at the crossing step `k` where `(0, L)` is the sole
    open common gate (`B_k > 0`, `g_{0L} ≥ Γ/2`), under `3 L b_* < η A Γ / 4` and rare
    perturbation bounded by `η A Γ / 8`, step `k + 1` opens ALL common gates AND the probe
    gate strictly with positive readout `a_{k+1} > A > 0`. -/
theorem onset_box_postcrossing_recruitment {L : ℕ} (hL : 4 ≤ L)
    {A b_star η Γ a_k u0_k up_k uc_k g0L r0 rp rc : ℝ}
    (hA : 0 < A) (hb_star : 0 < b_star) (hη : 0 < η) (hΓ : 0 < Γ)
    (hsmall : 3 * (L : ℝ) * b_star < η * A * Γ / 4)
    (hak : A < a_k) (hBk : 0 < u0_k + (L : ℝ) * uc_k)
    (hu0k : 0 < u0_k) (hupk : -3 * b_star < up_k)
    (hg0L : Γ / 2 ≤ g0L)
    (hr_common : ∀ p < L, -(η * A * Γ / 8) ≤ r0 + (p : ℝ) * rp + (L : ℝ) * rc)
    (hr_probe : -(η * A * Γ / 8) ≤ r0 + (probePos L : ℝ) * rp) :
    let u' : Fin 3 → ℝ :=
      ![u0_k + η * a_k * g0L + r0,
        up_k + rp,
        uc_k + η * a_k * g0L * (L : ℝ) + rc]
    (∀ p < L, η * A * Γ / 8 < dot3 u' (xFeat p L)) ∧
    η * A * Γ / 8 < dot3 u' (probeFeat L) := by
  intro u'
  have h1 : η * A * Γ / 2 ≤ η * a_k * g0L := by
    have ha_le : η * A ≤ η * a_k := mul_le_mul_of_nonneg_left hak.le hη.le
    have h1a : η * A * (Γ / 2) ≤ η * a_k * g0L :=
      mul_le_mul ha_le hg0L (by positivity) (mul_nonneg hη.le (by linarith))
    linarith
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by linarith
  have hup_bound : ∀ t : ℝ, 0 ≤ t → t ≤ (L : ℝ) → -3 * (L : ℝ) * b_star < t * up_k := by
    intro t ht0 htL
    rcases le_or_gt 0 up_k with hup0 | hup0
    · have : 0 ≤ t * up_k := mul_nonneg ht0 hup0
      nlinarith
    · have : (L : ℝ) * up_k ≤ t * up_k := mul_le_mul_of_nonpos_right htL hup0.le
      nlinarith
  constructor
  · intro p hp
    unfold dot3 xFeat u'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one]
    have hp_le : (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hp.le
    have hL2 : (1 : ℝ) ≤ 1 + (L : ℝ) * (L : ℝ) := by nlinarith
    have h_up_term := hup_bound (p : ℝ) (Nat.cast_nonneg p) hp_le
    have hrc := hr_common p hp
    have hgain : η * A * Γ / 2 ≤ η * a_k * g0L * (1 + (L : ℝ) * (L : ℝ)) := by
      have hpos : 0 ≤ η * a_k * g0L :=
        mul_nonneg (mul_nonneg hη.le (by linarith)) (by linarith)
      have : η * a_k * g0L ≤ η * a_k * g0L * (1 + (L : ℝ) * (L : ℝ)) := by nlinarith
      linarith
    linarith
  · unfold dot3 probeFeat xFeat u'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, Nat.cast_zero, mul_zero, add_zero]
    have hpp_le : (probePos L : ℝ) ≤ (L : ℝ) := by
      have : probePos L ≤ L := by unfold probePos; omega
      exact_mod_cast this
    have h_up_term := hup_bound (probePos L : ℝ) (Nat.cast_nonneg _) hpp_le
    linarith

/-! ## Section 4: Width-1 / Width-2 / Width-3 Support Cutoffs at Positive Diversity -/

/-- Exact width-1 failure cutoff `D(L, ε)`: failure of the policy perfect below the coin
    (`r = 1` for `p < c`) and fair above the coin (`r = 1/2` for `p > c`). -/
noncomputable def cutoffD (L : ℕ) (ε : ℝ) : ℝ :=
  1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun p => if p < c then 1 else 1 / 2) c

/-- Positivity of `D(L, ε)` for all `L ≥ 2` and `ε ∈ (0, 1]`. -/
theorem cutoffD_pos {L : ℕ} (hL : 2 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < cutoffD L ε := by
  unfold cutoffD
  have hL1 : 1 ≤ L := by omega
  have hsumw := sum_coinWeight hL1 ε
  have h1 : 1 - ∑ c ∈ Icc 1 L, coinWeight L ε c *
      retCoin L (fun p => if p < c then 1 else 1 / 2) c =
      ∑ c ∈ Icc 1 L, coinWeight L ε c *
        (1 - retCoin L (fun p => if p < c then 1 else 1 / 2) c) := by
    calc 1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun p => if p < c then 1 else 1 / 2) c
        = (∑ c ∈ Icc 1 L, coinWeight L ε c) -
          ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun p => if p < c then 1 else 1 / 2) c := by
          rw [hsumw]
      _ = _ := by rw [← sum_sub_distrib]; apply sum_congr rfl; intro c _; ring
  rw [h1]
  have hnonneg : ∀ c ∈ Icc 1 L,
      0 ≤ coinWeight L ε c * (1 - retCoin L (fun p => if p < c then 1 else 1 / 2) c) := by
    intro c _
    apply mul_nonneg (coinWeight_nonneg hL1 hε0.le hε1 c)
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hle : ∑ s ∈ range (L + 1), bellmanV L (fun p => if p < c then 1 else 1 / 2) c (2 * L) s ≤
        (L : ℝ) + 1 := by
      calc _ ≤ ∑ _s ∈ range (L + 1), (1 : ℝ) := by
            apply sum_le_sum; intro s _
            exact bellmanV_le_one (fun q => by split_ifs <;> norm_num)
              (fun q => by split_ifs <;> norm_num) c (2 * L) s
        _ = (L : ℝ) + 1 := by simp [Nat.cast_add]
    have : ((L : ℝ) + 1)⁻¹ *
        ∑ s ∈ range (L + 1), bellmanV L (fun p => if p < c then 1 else 1 / 2) c (2 * L) s ≤ 1 := by
      rw [inv_mul_le_iff₀ hLp]; simpa using hle
    linarith
  -- Term `c = 1` starts at `p = 2 > 1` with `r = 1/2`, so failure ≥ (1/2)^(2L) / (L+1) > 0!
  have h1mem : 1 ∈ Icc 1 L := mem_Icc.mpr ⟨le_rfl, hL1⟩
  have h1pos : 0 < coinWeight L ε 1 * (1 - retCoin L (fun p => if p < 1 then 1 else 1 / 2) 1) := by
    apply mul_pos (coinWeight_pos hL1 hε0 hε1 1)
    unfold retCoin
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hrewrite : 1 - ((L : ℝ) + 1)⁻¹ *
        ∑ s ∈ range (L + 1), bellmanV L (fun p => if p < 1 then 1 else 1 / 2) 1 (2 * L) s =
        ((L : ℝ) + 1)⁻¹ *
        ∑ s ∈ range (L + 1), (1 - bellmanV L (fun p => if p < 1 then 1 else 1 / 2) 1 (2 * L) s) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      field_simp [hLp.ne']
    rw [hrewrite]
    apply mul_pos (inv_pos.mpr hLp)
    have h2mem : 2 ∈ range (L + 1) := mem_range.mpr (by omega)
    have hall : ∀ s ∈ range (L + 1),
        0 ≤ 1 - bellmanV L (fun p => if p < 1 then 1 else 1 / 2) 1 (2 * L) s := by
      intro s _
      linarith [bellmanV_le_one (L := L) (r := fun p => if p < 1 then 1 else 1 / 2)
        (fun q => by split_ifs <;> norm_num) (fun q => by split_ifs <;> norm_num) 1 (2 * L) s]
    have h2pos : (1 / 2 : ℝ) ^ (2 * L) ≤
        1 - bellmanV L (fun p => if p < 1 then 1 else 1 / 2) 1 (2 * L) 2 := by
      have := bellmanV_avoid_any_above (L := L)
        (r := fun p => if p < 1 then 1 else 1 / 2)
        (fun q => by split_ifs <;> norm_num) (fun q => by split_ifs <;> norm_num)
        (c := 1) (p := 2) (by omega) (2 * L) 2 le_rfl hL
      simpa using this
    exact lt_of_lt_of_le (by positivity) (le_trans h2pos (single_le_sum hall h2mem))
  exact lt_of_lt_of_le h1pos (single_le_sum hnonneg h1mem)

/-- Any network with nonnegative logits above every coin (`f(p, c) ≥ 0` for `p > c`) has
    failure at least `cutoffD L ε`. -/
theorem nonneg_above_fail_ge_D {m L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (θ : Params m) (hpos : ∀ c ∈ Icc 1 L, ∀ p, c < p → p ≤ L → 0 ≤ netOut θ (xFeat p c)) :
    cutoffD L ε ≤ fail L ε θ := by
  unfold cutoffD fail ret
  suffices hle : ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (policyR θ c) c ≤
      ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (fun p => if p < c then 1 else 1 / 2) c by
    linarith
  apply sum_le_sum; intro c hc
  have hcL : c ≤ L := (mem_Icc.mp hc).2
  apply mul_le_mul_of_nonneg_left _ (coinWeight_nonneg hL hε0 hε1 c)
  unfold retCoin
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum; intro p hp
  have hpL : p ≤ L := by have := mem_range.mp hp; omega
  rcases le_or_gt p c with hpc | hcp
  · exact bellmanV_mono_policy_below
      (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le)
      (fun q => by split_ifs <;> norm_num) (fun q => by split_ifs <;> norm_num)
      hcL (fun q hq => by rw [if_pos hq]; exact (sigmoid_lt_one _).le) (2 * L) p hpc
  · apply bellmanV_anti_policy_above
      (fun q => by split_ifs <;> norm_num) (fun q => by split_ifs <;> norm_num)
      (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le)
      hcL _ (2 * L) p hcp.le hpL
    intro q hqc hqL
    rw [if_neg (not_lt.mpr hqc.le)]
    unfold sigmoid
    have h0 := hpos c hc q hqc hqL
    have hexp : Real.exp (-netOut θ (xFeat q c)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 + Real.exp (-netOut θ (xFeat q c)) ≤ 2 := by linarith
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-netOut θ (xFeat q c))) h2
    linarith

/-- Explicit width-1 positive-probe witness `a = 1, u = (1 + d/2, -d, -1)` (`0 < d < 1/(2L)`):
    strictly positive probe, strictly positive at `(0, 1)`, and zero on all other training states,
    proving `D_1(L, ε) < F_fair(L, ε)`. -/
theorem width1_positive_probe_witness {L : ℕ} (hL : 4 ≤ L) {ε d : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (hd0 : 0 < d) (hd1 : d < 1 / (2 * (L : ℝ))) :
    let θ : Params 1 := { a := fun _ => 1, u := fun _ => ![1 + d / 2, -d, -1] }
    0 < netOut θ (probeFeat L) ∧
    0 < netOut θ (xFeat 0 1) ∧
    (∀ c ∈ Icc 1 L, ∀ p ∈ range (L + 1), p ≠ c → ¬(p = 0 ∧ c = 1) →
      netOut θ (xFeat p c) = 0) := by
  intro θ
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hLd : (L : ℝ) * d < 1 / 2 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (L : ℝ) by positivity)).mp hd1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold netOut dot3 probeFeat xFeat relu θ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_zero, mul_zero, add_zero, mul_one]
    have hpp : (probePos L : ℝ) ≤ (L : ℝ) := by
      have : probePos L ≤ L := by unfold probePos; omega
      exact_mod_cast this
    have hpos : 0 < 1 + d / 2 + -d * (probePos L : ℝ) := by nlinarith
    exact lt_of_lt_of_le hpos (le_max_left _ _)
  · unfold netOut dot3 xFeat relu θ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Nat.cast_zero, mul_zero, Nat.cast_one, mul_one]
    have hpos : 0 < 1 + d / 2 + 0 + -1 := by linarith
    exact lt_of_lt_of_le hpos (le_max_left _ _)
  · intro c hc p _ _ hnot
    have hc1 : 1 ≤ c := (mem_Icc.mp hc).1
    unfold netOut dot3 xFeat relu θ
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one]
    have hle : 1 + d / 2 + -d * (p : ℝ) + -1 * (c : ℝ) ≤ 0 := by
      by_cases hc_eq : c = 1
      · have hp1 : 1 ≤ p := by omega
        have hp_ge : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
        subst hc_eq; simp only [Nat.cast_one]; nlinarith
      · have hc2 : 2 ≤ c := by omega
        have hc_ge : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
        have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        have hd_small : d < 1 := by
          have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          nlinarith
        nlinarith
    exact max_eq_right hle

/-- Exact width-2 convexity obstruction: for ANY width-2 network `θ` with strictly positive
    probe `f_θ(x*) > 0`, failure is bounded below by `min(D(L, ε), ε · 2^{-2L} / (L(L+1))) > 0`. -/
theorem width2_convexity_obstruction {L : ℕ} (hL : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (θ : Params 2) (hprobe : 0 < netOut θ (probeFeat L)) :
    min (cutoffD L ε) (ε / ((L : ℝ) * ((L : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * L)) ≤ fail L ε θ := by
  have hL1 : 1 ≤ L := by omega
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  have hLp1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  -- Split by readout signs `(a 0, a 1)`
  rcases le_or_gt 0 (θ.a 0) with ha0 | ha0 <;> rcases le_or_gt 0 (θ.a 1) with ha1 | ha1
  · -- Case 1: both `a 0 ≥ 0, a 1 ≥ 0` ⇒ `f_θ(x) ≥ 0` everywhere ⇒ `fail ≥ D(L, ε)`
    apply le_trans (min_le_left _ _)
    apply nonneg_above_fail_ge_D hL1 hε0.le hε1 θ
    intro c _ p _ _
    unfold netOut; rw [Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg ha0 (le_max_right _ _)) (mul_nonneg ha1 (le_max_right _ _))
  · -- Case 2: mixed signs `a 0 ≥ 0, a 1 < 0`: `{x : f(x) > 0}` is convex!
    apply le_trans (min_le_right _ _)
    set pstar := probePos L
    have hp_gt1 : 1 < pstar := by unfold pstar probePos; omega
    have hp_ltL : pstar < L := by unfold pstar probePos; omega
    -- Either `f(p*, L) ≤ 0` or `f(p*, L) > 0` (which forces `f(p*, 1) > 0` by convexity!)
    by_cases hLpos : netOut θ (xFeat pstar L) ≤ 0
    · -- `f(p*, L) ≤ 0 ⇒ 1 - σ(f(p*, L)) ≥ 1/2`
      have h1sub : (1 / 2 : ℝ) ≤ 1 - policyR θ L pstar := by
        unfold policyR sigmoid
        have hexp : 1 ≤ Real.exp (-netOut θ (xFeat pstar L)) := Real.one_le_exp (by linarith)
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 1 + Real.exp (-netOut θ (xFeat pstar L)))
        linarith
      have hpow : (1 / 2 : ℝ) ^ (2 * L) ≤ (1 - policyR θ L pstar) ^ (2 * L) :=
        pow_le_pow_left₀ (by norm_num) h1sub (2 * L)
      have hcw : ε / (L : ℝ) ≤ coinWeight L ε L := by
        unfold coinWeight; simp; linarith
      have hbase := fail_ge_avoid_below hL1 hε0.le hε1 θ hL1 le_rfl hp_ltL
      calc ε / ((L : ℝ) * ((L : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * L)
          = (ε / (L : ℝ)) / ((L : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * L) := by rw [div_div]
        _ ≤ coinWeight L ε L / ((L : ℝ) + 1) * (1 - policyR θ L pstar) ^ (2 * L) := by
            apply mul_le_mul (div_le_div_of_nonneg_right hcw hLp1.le) hpow (by positivity)
              (div_nonneg (coinWeight_nonneg hL1 hε0.le hε1 L) hLp1.le)
        _ ≤ fail L ε θ := hbase
    · push Not at hLpos
      -- Convexity of `{x : a0 [u0·x]_+ + a1 [u1·x]_+ > 0}` with `a0 ≥ 0, a1 < 0`:
      -- `x(p*, 1) = ((L-1)/L) x(p*, 0) + (1/L) x(p*, L)`!
      have hpos1 : 0 < netOut θ (xFeat pstar 1) := by
        unfold netOut at hprobe hLpos ⊢
        rw [Fin.sum_univ_two] at hprobe hLpos ⊢
        have ha0_pos : 0 < θ.a 0 := by
          rcases eq_or_lt_of_le ha0 with h0 | h0
          · rw [← h0, zero_mul, zero_add] at hprobe
            have : θ.a 1 * relu (dot3 (θ.u 1) (probeFeat L)) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg ha1.le (le_max_right _ _)
            linarith
          · exact h0
        have hu0_pr : 0 < dot3 (θ.u 0) (probeFeat L) := by
          by_contra hle; push Not at hle
          have h1 : relu (dot3 (θ.u 0) (probeFeat L)) = 0 := max_eq_right hle
          rw [h1, mul_zero, zero_add] at hprobe
          have : θ.a 1 * relu (dot3 (θ.u 1) (probeFeat L)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ha1.le (le_max_right _ _)
          linarith
        have hu0_L : 0 < dot3 (θ.u 0) (xFeat pstar L) := by
          by_contra hle; push Not at hle
          have h1 : relu (dot3 (θ.u 0) (xFeat pstar L)) = 0 := max_eq_right hle
          rw [h1, mul_zero, zero_add] at hLpos
          have : θ.a 1 * relu (dot3 (θ.u 1) (xFeat pstar L)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ha1.le (le_max_right _ _)
          linarith
        have hlin : ∀ u : Fin 3 → ℝ,
            dot3 u (xFeat pstar 1) =
              ((L : ℝ) - 1) / (L : ℝ) * dot3 u (probeFeat L) +
              1 / (L : ℝ) * dot3 u (xFeat pstar L) := by
          intro u; unfold dot3 probeFeat xFeat
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
            add_zero]
          field_simp [hLp.ne']; ring
        have hw1 : 0 < ((L : ℝ) - 1) / (L : ℝ) := by
          have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          exact div_pos (by linarith) hLp
        have hw2 : 0 < 1 / (L : ℝ) := div_pos one_pos hLp
        have hu0_1 : 0 < dot3 (θ.u 0) (xFeat pstar 1) := by
          rw [hlin (θ.u 0)]; positivity
        have hrelu0 : relu (dot3 (θ.u 0) (xFeat pstar 1)) = dot3 (θ.u 0) (xFeat pstar 1) :=
          max_eq_left hu0_1.le
        have hrelu1_conv : relu (dot3 (θ.u 1) (xFeat pstar 1)) ≤
            ((L : ℝ) - 1) / (L : ℝ) * relu (dot3 (θ.u 1) (probeFeat L)) +
            1 / (L : ℝ) * relu (dot3 (θ.u 1) (xFeat pstar L)) := by
          unfold relu
          rw [hlin (θ.u 1)]
          apply max_le
          · exact add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1.le)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hw2.le)
          · exact add_nonneg
              (mul_nonneg hw1.le (le_max_right _ _))
              (mul_nonneg hw2.le (le_max_right _ _))
        rw [hrelu0, hlin (θ.u 0)]
        have hpr' : 0 < θ.a 0 * dot3 (θ.u 0) (probeFeat L) + θ.a 1 * relu (dot3 (θ.u 1) (probeFeat L)) := by
          rwa [show relu (dot3 (θ.u 0) (probeFeat L)) = dot3 (θ.u 0) (probeFeat L) from max_eq_left hu0_pr.le] at hprobe
        have hL' : 0 < θ.a 0 * dot3 (θ.u 0) (xFeat pstar L) + θ.a 1 * relu (dot3 (θ.u 1) (xFeat pstar L)) := by
          rwa [show relu (dot3 (θ.u 0) (xFeat pstar L)) = dot3 (θ.u 0) (xFeat pstar L) from max_eq_left hu0_L.le] at hLpos
        nlinarith
      -- `f(p*, 1) > 0 ⇒ σ(f(p*, 1)) > 1/2`, so `fail_ge_avoid_above` at `(p*, 1)` applies!
      have hsig : (1 / 2 : ℝ) ≤ policyR θ 1 pstar := by
        unfold policyR sigmoid
        have hexp : Real.exp (-netOut θ (xFeat pstar 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-netOut θ (xFeat pstar 1))) (by linarith : 1 + Real.exp (-netOut θ (xFeat pstar 1)) ≤ 2)
        linarith
      have hpow : (1 / 2 : ℝ) ^ (2 * L) ≤ policyR θ 1 pstar ^ (2 * L) :=
        pow_le_pow_left₀ (by norm_num) hsig (2 * L)
      have hcw : coinWeight L ε 1 = ε / (L : ℝ) := by
        unfold coinWeight; rw [if_neg (by omega : (1 : ℕ) ≠ L), zero_add]
      have hbase := fail_ge_avoid_above hL1 hε0.le hε1 θ le_rfl hL1 hp_gt1 hp_ltL.le
      calc ε / ((L : ℝ) * ((L : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * L)
          = coinWeight L ε 1 / ((L : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * L) := by rw [hcw, div_div]
        _ ≤ coinWeight L ε 1 / ((L : ℝ) + 1) * policyR θ 1 pstar ^ (2 * L) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg (coinWeight_nonneg hL1 hε0.le hε1 1) hLp1.le)
        _ ≤ fail L ε θ := hbase
  · -- Case 3: mixed signs `a 0 < 0, a 1 ≥ 0` (swap neurons 0 and 1!)
    apply le_trans (min_le_right _ _)
    set pstar := probePos L
    have hp_gt1 : 1 < pstar := by unfold pstar probePos; omega
    have hp_ltL : pstar < L := by unfold pstar probePos; omega
    by_cases hLpos : netOut θ (xFeat pstar L) ≤ 0
    · have h1sub : (1 / 2 : ℝ) ≤ 1 - policyR θ L pstar := by
        unfold policyR sigmoid
        have hexp : 1 ≤ Real.exp (-netOut θ (xFeat pstar L)) := Real.one_le_exp (by linarith)
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 1 + Real.exp (-netOut θ (xFeat pstar L)))
        linarith
      have hpow : (1 / 2 : ℝ) ^ (2 * L) ≤ (1 - policyR θ L pstar) ^ (2 * L) :=
        pow_le_pow_left₀ (by norm_num) h1sub (2 * L)
      have hcw : ε / (L : ℝ) ≤ coinWeight L ε L := by unfold coinWeight; simp; linarith
      have hbase := fail_ge_avoid_below hL1 hε0.le hε1 θ hL1 le_rfl hp_ltL
      calc ε / ((L : ℝ) * ((L : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * L)
          = (ε / (L : ℝ)) / ((L : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * L) := by rw [div_div]
        _ ≤ coinWeight L ε L / ((L : ℝ) + 1) * (1 - policyR θ L pstar) ^ (2 * L) := by
            apply mul_le_mul (div_le_div_of_nonneg_right hcw hLp1.le) hpow (by positivity)
              (div_nonneg (coinWeight_nonneg hL1 hε0.le hε1 L) hLp1.le)
        _ ≤ fail L ε θ := hbase
    · push Not at hLpos
      have hpos1 : 0 < netOut θ (xFeat pstar 1) := by
        unfold netOut at hprobe hLpos ⊢
        rw [Fin.sum_univ_two] at hprobe hLpos ⊢
        have hu1_pr : 0 < dot3 (θ.u 1) (probeFeat L) := by
          by_contra hle; push Not at hle
          have h1 : relu (dot3 (θ.u 1) (probeFeat L)) = 0 := max_eq_right hle
          rw [h1, mul_zero, add_zero] at hprobe
          have : θ.a 0 * relu (dot3 (θ.u 0) (probeFeat L)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ha0.le (le_max_right _ _)
          linarith
        have hu1_L : 0 < dot3 (θ.u 1) (xFeat pstar L) := by
          by_contra hle; push Not at hle
          have h1 : relu (dot3 (θ.u 1) (xFeat pstar L)) = 0 := max_eq_right hle
          rw [h1, mul_zero, add_zero] at hLpos
          have : θ.a 0 * relu (dot3 (θ.u 0) (xFeat pstar L)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg ha0.le (le_max_right _ _)
          linarith
        have hlin : ∀ u : Fin 3 → ℝ,
            dot3 u (xFeat pstar 1) =
              ((L : ℝ) - 1) / (L : ℝ) * dot3 u (probeFeat L) +
              1 / (L : ℝ) * dot3 u (xFeat pstar L) := by
          intro u; unfold dot3 probeFeat xFeat
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
            add_zero]
          field_simp [hLp.ne']; ring
        have hw1 : 0 < ((L : ℝ) - 1) / (L : ℝ) := by
          have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          exact div_pos (by linarith) hLp
        have hw2 : 0 < 1 / (L : ℝ) := div_pos one_pos hLp
        have hu1_1 : 0 < dot3 (θ.u 1) (xFeat pstar 1) := by
          rw [hlin (θ.u 1)]; positivity
        have hrelu1 : relu (dot3 (θ.u 1) (xFeat pstar 1)) = dot3 (θ.u 1) (xFeat pstar 1) :=
          max_eq_left hu1_1.le
        have hrelu0_conv : relu (dot3 (θ.u 0) (xFeat pstar 1)) ≤
            ((L : ℝ) - 1) / (L : ℝ) * relu (dot3 (θ.u 0) (probeFeat L)) +
            1 / (L : ℝ) * relu (dot3 (θ.u 0) (xFeat pstar L)) := by
          unfold relu; rw [hlin (θ.u 0)]
          apply max_le
          · exact add_le_add
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1.le)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hw2.le)
          · exact add_nonneg
              (mul_nonneg hw1.le (le_max_right _ _))
              (mul_nonneg hw2.le (le_max_right _ _))
        rw [hrelu1, hlin (θ.u 1)]
        have hpr' : 0 < θ.a 0 * relu (dot3 (θ.u 0) (probeFeat L)) + θ.a 1 * dot3 (θ.u 1) (probeFeat L) := by
          rwa [show relu (dot3 (θ.u 1) (probeFeat L)) = dot3 (θ.u 1) (probeFeat L) from max_eq_left hu1_pr.le] at hprobe
        have hL' : 0 < θ.a 0 * relu (dot3 (θ.u 0) (xFeat pstar L)) + θ.a 1 * dot3 (θ.u 1) (xFeat pstar L) := by
          rwa [show relu (dot3 (θ.u 1) (xFeat pstar L)) = dot3 (θ.u 1) (xFeat pstar L) from max_eq_left hu1_L.le] at hLpos
        nlinarith
      have hsig : (1 / 2 : ℝ) ≤ policyR θ 1 pstar := by
        unfold policyR sigmoid
        have hexp : Real.exp (-netOut θ (xFeat pstar 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-netOut θ (xFeat pstar 1))) (by linarith : 1 + Real.exp (-netOut θ (xFeat pstar 1)) ≤ 2)
        linarith
      have hpow : (1 / 2 : ℝ) ^ (2 * L) ≤ policyR θ 1 pstar ^ (2 * L) :=
        pow_le_pow_left₀ (by norm_num) hsig (2 * L)
      have hcw : coinWeight L ε 1 = ε / (L : ℝ) := by
        unfold coinWeight; rw [if_neg (by omega : (1 : ℕ) ≠ L), zero_add]
      have hbase := fail_ge_avoid_above hL1 hε0.le hε1 θ le_rfl hL1 hp_gt1 hp_ltL.le
      calc ε / ((L : ℝ) * ((L : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * L)
          = coinWeight L ε 1 / ((L : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * L) := by rw [hcw, div_div]
        _ ≤ coinWeight L ε 1 / ((L : ℝ) + 1) * policyR θ 1 pstar ^ (2 * L) :=
            mul_le_mul_of_nonneg_left hpow (div_nonneg (coinWeight_nonneg hL1 hε0.le hε1 1) hLp1.le)
        _ ≤ fail L ε θ := hbase
  · -- Case 4: both `a 0 < 0, a 1 < 0` ⇒ `f_θ(x*) ≤ 0`, contradicting `hprobe`!
    exfalso
    unfold netOut at hprobe; rw [Fin.sum_univ_two] at hprobe
    have h0 : θ.a 0 * relu (dot3 (θ.u 0) (probeFeat L)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha0.le (le_max_right _ _)
    have h1 : θ.a 1 * relu (dot3 (θ.u 1) (probeFeat L)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha1.le (le_max_right _ _)
    linarith

/-- Deterministic policy Bellman value (`r(p) ∈ {0, 1}` induced by sign of `f`). -/
noncomputable def detR {m : ℕ} (θ : Params m) (c p : ℕ) : ℝ :=
  if 0 < netOut θ (xFeat p c) then 1 else 0

/-- Deterministic failure `F_∞(ε, sgn f_θ)` of the thresholded policy. -/
noncomputable def detFail {m : ℕ} (L : ℕ) (ε : ℝ) (θ : Params m) : ℝ :=
  1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (detR θ c) c

/-- Bellman policy Lipschitz bound: `|V_h(r1) - V_h(r2)| ≤ h · sup_q |r1 q - r2 q|`. -/
lemma bellmanV_lip_policy {L : ℕ} {r1 r2 : ℕ → ℝ} {η : ℝ}
    (hr10 : ∀ q, 0 ≤ r1 q) (hr11 : ∀ q, r1 q ≤ 1)
    (hr20 : ∀ q, 0 ≤ r2 q) (hr21 : ∀ q, r2 q ≤ 1)
    (hη : 0 ≤ η) (c : ℕ) (hdiff : ∀ q ≤ L, q ≠ c → |r1 q - r2 q| ≤ η) :
    ∀ h s, s ≤ L → |bellmanV L r1 c h s - bellmanV L r2 c h s| ≤ (h : ℝ) * η := by
  intro h
  induction h with
  | zero =>
    intro s _; simp only [bellmanV]; simp
  | succ h ih =>
    intro s hsL
    simp only [bellmanV]
    split_ifs with hsc
    · simp; positivity
    · have hL_le : stepLeft s ≤ L := by unfold stepLeft; omega
      have hR_le : stepRight L s ≤ L := by unfold stepRight; omega
      have h1 := ih (stepLeft s) hL_le
      have h2 := ih (stepRight L s) hR_le
      have h3 := hdiff s hsL hsc
      have hv_diff : |bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)| ≤ 1 := by
        rw [abs_le]
        have a0 := bellmanV_nonneg (L := L) hr10 hr11 c h (stepRight L s)
        have a1 := bellmanV_le_one (L := L) hr10 hr11 c h (stepRight L s)
        have b0 := bellmanV_nonneg (L := L) hr10 hr11 c h (stepLeft s)
        have b1 := bellmanV_le_one (L := L) hr10 hr11 c h (stepLeft s)
        constructor <;> linarith
      have hrew :
          ((1 - r1 s) * bellmanV L r1 c h (stepLeft s) + r1 s * bellmanV L r1 c h (stepRight L s)) -
          ((1 - r2 s) * bellmanV L r2 c h (stepLeft s) + r2 s * bellmanV L r2 c h (stepRight L s)) =
          (r1 s - r2 s) * (bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)) +
          (1 - r2 s) * (bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)) +
          r2 s * (bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s)) := by ring
      rw [hrew]
      have htri : |(r1 s - r2 s) * (bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)) +
          (1 - r2 s) * (bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)) +
          r2 s * (bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s))| ≤
          |r1 s - r2 s| * |bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)| +
          (1 - r2 s) * |bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)| +
          r2 s * |bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s)| := by
        have h_1 := abs_add_le
          ((r1 s - r2 s) * (bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)) +
           (1 - r2 s) * (bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)))
          (r2 s * (bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s)))
        have h_2 := abs_add_le
          ((r1 s - r2 s) * (bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)))
          ((1 - r2 s) * (bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)))
        have ha1 : |(r1 s - r2 s) * (bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s))| =
            |r1 s - r2 s| * |bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)| := abs_mul _ _
        have ha2 : |(1 - r2 s) * (bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s))| =
            (1 - r2 s) * |bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)| := by
          rw [abs_mul, abs_of_nonneg (by linarith [hr21 s])]
        have ha3 : |r2 s * (bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s))| =
            r2 s * |bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s)| := by
          rw [abs_mul, abs_of_nonneg (hr20 s)]
        linarith
      have h_a : |r1 s - r2 s| * |bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)| ≤ η := by
        calc |r1 s - r2 s| * |bellmanV L r1 c h (stepRight L s) - bellmanV L r1 c h (stepLeft s)|
            ≤ |r1 s - r2 s| * 1 := mul_le_mul_of_nonneg_left hv_diff (abs_nonneg _)
          _ ≤ η := by linarith
      have h_b : (1 - r2 s) * |bellmanV L r1 c h (stepLeft s) - bellmanV L r2 c h (stepLeft s)| +
          r2 s * |bellmanV L r1 c h (stepRight L s) - bellmanV L r2 c h (stepRight L s)| ≤ (h : ℝ) * η := by
        have h0 := hr20 s; have h1' := hr21 s
        nlinarith
      push_cast
      linarith

/-- Single-policy coupling bound: if `|f_θ(p, c)| ≥ μ > 0` on all training states,
    then `|F_ε(θ) - F_∞(ε, sgn f_θ)| ≤ 2L · e^{-μ}`. -/
theorem single_policy_coupling_bound {m L : ℕ} (hL : 1 ≤ L) {ε μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (_hμ : 0 < μ) (θ : Params m)
    (hlarge : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → μ ≤ |netOut θ (xFeat p c)|) :
    |fail L ε θ - detFail L ε θ| ≤ 2 * (L : ℝ) * Real.exp (-μ) := by
  unfold fail detFail ret
  rw [show (1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (policyR θ c) c) -
      (1 - ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (detR θ c) c) =
      ∑ c ∈ Icc 1 L, coinWeight L ε c * (retCoin L (detR θ c) c - retCoin L (policyR θ c) c) by
    have hsub : ∑ c ∈ Icc 1 L, coinWeight L ε c * (retCoin L (detR θ c) c - retCoin L (policyR θ c) c) =
        (∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (detR θ c) c) -
        (∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (policyR θ c) c) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro c _; ring
    linarith]
  calc |∑ c ∈ Icc 1 L, coinWeight L ε c * (retCoin L (detR θ c) c - retCoin L (policyR θ c) c)|
      ≤ ∑ c ∈ Icc 1 L, |coinWeight L ε c * (retCoin L (detR θ c) c - retCoin L (policyR θ c) c)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ Icc 1 L, coinWeight L ε c * (2 * (L : ℝ) * Real.exp (-μ)) := by
        apply sum_le_sum; intro c hc
        rw [abs_mul, abs_of_nonneg (coinWeight_nonneg hL hε0 hε1 c)]
        apply mul_le_mul_of_nonneg_left _ (coinWeight_nonneg hL hε0 hε1 c)
        unfold retCoin
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) + 1)⁻¹)]
        have hdiff : ∀ q ≤ L, q ≠ c → |detR θ c q - policyR θ c q| ≤ Real.exp (-μ) := by
          intro q hqL hqc
          have hbig := hlarge c hc q hqL hqc
          unfold detR policyR
          rcases lt_or_ge 0 (netOut θ (xFeat q c)) with hpos | hnonpos
          · rw [if_pos hpos, abs_of_nonneg (by linarith [sigmoid_lt_one (netOut θ (xFeat q c))])]
            rw [abs_of_pos hpos] at hbig
            exact le_trans (one_sub_sigmoid_le_exp_neg _) (Real.exp_le_exp.mpr (by linarith))
          · rw [if_neg (not_lt.mpr hnonpos), zero_sub, abs_neg,
                abs_of_pos (sigmoid_pos _)]
            rw [abs_of_nonpos hnonpos] at hbig
            exact le_trans (sigmoid_le_exp _) (Real.exp_le_exp.mpr (by linarith))
        have hsum_le : |∑ s ∈ range (L + 1),
            (bellmanV L (detR θ c) c (2 * L) s - bellmanV L (policyR θ c) c (2 * L) s)| ≤
            ((L : ℝ) + 1) * (2 * (L : ℝ) * Real.exp (-μ)) := by
          calc |∑ s ∈ range (L + 1), _|
              ≤ ∑ s ∈ range (L + 1),
                  |bellmanV L (detR θ c) c (2 * L) s - bellmanV L (policyR θ c) c (2 * L) s| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ _s ∈ range (L + 1), (2 * (L : ℝ) * Real.exp (-μ)) := by
                apply sum_le_sum; intro s hs
                have hsL : s ≤ L := by have := mem_range.mp hs; omega
                have hlip := bellmanV_lip_policy
                  (fun q => by unfold detR; split_ifs <;> norm_num)
                  (fun q => by unfold detR; split_ifs <;> norm_num)
                  (fun q => (sigmoid_pos _).le) (fun q => (sigmoid_lt_one _).le)
                  (Real.exp_pos (-μ)).le c hdiff (2 * L) s hsL
                rw [Nat.cast_mul, Nat.cast_ofNat] at hlip
                exact hlip
            _ = ((L : ℝ) + 1) * (2 * (L : ℝ) * Real.exp (-μ)) := by
                rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [← sum_sub_distrib]
        have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        calc ((L : ℝ) + 1)⁻¹ * |∑ s ∈ range (L + 1), _|
            ≤ ((L : ℝ) + 1)⁻¹ * (((L : ℝ) + 1) * (2 * (L : ℝ) * Real.exp (-μ))) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hLp.le)
          _ = 2 * (L : ℝ) * Real.exp (-μ) := by field_simp [hLp.ne']
    _ = (∑ c ∈ Icc 1 L, coinWeight L ε c) * (2 * (L : ℝ) * Real.exp (-μ)) := by rw [sum_mul]
    _ = 2 * (L : ℝ) * Real.exp (-μ) := by rw [sum_coinWeight hL ε, one_mul]

/-- Width-3 arbitrary-precision positive-probe witness: for every `L ≥ 4`, `ε ∈ (0, 1]`,
    and `δ > 0`, there exists a width-3 network achieving `fail < δ` AND `f_θ(x*) > 0`. -/
theorem width3_arbitrary_precision_positive_probe {L : ℕ} (hL : 4 ≤ L) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∃ θ : Params 3, fail L ε θ < δ ∧ 0 < netOut θ (probeFeat L) := by
  have hL1 : 1 ≤ L := by omega
  have hLp : (0 : ℝ) < (L : ℝ) := by positivity
  -- Choose `t > 0` large enough that `2 L exp(-t) < δ`, and `K > 2 t (probePos L)`!
  set t := max 1 (Real.log (2 * (L : ℝ) / δ) + 1)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htexp : 2 * (L : ℝ) * Real.exp (-t) < δ := by
    have htlog : Real.log (2 * (L : ℝ) / δ) < t := by
      have : Real.log (2 * (L : ℝ) / δ) + 1 ≤ t := le_max_right _ _
      linarith
    have h1 : 2 * (L : ℝ) / δ < Real.exp t := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (L : ℝ) / δ)]
      exact Real.exp_lt_exp.mpr htlog
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos t)]
    exact (div_lt_iff₀ hδ).mp h1 |> fun h => by linarith
  set K := 2 * t * ((probePos L : ℝ) + 1)
  let θ : Params 3 := {
    a := ![1, -1, 1],
    u := ![![0, -t, t], ![0, t, -t], ![K, 0, -2 * K]]
  }
  refine ⟨θ, ?_, ?_⟩
  · -- On all training states `(p, c)` with `c ≥ 1, p ≠ c`, unit 2 is off (`K - 2Kc ≤ -K < 0`),
    -- and units 0, 1 give `t(c - p)`, so `|f_θ(p, c)| = t |c - p| ≥ t` and `detR = perfect`!
    have htrain : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
        netOut θ (xFeat p c) = t * ((c : ℝ) - (p : ℝ)) := by
      intro c hc p _ _
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (mem_Icc.mp hc).1
      have hKpos : 0 < K := by positivity
      unfold netOut θ
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, dot3, xFeat, relu]
      have hmax2 : max (K * 1 + 0 * (p : ℝ) + -2 * K * (c : ℝ)) 0 = 0 := by
        apply max_eq_right; nlinarith
      simp only [one_mul, neg_one_mul]
      rcases le_or_gt (p : ℝ) (c : ℝ) with hpc | hcp
      · have h0 : 0 ≤ -(t * (p : ℝ)) + t * (c : ℝ) := by nlinarith
        have h1 : t * (p : ℝ) + -(t * (c : ℝ)) ≤ 0 := by nlinarith
        rw [show (0 : ℝ) * 1 + -t * (p : ℝ) + t * (c : ℝ) = -(t * (p : ℝ)) + t * (c : ℝ) by ring,
            show (0 : ℝ) * 1 + t * (p : ℝ) + -t * (c : ℝ) = t * (p : ℝ) + -(t * (c : ℝ)) by ring,
            max_eq_left h0, max_eq_right h1, hmax2]
        ring
      · have h0 : -(t * (p : ℝ)) + t * (c : ℝ) ≤ 0 := by nlinarith
        have h1 : 0 ≤ t * (p : ℝ) + -(t * (c : ℝ)) := by nlinarith
        rw [show (0 : ℝ) * 1 + -t * (p : ℝ) + t * (c : ℝ) = -(t * (p : ℝ)) + t * (c : ℝ) by ring,
            show (0 : ℝ) * 1 + t * (p : ℝ) + -t * (c : ℝ) = t * (p : ℝ) + -(t * (c : ℝ)) by ring,
            max_eq_right h0, max_eq_left h1, hmax2]
        ring
    have hlarge : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → t ≤ |netOut θ (xFeat p c)| := by
      intro c hc p hpL hpc
      rw [htrain c hc p hpL hpc, abs_mul, abs_of_pos ht0]
      have hgap : (1 : ℝ) ≤ |(c : ℝ) - (p : ℝ)| := by
        rcases lt_or_gt_of_ne hpc with hlt | hgt
        · have hpc_r : (p : ℝ) < (c : ℝ) := by exact_mod_cast hlt
          rw [abs_of_pos (by linarith)]
          have hstep : p + 1 ≤ c := hlt
          have hstep_r : (p : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hstep
          linarith
        · have hcp_r : (c : ℝ) < (p : ℝ) := by exact_mod_cast hgt
          rw [abs_of_neg (by linarith)]
          have hstep : c + 1 ≤ p := hgt
          have hstep_r : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hstep
          linarith
      nlinarith
    have hdet0 : detFail L ε θ = 0 := by
      unfold detFail
      suffices hret1 : ∀ c ∈ Icc 1 L, retCoin L (detR θ c) c = 1 by
        have hsum : ∑ c ∈ Icc 1 L, coinWeight L ε c * retCoin L (detR θ c) c = 1 := by
          calc _ = ∑ c ∈ Icc 1 L, coinWeight L ε c := by
                apply sum_congr rfl; intro c hc; rw [hret1 c hc, mul_one]
            _ = 1 := sum_coinWeight hL1 ε
        linarith
      intro c hc
      have hcL : c ≤ L := (mem_Icc.mp hc).2
      -- Under perfect deterministic policy `detR θ c p = 1_{p < c}`, `V_h(p) = 1` whenever `|p - c| ≤ h`
      have hperf : ∀ h p, p ≤ L → (if p ≤ c then c - p else p - c) ≤ h →
          bellmanV L (detR θ c) c h p = 1 := by
        intro h
        induction h with
        | zero =>
          intro p _ hdist
          simp only [bellmanV]
          rw [if_pos (by split_ifs at hdist <;> omega)]
        | succ h ih =>
          intro p hpL hdist
          simp only [bellmanV]
          split_ifs with hpc
          · rfl
          · have hr : detR θ c p = if p < c then 1 else 0 := by
              unfold detR
              rw [htrain c hc p hpL hpc]
              split_ifs with hlt hlt2 hlt2
              · rfl
              · exfalso
                have hcp_r : (c : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt2)
                nlinarith
              · exfalso
                have hpc_r : (p : ℝ) < (c : ℝ) := by exact_mod_cast hlt2
                nlinarith
              · rfl
            rw [hr]
            split_ifs with hlt
            · simp only [sub_self, zero_mul, one_mul, zero_add]
              exact ih (stepRight L p) (by unfold stepRight; omega)
                (by unfold stepRight; split_ifs at hdist ⊢ <;> omega)
            · simp only [sub_zero, one_mul, zero_mul, add_zero]
              exact ih (stepLeft p) (by unfold stepLeft; omega)
                (by unfold stepLeft; split_ifs at hdist ⊢ <;> omega)
      unfold retCoin
      have hsum : ∑ p ∈ range (L + 1), bellmanV L (detR θ c) c (2 * L) p = (L : ℝ) + 1 := by
        calc _ = ∑ _p ∈ range (L + 1), (1 : ℝ) := by
              apply sum_congr rfl; intro p hp
              have hpL : p ≤ L := by have := mem_range.mp hp; omega
              exact hperf (2 * L) p hpL (by split_ifs <;> omega)
          _ = (L : ℝ) + 1 := by simp [Nat.cast_add]
      rw [hsum]
      exact inv_mul_cancel₀ (by positivity)
    have hcouple := single_policy_coupling_bound hL1 hε0 hε1 ht0 θ hlarge
    rw [hdet0, sub_zero] at hcouple
    have hle := (abs_le.mp hcouple).2
    linarith
  · -- Probe value is `-t * p* + K > 0`!
    unfold netOut θ
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dot3, probeFeat, xFeat, relu,
      Nat.cast_zero, mul_zero, add_zero, mul_one, one_mul, neg_one_mul]
    have h0 : 0 + -t * (probePos L : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ (probePos L : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h1 : 0 ≤ 0 + t * (probePos L : ℝ) := by
      have : (0 : ℝ) ≤ (probePos L : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h2 : 0 ≤ K + 0 * (probePos L : ℝ) := by positivity
    rw [max_eq_right h0, max_eq_left h1, max_eq_left h2]
    dsimp only [K]
    nlinarith

/-! ## Section 5: Wide-Network Deterministic Sub-`exp(√m)` Freeze Theorem -/

/-- Squared Euclidean parameter norm `‖θ‖² = ∑_j (a_j² + ‖u_j‖²)`. -/
def paramNormSq {m : ℕ} (θ : Params m) : ℝ :=
  ∑ j : Fin m, (θ.a j ^ 2 + dot3 (θ.u j) (θ.u j))

lemma paramNormSq_nonneg {m : ℕ} (θ : Params m) : 0 ≤ paramNormSq θ := by
  unfold paramNormSq
  apply sum_nonneg; intro j _
  exact add_nonneg (sq_nonneg _) (dot3_self_nonneg _)

/-- Feature squared-norm bound on `S_+ ∪ {x*}`: `‖x‖² ≤ 1 + 2 L²`. -/
lemma dot3_feat_le {L p c : ℕ} (hp : p ≤ L) (hc : c ≤ L) :
    dot3 (xFeat p c) (xFeat p c) ≤ 1 + 2 * (L : ℝ) ^ 2 := by
  unfold dot3 xFeat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul]
  have hp' : (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hp
  have hc' : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hc
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  nlinarith

/-- Cauchy-Schwarz in `ℝ³`: `|dot3 u x| ≤ √(dot3 u u) √(dot3 x x)`. -/
lemma abs_dot3_le (u x : Fin 3 → ℝ) :
    |dot3 u x| ≤ Real.sqrt (dot3 u u) * Real.sqrt (dot3 x x) := by
  rw [← Real.sqrt_mul (dot3_self_nonneg u)]
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold dot3
  nlinarith [sq_nonneg (u 0 * x 1 - u 1 * x 0),
             sq_nonneg (u 0 * x 2 - u 2 * x 0),
             sq_nonneg (u 1 * x 2 - u 2 * x 1)]

/-- Per-unit one-step displacement bounds whenever all training logits satisfy `|f_θ(x)| ≥ μ`. -/
lemma wide_step_unit_bounds {m L : ℕ} (hL : 1 ≤ L) {ε η μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (θ : Params m)
    (hlarge : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → μ ≤ |netOut θ (xFeat p c)|) (j : Fin m) :
    let M := Real.sqrt (1 + 2 * (L : ℝ) ^ 2)
    let α := 2 * (L : ℝ) * η * M * Real.exp (-μ)
    let Δa := (pgStep L ε η θ).a j - θ.a j
    let Δu : Fin 3 → ℝ := fun d => (pgStep L ε η θ).u j d - θ.u j d
    |Δa| ≤ α * Real.sqrt (dot3 (θ.u j) (θ.u j)) ∧
    Real.sqrt (dot3 Δu Δu) ≤ α * |θ.a j| := by
  intro M α Δa Δu
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hMsq : M ^ 2 = 1 + 2 * (L : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hGsum : ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      (if p = c then 0 else |logitGrad L ε θ c p|) ≤ 2 * (L : ℝ) * Real.exp (-μ) := by
    calc ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGrad L ε θ c p|)
        = ∑ c ∈ Icc 1 L, coinWeight L ε c *
            ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGradCoin L (policyR θ c) c p|) := by
          apply sum_congr rfl; intro c hc
          rw [mul_sum]
          apply sum_congr rfl; intro p _
          split_ifs
          · simp
          · unfold logitGrad
            rw [abs_mul, abs_of_nonneg (coinWeight_nonneg hL hε0 hε1 c)]
      _ ≤ ∑ c ∈ Icc 1 L, coinWeight L ε c * (2 * (L : ℝ) * Real.exp (-μ)) := by
          apply sum_le_sum; intro c hc
          apply mul_le_mul_of_nonneg_left _ (coinWeight_nonneg hL hε0 hε1 c)
          exact sum_abs_logitGradCoin_le c (fun p hp hpc => hlarge c hc p (by have := mem_range.mp hp; omega) hpc)
      _ = 2 * (L : ℝ) * Real.exp (-μ) := by
          rw [← sum_mul, sum_coinWeight hL ε, one_mul]
  have hΔa_eq : Δa = η * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      if p = c then 0 else logitGrad L ε θ c p * relu (dot3 (θ.u j) (xFeat p c)) := by
    simp [Δa, pgStep]
  have hΔu_eq : ∀ d, Δu d = η * θ.a j * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      if p = c then 0 else logitGrad L ε θ c p * reluDeriv (dot3 (θ.u j) (xFeat p c)) * xFeat p c d := by
    intro d; simp [Δu, pgStep]
  constructor
  · rw [hΔa_eq, abs_mul, abs_of_nonneg hη]
    calc η * |∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1), _|
        ≤ η * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
            |if p = c then 0 else logitGrad L ε θ c p * relu (dot3 (θ.u j) (xFeat p c))| := by
          apply mul_le_mul_of_nonneg_left _ hη
          exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _)
      _ ≤ η * ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
            (if p = c then 0 else |logitGrad L ε θ c p|) *
              (M * Real.sqrt (dot3 (θ.u j) (θ.u j))) := by
          apply mul_le_mul_of_nonneg_left _ hη
          apply sum_le_sum; intro c hc
          apply sum_le_sum; intro p hp
          split_ifs with hpc
          · simp
          · rw [abs_mul]
            have hrel_nn : 0 ≤ relu (dot3 (θ.u j) (xFeat p c)) := le_max_right _ _
            rw [abs_of_nonneg hrel_nn]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            have hrel : relu (dot3 (θ.u j) (xFeat p c)) ≤ |dot3 (θ.u j) (xFeat p c)| :=
              max_le (le_abs_self _) (abs_nonneg _)
            have hcs := abs_dot3_le (θ.u j) (xFeat p c)
            have hxm : Real.sqrt (dot3 (xFeat p c) (xFeat p c)) ≤ M :=
              Real.sqrt_le_sqrt (dot3_feat_le (by have := mem_range.mp hp; omega) (mem_Icc.mp hc).2)
            nlinarith [Real.sqrt_nonneg (dot3 (θ.u j) (θ.u j))]
      _ ≤ α * Real.sqrt (dot3 (θ.u j) (θ.u j)) := by
          have hfac : ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
              (if p = c then 0 else |logitGrad L ε θ c p|) *
                (M * Real.sqrt (dot3 (θ.u j) (θ.u j))) =
              (∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGrad L ε θ c p|)) *
                (M * Real.sqrt (dot3 (θ.u j) (θ.u j))) := by
            rw [sum_mul]; apply sum_congr rfl; intro c _; rw [sum_mul]
          rw [hfac]
          have hnn : 0 ≤ η * (M * Real.sqrt (dot3 (θ.u j) (θ.u j))) := by positivity
          have : η * ((∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGrad L ε θ c p|)) *
              (M * Real.sqrt (dot3 (θ.u j) (θ.u j)))) ≤
              η * ((2 * (L : ℝ) * Real.exp (-μ)) * (M * Real.sqrt (dot3 (θ.u j) (θ.u j)))) := by
            nlinarith
          linarith
  · set v : Fin 3 → ℝ := fun d => ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
      if p = c then 0 else logitGrad L ε θ c p * reluDeriv (dot3 (θ.u j) (xFeat p c)) * xFeat p c d
    have hv_norm : dot3 v v ≤ (2 * (L : ℝ) * Real.exp (-μ) * M) ^ 2 := by
      set G := ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1), (if p = c then 0 else |logitGrad L ε θ c p|)
      have hG0 : 0 ≤ G := sum_nonneg fun c _ => sum_nonneg fun p _ => by split_ifs <;> positivity
      have hcoord : ∀ (d : Fin 3) (B : ℝ), 0 ≤ B →
          (∀ c ∈ Icc 1 L, ∀ p ∈ range (L + 1), |xFeat p c d| ≤ B) →
          |v d| ≤ G * B := by
        intro d B hB hbd
        calc |v d|
            ≤ ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
                |if p = c then 0 else logitGrad L ε θ c p *
                  reluDeriv (dot3 (θ.u j) (xFeat p c)) * xFeat p c d| :=
              le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _)
          _ ≤ ∑ c ∈ Icc 1 L, ∑ p ∈ range (L + 1),
                (if p = c then 0 else |logitGrad L ε θ c p|) * B := by
              apply sum_le_sum; intro c hc
              apply sum_le_sum; intro p hp
              split_ifs with hpc
              · simp
              · rw [abs_mul, abs_mul]
                have hrd : |reluDeriv (dot3 (θ.u j) (xFeat p c))| ≤ 1 := by
                  unfold reluDeriv; split_ifs <;> norm_num
                have hx := hbd c hc p hp
                have h1 : |logitGrad L ε θ c p| * |reluDeriv (dot3 (θ.u j) (xFeat p c))| ≤
                    |logitGrad L ε θ c p| := by
                  nlinarith [abs_nonneg (logitGrad L ε θ c p), abs_nonneg (reluDeriv (dot3 (θ.u j) (xFeat p c)))]
                exact mul_le_mul h1 hx (abs_nonneg _) (abs_nonneg _)
          _ = G * B := by rw [sum_mul]; apply sum_congr rfl; intro c _; rw [sum_mul]
      have hv0 : |v 0| ≤ G * 1 := hcoord 0 1 zero_le_one (fun c _ p _ => by
        have : xFeat p c 0 = 1 := rfl; rw [this]; norm_num)
      have hv1 : |v 1| ≤ G * (L : ℝ) := hcoord 1 (L : ℝ) (Nat.cast_nonneg L) (fun c _ p hp => by
        have : xFeat p c 1 = (p : ℝ) := rfl; rw [this, abs_of_nonneg (Nat.cast_nonneg p)]
        exact_mod_cast (show p ≤ L by have := mem_range.mp hp; omega))
      have hv2 : |v 2| ≤ G * (L : ℝ) := hcoord 2 (L : ℝ) (Nat.cast_nonneg L) (fun c hc p _ => by
        have : xFeat p c 2 = (c : ℝ) := rfl; rw [this, abs_of_nonneg (Nat.cast_nonneg c)]
        exact_mod_cast (mem_Icc.mp hc).2)
      have hsq0 : v 0 * v 0 ≤ (G * 1) ^ 2 := by
        have : |v 0| ^ 2 ≤ (G * 1) ^ 2 := by nlinarith [abs_nonneg (v 0)]
        rw [sq_abs] at this; nlinarith
      have hsq1 : v 1 * v 1 ≤ (G * (L : ℝ)) ^ 2 := by
        have : |v 1| ^ 2 ≤ (G * (L : ℝ)) ^ 2 := by nlinarith [abs_nonneg (v 1)]
        rw [sq_abs] at this; nlinarith
      have hsq2 : v 2 * v 2 ≤ (G * (L : ℝ)) ^ 2 := by
        have : |v 2| ^ 2 ≤ (G * (L : ℝ)) ^ 2 := by nlinarith [abs_nonneg (v 2)]
        rw [sq_abs] at this; nlinarith
      have hdot : dot3 v v ≤ G ^ 2 * M ^ 2 := by
        unfold dot3; rw [hMsq]; nlinarith
      have hGsq : G ^ 2 ≤ (2 * (L : ℝ) * Real.exp (-μ)) ^ 2 := by nlinarith
      nlinarith [sq_nonneg M]
    have hΔu_sq : dot3 Δu Δu = (η * θ.a j) ^ 2 * dot3 v v := by
      unfold dot3; rw [hΔu_eq 0, hΔu_eq 1, hΔu_eq 2]; ring
    rw [hΔu_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg hη]
    have hv_sqrt : Real.sqrt (dot3 v v) ≤ 2 * (L : ℝ) * Real.exp (-μ) * M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (L : ℝ) * Real.exp (-μ) * M)]
      exact Real.sqrt_le_sqrt hv_norm
    have : η * |θ.a j| * Real.sqrt (dot3 v v) ≤ η * |θ.a j| * (2 * (L : ℝ) * Real.exp (-μ) * M) :=
      mul_le_mul_of_nonneg_left hv_sqrt (mul_nonneg hη (abs_nonneg _))
    linarith

/-- One-step parameter growth and logit perturbation bound whenever all training logits
    satisfy `|f_θ(x)| ≥ μ`. -/
theorem wide_step_norm_and_logit_bound {m L : ℕ} (hL : 1 ≤ L) {ε η μ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (θ : Params m)
    (hlarge : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → μ ≤ |netOut θ (xFeat p c)|) :
    let M := Real.sqrt (1 + 2 * (L : ℝ) ^ 2)
    let α := 2 * (L : ℝ) * η * M * Real.exp (-μ)
    paramNormSq (pgStep L ε η θ) ≤ (1 + α) ^ 2 * paramNormSq θ ∧
    (∀ p c, p ≤ L → c ≤ L →
      |netOut (pgStep L ε η θ) (xFeat p c) - netOut θ (xFeat p c)| ≤
        M * α * (2 + α) * paramNormSq θ) := by
  intro M α
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hα0 : 0 ≤ α := by positivity
  have hunit := fun j => wide_step_unit_bounds hL hε0 hε1 hη θ hlarge j
  -- Assemble both norm growth and logit perturbation from `hunit`!
  constructor
  · unfold paramNormSq
    rw [mul_sum]
    apply sum_le_sum; intro j _
    obtain ⟨hΔa, hΔu⟩ := hunit j
    set a := θ.a j
    set nu := Real.sqrt (dot3 (θ.u j) (θ.u j))
    have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
    have hnu2 : nu ^ 2 = dot3 (θ.u j) (θ.u j) := Real.sq_sqrt (dot3_self_nonneg _)
    set Δa := (pgStep L ε η θ).a j - a
    set Δu : Fin 3 → ℝ := fun d => (pgStep L ε η θ).u j d - θ.u j d
    have hΔu0 : 0 ≤ Real.sqrt (dot3 Δu Δu) := Real.sqrt_nonneg _
    have hΔu2 : (Real.sqrt (dot3 Δu Δu)) ^ 2 = dot3 Δu Δu := Real.sq_sqrt (dot3_self_nonneg _)
    have ha'_sq : (pgStep L ε η θ).a j ^ 2 ≤ (|a| + α * nu) ^ 2 := by
      have : |(pgStep L ε η θ).a j| ≤ |a| + α * nu := by
        calc |(pgStep L ε η θ).a j| = |a + Δa| := by congr 1; ring
          _ ≤ |a| + |Δa| := abs_add_le _ _
          _ ≤ |a| + α * nu := by linarith
      nlinarith [abs_nonneg ((pgStep L ε η θ).a j), sq_abs ((pgStep L ε η θ).a j)]
    have hu'_sq : dot3 ((pgStep L ε η θ).u j) ((pgStep L ε η θ).u j) ≤ (nu + α * |a|) ^ 2 := by
      have hexp : dot3 ((pgStep L ε η θ).u j) ((pgStep L ε η θ).u j) =
          dot3 (θ.u j) (θ.u j) + 2 * dot3 (θ.u j) Δu + dot3 Δu Δu := by
        unfold dot3 Δu; ring
      have hcs : dot3 (θ.u j) Δu ≤ nu * Real.sqrt (dot3 Δu Δu) :=
        le_trans (le_abs_self _) (abs_dot3_le (θ.u j) Δu)
      rw [hexp, ← hnu2, ← hΔu2]
      nlinarith
    have hcomb : (|a| + α * nu) ^ 2 + (nu + α * |a|) ^ 2 ≤ (1 + α) ^ 2 * (a ^ 2 + nu ^ 2) := by
      have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
      have h1 : (|a| + α * nu) ^ 2 + (nu + α * |a|) ^ 2 =
          (1 + α ^ 2) * (a ^ 2 + nu ^ 2) + 4 * α * |a| * nu := by
        linear_combination (1 + α ^ 2) * hsqa
      have hcs_an : 2 * |a| * nu ≤ a ^ 2 + nu ^ 2 := by
        nlinarith [sq_nonneg (|a| - nu), hsqa]
      rw [h1]
      nlinarith
    rw [← hnu2]
    linarith
  · intro p c hpL hcL
    unfold netOut
    rw [← sum_sub_distrib]
    calc |∑ j : Fin m, _|
        ≤ ∑ j : Fin m, |(pgStep L ε η θ).a j * relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
            θ.a j * relu (dot3 (θ.u j) (xFeat p c))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, M * α * (2 + α) * (θ.a j ^ 2 + dot3 (θ.u j) (θ.u j)) := by
          apply sum_le_sum; intro j _
          obtain ⟨hΔa, hΔu⟩ := hunit j
          set a := θ.a j
          set a' := (pgStep L ε η θ).a j
          set Δa := a' - a
          set Δu : Fin 3 → ℝ := fun d => (pgStep L ε η θ).u j d - θ.u j d
          set nu := Real.sqrt (dot3 (θ.u j) (θ.u j))
          have hnu0 : 0 ≤ nu := Real.sqrt_nonneg _
          have hnu2 : nu ^ 2 = dot3 (θ.u j) (θ.u j) := Real.sq_sqrt (dot3_self_nonneg _)
          have hxm : Real.sqrt (dot3 (xFeat p c) (xFeat p c)) ≤ M :=
            Real.sqrt_le_sqrt (dot3_feat_le hpL hcL)
          have hrew : a' * relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
              a * relu (dot3 (θ.u j) (xFeat p c)) =
              Δa * relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) +
              a * (relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
                   relu (dot3 (θ.u j) (xFeat p c))) := by ring
          rw [hrew]
          have htri := abs_add_le
            (Δa * relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)))
            (a * (relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
                  relu (dot3 (θ.u j) (xFeat p c))))
          rw [abs_mul, abs_mul] at htri
          have hrelu_lip : |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
              relu (dot3 (θ.u j) (xFeat p c))| ≤ |dot3 Δu (xFeat p c)| := by
            have hdiff : dot3 ((pgStep L ε η θ).u j) (xFeat p c) - dot3 (θ.u j) (xFeat p c) =
                dot3 Δu (xFeat p c) := by unfold dot3 Δu; ring
            rw [← hdiff]
            unfold relu
            rw [abs_le]
            rcases le_total (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) 0 with h1 | h1 <;>
            rcases le_total (dot3 (θ.u j) (xFeat p c)) 0 with h2 | h2 <;>
            simp [h1, h2] <;>
            constructor <;> linarith [le_abs_self (dot3 ((pgStep L ε η θ).u j) (xFeat p c) - dot3 (θ.u j) (xFeat p c)),
              neg_le_abs (dot3 ((pgStep L ε η θ).u j) (xFeat p c) - dot3 (θ.u j) (xFeat p c))]
          have hdot_du : |dot3 Δu (xFeat p c)| ≤ M * α * |a| := by
            have hcs := abs_dot3_le Δu (xFeat p c)
            nlinarith [Real.sqrt_nonneg (dot3 Δu Δu), Real.sqrt_nonneg (dot3 (xFeat p c) (xFeat p c))]
          have hrel_u' : |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c))| ≤ M * (nu + α * |a|) := by
            rw [abs_of_nonneg (le_max_right _ _)]
            have hrel : relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) ≤
                |dot3 ((pgStep L ε η θ).u j) (xFeat p c)| := max_le (le_abs_self _) (abs_nonneg _)
            have hsplit : dot3 ((pgStep L ε η θ).u j) (xFeat p c) =
                dot3 (θ.u j) (xFeat p c) + dot3 Δu (xFeat p c) := by unfold dot3 Δu; ring
            have htri2 : |dot3 ((pgStep L ε η θ).u j) (xFeat p c)| ≤
                |dot3 (θ.u j) (xFeat p c)| + |dot3 Δu (xFeat p c)| := by
              rw [hsplit]; exact abs_add_le _ _
            have hcs1 : |dot3 (θ.u j) (xFeat p c)| ≤ M * nu := by
              have := abs_dot3_le (θ.u j) (xFeat p c)
              nlinarith [Real.sqrt_nonneg (dot3 (xFeat p c) (xFeat p c))]
            linarith
          have ht1 : |Δa| * |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c))| ≤
              M * α * nu * (nu + α * |a|) := by
            have hnn1 : 0 ≤ |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c))| := abs_nonneg _
            have hnn2 : 0 ≤ α * nu := by positivity
            nlinarith
          have ht2 : |a| * |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
              relu (dot3 (θ.u j) (xFeat p c))| ≤ M * α * a ^ 2 := by
            have : |a| * |relu (dot3 ((pgStep L ε η θ).u j) (xFeat p c)) -
                relu (dot3 (θ.u j) (xFeat p c))| ≤ |a| * (M * α * |a|) :=
              mul_le_mul_of_nonneg_left (le_trans hrelu_lip hdot_du) (abs_nonneg a)
            rw [show |a| * (M * α * |a|) = M * α * |a| ^ 2 by ring, sq_abs] at this
            exact this
          have hfin : M * α * nu * (nu + α * |a|) + M * α * a ^ 2 ≤
              M * α * (2 + α) * (a ^ 2 + nu ^ 2) := by
            have hsqa : |a| ^ 2 = a ^ 2 := sq_abs a
            have hcs_an : 2 * |a| * nu ≤ a ^ 2 + nu ^ 2 := by
              nlinarith [sq_nonneg (|a| - nu), hsqa]
            have hnn : 0 ≤ M * α := by positivity
            have hnn2 : 0 ≤ M * α * α := by positivity
            nlinarith [sq_nonneg a, sq_nonneg nu]
          rw [← hnu2]
          linarith
      _ = M * α * (2 + α) * paramNormSq θ := by rw [← mul_sum]; rfl

/-- Deterministic wide-network freeze theorem: if all initial training logits have
    `|f_{θ_0}(x)| ≥ 2μ`, `‖θ_0‖² ≤ R²`, `α T ≤ 1/4`, and `6 M α R² T ≤ μ`, then for
    every `k ≤ T`, every training logit stays `≥ μ` with unchanged sign, and
    `|F_ε(θ_k) - F_∞(ε, sgn f_{θ_0})| ≤ 2L · e^{-μ}`. -/
theorem wide_freeze_theorem {m L T : ℕ} (hL : 1 ≤ L) {ε η μ R2 : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 ≤ η) (hμ : 0 < μ) (hR2 : 0 ≤ R2)
    (θ0 : Params m)
    (hinit_logit : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → 2 * μ ≤ |netOut θ0 (xFeat p c)|)
    (hinit_norm : paramNormSq θ0 ≤ R2)
    (hT_small : (2 * (L : ℝ) * η * Real.sqrt (1 + 2 * (L : ℝ) ^ 2) * Real.exp (-μ)) * (T : ℝ) ≤ 1 / 4)
    (hdrift_small :
      6 * Real.sqrt (1 + 2 * (L : ℝ) ^ 2) *
        (2 * (L : ℝ) * η * Real.sqrt (1 + 2 * (L : ℝ) ^ 2) * Real.exp (-μ)) *
        R2 * (T : ℝ) ≤ μ) :
    ∀ k ≤ T,
      let θk := pgTraj L ε η θ0 k
      paramNormSq θk ≤ 2 * R2 ∧
      (∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
        |netOut θk (xFeat p c) - netOut θ0 (xFeat p c)| ≤
          6 * Real.sqrt (1 + 2 * (L : ℝ) ^ 2) *
            (2 * (L : ℝ) * η * Real.sqrt (1 + 2 * (L : ℝ) ^ 2) * Real.exp (-μ)) *
            R2 * (k : ℝ)) ∧
      (∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c → μ ≤ |netOut θk (xFeat p c)|) ∧
      |fail L ε θk - detFail L ε θ0| ≤ 2 * (L : ℝ) * Real.exp (-μ) := by
  set M := Real.sqrt (1 + 2 * (L : ℝ) ^ 2)
  set α := 2 * (L : ℝ) * η * M * Real.exp (-μ)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hα0 : 0 ≤ α := by positivity
  -- Helper: `(1 + α)^(2k) ≤ exp(2 α k) ≤ exp(1/2) < 2` for `α k ≤ 1/4`
  have hpow_le_two : ∀ k ≤ T, (1 + α) ^ (2 * k) ≤ 2 := by
    intro k hk
    have hak : α * (k : ℝ) ≤ 1 / 4 := by
      have : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk
      nlinarith
    have h1 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    have h2 : (1 + α) ^ (2 * k) ≤ (Real.exp α) ^ (2 * k) :=
      pow_le_pow_left₀ (by linarith) h1 (2 * k)
    have h3 : (Real.exp α) ^ (2 * k) = Real.exp ((2 * k : ℕ) * α) := by
      rw [← Real.exp_nat_mul]
    rw [h3] at h2
    have h4 : ((2 * k : ℕ) : ℝ) * α ≤ 1 / 2 := by push_cast; linarith
    have h5 : Real.exp (((2 * k : ℕ) : ℝ) * α) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr h4
    -- `exp(1/2) ≤ 2` since `1/2 = 1 + (-1/2) ≤ exp(-1/2) = (exp(1/2))⁻¹`!
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
            ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 hpos.le
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      linarith
    linarith
  -- Main induction proving the stronger norm bound `paramNormSq θk ≤ (1 + α)^(2k) * R2`
  have hind : ∀ k ≤ T,
      let θk := pgTraj L ε η θ0 k
      paramNormSq θk ≤ (1 + α) ^ (2 * k) * R2 ∧
      (∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
        |netOut θk (xFeat p c) - netOut θ0 (xFeat p c)| ≤ 6 * M * α * R2 * (k : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pgTraj, mul_zero, pow_zero, one_mul, Nat.cast_zero, sub_self, abs_zero]
      exact ⟨hinit_norm, fun _ _ _ _ _ => le_rfl⟩
    | succ k ih =>
      intro hkT
      have hk_le : k ≤ T := by omega
      obtain ⟨hnorm_k, hdrift_k⟩ := ih hk_le
      have hnorm_k2 : paramNormSq (pgTraj L ε η θ0 k) ≤ 2 * R2 := by
        have hp2 := hpow_le_two k hk_le
        nlinarith
      have hlarge_k : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
          μ ≤ |netOut (pgTraj L ε η θ0 k) (xFeat p c)| := by
        intro c hc p hpL hpc
        have h0 := hinit_logit c hc p hpL hpc
        have hd := hdrift_k c hc p hpL hpc
        have hk_real : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hk_le
        have hdk : 6 * M * α * R2 * (k : ℝ) ≤ μ := by
          have : 6 * M * α * R2 * (k : ℝ) ≤ 6 * M * α * R2 * (T : ℝ) := by
            have hnn : 0 ≤ 6 * M * α * R2 := by positivity
            nlinarith
          linarith
        have htri := abs_sub_abs_le_abs_sub (netOut θ0 (xFeat p c)) (netOut (pgTraj L ε η θ0 k) (xFeat p c))
        rw [abs_sub_comm] at htri
        linarith
      obtain ⟨hstep_norm, hstep_logit⟩ :=
        wide_step_norm_and_logit_bound hL hε0 hε1 hη (pgTraj L ε η θ0 k) hlarge_k
      have hα_le : α ≤ 1 / 4 := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
        nlinarith
      constructor
      · simp only [pgTraj]
        calc paramNormSq (pgStep L ε η (pgTraj L ε η θ0 k))
            ≤ (1 + α) ^ 2 * paramNormSq (pgTraj L ε η θ0 k) := hstep_norm
          _ ≤ (1 + α) ^ 2 * ((1 + α) ^ (2 * k) * R2) :=
              mul_le_mul_of_nonneg_left hnorm_k (sq_nonneg _)
          _ = (1 + α) ^ (2 * (k + 1)) * R2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      · intro c hc p hpL hpc
        simp only [pgTraj]
        have hprev := hdrift_k c hc p hpL hpc
        have hcur := hstep_logit p c hpL (mem_Icc.mp hc).2
        have hstep_le : M * α * (2 + α) * paramNormSq (pgTraj L ε η θ0 k) ≤ 6 * M * α * R2 := by
          have h1 : M * α * (2 + α) * paramNormSq (pgTraj L ε η θ0 k) ≤
              M * α * (2 + α) * (2 * R2) :=
            mul_le_mul_of_nonneg_left hnorm_k2 (by positivity)
          have h2 : M * α * (2 + α) * (2 * R2) ≤ M * α * 3 * (2 * R2) := by
            have : 0 ≤ M * α * (2 * R2) := by positivity
            nlinarith
          linarith
        have htri : |netOut (pgStep L ε η (pgTraj L ε η θ0 k)) (xFeat p c) - netOut θ0 (xFeat p c)| ≤
            |netOut (pgStep L ε η (pgTraj L ε η θ0 k)) (xFeat p c) - netOut (pgTraj L ε η θ0 k) (xFeat p c)| +
            |netOut (pgTraj L ε η θ0 k) (xFeat p c) - netOut θ0 (xFeat p c)| := by
          have := abs_add_le
            (netOut (pgStep L ε η (pgTraj L ε η θ0 k)) (xFeat p c) - netOut (pgTraj L ε η θ0 k) (xFeat p c))
            (netOut (pgTraj L ε η θ0 k) (xFeat p c) - netOut θ0 (xFeat p c))
          simpa using this
        push_cast
        linarith
  -- Deduce all four conclusions from `hind`!
  intro k hkT
  obtain ⟨hnorm_k, hdrift_k⟩ := hind k hkT
  have hnorm_k2 : paramNormSq (pgTraj L ε η θ0 k) ≤ 2 * R2 := by
    have := hpow_le_two k hkT
    nlinarith
  have hlarge_k : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
      μ ≤ |netOut (pgTraj L ε η θ0 k) (xFeat p c)| := by
    intro c hc p hpL hpc
    have h0 := hinit_logit c hc p hpL hpc
    have hd := hdrift_k c hc p hpL hpc
    have hk_real : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hkT
    have hdk : 6 * M * α * R2 * (k : ℝ) ≤ μ := by
      have : 6 * M * α * R2 * (k : ℝ) ≤ 6 * M * α * R2 * (T : ℝ) := by
        have : 0 ≤ 6 * M * α * R2 := by positivity
        nlinarith
      linarith
    have htri := abs_sub_abs_le_abs_sub (netOut θ0 (xFeat p c)) (netOut (pgTraj L ε η θ0 k) (xFeat p c))
    rw [abs_sub_comm] at htri
    linarith
  -- Same sign on every training state ⇒ `detFail (θk) = detFail (θ0)`!
  have hdet_eq : detFail L ε (pgTraj L ε η θ0 k) = detFail L ε θ0 := by
    have hsgn : ∀ c ∈ Icc 1 L, ∀ p ≤ L, p ≠ c →
        detR (pgTraj L ε η θ0 k) c p = detR θ0 c p := by
      intro c hc p hpL hpc
      unfold detR
      have h0 := hinit_logit c hc p hpL hpc
      have hd := hdrift_k c hc p hpL hpc
      have hk_real : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast hkT
      have hdk : 6 * M * α * R2 * (k : ℝ) ≤ μ := by
        have : 6 * M * α * R2 * (k : ℝ) ≤ 6 * M * α * R2 * (T : ℝ) := by
          have : 0 ≤ 6 * M * α * R2 := by positivity
          nlinarith
        linarith
      have hdiff_le : |netOut (pgTraj L ε η θ0 k) (xFeat p c) - netOut θ0 (xFeat p c)| ≤ μ :=
        le_trans hd hdk
      rcases lt_or_ge 0 (netOut θ0 (xFeat p c)) with hpos | hnonpos
      · rw [abs_of_pos hpos] at h0
        have hpos_k : 0 < netOut (pgTraj L ε η θ0 k) (xFeat p c) := by
          linarith [(abs_le.mp hdiff_le).1]
        rw [if_pos hpos_k, if_pos hpos]
      · rw [abs_of_nonpos hnonpos] at h0
        have hneg_k : netOut (pgTraj L ε η θ0 k) (xFeat p c) < 0 := by
          linarith [(abs_le.mp hdiff_le).2]
        rw [if_neg (not_lt.mpr hneg_k.le), if_neg (not_lt.mpr hnonpos)]
    unfold detFail
    congr 1
    apply sum_congr rfl; intro c hc
    congr 1; unfold retCoin; congr 1
    apply sum_congr rfl; intro p hp
    have hbel : ∀ h s, s ≤ L →
        bellmanV L (detR (pgTraj L ε η θ0 k) c) c h s = bellmanV L (detR θ0 c) c h s := by
      intro h
      induction h with
      | zero => intro s _; rfl
      | succ h ihh =>
        intro s hsL
        simp only [bellmanV]
        split_ifs with hsc
        · rfl
        · rw [hsgn c hc s hsL hsc,
              ihh (stepLeft s) (by unfold stepLeft; omega),
              ihh (stepRight L s) (by unfold stepRight; omega)]
    exact hbel (2 * L) p (by have := mem_range.mp hp; omega)
  have hcouple := single_policy_coupling_bound hL hε0 hε1 hμ (pgTraj L ε η θ0 k) hlarge_k
  rw [hdet_eq] at hcouple
  exact ⟨hnorm_k2, hdrift_k, hlarge_k, hcouple⟩

end MaisO88

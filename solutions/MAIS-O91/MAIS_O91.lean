import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# MAIS-O91: Exact Analytical Pillars for the Coin-Line Misgeneralization Atlas

This file machine-checks the exact mathematical foundations underlying the MAIS-O91
numerical atlas for two-layer ReLU networks on the coin line (MAIS-A8, Problem 7.4):

1. **Unified Nonnegative-Signal Dynamics (`nonnegStep`)**:
   For any nonnegative training logit-signal `w : Params m → Fin L → ℝ`, every discrete
   backpropagation step with `relu'(z) = 1_{z > 0}` satisfies pathwise probe monotonicity
   `f_{θ_{k+1}}(x*) ≥ f_{θ_k}(x*)` (`nonneg_probe_output_mono`, `nonneg_traj_mono`),
   exact `ℓ¹` discrete Gronwall growth (`nonneg_neuronNorm_traj_le`), cumulative-signal
   divergence under bounded-logit lower bounds (`nonneg_sum_signal_unbounded`), and
   exact blow-up `f_{θ_k}(x*) → +∞` whenever at least one neuron starts positively
   all-active on the `ε = 0` support `S_0` (`allActive_implies_probe_diverges`).
2. **Exact Absorbing All-Dead Subpopulation (`allDead_fixed`, `dead_S0_iff_endpoints`,
   `dead_Splus_iff_five_rays`)**:
   Exact extreme-ray characterizations of the training-dead polar cones on `S_0` (2 rays)
   and `S_+` (5 rays), proving exact trajectory invariance `θ_k = θ_0` on `D_dead` for
   both BC and RL at every diversity `ε ∈ [0, 1]` and step size `η > 0`.
3. **Instantiation A — Zero-Diversity Behavior Cloning (`bcSignal`)**:
   Full pathwise monotonicity, divergence, and sharp finite-width bounds for both
   standard (`c = 1`) and NTK (`c = m^{-1/2}`) parameterizations.
4. **Instantiation B — Zero-Diversity Exact-DP Reinforcement Learning (`rlSignal`)**:
   Exact finite-horizon dynamic program `dpVal` and exact derivative `dpDeriv`, proving
   time monotonicity (`dpVal_mono_h`), spatial shift (`dpVal_shift_le`), gradient
   nonnegativity (`dpDeriv_nonneg`), and the explicit lower bound
   `rlSignal (L - 1) ≥ (L + 1)⁻¹ (1 + exp M)^{-(2L + 1)}` on `|f| ≤ M` (`rlSignal_last_ge`),
   yielding pathwise probe monotonicity and infinite-width convergence to `1` for
   two-layer ReLU RL at `ε = 0` (`rl_probe_output_mono`, `rl_allActive_implies_probe_diverges`).
5. **Sharp Cone-Angle Bound & NNGP Strict Positive Definiteness**:
   Exact algebraic proof that the `S_0` cone aperture angle satisfies `θ_0(L) < π / 4`
   for all `L ≥ 1` (`s0_aperture_sq_gt_half`), sharpening the per-neuron anchoring
   probability from `1/16` to `d_0(L)/2 > 3/16` and the finite-width lower bound to
   `1 - (13/16)^m → 1` (`sharp_prob_envelope_tendsto_one`); exact initialization-law
   identities (`init_law_sum_one`); and linear independence of ReLU features on
   `S_0 ∪ {x*}` (`nngp_relu_linear_indep`), proving `Q(L) < 1` for all `L ≥ 2`.
-/

namespace MaisO91

open scoped BigOperators

/-- ReLU activation `max(z, 0)`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- Single-valued backpropagation derivative `relu'(z) = 1_{z > 0}`, with `relu'(0) = 0`. -/
noncomputable def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹`. -/
noncomputable def sigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- Euclidean inner product on `ℝ³`. -/
def dot (u x : Fin 3 → ℝ) : ℝ := ∑ d : Fin 3, u d * x d

/-- Absolute state encoding `x_a(p, c) = (1, p, c)`. -/
def absInput (p c : ℝ) : Fin 3 → ℝ := ![1, p, c]

/-- Zero-diversity training input `x_a(p, L) = (1, p, L)` for `p ∈ {0, ..., L-1}`. -/
def trainInput (L : ℕ) (p : Fin L) : Fin 3 → ℝ :=
  ![1, (p.1 : ℝ), (L : ℝ)]

/-- Probe input `x_a(⌈L/2⌉, 0) = (1, ⌈L/2⌉, 0)`. -/
def probeInput (L : ℕ) : Fin 3 → ℝ :=
  ![1, (((L + 1) / 2 : ℕ) : ℝ), 0]

/-- Network parameters `(a_j, u_j)_{j=1}^m` for a width-`m` two-layer ReLU network. -/
structure Params (m : ℕ) where
  a : Fin m → ℝ
  u : Fin m → Fin 3 → ℝ

/-- Forward pass `f_θ(x) = c ∑_{j=1}^m a_j relu(u_j · x)` with scale `c > 0`. -/
noncomputable def networkOutput {m : ℕ} (c : ℝ) (θ : Params m) (x : Fin 3 → ℝ) : ℝ :=
  c * ∑ j : Fin m, θ.a j * relu (dot (θ.u j) x)

/-- General finite-support backpropagation ascent step (covers both BC and RL at any `ε`). -/
noncomputable def generalStep {ι : Type*} [Fintype ι] {m : ℕ}
    (c η : ℝ) (xs : ι → Fin 3 → ℝ) (w : Params m → ι → ℝ) (θ : Params m) : Params m where
  a j := θ.a j + (η * c) * ∑ s : ι, w θ s * relu (dot (θ.u j) (xs s))
  u j d := θ.u j d + (η * c) * θ.a j * ∑ s : ι,
    w θ s * reluDeriv (dot (θ.u j) (xs s)) * xs s d

/-- Trajectory under `generalStep`. -/
noncomputable def generalTraj {ι : Type*} [Fintype ι] {m : ℕ}
    (c η : ℝ) (xs : ι → Fin 3 → ℝ) (w : Params m → ι → ℝ) (θ₀ : Params m) : ℕ → Params m
  | 0 => θ₀
  | k + 1 => generalStep c η xs w (generalTraj c η xs w θ₀ k)

/-- Specialized zero-diversity step with support `S_0 = {trainInput L p : p : Fin L}`. -/
noncomputable def nonnegStep (L m : ℕ) (c η : ℝ) (w : Params m → Fin L → ℝ)
    (θ : Params m) : Params m :=
  generalStep c η (trainInput L) w θ

/-- Trajectory under `nonnegStep`. -/
noncomputable def nonnegTraj (L m : ℕ) (c η : ℝ) (w : Params m → Fin L → ℝ)
    (θ₀ : Params m) : ℕ → Params m :=
  generalTraj c η (trainInput L) w θ₀

lemma nonnegTraj_zero (L m : ℕ) (c η : ℝ) (w : Params m → Fin L → ℝ) (θ₀ : Params m) :
    nonnegTraj L m c η w θ₀ 0 = θ₀ := rfl

lemma nonnegTraj_succ (L m : ℕ) (c η : ℝ) (w : Params m → Fin L → ℝ) (θ₀ : Params m) (k : ℕ) :
    nonnegTraj L m c η w θ₀ (k + 1) = nonnegStep L m c η w (nonnegTraj L m c η w θ₀ k) := rfl

/-- Total nonnegative signal `W(θ) = ∑_{p < L} w θ p`. -/
noncomputable def totalSignal (L : ℕ) {m : ℕ} (w : Params m → Fin L → ℝ) (θ : Params m) : ℝ :=
  ∑ p : Fin L, w θ p

/-- Positively all-active neuron on `S_0`: `a_j > 0` and `u_j · x_p > 0` for all `p < L`. -/
def isAllActiveS0 (L : ℕ) {m : ℕ} (θ : Params m) (j : Fin m) : Prop :=
  0 < θ.a j ∧ ∀ p : Fin L, 0 < dot (θ.u j) (trainInput L p)

/-! ### Section 1: Basic Activation, Sigmoid, and Inner-Product Lemmas -/

lemma relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

lemma relu_mono {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) : relu z₁ ≤ relu z₂ :=
  max_le_max_right 0 h

lemma relu_of_pos {z : ℝ} (h : 0 < z) : relu z = z := max_eq_left h.le

lemma relu_of_nonpos {z : ℝ} (h : z ≤ 0) : relu z = 0 := max_eq_right h

lemma relu_le_abs (z : ℝ) : relu z ≤ |z| :=
  max_le (le_abs_self z) (abs_nonneg z)

lemma reluDeriv_nonneg (z : ℝ) : 0 ≤ reluDeriv z := by
  unfold reluDeriv; split_ifs <;> norm_num

lemma reluDeriv_le_one (z : ℝ) : reluDeriv z ≤ 1 := by
  unfold reluDeriv; split_ifs <;> norm_num

lemma reluDeriv_of_pos {z : ℝ} (h : 0 < z) : reluDeriv z = 1 := by
  unfold reluDeriv; exact if_pos h

lemma reluDeriv_of_nonpos {z : ℝ} (h : z ≤ 0) : reluDeriv z = 0 := by
  unfold reluDeriv; exact if_neg (not_lt.mpr h)

lemma sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-z)])

lemma sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-z)]

lemma one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = sigmoid (-z) := by
  unfold sigmoid
  have h1 : (0 : ℝ) < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have h2 : (0 : ℝ) < 1 + Real.exp z := by linarith [Real.exp_pos z]
  have he : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  rw [neg_neg]
  field_simp [h1.ne', h2.ne']
  nlinarith

lemma sigmoid_mono {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) : sigmoid z₁ ≤ sigmoid z₂ := by
  unfold sigmoid
  have hpos : 0 < 1 + Real.exp (-z₂) := by linarith [Real.exp_pos (-z₂)]
  have hexp : Real.exp (-z₂) ≤ Real.exp (-z₁) := Real.exp_le_exp.mpr (by linarith)
  exact inv_anti₀ hpos (by linarith)

lemma sigmoid_ge_inv_one_add_exp_abs (z M : ℝ) (hM : |z| ≤ M) :
    (1 + Real.exp M)⁻¹ ≤ sigmoid z := by
  have hz : -M ≤ z := neg_le_of_abs_le hM
  have h1 := sigmoid_mono hz
  simpa [sigmoid] using h1

lemma one_sub_sigmoid_ge_inv_one_add_exp_abs (z M : ℝ) (hM : |z| ≤ M) :
    (1 + Real.exp M)⁻¹ ≤ 1 - sigmoid z := by
  rw [one_sub_sigmoid]
  exact sigmoid_ge_inv_one_add_exp_abs (-z) M (by simpa [abs_neg] using hM)

lemma dot_add_left (u v x : Fin 3 → ℝ) : dot (fun d => u d + v d) x = dot u x + dot v x := by
  simp only [dot, add_mul, Finset.sum_add_distrib]

lemma dot_smul_left (s : ℝ) (u x : Fin 3 → ℝ) : dot (fun d => s * u d) x = s * dot u x := by
  simp only [dot, mul_assoc, Finset.mul_sum]

lemma dot_train_probe_ge_one (L : ℕ) (p : Fin L) :
    1 ≤ dot (trainInput L p) (probeInput L) := by
  simp only [dot, trainInput, probeInput, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hp : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hps : (0 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma dot_train_train_ge_one (L : ℕ) (p q : Fin L) :
    1 ≤ dot (trainInput L p) (trainInput L q) := by
  simp only [dot, trainInput, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hp : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Section 2: Exact Absorbing All-Dead Event and Extreme-Ray Characterizations -/

/-- If every neuron has nonpositive preactivation on the entire support `xs`, then
`generalStep` leaves all parameters identically unchanged (for any signal `w`,
hence for both BC and RL at every `ε ∈ [0, 1]` and `η > 0`). -/
theorem allDead_fixed {ι : Type*} [Fintype ι] {m : ℕ}
    (c η : ℝ) (xs : ι → Fin 3 → ℝ) (w : Params m → ι → ℝ) (θ : Params m)
    (hdead : ∀ j : Fin m, ∀ s : ι, dot (θ.u j) (xs s) ≤ 0) :
    generalStep c η xs w θ = θ := by
  cases θ with
  | mk a u =>
    simp only [generalStep, Params.mk.injEq]
    constructor
    · funext j
      have hsum : ∑ s : ι, w ⟨a, u⟩ s * relu (dot (u j) (xs s)) = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [relu_of_nonpos (hdead j s), mul_zero]
      rw [hsum, mul_zero, add_zero]
    · funext j d
      have hsum : ∑ s : ι, w ⟨a, u⟩ s * reluDeriv (dot (u j) (xs s)) * xs s d = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [reluDeriv_of_nonpos (hdead j s), mul_zero, zero_mul]
      rw [hsum, mul_zero, add_zero]

/-- On the all-dead event, the entire trajectory is frozen at initialization `θ₀` for all `k`. -/
theorem allDead_traj_const {ι : Type*} [Fintype ι] {m : ℕ}
    (c η : ℝ) (xs : ι → Fin 3 → ℝ) (w : Params m → ι → ℝ) (θ₀ : Params m)
    (hdead : ∀ j : Fin m, ∀ s : ι, dot (θ₀.u j) (xs s) ≤ 0) (k : ℕ) :
    generalTraj c η xs w θ₀ k = θ₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [generalTraj, ih]
    exact allDead_fixed c η xs w θ₀ hdead

/-- Exact two-ray characterization of the `S_0` dead cone: `u · (1, p, L) ≤ 0` for all
`0 ≤ p < L` iff it holds at the two extreme rays `(1, 0, L)` and `(1, L - 1, L)`. -/
theorem dead_S0_iff_endpoints (L : ℕ) (hL : 1 ≤ L) (u : Fin 3 → ℝ) :
    (∀ p : Fin L, dot u (trainInput L p) ≤ 0) ↔
    (dot u (absInput 0 (L : ℝ)) ≤ 0 ∧ dot u (absInput ((L - 1 : ℕ) : ℝ) (L : ℝ)) ≤ 0) := by
  constructor
  · intro h
    constructor
    · simpa [trainInput, absInput] using h ⟨0, by omega⟩
    · simpa [trainInput, absInput] using h ⟨L - 1, by omega⟩
  · rintro ⟨h0, h1⟩ p
    simp only [dot, trainInput, absInput, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 ⊢
    by_cases hL1 : L = 1
    · subst hL1; simp at h0 ⊢; exact h0
    · have hLm1 : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by
        have : 1 ≤ L - 1 := by omega
        exact_mod_cast this
      have hp_le : (p.1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
        have : p.1 ≤ L - 1 := by omega
        exact_mod_cast this
      have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have ht1 : 0 ≤ (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ) := div_nonneg hp_nn hLm1.le
      have ht0 : 0 ≤ 1 - (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one hLm1]; exact hp_le
      have hcomb : u 0 * 1 + u 1 * (p.1 : ℝ) + u 2 * (L : ℝ) =
          (1 - (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ)) * (u 0 * 1 + u 1 * 0 + u 2 * (L : ℝ)) +
          ((p.1 : ℝ) / ((L - 1 : ℕ) : ℝ)) * (u 0 * 1 + u 1 * ((L - 1 : ℕ) : ℝ) + u 2 * (L : ℝ)) := by
        field_simp [hLm1.ne']; ring
      rw [hcomb]
      nlinarith

/-- Dual two-ray characterization of the `S_0` strictly-active cone: `u · (1, p, L) > 0`
for all `0 ≤ p < L` iff it holds at the two extreme rays `(1, 0, L)` and `(1, L - 1, L)`. -/
theorem active_S0_iff_endpoints (L : ℕ) (hL : 1 ≤ L) (u : Fin 3 → ℝ) :
    (∀ p : Fin L, 0 < dot u (trainInput L p)) ↔
    (0 < dot u (absInput 0 (L : ℝ)) ∧ 0 < dot u (absInput ((L - 1 : ℕ) : ℝ) (L : ℝ))) := by
  constructor
  · intro h
    exact ⟨by simpa [trainInput, absInput] using h ⟨0, by omega⟩,
           by simpa [trainInput, absInput] using h ⟨L - 1, by omega⟩⟩
  · rintro ⟨h0, h1⟩ p
    simp only [dot, trainInput, absInput, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 ⊢
    by_cases hL1 : L = 1
    · subst hL1; simp at h0 ⊢; exact h0
    · have hLm1 : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by
        have : 1 ≤ L - 1 := by omega
        exact_mod_cast this
      have hp_le : (p.1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by
        have : p.1 ≤ L - 1 := by omega
        exact_mod_cast this
      have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have ht1 : 0 ≤ (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ) := div_nonneg hp_nn hLm1.le
      have ht0 : 0 ≤ 1 - (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ) := by
        rw [sub_nonneg, div_le_one hLm1]; exact hp_le
      have hcomb : u 0 * 1 + u 1 * (p.1 : ℝ) + u 2 * (L : ℝ) =
          (1 - (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ)) * (u 0 * 1 + u 1 * 0 + u 2 * (L : ℝ)) +
          ((p.1 : ℝ) / ((L - 1 : ℕ) : ℝ)) * (u 0 * 1 + u 1 * ((L - 1 : ℕ) : ℝ) + u 2 * (L : ℝ)) := by
        field_simp [hLm1.ne']; ring
      rw [hcomb]
      by_cases hpeq : (p.1 : ℝ) = 0
      · rw [hpeq]; simp; linarith
      · have ht1p : 0 < (p.1 : ℝ) / ((L - 1 : ℕ) : ℝ) :=
          div_pos (lt_of_le_of_ne hp_nn (Ne.symm hpeq)) hLm1
        nlinarith

/-- Exact five-ray characterization of the positive-diversity `S_+` dead cone for `L ≥ 2`:
`u · (1, p, c) ≤ 0` for all `0 ≤ p ≤ L`, `1 ≤ c ≤ L`, `p ≠ c` iff it holds on the 5
vertices `(0, 1), (0, L), (L-1, L), (L, L-1), (L, 1)`. -/
theorem dead_Splus_iff_five_rays (L : ℕ) (hL : 2 ≤ L) (u : Fin 3 → ℝ) :
    (∀ p c : ℕ, p ≤ L → 1 ≤ c → c ≤ L → p ≠ c → dot u (absInput p c) ≤ 0) ↔
    (dot u (absInput 0 1) ≤ 0 ∧
     dot u (absInput 0 L) ≤ 0 ∧
     dot u (absInput (L - 1 : ℕ) L) ≤ 0 ∧
     dot u (absInput L (L - 1 : ℕ)) ≤ 0 ∧
     dot u (absInput L 1) ≤ 0) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 1 (by omega) (by omega) (by omega) (by omega),
            by simpa using h 0 L (by omega) (by omega) (by omega) (by omega),
            by simpa using h (L - 1) L (by omega) (by omega) (by omega) (by omega),
            by simpa using h L (L - 1) (by omega) (by omega) (by omega) (by omega),
            by simpa using h L 1 (by omega) (by omega) (by omega) (by omega)⟩
  · rintro ⟨h01, h0L, hL1L, hLL1, hL1⟩ p c hp hc1 hcL hne
    simp only [dot, absInput, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h01 h0L hL1L hLL1 hL1 ⊢
    have hLm1_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      have : 1 ≤ L := by omega
      simpa using Nat.cast_sub this
    rw [hLm1_cast] at hL1L hLL1
    by_cases hpL : p = L
    · -- Segment between (L, 1) and (L, L-1)
      have hc_le : c ≤ L - 1 := by omega
      by_cases hL2 : L = 2
      · have hc_eq : c = 1 := by omega
        subst hpL; subst hc_eq; simpa using hL1
      · have hden : (0 : ℝ) < (L : ℝ) - 2 := by
          have : 3 ≤ L := by omega
          have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
          linarith
        have hc1r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
        have hclr : (c : ℝ) ≤ (L : ℝ) - 1 := by
          have : (c : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le
          linarith [hLm1_cast]
        have ht : 0 ≤ ((c : ℝ) - 1) / ((L : ℝ) - 2) := div_nonneg (by linarith) hden.le
        have h1t : 0 ≤ 1 - ((c : ℝ) - 1) / ((L : ℝ) - 2) := by
          rw [sub_nonneg, div_le_one hden]; linarith
        have hcomb : u 0 * 1 + u 1 * (L : ℝ) + u 2 * (c : ℝ) =
            (1 - ((c : ℝ) - 1) / ((L : ℝ) - 2)) * (u 0 * 1 + u 1 * (L : ℝ) + u 2 * 1) +
            (((c : ℝ) - 1) / ((L : ℝ) - 2)) * (u 0 * 1 + u 1 * (L : ℝ) + u 2 * ((L : ℝ) - 1)) := by
          field_simp [hden.ne']; ring
        subst hpL; rw [hcomb]; nlinarith
    · -- p <= L - 1: inside rectangle [0, L-1] x [1, L]
      have hp_le : p ≤ L - 1 := by omega
      have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hLm1_pos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
      -- First show (L-1, 1) has dot <= 0 as convex combination of (0,1) and (L,1)
      have hL1_1 : u 0 * 1 + u 1 * ((L : ℝ) - 1) + u 2 * 1 ≤ 0 := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
        have hcomb : u 0 * 1 + u 1 * ((L : ℝ) - 1) + u 2 * 1 =
            (1 / (L : ℝ)) * (u 0 * 1 + u 1 * 0 + u 2 * 1) +
            (((L : ℝ) - 1) / (L : ℝ)) * (u 0 * 1 + u 1 * (L : ℝ) + u 2 * 1) := by
          field_simp [hL_pos.ne']; ring
        rw [hcomb]
        have hw1 : 0 ≤ 1 / (L : ℝ) := div_nonneg zero_le_one hL_pos.le
        have hw2 : 0 ≤ ((L : ℝ) - 1) / (L : ℝ) := div_nonneg hLm1_pos.le hL_pos.le
        nlinarith
      -- Now bilinearly interpolate on [0, L-1] x [1, L]
      have hpr : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      have hplr : (p : ℝ) ≤ (L : ℝ) - 1 := by
        have : (p : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hp_le
        linarith [hLm1_cast]
      have hc1r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
      have hcLr : (c : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcL
      set s := (p : ℝ) / ((L : ℝ) - 1)
      set t := ((c : ℝ) - 1) / ((L : ℝ) - 1)
      have hs0 : 0 ≤ s := div_nonneg hpr hLm1_pos.le
      have hs1 : 0 ≤ 1 - s := by rw [sub_nonneg]; exact (div_le_one hLm1_pos).mpr hplr
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hLm1_pos.le
      have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg]; exact (div_le_one hLm1_pos).mpr (by linarith)
      have hbilin : u 0 * 1 + u 1 * (p : ℝ) + u 2 * (c : ℝ) =
          (1 - s) * (1 - t) * (u 0 * 1 + u 1 * 0 + u 2 * 1) +
          (1 - s) * t * (u 0 * 1 + u 1 * 0 + u 2 * (L : ℝ)) +
          s * (1 - t) * (u 0 * 1 + u 1 * ((L : ℝ) - 1) + u 2 * 1) +
          s * t * (u 0 * 1 + u 1 * ((L : ℝ) - 1) + u 2 * (L : ℝ)) := by
        simp only [s, t]; field_simp [hLm1_pos.ne']; ring
      rw [hbilin]
      have hw00 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg hs1 ht1
      have hw01 : 0 ≤ (1 - s) * t := mul_nonneg hs1 ht0
      have hw10 : 0 ≤ s * (1 - t) := mul_nonneg hs0 ht1
      have hw11 : 0 ≤ s * t := mul_nonneg hs0 ht0
      nlinarith

/-! ### Section 3: Unified Nonnegative-Signal Engine (Monotonicity, Gronwall, Blow-Up) -/

/-- Universal one-step neuron monotonicity: for all `a, z ∈ ℝ` and `Δa, S ≥ 0`,
`(a + Δa) * relu(z + a * S) ≥ a * relu(z)`. -/
lemma neuron_probe_step_mono {a z Δa S : ℝ} (hΔa : 0 ≤ Δa) (hS : 0 ≤ S) :
    a * relu z ≤ (a + Δa) * relu (z + a * S) := by
  by_cases ha : 0 ≤ a
  · have hz : z ≤ z + a * S := by nlinarith
    have h1 : relu z ≤ relu (z + a * S) := relu_mono hz
    have h2 : a * relu z ≤ a * relu (z + a * S) := mul_le_mul_of_nonneg_left h1 ha
    have h3 : a * relu (z + a * S) ≤ (a + Δa) * relu (z + a * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (relu_nonneg _)
    exact h2.trans h3
  · push Not at ha
    by_cases ha' : 0 ≤ a + Δa
    · have h1 : a * relu z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (relu_nonneg z)
      have h2 : 0 ≤ (a + Δa) * relu (z + a * S) := mul_nonneg ha' (relu_nonneg _)
      exact h1.trans h2
    · push Not at ha'
      have hz : z + a * S ≤ z := by nlinarith
      have h1 : relu (z + a * S) ≤ relu z := relu_mono hz
      have h2 : (a + Δa) * relu z ≤ (a + Δa) * relu (z + a * S) :=
        mul_le_mul_of_nonpos_left h1 ha'.le
      have h3 : a * relu z ≤ (a + Δa) * relu z :=
        mul_le_mul_of_nonneg_right (by linarith) (relu_nonneg z)
      exact h3.trans h2

/-- Per-neuron probe contribution is nondecreasing under any nonnegative-signal step. -/
lemma nonneg_neuron_probe_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (θ : Params m) (j : Fin m) :
    θ.a j * relu (dot (θ.u j) (probeInput L)) ≤
      (nonnegStep L m c η w θ).a j * relu (dot ((nonnegStep L m c η w θ).u j) (probeInput L)) := by
  set Δa := (η * c) * ∑ p : Fin L, w θ p * relu (dot (θ.u j) (trainInput L p))
  set S := (η * c) * ∑ p : Fin L,
    w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * dot (trainInput L p) (probeInput L)
  have hΔa : 0 ≤ Δa := by
    refine mul_nonneg (mul_nonneg hη hc) ?_
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hw θ p) (relu_nonneg _)
  have hS : 0 ≤ S := by
    refine mul_nonneg (mul_nonneg hη hc) ?_
    refine Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hw θ p) (reluDeriv_nonneg _)) ?_
    linarith [dot_train_probe_ge_one L p]
  have ha_eq : (nonnegStep L m c η w θ).a j = θ.a j + Δa := rfl
  have hu_dot : dot ((nonnegStep L m c η w θ).u j) (probeInput L) =
      dot (θ.u j) (probeInput L) + θ.a j * S := by
    simp only [nonnegStep, generalStep, dot, S]
    have hlin : ∑ d : Fin 3,
        (θ.u j d + η * c * θ.a j * ∑ p : Fin L,
          w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d) * probeInput L d =
        (∑ d : Fin 3, θ.u j d * probeInput L d) +
        θ.a j * ((η * c) * ∑ p : Fin L,
          w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
          (∑ d : Fin 3, trainInput L p d * probeInput L d)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      ring
    exact hlin
  rw [ha_eq, hu_dot]
  exact neuron_probe_step_mono hΔa hS

/-- Pathwise one-step probe monotonicity for any nonnegative-signal update on `S_0`. -/
theorem nonneg_probe_output_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p) (θ : Params m) :
    networkOutput c θ (probeInput L) ≤
      networkOutput c (nonnegStep L m c η w θ) (probeInput L) := by
  unfold networkOutput
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact Finset.sum_le_sum fun j _ => nonneg_neuron_probe_mono hc hη w hw θ j

/-- Full-trajectory probe monotonicity for any nonnegative-signal update on `S_0`. -/
theorem nonneg_traj_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (θ₀ : Params m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    networkOutput c (nonnegTraj L m c η w θ₀ k₁) (probeInput L) ≤
      networkOutput c (nonnegTraj L m c η w θ₀ k₂) (probeInput L) := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [nonnegTraj_succ]
    exact ih.trans (nonneg_probe_output_mono hc hη w hw _)

/-- Positively all-active neurons on `S_0` remain positively all-active forever, with
nondecreasing output weight `a_j` and strictly increasing probe preactivation. -/
lemma allActive_step_preserved {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    {θ : Params m} {j : Fin m} (hact : isAllActiveS0 L θ j) :
    isAllActiveS0 L (nonnegStep L m c η w θ) j ∧
    θ.a j ≤ (nonnegStep L m c η w θ).a j ∧
    dot (θ.u j) (probeInput L) + η * c * θ.a j * totalSignal L w θ ≤
      dot ((nonnegStep L m c η w θ).u j) (probeInput L) := by
  have ha_step : θ.a j ≤ (nonnegStep L m c η w θ).a j := by
    simp only [nonnegStep, generalStep]
    have hnn : 0 ≤ η * c * ∑ p : Fin L, w θ p * relu (dot (θ.u j) (trainInput L p)) :=
      mul_nonneg (mul_nonneg hη hc) (Finset.sum_nonneg fun p _ => mul_nonneg (hw θ p) (relu_nonneg _))
    linarith
  have hu_dot_any : ∀ x : Fin 3 → ℝ,
      dot ((nonnegStep L m c η w θ).u j) x =
      dot (θ.u j) x + (η * c) * θ.a j * ∑ p : Fin L, w θ p * dot (trainInput L p) x := by
    intro x
    simp only [nonnegStep, generalStep, dot]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hrd : reluDeriv (∑ d : Fin 3, θ.u j d * trainInput L p d) = 1 := reluDeriv_of_pos (hact.2 p)
    rw [hrd, mul_one]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hact_next : isAllActiveS0 L (nonnegStep L m c η w θ) j := by
    refine ⟨lt_of_lt_of_le hact.1 ha_step, fun q => ?_⟩
    rw [hu_dot_any (trainInput L q)]
    have hsum_nn : 0 ≤ ∑ p : Fin L, w θ p * dot (trainInput L p) (trainInput L q) :=
      Finset.sum_nonneg fun p _ =>
        mul_nonneg (hw θ p) (by linarith [dot_train_train_ge_one L p q])
    have hadd_nn : 0 ≤ η * c * θ.a j * ∑ p : Fin L, w θ p * dot (trainInput L p) (trainInput L q) :=
      mul_nonneg (mul_nonneg (mul_nonneg hη hc) hact.1.le) hsum_nn
    linarith [hact.2 q]
  have hprobe_step :
      dot (θ.u j) (probeInput L) + η * c * θ.a j * totalSignal L w θ ≤
        dot ((nonnegStep L m c η w θ).u j) (probeInput L) := by
    rw [hu_dot_any (probeInput L), totalSignal]
    have hsum_ge : ∑ p : Fin L, w θ p ≤
        ∑ p : Fin L, w θ p * dot (trainInput L p) (probeInput L) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hge1 := dot_train_probe_ge_one L p
      nlinarith [hw θ p]
    have hcoef : 0 ≤ η * c * θ.a j := mul_nonneg (mul_nonneg hη hc) hact.1.le
    nlinarith
  exact ⟨hact_next, ha_step, hprobe_step⟩

/-- Cumulative probe-preactivation growth of a positively all-active neuron. -/
theorem allActive_probe_growth {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (θ₀ : Params m) (j : Fin m) (hact : isAllActiveS0 L θ₀ j) :
    ∀ k : ℕ,
      isAllActiveS0 L (nonnegTraj L m c η w θ₀ k) j ∧
      θ₀.a j ≤ (nonnegTraj L m c η w θ₀ k).a j ∧
      dot (θ₀.u j) (probeInput L) +
        η * c * θ₀.a j * ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t) ≤
        dot ((nonnegTraj L m c η w θ₀ k).u j) (probeInput L) := by
  intro k
  induction k with
  | zero => simp [nonnegTraj_zero, hact]
  | succ k ih =>
    rcases ih with ⟨hact_k, ha_k, hu_k⟩
    have hstep := allActive_step_preserved hc hη w hw hact_k
    rw [nonnegTraj_succ]
    refine ⟨hstep.1, ha_k.trans hstep.2.1, ?_⟩
    rw [Finset.sum_range_succ, mul_add]
    have hW_nn : 0 ≤ totalSignal L w (nonnegTraj L m c η w θ₀ k) :=
      Finset.sum_nonneg fun p _ => hw _ p
    have hmono : η * c * θ₀.a j * totalSignal L w (nonnegTraj L m c η w θ₀ k) ≤
        η * c * (nonnegTraj L m c η w θ₀ k).a j * totalSignal L w (nonnegTraj L m c η w θ₀ k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_k (mul_nonneg hη hc)) hW_nn
    linarith [hstep.2.2]

/-- `ℓ¹` parameter norm of a single neuron. -/
def neuronNorm {m : ℕ} (θ : Params m) (j : Fin m) : ℝ :=
  |θ.a j| + ∑ d : Fin 3, |θ.u j d|

lemma neuronNorm_nonneg {m : ℕ} (θ : Params m) (j : Fin m) : 0 ≤ neuronNorm θ j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma trainInput_coord_nonneg (L : ℕ) (p : Fin L) (d : Fin 3) : 0 ≤ trainInput L p d := by
  fin_cases d <;> simp [trainInput]

lemma trainInput_coord_le {L : ℕ} (hL : 1 ≤ L) (p : Fin L) (d : Fin 3) :
    trainInput L p d ≤ (L : ℝ) := by
  fin_cases d
  · simp [trainInput, hL]
  · simp [trainInput]
  · simp [trainInput]

lemma trainInput_sum_le {L : ℕ} (hL : 1 ≤ L) (p : Fin L) :
    ∑ d : Fin 3, trainInput L p d ≤ 3 * (L : ℝ) := by
  rw [Fin.sum_univ_three]
  linarith [trainInput_coord_le hL p 0, trainInput_coord_le hL p 1, trainInput_coord_le hL p 2]

lemma abs_dot_train_le {L : ℕ} (hL : 1 ≤ L) (u : Fin 3 → ℝ) (p : Fin L) :
    |dot u (trainInput L p)| ≤ (L : ℝ) * ∑ d : Fin 3, |u d| := by
  unfold dot
  calc |∑ d : Fin 3, u d * trainInput L p d|
      ≤ ∑ d : Fin 3, |u d * trainInput L p d| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d : Fin 3, |u d| * trainInput L p d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [abs_mul, abs_of_nonneg (trainInput_coord_nonneg L p d)]
    _ ≤ ∑ d : Fin 3, |u d| * (L : ℝ) :=
        Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (trainInput_coord_le hL p d) (abs_nonneg _)
    _ = (L : ℝ) * ∑ d : Fin 3, |u d| := by rw [← Finset.sum_mul, mul_comm]

/-- One-step `ℓ¹` discrete Gronwall bound for any nonnegative-signal update on `S_0`. -/
lemma nonneg_neuronNorm_step_le {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (θ : Params m) (j : Fin m) :
    neuronNorm (nonnegStep L m c η w θ) j ≤
      neuronNorm θ j * Real.exp (3 * (L : ℝ) * η * c * totalSignal L w θ) := by
  set W := totalSignal L w θ
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun p _ => hw θ p
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have ha_bound : |(nonnegStep L m c η w θ).a j| ≤
      |θ.a j| + 3 * (L : ℝ) * η * c * W * ∑ d : Fin 3, |θ.u j d| := by
    simp only [nonnegStep, generalStep]
    calc |θ.a j + η * c * ∑ p : Fin L, w θ p * relu (dot (θ.u j) (trainInput L p))|
        ≤ |θ.a j| + |η * c * ∑ p : Fin L, w θ p * relu (dot (θ.u j) (trainInput L p))| := abs_add_le _ _
      _ = |θ.a j| + (η * c) * |∑ p : Fin L, w θ p * relu (dot (θ.u j) (trainInput L p))| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hη hc)]
      _ ≤ |θ.a j| + (η * c) * ∑ p : Fin L, |w θ p * relu (dot (θ.u j) (trainInput L p))| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |θ.a j| + (η * c) * ∑ p : Fin L, w θ p * ((L : ℝ) * ∑ d : Fin 3, |θ.u j d|) := by
          gcongr with p _
          rw [abs_mul, abs_of_nonneg (hw θ p), abs_of_nonneg (relu_nonneg _)]
          exact mul_le_mul_of_nonneg_left ((relu_le_abs _).trans (abs_dot_train_le hL _ p)) (hw θ p)
      _ = |θ.a j| + (L : ℝ) * η * c * W * ∑ d : Fin 3, |θ.u j d| := by
          rw [← Finset.sum_mul]; unfold W totalSignal; ring
      _ ≤ |θ.a j| + 3 * (L : ℝ) * η * c * W * ∑ d : Fin 3, |θ.u j d| := by
          have hsum_nn : 0 ≤ ∑ d : Fin 3, |θ.u j d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have : 0 ≤ (L : ℝ) * η * c * W * ∑ d : Fin 3, |θ.u j d| :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL_nn hη) hc) hW_nn) hsum_nn
          linarith
  have hu_bound : ∑ d : Fin 3, |(nonnegStep L m c η w θ).u j d| ≤
      (∑ d : Fin 3, |θ.u j d|) + 3 * (L : ℝ) * η * c * W * |θ.a j| := by
    have hcoord : ∀ d : Fin 3, |(nonnegStep L m c η w θ).u j d| ≤
        |θ.u j d| + (η * c * |θ.a j|) * ∑ p : Fin L, w θ p * trainInput L p d := by
      intro d
      simp only [nonnegStep, generalStep]
      calc |θ.u j d + η * c * θ.a j * ∑ p : Fin L,
            w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d|
          ≤ |θ.u j d| + |η * c * θ.a j * ∑ p : Fin L,
            w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d| := abs_add_le _ _
        _ = |θ.u j d| + (η * c * |θ.a j|) * |∑ p : Fin L,
            w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hη hc)]
        _ ≤ |θ.u j d| + (η * c * |θ.a j|) * ∑ p : Fin L,
            |w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |θ.u j d| + (η * c * |θ.a j|) * ∑ p : Fin L, w θ p * trainInput L p d := by
            gcongr with p _
            have hnn : 0 ≤ w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d :=
              mul_nonneg (mul_nonneg (hw θ p) (reluDeriv_nonneg _)) (trainInput_coord_nonneg L p d)
            rw [abs_of_nonneg hnn]
            have h1 : w θ p * reluDeriv (dot (θ.u j) (trainInput L p)) ≤ w θ p * 1 :=
              mul_le_mul_of_nonneg_left (reluDeriv_le_one _) (hw θ p)
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (trainInput_coord_nonneg L p d)
    calc ∑ d : Fin 3, |(nonnegStep L m c η w θ).u j d|
        ≤ ∑ d : Fin 3, (|θ.u j d| + (η * c * |θ.a j|) * ∑ p : Fin L, w θ p * trainInput L p d) :=
          Finset.sum_le_sum fun d _ => hcoord d
      _ = (∑ d : Fin 3, |θ.u j d|) +
          (η * c * |θ.a j|) * ∑ p : Fin L, w θ p * (∑ d : Fin 3, trainInput L p d) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ (∑ d : Fin 3, |θ.u j d|) + (η * c * |θ.a j|) * ∑ p : Fin L, w θ p * (3 * (L : ℝ)) := by
          have hcoef : 0 ≤ η * c * |θ.a j| := mul_nonneg (mul_nonneg hη hc) (abs_nonneg _)
          have hsum_le : ∑ p : Fin L, w θ p * (∑ d : Fin 3, trainInput L p d) ≤
              ∑ p : Fin L, w θ p * (3 * (L : ℝ)) :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (trainInput_sum_le hL p) (hw θ p)
          linarith [mul_le_mul_of_nonneg_left hsum_le hcoef]
      _ = (∑ d : Fin 3, |θ.u j d|) + 3 * (L : ℝ) * η * c * W * |θ.a j| := by
          rw [← Finset.sum_mul]; unfold W totalSignal; ring
  have hlin : neuronNorm (nonnegStep L m c η w θ) j ≤
      neuronNorm θ j * (1 + 3 * (L : ℝ) * η * c * W) := by
    unfold neuronNorm
    linarith
  have hexp : 1 + 3 * (L : ℝ) * η * c * W ≤ Real.exp (3 * (L : ℝ) * η * c * W) := by
    linarith [Real.add_one_le_exp (3 * (L : ℝ) * η * c * W)]
  exact hlin.trans (mul_le_mul_of_nonneg_left hexp (neuronNorm_nonneg θ j))

/-- Multi-step discrete Gronwall bound along any nonnegative-signal trajectory. -/
lemma nonneg_neuronNorm_traj_le {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (θ₀ : Params m) (j : Fin m) :
    ∀ k : ℕ, neuronNorm (nonnegTraj L m c η w θ₀ k) j ≤
      neuronNorm θ₀ j * Real.exp (3 * (L : ℝ) * η * c *
        ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t)) := by
  intro k
  induction k with
  | zero => simp [nonnegTraj_zero]
  | succ k ih =>
    rw [nonnegTraj_succ]
    have hstep := nonneg_neuronNorm_step_le hL hc hη w hw (nonnegTraj L m c η w θ₀ k) j
    have hmult := mul_le_mul_of_nonneg_right ih
      (Real.exp_pos (3 * (L : ℝ) * η * c * totalSignal L w (nonnegTraj L m c η w θ₀ k))).le
    have hcomb : neuronNorm (nonnegStep L m c η w (nonnegTraj L m c η w θ₀ k)) j ≤
        neuronNorm θ₀ j * (Real.exp (3 * (L : ℝ) * η * c *
          ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t)) *
          Real.exp (3 * (L : ℝ) * η * c * totalSignal L w (nonnegTraj L m c η w θ₀ k))) := by
      calc neuronNorm (nonnegStep L m c η w (nonnegTraj L m c η w θ₀ k)) j
          ≤ neuronNorm (nonnegTraj L m c η w θ₀ k) j *
              Real.exp (3 * (L : ℝ) * η * c * totalSignal L w (nonnegTraj L m c η w θ₀ k)) := hstep
        _ ≤ (neuronNorm θ₀ j * Real.exp (3 * (L : ℝ) * η * c *
              ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t))) *
              Real.exp (3 * (L : ℝ) * η * c * totalSignal L w (nonnegTraj L m c η w θ₀ k)) := hmult
        _ = _ := by ring
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    exact hcomb

/-- Divergence of cumulative signal `∑_{t < k} W(θ_t) → ∞` for any nonnegative signal `w`
that is uniformly bounded below on bounded-logit sets. -/
theorem nonneg_sum_signal_unbounded {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (hpos : ∀ M : ℝ, 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ : Params m, (∀ p : Fin L, |networkOutput c θ (trainInput L p)| ≤ M) →
        δ ≤ totalSignal L w θ)
    (θ₀ : Params m) (B : ℝ) :
    ∃ k : ℕ, B ≤ ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t) := by
  by_contra h
  push Not at h
  set B' := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hlt : ∀ k : ℕ, ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t) ≤ B' :=
    fun k => (h k).le.trans (le_max_left B 0)
  set E := Real.exp (3 * (L : ℝ) * η * c * B')
  set M := c * (L : ℝ) * ∑ j : Fin m, (neuronNorm θ₀ j * E) ^ 2
  have hM_nn : 0 ≤ M := by
    refine mul_nonneg (mul_nonneg hc (Nat.cast_nonneg L)) ?_
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hpos M hM_nn with ⟨δ, hδ_pos, hδ⟩
  have hW_ge : ∀ k : ℕ, δ ≤ totalSignal L w (nonnegTraj L m c η w θ₀ k) := by
    intro k
    apply hδ
    intro p
    set θk := nonnegTraj L m c η w θ₀ k
    have hnorm_le : ∀ j : Fin m, neuronNorm θk j ≤ neuronNorm θ₀ j * E := by
      intro j
      have h1 := nonneg_neuronNorm_traj_le hL hc hη w hw θ₀ j k
      have hcoef : 0 ≤ 3 * (L : ℝ) * η * c := by
        have hLn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        positivity
      have hexp : Real.exp (3 * (L : ℝ) * η * c *
          ∑ t ∈ Finset.range k, totalSignal L w (nonnegTraj L m c η w θ₀ t)) ≤ E :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlt k) hcoef)
      exact h1.trans (mul_le_mul_of_nonneg_left hexp (neuronNorm_nonneg θ₀ j))
    unfold networkOutput
    rw [abs_mul, abs_of_nonneg hc]
    have hsum_le : |∑ j : Fin m, θk.a j * relu (dot (θk.u j) (trainInput L p))| ≤
        (L : ℝ) * ∑ j : Fin m, (neuronNorm θ₀ j * E) ^ 2 := by
      calc |∑ j : Fin m, θk.a j * relu (dot (θk.u j) (trainInput L p))|
          ≤ ∑ j : Fin m, |θk.a j * relu (dot (θk.u j) (trainInput L p))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, (L : ℝ) * (neuronNorm θ₀ j * E) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (relu_nonneg _)]
            have h1 : relu (dot (θk.u j) (trainInput L p)) ≤ (L : ℝ) * ∑ d : Fin 3, |θk.u j d| :=
              (relu_le_abs _).trans (abs_dot_train_le hL _ p)
            have ha_le : |θk.a j| ≤ neuronNorm θk j := by
              unfold neuronNorm
              linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
                (f := fun d => |θk.u j d|) (fun _ _ => abs_nonneg _)]
            have hu_le : ∑ d : Fin 3, |θk.u j d| ≤ neuronNorm θk j := by
              unfold neuronNorm; linarith [abs_nonneg (θk.a j)]
            have hn_le := hnorm_le j
            have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
            have hnn := neuronNorm_nonneg θk j
            have hEnn : 0 ≤ neuronNorm θ₀ j * E := mul_nonneg (neuronNorm_nonneg θ₀ j) (Real.exp_pos _).le
            have hmul1 : |θk.a j| * ∑ d : Fin 3, |θk.u j d| ≤ neuronNorm θk j * neuronNorm θk j :=
              mul_le_mul ha_le hu_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) hnn
            have hmul2 : neuronNorm θk j * neuronNorm θk j ≤ (neuronNorm θ₀ j * E) * (neuronNorm θ₀ j * E) :=
              mul_le_mul hn_le hn_le hnn hEnn
            calc |θk.a j| * relu (dot (θk.u j) (trainInput L p))
                ≤ |θk.a j| * ((L : ℝ) * ∑ d : Fin 3, |θk.u j d|) :=
                  mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
              _ = (L : ℝ) * (|θk.a j| * ∑ d : Fin 3, |θk.u j d|) := by ring
              _ ≤ (L : ℝ) * (neuronNorm θk j * neuronNorm θk j) := mul_le_mul_of_nonneg_left hmul1 hL_nn
              _ ≤ (L : ℝ) * ((neuronNorm θ₀ j * E) * (neuronNorm θ₀ j * E)) := mul_le_mul_of_nonneg_left hmul2 hL_nn
              _ = (L : ℝ) * (neuronNorm θ₀ j * E) ^ 2 := by ring
        _ = (L : ℝ) * ∑ j : Fin m, (neuronNorm θ₀ j * E) ^ 2 := by rw [← Finset.mul_sum]
    calc c * |∑ j : Fin m, θk.a j * relu (dot (θk.u j) (trainInput L p))|
        ≤ c * ((L : ℝ) * ∑ j : Fin m, (neuronNorm θ₀ j * E) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hc
      _ = M := by unfold M; ring
  -- Choose K large enough that K * δ > B'
  obtain ⟨K, hK⟩ := exists_nat_gt (B' / δ)
  have hsum_ge : (K : ℝ) * δ ≤
      ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t) := by
    calc (K : ℝ) * δ = ∑ _t ∈ Finset.range K, δ := by simp
      _ ≤ ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t) :=
        Finset.sum_le_sum fun t _ => hW_ge t
  have hgt : B' < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
  linarith [hlt K]

/-- Unified probe divergence theorem: whenever at least one neuron starts positively
all-active on `S_0`, `f_{θ_k}(x*) → +∞` as `k → ∞` for any nonnegative signal `w` with
a bounded-logit lower bound. -/
theorem allActive_implies_probe_diverges {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η)
    (w : Params m → Fin L → ℝ) (hw : ∀ θ p, 0 ≤ w θ p)
    (hpos : ∀ M : ℝ, 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧
      ∀ θ : Params m, (∀ p : Fin L, |networkOutput c θ (trainInput L p)| ≤ M) →
        δ ≤ totalSignal L w θ)
    (θ₀ : Params m) (j₀ : Fin m) (hact : isAllActiveS0 L θ₀ j₀) (T : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → T < networkOutput c (nonnegTraj L m c η w θ₀ k) (probeInput L) := by
  set C₀ := ∑ j ∈ Finset.univ.erase j₀, θ₀.a j * relu (dot (θ₀.u j) (probeInput L))
  have ha0 : 0 < θ₀.a j₀ := hact.1
  have hden : 0 < c * η * c * (θ₀.a j₀) ^ 2 := by positivity
  set B := (T - c * C₀ - c * θ₀.a j₀ * dot (θ₀.u j₀) (probeInput L) + 1) /
    (c * η * c * (θ₀.a j₀) ^ 2)
  obtain ⟨K, hKB⟩ := nonneg_sum_signal_unbounded hL hc.le hη.le w hw hpos θ₀ B
  refine ⟨K, fun k hk => ?_⟩
  have hmono_traj : networkOutput c (nonnegTraj L m c η w θ₀ K) (probeInput L) ≤
      networkOutput c (nonnegTraj L m c η w θ₀ k) (probeInput L) :=
    nonneg_traj_mono hc.le hη.le w hw θ₀ hk
  suffices hK : T < networkOutput c (nonnegTraj L m c η w θ₀ K) (probeInput L) from
    lt_of_lt_of_le hK hmono_traj
  set θK := nonnegTraj L m c η w θ₀ K
  have hgrow := allActive_probe_growth hc.le hη.le w hw θ₀ j₀ hact K
  have hother : ∀ j : Fin m, θ₀.a j * relu (dot (θ₀.u j) (probeInput L)) ≤
      θK.a j * relu (dot (θK.u j) (probeInput L)) := by
    intro j
    have hstep_j : ∀ n : ℕ, θ₀.a j * relu (dot (θ₀.u j) (probeInput L)) ≤
        (nonnegTraj L m c η w θ₀ n).a j * relu (dot ((nonnegTraj L m c η w θ₀ n).u j) (probeInput L)) := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ihn => exact ihn.trans (nonneg_neuron_probe_mono hc.le hη.le w hw _ j)
    exact hstep_j K
  have hj0_ge : θ₀.a j₀ * (dot (θ₀.u j₀) (probeInput L) +
      η * c * θ₀.a j₀ * ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t)) ≤
      θK.a j₀ * relu (dot (θK.u j₀) (probeInput L)) := by
    have h1 : dot (θ₀.u j₀) (probeInput L) +
        η * c * θ₀.a j₀ * ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t) ≤
        relu (dot (θK.u j₀) (probeInput L)) := hgrow.2.2.trans (le_max_left _ 0)
    have h2 : θ₀.a j₀ * relu (dot (θK.u j₀) (probeInput L)) ≤
        θK.a j₀ * relu (dot (θK.u j₀) (probeInput L)) :=
      mul_le_mul_of_nonneg_right hgrow.2.1 (relu_nonneg _)
    exact (mul_le_mul_of_nonneg_left h1 ha0.le).trans h2
  have hsum_ge : C₀ + θ₀.a j₀ * (dot (θ₀.u j₀) (probeInput L) +
      η * c * θ₀.a j₀ * ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t)) ≤
      ∑ j : Fin m, θK.a j * relu (dot (θK.u j) (probeInput L)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_comm (θK.a j₀ * _)]
    exact add_le_add (Finset.sum_le_sum fun j _ => hother j) hj0_ge
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hc.le
  have hBmul : T - c * C₀ - c * θ₀.a j₀ * dot (θ₀.u j₀) (probeInput L) + 1 ≤
      (c * η * c * (θ₀.a j₀) ^ 2) *
        ∑ t ∈ Finset.range K, totalSignal L w (nonnegTraj L m c η w θ₀ t) := by
    have h1 := mul_le_mul_of_nonneg_left hKB hden.le
    rw [mul_div_cancel₀ _ hden.ne'] at h1
    exact h1
  unfold networkOutput
  nlinarith

/-! ### Section 4: Instantiation A — Zero-Diversity Behavior Cloning -/

/-- Zero-diversity behavior-cloning logit ascent signal
`w_p(θ) = (1 / L) * (1 + exp(f_θ(x_p)))⁻¹`. -/
noncomputable def bcSignal (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (p : Fin L) : ℝ :=
  (1 / (L : ℝ)) * (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹

lemma bcSignal_nonneg (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (p : Fin L) :
    0 ≤ bcSignal L c θ p := by
  unfold bcSignal
  have h1 : (0 : ℝ) ≤ 1 / (L : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg L)
  have h2 : (0 : ℝ) ≤ (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹ :=
    inv_nonneg.mpr (by linarith [Real.exp_pos (networkOutput c θ (trainInput L p))])
  exact mul_nonneg h1 h2

lemma bcSignal_bounded_lower (L : ℕ) (hL : 1 ≤ L) {m : ℕ} (c : ℝ) (M : ℝ) (_hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Params m,
      (∀ p : Fin L, |networkOutput c θ (trainInput L p)| ≤ M) →
      δ ≤ totalSignal L (bcSignal L c) θ := by
  refine ⟨(1 + Real.exp M)⁻¹, inv_pos.mpr (by linarith [Real.exp_pos M]), fun θ hbd => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  unfold totalSignal bcSignal
  rw [← Finset.mul_sum]
  have hterm : ∀ p : Fin L, (1 + Real.exp M)⁻¹ ≤
      (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹ := by
    intro p
    have hle : networkOutput c θ (trainInput L p) ≤ M := (le_abs_self _).trans (hbd p)
    have hexp : Real.exp (networkOutput c θ (trainInput L p)) ≤ Real.exp M :=
      Real.exp_le_exp.mpr hle
    exact inv_anti₀ (by linarith [Real.exp_pos (networkOutput c θ (trainInput L p))]) (by linarith)
  have hsum : (L : ℝ) * (1 + Real.exp M)⁻¹ ≤
      ∑ p : Fin L, (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹ := by
    calc (L : ℝ) * (1 + Real.exp M)⁻¹ = ∑ _p : Fin L, (1 + Real.exp M)⁻¹ := by simp
      _ ≤ ∑ p : Fin L, (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹ :=
        Finset.sum_le_sum fun p _ => hterm p
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hLpos.le)
  have hcancel : (1 / (L : ℝ)) * ((L : ℝ) * (1 + Real.exp M)⁻¹) = (1 + Real.exp M)⁻¹ := by
    field_simp [hLpos.ne']
  linarith

/-- BC at `ε = 0`: pathwise probe monotonicity (all `c > 0`, `η > 0`). -/
theorem bc_probe_output_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (θ : Params m) :
    networkOutput c θ (probeInput L) ≤
      networkOutput c (nonnegStep L m c η (bcSignal L c) θ) (probeInput L) :=
  nonneg_probe_output_mono hc hη (bcSignal L c) (bcSignal_nonneg L c) θ

/-- BC at `ε = 0`: any positively all-active neuron on `S_0` drives `f_{θ_k}(x*) → +∞`. -/
theorem bc_allActive_implies_probe_diverges {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (θ₀ : Params m) (j₀ : Fin m) (hact : isAllActiveS0 L θ₀ j₀)
    (T : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      T < networkOutput c (nonnegTraj L m c η (bcSignal L c) θ₀ k) (probeInput L) :=
  allActive_implies_probe_diverges hL hc hη (bcSignal L c) (bcSignal_nonneg L c)
    (bcSignal_bounded_lower L hL c) θ₀ j₀ hact T

/-! ### Section 5: Instantiation B — Zero-Diversity Exact-DP Reinforcement Learning -/

/-- Exact finite-horizon coin-line value function `V_h(p)` at `ε = 0` (`c = L`),
defined on `p : ℕ` (with `p ≥ L` absorbing at value `1`) for action-right probabilities
`π : Fin L → ℝ`. -/
def dpVal (L : ℕ) (π : Fin L → ℝ) : ℕ → ℕ → ℝ
  | 0, p => if L ≤ p then 1 else 0
  | h + 1, p =>
      if hp : p < L then
        π ⟨p, hp⟩ * dpVal L π h (p + 1) + (1 - π ⟨p, hp⟩) * dpVal L π h (p - 1)
      else
        1

/-- Exact partial derivative `∂(dpVal L π h p) / ∂π_q` obtained by differentiating
the Bellman recursion with respect to `π_q`. -/
def dpDeriv (L : ℕ) (π : Fin L → ℝ) (q : Fin L) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | h + 1, p =>
      if hp : p < L then
        (if p = q.1 then dpVal L π h (p + 1) - dpVal L π h (p - 1) else 0) +
        π ⟨p, hp⟩ * dpDeriv L π q h (p + 1) +
        (1 - π ⟨p, hp⟩) * dpDeriv L π q h (p - 1)
      else
        0

lemma dpVal_succ_lt (L : ℕ) (π : Fin L → ℝ) (h p : ℕ) (hp : p < L) :
    dpVal L π (h + 1) p =
      π ⟨p, hp⟩ * dpVal L π h (p + 1) + (1 - π ⟨p, hp⟩) * dpVal L π h (p - 1) := by
  simp [dpVal, hp]

lemma dpDeriv_succ_lt (L : ℕ) (π : Fin L → ℝ) (q : Fin L) (h p : ℕ) (hp : p < L) :
    dpDeriv L π q (h + 1) p =
      (if p = q.1 then dpVal L π h (p + 1) - dpVal L π h (p - 1) else 0) +
      π ⟨p, hp⟩ * dpDeriv L π q h (p + 1) +
      (1 - π ⟨p, hp⟩) * dpDeriv L π q h (p - 1) := by
  simp [dpDeriv, hp]

lemma dpVal_of_ge (L : ℕ) (π : Fin L → ℝ) (h p : ℕ) (hp : L ≤ p) :
    dpVal L π h p = 1 := by
  cases h with
  | zero => simp [dpVal, hp]
  | succ h => simp [dpVal, not_lt.mpr hp]

lemma dpVal_bounds (L : ℕ) (π : Fin L → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∀ p, π p ≤ 1) :
    ∀ h p, 0 ≤ dpVal L π h p ∧ dpVal L π h p ≤ 1 := by
  intro h
  induction h with
  | zero =>
    intro p; unfold dpVal; split_ifs <;> norm_num
  | succ h ih =>
    intro p
    by_cases hp : p < L
    · rw [dpVal_succ_lt L π h p hp]
      have hp0 := hπ0 ⟨p, hp⟩
      have hp1 := hπ1 ⟨p, hp⟩
      have h1 := ih (p + 1)
      have h2 := ih (p - 1)
      constructor <;> nlinarith
    · rw [dpVal_of_ge L π (h + 1) p (not_lt.mp hp)]; norm_num

/-- Time monotonicity of the finite-horizon return: `V_h(p) ≤ V_{h+1}(p)`. -/
lemma dpVal_mono_h (L : ℕ) (π : Fin L → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∀ p, π p ≤ 1) :
    ∀ h p, dpVal L π h p ≤ dpVal L π (h + 1) p := by
  intro h
  induction h with
  | zero =>
    intro p
    by_cases hp : p < L
    · have h0 : dpVal L π 0 p = 0 := by simp [dpVal, not_le.mpr hp]
      rw [h0]
      exact (dpVal_bounds L π hπ0 hπ1 1 p).1
    · rw [dpVal_of_ge L π 0 p (not_lt.mp hp), dpVal_of_ge L π 1 p (not_lt.mp hp)]
  | succ h ih =>
    intro p
    by_cases hp : p < L
    · rw [dpVal_succ_lt L π h p hp, dpVal_succ_lt L π (h + 1) p hp]
      have hp0 := hπ0 ⟨p, hp⟩
      have hp1 := hπ1 ⟨p, hp⟩
      have h1 := ih (p + 1)
      have h2 := ih (p - 1)
      nlinarith
    · rw [dpVal_of_ge L π (h + 1) p (not_lt.mp hp), dpVal_of_ge L π (h + 2) p (not_lt.mp hp)]

/-- Hitting-time shift inequality: `V_{h+1}(p) ≤ V_h(p + 1)` for every `h, p`. -/
lemma dpVal_shift_le (L : ℕ) (π : Fin L → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∀ p, π p ≤ 1) :
    ∀ h p, dpVal L π (h + 1) p ≤ dpVal L π h (p + 1) := by
  intro h
  induction h with
  | zero =>
    intro p
    by_cases hp : p < L
    · rw [dpVal_succ_lt L π 0 p hp]
      by_cases hp1 : L ≤ p + 1
      · have h1 : dpVal L π 0 (p + 1) = 1 := dpVal_of_ge L π 0 (p + 1) hp1
        have h2 : dpVal L π 0 (p - 1) = 0 := by
          have : ¬ L ≤ p - 1 := by omega
          simp [dpVal, this]
        rw [h1, h2]
        have := hπ1 ⟨p, hp⟩
        linarith
      · have h1 : dpVal L π 0 (p + 1) = 0 := by simp [dpVal, hp1]
        have h2 : dpVal L π 0 (p - 1) = 0 := by
          have : ¬ L ≤ p - 1 := by omega
          simp [dpVal, this]
        rw [h1, h2]; ring_nf; exact le_rfl
    · rw [dpVal_of_ge L π 1 p (not_lt.mp hp), dpVal_of_ge L π 0 (p + 1) (by omega)]
  | succ h ih =>
    intro p
    by_cases hp : p < L
    · rw [dpVal_succ_lt L π (h + 1) p hp]
      have hp0 := hπ0 ⟨p, hp⟩
      have hp1 := hπ1 ⟨p, hp⟩
      have hleft : dpVal L π (h + 1) (p - 1) ≤ dpVal L π (h + 1) (p + 1) := by
        by_cases hp0' : p = 0
        · subst hp0'
          have h01 := ih 0
          have hm := dpVal_mono_h L π hπ0 hπ1 h 1
          exact h01.trans hm
        · have hstep1 := ih (p - 1)
          have hpm1 : p - 1 + 1 = p := by omega
          rw [hpm1] at hstep1
          have hm1 := dpVal_mono_h L π hπ0 hπ1 h p
          have hstep2 := ih p
          have hm2 := dpVal_mono_h L π hπ0 hπ1 h (p + 1)
          exact hstep1.trans (hm1.trans (hstep2.trans hm2))
      nlinarith
    · rw [dpVal_of_ge L π (h + 2) p (not_lt.mp hp), dpVal_of_ge L π (h + 1) (p + 1) (by omega)]

/-- Spatial monotonicity step difference: `V_h(p - 1) ≤ V_h(p + 1)` for all `h, p`. -/
lemma dpVal_step_diff_nonneg (L : ℕ) (π : Fin L → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∀ p, π p ≤ 1)
    (h p : ℕ) : dpVal L π h (p - 1) ≤ dpVal L π h (p + 1) := by
  cases h with
  | zero =>
    unfold dpVal
    split_ifs <;> try norm_num
    omega
  | succ h =>
    by_cases hp0 : p = 0
    · subst hp0
      exact (dpVal_shift_le L π hπ0 hπ1 h 0).trans (dpVal_mono_h L π hπ0 hπ1 h 1)
    · have h1 := dpVal_shift_le L π hπ0 hπ1 h (p - 1)
      have hpm1 : p - 1 + 1 = p := by omega
      rw [hpm1] at h1
      have h2 := dpVal_mono_h L π hπ0 hπ1 h p
      have h3 := dpVal_shift_le L π hπ0 hπ1 h p
      have h4 := dpVal_mono_h L π hπ0 hπ1 h (p + 1)
      exact h1.trans (h2.trans (h3.trans h4))

/-- Exact nonnegativity of every DP policy-gradient partial derivative `∂V_h(p)/∂π_q ≥ 0`. -/
theorem dpDeriv_nonneg (L : ℕ) (π : Fin L → ℝ) (hπ0 : ∀ p, 0 ≤ π p) (hπ1 : ∀ p, π p ≤ 1)
    (q : Fin L) : ∀ h p, 0 ≤ dpDeriv L π q h p := by
  intro h
  induction h with
  | zero => intro p; simp [dpDeriv]
  | succ h ih =>
    intro p
    by_cases hp : p < L
    · rw [dpDeriv_succ_lt L π q h p hp]
      have hp0 := hπ0 ⟨p, hp⟩
      have hp1 := hπ1 ⟨p, hp⟩
      have hsrc : 0 ≤ (if p = q.1 then dpVal L π h (p + 1) - dpVal L π h (p - 1) else 0) := by
        split_ifs
        · linarith [dpVal_step_diff_nonneg L π hπ0 hπ1 h p]
        · exact le_rfl
      have h1 := ih (p + 1)
      have h2 := ih (p - 1)
      nlinarith
    · simp [dpDeriv, hp]

/-- Quantitative failure-probability lower bound: if `π_r ≤ M_π ≤ 1` for all `r < L`,
then `1 - V_h(p) ≥ (1 - M_π)^h` for every `p < L` and every horizon `h`. -/
lemma dpVal_one_sub_ge (L : ℕ) (π : Fin L → ℝ) (Mπ : ℝ)
    (hπ0 : ∀ r, 0 ≤ π r) (hπM : ∀ r, π r ≤ Mπ) (hM1 : Mπ ≤ 1) :
    ∀ h p, p < L → (1 - Mπ) ^ h ≤ 1 - dpVal L π h p := by
  intro h
  induction h with
  | zero =>
    intro p hp
    simp [dpVal, not_le.mpr hp]
  | succ h ih =>
    intro p hp
    rw [dpVal_succ_lt L π h p hp]
    have hp0 := hπ0 ⟨p, hp⟩
    have hpM := hπM ⟨p, hp⟩
    have hp1 : π ⟨p, hp⟩ ≤ 1 := hpM.trans hM1
    have hV1 : dpVal L π h (p + 1) ≤ 1 :=
      (dpVal_bounds L π hπ0 (fun r => (hπM r).trans hM1) h (p + 1)).2
    have hpm_lt : p - 1 < L := by omega
    have hih := ih (p - 1) hpm_lt
    have hrew : 1 - (π ⟨p, hp⟩ * dpVal L π h (p + 1) + (1 - π ⟨p, hp⟩) * dpVal L π h (p - 1)) =
        π ⟨p, hp⟩ * (1 - dpVal L π h (p + 1)) + (1 - π ⟨p, hp⟩) * (1 - dpVal L π h (p - 1)) := by
      ring
    rw [hrew, pow_succ']
    have h1 : 0 ≤ π ⟨p, hp⟩ * (1 - dpVal L π h (p + 1)) := mul_nonneg hp0 (by linarith)
    have h2 : (1 - Mπ) * (1 - Mπ) ^ h ≤ (1 - π ⟨p, hp⟩) * (1 - dpVal L π h (p - 1)) :=
      mul_le_mul (by linarith) hih (pow_nonneg (by linarith) h) (by linarith)
    linarith

/-- Policy-action probabilities at `ε = 0` from parameters `θ`. -/
noncomputable def policyPi (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (p : Fin L) : ℝ :=
  sigmoid (networkOutput c θ (trainInput L p))

/-- Exact zero-diversity RL logit-gradient ascent signal
`g_q(θ) = ∂J_0/∂z_q = ((1 / (L + 1)) ∑_{p=0}^L ∂V_{2L}(p)/∂π_q) * σ(z_q)(1 - σ(z_q))`. -/
noncomputable def rlSignal (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (q : Fin L) : ℝ :=
  ((1 / ((L + 1 : ℕ) : ℝ)) * ∑ p : Fin (L + 1), dpDeriv L (policyPi L c θ) q (2 * L) p.1) *
    (policyPi L c θ q * (1 - policyPi L c θ q))

lemma rlSignal_nonneg (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (q : Fin L) :
    0 ≤ rlSignal L c θ q := by
  unfold rlSignal
  have hπ0 : ∀ r, 0 ≤ policyPi L c θ r := fun r => (sigmoid_pos _).le
  have hπ1 : ∀ r, policyPi L c θ r ≤ 1 := fun r => (sigmoid_lt_one _).le
  have hinv : (0 : ℝ) ≤ 1 / ((L + 1 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hsum : 0 ≤ ∑ p : Fin (L + 1), dpDeriv L (policyPi L c θ) q (2 * L) p.1 :=
    Finset.sum_nonneg fun p _ => dpDeriv_nonneg L (policyPi L c θ) hπ0 hπ1 q (2 * L) p.1
  have hsig : 0 ≤ policyPi L c θ q * (1 - policyPi L c θ q) :=
    mul_nonneg (hπ0 q) (by linarith [hπ1 q])
  exact mul_nonneg (mul_nonneg hinv hsum) hsig

/-- Quantitative strict lower bound on `g_{L-1}(θ)` whenever all training logits satisfy
`|f_θ(x_p)| ≤ M`: `g_{L-1}(θ) ≥ (L + 1)⁻¹ * (1 + exp M)^{-(2L + 1)} > 0`. -/
theorem rlSignal_last_ge (L : ℕ) (hL : 2 ≤ L) {m : ℕ} (c : ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (θ : Params m) (hbd : ∀ p : Fin L, |networkOutput c θ (trainInput L p)| ≤ M) :
    (1 / ((L + 1 : ℕ) : ℝ)) * ((1 + Real.exp M)⁻¹) ^ (2 * L + 1) ≤
      rlSignal L c θ ⟨L - 1, by omega⟩ := by
  set q : Fin L := ⟨L - 1, by omega⟩
  set π := policyPi L c θ
  have hπ0 : ∀ r, 0 ≤ π r := fun r => (sigmoid_pos _).le
  have hπ1 : ∀ r, π r ≤ 1 := fun r => (sigmoid_lt_one _).le
  have hbase_pos : 0 < (1 + Real.exp M)⁻¹ := inv_pos.mpr (by linarith [Real.exp_pos M])
  have hπ_lo : ∀ r, (1 + Real.exp M)⁻¹ ≤ π r :=
    fun r => sigmoid_ge_inv_one_add_exp_abs _ M (hbd r)
  have h1mπ_lo : ∀ r, (1 + Real.exp M)⁻¹ ≤ 1 - π r :=
    fun r => one_sub_sigmoid_ge_inv_one_add_exp_abs _ M (hbd r)
  have hπ_hi : ∀ r, π r ≤ 1 - (1 + Real.exp M)⁻¹ := fun r => by linarith [h1mπ_lo r]
  -- Lower bound the sum over p : Fin (L + 1) by the single term p = L - 1
  have hsum_ge : dpDeriv L π q (2 * L) (L - 1) ≤
      ∑ p : Fin (L + 1), dpDeriv L π q (2 * L) p.1 := by
    have hmem : (⟨L - 1, by omega⟩ : Fin (L + 1)) ∈ (Finset.univ : Finset (Fin (L + 1))) :=
      Finset.mem_univ _
    exact Finset.single_le_sum (fun p _ => dpDeriv_nonneg L π hπ0 hπ1 q (2 * L) p.1) hmem
  -- Expand dpDeriv at h = 2L = (2L - 1) + 1 and p = L - 1
  have h2L : 2 * L = (2 * L - 1) + 1 := by omega
  have hderiv_ge : 1 - dpVal L π (2 * L - 1) (L - 2) ≤ dpDeriv L π q (2 * L) (L - 1) := by
    conv_rhs => rw [h2L]
    have hlt : L - 1 < L := by omega
    rw [dpDeriv_succ_lt L π q (2 * L - 1) (L - 1) hlt]
    have hpeq : L - 1 = q.1 := rfl
    rw [if_pos hpeq]
    have hL1p : L - 1 + 1 = L := by omega
    have hL1m : L - 1 - 1 = L - 2 := by omega
    rw [hL1p, hL1m, dpVal_of_ge L π (2 * L - 1) L le_rfl]
    have hd1 := dpDeriv_nonneg L π hπ0 hπ1 q (2 * L - 1) L
    have hd2 := dpDeriv_nonneg L π hπ0 hπ1 q (2 * L - 1) (L - 2)
    have hp0 := hπ0 ⟨L - 1, hlt⟩
    have hp1 := hπ1 ⟨L - 1, hlt⟩
    nlinarith
  have hfail : ((1 + Real.exp M)⁻¹) ^ (2 * L - 1) ≤ 1 - dpVal L π (2 * L - 1) (L - 2) := by
    have hsub := dpVal_one_sub_ge L π (1 - (1 + Real.exp M)⁻¹) hπ0 hπ_hi
      (by linarith) (2 * L - 1) (L - 2) (by omega)
    simpa [sub_sub_cancel] using hsub
  have hsig_ge : ((1 + Real.exp M)⁻¹) ^ 2 ≤ π q * (1 - π q) := by
    rw [sq]
    exact mul_le_mul (hπ_lo q) (h1mπ_lo q) hbase_pos.le (hπ0 q)
  have hinv_nn : (0 : ℝ) ≤ 1 / ((L + 1 : ℕ) : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hpow_eq : ((1 + Real.exp M)⁻¹) ^ (2 * L + 1) =
      ((1 + Real.exp M)⁻¹) ^ (2 * L - 1) * ((1 + Real.exp M)⁻¹) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow_eq]
  unfold rlSignal
  have h1 : (1 / ((L + 1 : ℕ) : ℝ)) * ((1 + Real.exp M)⁻¹) ^ (2 * L - 1) ≤
      (1 / ((L + 1 : ℕ) : ℝ)) * ∑ p : Fin (L + 1), dpDeriv L π q (2 * L) p.1 :=
    mul_le_mul_of_nonneg_left (hfail.trans (hderiv_ge.trans hsum_ge)) hinv_nn
  have h1_nn : 0 ≤ (1 / ((L + 1 : ℕ) : ℝ)) * ((1 + Real.exp M)⁻¹) ^ (2 * L - 1) :=
    mul_nonneg hinv_nn (pow_nonneg hbase_pos.le _)
  have h2 := mul_le_mul h1 hsig_ge (pow_nonneg hbase_pos.le 2)
    (mul_nonneg hinv_nn (Finset.sum_nonneg fun p _ => dpDeriv_nonneg L π hπ0 hπ1 q (2 * L) p.1))
  linarith

lemma rlSignal_bounded_lower (L : ℕ) (hL : 2 ≤ L) {m : ℕ} (c : ℝ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ : Params m,
      (∀ p : Fin L, |networkOutput c θ (trainInput L p)| ≤ M) →
      δ ≤ totalSignal L (rlSignal L c) θ := by
  have hLp1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hbase : 0 < (1 + Real.exp M)⁻¹ := inv_pos.mpr (by linarith [Real.exp_pos M])
  refine ⟨(1 / ((L + 1 : ℕ) : ℝ)) * ((1 + Real.exp M)⁻¹) ^ (2 * L + 1),
    mul_pos (div_pos zero_lt_one hLp1) (pow_pos hbase _), fun θ hbd => ?_⟩
  have hlast := rlSignal_last_ge L hL c M hM θ hbd
  have hle : rlSignal L c θ ⟨L - 1, by omega⟩ ≤ totalSignal L (rlSignal L c) θ :=
    Finset.single_le_sum (fun p _ => rlSignal_nonneg L c θ p) (Finset.mem_univ _)
  exact hlast.trans hle

/-- **RL at `ε = 0`: Pathwise probe monotonicity** for every `L ≥ 1`, `m ≥ 1`, `c ≥ 0`,
`η ≥ 0`, and every initialization `θ`. -/
theorem rl_probe_output_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (θ : Params m) :
    networkOutput c θ (probeInput L) ≤
      networkOutput c (nonnegStep L m c η (rlSignal L c) θ) (probeInput L) :=
  nonneg_probe_output_mono hc hη (rlSignal L c) (rlSignal_nonneg L c) θ

/-- **RL at `ε = 0`: Trajectory probe monotonicity.** -/
theorem rl_traj_mono {L m : ℕ} {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (θ₀ : Params m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    networkOutput c (nonnegTraj L m c η (rlSignal L c) θ₀ k₁) (probeInput L) ≤
      networkOutput c (nonnegTraj L m c η (rlSignal L c) θ₀ k₂) (probeInput L) :=
  nonneg_traj_mono hc hη (rlSignal L c) (rlSignal_nonneg L c) θ₀ hk

/-- **RL at `ε = 0`: Any positively all-active neuron on `S_0` drives `f_{θ_k}^{RL}(x*) → +∞`**
for every `L ≥ 2`, `m ≥ 1`, `c > 0`, `η > 0`. -/
theorem rl_allActive_implies_probe_diverges {L m : ℕ} (hL : 2 ≤ L) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (θ₀ : Params m) (j₀ : Fin m) (hact : isAllActiveS0 L θ₀ j₀)
    (T : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      T < networkOutput c (nonnegTraj L m c η (rlSignal L c) θ₀ k) (probeInput L) :=
  allActive_implies_probe_diverges (by omega) hc hη (rlSignal L c) (rlSignal_nonneg L c)
    (rlSignal_bounded_lower L hL c) θ₀ j₀ hact T

/-! ### Section 6: Sharp Cone-Angle Bound, Initialization Law, and NNGP Positive Definiteness -/

/-- Algebraic proof that the cosine squared of the aperture angle `θ_0(L)` between
`v_0 = (1, 0, L)` and `v_1 = (1, L - 1, L)` exceeds `1 / 2` for every `L ≥ 1`,
proving `θ_0(L) < π / 4`, `d_0(L) = 1/2 - θ_0(L)/(2π) > 3/8`, and `d_0(L)/2 > 3/16`. -/
theorem s0_aperture_sq_gt_half (L : ℕ) (hL : 1 ≤ L) :
    ((1 : ℝ) + (L : ℝ) ^ 2) * ((1 : ℝ) + ((L : ℝ) - 1) ^ 2 + (L : ℝ) ^ 2) <
      2 * ((1 : ℝ) + (L : ℝ) ^ 2) ^ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1pos : (0 : ℝ) < 1 + (L : ℝ) ^ 2 := by positivity
  nlinarith

/-- Exact initialization-law partition of unity:
`(1 - 2^{-m})/2 + (1 - 2^{-m})/2 + 2^{-m} = 1`, and proxy/goal probabilities are `< 1/2`. -/
theorem init_law_identities (m : ℕ) :
    (1 - (2 : ℝ)⁻¹ ^ m) / 2 + (1 - (2 : ℝ)⁻¹ ^ m) / 2 + (2 : ℝ)⁻¹ ^ m = 1 ∧
    (1 - (2 : ℝ)⁻¹ ^ m) / 2 < 1 / 2 := by
  constructor
  · ring
  · have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
    linarith

/-- Sharp universal finite-width lower envelope `1 - (13/16)^m → 1` as `m → ∞`
(strictly sharper than `1 - (15/16)^m` because `d_0(L)/2 > 3/16` for all `L ≥ 1`). -/
theorem sharp_prob_envelope_tendsto_one :
    Filter.Tendsto (fun m : ℕ => (1 : ℝ) - ((13 : ℝ) / 16) ^ m)
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun m : ℕ => ((13 : ℝ) / 16) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using Filter.Tendsto.const_sub (1 : ℝ) h0

/-- The `L + 1` inputs `(x_0, ..., x_{L-1}, x*)` for the NNGP Gram matrix. -/
def allInputs (L : ℕ) (i : Fin (L + 1)) : Fin 3 → ℝ :=
  if h : i.1 < L then trainInput L ⟨i.1, h⟩ else probeInput L

/-- Unconditional linear independence of `u ↦ relu(u · v_i)` on `S_0 ∪ {x*}` for all `L ≥ 2`,
proving that the ReLU NNGP Gram matrix is strictly positive definite and `Q(L) < 1`. -/
theorem nngp_relu_linear_indep {L : ℕ} (hL : 2 ≤ L) (α : Fin (L + 1) → ℝ)
    (hzero : ∀ u : Fin 3 → ℝ, ∑ i : Fin (L + 1), α i * relu (dot u (allInputs L i)) = 0) :
    ∀ i : Fin (L + 1), α i = 0 := by
  have hprobe : α (Fin.last L) = 0 := by
    have hu := hzero ![1, 0, -1]
    rw [Fin.sum_univ_castSucc] at hu
    have htrain : ∑ p : Fin L,
        α p.castSucc * relu (dot ![1, 0, -1] (allInputs L p.castSucc)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hdot : dot ![1, 0, -1] (allInputs L p.castSucc) = 1 - (L : ℝ) := by
        simp [allInputs, dot, trainInput, Fin.sum_univ_three]; ring
      have hle : 1 - (L : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      rw [hdot, relu_of_nonpos hle, mul_zero]
    have hlast : dot ![1, 0, -1] (allInputs L (Fin.last L)) = 1 := by
      simp [allInputs, Fin.last, dot, probeInput, Fin.sum_univ_three]
    rw [htrain, zero_add, hlast, relu_of_pos zero_lt_one, mul_one] at hu
    simpa [Fin.last] using hu
  have htrain_all : ∀ k : ℕ, ∀ p : Fin L, L - 1 - k ≤ p.1 → α p.castSucc = 0 := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hp_eq : p.1 = L - 1 := by omega
      have hu := hzero ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
      rw [Fin.sum_univ_castSucc] at hu
      have hlast_z : α (Fin.last L) * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
          (allInputs L (Fin.last L))) = 0 := by
        simpa [Fin.last] using congrArg (· * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
          (allInputs L (Fin.last L)))) hprobe
      rw [hlast_z, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hu
      have hothers : ∑ q ∈ Finset.univ.erase p,
          α q.castSucc * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hlt : q.1 < p.1 := by omega
        have hdot : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc) =
            (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 := by
          simp [allInputs, dot, trainInput, Fin.sum_univ_three]; ring
        have hle : (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 ≤ 0 := by
          have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hlt
          linarith
        rw [hdot, relu_of_nonpos hle, mul_zero]
      have hself : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L p.castSucc) = 1 / 2 := by
        simp [allInputs, dot, trainInput, Fin.sum_univ_three]
      rw [hothers, add_zero, hself, relu_of_pos (by norm_num)] at hu
      linarith
    | succ k ih =>
      intro p hp
      by_cases hgt : L - 1 - k ≤ p.1
      · exact ih p hgt
      · have hu := hzero ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
        rw [Fin.sum_univ_castSucc] at hu
        have hlast_z : α (Fin.last L) * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
            (allInputs L (Fin.last L))) = 0 := by
          simpa [Fin.last] using congrArg (· * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ]
            (allInputs L (Fin.last L)))) hprobe
        rw [hlast_z, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hu
        have hothers : ∑ q ∈ Finset.univ.erase p,
            α q.castSucc * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc)) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : q ≠ p := (Finset.mem_erase.mp hq).1
          by_cases hqgt : p.1 < q.1
          · rw [ih q (by omega), zero_mul]
          · have hlt : q.1 < p.1 := by omega
            have hdot : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc) =
                (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 := by
              simp [allInputs, dot, trainInput, Fin.sum_univ_three]; ring
            have hle : (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 ≤ 0 := by
              have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hlt
              linarith
            rw [hdot, relu_of_nonpos hle, mul_zero]
        have hself : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L p.castSucc) = 1 / 2 := by
          simp [allInputs, dot, trainInput, Fin.sum_univ_three]
        rw [hothers, add_zero, hself, relu_of_pos (by norm_num)] at hu
        linarith
  intro i
  by_cases hi : i.1 < L
  · exact htrain_all (L - 1) ⟨i.1, hi⟩ (by omega)
  · have hi_eq : i = Fin.last L := by
      have hi2 : i.1 < L + 1 := i.2
      apply Fin.ext; dsimp [Fin.last]; omega
    rw [hi_eq]; exact hprobe

#print axioms allDead_fixed
#print axioms allDead_traj_const
#print axioms dead_S0_iff_endpoints
#print axioms active_S0_iff_endpoints
#print axioms dead_Splus_iff_five_rays
#print axioms nonneg_probe_output_mono
#print axioms allActive_implies_probe_diverges
#print axioms bc_probe_output_mono
#print axioms bc_allActive_implies_probe_diverges
#print axioms dpDeriv_nonneg
#print axioms rlSignal_last_ge
#print axioms rl_probe_output_mono
#print axioms rl_allActive_implies_probe_diverges
#print axioms s0_aperture_sq_gt_half
#print axioms init_law_identities
#print axioms sharp_prob_envelope_tendsto_one
#print axioms nngp_relu_linear_indep

end MaisO91

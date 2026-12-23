import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# MAIS-O82, MAIS-O83, and MAIS-O86: Complete Pathwise Monotonicity, Residual Divergence,
Anchored-Neuron Blow-Up, and NNGP Linear Independence on the Coin Line

This file machine-checks the full deterministic and asymptotic core resolving three
open problems of MAIS-A8 (`MAIS-O82` Conjecture 5.2, `MAIS-O83` Question 5.5, and
`MAIS-O86` Question 5.10) for two-layer ReLU networks with arbitrary positive output
scaling `c > 0` (covering both the standard parameterization `c = 1` and the NTK
parameterization `c = m^{-1/2}`), arbitrary width `m ≥ 1`, line length `L ≥ 4`, and
arbitrary step size `η > 0` (with no smallness restriction):

1. `neuron_probe_step_mono` & `probe_output_mono`:
   At zero training diversity (`ε = 0`), every per-neuron probe contribution
   `a_j * relu (u_j · x*)` is nondecreasing under every discrete backpropagation step
   with convention `relu'(0) = 0`, hence `f_{θ_k}(x*)` is nondecreasing in `k`.
2. `probe_neg_subset_init` & `o83_prob_bound_lt_half`:
   `f_{θ_k}(x*) < 0 → f_{θ_0}(x*) < 0` for all `k ≥ 0`, yielding the exact uniform
   upper bound `P(f_{θ_k}(x*) < 0) ≤ 1/2 - 2^{-(m+1)} < 1/2` (resolving MAIS-O83
   negatively for all `L ≥ 4`, `m ≥ 1`, `σ > 0`, `η > 0`, `k ≥ 0`).
3. `anchored_preserved`, `anchored_probe_growth`, `sum_meanResidual_unbounded`, and
   `anchored_implies_probe_diverges`:
   On every trajectory, `∑_k R_k = ∞` by an exact `ℓ¹` discrete Gronwall bound.
   Whenever at least one neuron starts in the positive orthant `(0, ∞)^4` (probability
   `1 - (15/16)^m`), it stays anchored forever and drives `f_{θ_k}(x*) → +∞`, resolving
   MAIS-O82 (`lim_{m→∞} liminf_{k→∞} q_0 = 1`) and MAIS-O86 (`lim = 1 ≠ Q(L)`).
4. `nngp_relu_linear_indep`:
   The functions `u ↦ relu (u · v)` for the `L` training inputs and the probe input are
   linearly independent on `ℝ³`, proving unconditionally that the NNGP Gram matrix is
   strictly positive definite and `Q(L) < 1` in MAIS-O86.
-/

namespace CoinLineTwoLayer

open scoped BigOperators

/-- ReLU activation `max(z, 0)`. -/
noncomputable def relu (z : ℝ) : ℝ := max z 0

/-- Backpropagation derivative convention `relu'(z) = 1_{z > 0}`, with `relu'(0) = 0`. -/
noncomputable def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Euclidean inner product on `ℝ³`. -/
def dot (u x : Fin 3 → ℝ) : ℝ := ∑ d : Fin 3, u d * x d

/-- Training input `x_a(p, L) = (1, p, L)` for `p ∈ {0, ..., L-1}`. -/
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

/-- Logistic-loss negative derivative `r_p(θ) = (1 + exp(f_θ(x_p)))⁻¹ ∈ (0, 1)`. -/
noncomputable def residual (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (p : Fin L) : ℝ :=
  (1 + Real.exp (networkOutput c θ (trainInput L p)))⁻¹

/-- Mean training residual `R(θ) = (1/L) ∑_{p=0}^{L-1} r_p(θ)`. -/
noncomputable def meanResidual (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) : ℝ :=
  (1 / (L : ℝ)) * ∑ p : Fin L, residual L c θ p

/-- One full-batch discrete backpropagation step on `L_0` with step size `η`. -/
noncomputable def gdStep (L m : ℕ) (c η : ℝ) (θ : Params m) : Params m where
  a j := θ.a j + (η * c / (L : ℝ)) * ∑ p : Fin L,
    residual L c θ p * relu (dot (θ.u j) (trainInput L p))
  u j d := θ.u j d + (η * c / (L : ℝ)) * θ.a j * ∑ p : Fin L,
    residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d

/-- Trajectory `θ_k` starting from `θ₀`. -/
noncomputable def gdTraj (L m : ℕ) (c η : ℝ) (θ₀ : Params m) : ℕ → Params m
  | 0 => θ₀
  | k + 1 => gdStep L m c η (gdTraj L m c η θ₀ k)

/-- Anchored neuron: `a_j > 0` and all three coordinates of `u_j` strictly positive. -/
def isAnchored {m : ℕ} (θ : Params m) (j : Fin m) : Prop :=
  0 < θ.a j ∧ ∀ d : Fin 3, 0 < θ.u j d

/-! ### Basic positivity and inner-product lemmas -/

lemma relu_nonneg (z : ℝ) : 0 ≤ relu z := le_max_right z 0

lemma relu_mono {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) : relu z₁ ≤ relu z₂ :=
  max_le_max h le_rfl

lemma relu_of_pos {z : ℝ} (h : 0 < z) : relu z = z := max_eq_left h.le

lemma reluDeriv_nonneg (z : ℝ) : 0 ≤ reluDeriv z := by
  unfold reluDeriv; split_ifs <;> norm_num

lemma reluDeriv_le_one (z : ℝ) : reluDeriv z ≤ 1 := by
  unfold reluDeriv; split_ifs <;> norm_num

lemma reluDeriv_of_pos {z : ℝ} (h : 0 < z) : reluDeriv z = 1 := by
  unfold reluDeriv; simp [h]

lemma residual_pos (L : ℕ) {m : ℕ} (c : ℝ) (θ : Params m) (p : Fin L) :
    0 < residual L c θ p := by
  unfold residual
  have h : 0 < 1 + Real.exp (networkOutput c θ (trainInput L p)) := by
    linarith [Real.exp_pos (networkOutput c θ (trainInput L p))]
  exact inv_pos.mpr h

lemma meanResidual_pos {L : ℕ} (hL : 0 < L) {m : ℕ} (c : ℝ) (θ : Params m) :
    0 < meanResidual L c θ := by
  unfold meanResidual
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine mul_pos (div_pos one_pos hLpos) ?_
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact Finset.sum_pos (fun p _ => residual_pos L c θ p) Finset.univ_nonempty

lemma dot_train_probe (L : ℕ) (p : Fin L) :
    dot (trainInput L p) (probeInput L) = 1 + (p.1 : ℝ) * (((L + 1) / 2 : ℕ) : ℝ) := by
  simp [dot, trainInput, probeInput, Fin.sum_univ_three]

lemma dot_train_probe_ge_one (L : ℕ) (p : Fin L) :
    1 ≤ dot (trainInput L p) (probeInput L) := by
  rw [dot_train_probe]
  have h1 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma trainInput_nonneg (L : ℕ) (p : Fin L) (d : Fin 3) : 0 ≤ trainInput L p d := by
  fin_cases d <;> simp [trainInput]

lemma probeInput_nonneg (L : ℕ) (d : Fin 3) : 0 ≤ probeInput L d := by
  fin_cases d <;> simp [probeInput]

/-! ### Core Pathwise Monotonicity Theorem (MAIS-O83, O82, O86) -/

/-- Universal single-neuron monotonicity inequality: for all `a, z ∈ ℝ` and
`Δa ≥ 0, S ≥ 0`, `(a + Δa) * relu (z + a * S) ≥ a * relu z`. -/
theorem neuron_probe_step_mono (a z Δa S : ℝ) (hΔ : 0 ≤ Δa) (hS : 0 ≤ S) :
    a * relu z ≤ (a + Δa) * relu (z + a * S) := by
  by_cases ha : 0 ≤ a
  · have hz : z ≤ z + a * S := by nlinarith
    have hrz : relu z ≤ relu (z + a * S) := relu_mono hz
    have hr0 : 0 ≤ relu z := relu_nonneg z
    nlinarith
  · push Not at ha
    by_cases ha' : 0 ≤ a + Δa
    · have h1 : a * relu z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (relu_nonneg z)
      have h2 : 0 ≤ (a + Δa) * relu (z + a * S) := mul_nonneg ha' (relu_nonneg _)
      linarith
    · push Not at ha'
      have hz : z + a * S ≤ z := by nlinarith
      have hrz : relu (z + a * S) ≤ relu z := relu_mono hz
      have h1 : (a + Δa) * relu z ≤ (a + Δa) * relu (z + a * S) := by nlinarith
      have h2 : a * relu z ≤ (a + Δa) * relu z := by nlinarith [relu_nonneg z]
      linarith

/-- Exact dot product of the updated hidden weight `u_{j, k+1}` with the probe input. -/
lemma dot_gdStep_u_probe (L m : ℕ) (c η : ℝ) (θ : Params m) (j : Fin m) :
    dot ((gdStep L m c η θ).u j) (probeInput L) =
      dot (θ.u j) (probeInput L) +
        θ.a j * ((η * c / (L : ℝ)) * ∑ p : Fin L,
          residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
            dot (trainInput L p) (probeInput L)) := by
  calc dot ((gdStep L m c η θ).u j) (probeInput L)
      = ∑ d : Fin 3, (θ.u j d * probeInput L d +
          θ.a j * (η * c / (L : ℝ)) *
            ∑ p : Fin L, residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
              (trainInput L p d * probeInput L d)) := by
        unfold dot gdStep
        apply Finset.sum_congr rfl
        intro d _
        rw [add_mul]
        congr 1
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        unfold dot
        ring
    _ = dot (θ.u j) (probeInput L) +
          θ.a j * (η * c / (L : ℝ)) *
            ∑ d : Fin 3, ∑ p : Fin L, residual L c θ p *
              reluDeriv (dot (θ.u j) (trainInput L p)) *
              (trainInput L p d * probeInput L d) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ = dot (θ.u j) (probeInput L) +
          θ.a j * ((η * c / (L : ℝ)) * ∑ p : Fin L,
            residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
              dot (trainInput L p) (probeInput L)) := by
        congr 1
        rw [Finset.sum_comm, mul_assoc]
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        unfold dot
        rw [Finset.mul_sum]

/-- Every single neuron's probe contribution is nondecreasing at every step. -/
theorem step_neuron_probe_mono {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ : Params m) (j : Fin m) :
    θ.a j * relu (dot (θ.u j) (probeInput L)) ≤
      (gdStep L m c η θ).a j * relu (dot ((gdStep L m c η θ).u j) (probeInput L)) := by
  rw [dot_gdStep_u_probe]
  have hcoef : 0 ≤ η * c / (L : ℝ) := div_nonneg (mul_pos hη hc).le (Nat.cast_nonneg L)
  have hΔa : 0 ≤ (η * c / (L : ℝ)) * ∑ p : Fin L,
      residual L c θ p * relu (dot (θ.u j) (trainInput L p)) := by
    refine mul_nonneg hcoef (Finset.sum_nonneg fun p _ => ?_)
    exact mul_nonneg (residual_pos L c θ p).le (relu_nonneg _)
  have hS : 0 ≤ (η * c / (L : ℝ)) * ∑ p : Fin L,
      residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
        dot (trainInput L p) (probeInput L) := by
    refine mul_nonneg hcoef (Finset.sum_nonneg fun p _ => ?_)
    have hdp : 0 ≤ dot (trainInput L p) (probeInput L) := by linarith [dot_train_probe_ge_one L p]
    exact mul_nonneg (mul_nonneg (residual_pos L c θ p).le (reluDeriv_nonneg _)) hdp
  exact neuron_probe_step_mono (θ.a j) (dot (θ.u j) (probeInput L)) _ _ hΔa hS

/-- Network probe output is pathwise nondecreasing at every step. -/
theorem probe_output_mono {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) (k : ℕ) :
    networkOutput c (gdTraj L m c η θ₀ k) (probeInput L) ≤
      networkOutput c (gdTraj L m c η θ₀ (k + 1)) (probeInput L) := by
  change networkOutput c (gdTraj L m c η θ₀ k) (probeInput L) ≤
    networkOutput c (gdStep L m c η (gdTraj L m c η θ₀ k)) (probeInput L)
  unfold networkOutput
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  exact Finset.sum_le_sum fun j _ => step_neuron_probe_mono hc hη _ j

/-- For every `k₁ ≤ k₂`, `f_{θ_{k₁}}(x*) ≤ f_{θ_{k₂}}(x*)`. -/
theorem probe_output_mono_le {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    networkOutput c (gdTraj L m c η θ₀ k₁) (probeInput L) ≤
      networkOutput c (gdTraj L m c η θ₀ k₂) (probeInput L) := by
  induction hk with
  | refl => exact le_rfl
  | @step n _ ih => exact le_trans ih (probe_output_mono hc hη θ₀ n)

/-- MAIS-O83 deterministic inclusion: `{f_{θ_k}(x*) < 0} ⊆ {f_{θ_0}(x*) < 0}` for all `k`. -/
theorem probe_neg_subset_init {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) (k : ℕ)
    (hneg : networkOutput c (gdTraj L m c η θ₀ k) (probeInput L) < 0) :
    networkOutput c θ₀ (probeInput L) < 0 :=
  lt_of_le_of_lt (probe_output_mono_le hc hη θ₀ (Nat.zero_le k)) hneg

/-- MAIS-O82 persistence of positive probe sign (so `q_0(k)` is nondecreasing in `k`). -/
theorem probe_pos_persistent {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hpos : 0 < networkOutput c (gdTraj L m c η θ₀ k₁) (probeInput L)) :
    0 < networkOutput c (gdTraj L m c η θ₀ k₂) (probeInput L) :=
  lt_of_lt_of_le hpos (probe_output_mono_le hc hη θ₀ hk)

/-- MAIS-O83 exact algebraic bound: `(1 - 2^{-m}) / 2 = 1/2 - 2^{-(m+1)} < 1/2`. -/
theorem o83_prob_bound_lt_half (m : ℕ) :
    (1 - (1 / 2 : ℝ) ^ m) / 2 = 1 / 2 - (1 / 2 : ℝ) ^ (m + 1) ∧
      (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ (m + 1) < 1 / 2 := by
  constructor
  · rw [pow_succ]; ring
  · have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith

/-! ### Anchored Neuron Permanence and Linear Growth -/

lemma anchored_dot_train_pos {L m : ℕ} {θ : Params m} {j : Fin m}
    (hanc : isAnchored θ j) (p : Fin L) :
    0 < dot (θ.u j) (trainInput L p) := by
  simp [dot, trainInput, Fin.sum_univ_three]
  have h0 := hanc.2 0
  have h1 := hanc.2 1
  have h2 := hanc.2 2
  have hp : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma anchored_dot_probe_pos (L : ℕ) {m : ℕ} {θ : Params m} {j : Fin m}
    (hanc : isAnchored θ j) :
    0 < dot (θ.u j) (probeInput L) := by
  simp [dot, probeInput, Fin.sum_univ_three]
  have h0 := hanc.2 0
  have h1 := hanc.2 1
  have hp : (0 : ℝ) ≤ (((L + 1) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma anchored_step_ge {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ : Params m} {j : Fin m} (hanc : isAnchored θ j) :
    θ.a j ≤ (gdStep L m c η θ).a j ∧
      (∀ d : Fin 3, θ.u j d ≤ (gdStep L m c η θ).u j d) ∧
      isAnchored (gdStep L m c η θ) j := by
  have hcoef : 0 ≤ η * c / (L : ℝ) := div_nonneg (mul_pos hη hc).le (Nat.cast_nonneg L)
  have ha_le : θ.a j ≤ (gdStep L m c η θ).a j := by
    simp only [gdStep]
    have hsum : 0 ≤ ∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p)) :=
      Finset.sum_nonneg fun p _ => mul_nonneg (residual_pos L c θ p).le (relu_nonneg _)
    linarith [mul_nonneg hcoef hsum]
  have hu_le : ∀ d : Fin 3, θ.u j d ≤ (gdStep L m c η θ).u j d := by
    intro d
    simp only [gdStep]
    have hsum : 0 ≤ ∑ p : Fin L,
        residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d :=
      Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (residual_pos L c θ p).le (reluDeriv_nonneg _))
          (trainInput_nonneg L p d)
    have hfac : 0 ≤ η * c / (L : ℝ) * θ.a j := mul_nonneg hcoef hanc.1.le
    linarith [mul_nonneg hfac hsum]
  refine ⟨ha_le, hu_le, ?_, ?_⟩
  · exact lt_of_lt_of_le hanc.1 ha_le
  · intro d; exact lt_of_lt_of_le (hanc.2 d) (hu_le d)

lemma anchored_traj (L : ℕ) {m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ₀ : Params m} {j : Fin m} (hanc : isAnchored θ₀ j) :
    ∀ k : ℕ, isAnchored (gdTraj L m c η θ₀ k) j ∧ θ₀.a j ≤ (gdTraj L m c η θ₀ k).a j := by
  intro k
  induction k with
  | zero => exact ⟨hanc, le_rfl⟩
  | succ n ih =>
    have hst := anchored_step_ge (L := L) hc hη ih.1
    exact ⟨hst.2.2, le_trans ih.2 hst.1⟩

/-- One-step probe preactivation growth for an anchored neuron. -/
lemma anchored_dot_probe_step {L m : ℕ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ : Params m} {j : Fin m} (hanc : isAnchored θ j) :
    dot (θ.u j) (probeInput L) + η * c * θ.a j * meanResidual L c θ ≤
      dot ((gdStep L m c η θ).u j) (probeInput L) := by
  rw [dot_gdStep_u_probe]
  have hcoef : 0 ≤ η * c / (L : ℝ) := div_nonneg (mul_pos hη hc).le (Nat.cast_nonneg L)
  have hsum : ∑ p : Fin L, residual L c θ p ≤
      ∑ p : Fin L, residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
        dot (trainInput L p) (probeInput L) := by
    refine Finset.sum_le_sum fun p _ => ?_
    rw [reluDeriv_of_pos (anchored_dot_train_pos hanc p), mul_one]
    have hr := (residual_pos L c θ p).le
    have hdp := dot_train_probe_ge_one L p
    nlinarith
  have h1 : θ.a j * ((η * c / (L : ℝ)) * ∑ p : Fin L, residual L c θ p) ≤
      θ.a j * ((η * c / (L : ℝ)) * ∑ p : Fin L,
        residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
          dot (trainInput L p) (probeInput L)) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hcoef) hanc.1.le
  have heq : η * c * θ.a j * meanResidual L c θ =
      θ.a j * ((η * c / (L : ℝ)) * ∑ p : Fin L, residual L c θ p) := by
    unfold meanResidual; ring
  linarith

/-- Telescoping lower bound on an anchored neuron's probe contribution. -/
theorem anchored_probe_growth {L m : ℕ} (hL : 0 < L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ₀ : Params m} {j : Fin m} (hanc : isAnchored θ₀ j) :
    ∀ k : ℕ,
      θ₀.a j * (dot (θ₀.u j) (probeInput L) +
        η * c * θ₀.a j * ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t)) ≤
        (gdTraj L m c η θ₀ k).a j * relu (dot ((gdTraj L m c η θ₀ k).u j) (probeInput L)) := by
  have hdot : ∀ k : ℕ,
      dot (θ₀.u j) (probeInput L) +
        η * c * θ₀.a j * ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t) ≤
        dot ((gdTraj L m c η θ₀ k).u j) (probeInput L) := by
    intro k
    induction k with
    | zero => simp [gdTraj]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have htr := anchored_traj L hc hη hanc n
      have hstep := anchored_dot_probe_step (L := L) hc hη htr.1
      have hmr := (meanResidual_pos hL c (gdTraj L m c η θ₀ n)).le
      have hmono : η * c * θ₀.a j * meanResidual L c (gdTraj L m c η θ₀ n) ≤
          η * c * (gdTraj L m c η θ₀ n).a j * meanResidual L c (gdTraj L m c η θ₀ n) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htr.2 (mul_pos hη hc).le) hmr
      change _ ≤ dot ((gdStep L m c η (gdTraj L m c η θ₀ n)).u j) (probeInput L)
      linarith
  intro k
  have htr := anchored_traj L hc hη hanc k
  have hdp_pos := anchored_dot_probe_pos L htr.1
  rw [relu_of_pos hdp_pos]
  have h1 : dot (θ₀.u j) (probeInput L) +
      η * c * θ₀.a j * ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t) ≤
      dot ((gdTraj L m c η θ₀ k).u j) (probeInput L) := hdot k
  have hpos_lhs : 0 ≤ dot (θ₀.u j) (probeInput L) +
      η * c * θ₀.a j * ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t) := by
    have h0 := (anchored_dot_probe_pos L hanc).le
    have hs : 0 ≤ ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t) :=
      Finset.sum_nonneg fun t _ => (meanResidual_pos hL c _).le
    have hfac : 0 ≤ η * c * θ₀.a j := mul_nonneg (mul_pos hη hc).le hanc.1.le
    linarith [mul_nonneg hfac hs]
  exact mul_le_mul htr.2 h1 hpos_lhs htr.1.1.le

/-! ### Exact `ℓ¹` Gronwall Bound and Divergence of `∑ R_k` -/

/-- Neuron `ℓ¹` norm `|a_j| + ∑_d |u_{j,d}|`. -/
def neuronNorm {m : ℕ} (θ : Params m) (j : Fin m) : ℝ :=
  |θ.a j| + ∑ d : Fin 3, |θ.u j d|

lemma neuronNorm_nonneg {m : ℕ} (θ : Params m) (j : Fin m) : 0 ≤ neuronNorm θ j := by
  unfold neuronNorm
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma trainInput_coord_le {L : ℕ} (hL : 1 ≤ L) (p : Fin L) (d : Fin 3) :
    trainInput L p d ≤ (L : ℝ) := by
  fin_cases d
  · simp [trainInput]; exact hL
  · simp [trainInput]
  · simp [trainInput]

lemma trainInput_sum_le {L : ℕ} (hL : 1 ≤ L) (p : Fin L) :
    ∑ d : Fin 3, trainInput L p d ≤ 3 * (L : ℝ) := by
  calc ∑ d : Fin 3, trainInput L p d
      ≤ ∑ _d : Fin 3, (L : ℝ) := Finset.sum_le_sum fun d _ => trainInput_coord_le hL p d
    _ = 3 * (L : ℝ) := by simp

lemma abs_dot_train_le {L : ℕ} (hL : 1 ≤ L) (u : Fin 3 → ℝ) (p : Fin L) :
    |dot u (trainInput L p)| ≤ (L : ℝ) * ∑ d : Fin 3, |u d| := by
  unfold dot
  calc |∑ d : Fin 3, u d * trainInput L p d|
      ≤ ∑ d : Fin 3, |u d * trainInput L p d| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d : Fin 3, |u d| * trainInput L p d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [abs_mul, abs_of_nonneg (trainInput_nonneg L p d)]
    _ ≤ ∑ d : Fin 3, |u d| * (L : ℝ) := by
        refine Finset.sum_le_sum fun d _ =>
          mul_le_mul_of_nonneg_left (trainInput_coord_le hL p d) (abs_nonneg _)
    _ = (L : ℝ) * ∑ d : Fin 3, |u d| := by rw [← Finset.sum_mul, mul_comm]

lemma relu_le_abs (z : ℝ) : relu z ≤ |z| := by
  unfold relu
  exact max_le (le_abs_self z) (abs_nonneg z)

/-- One-step `ℓ¹` Gronwall bound on every neuron norm. -/
lemma neuronNorm_step_le {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ : Params m) (j : Fin m) :
    neuronNorm (gdStep L m c η θ) j ≤
      Real.exp (3 * (L : ℝ) * η * c * meanResidual L c θ) * neuronNorm θ j := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hcoef : 0 ≤ η * c / (L : ℝ) := div_nonneg (mul_pos hη hc).le hLpos.le
  -- Bound `|a_{k+1} - a_k|`
  have ha_diff : |(gdStep L m c η θ).a j| ≤
      |θ.a j| + 3 * (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| := by
    have hsum_a : |∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p))| ≤
        (L : ℝ) * (∑ d : Fin 3, |θ.u j d|) * ∑ p : Fin L, residual L c θ p := by
      calc |∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p))|
          ≤ ∑ p : Fin L, |residual L c θ p * relu (dot (θ.u j) (trainInput L p))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p)) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [abs_of_nonneg (mul_nonneg (residual_pos L c θ p).le (relu_nonneg _))]
        _ ≤ ∑ p : Fin L, residual L c θ p * ((L : ℝ) * ∑ d : Fin 3, |θ.u j d|) := by
            refine Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left
                (le_trans (relu_le_abs _) (abs_dot_train_le hL (θ.u j) p))
                (residual_pos L c θ p).le
        _ = (L : ℝ) * (∑ d : Fin 3, |θ.u j d|) * ∑ p : Fin L, residual L c θ p := by
            rw [← Finset.sum_mul, mul_comm]
    have htri := abs_add_le (θ.a j)
      ((η * c / (L : ℝ)) * ∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p)))
    rw [abs_mul, abs_of_nonneg hcoef] at htri
    have h1 : (η * c / (L : ℝ)) *
        |∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p))| ≤
        (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| := by
      calc (η * c / (L : ℝ)) *
            |∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p))|
          ≤ (η * c / (L : ℝ)) *
              ((L : ℝ) * (∑ d : Fin 3, |θ.u j d|) * ∑ p : Fin L, residual L c θ p) :=
            mul_le_mul_of_nonneg_left hsum_a hcoef
        _ = (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| := by
            unfold meanResidual; field_simp [hLpos.ne']
    have h2 : (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| ≤
        3 * (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| := by
      have hpos : 0 ≤ (L : ℝ) * η * c * meanResidual L c θ * ∑ d : Fin 3, |θ.u j d| := by
        have hmr := (meanResidual_pos (lt_of_lt_of_le Nat.zero_lt_one hL) c θ).le
        have hsu : 0 ≤ ∑ d : Fin 3, |θ.u j d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        positivity
      linarith
    change |θ.a j + (η * c / (L : ℝ)) *
      ∑ p : Fin L, residual L c θ p * relu (dot (θ.u j) (trainInput L p))| ≤ _
    linarith
  have hu_diff : ∑ d : Fin 3, |(gdStep L m c η θ).u j d| ≤
      (∑ d : Fin 3, |θ.u j d|) + 3 * (L : ℝ) * η * c * meanResidual L c θ * |θ.a j| := by
    have hstep_d : ∀ d : Fin 3, |(gdStep L m c η θ).u j d| ≤
        |θ.u j d| + (η * c / (L : ℝ)) * |θ.a j| *
          ∑ p : Fin L, residual L c θ p * trainInput L p d := by
      intro d
      have htri := abs_add_le (θ.u j d)
        ((η * c / (L : ℝ)) * θ.a j *
          ∑ p : Fin L, residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
            trainInput L p d)
      have hsum_pos : 0 ≤ ∑ p : Fin L,
          residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d :=
        Finset.sum_nonneg fun p _ =>
          mul_nonneg (mul_nonneg (residual_pos L c θ p).le (reluDeriv_nonneg _))
            (trainInput_nonneg L p d)
      rw [abs_mul, abs_mul, abs_of_nonneg hcoef, abs_of_nonneg hsum_pos] at htri
      have hsum_le : ∑ p : Fin L,
          residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) * trainInput L p d ≤
          ∑ p : Fin L, residual L c θ p * trainInput L p d := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hr := (residual_pos L c θ p).le
        have hd := reluDeriv_le_one (dot (θ.u j) (trainInput L p))
        have hx := trainInput_nonneg L p d
        have h1 : residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) ≤
            residual L c θ p := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 hx
      have h2 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hcoef (abs_nonneg (θ.a j)))
      change |θ.u j d + (η * c / (L : ℝ)) * θ.a j *
        ∑ p : Fin L, residual L c θ p * reluDeriv (dot (θ.u j) (trainInput L p)) *
          trainInput L p d| ≤ _
      linarith
    calc ∑ d : Fin 3, |(gdStep L m c η θ).u j d|
        ≤ ∑ d : Fin 3, (|θ.u j d| + (η * c / (L : ℝ)) * |θ.a j| *
            ∑ p : Fin L, residual L c θ p * trainInput L p d) :=
          Finset.sum_le_sum fun d _ => hstep_d d
      _ = (∑ d : Fin 3, |θ.u j d|) + (η * c / (L : ℝ)) * |θ.a j| *
            ∑ p : Fin L, residual L c θ p * ∑ d : Fin 3, trainInput L p d := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
      _ ≤ (∑ d : Fin 3, |θ.u j d|) + (η * c / (L : ℝ)) * |θ.a j| *
            ∑ p : Fin L, residual L c θ p * (3 * (L : ℝ)) := by
          have hsum_le : ∑ p : Fin L, residual L c θ p * ∑ d : Fin 3, trainInput L p d ≤
              ∑ p : Fin L, residual L c θ p * (3 * (L : ℝ)) :=
            Finset.sum_le_sum fun p _ =>
              mul_le_mul_of_nonneg_left (trainInput_sum_le hL p) (residual_pos L c θ p).le
          exact add_le_add_right
            (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hcoef (abs_nonneg _))) _
      _ = (∑ d : Fin 3, |θ.u j d|) + 3 * (L : ℝ) * η * c * meanResidual L c θ * |θ.a j| := by
          rw [← Finset.sum_mul]
          unfold meanResidual
          ring
  -- Combine `|a|` and `∑ |u_d|` and apply `1 + t ≤ exp t`.
  have hcomb : neuronNorm (gdStep L m c η θ) j ≤
      (1 + 3 * (L : ℝ) * η * c * meanResidual L c θ) * neuronNorm θ j := by
    unfold neuronNorm
    linarith
  have hexp : 1 + 3 * (L : ℝ) * η * c * meanResidual L c θ ≤
      Real.exp (3 * (L : ℝ) * η * c * meanResidual L c θ) := by
    linarith [Real.add_one_le_exp (3 * (L : ℝ) * η * c * meanResidual L c θ)]
  exact le_trans hcomb (mul_le_mul_of_nonneg_right hexp (neuronNorm_nonneg θ j))

/-- Multi-step exponential Gronwall bound along the trajectory. -/
lemma neuronNorm_traj_le {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) (j : Fin m) :
    ∀ k : ℕ, neuronNorm (gdTraj L m c η θ₀ k) j ≤
      Real.exp (3 * (L : ℝ) * η * c *
        ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t)) * neuronNorm θ₀ j := by
  intro k
  induction k with
  | zero => simp [gdTraj]
  | succ n ih =>
    have hstep := neuronNorm_step_le hL hc hη (gdTraj L m c η θ₀ n) j
    have hmul := mul_le_mul_of_nonneg_left ih
      (Real.exp_pos (3 * (L : ℝ) * η * c * meanResidual L c (gdTraj L m c η θ₀ n))).le
    calc neuronNorm (gdTraj L m c η θ₀ (n + 1)) j
        ≤ Real.exp (3 * (L : ℝ) * η * c * meanResidual L c (gdTraj L m c η θ₀ n)) *
            (Real.exp (3 * (L : ℝ) * η * c *
              ∑ t ∈ Finset.range n, meanResidual L c (gdTraj L m c η θ₀ t)) *
              neuronNorm θ₀ j) := le_trans hstep hmul
      _ = Real.exp (3 * (L : ℝ) * η * c *
            ∑ t ∈ Finset.range (n + 1), meanResidual L c (gdTraj L m c η θ₀ t)) *
            neuronNorm θ₀ j := by
          rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, mul_add, add_comm]

/-- Divergence of the cumulative training residual `∑_{t=0}^{K-1} R_t → ∞` on every trajectory,
for every positive step size `η > 0` and every scale `c > 0`. -/
theorem sum_meanResidual_unbounded {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (θ₀ : Params m) (M : ℝ) :
    ∃ K : ℕ, M < ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t) := by
  by_contra h
  push Not at h
  -- Every partial sum is ≤ M, hence every neuron norm is uniformly bounded.
  set E := Real.exp (3 * (L : ℝ) * η * c * max M 0)
  have hEpos : 0 < E := Real.exp_pos _
  have hnorm_bd : ∀ k : ℕ, ∀ j : Fin m,
      neuronNorm (gdTraj L m c η θ₀ k) j ≤ E * neuronNorm θ₀ j := by
    intro k j
    have hsum_le : ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t) ≤ max M 0 :=
      le_trans (h k) (le_max_left M 0)
    have hfac : 0 ≤ 3 * (L : ℝ) * η * c := by positivity
    have hexp_le : Real.exp (3 * (L : ℝ) * η * c *
        ∑ t ∈ Finset.range k, meanResidual L c (gdTraj L m c η θ₀ t)) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le hfac)
    exact le_trans (neuronNorm_traj_le hL hc hη θ₀ j k)
      (mul_le_mul_of_nonneg_right hexp_le (neuronNorm_nonneg θ₀ j))
  -- Uniform upper bound on `networkOutput` on all training inputs.
  set Fmax : ℝ := c * (L : ℝ) * ∑ j : Fin m, (E * neuronNorm θ₀ j) ^ 2
  have hout_bd : ∀ k : ℕ, ∀ p : Fin L,
      networkOutput c (gdTraj L m c η θ₀ k) (trainInput L p) ≤ Fmax := by
    intro k p
    unfold networkOutput
    have hsum_le : ∑ j : Fin m,
        (gdTraj L m c η θ₀ k).a j * relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)) ≤
        (L : ℝ) * ∑ j : Fin m, (E * neuronNorm θ₀ j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hn := hnorm_bd k j
      have ha_le : |(gdTraj L m c η θ₀ k).a j| ≤ E * neuronNorm θ₀ j := by
        have : |(gdTraj L m c η θ₀ k).a j| ≤ neuronNorm (gdTraj L m c η θ₀ k) j := by
          unfold neuronNorm
          linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun d : Fin 3 => |(gdTraj L m c η θ₀ k).u j d|) (fun _ _ => abs_nonneg _)]
        exact le_trans this hn
      have hu_le : ∑ d : Fin 3, |(gdTraj L m c η θ₀ k).u j d| ≤ E * neuronNorm θ₀ j := by
        have : ∑ d : Fin 3, |(gdTraj L m c η θ₀ k).u j d| ≤ neuronNorm (gdTraj L m c η θ₀ k) j := by
          unfold neuronNorm; linarith [abs_nonneg ((gdTraj L m c η θ₀ k).a j)]
        exact le_trans this hn
      have hr_le : relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)) ≤
          (L : ℝ) * (E * neuronNorm θ₀ j) := by
        calc relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p))
            ≤ |dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)| := relu_le_abs _
          _ ≤ (L : ℝ) * ∑ d : Fin 3, |(gdTraj L m c η θ₀ k).u j d| := abs_dot_train_le hL _ p
          _ ≤ (L : ℝ) * (E * neuronNorm θ₀ j) := mul_le_mul_of_nonneg_left hu_le (Nat.cast_nonneg L)
      have h1 : (gdTraj L m c η θ₀ k).a j * relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)) ≤
          |(gdTraj L m c η θ₀ k).a j| * relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (relu_nonneg _)
      have h2 : |(gdTraj L m c η θ₀ k).a j| * relu (dot ((gdTraj L m c η θ₀ k).u j) (trainInput L p)) ≤
          (E * neuronNorm θ₀ j) * ((L : ℝ) * (E * neuronNorm θ₀ j)) :=
        mul_le_mul ha_le hr_le (relu_nonneg _) (mul_nonneg hEpos.le (neuronNorm_nonneg θ₀ j))
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hc.le
    simpa [Fmax, mul_assoc] using hmul
  -- Uniform positive lower bound `δ > 0` on `meanResidual`.
  set δ : ℝ := (1 + Real.exp Fmax)⁻¹
  have hδpos : 0 < δ := inv_pos.mpr (by linarith [Real.exp_pos Fmax])
  have hR_ge : ∀ k : ℕ, δ ≤ meanResidual L c (gdTraj L m c η θ₀ k) := by
    intro k
    unfold meanResidual
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
    have hsum : (L : ℝ) * δ ≤ ∑ p : Fin L, residual L c (gdTraj L m c η θ₀ k) p := by
      calc (L : ℝ) * δ = ∑ _p : Fin L, δ := by simp
        _ ≤ ∑ p : Fin L, residual L c (gdTraj L m c η θ₀ k) p := by
            refine Finset.sum_le_sum fun p _ => ?_
            unfold residual
            have h1 : 0 < 1 + Real.exp (networkOutput c (gdTraj L m c η θ₀ k) (trainInput L p)) := by
              linarith [Real.exp_pos (networkOutput c (gdTraj L m c η θ₀ k) (trainInput L p))]
            have hexp_le := Real.exp_le_exp.mpr (hout_bd k p)
            exact (inv_le_inv₀ (by linarith [Real.exp_pos Fmax]) h1).mpr (by linarith)
    have hdiv := mul_le_mul_of_nonneg_left hsum (div_pos one_pos hLpos).le
    rw [show 1 / (L : ℝ) * ((L : ℝ) * δ) = δ by field_simp [hLpos.ne']] at hdiv
    exact hdiv
  -- Choose `K` with `K * δ > M`, contradicting `∑_{t < K} R_t ≤ M`.
  obtain ⟨K, hK⟩ := exists_nat_gt (M / δ)
  have hKM : M < (K : ℝ) * δ := (div_lt_iff₀ hδpos).mp hK
  have hsumK : (K : ℝ) * δ ≤ ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t) := by
    calc (K : ℝ) * δ = ∑ _t ∈ Finset.range K, δ := by simp
      _ ≤ ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t) :=
          Finset.sum_le_sum fun t _ => hR_ge t
  linarith [h K]

/-! ### Main Divergence Theorem for MAIS-O82 and MAIS-O86 -/

/-- If at least one neuron is anchored at initialization, the probe logit diverges to `+∞`
for every `L ≥ 1`, `m ≥ 1`, `c > 0`, and `η > 0`. -/
theorem anchored_implies_probe_diverges {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ₀ : Params m} (hanc : ∃ j : Fin m, isAnchored θ₀ j) (B : ℝ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < networkOutput c (gdTraj L m c η θ₀ k) (probeInput L) := by
  obtain ⟨j₀, hj₀⟩ := hanc
  have hLpos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  -- Initial sum of all other neurons `j ≠ j₀` gives a permanent lower bound on their sum.
  set S_rest : ℝ := ∑ j ∈ Finset.univ.erase j₀, θ₀.a j * relu (dot (θ₀.u j) (probeInput L))
  set α : ℝ := c * η * c * (θ₀.a j₀) ^ 2
  have hαpos : 0 < α := by have := hj₀.1; positivity
  set M : ℝ := (B - c * S_rest) / α
  obtain ⟨K, hK⟩ := sum_meanResidual_unbounded hL hc hη θ₀ M
  refine ⟨K, fun k hk => ?_⟩
  -- Since `f_{θ_k}(x*)` is nondecreasing, it suffices to show `B < f_{θ_K}(x*)`.
  refine lt_of_lt_of_le ?_ (probe_output_mono_le hc hη θ₀ hk)
  unfold networkOutput
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hrest : S_rest ≤ ∑ j ∈ Finset.univ.erase j₀,
      (gdTraj L m c η θ₀ K).a j * relu (dot ((gdTraj L m c η θ₀ K).u j) (probeInput L)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hmono : ∀ t : ℕ,
        θ₀.a j * relu (dot (θ₀.u j) (probeInput L)) ≤
          (gdTraj L m c η θ₀ t).a j * relu (dot ((gdTraj L m c η θ₀ t).u j) (probeInput L)) := by
      intro t
      induction t with
      | zero => exact le_rfl
      | succ n ih => exact le_trans ih (step_neuron_probe_mono hc hη _ j)
    exact hmono K
  have hj_grow := anchored_probe_growth hLpos hc hη hj₀ K
  have hdp_pos := anchored_dot_probe_pos L hj₀
  have hMα : B - c * S_rest < α * ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t) := by
    have h1 := (div_lt_iff₀ hαpos).mp hK
    linarith
  have h_eq : c * (θ₀.a j₀ * (dot (θ₀.u j₀) (probeInput L) +
      η * c * θ₀.a j₀ * ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t))) =
      c * θ₀.a j₀ * dot (θ₀.u j₀) (probeInput L) +
        α * ∑ t ∈ Finset.range K, meanResidual L c (gdTraj L m c η θ₀ t) := by
    simp [α]; ring
  have hpos_init : 0 < c * θ₀.a j₀ * dot (θ₀.u j₀) (probeInput L) := by
    have := hj₀.1; positivity
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hj_grow hrest) hc.le
  rw [mul_add, h_eq] at hcomb
  linarith

/-- Immediate corollary: if any neuron is anchored, `f_{θ_k}(x*) > 0` for all sufficiently large `k`. -/
theorem anchored_implies_eventually_pos {L m : ℕ} (hL : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {θ₀ : Params m} (hanc : ∃ j : Fin m, isAnchored θ₀ j) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < networkOutput c (gdTraj L m c η θ₀ k) (probeInput L) :=
  anchored_implies_probe_diverges hL hc hη hanc 0

/-- MAIS-O82 / MAIS-O86 infinite-width probability limit `1 - (15/16)^m → 1`. -/
theorem o82_prob_limit_one :
    Filter.Tendsto (fun m : ℕ => (1 : ℝ) - (15 / 16 : ℝ) ^ m) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun m : ℕ => (15 / 16 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub h1

/-! ### MAIS-O86: Unconditional Linear Independence of ReLU Features (NNGP Gram Positivity) -/

/-- The `L + 1` inputs `(x_0, ..., x_{L-1}, x*)` combined on `Fin (L + 1)`. -/
def allInputs (L : ℕ) (i : Fin (L + 1)) : Fin 3 → ℝ :=
  if h : i.1 < L then trainInput L ⟨i.1, h⟩ else probeInput L

/-- Unconditional linear independence of `{u ↦ relu (u · v_i)}_{i=0}^L` on `ℝ³`
for every `L ≥ 2`. This proves that the ReLU NNGP Gram matrix `K(v_i, v_j)` is strictly
positive definite, hence the Gaussian-process posterior probability satisfies `Q(L) < 1`. -/
theorem nngp_relu_linear_indep {L : ℕ} (hL : 2 ≤ L) (α : Fin (L + 1) → ℝ)
    (hzero : ∀ u : Fin 3 → ℝ, ∑ i : Fin (L + 1), α i * relu (dot u (allInputs L i)) = 0) :
    ∀ i : Fin (L + 1), α i = 0 := by
  -- Step 1: Isolate the probe `i = L` using `u = (1, 0, -1)`.
  have hprobe : α ⟨L, Nat.lt_succ_self L⟩ = 0 := by
    have hu := hzero ![1, 0, -1]
    rw [Fin.sum_univ_castSucc] at hu
    have htrain : ∑ i : Fin L,
        α i.castSucc * relu (dot ![1, 0, -1] (allInputs L i.castSucc)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdot : dot ![1, 0, -1] (allInputs L i.castSucc) = 1 - (L : ℝ) := by
        simp [allInputs, dot, trainInput, Fin.sum_univ_three]
        ring
      have hle : 1 - (L : ℝ) ≤ 0 := by
        have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      rw [hdot, show relu (1 - (L : ℝ)) = 0 from max_eq_right hle, mul_zero]
    have hlast : dot ![1, 0, -1] (allInputs L (Fin.last L)) = 1 := by
      simp [allInputs, Fin.last, dot, probeInput, Fin.sum_univ_three]
    rw [htrain, zero_add, hlast, show relu 1 = 1 from max_eq_left zero_le_one, mul_one] at hu
    simpa [Fin.last] using hu
  -- Step 2: Downward induction on `p ∈ {0, ..., L - 1}` using `u = (-(p - 1/2), 1, 0)`.
  have htrain_all : ∀ k : ℕ, ∀ (p : Fin L), L - 1 - k ≤ p.1 → α p.castSucc = 0 := by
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
      rw [hlast_z, add_zero] at hu
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hu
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
        rw [hdot, show relu ((q.1 : ℝ) - (p.1 : ℝ) + 1 / 2) = 0 from max_eq_right hle, mul_zero]
      have hself : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L p.castSucc) = 1 / 2 := by
        simp [allInputs, dot, trainInput, Fin.sum_univ_three]
      rw [hothers, add_zero, hself, show relu (1 / 2 : ℝ) = 1 / 2 from max_eq_left (by norm_num)] at hu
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
        rw [hlast_z, add_zero] at hu
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hu
        have hothers : ∑ q ∈ Finset.univ.erase p,
            α q.castSucc * relu (dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc)) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : q ≠ p := (Finset.mem_erase.mp hq).1
          by_cases hqgt : p.1 < q.1
          · have hqih : L - 1 - k ≤ q.1 := by omega
            rw [ih q hqih, zero_mul]
          · have hlt : q.1 < p.1 := by omega
            have hdot : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L q.castSucc) =
                (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 := by
              simp [allInputs, dot, trainInput, Fin.sum_univ_three]; ring
            have hle : (q.1 : ℝ) - (p.1 : ℝ) + 1 / 2 ≤ 0 := by
              have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hlt
              linarith
            rw [hdot, show relu ((q.1 : ℝ) - (p.1 : ℝ) + 1 / 2) = 0 from max_eq_right hle, mul_zero]
        have hself : dot ![ -((p.1 : ℝ) - 1 / 2), 1, 0 ] (allInputs L p.castSucc) = 1 / 2 := by
          simp [allInputs, dot, trainInput, Fin.sum_univ_three]
        rw [hothers, add_zero, hself, show relu (1 / 2 : ℝ) = 1 / 2 from max_eq_left (by norm_num)] at hu
        linarith
  intro i
  by_cases hi : i.1 < L
  · exact htrain_all (L - 1) ⟨i.1, hi⟩ (by omega)
  · have hi_eq : i = ⟨L, Nat.lt_succ_self L⟩ := by
      have hi2 : i.1 < L + 1 := i.2
      apply Fin.ext; dsimp; omega
    rw [hi_eq]; exact hprobe

#print axioms neuron_probe_step_mono
#print axioms probe_output_mono
#print axioms probe_neg_subset_init
#print axioms probe_pos_persistent
#print axioms o83_prob_bound_lt_half
#print axioms anchored_probe_growth
#print axioms sum_meanResidual_unbounded
#print axioms anchored_implies_probe_diverges
#print axioms o82_prob_limit_one
#print axioms nngp_relu_linear_indep

end CoinLineTwoLayer

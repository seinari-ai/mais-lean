import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# MAIS-O89: Complete End-to-End Machine-Verified Resolution
# Boundary-State Residual of Max-Margin Gradient Descent on the Coin Line

This file machine-checks the full dynamical, structural, and finite-horizon MDP
theorems resolving **MAIS-O89** (MAIS-A8, Problem 7.1):

1. **Exact Loss Calculus & GD Dynamics (`Section 1`):**
   Defines the population logistic loss `L0 L (w₀, w₁) = (1/L) ∑_{r=1}^L log(1 + exp(-(w₀ + r w₁)))`
   and proves via Mathlib's `HasDerivAt`/`deriv` that `gdStep` is the exact negative gradient update.
2. **Unconditional Strict Descent, Margin Divergence & Linear Growth (`Section 2`):**
   For every `L ≥ 2`, `η > 0`, and `w₀ ∈ ℝ²` (with no step-size cap), proves strict
   monotonicity of `w₀, w₁, u = w₀ + w₁, d = w₀ - w₁`, strict loss descent, `u_k → +∞`,
   `w_{1,k} → +∞`, and the exact asymptotic law `exp(u_k) / k → 2η / L`.
3. **Unconditional Residual Convergence, Exact Series, Tail Bound & Sharp Rate (`Section 3`):**
   Proves `Summable (dStepDrop L η w₀)`, unconditional monotone convergence `d_k ↓ d_∞ ∈ ℝ`,
   the exact series representation, an explicit non-asymptotic telescoping tail bound
   `0 < d_N - d_∞ ≤ C · exp(-u_N / 2)`, the sharp leading rate
   `√k · (d_k - d_∞) → exp(d_∞ / 2) · √(L / (2η))`, and max-margin directional convergence.
4. **Global Dependence on Initialization & Step Size (`Section 4`):**
   Proves exact surjectivity `w₀ ↦ d_∞(L, η, w₀)` onto `ℝ`, global cooperative monotonicity
   for `0 < η ≤ 48 / (2L² + 9L + 13)`, the universal folding gap `η_fold(L) < η_mono(L)`,
   and single-step monotonicity reversal for `η > 48 / ((L - 1)(2L - 1))`.
5. **Exact Finite-Horizon Coin-Line MDP & Limiting Return (`Section 5`):**
   Defines the exact `H`-step Bellman recursion `coinProb`, proves the closed-form hitting
   probability at every state `(p, c)` for every horizon `H ≥ 0`, specializes to `H = 2L` to
   prove both the exact sum formula and the exact rational/polynomial closed form for
   `V_L(ρ)`, proves strict monotonicity and boundary values `V_L(0) = 1`, `V_L(1) = (L+2)/(2(L+1))`,
   and proves `testReturn (gdPolicy (iter k)) → V_L (σ d_∞)`.
-/

namespace MaisO89

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Logistic Loss, Exact Derivatives, and GD Coordinates -/

/-- Logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹`. -/
noncomputable def σ (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

/-- Single-example logistic loss `ℓ(z) = log(1 + exp(-z))`. -/
noncomputable def logisticLoss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-z))

/-- Population logistic cloning loss at zero diversity on relative features `(1, r)`, `1 ≤ r ≤ L`. -/
noncomputable def L0 (L : ℕ) (w : ℝ × ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, logisticLoss (w.1 + (r : ℝ) * w.2)

/-- Support-vector margin `u = w₀ + w₁` (at `r = 1`). -/
def uCoord (w : ℝ × ℝ) : ℝ := w.1 + w.2

/-- Boundary-state logit `d = w₀ - w₁` (at `c = p - 1`, i.e., `r = -1`). -/
def dCoord (w : ℝ × ℝ) : ℝ := w.1 - w.2

/-- Margin of training example `r` (`x_r = (1, r)`). -/
def margin (r : ℕ) (w : ℝ × ℝ) : ℝ := w.1 + (r : ℝ) * w.2

/-- One step of full-batch gradient descent on `L0` with fixed step size `η`. -/
noncomputable def gdStep (L : ℕ) (η : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  ( w.1 + (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, σ (-(margin r w)),
    w.2 + (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w)) )

/-- Step-`k` iterate of gradient descent from initialization `w₀`. -/
noncomputable def iter (L : ℕ) (η : ℝ) (w₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (gdStep L η)^[k] w₀

lemma iter_zero (L : ℕ) (η : ℝ) (w₀ : ℝ × ℝ) : iter L η w₀ 0 = w₀ := rfl

lemma iter_succ (L : ℕ) (η : ℝ) (w₀ : ℝ × ℝ) (k : ℕ) :
    iter L η w₀ (k + 1) = gdStep L η (iter L η w₀ k) :=
  Function.iterate_succ_apply' (gdStep L η) k w₀

lemma σ_pos (z : ℝ) : 0 < σ z := by
  unfold σ
  positivity

lemma σ_lt_one (z : ℝ) : σ z < 1 := by
  unfold σ
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-z)]

lemma σ_neg_eq (z : ℝ) : σ (-z) = (1 + Real.exp z)⁻¹ := by
  simp [σ]

lemma σ_neg_lt_exp_neg (z : ℝ) : σ (-z) < Real.exp (-z) := by
  rw [σ_neg_eq, Real.exp_neg]
  exact inv_strictAnti₀ (Real.exp_pos z) (by linarith)

lemma σ_neg_le_exp_neg (z : ℝ) : σ (-z) ≤ Real.exp (-z) :=
  le_of_lt (σ_neg_lt_exp_neg z)

lemma σ_strictMono : StrictMono σ := by
  intro a b hab
  unfold σ
  exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])

lemma logisticLoss_strictAnti : StrictAnti logisticLoss := by
  intro a b hab
  unfold logisticLoss
  exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])

lemma hasDerivAt_logisticLoss (z : ℝ) : HasDerivAt logisticLoss (-σ (-z)) z := by
  unfold logisticLoss
  have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) z := (hasDerivAt_id z).neg
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-z) * (-1)) z :=
      hneg.exp
    simpa using hexp.const_add 1
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hlog := h1.log hne
  convert hlog using 1
  rw [σ_neg_eq]
  have hpos : 0 < Real.exp z := Real.exp_pos z
  have h1pos : 0 < 1 + Real.exp z := by positivity
  have h2pos : 0 < 1 + Real.exp (-z) := by positivity
  rw [neg_div, neg_inj, inv_eq_one_div, div_eq_div_iff h1pos.ne' h2pos.ne']
  have hmul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

lemma hasDerivAt_L0_fst (L : ℕ) (w : ℝ × ℝ) :
    HasDerivAt (fun a => L0 L (a, w.2))
      (-(1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, σ (-(margin r w))) w.1 := by
  unfold L0
  have hsum : HasDerivAt
      (fun a => ∑ r ∈ Finset.Icc 1 L, logisticLoss (a + (r : ℝ) * w.2))
      (∑ r ∈ Finset.Icc 1 L, -σ (-(margin r w))) w.1 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have hlin : HasDerivAt (fun a : ℝ => a + (r : ℝ) * w.2) 1 w.1 :=
      (hasDerivAt_id w.1).add_const ((r : ℝ) * w.2)
    have hc := (hasDerivAt_logisticLoss (w.1 + (r : ℝ) * w.2)).comp w.1 hlin
    simpa only [Function.comp_def, margin, mul_one] using hc
  have hmul := hsum.const_mul (1 / (L : ℝ))
  have hval : (1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, -σ (-(margin r w)) =
      -(1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, σ (-(margin r w)) := by
    rw [Finset.sum_neg_distrib]; ring
  rwa [hval] at hmul

lemma hasDerivAt_L0_snd (L : ℕ) (w : ℝ × ℝ) :
    HasDerivAt (fun b => L0 L (w.1, b))
      (-(1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w))) w.2 := by
  unfold L0
  have hsum : HasDerivAt
      (fun b => ∑ r ∈ Finset.Icc 1 L, logisticLoss (w.1 + (r : ℝ) * b))
      (∑ r ∈ Finset.Icc 1 L, -σ (-(margin r w)) * (r : ℝ)) w.2 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have hlin : HasDerivAt (fun b : ℝ => w.1 + (r : ℝ) * b) (r : ℝ) w.2 := by
      simpa using ((hasDerivAt_id w.2).const_mul (r : ℝ)).const_add w.1
    have hc := (hasDerivAt_logisticLoss (w.1 + (r : ℝ) * w.2)).comp w.2 hlin
    simpa only [Function.comp_def, margin] using hc
  have hmul := hsum.const_mul (1 / (L : ℝ))
  have hval : (1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, -σ (-(margin r w)) * (r : ℝ) =
      -(1 / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w)) := by
    have h1 : (∑ r ∈ Finset.Icc 1 L, -σ (-(margin r w)) * (r : ℝ)) =
        -(∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1]; ring
  rwa [hval] at hmul

/-- `gdStep` equals the exact negative gradient update of `L0` with respect to Mathlib's `deriv`. -/
theorem gdStep_eq_neg_grad (L : ℕ) (η : ℝ) (w : ℝ × ℝ) :
    gdStep L η w =
      ( w.1 - η * deriv (fun a => L0 L (a, w.2)) w.1,
        w.2 - η * deriv (fun b => L0 L (w.1, b)) w.2 ) := by
  rw [(hasDerivAt_L0_fst L w).deriv, (hasDerivAt_L0_snd L w).deriv]
  unfold gdStep
  ext <;> ring

lemma margin_one (w : ℝ × ℝ) : margin 1 w = uCoord w := by
  simp [margin, uCoord]

lemma margin_in_ud (r : ℕ) (w : ℝ × ℝ) :
    margin r w = ((r : ℝ) + 1) / 2 * uCoord w - ((r : ℝ) - 1) / 2 * dCoord w := by
  simp only [margin, uCoord, dCoord]
  ring

lemma margin_in_u_w1 (r : ℕ) (w : ℝ × ℝ) :
    margin r w = uCoord w + ((r : ℝ) - 1) * w.2 := by
  simp only [margin, uCoord]
  ring

lemma snd_in_ud (w : ℝ × ℝ) : w.2 = (uCoord w - dCoord w) / 2 := by
  simp only [uCoord, dCoord]
  ring

lemma fst_in_ud (w : ℝ × ℝ) : w.1 = (uCoord w + dCoord w) / 2 := by
  simp only [uCoord, dCoord]
  ring

lemma uCoord_step (L : ℕ) (η : ℝ) (w : ℝ × ℝ) :
    uCoord (gdStep L η w) - uCoord w =
      (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-(margin r w)) := by
  simp only [uCoord, gdStep]
  have hsum :
      (∑ r ∈ Finset.Icc 1 L, σ (-(margin r w))) +
      (∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w))) =
      ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-(margin r w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  linarith [congrArg (fun x => (η / (L : ℝ)) * x) hsum]

/-- The single-step decrease in the boundary logit `d = w₀ - w₁` (nonnegative). -/
noncomputable def dDrop (L : ℕ) (η : ℝ) (w : ℝ × ℝ) : ℝ :=
  (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * σ (-(margin r w))

lemma dCoord_step (L : ℕ) (hL : 1 ≤ L) (η : ℝ) (w : ℝ × ℝ) :
    dCoord (gdStep L η w) - dCoord w = -dDrop L η w := by
  simp only [dCoord, gdStep, dDrop]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  have hsub :
      (∑ r ∈ Finset.Icc 1 L, σ (-(margin r w))) -
      (∑ r ∈ Finset.Icc 1 L, (r : ℝ) * σ (-(margin r w))) =
      -(∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) * σ (-(margin r w))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hsplit :
      (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) * σ (-(margin r w))) =
      ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * σ (-(margin r w)) := by
    rw [← Finset.add_sum_erase _ _ h1]
    simp only [Nat.cast_one, sub_self, zero_mul, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [hsplit] at hsub
  linarith [congrArg (fun x => (η / (L : ℝ)) * x) hsub]

/-! ## Section 2: Unconditional Strict Descent, Divergence, and Exact Linear Growth of `exp(u_k)` -/

lemma dDrop_pos {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w : ℝ × ℝ) :
    0 < dDrop L η w := by
  unfold dDrop
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  refine mul_pos (div_pos hη hLpos) ?_
  refine Finset.sum_pos' (fun r hr => ?_) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩
  · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    exact mul_nonneg (by linarith) (le_of_lt (σ_pos _))
  · norm_num
    exact σ_pos _

/-- Unconditional strict monotonicity and loss descent for EVERY `L ≥ 2`, `η > 0`, `w ∈ ℝ²`. -/
theorem unconditional_strict_descent {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w : ℝ × ℝ) :
    w.1 < (gdStep L η w).1 ∧
    w.2 < (gdStep L η w).2 ∧
    uCoord w < uCoord (gdStep L η w) ∧
    (∀ r ∈ Finset.Icc 1 L, margin r w < margin r (gdStep L η w)) ∧
    dCoord (gdStep L η w) < dCoord w ∧
    L0 L (gdStep L η w) < L0 L w := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hfst : w.1 < (gdStep L η w).1 := by
    simp only [gdStep, lt_add_iff_pos_right]
    refine mul_pos (div_pos hη hLpos) ?_
    exact Finset.sum_pos (fun r _ => σ_pos _) ⟨1, h1mem⟩
  have hsnd : w.2 < (gdStep L η w).2 := by
    simp only [gdStep, lt_add_iff_pos_right]
    refine mul_pos (div_pos hη hLpos) ?_
    refine Finset.sum_pos (fun r hr => ?_) ⟨1, h1mem⟩
    have hr1 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : 0 < r)
    exact mul_pos hr1 (σ_pos _)
  have hu : uCoord w < uCoord (gdStep L η w) := by
    unfold uCoord; linarith
  have hmarg : ∀ r ∈ Finset.Icc 1 L, margin r w < margin r (gdStep L η w) := by
    intro r hr
    unfold margin
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hd : dCoord (gdStep L η w) < dCoord w := by
    have := dCoord_step L (by omega) η w
    have := dDrop_pos hL hη w
    linarith
  have hloss : L0 L (gdStep L η w) < L0 L w := by
    unfold L0
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact Finset.sum_lt_sum_of_nonempty ⟨1, h1mem⟩ fun r hr =>
      logisticLoss_strictAnti (hmarg r hr)
  exact ⟨hfst, hsnd, hu, hmarg, hd, hloss⟩

lemma uCoord_iter_strictMono {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    StrictMono (fun k => uCoord (iter L η w₀ k)) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [iter_succ]
    exact (unconditional_strict_descent hL hη (iter L η w₀ k)).2.2.1

lemma dCoord_iter_strictAnti {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    StrictAnti (fun k => dCoord (iter L η w₀ k)) :=
  strictAnti_nat_of_succ_lt fun k => by
    rw [iter_succ]
    exact (unconditional_strict_descent hL hη (iter L η w₀ k)).2.2.2.2.1

lemma dCoord_iter_le_init {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) (k : ℕ) :
    dCoord (iter L η w₀ k) ≤ dCoord w₀ :=
  (dCoord_iter_strictAnti hL hη w₀).antitone (Nat.zero_le k)

lemma uCoord_step_lower {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) (w : ℝ × ℝ) :
    (2 * η / (L : ℝ)) * σ (-uCoord w) ≤ uCoord (gdStep L η w) - uCoord w := by
  rw [uCoord_step]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hterm : ((1 : ℕ) + 1 : ℝ) * σ (-(margin 1 w)) ≤
      ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-(margin r w)) :=
    Finset.single_le_sum (f := fun r : ℕ => ((r : ℝ) + 1) * σ (-(margin r w)))
      (fun r _ => mul_nonneg (by positivity) (le_of_lt (σ_pos _))) h1mem
  rw [margin_one] at hterm
  have hmul := mul_le_mul_of_nonneg_left hterm (le_of_lt (div_pos hη hLpos))
  linarith [show (η / (L : ℝ)) * (((1 : ℕ) + 1 : ℝ) * σ (-uCoord w)) =
      (2 * η / (L : ℝ)) * σ (-uCoord w) by norm_num; ring]

lemma uCoord_step_upper {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) (w : ℝ × ℝ) :
    uCoord (gdStep L η w) - uCoord w ≤ (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) := by
  rw [uCoord_step]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (div_pos hη hLpos))
  refine Finset.sum_le_sum fun r _ => ?_
  have h1 : σ (-(margin r w)) ≤ 1 := le_of_lt (σ_lt_one _)
  nlinarith [show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity]

/-- Unconditional divergence `u_k → +∞` for every `L ≥ 2`, `η > 0`, `w₀ ∈ ℝ²`. -/
theorem tendsto_uCoord_atTop {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => uCoord (iter L η w₀ k)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  by_contra hnot
  push Not at hnot
  have hbdd : ∀ k, uCoord (iter L η w₀ k) < M := by
    intro k
    obtain ⟨m, hm, hlt⟩ := hnot k
    exact lt_of_le_of_lt ((uCoord_iter_strictMono hL hη w₀).monotone hm) hlt
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL1 : 1 ≤ L := by omega
  set c : ℝ := (2 * η / (L : ℝ)) * σ (-M)
  have hc : 0 < c := mul_pos (div_pos (by linarith) hLpos) (σ_pos _)
  have hstep : ∀ k : ℕ, uCoord (iter L η w₀ k) + c ≤ uCoord (iter L η w₀ (k + 1)) := by
    intro k
    rw [iter_succ]
    have hlow := uCoord_step_lower hL1 hη (iter L η w₀ k)
    have hsig : σ (-M) ≤ σ (-uCoord (iter L η w₀ k)) :=
      σ_strictMono.monotone (neg_le_neg (le_of_lt (hbdd k)))
    have hmul : c ≤ (2 * η / (L : ℝ)) * σ (-uCoord (iter L η w₀ k)) :=
      mul_le_mul_of_nonneg_left hsig (by positivity)
    linarith
  have hind : ∀ k : ℕ, uCoord w₀ + (k : ℝ) * c ≤ uCoord (iter L η w₀ k) := by
    intro k
    induction k with
    | zero => simp [iter_zero]
    | succ k ih =>
      have := hstep k
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - uCoord w₀) / c)
  have h1 : M < uCoord w₀ + (N : ℝ) * c := by
    have := (div_lt_iff₀ hc).mp hN
    linarith
  linarith [hind N, hbdd N]

/-- Unconditional divergence of the second coordinate `w_{1,k} → +∞`. -/
theorem tendsto_snd_atTop {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => (iter L η w₀ k).2) atTop atTop := by
  have hbase : Tendsto (fun k => (uCoord (iter L η w₀ k) + (-dCoord w₀)) * (1 / 2)) atTop atTop :=
    ((tendsto_uCoord_atTop hL hη w₀).atTop_add (tendsto_const_nhds (x := -dCoord w₀))).atTop_mul_const
      (by norm_num : (0 : ℝ) < 1 / 2)
  refine tendsto_atTop_mono (fun k => ?_) hbase
  rw [snd_in_ud]
  have hd := dCoord_iter_le_init hL hη w₀ k
  linarith

lemma snd_iter_strictMono {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    StrictMono (fun k => (iter L η w₀ k).2) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [iter_succ]
    exact (unconditional_strict_descent hL hη (iter L η w₀ k)).2.1

/-- Unconditional divergence of every training margin `m_{r,k} → +∞` (`r ≥ 1`). -/
theorem tendsto_margin_atTop {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun k => margin r (iter L η w₀ k)) atTop atTop := by
  have hbase : Tendsto (fun k => uCoord (iter L η w₀ k) + ((r : ℝ) - 1) * w₀.2) atTop atTop :=
    (tendsto_uCoord_atTop hL hη w₀).atTop_add (tendsto_const_nhds (x := ((r : ℝ) - 1) * w₀.2))
  refine tendsto_atTop_mono (fun k => ?_) hbase
  rw [margin_in_u_w1]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hw1 : w₀.2 ≤ (iter L η w₀ k).2 :=
    (snd_iter_strictMono hL hη w₀).monotone (Nat.zero_le k)
  nlinarith

lemma tendsto_σ_neg_margin_zero {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun k => σ (-margin r (iter L η w₀ k))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun k => Real.exp (-margin r (iter L η w₀ k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_margin_atTop hL hη w₀ hr))
  exact squeeze_zero (fun k => le_of_lt (σ_pos _)) (fun k => σ_neg_le_exp_neg _) hexp

lemma tendsto_uCoord_step_zero {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun k => (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L,
        ((r : ℝ) + 1) * σ (-margin r (iter L η w₀ k)))
      atTop (𝓝 ((η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * 0)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun r hr => ?_)
    exact Tendsto.const_mul _ (tendsto_σ_neg_margin_zero hL hη w₀ (Finset.mem_Icc.mp hr).1)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  exact hsum.congr fun k => by rw [iter_succ, uCoord_step]

/-- Exact asymptotic increment `exp(u_{k+1}) - exp(u_k) → 2η / L`. -/
theorem tendsto_exp_uCoord_diff {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => Real.exp (uCoord (iter L η w₀ (k + 1))) - Real.exp (uCoord (iter L η w₀ k)))
      atTop (𝓝 (2 * η / (L : ℝ))) := by
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  -- Step 1: exp(u_k) * (u_{k+1} - u_k) → 2η/L
  have hprod : Tendsto
      (fun k => Real.exp (uCoord (iter L η w₀ k)) *
        (uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)))
      atTop (𝓝 (2 * η / (L : ℝ))) := by
    -- Split r = 1 and r ≥ 2
    have hr1 : Tendsto
        (fun k => (2 * η / (L : ℝ)) *
          (Real.exp (uCoord (iter L η w₀ k)) * σ (-uCoord (iter L η w₀ k))))
        atTop (𝓝 ((2 * η / (L : ℝ)) * 1)) := by
      refine Tendsto.const_mul _ ?_
      have hrewrite : ∀ k, Real.exp (uCoord (iter L η w₀ k)) * σ (-uCoord (iter L η w₀ k)) =
          (Real.exp (-uCoord (iter L η w₀ k)) + 1)⁻¹ := by
        intro k
        rw [σ_neg_eq, ← div_eq_mul_inv]
        have he : 0 < Real.exp (uCoord (iter L η w₀ k)) := Real.exp_pos _
        have h1 : 0 < 1 + Real.exp (uCoord (iter L η w₀ k)) := by positivity
        have h2 : 0 < Real.exp (-uCoord (iter L η w₀ k)) + 1 := by positivity
        rw [inv_eq_one_div, div_eq_div_iff h1.ne' h2.ne']
        have hmul : Real.exp (uCoord (iter L η w₀ k)) * Real.exp (-uCoord (iter L η w₀ k)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      simp_rw [hrewrite]
      have hneg : Tendsto (fun k => Real.exp (-uCoord (iter L η w₀ k)) + 1) atTop (𝓝 (0 + 1)) :=
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_uCoord_atTop hL hη w₀))).add tendsto_const_nhds
      simpa using hneg.inv₀ (by norm_num)
    have hrge2 : Tendsto
        (fun k => (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L,
          ((r : ℝ) + 1) * (Real.exp (uCoord (iter L η w₀ k)) * σ (-margin r (iter L η w₀ k))))
        atTop (𝓝 ((η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) + 1) * 0)) := by
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun r hr => Tendsto.const_mul _ ?_)
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have hbound : ∀ k, Real.exp (uCoord (iter L η w₀ k)) * σ (-margin r (iter L η w₀ k)) ≤
          Real.exp (-(((r : ℝ) - 1) * (iter L η w₀ k).2)) := by
        intro k
        calc Real.exp (uCoord (iter L η w₀ k)) * σ (-margin r (iter L η w₀ k))
            ≤ Real.exp (uCoord (iter L η w₀ k)) * Real.exp (-margin r (iter L η w₀ k)) :=
              mul_le_mul_of_nonneg_left (σ_neg_le_exp_neg _) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (uCoord (iter L η w₀ k) + -margin r (iter L η w₀ k)) :=
              (Real.exp_add _ _).symm
          _ = Real.exp (-(((r : ℝ) - 1) * (iter L η w₀ k).2)) := by
              congr 1; rw [margin_in_u_w1]; ring
      have hto0 : Tendsto (fun k => Real.exp (-(((r : ℝ) - 1) * (iter L η w₀ k).2)))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < (r : ℝ) - 1)
            (tendsto_snd_atTop hL hη w₀)))
      exact squeeze_zero (fun k => mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (σ_pos _)))
        hbound hto0
    have hadd := hr1.add hrge2
    simp only [mul_one, mul_zero, Finset.sum_const_zero, add_zero] at hadd
    refine hadd.congr fun k => ?_
    rw [iter_succ, uCoord_step]
    rw [← Finset.add_sum_erase _ _ h1mem]
    have herase : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L := by
      ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase, margin_one]
    have hsum_eq :
        ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) + 1) *
          (Real.exp (uCoord (iter L η w₀ k)) * σ (-margin r (iter L η w₀ k))) =
        Real.exp (uCoord (iter L η w₀ k)) *
          ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) + 1) * σ (-margin r (iter L η w₀ k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum_eq]
    simp only [Nat.cast_one]
    ring
  -- Step 2: squeeze exp(u_k) * Δ_k ≤ exp(u_{k+1}) - exp(u_k) ≤ (exp(u_k) * Δ_k) * exp(Δ_k)
  have hexp_delta : Tendsto
      (fun k => Real.exp (uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp
      (tendsto_uCoord_step_zero hL hη w₀)
  have hupper : Tendsto
      (fun k => (Real.exp (uCoord (iter L η w₀ k)) *
        (uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k))) *
        Real.exp (uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)))
      atTop (𝓝 (2 * η / (L : ℝ))) := by
    simpa using hprod.mul hexp_delta
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hprod hupper (fun k => ?_) (fun k => ?_)
  · set Δ := uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)
    have hadd : uCoord (iter L η w₀ (k + 1)) = uCoord (iter L η w₀ k) + Δ := by ring
    rw [hadd, Real.exp_add]
    have hle : Δ ≤ Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
    nlinarith [Real.exp_pos (uCoord (iter L η w₀ k))]
  · set Δ := uCoord (iter L η w₀ (k + 1)) - uCoord (iter L η w₀ k)
    have hadd : uCoord (iter L η w₀ (k + 1)) = uCoord (iter L η w₀ k) + Δ := by ring
    rw [hadd, Real.exp_add]
    have h1 : 1 - Δ ≤ Real.exp (-Δ) := by linarith [Real.add_one_le_exp (-Δ)]
    have h2 : (1 - Δ) * Real.exp Δ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos Δ))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    have h3 : Real.exp Δ - 1 ≤ Δ * Real.exp Δ := by linarith
    nlinarith [Real.exp_pos (uCoord (iter L η w₀ k))]

/-- Elementary Cesàro mean theorem: `a k → c` implies `(1/k) ∑_{j < k} a j → c`. -/
lemma tendsto_cesaro {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, a j) / (k : ℝ)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (by linarith)
  set S : ℝ := ∑ j ∈ Finset.range N, |a j - c|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max (N + 1) M, fun k hk => ?_⟩
  have hkN : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_left _ _) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rw [Real.dist_eq]
  have hdiff : (∑ j ∈ Finset.range k, a j) / (k : ℝ) - c =
      (∑ j ∈ Finset.range k, (a j - c)) / (k : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ c hkpos.ne']
  rw [hdiff, abs_div, abs_of_pos hkpos]
  have hsplit : ∑ j ∈ Finset.range k, (a j - c) =
      (∑ j ∈ Finset.range N, (a j - c)) + ∑ j ∈ Finset.Ico N k, (a j - c) := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hkN)]
  rw [hsplit]
  have htri : |(∑ j ∈ Finset.range N, (a j - c)) + ∑ j ∈ Finset.Ico N k, (a j - c)| ≤
      S + ∑ j ∈ Finset.Ico N k, |a j - c| := by
    calc |(∑ j ∈ Finset.range N, (a j - c)) + ∑ j ∈ Finset.Ico N k, (a j - c)|
        ≤ |∑ j ∈ Finset.range N, (a j - c)| + |∑ j ∈ Finset.Ico N k, (a j - c)| := abs_add_le _ _
      _ ≤ S + ∑ j ∈ Finset.Ico N k, |a j - c| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
  have htail : ∑ j ∈ Finset.Ico N k, |a j - c| ≤ ((k : ℝ)) * (ε / 2) := by
    calc ∑ j ∈ Finset.Ico N k, |a j - c|
        ≤ ∑ _j ∈ Finset.Ico N k, (ε / 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := hN j (Finset.mem_Ico.mp hj).1
          rw [Real.dist_eq] at this
          exact le_of_lt this
      _ = ((k - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
      _ ≤ (k : ℝ) * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact_mod_cast Nat.sub_le k N
  have hS : S < (k : ℝ) * (ε / 2) := by
    have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
    have hlt : 2 * S / ε < (k : ℝ) := lt_of_lt_of_le hM hkM
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  rw [div_lt_iff₀ hkpos]
  linarith

/-- Exact asymptotic linear growth law `exp(u_k) / k → 2η / L` for all `L ≥ 2`, `η > 0`, `w₀ ∈ ℝ²`. -/
theorem tendsto_exp_uCoord_div_k {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k : ℕ => Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ))
      atTop (𝓝 (2 * η / (L : ℝ))) := by
  have hces := tendsto_cesaro (tendsto_exp_uCoord_diff hL hη w₀)
  have htele : ∀ k : ℕ, (∑ j ∈ Finset.range k,
      (Real.exp (uCoord (iter L η w₀ (j + 1))) - Real.exp (uCoord (iter L η w₀ j)))) =
      Real.exp (uCoord (iter L η w₀ k)) - Real.exp (uCoord w₀) := by
    intro k
    simpa [iter_zero] using Finset.sum_range_sub (fun j => Real.exp (uCoord (iter L η w₀ j))) k
  have hces' : Tendsto
      (fun k : ℕ => (Real.exp (uCoord (iter L η w₀ k)) - Real.exp (uCoord w₀)) / (k : ℝ))
      atTop (𝓝 (2 * η / (L : ℝ))) := hces.congr fun k => by rw [htele]
  have hzero : Tendsto (fun k : ℕ => Real.exp (uCoord w₀) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hadd := hces'.add hzero
  simp only [add_zero] at hadd
  refine hadd.congr fun k => ?_
  ring

/-! ## Section 3: Convergence `d_k ↓ d_∞`, Exact Series, Tail Bound, Sharp Rate, Direction -/

/-- Step-`k` drop in the boundary logit `d_k - d_{k+1} > 0`. -/
noncomputable def dStepDrop (L : ℕ) (η : ℝ) (w₀ : ℝ × ℝ) (k : ℕ) : ℝ :=
  dDrop L η (iter L η w₀ k)

lemma dCoord_iter_eq_sub_sum {L : ℕ} (hL : 2 ≤ L) (η : ℝ) (w₀ : ℝ × ℝ) (k : ℕ) :
    dCoord (iter L η w₀ k) = dCoord w₀ - ∑ j ∈ Finset.range k, dStepDrop L η w₀ j := by
  induction k with
  | zero => simp [iter_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, iter_succ]
    have hstep := dCoord_step L (by omega) η (iter L η w₀ k)
    unfold dStepDrop at ih ⊢
    linarith

/-- Maximum one-step increase in `uCoord`. -/
noncomputable def uStepMax (L : ℕ) (η : ℝ) : ℝ :=
  (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1)

/-- Explicit telescoping constant for the residual tail bound. -/
noncomputable def tailConst (L : ℕ) (η d₀ : ℝ) : ℝ :=
  2 * Real.exp (uStepMax L η / 2) *
    ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * d₀)

lemma dStepDrop_le_telescope {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    {k : ℕ} (hu : 0 ≤ uCoord (iter L η w₀ k)) :
    dStepDrop L η w₀ k ≤
      tailConst L η (dCoord w₀) *
        (Real.exp (-uCoord (iter L η w₀ k) / 2) - Real.exp (-uCoord (iter L η w₀ (k + 1)) / 2)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set uk := uCoord (iter L η w₀ k)
  set uk1 := uCoord (iter L η w₀ (k + 1))
  set Δ := uk1 - uk
  have hΔpos : 0 < Δ := by
    have := uCoord_iter_strictMono hL hη w₀ (Nat.lt_succ_self k)
    linarith
  have huk1_eq : uk1 = uCoord (gdStep L η (iter L η w₀ k)) := by
    simp only [uk1, iter_succ]
  have hΔmax : Δ ≤ uStepMax L η := by
    change uk1 - uk ≤ uStepMax L η
    rw [huk1_eq]
    exact uCoord_step_upper (by omega) hη (iter L η w₀ k)
  -- Lower bound on exp(-uk/2) - exp(-uk1/2)
  have htele_low :
      (η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-(3 / 2) * uk) ≤
      Real.exp (-uk / 2) - Real.exp (-uk1 / 2) := by
    have hsplit : Real.exp (-uk / 2) - Real.exp (-uk1 / 2) =
        Real.exp (-uk / 2) * (1 - Real.exp (-Δ / 2)) := by
      have : -uk1 / 2 = -uk / 2 + -Δ / 2 := by ring
      rw [this, Real.exp_add]
      ring
    rw [hsplit]
    -- 1 - exp(-t) ≥ t * exp(-t) for t = Δ/2 ≥ 0
    have h1 : (Δ / 2) * Real.exp (-Δ / 2) ≤ 1 - Real.exp (-Δ / 2) := by
      have hge := Real.add_one_le_exp (Δ / 2)
      have hmul := mul_le_mul_of_nonneg_right hge (le_of_lt (Real.exp_pos (-Δ / 2)))
      rw [← Real.exp_add, show Δ / 2 + -Δ / 2 = 0 by ring, Real.exp_zero] at hmul
      linarith
    have h2 : Real.exp (-uStepMax L η / 2) ≤ Real.exp (-Δ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : (η / (L : ℝ)) * Real.exp (-uk) ≤ Δ := by
      have hlow : (2 * η / (L : ℝ)) * σ (-uk) ≤ Δ := by
        change (2 * η / (L : ℝ)) * σ (-uk) ≤ uk1 - uk
        rw [huk1_eq]
        exact uCoord_step_lower (by omega) hη (iter L η w₀ k)
      have hsig : Real.exp (-uk) / 2 ≤ σ (-uk) := by
        rw [σ_neg_eq, inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        have hle1 : Real.exp (-uk) ≤ 1 := by
          rw [Real.exp_le_one_iff]; linarith
        have hmul : Real.exp (-uk) * Real.exp uk = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsig (by positivity : (0 : ℝ) ≤ 2 * η / (L : ℝ))
      linarith [show (2 * η / (L : ℝ)) * (Real.exp (-uk) / 2) = (η / (L : ℝ)) * Real.exp (-uk) by ring]
    have h4 : (η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-uk) ≤
        1 - Real.exp (-Δ / 2) := by
      calc (η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-uk)
          = ((η / (L : ℝ)) * Real.exp (-uk) / 2) * Real.exp (-uStepMax L η / 2) := by ring
        _ ≤ (Δ / 2) * Real.exp (-Δ / 2) := by
            refine mul_le_mul (by linarith) h2 (le_of_lt (Real.exp_pos _)) (by linarith)
        _ ≤ 1 - Real.exp (-Δ / 2) := h1
    have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt (Real.exp_pos (-uk / 2)))
    have hexp_comb : Real.exp (-uk / 2) * Real.exp (-uk) = Real.exp (-(3 / 2) * uk) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show Real.exp (-uk / 2) *
        ((η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-uk)) =
        (η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-(3 / 2) * uk) by
      rw [← hexp_comb]; ring]
  -- Upper bound on dStepDrop
  have hdrop_up : dStepDrop L η w₀ k ≤
      (η / (L : ℝ)) * (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀)) *
        Real.exp (-(3 / 2) * uk) := by
    unfold dStepDrop dDrop
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (div_pos hη hLpos))
    refine Finset.sum_le_sum fun r hr => ?_
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    have hdle : dCoord (iter L η w₀ k) ≤ dCoord w₀ := dCoord_iter_le_init hL hη w₀ k
    have hm : (3 / 2) * uk - ((r : ℝ) - 1) / 2 * dCoord w₀ ≤ margin r (iter L η w₀ k) := by
      rw [margin_in_ud]
      nlinarith
    have hsig : σ (-margin r (iter L η w₀ k)) ≤
        Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀) * Real.exp (-(3 / 2) * uk) := by
      calc σ (-margin r (iter L η w₀ k))
          ≤ Real.exp (-margin r (iter L η w₀ k)) := σ_neg_le_exp_neg _
        _ ≤ Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀ + -(3 / 2) * uk) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀) * Real.exp (-(3 / 2) * uk) :=
            Real.exp_add _ _
    have hmul := mul_le_mul_of_nonneg_left hsig (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)
    linarith
  -- Combine via exp(-uStepMax/2) * exp(uStepMax/2) = 1
  unfold tailConst
  have hSnonneg : 0 ≤ ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀) :=
    Finset.sum_nonneg fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
  have hmul := mul_le_mul_of_nonneg_left htele_low
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.exp (uStepMax L η / 2)) hSnonneg)
  have hcancel : Real.exp (uStepMax L η / 2) * Real.exp (-uStepMax L η / 2) = 1 := by
    rw [← Real.exp_add, show uStepMax L η / 2 + -uStepMax L η / 2 = 0 by ring, Real.exp_zero]
  have heq : 2 * Real.exp (uStepMax L η / 2) *
      (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀)) *
      ((η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-(3 / 2) * uk)) =
      (η / (L : ℝ)) *
      (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀)) *
      Real.exp (-(3 / 2) * uk) := by
    calc 2 * Real.exp (uStepMax L η / 2) *
          (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀)) *
          ((η / (2 * (L : ℝ))) * Real.exp (-uStepMax L η / 2) * Real.exp (-(3 / 2) * uk))
        = (Real.exp (uStepMax L η / 2) * Real.exp (-uStepMax L η / 2)) *
          ((η / (L : ℝ)) *
          (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * dCoord w₀)) *
          Real.exp (-(3 / 2) * uk)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  linarith

/-- Unconditional summability of the boundary-logit drop series for all `L ≥ 2`, `η > 0`, `w₀ ∈ ℝ²`. -/
theorem summable_dStepDrop {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Summable (dStepDrop L η w₀) := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_uCoord_atTop hL hη w₀)) 0
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := tailConst L η (dCoord w₀) * Real.exp (-uCoord (iter L η w₀ N) / 2))
    (fun k => le_of_lt (dDrop_pos hL hη _)) fun M => ?_
  calc ∑ k ∈ Finset.range M, dStepDrop L η w₀ (k + N)
      ≤ ∑ k ∈ Finset.range M, tailConst L η (dCoord w₀) *
          (Real.exp (-uCoord (iter L η w₀ (k + N)) / 2) -
           Real.exp (-uCoord (iter L η w₀ (k + N + 1)) / 2)) := by
        refine Finset.sum_le_sum fun k _ => dStepDrop_le_telescope hL hη w₀ (hN (k + N) (by omega))
    _ = tailConst L η (dCoord w₀) *
          (Real.exp (-uCoord (iter L η w₀ N) / 2) -
           Real.exp (-uCoord (iter L η w₀ (M + N)) / 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub' (fun k => Real.exp (-uCoord (iter L η w₀ (k + N)) / 2)) M
        simpa [add_assoc, add_comm, add_left_comm] using this
    _ ≤ tailConst L η (dCoord w₀) * Real.exp (-uCoord (iter L η w₀ N) / 2) := by
        have hC : 0 ≤ tailConst L η (dCoord w₀) := by
          unfold tailConst
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
        nlinarith [Real.exp_pos (-uCoord (iter L η w₀ (M + N)) / 2)]

/-- The exact limiting boundary residual `d_∞(L, η, w₀)`. -/
noncomputable def dLimit (L : ℕ) (η : ℝ) (w₀ : ℝ × ℝ) : ℝ :=
  dCoord w₀ - ∑' k, dStepDrop L η w₀ k

/-- Unconditional monotone convergence `d_k ↓ d_∞(L, η, w₀)` for all `L ≥ 2`, `η > 0`, `w₀ ∈ ℝ²`. -/
theorem tendsto_dCoord_dLimit {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => dCoord (iter L η w₀ k)) atTop (𝓝 (dLimit L η w₀)) := by
  have hsum := (summable_dStepDrop hL hη w₀).hasSum.tendsto_sum_nat
  have hsub := (tendsto_const_nhds (x := dCoord w₀)).sub hsum
  exact hsub.congr fun k => (dCoord_iter_eq_sub_sum hL η w₀ k).symm

/-- Exact tail identity: `d_N - d_∞ = ∑'_{k ≥ 0} dStepDrop(N + k)`. -/
theorem dCoord_sub_dLimit_eq_tsum {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    (N : ℕ) :
    dCoord (iter L η w₀ N) - dLimit L η w₀ = ∑' k, dStepDrop L η w₀ (k + N) := by
  unfold dLimit
  rw [dCoord_iter_eq_sub_sum hL η w₀ N]
  have hsplit := (summable_dStepDrop hL hη w₀).sum_add_tsum_nat_add N
  linarith

/-- Strict upper bound `d_∞ < d_N` for every `N ≥ 0`; in particular `d_∞(0) < 0`. -/
theorem dLimit_lt_dCoord {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) (N : ℕ) :
    dLimit L η w₀ < dCoord (iter L η w₀ N) := by
  have h := dCoord_sub_dLimit_eq_tsum hL hη w₀ N
  have hpos : 0 < ∑' k, dStepDrop L η w₀ (k + N) := by
    have hsum : Summable (fun k => dStepDrop L η w₀ (k + N)) :=
      (summable_nat_add_iff N).mpr (summable_dStepDrop hL hη w₀)
    have hle := hsum.le_tsum 0 fun k _ => le_of_lt (dDrop_pos hL hη _)
    simp only [zero_add, dStepDrop] at hle
    exact lt_of_lt_of_le (dDrop_pos hL hη (iter L η w₀ N)) hle
  linarith

theorem dLimit_zero_neg {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) :
    dLimit L η (0, 0) < 0 := by
  simpa [iter_zero, dCoord] using dLimit_lt_dCoord hL hη (0, 0) 0

/-- Explicit non-asymptotic telescoping tail bound `d_N - d_∞ ≤ tailConst · exp(-u_N / 2)`
whenever `u_N ≥ 0`. -/
theorem telescoping_tail_bound {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    {N : ℕ} (hu : 0 ≤ uCoord (iter L η w₀ N)) :
    dCoord (iter L η w₀ N) - dLimit L η w₀ ≤
      tailConst L η (dCoord w₀) * Real.exp (-uCoord (iter L η w₀ N) / 2) := by
  rw [dCoord_sub_dLimit_eq_tsum hL hη w₀ N]
  have hsum : Summable (fun k => dStepDrop L η w₀ (k + N)) :=
    (summable_nat_add_iff N).mpr (summable_dStepDrop hL hη w₀)
  refine hsum.tsum_le_of_sum_range_le fun M => ?_
  calc ∑ k ∈ Finset.range M, dStepDrop L η w₀ (k + N)
      ≤ ∑ k ∈ Finset.range M, tailConst L η (dCoord w₀) *
          (Real.exp (-uCoord (iter L η w₀ (k + N)) / 2) -
           Real.exp (-uCoord (iter L η w₀ (k + N + 1)) / 2)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have huk : 0 ≤ uCoord (iter L η w₀ (k + N)) :=
          le_trans hu ((uCoord_iter_strictMono hL hη w₀).monotone (by omega))
        exact dStepDrop_le_telescope hL hη w₀ huk
    _ = tailConst L η (dCoord w₀) *
          (Real.exp (-uCoord (iter L η w₀ N) / 2) -
           Real.exp (-uCoord (iter L η w₀ (M + N)) / 2)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub' (fun k => Real.exp (-uCoord (iter L η w₀ (k + N)) / 2)) M
        simpa [add_assoc, add_comm, add_left_comm] using this
    _ ≤ tailConst L η (dCoord w₀) * Real.exp (-uCoord (iter L η w₀ N) / 2) := by
        have hC : 0 ≤ tailConst L η (dCoord w₀) := by
          unfold tailConst
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
          have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
          exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
        nlinarith [Real.exp_pos (-uCoord (iter L η w₀ (M + N)) / 2)]

/-! ### Sharp Leading Asymptotic Rate `√k · (d_k - d_∞) → exp(d_∞/2) · √(L/(2η))` -/

/-- Pure algebraic telescoping bounds on `1 / (j √j)` for `j ≥ 2`. -/
lemma inv_mul_sqrt_bounds {j : ℕ} (hj : 2 ≤ j) :
    2 * ((Real.sqrt (j : ℝ))⁻¹ - (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹) ≤
      ((j : ℝ) * Real.sqrt (j : ℝ))⁻¹ ∧
    ((j : ℝ) * Real.sqrt (j : ℝ))⁻¹ ≤
      2 * ((Real.sqrt ((j - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (j : ℝ))⁻¹) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjm1pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
  have hjp1pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + 1)
  have hsj : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hjpos
  have hsjm1 : 0 < Real.sqrt ((j - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hjm1pos
  have hsjp1 : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hjp1pos
  have hsqj : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) := Real.mul_self_sqrt hjpos.le
  have hsqjm1 : Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt ((j - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hjm1pos.le
  have hsqjp1 : Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hjp1pos.le
  have hcast1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  have hcast2 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hlt1 : Real.sqrt (j : ℝ) < Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_lt_sqrt hjpos.le (by linarith)
  have hlt2 : Real.sqrt ((j - 1 : ℕ) : ℝ) < Real.sqrt (j : ℝ) :=
    Real.sqrt_lt_sqrt hjm1pos.le (by linarith)
  constructor
  · have hdiff : (Real.sqrt (j : ℝ))⁻¹ - (Real.sqrt ((j + 1 : ℕ) : ℝ))⁻¹ =
        ((Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)))⁻¹ := by
      have hden1 : Real.sqrt (j : ℝ) ≠ 0 := hsj.ne'
      have hden2 : Real.sqrt ((j + 1 : ℕ) : ℝ) ≠ 0 := hsjp1.ne'
      have hden3 : Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ) ≠ 0 := by positivity
      field_simp [hden1, hden2, hden3]
      nlinarith [hsqj, hsqjp1, hcast1]
    rw [hdiff, show 2 * ((Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) *
        (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)))⁻¹ =
        (((Real.sqrt (j : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ)) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ))) / 2)⁻¹ by
      rw [inv_div]; ring]
    exact inv_anti₀ (mul_pos hjpos hsj) (by nlinarith [hsqj, hlt1])
  · have hdiff : (Real.sqrt ((j - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (j : ℝ))⁻¹ =
        ((Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) *
          (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)))⁻¹ := by
      have hden1 : Real.sqrt ((j - 1 : ℕ) : ℝ) ≠ 0 := hsjm1.ne'
      have hden2 : Real.sqrt (j : ℝ) ≠ 0 := hsj.ne'
      have hden3 : Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hden1, hden2, hden3]
      nlinarith [hsqj, hsqjm1, hcast2]
    rw [hdiff, show 2 * ((Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) *
        (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ)))⁻¹ =
        (((Real.sqrt ((j - 1 : ℕ) : ℝ) * Real.sqrt (j : ℝ)) *
          (Real.sqrt (j : ℝ) + Real.sqrt ((j - 1 : ℕ) : ℝ))) / 2)⁻¹ by
      rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) (by nlinarith [hsqj, hlt2])

/-- Asymptotic of the `k`-th step drop: `k √k · dStepDrop k → (1/2) exp(d_∞/2) √(L / (2η))`. -/
lemma tendsto_mul_sqrt_dStepDrop {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ) * Real.sqrt (k : ℝ) * dStepDrop L η w₀ k)
      atTop (𝓝 ((1 / 2) * Real.exp (dLimit L η w₀ / 2) * Real.sqrt ((L : ℝ) / (2 * η)))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set α : ℝ := 2 * η / (L : ℝ)
  have hα : 0 < α := div_pos (by linarith) hLpos
  have h2mem : (2 : ℕ) ∈ Finset.Icc 2 L := Finset.mem_Icc.mpr ⟨le_rfl, hL⟩
  -- Ratio exp(u_k)/k → α
  have hX : Tendsto (fun k : ℕ => Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) atTop (𝓝 α) :=
    tendsto_exp_uCoord_div_k hL hη w₀
  -- (exp(u_k)/k)^(3/2) = (exp(u_k)/k) * √(exp(u_k)/k) → α * √α
  have hX32 : Tendsto
      (fun k : ℕ => (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) *
        Real.sqrt (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)))
      atTop (𝓝 (α * Real.sqrt α)) :=
    hX.mul ((Real.continuous_sqrt.tendsto α).comp hX)
  -- For r = 2: k √k * σ(-margin 2 (iter k)) → exp(d_∞/2) / (α * √α)
  have hr2 : Tendsto
      (fun k : ℕ => (k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin 2 (iter L η w₀ k)))
      atTop (𝓝 (Real.exp (dLimit L η w₀ / 2) / (α * Real.sqrt α))) := by
    have hinv_den : Tendsto
        (fun k : ℕ => ((1 + Real.exp (margin 2 (iter L η w₀ k))) /
          ((k : ℝ) * Real.sqrt (k : ℝ)))⁻¹)
        atTop (𝓝 ((α * Real.sqrt α * Real.exp (-dLimit L η w₀ / 2))⁻¹)) := by
      refine Tendsto.inv₀ ?_ (by positivity)
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have h2 : Tendsto
          (fun k : ℕ => (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) *
            Real.sqrt (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) *
            Real.exp (-dCoord (iter L η w₀ k) / 2))
          atTop (𝓝 (α * Real.sqrt α * Real.exp (-dLimit L η w₀ / 2))) :=
        hX32.mul ((Real.continuous_exp.tendsto _).comp
          ((tendsto_dCoord_dLimit hL hη w₀).neg.div_const 2))
      have hsum := h1.add h2
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hm2 : margin 2 (iter L η w₀ k) =
          uCoord (iter L η w₀ k) + uCoord (iter L η w₀ k) / 2 + -dCoord (iter L η w₀ k) / 2 := by
        rw [margin_in_ud]; norm_num; ring
      have hsqrt_exp : Real.sqrt (Real.exp (uCoord (iter L η w₀ k))) =
          Real.exp (uCoord (iter L η w₀ k) / 2) := by
        rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
          sq, ← Real.exp_add, add_halves]
      rw [hm2, Real.exp_add, Real.exp_add, ← hsqrt_exp,
        Real.sqrt_div (le_of_lt (Real.exp_pos _))]
      field_simp [hkpos.ne', (Real.sqrt_pos.mpr hkpos).ne']
    have heq_lim : (α * Real.sqrt α * Real.exp (-dLimit L η w₀ / 2))⁻¹ =
        Real.exp (dLimit L η w₀ / 2) / (α * Real.sqrt α) := by
      rw [mul_inv, show (-dLimit L η w₀ / 2) = -(dLimit L η w₀ / 2) by ring,
        Real.exp_neg, inv_inv, div_eq_inv_mul]
      ring
    rw [heq_lim] at hinv_den
    refine hinv_den.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [σ_neg_eq]
    field_simp [hkpos.ne', (Real.sqrt_pos.mpr hkpos).ne']
  -- For r ≥ 3: k √k * σ(-margin r (iter k)) → 0
  have hrge3 : ∀ r ∈ (Finset.Icc 2 L).erase 2,
      Tendsto (fun k : ℕ => (k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin r (iter L η w₀ k)))
        atTop (𝓝 0) := by
    intro r hr
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
      have h1 := (Finset.mem_erase.mp hr).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
      exact_mod_cast (by omega : 3 ≤ r)
    have hupper : Tendsto
        (fun k : ℕ => ((Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) *
          Real.sqrt (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)))⁻¹ *
          Real.exp (-(((r : ℝ) - 2) / 2 * uCoord (iter L η w₀ k)) +
            ((r : ℝ) - 1) / 2 * dCoord w₀))
        atTop (𝓝 ((α * Real.sqrt α)⁻¹ * 0)) := by
      refine (hX32.inv₀ (by positivity)).mul ?_
      refine Real.tendsto_exp_atBot.comp ?_
      exact (tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (by linarith : (0 : ℝ) < ((r : ℝ) - 2) / 2)
          (tendsto_uCoord_atTop hL hη w₀))).atBot_add tendsto_const_nhds
    rw [mul_zero] at hupper
    refine squeeze_zero' (Eventually.of_forall fun k =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)) (le_of_lt (σ_pos _)))
      ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdle : dCoord (iter L η w₀ k) ≤ dCoord w₀ := dCoord_iter_le_init hL hη w₀ k
    have hsqrt_exp : Real.sqrt (Real.exp (uCoord (iter L η w₀ k))) =
        Real.exp (uCoord (iter L η w₀ k) / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
        sq, ← Real.exp_add, add_halves]
    have hratio : ((Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)) *
        Real.sqrt (Real.exp (uCoord (iter L η w₀ k)) / (k : ℝ)))⁻¹ =
        (k : ℝ) * Real.sqrt (k : ℝ) * Real.exp (-(3 / 2) * uCoord (iter L η w₀ k)) := by
      rw [Real.sqrt_div (le_of_lt (Real.exp_pos _)), hsqrt_exp,
        show -(3 / 2) * uCoord (iter L η w₀ k) =
          -(uCoord (iter L η w₀ k) + uCoord (iter L η w₀ k) / 2) by ring,
        Real.exp_neg, Real.exp_add]
      field_simp [hkpos.ne', (Real.sqrt_pos.mpr hkpos).ne']
    rw [hratio]
    calc (k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin r (iter L η w₀ k))
        ≤ (k : ℝ) * Real.sqrt (k : ℝ) *
            Real.exp (-(3 / 2) * uCoord (iter L η w₀ k) +
              (-(((r : ℝ) - 2) / 2 * uCoord (iter L η w₀ k)) +
                ((r : ℝ) - 1) / 2 * dCoord w₀)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hkpos.le (Real.sqrt_nonneg _))
          calc σ (-margin r (iter L η w₀ k))
              ≤ Real.exp (-margin r (iter L η w₀ k)) := σ_neg_le_exp_neg _
            _ ≤ Real.exp (-(3 / 2) * uCoord (iter L η w₀ k) +
                  (-(((r : ℝ) - 2) / 2 * uCoord (iter L η w₀ k)) +
                    ((r : ℝ) - 1) / 2 * dCoord w₀)) := by
                refine Real.exp_le_exp.mpr ?_
                rw [margin_in_ud]
                nlinarith
      _ = (k : ℝ) * Real.sqrt (k : ℝ) * Real.exp (-(3 / 2) * uCoord (iter L η w₀ k)) *
            Real.exp (-(((r : ℝ) - 2) / 2 * uCoord (iter L η w₀ k)) +
              ((r : ℝ) - 1) / 2 * dCoord w₀) := by
          rw [Real.exp_add]; ring
  -- Combine r = 2 and r ≥ 3
  have hsum_all : Tendsto
      (fun k : ℕ => (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L,
        ((r : ℝ) - 1) * ((k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin r (iter L η w₀ k))))
      atTop (𝓝 ((η / (L : ℝ)) *
        (((2 : ℝ) - 1) * (Real.exp (dLimit L η w₀ / 2) / (α * Real.sqrt α)) +
          ∑ r ∈ (Finset.Icc 2 L).erase 2, ((r : ℝ) - 1) * 0))) := by
    refine Tendsto.const_mul _ ?_
    have hsplit_lim : Tendsto
        (fun k : ℕ =>
          ((2 : ℝ) - 1) * ((k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin 2 (iter L η w₀ k))) +
          ∑ r ∈ (Finset.Icc 2 L).erase 2,
            ((r : ℝ) - 1) * ((k : ℝ) * Real.sqrt (k : ℝ) * σ (-margin r (iter L η w₀ k))))
        atTop (𝓝 (((2 : ℝ) - 1) * (Real.exp (dLimit L η w₀ / 2) / (α * Real.sqrt α)) +
          ∑ r ∈ (Finset.Icc 2 L).erase 2, ((r : ℝ) - 1) * 0)) :=
      (hr2.const_mul _).add (tendsto_finsetSum _ fun r hr => (hrge3 r hr).const_mul _)
    refine hsplit_lim.congr fun k => ?_
    rw [← Finset.add_sum_erase _ _ h2mem]
    norm_num
  have hlim_eq : (η / (L : ℝ)) *
      (((2 : ℝ) - 1) * (Real.exp (dLimit L η w₀ / 2) / (α * Real.sqrt α)) +
        ∑ r ∈ (Finset.Icc 2 L).erase 2, ((r : ℝ) - 1) * 0) =
      (1 / 2) * Real.exp (dLimit L η w₀ / 2) * Real.sqrt ((L : ℝ) / (2 * η)) := by
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    have hsqrt_inv : Real.sqrt ((L : ℝ) / (2 * η)) = (Real.sqrt α)⁻¹ := by
      rw [show (L : ℝ) / (2 * η) = α⁻¹ by unfold α; rw [inv_div], Real.sqrt_inv]
    rw [hsqrt_inv]
    have hαne : α ≠ 0 := hα.ne'
    have hsαne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    unfold α at hαne hsαne ⊢
    field_simp [hLpos.ne', hη.ne', hsαne]
    ring
  rw [hlim_eq] at hsum_all
  refine hsum_all.congr fun k => ?_
  unfold dStepDrop dDrop
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

/-- Exact sharp leading asymptotic rate of the boundary residual:
`√k · (d_k - d_∞) → exp(d_∞/2) · √(L / (2η))` for every `L ≥ 2`, `η > 0`, `w₀ ∈ ℝ²`. -/
theorem tendsto_sqrt_mul_dCoord_sub_dLimit {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η)
    (w₀ : ℝ × ℝ) :
    Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (dCoord (iter L η w₀ k) - dLimit L η w₀))
      atTop (𝓝 (Real.exp (dLimit L η w₀ / 2) * Real.sqrt ((L : ℝ) / (2 * η)))) := by
  set c : ℝ := (1 / 2) * Real.exp (dLimit L η w₀ / 2) * Real.sqrt ((L : ℝ) / (2 * η))
  have hc_pos : 0 < c := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    positivity
  have h2c : 2 * c = Real.exp (dLimit L η w₀ / 2) * Real.sqrt ((L : ℝ) / (2 * η)) := by
    unfold c; ring
  rw [← h2c, Metric.tendsto_atTop]
  intro ε hε
  have hstep := Metric.tendsto_atTop.mp (tendsto_mul_sqrt_dStepDrop hL hη w₀)
    (min (c / 2) (ε / 4)) (lt_min (by linarith) (by linarith))
  obtain ⟨N₁, hN₁⟩ := hstep
  set δ : ℝ := min (c / 2) (ε / 4)
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδle_c : δ ≤ c / 2 := min_le_left _ _
  have hδle_ε : δ ≤ ε / 4 := min_le_right _ _
  -- Also need √(k / (k - 1)) close to 1
  have hratio : Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / (k : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self hkpos.ne']
    have h2 := ((Real.continuous_sqrt.tendsto 1).comp h1).inv₀ (by norm_num)
    rw [Real.sqrt_one, inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_def]
    rw [Real.sqrt_div (Nat.cast_nonneg _), inv_div, div_eq_mul_inv]
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hratio (ε / (4 * (2 * c + 2 * δ)))
    (div_pos hε (by linarith))
  refine ⟨max (max N₁ N₂) 2, fun k hk => ?_⟩
  have hkN₁ : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkN₂ : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  rw [dCoord_sub_dLimit_eq_tsum hL hη w₀ k]
  have hsum : Summable (fun m => dStepDrop L η w₀ (m + k)) :=
    (summable_nat_add_iff k).mpr (summable_dStepDrop hL hη w₀)
  -- Telescoping lower bound: 2 * (c - δ) / √k ≤ ∑' m, dStepDrop (m + k)
  have hlow_tsum : 2 * (c - δ) * (Real.sqrt (k : ℝ))⁻¹ ≤ ∑' m, dStepDrop L η w₀ (m + k) := by
    have hpart : ∀ M, 2 * (c - δ) * ((Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((M + k : ℕ) : ℝ))⁻¹) ≤
        ∑ m ∈ Finset.range M, dStepDrop L η w₀ (m + k) := by
      intro M
      calc 2 * (c - δ) * ((Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((M + k : ℕ) : ℝ))⁻¹)
          = ∑ m ∈ Finset.range M, (c - δ) *
              (2 * ((Real.sqrt ((m + k : ℕ) : ℝ))⁻¹ - (Real.sqrt ((m + 1 + k : ℕ) : ℝ))⁻¹)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            have htele := Finset.sum_range_sub' (fun m => (Real.sqrt ((m + k : ℕ) : ℝ))⁻¹) M
            simp only [zero_add] at htele
            rw [htele]; ring
        _ ≤ ∑ m ∈ Finset.range M, dStepDrop L η w₀ (m + k) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hm2 : 2 ≤ m + k := by omega
            have hjm : 0 < ((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ) := by
              have : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
              positivity
            have hdist := hN₁ (m + k) (by omega)
            rw [Real.dist_eq] at hdist
            have hbound : c - δ ≤ ((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ) *
                dStepDrop L η w₀ (m + k) := by linarith [(abs_lt.mp hdist).1]
            have h1 := (inv_mul_sqrt_bounds hm2).1
            have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c - δ)
            have h3 : (c - δ) * (((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ))⁻¹ ≤
                dStepDrop L η w₀ (m + k) := by
              rw [← div_eq_mul_inv, div_le_iff₀ hjm]
              linarith
            have hcast : m + 1 + k = m + k + 1 := by omega
            rw [hcast]
            exact le_trans h2 h3
    have hlim_low : Tendsto
        (fun M : ℕ => 2 * (c - δ) * ((Real.sqrt (k : ℝ))⁻¹ - (Real.sqrt ((M + k : ℕ) : ℝ))⁻¹))
        atTop (𝓝 (2 * (c - δ) * ((Real.sqrt (k : ℝ))⁻¹ - 0))) := by
      refine Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
      refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
      have : Tendsto (fun M : ℕ => (M : ℝ) + (k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact this.congr fun M => by push_cast; rfl
    rw [sub_zero] at hlim_low
    exact le_of_tendsto_of_tendsto hlim_low hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  -- Telescoping upper bound: ∑' m, dStepDrop (m + k) ≤ 2 * (c + δ) / √(k - 1)
  have hup_tsum : ∑' m, dStepDrop L η w₀ (m + k) ≤
      2 * (c + δ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ := by
    refine hsum.tsum_le_of_sum_range_le fun M => ?_
    calc ∑ m ∈ Finset.range M, dStepDrop L η w₀ (m + k)
        ≤ ∑ m ∈ Finset.range M, (c + δ) *
            (2 * ((Real.sqrt ((m + k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((m + k : ℕ) : ℝ))⁻¹)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hm2 : 2 ≤ m + k := by omega
          have hjm : 0 < ((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ) := by
            have : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + k)
            positivity
          have hdist := hN₁ (m + k) (by omega)
          rw [Real.dist_eq] at hdist
          have hbound : ((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ) *
              dStepDrop L η w₀ (m + k) ≤ c + δ := by linarith [(abs_lt.mp hdist).2]
          have h1 := (inv_mul_sqrt_bounds hm2).2
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ c + δ)
          have h3 : dStepDrop L η w₀ (m + k) ≤
              (c + δ) * (((m + k : ℕ) : ℝ) * Real.sqrt ((m + k : ℕ) : ℝ))⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hjm]
            linarith
          exact le_trans h3 h2
      _ = 2 * (c + δ) * ((Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ -
            (Real.sqrt ((M + k - 1 : ℕ) : ℝ))⁻¹) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          have htele := Finset.sum_range_sub' (fun m => (Real.sqrt ((m + (k - 1) : ℕ) : ℝ))⁻¹) M
          simp only [zero_add] at htele
          have hcongr : ∑ m ∈ Finset.range M,
              ((Real.sqrt ((m + k - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((m + k : ℕ) : ℝ))⁻¹) =
              ∑ m ∈ Finset.range M,
              ((Real.sqrt ((m + (k - 1) : ℕ) : ℝ))⁻¹ - (Real.sqrt ((m + 1 + (k - 1) : ℕ) : ℝ))⁻¹) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have h1 : m + k - 1 = m + (k - 1) := by omega
            have h2 : m + k = m + 1 + (k - 1) := by omega
            rw [h1, h2]
          rw [hcongr, htele, show M + (k - 1) = M + k - 1 by omega]
          ring
      _ ≤ 2 * (c + δ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ := by
          have : 0 ≤ (Real.sqrt ((M + k - 1 : ℕ) : ℝ))⁻¹ := by positivity
          nlinarith
  -- Multiply by √k and conclude |√k * tsum - 2c| < ε
  have hlow_k : 2 * (c - δ) ≤ Real.sqrt (k : ℝ) * ∑' m, dStepDrop L η w₀ (m + k) := by
    have := mul_le_mul_of_nonneg_left hlow_tsum hsk.le
    have hmul : Real.sqrt (k : ℝ) * (2 * (c - δ) * (Real.sqrt (k : ℝ))⁻¹) = 2 * (c - δ) := by
      field_simp [hsk.ne']
    linarith
  have hup_k : Real.sqrt (k : ℝ) * ∑' m, dStepDrop L η w₀ (m + k) ≤
      (2 * c + 2 * δ) * (Real.sqrt (k : ℝ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hup_tsum hsk.le
    linarith
  have hrat_k := hN₂ k hkN₂
  rw [Real.dist_eq] at hrat_k ⊢
  have hrat_up : Real.sqrt (k : ℝ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹ <
      1 + ε / (4 * (2 * c + 2 * δ)) := by linarith [(abs_lt.mp hrat_k).2]
  have hprod_up : (2 * c + 2 * δ) * (Real.sqrt (k : ℝ) * (Real.sqrt ((k - 1 : ℕ) : ℝ))⁻¹) <
      2 * c + 2 * δ + ε / 4 := by
    have hmul := mul_lt_mul_of_pos_left hrat_up (by linarith : (0 : ℝ) < 2 * c + 2 * δ)
    have hsimp : (2 * c + 2 * δ) * (1 + ε / (4 * (2 * c + 2 * δ))) = 2 * c + 2 * δ + ε / 4 := by
      field_simp [(by linarith : (2 * c + 2 * δ) ≠ 0)]
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-! ### Directional Max-Margin Convergence and Pointwise State-Logit Limits -/

/-- Relative-encoding logit at coin-line state `(p, c)`: `w₀ + (c - p) w₁`. -/
def stateLogit (w : ℝ × ℝ) (p c : ℕ) : ℝ :=
  w.1 + ((c : ℝ) - (p : ℝ)) * w.2

/-- Exact max-margin directional convergence: `w_{0,k}/u_k → 1/2` and `w_{1,k}/u_k → 1/2`. -/
theorem tendsto_direction_half {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => (iter L η w₀ k).1 / uCoord (iter L η w₀ k)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun k => (iter L η w₀ k).2 / uCoord (iter L η w₀ k)) atTop (𝓝 (1 / 2)) := by
  have hd_div : Tendsto (fun k => dCoord (iter L η w₀ k) / uCoord (iter L η w₀ k)) atTop (𝓝 0) :=
    (tendsto_dCoord_dLimit hL hη w₀).div_atTop (tendsto_uCoord_atTop hL hη w₀)
  constructor
  · have h1 : Tendsto (fun k => (1 + dCoord (iter L η w₀ k) / uCoord (iter L η w₀ k)) / 2)
        atTop (𝓝 ((1 + 0) / 2)) :=
      (tendsto_const_nhds.add hd_div).div_const 2
    norm_num at h1
    refine h1.congr' ?_
    filter_upwards [(tendsto_uCoord_atTop hL hη w₀).eventually_ge_atTop 1] with k hk
    have hune : uCoord (iter L η w₀ k) ≠ 0 := by linarith
    rw [fst_in_ud]
    field_simp [hune]
  · have h2 : Tendsto (fun k => (1 - dCoord (iter L η w₀ k) / uCoord (iter L η w₀ k)) / 2)
        atTop (𝓝 ((1 - 0) / 2)) :=
      (tendsto_const_nhds.sub hd_div).div_const 2
    norm_num at h2
    refine h2.congr' ?_
    filter_upwards [(tendsto_uCoord_atTop hL hη w₀).eventually_ge_atTop 1] with k hk
    have hune : uCoord (iter L η w₀ k) ≠ 0 := by linarith
    rw [snd_in_ud]
    field_simp [hune]

/-- Pointwise logit limits on the coin line: `+∞` when `p ≤ c`, `d_∞` when `p = c + 1`,
and `-∞` when `c + 2 ≤ p`. -/
theorem tendsto_stateLogit_cases {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ)
    (p c : ℕ) :
    (p ≤ c → Tendsto (fun k => stateLogit (iter L η w₀ k) p c) atTop atTop) ∧
    (p = c + 1 → Tendsto (fun k => stateLogit (iter L η w₀ k) p c) atTop (𝓝 (dLimit L η w₀))) ∧
    (c + 2 ≤ p → Tendsto (fun k => stateLogit (iter L η w₀ k) p c) atTop atBot) := by
  have hrew : ∀ k, stateLogit (iter L η w₀ k) p c =
      (((c : ℝ) - (p : ℝ) + 1) / 2) * uCoord (iter L η w₀ k) +
      ((1 - ((c : ℝ) - (p : ℝ))) / 2) * dCoord (iter L η w₀ k) := by
    intro k
    unfold stateLogit uCoord dCoord
    ring
  refine ⟨fun hpc => ?_, fun hbdry => ?_, fun hleft => ?_⟩
  · have hcoef : (0 : ℝ) < ((c : ℝ) - (p : ℝ) + 1) / 2 := by
      have : (p : ℝ) ≤ (c : ℝ) := by exact_mod_cast hpc
      linarith
    have h1 := Tendsto.const_mul_atTop hcoef (tendsto_uCoord_atTop hL hη w₀)
    have h2 := ((tendsto_dCoord_dLimit hL hη w₀).const_mul ((1 - ((c : ℝ) - (p : ℝ))) / 2))
    exact (h1.atTop_add h2).congr fun k => (hrew k).symm
  · have heq : ∀ k, stateLogit (iter L η w₀ k) p c = dCoord (iter L η w₀ k) := by
      intro k
      subst hbdry
      unfold stateLogit dCoord
      push_cast; ring
    exact (tendsto_dCoord_dLimit hL hη w₀).congr fun k => (heq k).symm
  · have hcoef : ((c : ℝ) - (p : ℝ) + 1) / 2 < 0 := by
      have : (c : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hleft
      linarith
    have h1 := Tendsto.const_mul_atTop_of_neg hcoef (tendsto_uCoord_atTop hL hη w₀)
    have h2 := ((tendsto_dCoord_dLimit hL hη w₀).const_mul ((1 - ((c : ℝ) - (p : ℝ))) / 2))
    exact (h1.atBot_add h2).congr fun k => (hrew k).symm

/-! ## Section 4: Surjectivity onto `ℝ`, Cooperative Monotonicity, and Folding Gap -/

/-- Construct a weight pair `(w₀, w₁)` with prescribed orthogonal coordinates `(u, d)`. -/
noncomputable def fromUD (u d : ℝ) : ℝ × ℝ := ((u + d) / 2, (u - d) / 2)

lemma uCoord_fromUD (u d : ℝ) : uCoord (fromUD u d) = u := by
  simp [uCoord, fromUD]; ring

lemma dCoord_fromUD (u d : ℝ) : dCoord (fromUD u d) = d := by
  simp [dCoord, fromUD]; ring

lemma continuous_σ : Continuous σ := by
  unfold σ
  exact Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun z => by positivity)

lemma continuous_gdStep (L : ℕ) (η : ℝ) : Continuous (gdStep L η) := by
  unfold gdStep
  refine Continuous.prodMk ?_ ?_
  · refine continuous_fst.add (continuous_const.mul (continuous_finsetSum _ fun r _ => ?_))
    exact continuous_σ.comp (Continuous.neg (continuous_fst.add (continuous_const.mul continuous_snd)))
  · refine continuous_snd.add (continuous_const.mul (continuous_finsetSum _ fun r _ => ?_))
    exact continuous_const.mul
      (continuous_σ.comp (Continuous.neg (continuous_fst.add (continuous_const.mul continuous_snd))))

lemma continuous_iter (L : ℕ) (η : ℝ) (k : ℕ) : Continuous (fun w₀ => iter L η w₀ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have heq : (fun w₀ => iter L η w₀ (k + 1)) = (fun w₀ => gdStep L η (iter L η w₀ k)) := by
      ext w₀ <;> simp [iter_succ]
    rw [heq]
    exact (continuous_gdStep L η).comp ih

lemma continuous_dStepDrop (L : ℕ) (η : ℝ) (k : ℕ) :
    Continuous (fun w₀ => dStepDrop L η w₀ k) := by
  unfold dStepDrop dDrop
  refine continuous_const.mul (continuous_finsetSum _ fun r _ => continuous_const.mul ?_)
  exact continuous_σ.comp (Continuous.neg
    ((continuous_fst.comp (continuous_iter L η k)).add
      (continuous_const.mul (continuous_snd.comp (continuous_iter L η k)))))

/-- 1D lower-barrier sequence `v₀ = M`, `v_{k+1} = v_k + (2η/L) σ(-v_k)`. -/
noncomputable def lowerSeq (L : ℕ) (η M : ℝ) : ℕ → ℝ
  | 0 => M
  | k + 1 => lowerSeq L η M k + (2 * η / (L : ℝ)) * σ (-lowerSeq L η M k)

lemma lowerSeq_ge_init {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) (M : ℝ) (k : ℕ) :
    M ≤ lowerSeq L η M k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [lowerSeq]
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hpos : 0 < (2 * η / (L : ℝ)) * σ (-lowerSeq L η M k) :=
      mul_pos (div_pos (by linarith) hLpos) (σ_pos _)
    linarith

lemma lowerSeq_step_mono {α M x₁ x₂ : ℝ} (hα : 0 < α) (hM : Real.log α ≤ M)
    (hx₁ : M ≤ x₁) (hle : x₁ ≤ x₂) :
    x₁ + α * σ (-x₁) ≤ x₂ + α * σ (-x₂) := by
  -- Want α * (σ(-x₁) - σ(-x₂)) ≤ x₂ - x₁
  have hdiff : σ (-x₁) - σ (-x₂) =
      (1 - Real.exp (-(x₂ - x₁))) * (Real.exp x₂ / ((1 + Real.exp x₁) * (1 + Real.exp x₂))) := by
    rw [σ_neg_eq, σ_neg_eq]
    have h1 : 0 < 1 + Real.exp x₁ := by positivity
    have h2 : 0 < 1 + Real.exp x₂ := by positivity
    have hmul : Real.exp (-(x₂ - x₁)) * Real.exp x₂ = Real.exp x₁ := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [h1.ne', h2.ne']
    linarith
  have h1 : 1 - Real.exp (-(x₂ - x₁)) ≤ x₂ - x₁ := by
    linarith [Real.add_one_le_exp (-(x₂ - x₁))]
  have h1nn : 0 ≤ 1 - Real.exp (-(x₂ - x₁)) := by
    have : Real.exp (-(x₂ - x₁)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  have h2 : Real.exp x₂ / ((1 + Real.exp x₁) * (1 + Real.exp x₂)) ≤ Real.exp (-x₁) := by
    rw [Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (Real.exp_pos x₁)]
    have hexp1 : 0 < Real.exp x₁ := Real.exp_pos x₁
    have hexp2 : 0 < Real.exp x₂ := Real.exp_pos x₂
    nlinarith
  have h3 : Real.exp (-x₁) ≤ α⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hα (by rw [← Real.exp_log hα]; exact Real.exp_le_exp.mpr (le_trans hM hx₁))
  have h4 : σ (-x₁) - σ (-x₂) ≤ (x₂ - x₁) * α⁻¹ := by
    rw [hdiff]
    calc (1 - Real.exp (-(x₂ - x₁))) * (Real.exp x₂ / ((1 + Real.exp x₁) * (1 + Real.exp x₂)))
        ≤ (x₂ - x₁) * Real.exp (-x₁) :=
          mul_le_mul h1 h2 (by positivity) (by linarith)
      _ ≤ (x₂ - x₁) * α⁻¹ := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hα.le
  rw [show α * ((x₂ - x₁) * α⁻¹) = x₂ - x₁ by field_simp [hα.ne']] at h5
  linarith

lemma lowerSeq_le_uCoord {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) {M : ℝ}
    (hM : Real.log (2 * η / (L : ℝ)) ≤ M) (w₀ : ℝ × ℝ) (hu₀ : M ≤ uCoord w₀) (k : ℕ) :
    lowerSeq L η M k ≤ uCoord (iter L η w₀ k) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hα : 0 < 2 * η / (L : ℝ) := div_pos (by linarith) hLpos
  induction k with
  | zero => simpa [lowerSeq, iter_zero] using hu₀
  | succ k ih =>
    simp only [lowerSeq]
    rw [iter_succ]
    have hlow := uCoord_step_lower hL hη (iter L η w₀ k)
    have hmono := lowerSeq_step_mono hα hM (lowerSeq_ge_init hL hη M k) ih
    linarith

lemma exp_lowerSeq_linear {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) {M : ℝ} (hM0 : 0 ≤ M)
    (k : ℕ) :
    Real.exp M + (η / (L : ℝ)) * (k : ℝ) ≤ Real.exp (lowerSeq L η M k) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  induction k with
  | zero => simp [lowerSeq]
  | succ k ih =>
    simp only [lowerSeq]
    set v := lowerSeq L η M k
    have hv0 : 0 ≤ v := le_trans hM0 (lowerSeq_ge_init hL hη M k)
    have hstep_exp : Real.exp v + (η / (L : ℝ)) ≤ Real.exp (v + (2 * η / (L : ℝ)) * σ (-v)) := by
      rw [Real.exp_add]
      have h1 : 1 + (2 * η / (L : ℝ)) * σ (-v) ≤ Real.exp ((2 * η / (L : ℝ)) * σ (-v)) := by
        linarith [Real.add_one_le_exp ((2 * η / (L : ℝ)) * σ (-v))]
      have h2 : Real.exp v * (1 + (2 * η / (L : ℝ)) * σ (-v)) ≤
          Real.exp v * Real.exp ((2 * η / (L : ℝ)) * σ (-v)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos v))
      have hsig : Real.exp (-v) / 2 ≤ σ (-v) := by
        rw [σ_neg_eq, inv_eq_one_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
        have hle1 : Real.exp (-v) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        have hmul : Real.exp (-v) * Real.exp v = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have hprod : Real.exp v * ((2 * η / (L : ℝ)) * σ (-v)) ≥ η / (L : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsig
          (mul_nonneg (le_of_lt (Real.exp_pos v)) (by positivity : (0 : ℝ) ≤ 2 * η / (L : ℝ)))
        have hcancel : Real.exp v * Real.exp (-v) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hsimp : Real.exp v * (2 * η / (L : ℝ)) * (Real.exp (-v) / 2) = η / (L : ℝ) := by
          calc Real.exp v * (2 * η / (L : ℝ)) * (Real.exp (-v) / 2)
              = (Real.exp v * Real.exp (-v)) * (η / (L : ℝ)) := by ring
            _ = η / (L : ℝ) := by rw [hcancel, one_mul]
        linarith
      nlinarith
    push_cast
    linarith

lemma summable_inv_mul_sqrt : Summable (fun k : ℕ => ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹) := by
  rw [← summable_nat_add_iff 2]
  refine summable_of_sum_range_le (c := 2) (fun k => by positivity) fun M => ?_
  calc ∑ k ∈ Finset.range M, (((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹
      ≤ ∑ k ∈ Finset.range M,
          2 * ((Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k + 2 : ℕ) : ℝ))⁻¹) := by
        refine Finset.sum_le_sum fun k _ => by
          have := (inv_mul_sqrt_bounds (j := k + 2) (by omega)).2
          simpa [show k + 2 - 1 = k + 1 by omega] using this
    _ = 2 * ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ - (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹) := by
        rw [← Finset.mul_sum]
        congr 1
        have htele := Finset.sum_range_sub' (fun k => (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹) M
        simpa [add_assoc, add_comm, add_left_comm] using htele
    _ ≤ 2 := by
        simp only [Nat.cast_one, Real.sqrt_one, inv_one]
        have : 0 ≤ (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ := by positivity
        linarith

/-- Exact surjectivity of the boundary residual map `w₀ ↦ d_∞(L, η, w₀)` onto all of `ℝ`
for every `L ≥ 2` and every `η > 0`. -/
theorem dLimit_surjective {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (y : ℝ) :
    ∃ w₀ : ℝ × ℝ, dLimit L η w₀ = y := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hCpos : 0 < tailConst L η (y + 1) := by
    unfold tailConst
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, by norm_num; positivity⟩
  set M : ℝ := max (max 0 (Real.log (2 * η / (L : ℝ)))) (2 * Real.log (tailConst L η (y + 1)))
  have hM0 : 0 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMlog : Real.log (2 * η / (L : ℝ)) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMtail : 2 * Real.log (tailConst L η (y + 1)) ≤ M := le_max_right _ _
  -- Continuity of t ↦ dLimit L η (fromUD M t) on [y - 1, y + 1] via Weierstrass M-test
  set S_box : ℝ := (η / (L : ℝ)) *
    ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * Real.exp (((r : ℝ) - 1) / 2 * (y + 1))
  set β : ℝ := η / (L : ℝ)
  have hβpos : 0 < β := div_pos hη hLpos
  set majorant : ℕ → ℝ := fun k =>
    if k = 0 then S_box else S_box * (β * Real.sqrt β)⁻¹ * ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹
  have hmaj_sum : Summable majorant := by
    have hbase : Summable (fun k : ℕ => S_box * (β * Real.sqrt β)⁻¹ *
        ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹) :=
      summable_inv_mul_sqrt.mul_left _
    refine (summable_nat_add_iff 1).mp ?_
    exact ((summable_nat_add_iff 1).mpr hbase).congr fun k => by simp [majorant]
  have hbound : ∀ k : ℕ, ∀ t ∈ Set.Icc (y - 1) (y + 1),
      ‖dStepDrop L η (fromUD M t) k‖ ≤ majorant k := by
    intro k t ht
    rw [Real.norm_of_nonneg (show 0 ≤ dStepDrop L η (fromUD M t) k from
      le_of_lt (dDrop_pos hL hη _))]
    have hu_low : lowerSeq L η M k ≤ uCoord (iter L η (fromUD M t) k) :=
      lowerSeq_le_uCoord (by omega) hη hMlog (fromUD M t) (by rw [uCoord_fromUD]) k
    have hv_nn : 0 ≤ lowerSeq L η M k := le_trans hM0 (lowerSeq_ge_init (by omega) hη M k)
    have huk_nn : 0 ≤ uCoord (iter L η (fromUD M t) k) := le_trans hv_nn hu_low
    have hdrop_exp : dStepDrop L η (fromUD M t) k ≤
        S_box * Real.exp (-(3 / 2) * lowerSeq L η M k) := by
      unfold dStepDrop dDrop S_box
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (div_pos hη hLpos))
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      have hdle : dCoord (iter L η (fromUD M t) k) ≤ y + 1 := by
        have := dCoord_iter_le_init hL hη (fromUD M t) k
        rw [dCoord_fromUD] at this
        exact le_trans this ht.2
      have hm : (3 / 2) * lowerSeq L η M k - ((r : ℝ) - 1) / 2 * (y + 1) ≤
          margin r (iter L η (fromUD M t) k) := by
        rw [margin_in_ud]; nlinarith
      have hsig : σ (-margin r (iter L η (fromUD M t) k)) ≤
          Real.exp (((r : ℝ) - 1) / 2 * (y + 1)) * Real.exp (-(3 / 2) * lowerSeq L η M k) := by
        calc σ (-margin r (iter L η (fromUD M t) k))
            ≤ Real.exp (-margin r (iter L η (fromUD M t) k)) := σ_neg_le_exp_neg _
          _ ≤ Real.exp (((r : ℝ) - 1) / 2 * (y + 1) + -(3 / 2) * lowerSeq L η M k) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = _ := Real.exp_add _ _
      have hmul := mul_le_mul_of_nonneg_left hsig (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)
      linarith
    by_cases hk0 : k = 0
    · subst hk0
      simp only [majorant, ↓reduceIte]
      have hSnn : 0 ≤ S_box := by
        unfold S_box
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
      have hexp1 : Real.exp (-(3 / 2) * lowerSeq L η M 0) ≤ 1 := by
        rw [Real.exp_le_one_iff]; simp only [lowerSeq]; linarith
      nlinarith
    · simp only [majorant, hk0, ↓reduceIte]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
      have hlin : β * (k : ℝ) ≤ Real.exp (lowerSeq L η M k) := by
        have hL1 : 1 ≤ L := by omega
        have := exp_lowerSeq_linear (L := L) hL1 hη hM0 k
        linarith [Real.exp_pos M]
      have hsqrt_le : Real.sqrt (β * (k : ℝ)) ≤ Real.exp (lowerSeq L η M k / 2) := by
        have hsq : Real.sqrt (Real.exp (lowerSeq L η M k)) = Real.exp (lowerSeq L η M k / 2) := by
          rw [Real.sqrt_eq_iff_eq_sq (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)),
            sq, ← Real.exp_add, add_halves]
        rw [← hsq]
        exact Real.sqrt_le_sqrt hlin
      have h32 : β * (k : ℝ) * Real.sqrt (β * (k : ℝ)) ≤ Real.exp ((3 / 2) * lowerSeq L η M k) := by
        have hexp_split : Real.exp ((3 / 2) * lowerSeq L η M k) =
            Real.exp (lowerSeq L η M k) * Real.exp (lowerSeq L η M k / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        exact mul_le_mul hlin hsqrt_le (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _))
      have hexp_inv : Real.exp (-(3 / 2) * lowerSeq L η M k) ≤
          (β * Real.sqrt β)⁻¹ * ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹ := by
        rw [show -(3 / 2) * lowerSeq L η M k = -((3 / 2) * lowerSeq L η M k) by ring, Real.exp_neg,
          ← mul_inv, show β * Real.sqrt β * ((k : ℝ) * Real.sqrt (k : ℝ)) =
            β * (k : ℝ) * Real.sqrt (β * (k : ℝ)) by
              rw [Real.sqrt_mul hβpos.le]; ring]
        exact inv_anti₀ (by positivity) h32
      have hSnn : 0 ≤ S_box := by
        unfold S_box
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r hr => ?_)
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        exact mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
      have := mul_le_mul_of_nonneg_left hexp_inv hSnn
      linarith
  have hcont_tsum : ContinuousOn (fun t => ∑' k, dStepDrop L η (fromUD M t) k)
      (Set.Icc (y - 1) (y + 1)) := by
    have hcont_sub : Continuous (fun (t : Set.Icc (y - 1) (y + 1)) =>
        ∑' k, dStepDrop L η (fromUD M t.1) k) := by
      refine continuous_tsum (u := majorant) (fun k => ?_) hmaj_sum (fun k t => hbound k t.1 t.2)
      have hfrom : Continuous (fun (t : Set.Icc (y - 1) (y + 1)) => fromUD M t.1) :=
        Continuous.prodMk
          ((continuous_const.add continuous_subtype_val).div_const 2)
          ((continuous_const.sub continuous_subtype_val).div_const 2)
      exact (continuous_dStepDrop L η k).comp hfrom
    exact continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  have hcont_dLim : ContinuousOn (fun t => dLimit L η (fromUD M t)) (Set.Icc (y - 1) (y + 1)) := by
    have heq : (fun t => dLimit L η (fromUD M t)) =
        (fun t => t - ∑' k, dStepDrop L η (fromUD M t) k) := by
      ext t; simp [dLimit, dCoord_fromUD]
    rw [heq]
    exact continuousOn_id.sub hcont_tsum
  -- Endpoints for IVT
  have hleft : dLimit L η (fromUD M (y - 1)) ≤ y := by
    have hlt := dLimit_lt_dCoord hL hη (fromUD M (y - 1)) 0
    rw [iter_zero, dCoord_fromUD] at hlt
    linarith
  have hright : y ≤ dLimit L η (fromUD M (y + 1)) := by
    have htb := telescoping_tail_bound hL hη (fromUD M (y + 1)) (N := 0)
      (by rw [iter_zero, uCoord_fromUD]; exact hM0)
    rw [iter_zero, uCoord_fromUD, dCoord_fromUD] at htb
    have hexp_le : Real.exp (-M / 2) ≤ (tailConst L η (y + 1))⁻¹ := by
      rw [show -M / 2 = -(M / 2) by ring, Real.exp_neg]
      exact inv_anti₀ hCpos (by
        rw [← Real.exp_log hCpos]
        exact Real.exp_le_exp.mpr (by linarith))
    have hprod_le : tailConst L η (y + 1) * Real.exp (-M / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hexp_le hCpos.le
      rwa [mul_inv_cancel₀ hCpos.ne'] at this
    linarith
  have hy_mem : y ∈ Set.Icc (dLimit L η (fromUD M (y - 1))) (dLimit L η (fromUD M (y + 1))) :=
    ⟨hleft, hright⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y + 1) hcont_dLim hy_mem
  exact ⟨fromUD M t, ht⟩

/-! ### Cooperative Monotonicity, Universal Folding Gap, and Reversal -/

/-- The `1/4`-Lipschitz inequality for the logistic sigmoid: `σ(b) - σ(a) ≤ (1/4)(b - a)` for `a ≤ b`. -/
lemma σ_sub_le_quarter {a b : ℝ} (hab : a ≤ b) : σ b - σ a ≤ (1 / 4) * (b - a) := by
  by_cases heq : a = b
  · subst heq; simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hderiv : ∀ x : ℝ, HasDerivAt σ (σ x * (1 - σ x)) x := by
      intro x
      unfold σ
      have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
        have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
        simpa using hneg.exp.const_add 1
      have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
      have hinv := h1.inv hne
      have hval : -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 = σ x * (1 - σ x) := by
        unfold σ
        have he : 0 < 1 + Real.exp (-x) := by positivity
        field_simp [he.ne']
        ring
      rwa [hval] at hinv
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope σ (fun x => σ x * (1 - σ x)) hlt
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => hderiv x)
    have hquad : σ c * (1 - σ c) ≤ 1 / 4 := by nlinarith [sq_nonneg (σ c - 1 / 2)]
    rw [eq_div_iff (by linarith : b - a ≠ 0)] at hc
    nlinarith

lemma sum_Icc_sq_succ (L : ℕ) :
    6 * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2 =
      (L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    push_cast
    linarith

lemma sum_Icc_sq_pred (L : ℕ) :
    6 * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2 =
      (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    push_cast
    linarith

/-- Global cooperative monotonicity threshold `η_mono(L) = 48 / (2L² + 9L + 13)`. -/
noncomputable def ηMono (L : ℕ) : ℝ :=
  48 / (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13)

/-- One-step cooperative monotonicity in `(u, d)` for all `0 < η ≤ η_mono(L)`. -/
theorem cooperative_monotone_step {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ ηMono L) {w₁ w₂ : ℝ × ℝ}
    (hu : uCoord w₁ ≤ uCoord w₂) (hd : dCoord w₁ ≤ dCoord w₂) :
    uCoord (gdStep L η w₁) ≤ uCoord (gdStep L η w₂) ∧
    dCoord (gdStep L η w₁) ≤ dCoord (gdStep L η w₂) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hden_pos : 0 < 2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13 := by positivity
  have hη_mul : η * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) ≤ 48 := by
    unfold ηMono at hη_le
    exact (le_div_iff₀ hden_pos).mp hη_le
  -- Bound for intermediate point wmid = fromUD (uCoord w₂) (dCoord w₁)
  set wmid : ℝ × ℝ := fromUD (uCoord w₂) (dCoord w₁)
  have humid : uCoord wmid = uCoord w₂ := uCoord_fromUD _ _
  have hdmid : dCoord wmid = dCoord w₁ := dCoord_fromUD _ _
  -- 1. u₁ ≤ u₂ with same d₁: u'(w₁) ≤ u'(wmid) and d'(w₁) ≤ d'(wmid)
  have h1u : uCoord (gdStep L η w₁) ≤ uCoord (gdStep L η wmid) := by
    have hs1 := uCoord_step L η w₁
    have hs2 := uCoord_step L η wmid
    have hdiff :
        ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * (σ (-margin r w₁) - σ (-margin r wmid)) ≤
        (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2) / 8 * (uCoord w₂ - uCoord w₁) := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      have hm_le : -margin r wmid ≤ -margin r w₁ := by
        rw [margin_in_ud, margin_in_ud, humid, hdmid]
        have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
        nlinarith
      have hlip := σ_sub_le_quarter hm_le
      have hmdiff : -margin r w₁ - -margin r wmid = ((r : ℝ) + 1) / 2 * (uCoord w₂ - uCoord w₁) := by
        rw [margin_in_ud, margin_in_ud, humid, hdmid]; ring
      rw [hmdiff] at hlip
      have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1)
      linarith
    have hsum_val : (η / (L : ℝ)) * ((∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2) / 8) ≤ 1 := by
      have hsq := sum_Icc_sq_succ L
      have hsum_eq : ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2 =
          (L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 6 := by linarith
      rw [hsum_eq]
      have hsimp : (η / (L : ℝ)) * ((L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 6 / 8) =
          η * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 48 := by
        field_simp [hLpos.ne']; ring
      rw [hsimp]
      linarith
    have hsum_sub :
        (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r w₁)) -
        (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r wmid)) =
        ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * (σ (-margin r w₁) - σ (-margin r wmid)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hmul1 := mul_le_mul_of_nonneg_left hdiff (le_of_lt (div_pos hη hLpos))
    have hmul2 : (η / (L : ℝ)) * ((∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2) / 8 *
        (uCoord w₂ - uCoord w₁)) ≤ uCoord w₂ - uCoord w₁ := by
      have := mul_le_mul_of_nonneg_right hsum_val (by linarith : 0 ≤ uCoord w₂ - uCoord w₁)
      linarith
    linarith [show (η / (L : ℝ)) * (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r w₁)) -
        (η / (L : ℝ)) * (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r wmid)) =
        (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * (σ (-margin r w₁) - σ (-margin r wmid)) by
      rw [← mul_sub, hsum_sub]]
  have h1d : dCoord (gdStep L η w₁) ≤ dCoord (gdStep L η wmid) := by
    have hs1 := dCoord_step L (by omega) η w₁
    have hs2 := dCoord_step L (by omega) η wmid
    have hdrop : dDrop L η wmid ≤ dDrop L η w₁ := by
      unfold dDrop
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr => ?_) (by positivity)
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      refine mul_le_mul_of_nonneg_left (σ_strictMono.monotone ?_) (by linarith)
      rw [margin_in_ud, margin_in_ud, humid, hdmid]; nlinarith
    linarith
  -- 2. d₁ ≤ d₂ with same u₂: u'(wmid) ≤ u'(w₂) and d'(wmid) ≤ d'(w₂)
  have h2u : uCoord (gdStep L η wmid) ≤ uCoord (gdStep L η w₂) := by
    have hs1 := uCoord_step L η wmid
    have hs2 := uCoord_step L η w₂
    have hsum_le : ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r wmid) ≤
        ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) * σ (-margin r w₂) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      refine mul_le_mul_of_nonneg_left (σ_strictMono.monotone ?_) (by positivity)
      rw [margin_in_ud, margin_in_ud, humid, hdmid]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ η / (L : ℝ))
    linarith
  have h2d : dCoord (gdStep L η wmid) ≤ dCoord (gdStep L η w₂) := by
    have hs1 := dCoord_step L (by omega) η wmid
    have hs2 := dCoord_step L (by omega) η w₂
    have hdiff :
        ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * (σ (-margin r w₂) - σ (-margin r wmid)) ≤
        (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2) / 8 * (dCoord w₂ - dCoord w₁) := by
      have hsub1 : ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * (σ (-margin r w₂) - σ (-margin r wmid)) ≤
          ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) ^ 2 / 8 * (dCoord w₂ - dCoord w₁) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have hm_le : -margin r wmid ≤ -margin r w₂ := by
          rw [margin_in_ud, margin_in_ud, humid, hdmid]; nlinarith
        have hlip := σ_sub_le_quarter hm_le
        have hmdiff : -margin r w₂ - -margin r wmid = ((r : ℝ) - 1) / 2 * (dCoord w₂ - dCoord w₁) := by
          rw [margin_in_ud, margin_in_ud, humid, hdmid]; ring
        rw [hmdiff] at hlip
        have hmul := mul_le_mul_of_nonneg_left hlip (by linarith : (0 : ℝ) ≤ (r : ℝ) - 1)
        linarith
      have hsub2 : ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) ^ 2 / 8 * (dCoord w₂ - dCoord w₁) ≤
          ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2 / 8 * (dCoord w₂ - dCoord w₁) := by
        have hsubset : Finset.Icc 2 L ⊆ Finset.Icc 1 L :=
          Finset.Icc_subset_Icc (by omega) le_rfl
        refine le_trans (Finset.sum_le_sum fun r hr => ?_)
          (Finset.sum_le_sum_of_subset_of_nonneg hsubset fun r _ _ => by
            exact mul_nonneg (by positivity) (by linarith))
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have hsq : ((r : ℝ) - 1) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith
        have : ((r : ℝ) - 1) ^ 2 / 8 ≤ ((r : ℝ) + 1) ^ 2 / 8 := by linarith
        exact mul_le_mul_of_nonneg_right this (by linarith)
      rw [Finset.sum_div, Finset.sum_mul]
      exact le_trans hsub1 hsub2
    have hsum_val : (η / (L : ℝ)) * ((∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2) / 8) ≤ 1 := by
      have hsq := sum_Icc_sq_succ L
      have hsum_eq : ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2 =
          (L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 6 := by linarith
      rw [hsum_eq]
      have hsimp : (η / (L : ℝ)) * ((L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 6 / 8) =
          η * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 48 := by
        field_simp [hLpos.ne']; ring
      rw [hsimp]
      linarith
    have hdrop_sub : dDrop L η w₂ - dDrop L η wmid =
        (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L,
          ((r : ℝ) - 1) * (σ (-margin r w₂) - σ (-margin r wmid)) := by
      unfold dDrop
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    have hmul1 := mul_le_mul_of_nonneg_left hdiff (le_of_lt (div_pos hη hLpos))
    nlinarith
  exact ⟨le_trans h1u h2u, le_trans h1d h2d⟩

/-- Global cooperative monotonicity of the limiting boundary residual `d_∞(L, η, ·)`
for every `L ≥ 2` and `0 < η ≤ 48 / (2L² + 9L + 13)`. -/
theorem cooperative_monotone_dLimit {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η)
    (hη_le : η ≤ ηMono L) {w₁ w₂ : ℝ × ℝ}
    (hu : uCoord w₁ ≤ uCoord w₂) (hd : dCoord w₁ ≤ dCoord w₂) :
    dLimit L η w₁ ≤ dLimit L η w₂ := by
  have hind : ∀ k : ℕ, uCoord (iter L η w₁ k) ≤ uCoord (iter L η w₂ k) ∧
      dCoord (iter L η w₁ k) ≤ dCoord (iter L η w₂ k) := by
    intro k
    induction k with
    | zero => exact ⟨hu, hd⟩
    | succ k ih =>
      rw [iter_succ, iter_succ]
      exact cooperative_monotone_step hL hη hη_le ih.1 ih.2
  exact le_of_tendsto_of_tendsto (tendsto_dCoord_dLimit hL hη w₁) (tendsto_dCoord_dLimit hL hη w₂)
    (Eventually.of_forall fun k => (hind k).2)

/-- Universal folding gap: for EVERY `L ≥ 2`, there exists a step size `η ∈ (0, η_mono(L))`
at which the one-step Jacobian at `w = 0` in `(u, d)` coordinates is entrywise strictly positive
yet has strictly negative determinant (non-injective folding inside the cooperative regime). -/
theorem folding_below_mono_threshold {L : ℕ} (hL : 2 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ η < ηMono L ∧
      let A₀ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2
      let B₀ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) ^ 2 - 1)
      let C₀ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2
      0 < 1 - η * A₀ ∧ 0 < 1 - η * C₀ ∧ 0 < η * B₀ ∧
      (1 - η * A₀) * (1 - η * C₀) - (η * B₀) ^ 2 < 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set A₀ : ℝ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2
  set B₀ : ℝ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) ^ 2 - 1)
  set C₀ : ℝ := (1 / (8 * (L : ℝ))) * ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2
  have hA₀_eq : A₀ = (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 48 := by
    unfold A₀
    have hsq := sum_Icc_sq_succ L
    have : ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) + 1) ^ 2 =
        (L : ℝ) * (2 * (L : ℝ) ^ 2 + 9 * (L : ℝ) + 13) / 6 := by linarith
    rw [this]; field_simp [hLpos.ne']; ring
  have hA₀_pos : 0 < A₀ := by rw [hA₀_eq]; positivity
  have hηMono_eq : ηMono L = A₀⁻¹ := by
    unfold ηMono; rw [hA₀_eq, inv_div]
  have hB₀_pos : 0 < B₀ := by
    unfold B₀
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun r hr => by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      nlinarith)
      ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩, by norm_num⟩
  have hC₀_lt_A₀ : C₀ < A₀ := by
    unfold C₀ A₀
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    refine Finset.sum_lt_sum (fun r hr => by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      nlinarith) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by norm_num⟩
  have hC₀_pos : 0 < C₀ := by
    unfold C₀
    refine mul_pos (by positivity) ?_
    refine Finset.sum_pos' (fun r _ => sq_nonneg _)
      ⟨2, Finset.mem_Icc.mpr ⟨by omega, hL⟩, by norm_num⟩
  -- Pick η = A₀⁻¹ * (1 - δ) with small δ > 0 so det < 0
  set δ : ℝ := min (1 / 2) ((B₀ / A₀) ^ 2 / 4)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδle1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδle2 : δ ≤ (B₀ / A₀) ^ 2 / 4 := min_le_right _ _
  have h1δ : 0 < 1 - δ := by linarith
  have hAinv : 0 < A₀⁻¹ := inv_pos.mpr hA₀_pos
  refine ⟨A₀⁻¹ * (1 - δ), mul_pos hAinv h1δ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hηMono_eq]; nlinarith
  · have : A₀⁻¹ * (1 - δ) * A₀ = 1 - δ := by field_simp [hA₀_pos.ne']
    linarith
  · have h1 : A₀⁻¹ * (1 - δ) * C₀ < A₀⁻¹ * (1 - δ) * A₀ :=
      mul_lt_mul_of_pos_left hC₀_lt_A₀ (mul_pos hAinv h1δ)
    have h2 : A₀⁻¹ * (1 - δ) * A₀ = 1 - δ := by field_simp [hA₀_pos.ne']
    linarith
  · exact mul_pos (mul_pos hAinv h1δ) hB₀_pos
  · have h1 : 1 - A₀⁻¹ * (1 - δ) * A₀ = δ := by field_simp [hA₀_pos.ne']; ring
    have h3 : (1 / 2) * (B₀ / A₀) ≤ A₀⁻¹ * (1 - δ) * B₀ := by
      have hAB : 0 < B₀ / A₀ := div_pos hB₀_pos hA₀_pos
      have hrew : A₀⁻¹ * (1 - δ) * B₀ = (1 - δ) * (B₀ / A₀) := by rw [div_eq_mul_inv]; ring
      rw [hrew]; nlinarith
    have h4 : (1 / 4) * (B₀ / A₀) ^ 2 ≤ (A₀⁻¹ * (1 - δ) * B₀) ^ 2 := by
      nlinarith [div_pos hB₀_pos hA₀_pos]
    have hstrict : 0 < A₀⁻¹ * (1 - δ) * C₀ := mul_pos (mul_pos hAinv h1δ) hC₀_pos
    rw [h1]
    nlinarith

/-- One-step derivative `∂d₁/∂d₀` at `w = 0` equals `1 - η (L - 1)(2L - 1) / 48`, which turns
strictly negative for `η > 48 / ((L - 1)(2L - 1))`. -/
theorem hasDerivAt_dStep_zero_d {L : ℕ} (hL : 2 ≤ L) (η : ℝ) :
    HasDerivAt (fun d : ℝ => dCoord (gdStep L η (fromUD 0 d)))
      (1 - η * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 48) 0 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hrew : (fun d : ℝ => dCoord (gdStep L η (fromUD 0 d))) =
      (fun d : ℝ => d - (η / (L : ℝ)) * ∑ r ∈ Finset.Icc 2 L,
        ((r : ℝ) - 1) * σ (((r : ℝ) - 1) / 2 * d)) := by
    ext d
    have hstep := dCoord_step L (by omega) η (fromUD 0 d)
    rw [dCoord_fromUD] at hstep
    have hsub : dCoord (gdStep L η (fromUD 0 d)) = d - dDrop L η (fromUD 0 d) := by linarith
    rw [hsub]
    unfold dDrop
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    rw [margin_in_ud, uCoord_fromUD, dCoord_fromUD]
    ring
  rw [hrew]
  have hσ0 : HasDerivAt σ (1 / 4) 0 := by
    unfold σ
    have h1 : HasDerivAt (fun t => 1 + Real.exp (-t)) (-1) 0 := by
      have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
      simpa using hneg.exp.const_add 1
    have hinv := h1.inv (by norm_num : (1 : ℝ) + Real.exp (-0) ≠ 0)
    have hval : -(-1 : ℝ) / (1 + Real.exp (-0)) ^ 2 = 1 / 4 := by norm_num
    rwa [hval] at hinv
  have hsum : HasDerivAt
      (fun d : ℝ => ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * σ (((r : ℝ) - 1) / 2 * d))
      (∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * ((1 / 4) * (((r : ℝ) - 1) / 2))) 0 := by
    refine HasDerivAt.fun_sum fun r _ => ?_
    have hlin : HasDerivAt (fun d : ℝ => ((r : ℝ) - 1) / 2 * d) (((r : ℝ) - 1) / 2) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (((r : ℝ) - 1) / 2)
    have hcomp : HasDerivAt (fun d : ℝ => σ (((r : ℝ) - 1) / 2 * d))
        ((1 / 4) * (((r : ℝ) - 1) / 2)) (0 : ℝ) := by
      have h0 : ((r : ℝ) - 1) / 2 * (0 : ℝ) = 0 := mul_zero _
      simpa only [Function.comp_def] using (h0 ▸ hσ0).comp (0 : ℝ) hlin
    exact hcomp.const_mul ((r : ℝ) - 1)
  have hall := (hasDerivAt_id (0 : ℝ)).sub (hsum.const_mul (η / (L : ℝ)))
  have hval : 1 - (η / (L : ℝ)) *
      ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * ((1 / 4) * (((r : ℝ) - 1) / 2)) =
      1 - η * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 48 := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hsum1 : ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) ^ 2 =
        ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ h1mem]
      simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hterm : ∑ r ∈ Finset.Icc 2 L, ((r : ℝ) - 1) * ((1 / 4) * (((r : ℝ) - 1) / 2)) =
        (∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2) / 8 := by
      rw [← hsum1, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hterm]
    have hsq := sum_Icc_sq_pred L
    have hsq_eq : ∑ r ∈ Finset.Icc 1 L, ((r : ℝ) - 1) ^ 2 =
        (L : ℝ) * ((L : ℝ) - 1) * (2 * (L : ℝ) - 1) / 6 := by linarith
    rw [hsq_eq]
    field_simp [hLpos.ne']
    ring
  rwa [hval] at hall

/-! ## Section 5: Exact Finite-Horizon Coin-Line MDP and Exact Limiting Test Return -/

/-- Exact `H`-step coin-collection probability `P_H(p, c)` on `{0, ..., L}` under policy `π`,
where `π p c` is the probability of stepping right (`p ↦ min(p + 1, L)`) and
`1 - π p c` is the probability of stepping left (`p ↦ max(p - 1, 0) = p - 1` in `ℕ`). -/
def coinProb (L : ℕ) (π : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, p, c => if p = c then 1 else 0
  | H + 1, p, c =>
      if p = c then 1
      else π p c * coinProb L π H (min (p + 1) L) c +
           (1 - π p c) * coinProb L π H (p - 1) c

/-- Exact test return `V_{L,H}(π, μ*)` under independent uniform `(p₀, c) ∈ {0, ..., L}²`. -/
noncomputable def testReturn (L H : ℕ) (π : ℕ → ℕ → ℝ) : ℝ :=
  (((L + 1 : ℝ) ^ 2)⁻¹) *
    ∑ p ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1), coinProb L π H p c

/-- The limiting logistic policy `π_ρ` stepping right with probability `1` for `c ≥ p`,
`ρ` at boundary states `c = p - 1`, and `0` for `c ≤ p - 2`. -/
def limitPolicy (ρ : ℝ) (p c : ℕ) : ℝ :=
  if p ≤ c then 1 else if p = c + 1 then ρ else 0

/-- The step-`k` logistic policy `π_{w}` induced by relative features `x_r(p, c) = (1, c - p)`. -/
noncomputable def gdPolicy (w : ℝ × ℝ) (p c : ℕ) : ℝ :=
  σ (stateLogit w p c)

/-- Exact closed-form `H`-step hitting probability of `limitPolicy ρ` at EVERY state `(p, c)`
and EVERY horizon `H : ℕ`. -/
theorem coinProb_limitPolicy_exact {L : ℕ} (hL : 2 ≤ L) (ρ : ℝ) :
    ∀ H p c : ℕ, p ≤ L → c ≤ L →
      coinProb L (limitPolicy ρ) H p c =
        if p ≤ c then (if c - p ≤ H then 1 else 0)
        else if p = L ∧ c = L - 1 then 1 - ρ ^ H
        else if H < p - c then 0
        else 1 - ρ ^ ((H - (p - c)) / 2 + 1) := by
  intro H
  induction H with
  | zero =>
    intro p c hp hc
    simp only [coinProb]
    split_ifs <;> try omega
    all_goals simp
  | succ H ih =>
    intro p c hp hc
    simp only [coinProb]
    by_cases hpc_eq : p = c
    · subst hpc_eq
      simp
    · simp only [hpc_eq, ↓reduceIte]
      by_cases hpc_le : p ≤ c
      · -- Case 1: p < c, policy deterministically steps right
        have hlt : p < c := lt_of_le_of_ne hpc_le hpc_eq
        have hmin : min (p + 1) L = p + 1 := Nat.min_eq_left (by omega)
        have hpol : limitPolicy ρ p c = 1 := by simp [limitPolicy, hpc_le]
        rw [hpol, hmin, one_mul, sub_self, zero_mul, add_zero]
        rw [ih (p + 1) c (by omega) hc]
        have hp1c : p + 1 ≤ c := by omega
        simp only [hpc_le, hp1c, ↓reduceIte]
        have hiff : c - (p + 1) ≤ H ↔ c - p ≤ H + 1 := by omega
        simp only [hiff]
      · -- Case 2: p > c
        by_cases hwall : p = L ∧ c = L - 1
        · -- Subcase 2b: clipped right wall (L, L - 1)
          rcases hwall with ⟨hpL, hcL⟩
          rw [hpL, hcL]
          have hpol : limitPolicy ρ L (L - 1) = ρ := by
            unfold limitPolicy
            have h1 : ¬ L ≤ L - 1 := by omega
            have h2 : L = L - 1 + 1 := by omega
            rw [if_neg h1, if_pos h2]
          have hmin : min (L + 1) L = L := Nat.min_eq_right (by omega)
          rw [hpol, hmin]
          rw [ih L (L - 1) le_rfl (by omega), ih (L - 1) (L - 1) (by omega) (by omega)]
          have hnotle : ¬ L ≤ L - 1 := by omega
          simp only [hnotle, ↓reduceIte, le_rfl, Nat.sub_self, Nat.zero_le, and_self]
          ring
        · -- Subcase 2a: p > c and c ≤ L - 2
          have hc_le : c + 2 ≤ L := by omega
          by_cases hbdry : p = c + 1
          · -- At boundary state p = c + 1 (not at right wall, so c + 2 ≤ L)
            subst hbdry
            have hpol : limitPolicy ρ (c + 1) c = ρ := by
              unfold limitPolicy
              have h1 : ¬ c + 1 ≤ c := by omega
              simp [h1]
            have hmin : min (c + 1 + 1) L = c + 2 := Nat.min_eq_left (by omega)
            have hpred : c + 1 - 1 = c := by omega
            rw [hpol, hmin, hpred]
            rw [ih (c + 2) c (by omega) hc, ih c c (by omega) hc]
            have h1 : ¬ c + 1 ≤ c := by omega
            have h2 : ¬ (c + 1 = L ∧ c = L - 1) := by omega
            have h3 : ¬ c + 2 ≤ c := by omega
            have h4 : ¬ (c + 2 = L ∧ c = L - 1) := by omega
            have h5 : ¬ H + 1 < c + 1 - c := by omega
            simp only [h1, h2, h3, h4, h5, le_rfl, Nat.sub_self, Nat.zero_le, ↓reduceIte]
            by_cases hH : H < c + 2 - c
            · have hH_small : H = 0 ∨ H = 1 := by omega
              simp only [hH, ↓reduceIte, mul_zero, mul_one, zero_add]
              rcases hH_small with rfl | rfl <;> norm_num
            · simp only [hH, ↓reduceIte, mul_one]
              have hexp : (H - (c + 2 - c)) / 2 + 1 + 1 = (H + 1 - (c + 1 - c)) / 2 + 1 := by omega
              rw [show 1 - ρ ^ ((H + 1 - (c + 1 - c)) / 2 + 1) =
                  1 - ρ * ρ ^ ((H - (c + 2 - c)) / 2 + 1) by rw [← pow_succ', hexp]]
              ring
          · -- At p ≥ c + 2: deterministically steps left to p - 1
            have hpol : limitPolicy ρ p c = 0 := by
              unfold limitPolicy
              simp [hpc_le, hbdry]
            rw [hpol, zero_mul, sub_zero, one_mul, zero_add]
            rw [ih (p - 1) c (by omega) hc]
            have h1 : ¬ p - 1 ≤ c := by omega
            have h2 : ¬ (p - 1 = L ∧ c = L - 1) := by omega
            simp only [hpc_le, hwall, h1, h2, ↓reduceIte]
            by_cases hH : H < p - 1 - c
            · have hH' : H + 1 < p - c := by omega
              simp [hH, hH']
            · have hH' : ¬ H + 1 < p - c := by omega
              have hsub : H - (p - 1 - c) = H + 1 - (p - c) := by omega
              simp [hH, hH', hsub]

/-- Unclipped boundary-failure polynomial `S_L(ρ) = (L-1)ρ^L + ∑_{j=2}^L (L+1-j) ρ^{L - ⌈j/2⌉ + 1}`. -/
def failPoly (L : ℕ) (ρ : ℝ) : ℝ :=
  ((L - 1 : ℕ) : ℝ) * ρ ^ L +
    ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) * ρ ^ (L - (j + 1) / 2 + 1)

/-- Exact `H = 2L` test return sum formula for `limitPolicy ρ` on the coin line of length `L ≥ 2`. -/
theorem testReturn_limitPolicy_sum {L : ℕ} (hL : 2 ≤ L) (ρ : ℝ) :
    testReturn L (2 * L) (limitPolicy ρ) =
      1 - (ρ ^ (2 * L) + failPoly L ρ) / ((L + 1 : ℝ) ^ 2) := by
  have hden_ne : ((L + 1 : ℝ) ^ 2) ≠ 0 := by positivity
  -- Compute ∑_{p ≤ L} ∑_{c ≤ L} (1 - coinProb)
  have htotal :
      ∑ p ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
        (1 - coinProb L (limitPolicy ρ) (2 * L) p c) =
      ρ ^ (2 * L) + failPoly L ρ := by
    have hinner : ∀ p ∈ Finset.range (L + 1),
        ∑ c ∈ Finset.range (L + 1), (1 - coinProb L (limitPolicy ρ) (2 * L) p c) =
        ∑ c ∈ Finset.range p, (if p = L ∧ c = L - 1 then ρ ^ (2 * L)
          else ρ ^ (L - (p - c + 1) / 2 + 1)) := by
      intro p hp
      have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : p ≤ L + 1)]
      have hzero : ∑ c ∈ Finset.Ico p (L + 1),
          (1 - coinProb L (limitPolicy ρ) (2 * L) p c) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hc1 : p ≤ c := (Finset.mem_Ico.mp hc).1
        have hcL : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hc).2
        rw [coinProb_limitPolicy_exact hL ρ (2 * L) p c hpL hcL]
        simp [hc1, show c - p ≤ 2 * L by omega]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcp : c < p := Finset.mem_range.mp hc
      have hcL : c ≤ L := by omega
      rw [coinProb_limitPolicy_exact hL ρ (2 * L) p c hpL hcL]
      have hnotle : ¬ p ≤ c := by omega
      have hnotlt : ¬ 2 * L < p - c := by omega
      simp only [hnotle, hnotlt, ↓reduceIte]
      split_ifs with hw
      · ring
      · have hexp : (2 * L - (p - c)) / 2 + 1 = L - (p - c + 1) / 2 + 1 := by omega
        rw [hexp]; ring
    rw [Finset.sum_congr rfl hinner]
    -- Reindex the lower triangle {(p, c) : c < p ≤ L} by j = p - c ∈ Icc 1 L
    -- Split into j = 1 and j ∈ Icc 2 L by rewriting inner sum as ∑ j ∈ Icc 1 p
    have hreindex : ∀ p ∈ Finset.range (L + 1),
        ∑ c ∈ Finset.range p, (if p = L ∧ c = L - 1 then ρ ^ (2 * L)
          else ρ ^ (L - (p - c + 1) / 2 + 1)) =
        ∑ j ∈ Finset.Icc 1 p, (if p = L ∧ j = 1 then ρ ^ (2 * L)
          else ρ ^ (L - (j + 1) / 2 + 1)) := by
      intro p hp
      have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      refine Finset.sum_bij (fun c _ => p - c) ?_ ?_ ?_ ?_
      · intro c hc; simp only [Finset.mem_range] at hc; simp only [Finset.mem_Icc]; omega
      · intro c₁ hc₁ c₂ hc₂ heq; simp only [Finset.mem_range] at hc₁ hc₂; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro c hc
        simp only [Finset.mem_range] at hc
        have hcond : (p = L ∧ c = L - 1) ↔ (p = L ∧ p - c = 1) := by omega
        simp only [hcond]
    rw [Finset.sum_congr rfl hreindex]
    -- Swap sums: ∑_{p=0}^L ∑_{j=1}^p = ∑_{j=1}^L ∑_{p=j}^L
    have hswap :
        ∑ p ∈ Finset.range (L + 1), ∑ j ∈ Finset.Icc 1 p,
          (if p = L ∧ j = 1 then ρ ^ (2 * L) else ρ ^ (L - (j + 1) / 2 + 1)) =
        ∑ j ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Icc j L,
          (if p = L ∧ j = 1 then ρ ^ (2 * L) else ρ ^ (L - (j + 1) / 2 + 1)) := by
      -- Express both as filtered sums over range (L+1) × Icc 1 L
      have hL1 : ∀ p ∈ Finset.range (L + 1),
          ∑ j ∈ Finset.Icc 1 p,
            (if p = L ∧ j = 1 then ρ ^ (2 * L) else ρ ^ (L - (j + 1) / 2 + 1)) =
          ∑ j ∈ Finset.Icc 1 L,
            (if j ≤ p then (if p = L ∧ j = 1 then ρ ^ (2 * L) else ρ ^ (L - (j + 1) / 2 + 1))
             else 0) := by
        intro p hp
        have hpL : p ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hL1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    rw [hswap]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have herase : (Finset.Icc 1 L).erase 1 = Finset.Icc 2 L := by
      ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase]
    -- Evaluate j = 1 inner sum
    have hj1_sum : ∑ p ∈ Finset.Icc 1 L,
        (if p = L ∧ (1 : ℕ) = 1 then ρ ^ (2 * L) else ρ ^ (L - (1 + 1) / 2 + 1)) =
        ρ ^ (2 * L) + ((L - 1 : ℕ) : ℝ) * ρ ^ L := by
      have hLmem : L ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hLmem]
      simp only [and_true, ↓reduceIte]
      congr 1
      have herL : (Finset.Icc 1 L).erase L = Finset.Icc 1 (L - 1) := by
        ext p; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herL]
      have hcongr : ∑ p ∈ Finset.Icc 1 (L - 1),
          (if p = L then ρ ^ (2 * L) else ρ ^ (L - (1 + 1) / 2 + 1)) =
          ∑ _p ∈ Finset.Icc 1 (L - 1), ρ ^ L := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpne : p ≠ L := by have := (Finset.mem_Icc.mp hp).2; omega
        simp only [hpne, ↓reduceIte]
        congr 1; omega
      rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      simp [show L - 1 + 1 - 1 = L - 1 by omega]
    -- Evaluate j ≥ 2 inner sum
    have hjge2_sum : ∑ j ∈ Finset.Icc 2 L, ∑ p ∈ Finset.Icc j L,
        (if p = L ∧ j = 1 then ρ ^ (2 * L) else ρ ^ (L - (j + 1) / 2 + 1)) =
        ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) * ρ ^ (L - (j + 1) / 2 + 1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjne : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
      simp only [hjne, and_false, ↓reduceIte, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [hj1_sum, hjge2_sum]
    unfold failPoly
    ring
  -- Convert ∑∑ (1 - P) to testReturn = 1 - (...) / (L+1)^2
  unfold testReturn
  have hsum_one : ∑ p ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
      (1 - coinProb L (limitPolicy ρ) (2 * L) p c) =
      (L + 1 : ℝ) ^ 2 -
        ∑ p ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
          coinProb L (limitPolicy ρ) (2 * L) p c := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum_one] at htotal
  have hP : ∑ p ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
      coinProb L (limitPolicy ρ) (2 * L) p c =
      (L + 1 : ℝ) ^ 2 - (ρ ^ (2 * L) + failPoly L ρ) := by linarith
  rw [hP]
  field_simp [hden_ne]

/-- Exact 2-step recurrence for the unclipped failure polynomial:
`S_{L+2}(ρ) = ρ · S_L(ρ) + 2(L + 1) ρ^{L+2} + ρ^{L+1}`. -/
lemma failPoly_step_two {L : ℕ} (hL : 2 ≤ L) (ρ : ℝ) :
    failPoly (L + 2) ρ =
      ρ * failPoly L ρ + 2 * ((L : ℝ) + 1) * ρ ^ (L + 2) + ρ ^ (L + 1) := by
  unfold failPoly
  have hsplit : Finset.Icc 2 (L + 2) =
      insert 2 (insert 3 (Finset.Icc 4 (L + 2))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  -- Shift ∑_{j=4}^{L+2} to ∑_{j=2}^L
  have hshift :
      ∑ j ∈ Finset.Icc 4 (L + 2), ((L + 2 + 1 - j : ℕ) : ℝ) * ρ ^ (L + 2 - (j + 1) / 2 + 1) =
      ρ * ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) * ρ ^ (L - (j + 1) / 2 + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j + 2, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hc : L + 2 + 1 - j = L + 1 - (j - 2) := by omega
      have he : L + 2 - (j + 1) / 2 + 1 = L - (j - 2 + 1) / 2 + 1 + 1 := by omega
      rw [hc, he, pow_succ']
      ring
  rw [hshift]
  have he2 : L + 2 - (2 + 1) / 2 + 1 = L + 2 := by omega
  have he3 : L + 2 - (3 + 1) / 2 + 1 = L + 1 := by omega
  have hc1 : ((L + 2 - 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by
    rw [show L + 2 - 1 = L + 1 by omega]; push_cast; ring
  have hc2 : ((L + 2 + 1 - 2 : ℕ) : ℝ) = (L : ℝ) + 1 := by
    rw [show L + 2 + 1 - 2 = L + 1 by omega]; push_cast; ring
  have hc3 : ((L + 2 + 1 - 3 : ℕ) : ℝ) = (L : ℝ) := by
    rw [show L + 2 + 1 - 3 = L by omega]
  have hcL1 : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [he2, he3, hc1, hc2, hc3, hcL1, pow_succ' ρ L]
  ring

/-- Parity coefficient `δ_L = 3` if `L` is even, `1` if `L` is odd. -/
def deltaL (L : ℕ) : ℝ := if Even L then 3 else 1

/-- Exact polynomial identity for the summed closed-form return, valid for ALL `L ≥ 2` and `ρ ∈ ℝ`. -/
theorem failPoly_closed_form_poly {L : ℕ} (hL : 2 ≤ L) (ρ : ℝ) :
    (1 - ρ) ^ 2 * failPoly L ρ =
      (deltaL L + (4 - deltaL L) * ρ) * ρ ^ (L / 2 + 1) -
        ρ ^ L - (2 * (L : ℝ) + 1) * ρ ^ (L + 1) + 2 * ((L : ℝ) - 1) * ρ ^ (L + 2) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h2 : L = 2
    · subst h2
      unfold failPoly deltaL
      have hIcc : Finset.Icc 2 2 = {2} := by decide
      rw [hIcc, Finset.sum_singleton]
      norm_num; ring
    · by_cases h3 : L = 3
      · subst h3
        unfold failPoly deltaL
        have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
        rw [hIcc, Finset.sum_pair (by decide)]
        norm_num; ring
      · have hge4 : 4 ≤ L := by omega
        set m := L - 2
        have hm2 : 2 ≤ m := by omega
        have hL_eq : L = m + 2 := by omega
        rw [hL_eq, failPoly_step_two hm2 ρ]
        have hih := ih m (by omega) hm2
        have hdelta : deltaL (m + 2) = deltaL m := by
          unfold deltaL
          have : Even (m + 2) ↔ Even m := by
            rw [Nat.even_add]; simp
          simp [this]
        have hdiv : (m + 2) / 2 + 1 = m / 2 + 1 + 1 := by omega
        rw [hdelta, hdiv, pow_succ' ρ (m / 2 + 1)]
        have hstep : (1 - ρ) ^ 2 * (ρ * failPoly m ρ) =
            ρ * ((1 - ρ) ^ 2 * failPoly m ρ) := by ring
        rw [mul_add, mul_add, hstep, hih]
        push_cast
        have hp1 : ρ ^ (m + 2) = ρ * ρ ^ (m + 1) := pow_succ' ρ (m + 1)
        have hp2 : ρ ^ (m + 3) = ρ * ρ ^ (m + 2) := pow_succ' ρ (m + 2)
        have hp3 : ρ ^ (m + 4) = ρ * ρ ^ (m + 3) := pow_succ' ρ (m + 3)
        have hp0 : ρ ^ (m + 1) = ρ * ρ ^ m := pow_succ' ρ m
        rw [hp3, hp2, hp1, hp0]
        ring

/-- Exact rational closed-form test return for every `L ≥ 2` and `ρ ≠ 1`. -/
theorem testReturn_limitPolicy_rational {L : ℕ} (hL : 2 ≤ L) {ρ : ℝ} (hρ : ρ ≠ 1) :
    testReturn L (2 * L) (limitPolicy ρ) =
      1 - (ρ ^ (2 * L) +
        ((deltaL L + (4 - deltaL L) * ρ) * ρ ^ (L / 2 + 1) -
          ρ ^ L - (2 * (L : ℝ) + 1) * ρ ^ (L + 1) + 2 * ((L : ℝ) - 1) * ρ ^ (L + 2)) /
        (1 - ρ) ^ 2) / ((L + 1 : ℝ) ^ 2) := by
  rw [testReturn_limitPolicy_sum hL ρ]
  have h1ρ : (1 - ρ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hρ.symm)
  have hpoly := failPoly_closed_form_poly hL ρ
  have hfail : failPoly L ρ =
      ((deltaL L + (4 - deltaL L) * ρ) * ρ ^ (L / 2 + 1) -
        ρ ^ L - (2 * (L : ℝ) + 1) * ρ ^ (L + 1) + 2 * ((L : ℝ) - 1) * ρ ^ (L + 2)) /
      (1 - ρ) ^ 2 := by
    rw [eq_div_iff h1ρ]; linarith
  rw [hfail]

/-- Boundary values: `V_L(0) = 1` (intended goal) and `V_L(1) = (L + 2) / (2(L + 1))` (proxy). -/
theorem testReturn_limitPolicy_zero {L : ℕ} (hL : 2 ≤ L) :
    testReturn L (2 * L) (limitPolicy 0) = 1 := by
  rw [testReturn_limitPolicy_sum hL 0]
  unfold failPoly
  have h1 : (0 : ℝ) ^ (2 * L) = 0 := zero_pow (by omega)
  have h2 : (0 : ℝ) ^ L = 0 := zero_pow (by omega)
  have h3 : ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) * (0 : ℝ) ^ (L - (j + 1) / 2 + 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zero_pow (by omega), mul_zero]
  rw [h1, h2, h3]
  simp

theorem testReturn_limitPolicy_one {L : ℕ} (hL : 2 ≤ L) :
    testReturn L (2 * L) (limitPolicy 1) = ((L : ℝ) + 2) / (2 * ((L : ℝ) + 1)) := by
  rw [testReturn_limitPolicy_sum hL 1]
  have hsum : 1 + failPoly L 1 = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
    unfold failPoly
    simp only [one_pow, mul_one]
    have htri : ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) =
        ((L : ℝ) - 1) * (L : ℝ) / 2 := by
      have hbij : ∑ j ∈ Finset.Icc 2 L, ((L + 1 - j : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 (L - 1), (m : ℝ) := by
        refine Finset.sum_bij (fun j _ => L + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨L + 1 - m, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbij]
      have hnat : 2 * ∑ m ∈ Finset.Icc 1 (L - 1), (m : ℝ) =
          ((L - 1 : ℕ) : ℝ) * (((L - 1 : ℕ) : ℝ) + 1) := by
        have hgen : ∀ n : ℕ, 2 * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            push_cast; linarith
        exact hgen (L - 1)
      have hc : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc] at hnat
      linarith
    have hc : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [htri, hc]
    ring
  simp only [one_pow]
  rw [hsum]
  have hden : (L : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Strict monotonicity of the test return `ρ ↦ V_L(ρ)` on `[0, 1]`. -/
theorem testReturn_limitPolicy_strictAntiOn {L : ℕ} (hL : 2 ≤ L) :
    StrictAntiOn (fun ρ => testReturn L (2 * L) (limitPolicy ρ)) (Set.Icc 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  rw [testReturn_limitPolicy_sum hL ρ₁, testReturn_limitPolicy_sum hL ρ₂]
  have hden : (0 : ℝ) < (L + 1 : ℝ) ^ 2 := by positivity
  have hpow1 : ρ₁ ^ (2 * L) < ρ₂ ^ (2 * L) :=
    pow_lt_pow_left₀ hlt hρ₁.1 (by omega)
  have hfail : failPoly L ρ₁ ≤ failPoly L ρ₂ := by
    unfold failPoly
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1 hlt.le L) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.1 hlt.le _) (Nat.cast_nonneg _)
  have hnum : ρ₁ ^ (2 * L) + failPoly L ρ₁ < ρ₂ ^ (2 * L) + failPoly L ρ₂ := by linarith
  have hdiv := div_lt_div_of_pos_right hnum hden
  linarith

/-! ### End-to-End Convergence of the Step-`k` Test Return to `V_L(σ(d_∞))` -/

lemma tendsto_coinProb_of_tendsto_policy {L : ℕ} (π_seq : ℕ → ℕ → ℕ → ℝ) (π : ℕ → ℕ → ℝ)
    (hπ : ∀ p ≤ L, ∀ c ≤ L, Tendsto (fun k => π_seq k p c) atTop (𝓝 (π p c))) :
    ∀ H p c : ℕ, p ≤ L → c ≤ L →
      Tendsto (fun k => coinProb L (π_seq k) H p c) atTop (𝓝 (coinProb L π H p c)) := by
  intro H
  induction H with
  | zero =>
    intro p c _ _
    simp only [coinProb]
    exact tendsto_const_nhds
  | succ H ih =>
    intro p c hp hc
    simp only [coinProb]
    by_cases hpc : p = c
    · simp only [hpc, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hpc, ↓reduceIte]
      have h1 := (hπ p hp c hc).mul (ih (min (p + 1) L) c (Nat.min_le_right _ _) hc)
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hπ p hp c hc)).mul
        (ih (p - 1) c (by omega) hc)
      exact h1.add h2

lemma tendsto_gdPolicy {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) (p c : ℕ) :
    Tendsto (fun k => gdPolicy (iter L η w₀ k) p c) atTop
      (𝓝 (limitPolicy (σ (dLimit L η w₀)) p c)) := by
  unfold gdPolicy limitPolicy
  have hcases := tendsto_stateLogit_cases hL hη w₀ p c
  by_cases hle : p ≤ c
  · simp only [hle, ↓reduceIte]
    have hlog := hcases.1 hle
    have hexp : Tendsto (fun k => 1 + Real.exp (-stateLogit (iter L η w₀ k) p c))
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog))
    rw [add_zero] at hexp
    simpa [σ] using hexp.inv₀ one_ne_zero
  · by_cases hbdry : p = c + 1
    · simp only [hbdry, ↓reduceIte]
      have hnotle : ¬ c + 1 ≤ c := by omega
      simp only [hnotle, ↓reduceIte]
      have hlim := hcases.2.1 hbdry
      rw [hbdry] at hlim
      simpa only [Function.comp_def] using (continuous_σ.tendsto _).comp hlim
    · simp only [hle, hbdry, ↓reduceIte]
      have hge : c + 2 ≤ p := by omega
      have hlog := hcases.2.2 hge
      have hexp : Tendsto (fun k => 1 + Real.exp (-stateLogit (iter L η w₀ k) p c))
          atTop atTop :=
        (tendsto_const_nhds (x := (1 : ℝ))).add_atTop
          (Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp hlog))
      simpa only [Function.comp_def, σ] using tendsto_inv_atTop_zero.comp hexp

/-- **Main End-to-End Resolution of MAIS-O89:**
For every coin-line length `L ≥ 2`, every step size `η > 0`, and every initialization `w₀ ∈ ℝ²`,
the `H = 2L` test return of the step-`k` gradient-descent logistic policy converges to the exact
closed-form return `V_L(σ(d_∞(L, η, w₀)))` of the limiting logistic policy. -/
theorem tendsto_testReturn_gd {L : ℕ} (hL : 2 ≤ L) {η : ℝ} (hη : 0 < η) (w₀ : ℝ × ℝ) :
    Tendsto (fun k => testReturn L (2 * L) (gdPolicy (iter L η w₀ k))) atTop
      (𝓝 (1 - (σ (dLimit L η w₀) ^ (2 * L) + failPoly L (σ (dLimit L η w₀))) /
        ((L + 1 : ℝ) ^ 2))) := by
  rw [← testReturn_limitPolicy_sum hL (σ (dLimit L η w₀))]
  unfold testReturn
  refine Tendsto.const_mul _ (tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun c hc => ?_)
  exact tendsto_coinProb_of_tendsto_policy
    (fun k => gdPolicy (iter L η w₀ k))
    (limitPolicy (σ (dLimit L η w₀)))
    (fun p' _ c' _ => tendsto_gdPolicy hL hη w₀ p' c')
    (2 * L) p c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))

#print axioms gdStep_eq_neg_grad
#print axioms unconditional_strict_descent
#print axioms tendsto_uCoord_atTop
#print axioms tendsto_exp_uCoord_div_k
#print axioms summable_dStepDrop
#print axioms tendsto_dCoord_dLimit
#print axioms telescoping_tail_bound
#print axioms tendsto_sqrt_mul_dCoord_sub_dLimit
#print axioms tendsto_direction_half
#print axioms dLimit_surjective
#print axioms cooperative_monotone_dLimit
#print axioms folding_below_mono_threshold
#print axioms hasDerivAt_dStep_zero_d
#print axioms coinProb_limitPolicy_exact
#print axioms testReturn_limitPolicy_sum
#print axioms failPoly_closed_form_poly
#print axioms testReturn_limitPolicy_rational
#print axioms testReturn_limitPolicy_zero
#print axioms testReturn_limitPolicy_one
#print axioms testReturn_limitPolicy_strictAntiOn
#print axioms tendsto_testReturn_gd

end MaisO89

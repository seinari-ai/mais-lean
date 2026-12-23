import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Verified Theorems for MAIS-O2 (Recovering World-Models from Behavior)

Lean 4.33.0 component lemmas for MAIS-O2 (MAIS-A2, Problem 4.5).
The proof note handles the adaptive statistical reductions. The diagonal loss identity below preserves the baseline risk in the
four-model example, while the Hellinger and adaptive testing steps are in prose.

1. **Multi-mask compatibility & randomized minimax floor**:
   - Exact single-observation regret identity `max (-u) 0 + p * u = (|u| + (2*p - 1)*u) / 2`.
   - Exact harmonic overlap defect identity `x*y/(x+y) = (x+y)/4 - (x-y)^2/(4*(x+y))`.
   - Dual upper bound `min (α*x) ((1-α)*y) ≤ x*y/(x+y)` for `α ∈ [0,1]`.
   - Optimal randomized graph-selection minimax floor `r = 1 - 1 / ∑ (1 - a_i)⁻¹`.
   - Counterexample to the literal `φ(δ; s, λ)` impossibility threshold on the 1-variable
     margin class `[3/8, 5/8]` (`λ = 3/8`, `δ = 1/8`): exact inverse Lipschitz bound
     `D ≥ (2/5)|θ₁ - θ₂|`, full-interval compatibility `D ≤ 1/8`, and zero-query risk `1/8 < 1/4 = φ`.

2. **Finite-dimensional corruption converse exponent `E₀(1/d, ζ)` & refutation of Shannon capacity**:
   - Exact variational identity `D_KL(q ‖ ζ) + C(q)/d - E₀(1/d, ζ) = (1 + 1/d) D_KL(q ‖ q*)`.
   - Strict refutation of the Shannon capacity factor `1/(1 - H₂(ζ))` in every dimension `d ≥ 1`
     and every corruption level `ζ ∈ (0, 1/2)`: `d * E₀(1/d, ζ) < C(ζ)`.
   - Strict pair-contraction margin `E₀(1/d, ζ) < D_Chernoff(ζ) / 2` for all `d ≥ 1`, `ζ ∈ (0, 1/2)`.

3. **Near-floor multi-observation online projection & Helly decoding**:
   - Exact multi-observation drift inequality from summed slice regret.
   - Non-expansiveness of box projection and deterministic pathwise telescoping bound for
     the ergodic average `bar_s`.
   - Helly intersection theorem for pairwise-intersecting intervals (midpoint decoding).
   - Bernoulli KL upper bound via chi-squared divergence for corrupted channels `ζ ∈ (0, 1/2)`
     and interior uncorrupted policies (`p ∈ [1/8, 7/8]`).
-/

open scoped BigOperators
open Finset

noncomputable section

namespace CausalTomography

/-! ## Section 1: Multi-mask compatibility & randomized minimax floor -/

/-- Exact single-observation regret identity: for any signed gap `u` and action-1
probability `p`, `max (-u) 0 + p * u = (|u| + (2 * p - 1) * u) / 2`. -/
theorem slice_regret_identity (u p : ℝ) :
    max (-u) 0 + p * u = (|u| + (2 * p - 1) * u) / 2 := by
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu, max_eq_right (by linarith)]
    ring
  · push Not at hu
    rw [abs_of_neg hu, max_eq_left (by linarith)]
    ring

/-- Exact harmonic overlap defect identity: the gap between the AM-GM ceiling `(x+y)/4`
and the two-model overlap `x*y/(x+y)` is `(x-y)^2 / (4*(x+y))`. -/
theorem overlap_defect_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * y / (x + y) = (x + y) / 4 - (x - y) ^ 2 / (4 * (x + y)) := by
  have hxy : 0 < x + y := add_pos hx hy
  field_simp
  ring

/-- Dual slice upper bound: for any `α ∈ [0,1]` and opposite-sign magnitudes `x, y > 0`,
`min (α * x) ((1 - α) * y) ≤ x * y / (x + y)`. -/
theorem dual_slice_le_overlap {α x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min (α * x) ((1 - α) * y) ≤ x * y / (x + y) := by
  have hxy : 0 < x + y := add_pos hx hy
  rw [le_div_iff₀ hxy]
  by_cases h : α * x ≤ (1 - α) * y
  · rw [min_eq_left h]
    nlinarith
  · push Not at h
    rw [min_eq_right h.le]
    nlinarith

/-- Optimal randomized graph-selection minimax floor: given a nonempty finite set of
compatible graphs `S` with table half-diameters `a i < 1`, the value
`r = 1 - (∑ i ∈ S, (1 - a i)⁻¹)⁻¹` is attained simultaneously across all `i ∈ S`
by weights `p i = (1 - a i)⁻¹ / ∑ j ∈ S, (1 - a j)⁻¹`, and no probability vector
can beat `r` uniformly on `S`. -/
theorem graph_minimax_attain {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ S, a i < 1) :
    let W := ∑ j ∈ S, (1 - a j)⁻¹
    let p := fun i => (1 - a i)⁻¹ / W
    let r := 1 - W⁻¹
    0 < W ∧
    (∀ i ∈ S, 0 ≤ p i) ∧
    (∑ i ∈ S, p i = 1) ∧
    (∀ i ∈ S, 1 - p i * (1 - a i) = r) := by
  have hpos : ∀ j ∈ S, 0 < (1 - a j)⁻¹ := fun j hj => inv_pos.mpr (sub_pos.mpr (ha j hj))
  have hW : 0 < ∑ j ∈ S, (1 - a j)⁻¹ := sum_pos hpos hS
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro i hi
    exact div_nonneg (hpos i hi).le hW.le
  · rw [← sum_div, div_self hW.ne']
  · intro i hi
    have h1 : 1 - a i ≠ 0 := (sub_pos.mpr (ha i hi)).ne'
    dsimp only
    field_simp [hW.ne', h1]

theorem graph_minimax_converse {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty)
    (a p : ι → ℝ) (ha : ∀ i ∈ S, a i < 1) (hp_sum : ∑ i ∈ S, p i ≤ 1) :
    ∃ i ∈ S, 1 - (∑ j ∈ S, (1 - a j)⁻¹)⁻¹ ≤ 1 - p i * (1 - a i) := by
  have hpos : ∀ j ∈ S, 0 < 1 - a j := fun j hj => sub_pos.mpr (ha j hj)
  have hW : 0 < ∑ j ∈ S, (1 - a j)⁻¹ := sum_pos (fun j hj => inv_pos.mpr (hpos j hj)) hS
  by_contra h
  push Not at h
  have hgt : ∀ i ∈ S, (1 - a i)⁻¹ * (∑ j ∈ S, (1 - a j)⁻¹)⁻¹ < p i := by
    intro i hi
    have hlt := h i hi
    have h1 : (∑ j ∈ S, (1 - a j)⁻¹)⁻¹ < p i * (1 - a i) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (hpos i hi))
    have h3 : (1 - a i)⁻¹ * (p i * (1 - a i)) = p i := by
      field_simp [(hpos i hi).ne']
    linarith
  have hsum_lt : ∑ i ∈ S, (1 - a i)⁻¹ * (∑ j ∈ S, (1 - a j)⁻¹)⁻¹ < ∑ i ∈ S, p i :=
    sum_lt_sum_of_nonempty hS hgt
  rw [← sum_mul, mul_inv_cancel₀ hW.ne'] at hsum_lt
  linarith

/-- Counterexample to the literal `φ(δ; s, λ)` impossibility threshold on the 1-variable
margin class `θ ∈ [3/8, 5/8]` (`λ = 3/8`):
(a) Inverse Lipschitz bound: any two models `θ₁ < θ₂` in `[3/8, 5/8]` admit a legal
mixture (`4/5` identity + `1/5` hard anchors) whose overlap cost is `(2/5) * (θ₂ - θ₁)`.
(b) Compatibility at `δ = 1/8`: for every mixture, two models in `[3/8, 5/8]` have
advantage difference at most `1/2`, hence overlap cost at most `1/8`.
(c) The zero-query midpoint `1/2` achieves worst-case error `1/8 < 3/16 < 1/4 = φ`. -/
theorem scalar_counterexample_inverse {θ₁ θ₂ : ℝ}
    (h1lo : 3/8 ≤ θ₁) (_h1hi : θ₁ ≤ 5/8) (_h2lo : 3/8 ≤ θ₂) (h2hi : θ₂ ≤ 5/8)
    (hlt : θ₁ < θ₂) :
    let h_anchor := -4 * (θ₁ + θ₂ - 1);
    let g₁ := (4/5 : ℝ) * (2 * θ₁ - 1) + (1/5 : ℝ) * h_anchor;
    let g₂ := (4/5 : ℝ) * (2 * θ₂ - 1) + (1/5 : ℝ) * h_anchor;
    -1 ≤ h_anchor ∧ h_anchor ≤ 1 ∧
    g₁ = -(4/5 : ℝ) * (θ₂ - θ₁) ∧
    g₂ = (4/5 : ℝ) * (θ₂ - θ₁) ∧
    (-g₁) * g₂ / ((-g₁) + g₂) = (2/5 : ℝ) * (θ₂ - θ₁) := by
  dsimp only
  have hd : 0 < θ₂ - θ₁ := sub_pos.mpr hlt
  refine ⟨by linarith, by linarith, by ring, by ring, ?_⟩
  have h1 : -((4/5 : ℝ) * (2 * θ₁ - 1) + 1/5 * (-4 * (θ₁ + θ₂ - 1))) = (4/5) * (θ₂ - θ₁) := by ring
  have h2 : (4/5 : ℝ) * (2 * θ₂ - 1) + 1/5 * (-4 * (θ₁ + θ₂ - 1)) = (4/5) * (θ₂ - θ₁) := by ring
  rw [h1, h2]
  field_simp [hd.ne']
  ring

theorem scalar_counterexample_compat {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsum : x + y ≤ 1/2) :
    x * y / (x + y) ≤ 1/8 := by
  have hxy : 0 < x + y := add_pos hx hy
  rw [overlap_defect_identity hx hy]
  have hsq : 0 ≤ (x - y) ^ 2 / (4 * (x + y)) := by positivity
  linarith

theorem scalar_counterexample_midpoint (θ : ℝ) (hlo : 3/8 ≤ θ) (hhi : θ ≤ 5/8) :
    |θ - 1/2| ≤ 1/8 := by
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 2: Exact corruption exponent `E₀(1/d, ζ)` & refutation of Shannon capacity -/

/-- Binary entropy in nats. -/
def binEnt (q : ℝ) : ℝ := -(q * Real.log q + (1 - q) * Real.log (1 - q))

/-- Binary flip channel capacity in nats. -/
def bscCap (q : ℝ) : ℝ := Real.log 2 - binEnt q

/-- Binary KL divergence `D_KL(q ‖ p)` in nats. -/
def binKL (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- Chernoff information `D(ζ) = -log(2 √(ζ(1-ζ)))`. -/
def chernoffD (ζ : ℝ) : ℝ := -Real.log (2 * Real.sqrt (ζ * (1 - ζ)))

/-- Finite-dimensional error exponent `E₀(1/d, ζ)` in nats. -/
def expE0 (d : ℕ) (ζ : ℝ) : ℝ :=
  Real.log 2 / (d : ℝ) -
    (1 + 1 / (d : ℝ)) * Real.log (ζ ^ ((d : ℝ) / ((d : ℝ) + 1)) +
      (1 - ζ) ^ ((d : ℝ) / ((d : ℝ) + 1)))

/-- Fundamental Gibbs inequality for binary KL: `binKL q p ≥ 0`, with strict inequality
when `q ≠ p`. -/
theorem binKL_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ binKL q p := by
  have h1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1))
  have h1' : -Real.log (q / p) ≤ p / q - 1 := by
    rw [← Real.log_inv, inv_div]; exact h1
  have h2' : -Real.log ((1 - q) / (1 - p)) ≤ (1 - p) / (1 - q) - 1 := by
    rw [← Real.log_inv, inv_div]; exact h2
  have hm1 := mul_le_mul_of_nonneg_left h1' hq0.le
  have hm2 := mul_le_mul_of_nonneg_left h2' (sub_pos.mpr hq1).le
  have hqne : q ≠ 0 := hq0.ne'
  have h1qne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hs1 : q * (p / q - 1) = p - q := by field_simp [hqne]
  have hs2 : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by field_simp [h1qne]; ring
  rw [hs1] at hm1
  rw [hs2] at hm2
  unfold binKL
  linarith

theorem binKL_pos_of_ne {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hne : q ≠ p) :
    0 < binKL q p := by
  have hne1 : p / q ≠ 1 := by
    intro heq
    have : p = q := by field_simp [hq0.ne'] at heq; linarith
    exact hne this.symm
  have h1 : Real.log (p / q) < p / q - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp0 hq0) hne1
  have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1))
  have h1' : -Real.log (q / p) < p / q - 1 := by
    rw [← Real.log_inv, inv_div]; exact h1
  have h2' : -Real.log ((1 - q) / (1 - p)) ≤ (1 - p) / (1 - q) - 1 := by
    rw [← Real.log_inv, inv_div]; exact h2
  have hm1 := mul_lt_mul_of_pos_left h1' hq0
  have hm2 := mul_le_mul_of_nonneg_left h2' (sub_pos.mpr hq1).le
  have hqne : q ≠ 0 := hq0.ne'
  have h1qne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hs1 : q * (p / q - 1) = p - q := by field_simp [hqne]
  have hs2 : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by field_simp [h1qne]; ring
  rw [hs1] at hm1
  rw [hs2] at hm2
  unfold binKL
  linarith

/-- Exact tilted-distribution identity: with `α = d/(d+1)` and
`q* = ζ^α / (ζ^α + (1-ζ)^α)`,
`D_KL(q ‖ ζ) + C(q)/d - E₀(1/d, ζ) = (1 + 1/d) * D_KL(q ‖ q*)`. -/
theorem expE0_variational_identity {d : ℕ} (hd : 1 ≤ d) {ζ q : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    let α : ℝ := (d : ℝ) / ((d : ℝ) + 1)
    let Z : ℝ := ζ ^ α + (1 - ζ) ^ α
    let qstar : ℝ := ζ ^ α / Z
    binKL q ζ + bscCap q / (d : ℝ) - expE0 d ζ =
      (1 + 1 / (d : ℝ)) * binKL q qstar := by
  dsimp only
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set α : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hZpos : 0 < ζ ^ α + (1 - ζ) ^ α := by positivity
  have h1qstar : 1 - ζ ^ α / (ζ ^ α + (1 - ζ) ^ α) = (1 - ζ) ^ α / (ζ ^ α + (1 - ζ) ^ α) := by
    field_simp [hZpos.ne']
    ring
  unfold binKL bscCap binEnt expE0
  rw [h1qstar]
  have hlog1 : Real.log (q / (ζ ^ α / (ζ ^ α + (1 - ζ) ^ α))) =
      Real.log q + Real.log (ζ ^ α + (1 - ζ) ^ α) - α * Real.log ζ := by
    rw [div_div_eq_mul_div, Real.log_div (mul_pos hq0 hZpos).ne' (Real.rpow_pos_of_pos hζ0 α).ne',
      Real.log_mul hq0.ne' hZpos.ne', Real.log_rpow hζ0]
  have hlog2 : Real.log ((1 - q) / ((1 - ζ) ^ α / (ζ ^ α + (1 - ζ) ^ α))) =
      Real.log (1 - q) + Real.log (ζ ^ α + (1 - ζ) ^ α) - α * Real.log (1 - ζ) := by
    rw [div_div_eq_mul_div,
      Real.log_div (mul_pos h1q hZpos).ne' (Real.rpow_pos_of_pos h1ζ α).ne',
      Real.log_mul h1q.ne' hZpos.ne', Real.log_rpow h1ζ]
  have hlog3 : Real.log (q / ζ) = Real.log q - Real.log ζ := Real.log_div hq0.ne' hζ0.ne'
  have hlog4 : Real.log ((1 - q) / (1 - ζ)) = Real.log (1 - q) - Real.log (1 - ζ) :=
    Real.log_div h1q.ne' h1ζ.ne'
  rw [hlog1, hlog2, hlog3, hlog4]
  have hα : (1 + 1 / (d : ℝ)) * α = 1 := by
    dsimp only [α]
    field_simp [hdpos.ne', hd1pos.ne']
  have hkey : (1 + 1 / (d : ℝ)) * (q * (Real.log q + Real.log (ζ ^ α + (1 - ζ) ^ α) - α * Real.log ζ) +
      (1 - q) * (Real.log (1 - q) + Real.log (ζ ^ α + (1 - ζ) ^ α) - α * Real.log (1 - ζ))) =
      (1 + 1 / (d : ℝ)) * (q * Real.log q + (1 - q) * Real.log (1 - q) + Real.log (ζ ^ α + (1 - ζ) ^ α)) -
      ((1 + 1 / (d : ℝ)) * α) * (q * Real.log ζ + (1 - q) * Real.log (1 - ζ)) := by ring
  rw [hkey, hα]
  ring

/-- **Strict refutation of the Shannon capacity factor in every dimension `d ≥ 1`**:
for every `d ≥ 1` and every `ζ ∈ (0, 1/2)`, `d * E₀(1/d, ζ) < C(ζ)`.
Hence the true corruption multiplier `log 2 / (d * E₀(1/d, ζ))` strictly exceeds
`1 / (1 - H₂(ζ)) = log 2 / C(ζ)`. -/
theorem expE0_strict_lt_shannon {d : ℕ} (hd : 1 ≤ d) {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζhalf : ζ < 1 / 2) :
    (d : ℝ) * expE0 d ζ < bscCap ζ := by
  have hζ1 : ζ < 1 := by linarith
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set α : ℝ := (d : ℝ) / ((d : ℝ) + 1)
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    dsimp only [α]
    rw [div_lt_one (by positivity)]
    linarith
  set Z : ℝ := ζ ^ α + (1 - ζ) ^ α
  have hZpos : 0 < Z := by positivity
  set qstar : ℝ := ζ ^ α / Z
  have hqs0 : 0 < qstar := div_pos (Real.rpow_pos_of_pos hζ0 α) hZpos
  have hqs1 : qstar < 1 := by
    dsimp only [qstar, Z]
    rw [div_lt_one hZpos]
    linarith [Real.rpow_pos_of_pos h1ζ α]
  have hne : ζ ≠ qstar := by
    intro heq
    have hr : ζ / (1 - ζ) = qstar / (1 - qstar) := by rw [heq]
    have h1qs : 1 - qstar = (1 - ζ) ^ α / Z := by
      dsimp only [qstar, Z]; field_simp [hZpos.ne']; ring
    rw [h1qs, show qstar / ((1 - ζ) ^ α / Z) = (ζ / (1 - ζ)) ^ α by
      dsimp only [qstar]
      rw [div_div_div_cancel_right₀ hZpos.ne', Real.div_rpow hζ0.le h1ζ.le]] at hr
    set r := ζ / (1 - ζ)
    have hr0 : 0 < r := div_pos hζ0 h1ζ
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [div_lt_one h1ζ]
      linarith
    have hlog : Real.log r = α * Real.log r := by
      calc Real.log r = Real.log (r ^ α) := by rw [← hr]
        _ = α * Real.log r := Real.log_rpow hr0 α
    have hlogneg : Real.log r < 0 := Real.log_neg hr0 hr1
    nlinarith
  have hid := expE0_variational_identity hd hζ0 hζ1 hζ0 hζ1
  have hkl0 : binKL ζ ζ = 0 := by
    unfold binKL
    rw [div_self hζ0.ne', div_self h1ζ.ne', Real.log_one]
    ring
  rw [hkl0, zero_add] at hid
  have hpos : 0 < (1 + 1 / (d : ℝ)) * binKL ζ qstar :=
    mul_pos (by positivity) (binKL_pos_of_ne hζ0 hζ1 hqs0 hqs1 hne)
  have hlt : expE0 d ζ < bscCap ζ / (d : ℝ) := by linarith
  have hmul := (lt_div_iff₀ hdpos).mp hlt
  linarith

/-- **Strict pair-contraction margin**: for every `d ≥ 1` and every `ζ ∈ (0, 1/2)`,
`E₀(1/d, ζ) < D_Chernoff(ζ) / 2`. -/
theorem expE0_lt_half_chernoff {d : ℕ} (hd : 1 ≤ d) {ζ : ℝ}
    (hζ0 : 0 < ζ) (hζhalf : ζ < 1 / 2) :
    expE0 d ζ < chernoffD ζ / 2 := by
  have hζ1 : ζ < 1 := by linarith
  have h1ζ : 0 < 1 - ζ := sub_pos.mpr hζ1
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1le : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  -- Step 1: E₀(1/d, ζ) ≤ E₀(1, ζ) via variational bound at q*₁ = √ζ / (√ζ + √(1-ζ))
  set q1 : ℝ := Real.sqrt ζ / (Real.sqrt ζ + Real.sqrt (1 - ζ))
  have hsqZ : 0 < Real.sqrt ζ + Real.sqrt (1 - ζ) := by positivity
  have hq1_0 : 0 < q1 := div_pos (Real.sqrt_pos.mpr hζ0) hsqZ
  have hq1_1 : q1 < 1 := by
    dsimp only [q1]
    rw [div_lt_one hsqZ]
    linarith [Real.sqrt_pos.mpr h1ζ]
  have hC_nonneg : 0 ≤ bscCap q1 := by
    have hkl := binKL_nonneg hq1_0 hq1_1 (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    have heq : binKL q1 (1/2) = bscCap q1 := by
      unfold binKL bscCap binEnt
      rw [show q1 / (1/2 : ℝ) = q1 * 2 by ring,
          show (1 - q1) / (1 - 1/2 : ℝ) = (1 - q1) * 2 by ring,
          Real.log_mul hq1_0.ne' (by norm_num),
          Real.log_mul (sub_pos.mpr hq1_1).ne' (by norm_num)]
      ring
    linarith
  have hvar_d := expE0_variational_identity hd hζ0 hζ1 hq1_0 hq1_1
  have hvar_1 := expE0_variational_identity (le_refl 1) hζ0 hζ1 hq1_0 hq1_1
  have hαd : 0 ≤ (1 + 1 / (d : ℝ)) * binKL q1 (ζ ^ ((d : ℝ) / ((d : ℝ) + 1)) /
      (ζ ^ ((d : ℝ) / ((d : ℝ) + 1)) + (1 - ζ) ^ ((d : ℝ) / ((d : ℝ) + 1)))) := by
    apply mul_nonneg (by positivity)
    apply binKL_nonneg hq1_0 hq1_1
    · positivity
    · rw [div_lt_one (by positivity)]; linarith [Real.rpow_pos_of_pos h1ζ ((d : ℝ) / ((d : ℝ) + 1))]
  have hq1_eq : ζ ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1)) /
      (ζ ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1)) + (1 - ζ) ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1))) = q1 := by
    have hhalf : ((1 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) + 1) = (1 : ℝ) / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hkl1_zero : binKL q1 (ζ ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1)) /
      (ζ ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1)) + (1 - ζ) ^ ((1 : ℕ) / (((1 : ℕ) : ℝ) + 1)))) = 0 := by
    rw [hq1_eq]
    unfold binKL
    rw [div_self hq1_0.ne', div_self (sub_pos.mpr hq1_1).ne', Real.log_one]
    ring
  have hE1_eq : expE0 1 ζ = binKL q1 ζ + bscCap q1 := by
    dsimp only at hvar_1
    rw [hkl1_zero, mul_zero] at hvar_1
    simp only [Nat.cast_one, div_one] at hvar_1
    linarith
  have hEd_le_E1 : expE0 d ζ ≤ expE0 1 ζ := by
    dsimp only at hvar_d
    have hdiv : bscCap q1 / (d : ℝ) ≤ bscCap q1 := div_le_self hC_nonneg h1le
    linarith
  -- Step 2: E₀(1, ζ) < D_Chernoff(ζ) / 2 by strict AM-GM: (√ζ + √(1-ζ))^2 = 1 + 2√(ζ(1-ζ)) > 2√(2√(ζ(1-ζ)))
  have hE1_lt : expE0 1 ζ < chernoffD ζ / 2 := by
    unfold expE0 chernoffD
    simp only [Nat.cast_one, div_one]
    have hhalf : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    set x := 2 * Real.sqrt (ζ * (1 - ζ))
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := by
      dsimp only [x]
      have hsq : (2 * Real.sqrt (ζ * (1 - ζ))) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (ζ * (1 - ζ))]
    have hsq_sum : (Real.sqrt ζ + Real.sqrt (1 - ζ)) ^ 2 = 1 + x := by
      rw [add_sq, Real.sq_sqrt hζ0.le, Real.sq_sqrt h1ζ.le, mul_assoc, ← Real.sqrt_mul hζ0.le]
      dsimp only [x]; ring
    have hamgm : 2 * Real.sqrt x < 1 + x := by
      have hne : Real.sqrt x ≠ 1 := by
        intro heq
        have : x = 1 := by nlinarith [Real.sq_sqrt hx0.le]
        linarith
      have hpos_sq : 0 < (1 - Real.sqrt x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      nlinarith [Real.sq_sqrt hx0.le]
    have hlog_lt : Real.log (2 * Real.sqrt x) < Real.log (1 + x) :=
      Real.log_lt_log (by positivity) hamgm
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx0).ne',
        Real.log_sqrt hx0.le, ← hsq_sum, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    linarith
  exact lt_of_le_of_lt hEd_le_E1 hE1_lt

/-! ## Section 3: Multi-observation online projection, Helly decoding & KL coupling -/

/-- Exact multi-observation drift inequality: if a policy vector `p` has summed slice regret
at most `R / 2` against signed gaps `-(s w - t w)`, then
`∑ w, (s w - t w) * (2 * p w - 1) ≤ -(∑ w, |s w - t w| - R)`. -/
theorem multi_obs_drift {ι : Type*} (S : Finset ι) (s t p : ι → ℝ) (R : ℝ)
    (hreg : ∑ w ∈ S, (max (-(s w - t w)) 0 + p w * (s w - t w)) ≤ R / 2) :
    ∑ w ∈ S, (s w - t w) * (2 * p w - 1) ≤ -(∑ w ∈ S, |s w - t w| - R) := by
  have hid : ∑ w ∈ S, (max (-(s w - t w)) 0 + p w * (s w - t w)) =
      (∑ w ∈ S, |s w - t w| + ∑ w ∈ S, (s w - t w) * (2 * p w - 1)) / 2 := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [slice_regret_identity (s w - t w) (p w)]
    ring
  linarith

/-- Box projection onto `[-B, B]` is 1-Lipschitz (non-expansive). -/
def boxProj (B x : ℝ) : ℝ := max (-B) (min B x)

theorem boxProj_nonexpansive {B : ℝ} (hB : 0 ≤ B) {x t : ℝ} (htlo : -B ≤ t) (hthi : t ≤ B) :
    |boxProj B x - t| ≤ |x - t| := by
  unfold boxProj
  rw [abs_le]
  constructor
  · by_cases h1 : x ≤ -B
    · have : min B x = x := min_eq_right (by linarith)
      rw [this, max_eq_left h1, abs_of_nonpos (by linarith : x - t ≤ 0)]
      linarith
    · push Not at h1
      by_cases h2 : x ≤ B
      · rw [min_eq_right h2, max_eq_right h1.le]
        linarith [neg_abs_le (x - t)]
      · push Not at h2
        rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - t)]
        linarith
  · by_cases h1 : x ≤ -B
    · have : min B x = x := min_eq_right (by linarith)
      rw [this, max_eq_left h1, abs_of_nonpos (by linarith : x - t ≤ 0)]
      linarith
    · push Not at h1
      by_cases h2 : x ≤ B
      · rw [min_eq_right h2, max_eq_right h1.le]
        exact le_abs_self (x - t)
      · push Not at h2
        rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - t)]
        linarith

/-- One-step squared Euclidean expansion for projected updates on `[-B, B]^S`. -/
theorem projected_step_sq {ι : Type*} (S : Finset ι) {B η : ℝ} (hB : 0 ≤ B)
    (s t Y : ι → ℝ) (ht : ∀ w ∈ S, -B ≤ t w ∧ t w ≤ B) :
    ∑ w ∈ S, (boxProj B (s w + η * Y w) - t w) ^ 2 ≤
      ∑ w ∈ S, (s w - t w) ^ 2 +
      2 * η * ∑ w ∈ S, (s w - t w) * Y w +
      η ^ 2 * ∑ w ∈ S, (Y w) ^ 2 := by
  have hterm : ∀ w ∈ S, (boxProj B (s w + η * Y w) - t w) ^ 2 ≤
      (s w - t w) ^ 2 + 2 * η * ((s w - t w) * Y w) + η ^ 2 * (Y w) ^ 2 := by
    intro w hw
    have hne := boxProj_nonexpansive hB (ht w hw).1 (ht w hw).2 (x := s w + η * Y w)
    have hsq : (boxProj B (s w + η * Y w) - t w) ^ 2 ≤ (s w + η * Y w - t w) ^ 2 := by
      nlinarith [sq_abs (boxProj B (s w + η * Y w) - t w), sq_abs (s w + η * Y w - t w),
                 abs_nonneg (boxProj B (s w + η * Y w) - t w), abs_nonneg (s w + η * Y w - t w)]
    linarith [show (s w + η * Y w - t w) ^ 2 =
      (s w - t w) ^ 2 + 2 * η * ((s w - t w) * Y w) + η ^ 2 * (Y w) ^ 2 by ring]
  calc ∑ w ∈ S, (boxProj B (s w + η * Y w) - t w) ^ 2
      ≤ ∑ w ∈ S, ((s w - t w) ^ 2 + 2 * η * ((s w - t w) * Y w) + η ^ 2 * (Y w) ^ 2) :=
        sum_le_sum hterm
    _ = ∑ w ∈ S, (s w - t w) ^ 2 + 2 * η * ∑ w ∈ S, (s w - t w) * Y w +
        η ^ 2 * ∑ w ∈ S, (Y w) ^ 2 := by
        simp only [sum_add_distrib, mul_sum]

/-- Pathwise telescoping inequality for `L` steps of projected updates with
mean-drift inequality and martingale residual `M_l`: gives the exact bound on
`∑ w, |bar_s w - t w| - R` for the ergodic average `bar_s`. -/
theorem online_projection_telescoping {ι : Type*} (S : Finset ι) {B η b R : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) (hb : 0 < b) {L : ℕ} (hL : 1 ≤ L)
    (s Y Ymean : ℕ → ι → ℝ) (t : ι → ℝ)
    (ht : ∀ w ∈ S, -B ≤ t w ∧ t w ≤ B)
    (hstep : ∀ l < L, ∀ w ∈ S, s (l + 1) w = boxProj B (s l w + η * Y l w))
    (hY : ∀ l < L, ∀ w ∈ S, (Y l w) ^ 2 ≤ 1)
    (hdrift : ∀ l < L, ∑ w ∈ S, (s l w - t w) * Ymean l w ≤ -b * (∑ w ∈ S, |s l w - t w| - R)) :
    let bar_s : ι → ℝ := fun w => (∑ l ∈ range L, s l w) / (L : ℝ)
    let M : ℕ → ℝ := fun l => ∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w)
    ∑ w ∈ S, |bar_s w - t w| - R ≤
      (∑ w ∈ S, (s 0 w - t w) ^ 2) / (2 * η * b * (L : ℝ)) +
      η * (S.card : ℝ) / (2 * b) +
      (∑ l ∈ range L, M l) / (b * (L : ℝ)) := by
  dsimp only
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Per-step inequality
  have hper : ∀ l ∈ range L,
      2 * η * b * (∑ w ∈ S, |s l w - t w| - R) ≤
      (∑ w ∈ S, (s l w - t w) ^ 2) - (∑ w ∈ S, (s (l + 1) w - t w) ^ 2) +
      2 * η * (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w)) +
      η ^ 2 * (S.card : ℝ) := by
    intro l hl
    have hl' : l < L := mem_range.mp hl
    have hps := projected_step_sq S hB (η := η) (s l) t (Y l) ht
    have heq_next : ∑ w ∈ S, (s (l + 1) w - t w) ^ 2 =
        ∑ w ∈ S, (boxProj B (s l w + η * Y l w) - t w) ^ 2 :=
      sum_congr rfl fun w hw => by rw [hstep l hl' w hw]
    have hYsum : ∑ w ∈ S, (Y l w) ^ 2 ≤ (S.card : ℝ) := by
      calc ∑ w ∈ S, (Y l w) ^ 2 ≤ ∑ _w ∈ S, (1 : ℝ) := sum_le_sum fun w hw => hY l hl' w hw
        _ = (S.card : ℝ) := by simp
    have hsplit : ∑ w ∈ S, (s l w - t w) * Y l w =
        ∑ w ∈ S, (s l w - t w) * Ymean l w +
        ∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun w _ => by ring
    have hd := hdrift l hl'
    nlinarith
  have hsum := sum_le_sum hper
  have htel_aux : ∀ (f : ℕ → ℝ) (n : ℕ), ∑ l ∈ range n, (f l - f (l + 1)) = f 0 - f n := by
    intro f n
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  have htel : ∑ l ∈ range L, ((∑ w ∈ S, (s l w - t w) ^ 2) - (∑ w ∈ S, (s (l + 1) w - t w) ^ 2)) =
      (∑ w ∈ S, (s 0 w - t w) ^ 2) - (∑ w ∈ S, (s L w - t w) ^ 2) :=
    htel_aux (fun l => ∑ w ∈ S, (s l w - t w) ^ 2) L
  have hsum_simp :
      2 * η * b * ∑ l ∈ range L, (∑ w ∈ S, |s l w - t w| - R) ≤
      (∑ w ∈ S, (s 0 w - t w) ^ 2) +
      2 * η * ∑ l ∈ range L, (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w)) +
      (L : ℝ) * (η ^ 2 * (S.card : ℝ)) := by
    have hnn : 0 ≤ ∑ w ∈ S, (s L w - t w) ^ 2 := sum_nonneg fun w _ => sq_nonneg _
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
    linarith [htel]
  -- Triangle inequality for ergodic average bar_s
  have havg : ∑ w ∈ S, |(∑ l ∈ range L, s l w) / (L : ℝ) - t w| - R ≤
      (∑ l ∈ range L, (∑ w ∈ S, |s l w - t w| - R)) / (L : ℝ) := by
    have hcoord : ∀ w ∈ S, |(∑ l ∈ range L, s l w) / (L : ℝ) - t w| ≤
        (∑ l ∈ range L, |s l w - t w|) / (L : ℝ) := by
      intro w _
      have heq : (∑ l ∈ range L, s l w) / (L : ℝ) - t w =
          (∑ l ∈ range L, (s l w - t w)) / (L : ℝ) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
            mul_div_cancel_left₀ _ hLpos.ne']
      rw [heq, abs_div, abs_of_pos hLpos]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hLpos.le
    calc ∑ w ∈ S, |(∑ l ∈ range L, s l w) / (L : ℝ) - t w| - R
        ≤ ∑ w ∈ S, (∑ l ∈ range L, |s l w - t w|) / (L : ℝ) - R := by
          linarith [sum_le_sum hcoord]
      _ = (∑ l ∈ range L, ∑ w ∈ S, |s l w - t w|) / (L : ℝ) - R := by
          rw [← sum_div, sum_comm]
      _ = (∑ l ∈ range L, (∑ w ∈ S, |s l w - t w| - R)) / (L : ℝ) := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
              mul_div_cancel_left₀ _ hLpos.ne']
  have hden : 0 < 2 * η * b * (L : ℝ) := by positivity
  have hdiv : (∑ l ∈ range L, (∑ w ∈ S, |s l w - t w| - R)) / (L : ℝ) ≤
      (∑ w ∈ S, (s 0 w - t w) ^ 2) / (2 * η * b * (L : ℝ)) +
      η * (S.card : ℝ) / (2 * b) +
      (∑ l ∈ range L, (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w))) / (b * (L : ℝ)) := by
    rw [div_le_iff₀ hLpos]
    have hmul : (2 * η * b) * ((∑ l ∈ range L, (∑ w ∈ S, |s l w - t w| - R))) ≤
        (2 * η * b) * (((∑ w ∈ S, (s 0 w - t w) ^ 2) / (2 * η * b * (L : ℝ)) +
          η * (S.card : ℝ) / (2 * b) +
          (∑ l ∈ range L, (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w))) / (b * (L : ℝ))) * (L : ℝ)) := by
      have hrhs : (2 * η * b) * (((∑ w ∈ S, (s 0 w - t w) ^ 2) / (2 * η * b * (L : ℝ)) +
          η * (S.card : ℝ) / (2 * b) +
          (∑ l ∈ range L, (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w))) / (b * (L : ℝ))) * (L : ℝ)) =
          (∑ w ∈ S, (s 0 w - t w) ^ 2) +
          (L : ℝ) * (η ^ 2 * (S.card : ℝ)) +
          2 * η * ∑ l ∈ range L, (∑ w ∈ S, (s l w - t w) * (Y l w - Ymean l w)) := by
        field_simp [hη.ne', hb.ne', hLpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity)
  exact havg.trans hdiv

/-- 1D Helly intersection theorem for pairwise-intersecting intervals: if a nonempty
bounded family of intervals `[a i - r i, a i + r i]` satisfies `|a i - a j| ≤ r i + r j`
for all `i, j`, then there exists a single point `xhat` with `|xhat - a i| ≤ r i` for all `i`. -/
theorem helly_interval_decoding {ι : Type*} [Nonempty ι] (a r : ι → ℝ)
    (hpair : ∀ i j : ι, |a i - a j| ≤ r i + r j) :
    ∃ xhat : ℝ, ∀ i : ι, |xhat - a i| ≤ r i := by
  have hle : ∀ i j : ι, a i - r i ≤ a j + r j := by
    intro i j
    have h := (abs_le.mp (hpair i j)).2
    linarith
  have hbdd_above : BddAbove (Set.range (fun i => a i - r i)) := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact ⟨a j₀ + r j₀, by rintro _ ⟨i, rfl⟩; exact hle i j₀⟩
  let xhat := sSup (Set.range (fun i => a i - r i))
  refine ⟨xhat, fun i => ?_⟩
  rw [abs_le]
  constructor
  · have h1 : a i - r i ≤ xhat := le_csSup hbdd_above ⟨i, rfl⟩
    linarith
  · have h2 : xhat ≤ a i + r i := csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hle j i)
    linarith

/-- Bernoulli KL upper bound via chi-squared divergence:
for any `u, v ∈ (0, 1)`, `binKL u v ≤ (u - v)^2 / (v * (1 - v))`. -/
theorem binKL_le_chisq {u v : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 < v) (hv1 : v < 1) :
    binKL u v ≤ (u - v) ^ 2 / (v * (1 - v)) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have h1 : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  have h2 : Real.log ((1 - u) / (1 - v)) ≤ (1 - u) / (1 - v) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1u h1v)
  have hm1 := mul_le_mul_of_nonneg_left h1 hu0.le
  have hm2 := mul_le_mul_of_nonneg_left h2 h1u.le
  have hsum : u * (u / v - 1) + (1 - u) * ((1 - u) / (1 - v) - 1) =
      (u - v) ^ 2 / (v * (1 - v)) := by
    field_simp [hv0.ne', h1v.ne']
    ring
  unfold binKL
  linarith

/-- Corrupted Bernoulli KL coupling bound: for any `ζ ∈ (0, 1/2)`, `p₁, p₂ ∈ [0, 1]` with
`|p₁ - p₂| ≤ h`, and `b = 1 - 2*ζ`, the corrupted means `u = ζ + b*p₁`, `v = ζ + b*p₂`
satisfy `binKL u v ≤ (b * h)^2 / (ζ * (1 - ζ))`. -/
theorem corrupted_kl_coupling {ζ p₁ p₂ h : ℝ}
    (hζ0 : 0 < ζ) (hζhalf : ζ < 1/2)
    (hp10 : 0 ≤ p₁) (hp11 : p₁ ≤ 1) (hp20 : 0 ≤ p₂) (hp21 : p₂ ≤ 1)
    (hdiff : |p₁ - p₂| ≤ h) :
    let b := 1 - 2 * ζ
    binKL (ζ + b * p₁) (ζ + b * p₂) ≤ (b * h) ^ 2 / (ζ * (1 - ζ)) := by
  dsimp only
  set b := 1 - 2 * ζ
  have hb : 0 < b := by dsimp only [b]; linarith
  have hu0 : 0 < ζ + b * p₁ := by nlinarith
  have hu1 : ζ + b * p₁ < 1 := by dsimp only [b]; nlinarith
  have hv0 : 0 < ζ + b * p₂ := by nlinarith
  have hv1 : ζ + b * p₂ < 1 := by dsimp only [b]; nlinarith
  have hkl := binKL_le_chisq hu0 hu1 hv0 hv1
  have hmin : ζ * (1 - ζ) ≤ (ζ + b * p₂) * (1 - (ζ + b * p₂)) := by
    have hlo : ζ ≤ ζ + b * p₂ := by nlinarith
    have hhi : ζ + b * p₂ ≤ 1 - ζ := by dsimp only [b]; nlinarith
    nlinarith
  have hnum : ((ζ + b * p₁) - (ζ + b * p₂)) ^ 2 ≤ (b * h) ^ 2 := by
    have heq : (ζ + b * p₁) - (ζ + b * p₂) = b * (p₁ - p₂) := by ring
    rw [heq, mul_pow, mul_pow]
    have hsq : (p₁ - p₂) ^ 2 ≤ h ^ 2 := by
      have hh : 0 ≤ h := le_trans (abs_nonneg _) hdiff
      nlinarith [sq_abs (p₁ - p₂), abs_nonneg (p₁ - p₂)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg b)
  calc binKL (ζ + b * p₁) (ζ + b * p₂)
      ≤ ((ζ + b * p₁) - (ζ + b * p₂)) ^ 2 / ((ζ + b * p₂) * (1 - (ζ + b * p₂))) := hkl
    _ ≤ (b * h) ^ 2 / ((ζ + b * p₂) * (1 - (ζ + b * p₂))) :=
        div_le_div_of_nonneg_right hnum (mul_pos hv0 (sub_pos.mpr hv1)).le
    _ ≤ (b * h) ^ 2 / (ζ * (1 - ζ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hζ0 (by linarith)) hmin

/-- Interior uncorrupted (`ζ = 0`) KL coupling bound: for `p₁, p₂ ∈ [1/8, 7/8]` with
`|p₁ - p₂| ≤ h`, `binKL p₁ p₂ ≤ (64 / 7) * h^2`. -/
theorem interior_kl_coupling {p₁ p₂ h : ℝ}
    (hp10 : 1/8 ≤ p₁) (hp11 : p₁ ≤ 7/8) (hp20 : 1/8 ≤ p₂) (hp21 : p₂ ≤ 7/8)
    (hdiff : |p₁ - p₂| ≤ h) :
    binKL p₁ p₂ ≤ (64 / 7 : ℝ) * h ^ 2 := by
  have hkl := binKL_le_chisq (u := p₁) (v := p₂) (by linarith) (by linarith) (by linarith) (by linarith)
  have hmin : (7 / 64 : ℝ) ≤ p₂ * (1 - p₂) := by nlinarith
  have hsq : (p₁ - p₂) ^ 2 ≤ h ^ 2 := by
    have hh : 0 ≤ h := le_trans (abs_nonneg _) hdiff
    nlinarith [sq_abs (p₁ - p₂), abs_nonneg (p₁ - p₂)]
  calc binKL p₁ p₂
      ≤ (p₁ - p₂) ^ 2 / (p₂ * (1 - p₂)) := hkl
    _ ≤ h ^ 2 / (p₂ * (1 - p₂)) := div_le_div_of_nonneg_right hsq (by linarith)
    _ ≤ h ^ 2 / (7 / 64 : ℝ) := div_le_div_of_nonneg_left (sq_nonneg h) (by norm_num) hmin
    _ = (64 / 7 : ℝ) * h ^ 2 := by ring

/-- Exact slice-isolated hard-profile shift identity: mixing a task with weight `τ_w ≥ 0`
on model-independent slice-isolated hard anchors `a_w` (`a_w` nonzero only on slice `w`)
shifts slice `w`'s gap from `d_w` to `(d_w + τ_w * a_w) / (1 + ∑ τ)` while scaling every
inter-model difference `d'_w - d_w` by the exact factor `1 / (1 + ∑ τ)`. -/
theorem slice_isolated_shift {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (d d' τ a : ι → ℝ) (hτ : ∀ w ∈ S, 0 ≤ τ w) (w : ι) :
    let T := ∑ u ∈ S, τ u
    let s1 := (d w + τ w * a w) / (1 + T)
    let s2 := (d' w + τ w * a w) / (1 + T)
    0 < 1 + T ∧ s2 - s1 = (d' w - d w) / (1 + T) := by
  dsimp only
  have hT : 0 ≤ ∑ u ∈ S, τ u := sum_nonneg hτ
  have hpos : 0 < 1 + ∑ u ∈ S, τ u := by linarith
  refine ⟨hpos, ?_⟩
  field_simp [hpos.ne']
  ring

/-- Geometric-mean overlap bound on an affine coordinate `p₁ = b * s^2 < b = p₂`:
any affine gap bounded below by `-1` at `p = 0` with values `-x, y` at `p₁, p₂`
satisfies `x * y / (x + y) ≤ (1 - s) / (1 + s)`, with exact inversion
`(1 - s)/(1 + s) ≤ δ ↔ (b - b * s^2)/2 ≤ 2 * b * δ / (1 + δ)^2`. -/
theorem geom_mean_overlap_bound {s b x y a c : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hy : 0 < y)
    (h0 : -1 ≤ c) (hl : a * (b * s ^ 2) + c = -x) (hr : a * b + c = y) :
    x * y / (x + y) ≤ (1 - s) / (1 + s) := by
  have he : x + s ^ 2 * y ≤ 1 - s ^ 2 := by
    linarith only [hl, congrArg (s ^ 2 * ·) hr,
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 - s ^ 2 by nlinarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + s by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (add_pos hx hy).le, sq_nonneg (x - s * y)]

theorem geom_mean_floor_inversion {s b δ : ℝ}
    (hd : 0 ≤ δ) (hs : 0 < s) (hu : δ < 1) (hb : 0 < b) :
    (1 - s) / (1 + s) ≤ δ ↔ (b - b * s ^ 2) / 2 ≤ 2 * b * δ / (1 + δ) ^ 2 := by
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hp : 0 < b * (1 - δ + s * (1 + δ)) := mul_pos hb (add_pos (sub_pos.mpr hu) (by positivity))
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · intro h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]

/-- In the two-root example the coordinates rotate into an additive loss. -/
theorem diagonal_loss (u v : ℝ) : max |u + v| |u - v| = |u| + |v| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- The hidden sign costs `r` on every transcript, including non-overlap. -/
theorem hidden_sign_floor (u v r : ℝ) :
    r + |v| ≤ (max |(u - r) + v| |(u - r) - v| +
                max |(u + r) + v| |(u + r) - v|) / 2 := by
  rw [diagonal_loss, diagonal_loss]
  linarith [neg_le_abs (u - r), le_abs_self (u + r)]

#print axioms diagonal_loss
#print axioms hidden_sign_floor
#print axioms slice_regret_identity
#print axioms overlap_defect_identity
#print axioms dual_slice_le_overlap
#print axioms graph_minimax_attain
#print axioms graph_minimax_converse
#print axioms scalar_counterexample_inverse
#print axioms scalar_counterexample_compat
#print axioms scalar_counterexample_midpoint
#print axioms expE0_variational_identity
#print axioms expE0_strict_lt_shannon
#print axioms expE0_lt_half_chernoff
#print axioms multi_obs_drift
#print axioms boxProj_nonexpansive
#print axioms projected_step_sq
#print axioms online_projection_telescoping
#print axioms helly_interval_decoding
#print axioms binKL_le_chisq
#print axioms corrupted_kl_coupling
#print axioms interior_kl_coupling
#print axioms slice_isolated_shift
#print axioms geom_mean_overlap_bound
#print axioms geom_mean_floor_inversion

end CausalTomography

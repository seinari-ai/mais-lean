import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# MAIS-O84 (Problem 5.7): Machine-Checked Core Theorems

This file formalizes the core algebraic, geometric, and probabilistic theorems for
MAIS-O84 (Problem 5.7, both the linear crossover asymptotics and the two-layer
permanent non-reversal floor):

## Part I: Linear Two-Term Crossover Asymptotics (all `L ≥ 4`)
1. `rare_sums_exact`: Exact closed forms of the sums over negative rare states
   `R = {(p, c) : 1 ≤ c < p ≤ L}`:
   `S_0 = L(L-1)/2`, `S_1 = (L-1)L(L+1)/3`, `S_2 = (L-1)L(L+1)/6`.
2. `endpoint_orthogonality`: Every endpoint `x_p = (1, p, L)` is orthogonal to
   `n_⊥ = (L, 0, -1)`, so the zero-diversity discrete GD invariant `w_{k,2} = L * w_{k,0}`
   holds identically at every step `k ≥ 0` (`phase1_gd_invariant`).
3. `projected_velocities_exact`: Exact orthogonality `v^(0) · X_0 = 0`, `v^(E) · E = 0`,
   the probe-projection identity `ξ* · (-S) = v^(E) · x*`, and exact signs for all `L ≥ 4`:
   `v^(E)_0 < 0`, `v^(E)_1 < 0`, `v^(E)_2 > 0`, `v^(E) · x* < 0`, `c_lin(L) > 0`, `c_2(L) > 0`.
4. `rare_margins_positive_at_crossing`: For **every** integer `L ≥ 4` and **every**
   rare state `(p, c)` with `0 ≤ p ≤ L`, `1 ≤ c ≤ L - 1`, the limiting Phase-2b vector
   `z(τ*) = z_0 + τ* v^(E)` has strictly positive margin `z(τ*) · (1, p, c) > 0`.

## Part II: Two-Layer Permanent Non-Reversal Floor (all `L ≥ 4, m ≥ 1, σ > 0, η > 0, ε ∈ (0,1]`)
5. `dead_gate_box_frozen_and_positive`: For every neuron `(a, u_0, u_1, u_2)` in the
   product box `D(L, σ) = (0, ∞) × (σ/2, σ) × (-σ/(2 p*), 0) × (-∞, -σ)` (where
   `p* = (L + 1) / 2 = ⌈L/2⌉`), every training input `(1, p, c)` (`0 ≤ p ≤ L, 1 ≤ c ≤ L`)
   has strictly negative preactivation `u · (1, p, c) < 0` (so ReLU activation and
   backprop derivative both vanish identically, leaving the neuron permanently frozen
   under discrete GD for every `η > 0` and every `ε ∈ (0, 1]`), while at the probe
   `s* = (p*, 0)`, `a * max 0 (u · (1, p*, 0)) > 0`.
6. `dead_gate_gaussian_pos`: Under the independent Gaussian initialization
   `μ = Measure.pi (fun _ : Fin m × Fin 4 => gaussianReal 0 (σ^2).toNNReal)`, the
   dead-gate event `∀ j, θ_j ∈ D(L, σ)` has strictly positive probability
   `μ.real {θ | ∀ j, inDeadBox L σ (θ j)} > 0` for every `L ≥ 4, m ≥ 1, σ > 0`.
-/

noncomputable section
open scoped BigOperators NNReal
open Real Finset MeasureTheory ProbabilityTheory

namespace MAISO84

/-- Mid-line probe position `p* = ⌈L/2⌉ = (L + 1) / 2`. -/
def pStar (L : ℕ) : ℕ := (L + 1) / 2

lemma pStar_bounds {L : ℕ} :
    (L : ℝ) / 2 ≤ (pStar L : ℝ) ∧ (pStar L : ℝ) ≤ ((L : ℝ) + 1) / 2 := by
  unfold pStar
  have h1 : L ≤ 2 * ((L + 1) / 2) := by omega
  have h2 : 2 * ((L + 1) / 2) ≤ L + 1 := by omega
  constructor
  · have : (L : ℝ) ≤ 2 * (((L + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  · have : 2 * (((L + 1) / 2 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast h2
    linarith

lemma pStar_pos {L : ℕ} (hL : 4 ≤ L) : 0 < (pStar L : ℝ) := by
  have := (@pStar_bounds L).1
  have : (4 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

/-! ### Part I: Linear Two-Term Crossover Asymptotics -/

/-- Sum of `1`, `p`, and `c` over negative rare states `R = {(p, c) : 1 ≤ c < p ≤ L}`. -/
def sumR0 (L : ℕ) : ℝ := ∑ p ∈ range (L + 1), ∑ _c ∈ Ico 1 p, (1 : ℝ)
def sumR1 (L : ℕ) : ℝ := ∑ p ∈ range (L + 1), ∑ _c ∈ Ico 1 p, (p : ℝ)
def sumR2 (L : ℕ) : ℝ := ∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ)

/-- Theorem 1: Exact closed forms `S_0 = L(L-1)/2`, `S_1 = (L-1)L(L+1)/3`, `S_2 = (L-1)L(L+1)/6`. -/
theorem rare_sums_exact (L : ℕ) :
    sumR0 L = (L : ℝ) * ((L : ℝ) - 1) / 2 ∧
    sumR1 L = ((L : ℝ) - 1) * (L : ℝ) * ((L : ℝ) + 1) / 3 ∧
    sumR2 L = ((L : ℝ) - 1) * (L : ℝ) * ((L : ℝ) + 1) / 6 := by
  induction L with
  | zero =>
    simp [sumR0, sumR1, sumR2]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hn_ico : ∀ f : ℕ → ℝ, ∑ c ∈ Ico 1 (n + 1), f c = ∑ c ∈ range n, f (c + 1) := by
      intro f
      have : Ico 1 (n + 1) = (range n).image (· + 1) := by
        ext x
        simp only [mem_Ico, mem_image, mem_range]
        constructor
        · intro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [this, sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    have hsum_range : ∑ c ∈ range n, ((c + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      clear h0 h1 h2 hn_ico
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [sum_range_succ, ihm]
        push_cast
        ring
    refine ⟨?_, ?_, ?_⟩
    · unfold sumR0 at h0 ⊢
      rw [sum_range_succ, h0, hn_ico]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · unfold sumR1 at h1 ⊢
      rw [sum_range_succ, h1, hn_ico]
      simp only [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    · unfold sumR2 at h2 ⊢
      rw [sum_range_succ, h2, hn_ico, hsum_range]
      push_cast
      ring

/-- Theorem 2a: Every endpoint `x_p = (1, p, L)` is orthogonal to `n_⊥ = (L, 0, -1)`. -/
theorem endpoint_orthogonality (L p : ℝ) :
    1 * L + p * 0 + L * (-1) = 0 := by ring

/-- One step of zero-diversity discrete GD on `L_0` from `(w0, w1, w2)`. -/
def gdStep0 (L : ℕ) (η : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (w0, w1, w2) := w
  let q := fun p : ℕ => 1 / (1 + Real.exp (w0 + (p : ℝ) * w1 + (L : ℝ) * w2))
  (w0 + (η / (L : ℝ)) * ∑ p ∈ range L, q p,
   w1 + (η / (L : ℝ)) * ∑ p ∈ range L, (p : ℝ) * q p,
   w2 + (η / (L : ℝ)) * ∑ p ∈ range L, (L : ℝ) * q p)

/-- Theorem 2b: Exact discrete Phase-1 invariant `w_{k,2} = L * w_{k,0}` for every `k ≥ 0`. -/
theorem phase1_gd_invariant (L : ℕ) (η : ℝ) (k : ℕ) :
    let w := (gdStep0 L η)^[k] (0, 0, 0)
    w.2.2 = (L : ℝ) * w.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set w := (gdStep0 L η)^[k] (0, 0, 0)
    rcases w with ⟨w0, w1, w2⟩
    dsimp only at ih ⊢
    unfold gdStep0
    dsimp only
    rw [← Finset.mul_sum, ih]
    ring

/-- Phase-2b projected velocity vector `v^(E) = λ_E E - S` in `ℝ^3`. -/
def vE0 (L : ℝ) : ℝ := -(L * (L - 1) * (3 * L ^ 2 - 7 * L + 5)) / (12 * (L ^ 2 - L + 1))
def vE1 (L : ℝ) : ℝ := -(L * (L - 1) * (L ^ 3 + 2 * L ^ 2 + 5)) / (12 * (L ^ 2 - L + 1))
def vE2 (L : ℝ) : ℝ := (L * (L - 1) * (L ^ 3 + L ^ 2 + L - 2)) / (12 * (L ^ 2 - L + 1))

/-- Phase-2a projected velocity vector `v^(0) = λ_0 X_0 - S` in `ℝ^3`. -/
def v0_0 (L : ℝ) : ℝ := -(L ^ 2 * (L - 1) * (2 * L - 1)) / (6 * (1 + L ^ 2))
def v0_1 (L : ℝ) : ℝ := -((L - 1) * L * (L + 1)) / 3
def v0_2 (L : ℝ) : ℝ := (L * (L - 1) * (2 * L - 1)) / (6 * (1 + L ^ 2))

/-- Leading rational constant `c_lin(L)` of `η ε k*(ε) / log(1/ε)`. -/
def cLin (L : ℕ) : ℝ :=
  let l := (L : ℝ)
  let ps := (pStar L : ℝ)
  (12 * l * (l ^ 2 - l + 1)) /
    ((l - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)))

/-- Second-order rational constant `c_2(L)` of `log log(1/ε)`. -/
def c2 (L : ℕ) : ℝ :=
  let l := (L : ℝ)
  (3 * l) / (l ^ 2 - 1) - (l * (2 * l - 1)) / (2 * (l + 1)) * cLin L

/-- Theorem 3: Exact orthogonality, probe-projection identity, and strict signs for all `L ≥ 4`. -/
theorem projected_velocities_exact (L : ℕ) (hL : 4 ≤ L) :
    let l := (L : ℝ)
    let ps := (pStar L : ℝ)
    let S0 := l * (l - 1) / 2
    let S1 := (l - 1) * l * (l + 1) / 3
    let S2 := (l - 1) * l * (l + 1) / 6
    let E2 := 1 + (l - 1) ^ 2 + l ^ 2
    let ES := 1 * S0 + (l - 1) * S1 + l * S2
    let lamE := ES / E2
    -- Exact formula match for `v^(E) = λ_E E - S`
    (vE0 l = lamE * 1 - S0 ∧ vE1 l = lamE * (l - 1) - S1 ∧ vE2 l = lamE * l - S2) ∧
    -- Orthogonality `v^(E) · E = 0` and `v^(0) · X_0 = 0`
    (vE0 l + (l - 1) * vE1 l + l * vE2 l = 0) ∧
    (v0_0 l + l * v0_2 l = 0) ∧
    -- Exact probe projection identity `ξ* · (-S) = v^(E) · x*`
    let projCoef := (1 + ps * (l - 1)) / E2
    ((1 - projCoef) * (-S0) + (ps - projCoef * (l - 1)) * (-S1) + (-projCoef * l) * (-S2) =
      vE0 l + ps * vE1 l) ∧
    -- Strict signs for all `L ≥ 4`
    (vE0 l < 0 ∧ vE1 l < 0 ∧ 0 < vE2 l ∧ vE0 l + ps * vE1 l < 0) ∧
    -- Positivity of `c_lin(L)` and `c_2(L)`
    (0 < cLin L ∧ 0 < c2 L) := by
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set l := (L : ℝ)
  set ps := (pStar L : ℝ)
  have hps := @pStar_bounds L
  have hdenE : 0 < l ^ 2 - l + 1 := by nlinarith
  have hE2 : 1 + (l - 1) ^ 2 + l ^ 2 = 2 * (l ^ 2 - l + 1) := by ring
  have hden1 : 0 < 1 + l ^ 2 := by nlinarith
  have hlm1 : 0 < l - 1 := by linarith
  have hpoly0 : 0 < 3 * l ^ 2 - 7 * l + 5 := by nlinarith
  have hpoly1 : 0 < l ^ 3 + 2 * l ^ 2 + 5 := by nlinarith
  have hpoly2 : 0 < l ^ 3 + l ^ 2 + l - 2 := by nlinarith
  have hvE_match :
      vE0 l = (1 * (l * (l - 1) / 2) + (l - 1) * ((l - 1) * l * (l + 1) / 3) +
        l * ((l - 1) * l * (l + 1) / 6)) / (1 + (l - 1) ^ 2 + l ^ 2) * 1 - l * (l - 1) / 2 ∧
      vE1 l = (1 * (l * (l - 1) / 2) + (l - 1) * ((l - 1) * l * (l + 1) / 3) +
        l * ((l - 1) * l * (l + 1) / 6)) / (1 + (l - 1) ^ 2 + l ^ 2) * (l - 1) -
        (l - 1) * l * (l + 1) / 3 ∧
      vE2 l = (1 * (l * (l - 1) / 2) + (l - 1) * ((l - 1) * l * (l + 1) / 3) +
        l * ((l - 1) * l * (l + 1) / 6)) / (1 + (l - 1) ^ 2 + l ^ 2) * l -
        (l - 1) * l * (l + 1) / 6 := by
    unfold vE0 vE1 vE2
    rw [hE2]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [ne_of_gt hdenE] <;> ring
  have horthE : vE0 l + (l - 1) * vE1 l + l * vE2 l = 0 := by
    unfold vE0 vE1 vE2
    field_simp [ne_of_gt hdenE]
    ring
  have horth0 : v0_0 l + l * v0_2 l = 0 := by
    unfold v0_0 v0_2
    field_simp [ne_of_gt hden1]
    ring
  have hproj :
      (1 - (1 + ps * (l - 1)) / (1 + (l - 1) ^ 2 + l ^ 2)) * -(l * (l - 1) / 2) +
      (ps - (1 + ps * (l - 1)) / (1 + (l - 1) ^ 2 + l ^ 2) * (l - 1)) * -((l - 1) * l * (l + 1) / 3) +
      -((1 + ps * (l - 1)) / (1 + (l - 1) ^ 2 + l ^ 2)) * l * -((l - 1) * l * (l + 1) / 6) =
      vE0 l + ps * vE1 l := by
    rw [hvE_match.1, hvE_match.2.1]
    ring
  have hv0_neg : vE0 l < 0 := by
    unfold vE0
    exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  have hv1_neg : vE1 l < 0 := by
    unfold vE1
    exact div_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  have hv2_pos : 0 < vE2 l := by
    unfold vE2
    exact div_pos (by nlinarith) (by nlinarith)
  have hprobe_neg : vE0 l + ps * vE1 l < 0 := by nlinarith only [hv0_neg, hv1_neg, hps.1, hl]
  have hD : 0 < (3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5) :=
    add_pos hpoly0 (mul_pos (pStar_pos hL) hpoly1)
  have hcLin_pos : 0 < cLin L := by
    unfold cLin
    dsimp only
    have hnum : 0 < 12 * l * (l ^ 2 - l + 1) := by nlinarith only [hl, hdenE]
    exact div_pos hnum (by positivity)
  have hc2_pos : 0 < c2 L := by
    unfold c2 cLin
    dsimp only
    have hlp1 : 0 < l + 1 := by linarith only [hl]
    have hl2m1 : 0 < l ^ 2 - 1 := by nlinarith only [hl]
    rw [sub_pos]
    have hgoal : (l * (2 * l - 1)) / (2 * (l + 1)) *
        ((12 * l * (l ^ 2 - l + 1)) /
          ((l - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)))) <
        (3 * l) / (l ^ 2 - 1) := by
      have hLHS :
          (l * (2 * l - 1)) / (2 * (l + 1)) *
          ((12 * l * (l ^ 2 - l + 1)) /
            ((l - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)))) =
          (6 * l ^ 2 * (2 * l - 1) * (l ^ 2 - l + 1)) /
            ((l ^ 2 - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) := by
        set D := (3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)
        rw [div_mul_div_comm]
        have hden_ne1 : 2 * (l + 1) * ((l - 1) * (1 + l ^ 2) * D) ≠ 0 := by positivity
        have hden_ne2 : (l ^ 2 - 1) * (1 + l ^ 2) * D ≠ 0 := by positivity
        rw [div_eq_div_iff hden_ne1 hden_ne2]
        ring
      rw [hLHS, div_lt_div_iff₀ (by positivity) hl2m1]
      -- Equivalent to `6 l^2 (2l-1) (l^2-l+1) < 3 l (1 + l^2) ((3l^2-7l+5) + ps*(l^3+2l^2+5))`
      have hps_lo : l / 2 ≤ ps := hps.1
      have ht : 0 ≤ l - 4 := by linarith only [hl]
      set t := l - 4
      have hlt : l = t + 4 := by ring
      have hstep : 2 * l * (2 * l - 1) * (l ^ 2 - l + 1) <
          (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) := by
        have hdiff :
            (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) -
            2 * l * (2 * l - 1) * (l ^ 2 - l + 1) =
            (1 / 2) * t ^ 6 + 13 * t ^ 5 + (279 / 2) * t ^ 4 + (1589 / 2) * t ^ 3 + 2544 * t ^ 2 + (8715 / 2) * t + 3131 := by
          rw [hlt]; ring
        have hpos_diff : 0 < (1 / 2 : ℝ) * t ^ 6 + 13 * t ^ 5 + (279 / 2) * t ^ 4 +
            (1589 / 2) * t ^ 3 + 2544 * t ^ 2 + (8715 / 2) * t + 3131 := by positivity
        linarith only [hdiff, hpos_diff]
      have hstep2 : (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) ≤
          (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)) := by
        gcongr
      have hmul_pos : 0 < 3 * l := by linarith only [hl]
      have hfin : 3 * l * (2 * l * (2 * l - 1) * (l ^ 2 - l + 1)) <
          3 * l * ((1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hstep hstep2) hmul_pos
      have hmul_eq : 6 * l ^ 2 * (2 * l - 1) * (l ^ 2 - l + 1) * (l ^ 2 - 1) <
          3 * l * ((l ^ 2 - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) := by
        have h1 : 6 * l ^ 2 * (2 * l - 1) * (l ^ 2 - l + 1) * (l ^ 2 - 1) =
            (l ^ 2 - 1) * (3 * l * (2 * l * (2 * l - 1) * (l ^ 2 - l + 1))) := by ring
        have h2 : 3 * l * ((l ^ 2 - 1) * (1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) =
            (l ^ 2 - 1) * (3 * l * ((1 + l ^ 2) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)))) := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_left hfin hl2m1
      exact hmul_eq
    exact hgoal
  exact ⟨hvE_match, horthE, horth0, hproj, ⟨hv0_neg, hv1_neg, hv2_pos, hprobe_neg⟩, ⟨hcLin_pos, hc2_pos⟩⟩

/-- Theorem 4: For EVERY `L ≥ 4` and EVERY rare state `(p, c)` with `0 ≤ p ≤ L`, `1 ≤ c ≤ L - 1`,
    the limiting Phase-2b vector `z(τ*) = z_0 + τ* v^(E)` has strictly positive margin
    `z(τ*) · (1, p, c) > 0`. -/
theorem rare_margins_positive_at_crossing (L : ℕ) (hL : 4 ≤ L) {p c : ℝ}
    (hpL : p ≤ (L : ℝ)) (hc1 : 1 ≤ c) :
    let l := (L : ℝ)
    let ps := (pStar L : ℝ)
    let tauStar := (1 / (1 + l ^ 2)) / (-(vE0 l + ps * vE1 l))
    (1 / (1 + l ^ 2) + tauStar * vE0 l) +
      p * (tauStar * vE1 l) +
      c * (l / (1 + l ^ 2) + tauStar * vE2 l) > 0 := by
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  set l := (L : ℝ)
  set ps := (pStar L : ℝ)
  have hps := @pStar_bounds L
  have hsigns := (projected_velocities_exact L hL).2.2.2.2.1
  have hv1_neg : vE1 l < 0 := hsigns.2.1
  have hv2_pos : 0 < vE2 l := hsigns.2.2.1
  have hprobe_neg : vE0 l + ps * vE1 l < 0 := hsigns.2.2.2
  have hden1 : 0 < 1 + l ^ 2 := by nlinarith
  have htau_pos : 0 < (1 / (1 + l ^ 2)) / (-(vE0 l + ps * vE1 l)) :=
    div_pos (by positivity) (by linarith)
  set tauStar := (1 / (1 + l ^ 2)) / (-(vE0 l + ps * vE1 l))
  -- Since `tauStar * vE1 l < 0` and `l/(1+l^2) + tauStar * vE2 l > 0`, the minimum over
  -- `p ≤ l, c ≥ 1` is attained at `(p, c) = (l, 1)`.
  have hmin :
      (1 / (1 + l ^ 2) + tauStar * vE0 l) + l * (tauStar * vE1 l) +
        1 * (l / (1 + l ^ 2) + tauStar * vE2 l) ≤
      (1 / (1 + l ^ 2) + tauStar * vE0 l) + p * (tauStar * vE1 l) +
        c * (l / (1 + l ^ 2) + tauStar * vE2 l) := by
    have h1 : l * (tauStar * vE1 l) ≤ p * (tauStar * vE1 l) :=
      mul_le_mul_of_nonpos_right hpL (le_of_lt (mul_neg_of_pos_of_neg htau_pos hv1_neg))
    have h2 : 1 * (l / (1 + l ^ 2) + tauStar * vE2 l) ≤
        c * (l / (1 + l ^ 2) + tauStar * vE2 l) :=
      mul_le_mul_of_nonneg_right hc1 (by positivity)
    linarith
  suffices hbot :
      0 < (1 / (1 + l ^ 2) + tauStar * vE0 l) + l * (tauStar * vE1 l) +
        1 * (l / (1 + l ^ 2) + tauStar * vE2 l) by
    exact lt_of_lt_of_le hbot hmin
  have hpos_mul : 0 < (1 + l ^ 2) * (-(vE0 l + ps * vE1 l)) :=
    mul_pos hden1 (by linarith)
  have hrewrite :
      ((1 / (1 + l ^ 2) + tauStar * vE0 l) + l * (tauStar * vE1 l) +
        1 * (l / (1 + l ^ 2) + tauStar * vE2 l)) * ((1 + l ^ 2) * (-(vE0 l + ps * vE1 l))) =
      (l + 1) * (-(vE0 l + ps * vE1 l)) + (vE0 l + l * vE1 l + vE2 l) := by
    simp only [tauStar]
    field_simp [ne_of_gt hden1, ne_of_lt hprobe_neg]
    ring
  have hnum_pos : 0 < (l + 1) * (-(vE0 l + ps * vE1 l)) + (vE0 l + l * vE1 l + vE2 l) := by
    unfold vE0 vE1 vE2
    have hdenE : 0 < 12 * (l ^ 2 - l + 1) := by nlinarith
    have hcomb :
        (l + 1) * -(-(l * (l - 1) * (3 * l ^ 2 - 7 * l + 5)) / (12 * (l ^ 2 - l + 1)) +
          ps * (-(l * (l - 1) * (l ^ 3 + 2 * l ^ 2 + 5)) / (12 * (l ^ 2 - l + 1)))) +
        (-(l * (l - 1) * (3 * l ^ 2 - 7 * l + 5)) / (12 * (l ^ 2 - l + 1)) +
          l * (-(l * (l - 1) * (l ^ 3 + 2 * l ^ 2 + 5)) / (12 * (l ^ 2 - l + 1))) +
          l * (l - 1) * (l ^ 3 + l ^ 2 + l - 2) / (12 * (l ^ 2 - l + 1))) =
        (l * (l - 1) * ((l + 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)) -
          (3 * l ^ 2 - 7 * l + 5) - l * (l ^ 3 + 2 * l ^ 2 + 5) + (l ^ 3 + l ^ 2 + l - 2))) /
          (12 * (l ^ 2 - l + 1)) := by
      field_simp [ne_of_gt hdenE]
      ring
    rw [hcomb]
    apply div_pos _ hdenE
    have ht : 0 ≤ l - 4 := by linarith
    set t := l - 4
    have hlt : l = t + 4 := by ring
    have hinner : 0 < (l + 1) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) -
        (3 * l ^ 2 - 7 * l + 5) - l * (l ^ 3 + 2 * l ^ 2 + 5) + (l ^ 3 + l ^ 2 + l - 2) := by
      have hid :
          (l + 1) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) -
          (3 * l ^ 2 - 7 * l + 5) - l * (l ^ 3 + 2 * l ^ 2 + 5) + (l ^ 3 + l ^ 2 + l - 2) =
          (1 / 2) * t ^ 5 + (21 / 2) * t ^ 4 + 91 * t ^ 3 + (801 / 2) * t ^ 2 + (1775 / 2) * t + 788 := by
        rw [hlt]; ring
      rw [hid]
      positivity
    have hmono : (l + 1) * ((3 * l ^ 2 - 7 * l + 5) + (l / 2) * (l ^ 3 + 2 * l ^ 2 + 5)) ≤
        (l + 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)) := by
      have h1 : 0 ≤ l + 1 := by linarith
      have h2 : 0 ≤ l ^ 3 + 2 * l ^ 2 + 5 := by positivity
      have h3 : l / 2 ≤ ps := hps.1
      gcongr
    have hfac : 0 < (l + 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5)) -
        (3 * l ^ 2 - 7 * l + 5) - l * (l ^ 3 + 2 * l ^ 2 + 5) + (l ^ 3 + l ^ 2 + l - 2) := by
      linarith
    exact mul_pos (mul_pos (by linarith) (by linarith)) hfac
  exact pos_of_mul_pos_left (by rw [hrewrite]; exact hnum_pos) (le_of_lt hpos_mul)

/-! ### Part II: Two-Layer Permanent Non-Reversal Floor (Dead-Gate Basin) -/

/-- A single neuron `(a, u_0, u_1, u_2) : Fin 4 → ℝ` lies in the product dead-gate box
    `D(L, σ)`: `a > 0`, `σ/2 < u_0 < σ`, `-σ/(2 p*) < u_1 < 0`, `u_2 < -σ`. -/
def inDeadBox (L : ℕ) (σ : ℝ) (θ : Fin 4 → ℝ) : Prop :=
  0 < θ 0 ∧
  σ / 2 < θ 1 ∧ θ 1 < σ ∧
  -(σ / (2 * (pStar L : ℝ))) < θ 2 ∧ θ 2 < 0 ∧
  θ 3 < -σ

/-- Preactivation `u · (1, p, c)` of a neuron `θ : Fin 4 → ℝ`. -/
def preact (θ : Fin 4 → ℝ) (p c : ℕ) : ℝ :=
  θ 1 + (p : ℝ) * θ 2 + (c : ℝ) * θ 3

/-- Theorem 5: Every neuron in `D(L, σ)` has strictly negative preactivation on ALL
    training states `(p, c)` (`c ≥ 1`), and strictly positive activation and readout on
    the probe `(p*, 0)`. Hence under ReLU with `φ'(0) = 0`, all gradients vanish and
    the probe score stays strictly positive for all `k ≥ 0` (so `K*_ε = ∞`). -/
theorem dead_gate_box_frozen_and_positive (L : ℕ) (hL : 4 ≤ L) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin 4 → ℝ) (hθ : inDeadBox L σ θ) :
    (∀ p c : ℕ, 1 ≤ c → preact θ p c < 0) ∧
    (0 < preact θ (pStar L) 0 ∧ 0 < θ 0 * max 0 (preact θ (pStar L) 0)) := by
  rcases hθ with ⟨ha, hu0_lo, hu0_hi, hu1_lo, hu1_hi, hu2_hi⟩
  have hps_pos : 0 < (pStar L : ℝ) := pStar_pos hL
  refine ⟨?_, ?_, ?_⟩
  · intro p c hc
    unfold preact
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hpu1 : (p : ℝ) * θ 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 (le_of_lt hu1_hi)
    have hcu2 : (c : ℝ) * θ 3 ≤ 1 * (-σ) := by nlinarith
    linarith
  · unfold preact
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hmul : -(σ / 2) < (pStar L : ℝ) * θ 2 := by
      have h1 := mul_lt_mul_of_pos_left hu1_lo hps_pos
      have h2 : (pStar L : ℝ) * -(σ / (2 * (pStar L : ℝ))) = -(σ / 2) := by
        field_simp [ne_of_gt hps_pos]
      linarith
    linarith
  · have hpr : 0 < preact θ (pStar L) 0 := by
      unfold preact
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h1 := mul_lt_mul_of_pos_left hu1_lo hps_pos
      have h2 : (pStar L : ℝ) * -(σ / (2 * (pStar L : ℝ))) = -(σ / 2) := by
        field_simp [ne_of_gt hps_pos]
      linarith
    rw [max_eq_right (le_of_lt hpr)]
    exact mul_pos ha hpr

/-- Helper: every nonempty open interval `(a, b)` has strictly positive Gaussian measure. -/
lemma gaussianReal_Ioo_pos {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    0 < gaussianReal 0 (σ ^ 2).toNNReal (Set.Ioo a b) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
    have : ((σ ^ 2).toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ (le_of_lt hpos)] at this
    linarith
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ measurableSet_Ioo]
  rw [MeasureTheory.lintegral_pos_iff_support (measurable_gaussianPDF 0 _)]
  have hsupp : Function.support (gaussianPDF 0 (σ ^ 2).toNNReal) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (gaussianPDF_pos 0 hv x)
  rw [hsupp, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Theorem 6: Under independent Gaussian initialization of all `4m` parameters
    `N(0, σ^2)`, the dead-gate permanent non-reversal event has strictly positive probability
    for every `L ≥ 4, m ≥ 1, σ > 0`. -/
theorem dead_gate_gaussian_pos (L m : ℕ) (hL : 4 ≤ L) (σ : ℝ) (hσ : 0 < σ) :
    let ν : Measure ℝ := gaussianReal 0 (σ ^ 2).toNNReal
    let μ : Measure (Fin m × Fin 4 → ℝ) := Measure.pi (fun _ => ν)
    0 < μ.real {w | ∀ j : Fin m, inDeadBox L σ (fun i => w (j, i))} := by
  intro ν μ
  have hps_pos : 0 < (pStar L : ℝ) := pStar_pos hL
  -- Define a bounded product box strictly inside `inDeadBox`:
  let S : Fin m × Fin 4 → Set ℝ := fun ji =>
    match ji.2 with
    | ⟨0, _⟩ => Set.Ioo 0 σ
    | ⟨1, _⟩ => Set.Ioo (σ / 2) σ
    | ⟨2, _⟩ => Set.Ioo (-(σ / (2 * (pStar L : ℝ)))) 0
    | ⟨3, _⟩ => Set.Ioo (-2 * σ) (-σ)
  have hsub : Set.univ.pi S ⊆ {w : Fin m × Fin 4 → ℝ | ∀ j : Fin m, inDeadBox L σ (fun i => w (j, i))} := by
    intro w hw j
    have h0 := hw (j, 0) (Set.mem_univ _)
    have h1 := hw (j, 1) (Set.mem_univ _)
    have h2 := hw (j, 2) (Set.mem_univ _)
    have h3 := hw (j, 3) (Set.mem_univ _)
    simp only [S] at h0 h1 h2 h3
    exact ⟨h0.1, h1.1, h1.2, h2.1, h2.2, h3.2⟩
  have hbox_pos : 0 < μ (Set.univ.pi S) := by
    rw [Measure.pi_pi, pos_iff_ne_zero]
    rw [Finset.prod_ne_zero_iff]
    intro ji _
    rcases ji with ⟨j, ⟨k, hk⟩⟩
    interval_cases k
    · exact ne_of_gt (gaussianReal_Ioo_pos hσ (by linarith))
    · exact ne_of_gt (gaussianReal_Ioo_pos hσ (by linarith))
    · exact ne_of_gt (gaussianReal_Ioo_pos hσ (neg_lt_zero.mpr (by positivity)))
    · exact ne_of_gt (gaussianReal_Ioo_pos hσ (by linarith))
  have hpos : 0 < μ {w | ∀ j : Fin m, inDeadBox L σ (fun i => w (j, i))} :=
    lt_of_lt_of_le hbox_pos (measure_mono hsub)
  have hfin : μ {w | ∀ j : Fin m, inDeadBox L σ (fun i => w (j, i))} ≠ ⊤ :=
    measure_ne_top μ _
  exact ENNReal.toReal_pos (ne_of_gt hpos) hfin

/-! ### Part I-B: Exact Discrete GD Descent & Projected Probe Update (All `L ≥ 4, η > 0, ε ∈ (0, 1]`) -/

def sigm (z : ℝ) : ℝ := 1 / (1 + Real.exp z)

lemma sigm_pos (z : ℝ) : 0 < sigm z := by unfold sigm; positivity

lemma sigm_lt_one (z : ℝ) : sigm z < 1 := by
  unfold sigm; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos z]

lemma sigm_le_exp_neg (z : ℝ) : sigm z ≤ Real.exp (-z) := by
  unfold sigm; rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos z) (by linarith)

lemma sigm_ge_half_exp_neg {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) / 2 ≤ sigm z := by
  unfold sigm
  have h1 : (1 : ℝ) ≤ Real.exp z := Real.one_le_exp hz
  rw [Real.exp_neg, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hinv : (Real.exp z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have : (Real.exp z)⁻¹ * (1 + Real.exp z) = (Real.exp z)⁻¹ + 1 := by
    rw [mul_add, mul_one, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos z))]
  linarith

lemma one_sub_sigm_neg (z : ℝ) : 1 - sigm (-z) = sigm z := by
  unfold sigm; rw [Real.exp_neg]
  have he : Real.exp z ≠ 0 := ne_of_gt (Real.exp_pos z)
  have h1 : 1 + (Real.exp z)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp z ≠ 0 := by positivity
  field_simp [he, h1, h2]; ring

lemma sigm_anti {x y : ℝ} (h : x ≤ y) : sigm y ≤ sigm x := by
  unfold sigm; exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- Chebyshev sum inequality for a nonincreasing sequence `q` on `range L`. -/
lemma chebyshev_weighted_sum (L : ℕ) (q : ℕ → ℝ)
    (hq : ∀ i j, i ≤ j → j < L → q j ≤ q i) :
    ∑ p ∈ range L, (p : ℝ) * q p ≤ ((L : ℝ) - 1) / 2 * ∑ p ∈ range L, q p := by
  rcases L with _ | L'
  · simp
  · have hdiff :
        2 * (((((L' + 1 : ℕ) : ℝ) - 1) / 2) * ∑ p ∈ range (L' + 1), q p -
          ∑ p ∈ range (L' + 1), (p : ℝ) * q p) =
        ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p := by
      rw [mul_sub, ← mul_assoc]
      have hL : (((L' + 1 : ℕ) : ℝ) - 1) = (L' : ℝ) := by push_cast; ring
      rw [hL, mul_div_cancel₀ _ (by norm_num), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    have href : ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p =
        ∑ p ∈ range (L' + 1), (2 * (p : ℝ) - (L' : ℝ)) * q (L' - p) := by
      have h1 := Finset.sum_range_reflect (fun p => ((L' : ℝ) - 2 * (p : ℝ)) * q p) (L' + 1)
      rw [← h1]; apply Finset.sum_congr rfl; intro p hp
      have hpL : p ≤ L' := by simp only [mem_range] at hp; omega
      have hcast : ((L' + 1 - 1 - p : ℕ) : ℝ) = (L' : ℝ) - (p : ℝ) := by
        have : L' + 1 - 1 - p = L' - p := by omega
        rw [this, Nat.cast_sub hpL]
      have hidx : L' + 1 - 1 - p = L' - p := by omega
      rw [hcast, hidx]; ring
    have hnonneg : 0 ≤ 2 * ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p := by
      have h2 : 2 * ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p =
          ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * (q p - q (L' - p)) := by
        calc 2 * ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p
            = (∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * q p) +
              (∑ p ∈ range (L' + 1), (2 * (p : ℝ) - (L' : ℝ)) * q (L' - p)) := by rw [← href]; ring
          _ = ∑ p ∈ range (L' + 1), (((L' : ℝ) - 2 * (p : ℝ)) * q p +
                (2 * (p : ℝ) - (L' : ℝ)) * q (L' - p)) := (Finset.sum_add_distrib).symm
          _ = ∑ p ∈ range (L' + 1), ((L' : ℝ) - 2 * (p : ℝ)) * (q p - q (L' - p)) := by
              apply Finset.sum_congr rfl; intro p _; ring
      rw [h2]; apply Finset.sum_nonneg; intro p hp
      have hpL : p ≤ L' := by simp only [mem_range] at hp; omega
      by_cases h : 2 * p ≤ L'
      · have hq' := hq p (L' - p) (by omega) (by omega)
        have h1 : (0 : ℝ) ≤ (L' : ℝ) - 2 * (p : ℝ) := by
          have : (2 * p : ℝ) ≤ (L' : ℝ) := by exact_mod_cast h
          linarith
        exact mul_nonneg h1 (sub_nonneg.mpr hq')
      · have hq' := hq (L' - p) p (by omega) (by omega)
        have h1 : (L' : ℝ) - 2 * (p : ℝ) ≤ 0 := by
          have : (L' : ℝ) ≤ (2 * p : ℝ) := by exact_mod_cast (show L' ≤ 2 * p by omega)
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr hq')
    linarith

/-- Geometric-series bound for discrete sums with linear lower growth `f j ≥ a * j - C`. -/
lemma discrete_geom_exp_sum {a C : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ j < n, a * (j : ℝ) - C ≤ f j) :
    ∑ j ∈ range n, a * Real.exp (-f j) ≤ 2 * Real.exp C := by
  have h1 : ∑ j ∈ range n, a * Real.exp (-f j) ≤
      a * Real.exp C * ∑ j ∈ range n, (Real.exp (-a)) ^ j := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj
    have hfj := hf j (mem_range.mp hj)
    have hexp : Real.exp (-f j) ≤ Real.exp (C - a * (j : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hpow : Real.exp (C - a * (j : ℝ)) = Real.exp C * (Real.exp (-a)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [hpow] at hexp
    nlinarith
  have hr_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_ne : Real.exp (-a) ≠ 1 := ne_of_lt hr_lt
  have hgeom : ∑ j ∈ range n, (Real.exp (-a)) ^ j ≤ 1 / (1 - Real.exp (-a)) := by
    rw [geom_sum_eq hr_ne]
    have hden : 0 < 1 - Real.exp (-a) := by linarith
    have heq : ((Real.exp (-a)) ^ n - 1) / (Real.exp (-a) - 1) =
        (1 - (Real.exp (-a)) ^ n) / (1 - Real.exp (-a)) := by
      field_simp [ne_of_gt hden, sub_ne_zero.mpr hr_ne]; ring
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt (Real.exp_pos (-a))) n]) (le_of_lt hden)
  have h2 : a / (1 - Real.exp (-a)) ≤ 2 := by
    have hden : 0 < 1 - Real.exp (-a) := by linarith
    rw [div_le_iff₀ hden]
    have hexp_inv : Real.exp (-a) ≤ 1 / (1 + a) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp a])
    have h3 : a / 2 ≤ a / (1 + a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have h4 : a / (1 + a) ≤ 1 - Real.exp (-a) := by
      have : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp [show (1 + a) ≠ 0 by linarith]; ring
      linarith
    linarith
  calc ∑ j ∈ range n, a * Real.exp (-f j)
      ≤ a * Real.exp C * ∑ j ∈ range n, (Real.exp (-a)) ^ j := h1
    _ ≤ a * Real.exp C * (1 / (1 - Real.exp (-a))) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (a / (1 - Real.exp (-a))) * Real.exp C := by ring
    _ ≤ 2 * Real.exp C := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos C))

/-! ### Named endpoint and rare gradient components for fast elaboration -/

def ωC (L : ℕ) (ε : ℝ) : ℝ := (1 - ε) / (L : ℝ) + ε / (L : ℝ) ^ 2
def ωR (L : ℕ) (ε : ℝ) : ℝ := ε / (L : ℝ) ^ 2

def endS0 (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ∑ p ∈ range L, sigm (w.1 + (p : ℝ) * w.2.1 + (L : ℝ) * w.2.2)

def endS1 (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ∑ p ∈ range L, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (L : ℝ) * w.2.2)

def rareG0 (L : ℕ) (ε : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ωR L ε * (∑ c ∈ Ico 1 L, ∑ p ∈ range c, sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) -
  ωR L ε * (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))

def rareG1 (L : ℕ) (ε : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ωR L ε * (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) -
  ωR L ε * (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))

def rareG2 (L : ℕ) (ε : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  ωR L ε * (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (c : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) -
  ωR L ε * (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))

/-- Exact discrete GD step on `L_ε` in `ℝ³`. -/
def gdStep (L : ℕ) (η ε : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1 + η * (ωC L ε * endS0 L w + rareG0 L ε w),
   w.2.1 + η * (ωC L ε * endS1 L w + rareG1 L ε w),
   w.2.2 + η * (ωC L ε * ((L : ℝ) * endS0 L w) + rareG2 L ε w))

def uCoord (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := w.1 + (L : ℝ) * w.2.2
def bCoord (w : ℝ × ℝ × ℝ) : ℝ := w.2.1
def dCoord (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := (L : ℝ) * w.1 - w.2.2
def eCoord (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := w.1 + ((L : ℝ) - 1) * w.2.1 + (L : ℝ) * w.2.2
def probeLogit (L : ℕ) (w : ℝ × ℝ × ℝ) : ℝ := w.1 + (pStar L : ℝ) * w.2.1



lemma card_U (L : ℕ) : (∑ c ∈ Ico 1 L, ∑ _p ∈ range c, (1 : ℝ)) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · have hIco : Ico 1 (m + 2) = insert (m + 1) (Ico 1 (m + 1)) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, sum_insert (by simp), ih]; simp; ring

private lemma rare_sums_exact_lin (L : ℕ) :
    sumR0 L = (L : ℝ) * ((L : ℝ) - 1) / 2 ∧
    sumR1 L = ((L : ℝ) - 1) * (L : ℝ) * ((L : ℝ) + 1) / 3 ∧
    sumR2 L = ((L : ℝ) - 1) * (L : ℝ) * ((L : ℝ) + 1) / 6 := by
  induction L with
  | zero => simp [sumR0, sumR1, sumR2]
  | succ n ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hn_ico : ∀ f : ℕ → ℝ, ∑ c ∈ Ico 1 (n + 1), f c = ∑ c ∈ range n, f (c + 1) := by
      intro f
      have : Ico 1 (n + 1) = (range n).image (· + 1) := by
        ext x; simp only [mem_Ico, mem_image, mem_range]
        constructor
        · intro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩; omega
      rw [this, sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
    have hsum_range : ∑ c ∈ range n, ((c + 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      clear h0 h1 h2 hn_ico
      induction n with
      | zero => simp
      | succ m ihm => rw [sum_range_succ, ihm]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · unfold sumR0 at h0 ⊢; rw [sum_range_succ, h0, hn_ico]; simp; ring
    · unfold sumR1 at h1 ⊢; rw [sum_range_succ, h1, hn_ico]; simp; ring
    · unfold sumR2 at h2 ⊢; rw [sum_range_succ, h2, hn_ico, hsum_range]; push_cast; ring

def RarePos (L : ℕ) (M : ℝ) (w : ℝ × ℝ × ℝ) : Prop :=
  ∀ p c : ℕ, p ≤ L → 1 ≤ c → c ≤ L - 1 → M ≤ w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2

lemma rare_grad_sharp_bounds (L : ℕ) (hL : 4 ≤ L) {ε M : ℝ} (hε : 0 ≤ ε)
    (w : ℝ × ℝ × ℝ) (hR : RarePos L M w) :
    |rareG0 L ε w + ωR L ε * sumR0 L| ≤ ε * Real.exp (-M) ∧
    |rareG1 L ε w + ωR L ε * sumR1 L| ≤ (L : ℝ) * ε * Real.exp (-M) ∧
    |rareG2 L ε w + ωR L ε * sumR2 L| ≤ (L : ℝ) * ε * Real.exp (-M) := by
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hωR : 0 ≤ ωR L ε := by unfold ωR; positivity
  have hL2ne : (L : ℝ) ^ 2 ≠ 0 := by positivity
  have hEM : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hcardR := (rare_sums_exact_lin L).1
  have hqU : ∀ c ∈ Ico 1 L, ∀ p ∈ range c,
      0 ≤ sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2) ∧
      sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2) ≤ Real.exp (-M) := by
    intro c hc p hp
    refine ⟨le_of_lt (sigm_pos _), le_trans (sigm_le_exp_neg _) (Real.exp_le_exp.mpr ?_)⟩
    have := (mem_Ico.mp hc).1; have := (mem_Ico.mp hc).2; have := mem_range.mp hp
    linarith [hR p c (by omega) (by omega) (by omega)]
  have hqR : ∀ p ∈ range (L + 1), ∀ c ∈ Ico 1 p,
      0 ≤ 1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) ∧
      1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) ≤ Real.exp (-M) := by
    intro p hp c hc
    rw [one_sub_sigm_neg]
    refine ⟨le_of_lt (sigm_pos _), le_trans (sigm_le_exp_neg _) (Real.exp_le_exp.mpr ?_)⟩
    have := mem_range.mp hp; have := (mem_Ico.mp hc).1; have := (mem_Ico.mp hc).2
    linarith [hR p c (by omega) (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have hrew : rareG0 L ε w + ωR L ε * sumR0 L =
        ωR L ε * ((∑ c ∈ Ico 1 L, ∑ p ∈ range c, sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))))) := by
      unfold rareG0 sumR0; simp only [Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hnn : 0 ≤ (∑ c ∈ Ico 1 L, ∑ p ∈ range c, sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) :=
      add_nonneg (Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun p hp => (hqU c hc p hp).1)
        (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun c hc => (hqR p hp c hc).1)
    have hub : (∑ c ∈ Ico 1 L, ∑ p ∈ range c, sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) ≤
        (L : ℝ) ^ 2 * Real.exp (-M) := by
      have h1 : ∑ c ∈ Ico 1 L, ∑ p ∈ range c, sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2) ≤
          (∑ c ∈ Ico 1 L, ∑ _p ∈ range c, (1 : ℝ)) * Real.exp (-M) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p hp => by simpa using (hqU c hc p hp).2
      have h2 : ∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))) ≤
          sumR0 L * Real.exp (-M) := by
        unfold sumR0; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun c hc => by simpa using (hqR p hp c hc).2
      rw [card_U] at h1; rw [hcardR] at h2; nlinarith
    rw [abs_of_nonneg (mul_nonneg hωR hnn)]
    calc ωR L ε * _ ≤ ωR L ε * ((L : ℝ) ^ 2 * Real.exp (-M)) := mul_le_mul_of_nonneg_left hub hωR
      _ = ε * Real.exp (-M) := by unfold ωR; field_simp [hL2ne]
  · have hrew : rareG1 L ε w + ωR L ε * sumR1 L =
        ωR L ε * ((∑ c ∈ Ico 1 L, ∑ p ∈ range c, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))))) := by
      unfold rareG1 sumR1
      have : (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) =
          (∑ p ∈ range (L + 1), ∑ _c ∈ Ico 1 p, (p : ℝ)) -
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro c _; ring
      rw [this]; ring
    rw [hrew]
    have hnn : 0 ≤ (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) :=
      add_nonneg (Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (hqU c hc p hp).1)
        (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun c hc => mul_nonneg (Nat.cast_nonneg _) (hqR p hp c hc).1)
    have hub : (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) ≤
        (L : ℝ) * (L : ℝ) ^ 2 * Real.exp (-M) := by
      have h1 : ∑ c ∈ Ico 1 L, ∑ p ∈ range c, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2) ≤
          (∑ c ∈ Ico 1 L, ∑ _p ∈ range c, (1 : ℝ)) * ((L : ℝ) * Real.exp (-M)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        have hpL : (p : ℝ) ≤ (L : ℝ) := by
          have := (mem_Ico.mp hc).2; have := mem_range.mp hp; exact_mod_cast (show p ≤ L by omega)
        simp only [one_mul]; nlinarith [(hqU c hc p hp).1, (hqU c hc p hp).2]
      have h2 : ∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (p : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))) ≤
          sumR0 L * ((L : ℝ) * Real.exp (-M)) := by
        unfold sumR0; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c hc => ?_
        have hpL : (p : ℝ) ≤ (L : ℝ) := by have := mem_range.mp hp; exact_mod_cast (show p ≤ L by omega)
        simp only [one_mul]; nlinarith [(hqR p hp c hc).1, (hqR p hp c hc).2]
      rw [card_U] at h1; rw [hcardR] at h2; nlinarith
    rw [abs_of_nonneg (mul_nonneg hωR hnn)]
    calc ωR L ε * _ ≤ ωR L ε * ((L : ℝ) * (L : ℝ) ^ 2 * Real.exp (-M)) := mul_le_mul_of_nonneg_left hub hωR
      _ = (L : ℝ) * ε * Real.exp (-M) := by unfold ωR; field_simp [hL2ne]
  · have hrew : rareG2 L ε w + ωR L ε * sumR2 L =
        ωR L ε * ((∑ c ∈ Ico 1 L, ∑ p ∈ range c, (c : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))))) := by
      unfold rareG2 sumR2
      have : (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) =
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ)) -
          (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro p _
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro c _; ring
      rw [this]; ring
    rw [hrew]
    have hnn : 0 ≤ (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (c : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) :=
      add_nonneg (Finset.sum_nonneg fun c hc => Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (hqU c hc p hp).1)
        (Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun c hc => mul_nonneg (Nat.cast_nonneg _) (hqR p hp c hc).1)
    have hub : (∑ c ∈ Ico 1 L, ∑ p ∈ range c, (c : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)) +
        (∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2)))) ≤
        (L : ℝ) * (L : ℝ) ^ 2 * Real.exp (-M) := by
      have h1 : ∑ c ∈ Ico 1 L, ∑ p ∈ range c, (c : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2) ≤
          (∑ c ∈ Ico 1 L, ∑ _p ∈ range c, (1 : ℝ)) * ((L : ℝ) * Real.exp (-M)) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        have hcL : (c : ℝ) ≤ (L : ℝ) := by have := (mem_Ico.mp hc).2; exact_mod_cast (show c ≤ L by omega)
        simp only [one_mul]; nlinarith [(hqU c hc p hp).1, (hqU c hc p hp).2]
      have h2 : ∑ p ∈ range (L + 1), ∑ c ∈ Ico 1 p, (c : ℝ) * (1 - sigm (-(w.1 + (p : ℝ) * w.2.1 + (c : ℝ) * w.2.2))) ≤
          sumR0 L * ((L : ℝ) * Real.exp (-M)) := by
        unfold sumR0; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun c hc => ?_
        have hcL : (c : ℝ) ≤ (L : ℝ) := by
          have := mem_range.mp hp; have := (mem_Ico.mp hc).2; exact_mod_cast (show c ≤ L by omega)
        simp only [one_mul]; nlinarith [(hqR p hp c hc).1, (hqR p hp c hc).2]
      rw [card_U] at h1; rw [hcardR] at h2; nlinarith
    rw [abs_of_nonneg (mul_nonneg hωR hnn)]
    calc ωR L ε * _ ≤ ωR L ε * ((L : ℝ) * (L : ℝ) ^ 2 * Real.exp (-M)) := mul_le_mul_of_nonneg_left hub hωR
      _ = (L : ℝ) * ε * Real.exp (-M) := by unfold ωR; field_simp [hL2ne]

/-- Exact Phase-2a Chebyshev descent inequality (one-step discrete GD on `L_ε`). -/
theorem phase2a_chebyshev_step (L : ℕ) (hL : 4 ≤ L) {η ε M : ℝ} (hη : 0 < η)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : ℝ × ℝ × ℝ) (hb : 0 ≤ bCoord w) (hR : RarePos L M w) :
    let l := (L : ℝ)
    let w' := gdStep L η ε w
    let cCheb := (l - 1) * (3 * l ^ 3 + 4 * l ^ 2 + 2 * l + 7) / (12 * l * (1 + l ^ 2))
    (bCoord w' - (l - 1) / (2 * (1 + l ^ 2)) * uCoord L w') -
    (bCoord w - (l - 1) / (2 * (1 + l ^ 2)) * uCoord L w) ≤
      -cCheb * η * ε + 2 * l * η * ε * Real.exp (-M) := by
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hlm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hden1 : 0 < 1 + (L : ℝ) ^ 2 := by nlinarith
  have hωC : 0 ≤ ωC L ε := by unfold ωC; positivity
  have hcheb : endS1 L w ≤ ((L : ℝ) - 1) / 2 * endS0 L w := by
    unfold endS0 endS1
    apply chebyshev_weighted_sum
    intro i j hij _; apply sigm_anti
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    unfold bCoord at hb; nlinarith
  rcases rare_grad_sharp_bounds L hL (le_of_lt hε0) w hR with ⟨hr0, hr1, hr2⟩
  rcases rare_sums_exact_lin L with ⟨hS0, hS1, hS2⟩
  dsimp only [gdStep, bCoord, uCoord]
  set l := (L : ℝ)
  set r0 := rareG0 L ε w; set r1 := rareG1 L ε w; set r2 := rareG2 L ε w
  have hωR_eq : ωR L ε = ε / l ^ 2 := rfl
  have hstep :
      (w.2.1 + η * (ωC L ε * endS1 L w + r1) -
        (l - 1) / (2 * (1 + l ^ 2)) *
          (w.1 + η * (ωC L ε * endS0 L w + r0) + l * (w.2.2 + η * (ωC L ε * (l * endS0 L w) + r2)))) -
      (w.2.1 - (l - 1) / (2 * (1 + l ^ 2)) * (w.1 + l * w.2.2)) =
      η * (ωC L ε * (endS1 L w - (l - 1) / 2 * endS0 L w) +
        (r1 - (l - 1) / (2 * (1 + l ^ 2)) * (r0 + l * r2))) := by
    field_simp [ne_of_gt hden1]; ring
  rw [hstep]
  have hend : ωC L ε * (endS1 L w - (l - 1) / 2 * endS0 L w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hωC (sub_nonpos.mpr hcheb)
  have hrare_id :
      ωR L ε * (sumR1 L - (l - 1) / (2 * (1 + l ^ 2)) * (sumR0 L + l * sumR2 L)) =
      (l - 1) * (3 * l ^ 3 + 4 * l ^ 2 + 2 * l + 7) / (12 * l * (1 + l ^ 2)) * ε := by
    rw [hωR_eq, hS0, hS1, hS2]; field_simp [ne_of_gt hl0, ne_of_gt hden1]; ring
  have hr0_bd := abs_le.mp hr0
  have hr1_bd := abs_le.mp hr1
  have hr2_bd := abs_le.mp hr2
  have hcoef_pos : 0 < (l - 1) / (2 * (1 + l ^ 2)) := div_pos hlm1 (by positivity)
  have hcoef_lt : (l - 1) / (2 * (1 + l ^ 2)) * (1 + l ^ 2) ≤ l := by
    have : (l - 1) / (2 * (1 + l ^ 2)) * (1 + l ^ 2) = (l - 1) / 2 := by field_simp [ne_of_gt hden1]
    linarith
  have hsplit :
      r1 - (l - 1) / (2 * (1 + l ^ 2)) * (r0 + l * r2) +
        ωR L ε * (sumR1 L - (l - 1) / (2 * (1 + l ^ 2)) * (sumR0 L + l * sumR2 L)) =
      (r1 + ωR L ε * sumR1 L) - (l - 1) / (2 * (1 + l ^ 2)) * ((r0 + ωR L ε * sumR0 L) + l * (r2 + ωR L ε * sumR2 L)) := by
    ring
  have hlow : -((1 + l ^ 2) * ε * Real.exp (-M)) ≤ (r0 + ωR L ε * sumR0 L) + l * (r2 + ωR L ε * sumR2 L) := by
    nlinarith [hr0_bd.1, hr2_bd.1]
  have hmul : -((l - 1) / (2 * (1 + l ^ 2)) * ((r0 + ωR L ε * sumR0 L) + l * (r2 + ωR L ε * sumR2 L))) ≤
      ((l - 1) / (2 * (1 + l ^ 2)) * (1 + l ^ 2)) * (ε * Real.exp (-M)) := by
    have := mul_le_mul_of_nonneg_left hlow (le_of_lt hcoef_pos)
    linarith
  have hmul2 : ((l - 1) / (2 * (1 + l ^ 2)) * (1 + l ^ 2)) * (ε * Real.exp (-M)) ≤ l * ε * Real.exp (-M) := by
    have := mul_le_mul_of_nonneg_right hcoef_lt (show 0 ≤ ε * Real.exp (-M) by positivity)
    linarith
  have herr : r1 - (l - 1) / (2 * (1 + l ^ 2)) * (r0 + l * r2) ≤
      -((l - 1) * (3 * l ^ 3 + 4 * l ^ 2 + 2 * l + 7) / (12 * l * (1 + l ^ 2)) * ε) + 2 * l * ε * Real.exp (-M) := by
    linarith [hsplit, hrare_id, hr1_bd.2, hmul, hmul2]
  have hfin := mul_le_mul_of_nonneg_left (add_le_add hend herr) (le_of_lt hη)
  linarith

/-- Exact Phase-2b `β = b - ((L - 1) / ‖E‖²) e` descent inequality (one-step discrete GD on `L_ε`). -/
theorem phase2b_beta_step (L : ℕ) (hL : 4 ≤ L) {η ε M : ℝ} (hη : 0 < η)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : ℝ × ℝ × ℝ) (hR : RarePos L M w) :
    let l := (L : ℝ)
    let w' := gdStep L η ε w
    let E2 := 2 * (l ^ 2 - l + 1)
    let cBeta := (l - 1) * (l ^ 3 + 2 * l ^ 2 + 5) / (12 * l * (l ^ 2 - l + 1))
    (bCoord w' - (l - 1) / E2 * eCoord L w') -
    (bCoord w - (l - 1) / E2 * eCoord L w) ≤
      -cBeta * η * ε + 2 * l * η * ε * Real.exp (-M) := by
  dsimp only
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hlm1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hE2' : 0 < (L : ℝ) ^ 2 - (L : ℝ) + 1 := by nlinarith
  have hE2 : 0 < 2 * ((L : ℝ) ^ 2 - (L : ℝ) + 1) := by linarith
  have hωC : 0 ≤ ωC L ε := by unfold ωC; positivity
  have hend_le : endS1 L w - ((L : ℝ) - 1) * endS0 L w ≤ 0 := by
    unfold endS0 endS1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonpos; intro p hp
    have hpL : (p : ℝ) ≤ (L : ℝ) - 1 := by
      have := mem_range.mp hp
      have hcast : (p : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (show p + 1 ≤ L by omega)
      linarith
    have hq := le_of_lt (sigm_pos (w.1 + (p : ℝ) * w.2.1 + (L : ℝ) * w.2.2))
    nlinarith
  rcases rare_grad_sharp_bounds L hL (le_of_lt hε0) w hR with ⟨hr0, hr1, hr2⟩
  rcases rare_sums_exact_lin L with ⟨hS0, hS1, hS2⟩
  unfold gdStep bCoord eCoord
  dsimp only
  set l := (L : ℝ)
  set E2 := 2 * (l ^ 2 - l + 1)
  have hωR_eq : ωR L ε = ε / l ^ 2 := rfl
  have hrare_id :
      ωR L ε * (sumR1 L - (l - 1) / E2 * (sumR0 L + (l - 1) * sumR1 L + l * sumR2 L)) =
      (l - 1) * (l ^ 3 + 2 * l ^ 2 + 5) / (12 * l * (l ^ 2 - l + 1)) * ε := by
    rw [hωR_eq, hS0, hS1, hS2]; simp only [E2]; field_simp [ne_of_gt hl0, ne_of_gt hE2']; ring
  generalize rareG0 L ε w = r0 at hr0 ⊢
  generalize rareG1 L ε w = r1 at hr1 ⊢
  generalize rareG2 L ε w = r2 at hr2 ⊢
  generalize endS0 L w = e0 at hend_le ⊢
  generalize endS1 L w = e1 at hend_le ⊢
  generalize sumR0 L = S0 at hr0 hrare_id
  generalize sumR1 L = S1 at hr1 hrare_id
  generalize sumR2 L = S2 at hr2 hrare_id
  generalize ωC L ε = wC at hωC ⊢
  generalize ωR L ε = wR at hr0 hr1 hr2 hrare_id
  have hstep :
      (w.2.1 + η * (wC * e1 + r1) -
        (l - 1) / E2 *
          (w.1 + η * (wC * e0 + r0) +
            (l - 1) * (w.2.1 + η * (wC * e1 + r1)) +
            l * (w.2.2 + η * (wC * (l * e0) + r2)))) -
      (w.2.1 - (l - 1) / E2 * (w.1 + (l - 1) * w.2.1 + l * w.2.2)) =
      η * (wC * ((1 + l ^ 2) / E2 * (e1 - (l - 1) * e0)) +
        (r1 - (l - 1) / E2 * (r0 + (l - 1) * r1 + l * r2))) := by
    simp only [E2]; field_simp [ne_of_gt hE2']; ring
  rw [hstep]
  have hend : wC * ((1 + l ^ 2) / E2 * (e1 - (l - 1) * e0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hωC (mul_nonpos_of_nonneg_of_nonpos (by positivity) hend_le)
  have hr0_bd := abs_le.mp hr0
  have hr1_bd := abs_le.mp hr1
  have hr2_bd := abs_le.mp hr2
  have h1m_nn : 0 ≤ 1 - (l - 1) ^ 2 / E2 := by
    have : 1 - (l - 1) ^ 2 / E2 = (1 + l ^ 2) / E2 := by simp only [E2]; field_simp [ne_of_gt hE2']; ring
    rw [this]; positivity
  have h1m_le : 1 - (l - 1) ^ 2 / E2 ≤ 1 := by
    have : 0 ≤ (l - 1) ^ 2 / E2 := by positivity
    linarith
  have hcoef_pos : 0 < (l - 1) / E2 := div_pos hlm1 hE2
  have hfrac : (l - 1) / E2 * (1 + l ^ 2) ≤ l := by
    simp only [E2]; rw [div_mul_eq_mul_div, div_le_iff₀ hE2]; nlinarith
  have hsplit :
      r1 - (l - 1) / E2 * (r0 + (l - 1) * r1 + l * r2) +
        wR * (S1 - (l - 1) / E2 * (S0 + (l - 1) * S1 + l * S2)) =
      (1 - (l - 1) ^ 2 / E2) * (r1 + wR * S1) -
        (l - 1) / E2 * ((r0 + wR * S0) + l * (r2 + wR * S2)) := by ring
  have h1 : (1 - (l - 1) ^ 2 / E2) * (r1 + wR * S1) ≤ l * ε * Real.exp (-M) := by
    calc (1 - (l - 1) ^ 2 / E2) * (r1 + wR * S1)
        ≤ (1 - (l - 1) ^ 2 / E2) * (l * ε * Real.exp (-M)) := mul_le_mul_of_nonneg_left hr1_bd.2 h1m_nn
      _ ≤ 1 * (l * ε * Real.exp (-M)) := mul_le_mul_of_nonneg_right h1m_le (by positivity)
      _ = l * ε * Real.exp (-M) := one_mul _
  have h2 : -((l - 1) / E2 * ((r0 + wR * S0) + l * (r2 + wR * S2))) ≤
      l * ε * Real.exp (-M) := by
    have hlow : -((1 + l ^ 2) * ε * Real.exp (-M)) ≤ (r0 + wR * S0) + l * (r2 + wR * S2) := by
      nlinarith [hr0_bd.1, hr2_bd.1]
    have ha : -((l - 1) / E2 * ((r0 + wR * S0) + l * (r2 + wR * S2))) ≤
        ((l - 1) / E2 * (1 + l ^ 2)) * (ε * Real.exp (-M)) := by
      have htmp := mul_le_mul_of_nonneg_left hlow (le_of_lt hcoef_pos)
      linarith only [htmp]
    have hb := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ ε * Real.exp (-M) by positivity)
    linarith only [ha, hb]
  have herr : r1 - (l - 1) / E2 * (r0 + (l - 1) * r1 + l * r2) ≤
      -((l - 1) * (l ^ 3 + 2 * l ^ 2 + 5) / (12 * l * (l ^ 2 - l + 1)) * ε) + 2 * l * ε * Real.exp (-M) := by
    linarith only [hsplit, hrare_id, h1, h2]
  have hfin := mul_le_mul_of_nonneg_left (add_le_add hend herr) (le_of_lt hη)
  have heq : η * (0 + (-((l - 1) * (l ^ 3 + 2 * l ^ 2 + 5) / (12 * l * (l ^ 2 - l + 1)) * ε) +
        2 * l * ε * Real.exp (-M))) =
      -((l - 1) * (l ^ 3 + 2 * l ^ 2 + 5) / (12 * l * (l ^ 2 - l + 1))) * η * ε +
        2 * l * η * ε * Real.exp (-M) := by ring
  rw [heq] at hfin
  exact hfin

set_option maxHeartbeats 400000 in
/-- Exact Phase-2b projected probe update `Δ(ξ* · w)` (one-step discrete GD on `L_ε`):
    The dominant endpoint `E = (1, L-1, L)` cancels identically! -/
theorem phase2b_probe_proj_step (L : ℕ) (hL : 4 ≤ L) {η ε M : ℝ} (hη : 0 < η)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (w : ℝ × ℝ × ℝ) (hR : RarePos L M w) :
    let l := (L : ℝ)
    let ps := (pStar L : ℝ)
    let E2 := 2 * (l ^ 2 - l + 1)
    let proj := (1 + ps * (l - 1)) / E2
    let ξw := fun v : ℝ × ℝ × ℝ => probeLogit L v - proj * eCoord L v
    let vE_probe := -(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
      (12 * (l ^ 2 - l + 1))
    let qSub := ∑ p ∈ range (L - 1), sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2)
    |ξw (gdStep L η ε w) - ξw w - (vE_probe / l ^ 2) * η * ε| ≤
      η * ωC L ε * (2 * l ^ 2) * qSub + 3 * l ^ 2 * η * ε * Real.exp (-M) := by
  dsimp only
  have hl : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : (0 : ℝ) < (L : ℝ) := by linarith
  have hE2' : 0 < (L : ℝ) ^ 2 - (L : ℝ) + 1 := by nlinarith
  have hE2 : 0 < 2 * ((L : ℝ) ^ 2 - (L : ℝ) + 1) := by linarith
  have hωC : 0 ≤ ωC L ε := by unfold ωC; positivity
  have hps := @pStar_bounds L
  rcases rare_grad_sharp_bounds L hL (le_of_lt hε0) w hR with ⟨hr0, hr1, hr2⟩
  rcases rare_sums_exact_lin L with ⟨hS0, hS1, hS2⟩
  unfold gdStep probeLogit eCoord
  dsimp only
  set l := (L : ℝ)
  have hE2'' : 0 < l ^ 2 - l + 1 := by nlinarith
  have hE2_l : 0 < 2 * (l ^ 2 - l + 1) := by linarith
  set ps := (pStar L : ℝ)
  set E2 := 2 * (l ^ 2 - l + 1)
  set proj := (1 + ps * (l - 1)) / E2
  have hωR_eq : ωR L ε = ε / l ^ 2 := rfl
  have hLsub : L = (L - 1) + 1 := by omega
  have hend_cancel :
      (endS0 L w + ps * endS1 L w) - proj * (endS0 L w + (l - 1) * endS1 L w + l * (l * endS0 L w)) =
      ∑ p ∈ range (L - 1),
        ((1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2)) *
          sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) := by
    unfold endS0 endS1
    have hcomb :
        (∑ p ∈ range L, sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) +
          ps * ∑ p ∈ range L, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2)) -
        proj * (∑ p ∈ range L, sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) +
          (l - 1) * ∑ p ∈ range L, (p : ℝ) * sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) +
          l * (l * ∑ p ∈ range L, sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2))) =
        ∑ p ∈ range L, ((1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2)) *
          sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hcomb]
    conv_lhs => rw [hLsub, Finset.sum_range_succ]
    have hlast : ((1 + ps * ((L - 1 : ℕ) : ℝ)) - proj * (1 + (l - 1) * ((L - 1 : ℕ) : ℝ) + l ^ 2)) = 0 := by
      have hcast : ((L - 1 : ℕ) : ℝ) = l - 1 := by rw [Nat.cast_sub (by omega)]; simp [l]
      rw [hcast]; simp only [proj, E2]
      have hne : (2 * (l ^ 2 - l + 1) : ℝ) ≠ 0 := ne_of_gt hE2_l
      have hid : 1 + (l - 1) * (l - 1) + l ^ 2 = 2 * (l ^ 2 - l + 1) := by ring
      rw [hid, div_mul_cancel₀ _ hne]; ring
    rw [hlast, zero_mul, add_zero]
  have hproj_nn : 0 ≤ proj := div_nonneg (by nlinarith [hps.1]) (le_of_lt hE2_l)
  have hproj_le : proj ≤ 1 := by
    simp only [proj, E2]; rw [div_le_one hE2_l]; nlinarith [hps.2]
  have hend_abs :
      |∑ p ∈ range (L - 1), ((1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2)) *
        sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2)| ≤
      2 * l ^ 2 * ∑ p ∈ range (L - 1), sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p hp => ?_)
    rw [abs_mul, abs_of_pos (sigm_pos _)]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (sigm_pos _))
    have hpL : (p : ℝ) ≤ l - 2 := by
      have := mem_range.mp hp
      have hcast : ((p + 2 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show p + 2 ≤ L by omega)
      push_cast at hcast; linarith
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hfac : (1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2) =
        -((l - 1 - (p : ℝ)) * (ps * (1 + l ^ 2) - (l - 1)) / E2) := by
      have hmul : ((1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2)) * E2 =
          -((l - 1 - (p : ℝ)) * (ps * (1 + l ^ 2) - (l - 1))) := by
        simp only [proj]
        rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hE2_l)]
        simp only [E2]; ring
      rw [← neg_div, eq_div_iff (ne_of_gt hE2_l)]
      exact hmul
    rw [hfac, abs_neg]
    have hnum_nn : 0 ≤ (l - 1 - (p : ℝ)) * (ps * (1 + l ^ 2) - (l - 1)) := by
      apply mul_nonneg (by linarith)
      nlinarith [hps.1]
    rw [abs_of_nonneg (div_nonneg hnum_nn (le_of_lt hE2_l)), div_le_iff₀ hE2_l]
    have h1 : (l - 1 - (p : ℝ)) ≤ l := by linarith
    have h2 : ps * (1 + l ^ 2) - (l - 1) ≤ 4 * l * (l ^ 2 - l + 1) := by nlinarith [hps.2]
    have h3 : (l - 1 - (p : ℝ)) * (ps * (1 + l ^ 2) - (l - 1)) ≤ l * (4 * l * (l ^ 2 - l + 1)) :=
      mul_le_mul h1 h2 (by nlinarith [hps.1]) (by linarith)
    simp only [E2]; linarith only [h3]
  have hrare_id :
      ωR L ε * ((sumR0 L + ps * sumR1 L) - proj * (sumR0 L + (l - 1) * sumR1 L + l * sumR2 L)) =
      -(-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
        (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε := by
    rw [hωR_eq, hS0, hS1, hS2]
    set q := l ^ 2 - l + 1
    have hq : q ≠ 0 := ne_of_gt hE2''
    have hlne : l ≠ 0 := ne_of_gt hl0
    simp only [proj, E2]
    change (ε / l ^ 2) * ((l * (l - 1) / 2 + ps * ((l - 1) * l * (l + 1) / 3)) -
        (1 + ps * (l - 1)) / (2 * q) * (l * (l - 1) / 2 + (l - 1) * ((l - 1) * l * (l + 1) / 3) +
          l * ((l - 1) * l * (l + 1) / 6))) =
      -(-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
        (12 * q) / l ^ 2) * ε
    field_simp [hq, hlne]
    simp only [q]
    ring
  generalize rareG0 L ε w = r0 at hr0 ⊢
  generalize rareG1 L ε w = r1 at hr1 ⊢
  generalize rareG2 L ε w = r2 at hr2 ⊢
  generalize sumR0 L = S0 at hr0 hrare_id
  generalize sumR1 L = S1 at hr1 hrare_id
  generalize sumR2 L = S2 at hr2 hrare_id
  generalize ωR L ε = wR at hr0 hr1 hr2 hrare_id
  have hstep :
      (w.1 + η * (ωC L ε * endS0 L w + r0) + ps * (w.2.1 + η * (ωC L ε * endS1 L w + r1)) -
        proj * (w.1 + η * (ωC L ε * endS0 L w + r0) +
          (l - 1) * (w.2.1 + η * (ωC L ε * endS1 L w + r1)) +
          l * (w.2.2 + η * (ωC L ε * (l * endS0 L w) + r2)))) -
      (w.1 + ps * w.2.1 - proj * (w.1 + (l - 1) * w.2.1 + l * w.2.2)) =
      η * (ωC L ε * ((endS0 L w + ps * endS1 L w) -
          proj * (endS0 L w + (l - 1) * endS1 L w + l * (l * endS0 L w))) +
        ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2))) := by ring
  rw [hstep, hend_cancel]
  generalize (∑ p ∈ range (L - 1), ((1 + ps * (p : ℝ)) - proj * (1 + (l - 1) * (p : ℝ) + l ^ 2)) *
        sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2)) = esum at hend_abs ⊢
  generalize (∑ p ∈ range (L - 1), sigm (w.1 + (p : ℝ) * w.2.1 + l * w.2.2)) = qSub at hend_abs ⊢
  generalize ωC L ε = wC at hωC ⊢
  have hrare_abs :
      |((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) -
        (-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
          (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε| ≤
      3 * l ^ 2 * ε * Real.exp (-M) := by
    have hrew :
        ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) -
          (-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
            (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε =
        (1 - proj) * (r0 + wR * S0) +
          (ps - proj * (l - 1)) * (r1 + wR * S1) -
          (proj * l) * (r2 + wR * S2) := by
      calc ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) -
            (-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
              (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε
          = ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) +
            (-(-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
              (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε) := by ring
        _ = ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) +
            wR * ((S0 + ps * S1) - proj * (S0 + (l - 1) * S1 + l * S2)) := by rw [← hrare_id]
        _ = (1 - proj) * (r0 + wR * S0) +
            (ps - proj * (l - 1)) * (r1 + wR * S1) -
            (proj * l) * (r2 + wR * S2) := by ring
    rw [hrew]
    have h1 : |(1 - proj) * (r0 + wR * S0)| ≤ ε * Real.exp (-M) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hproj_le])]
      have h1m : 1 - proj ≤ 1 := by linarith only [hproj_nn]
      calc (1 - proj) * |r0 + wR * S0|
          ≤ 1 * (ε * Real.exp (-M)) := mul_le_mul h1m hr0 (abs_nonneg _) (by norm_num)
        _ = ε * Real.exp (-M) := one_mul _
    have h2 : |(ps - proj * (l - 1)) * (r1 + wR * S1)| ≤ l ^ 2 * ε * Real.exp (-M) := by
      rw [abs_mul]
      have hab : |ps - proj * (l - 1)| ≤ l := by
        rw [abs_le]; constructor <;> nlinarith only [hps.1, hps.2, hproj_nn, hproj_le, hl]
      calc |ps - proj * (l - 1)| * |r1 + wR * S1|
          ≤ l * (l * ε * Real.exp (-M)) := mul_le_mul hab hr1 (abs_nonneg _) (by linarith only [hl])
        _ = l ^ 2 * ε * Real.exp (-M) := by ring
    have h3 : |(proj * l) * (r2 + wR * S2)| ≤ l ^ 2 * ε * Real.exp (-M) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hproj_nn (le_of_lt hl0))]
      calc (proj * l) * |r2 + wR * S2|
          ≤ (1 * l) * (l * ε * Real.exp (-M)) :=
            mul_le_mul (by nlinarith only [hproj_le, hl0]) hr2 (abs_nonneg _) (by linarith only [hl0])
        _ = l ^ 2 * ε * Real.exp (-M) := by ring
    have htri := abs_sub ((1 - proj) * (r0 + wR * S0) + (ps - proj * (l - 1)) * (r1 + wR * S1))
      ((proj * l) * (r2 + wR * S2))
    have htri2 := abs_add_le ((1 - proj) * (r0 + wR * S0)) ((ps - proj * (l - 1)) * (r1 + wR * S1))
    have hl2 : (1 : ℝ) ≤ l ^ 2 := by nlinarith only [hl]
    have heem : 0 ≤ ε * Real.exp (-M) := by positivity
    have h1l2 := mul_le_mul_of_nonneg_right hl2 heem
    linarith only [htri, htri2, h1, h2, h3, h1l2]
  have htot :
      η * (wC * esum + ((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2))) -
      -(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
        (12 * (l ^ 2 - l + 1)) / l ^ 2 * η * ε =
      η * (wC * esum) +
      η * (((r0 + ps * r1) - proj * (r0 + (l - 1) * r1 + l * r2)) -
        (-(l * (l - 1) * ((3 * l ^ 2 - 7 * l + 5) + ps * (l ^ 3 + 2 * l ^ 2 + 5))) /
          (12 * (l ^ 2 - l + 1)) / l ^ 2) * ε) := by ring
  rw [htot]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_of_pos hη, abs_mul, abs_of_nonneg hωC, abs_mul, abs_of_pos hη]
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hend_abs hωC) (le_of_lt hη)
  have h2 := mul_le_mul_of_nonneg_left hrare_abs (le_of_lt hη)
  have h12 := add_le_add h1 h2
  have heq : η * (wC * (2 * l ^ 2 * qSub)) + η * (3 * l ^ 2 * ε * Real.exp (-M)) =
      η * wC * (2 * l ^ 2) * qSub + 3 * l ^ 2 * η * ε * Real.exp (-M) := by ring
  rw [heq] at h12
  exact h12

/-! ### Part II-B: Exact Parameter Dictionary, `N = 0` Tail Law, and Chamber Jacobian Determinant -/

/-- ReLU activation `φ(z) = max 0 z` and discrete backprop derivative `φ'(z) = 1_{z > 0}`. -/
def relu (z : ℝ) : ℝ := max 0 z
def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

lemma relu_mul_pos {σ z : ℝ} (hσ : 0 < σ) : relu (σ * z) = σ * relu z := by
  unfold relu
  rw [mul_max_of_nonneg _ _ (le_of_lt hσ), mul_zero]

lemma reluDeriv_mul_pos {σ z : ℝ} (hσ : 0 < σ) : reluDeriv (σ * z) = reluDeriv z := by
  unfold reluDeriv
  have h : 0 < σ * z ↔ 0 < z := mul_pos_iff_of_pos_left hσ
  simp [h]

/-- A finite weighted dataset of `n` inputs `x : Fin n → Fin 3 → ℝ`, labels `y : Fin n → ℝ`,
    weights `ω : Fin n → ℝ`. -/
structure Dataset (n : ℕ) where
  x : Fin n → Fin 3 → ℝ
  y : Fin n → ℝ
  ω : Fin n → ℝ

def dot3 (u v : Fin 3 → ℝ) : ℝ := ∑ d : Fin 3, u d * v d

lemma dot3_smul_left (σ : ℝ) (u v : Fin 3 → ℝ) :
    dot3 (fun d => σ * u d) v = σ * dot3 u v := by
  unfold dot3
  rw [Finset.mul_sum]
  congr 1; ext d; ring

/-- Two-layer ReLU network `f_θ(x) = ∑_{j} a_j φ(u_j · x)` with `θ = (a, u)`. -/
def netEval {m : ℕ} (a : Fin m → ℝ) (u : Fin m → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin m, a j * relu (dot3 (u j) x)

lemma netEval_scale {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ta : Fin m → ℝ) (tu : Fin m → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    netEval (fun j => σ * ta j) (fun j d => σ * tu j d) x = σ ^ 2 * netEval ta tu x := by
  unfold netEval
  rw [Finset.mul_sum]
  congr 1; ext j
  rw [dot3_smul_left, relu_mul_pos hσ]
  ring

/-- One discrete GD step in standard parameterization `(a, u)` with step `η_std`. -/
def twoLayerStep {m n : ℕ} (D : Dataset n) (η : ℝ)
    (state : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) :
    (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) :=
  let (a, u) := state
  let q := fun i : Fin n => 1 / (1 + Real.exp (D.y i * netEval a u (D.x i)))
  (fun j => a j + η * ∑ i : Fin n, D.ω i * D.y i * q i * relu (dot3 (u j) (D.x i)),
   fun j d => u j d + η * ∑ i : Fin n, D.ω i * D.y i * q i * a j * reluDeriv (dot3 (u j) (D.x i)) * D.x i d)

/-- One discrete GD step in rescaled coordinates `(\tilde a, \tilde u) = (a/σ, u/σ)`:
    by the chain rule `∇_θ L(σ θ̃) = σ⁻¹ ∇_{θ̃} L(σ θ̃)`, the step on `θ̃` has prefactor `η_std / σ²`
    multiplying `∇_{θ̃} L(σ² f_{θ̃})`, which simplifies to `η_std` times the unscaled gradient of `f_{θ̃}`
    evaluated at logits `σ² f_{θ̃}`. -/
def twoLayerStepRescaled {m n : ℕ} (D : Dataset n) (σ η : ℝ)
    (state : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) :
    (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) :=
  let (ta, tu) := state
  let q := fun i : Fin n => 1 / (1 + Real.exp (D.y i * (σ ^ 2 * netEval ta tu (D.x i))))
  (fun j => ta j + (η / σ ^ 2) * (σ ^ 2 * ∑ i : Fin n, D.ω i * D.y i * q i * relu (dot3 (tu j) (D.x i))),
   fun j d => tu j d + (η / σ ^ 2) * (σ ^ 2 * ∑ i : Fin n, D.ω i * D.y i * q i * ta j * reluDeriv (dot3 (tu j) (D.x i)) * D.x i d))

/-- Exact Parameter Dictionary Theorem: for every `m, n, σ > 0, η` and EVERY discrete step `k ≥ 0`,
    standard GD from `(σ ta₀, σ tu₀)` with step `η` equals `σ` times the rescaled iteration
    `twoLayerStepRescaled D σ η` (carrying the exact chain-rule factor `η / σ²`). -/
theorem twoLayer_rescaled_gd_equiv {m n : ℕ} (D : Dataset n) {σ : ℝ} (hσ : 0 < σ) (η : ℝ)
    (ta₀ : Fin m → ℝ) (tu₀ : Fin m → Fin 3 → ℝ) (k : ℕ) :
    let scale := fun (s : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) =>
      (fun j => σ * s.1 j, fun j d => σ * s.2 j d)
    (twoLayerStep D η)^[k] (scale (ta₀, tu₀)) =
      scale ((twoLayerStepRescaled D σ η)^[k] (ta₀, tu₀)) := by
  intro scale
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    set s := (twoLayerStepRescaled D σ η)^[k] (ta₀, tu₀)
    rcases s with ⟨ta, tu⟩
    have hσne : σ ≠ 0 := ne_of_gt hσ
    have hσ2ne : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσne
    simp only [scale, twoLayerStep, twoLayerStepRescaled]
    refine Prod.ext ?_ ?_
    · funext j
      simp only [netEval_scale hσ, dot3_smul_left, relu_mul_pos hσ]
      rw [← mul_assoc (η / σ ^ 2), div_mul_cancel₀ _ hσ2ne, mul_add]
      congr 1
      rw [← mul_assoc, mul_comm σ η, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    · funext j d
      simp only [netEval_scale hσ, dot3_smul_left, reluDeriv_mul_pos hσ]
      rw [← mul_assoc (η / σ ^ 2), div_mul_cancel₀ _ hσ2ne, mul_add]
      congr 1
      rw [← mul_assoc, mul_comm σ η, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring

/-- Exact `t → 0⁺` chamber Jacobian block determinant:
    For any `v : Fin 3 → ℝ`, the `4 × 4` block matrix `B(η, v) = [[1, -η vᵀ], [-η v, I₃]]`
    has determinant `1 - η² ‖v‖²`, which is strictly positive whenever `η² ‖v‖² < 1`. -/
def chamberBlock (η : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => -η * v 0
    | 0, 2 => -η * v 1
    | 0, 3 => -η * v 2
    | 1, 0 => -η * v 0
    | 2, 0 => -η * v 1
    | 3, 0 => -η * v 2
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

theorem chamberBlock_det (η : ℝ) (v : Fin 3 → ℝ) :
    (chamberBlock η v).det = 1 - η ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, chamberBlock,
    Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h0 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have h1 : (Fin.succ (2 : Fin 3)).1 = 3 := rfl
  have h2 : (Fin.succAbove (0 : Fin 4) 0).1 = 1 := rfl
  have h3 : (Fin.succAbove (0 : Fin 4) 1).1 = 2 := rfl
  have h4 : (Fin.succAbove (0 : Fin 4) 2).1 = 3 := rfl
  have h5 : (Fin.succAbove (1 : Fin 4) 0).1 = 0 := rfl
  have h6 : (Fin.succAbove (1 : Fin 4) 1).1 = 2 := rfl
  have h7 : (Fin.succAbove (1 : Fin 4) 2).1 = 3 := rfl
  have h8 : (Fin.succAbove (2 : Fin 4) 0).1 = 0 := rfl
  have h9 : (Fin.succAbove (2 : Fin 4) 1).1 = 1 := rfl
  have h10 : (Fin.succAbove (2 : Fin 4) 2).1 = 3 := rfl
  have h11 : (Fin.succAbove (3 : Fin 4) 0).1 = 0 := rfl
  have h12 : (Fin.succAbove (3 : Fin 4) 1).1 = 1 := rfl
  have h13 : (Fin.succAbove (3 : Fin 4) 2).1 = 2 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13]
  ring

theorem chamberBlock_det_pos {L : ℕ} {η : ℝ}
    (hη_small : η ^ 2 * (1 + 2 * (L : ℝ) ^ 2) < 4)
    (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ (1 + 2 * (L : ℝ) ^ 2) / 4) :
    0 < (chamberBlock η v).det := by
  rw [chamberBlock_det]
  have h1 : η ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ≤ η ^ 2 * ((1 + 2 * (L : ℝ) ^ 2) / 4) :=
    mul_le_mul_of_nonneg_left hv (sq_nonneg η)
  linarith

/-- Exact `N = 0` initialization tail law:
    For every `L ≥ 4, m ≥ 1, σ > 0`, under independent `N(0, σ²)` initialization of all `4m`
    parameters, `Pr(f_{θ₀}(x*) ≥ 0) = 1/2 + 2^{-(m+1)}` (and `Pr(f_{θ₀}(x*) < 0) = 1/2 - 2^{-(m+1)}`). -/
lemma gaussianReal_Iic_zero {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Iic 0) = 1 / 2 := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
    have : ((σ ^ 2).toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ (le_of_lt hpos)] at this
    linarith
  have hneg_eq : Measure.map (Neg.neg : ℝ → ℝ) (gaussianReal 0 (σ ^ 2).toNNReal) =
      gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [gaussianReal_map_neg, neg_zero]
  have h0 : gaussianReal 0 (σ ^ 2).toNNReal ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton 0)]
    simp [Measure.restrict_singleton]
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  have hneg_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
    ext x; simp
  have hIio : gaussianReal 0 (σ ^ 2).toNNReal (Set.Iio 0) =
      gaussianReal 0 (σ ^ 2).toNNReal (Set.Ioi 0) := by
    rw [← hneg_eq, Measure.map_apply measurable_neg measurableSet_Ioi, hneg_pre, hneg_eq]
  have hIic_eq : gaussianReal 0 (σ ^ 2).toNNReal (Set.Iic 0) =
      gaussianReal 0 (σ ^ 2).toNNReal (Set.Iio 0) := by
    have : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
    rw [this, measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton 0), h0, add_zero]
  have hsum : (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Iic 0) +
      (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Ioi 0) = 1 := by
    have hU : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) := Set.Iic_disjoint_Ioi le_rfl
    have h1 := measureReal_union hdisj measurableSet_Ioi (μ := gaussianReal 0 (σ ^ 2).toNNReal)
    rw [hU, probReal_univ] at h1
    linarith
  have heq : (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Iic 0) =
      (gaussianReal 0 (σ ^ 2).toNNReal).real (Set.Ioi 0) := by
    simp only [Measure.real, hIic_eq, hIio]
  linarith

/-- Nonzero linear functional on a product of centered nondegenerate Gaussians has null zero set
    and probability `1/2` of being `≤ 0` (and `1/2` of being `≥ 0`). -/
lemma pi_gaussian_neg_preserves {ι : Type*} [Fintype ι] {σ : ℝ} :
    Measure.map (fun x : ι → ℝ => fun i => -x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal)) =
    Measure.pi (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal) := by
  have h1 : (fun _ : ι => Measure.map (Neg.neg : ℝ → ℝ) (gaussianReal 0 (σ ^ 2).toNNReal)) =
      (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal) := by
    ext _; rw [gaussianReal_map_neg, neg_zero]
  have h2 := (Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal)
    (f := fun _ : ι => (Neg.neg : ℝ → ℝ)) (fun _ => measurable_neg.aemeasurable))
  rw [h2, h1]

lemma gaussianReal_singleton_zero {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    gaussianReal 0 (σ ^ 2).toNNReal ({c} : Set ℝ) = 0 := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    intro h
    have hpos : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
    have : ((σ ^ 2).toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal _ (le_of_lt hpos)] at this
    linarith
  rw [gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton c)]
  simp [Measure.restrict_singleton]

lemma pi_gaussian_linear_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (c : ι → ℝ) (hc : ∃ i₀, c i₀ ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal)
      {x : ι → ℝ | ∑ i : ι, x i * c i = 0} = 0 := by
  rcases hc with ⟨i₀, hi₀⟩
  let ν : Measure ℝ := gaussianReal 0 (σ ^ 2).toNNReal
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun i => i ≠ i₀)
  let μ := Measure.pi (fun _ : ι => ν)
  let μ1 := Measure.pi (fun _ : {i : ι // i ≠ i₀} => ν)
  let μ2 := Measure.pi (fun _ : {i : ι // ¬ i ≠ i₀} => ν)
  have hmp : MeasurePreserving e μ (μ1.prod μ2) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (fun i => i ≠ i₀)
  have hmeas : MeasurableSet {x : ι → ℝ | ∑ i : ι, x i * c i = 0} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const))
      continuous_const |>.measurableSet
  change μ {x : ι → ℝ | ∑ i : ι, x i * c i = 0} = 0
  have hpre : e ⁻¹' (e.symm ⁻¹' {x : ι → ℝ | ∑ i : ι, x i * c i = 0}) =
      {x : ι → ℝ | ∑ i : ι, x i * c i = 0} := by
    ext x; simp
  rw [← hpre, hmp.measure_preimage (e.symm.measurable hmeas).nullMeasurableSet]
  rw [Measure.prod_apply (e.symm.measurable hmeas)]
  have hzero : ∀ y : {i : ι // i ≠ i₀} → ℝ,
      μ2 (Prod.mk y ⁻¹' (e.symm ⁻¹' {x : ι → ℝ | ∑ i : ι, x i * c i = 0})) = 0 := by
    intro y
    let _ : Unique {i : ι // ¬ i ≠ i₀} :=
      { default := ⟨i₀, not_not.mpr rfl⟩
        uniq := fun ⟨j, hj⟩ => Subtype.ext (not_not.mp hj) }
    let e1 : ({i : ι // ¬ i ≠ i₀} → ℝ) ≃ᵐ ℝ :=
      MeasurableEquiv.piUnique (fun _ : {i : ι // ¬ i ≠ i₀} => ℝ)
    have hmp1 : MeasurePreserving e1 μ2 ν :=
      MeasureTheory.measurePreserving_piUnique (fun _ : {i : ι // ¬ i ≠ i₀} => ν)
    have hsub : Prod.mk y ⁻¹' (e.symm ⁻¹' {x : ι → ℝ | ∑ i : ι, x i * c i = 0}) ⊆
        e1 ⁻¹' { -(∑ j : {i : ι // i ≠ i₀}, y j * c j.1) / c i₀ } := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz ⊢
      have hsum : ∑ i : ι, e.symm (y, z) i * c i =
          e.symm (y, z) i₀ * c i₀ + ∑ j : {i : ι // i ≠ i₀}, y j * c j.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        refine (Finset.sum_nbij (fun j : {i : ι // i ≠ i₀} => j.1) ?_ ?_ ?_ ?_).symm
        · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          have : e.symm (y, z) j.1 = y j := by
            simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, j.2]
          rw [this]
      rw [hsum] at hz
      have hval : e.symm (y, z) i₀ = e1 z := by
        simp [e, e1, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
        rfl
      rw [hval] at hz
      field_simp [hi₀]
      linarith
    have hle := measure_mono (μ := μ2) hsub
    rw [hmp1.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
        gaussianReal_singleton_zero hσ] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hzero' : ∀ y : {i : ι // i ≠ i₀} → ℝ,
      μ2 {a | ∑ i, e.symm (y, a) i * c i = 0} = 0 := hzero
  trans (∫⁻ _ : {i : ι // i ≠ i₀} → ℝ, (0 : ENNReal) ∂μ1)
  · exact lintegral_congr hzero'
  · exact lintegral_zero

lemma pi_gaussian_linear_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : 0 < σ)
    (c : ι → ℝ) (hc : ∃ i₀, c i₀ ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal)
      {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} = 1 / 2 := by
  let μ := Measure.pi (fun _ : ι => gaussianReal 0 (σ ^ 2).toNNReal)
  have hneg : Measure.map (fun x : ι → ℝ => fun i => -x i) μ = μ := pi_gaussian_neg_preserves
  have h0 : μ {x : ι → ℝ | ∑ i : ι, x i * c i = 0} = 0 := pi_gaussian_linear_eq_zero hσ c hc
  have hm_pos : MeasurableSet {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} :=
    isOpen_lt continuous_const
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)) |>.measurableSet
  have hm_neg : MeasurableSet {x : ι → ℝ | ∑ i : ι, x i * c i < 0} :=
    isOpen_lt (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const))
      continuous_const |>.measurableSet
  have hm_zero : MeasurableSet {x : ι → ℝ | ∑ i : ι, x i * c i = 0} :=
    isClosed_eq (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const))
      continuous_const |>.measurableSet
  have hneg_eq : μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} =
      μ {x : ι → ℝ | ∑ i : ι, x i * c i < 0} := by
    have hpre : (fun x : ι → ℝ => fun i => -x i) ⁻¹' {x | 0 < ∑ i, x i * c i} =
        {x | ∑ i, x i * c i < 0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, neg_mul, Finset.sum_neg_distrib, neg_pos]
    calc μ {x | 0 < ∑ i, x i * c i}
        = Measure.map (fun x : ι → ℝ => fun i => -x i) μ {x | 0 < ∑ i, x i * c i} := by rw [hneg]
      _ = μ ((fun x : ι → ℝ => fun i => -x i) ⁻¹' {x | 0 < ∑ i, x i * c i}) :=
          Measure.map_apply (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).neg)) hm_pos
      _ = μ {x | ∑ i, x i * c i < 0} := by rw [hpre]
  have hsplit : {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} =
      {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} ∪ {x : ι → ℝ | ∑ i : ι, x i * c i = 0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact le_iff_lt_or_eq.trans (by tauto)
  have hdisj1 : Disjoint {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} {x : ι → ℝ | ∑ i : ι, x i * c i = 0} :=
    Set.disjoint_left.mpr fun x hx1 hx2 => ne_of_gt hx1 hx2
  have hnonneg_eq : μ {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} =
      μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} := by
    rw [hsplit, measure_union hdisj1 hm_zero, h0, add_zero]
  have huniv : {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} ∪ {x : ι → ℝ | ∑ i : ι, x i * c i < 0} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_or_gt 0 _
  have hdisj2 : Disjoint {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} {x : ι → ℝ | ∑ i : ι, x i * c i < 0} :=
    Set.disjoint_left.mpr fun x (hx1 : 0 ≤ ∑ i : ι, x i * c i) (hx2 : ∑ i : ι, x i * c i < 0) =>
      not_lt_of_ge hx1 hx2
  have htot : μ {x : ι → ℝ | 0 ≤ ∑ i : ι, x i * c i} +
      μ {x : ι → ℝ | ∑ i : ι, x i * c i < 0} = 1 := by
    rw [← measure_union hdisj2 hm_neg, huniv, measure_univ]
  rw [hnonneg_eq, ← hneg_eq] at htot
  have hfin : μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} ≠ ⊤ := measure_ne_top μ _
  rw [hnonneg_eq]
  -- `a + a = 1` in `ℝ≥0∞` implies `a = 1 / 2`
  have h2 : (2 : ENNReal) * μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i} = 1 := by
    rw [two_mul]; exact htot
  calc μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i}
      = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * μ {x : ι → ℝ | 0 < ∑ i : ι, x i * c i}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = (2 : ENNReal)⁻¹ * 1 := by rw [h2]
    _ = 1 / 2 := by rw [mul_one, one_div]

/-- Exact `N = 0` initialization tail law (and universal upper bound for all `N ≥ 0`):
    Under independent `N(0, σ²)` initialization of `a : Fin m → ℝ` and `u : Fin m → Fin 3 → ℝ`,
    for EVERY `L ≥ 4`, `m ≥ 1`, `σ > 0`, and probe `x* = (1, p*, 0)`,
    `Pr(f_{θ₀}(x*) ≥ 0) = 1/2 + 2^{-(m + 1)}`. -/
theorem twoLayer_init_tail_exact (L m : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let ν : Measure ℝ := gaussianReal 0 (σ ^ 2).toNNReal
    let μa : Measure (Fin m → ℝ) := Measure.pi (fun _ => ν)
    let μu : Measure (Fin m → Fin 3 → ℝ) := Measure.pi (fun _ => Measure.pi (fun _ => ν))
    let xStar : Fin 3 → ℝ := ![1, (pStar L : ℝ), 0]
    (μu.prod μa).real {ua | 0 ≤ netEval ua.2 ua.1 xStar} = 1 / 2 + 1 / (2 : ℝ) ^ (m + 1) := by
  intro ν μa μu xStar
  have hmeas : MeasurableSet {ua : (Fin m → Fin 3 → ℝ) × (Fin m → ℝ) | 0 ≤ netEval ua.2 ua.1 xStar} := by
    refine isClosed_le continuous_const ?_ |>.measurableSet
    unfold netEval relu dot3
    fun_prop
  have hprod : (μu.prod μa) {ua | 0 ≤ netEval ua.2 ua.1 xStar} =
      ∫⁻ u, μa {a | 0 ≤ netEval a u xStar} ∂μu := by
    rw [Measure.prod_apply hmeas]
    rfl
  let E_dead : Set (Fin m → Fin 3 → ℝ) := {u | ∀ j : Fin m, dot3 (u j) xStar ≤ 0}
  have hm_dead : MeasurableSet E_dead := by
    have hE : E_dead = ⋂ j : Fin m, {u : Fin m → Fin 3 → ℝ | dot3 (u j) xStar ≤ 0} := by
      ext u; simp [E_dead]
    rw [hE]
    exact MeasurableSet.iInter (fun j =>
      isClosed_le (by unfold dot3; fun_prop) continuous_const |>.measurableSet)
  have hslice : ∀ u : Fin m → Fin 3 → ℝ,
      μa {a | 0 ≤ netEval a u xStar} = E_dead.indicator (fun _ => (1 : ENNReal)) u +
        E_deadᶜ.indicator (fun _ => (1 / 2 : ENNReal)) u := by
    intro u
    by_cases hu : u ∈ E_dead
    · rw [Set.indicator_of_mem hu, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu), add_zero]
      have hall : {a : Fin m → ℝ | 0 ≤ netEval a u xStar} = Set.univ := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        unfold netEval relu
        have h0 : ∀ j : Fin m, a j * max 0 (dot3 (u j) xStar) = 0 := fun j => by
          rw [max_eq_left (hu j), mul_zero]
        simp [h0]
      rw [hall, measure_univ]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem (Set.mem_compl hu), zero_add]
      have hex : ∃ j₀ : Fin m, relu (dot3 (u j₀) xStar) ≠ 0 := by
        simp only [E_dead, Set.mem_ofPred_eq, not_forall, not_le] at hu
        rcases hu with ⟨j₀, hj₀⟩
        exact ⟨j₀, by unfold relu; rw [max_eq_right (le_of_lt hj₀)]; exact ne_of_gt hj₀⟩
      exact pi_gaussian_linear_nonneg hσ (fun j => relu (dot3 (u j) xStar)) hex
  have hdead_prob : μu E_dead = (1 / 2 : ENNReal) ^ m := by
    have hpi : E_dead = Set.univ.pi (fun _ : Fin m => {v : Fin 3 → ℝ | dot3 v xStar ≤ 0}) := by
      ext u; simp [E_dead]
    rw [hpi, Measure.pi_pi]
    have hone : Measure.pi (fun _ : Fin 3 => ν) {v : Fin 3 → ℝ | dot3 v xStar ≤ 0} = 1 / 2 := by
      have hneg_set : {v : Fin 3 → ℝ | dot3 v xStar ≤ 0} =
          {v : Fin 3 → ℝ | 0 ≤ ∑ d : Fin 3, v d * (-xStar d)} := by
        ext v
        simp only [Set.mem_ofPred_eq, dot3, mul_neg, Finset.sum_neg_distrib, neg_nonneg]
      rw [hneg_set]
      exact pi_gaussian_linear_nonneg hσ (fun d => -xStar d) ⟨0, by simp [xStar]⟩
    simp [hone]
  have hcompl_prob : μu E_deadᶜ = 1 - (1 / 2 : ENNReal) ^ m := by
    rw [measure_compl hm_dead (measure_ne_top μu _), measure_univ, hdead_prob]
  have hval : (μu.prod μa) {ua | 0 ≤ netEval ua.2 ua.1 xStar} =
      (1 / 2 : ENNReal) ^ m + (1 / 2 : ENNReal) * (1 - (1 / 2 : ENNReal) ^ m) := by
    rw [hprod]
    simp_rw [hslice]
    rw [lintegral_add_left (measurable_const.indicator hm_dead),
        lintegral_indicator_const hm_dead, lintegral_indicator_const hm_dead.compl,
        one_mul, hdead_prob, hcompl_prob]
  rw [Measure.real, hval]
  have hle : (1 / 2 : ENNReal) ^ m ≤ 1 := by
    calc (1 / 2 : ENNReal) ^ m ≤ (1 : ENNReal) ^ m := by gcongr; norm_num
      _ = 1 := one_pow m
  have hne : (1 / 2 : ENNReal) ^ m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [ENNReal.toReal_add hne (ENNReal.mul_ne_top (by norm_num) (ENNReal.sub_ne_top ENNReal.one_ne_top)),
      ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top,
      ENNReal.toReal_pow, ENNReal.toReal_one]
  have hhalf : (1 / 2 : ENNReal).toReal = 1 / 2 := by norm_num
  rw [hhalf]
  simp only [one_div, inv_pow]
  ring

end MAISO84

#print axioms MAISO84.rare_sums_exact
#print axioms MAISO84.endpoint_orthogonality
#print axioms MAISO84.phase1_gd_invariant
#print axioms MAISO84.projected_velocities_exact
#print axioms MAISO84.rare_margins_positive_at_crossing
#print axioms MAISO84.chebyshev_weighted_sum
#print axioms MAISO84.discrete_geom_exp_sum
#print axioms MAISO84.rare_grad_sharp_bounds
#print axioms MAISO84.phase2a_chebyshev_step
#print axioms MAISO84.phase2b_beta_step
#print axioms MAISO84.phase2b_probe_proj_step
#print axioms MAISO84.dead_gate_box_frozen_and_positive
#print axioms MAISO84.dead_gate_gaussian_pos
#print axioms MAISO84.twoLayer_rescaled_gd_equiv
#print axioms MAISO84.chamberBlock_det
#print axioms MAISO84.chamberBlock_det_pos
#print axioms MAISO84.twoLayer_init_tail_exact

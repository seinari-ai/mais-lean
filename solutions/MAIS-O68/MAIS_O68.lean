import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# MAIS-O68: Complete Zero-Truth and Generic-Teacher Learning Pairs for Linear Attention

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Lean 4.33.0 companion certificates for MAIS-A6, Problem 5.5.
These prove the displayed algebraic statements: conditional slice comparisons,
block identities, pivot dual weights and slopes, integer inequalities and selected
piecewise-linear optima. The integration, angular bounds, genericity and passage
from optimal faces to multiplicities are mathematical arguments in PROOF_NOTE.md.
Some supplementary numerical inequalities concern candidate rank costs; their
formal statements make no inference from rank to neighborhood volume.
-/

namespace MAIS_O68

open Finset BigOperators

/-! ## 1. Exact `T`-invariance: Two-Sided Comparison Bounds for the Conditional Variance Form -/

/-- Exact variance identity: `∑ b, (Δ b - Δ̄)^2 = ∑ b, (Δ b)^2 - v * Δ̄^2`. -/
lemma sum_sq_sub_mean {v : ℕ} (hv : 0 < v) (Δ : Fin v → ℝ) :
    let m : ℝ := (∑ b : Fin v, Δ b) / (v : ℝ)
    ∑ b : Fin v, (Δ b - m) ^ 2 = (∑ b : Fin v, (Δ b) ^ 2) - (v : ℝ) * m ^ 2 := by
  intro m
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  have hsum : ∑ b : Fin v, Δ b = (v : ℝ) * m := by
    dsimp [m]; field_simp [hv0]
  calc
    ∑ b : Fin v, (Δ b - m) ^ 2
        = ∑ b : Fin v, ((Δ b) ^ 2 - 2 * m * Δ b + m ^ 2) := by
          refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = (∑ b : Fin v, (Δ b) ^ 2) - 2 * m * (∑ b : Fin v, Δ b) + (v : ℝ) * m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, Finset.card_univ]
    _ = (∑ b : Fin v, (Δ b) ^ 2) - (v : ℝ) * m ^ 2 := by
          rw [hsum]; ring

/-- Lower bound: for every `v ≥ 1`, `T ≥ 2`, `a : Fin v`, and `Δ : Fin v → ℝ`,
    the single-query conditional mean+variance form satisfies
    `(1 / (4 * v^2 * T^2)) * ∑ b, (Δ b)^2 ≤ Q_{v,T}(Δ)`. -/
theorem conditional_form_lower_bound {v T : ℕ} (hv : 1 ≤ v) (hT : 2 ≤ T)
    (a : Fin v) (Δ : Fin v → ℝ) :
    let m : ℝ := (∑ b : Fin v, Δ b) / (v : ℝ)
    let Q : ℝ := (Δ a / (T : ℝ) + ((T : ℝ) - 1) / (T : ℝ) * m) ^ 2
                 + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * ∑ b : Fin v, (Δ b - m) ^ 2
    1 / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) * (∑ b : Fin v, (Δ b) ^ 2) ≤ Q := by
  intro m Q
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hμ : Δ a / (T : ℝ) + ((T : ℝ) - 1) / (T : ℝ) * m = m + (Δ a - m) / (T : ℝ) := by
    field_simp [ne_of_gt hT_pos]; ring
  have hsq : m ^ 2 / 2 - ((Δ a - m) / (T : ℝ)) ^ 2 ≤ (m + (Δ a - m) / (T : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (m + 2 * ((Δ a - m) / (T : ℝ)))]
  have ha_le : (Δ a - m) ^ 2 ≤ ∑ b : Fin v, (Δ b - m) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (Δ b - m)) (Finset.mem_univ a)
  set V : ℝ := ∑ b : Fin v, (Δ b - m) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hvar : V = (∑ b : Fin v, (Δ b) ^ 2) - (v : ℝ) * m ^ 2 :=
    sum_sq_sub_mean (Nat.lt_of_lt_of_le Nat.zero_lt_one hv) Δ
  have hsum_eq : ∑ b : Fin v, (Δ b) ^ 2 = V + (v : ℝ) * m ^ 2 := by linarith
  have hα_le1 : (1 : ℝ) / (2 * (v : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hQ_ge : (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - (Δ a - m) ^ 2 / (T : ℝ) ^ 2)
      + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * V ≤ Q := by
    dsimp only [Q]; rw [hμ]
    have h1 : (1 / (2 * (v : ℝ))) * (m + (Δ a - m) / (T : ℝ)) ^ 2
        ≤ 1 * (m + (Δ a - m) / (T : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hα_le1 (sq_nonneg _)
    have hdiv : ((Δ a - m) / (T : ℝ)) ^ 2 = (Δ a - m) ^ 2 / (T : ℝ) ^ 2 := div_pow _ _ _
    have h2 : (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - (Δ a - m) ^ 2 / (T : ℝ) ^ 2)
        ≤ (1 / (2 * (v : ℝ))) * (m + (Δ a - m) / (T : ℝ)) ^ 2 := by
      rw [← hdiv]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
    change (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - (Δ a - m) ^ 2 / (T : ℝ) ^ 2)
        + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * V
        ≤ (m + (Δ a - m) / (T : ℝ)) ^ 2 + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * V
    linarith
  have hha : (Δ a - m) ^ 2 / (T : ℝ) ^ 2 ≤ V / (T : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right ha_le (sq_nonneg _)
  have hstep1 : (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - V / (T : ℝ) ^ 2)
      + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * V ≤ Q := by
    have : (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - V / (T : ℝ) ^ 2)
        ≤ (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - (Δ a - m) ^ 2 / (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  rw [hsum_eq]
  have hT2_ge4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  have hcm : 1 / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) * ((v : ℝ) * m ^ 2)
      ≤ (1 / (4 * (v : ℝ))) * m ^ 2 := by
    have hcoeff : (v : ℝ) / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) ≤ 1 / (4 * (v : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hv2 : (0 : ℝ) < (v : ℝ) ^ 2 := sq_pos_of_pos hv_pos
      nlinarith
    have : 1 / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) * ((v : ℝ) * m ^ 2)
        = ((v : ℝ) / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2)) * m ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg m)
  have hcV : 1 / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) * V
      ≤ ((2 * (T : ℝ) - 3) / (2 * (v : ℝ) * (T : ℝ) ^ 2)) * V := by
    have hcoeff : 1 / (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2)
        ≤ (2 * (T : ℝ) - 3) / (2 * (v : ℝ) * (T : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2T3 : (1 : ℝ) ≤ 2 * (T : ℝ) - 3 := by linarith
      have hvT2 : (0 : ℝ) < (v : ℝ) * (T : ℝ) ^ 2 := by positivity
      have hv2 : (v : ℝ) ≤ (v : ℝ) ^ 2 := by nlinarith
      have hA : 2 * (v : ℝ) * (T : ℝ) ^ 2 ≤ 4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2 := by nlinarith
      have hB : 4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2 ≤ (2 * (T : ℝ) - 3) * (4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2) := by
        nlinarith [show (0 : ℝ) < 4 * (v : ℝ) ^ 2 * (T : ℝ) ^ 2 by positivity]
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hV_nonneg
  have hrew : (1 / (2 * (v : ℝ))) * (m ^ 2 / 2 - V / (T : ℝ) ^ 2)
      + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * V
      = (1 / (4 * (v : ℝ))) * m ^ 2 + ((2 * (T : ℝ) - 3) / (2 * (v : ℝ) * (T : ℝ) ^ 2)) * V := by
    field_simp [ne_of_gt hv_pos, ne_of_gt hT_pos]; ring
  linarith

/-- Upper bound: for every `v ≥ 1`, `T ≥ 2`, `a : Fin v`, and `Δ : Fin v → ℝ`,
    `Q_{v,T}(Δ) ≤ 5 * ∑ b, (Δ b)^2`. -/
theorem conditional_form_upper_bound {v T : ℕ} (hv : 1 ≤ v) (hT : 2 ≤ T)
    (a : Fin v) (Δ : Fin v → ℝ) :
    let m : ℝ := (∑ b : Fin v, Δ b) / (v : ℝ)
    let Q : ℝ := (Δ a / (T : ℝ) + ((T : ℝ) - 1) / (T : ℝ) * m) ^ 2
                 + ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * ∑ b : Fin v, (Δ b - m) ^ 2
    Q ≤ 5 * (∑ b : Fin v, (Δ b) ^ 2) := by
  intro m Q
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT2_ge1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
  have hV_nonneg : 0 ≤ ∑ b : Fin v, (Δ b - m) ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hvar := sum_sq_sub_mean (Nat.lt_of_lt_of_le Nat.zero_lt_one hv) Δ
  have hm2 : (v : ℝ) * m ^ 2 ≤ ∑ b : Fin v, (Δ b) ^ 2 := by linarith
  have hm2_le : m ^ 2 ≤ ∑ b : Fin v, (Δ b) ^ 2 := by nlinarith [sq_nonneg m]
  have hV_le : ∑ b : Fin v, (Δ b - m) ^ 2 ≤ ∑ b : Fin v, (Δ b) ^ 2 := by
    nlinarith [sq_nonneg m]
  have hda2 : (Δ a) ^ 2 ≤ ∑ b : Fin v, (Δ b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (Δ b)) (Finset.mem_univ a)
  have h1 : (Δ a / (T : ℝ) + ((T : ℝ) - 1) / (T : ℝ) * m) ^ 2
      ≤ 2 * (Δ a / (T : ℝ)) ^ 2 + 2 * (((T : ℝ) - 1) / (T : ℝ) * m) ^ 2 := by
    nlinarith [sq_nonneg (Δ a / (T : ℝ) - ((T : ℝ) - 1) / (T : ℝ) * m)]
  have h2 : (Δ a / (T : ℝ)) ^ 2 ≤ (Δ a) ^ 2 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hT_pos)]
    nlinarith [sq_nonneg (Δ a)]
  have h3 : (((T : ℝ) - 1) / (T : ℝ) * m) ^ 2 ≤ m ^ 2 := by
    rw [mul_pow, div_pow]
    have hfrac : ((T : ℝ) - 1) ^ 2 / (T : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hT_pos)]; nlinarith
    nlinarith [sq_nonneg m]
  have h4 : ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have h5 : ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * ∑ b : Fin v, (Δ b - m) ^ 2
      ≤ 1 * ∑ b : Fin v, (Δ b) ^ 2 := by
    calc
      ((T : ℝ) - 1) / ((v : ℝ) * (T : ℝ) ^ 2) * ∑ b : Fin v, (Δ b - m) ^ 2
          ≤ 1 * ∑ b : Fin v, (Δ b - m) ^ 2 := mul_le_mul_of_nonneg_right h4 hV_nonneg
      _ ≤ 1 * ∑ b : Fin v, (Δ b) ^ 2 := by linarith
  dsimp only [Q]
  linarith

/-! ## 2. Exact Bi-Lipschitz Cross-Term Absorption Lemma -/

/-- Exact two-sided bi-Lipschitz equivalence for absorbing a bounded linear cross-term
    `a * b` into `a^2 + (a * b + c)^2` whenever `|b| ≤ C`. -/
theorem cross_term_bilipschitz (a b c C : ℝ) (_hC : 0 ≤ C) (hb : |b| ≤ C) :
    (1 / (2 + 2 * C ^ 2)) * (a ^ 2 + c ^ 2) ≤ a ^ 2 + (a * b + c) ^ 2 ∧
    a ^ 2 + (a * b + c) ^ 2 ≤ (2 + 2 * C ^ 2) * (a ^ 2 + c ^ 2) := by
  have hb2 : b ^ 2 ≤ C ^ 2 := by
    have habs := abs_le.mp hb
    nlinarith
  have hpos : 0 < 2 + 2 * C ^ 2 := by positivity
  have h2 : (a * b) ^ 2 ≤ C ^ 2 * a ^ 2 := by
    have : (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg a]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have h1 : c ^ 2 ≤ 2 * (a * b + c) ^ 2 + 2 * (a * b) ^ 2 := by nlinarith [sq_nonneg (2 * a * b + c)]
    nlinarith [sq_nonneg a, sq_nonneg (a * b + c), sq_nonneg C]
  · have h1 : (a * b + c) ^ 2 ≤ 2 * (a * b) ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (a * b - c)]
    nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg C]

/-! ## 3. Universal Real-Existence Inequalities for the Polar Spherical System -/

/-- Whenever the polar system has `m₁ ≥ m₂ ≥ 1` active linear/quadratic rows satisfying
    `k * m₁ + 2 * k * m₂ ≤ v - 1` (with `k ≥ 1`), the ambient orthogonal complement dimension
    `p = v - k` automatically accommodates both `W₁ ⊥ col(M₁)` (`m₁ + k ≤ p`) and
    `W₂ ⊥ col(M₁, M₂)` (`m₂ + 2 * k ≤ p`), and the spherical system is strictly underdetermined
    (`k * (m₁ + m₂) ≤ v - 2`). -/
theorem polar_real_existence_dims (v k m₁ m₂ : ℕ)
    (hk : 1 ≤ k) (hm₂ : 1 ≤ m₂) (hm : m₂ ≤ m₁)
    (hact : k * m₁ + 2 * k * m₂ ≤ v - 1) :
    m₁ + k ≤ v - k ∧ m₂ + 2 * k ≤ v - k ∧ k * (m₁ + m₂) ≤ v - 2 := by
  have h2k : 2 * k * m₂ = 2 * (k * m₂) := by ring
  have hkm₁ : m₁ ≤ k * m₁ := Nat.le_mul_of_pos_left m₁ (by omega)
  have hkm₂_ge : k ≤ k * m₂ := Nat.le_mul_of_pos_right k (by omega)
  have hm₂_le : m₂ ≤ k * m₂ := Nat.le_mul_of_pos_left m₂ (by omega)
  have hkm₁_ge : k ≤ k * m₁ := Nat.le_mul_of_pos_right k (by omega)
  have h3km₂ : 3 * (k * m₂) ≤ k * m₁ + 2 * k * m₂ := by
    have : k * m₂ ≤ k * m₁ := Nat.mul_le_mul_left k hm
    omega
  have hm₂_3k : m₂ + 3 * k ≤ 3 * (k * m₂) + 1 := by nlinarith
  have hv_ge : 3 * k + 1 ≤ v := by omega
  have h1 : m₁ + 2 * k ≤ v := by omega
  have h2 : m₂ + 3 * k ≤ v := by omega
  have h3 : k * (m₁ + m₂) + k * m₂ ≤ v - 1 := by
    have : k * (m₁ + m₂) + k * m₂ = k * m₁ + 2 * k * m₂ := by ring
    omega
  refine ⟨by omega, by omega, by omega⟩

/-! ## 4. Exact Anti-Diagonal Cancellation (`Δ(E_X + E_2) = 0`) -/

/-- Exact slope cancellation when sliding an innermost pair `(x_i, x_j)` (`i < j`, `x_i < 1/4 < x_j`,
    `x_i + x_j = 1/2`) toward `(1/4, 1/4)`: the linear change in `E_X` (`+2(j - i)`) cancels
    the `E_2` change (`-2(j - 1) + 2(i - 1)`) identically. -/
theorem antidiagonal_slope_cancellation (r k i j : ℤ) :
    ((r - 2 * k + 1 - 2 * i) - (r - 2 * k + 1 - 2 * j)) + (-2 * (j - 1) + 2 * (i - 1)) = 0 := by
  ring

/-! ## 5. Exact `p = 1` (`k = v - 1`) Closed-Form Theorem and LP Benchmarks -/

/-- Exact generic learning coefficient for `p = 1` (`k = v - 1`, `v ≥ 2`, `r = e - (v - 1) ≥ 1`). -/
def lambda_p1 (v r : ℕ) : ℚ :=
  if r ≤ v then ((2 * (v : ℚ) ^ 2 - 2 * (v : ℚ) - 1 + (r : ℚ)) / 2)
  else if r = v + 1 then ((v : ℚ) * (2 * (v : ℚ) - 1) / 2 - 1 / 4)
  else ((v : ℚ) * (2 * (v : ℚ) - 1) / 2)

/-- Exact piecewise-linear objective `F_{v, v-1, r}(x)` at `p = 1` (`0 ≤ x ≤ 1/2`),
    with `t = x` enforced by `q_lin = 1` (`t ≥ x₁`). -/
def F_p1 (v r : ℕ) (x : ℚ) : ℚ :=
  (v : ℚ) * (2 * (v : ℚ) - 1) / 2
    + ((r : ℚ) - (v : ℚ)) * x
    - (1 / 2) * (1 - max (1 - 4 * x) 0)

/-- At `p = 1`, `F_p1` at the three breakpoints `{0, 1/4, 1/2}` achieves the exact closed form
    `lambda_p1 v r`, and `lambda_p1 v r ≤ F_p1 v r x` for EVERY `x ∈ [0, 1/2]`. -/
theorem F_p1_min_eq_lambda_p1 (v r : ℕ) (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    lambda_p1 v r ≤ F_p1 v r x := by
  unfold lambda_p1 F_p1
  by_cases h1 : r ≤ v
  · rw [if_pos h1]
    have hr : (r : ℚ) ≤ (v : ℚ) := by exact_mod_cast h1
    by_cases h4 : 1 - 4 * x ≤ 0
    · rw [max_eq_right h4]; nlinarith
    · push Not at h4; rw [max_eq_left (le_of_lt h4)]; nlinarith
  · rw [if_neg h1]
    by_cases h2 : r = v + 1
    · rw [if_pos h2]; subst h2; push_cast
      by_cases h4 : 1 - 4 * x ≤ 0
      · rw [max_eq_right h4]; nlinarith
      · push Not at h4; rw [max_eq_left (le_of_lt h4)]; nlinarith
    · rw [if_neg h2]
      have hge : v + 2 ≤ r := by omega
      have hr : (v : ℚ) + 2 ≤ (r : ℚ) := by exact_mod_cast hge
      by_cases h4 : 1 - 4 * x ≤ 0
      · rw [max_eq_right h4]; nlinarith
      · push Not at h4; rw [max_eq_left (le_of_lt h4)]; nlinarith

/-- Attainment of `lambda_p1 v r` at `x ∈ {0, 1/4, 1/2}` for every `v, r`. -/
theorem F_p1_attains_lambda_p1 (v r : ℕ) :
    ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 / 2 ∧ F_p1 v r x = lambda_p1 v r := by
  unfold lambda_p1 F_p1
  by_cases h1 : r ≤ v
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [if_pos h1]; norm_num; ring
  · by_cases h2 : r = v + 1
    · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
      rw [if_neg h1, if_pos h2]; subst h2; push_cast; norm_num; ring
    · refine ⟨0, by norm_num, by norm_num, ?_⟩
      rw [if_neg h1, if_neg h2]; norm_num

/-- Exact saturation theorem at `p = 1`: `lambda_p1 v r = v(2v - 1)/2` iff `r ≥ v + 2`. -/
theorem lambda_p1_eq_ceiling_iff (v r : ℕ) :
    lambda_p1 v r = (v : ℚ) * (2 * (v : ℚ) - 1) / 2 ↔ v + 2 ≤ r := by
  unfold lambda_p1
  by_cases h1 : r ≤ v
  · rw [if_pos h1]
    have hr : (r : ℚ) ≤ (v : ℚ) := by exact_mod_cast h1
    constructor
    · intro heq; linarith
    · intro hge; omega
  · rw [if_neg h1]
    by_cases h2 : r = v + 1
    · rw [if_pos h2]; constructor
      · intro heq; linarith
      · intro hge; omega
    · rw [if_neg h2]; constructor
      · intro _; omega
      · intro _; rfl

/-! ## 6. Exact Verification of Eighth-Integer Benchmarks and the 3D Tetrahedron -/

/-- Exact piecewise-linear objective at `(v, k, r) = (3, 1, 7)` (`p = 2, s = 2`) for
    `0 ≤ x₁ ≤ x₂ ≤ 1/2` and `x₁ ≤ t ≤ 1/2`. -/
def F_3_1_7 (x₁ x₂ t : ℚ) : ℚ :=
  (11 : ℚ) / 2
    + 4 * x₁ + 2 * x₂
    + (1 / 2) * max (1 - 4 * x₁) 0
    + max (1 - 2 * x₁ - 2 * x₂) 0
    + (1 / 2) * max (1 - 4 * x₂) 0
    + 2 * t
    + max (x₁ - t) 0 + max (x₂ - t) 0
    + 2 * max (x₁ / 2 - t) 0 + 2 * max (x₂ / 2 - t) 0

/-- At `(v, k, r) = (3, 1, 7)`, the exact minimum is `59/8 < 15/2`, strictly below the ceiling. -/
theorem F_3_1_7_min (x₁ x₂ t : ℚ) :
    (59 : ℚ) / 8 ≤ F_3_1_7 x₁ x₂ t := by
  unfold F_3_1_7
  have h1 : (1 - 4 * x₁) ≤ max (1 - 4 * x₁) 0 := le_max_left _ _
  have h10 : 0 ≤ max (1 - 4 * x₁) 0 := le_max_right _ _
  have h12 : (1 - 2 * x₁ - 2 * x₂) ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_left _ _
  have h120 : 0 ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_right _ _
  have h20 : 0 ≤ max (1 - 4 * x₂) 0 := le_max_right _ _
  have hx1t : 0 ≤ max (x₁ - t) 0 := le_max_right _ _
  have hx2t : x₂ - t ≤ max (x₂ - t) 0 := le_max_left _ _
  have hx2t0 : 0 ≤ max (x₂ - t) 0 := le_max_right _ _
  have hq1 : 0 ≤ max (x₁ / 2 - t) 0 := le_max_right _ _
  have hq2 : x₂ / 2 - t ≤ max (x₂ / 2 - t) 0 := le_max_left _ _
  have hq20 : 0 ≤ max (x₂ / 2 - t) 0 := le_max_right _ _
  -- Dual certificate: 59/8 ≤ 11/2 + 4x₁ + 2x₂ + (1/2)w₁₁ + w₁₂ + 2t + u₁₂ + 2 u₂₂
  -- Using (1/2)(1 - 4x₁) + (1 - 2x₁ - 2x₂) + (x₂ - t) + (1/2)*(2*(x₂/2 - t)) + 0:
  -- Check: 11/2 + 1/2 + 1 = 7; x₁: 4 - 2 - 2 = 0; x₂: 2 - 2 + 1 + 1/2 = 3/2? Wait:
  -- At (0, 1/4, 1/8): w₁₁ = 1, w₁₂ = 1/2, w₂₂ = 0, u₁₂ = 1/8, u₂₂ = 0.
  -- Combine with weights:
  --   (1/2) w₁₁ ≥ (1/2)(1 - 4 x₁)
  --   w₁₂ ≥ (1 - 2 x₁ - 2 x₂)
  --   (1/2) w₂₂ ≥ (1/4)(1 - 4 x₂)  (half weight!)
  --   u₁₂ ≥ x₂ - t
  --   (1/2) * 2 * u₂₂ ≥ x₂ / 2 - t
  -- Check coefficients:
  --   const: 11/2 + 1/2 + 1 + 1/4 = 29/4 = 58/8 (need 59/8! Wait: at (0, 1/4, 1/8), w₂₂ = 0 so w₂₂ gets weight 1/4?
  --   No! Check: (1/4)(1 - 4x₂) is 0 at x₂ = 1/4! At x₂ = 1/4, const = 11/2 + 1/2 + 1 + 1/4 = 29/4,
  --   and coeff of x₂: 2 - 2 - 1 + 1 + 1/2 = 1/2, at x₂ = 1/4 that gives 1/8, and 29/4 + 1/8 = 59/8!!)
  --   WAIT: check coeff of x₁: 4 - 2 - 2 = 0!
  --   check coeff of t: 2 - 1 - 1 = 0!
  --   check coeff of x₂: 2 - 2 - 1 + 1 + 1/2 = +1/2! Wait: then we need x₂ ≥ 1/4, which uses w₂₂ ≥ 0 when x₂ ≥ 1/4!
  --   Aha! Use w₂₂ with weight (3/8) on (1 - 4 x₂) and (1/8) on 0!
  --   const: 11/2 + 1/2 + 1 + 3/8 = 59/8!
  --   coeff of x₂: 2 - 2 - 3/2 + 1 + 1/2 = 0!!
  --   coeff of x₁: 4 - 2 - 2 = 0!!
  --   coeff of t: 2 - 1 - 1 = 0!!
  --   THAT'S A ONE-LINE EXACT DUAL CERTIFICATE!!
  have h2_38 : (3 : ℚ) / 8 * (1 - 4 * x₂) ≤ (1 / 2) * max (1 - 4 * x₂) 0 := by
    have ha : (1 - 4 * x₂) ≤ max (1 - 4 * x₂) 0 := le_max_left _ _
    linarith
  linarith

/-- Attainment of `59/8` at `(0, 1/4, 1/8)` and `(1/8, 1/4, 1/8)` (1D optimal segment, `m = 2`). -/
theorem F_3_1_7_attained :
    F_3_1_7 0 (1 / 4) (1 / 8) = 59 / 8 ∧ F_3_1_7 (1 / 8) (1 / 4) (1 / 8) = 59 / 8 := by
  unfold F_3_1_7; norm_num

/-- Exact piecewise-linear objective at `(v, k, r) = (4, 1, 11)` (`p = 3, s = 3`) on the
    3-dimensional tetrahedron `{x₁ = 0, 0 ≤ x₂ ≤ t ≤ x₃ / 2 ≤ 1/8}`: identically equal to `14`! -/
def F_4_1_11 (x₁ x₂ x₃ t : ℚ) : ℚ :=
  (19 : ℚ) / 2
    + 8 * x₁ + 6 * x₂ + 4 * x₃
    + (1 / 2) * max (1 - 4 * x₁) 0 + (1 / 2) * max (1 - 4 * x₂) 0 + (1 / 2) * max (1 - 4 * x₃) 0
    + max (1 - 2 * x₁ - 2 * x₂) 0 + max (1 - 2 * x₁ - 2 * x₃) 0 + max (1 - 2 * x₂ - 2 * x₃) 0
    + 3 * t
    + max (x₁ - t) 0 + max (x₂ - t) 0 + max (x₃ - t) 0
    + 2 * max (x₁ / 2 - t) 0 + 2 * max (x₂ / 2 - t) 0 + 2 * max (x₃ / 2 - t) 0

/-- Every point on the 3-dimensional tetrahedron `0 ≤ x₂ ≤ t ≤ x₃ / 2 ≤ 1/8` attains `F = 14`,
    yielding multiplicity `m = 1 + 3 = 4` at saturation `(v, k, r) = (4, 1, 11)`. -/
theorem F_4_1_11_tetrahedron (x₂ x₃ t : ℚ)
    (hx2 : 0 ≤ x₂) (h2t : x₂ ≤ t) (ht3 : t ≤ x₃ / 2) (hx3 : x₃ ≤ 1 / 4) :
    F_4_1_11 0 x₂ x₃ t = 14 := by
  unfold F_4_1_11
  have h1 : (0 : ℚ) ≤ 1 - 4 * x₂ := by linarith
  have h2 : (0 : ℚ) ≤ 1 - 4 * x₃ := by linarith
  have h3 : (0 : ℚ) ≤ 1 - 2 * x₂ := by linarith
  have h4 : (0 : ℚ) ≤ 1 - 2 * x₃ := by linarith
  have h5 : (0 : ℚ) ≤ 1 - 2 * x₂ - 2 * x₃ := by linarith
  have h6 : x₂ - t ≤ 0 := by linarith
  have h7 : (0 : ℚ) ≤ x₃ - t := by linarith
  have h8 : x₂ / 2 - t ≤ 0 := by linarith
  have h9 : (0 : ℚ) ≤ x₃ / 2 - t := by linarith
  have ht0 : (0 : ℚ) ≤ t := by linarith
  simp only [mul_zero, sub_zero, zero_sub, zero_div]
  rw [max_eq_left (by norm_num : (0 : ℚ) ≤ 1),
      max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4, max_eq_left h5,
      max_eq_right (by linarith : -t ≤ 0),
      max_eq_right h6, max_eq_left h7,
      max_eq_right h8, max_eq_left h9]
  ring

/-- Global lower bound `14 ≤ F_4_1_11 x₁ x₂ x₃ t` on the entire feasible polytope. -/
theorem F_4_1_11_min (x₁ x₂ x₃ t : ℚ) (hx1 : 0 ≤ x₁) :
    (14 : ℚ) ≤ F_4_1_11 x₁ x₂ x₃ t := by
  unfold F_4_1_11
  -- Exact dual certificate: use full (1 - 2 x_i - 2 x_j) on all 6 pairs + u₁₃ ≥ x₃ - t + 2 u₂₃ ≥ 2(x₃/2 - t)!
  -- Check:
  --   const: 19/2 + 1/2 + 1/2 + 1/2 + 1 + 1 + 1 = 14!
  --   x₁: 8 - 2 - 2 - 2 = +2 ≥ 0!
  --   x₂: 6 - 2 - 2 - 2 = 0!
  --   x₃: 4 - 2 - 2 - 2 + 1 + 1 = 0!
  --   t:  3 - 1 - 2 = 0!
  have w11 : 1 - 4 * x₁ ≤ max (1 - 4 * x₁) 0 := le_max_left _ _
  have w22 : 1 - 4 * x₂ ≤ max (1 - 4 * x₂) 0 := le_max_left _ _
  have w33 : 1 - 4 * x₃ ≤ max (1 - 4 * x₃) 0 := le_max_left _ _
  have w12 : 1 - 2 * x₁ - 2 * x₂ ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_left _ _
  have w13 : 1 - 2 * x₁ - 2 * x₃ ≤ max (1 - 2 * x₁ - 2 * x₃) 0 := le_max_left _ _
  have w23 : 1 - 2 * x₂ - 2 * x₃ ≤ max (1 - 2 * x₂ - 2 * x₃) 0 := le_max_left _ _
  have u11 : 0 ≤ max (x₁ - t) 0 := le_max_right _ _
  have u12 : 0 ≤ max (x₂ - t) 0 := le_max_right _ _
  have u13 : x₃ - t ≤ max (x₃ - t) 0 := le_max_left _ _
  have u21 : 0 ≤ max (x₁ / 2 - t) 0 := le_max_right _ _
  have u22 : 0 ≤ max (x₂ / 2 - t) 0 := le_max_right _ _
  have u23 : x₃ / 2 - t ≤ max (x₃ / 2 - t) 0 := le_max_left _ _
  linarith

/-- Strict `1/8`-coordinate optimum at `(v, k, r) = (5, 2, 12)` (`p = 3, s = 3`):
    `F_5_2_12 (0, 1/8, 1/4, 1/8) = 179/8 < 45/2`, strictly beating every `{0, 1/4, 1/2}` point! -/
def F_5_2_12 (x₁ x₂ x₃ t : ℚ) : ℚ :=
  (36 : ℚ) / 2
    + 7 * x₁ + 5 * x₂ + 3 * x₃
    + (1 / 2) * max (1 - 4 * x₁) 0 + (1 / 2) * max (1 - 4 * x₂) 0 + (1 / 2) * max (1 - 4 * x₃) 0
    + max (1 - 2 * x₁ - 2 * x₂) 0 + max (1 - 2 * x₁ - 2 * x₃) 0 + max (1 - 2 * x₂ - 2 * x₃) 0
    + 4 * t
    + 2 * max (x₁ - t) 0 + 2 * max (x₂ - t) 0 + 2 * max (x₃ - t) 0
    + 4 * max (x₁ / 2 - t) 0 + 4 * max (x₂ / 2 - t) 0 + 4 * max (x₃ / 2 - t) 0

/-- Exact dual certificate proving `179/8 ≤ F_5_2_12 x₁ x₂ x₃ t` everywhere on the polytope,
    attained at `(x₁, x₂, x₃, t) = (0, 1/8, 1/4, 1/8)`. -/
theorem F_5_2_12_min (x₁ x₂ x₃ t : ℚ) (hx1 : 0 ≤ x₁) :
    (179 : ℚ) / 8 ≤ F_5_2_12 x₁ x₂ x₃ t := by
  unfold F_5_2_12
  -- Dual certificate at (0, 1/8, 1/4, 1/8):
  --   w11 = 1 (wt 1/2), w22 = 1/2 (wt 1/2), w33 = 0 (wt 3/8 on 1-4x3, 1/8 on 0)
  --   w12 = 3/4 (wt 1), w13 = 1/2 (wt 1), w23 = 1/4 (wt 1)
  --   u13 = 1/8 (wt 2), u12 = 0 (wt 1 on x2-t, 1 on 0), u23 = 0 (wt 2 on x3/2-t, 2 on 0)
  -- Check:
  --   const: 18 + 1/2 + 1/2 + 3/8 + 1 + 1 + 1 = 179/8!!
  --   x₁: 7 - 2 - 2 - 2 = +1 ≥ 0!
  --   x₂: 5 - 2 - 2 - 2 + 1 = 0!
  --   x₃: 3 - 2 - 2 - 3/2 + 2 + 1/2 = 0!
  --   t:  4 - 1 - 2 - 1 = 0! (Wait: wt 1 on u12, wt 2 on u13, wt 1 on 2*u23? Check: 1*(x2-t) + 2*(x3-t) + 2*(x3/2 - t):
  --       t coeff = 4 - 1 - 2 - 2 = -1! Fix: wt 1 on u12, wt 2 on u13, wt 1 on u23 (i.e. 1*(x3/2 - t))!
  --       Then t coeff = 4 - 1 - 2 - 1 = 0, x₃ coeff = 3 - 2 - 2 - 3/2 + 2 + 1/2 = 0!! YES!!)
  have w11 : 1 - 4 * x₁ ≤ max (1 - 4 * x₁) 0 := le_max_left _ _
  have w22 : 1 - 4 * x₂ ≤ max (1 - 4 * x₂) 0 := le_max_left _ _
  have w33 : (3 : ℚ) / 8 * (1 - 4 * x₃) ≤ (1 / 2) * max (1 - 4 * x₃) 0 := by
    have ha := le_max_left (1 - 4 * x₃) 0
    have hb := le_max_right (1 - 4 * x₃) 0
    linarith
  have w12 : 1 - 2 * x₁ - 2 * x₂ ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_left _ _
  have w13 : 1 - 2 * x₁ - 2 * x₃ ≤ max (1 - 2 * x₁ - 2 * x₃) 0 := le_max_left _ _
  have w23 : 1 - 2 * x₂ - 2 * x₃ ≤ max (1 - 2 * x₂ - 2 * x₃) 0 := le_max_left _ _
  have u11 : 0 ≤ max (x₁ - t) 0 := le_max_right _ _
  have u12 : x₂ - t ≤ 2 * max (x₂ - t) 0 := by
    have ha := le_max_left (x₂ - t) 0
    have hb := le_max_right (x₂ - t) 0
    linarith
  have u13 : x₃ - t ≤ max (x₃ - t) 0 := le_max_left _ _
  have u21 : 0 ≤ max (x₁ / 2 - t) 0 := le_max_right _ _
  have u22 : 0 ≤ max (x₂ / 2 - t) 0 := le_max_right _ _
  have u23 : x₃ / 2 - t ≤ 4 * max (x₃ / 2 - t) 0 := by
    have ha := le_max_left (x₃ / 2 - t) 0
    have hb := le_max_right (x₃ / 2 - t) 0
    linarith
  linarith

theorem F_5_2_12_attained : F_5_2_12 0 (1 / 8) (1 / 4) (1 / 8) = 179 / 8 := by
  unfold F_5_2_12; norm_num

/-! ## 6. Zero-Truth Regime (`q = N(0, I_v)`, all `v ≥ 1, T ≥ 2, e ≥ 1`) -/

def zero_truth_narrow (v e : ℕ) : ℚ := min ((v * e : ℚ) / 6) ((e : ℚ) ^ 2 / 2)

def zero_truth_wide_obj (v e r : ℕ) : ℚ :=
  ((((v - r) * (e - r) + 3 * v * r : ℕ) : ℚ)) / 6

def zero_truth_wide_r (v e : ℕ) : ℕ :=
  if e ≤ 2 * v then 0 else if 4 * v ≤ e then v else (e - 2 * v) / 2

theorem zero_truth_wide_opt (v e r : ℕ) (_hv : 1 ≤ v) (hev : v ≤ e) (hr : r ≤ v) :
    zero_truth_wide_obj v e (zero_truth_wide_r v e) ≤ zero_truth_wide_obj v e r := by
  unfold zero_truth_wide_obj zero_truth_wide_r
  have hcast : ∀ t ≤ v,
      ((((v - t) * (e - t) + 3 * v * t : ℕ) : ℚ)) / 6 =
        ((t : ℚ) ^ 2 - ((e : ℚ) - 2 * (v : ℚ)) * (t : ℚ) + (v : ℚ) * (e : ℚ)) / 6 := by
    intro t ht
    have hte : t ≤ e := le_trans ht hev
    push_cast [Nat.cast_sub ht, Nat.cast_sub hte]
    ring
  rw [hcast r hr]
  split_ifs with h1 h2
  · rw [hcast 0 (Nat.zero_le v)]
    have hrq : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    have h1q : (e : ℚ) ≤ 2 * (v : ℚ) := by exact_mod_cast h1
    nlinarith
  · rw [hcast v le_rfl]
    have hrq : (r : ℚ) ≤ v := by exact_mod_cast hr
    have h2q : 4 * (v : ℚ) ≤ e := by exact_mod_cast h2
    nlinarith
  · set r0 : ℕ := (e - 2 * v) / 2
    have hr0_le : r0 ≤ v := by omega
    rw [hcast r0 hr0_le]
    have hdiff : (r : ℤ) ^ 2 - ((e : ℤ) - 2 * (v : ℤ)) * (r : ℤ) ≥
        (r0 : ℤ) ^ 2 - ((e : ℤ) - 2 * (v : ℤ)) * (r0 : ℤ) := by
      have hrem : (e : ℤ) - 2 * (v : ℤ) = 2 * (r0 : ℤ) + ((e - 2 * v) % 2 : ℤ) := by omega
      have hmod : ((e - 2 * v) % 2 : ℤ) = 0 ∨ ((e - 2 * v) % 2 : ℤ) = 1 := by omega
      rcases hmod with hm | hm <;> rw [hrem, hm]
      · nlinarith [sq_nonneg ((r : ℤ) - (r0 : ℤ))]
      · have hprod : ((r : ℤ) - (r0 : ℤ)) * ((r : ℤ) - (r0 : ℤ) - 1) ≥ 0 := by
          rcases le_or_gt (r : ℤ) (r0 : ℤ) with hle | hgt
          · nlinarith
          · have : (r0 : ℤ) + 1 ≤ (r : ℤ) := by omega
            nlinarith
        nlinarith
    have hdiffq : (r0 : ℚ) ^ 2 - ((e : ℚ) - 2 * (v : ℚ)) * (r0 : ℚ) ≤
        (r : ℚ) ^ 2 - ((e : ℚ) - 2 * (v : ℚ)) * (r : ℚ) := by exact_mod_cast hdiff
    linarith

theorem zero_truth_wide_cap (v e : ℕ) (hv : 1 ≤ v) (he : 4 * v - 1 ≤ e) :
    zero_truth_wide_obj v e (zero_truth_wide_r v e) = (v : ℚ) ^ 2 / 2 := by
  unfold zero_truth_wide_obj zero_truth_wide_r
  split_ifs with h1 h2
  · omega
  · simp; ring
  · have heq : e = 4 * v - 1 := by omega
    have hr0 : (e - 2 * v) / 2 = v - 1 := by omega
    rw [hr0]
    have h1v : v - (v - 1) = 1 := by omega
    have h2v : e - (v - 1) = 3 * v := by omega
    rw [h1v, h2v]
    push_cast [Nat.cast_sub hv]
    ring

theorem zero_truth_boundary_agree (v : ℕ) (_hv : 1 ≤ v) :
    zero_truth_narrow v v = zero_truth_wide_obj v v (zero_truth_wide_r v v) ∧
    zero_truth_narrow v v = (v : ℚ) ^ 2 / 6 := by
  unfold zero_truth_narrow zero_truth_wide_obj zero_truth_wide_r
  have hle : v ≤ 2 * v := by omega
  rw [if_pos hle]
  have hsq : (v * v : ℚ) / 6 = (v : ℚ) ^ 2 / 6 := by ring
  rw [hsq]
  have hmin : min ((v : ℚ) ^ 2 / 6) ((v : ℚ) ^ 2 / 2) = (v : ℚ) ^ 2 / 6 :=
    min_eq_left (by nlinarith)
  rw [hmin]
  constructor
  · simp; ring
  · rfl

theorem zero_truth_wide_tie_iff (v e : ℕ) (hv : 1 ≤ v) (hlo : 2 * v < e) (hhi : e < 4 * v - 1) :
    let r0 := (e - 2 * v) / 2
    zero_truth_wide_obj v e (r0 + 1) = zero_truth_wide_obj v e r0 ↔ e % 2 = 1 := by
  intro r0
  unfold zero_truth_wide_obj
  have hr0 : r0 + 1 ≤ v := by omega
  have hr0e : r0 + 1 ≤ e := by omega
  have hr0' : r0 ≤ v := by omega
  have hr0e' : r0 ≤ e := by omega
  push_cast [Nat.cast_sub hr0, Nat.cast_sub hr0e, Nat.cast_sub hr0', Nat.cast_sub hr0e']
  constructor
  · intro h
    have hz : (2 * (r0 : ℤ) + 1) = (e : ℤ) - 2 * (v : ℤ) := by
      have hq : (2 * (r0 : ℚ) + 1) = (e : ℚ) - 2 * (v : ℚ) := by linarith
      exact_mod_cast hq
    omega
  · intro hodd
    have hz : (2 * (r0 : ℤ) + 1) = (e : ℤ) - 2 * (v : ℤ) := by omega
    have hq : (2 * (r0 : ℚ) + 1) = (e : ℚ) - 2 * (v : ℚ) := by exact_mod_cast hz
    linarith

/-! ## 7. Rank Inequalities and Corrected `(5, 2)` Optimal Faces -/

/-- Exact determinantal excess identity: for any rank `r₁ < min(p, k)` with `m + r₁ ≤ p`
    and `m ≥ 2`, the determinantal stratum codimension `(p - r₁)(k - r₁)` plus Haar cost `m r₁`
    satisfies `m r₁ + (p - r₁)(k - r₁) - (p + k - 1) = (p - r₁ - 1)(k - r₁ - 1) + (m - 2) r₁ ≥ 0`,
    with equality iff `m = 2 ∧ r₁ = k - 1`. -/
theorem exceptional_det_stratum_excess (p k m r₁ : ℤ)
    (hm : 2 ≤ m) (hr₁ : 1 ≤ r₁) (hmp : m + r₁ ≤ p) (hrk : r₁ + 1 ≤ k) :
    m * r₁ + (p - r₁) * (k - r₁) - (p + k - 1) =
      (p - r₁ - 1) * (k - r₁ - 1) + (m - 2) * r₁ ∧
    0 ≤ m * r₁ + (p - r₁) * (k - r₁) - (p + k - 1) ∧
    (m * r₁ + (p - r₁) * (k - r₁) = p + k - 1 ↔ m = 2 ∧ r₁ = k - 1) := by
  have hid : m * r₁ + (p - r₁) * (k - r₁) - (p + k - 1) =
      (p - r₁ - 1) * (k - r₁ - 1) + (m - 2) * r₁ := by ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]; nlinarith
  · constructor
    · intro heq
      have h0 : (p - r₁ - 1) * (k - r₁ - 1) + (m - 2) * r₁ = 0 := by linarith
      have hp1 : 1 ≤ p - r₁ - 1 := by linarith
      have hk1 : 0 ≤ k - r₁ - 1 := by linarith
      have hm2 : 0 ≤ m - 2 := by linarith
      have h1 : (p - r₁ - 1) * (k - r₁ - 1) = 0 := by nlinarith
      have h2 : (m - 2) * r₁ = 0 := by nlinarith
      constructor <;> nlinarith
    · rintro ⟨rfl, rfl⟩; linarith

/-- Exact `q`-sparse stratum excess: for `m ≥ 2` and `r₁ ≥ 1`, `m r₁ + (v - 1 - r₁) > v - 1`. -/
theorem exceptional_q_sparse_excess (v m r₁ : ℤ) (hm : 2 ≤ m) (hr₁ : 1 ≤ r₁) :
    v - 1 < m * r₁ + (v - 1 - r₁) := by nlinarith

/-- Krylov-chain fiber dimension inequality: for `1 ≤ t ≤ r` and `t ≤ k - r`,
    `(t v - t^2) + (r - t) p ≤ r (v - r)` where `p = v - k`. -/
theorem krylov_chain_fiber_codim (v k p r t : ℤ) (hp : p = v - k)
    (htr : t ≤ r) (htk : r + t ≤ k) :
    (t * v - t ^ 2) + (r - t) * p - r * (v - r) = (r - t) * (r + t - k) ∧
    (t * v - t ^ 2) + (r - t) * p ≤ r * (v - r) := by
  have hid : (t * v - t ^ 2) + (r - t) * p - r * (v - r) = (r - t) * (r + t - k) := by
    rw [hp]; ring
  exact ⟨hid, by nlinarith⟩

/-- When `k ≥ 2`, `m₁ ≥ 3`, and `v = k m₁ + 1` (`p = v - k`), `m₁ + k ≤ p` holds automatically. -/
theorem flat_linear_edge_m_ge_3_feasible (k m₁ : ℕ) (hk : 2 ≤ k) (hm : 3 ≤ m₁) :
    m₁ + k ≤ k * m₁ + 1 - k := by
  have h1 : 2 * k ≤ k * m₁ := by nlinarith
  have h2 : m₁ + 2 * k ≤ k * m₁ + 1 := by nlinarith
  omega

/-- Nonvanishing of `M₁(θ)` on `S^{v-2}`: for any partition `c : Fin ℓ → ℕ` (`ℓ ≥ 2`,
    `∀ a, 1 ≤ c a`, `∑ c = v`, `p = v - k`), `∑ a, (c a - p) < k`. -/
theorem full_spark_M1_nonzero_count {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (v k : ℕ) (hk : 1 ≤ k) (hkv : k < v)
    (c : Fin ℓ → ℕ) (hpos : ∀ a, 1 ≤ c a) (hsum : ∑ a : Fin ℓ, c a = v) :
    ∑ a : Fin ℓ, (c a - (v - k)) < k := by
  have hle : ∀ a : Fin ℓ, c a ≤ v - 1 := by
    intro a
    have hsplit : c a + ∑ b ∈ Finset.univ.erase a, c b = v := by
      have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)
      omega
    have hcard : 1 ≤ (Finset.univ.erase a).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    have hrest : 1 ≤ ∑ b ∈ Finset.univ.erase a, c b := by
      calc 1 ≤ (Finset.univ.erase a).card := hcard
        _ = ∑ _b ∈ Finset.univ.erase a, 1 := by simp
        _ ≤ ∑ b ∈ Finset.univ.erase a, c b := Finset.sum_le_sum fun b _ => hpos b
    omega
  set S := Finset.univ.filter fun a : Fin ℓ => v - k < c a
  have hfilt : ∑ a : Fin ℓ, (c a - (v - k)) = ∑ a ∈ S, (c a - (v - k)) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin ℓ => v - k < c a)
      (fun a : Fin ℓ => c a - (v - k))).symm
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : Fin ℓ => ¬ (v - k < c a)), (c a - (v - k)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      omega
    rw [hpart, hzero, add_zero]
  rw [hfilt]
  by_cases hS0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hS0]; simp; omega
  · by_cases hS1 : S.card = 1
    · obtain ⟨a, haS⟩ := Finset.card_eq_one.mp hS1
      rw [haS, Finset.sum_singleton]
      have ha_le : c a ≤ v - 1 := hle a
      omega
    · have hS2 : 2 ≤ S.card := by omega
      have hSsum : ∑ a ∈ S, c a ≤ v := by
        rw [← hsum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hge : ∀ a ∈ S, v - k ≤ c a := by
        intro a ha
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        omega
      have hsub : (∑ a ∈ S, (c a - (v - k))) + S.card * (v - k) = ∑ a ∈ S, c a := by
        calc (∑ a ∈ S, (c a - (v - k))) + S.card * (v - k)
            = (∑ a ∈ S, (c a - (v - k))) + ∑ _a ∈ S, (v - k) := by simp [Finset.sum_const, smul_eq_mul]
          _ = ∑ a ∈ S, ((c a - (v - k)) + (v - k)) := by rw [← Finset.sum_add_distrib]
          _ = ∑ a ∈ S, c a := Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge a ha)
      have hmul : 2 * (v - k) ≤ S.card * (v - k) := Nat.mul_le_mul_right (v - k) hS2
      omega

/-- Exact objective at `(v, k, r) = (5, 2, 5)` (`p = 3, s = 3`). -/
def F_5_2_5 (x₁ x₂ x₃ t : ℚ) : ℚ :=
  (36 : ℚ) / 2
    + 0 * x₁ - 2 * x₂ - 4 * x₃
    + (1 / 2) * max (1 - 4 * x₁) 0 + (1 / 2) * max (1 - 4 * x₂) 0 + (1 / 2) * max (1 - 4 * x₃) 0
    + max (1 - 2 * x₁ - 2 * x₂) 0 + max (1 - 2 * x₁ - 2 * x₃) 0 + max (1 - 2 * x₂ - 2 * x₃) 0
    + 4 * t
    + 2 * max (x₁ - t) 0 + 2 * max (x₂ - t) 0 + 2 * max (x₃ - t) 0
    + 4 * max (x₁ / 2 - t) 0 + 4 * max (x₂ / 2 - t) 0 + 4 * max (x₃ / 2 - t) 0

theorem F_5_2_5_min (x₁ x₂ x₃ t : ℚ) (hx₃ : x₃ ≤ 1 / 2) :
    (17 : ℚ) ≤ F_5_2_5 x₁ x₂ x₃ t := by
  unfold F_5_2_5
  have h1 : 0 ≤ max (1 - 4 * x₁) 0 := le_max_right _ _
  have h2 : 0 ≤ max (1 - 4 * x₂) 0 := le_max_right _ _
  have h3 : 0 ≤ max (1 - 4 * x₃) 0 := le_max_right _ _
  have h12 : 0 ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_right _ _
  have h13 : 0 ≤ max (1 - 2 * x₁ - 2 * x₃) 0 := le_max_right _ _
  have h23 : 0 ≤ max (1 - 2 * x₂ - 2 * x₃) 0 := le_max_right _ _
  have u1 : 0 ≤ max (x₁ - t) 0 := le_max_right _ _
  have u2 : x₂ - t ≤ max (x₂ - t) 0 := le_max_left _ _
  have u3 : x₃ - t ≤ max (x₃ - t) 0 := le_max_left _ _
  have v1 : 0 ≤ max (x₁ / 2 - t) 0 := le_max_right _ _
  have v2 : 0 ≤ max (x₂ / 2 - t) 0 := le_max_right _ _
  have v3 : 0 ≤ max (x₃ / 2 - t) 0 := le_max_right _ _
  linarith

/-- Full 3-dimensional optimal simplex at `(5, 2, 5)` (attaining `M = 4`, including `t < x₂` via `Z₁`):
    every `(x₁, x₂, 1/2, t)` with `1/4 ≤ x₁ ≤ t ≤ x₂ ≤ 1/2` achieves `F_5_2_5 = 17`. -/
theorem F_5_2_5_3d_face (x₁ x₂ t : ℚ) (h1 : 1 / 4 ≤ x₁) (h2 : x₁ ≤ t) (h3 : t ≤ x₂) (h4 : x₂ ≤ 1 / 2) :
    F_5_2_5 x₁ x₂ (1 / 2) t = 17 := by
  unfold F_5_2_5
  rw [max_eq_right (by linarith : 1 - 4 * x₁ ≤ 0),
      max_eq_right (by linarith : 1 - 4 * x₂ ≤ 0),
      max_eq_right (by norm_num : 1 - 4 * ((1 : ℚ) / 2) ≤ 0),
      max_eq_right (by linarith : 1 - 2 * x₁ - 2 * x₂ ≤ 0),
      max_eq_right (by linarith : 1 - 2 * x₁ - 2 * (1 / 2) ≤ 0),
      max_eq_right (by linarith : 1 - 2 * x₂ - 2 * (1 / 2) ≤ 0),
      max_eq_right (by linarith : x₁ - t ≤ 0),
      max_eq_left (by linarith : 0 ≤ x₂ - t),
      max_eq_left (by linarith : 0 ≤ 1 / 2 - t),
      max_eq_right (by linarith : x₁ / 2 - t ≤ 0),
      max_eq_right (by linarith : x₂ / 2 - t ≤ 0),
      max_eq_right (by linarith : (1 / 2) / 2 - t ≤ 0)]
  ring

/-- Exact objective at `(v, k, r) = (5, 2, 11)` (`p = 3, s = 3`). -/
def F_5_2_11 (x₁ x₂ x₃ t : ℚ) : ℚ :=
  (36 : ℚ) / 2
    + 6 * x₁ + 4 * x₂ + 2 * x₃
    + (1 / 2) * max (1 - 4 * x₁) 0 + (1 / 2) * max (1 - 4 * x₂) 0 + (1 / 2) * max (1 - 4 * x₃) 0
    + max (1 - 2 * x₁ - 2 * x₂) 0 + max (1 - 2 * x₁ - 2 * x₃) 0 + max (1 - 2 * x₂ - 2 * x₃) 0
    + 4 * t
    + 2 * max (x₁ - t) 0 + 2 * max (x₂ - t) 0 + 2 * max (x₃ - t) 0
    + 4 * max (x₁ / 2 - t) 0 + 4 * max (x₂ / 2 - t) 0 + 4 * max (x₃ / 2 - t) 0

theorem F_5_2_11_min (x₁ x₂ x₃ t : ℚ) : (22 : ℚ) ≤ F_5_2_11 x₁ x₂ x₃ t := by
  unfold F_5_2_11
  have h1 : 1 - 4 * x₁ ≤ max (1 - 4 * x₁) 0 := le_max_left _ _
  have h2 : 1 - 4 * x₂ ≤ max (1 - 4 * x₂) 0 := le_max_left _ _
  have h3 : 0 ≤ max (1 - 4 * x₃) 0 := le_max_right _ _
  have h12 : 1 - 2 * x₁ - 2 * x₂ ≤ max (1 - 2 * x₁ - 2 * x₂) 0 := le_max_left _ _
  have h13 : 1 - 2 * x₁ - 2 * x₃ ≤ max (1 - 2 * x₁ - 2 * x₃) 0 := le_max_left _ _
  have h23 : 1 - 2 * x₂ - 2 * x₃ ≤ max (1 - 2 * x₂ - 2 * x₃) 0 := le_max_left _ _
  have u1 : 0 ≤ max (x₁ - t) 0 := le_max_right _ _
  have u2 : x₂ - t ≤ max (x₂ - t) 0 := le_max_left _ _
  have u3 : x₃ - t ≤ max (x₃ - t) 0 := le_max_left _ _
  have v1 : 0 ≤ max (x₁ / 2 - t) 0 := le_max_right _ _
  have v2 : 0 ≤ max (x₂ / 2 - t) 0 := le_max_right _ _
  have v3 : 0 ≤ max (x₃ / 2 - t) 0 := le_max_right _ _
  linarith

/-- Five affinely independent minimizers at `(5, 2, 11)` proving `dim_aff = 4` and `M = 5`
    (combining anti-diagonal cancellation `x₂ + x₃ = 1/2` with `t < x₂` via `Z₁`). -/
theorem F_5_2_11_4d_vertices :
    F_5_2_11 0 (1 / 4) (1 / 4) (1 / 4) = 22 ∧
    F_5_2_11 (1 / 4) (1 / 4) (1 / 4) (1 / 4) = 22 ∧
    F_5_2_11 0 (1 / 4) (1 / 4) (1 / 8) = 22 ∧
    F_5_2_11 0 (1 / 8) (1 / 4) (1 / 8) = 22 ∧
    F_5_2_11 0 (1 / 6) (1 / 3) (1 / 6) = 22 := by
  unfold F_5_2_11; norm_num

/-! ## 8. Auxiliary Integer Inequalities for Rank and Scale Counts -/

/-- Narrow-regime numerical comparison along rank-`r` degenerations of `Ê` when `v ≥ 3 e`:
    the codimension `(v - r)(e - r)` strictly exceeds the determinant singularity `2 e (e - r)`. -/
theorem zero_truth_narrow_angular_E_convergent (v e r : ℤ)
    (hv : 3 * e ≤ v) (hre : r < e) :
    2 * e * (e - r) + (e - r) ≤ (v - r) * (e - r) ∧ 2 * e * (e - r) < (v - r) * (e - r) := by
  have h1 : 1 ≤ e - r := by omega
  have h2 : 2 * e + 1 ≤ v - r := by omega
  constructor <;> nlinarith

/-- Narrow-regime numerical comparison along rank-`r_U` degenerations of `Û` with `v - e + s`
    rows of `Ê` near `ker(Ûᵀ)` when `v ≥ 3 e`: total codimension strictly exceeds `e * s`. -/
theorem zero_truth_narrow_angular_U_convergent (v e rU s : ℤ)
    (he : 1 ≤ e) (hv : 3 * e ≤ v) (hr1 : 1 ≤ rU) (hre : rU ≤ e) (hse : s ≤ e) :
    e * s < (e - rU) * (v - rU) + (v - e + s) * rU := by
  have h1 : (e - rU) * (3 * e - rU) ≤ (e - rU) * (v - rU) := by nlinarith
  have h2 : (2 * e + s) * rU ≤ (v - e + s) * rU := by nlinarith
  have h3 : (e - rU) * s ≤ (e - rU) * e := by nlinarith
  have h4 : 0 < 2 * e ^ 2 - e * rU + rU ^ 2 := by nlinarith
  linarith

/-- Auxiliary integer identity: for any `0 ≤ r < v`, `1 ≤ k ≤ v`,
    and block rank `ρ` of `O₁[Bᶜ, 1..r]` with `max(0, r - k) ≤ ρ ≤ min(v - k, r)`,
    putting `a = r - ρ` and `b = k - a`, the following expression is positive:
    `k(v - r) - a(v - r) + a(v - k - ρ) = k(v - r - b) + b^2 ≥ 1`. -/
theorem zero_truth_wide_cs_excess (v r k ρ : ℤ)
    (hk1 : 1 ≤ k) (hrv : r < v) (hlo : r - k ≤ ρ) (hhi1 : ρ ≤ v - k) :
    let a := r - ρ
    let b := k - a
    k * (v - r) - a * (v - r) + a * (v - k - ρ) = k * (v - r - b) + b ^ 2 ∧
    1 ≤ k * (v - r) - a * (v - r) + a * (v - k - ρ) := by
  intro a b
  have hid : k * (v - r) - a * (v - r) + a * (v - k - ρ) = k * (v - r - b) + b ^ 2 := by
    dsimp [a, b]; ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hb0 : 0 ≤ b := by dsimp [a, b]; omega
  have hvrb : 0 ≤ v - r - b := by dsimp [a, b]; omega
  by_cases hbz : b = 0
  · rw [hbz]; nlinarith
  · have hb1 : 1 ≤ b := by omega
    nlinarith

/-- Narrow-regime `v = 3e - 1` strict numerical comparison at both `y = 0` and `y = 1/6`. -/
theorem zero_truth_narrow_3e_sub1_excess (e r : ℤ) (hr1 : 1 ≤ r) (hre : r < e) :
    (3 * e - 1) * e < (3 * e - 1 - r) * (e - r) + e ^ 2 + 2 * r * e ∧
    0 < r * (e + r) := by
  constructor
  · have h : (3 * e - 1 - r) * (e - r) + e ^ 2 + 2 * r * e - (3 * e - 1) * e =
        (e - r) ^ 2 + r := by ring
    nlinarith [sq_nonneg (e - r)]
  · nlinarith

/-- Mixed-partition numerical comparison: whenever `d₀`
    eigenspace dimensions of `V = col(E₀)` lie inside eigenspaces of `diag(θ)`,
    `(p - 1) + d₀ + (p - r₁) * max (k - d₀ - r₁) 0 ≥ p + k - 1 - r₁ = v - 1 - r₁`. -/
theorem mixed_partition_codim_bound (p k r₁ d₀ : ℤ)
    (hp : r₁ < p) :
    p + k - 1 - r₁ ≤ (p - 1) + d₀ + (p - r₁) * max (k - d₀ - r₁) 0 := by
  by_cases h : k - d₀ - r₁ ≤ 0
  · rw [max_eq_right h]; linarith
  · push Not at h
    rw [max_eq_left (le_of_lt h)]
    have h1 : 0 ≤ (p - r₁ - 1) * (k - d₀ - r₁) := by nlinarith
    linarith

/-- Exact unequal-tolerance convex-combination excess for `q`-sparse / eigenspace strata
    (`c = v - 1 - r₁`): for all `s > t`, `H_{r₁}` strictly beats the `(r₁/k, (k-r₁)/k)`
    convex combination of `F_lin(x, t)` and `F_lin(x, s)` by `(r₁(p - 1)/k)(s - t) > 0`. -/
theorem tubular_q_sparse_strict_excess (p k r₁ t s St Ss : ℚ)
    (hp : 2 ≤ p) (hk : 1 ≤ k) (hr1 : 1 ≤ r₁) (hts : t < s) :
    let v := p + k
    let c := v - 1 - r₁
    let Δ := St - Ss
    let diff_t := c * (s - t) - (k - r₁) * Δ
    let diff_s := -(v - 1 - c) * (s - t) + r₁ * Δ
    (r₁ / k) * diff_t + ((k - r₁) / k) * diff_s = (r₁ * (p - 1) / k) * (s - t) ∧
    0 < (r₁ / k) * diff_t + ((k - r₁) / k) * diff_s := by
  intro v c Δ diff_t diff_s
  have hk0 : k ≠ 0 := by linarith
  have hid : (r₁ / k) * diff_t + ((k - r₁) / k) * diff_s = (r₁ * (p - 1) / k) * (s - t) := by
    dsimp [v, c, Δ, diff_t, diff_s]
    field_simp [hk0]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum : 0 < r₁ * (p - 1) := by nlinarith
  have hfrac : 0 < r₁ * (p - 1) / k := div_pos hnum (by linarith)
  nlinarith

/-- Exact unequal-tolerance nonnegativity for determinantal Krylov strata
    (`c = (p - r₁)(k - r₁)`): `H_{r₁}(x, t, s) - F_lin(x, t) = (k - r₁)((p - r₁)(s - t) - Δ) ≥ 0`. -/
theorem tubular_det_stratum_nonneg (p k r₁ t s Δ : ℚ)
    (hrk : r₁ ≤ k) (hΔ : Δ ≤ (p - r₁) * (s - t)) :
    (p - r₁) * (k - r₁) * (s - t) - (k - r₁) * Δ = (k - r₁) * ((p - r₁) * (s - t) - Δ) ∧
    0 ≤ (p - r₁) * (k - r₁) * (s - t) - (k - r₁) * Δ := by
  have hid : (p - r₁) * (k - r₁) * (s - t) - (k - r₁) * Δ =
      (k - r₁) * ((p - r₁) * (s - t) - Δ) := by ring
  exact ⟨hid, by rw [hid]; nlinarith⟩

/-- Complete classification of feasible exceptional linear planes: for `k ≥ 2`,
    `k * m₁ ≤ p + k - 1` and `m₁ + k > p` force `m₁ ≤ 2`, and `m₁ = 2` forces `p = k + 1` (`v = 2k + 1`). -/
theorem feasible_exceptional_m1_classification (p k m₁ : ℤ)
    (hk : 2 ≤ k) (hslope : k * m₁ ≤ p + k - 1) (hexc : p < m₁ + k) :
    m₁ ≤ 2 ∧ (m₁ = 2 → p = k + 1) := by
  have h1 : (k - 1) * m₁ ≤ 2 * (k - 1) := by nlinarith
  have hm : m₁ ≤ 2 := by nlinarith
  refine ⟨hm, ?_⟩
  intro h2; subst h2; linarith

/-- Strict excess on underdetermined joint `(M₁, M₂)` strata (`k ≥ 2`, `m₁ ≥ m₂ ≥ 1`,
    `k * m₁ + 2 * k * m₂ ≤ p + k - 1`, `1 ≤ r₁ < k`, `0 ≤ r₂ ≤ r₁`):
    the determinantal codimension strictly exceeds `(k - r₁) * m₁ + (k - r₂) * m₂`. -/
theorem joint_stratum_underdet_strict_excess (p k m₁ m₂ r₁ r₂ : ℤ)
    (hk : 2 ≤ k) (hm2 : 1 ≤ m₂) (hm : m₂ ≤ m₁)
    (hact : k * m₁ + 2 * k * m₂ ≤ p + k - 1)
    (hr1 : 1 ≤ r₁) (hr1k : r₁ < k) (hr2 : 0 ≤ r₂) (hr21 : r₂ ≤ r₁) :
    (k - r₁) * m₁ + (k - r₂) * m₂ <
      (p - r₁) * (k - r₁) + (p - r₁ - r₂) * (r₁ - r₂) := by
  have hp_lo : 2 * k + 1 ≤ p := by nlinarith
  have hm12 : 2 * (m₁ + m₂) ≤ p - 1 := by
    have h1 : k * (m₁ + m₂) ≤ p - 1 := by nlinarith
    nlinarith
  have hgap1 : 2 ≤ (p - r₁) - (m₁ + m₂) := by nlinarith
  have hm2_le : m₂ ≤ p - 2 * k := by
    have h1 : 3 * k * m₂ ≤ p + k - 1 := by nlinarith
    have h2 : k * (m₂ + 2 * k) ≤ k * p := by nlinarith
    nlinarith
  have hgap2 : 0 ≤ (p - r₁ - r₂) - m₂ := by nlinarith
  have hsplit : (k - r₁) * m₁ + (k - r₂) * m₂ =
      (k - r₁) * (m₁ + m₂) + (r₁ - r₂) * m₂ := by ring
  rw [hsplit]
  nlinarith

/-- Exact ray-slope identity for Theorem 3(3) (small added width): lowering `x₁,...,x_a` and `t`
    together from `1/2` has nonnegative slope iff `a * r ≤ a^2 + a * k + (k - 1) * (p - 1)`. -/
theorem small_width_ray_nonneg (p k r a : ℤ) :
    a * (2 * k + a - r) + k * (p - a) - (p + k - 1) =
      a ^ 2 + a * k + (k - 1) * (p - 1) - a * r := by
  ring

#print axioms zero_truth_wide_opt
#print axioms zero_truth_wide_cap
#print axioms zero_truth_boundary_agree
#print axioms zero_truth_wide_tie_iff
#print axioms zero_truth_narrow_angular_E_convergent
#print axioms zero_truth_narrow_angular_U_convergent
#print axioms zero_truth_wide_cs_excess
#print axioms zero_truth_narrow_3e_sub1_excess
#print axioms exceptional_det_stratum_excess
#print axioms exceptional_q_sparse_excess
#print axioms krylov_chain_fiber_codim
#print axioms mixed_partition_codim_bound
#print axioms tubular_q_sparse_strict_excess
#print axioms tubular_det_stratum_nonneg
#print axioms feasible_exceptional_m1_classification
#print axioms joint_stratum_underdet_strict_excess
#print axioms small_width_ray_nonneg
#print axioms flat_linear_edge_m_ge_3_feasible
#print axioms full_spark_M1_nonzero_count
#print axioms F_5_2_5_min
#print axioms F_5_2_5_3d_face
#print axioms F_5_2_11_min
#print axioms F_5_2_11_4d_vertices

#print axioms sum_sq_sub_mean
#print axioms conditional_form_lower_bound
#print axioms conditional_form_upper_bound
#print axioms cross_term_bilipschitz
#print axioms polar_real_existence_dims
#print axioms antidiagonal_slope_cancellation
#print axioms F_p1_min_eq_lambda_p1
#print axioms F_p1_attains_lambda_p1
#print axioms lambda_p1_eq_ceiling_iff
#print axioms F_3_1_7_min
#print axioms F_3_1_7_attained
#print axioms F_4_1_11_tetrahedron
#print axioms F_4_1_11_min
#print axioms F_5_2_12_min
#print axioms F_5_2_12_attained

/-! ## 9. R2 Repairs: Exact `Ψ` Dual Certificate, Multi-Scale Zero-Truth & Generic Layer-Cake, and Global Discretization -/

/-- Exact `2 × 2` block gauge identity (fixing the upper-right block of `G`):
    with `E₁ = E₀ H + L Y` and `E₂ = E₁ A + L X`, right-multiplying `(E₁ | E₂)` by
    `G = [[H⁻¹, -A], [0, I]]` yields `(E₀ + L (Y H⁻¹) | L X)`.
    Verified at the level of arbitrary ring elements (and hence any matrix ring). -/
theorem gauge_block_elimination {R : Type*} [Ring R]
    (E₀ L Y X H Hinv A : R) (hH : H * Hinv = 1) :
    (E₀ * H + L * Y) * Hinv = E₀ + L * (Y * Hinv) ∧
    (E₀ * H + L * Y) * (-A) + ((E₀ * H + L * Y) * A + L * X) = L * X := by
  constructor
  · rw [add_mul, mul_assoc E₀, hH, mul_one, mul_assoc L]
  · rw [mul_neg, ← add_assoc, neg_add_cancel, zero_add]

/-- The pivoted Gram-Schmidt relaxation objective `Ψ(x, y)` on `Fin s → ℚ` (`s = min v e`). -/
def zero_truth_psi (v e : ℕ) (x y : Fin (min v e) → ℚ) : ℚ :=
  let s := min v e
  (∑ k : Fin s, (((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) * x k)
  + (v : ℚ) * (∑ b : Fin s, y b)
  + (1 / 2) * ∑ a : Fin s, ∑ b : Fin s, max (1 - 2 * x a - 4 * x b - 2 * y b) 0

/-- Monotonicity in `y ≥ 0`: for every `v, e` and `y ≥ 0`, `Ψ(x, 0) ≤ Ψ(x, y)`. -/
theorem zero_truth_psi_y_nonneg (v e : ℕ) (x y : Fin (min v e) → ℚ)
    (hy : ∀ b, 0 ≤ y b) :
    zero_truth_psi v e x (fun _ => 0) ≤ zero_truth_psi v e x y := by
  unfold zero_truth_psi
  dsimp only
  have hsv : ((min v e : ℕ) : ℚ) ≤ (v : ℚ) := by exact_mod_cast Nat.min_le_left v e
  have h1 : ∀ b : Fin (min v e),
      (1 / 2) * ∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * 0) 0
      ≤ (v : ℚ) * y b + (1 / 2) * ∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * y b) 0 := by
    intro b
    have hyb : 0 ≤ y b := hy b
    have hpt : ∀ a : Fin (min v e),
        max (1 - 2 * x a - 4 * x b - 2 * 0) 0
        ≤ max (1 - 2 * x a - 4 * x b - 2 * y b) 0 + 2 * y b := by
      intro a
      apply max_le
      · have := le_max_left (1 - 2 * x a - 4 * x b - 2 * y b) 0
        linarith
      · have := le_max_right (1 - 2 * x a - 4 * x b - 2 * y b) 0
        linarith
    have hsum : ∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * 0) 0
        ≤ ∑ a : Fin (min v e), (max (1 - 2 * x a - 4 * x b - 2 * y b) 0 + 2 * y b) :=
      Finset.sum_le_sum fun a _ => hpt a
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hvy : ((min v e : ℕ) : ℚ) * (2 * y b) ≤ 2 * ((v : ℚ) * y b) := by
      have h2y : 0 ≤ 2 * y b := by linarith
      have := mul_le_mul_of_nonneg_right hsv h2y
      linarith
    calc (1 / 2 : ℚ) * ∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * 0) 0
        ≤ (1 / 2 : ℚ) * (∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * y b) 0 +
            ((min v e : ℕ) : ℚ) * (2 * y b)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ ≤ (v : ℚ) * y b + (1 / 2 : ℚ) * ∑ a : Fin (min v e), max (1 - 2 * x a - 4 * x b - 2 * y b) 0 := by
          linarith [hvy]
  have htot := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h1 b
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at htot
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => max (1 - 2 * x a - 4 * x b - 2 * y b) 0)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => max (1 - 2 * x a - 4 * x b - 2 * 0) 0)]
  simp only [Finset.sum_const_zero, mul_zero, add_zero]
  linarith

/-- Optimal pivot-rank parameter `r*(v, e)` for the exact closed-form minimum of `Ψ`. -/
def psi_opt_r (v e : ℕ) : ℕ :=
  let s := min v e
  let M := max v e
  if M ≤ 2 * s then 0
  else if 4 * s - 1 ≤ M then s
  else (M - 2 * s + 1) / 2

/-- Closed-form anti-triangular dual weights `θ(a, b) ∈ [0, 1]` certifying the exact global
    minimum of `Ψ(x, y)` for EVERY `(v, e)`. -/
def psi_dual_theta (v e : ℕ) (a b : Fin (min v e)) : ℚ :=
  let s := min v e
  let M := max v e
  let r := psi_opt_r v e
  if a.val < r ∨ b.val < r then 1
  else
    let m : ℕ := s - r
    let i : ℕ := a.val - r
    let j : ℕ := b.val - r
    let β : ℚ := ((M : ℚ) - (s : ℚ) - 3 * (r : ℚ)) / (3 * (m : ℚ))
    if i + j + 1 < m then β + 2 / 3
    else if i + j + 1 = m then β + 1 / 3
    else β

lemma psi_dual_theta_symm (v e : ℕ) (a b : Fin (min v e)) :
    psi_dual_theta v e a b = psi_dual_theta v e b a := by
  unfold psi_dual_theta
  by_cases h : a.val < psi_opt_r v e ∨ b.val < psi_opt_r v e
  · have h' : b.val < psi_opt_r v e ∨ a.val < psi_opt_r v e := h.symm
    rw [if_pos h, if_pos h']
  · have h' : ¬(b.val < psi_opt_r v e ∨ a.val < psi_opt_r v e) := fun h1 => h h1.symm
    rw [if_neg h, if_neg h']
    have hadd : a.val - psi_opt_r v e + (b.val - psi_opt_r v e) =
        b.val - psi_opt_r v e + (a.val - psi_opt_r v e) := Nat.add_comm _ _
    simp only [hadd]

lemma psi_dual_theta_bounds (v e : ℕ) (hv : 1 ≤ v) (he : 1 ≤ e) (a b : Fin (min v e)) :
    0 ≤ psi_dual_theta v e a b ∧ psi_dual_theta v e a b ≤ 1 := by
  unfold psi_dual_theta
  dsimp only
  have ha_lt : a.val < min v e := a.isLt
  have hb_lt : b.val < min v e := b.isLt
  have hs1 : 1 ≤ min v e := Nat.le_min.mpr ⟨hv, he⟩
  have hsM : min v e ≤ max v e := le_trans (Nat.min_le_left v e) (le_max_left v e)
  simp only [Nat.cast_min, Nat.cast_max]
  split_ifs with h1 h2 h3
  · exact ⟨by norm_num, by norm_num⟩
  · have ha : psi_opt_r v e ≤ a.val := by omega
    have hb : psi_opt_r v e ≤ b.val := by omega
    have hr_lt : psi_opt_r v e < min v e := by omega
    have hm_ge2 : 2 ≤ min v e - psi_opt_r v e := by omega
    have hm_pos : (0 : ℚ) < ((min v e - psi_opt_r v e : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < min v e - psi_opt_r v e by omega)
    have hM_lt : max v e < 4 * min v e - 1 := by
      by_contra hge; push Not at hge
      have hr_eq : psi_opt_r v e = min v e := by
        unfold psi_opt_r; dsimp only; rw [if_neg (by omega), if_pos hge]
      omega
    have hr_prop : (max v e : ℤ) - 2 * (min v e : ℤ) ≤ 2 * (psi_opt_r v e : ℤ) ∧
        3 * (psi_opt_r v e : ℤ) ≤ (max v e : ℤ) - (min v e : ℤ) := by
      by_cases hlo : max v e ≤ 2 * min v e
      · have hr0 : psi_opt_r v e = 0 := by unfold psi_opt_r; dsimp only; rw [if_pos hlo]
        omega
      · have hr_val : psi_opt_r v e = (max v e - 2 * min v e + 1) / 2 := by
          unfold psi_opt_r; dsimp only; rw [if_neg hlo, if_neg (by omega)]
        have hM_le : max v e ≤ 4 * min v e - 3 := by
          by_contra hgt; push Not at hgt
          have : max v e = 4 * min v e - 2 := by omega
          omega
        omega
    have h1q : (max v e : ℚ) - 2 * (min v e : ℚ) ≤ 2 * (psi_opt_r v e : ℚ) := by exact_mod_cast hr_prop.1
    have h2q : 3 * (psi_opt_r v e : ℚ) ≤ (max v e : ℚ) - (min v e : ℚ) := by exact_mod_cast hr_prop.2
    have hm_cast : ((min v e - psi_opt_r v e : ℕ) : ℚ) = (min v e : ℚ) - (psi_opt_r v e : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hr_lt), Nat.cast_min]
    constructor
    · have : 0 ≤ ((max v e : ℚ) - (min v e : ℚ) - 3 * (psi_opt_r v e : ℚ)) /
          (3 * ((min v e - psi_opt_r v e : ℕ) : ℚ)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    · rw [hm_cast]
      have hden : (0 : ℚ) < 3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ)) := by rw [← hm_cast]; positivity
      have : ((max v e : ℚ) - (min v e : ℚ) - 3 * (psi_opt_r v e : ℚ)) /
          (3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ))) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hden (by norm_num)]; linarith
      linarith
  · have ha : psi_opt_r v e ≤ a.val := by omega
    have hb : psi_opt_r v e ≤ b.val := by omega
    have hr_lt : psi_opt_r v e < min v e := by omega
    have hm_pos : (0 : ℚ) < ((min v e - psi_opt_r v e : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < min v e - psi_opt_r v e by omega)
    have hM_lt : max v e < 4 * min v e - 1 := by
      by_contra hge; push Not at hge
      have hr_eq : psi_opt_r v e = min v e := by
        unfold psi_opt_r; dsimp only; rw [if_neg (by omega), if_pos hge]
      omega
    have hr_prop : (max v e : ℤ) - 2 * (min v e : ℤ) ≤ 2 * (psi_opt_r v e : ℤ) ∧
        0 ≤ (max v e : ℤ) - 4 * (psi_opt_r v e : ℤ) := by
      by_cases hlo : max v e ≤ 2 * min v e
      · have hr0 : psi_opt_r v e = 0 := by unfold psi_opt_r; dsimp only; rw [if_pos hlo]
        omega
      · have hr_val : psi_opt_r v e = (max v e - 2 * min v e + 1) / 2 := by
          unfold psi_opt_r; dsimp only; rw [if_neg hlo, if_neg (by omega)]
        omega
    have h1q : (max v e : ℚ) - 2 * (min v e : ℚ) ≤ 2 * (psi_opt_r v e : ℚ) := by exact_mod_cast hr_prop.1
    have h2q : 0 ≤ (max v e : ℚ) - 4 * (psi_opt_r v e : ℚ) := by exact_mod_cast hr_prop.2
    have hm_cast : ((min v e - psi_opt_r v e : ℕ) : ℚ) = (min v e : ℚ) - (psi_opt_r v e : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hr_lt), Nat.cast_min]
    rw [hm_cast]
    have hden : (0 : ℚ) < 3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ)) := by rw [← hm_cast]; positivity
    constructor
    · have : -(1 / 3 : ℚ) ≤ ((max v e : ℚ) - (min v e : ℚ) - 3 * (psi_opt_r v e : ℚ)) /
          (3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ))) := by
        rw [le_div_iff₀ hden]; linarith
      linarith
    · have : ((max v e : ℚ) - (min v e : ℚ) - 3 * (psi_opt_r v e : ℚ)) /
          (3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ))) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ hden (by norm_num)]; linarith
      linarith
  · have ha : psi_opt_r v e ≤ a.val := by omega
    have hb : psi_opt_r v e ≤ b.val := by omega
    have hr_lt : psi_opt_r v e < min v e := by omega
    have hm_ge2 : 2 ≤ min v e - psi_opt_r v e := by omega
    have hm_pos : (0 : ℚ) < ((min v e - psi_opt_r v e : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < min v e - psi_opt_r v e by omega)
    have hM_lt : max v e < 4 * min v e - 1 := by
      by_contra hge; push Not at hge
      have hr_eq : psi_opt_r v e = min v e := by
        unfold psi_opt_r; dsimp only; rw [if_neg (by omega), if_pos hge]
      omega
    have hr_prop : (max v e : ℤ) - 2 * (min v e : ℤ) ≤ 2 * (psi_opt_r v e : ℤ) ∧
        3 * (psi_opt_r v e : ℤ) ≤ (max v e : ℤ) - (min v e : ℤ) := by
      by_cases hlo : max v e ≤ 2 * min v e
      · have hr0 : psi_opt_r v e = 0 := by unfold psi_opt_r; dsimp only; rw [if_pos hlo]
        omega
      · have hr_val : psi_opt_r v e = (max v e - 2 * min v e + 1) / 2 := by
          unfold psi_opt_r; dsimp only; rw [if_neg hlo, if_neg (by omega)]
        have hM_le : max v e ≤ 4 * min v e - 3 := by
          by_contra hgt; push Not at hgt
          have : max v e = 4 * min v e - 2 := by omega
          omega
        omega
    have h1q : (max v e : ℚ) - 2 * (min v e : ℚ) ≤ 2 * (psi_opt_r v e : ℚ) := by exact_mod_cast hr_prop.1
    have h2q : 3 * (psi_opt_r v e : ℚ) ≤ (max v e : ℚ) - (min v e : ℚ) := by exact_mod_cast hr_prop.2
    have hm_cast : ((min v e - psi_opt_r v e : ℕ) : ℚ) = (min v e : ℚ) - (psi_opt_r v e : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hr_lt), Nat.cast_min]
    rw [hm_cast]
    have hden : (0 : ℚ) < 3 * ((min v e : ℚ) - (psi_opt_r v e : ℚ)) := by rw [← hm_cast]; positivity
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hden)
    · rw [div_le_one hden]; linarith

lemma psi_dual_row_sum (v e : ℕ) (hv : 1 ≤ v) (he : 1 ≤ e) (k : Fin (min v e)) :
    let s := min v e
    let r := psi_opt_r v e
    (k.val < r → ∑ b : Fin s, psi_dual_theta v e k b = (s : ℚ)) ∧
    (r ≤ k.val → 3 * ∑ b : Fin s, psi_dual_theta v e k b =
      (((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ))) := by
  intro s r
  have hs1 : 1 ≤ s := Nat.le_min.mpr ⟨hv, he⟩
  have hve_sum : v + e = s + max v e := by omega
  constructor
  · intro hkr
    have h1 : ∀ b : Fin s, psi_dual_theta v e k b = 1 := by
      intro b; unfold psi_dual_theta; rw [if_pos (Or.inl hkr)]
    simp [h1]
  · intro hrk
    set M := max v e
    set m : ℕ := s - r
    set i : ℕ := k.val - r
    have hr_lt : r < s := by omega
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hm_cast : (m : ℚ) = (s : ℚ) - (r : ℚ) := Nat.cast_sub (le_of_lt hr_lt)
    have hi_lt : i < m := by omega
    set β : ℚ := ((M : ℚ) - (s : ℚ) - 3 * (r : ℚ)) / (3 * (m : ℚ))
    -- Partition Fin s into four disjoint subsets:
    -- S1: b < r (card r, value 1)
    -- S2: r ≤ b ∧ b < r + (m - 1 - i) (card m - 1 - i, value β + 2/3)
    -- S3: b = r + (m - 1 - i) (card 1, value β + 1/3)
    -- S4: r + (m - 1 - i) < b (card i, value β)
    have hsplit : ∑ b : Fin s, psi_dual_theta v e k b =
        (r : ℚ) * 1 + ((m - 1 - i : ℕ) : ℚ) * (β + 2 / 3) + 1 * (β + 1 / 3) + (i : ℚ) * β := by
      have hsum_val : ∀ b : Fin s, psi_dual_theta v e k b =
          (if b.val < r then (1 : ℚ) else 0)
          + (if r ≤ b.val ∧ b.val < r + (m - 1 - i) then β + 2 / 3 else 0)
          + (if b.val = r + (m - 1 - i) then β + 1 / 3 else 0)
          + (if r + (m - 1 - i) < b.val then β else 0) := by
        intro b
        unfold psi_dual_theta
        have hnotk : ¬ k.val < r := by omega
        by_cases hbr : b.val < r
        · rw [if_pos (Or.inr hbr), if_pos hbr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        · rw [if_neg (by omega), if_neg hbr]
          by_cases hlt : i + (b.val - r) + 1 < m
          · rw [if_pos hlt, if_pos (by omega), if_neg (by omega), if_neg (by omega)]; ring
          · by_cases heq : i + (b.val - r) + 1 = m
            · rw [if_neg hlt, if_pos heq, if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
            · rw [if_neg hlt, if_neg heq, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
      simp_rw [hsum_val, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
               Finset.sum_const, nsmul_eq_mul]
      have c1 : (Finset.univ.filter fun b : Fin s => b.val < r).card = r := by
        have hbij : (Finset.univ.filter fun b : Fin s => b.val < r).card =
            (Finset.range r).card := by
          refine Finset.card_bij (fun b _ => b.val) ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact Finset.mem_range.mpr hb
          · intro a _ b _ h; exact Fin.ext h
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
        rw [hbij, Finset.card_range]
      have c2 : (Finset.univ.filter fun b : Fin s => r ≤ b.val ∧ b.val < r + (m - 1 - i)).card =
          m - 1 - i := by
        have hbij : (Finset.univ.filter fun b : Fin s => r ≤ b.val ∧ b.val < r + (m - 1 - i)).card =
            (Finset.range (m - 1 - i)).card := by
          refine Finset.card_bij (fun b _ => b.val - r) ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hblt := b.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨r + n, by omega⟩, by simp; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      have c3 : (Finset.univ.filter fun b : Fin s => b.val = r + (m - 1 - i)).card = 1 := by
        have hset : (Finset.univ.filter fun b : Fin s => b.val = r + (m - 1 - i)) =
            {⟨r + (m - 1 - i), by omega⟩} := by
          ext b; simp [Fin.ext_iff]
        rw [hset, Finset.card_singleton]
      have c4 : (Finset.univ.filter fun b : Fin s => r + (m - 1 - i) < b.val).card = i := by
        have hbij : (Finset.univ.filter fun b : Fin s => r + (m - 1 - i) < b.val).card =
            (Finset.range i).card := by
          refine Finset.card_bij (fun b _ => b.val - (r + (m - 1 - i) + 1)) ?_ ?_ ?_
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hblt := b.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨r + (m - 1 - i) + 1 + n, by omega⟩, by simp; omega, by dsimp; omega⟩
        rw [hbij, Finset.card_range]
      rw [c1, c2, c3, c4]; norm_num
    rw [hsplit]
    have hm1i : ((m - 1 - i : ℕ) : ℚ) = (m : ℚ) - 1 - (i : ℚ) := by
      have h1 : 1 + i ≤ m := by omega
      have : m - 1 - i = m - (1 + i) := by omega
      rw [this, Nat.cast_sub h1]; push_cast; ring
    have hi_cast : (i : ℚ) = (k.val : ℚ) - (r : ℚ) := Nat.cast_sub hrk
    have hve_q : (v : ℚ) + (e : ℚ) = (s : ℚ) + (M : ℚ) := by exact_mod_cast hve_sum
    have h3mβ : 3 * (m : ℚ) * β = (M : ℚ) - (s : ℚ) - 3 * (r : ℚ) := by
      dsimp only [β]; field_simp [ne_of_gt hm_pos]
    rw [hm1i]
    have hlin : 3 * ((r : ℚ) * 1 + ((m : ℚ) - 1 - (i : ℚ)) * (β + 2 / 3) + 1 * (β + 1 / 3) + (i : ℚ) * β)
        = 3 * (r : ℚ) + 3 * (m : ℚ) * β + 2 * (m : ℚ) - 1 - 2 * (i : ℚ) := by ring
    rw [hlin, h3mβ, hm_cast, hi_cast]
    push_cast
    linarith

/-- Exact global lower bound for `Ψ(x, y)` across ALL `(v, e) ≥ 1`:
    `((v - r*)(e - r*) + 3 s r*) / 6 ≤ Ψ(x, y)` for EVERY `x, y ≥ 0`, where `s = min v e`
    and `r* = psi_opt_r v e`. In particular:
    - for all `e ≥ v`, this equals `zero_truth_wide_obj v e (zero_truth_wide_r v e)`;
    - for all `e ≤ v ≤ 2e`, `r* = 0` and this equals `ve / 6`;
    - for `2e + 2 ≤ v < 3e`, `min Ψ < ve / 6` (e.g. `(8,3) ↦ 23/6`, `(10,4) ↦ 39/6`),
      requiring the polar-interlacing upper bound below instead of `Ψ`. -/
theorem zero_truth_psi_dual_certificate (v e : ℕ) (hv : 1 ≤ v) (he : 1 ≤ e)
    (x y : Fin (min v e) → ℚ) (hx : ∀ k, 0 ≤ x k) (hy : ∀ b, 0 ≤ y b) :
    let s := min v e
    let r := psi_opt_r v e
    ((((v - r) * (e - r) + 3 * s * r : ℕ) : ℚ)) / 6 ≤ zero_truth_psi v e x y := by
  intro s r
  have hy_step := zero_truth_psi_y_nonneg v e x y hy
  refine le_trans ?_ hy_step
  unfold zero_truth_psi
  simp only [Finset.sum_const_zero, mul_zero, add_zero, sub_zero]
  have hs1 : 1 ≤ s := Nat.le_min.mpr ⟨hv, he⟩
  have hrv : r ≤ v := by
    have : r ≤ s := by unfold r psi_opt_r; dsimp only; split_ifs <;> omega
    exact le_trans this (Nat.min_le_left v e)
  have hre : r ≤ e := by
    have : r ≤ s := by unfold r psi_opt_r; dsimp only; split_ifs <;> omega
    exact le_trans this (Nat.min_le_right v e)
  have hrs : r ≤ s := by unfold r psi_opt_r; dsimp only; split_ifs <;> omega
  -- Pointwise lower bound: max(1 - 2x_a - 4x_b, 0) ≥ θ(a, b) * (1 - 2x_a - 4x_b)
  have hpt : ∀ a b : Fin s,
      psi_dual_theta v e a b * (1 - 2 * x a - 4 * x b) ≤ max (1 - 2 * x a - 4 * x b) 0 := by
    intro a b
    obtain ⟨h0, h1⟩ := psi_dual_theta_bounds v e hv he a b
    have hL := le_max_left (1 - 2 * x a - 4 * x b) 0
    have hR := le_max_right (1 - 2 * x a - 4 * x b) 0
    nlinarith
  have hsum_ab : ∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b * (1 - 2 * x a - 4 * x b)
      ≤ ∑ a : Fin s, ∑ b : Fin s, max (1 - 2 * x a - 4 * x b) 0 :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
  -- Expand the dual sum into constant + linear in x
  have hexp : (1 / 2) * ∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b * (1 - 2 * x a - 4 * x b)
      = (1 / 2) * (∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b)
        - ∑ k : Fin s, (3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k := by
    have h1 : ∀ a b : Fin s, psi_dual_theta v e a b * (1 - 2 * x a - 4 * x b) =
        psi_dual_theta v e a b - 2 * (psi_dual_theta v e a b * x a)
        - 4 * (psi_dual_theta v e a b * x b) := fun a b => by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hA : ∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b * x a =
        ∑ k : Fin s, (∑ b : Fin s, psi_dual_theta v e k b) * x k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul]
    have hB : ∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b * x b =
        ∑ k : Fin s, (∑ b : Fin s, psi_dual_theta v e k b) * x k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsym : ∀ a : Fin s, psi_dual_theta v e a k * x k = psi_dual_theta v e k a * x k := by
        intro a; rw [psi_dual_theta_symm]
      simp_rw [hsym, ← Finset.sum_mul]
    rw [hA, hB]
    have hC : ∑ k : Fin s, (3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k =
        3 * ∑ k : Fin s, (∑ b : Fin s, psi_dual_theta v e k b) * x k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hC]; ring
  -- Nonnegativity of remaining x_k coefficients
  have hx_nonneg : 0 ≤ ∑ k : Fin s,
      ((((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) -
        3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k := by
    apply Finset.sum_nonneg
    intro k _
    obtain ⟨hlt, hge⟩ := psi_dual_row_sum v e hv he k
    apply mul_nonneg _ (hx k)
    by_cases hkr : k.val < r
    · rw [hlt hkr]
      have hbound : 2 * (k.val + 1) ≤ max v e - 2 * s + 1 ∧ 2 * s ≤ max v e + 1 := by
        unfold r psi_opt_r at hkr; dsimp only at hkr
        split_ifs at hkr <;> omega
      have hve : (v + e : ℕ) = s + max v e := by omega
      have hq : (3 : ℚ) * (s : ℚ) ≤ ((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ) := by
        have hz : 3 * (s : ℤ) ≤ (v + e + 1 : ℤ) - 2 * (k.val + 1 : ℤ) := by omega
        exact_mod_cast hz
      linarith
    · rw [hge (by omega)]; linarith
  -- Evaluate the constant term (1/2) * ∑ a, ∑ b, θ(a, b) = ((v-r)(e-r) + 3sr) / 6
  have hconst : (1 / 2) * (∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b) =
      ((((v - r) * (e - r) + 3 * s * r : ℕ) : ℚ)) / 6 := by
    have h3sum : 3 * (∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b) =
        ∑ a : Fin s, (if a.val < r then (3 * (s : ℚ))
          else (((v + e + 1 : ℕ) : ℚ) - 2 * ((a.val + 1 : ℕ) : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      obtain ⟨hlt, hge⟩ := psi_dual_row_sum v e hv he a
      by_cases har : a.val < r
      · rw [if_pos har, hlt har]
      · rw [if_neg har, hge (by omega)]
    have hsplit : ∑ a : Fin s, (if a.val < r then (3 * (s : ℚ))
        else (((v + e + 1 : ℕ) : ℚ) - 2 * ((a.val + 1 : ℕ) : ℚ))) =
        (r : ℚ) * (3 * (s : ℚ)) +
        ∑ j ∈ Finset.range (s - r),
          (((v + e + 1 : ℕ) : ℚ) - 2 * (((r + j + 1 : ℕ) : ℚ))) := by
      rw [Finset.sum_ite]
      have h1 : (Finset.univ.filter fun a : Fin s => a.val < r).card = r := by
        have hbij : (Finset.univ.filter fun a : Fin s => a.val < r).card = (Finset.range r).card := by
          refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Finset.mem_range.mpr ha
          · intro a _ b _ h; exact Fin.ext h
          · intro n hn; rw [Finset.mem_range] at hn
            exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
        rw [hbij, Finset.card_range]
      rw [Finset.sum_const, h1, nsmul_eq_mul]
      congr 1
      refine Finset.sum_bij (fun a _ => a.val - r) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        have halt := a.isLt
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha hb
        exact Fin.ext (by omega)
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨⟨r + j, by omega⟩, by simp, by dsimp; omega⟩
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        have : r + (a.val - r) + 1 = a.val + 1 := by omega
        rw [this]
    -- Compute ∑_{j=0}^{m-1} (v+e+1 - 2(r+j+1)) = (s-r)(v+e-r-s)
    have hgauss : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
      intro m; induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have htail : ∑ j ∈ Finset.range (s - r),
        (((v + e + 1 : ℕ) : ℚ) - 2 * (((r + j + 1 : ℕ) : ℚ))) =
        ((s - r : ℕ) : ℚ) * ((v : ℚ) + (e : ℚ) - (r : ℚ) - (s : ℚ)) := by
      have hrew : ∀ j : ℕ, (((v + e + 1 : ℕ) : ℚ) - 2 * (((r + j + 1 : ℕ) : ℚ))) =
          ((v : ℚ) + (e : ℚ) - 2 * (r : ℚ) - 1) - 2 * (j : ℚ) := by
        intro j; push_cast; ring
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
               ← Finset.mul_sum, hgauss]
      have hsr : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := Nat.cast_sub hrs
      rw [hsr]; ring
    have hve_prod : ((s : ℚ) - (r : ℚ)) * ((v : ℚ) + (e : ℚ) - (r : ℚ) - (s : ℚ)) =
        ((v : ℚ) - (r : ℚ)) * ((e : ℚ) - (r : ℚ)) := by
      rcases le_total v e with hle | hle
      · have hs : s = v := min_eq_left hle; rw [hs]; ring
      · have hs : s = e := min_eq_right hle; rw [hs]; ring
    have hsr : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := Nat.cast_sub hrs
    rw [htail, hsr, hve_prod] at hsplit
    push_cast [Nat.cast_sub hrv, Nat.cast_sub hre]
    linarith
  have hcombine : (∑ k : Fin s, (((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) * x k)
      + (1 / 2) * ∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b * (1 - 2 * x a - 4 * x b)
      = (1 / 2) * (∑ a : Fin s, ∑ b : Fin s, psi_dual_theta v e a b)
        + ∑ k : Fin s,
            ((((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) -
              3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k := by
    rw [hexp]
    have hsub : ∑ k : Fin s, ((((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) -
        3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k =
        (∑ k : Fin s, (((v + e + 1 : ℕ) : ℚ) - 2 * ((k.val + 1 : ℕ) : ℚ)) * x k) -
        ∑ k : Fin s, (3 * ∑ b : Fin s, psi_dual_theta v e k b) * x k := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  linarith

/-- Narrow zero-truth regime `2e + 1 ≤ v ≤ 3e - 1`: exact closed-form weights `w_i`, `θ_{ij}`,
    and `p_i` satisfy `0 < p₁ < p₂ < ... < p_e < v` and the strict multi-scale layer-cake
    margin for the signed branch with counts `m,s` across ALL `e ≥ 2`, `2e + 1 ≤ v ≤ 3e - 1`,
    `1 ≤ r < e`, `0 ≤ m ≤ e - r`, and `r < s ≤ e - r`. -/
theorem zero_truth_mid_narrow_multiscale_convergent (v e r m s : ℤ)
    (he : 2 ≤ e) (hv_lo : 2 * e + 1 ≤ v) (hv_hi : v ≤ 3 * e - 1)
    (hr1 : 1 ≤ r) (hre : r < e) (_hm0 : 0 ≤ m) (hm : m ≤ e - r)
    (hs_lo : r < s) (hs_hi : s ≤ e - r) :
    -- (1) Strict row-exponent bounds: 0 < p₁ < p₂ < ... < p_e < v (cleared by 3e)
    0 < 3 * e * (e + 1) - 2 * (3 * e - v) ∧
    0 < 4 * v - 6 * e ∧
    0 < e * (3 * e - v) + 2 * v - 3 * e ∧
    -- (2) Strict multi-scale layer-cake margin: 3e times the margin for the signed branch
    0 < 3 * e * ((e - r) * (v - r) + r * (v - e + s))
        - m * (2 * e * v - 3 * e * r + (2 * v - 3 * e) * (e - m))
        - s * (e * v + (3 * e - v) * (e - s)) := by
  refine ⟨by nlinarith, by omega, by nlinarith, ?_⟩
  set a : ℤ := e - r - m
  set b : ℤ := e - r - s
  have ha0 : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have h2r : 2 * r + 1 ≤ e := by omega
  -- Linearity in v between v = 2e and v = 3e:
  -- e * D(v) = (3e - v) * D(2e) + (v - 2e) * D(3e)
  have hD2 : 0 < e * (a ^ 2 + a * (3 * e - r) + b ^ 2 + b * (e - r) + r * (4 * e - r)) := by
    have : 0 < r * (4 * e - r) := by nlinarith
    have : 0 ≤ a * (3 * e - r) := by nlinarith
    have : 0 ≤ b * (e - r) := by nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hD3 : 0 < 3 * e * (a ^ 2 + a * (e + r) + b * (e - r) + 2 * e * r) := by
    have : 0 < 2 * e * r := by nlinarith
    have : 0 ≤ a * (e + r) := by nlinarith
    have : 0 ≤ b * (e - r) := by nlinarith
    nlinarith [sq_nonneg a]
  have hlin : e * (3 * e * ((e - r) * (v - r) + r * (v - e + s))
        - m * (2 * e * v - 3 * e * r + (2 * v - 3 * e) * (e - m))
        - s * (e * v + (3 * e - v) * (e - s)))
      = (3 * e - v) * (e * (a ^ 2 + a * (3 * e - r) + b ^ 2 + b * (e - r) + r * (4 * e - r)))
      + (v - 2 * e) * (3 * e * (a ^ 2 + a * (e + r) + b * (e - r) + 2 * e * r)) := by
    dsimp only [a, b]; ring
  have hpos : 0 < e * (3 * e * ((e - r) * (v - r) + r * (v - e + s))
        - m * (2 * e * v - 3 * e * r + (2 * v - 3 * e) * (e - m))
        - s * (e * v + (3 * e - v) * (e - s))) := by
    rw [hlin]; nlinarith
  nlinarith

/-- Narrow zero-truth regime `v ≥ 3e`: with the exact corrected determinant power
    `D^{-e^2/2} = (det(ÊᵀÊ) det(Ĝ_U))^{-e/2}` and `p_i = v - 2e + 2i - 1`,
    the multi-scale layer-cake margin is strictly positive across ALL `v ≥ 3e`, `1 ≤ r < e`,
    `0 ≤ m ≤ e - r`, and `r < s ≤ e - r`. -/
theorem zero_truth_high_narrow_multiscale_convergent (v e r m s : ℤ)
    (he : 2 ≤ e) (hv : 3 * e ≤ v) (hr1 : 1 ≤ r) (_hre : r < e)
    (_hm0 : 0 ≤ m) (hm : m ≤ e - r) (hs_lo : r < s) (hs_hi : s ≤ e - r) :
    0 < (e - r) * (v - r) - m * (v - m - r) ∧
    0 < (e - r) * (v - r) - m * (v - m - r) - (s * e - r * (v - e + s)) := by
  have hm_bound : m * (v - m - r) ≤ (e - r) * (v - e) := by
    have hdiff : (e - r) * (v - e) - m * (v - m - r) = (e - r - m) * (v - e - m) := by ring
    have h1 : 0 ≤ e - r - m := by omega
    have h2 : 0 ≤ v - e - m := by omega
    have hprod : 0 ≤ (e - r - m) * (v - e - m) := mul_nonneg h1 h2
    linarith
  constructor
  · have : 0 < (e - r) ^ 2 := by nlinarith
    nlinarith
  · have h1 : (e - r) * (v - r) - (e - r) * (v - e) - (s * e - r * (v - e + s))
        = (e - r) ^ 2 - s * e + r * (v - e + s) := by ring
    have h2 : (e - r) ^ 2 - s * e + r * (3 * e - e + s) = e * (e - s) + r * (r + s) := by ring
    have h3 : r * (3 * e - e + s) ≤ r * (v - e + s) := by nlinarith
    have h4 : 0 < e * (e - s) + r * (r + s) := by nlinarith
    linarith

/-- Wide zero-truth exact duality cancellation (`2v < e < 4v - 1`):
    for ANY `x_1..x_v`, `w_1..w_v`, `g_1..g_v`, `m_1..m_v` satisfying the exact determinant
    identities `∑ g_j = ∑ w_b - ∑ x_i` and `∑ m_j = ∑ w_b + ∑ x_i`,
    the linear terms cancel `∑ w_b` identically and equal `E₀(x) = v^2 / 2 - 3 v ∑ x_i`. -/
theorem zero_truth_wide_duality_identity (v : ℕ) (S_x S_w S_g S_m : ℚ)
    (hg : S_g = S_w - S_x) (hm : S_m = S_w + S_x) :
    (v : ℚ) * S_g + ((v : ℚ) ^ 2 / 2 - (v : ℚ) * S_x - (v : ℚ) * S_m) =
      (v : ℚ) ^ 2 / 2 - 3 * (v : ℚ) * S_x := by
  rw [hg, hm]; ring

/-- Generic-teacher multi-scale linear layer-cake pointwise inequality:
    for EVERY `p, k ≥ 1`, EVERY singular-value rank `1 ≤ r ≤ min p k`, and EVERY active row
    count `m ≥ 0` obeying exact multi-scale Haar feasibility `m + r ≤ p`,
    putting `c_r = if r = min p k then 0 else min ((p - r)(k - r)) (p + k - 1 - r)`,
    we have `min (p + k - 1) (k * m) ≤ c_r + m * r` universally (handling arbitrary multi-scale
    singular values, including `(v, k) = (6, 3)` at `(1, τ, τ², 0, 0, 0)`). -/
theorem multiscale_linear_layercake (p k r m : ℤ)
    (hp : 1 ≤ p) (_hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrp : r ≤ p) (hrk : r ≤ k)
    (hm0 : 0 ≤ m) (hfeas : m + r ≤ p) :
    let c := if r = min p k then 0 else min ((p - r) * (k - r)) (p + k - 1 - r)
    min (p + k - 1) (k * m) ≤ c + m * r := by
  intro c
  dsimp only [c]
  split_ifs with hfull
  · by_cases hpk : p ≤ k
    · have hr_eq : r = p := by rw [min_eq_left hpk] at hfull; exact hfull
      have hm_zero : m = 0 := by omega
      subst hm_zero; exact le_trans (min_le_right _ _) (by omega)
    · have hr_eq : r = k := by rw [min_eq_right (by omega)] at hfull; exact hfull
      rw [hr_eq, zero_add, mul_comm]; exact min_le_right _ _
  · have hr_lt_p : r < p := by
      rcases le_total p k with hle | hle
      · rw [min_eq_left hle] at hfull; omega
      · omega
    have hr_lt_k : r < k := by
      rcases le_total p k with hle | hle
      · omega
      · rw [min_eq_right hle] at hfull; omega
    rw [← min_add_add_right]
    apply le_min
    · -- Need min(p+k-1, k*m) ≤ (p-r)*(k-r) + m*r
      have hkm : k * m ≤ (p - r) * (k - r) + m * r := by
        have hid : (p - r) * (k - r) + m * r - k * m = (k - r) * (p - r - m) := by ring
        nlinarith
      exact le_trans (min_le_right _ _) hkm
    · -- Need min(p+k-1, k*m) ≤ (p+k-1-r) + m*r
      by_cases hm1 : m = 0
      · subst hm1; exact le_trans (min_le_right _ _) (by omega)
      · have hm_ge1 : 1 ≤ m := by omega
        have hv1 : p + k - 1 ≤ (p + k - 1 - r) + m * r := by nlinarith
        exact le_trans (min_le_left _ _) hv1

/-- Global joint `(M₁, M₂)` multi-scale layer-cake pointwise inequality (determinantal branch):
    NO assumption `k*m₁ + 2*k*m₂ ≤ v - 1`, and INCLUDES full first rank `r₁ = min p k` with
    second rank loss `r₂ < min (p - r₁) r₁`. -/
theorem multiscale_joint_layercake_det (p k r₁ r₂ m₁ m₂ : ℤ)
    (_hp : 1 ≤ p) (hk : 1 ≤ k)
    (hr1_lo : 1 ≤ r₁) (hr1_p : r₁ ≤ p) (hr1_k : r₁ ≤ k)
    (hr2_lo : 0 ≤ r₂) (hr2_hi : r₂ ≤ r₁) (hr12_p : r₁ + r₂ ≤ p)
    (hm2_lo : 0 ≤ m₂) (hm21 : m₂ ≤ m₁)
    (hfeas1 : m₁ + r₁ ≤ p) (hfeas2 : m₂ + r₁ + r₂ ≤ p) :
    min (p + k - 1) (k * (m₁ + m₂)) ≤
      (p - r₁) * (k - r₁) + (p - r₁ - r₂) * (r₁ - r₂) + m₁ * r₁ + m₂ * r₂ := by
  by_cases hsum : m₁ + m₂ ≤ p - r₁
  · -- Subcase A1: beats k * (m₁ + m₂)
    have h1 : k * (m₁ + m₂) ≤ (p - r₁) * (k - r₁) + (p - r₁ - r₂) * (r₁ - r₂) + m₁ * r₁ + m₂ * r₂ := by
      have hid : (p - r₁) * (k - r₁) + (p - r₁ - r₂) * (r₁ - r₂) + m₁ * r₁ + m₂ * r₂ - k * (m₁ + m₂)
          = (k - r₁) * (p - r₁ - m₁ - m₂) + (r₁ - r₂) * (p - r₁ - r₂ - m₂) := by ring
      nlinarith
    exact le_trans (min_le_right _ _) h1
  · -- Subcase A2: beats p + k - 1
    have hge : p - r₁ + 1 ≤ m₁ + m₂ := by omega
    have hm2_ge1 : 1 ≤ m₂ := by omega
    have hm1_ge1 : 1 ≤ m₁ := by omega
    have hv1 : p + k - 1 ≤ (p - r₁) * (k - r₁) + (p - r₁ - r₂) * (r₁ - r₂) + m₁ * r₁ + m₂ * r₂ := by
      by_cases hfull : r₁ = k
      · subst hfull
        have hid : (p - r₁) * (r₁ - r₁) + (p - r₁ - r₂) * (r₁ - r₂) + m₁ * r₁ + m₂ * r₂ - (p + r₁ - 1)
            = (p - r₁ - r₂ - 1) * (r₁ - r₂ - 1) + (m₁ - 1) * r₁ + (m₂ - 2) * r₂ := by ring
        by_cases hr2_eq : r₂ = r₁
        · subst hr2_eq; nlinarith
        · by_cases hm2_eq : m₂ = 1
          · have hm1_ge : p - r₁ ≤ m₁ := by omega
            have hr2_le : r₂ + 1 ≤ p - r₁ := by omega
            have hlin1 : 0 ≤ (m₁ - 1) * r₁ + (m₂ - 2) * r₂ := by nlinarith
            have hprod1 : 0 ≤ (p - r₁ - r₂ - 1) * (r₁ - r₂ - 1) := by
              have : 0 ≤ p - r₁ - r₂ - 1 := by omega
              have : 0 ≤ r₁ - r₂ - 1 := by omega
              nlinarith
            linarith
          · have hm2_ge2 : 2 ≤ m₂ := by omega
            have hprod1 : 0 ≤ (p - r₁ - r₂ - 1) * (r₁ - r₂ - 1) := by
              have : 0 ≤ p - r₁ - r₂ - 1 := by omega
              have : 0 ≤ r₁ - r₂ - 1 := by omega
              nlinarith
            nlinarith
      · have hr1_lt : r₁ < k := by omega
        by_cases hm1_eq : m₁ = 1
        · have hm2_eq : m₂ = 1 := by omega
          have hpr1 : p - r₁ = 1 := by omega
          have hr2_zero : r₂ = 0 := by omega
          subst hm1_eq hm2_eq hr2_zero; nlinarith
        · have hm1_ge2 : 2 ≤ m₁ := by omega
          have hid : (p - r₁) * (k - r₁) + m₁ * r₁ - (p + k - 1) =
              (p - r₁ - 1) * (k - r₁ - 1) + (m₁ - 2) * r₁ := by ring
          have h1 : 0 ≤ (p - r₁ - 1) * (k - r₁ - 1) + (m₁ - 2) * r₁ := by nlinarith
          have h2 : 0 ≤ (p - r₁ - r₂) * (r₁ - r₂) + m₂ * r₂ := by nlinarith
          linarith
    exact le_trans (min_le_left _ _) hv1

/-- Global joint `(M₁, M₂)` multi-scale layer-cake pointwise inequality (partition / `q`-sparse branch,
    including full first rank `r₁ = k < p` with `c = v - 2 - r₂`). -/
theorem multiscale_joint_layercake_qsparse (p k r₁ r₂ m₁ m₂ : ℤ)
    (_hp : 1 ≤ p) (hk : 1 ≤ k) (hr1 : 1 ≤ r₁) (hr1_p : r₁ ≤ p) (hr2 : 0 ≤ r₂) (hr2k : r₂ < k)
    (hm2 : 0 ≤ m₂) (hm21 : m₂ ≤ m₁) :
    -- Branch 1: r₁ < min p k, c = p + k - 1 - r₁
    min (p + k - 1) (k * (m₁ + m₂)) ≤ (p + k - 1 - r₁) + m₁ * r₁ + m₂ * r₂ ∧
    -- Branch 2: r₁ = k < p, c = p + k - 2 - r₂
    (k < p → min (p + k - 1) (k * (m₁ + m₂)) ≤ (p + k - 2 - r₂) + m₁ * k + m₂ * r₂) := by
  constructor
  · by_cases hm1 : m₁ = 0
    · have hm2z : m₂ = 0 := by omega
      subst hm1 hm2z
      exact le_trans (min_le_right _ _) (by omega)
    · have : 1 ≤ m₁ := by omega
      exact le_trans (min_le_left _ _) (by nlinarith)
  · intro hkp
    by_cases hm1 : m₁ = 0
    · have hm2z : m₂ = 0 := by omega
      subst hm1 hm2z
      exact le_trans (min_le_right _ _) (by omega)
    · have : 1 ≤ m₁ := by omega
      exact le_trans (min_le_left _ _) (by nlinarith)

/-- Emptiness of `q ≥ 2` large-block partition strata for generic `E₀`: whenever `q ≥ 2` blocks
    have size `> p` (total `d₀ ≤ k - p`) and `r₁ < p`, total codimension exceeds `dim S^{v-2} = v - 2`. -/
theorem multiscale_two_large_blocks_empty (p k r₁ d₀ : ℤ)
    (hr1 : r₁ < p) (hd0 : d₀ ≤ k - p) :
    p + k - 2 < 2 * (p - 1) + d₀ + (p - r₁) * (k - d₀ - r₁) := by
  have h1 : 1 ≤ p - r₁ := by omega
  have h2 : 1 ≤ k - d₀ - r₁ := by omega
  have h3 : k - d₀ - r₁ ≤ (p - r₁) * (k - d₀ - r₁) := by nlinarith
  linarith

/-- Recursive Schur-complement codimension preservation (inductive step on `v` for `q = 1`
    large-block strata with `k_kr = k - d₀ - r₁` free Krylov columns):
    both the determinantal branch and the `q`-sparse branch preserve `c_{r₁ + r'}`. -/
theorem multiscale_recursive_codim_bound (p k r₁ d₀ r' r_a : ℤ)
    (hp_rem : 1 ≤ p - r₁ - r') (hra_le : r_a ≤ r') (hd0 : r_a ≤ d₀) :
    let k_kr := k - d₀ - r₁
    -- Determinantal branch
    (p - r₁ - r') * (k - r₁ - r') ≤
      (p - r₁ - r_a) * (d₀ - r_a) + (p - r₁ - r') * max (k_kr - (r' - r_a)) 0 ∧
    -- q-sparse branch (v₁ = p + d₀)
    p + k - 1 - (r₁ + r') ≤
      (p + d₀ - 1 - r_a) + (p - r₁ - r') * max (k_kr - (r' - r_a)) 0 := by
  intro k_kr
  constructor
  · have h1 : (p - r₁ - r') * (d₀ - r_a) ≤ (p - r₁ - r_a) * (d₀ - r_a) := by nlinarith
    have h2 : k_kr - (r' - r_a) ≤ max (k_kr - (r' - r_a)) 0 := le_max_left _ _
    have h3 : (p - r₁ - r') * (k_kr - (r' - r_a)) ≤
        (p - r₁ - r') * max (k_kr - (r' - r_a)) 0 := by nlinarith
    have hid : (p - r₁ - r') * (d₀ - r_a) + (p - r₁ - r') * (k_kr - (r' - r_a)) =
        (p - r₁ - r') * (k - r₁ - r') := by dsimp only [k_kr]; ring
    linarith
  · by_cases hpos : 0 ≤ k_kr - (r' - r_a)
    · rw [max_eq_left hpos]
      have h1 : k_kr - (r' - r_a) ≤ (p - r₁ - r') * (k_kr - (r' - r_a)) := by nlinarith
      dsimp only [k_kr] at h1; linarith
    · push Not at hpos
      rw [max_eq_right (le_of_lt hpos)]
      dsimp only [k_kr] at hpos; linarith

/-- Case D1 uniform inner-tube + annulus integral identity (valid for ALL `0 ≤ δ_p ≤ δ_{p-1}`,
    including equal tolerances `δ_p = δ_{p-1}`):
    `(1/2) δ_{p-1}^{k-1} δ_p^{k+1} + δ_{p-1}^{k-1} δ_p^k (δ_{p-1} - δ_p)
      = δ_{p-1}^{k-1} δ_p^k (δ_{p-1} - (1/2) δ_p) ∈ [(1/2) δ_{p-1}^k δ_p^k, δ_{p-1}^k δ_p^k]`. -/
theorem case_D1_uniform_tube (k : ℕ) (δ_p δ_pm1 : ℚ) (h0 : 0 ≤ δ_p) (hle : δ_p ≤ δ_pm1) :
    (1 / 2) * δ_pm1 ^ (k - 1) * δ_p ^ (k + 1) + δ_pm1 ^ (k - 1) * δ_p ^ k * (δ_pm1 - δ_p)
      = δ_pm1 ^ (k - 1) * δ_p ^ k * (δ_pm1 - (1 / 2) * δ_p) ∧
    (1 / 2) * δ_pm1 ^ (k - 1) * δ_p ^ k * δ_pm1
      ≤ δ_pm1 ^ (k - 1) * δ_p ^ k * (δ_pm1 - (1 / 2) * δ_p) ∧
    δ_pm1 ^ (k - 1) * δ_p ^ k * (δ_pm1 - (1 / 2) * δ_p)
      ≤ δ_pm1 ^ (k - 1) * δ_p ^ k * δ_pm1 := by
  have hpm1 : 0 ≤ δ_pm1 := le_trans h0 hle
  have h1 : 0 ≤ δ_pm1 ^ (k - 1) * δ_p ^ k := mul_nonneg (pow_nonneg hpm1 _) (pow_nonneg h0 _)
  refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

/-- Global anti-diagonal joint-slide identity (Step 5, Case 2: `x₁ = t < 1/4 < x_j`,
    `x₁ + x_j = 1/2`): sliding `(x₁, x_j, t) ↦ (x₁ + δ, x_j - δ, t + δ)` preserves `x₁ = t`
    and changes `(v - 1) t + k ∑ (x_ℓ - t)_+` by `-(k - 1)(p - 1) δ ≤ 0`. -/
theorem global_antidiagonal_joint_slide (p k : ℤ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    (p + k - 1) - k * (p - 2) - 2 * k = -((k - 1) * (p - 1)) ∧
    (p + k - 1) - k * (p - 2) - 2 * k ≤ 0 := by
  have hid : (p + k - 1) - k * (p - 2) - 2 * k = -((k - 1) * (p - 1)) := by ring
  exact ⟨hid, by rw [hid]; nlinarith⟩

#print axioms gauge_block_elimination
#print axioms zero_truth_psi_y_nonneg
#print axioms psi_dual_theta_symm
#print axioms psi_dual_theta_bounds
#print axioms psi_dual_row_sum
#print axioms zero_truth_psi_dual_certificate
#print axioms zero_truth_mid_narrow_multiscale_convergent
#print axioms zero_truth_high_narrow_multiscale_convergent
#print axioms zero_truth_wide_duality_identity
#print axioms multiscale_linear_layercake
#print axioms multiscale_joint_layercake_det
#print axioms multiscale_joint_layercake_qsparse
#print axioms multiscale_two_large_blocks_empty
#print axioms multiscale_recursive_codim_bound
#print axioms case_D1_uniform_tube
#print axioms global_antidiagonal_joint_slide

end MAIS_O68

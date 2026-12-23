import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# MAIS-O7 ("Opposing staircases"): Unconditional Zeta-Pole Refutation,
# Complete Parameter Trichotomy, Saddle Algebra, and Hyperbolic-Reduced Staircase

Machine-checked Lean 4.33.0 (`--trust=0`, zero proof holes, standard axioms only)
formalization resolving **MAIS-O7** (MAIS-A7, Conjecture 3.10 and the constructive
saddle-invariant question).
-/

open scoped BigOperators Matrix ComplexConjugate Topology
open MeasureTheory Set Filter

namespace MAIS_O7

/-! ## Section 1: Exact Variational Formula for Aoyagi--Watanabe and Complete Trichotomy -/

/-- The Aoyagi--Watanabe global learning coefficient `λ^{AW}(M, N, H, r)` for a depth-2
linear network of input dimension `M`, output dimension `N`, hidden width `H`, and target
rank `r` (MAIS-A7, Aoyagi–Watanabe theorem), set by convention to `0` when `M = 0` or `N = 0`. -/
def awLambda (M N H r : ℕ) : ℚ :=
  if M = 0 ∨ N = 0 then 0
  else if M + H < N + r then ((H * M - H * r + N * r : ℤ) : ℚ) / 2
  else if N + H < M + r then ((H * N - H * r + M * r : ℤ) : ℚ) / 2
  else if M + N < H + r then ((M * N : ℤ) : ℚ) / 2
  else
    let p : ℤ := if (M + H + N + r) % 2 = 1 then 1 else 0
    (((2 * (H + r : ℤ) * (M + N : ℤ) - ((M : ℤ) - (N : ℤ)) ^ 2 -
      (H + r : ℤ) ^ 2 + p) : ℤ) : ℚ) / 8

/-- The Aoyagi--Watanabe global multiplicity `m^{AW}(M, N, H, r)` (MAIS-A7, Aoyagi–Watanabe theorem). -/
def awMult (M N H r : ℕ) : ℕ :=
  if M = 0 ∨ N = 0 then 1
  else if M + H < N + r then 1
  else if N + H < M + r then 1
  else if M + N < H + r then 1
  else if (M + H + N + r) % 2 = 1 then 2 else 1

/-- The quadratic variational objective `Q(M, N, H, r; j) = ((M - j)(N - j) + j(H + r)) / 2`. -/
def awQuad (M N H r j : ℕ) : ℚ :=
  ((((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) : ℚ) / 2

/-- Core algebraic identity: `8 * Q(j) = [interior numerator] + (2j - (M + N - H - r))^2`. -/
lemma eight_mul_awQuad (M N H r j : ℕ) :
    8 * awQuad M N H r j =
      ((2 * ((H : ℤ) + r) * ((M : ℤ) + N) - ((M : ℤ) - N) ^ 2 - ((H : ℤ) + r) ^ 2 +
        (2 * (j : ℤ) - ((M : ℤ) + N - H - r)) ^ 2 : ℤ) : ℚ) := by
  unfold awQuad
  push_cast
  ring

/-- Every candidate `j ∈ {0, ..., min(M - r, N - r)}` satisfies `awLambda M N H r ≤ awQuad M N H r j`. -/
theorem awLambda_le_awQuad {M N H r j : ℕ}
    (hrM : r ≤ M) (hrN : r ≤ N) (_hrH : r ≤ H)
    (hj : j ≤ min (M - r) (N - r)) :
    awLambda M N H r ≤ awQuad M N H r j := by
  have hjM : j ≤ M - r := le_trans hj (min_le_left _ _)
  have hjN : j ≤ N - r := le_trans hj (min_le_right _ _)
  unfold awLambda
  split_ifs with h0 h2 h3 h4 hpar
  · -- M = 0 ∨ N = 0
    have hq0 : 0 ≤ awQuad M N H r j := by
      unfold awQuad
      have h1 : (j : ℤ) ≤ M := by omega
      have h2 : (j : ℤ) ≤ N := by omega
      have h3 : (0 : ℤ) ≤ ((M : ℤ) - j) * ((N : ℤ) - j) := mul_nonneg (by omega) (by omega)
      have h4 : (0 : ℤ) ≤ (j : ℤ) * ((H : ℤ) + r) := by positivity
      have h5 : (0 : ℚ) ≤ ((((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) : ℚ) := by
        exact_mod_cast add_nonneg h3 h4
      linarith
    exact hq0
  · -- Regime 2: M + H < N + r, optimum at j = M - r
    unfold awQuad
    have hdiff : ((H * M - H * r + N * r : ℤ) : ℚ) ≤
        (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) := by
      have hid : (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) -
          (H * M - H * r + N * r : ℤ) =
          ((M : ℤ) - r - j) * (((N : ℤ) + r - M - H) + ((M : ℤ) - r - j)) := by ring
      have hnonneg : (0 : ℤ) ≤ ((M : ℤ) - r - j) * (((N : ℤ) + r - M - H) + ((M : ℤ) - r - j)) :=
        mul_nonneg (by omega) (by omega)
      exact_mod_cast (by linarith : (H * M - H * r + N * r : ℤ) ≤
        ((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r))
    linarith
  · -- Regime 3: N + H < M + r, optimum at j = N - r
    unfold awQuad
    have hdiff : ((H * N - H * r + M * r : ℤ) : ℚ) ≤
        (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) := by
      have hid : (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) -
          (H * N - H * r + M * r : ℤ) =
          ((N : ℤ) - r - j) * (((M : ℤ) + r - N - H) + ((N : ℤ) - r - j)) := by ring
      have hnonneg : (0 : ℤ) ≤ ((N : ℤ) - r - j) * (((M : ℤ) + r - N - H) + ((N : ℤ) - r - j)) :=
        mul_nonneg (by omega) (by omega)
      exact_mod_cast (by linarith : (H * N - H * r + M * r : ℤ) ≤
        ((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r))
    linarith
  · -- Regime 4: M + N < H + r, optimum at j = 0
    unfold awQuad
    have hdiff : ((M * N : ℤ) : ℚ) ≤
        (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) := by
      have hid : (((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r)) - (M * N : ℤ) =
          (j : ℤ) * (((H : ℤ) + r - M - N) + j) := by ring
      have hnonneg : (0 : ℤ) ≤ (j : ℤ) * (((H : ℤ) + r - M - N) + j) :=
        mul_nonneg (by omega) (by omega)
      exact_mod_cast (by linarith : (M * N : ℤ) ≤
        ((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + r))
    linarith
  · -- Regime 1, odd parity: (2j - (M+N-H-r)) is odd so its square is ≥ 1
    have h8 := eight_mul_awQuad M N H r j
    have hne : (2 * (j : ℤ) - ((M : ℤ) + N - H - r)) ≠ 0 := by omega
    have hsq : (1 : ℤ) ≤ (2 * (j : ℤ) - ((M : ℤ) + N - H - r)) ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    have hsqq : (1 : ℚ) ≤ ((2 * (j : ℤ) - ((M : ℤ) + N - H - r)) ^ 2 : ℚ) := by exact_mod_cast hsq
    dsimp only
    push_cast at h8 hsqq ⊢
    linarith
  · -- Regime 1, even parity: (2j - (M+N-H-r))^2 ≥ 0
    have h8 := eight_mul_awQuad M N H r j
    have hsq : (0 : ℚ) ≤ ((2 * (j : ℚ) - ((M : ℚ) + N - H - r)) ^ 2) := by positivity
    dsimp only
    push_cast at h8 ⊢
    linarith

/-- Attainment: there exists `j ≤ min (M - r) (N - r)` attaining `awQuad M N H r j = awLambda M N H r`. -/
theorem exists_awQuad_eq_awLambda {M N H r : ℕ}
    (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r ≤ H) :
    ∃ j ≤ min (M - r) (N - r), awQuad M N H r j = awLambda M N H r := by
  unfold awLambda
  split_ifs with h0 h2 h3 h4 hpar
  · refine ⟨0, Nat.zero_le _, ?_⟩
    unfold awQuad
    rcases h0 with rfl | rfl <;> simp
  · refine ⟨M - r, le_min le_rfl (by omega), ?_⟩
    unfold awQuad
    have h1 : ((M - r : ℕ) : ℚ) = (M : ℚ) - r := by
      rw [Nat.cast_sub hrM]
    push_cast; rw [h1]; ring
  · refine ⟨N - r, le_min (by omega) le_rfl, ?_⟩
    unfold awQuad
    have h1 : ((N - r : ℕ) : ℚ) = (N : ℚ) - r := by
      rw [Nat.cast_sub hrN]
    push_cast; rw [h1]; ring
  · refine ⟨0, Nat.zero_le _, ?_⟩
    unfold awQuad; simp
  · -- Regime 1, odd parity: j = (M + N - H - r) / 2
    set j := (M + N - H - r) / 2
    have hj_le : j ≤ min (M - r) (N - r) := by omega
    refine ⟨j, hj_le, ?_⟩
    have h8 := eight_mul_awQuad M N H r j
    have hdiff : (2 * (j : ℤ) - ((M : ℤ) + N - H - r)) = -1 := by omega
    rw [hdiff] at h8
    push_cast at h8 ⊢
    linarith
  · -- Regime 1, even parity: j = (M + N - H - r) / 2
    set j := (M + N - H - r) / 2
    have hj_le : j ≤ min (M - r) (N - r) := by omega
    refine ⟨j, hj_le, ?_⟩
    have h8 := eight_mul_awQuad M N H r j
    have hdiff : (2 * (j : ℤ) - ((M : ℤ) + N - H - r)) = 0 := by omega
    rw [hdiff] at h8
    push_cast at h8 ⊢
    linarith

/-- Complete parameter trichotomy for MAIS-O7 / Conjecture 3.10 under universal saddle collapse
`λ_0 = ... = λ_{r-1} = 1` and `λ_r = awLambda M N H r`. -/
theorem conjecture_3_10_complete_trichotomy {M N H r : ℕ}
    (h1r : 1 ≤ r) (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r < H) :
    -- (1) Strict reversal at r = 1 iff M = 1 ∧ N = 1 (for every H ≥ 2)
    ((r = 1 ∧ awLambda M N H r < 1) ↔ (r = 1 ∧ M = 1 ∧ N = 1)) ∧
    -- (2) Exact tie at r = 1 iff {M, N} = {1, 2} (for every H ≥ 2)
    ((r = 1 ∧ awLambda M N H r = 1) ↔ (r = 1 ∧ ((M = 1 ∧ N = 2) ∨ (M = 2 ∧ N = 1)))) ∧
    -- (3) Strict opposing staircase (λ_0 < ... < λ_r) holds iff r = 1 ∧ 3 ≤ M * N
    ((r = 1 ∧ (1 : ℚ) < awLambda M N H r) ↔ (r = 1 ∧ 3 ≤ M * N)) ∧
    -- (4) Whenever r = 1 ∧ M = 1 ∧ N = 1, λ_1 = 1/2
    (r = 1 → M = 1 → N = 1 → awLambda M N H r = 1 / 2) ∧
    -- (5) Whenever r = 1 ∧ 3 ≤ M * N, λ_1 ≥ 3/2
    (r = 1 → 3 ≤ M * N → (3 : ℚ) / 2 ≤ awLambda M N H r) := by
  have hM1 : 1 ≤ M := le_trans h1r hrM
  have hN1 : 1 ≤ N := le_trans h1r hrN
  have hval11 : r = 1 → M = 1 → N = 1 → awLambda M N H r = 1 / 2 := by
    rintro rfl rfl rfl
    unfold awLambda
    have hlt : 1 + 1 < H + 1 := by omega
    have hnot2 : ¬ (1 + H < 1 + 1) := by omega
    have hnot3 : ¬ (1 + H < 1 + 1) := by omega
    simp [hlt, hnot2]
  have hval12 : r = 1 → ((M = 1 ∧ N = 2) ∨ (M = 2 ∧ N = 1)) → awLambda M N H r = 1 := by
    rintro rfl (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold awLambda
      by_cases hH2 : H = 2
      · subst hH2; norm_num
      · have h4 : 1 + 2 < H + 1 := by omega
        have h2 : ¬ (1 + H < 2 + 1) := by omega
        have h3 : ¬ (2 + H < 1 + 1) := by omega
        simp [h2, h3, h4]
    · unfold awLambda
      by_cases hH2 : H = 2
      · subst hH2; norm_num
      · have h4 : 2 + 1 < H + 1 := by omega
        have h2 : ¬ (2 + H < 1 + 1) := by omega
        have h3 : ¬ (1 + H < 2 + 1) := by omega
        simp [h2, h3, h4]
  have hge32 : r = 1 → 3 ≤ M * N → (3 : ℚ) / 2 ≤ awLambda M N H r := by
    rintro rfl hMN
    obtain ⟨j, hj, hjeq⟩ := exists_awQuad_eq_awLambda (M := M) (N := N) (H := H) (r := 1) hrM hrN (le_of_lt hrH)
    rw [← hjeq]
    unfold awQuad
    have hjM : j ≤ M - 1 := le_trans hj (min_le_left _ _)
    have hjN : j ≤ N - 1 := le_trans hj (min_le_right _ _)
    have hint : (3 : ℤ) ≤ ((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + 1) := by
      by_cases hj0 : j = 0
      · subst hj0; simp; exact_mod_cast hMN
      · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        have hH2 : 2 ≤ H := by omega
        have hm1 : (1 : ℤ) ≤ (M : ℤ) - j := by omega
        have hn1 : (1 : ℤ) ≤ (N : ℤ) - j := by omega
        have hmul1 : (1 : ℤ) ≤ ((M : ℤ) - j) * ((N : ℤ) - j) := by nlinarith
        have hmul2 : (3 : ℤ) ≤ (j : ℤ) * ((H : ℤ) + 1) := by nlinarith
        linarith
    have hq : (3 : ℚ) ≤ ((((M : ℤ) - j) * ((N : ℤ) - j) + (j : ℤ) * ((H : ℤ) + 1)) : ℚ) := by
      exact_mod_cast hint
    linarith
  have hcases : M * N = 1 ∨ M * N = 2 ∨ 3 ≤ M * N := by
    have : 1 ≤ M * N := Nat.mul_pos (by omega) (by omega)
    omega
  have hmul1_iff : M * N = 1 → M = 1 ∧ N = 1 := by
    intro h; have : M ≤ 1 := by nlinarith
    have : N ≤ 1 := by nlinarith
    omega
  have hmul2_iff : M * N = 2 → (M = 1 ∧ N = 2) ∨ (M = 2 ∧ N = 1) := by
    intro h
    have hM2 : M ≤ 2 := by nlinarith
    have hN2 : N ≤ 2 := by nlinarith
    interval_cases M <;> omega
  refine ⟨?_, ?_, ?_, hval11, hge32⟩
  · constructor
    · rintro ⟨hr1, hlt⟩
      refine ⟨hr1, ?_⟩
      rcases hcases with h1 | h2 | h3
      · exact hmul1_iff h1
      · rw [hval12 hr1 (hmul2_iff h2)] at hlt; linarith
      · have := hge32 hr1 h3; linarith
    · rintro ⟨hr1, hM, hN⟩
      exact ⟨hr1, by rw [hval11 hr1 hM hN]; norm_num⟩
  · constructor
    · rintro ⟨hr1, heq⟩
      refine ⟨hr1, ?_⟩
      rcases hcases with h1 | h2 | h3
      · obtain ⟨hM, hN⟩ := hmul1_iff h1
        rw [hval11 hr1 hM hN] at heq; norm_num at heq
      · exact hmul2_iff h2
      · have := hge32 hr1 h3; linarith
    · rintro ⟨hr1, h12⟩
      exact ⟨hr1, hval12 hr1 h12⟩
  · constructor
    · rintro ⟨hr1, hgt⟩
      refine ⟨hr1, ?_⟩
      rcases hcases with h1 | h2 | h3
      · obtain ⟨hM, hN⟩ := hmul1_iff h1
        rw [hval11 hr1 hM hN] at hgt; norm_num at hgt
      · rw [hval12 hr1 (hmul2_iff h2)] at hgt; linarith
      · exact h3
    · rintro ⟨hr1, h3⟩
      exact ⟨hr1, by linarith [hge32 hr1 h3]⟩

/-! ## Section 2: Constructive Resolution — The Hyperbolic-Reduced Invariant `λ^{GM}_k` -/

/-- The hyperbolic-reduced (Gromoll--Meyer residual) local learning coefficient at rung `k`:
`λ^{GM}_k(M, N, H, r) = λ^{AW}(M - (r - k), N - (r - k), H, k)`.
A zero reduced dimension gives zero by convention; the zero germ has no zeta pole. -/
def gmLambda (M N H r k : ℕ) : ℚ :=
  awLambda (M - (r - k)) (N - (r - k)) H k

theorem gmLambda_zero_slice {M N H r : ℕ} (h : min M N = r) :
    gmLambda M N H r 0 = 0 := by
  have hzero : M - (r - 0) = 0 ∨ N - (r - 0) = 0 := by omega
  exact if_pos hzero

#print axioms gmLambda_zero_slice

/-- Universal Strict Opposing Staircase Theorem for `λ^{GM}_k`:
for EVERY `(M, N, H, r)` with `1 ≤ r ≤ min(M, N)` and `r < H`, and EVERY `0 ≤ k < r`,
`λ^{GM}_{k+1} - λ^{GM}_k ≥ (max(M - r, N - r) + 2k + 1) / 2 ≥ k + 1/2 ≥ 1/2 > 0`. -/
theorem gmLambda_strict_opposing_staircase {M N H r k : ℕ}
    (hrM : r ≤ M) (hrN : r ≤ N) (hrH : r < H) (hkr : k < r) :
    gmLambda M N H r (k + 1) - gmLambda M N H r k ≥
      (((max (M - r) (N - r) + 2 * k + 1 : ℕ) : ℚ) / 2) := by
  unfold gmLambda
  have hMk : k ≤ M - (r - k) := by omega
  have hNk : k ≤ N - (r - k) := by omega
  have hMk1 : k + 1 ≤ M - (r - (k + 1)) := by omega
  have hNk1 : k + 1 ≤ N - (r - (k + 1)) := by omega
  have hHk : k ≤ H := by omega
  have hHk1 : k + 1 ≤ H := by omega
  obtain ⟨j, hj, hjeq⟩ := exists_awQuad_eq_awLambda hMk1 hNk1 hHk1
  have hrange_eq : min (M - (r - (k + 1)) - (k + 1)) (N - (r - (k + 1)) - (k + 1)) =
      min (M - (r - k) - k) (N - (r - k) - k) := by
    congr 1 <;> omega
  have hj_prev : j ≤ min (M - (r - k) - k) (N - (r - k) - k) := by rwa [← hrange_eq]
  have hle_prev := awLambda_le_awQuad hMk hNk hHk hj_prev
  rw [← hjeq]
  have hstep : awQuad (M - (r - (k + 1))) (N - (r - (k + 1))) H (k + 1) j -
      awQuad (M - (r - k)) (N - (r - k)) H k j ≥
      (((max (M - r) (N - r) + 2 * k + 1 : ℕ) : ℚ) / 2) := by
    unfold awQuad
    have hM1 : ((M - (r - (k + 1)) : ℕ) : ℤ) = ((M - (r - k) : ℕ) : ℤ) + 1 := by omega
    have hN1 : ((N - (r - (k + 1)) : ℕ) : ℤ) = ((N - (r - k) : ℕ) : ℤ) + 1 := by omega
    have hjM : j ≤ M - r := by omega
    have hjN : j ≤ N - r := by omega
    have hdiff_int :
        ((((M - (r - (k + 1)) : ℕ) : ℤ) - j) * (((N - (r - (k + 1)) : ℕ) : ℤ) - j) +
          (j : ℤ) * ((H : ℤ) + ((k + 1 : ℕ) : ℤ))) -
        ((((M - (r - k) : ℕ) : ℤ) - j) * (((N - (r - k) : ℕ) : ℤ) - j) +
          (j : ℤ) * ((H : ℤ) + k)) =
        ((M - r : ℕ) : ℤ) + ((N - r : ℕ) : ℤ) - j + 2 * (k : ℤ) + 1 := by
      have hM0 : ((M - (r - k) : ℕ) : ℤ) = ((M - r : ℕ) : ℤ) + k := by omega
      have hN0 : ((N - (r - k) : ℕ) : ℤ) = ((N - r : ℕ) : ℤ) + k := by omega
      rw [hM1, hN1, hM0, hN0]
      push_cast
      ring
    have hmax_le : ((max (M - r) (N - r) + 2 * k + 1 : ℕ) : ℤ) ≤
        ((M - r : ℕ) : ℤ) + ((N - r : ℕ) : ℤ) - j + 2 * (k : ℤ) + 1 := by
      rcases le_total (M - r) (N - r) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have hq : (((max (M - r) (N - r) + 2 * k + 1 : ℕ) : ℚ)) ≤
        (((((M - (r - (k + 1)) : ℕ) : ℤ) - j) * (((N - (r - (k + 1)) : ℕ) : ℤ) - j) +
          (j : ℤ) * ((H : ℤ) + ((k + 1 : ℕ) : ℤ))) : ℚ) -
        (((((M - (r - k) : ℕ) : ℤ) - j) * (((N - (r - k) : ℕ) : ℤ) - j) +
          (j : ℤ) * ((H : ℤ) + k)) : ℚ) := by
      have : ((max (M - r) (N - r) + 2 * k + 1 : ℕ) : ℤ) ≤
          ((((M - (r - (k + 1)) : ℕ) : ℤ) - j) * (((N - (r - (k + 1)) : ℕ) : ℤ) - j) +
            (j : ℤ) * ((H : ℤ) + ((k + 1 : ℕ) : ℤ))) -
          ((((M - (r - k) : ℕ) : ℤ) - j) * (((N - (r - k) : ℕ) : ℤ) - j) +
            (j : ℤ) * ((H : ℤ) + k)) := by linarith
      exact_mod_cast this
    push_cast at hq ⊢
    linarith
  linarith

/-- Sharpness of the universal lower bound: when `M = N = r` and `H ≥ 2r`,
`λ^{GM}_k = k^2 / 2` and `λ^{GM}_{k+1} - λ^{GM}_k = (2k + 1) / 2` for every `0 ≤ k < r`. -/
theorem gmLambda_step_sharp {H r k : ℕ} (hkr : k < r) (hH : 2 * r ≤ H) :
    gmLambda r r H r k = ((k : ℚ) ^ 2) / 2 ∧
    gmLambda r r H r (k + 1) - gmLambda r r H r k = (2 * (k : ℚ) + 1) / 2 := by
  have hcalc : ∀ m ≤ r, gmLambda r r H r m = ((m : ℚ) ^ 2) / 2 := by
    intro m hm
    unfold gmLambda awLambda
    have hsub : r - (r - m) = m := by omega
    rw [hsub]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have h4 : m + m < H + m := by omega
      have hnot2 : ¬ (m + H < m + m) := by omega
      simp [hm0, hnot2, h4]
      ring
  refine ⟨hcalc k (le_of_lt hkr), ?_⟩
  rw [hcalc (k + 1) hkr, hcalc k (le_of_lt hkr)]
  push_cast
  ring

/-- Terminal agreement: at the optimal set `k = r`, `λ^{GM}_r = λ^{AW}(M, N, H, r)`. -/
theorem gmLambda_terminal (M N H r : ℕ) :
    gmLambda M N H r r = awLambda M N H r := by
  simp [gmLambda]

/-- Failure of naive alternatives at `(M, N, H, r) = (1, 1, H, 1)` for every `H ≥ 2`:
(a) Target-truncated `awLambda 1 1 H 0 = 1/2 = awLambda 1 1 H 1` (flat, fails strict increase);
(b) Center-stable RLCT `λ^{cs}_0 = H/2 > 1/2 = λ^{cs}_1` (strictly reverses!). -/
theorem alternative_invariants_fail {H : ℕ} (hH : 2 ≤ H) :
    awLambda 1 1 H 0 = awLambda 1 1 H 1 ∧
    ((H : ℚ) / 2 + gmLambda 1 1 H 1 0 > gmLambda 1 1 H 1 1) := by
  have h0 : awLambda 1 1 H 0 = 1 / 2 := by
    unfold awLambda
    by_cases hH2 : H = 2
    · subst hH2; norm_num
    · have h4 : 1 + 1 < H + 0 := by omega
      have hnot2 : ¬ (1 + H < 1 + 0) := by omega
      rw [if_neg (by omega), if_neg hnot2, if_neg hnot2, if_pos h4]
      norm_num
  have h1 : awLambda 1 1 H 1 = 1 / 2 := by
    unfold awLambda
    have h4 : 1 + 1 < H + 1 := by omega
    have hnot2 : ¬ (1 + H < 1 + 1) := by omega
    simp [hnot2, h4]
  have hgm0 : gmLambda 1 1 H 1 0 = 0 := by simp [gmLambda, awLambda]
  have hgm1 : gmLambda 1 1 H 1 1 = 1 / 2 := by rw [gmLambda_terminal, h1]
  refine ⟨by rw [h0, h1], ?_⟩
  rw [hgm0, hgm1]
  have hHq : (2 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  linarith

/-! ## Section 3: Exact Scalar Critical-Set Classification (`M = N = r = 1, H = 2`) -/

/-- The scalar depth-2 linear network loss `L_s(a, b) = (1/2) (a · b - s)^2` on `ℝ² × ℝ²`. -/
noncomputable def scalarLoss (s : ℝ) (a b : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (a.1 * b.1 + a.2 * b.2 - s) ^ 2

/-- Criticality predicate `∇L_s(a, b) = 0`. -/
def isScalarCritical (s : ℝ) (a b : ℝ × ℝ) : Prop :=
  let r := a.1 * b.1 + a.2 * b.2 - s
  r * b.1 = 0 ∧ r * b.2 = 0 ∧ r * a.1 = 0 ∧ r * a.2 = 0

/-- Exact classification of critical points for every `s > 0`:
`C_0 = {(0, 0)}` and `C_1 = {(a, b) : a · b = s}`. -/
theorem scalar_critical_classification {s : ℝ} (a b : ℝ × ℝ) :
    isScalarCritical s a b ↔
      (a = (0, 0) ∧ b = (0, 0)) ∨ (a.1 * b.1 + a.2 * b.2 = s) := by
  unfold isScalarCritical
  constructor
  · rintro ⟨hb1, hb2, ha1, ha2⟩
    by_cases hr : a.1 * b.1 + a.2 * b.2 - s = 0
    · right; linarith
    · left
      have hb1' : b.1 = 0 := (mul_eq_zero.mp hb1).resolve_left hr
      have hb2' : b.2 = 0 := (mul_eq_zero.mp hb2).resolve_left hr
      have ha1' : a.1 = 0 := (mul_eq_zero.mp ha1).resolve_left hr
      have ha2' : a.2 = 0 := (mul_eq_zero.mp ha2).resolve_left hr
      exact ⟨Prod.ext ha1' ha2', Prod.ext hb1' hb2'⟩
  · rintro (⟨rfl, rfl⟩ | hab)
    · simp
    · simp [sub_eq_zero.mpr hab]

/-- The terminal fiber `C_1 = {a · b = s}` is nonempty for every `s > 0`, and the loss
strictly drops from `L_0 = s^2 / 2` to `L_1 = 0`. -/
theorem scalar_rungs_loss_drop {s : ℝ} (hs : 0 < s) :
    (∃ w : (ℝ × ℝ) × (ℝ × ℝ), w.1.1 * w.2.1 + w.1.2 * w.2.2 = s ∧ scalarLoss s w.1 w.2 = 0) ∧
    scalarLoss s (0, 0) (0, 0) = s ^ 2 / 2 ∧
    0 < scalarLoss s (0, 0) (0, 0) := by
  refine ⟨⟨((Real.sqrt s, 0), (Real.sqrt s, 0)), ?_, ?_⟩, ?_, ?_⟩
  · simp [Real.mul_self_sqrt (le_of_lt hs)]
  · simp [scalarLoss, Real.mul_self_sqrt (le_of_lt hs)]
  · unfold scalarLoss; ring
  · have : scalarLoss s (0, 0) (0, 0) = s ^ 2 / 2 := by unfold scalarLoss; ring
    rw [this]; positivity

/-! ## Section 4: General-Dimension Saddle Algebra — Zero Critical Fiber & Block Variation -/

/-- Exact matrix-level Frobenius norm squared `‖X‖_F² = ∑_{i,j} X_{ij}²`. -/
def frobSq {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (X i j) ^ 2

/-- Frobenius inner product `⟨X, Y⟩_F = ∑_{i,j} X_{ij} Y_{ij}`. -/
def frobInner {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, X i j * Y i j

lemma frobSq_add {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    frobSq (X + Y) = frobSq X + 2 * frobInner X Y + frobSq Y := by
  unfold frobSq frobInner
  simp only [Matrix.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact Frobenius inner product of `B A` with a rank-1 matrix `u vᵀ` equals `(Bᵀ u) · (A v)`. -/
lemma frobInner_mul_rankOne {M N H : Type*} [Fintype M] [Fintype N] [Fintype H]
    (A : Matrix H M ℝ) (B : Matrix N H ℝ) (u : N → ℝ) (v : M → ℝ) :
    frobInner (B * A) (Matrix.of fun i j => u i * v j) =
      ∑ h, (∑ i, B i h * u i) * (∑ j, A h j * v j) := by
  unfold frobInner
  simp only [Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ i, ∑ j, (∑ h, B i h * A h j) * (u i * v j)
        = ∑ i, ∑ j, ∑ h, (B i h * u i) * (A h j * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ h, ∑ i, ∑ j, (B i h * u i) * (A h j * v j) := by
          calc
            ∑ i, ∑ j, ∑ h, (B i h * u i) * (A h j * v j)
                = ∑ i, ∑ h, ∑ j, (B i h * u i) * (A h j * v j) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ h, ∑ i, ∑ j, (B i h * u i) * (A h j * v j) := Finset.sum_comm
    _ = ∑ h, (∑ i, B i h * u i) * (∑ j, A h j * v j) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Exact loss decomposition on the orthogonal complement `ℋ_k^⊥`:
if `(A₁ v_α = 0 ∨ B₁ᵀ u_α = 0)` for every discarded mode `α ∈ S_disc`, then
`(1/2)‖B₁ A₁ - (Φ_k + ∑_{α ∈ S_disc} s_α u_α v_αᵀ)‖_F² - (1/2)‖∑_{α ∈ S_disc} s_α u_α v_αᵀ‖_F²
  = (1/2)‖B₁ A₁ - Φ_k‖_F²`
provided `Φ_k` is orthogonal to the discarded modes. This proves simultaneously:
(1) exact loss reduction on `ℋ_k^⊥` to the `(M - (r-k), N - (r-k), H, k)` reduced-rank loss, and
(2) `ℋ_k^⊥` is the exact critical fiber `c(ζ) ≡ 0` for the Gromoll--Meyer splitting along `ℋ_k`. -/
theorem saddle_perp_loss_exact {M N H ι : Type*} [Fintype M] [Fintype N] [Fintype H] [Fintype ι]
    (A₁ : Matrix H M ℝ) (B₁ : Matrix N H ℝ)
    (Φ_k : Matrix N M ℝ) (s : ι → ℝ) (u : ι → N → ℝ) (v : ι → M → ℝ)
    (hΦ_orth : ∀ α, frobInner Φ_k (Matrix.of fun i j => u α i * v α j) = 0)
    (h_ann : ∀ α, (∀ h, ∑ j, A₁ h j * v α j = 0) ∨ (∀ h, ∑ i, B₁ i h * u α i = 0)) :
    let rankOne (α : ι) : Matrix N M ℝ := Matrix.of fun i j => u α i * v α j
    let Φ_rem : Matrix N M ℝ := ∑ α, s α • rankOne α
    (1 / 2 : ℝ) * frobSq (B₁ * A₁ - (Φ_k + Φ_rem)) - (1 / 2 : ℝ) * frobSq Φ_rem =
      (1 / 2 : ℝ) * frobSq (B₁ * A₁ - Φ_k) := by
  intro rankOne Φ_rem
  have hsub : B₁ * A₁ - (Φ_k + Φ_rem) = (B₁ * A₁ - Φ_k) + (-Φ_rem) := by abel
  rw [hsub, frobSq_add]
  have hneg_sq : frobSq (-Φ_rem) = frobSq Φ_rem := by
    unfold frobSq; simp
  have horth : frobInner (B₁ * A₁ - Φ_k) (-Φ_rem) = 0 := by
    have hinner_neg : frobInner (B₁ * A₁ - Φ_k) (-Φ_rem) = -frobInner (B₁ * A₁ - Φ_k) Φ_rem := by
      unfold frobInner; simp [Finset.sum_neg_distrib]
    rw [hinner_neg, neg_eq_zero]
    have hlin : frobInner (B₁ * A₁ - Φ_k) Φ_rem =
        ∑ α, s α * (frobInner (B₁ * A₁) (Matrix.of fun i j => u α i * v α j) -
          frobInner Φ_k (Matrix.of fun i j => u α i * v α j)) := by
      unfold frobInner Φ_rem rankOne
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Finset.mul_sum]
      calc
        ∑ i, ∑ j, ∑ α, ((B₁ * A₁) i j - Φ_k i j) * (s α * (u α i * v α j))
            = ∑ α, ∑ i, ∑ j, ((B₁ * A₁) i j - Φ_k i j) * (s α * (u α i * v α j)) := by
              calc
                ∑ i, ∑ j, ∑ α, ((B₁ * A₁) i j - Φ_k i j) * (s α * (u α i * v α j))
                    = ∑ i, ∑ α, ∑ j, ((B₁ * A₁) i j - Φ_k i j) * (s α * (u α i * v α j)) :=
                      Finset.sum_congr rfl fun i _ => Finset.sum_comm
                _ = ∑ α, ∑ i, ∑ j, ((B₁ * A₁) i j - Φ_k i j) * (s α * (u α i * v α j)) :=
                  Finset.sum_comm
        _ = ∑ α, s α * ((∑ i, ∑ j, (B₁ * A₁) i j * (u α i * v α j)) -
              (∑ i, ∑ j, Φ_k i j * (u α i * v α j))) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [hΦ_orth α, sub_zero, frobInner_mul_rankOne]
    have h0 : ∑ h, (∑ i, B₁ i h * u α i) * (∑ j, A₁ h j * v α j) = 0 := by
      rcases h_ann α with hA | hB
      · exact Finset.sum_eq_zero fun h _ => by simp [hA h]
      · exact Finset.sum_eq_zero fun h _ => by simp [hB h]
    simp [h0]
  rw [hneg_sq, horth]
  ring

/-- Exact zero critical fiber on `ℋ_k^⊥`: for ANY `(A₁, B₁)` annihilating every discarded
mode (`A₁ v_α = 0` and `B₁ᵀ u_α = 0`), the gradient of `L` along every discarded-mode
variation `δA = x v_αᵀ`, `δB = u_α yᵀ` vanishes identically! -/
theorem saddle_zero_critical_fiber {M N H ι : Type*} [Fintype M] [Fintype N] [Fintype H]
    [Fintype ι] [DecidableEq ι]
    (A₁ : Matrix H M ℝ) (B₁ : Matrix N H ℝ)
    (Φ_k : Matrix N M ℝ) (s : ι → ℝ) (u : ι → N → ℝ) (v : ι → M → ℝ)
    (hΦ_v : ∀ α i, ∑ j, Φ_k i j * v α j = 0)
    (hΦ_u : ∀ α j, ∑ i, Φ_k i j * u α i = 0)
    (hu_orth : ∀ α β, ∑ i, u α i * u β i = if α = β then 1 else 0)
    (hv_orth : ∀ α β, ∑ j, v α j * v β j = if α = β then 1 else 0)
    (hA_ann : ∀ α h, ∑ j, A₁ h j * v α j = 0)
    (hB_ann : ∀ α h, ∑ i, B₁ i h * u α i = 0) :
    let rankOne (β : ι) : Matrix N M ℝ := Matrix.of fun i j => u β i * v β j
    let Φ : Matrix N M ℝ := Φ_k + ∑ β, s β • rankOne β
    let R : Matrix N M ℝ := B₁ * A₁ - Φ
    (∀ α h, ∑ i, B₁ i h * (∑ j, R i j * v α j) = 0) ∧
    (∀ α h, ∑ j, A₁ h j * (∑ i, R i j * u α i) = 0) := by
  intro rankOne Φ R
  constructor
  · intro α h
    have hRv : ∀ i, ∑ j, R i j * v α j = -s α * u α i := by
      intro i
      simp only [R, Φ, rankOne, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have h1 : ∑ j, (∑ h', B₁ i h' * A₁ h' j) * v α j = 0 := by
        calc
          ∑ j, (∑ h', B₁ i h' * A₁ h' j) * v α j
              = ∑ h', B₁ i h' * (∑ j, A₁ h' j * v α j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := Finset.sum_eq_zero fun h' _ => by simp [hA_ann α h']
      have h2 : ∑ j, (∑ β, s β * (u β i * v β j)) * v α j = s α * u α i := by
        calc
          ∑ j, (∑ β, s β * (u β i * v β j)) * v α j
              = ∑ β, s β * u β i * (∑ j, v β j * v α j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ β, s β * u β i * (if β = α then 1 else 0) := by
                refine Finset.sum_congr rfl fun β _ => by rw [hv_orth]
          _ = s α * u α i := by simp
      calc
        ∑ j, ((∑ h', B₁ i h' * A₁ h' j) - (Φ_k i j + ∑ β, s β * (u β i * v β j))) * v α j
            = (∑ j, (∑ h', B₁ i h' * A₁ h' j) * v α j) -
              ((∑ j, Φ_k i j * v α j) + ∑ j, (∑ β, s β * (u β i * v β j)) * v α j) := by
              simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = -s α * u α i := by rw [h1, hΦ_v α i, h2]; ring
    simp_rw [hRv]
    calc
      ∑ i, B₁ i h * (-s α * u α i) = -s α * ∑ i, B₁ i h * u α i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [hB_ann α h]
  · intro α h
    have hRu : ∀ j, ∑ i, R i j * u α i = -s α * v α j := by
      intro j
      simp only [R, Φ, rankOne, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      have h1 : ∑ i, (∑ h', B₁ i h' * A₁ h' j) * u α i = 0 := by
        calc
          ∑ i, (∑ h', B₁ i h' * A₁ h' j) * u α i
              = ∑ h', A₁ h' j * (∑ i, B₁ i h' * u α i) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := Finset.sum_eq_zero fun h' _ => by simp [hB_ann α h']
      have h2 : ∑ i, (∑ β, s β * (u β i * v β j)) * u α i = s α * v α j := by
        calc
          ∑ i, (∑ β, s β * (u β i * v β j)) * u α i
              = ∑ β, s β * v β j * (∑ i, u β i * u α i) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ β, s β * v β j * (if β = α then 1 else 0) := by
                refine Finset.sum_congr rfl fun β _ => by rw [hu_orth]
          _ = s α * v α j := by simp
      calc
        ∑ i, ((∑ h', B₁ i h' * A₁ h' j) - (Φ_k i j + ∑ β, s β * (u β i * v β j))) * u α i
            = (∑ i, (∑ h', B₁ i h' * A₁ h' j) * u α i) -
              ((∑ i, Φ_k i j * u α i) + ∑ i, (∑ β, s β * (u β i * v β j)) * u α i) := by
              simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = -s α * v α j := by rw [h1, hΦ_u α j, h2]; ring
    simp_rw [hRu]
    calc
      ∑ j, A₁ h j * (-s α * v α j) = -s α * ∑ j, A₁ h j * v α j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hA_ann α h]

/-- Exact indefiniteness of the `2H`-dimensional Hessian block
`Q(x, y) = ‖Bx‖² + ‖Aᵀy‖² - 2 s ⟨x, y⟩` whenever `s > 0` and at least one of `B` or `Aᵀ`
has a nonzero kernel vector (which always holds at a saddle rung `k < r < H` by Sylvester's
rank inequality, since `rank(BA) = k < H`). -/
theorem saddle_block_indefinite {H : Type*} [Fintype H]
    (P Q : Matrix H H ℝ) (s : ℝ) (hs : 0 < s)
    (hP : ∀ x : H → ℝ, 0 ≤ ∑ i, ∑ j, x i * P i j * x j)
    (hQ : ∀ y : H → ℝ, 0 ≤ ∑ i, ∑ j, y i * Q i j * y j)
    (hker : (∃ z : H → ℝ, (∑ i, z i ^ 2) > 0 ∧ ∑ i, ∑ j, z i * P i j * z j = 0) ∨
            (∃ z : H → ℝ, (∑ i, z i ^ 2) > 0 ∧ ∑ i, ∑ j, z i * Q i j * z j = 0)) :
    let form (x y : H → ℝ) : ℝ :=
      (∑ i, ∑ j, x i * P i j * x j) + (∑ i, ∑ j, y i * Q i j * y j) - 2 * s * (∑ i, x i * y i)
    (∃ x y, 0 < form x y) ∧ (∃ x y, form x y < 0) := by
  intro form
  constructor
  · rcases hker with ⟨z, hz, _⟩ | ⟨z, hz, _⟩
    · refine ⟨z, -z, ?_⟩
      have hpos : 0 < 2 * s * ∑ i, z i ^ 2 := by positivity
      have hdot : ∑ i, z i * (-z) i = -(∑ i, z i ^ 2) := by
        simp [Finset.sum_neg_distrib, sq]
      have hP0 := hP z
      have hQ0 := hQ (-z)
      show 0 < (∑ i, ∑ j, z i * P i j * z j) + (∑ i, ∑ j, (-z) i * Q i j * (-z) j) -
        2 * s * (∑ i, z i * (-z) i)
      rw [hdot]; linarith
    · refine ⟨z, -z, ?_⟩
      have hpos : 0 < 2 * s * ∑ i, z i ^ 2 := by positivity
      have hdot : ∑ i, z i * (-z) i = -(∑ i, z i ^ 2) := by
        simp [Finset.sum_neg_distrib, sq]
      have hP0 := hP z
      have hQ0 := hQ (-z)
      show 0 < (∑ i, ∑ j, z i * P i j * z j) + (∑ i, ∑ j, (-z) i * Q i j * (-z) j) -
        2 * s * (∑ i, z i * (-z) i)
      rw [hdot]; linarith
  · rcases hker with ⟨z, hz, hPz⟩ | ⟨z, hz, hQz⟩
    · set q := ∑ i, ∑ j, z i * Q i j * z j with hq_def
      have hq : 0 ≤ q := hQ z
      set t := s * (∑ i, z i ^ 2) / (q + 1)
      have ht : 0 < t := div_pos (mul_pos hs hz) (by linarith)
      refine ⟨z, t • z, ?_⟩
      have hQt : ∑ i, ∑ j, (t • z) i * Q i j * (t • z) j = t ^ 2 * q := by
        rw [hq_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hdot : ∑ i, z i * (t • z) i = t * ∑ i, z i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      show (∑ i, ∑ j, z i * P i j * z j) + (∑ i, ∑ j, (t • z) i * Q i j * (t • z) j) -
        2 * s * (∑ i, z i * (t • z) i) < 0
      rw [hPz, hQt, hdot]
      have h1 : t * (q + 1) = s * (∑ i, z i ^ 2) := div_mul_cancel₀ _ (by linarith)
      nlinarith
    · set p := ∑ i, ∑ j, z i * P i j * z j with hp_def
      have hp : 0 ≤ p := hP z
      set t := s * (∑ i, z i ^ 2) / (p + 1)
      have ht : 0 < t := div_pos (mul_pos hs hz) (by linarith)
      refine ⟨t • z, z, ?_⟩
      have hPt : ∑ i, ∑ j, (t • z) i * P i j * (t • z) j = t ^ 2 * p := by
        rw [hp_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hdot : ∑ i, (t • z) i * z i = t * ∑ i, z i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      show (∑ i, ∑ j, (t • z) i * P i j * (t • z) j) + (∑ i, ∑ j, z i * Q i j * z j) -
        2 * s * (∑ i, (t • z) i * z i) < 0
      rw [hQz, hPt, hdot]
      have h1 : t * (p + 1) = s * (∑ i, z i ^ 2) := div_mul_cancel₀ _ (by linarith)
      nlinarith

/-! ## Section 5: Unconditional Meromorphic Continuation & Exact Zeta Pole at `C_0 = {(0, 0)}` -/

/-- The open Euclidean 4-ball `B_δ(w0)` inside `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def euclideanBall4 (w0 : (ℝ × ℝ) × (ℝ × ℝ)) (δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {w | (w.1.1 - w0.1.1) ^ 2 + (w.1.2 - w0.1.2) ^ 2 +
       (w.2.1 - w0.2.1) ^ 2 + (w.2.2 - w0.2.2) ^ 2 < δ ^ 2}

/-- The literal MAIS-A7 Definition 2.1 local zeta integral on `B_δ(w0)`:
`Z(s, w0, δ; z) = ∫_{B_δ(w0)} |L_s(w) - L_s(w0)|^z dw`. -/
noncomputable def zetaBall (s : ℝ) (w0 : (ℝ × ℝ) × (ℝ × ℝ)) (δ : ℝ) (z : ℂ) : ℂ :=
  ∫ w in euclideanBall4 w0 δ,
    ((|scalarLoss s w.1 w.2 - scalarLoss s w0.1 w0.2| : ℝ) : ℂ) ^ z

/-- The orthogonal involution `T(x, y) = (1/√2)(x + y, x - y)` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
noncomputable def orthoRot4Lin :
    ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun w :=
    let c := (Real.sqrt 2)⁻¹
    ((c * (w.1.1 + w.2.1), c * (w.1.2 + w.2.2)),
     (c * (w.1.1 - w.2.1), c * (w.1.2 - w.2.2)))
  map_add' u v := by
    simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add]; ext <;> ring
  map_smul' r u := by
    simp only [Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    ext <;> ring

lemma orthoRot4Lin_invol (w : (ℝ × ℝ) × (ℝ × ℝ)) :
    orthoRot4Lin (orthoRot4Lin w) = w := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rcases w with ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
  simp only [orthoRot4Lin, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x1 + y1) + (Real.sqrt 2)⁻¹ * (x1 - y1))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x1) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * x1) := by rw [h2]
      _ = x1 := by ring
  · calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x2 + y2) + (Real.sqrt 2)⁻¹ * (x2 - y2))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * x2) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * x2) := by rw [h2]
      _ = x2 := by ring
  · calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x1 + y1) - (Real.sqrt 2)⁻¹ * (x1 - y1))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * y1) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * y1) := by rw [h2]
      _ = y1 := by ring
  · calc (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (x2 + y2) - (Real.sqrt 2)⁻¹ * (x2 - y2))
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * y2) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * y2) := by rw [h2]
      _ = y2 := by ring

noncomputable def orthoRot4Equiv :
    ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (LinearEquiv.ofLinearMap orthoRot4Lin orthoRot4Lin
    (LinearMap.ext orthoRot4Lin_invol)
    (LinearMap.ext orthoRot4Lin_invol)).toContinuousLinearEquiv

lemma measurePreserving_orthoRot4 :
    MeasurePreserving orthoRot4Equiv volume volume := by
  let L : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := orthoRot4Equiv.symm.toLinearEquiv
  have hcomp : L.comp L = LinearMap.id := LinearMap.ext orthoRot4Lin_invol
  have hdet_sq : (LinearMap.det L) ^ 2 = 1 := by
    calc
      (LinearMap.det L) ^ 2 = LinearMap.det (L.comp L) := by rw [sq, ← LinearMap.det_comp]
      _ = LinearMap.det (LinearMap.id : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] _) := by rw [hcomp]
      _ = 1 := LinearMap.det_id
  have habs_det : |LinearMap.det (orthoRot4Equiv.symm :
      ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)))| = 1 := by
    have h1 : |LinearMap.det L| ^ 2 = 1 := by rw [sq_abs]; exact hdet_sq
    have h2 : |LinearMap.det L| = 1 := by nlinarith [abs_nonneg (LinearMap.det L)]
    exact h2
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  refine ⟨orthoRot4Equiv.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply orthoRot4Equiv.continuous.measurable hs,
    Measure.addHaar_preimage_continuousLinearEquiv, habs_det]
  simp

/-- Exact radial integration formula on `ℝ²`:
`∫ x : ℝ × ℝ, g (x.1^2 + x.2^2) = π * ∫ p in Ioi 0, g p`. -/
lemma integral_radial_R2 (g : ℝ → ℂ) :
    (∫ x : ℝ × ℝ, g (x.1 ^ 2 + x.2 ^ 2)) =
      (Real.pi : ℂ) * ∫ p in Ioi (0 : ℝ), g p := by
  rw [← integral_comp_polarCoord_symm]
  have hsq : ∀ p : ℝ × ℝ,
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    intro p
    simp only [polarCoord_symm_apply]
    calc
      (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
      _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = p.1 ^ 2 := mul_one _
  simp_rw [hsq]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsep : (fun p : ℝ × ℝ => p.1 • g (p.1 ^ 2)) =
      fun p : ℝ × ℝ => (p.1 • g (p.1 ^ 2)) * (1 : ℂ) := by
    ext p; simp
  rw [hsep, MeasureTheory.integral_prod_mul (f := fun r : ℝ => r • g (r ^ 2)) (g := fun _ : ℝ => (1 : ℂ))]
  have htheta : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one,
      Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    push_cast; ring
  rw [htheta]
  -- Change of variables p = r^2 on Ioi 0
  have himg : (fun r : ℝ => r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext p; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hp; exact ⟨Real.sqrt p, Real.sqrt_pos.mpr hp, Real.sq_sqrt (le_of_lt hp)⟩
  have hcov : (∫ p in Ioi (0 : ℝ), g p) =
      ∫ r in Ioi (0 : ℝ), (2 * r) • g (r ^ 2) := by
    have h1 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ)) (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r) (g := g)
      measurableSet_Ioi
      (fun r _ => by simpa [pow_one] using (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ h => by simp only [mem_Ioi] at hr₁ hr₂; nlinarith)
    rw [himg] at h1
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [mem_Ioi] at hr
    rw [abs_of_pos (by linarith)]
  have hhalf : (∫ r in Ioi (0 : ℝ), r • g (r ^ 2)) =
      ((1 / 2 : ℝ) : ℂ) * ∫ p in Ioi (0 : ℝ), g p := by
    rw [hcov]
    have hsmul : ∀ r : ℝ, (2 * r) • g (r ^ 2) = ((2 : ℝ) : ℂ) * (r • g (r ^ 2)) := by
      intro r; rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    simp_rw [hsmul, MeasureTheory.integral_const_mul]
    rw [← mul_assoc]; norm_num
  rw [hhalf]
  push_cast
  ring

/-- Helper: exact integral over the triangle `{p > 0, q > 0, p + q < D}` of a function of
`(p - q) / 2` equals `∫ u in (-D/2)..(D/2), (D - 2|u|) * f u`. -/
lemma integral_triangle_diff {D : ℝ} (hD : 0 < D) (f : ℝ → ℂ)
    (hf_int : IntegrableOn (fun pq : ℝ × ℝ => f ((pq.1 - pq.2) / 2))
      {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < D}) :
    (∫ pq : ℝ × ℝ in {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < D},
        f ((pq.1 - pq.2) / 2)) =
      ∫ u in (-(D / 2))..(D / 2), ((D - 2 * |u| : ℝ) : ℂ) * f u := by
  let ΦLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun uv => (uv.2 / 2 + uv.1, uv.2 / 2 - uv.1)
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun r a => by ext <;> simp <;> ring }
  let ΦInv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun pq => ((pq.1 - pq.2) / 2, pq.1 + pq.2)
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun r a => by ext <;> simp <;> ring }
  let Φ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofLinearMap ΦLin ΦInv
      (LinearMap.ext fun pq => by ext <;> simp [ΦLin, ΦInv] <;> ring)
      (LinearMap.ext fun uv => by ext <;> simp [ΦLin, ΦInv])).toContinuousLinearEquiv
  have hmp : MeasurePreserving Φ volume volume := by
    let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![1, 1]]
    have hconj : (e : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ₗ
        (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)) = Matrix.toLin' M := by
      apply LinearMap.ext; intro v; funext i
      fin_cases i
      · change (v 0 - v 1) / 2 = ∑ j : Fin 2, M 0 j * v j
        simp [M, Fin.sum_univ_two]; ring
      · change v 0 + v 1 = ∑ j : Fin 2, M 1 j * v j
        simp [M, Fin.sum_univ_two]
    have hdet : LinearMap.det (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
      rw [← LinearMap.det_conj (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e, hconj,
        LinearMap.det_toLin', Matrix.det_fin_two]
      norm_num [M]
    refine ⟨Φ.continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply Φ.continuous.measurable hs,
      Measure.addHaar_preimage_continuousLinearEquiv, hdet]
    simp
  set T : Set (ℝ × ℝ) := {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < D}
  set S : Set (ℝ × ℝ) := {uv : ℝ × ℝ | 2 * |uv.1| < uv.2 ∧ uv.2 < D}
  have hpre : Φ ⁻¹' T = S := by
    ext ⟨u, v⟩
    simp only [mem_preimage, T, S, mem_ofPred_eq, Φ, ΦLin]
    change (0 < v / 2 + u ∧ 0 < v / 2 - u ∧ (v / 2 + u) + (v / 2 - u) < D) ↔ (2 * |u| < v ∧ v < D)
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, by linarith⟩
      have : |u| < v / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
    · rintro ⟨h1, h2⟩
      have habs := abs_lt.mp (by linarith : |u| < v / 2)
      exact ⟨by linarith, by linarith, by linarith⟩
  have hTmeas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  have hSmeas : MeasurableSet S :=
    (isOpen_lt (continuous_const.mul (continuous_abs.comp continuous_fst)) continuous_snd).measurableSet.inter
      (isOpen_lt continuous_snd continuous_const).measurableSet
  have hpull : (∫ pq in T, f ((pq.1 - pq.2) / 2)) = ∫ uv in S, f uv.1 := by
    rw [← MeasureTheory.integral_indicator hTmeas, ← MeasureTheory.integral_indicator hSmeas]
    rw [← hmp.integral_comp Φ.toHomeomorph.measurableEmbedding]
    congr 1; ext ⟨u, v⟩
    by_cases h : (u, v) ∈ S
    · have hΦ : Φ (u, v) ∈ T := by rwa [← mem_preimage, hpre]
      rw [indicator_of_mem hΦ, indicator_of_mem h]
      change f (((v / 2 + u) - (v / 2 - u)) / 2) = f u
      congr 1; ring
    · have hΦ : Φ (u, v) ∉ T := by rwa [← mem_preimage, hpre]
      rw [indicator_of_notMem hΦ, indicator_of_notMem h]
  rw [hpull, ← MeasureTheory.integral_indicator hSmeas]
  have hintS : Integrable (S.indicator fun uv : ℝ × ℝ => f uv.1) volume := by
    have h1 : Integrable (T.indicator fun pq : ℝ × ℝ => f ((pq.1 - pq.2) / 2)) volume :=
      (MeasureTheory.integrable_indicator_iff hTmeas).mpr hf_int
    have h2 := (hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).mpr h1
    refine h2.congr (ae_of_all _ fun ⟨u, v⟩ => ?_)
    by_cases h : (u, v) ∈ S
    · have hΦ : Φ (u, v) ∈ T := by rwa [← mem_preimage, hpre]
      rw [Function.comp_apply, indicator_of_mem hΦ, indicator_of_mem h]
      change f (((v / 2 + u) - (v / 2 - u)) / 2) = f u
      congr 1; ring
    · have hΦ : Φ (u, v) ∉ T := by rwa [← mem_preimage, hpre]
      rw [Function.comp_apply, indicator_of_notMem hΦ, indicator_of_notMem h]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ u : ℝ,
      (∫ v : ℝ, S.indicator (fun uv : ℝ × ℝ => f uv.1) (u, v)) =
        (Ioo (-(D / 2)) (D / 2)).indicator (fun u => ((D - 2 * |u| : ℝ) : ℂ) * f u) u := by
    intro u
    by_cases hu : u ∈ Ioo (-(D / 2)) (D / 2)
    · have h2u : 2 * |u| < D := by
        simp only [mem_Ioo] at hu
        have : |u| < D / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      have hslice : (fun v : ℝ => S.indicator (fun uv : ℝ × ℝ => f uv.1) (u, v)) =
          (Ioo (2 * |u|) D).indicator (fun _ => f u) := by
        ext v
        by_cases hv : 2 * |u| < v ∧ v < D
        · rw [indicator_of_mem (show (u, v) ∈ S from hv), indicator_of_mem (show v ∈ Ioo (2 * |u|) D from hv)]
        · rw [indicator_of_notMem (show (u, v) ∉ S from hv), indicator_of_notMem (show v ∉ Ioo (2 * |u|) D from hv)]
      rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const,
        Real.volume_real_Ioo_of_le (le_of_lt h2u), Complex.real_smul, indicator_of_mem hu]
    · have hslice : (fun v : ℝ => S.indicator (fun uv : ℝ × ℝ => f uv.1) (u, v)) = fun _ => 0 := by
        ext v
        apply indicator_of_notMem
        rintro ⟨h1, h2⟩
        simp only [mem_Ioo, not_and, not_lt] at hu
        by_cases hlow : -(D / 2) < u
        · have hup := hu hlow
          have : D / 2 ≤ |u| := le_trans hup (le_abs_self u)
          linarith
        · have : D / 2 ≤ |u| := by rw [le_abs]; right; linarith
          linarith
      rw [hslice, MeasureTheory.integral_zero, indicator_of_notMem hu]
  simp_rw [hinner]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -(D / 2) ≤ D / 2)]

/-- Exact 4D-to-1D reduction of the literal Definition 2.1 local zeta integral at `C_0 = {(0,0)}`
for every `s > 0`, `0 < δ` with `δ^2 < 2 s`, and `z : ℂ` with `-1 < z.re`:
`Z(s, 0, δ; z) = π^2 ∫_0^{δ^2/2} u^z (δ^2 - 2u) ((s - u/2)^z + (s + u/2)^z) du`. -/
theorem zetaBall_origin_eq_intervalIntegral {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδs : δ ^ 2 < 2 * s) {z : ℂ} (hz : -1 < z.re) :
    zetaBall s ((0, 0), (0, 0)) δ z =
      ((Real.pi ^ 2 : ℝ) : ℂ) *
        ∫ u in (0 : ℝ)..(δ ^ 2 / 2),
          (u : ℂ) ^ z * ((δ ^ 2 - 2 * u : ℝ) : ℂ) *
            (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z) := by
  -- Step 1: Pull back along measure-preserving orthogonal involution orthoRot4Equiv
  set B := euclideanBall4 ((0, 0), (0, 0)) δ
  have hBmeas : MeasurableSet B := by
    unfold B euclideanBall4
    have hcont : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        (w.1.1 - 0) ^ 2 + (w.1.2 - 0) ^ 2 + (w.2.1 - 0) ^ 2 + (w.2.2 - 0) ^ 2 := by fun_prop
    exact (isOpen_lt hcont continuous_const).measurableSet
  have hnorm_eq : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      let v := orthoRot4Equiv w
      v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 =
        w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by
    intro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change ((Real.sqrt 2)⁻¹ * (x1 + y1)) ^ 2 + ((Real.sqrt 2)⁻¹ * (x2 + y2)) ^ 2 +
        ((Real.sqrt 2)⁻¹ * (x1 - y1)) ^ 2 + ((Real.sqrt 2)⁻¹ * (x2 - y2)) ^ 2 =
        x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2
    calc
      ((Real.sqrt 2)⁻¹ * (x1 + y1)) ^ 2 + ((Real.sqrt 2)⁻¹ * (x2 + y2)) ^ 2 +
          ((Real.sqrt 2)⁻¹ * (x1 - y1)) ^ 2 + ((Real.sqrt 2)⁻¹ * (x2 - y2)) ^ 2
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (2 * (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2)) := by ring
      _ = (2 : ℝ)⁻¹ * (2 * (x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2)) := by rw [h2]
      _ = x1 ^ 2 + x2 ^ 2 + y1 ^ 2 + y2 ^ 2 := by ring
  have hdot_eq : ∀ w : (ℝ × ℝ) × (ℝ × ℝ),
      let v := orthoRot4Equiv w
      v.1.1 * v.2.1 + v.1.2 * v.2.2 =
        ((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2 := by
    intro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    change ((Real.sqrt 2)⁻¹ * (x1 + y1)) * ((Real.sqrt 2)⁻¹ * (x1 - y1)) +
        ((Real.sqrt 2)⁻¹ * (x2 + y2)) * ((Real.sqrt 2)⁻¹ * (x2 - y2)) =
        ((x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2)) / 2
    calc
      ((Real.sqrt 2)⁻¹ * (x1 + y1)) * ((Real.sqrt 2)⁻¹ * (x1 - y1)) +
          ((Real.sqrt 2)⁻¹ * (x2 + y2)) * ((Real.sqrt 2)⁻¹ * (x2 - y2))
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2)) := by ring
      _ = (2 : ℝ)⁻¹ * ((x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2)) := by rw [h2]
      _ = ((x1 ^ 2 + x2 ^ 2) - (y1 ^ 2 + y2 ^ 2)) / 2 := by ring
  let F : ℝ → ℂ := fun u => (((|u| * (s - u / 2) : ℝ) : ℂ)) ^ z
  have hloss_eq : ∀ w : (ℝ × ℝ) × (ℝ × ℝ), w ∈ B →
      let v := orthoRot4Equiv w
      ((|scalarLoss s v.1 v.2 - scalarLoss s (0, 0) (0, 0)| : ℝ) : ℂ) ^ z =
        F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2) := by
    intro w hw
    dsimp only [F]
    congr 2
    have hd := hdot_eq w
    have hrad : w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 < δ ^ 2 := by
      simpa [B, euclideanBall4] using hw
    set u := ((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2
    have hu_abs : |u| < δ ^ 2 / 2 := by
      have hp0 : 0 ≤ w.1.1 ^ 2 + w.1.2 ^ 2 := by positivity
      have hq0 : 0 ≤ w.2.1 ^ 2 + w.2.2 ^ 2 := by positivity
      dsimp only [u]
      rw [abs_lt]; constructor <;> linarith
    have hsu_pos : 0 < s - u / 2 := by
      have : u < δ ^ 2 / 2 := (abs_lt.mp hu_abs).2
      linarith
    have hid : scalarLoss s (orthoRot4Equiv w).1 (orthoRot4Equiv w).2 -
        scalarLoss s (0, 0) (0, 0) = -(u * (s - u / 2)) := by
      unfold scalarLoss
      rw [hd]
      ring
    rw [hid, abs_neg, abs_mul, abs_of_pos hsu_pos]
  -- Step 2: Pull back Z along orthoRot4Equiv
  have hstep1 : zetaBall s ((0, 0), (0, 0)) δ z =
      ∫ w : (ℝ × ℝ) × (ℝ × ℝ),
        B.indicator (fun w => F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) w := by
    unfold zetaBall
    rw [← MeasureTheory.integral_indicator hBmeas,
      ← measurePreserving_orthoRot4.integral_comp orthoRot4Equiv.toHomeomorph.measurableEmbedding]
    congr 1; ext w
    have hmem : orthoRot4Equiv w ∈ B ↔ w ∈ B := by
      simp only [B, euclideanBall4, mem_ofPred_eq, sub_zero]
      rw [hnorm_eq w]
    by_cases hw : w ∈ B
    · dsimp only [Function.comp_apply]
      rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
      exact hloss_eq w hw
    · dsimp only [Function.comp_apply]
      rw [indicator_of_notMem (mt hmem.mp hw), indicator_of_notMem hw]
  -- Step 3: Integrability on the triangle T = {p > 0, q > 0, p + q < δ^2}
  set D := δ ^ 2
  have hD : 0 < D := by positivity
  set T : Set (ℝ × ℝ) := {pq : ℝ × ℝ | 0 < pq.1 ∧ 0 < pq.2 ∧ pq.1 + pq.2 < D}
  have hTmeas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  -- Bound |F(u)| ≤ C * |u|^{z.re} on |u| < D/2 so F((p-q)/2) is integrable on T
  set C : ℝ := max ((s / 2) ^ z.re) ((2 * s) ^ z.re)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hF_norm : ∀ u : ℝ, |u| < D / 2 → ‖F u‖ ≤ C * |u| ^ z.re := by
    intro u hu
    have hsu_lo : s / 2 < s - u / 2 := by
      have : u < D / 2 := (abs_lt.mp hu).2; linarith
    have hsu_hi : s - u / 2 < 2 * s := by
      have : -(D / 2) < u := (abs_lt.mp hu).1; linarith
    have hsu_pos : 0 < s - u / 2 := by linarith
    dsimp only [F]
    by_cases hu0 : u = 0
    · subst hu0
      by_cases hzz : z = 0
      · subst hzz; simp [C]
      · simp [Complex.zero_cpow hzz]
        positivity
    · have hu_pos : 0 < |u| := abs_pos.mpr hu0
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hu_pos hsu_pos),
        Real.mul_rpow (le_of_lt hu_pos) (le_of_lt hsu_pos), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hu_pos) _)
      by_cases hre : 0 ≤ z.re
      · exact le_trans (Real.rpow_le_rpow (le_of_lt hsu_pos) (le_of_lt hsu_hi) hre) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hsu_lo) (le_of_not_ge hre))
          (le_max_left _ _)
  -- Integrability of |u|^{z.re} on (-D/2, D/2)
  have hrpow_Ioc_pos : IntegrableOn (fun u : ℝ => |u| ^ z.re) (Ioc 0 (D / 2)) volume := by
    have hpos_int : IntervalIntegrable (fun u : ℝ => u ^ z.re) volume 0 (D / 2) :=
      intervalIntegral.intervalIntegrable_rpow' hz
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ D / 2)).mp hpos_int).congr_fun ?_ measurableSet_Ioc
    intro u hu; dsimp only; rw [abs_of_pos hu.1]
  have hrpow_Ioc_neg : IntegrableOn (fun u : ℝ => |u| ^ z.re) (Ioc (-(D / 2)) 0) volume := by
    have hmp_neg : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      ext s0 hs0
      rw [Measure.map_apply measurable_neg hs0]
      have h1 := Measure.addHaar_preimage_continuousLinearEquiv volume (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) s0
      have hsymm : ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id :=
        LinearMap.ext fun x => by simp
      have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm : ℝ →ₗ[ℝ] ℝ) = -1 := by
        rw [hsymm, LinearMap.det_smul, LinearMap.det_id]; simp
      rw [hdet] at h1
      have hpre_neg : (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) ⁻¹' s0 = Neg.neg ⁻¹' s0 := rfl
      rw [hpre_neg] at h1
      simpa using h1
    have h1 : Integrable ((Ioc 0 (D / 2)).indicator (fun u : ℝ => |u| ^ z.re)) volume :=
      (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).mpr hrpow_Ioc_pos
    have h2 : Integrable (((Ioc 0 (D / 2)).indicator (fun u : ℝ => |u| ^ z.re)) ∘ Neg.neg) volume :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr h1
    have h3 : IntegrableOn (fun u : ℝ => |u| ^ z.re) (Ico (-(D / 2)) 0) volume := by
      refine (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mp (h2.congr (ae_of_all _ fun u => ?_))
      by_cases hu : u ∈ Ico (-(D / 2)) 0
      · have hneg : -u ∈ Ioc 0 (D / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        dsimp only [Function.comp_apply]
        rw [indicator_of_mem hneg, indicator_of_mem hu, abs_neg]
      · have hneg : -u ∉ Ioc 0 (D / 2) := by
          intro h; exact hu ⟨by linarith [h.2], by linarith [h.1]⟩
        dsimp only [Function.comp_apply]
        rw [indicator_of_notMem hneg, indicator_of_notMem hu]
    exact h3.congr_set_ae Ico_ae_eq_Ioc.symm
  have hrpow_int : IntegrableOn (fun u : ℝ => |u| ^ z.re) (Ioo (-(D / 2)) (D / 2)) volume := by
    have hunion : Ioc (-(D / 2)) (D / 2) = Ioc (-(D / 2)) 0 ∪ Ioc 0 (D / 2) :=
      (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hIoc : IntegrableOn (fun u : ℝ => |u| ^ z.re) (Ioc (-(D / 2)) (D / 2)) volume := by
      rw [hunion]; exact hrpow_Ioc_neg.union hrpow_Ioc_pos
    exact hIoc.mono_set Ioo_subset_Ioc_self
  -- Integrability of F((p-q)/2) on triangle T via Φ
  have hF_meas : Measurable F := by
    dsimp only [F]
    have h1 : Measurable fun u : ℝ => ((|u| * (s - u / 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp
        ((continuous_abs.mul (continuous_const.sub (continuous_id.div_const 2))).measurable)
    exact h1.pow_const z
  have hfT_int : IntegrableOn (fun pq : ℝ × ℝ => F ((pq.1 - pq.2) / 2)) T volume := by
    -- Pull back along measure-preserving Φ(u, v) = (v/2 + u, v/2 - u)
    let ΦLin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun uv => (uv.2 / 2 + uv.1, uv.2 / 2 - uv.1)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun r a => by ext <;> simp <;> ring }
    let ΦInv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun pq => ((pq.1 - pq.2) / 2, pq.1 + pq.2)
        map_add' := fun a b => by ext <;> simp <;> ring
        map_smul' := fun r a => by ext <;> simp <;> ring }
    let Φ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofLinearMap ΦLin ΦInv
        (LinearMap.ext fun pq => Prod.ext (by dsimp [ΦLin, ΦInv]; ring) (by dsimp [ΦLin, ΦInv]; ring))
        (LinearMap.ext fun uv => Prod.ext (by dsimp [ΦLin, ΦInv]; ring) (by dsimp [ΦLin, ΦInv]; ring))).toContinuousLinearEquiv
    have hmp : MeasurePreserving Φ volume volume := by
      let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
      let M : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 / 2 : ℝ), -(1 / 2 : ℝ)], ![1, 1]]
      have hconj : (e : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∘ₗ
          (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ)) = Matrix.toLin' M := by
        apply LinearMap.ext; intro v; funext i
        fin_cases i
        · change (v 0 - v 1) / 2 = ∑ j : Fin 2, M 0 j * v j
          simp [M, Fin.sum_univ_two]; ring
        · change v 0 + v 1 = ∑ j : Fin 2, M 1 j * v j
          simp [M, Fin.sum_univ_two]
      have hdet : LinearMap.det (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
        rw [← LinearMap.det_conj (Φ.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e, hconj,
          LinearMap.det_toLin', Matrix.det_fin_two]
        norm_num [M]
      refine ⟨Φ.continuous.measurable, ?_⟩
      ext s0 hs0
      rw [Measure.map_apply Φ.continuous.measurable hs0,
        Measure.addHaar_preimage_continuousLinearEquiv, hdet]
      simp
    rw [← MeasureTheory.integrable_indicator_iff hTmeas,
      ← hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding]
    have hbox : IntegrableOn (fun uv : ℝ × ℝ => C * |uv.1| ^ z.re)
        (Ioo (-(D / 2)) (D / 2) ×ˢ Ioo 0 D) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hrpow_int.const_mul C).mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ)))
        |> fun h => h.congr (ae_of_all _ fun ⟨u, _⟩ => by simp)
    have hbox_ind : Integrable ((Ioo (-(D / 2)) (D / 2) ×ˢ Ioo 0 D).indicator
        (fun uv : ℝ × ℝ => C * |uv.1| ^ z.re)) volume :=
      (MeasureTheory.integrable_indicator_iff (measurableSet_Ioo.prod measurableSet_Ioo)).mpr hbox
    refine hbox_ind.mono' ?_ (ae_of_all _ fun ⟨u, v⟩ => ?_)
    · exact ((hF_meas.comp ((continuous_fst.sub continuous_snd).div_const 2).measurable).indicator hTmeas).comp
        Φ.continuous.measurable |>.aestronglyMeasurable
    · by_cases hmem : Φ (u, v) ∈ T
      · rw [Function.comp_apply, indicator_of_mem hmem]
        have hp1 : 0 < v / 2 + u := hmem.1
        have hp2 : 0 < v / 2 - u := hmem.2.1
        have hp3 : (v / 2 + u) + (v / 2 - u) < D := hmem.2.2
        have huv : (u, v) ∈ Ioo (-(D / 2)) (D / 2) ×ˢ Ioo 0 D := by
          refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [indicator_of_mem huv]
        have hu_abs : |u| < D / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hval : ((Φ (u, v)).1 - (Φ (u, v)).2) / 2 = u := by
          change ((v / 2 + u) - (v / 2 - u)) / 2 = u; ring
        rw [hval]
        exact hF_norm u hu_abs
      · rw [Function.comp_apply, indicator_of_notMem hmem, norm_zero]
        exact indicator_nonneg (fun ⟨u0, _⟩ _ => mul_nonneg (le_of_lt hC_pos) (Real.rpow_nonneg (abs_nonneg u0) _)) _
  -- Step 4: Establish 4D integrability via lintegral_comp_polarCoord_symm twice!
  have h4D_int : Integrable
      (B.indicator fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
        F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) volume := by
    have hmeas4 : AEStronglyMeasurable
        (B.indicator fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) volume := by
      have hcont_arg : Continuous fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2 := by fun_prop
      exact ((hF_meas.comp hcont_arg.measurable).indicator hBmeas).aestronglyMeasurable
    refine ⟨hmeas4, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    -- Use radial lintegral on ℝ²: ∫⁻ x, g(x.1^2 + x.2^2) = ENNReal.ofReal π * ∫⁻ p in Ioi 0, g p
    have hrad_lint : ∀ g : ℝ → ENNReal, Measurable g →
        (∫⁻ x : ℝ × ℝ, g (x.1 ^ 2 + x.2 ^ 2)) =
          ENNReal.ofReal Real.pi * ∫⁻ p in Ioi (0 : ℝ), g p := by
      intro g hg
      rw [← lintegral_comp_polarCoord_symm]
      have hsq : ∀ p : ℝ × ℝ,
          (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        intro p; simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      simp_rw [hsq]
      have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
      rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
      rw [lintegral_prod _ (by
        have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (p.1 ^ 2) :=
          (ENNReal.measurable_ofReal.comp measurable_fst).mul
            (hg.comp (measurable_fst.pow_const 2))
        exact this.aemeasurable)]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
      have h2pi : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
        congr 1; ring
      simp_rw [h2pi]
      rw [lintegral_mul_const (f := fun x : ℝ => ENNReal.ofReal x * g (x ^ 2)) _
        ((ENNReal.measurable_ofReal).mul (hg.comp (measurable_id.pow_const 2)))]
      -- Substitute p = r^2 via lintegral_image_eq_lintegral_abs_deriv_mul
      have himg : (fun r : ℝ => r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext p; simp only [mem_image, mem_Ioi]
        exact ⟨fun ⟨r, hr, h⟩ => h ▸ sq_pos_of_pos hr,
          fun hp => ⟨Real.sqrt p, Real.sqrt_pos.mpr hp, Real.sq_sqrt (le_of_lt hp)⟩⟩
      have hcov : (∫⁻ p in Ioi (0 : ℝ), g p) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * g (r ^ 2) := by
        have h1 := lintegral_image_eq_lintegral_abs_deriv_mul
          (s := Ioi (0 : ℝ)) (f := fun r : ℝ => r ^ 2) (f' := fun r : ℝ => 2 * r)
          measurableSet_Ioi
          (fun r _ => by simpa [pow_one] using (hasDerivAt_pow 2 r).hasDerivWithinAt)
          (fun r₁ hr₁ r₂ hr₂ h => by simp only [mem_Ioi] at hr₁ hr₂; nlinarith) g
        rw [himg] at h1
        rw [h1]
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        simp only [mem_Ioi] at hr
        rw [abs_of_pos (by linarith)]
      have h2 : ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal Real.pi * ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_mul (le_of_lt Real.pi_pos), mul_comm]
      rw [hcov, h2, mul_comm _ (ENNReal.ofReal Real.pi * ENNReal.ofReal 2), mul_assoc]
      congr 1
      rw [← lintegral_const_mul (f := fun r : ℝ => ENNReal.ofReal r * g (r ^ 2)) _
        ((ENNReal.measurable_ofReal).mul (hg.comp (measurable_id.pow_const 2)))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      simp only [mem_Ioi] at hr
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    -- Apply hrad_lint twice to the 4D enorm integral
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas4.enorm]
    have hstep_y : ∀ x : ℝ × ℝ,
        (∫⁻ y : ℝ × ℝ, ‖B.indicator (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) (x, y)‖ₑ) =
          ENNReal.ofReal Real.pi *
            ∫⁻ q in Ioi (0 : ℝ),
              (Iio (D - (x.1 ^ 2 + x.2 ^ 2))).indicator
                (fun q => ‖F (((x.1 ^ 2 + x.2 ^ 2) - q) / 2)‖ₑ) q := by
      intro x
      have heq : (fun y : ℝ × ℝ => ‖B.indicator (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
            F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) (x, y)‖ₑ) =
          fun y : ℝ × ℝ =>
            (Iio (D - (x.1 ^ 2 + x.2 ^ 2))).indicator
              (fun q => ‖F (((x.1 ^ 2 + x.2 ^ 2) - q) / 2)‖ₑ) (y.1 ^ 2 + y.2 ^ 2) := by
        ext y
        by_cases h : x.1 ^ 2 + x.2 ^ 2 + y.1 ^ 2 + y.2 ^ 2 < D
        · have h1 : (x, y) ∈ B := by simp only [B, euclideanBall4, mem_ofPred_eq, sub_zero]; exact h
          have h2 : y.1 ^ 2 + y.2 ^ 2 ∈ Iio (D - (x.1 ^ 2 + x.2 ^ 2)) := by
            simp only [mem_Iio]; linarith
          rw [indicator_of_mem h1, indicator_of_mem h2]
        · have h1 : (x, y) ∉ B := by simp only [B, euclideanBall4, mem_ofPred_eq, sub_zero]; exact h
          have h2 : y.1 ^ 2 + y.2 ^ 2 ∉ Iio (D - (x.1 ^ 2 + x.2 ^ 2)) := by
            simp only [mem_Iio]; linarith
          rw [indicator_of_notMem h1, indicator_of_notMem h2, enorm_zero]
      rw [heq]
      refine hrad_lint _ ?_
      exact ((hF_meas.comp ((continuous_const.sub continuous_id).div_const 2).measurable).enorm).indicator measurableSet_Iio
    have hm_outer : Measurable fun p : ℝ => ∫⁻ q in Ioi (0 : ℝ),
        (Iio (D - p)).indicator (fun q => ‖F ((p - q) / 2)‖ₑ) q := by
      refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun pq : ℝ × ℝ => (Iio (D - pq.1)).indicator (fun q => ‖F ((pq.1 - q) / 2)‖ₑ) pq.2) ?_
      have hopen : MeasurableSet {pq : ℝ × ℝ | pq.2 < D - pq.1} :=
        (isOpen_lt continuous_snd (continuous_const.sub continuous_fst)).measurableSet
      have h1 : (fun pq : ℝ × ℝ => (Iio (D - pq.1)).indicator (fun q => ‖F ((pq.1 - q) / 2)‖ₑ) pq.2) =
          ({pq : ℝ × ℝ | pq.2 < D - pq.1}).indicator (fun pq => ‖F ((pq.1 - pq.2) / 2)‖ₑ) := by
        ext ⟨p, q⟩
        by_cases h : q < D - p
        · rw [indicator_of_mem (show q ∈ Iio (D - p) from h),
              indicator_of_mem (show (p, q) ∈ {pq : ℝ × ℝ | pq.2 < D - pq.1} from h)]
        · rw [indicator_of_notMem (show q ∉ Iio (D - p) from h),
              indicator_of_notMem (show (p, q) ∉ {pq : ℝ × ℝ | pq.2 < D - pq.1} from h)]
      rw [h1]
      exact ((hF_meas.comp ((continuous_fst.sub continuous_snd).div_const 2).measurable).enorm).indicator hopen
    simp_rw [hstep_y]
    rw [lintegral_const_mul (f := fun x : ℝ × ℝ => ∫⁻ q in Ioi (0 : ℝ),
        (Iio (D - (x.1 ^ 2 + x.2 ^ 2))).indicator (fun q => ‖F (((x.1 ^ 2 + x.2 ^ 2) - q) / 2)‖ₑ) q) _
        (hm_outer.comp (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).measurable)]
    have hrad_outer := hrad_lint (fun p : ℝ => ∫⁻ q in Ioi (0 : ℝ),
      (Iio (D - p)).indicator (fun q => ‖F ((p - q) / 2)‖ₑ) q) hm_outer
    rw [hrad_outer]
    have hprod_eq : (∫⁻ p in Ioi (0 : ℝ), ∫⁻ q in Ioi (0 : ℝ),
        (Iio (D - p)).indicator (fun q => ‖F ((p - q) / 2)‖ₑ) q) =
        ∫⁻ pq in T, ‖F ((pq.1 - pq.2) / 2)‖ₑ := by
      rw [← lintegral_indicator hTmeas, Measure.volume_eq_prod,
        lintegral_prod (f := T.indicator fun pq : ℝ × ℝ => ‖F ((pq.1 - pq.2) / 2)‖ₑ)
          (((hF_meas.comp ((continuous_fst.sub continuous_snd).div_const 2).measurable).enorm).indicator hTmeas).aemeasurable]
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun p => ?_
      by_cases hp : 0 < p
      · rw [indicator_of_mem (show p ∈ Ioi (0 : ℝ) from hp), ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun q => ?_
        by_cases hq : 0 < q
        · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) from hq)]
          by_cases hpq : p + q < D
          · have h1 : (p, q) ∈ T := ⟨hp, hq, hpq⟩
            have h2 : q ∈ Iio (D - p) := by simp only [mem_Iio]; linarith
            rw [indicator_of_mem h1, indicator_of_mem h2]
          · have h1 : (p, q) ∉ T := fun h => hpq h.2.2
            have h2 : q ∉ Iio (D - p) := by simp only [mem_Iio]; linarith
            rw [indicator_of_notMem h1, indicator_of_notMem h2]
        · rw [indicator_of_notMem (show q ∉ Ioi (0 : ℝ) from hq),
              indicator_of_notMem (fun h : (p, q) ∈ T => hq h.2.1)]
      · rw [indicator_of_notMem (show p ∉ Ioi (0 : ℝ) from hp)]
        symm
        refine lintegral_eq_zero_iff (((hF_meas.comp ((continuous_const.sub continuous_id).div_const 2).measurable).enorm).indicator
          (measurableSet_preimage (measurable_const.prodMk measurable_id) hTmeas)) |>.mpr (ae_of_all _ fun q => ?_)
        exact indicator_of_notMem (fun h : (p, q) ∈ T => hp h.1) (fun pq : ℝ × ℝ => ‖F ((pq.1 - pq.2) / 2)‖ₑ)
    rw [hprod_eq]
    have hfinT : (∫⁻ pq in T, ‖F ((pq.1 - pq.2) / 2)‖ₑ) < ⊤ :=
      hasFiniteIntegral_iff_enorm.mp hfT_int.hasFiniteIntegral
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinT)
  -- Step 5: Evaluate the 4D integral by Fubini + integral_radial_R2 twice + integral_triangle_diff!
  rw [hstep1, Measure.volume_eq_prod, MeasureTheory.integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner_y : ∀ x : ℝ × ℝ,
      (∫ y : ℝ × ℝ, B.indicator (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) (x, y)) =
        (Real.pi : ℂ) * ∫ q in Ioi (0 : ℝ),
          (Iio (D - (x.1 ^ 2 + x.2 ^ 2))).indicator
            (fun q => F (((x.1 ^ 2 + x.2 ^ 2) - q) / 2)) q := by
    intro x
    have heq : (fun y : ℝ × ℝ => B.indicator (fun w : (ℝ × ℝ) × (ℝ × ℝ) =>
          F (((w.1.1 ^ 2 + w.1.2 ^ 2) - (w.2.1 ^ 2 + w.2.2 ^ 2)) / 2)) (x, y)) =
        fun y : ℝ × ℝ =>
          (Iio (D - (x.1 ^ 2 + x.2 ^ 2))).indicator
            (fun q => F (((x.1 ^ 2 + x.2 ^ 2) - q) / 2)) (y.1 ^ 2 + y.2 ^ 2) := by
      ext y
      by_cases h : x.1 ^ 2 + x.2 ^ 2 + y.1 ^ 2 + y.2 ^ 2 < D
      · rw [indicator_of_mem (show (x, y) ∈ B by simpa [B, euclideanBall4, D] using h),
            indicator_of_mem (show y.1 ^ 2 + y.2 ^ 2 ∈ Iio (D - (x.1 ^ 2 + x.2 ^ 2)) by simp only [mem_Iio]; linarith)]
      · rw [indicator_of_notMem (show (x, y) ∉ B by simpa [B, euclideanBall4, D] using h),
            indicator_of_notMem (show y.1 ^ 2 + y.2 ^ 2 ∉ Iio (D - (x.1 ^ 2 + x.2 ^ 2)) by simp only [mem_Iio]; linarith)]
    rw [heq]
    exact integral_radial_R2 _
  simp_rw [hinner_y, MeasureTheory.integral_const_mul]
  rw [integral_radial_R2 (fun p => ∫ q in Ioi (0 : ℝ), (Iio (D - p)).indicator (fun q => F ((p - q) / 2)) q)]
  have hiter_eq : (∫ p in Ioi (0 : ℝ), ∫ q in Ioi (0 : ℝ),
      (Iio (D - p)).indicator (fun q => F ((p - q) / 2)) q) =
      ∫ pq in T, F ((pq.1 - pq.2) / 2) := by
    rw [← MeasureTheory.integral_indicator hTmeas, Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact (MeasureTheory.integrable_indicator_iff hTmeas).mpr hfT_int)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : 0 < p
    · dsimp only
      rw [indicator_of_mem (show p ∈ Ioi (0 : ℝ) from hp), ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (ae_of_all _ fun q => ?_)
      dsimp only
      by_cases hq : 0 < q
      · rw [indicator_of_mem (show q ∈ Ioi (0 : ℝ) from hq)]
        by_cases hpq : p + q < D
        · rw [indicator_of_mem (show (p, q) ∈ T from ⟨hp, hq, hpq⟩),
              indicator_of_mem (show q ∈ Iio (D - p) by simp only [mem_Iio]; linarith)]
        · rw [indicator_of_notMem (fun h : (p, q) ∈ T => hpq h.2.2),
              indicator_of_notMem (show q ∉ Iio (D - p) by simp only [mem_Iio]; linarith)]
      · rw [indicator_of_notMem (show q ∉ Ioi (0 : ℝ) from hq),
            indicator_of_notMem (fun h : (p, q) ∈ T => hq h.2.1)]
    · dsimp only
      rw [indicator_of_notMem (show p ∉ Ioi (0 : ℝ) from hp)]
      have h0 : (fun q => T.indicator (fun pq : ℝ × ℝ => F ((pq.1 - pq.2) / 2)) (p, q)) = fun _ => 0 := by
        ext q; exact indicator_of_notMem (fun h : (p, q) ∈ T => hp h.1) _
      rw [h0, MeasureTheory.integral_zero]
  rw [hiter_eq, integral_triangle_diff hD F hfT_int]
  -- Step 6: Split [-D/2, D/2] at 0 and fold the negative half u ↦ -u
  have hint_pos : IntervalIntegrable (fun u => ((D - 2 * |u| : ℝ) : ℂ) * F u) volume 0 (D / 2) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ D / 2)).mpr ?_
    have hdom : IntegrableOn (fun u : ℝ => (D * C) * |u| ^ z.re) (Ioc 0 (D / 2)) volume :=
      hrpow_Ioc_pos.const_mul (D * C)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    · exact (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_abs))).measurable).mul hF_meas).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [abs_of_pos hu.1]; linarith [hu.2])]
      by_cases hu_lt : u < D / 2
      · have hle1 : D - 2 * |u| ≤ D := by linarith [abs_nonneg u]
        have hle2 := hF_norm u (by rw [abs_of_pos hu.1]; exact hu_lt)
        have : (D - 2 * |u|) * ‖F u‖ ≤ D * (C * |u| ^ z.re) :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (le_of_lt hD)
        linarith
      · have hu_eq : u = D / 2 := le_antisymm hu.2 (not_lt.mp hu_lt)
        rw [hu_eq, abs_of_pos (by linarith)]
        have h0 : D - 2 * (D / 2) = 0 := by ring
        rw [h0, zero_mul]
        exact mul_nonneg (mul_nonneg (le_of_lt hD) (le_of_lt hC_pos)) (Real.rpow_nonneg (by positivity) _)
  have hint_neg : IntervalIntegrable (fun u => ((D - 2 * |u| : ℝ) : ℂ) * F u) volume (-(D / 2)) 0 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -(D / 2) ≤ 0)).mpr ?_
    have hdom : IntegrableOn (fun u : ℝ => (D * C) * |u| ^ z.re) (Ioc (-(D / 2)) 0) volume :=
      hrpow_Ioc_neg.const_mul (D * C)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    · exact (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_abs))).measurable).mul hF_meas).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by rw [abs_of_nonpos hu.2]; linarith [hu.1])]
      have hu_abs : |u| < D / 2 := abs_lt.mpr ⟨hu.1, by linarith [hu.2]⟩
      have hle1 : D - 2 * |u| ≤ D := by linarith [abs_nonneg u]
      have hle2 := hF_norm u hu_abs
      have : (D - 2 * |u|) * ‖F u‖ ≤ D * (C * |u| ^ z.re) :=
        mul_le_mul hle1 hle2 (norm_nonneg _) (le_of_lt hD)
      linarith
  have hint_neg_fold : IntervalIntegrable (fun u => ((D - 2 * |u| : ℝ) : ℂ) * F (-u)) volume 0 (D / 2) := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ D / 2)).mpr ?_
    have hdom : IntegrableOn (fun u : ℝ => (D * C) * |u| ^ z.re) (Ioc 0 (D / 2)) volume :=
      hrpow_Ioc_pos.const_mul (D * C)
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    · exact (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_const.mul continuous_abs))).measurable).mul
        (hF_meas.comp measurable_neg)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [abs_of_pos hu.1]; linarith [hu.2])]
      by_cases hu_lt : u < D / 2
      · have hle1 : D - 2 * |u| ≤ D := by linarith [abs_nonneg u]
        have hle2 : ‖F (-u)‖ ≤ C * |u| ^ z.re := by
          simpa [abs_neg] using hF_norm (-u) (by rw [abs_neg, abs_of_pos hu.1]; exact hu_lt)
        have : (D - 2 * |u|) * ‖F (-u)‖ ≤ D * (C * |u| ^ z.re) :=
          mul_le_mul hle1 hle2 (norm_nonneg _) (le_of_lt hD)
        linarith
      · have hu_eq : u = D / 2 := le_antisymm hu.2 (not_lt.mp hu_lt)
        rw [hu_eq, abs_of_pos (by linarith)]
        have h0 : D - 2 * (D / 2) = 0 := by ring
        rw [h0, zero_mul]
        exact mul_nonneg (mul_nonneg (le_of_lt hD) (le_of_lt hC_pos)) (Real.rpow_nonneg (by positivity) _)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
  have hneg_fold : (∫ u in (-(D / 2))..(0 : ℝ), ((D - 2 * |u| : ℝ) : ℂ) * F u) =
      ∫ u in (0 : ℝ)..(D / 2), ((D - 2 * |u| : ℝ) : ℂ) * F (-u) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := D / 2)
      (f := fun u => ((D - 2 * |u| : ℝ) : ℂ) * F u)
    simpa [abs_neg] using h.symm
  rw [hneg_fold, ← intervalIntegral.integral_add hint_neg_fold hint_pos]
  have hpi : (Real.pi : ℂ) * ((Real.pi : ℂ) *
      ∫ u in (0 : ℝ)..(D / 2), (((D - 2 * |u| : ℝ) : ℂ) * F (-u) + ((D - 2 * |u| : ℝ) : ℂ) * F u)) =
      ((Real.pi ^ 2 : ℝ) : ℂ) *
      ∫ u in (0 : ℝ)..(D / 2), (((D - 2 * |u| : ℝ) : ℂ) * F (-u) + ((D - 2 * |u| : ℝ) : ℂ) * F u) := by
    push_cast; ring
  rw [hpi]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
  rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ D / 2)] at hu
  have hu_pos : 0 < u := hu.1
  have hu_le : u ≤ D / 2 := hu.2
  have hsu1 : 0 < s - u / 2 := by linarith
  have hsu2 : 0 < s + u / 2 := by linarith
  dsimp only [F]
  rw [abs_neg, abs_of_pos hu_pos]
  have h1 : (((u * (s - u / 2) : ℝ) : ℂ)) ^ z = (u : ℂ) ^ z * ((s - u / 2 : ℝ) : ℂ) ^ z := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (le_of_lt hu_pos) (le_of_lt hsu1)]
  have h2 : (((u * (s - -u / 2) : ℝ) : ℂ)) ^ z = (u : ℂ) ^ z * ((s + u / 2 : ℝ) : ℂ) ^ z := by
    have : s - -u / 2 = s + u / 2 := by ring
    rw [this, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (le_of_lt hu_pos) (le_of_lt hsu2)]
  rw [h1, h2]
  ring

/-- The coefficient function `g(u, z) = (δ^2 - 2u)((s - u/2)^z + (s + u/2)^z)` in the 1D
origin zeta integral. -/
noncomputable def originCoeff (s δ u : ℝ) (z : ℂ) : ℂ :=
  ((δ ^ 2 - 2 * u : ℝ) : ℂ) * (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z)

/-- The `O(u)` remainder `E(u, z) = g(u, z) - 2 δ^2 s^z`. -/
noncomputable def originRem (s δ u : ℝ) (z : ℂ) : ℂ :=
  originCoeff s δ u z - ((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z

/-- The holomorphic remainder term `H_0(s, δ; z) = π^2 ∫_0^{δ^2/2} u^z E(u, z) du`,
holomorphic on the entire half-plane `{z : ℂ | -2 < z.re}`. -/
noncomputable def originHol (s δ : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..(δ ^ 2 / 2), (u : ℂ) ^ z * originRem s δ u z

/-- The explicit meromorphic continuation of `Z(s, 0, δ; z)` to `{z : ℂ | -2 < z.re}`:
`Z̃_0(s, δ; z) = 2 π^2 δ^2 s^z (δ^2/2)^{z+1} / (z + 1) + H_0(s, δ; z)`. -/
noncomputable def zetaOriginCont (s δ : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi ^ 2 : ℝ) : ℂ) *
    (((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z * (((δ ^ 2 / 2 : ℝ) : ℂ) ^ (z + 1) / (z + 1))) +
  originHol s δ z

/-- Elementary Lipschitz bound on `(a + c*t)^z` in `t ∈ [0, R]` for `a + c*t ≥ a_min > 0`. -/
lemma norm_cpow_affine_sub_le {a c R a_min : ℝ} (ha_min : 0 < a_min) (_hR : 0 ≤ R)
    (hlo : ∀ t ∈ Icc (0 : ℝ) R, a_min ≤ a + c * t) (hhi : ∀ t ∈ Icc (0 : ℝ) R, a + c * t ≤ 2 * a)
    (_ha : 0 < a) {z : ℂ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) R) :
    ‖((a + c * u : ℝ) : ℂ) ^ z - (a : ℂ) ^ z‖ ≤
      (‖z‖ * |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1))) * u := by
  have hsub : Icc 0 u ⊆ Icc 0 R := Icc_subset_Icc_right hu.2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivWithinAt (fun t : ℝ => ((a + c * t : ℝ) : ℂ) ^ z)
        (z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) (Icc 0 u) t := by
    intro t ht
    have hpos : 0 < a + c * t := lt_of_lt_of_le ha_min (hlo t (hsub ht))
    have hslit : ((a + c * t : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr hpos
    have hlin : HasDerivAt (fun t : ℝ => ((a + c * t : ℝ) : ℂ)) (c : ℂ) t := by
      have h1 : HasDerivAt (fun t : ℝ => a + c * t) (0 + c * 1) t :=
        (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul c)
      rw [zero_add, mul_one] at h1
      exact h1.ofReal_comp
    have hcp : HasDerivAt (fun t : ℝ => ((a + c * t : ℝ) : ℂ) ^ z)
        (z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) t := by
      have h1 := ((Complex.hasStrictDerivAt_cpow_const (c := z) hslit).hasDerivAt).scomp t hlin
      exact h1.congr_deriv (by simp [smul_eq_mul]; ring)
    exact hcp.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) u,
      ‖z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)‖ ≤
        ‖z‖ * |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) := by
    intro t ht
    have hpos : 0 < a + c * t := lt_of_lt_of_le ha_min (hlo t (hsub ht))
    have hle_lo : a_min ≤ a + c * t := hlo t (hsub ht)
    have hle_hi : a + c * t ≤ 2 * a := hhi t (hsub ht)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.sub_re, Complex.one_re]
    have hpow : (a + c * t) ^ (z.re - 1) ≤ max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) := by
      by_cases hre : 0 ≤ z.re - 1
      · exact le_trans (Real.rpow_le_rpow (le_of_lt hpos) hle_hi hre) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos ha_min hle_lo (le_of_not_ge hre)) (le_max_left _ _)
    have : ‖z‖ * (a + c * t) ^ (z.re - 1) * |c| = ‖z‖ * |c| * (a + c * t) ^ (z.re - 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg z) (abs_nonneg c))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
  have hnorm_u : ‖u - 0‖ = u := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1]
  rw [hnorm_u] at hmvt
  simpa using hmvt

/-- Elementary Lipschitz bound on `(a + c*t)^z * log(a + c*t)` in `t ∈ [0, R]`
(the `z`-derivative of `(a + c*t)^z`). -/
lemma norm_cpow_mul_log_affine_sub_le {a c R a_min : ℝ} (ha_min : 0 < a_min) (_hR : 0 ≤ R)
    (hlo : ∀ t ∈ Icc (0 : ℝ) R, a_min ≤ a + c * t) (hhi : ∀ t ∈ Icc (0 : ℝ) R, a + c * t ≤ 2 * a)
    (_ha : 0 < a) {z : ℂ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) R) :
    ‖((a + c * u : ℝ) : ℂ) ^ z * Complex.log ((a + c * u : ℝ) : ℂ) -
        (a : ℂ) ^ z * Complex.log (a : ℂ)‖ ≤
      (|c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) *
        (‖z‖ * max |Real.log a_min| |Real.log (2 * a)| + 1)) * u := by
  have hsub : Icc 0 u ⊆ Icc 0 R := Icc_subset_Icc_right hu.2
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivWithinAt
        (fun t : ℝ => ((a + c * t : ℝ) : ℂ) ^ z * Complex.log ((a + c * t : ℝ) : ℂ))
        ((z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) * Complex.log ((a + c * t : ℝ) : ℂ) +
          ((a + c * t : ℝ) : ℂ) ^ z * ((c : ℂ) / ((a + c * t : ℝ) : ℂ)))
        (Icc 0 u) t := by
    intro t ht
    have hpos : 0 < a + c * t := lt_of_lt_of_le ha_min (hlo t (hsub ht))
    have hslit : ((a + c * t : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr hpos
    have hlin : HasDerivAt (fun t : ℝ => ((a + c * t : ℝ) : ℂ)) (c : ℂ) t := by
      have h1 : HasDerivAt (fun t : ℝ => a + c * t) (0 + c * 1) t :=
        (hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul c)
      rw [zero_add, mul_one] at h1
      exact h1.ofReal_comp
    have h1 : HasDerivWithinAt (fun t : ℝ => ((a + c * t : ℝ) : ℂ) ^ z)
        (z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) (Icc 0 u) t := by
      have h' := ((Complex.hasStrictDerivAt_cpow_const (c := z) hslit).hasDerivAt).scomp t hlin
      exact (h'.congr_deriv (by simp [smul_eq_mul]; ring)).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t : ℝ => Complex.log ((a + c * t : ℝ) : ℂ))
        ((c : ℂ) / ((a + c * t : ℝ) : ℂ)) (Icc 0 u) t := by
      have h' := (Complex.hasDerivAt_log hslit).scomp t hlin
      exact (h'.congr_deriv (by simp [smul_eq_mul, div_eq_mul_inv])).hasDerivWithinAt
    exact h1.mul h2
  have hbound : ∀ t ∈ Icc (0 : ℝ) u,
      ‖(z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) * Complex.log ((a + c * t : ℝ) : ℂ) +
        ((a + c * t : ℝ) : ℂ) ^ z * ((c : ℂ) / ((a + c * t : ℝ) : ℂ))‖ ≤
        |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) *
          (‖z‖ * max |Real.log a_min| |Real.log (2 * a)| + 1) := by
    intro t ht
    have hpos : 0 < a + c * t := lt_of_lt_of_le ha_min (hlo t (hsub ht))
    have hle_lo : a_min ≤ a + c * t := hlo t (hsub ht)
    have hle_hi : a + c * t ≤ 2 * a := hhi t (hsub ht)
    have hpow : (a + c * t) ^ (z.re - 1) ≤ max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) := by
      by_cases hre : 0 ≤ z.re - 1
      · exact le_trans (Real.rpow_le_rpow (le_of_lt hpos) hle_hi hre) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos ha_min hle_lo (le_of_not_ge hre)) (le_max_left _ _)
    have hlog_eq : Complex.log ((a + c * t : ℝ) : ℂ) = ((Real.log (a + c * t) : ℝ) : ℂ) :=
      (Complex.ofReal_log (le_of_lt hpos)).symm
    have hlog_le : |Real.log (a + c * t)| ≤ max |Real.log a_min| |Real.log (2 * a)| := by
      have h1 : Real.log a_min ≤ Real.log (a + c * t) := Real.log_le_log ha_min hle_lo
      have h2 : Real.log (a + c * t) ≤ Real.log (2 * a) := Real.log_le_log hpos hle_hi
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log a_min), le_max_left |Real.log a_min| |Real.log (2 * a)|]
      · linarith [le_abs_self (Real.log (2 * a)), le_max_right |Real.log a_min| |Real.log (2 * a)|]
    have hterm1 : ‖(z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) * Complex.log ((a + c * t : ℝ) : ℂ)‖ ≤
        |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) *
          (‖z‖ * max |Real.log a_min| |Real.log (2 * a)|) := by
      rw [hlog_eq, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Complex.sub_re, Complex.one_re]
      have hnonneg1 : 0 ≤ ‖z‖ * max |Real.log a_min| |Real.log (2 * a)| :=
        mul_nonneg (norm_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
      have hnonneg2 : 0 ≤ (a + c * t) ^ (z.re - 1) := Real.rpow_nonneg (le_of_lt hpos) _
      calc
        ‖z‖ * (a + c * t) ^ (z.re - 1) * |c| * |Real.log (a + c * t)|
            = |c| * (a + c * t) ^ (z.re - 1) * (‖z‖ * |Real.log (a + c * t)|) := by ring
        _ ≤ |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) *
              (‖z‖ * max |Real.log a_min| |Real.log (2 * a)|) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg c))
              (mul_le_mul_of_nonneg_left hlog_le (norm_nonneg z))
              (mul_nonneg (norm_nonneg z) (abs_nonneg _))
              (mul_nonneg (abs_nonneg c) (le_trans hnonneg2 hpow))
    have hterm2 : ‖((a + c * t : ℝ) : ℂ) ^ z * ((c : ℂ) / ((a + c * t : ℝ) : ℂ))‖ ≤
        |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) := by
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hrpow_div : (a + c * t) ^ z.re / (a + c * t) = (a + c * t) ^ (z.re - 1) := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
      calc
        (a + c * t) ^ z.re * (|c| / (a + c * t))
            = |c| * ((a + c * t) ^ z.re / (a + c * t)) := by ring
        _ = |c| * (a + c * t) ^ (z.re - 1) := by rw [hrpow_div]
        _ ≤ |c| * max (a_min ^ (z.re - 1)) ((2 * a) ^ (z.re - 1)) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
    calc
      ‖(z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) * Complex.log ((a + c * t : ℝ) : ℂ) +
        ((a + c * t : ℝ) : ℂ) ^ z * ((c : ℂ) / ((a + c * t : ℝ) : ℂ))‖
          ≤ ‖(z * ((a + c * t : ℝ) : ℂ) ^ (z - 1) * (c : ℂ)) * Complex.log ((a + c * t : ℝ) : ℂ)‖ +
            ‖((a + c * t : ℝ) : ℂ) ^ z * ((c : ℂ) / ((a + c * t : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
  have hnorm_u : ‖u - 0‖ = u := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1]
  rw [hnorm_u] at hmvt
  simpa using hmvt

/-- Elementary bound `|log u| ≤ (max (R^(2α)) 1 / α) * u^(-α)` on `u ∈ (0, R]` for `α > 0`. -/
lemma abs_log_le_rpow_neg {R α u : ℝ} (_hR : 0 < R) (hα : 0 < α) (hu0 : 0 < u) (huR : u ≤ R) :
    |Real.log u| ≤ (max (R ^ (2 * α)) 1 / α) * u ^ (-α) := by
  rw [abs_le]
  constructor
  · have h1 : Real.log (u ^ (-α)) ≤ u ^ (-α) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 (-α))]
    rw [Real.log_rpow hu0] at h1
    have h2 : -Real.log u ≤ (1 / α) * u ^ (-α) := by
      have : α * (-Real.log u) ≤ u ^ (-α) := by linarith
      calc -Real.log u = (α * (-Real.log u)) / α := by field_simp
        _ ≤ u ^ (-α) / α := div_le_div_of_nonneg_right this (le_of_lt hα)
        _ = (1 / α) * u ^ (-α) := by ring
    have hmax : (1 : ℝ) / α ≤ max (R ^ (2 * α)) 1 / α :=
      div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hα)
    have := mul_le_mul_of_nonneg_right hmax (Real.rpow_nonneg (le_of_lt hu0) (-α))
    linarith
  · have h1 : Real.log (u ^ α) ≤ u ^ α := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 α)]
    rw [Real.log_rpow hu0] at h1
    have h2 : Real.log u ≤ (u ^ α) / α := by
      calc Real.log u = (α * Real.log u) / α := by field_simp
        _ ≤ u ^ α / α := div_le_div_of_nonneg_right h1 (le_of_lt hα)
    have hsplit : u ^ α = u ^ (2 * α) * u ^ (-α) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    have hu2 : u ^ (2 * α) ≤ max (R ^ (2 * α)) 1 :=
      le_trans (Real.rpow_le_rpow (le_of_lt hu0) huR (by linarith)) (le_max_left _ _)
    calc Real.log u ≤ (u ^ (2 * α) * u ^ (-α)) / α := by rwa [← hsplit]
      _ = (u ^ (2 * α) / α) * u ^ (-α) := by ring
      _ ≤ (max (R ^ (2 * α)) 1 / α) * u ^ (-α) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu2 (le_of_lt hα))
            (Real.rpow_nonneg (le_of_lt hu0) (-α))

/-- Holomorphicity of the remainder term `H_0(s, δ; z)` on `{z : ℂ | -2 < z.re}`. -/
theorem originHol_differentiableOn {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ^ 2 < 2 * s) :
    DifferentiableOn ℂ (originHol s δ) {z : ℂ | -2 < z.re} := by
  intro z₀ hz₀
  set R : ℝ := δ ^ 2 / 2
  have hR : 0 < R := by positivity
  have hRs : R < s := by dsimp only [R]; linarith
  -- Choose a small ball B(z₀, r) inside {Re(z) > -2}
  set r : ℝ := (z₀.re + 2) / 4
  have hr : 0 < r := by dsimp only [r]; simp only [mem_ofPred_eq] at hz₀; linarith
  set σ : ℝ := z₀.re - r
  have hσ_gt : -2 < σ := by dsimp only [σ, r]; simp only [mem_ofPred_eq] at hz₀; linarith
  set α : ℝ := (σ + 2) / 2
  have hα : 0 < α := by dsimp only [α]; linarith
  have hexp_gt : -1 < σ + 1 - α := by dsimp only [α]; linarith
  -- Rewrite originHol as a restricted Bochner integral on Ioc 0 R
  have hrew : ∀ z : ℂ, originHol s δ z =
      ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Ioc 0 R, (u : ℂ) ^ z * originRem s δ u z := by
    intro z
    unfold originHol
    rw [intervalIntegral.integral_of_le (le_of_lt hR)]
  -- Define integrand F(z, u) and its z-derivative F'(z, u)
  let F : ℂ → ℝ → ℂ := fun z u => (u : ℂ) ^ z * originRem s δ u z
  let E' : ℂ → ℝ → ℂ := fun z u =>
    ((δ ^ 2 - 2 * u : ℝ) : ℂ) *
      (((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) +
       ((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ)) -
    ((2 * δ ^ 2 : ℝ) : ℂ) * ((s : ℂ) ^ z * Complex.log (s : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z u =>
    (u : ℂ) ^ z * (Complex.log (u : ℂ) * originRem s δ u z + E' z u)
  -- Uniform bounds on ball z₀ r for E(u, z) and E'(z, u): both are ≤ M * u on u ∈ (0, R]
  set M_z : ℝ := ‖z₀‖ + r
  have hM_z_nonneg : 0 ≤ M_z := by positivity
  set σ_hi : ℝ := z₀.re + r
  -- Helper: uniform upper bound on a^x for x ∈ [σ - 1, σ_hi]
  let powHi (a : ℝ) : ℝ := max (a ^ (σ - 1)) (a ^ σ_hi)
  have hpowHi_le : ∀ {a x : ℝ}, 0 < a → σ - 1 ≤ x → x ≤ σ_hi → a ^ x ≤ powHi a := by
    intro a x ha hx1 hx2
    by_cases ha1 : 1 ≤ a
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le ha1 hx2) (le_max_right _ _)
    · exact le_trans (Real.rpow_le_rpow_of_exponent_ge ha (le_of_not_ge ha1) hx1) (le_max_left _ _)
  set B_pow : ℝ := max (powHi (s / 2)) (powHi (2 * s))
  set B_log : ℝ := max |Real.log (s / 2)| |Real.log (2 * s)|
  have hB_pow_pos : 0 < B_pow := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (le_max_left _ _)
  have hB_log_nonneg : 0 ≤ B_log := le_trans (abs_nonneg _) (le_max_left _ _)
  -- Uniform bound on ‖originRem s δ u z‖ ≤ K₁ * u for u ∈ (0, R], z ∈ ball z₀ r
  set K₁ : ℝ := 4 * B_pow + δ ^ 2 * M_z * B_pow
  have hK₁_nonneg : 0 ≤ K₁ := by positivity
  have hE_bound : ∀ u ∈ Ioc (0 : ℝ) R, ∀ z ∈ Metric.ball z₀ r, ‖originRem s δ u z‖ ≤ K₁ * u := by
    intro u hu z hz
    have hzr : ‖z‖ ≤ M_z := by
      have := norm_sub_le z z₀
      have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_le_insert' z z₀
      linarith [norm_sub_rev z z₀]
    have hre_lo : σ ≤ z.re := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp hdist).1]
    have hre_hi : z.re ≤ σ_hi := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp hdist).2]
    have hmax_le : max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) ≤ B_pow :=
      max_le (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_left _ _))
        (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_right _ _))
    have hmax_z_le : max ((s / 2) ^ z.re) ((2 * s) ^ z.re) ≤ B_pow :=
      max_le (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_left _ _))
        (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_right _ _))
    have hu_Icc : u ∈ Icc (0 : ℝ) R := ⟨le_of_lt hu.1, hu.2⟩
    have hsub1 : ‖((s - u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z‖ ≤ (M_z * (1 / 2) * B_pow) * u := by
      have h1 := norm_cpow_affine_sub_le (a := s) (c := -(1 / 2 : ℝ)) (R := R) (a_min := s / 2)
        (by positivity) (le_of_lt hR)
        (fun t ht => by linarith [ht.2]) (fun t ht => by linarith [ht.1]) hs (z := z) hu_Icc
      have heq : s + -(1 / 2 : ℝ) * u = s - u / 2 := by ring
      rw [heq] at h1
      have hcoeff : ‖z‖ * |-(1 / 2 : ℝ)| * max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) ≤
          M_z * (1 / 2) * B_pow := by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hzr (by norm_num)) hmax_le
          (le_trans (by positivity) (le_max_left _ _)) (by positivity)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hu.1))
    have hsub2 : ‖((s + u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z‖ ≤ (M_z * (1 / 2) * B_pow) * u := by
      have h1 := norm_cpow_affine_sub_le (a := s) (c := (1 / 2 : ℝ)) (R := R) (a_min := s / 2)
        (by positivity) (le_of_lt hR)
        (fun t ht => by linarith [ht.1]) (fun t ht => by linarith [ht.2]) hs (z := z) hu_Icc
      have heq : s + (1 / 2 : ℝ) * u = s + u / 2 := by ring
      rw [heq] at h1
      have hcoeff : ‖z‖ * |(1 / 2 : ℝ)| * max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) ≤
          M_z * (1 / 2) * B_pow := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hzr (by norm_num)) hmax_le
          (le_trans (by positivity) (le_max_left _ _)) (by positivity)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hu.1))
    have hnorm_su1 : ‖((s - u / 2 : ℝ) : ℂ) ^ z‖ ≤ B_pow := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.2])]
      by_cases hre : 0 ≤ z.re
      · exact le_trans (Real.rpow_le_rpow (by linarith [hu.2]) (by linarith [hu.1]) hre)
          (le_trans (le_max_right _ _) hmax_z_le)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.2]) (le_of_not_ge hre))
          (le_trans (le_max_left _ _) hmax_z_le)
    have hnorm_su2 : ‖((s + u / 2 : ℝ) : ℂ) ^ z‖ ≤ B_pow := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
      by_cases hre : 0 ≤ z.re
      · exact le_trans (Real.rpow_le_rpow (by linarith [hu.1]) (by linarith [hu.2]) hre)
          (le_trans (le_max_right _ _) hmax_z_le)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hu.1]) (le_of_not_ge hre))
          (le_trans (le_max_left _ _) hmax_z_le)
    have hsplit : originRem s δ u z =
        ((δ ^ 2 : ℝ) : ℂ) * ((((s - u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z) +
          (((s + u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z)) -
        ((2 * u : ℝ) : ℂ) * (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z) := by
      unfold originRem originCoeff; push_cast; ring
    rw [hsplit]
    have ht1 : ‖((δ ^ 2 : ℝ) : ℂ) * ((((s - u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z) +
        (((s + u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z))‖ ≤ δ ^ 2 * (M_z * B_pow * u) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖(((s - u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z) + (((s + u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z)‖
          ≤ ‖((s - u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z‖ + ‖((s + u / 2 : ℝ) : ℂ) ^ z - (s : ℂ) ^ z‖ :=
            norm_add_le _ _
        _ ≤ (M_z * (1 / 2) * B_pow) * u + (M_z * (1 / 2) * B_pow) * u := add_le_add hsub1 hsub2
        _ = M_z * B_pow * u := by ring
    have ht2 : ‖((2 * u : ℝ) : ℂ) * (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z)‖ ≤
        4 * B_pow * u := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1])]
      have hadd : ‖((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z‖ ≤ 2 * B_pow := by
        linarith [norm_add_le (((s - u / 2 : ℝ) : ℂ) ^ z) (((s + u / 2 : ℝ) : ℂ) ^ z)]
      have := mul_le_mul_of_nonneg_left hadd (by linarith [hu.1] : 0 ≤ 2 * u)
      linarith
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ δ ^ 2 * (M_z * B_pow * u) + 4 * B_pow * u := add_le_add ht1 ht2
      _ = K₁ * u := by dsimp only [K₁]; ring
  -- Uniform bound on ‖E' z u‖ ≤ K₂ * u for u ∈ (0, R], z ∈ ball z₀ r
  set K₂ : ℝ := 4 * B_pow * B_log + δ ^ 2 * B_pow * (M_z * B_log + 1)
  have hK₂_nonneg : 0 ≤ K₂ := by positivity
  have hE'_bound : ∀ u ∈ Ioc (0 : ℝ) R, ∀ z ∈ Metric.ball z₀ r, ‖E' z u‖ ≤ K₂ * u := by
    intro u hu z hz
    have hzr : ‖z‖ ≤ M_z := by
      have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri := norm_le_insert' z z₀
      linarith [norm_sub_rev z z₀]
    have hre_lo : σ ≤ z.re := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp hdist).1]
    have hre_hi : z.re ≤ σ_hi := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp hdist).2]
    have hmax_le : max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) ≤ B_pow :=
      max_le (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_left _ _))
        (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_right _ _))
    have hmax_z_le : max ((s / 2) ^ z.re) ((2 * s) ^ z.re) ≤ B_pow :=
      max_le (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_left _ _))
        (le_trans (hpowHi_le (by positivity) (by linarith) (by linarith)) (le_max_right _ _))
    have hu_Icc : u ∈ Icc (0 : ℝ) R := ⟨le_of_lt hu.1, hu.2⟩
    have hsub1 : ‖((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) -
        (s : ℂ) ^ z * Complex.log (s : ℂ)‖ ≤ ((1 / 2) * B_pow * (M_z * B_log + 1)) * u := by
      have h1 := norm_cpow_mul_log_affine_sub_le (a := s) (c := -(1 / 2 : ℝ)) (R := R) (a_min := s / 2)
        (by positivity) (le_of_lt hR)
        (fun t ht => by linarith [ht.2]) (fun t ht => by linarith [ht.1]) hs (z := z) hu_Icc
      have heq : s + -(1 / 2 : ℝ) * u = s - u / 2 := by ring
      rw [heq] at h1
      have hcoeff : |-(1 / 2 : ℝ)| * max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) *
          (‖z‖ * B_log + 1) ≤ (1 / 2) * B_pow * (M_z * B_log + 1) := by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num))
          (by linarith [mul_le_mul_of_nonneg_right hzr hB_log_nonneg])
          (by positivity) (by positivity)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hu.1))
    have hsub2 : ‖((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ) -
        (s : ℂ) ^ z * Complex.log (s : ℂ)‖ ≤ ((1 / 2) * B_pow * (M_z * B_log + 1)) * u := by
      have h1 := norm_cpow_mul_log_affine_sub_le (a := s) (c := (1 / 2 : ℝ)) (R := R) (a_min := s / 2)
        (by positivity) (le_of_lt hR)
        (fun t ht => by linarith [ht.1]) (fun t ht => by linarith [ht.2]) hs (z := z) hu_Icc
      have heq : s + (1 / 2 : ℝ) * u = s + u / 2 := by ring
      rw [heq] at h1
      have hcoeff : |(1 / 2 : ℝ)| * max ((s / 2) ^ (z.re - 1)) ((2 * s) ^ (z.re - 1)) *
          (‖z‖ * B_log + 1) ≤ (1 / 2) * B_pow * (M_z * B_log + 1) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        refine mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num))
          (by linarith [mul_le_mul_of_nonneg_right hzr hB_log_nonneg])
          (by positivity) (by positivity)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff (le_of_lt hu.1))
    have hterm_log : ∀ v : ℝ, s / 2 ≤ v → v ≤ 2 * s →
        ‖(v : ℂ) ^ z * Complex.log (v : ℂ)‖ ≤ B_pow * B_log := by
      intro v hv1 hv2
      have hv_pos : 0 < v := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos,
        ← Complex.ofReal_log (le_of_lt hv_pos), Complex.norm_real, Real.norm_eq_abs]
      have hp : v ^ z.re ≤ B_pow := by
        by_cases hre : 0 ≤ z.re
        · exact le_trans (Real.rpow_le_rpow (le_of_lt hv_pos) hv2 hre) (le_trans (le_max_right _ _) hmax_z_le)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hv1 (le_of_not_ge hre)) (le_trans (le_max_left _ _) hmax_z_le)
      have hl : |Real.log v| ≤ B_log := by
        have h1 : Real.log (s / 2) ≤ Real.log v := Real.log_le_log (by positivity) hv1
        have h2 : Real.log v ≤ Real.log (2 * s) := Real.log_le_log hv_pos hv2
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (Real.log (s / 2)), le_max_left |Real.log (s / 2)| |Real.log (2 * s)|],
          by linarith [le_abs_self (Real.log (2 * s)), le_max_right |Real.log (s / 2)| |Real.log (2 * s)|]⟩
      exact mul_le_mul hp hl (abs_nonneg _) (le_of_lt hB_pow_pos)
    have hsplit : E' z u =
        ((δ ^ 2 : ℝ) : ℂ) *
          ((((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) - (s : ℂ) ^ z * Complex.log (s : ℂ)) +
           (((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ) - (s : ℂ) ^ z * Complex.log (s : ℂ))) -
        ((2 * u : ℝ) : ℂ) *
          (((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) +
           ((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ)) := by
      dsimp only [E']; push_cast; ring
    rw [hsplit]
    have ht1 : ‖((δ ^ 2 : ℝ) : ℂ) *
        ((((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) - (s : ℂ) ^ z * Complex.log (s : ℂ)) +
         (((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ) - (s : ℂ) ^ z * Complex.log (s : ℂ)))‖ ≤
        δ ^ 2 * (B_pow * (M_z * B_log + 1) * u) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ ((1 / 2) * B_pow * (M_z * B_log + 1)) * u + ((1 / 2) * B_pow * (M_z * B_log + 1)) * u :=
            add_le_add hsub1 hsub2
        _ = B_pow * (M_z * B_log + 1) * u := by ring
    have ht2 : ‖((2 * u : ℝ) : ℂ) *
        (((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) +
         ((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ))‖ ≤
        4 * B_pow * B_log * u := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1])]
      have hadd : ‖((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ) +
          ((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ)‖ ≤ 2 * (B_pow * B_log) := by
        linarith [norm_add_le (((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ))
          (((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ)),
          hterm_log (s - u / 2) (by linarith [hu.2]) (by linarith [hu.1]),
          hterm_log (s + u / 2) (by linarith [hu.1]) (by linarith [hu.2])]
      have := mul_le_mul_of_nonneg_left hadd (by linarith [hu.1] : 0 ≤ 2 * u)
      linarith
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ δ ^ 2 * (B_pow * (M_z * B_log + 1) * u) + 4 * B_pow * B_log * u := add_le_add ht1 ht2
      _ = K₂ * u := by dsimp only [K₂]; ring
  -- Now construct integrable dominating bound(u) = C_dom * u^(σ + 1 - α) on Ioc 0 R
  set C_u : ℝ := max (R ^ (2 * r)) 1
  set C_log : ℝ := max (R ^ (2 * α)) 1 / α
  set C_dom : ℝ := C_u * (K₁ * C_log + K₂ * R ^ α)
  have hC_dom_nonneg : 0 ≤ C_dom := by positivity
  let bound : ℝ → ℝ := fun u => C_dom * u ^ (σ + 1 - α)
  have hbound_int : IntegrableOn bound (Ioc 0 R) volume := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (σ + 1 - α)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' hexp_gt
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mp h1).const_mul C_dom
  have hu_pow_le : ∀ u ∈ Ioc (0 : ℝ) R, ∀ z ∈ Metric.ball z₀ r, u ^ z.re ≤ C_u * u ^ σ := by
    intro u hu z hz
    have hre_lo : σ ≤ z.re := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      linarith [(abs_lt.mp hdist).1]
    have hre_hi : z.re ≤ σ + 2 * r := by
      have hdist : |z.re - z₀.re| < r := lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      dsimp only [σ]; linarith [(abs_lt.mp hdist).2]
    have hsplit : u ^ z.re = u ^ (z.re - σ) * u ^ σ := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hu.1) _)
    by_cases hu1 : 1 ≤ u
    · exact le_trans (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
        (le_trans (Real.rpow_le_rpow (by linarith) hu.2 (by positivity)) (le_max_left _ _))
    · exact le_trans (Real.rpow_le_one (le_of_lt hu.1) (le_of_not_ge hu1) (by linarith)) (le_max_right _ _)
  -- Verify all hypotheses of hasDerivAt_integral_of_dominated_loc_of_deriv_le
  have hcont_rem : ∀ z : ℂ, ContinuousOn (fun u : ℝ => originRem s δ u z) (Ioc 0 R) := by
    intro z u hu
    have hsu1 : 0 < s - u / 2 := by linarith [hu.2]
    have hsu2 : 0 < s + u / 2 := by linarith [hu.1]
    have hc1 : ContinuousAt (fun t : ℝ => ((s - t / 2 : ℝ) : ℂ) ^ z) u :=
      ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z) (f := fun t : ℝ => s - t / 2)
        (Complex.continuousAt_ofReal_cpow_const (s - u / 2) z (Or.inr (ne_of_gt hsu1))) (by fun_prop)
    have hc2 : ContinuousAt (fun t : ℝ => ((s + t / 2 : ℝ) : ℂ) ^ z) u :=
      ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z) (f := fun t : ℝ => s + t / 2)
        (Complex.continuousAt_ofReal_cpow_const (s + u / 2) z (Or.inr (ne_of_gt hsu2))) (by fun_prop)
    unfold originRem originCoeff
    exact (((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => δ ^ 2 - 2 * t)).continuousAt.mul
      (hc1.add hc2)).sub continuousAt_const).continuousWithinAt
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioc 0 R)) := by
    intro z
    have hcont : ContinuousOn (F z) (Ioc 0 R) := by
      intro u hu
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ z) u :=
        Complex.continuousAt_ofReal_cpow_const u z (Or.inr (ne_of_gt hu.1))
      exact h1.continuousWithinAt.mul (hcont_rem z u hu)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hF_int : Integrable (F z₀) (volume.restrict (Ioc 0 R)) := by
    have hdom0 : IntegrableOn (fun u : ℝ => (C_u * K₁) * u ^ (σ + 1)) (Ioc 0 R) volume := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (σ + 1)) volume 0 R :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mp h1).const_mul (C_u * K₁)
    refine hdom0.mono' (hF_meas z₀) (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have h1 := hu_pow_le u hu z₀ (Metric.mem_ball_self hr)
    have h2 := hE_bound u hu z₀ (Metric.mem_ball_self hr)
    have hC_u_nonneg : 0 ≤ C_u := le_trans (by norm_num) (le_max_right _ _)
    have hpow_add : u ^ σ * u = u ^ (σ + 1) := by rw [Real.rpow_add hu.1, Real.rpow_one]
    calc u ^ z₀.re * ‖originRem s δ u z₀‖
        ≤ (C_u * u ^ σ) * (K₁ * u) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC_u_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _))
      _ = (C_u * K₁) * (u ^ σ * u) := by ring
      _ = (C_u * K₁) * u ^ (σ + 1) := by rw [hpow_add]
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioc 0 R)) := by
    have hcont : ContinuousOn (F' z₀) (Ioc 0 R) := by
      intro u hu
      have hu_pos : 0 < u := hu.1
      have hsu1 : 0 < s - u / 2 := by linarith [hu.2]
      have hsu2 : 0 < s + u / 2 := by linarith [hu.1]
      have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ z₀) u :=
        Complex.continuousAt_ofReal_cpow_const u z₀ (Or.inr (ne_of_gt hu_pos))
      have hlog : ContinuousAt (fun t : ℝ => Complex.log (t : ℂ)) u :=
        ContinuousAt.comp (Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr hu_pos)).continuousAt
          Complex.continuous_ofReal.continuousAt
      have hE' : ContinuousAt (fun t : ℝ => E' z₀ t) u := by
        dsimp only [E']
        have hc1 : ContinuousAt (fun t : ℝ => ((s - t / 2 : ℝ) : ℂ) ^ z₀) u :=
          ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z₀) (f := fun t : ℝ => s - t / 2)
            (Complex.continuousAt_ofReal_cpow_const (s - u / 2) z₀ (Or.inr (ne_of_gt hsu1))) (by fun_prop)
        have hc2 : ContinuousAt (fun t : ℝ => ((s + t / 2 : ℝ) : ℂ) ^ z₀) u :=
          ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z₀) (f := fun t : ℝ => s + t / 2)
            (Complex.continuousAt_ofReal_cpow_const (s + u / 2) z₀ (Or.inr (ne_of_gt hsu2))) (by fun_prop)
        have hl1 : ContinuousAt (fun t : ℝ => Complex.log ((s - t / 2 : ℝ) : ℂ)) u :=
          ContinuousAt.comp (g := Complex.log) (f := fun t : ℝ => ((s - t / 2 : ℝ) : ℂ))
            (Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr hsu1)).continuousAt (by fun_prop)
        have hl2 : ContinuousAt (fun t : ℝ => Complex.log ((s + t / 2 : ℝ) : ℂ)) u :=
          ContinuousAt.comp (g := Complex.log) (f := fun t : ℝ => ((s + t / 2 : ℝ) : ℂ))
            (Complex.hasDerivAt_log (Complex.ofReal_mem_slitPlane.mpr hsu2)).continuousAt (by fun_prop)
        exact (((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => δ ^ 2 - 2 * t)).continuousAt.mul
          ((hc1.mul hl1).add (hc2.mul hl2))).sub continuousAt_const)
      exact h1.continuousWithinAt.mul ((hlog.continuousWithinAt.mul (hcont_rem z₀ u hu)).add hE'.continuousWithinAt)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ u ∂volume.restrict (Ioc 0 R), ∀ z ∈ Metric.ball z₀ r, ‖F' z u‖ ≤ bound u := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu z hz => ?_
    dsimp only [F', bound]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have hu_le := hu_pow_le u hu z hz
    have hE := hE_bound u hu z hz
    have hE' := hE'_bound u hu z hz
    have hlog_u : ‖Complex.log (u : ℂ)‖ ≤ C_log * u ^ (-α) := by
      rw [← Complex.ofReal_log (le_of_lt hu.1), Complex.norm_real, Real.norm_eq_abs]
      exact abs_log_le_rpow_neg hR hα hu.1 hu.2
    have hC_u_pos : 0 < C_u := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hC_log_pos : 0 < C_log := div_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hα
    have hinner : ‖Complex.log (u : ℂ) * originRem s δ u z + E' z u‖ ≤
        (K₁ * C_log + K₂ * R ^ α) * u ^ (1 - α) := by
      have h1 : ‖Complex.log (u : ℂ) * originRem s δ u z‖ ≤ (K₁ * C_log) * u ^ (1 - α) := by
        rw [norm_mul]
        have hpow : u ^ (-α) * u = u ^ (1 - α) := by
          calc u ^ (-α) * u = u ^ (-α) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = u ^ (-α + 1) := (Real.rpow_add hu.1 (-α) 1).symm
            _ = u ^ (1 - α) := by congr 1; ring
        calc ‖Complex.log (u : ℂ)‖ * ‖originRem s δ u z‖
            ≤ (C_log * u ^ (-α)) * (K₁ * u) :=
              mul_le_mul hlog_u hE (norm_nonneg _) (mul_nonneg (le_of_lt hC_log_pos) (Real.rpow_nonneg (le_of_lt hu.1) _))
          _ = (K₁ * C_log) * (u ^ (-α) * u) := by ring
          _ = (K₁ * C_log) * u ^ (1 - α) := by rw [hpow]
      have h2 : ‖E' z u‖ ≤ (K₂ * R ^ α) * u ^ (1 - α) := by
        have hpow : u = u ^ α * u ^ (1 - α) := by
          rw [← Real.rpow_add hu.1]; simp
        have hua : u ^ α ≤ R ^ α := Real.rpow_le_rpow (le_of_lt hu.1) hu.2 (le_of_lt hα)
        calc ‖E' z u‖ ≤ K₂ * u := hE'
          _ = K₂ * (u ^ α * u ^ (1 - α)) := by rw [← hpow]
          _ ≤ K₂ * (R ^ α * u ^ (1 - α)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hua (Real.rpow_nonneg (le_of_lt hu.1) _)) hK₂_nonneg
          _ = (K₂ * R ^ α) * u ^ (1 - α) := by ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hpow_tot : u ^ σ * u ^ (1 - α) = u ^ (σ + 1 - α) := by
      rw [← Real.rpow_add hu.1]; congr 1; ring
    calc u ^ z.re * ‖Complex.log (u : ℂ) * originRem s δ u z + E' z u‖
        ≤ (C_u * u ^ σ) * ((K₁ * C_log + K₂ * R ^ α) * u ^ (1 - α)) :=
          mul_le_mul hu_le hinner (norm_nonneg _) (mul_nonneg (le_of_lt hC_u_pos) (Real.rpow_nonneg (le_of_lt hu.1) _))
      _ = C_dom * (u ^ σ * u ^ (1 - α)) := by dsimp only [C_dom]; ring
      _ = C_dom * u ^ (σ + 1 - α) := by rw [hpow_tot]
  have h_diff : ∀ᵐ u ∂volume.restrict (Ioc 0 R), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w => F w u) (F' z u) z := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu z _ => ?_
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu.1)
    have hsu1_ne : ((s - u / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hu.2]))
    have hsu2_ne : ((s + u / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hu.1]))
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    have h1 : HasDerivAt (fun w : ℂ => (u : ℂ) ^ w) ((u : ℂ) ^ z * Complex.log (u : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_cpow (Or.inl hu_ne)
    have h2 : HasDerivAt (fun w : ℂ => originRem s δ u w) (E' z u) z := by
      unfold originRem originCoeff
      dsimp only [E']
      have ha : HasDerivAt (fun w : ℂ => ((s - u / 2 : ℝ) : ℂ) ^ w)
          (((s - u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s - u / 2 : ℝ) : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_cpow (Or.inl hsu1_ne)
      have hb : HasDerivAt (fun w : ℂ => ((s + u / 2 : ℝ) : ℂ) ^ w)
          (((s + u / 2 : ℝ) : ℂ) ^ z * Complex.log ((s + u / 2 : ℝ) : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_cpow (Or.inl hsu2_ne)
      have hc : HasDerivAt (fun w : ℂ => (s : ℂ) ^ w) ((s : ℂ) ^ z * Complex.log (s : ℂ)) z := by
        simpa using (hasDerivAt_id z).const_cpow (Or.inl hs_ne)
      exact ((ha.add hb).const_mul _).sub (hc.const_mul _)
    have hmul := h1.mul h2
    have hrew_d : (u : ℂ) ^ z * Complex.log (u : ℂ) * originRem s δ u z + (u : ℂ) ^ z * E' z u = F' z u := by
      dsimp only [F']; ring
    rw [hrew_d] at hmul
    exact hmul
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2
  have hderiv' : HasDerivAt (originHol s δ)
      (((Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Ioc 0 R, F' z₀ u) z₀ := by
    have hfun : originHol s δ = fun z => ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ u in Ioc 0 R, F z u :=
      funext hrew
    rw [hfun]
    exact hderiv.const_mul _
  exact hderiv'.differentiableAt.differentiableWithinAt

/-- Exact equality between the literal Definition 2.1 zeta integral `zetaBall` at `C_0 = {(0,0)}`
and its meromorphic continuation `zetaOriginCont` on the entire half-plane `{-1 < z.re}`
(in particular for all `0 < z.re`). -/
theorem zetaOriginCont_eq_zetaBall {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hδs : δ ^ 2 < 2 * s) {z : ℂ} (hz : -1 < z.re) :
    zetaOriginCont s δ z = zetaBall s ((0, 0), (0, 0)) δ z := by
  rw [zetaBall_origin_eq_intervalIntegral hs hδ hδs hz]
  unfold zetaOriginCont originHol
  set R : ℝ := δ ^ 2 / 2
  have hR : 0 < R := by positivity
  have hint_main : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ z * (((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z)) volume 0 R := by
    have h1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ z) volume 0 R := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mpr ?_
      have hr : IntegrableOn (fun u : ℝ => u ^ z.re) (Ioc 0 R) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mp (intervalIntegral.intervalIntegrable_rpow' hz)
      refine hr.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
      · exact (Complex.continuous_ofReal.measurable.pow_const z).aestronglyMeasurable
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    exact h1.mul_const _
  have hint_rem : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ z * originRem s δ u z) volume 0 R := by
    -- u ↦ u^z * originRem is integrable even for Re(z) > -2; use originHol_differentiableOn proof bound
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ z * originRem s δ u z) (Ioc 0 R) := by
      intro u hu
      have h1 := Complex.continuousAt_ofReal_cpow_const u z (Or.inr (ne_of_gt hu.1))
      have hsu1 : 0 < s - u / 2 := by dsimp only [R] at hu; linarith [hu.2]
      have hsu2 : 0 < s + u / 2 := by linarith [hu.1]
      have h2 : ContinuousAt (fun t : ℝ => originRem s δ t z) u := by
        unfold originRem originCoeff
        have hc1 : ContinuousAt (fun t : ℝ => ((s - t / 2 : ℝ) : ℂ) ^ z) u :=
          ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z) (f := fun t : ℝ => s - t / 2)
            (Complex.continuousAt_ofReal_cpow_const (s - u / 2) z (Or.inr (ne_of_gt hsu1))) (by fun_prop)
        have hc2 : ContinuousAt (fun t : ℝ => ((s + t / 2 : ℝ) : ℂ) ^ z) u :=
          ContinuousAt.comp (g := fun a : ℝ => (a : ℂ) ^ z) (f := fun t : ℝ => s + t / 2)
            (Complex.continuousAt_ofReal_cpow_const (s + u / 2) z (Or.inr (ne_of_gt hsu2))) (by fun_prop)
        exact (((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => δ ^ 2 - 2 * t)).continuousAt.mul
          (hc1.add hc2)).sub continuousAt_const)
      exact (h1.mul h2).continuousWithinAt
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mpr ?_
    set C0 : ℝ := max ((s / 2) ^ z.re) ((2 * s) ^ z.re)
    have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set M0 : ℝ := 2 * δ ^ 2 * C0 + 2 * δ ^ 2 * s ^ z.re
    have hr : IntegrableOn (fun u : ℝ => M0 * u ^ z.re) (Ioc 0 R) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)).mp (intervalIntegral.intervalIntegrable_rpow' hz)).const_mul M0
    refine hr.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]
    have hrem_le : ‖originRem s δ u z‖ ≤ M0 := by
      unfold originRem originCoeff
      have hsu1_lo : s / 2 < s - u / 2 := by dsimp only [R] at hu; linarith [hu.2]
      have hsu1_hi : s - u / 2 < 2 * s := by linarith [hu.1]
      have hsu2_lo : s / 2 < s + u / 2 := by linarith [hu.1]
      have hsu2_hi : s + u / 2 < 2 * s := by dsimp only [R] at hu; linarith [hu.2]
      have hpow_le : ∀ v : ℝ, s / 2 < v → v < 2 * s → ‖(v : ℂ) ^ z‖ ≤ C0 := by
        intro v hv1 hv2
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        by_cases hre : 0 ≤ z.re
        · exact le_trans (Real.rpow_le_rpow (by linarith) (le_of_lt hv2) hre) (le_max_right _ _)
        · exact le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_lt hv1) (le_of_not_ge hre)) (le_max_left _ _)
      have h1 : ‖((δ ^ 2 - 2 * u : ℝ) : ℂ) * (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z)‖ ≤
          2 * δ ^ 2 * C0 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by dsimp only [R] at hu; linarith [hu.2])]
        have hadd : ‖((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z‖ ≤ 2 * C0 := by
          linarith [norm_add_le (((s - u / 2 : ℝ) : ℂ) ^ z) (((s + u / 2 : ℝ) : ℂ) ^ z),
            hpow_le (s - u / 2) hsu1_lo hsu1_hi, hpow_le (s + u / 2) hsu2_lo hsu2_hi]
        have hle : δ ^ 2 - 2 * u ≤ δ ^ 2 := by linarith [hu.1]
        have := mul_le_mul hle hadd (norm_nonneg _) (by positivity)
        linarith
      have h2 : ‖((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z‖ = 2 * δ ^ 2 * s ^ z.re := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
          Complex.norm_cpow_eq_rpow_re_of_pos hs]
      calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 2 * δ ^ 2 * C0 + 2 * δ ^ 2 * s ^ z.re := by linarith
    have := mul_le_mul_of_nonneg_left hrem_le (Real.rpow_nonneg (le_of_lt hu.1) z.re)
    linarith
  have hcpow : (∫ u in (0 : ℝ)..R, (u : ℂ) ^ z) = (R : ℂ) ^ (z + 1) / (z + 1) := by
    rw [integral_cpow (Or.inl hz)]
    have hz1 : z + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow hz1, sub_zero]
  have hsplit_int :
      (∫ u in (0 : ℝ)..R, (u : ℂ) ^ z * ((δ ^ 2 - 2 * u : ℝ) : ℂ) *
        (((s - u / 2 : ℝ) : ℂ) ^ z + ((s + u / 2 : ℝ) : ℂ) ^ z)) =
      (((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z) * ((R : ℂ) ^ (z + 1) / (z + 1)) +
      ∫ u in (0 : ℝ)..R, (u : ℂ) ^ z * originRem s δ u z := by
    rw [← hcpow, mul_comm (((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z),
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hint_main hint_rem]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold originRem originCoeff; ring
  rw [hsplit_int]; ring

/-- Unconditional Zeta-Pole Theorem at `C_0 = {(0, 0)}` (closing `A7-ZETA-BRIDGE` at `C_0`):
for every `s > 0` and every `0 < δ` with `δ^2 < 2 s`:
1. `zetaOriginCont s δ` agrees with the literal Definition 2.1 zeta integral `zetaBall` on `{-1 < z.re}` (hence on `{0 < z.re}`);
2. `zetaOriginCont s δ` is holomorphic on `{z : ℂ | -1 < z.re}` (no poles to the right of `-1`);
3. `zetaOriginCont s δ` is meromorphic at `z = -1` with exact order `-1` (a simple pole: `λ_0 = 1, m_0 = 1`);
4. Its residue at `z = -1` is the exact positive constant `2 π^2 δ^2 / s > 0`. -/
theorem zeta_origin_exact_simple_pole {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ^ 2 < 2 * s) :
    (∀ z : ℂ, 0 < z.re → zetaOriginCont s δ z = zetaBall s ((0, 0), (0, 0)) δ z) ∧
    DifferentiableOn ℂ (zetaOriginCont s δ) {z : ℂ | -1 < z.re} ∧
    MeromorphicAt (zetaOriginCont s δ) (-1) ∧
    meromorphicOrderAt (zetaOriginCont s δ) (-1) = (-1 : ℤ) ∧
    Tendsto (fun z => (z + 1) * zetaOriginCont s δ z) (𝓝[≠] (-1))
      (𝓝 (((2 * Real.pi ^ 2 * δ ^ 2 / s : ℝ) : ℂ))) := by
  have hHol := originHol_differentiableOn hs hδ hδs
  set R : ℝ := δ ^ 2 / 2
  have hR : 0 < R := by positivity
  let P : ℂ → ℂ := fun z =>
    ((Real.pi ^ 2 : ℝ) : ℂ) * (((2 * δ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ z * (R : ℂ) ^ (z + 1))
  have hP_diff : Differentiable ℂ P := by
    intro z
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (s : ℂ) ^ w) z :=
      ((hasDerivAt_id z).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)))).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (R : ℂ) ^ (w + 1)) z :=
      (((hasDerivAt_id z).add_const 1).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hR)))).differentiableAt
    exact (((h1.const_mul _).mul h2).const_mul _)
  have hP_val : P (-1) = (((2 * Real.pi ^ 2 * δ ^ 2 / s : ℝ) : ℂ)) := by
    dsimp only [P]
    have hzero : (-1 : ℂ) + 1 = 0 := by ring
    rw [hzero, Complex.cpow_zero, mul_one, Complex.cpow_neg_one]
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
    push_cast
    field_simp
  have hZ_eq : ∀ z : ℂ, zetaOriginCont s δ z = P z / (z + 1) + originHol s δ z := by
    intro z; unfold zetaOriginCont; dsimp only [P, R]; ring
  let g : ℂ → ℂ := fun z => P z + (z + 1) * originHol s δ z
  have hg_an : AnalyticAt ℂ g (-1) := by
    have hopen : IsOpen {z : ℂ | -2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (-1 : ℂ) ∈ {z : ℂ | -2 < z.re} := by simp
    have hHol_an : AnalyticAt ℂ (originHol s δ) (-1) := hHol.analyticAt (hopen.mem_nhds hmem)
    have hP_an : AnalyticAt ℂ P (-1) := (hP_diff.differentiableOn).analyticAt Filter.univ_mem
    have hlin_an : AnalyticAt ℂ (fun z : ℂ => z + 1) (-1) := analyticAt_id.add analyticAt_const
    exact hP_an.add (hlin_an.mul hHol_an)
  have hg_val : g (-1) = (((2 * Real.pi ^ 2 * δ ^ 2 / s : ℝ) : ℂ)) := by
    dsimp only [g]; rw [hP_val]; ring
  have hg_ne : g (-1) ≠ 0 := by rw [hg_val]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hfactor : zetaOriginCont s δ =ᶠ[𝓝[≠] (-1)] fun z => (z - (-1)) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ -1 := hz
    have hz1 : z + 1 ≠ 0 := by intro h; apply hzne; linear_combination h
    rw [hZ_eq z]
    dsimp only [g]
    have hsub : z - (-1 : ℂ) = z + 1 := by ring
    rw [hsub, zpow_neg_one, smul_eq_mul]
    field_simp
  have hmero : MeromorphicAt (zetaOriginCont s δ) (-1) := by
    have ha : MeromorphicAt (fun z : ℂ => (z - (-1 : ℂ)) ^ (-1 : ℤ)) (-1) :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)
    have hb : MeromorphicAt g (-1) := hg_an.meromorphicAt
    exact (ha.mul hb).congr (by filter_upwards [hfactor] with z hz; simpa [smul_eq_mul] using hz.symm)
  refine ⟨fun z hz => zetaOriginCont_eq_zetaBall hs hδ hδs (by linarith), ?_, hmero, ?_, ?_⟩
  · intro z hz
    have hz1 : z + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp only [mem_ofPred_eq] at hz; simp at this; linarith
    have h1 : DifferentiableAt ℂ (fun w => P w / (w + 1)) z :=
      (hP_diff z).div (differentiableAt_id.add_const 1) hz1
    have h2 : DifferentiableAt ℂ (originHol s δ) z :=
      (hHol z (by simp only [mem_ofPred_eq] at hz ⊢; linarith)).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp only [mem_ofPred_eq] at hz ⊢; linarith))
    have hfun : zetaOriginCont s δ = fun w => P w / (w + 1) + originHol s δ w := funext hZ_eq
    rw [hfun]
    exact (h1.add h2).differentiableWithinAt
  · exact (meromorphicOrderAt_eq_int_iff hmero).mpr ⟨g, hg_an, hg_ne, hfactor⟩
  · have hlim : Tendsto g (𝓝[≠] (-1)) (𝓝 (g (-1))) :=
      hg_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hg_val] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzne : z ≠ -1 := hz
    have hz1 : z + 1 ≠ 0 := by intro h; apply hzne; linear_combination h
    rw [hZ_eq z]; dsimp only [g]; field_simp

/-! ## Section 6: Unconditional Meromorphic Continuation & Exact Zeta Pole at Every `w* ∈ C_1` -/

/-- Left-quaternion orthogonal linear map `U(v) : ℝ × (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)`
sending `(1, 0, 0, 0) ↦ ((v₁, v₂), (v₃, v₄))`. Whenever `‖v‖² = 1`, `U(v)` is an exact
orthogonal linear isometry (`U(v)ᵀ U(v) = I₄`, `|det U(v)| = 1`). -/
def quatRot4Lin (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × (ℝ × ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun p :=
    let t := p.1; let y1 := p.2.1; let y2 := p.2.2.1; let y3 := p.2.2.2
    let v1 := v.1.1; let v2 := v.1.2; let v3 := v.2.1; let v4 := v.2.2
    ((v1 * t - v2 * y1 - v3 * y2 - v4 * y3, v2 * t + v1 * y1 - v4 * y2 + v3 * y3),
     (v3 * t + v4 * y1 + v1 * y2 - v2 * y3, v4 * t - v3 * y1 + v2 * y2 + v1 * y3))
  map_add' a b := by
    rcases a with ⟨ta, ya1, ya2, ya3⟩; rcases b with ⟨tb, yb1, yb2, yb3⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r a := by
    rcases a with ⟨ta, ya1, ya2, ya3⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Transpose of `quatRot4Lin v`. -/
def quatRot4InvLin (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] (ℝ × (ℝ × ℝ × ℝ)) where
  toFun w :=
    let w1 := w.1.1; let w2 := w.1.2; let w3 := w.2.1; let w4 := w.2.2
    let v1 := v.1.1; let v2 := v.1.2; let v3 := v.2.1; let v4 := v.2.2
    (v1 * w1 + v2 * w2 + v3 * w3 + v4 * w4,
     (-v2 * w1 + v1 * w2 + v4 * w3 - v3 * w4,
      -v3 * w1 - v4 * w2 + v1 * w3 + v2 * w4,
      -v4 * w1 + v3 * w2 - v2 * w3 + v1 * w4))
  map_add' a b := by
    rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩; rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' r a := by
    rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

lemma quatRot4_left_inv {v : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (p : ℝ × (ℝ × ℝ × ℝ)) :
    quatRot4InvLin v (quatRot4Lin v p) = p := by
  rcases v with ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩; rcases p with ⟨t, y1, y2, y3⟩
  dsimp only at hv
  simp only [quatRot4Lin, quatRot4InvLin, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext (by linear_combination t * hv)
    (Prod.ext (by linear_combination y1 * hv)
      (Prod.ext (by linear_combination y2 * hv) (by linear_combination y3 * hv)))

lemma quatRot4_right_inv {v : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (w : (ℝ × ℝ) × (ℝ × ℝ)) :
    quatRot4Lin v (quatRot4InvLin v w) = w := by
  rcases v with ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩; rcases w with ⟨⟨w1, w2⟩, ⟨w3, w4⟩⟩
  dsimp only at hv
  simp only [quatRot4Lin, quatRot4InvLin, LinearMap.coe_mk, AddHom.coe_mk]
  refine Prod.ext (Prod.ext (by linear_combination w1 * hv) (by linear_combination w2 * hv))
    (Prod.ext (by linear_combination w3 * hv) (by linear_combination w4 * hv))

lemma quatRot4_norm_sq {v : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) (p : ℝ × (ℝ × ℝ × ℝ)) :
    let w := quatRot4Lin v p
    w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 =
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 := by
  rcases v with ⟨⟨v1, v2⟩, ⟨v3, v4⟩⟩; rcases p with ⟨t, y1, y2, y3⟩
  dsimp only [quatRot4Lin, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (v1 * t - v2 * y1 - v3 * y2 - v4 * y3) ^ 2 + (v2 * t + v1 * y1 - v4 * y2 + v3 * y3) ^ 2 +
        (v3 * t + v4 * y1 + v1 * y2 - v2 * y3) ^ 2 + (v4 * t - v3 * y1 + v2 * y2 + v1 * y3) ^ 2
        = (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + v4 ^ 2) * (t ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by ring
    _ = 1 * (t ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) := by rw [hv]
    _ = t ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 := one_mul _

/-- Coordinate reassociation `((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ × ℝ))`, measure-preserving. -/
noncomputable def reassoc4Equiv : (ℝ × (ℝ × ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (LinearEquiv.ofLinearMap
    { toFun := fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
      map_add' := fun a b => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rfl
      map_smul' := fun r a => by rcases a with ⟨_,_,_,_⟩; rfl }
    { toFun := fun w => (w.1.1, (w.1.2, w.2.1, w.2.2))
      map_add' := fun a b => by rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rcases b with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
      map_smul' := fun r a => by rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl }
    (LinearMap.ext fun w => by rcases w with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl)
    (LinearMap.ext fun p => by rcases p with ⟨_,_,_,_⟩; rfl)).toContinuousLinearEquiv

lemma measurePreserving_reassoc4 : MeasurePreserving reassoc4Equiv volume volume := by
  have h1 := (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ × ℝ)).symm
  have heq : (reassoc4Equiv : (ℝ × (ℝ × ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) =
      MeasurableEquiv.prodAssoc.symm := rfl
  rw [heq]; exact h1

/-- Continuous linear equivalence `quatRot4Equiv v hv` and its measure-preservation! -/
noncomputable def quatRot4Equiv {v : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) :
    (ℝ × (ℝ × ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (LinearEquiv.ofLinearMap (quatRot4Lin v) (quatRot4InvLin v)
    (LinearMap.ext (quatRot4_right_inv hv))
    (LinearMap.ext (quatRot4_left_inv hv))).toContinuousLinearEquiv

lemma measurePreserving_quatRot4 {v : (ℝ × ℝ) × (ℝ × ℝ)}
    (hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1) :
    MeasurePreserving (quatRot4Equiv hv) volume volume := by
  -- Factor quatRot4Equiv hv = (endomorphism on (ℝ×ℝ)×(ℝ×ℝ)) ∘ reassoc4Equiv
  let E : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    reassoc4Equiv.symm.trans (quatRot4Equiv hv)
  have hcomp_eq : (quatRot4Equiv hv : (ℝ × (ℝ × ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) =
      (E : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) ∘ reassoc4Equiv := by
    ext p <;> simp [E]
  -- Compute det(E.symm) = 1 via Matrix.det_fin_four / Uᵀ * U = 1 on Fin 4 → ℝ!
  let coord : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun w => ![w.1.1, w.1.2, w.2.1, w.2.2]
      invFun := fun x => ((x 0, x 1), (x 2, x 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl
      map_add' := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by funext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by funext i; fin_cases i <;> rfl }
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![v.1.1, -v.1.2, -v.2.1, -v.2.2],
      ![v.1.2,  v.1.1, -v.2.2,  v.2.1],
      ![v.2.1,  v.2.2,  v.1.1, -v.1.2],
      ![v.2.2, -v.2.1,  v.1.2,  v.1.1]]
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_four]; simp only [Matrix.transpose_apply]; simp [U]) <;>
      (first | (ring; done) | (rw [← hv]; ring))
  have hU_det_sq : U.det ^ 2 = 1 := by
    calc U.det ^ 2 = Uᵀ.det * U.det := by rw [sq, Matrix.det_transpose]
      _ = (Uᵀ * U).det := (Matrix.det_mul Uᵀ U).symm
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by rw [hU_orth]
      _ = 1 := Matrix.det_one
  have hconj : (coord : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ₗ
      (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))) ∘ₗ
      (coord.symm : (Fin 4 → ℝ) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))) = Matrix.toLin' Uᵀ := by
    apply LinearMap.ext; intro x; funext i
    have hEs : ∀ w, E.symm w = reassoc4Equiv (quatRot4InvLin v w) := fun _ => rfl
    have hre : ∀ p : ℝ × (ℝ × ℝ × ℝ), reassoc4Equiv p = ((p.1, p.2.1), (p.2.2.1, p.2.2.2)) := fun _ => rfl
    change coord (E.symm (coord.symm x)) i = (Uᵀ.mulVec x) i
    rw [hEs, hre]
    fin_cases i <;>
      (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; simp only [Matrix.transpose_apply];
       simp [coord, quatRot4InvLin, U]; try ring)
  have hdet_sq : (LinearMap.det (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)))) ^ 2 = 1 := by
    rw [← LinearMap.det_conj (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))) coord,
      hconj, LinearMap.det_toLin', Matrix.det_transpose]
    exact hU_det_sq
  have habs_det : |LinearMap.det (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)))| = 1 := by
    have h1 : |LinearMap.det (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)))| ^ 2 = 1 := by
      rw [sq_abs]; exact hdet_sq
    nlinarith [abs_nonneg (LinearMap.det (E.symm : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))))]
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hmpE : MeasurePreserving E volume volume := by
    refine ⟨E.continuous.measurable, ?_⟩
    ext s0 hs0
    rw [Measure.map_apply E.continuous.measurable hs0,
      Measure.addHaar_preimage_continuousLinearEquiv, habs_det]
    simp
  rw [show (quatRot4Equiv hv : _ → _) = E ∘ reassoc4Equiv from hcomp_eq]
  exact hmpE.comp measurePreserving_reassoc4

/-- Any subset `A ⊆ ℝ` with diameter at most `L` has Lebesgue measure at most `ENNReal.ofReal L`. -/
lemma volume_of_diam_le {A : Set ℝ} {L : ℝ}
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, x - y ≤ L) :
    volume A ≤ ENNReal.ofReal L := by
  by_cases hne : A.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hbdd : BddBelow A := ⟨x0 - L, fun y hy => by linarith [hdiam x0 hx0 y hy]⟩
    have hsub : A ⊆ Icc (sInf A) (sInf A + L) := by
      intro x hx
      refine ⟨csInf_le hbdd hx, ?_⟩
      have hlb : x - L ∈ lowerBounds A := fun y hy => by linarith [hdiam x hx y hy]
      have hle : x - L ≤ sInf A := le_csInf ⟨x0, hx0⟩ hlb
      linarith
    calc volume A ≤ volume (Icc (sInf A) (sInf A + L)) := measure_mono hsub
      _ = ENNReal.ofReal (sInf A + L - sInf A) := Real.volume_Icc
      _ = ENNReal.ofReal L := by ring_nf
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact bot_le

/-- Negation on `ℝ` preserves Lebesgue measure. -/
lemma measurePreserving_neg_real : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := by
  refine ⟨measurable_neg, ?_⟩
  ext s0 hs0
  rw [Measure.map_apply measurable_neg hs0]
  have h1 := Measure.addHaar_preimage_continuousLinearEquiv volume
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) s0
  have hsymm : ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun x => by simp
  have hdet : LinearMap.det ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).symm : ℝ →ₗ[ℝ] ℝ) = -1 := by
    rw [hsymm, LinearMap.det_smul, LinearMap.det_id]; simp
  rw [hdet] at h1
  have hpre : (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) ⁻¹' s0 = Neg.neg ⁻¹' s0 := rfl
  rw [hpre] at h1; simpa using h1

/-- Power integrability of `|u|^p` on `Icc (-η) η` for any `p > -1` and `η > 0`. -/
lemma integrableOn_abs_rpow_Icc {η p : ℝ} (hη : 0 < η) (hp : -1 < p) :
    IntegrableOn (fun u : ℝ => |u| ^ p) (Icc (-η) η) volume := by
  have hint_pos : IntegrableOn (fun u : ℝ => |u| ^ p) (Ioc 0 η) volume := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hη)).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
    exact h1.congr_fun (fun u hu => by dsimp only; rw [abs_of_pos hu.1]) measurableSet_Ioc
  have hint_neg : IntegrableOn (fun u : ℝ => |u| ^ p) (Ico (-η) 0) volume := by
    rw [← integrable_indicator_iff measurableSet_Ico]
    have h1 : Integrable (fun u : ℝ => (Ioc 0 η).indicator (fun x : ℝ => |x| ^ p) (-u)) volume :=
      (measurePreserving_neg_real.integrable_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr ((integrable_indicator_iff measurableSet_Ioc).mpr hint_pos)
    refine h1.congr (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : u ∈ Ico (-η) 0
    · have hneg : -u ∈ Ioc 0 η := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [indicator_of_mem hu, indicator_of_mem hneg, abs_neg]
    · have hneg : -u ∉ Ioc 0 η := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [indicator_of_notMem hu, indicator_of_notMem hneg]
  have h1 : IntegrableOn (fun u : ℝ => |u| ^ p) (Ico (-η) 0 ∪ Ioc 0 η) volume := hint_neg.union hint_pos
  have hae : (Icc (-η) η : Set ℝ) =ᵐ[volume] (Ico (-η) 0 ∪ Ioc 0 η : Set ℝ) := by
    have hdiff : Icc (-η) η \ (Ico (-η) 0 ∪ Ioc 0 η) ⊆ ({0} : Set ℝ) := by
      intro u hu
      have h1 := hu.1; have h2 := hu.2
      simp only [mem_singleton_iff]
      by_contra h0
      rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact h2 (Or.inl ⟨h1.1, hlt⟩)
      · exact h2 (Or.inr ⟨hgt, h1.2⟩)
    have hsub : Ico (-η) 0 ∪ Ioc 0 η ⊆ Icc (-η) η := by
      intro u hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    refine ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton 0), ?_⟩
    exact measure_mono_null (fun u hu => (hu.2 (hsub hu.1)).elim) measure_empty
  exact h1.congr_set_ae hae

/-- 1D universal meromorphic continuation and exact simple pole at `z = -1/2` for any bounded
measurable pushforward density `Φ` that is positive and Lipschitz at `0`. -/
lemma zeta_1d_lipschitz_density_pole_half
    {M η C₀ L : ℝ} (hη : 0 < η) (hηM : η ≤ M) (hL : 0 ≤ L)
    {Φ : ℝ → ℝ}
    (hΦ_meas : Measurable Φ)
    (hΦ_bd : ∀ u, |Φ u| ≤ C₀)
    (hΦ_lip : ∀ u ∈ Icc (-η) η, |Φ u - Φ 0| ≤ L * |u|) :
    ∃ N : ℂ → ℂ,
      DifferentiableOn ℂ N {z : ℂ | -1 < z.re} ∧
      N (-(1 / 2 : ℂ)) = ((2 * Φ 0 : ℝ) : ℂ) ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re →
        (∫ u in Icc (-M) M, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) =
          N z / (2 * z + 1)) := by
  let S_in : Set ℝ := Icc (-η) η
  let S_out : Set ℝ := Icc (-M) (-η) ∪ Icc η M
  let I_rem (z : ℂ) : ℂ := ∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ)
  let I_outer (z : ℂ) : ℂ := ∫ u in S_out, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)
  let N (z : ℂ) : ℂ :=
    ((2 * Φ 0 : ℝ) : ℂ) * ((η : ℝ) : ℂ) ^ (2 * z + 1) + (2 * z + 1) * (I_rem z + I_outer z)
  have hS_in_meas : MeasurableSet S_in := measurableSet_Icc
  have hS_out_meas : MeasurableSet S_out := measurableSet_Icc.union measurableSet_Icc
  have hlog_bd : ∀ {r α : ℝ}, 0 < r → 0 < α → |Real.log r| ≤ (r ^ (-α) + r ^ α) / α := by
    intro r α hr hα
    by_cases hr1 : 1 ≤ r
    · rw [abs_of_nonneg (Real.log_nonneg hr1)]
      have h1 : α * Real.log r = Real.log (r ^ α) := (Real.log_rpow hr α).symm
      have h2 : Real.log (r ^ α) ≤ r ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr α)
      have h3 : 0 ≤ r ^ (-α) := Real.rpow_nonneg (le_of_lt hr) _
      rw [le_div_iff₀ hα]; nlinarith
    · push Not at hr1
      rw [abs_of_neg (Real.log_neg hr hr1)]
      have h1 : α * (-Real.log r) = Real.log (r ^ (-α)) := by rw [Real.log_rpow hr (-α)]; ring
      have h2 : Real.log (r ^ (-α)) ≤ r ^ (-α) - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (-α))
      have h3 : 0 ≤ r ^ α := Real.rpow_nonneg (le_of_lt hr) _
      rw [le_div_iff₀ hα]; nlinarith
  -- Step 1: Holomorphicity of I_rem on {Re(z) > -1}
  have hI_rem_holo : DifferentiableOn ℂ I_rem {z : ℂ | -1 < z.re} := by
    intro z0 hz0
    change -1 < z0.re at hz0
    set ε : ℝ := (z0.re + 1) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    set σ₀ : ℝ := z0.re - ε
    set σ₁ : ℝ := z0.re + ε
    have hσ₀ : -1 < σ₀ := by dsimp only [σ₀, ε]; linarith
    set α : ℝ := (σ₀ + 1) / 2
    have hα : 0 < α := by dsimp only [α]; linarith
    let F (z : ℂ) (u : ℝ) : ℂ := ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ)
    let F' (z : ℂ) (u : ℝ) : ℂ :=
      2 * (Real.log |u| : ℂ) * ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ)
    let B (u : ℝ) : ℝ :=
      (2 * L / α) * (|u| ^ (2 * σ₀ + 1 - α) + |u| ^ (2 * σ₀ + 1 + α) +
        |u| ^ (2 * σ₁ + 1 - α) + |u| ^ (2 * σ₁ + 1 + α))
    have hB_int : Integrable B (volume.restrict S_in) := by
      have hp1 : -1 < 2 * σ₀ + 1 - α := by dsimp only [α]; linarith
      have hp2 : -1 < 2 * σ₀ + 1 + α := by linarith
      have hp3 : -1 < 2 * σ₁ + 1 - α := by dsimp only [σ₀, σ₁, α]; linarith
      have hp4 : -1 < 2 * σ₁ + 1 + α := by dsimp only [σ₀, σ₁, α]; linarith
      exact (((integrableOn_abs_rpow_Icc hη hp1).add (integrableOn_abs_rpow_Icc hη hp2)).add
        (integrableOn_abs_rpow_Icc hη hp3)).add (integrableOn_abs_rpow_Icc hη hp4) |>.const_mul _
    have hF_meas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict S_in) := fun z =>
      (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _).mul
        (Complex.continuous_ofReal.measurable.comp (hΦ_meas.sub measurable_const))).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z0) (volume.restrict S_in) :=
      ((((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp continuous_abs.measurable))).mul
        ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _)).mul
        (Complex.continuous_ofReal.measurable.comp (hΦ_meas.sub measurable_const)))).aestronglyMeasurable
    have hF_int0 : Integrable (F z0) (volume.restrict S_in) := by
      have hdom : Integrable (fun u : ℝ => L * |u| ^ (2 * z0.re + 1)) (volume.restrict S_in) :=
        (integrableOn_abs_rpow_Icc hη (by linarith)).const_mul L
      refine hdom.mono' (hF_meas z0) ?_
      filter_upwards [ae_restrict_mem hS_in_meas,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hu0
      have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre : (2 * z0).re = 2 * z0.re := by simp
      rw [hre]
      calc |u| ^ (2 * z0.re) * |Φ u - Φ 0|
          ≤ |u| ^ (2 * z0.re) * (L * |u|) := mul_le_mul_of_nonneg_left (hΦ_lip u hu) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = L * (|u| ^ (2 * z0.re) * |u| ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = L * |u| ^ (2 * z0.re + 1) := by rw [← Real.rpow_add habs_pos]
    have hbound : ∀ᵐ u ∂(volume.restrict S_in), ∀ z ∈ Metric.ball z0 ε, ‖F' z u‖ ≤ B u := by
      filter_upwards [ae_restrict_mem hS_in_meas,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hu0 z hz
      have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
      have hz_re : σ₀ ≤ z.re ∧ z.re ≤ σ₁ := by
        have h1 : |z.re - z0.re| ≤ ‖z - z0‖ := by
          simpa using Complex.abs_re_le_norm (z - z0)
        have h2 : ‖z - z0‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        constructor <;> dsimp only [σ₀, σ₁] <;> linarith [abs_le.mp (le_trans h1 (le_of_lt h2))]
      dsimp only [F', B]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre : (2 * z).re = 2 * z.re := by simp
      rw [hre]
      have hpow_le : |u| ^ (2 * z.re + 1) ≤ |u| ^ (2 * σ₀ + 1) + |u| ^ (2 * σ₁ + 1) := by
        by_cases hu1 : |u| ≤ 1
        · exact le_trans (Real.rpow_le_rpow_of_exponent_ge habs_pos hu1 (by linarith))
            (le_add_of_nonneg_right (Real.rpow_nonneg (le_of_lt habs_pos) _))
        · push Not at hu1
          exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) (by linarith))
            (le_add_of_nonneg_left (Real.rpow_nonneg (le_of_lt habs_pos) _))
      have hlog := hlog_bd habs_pos hα
      have hstep1 : 2 * |Real.log (|u|)| * |u| ^ (2 * z.re) * |Φ u - Φ 0| ≤
          2 * L * |Real.log (|u|)| * |u| ^ (2 * z.re + 1) := by
        have hlip := hΦ_lip u hu
        have hpow : |u| ^ (2 * z.re) * |u| = |u| ^ (2 * z.re + 1) :=
          (Real.rpow_add_one (ne_of_gt habs_pos) (2 * z.re)).symm
        calc 2 * |Real.log (|u|)| * |u| ^ (2 * z.re) * |Φ u - Φ 0|
            ≤ 2 * |Real.log (|u|)| * |u| ^ (2 * z.re) * (L * |u|) := by
              gcongr
          _ = 2 * L * |Real.log (|u|)| * (|u| ^ (2 * z.re) * |u|) := by ring
          _ = 2 * L * |Real.log (|u|)| * |u| ^ (2 * z.re + 1) := by rw [hpow]
      have hstep2 : 2 * L * |Real.log (|u|)| * |u| ^ (2 * z.re + 1) ≤
          (2 * L / α) * ((|u| ^ (-α) + |u| ^ α) * (|u| ^ (2 * σ₀ + 1) + |u| ^ (2 * σ₁ + 1))) := by
        have hmul : |Real.log (|u|)| * |u| ^ (2 * z.re + 1) ≤
            ((|u| ^ (-α) + |u| ^ α) / α) * (|u| ^ (2 * σ₀ + 1) + |u| ^ (2 * σ₁ + 1)) :=
          mul_le_mul hlog hpow_le (Real.rpow_nonneg (le_of_lt habs_pos) _) (by positivity)
        calc 2 * L * |Real.log (|u|)| * |u| ^ (2 * z.re + 1)
            = (2 * L) * (|Real.log (|u|)| * |u| ^ (2 * z.re + 1)) := by ring
          _ ≤ (2 * L) * (((|u| ^ (-α) + |u| ^ α) / α) * (|u| ^ (2 * σ₀ + 1) + |u| ^ (2 * σ₁ + 1))) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (2 * L / α) * ((|u| ^ (-α) + |u| ^ α) * (|u| ^ (2 * σ₀ + 1) + |u| ^ (2 * σ₁ + 1))) := by ring
      refine le_trans (le_trans hstep1 hstep2) (le_of_eq ?_)
      congr 1
      have ha1 : |u| ^ (-α) * |u| ^ (2 * σ₀ + 1) = |u| ^ (2 * σ₀ + 1 - α) := by
        rw [← Real.rpow_add habs_pos]; ring_nf
      have ha2 : |u| ^ α * |u| ^ (2 * σ₀ + 1) = |u| ^ (2 * σ₀ + 1 + α) := by
        rw [← Real.rpow_add habs_pos]; ring_nf
      have ha3 : |u| ^ (-α) * |u| ^ (2 * σ₁ + 1) = |u| ^ (2 * σ₁ + 1 - α) := by
        rw [← Real.rpow_add habs_pos]; ring_nf
      have ha4 : |u| ^ α * |u| ^ (2 * σ₁ + 1) = |u| ^ (2 * σ₁ + 1 + α) := by
        rw [← Real.rpow_add habs_pos]; ring_nf
      linear_combination ha1 + ha2 + ha3 + ha4
    have hdiff : ∀ᵐ u ∂(volume.restrict S_in), ∀ z ∈ Metric.ball z0 ε,
        HasDerivAt (fun w => F w u) (F' z u) z := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu0 z _
      have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
      have hne : ((|u| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt habs_pos)
      have h1 : HasDerivAt (fun w : ℂ => ((|u| : ℝ) : ℂ) ^ (2 * w))
          (((|u| : ℝ) : ℂ) ^ (2 * z) * Complex.log ((|u| : ℝ) : ℂ) * 2) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id z).const_mul (2 : ℂ)).const_cpow (Or.inl hne)
      have h2 := h1.mul_const ((Φ u - Φ 0 : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log (le_of_lt habs_pos)]
      ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z0 hε)
      (Filter.Eventually.of_forall hF_meas) hF_int0 hF'_meas hbound hB_int hdiff).2
    exact hd.differentiableAt.differentiableWithinAt
  -- Step 2: Holomorphicity of I_outer on all of ℂ
  have hI_outer_holo : Differentiable ℂ I_outer := by
    intro z0
    let F (z : ℂ) (u : ℝ) : ℂ := ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)
    let F' (z : ℂ) (u : ℝ) : ℂ := 2 * (Real.log |u| : ℂ) * ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)
    let C_log : ℝ := max (|Real.log η|) (|Real.log M|)
    let C_pow : ℝ := max (η ^ (2 * (z0.re - 1))) (M ^ (2 * (z0.re - 1))) +
      max (η ^ (2 * (z0.re + 1))) (M ^ (2 * (z0.re + 1)))
    let C_bd : ℝ := 2 * C_log * C_pow * C₀
    have hvol_out : volume S_out < ⊤ := by
      have hsub : S_out ⊆ Icc (-M) M := by
        intro u hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hF_meas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict S_out) := fun z =>
      (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _).mul
        (Complex.continuous_ofReal.measurable.comp hΦ_meas)).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' z0) (volume.restrict S_out) :=
      ((((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp continuous_abs.measurable))).mul
        ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _)).mul
        (Complex.continuous_ofReal.measurable.comp hΦ_meas))).aestronglyMeasurable
    have habs_range : ∀ u ∈ S_out, η ≤ |u| ∧ |u| ≤ M := by
      intro u hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
    have hF_int0 : Integrable (F z0) (volume.restrict S_out) := by
      have : IsFiniteMeasure (volume.restrict S_out) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_out⟩
      have hconst : Integrable (fun _ : ℝ => C_pow * C₀) (volume.restrict S_out) :=
        integrable_const (C_pow * C₀)
      refine hconst.mono' (hF_meas z0) ?_
      filter_upwards [ae_restrict_mem hS_out_meas] with u hu
      obtain ⟨hηu, huM⟩ := habs_range u hu
      have habs_pos : 0 < |u| := lt_of_lt_of_le hη hηu
      dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre : (2 * z0).re = 2 * z0.re := by simp
      rw [hre]
      have hpow : |u| ^ (2 * z0.re) ≤ C_pow := by
        have h1 : |u| ^ (2 * z0.re) ≤ |u| ^ (2 * (z0.re - 1)) + |u| ^ (2 * (z0.re + 1)) := by
          by_cases hu1 : |u| ≤ 1
          · exact le_trans (Real.rpow_le_rpow_of_exponent_ge habs_pos hu1 (by linarith))
              (le_add_of_nonneg_right (Real.rpow_nonneg (le_of_lt habs_pos) _))
          · push Not at hu1
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) (by linarith))
              (le_add_of_nonneg_left (Real.rpow_nonneg (le_of_lt habs_pos) _))
        have h2 : |u| ^ (2 * (z0.re - 1)) ≤ max (η ^ (2 * (z0.re - 1))) (M ^ (2 * (z0.re - 1))) := by
          by_cases hs : 0 ≤ 2 * (z0.re - 1)
          · exact le_trans (Real.rpow_le_rpow (le_of_lt habs_pos) huM hs) (le_max_right _ _)
          · push Not at hs
            exact le_trans (Real.rpow_le_rpow_of_nonpos hη hηu (le_of_lt hs)) (le_max_left _ _)
        have h3 : |u| ^ (2 * (z0.re + 1)) ≤ max (η ^ (2 * (z0.re + 1))) (M ^ (2 * (z0.re + 1))) := by
          by_cases hs : 0 ≤ 2 * (z0.re + 1)
          · exact le_trans (Real.rpow_le_rpow (le_of_lt habs_pos) huM hs) (le_max_right _ _)
          · push Not at hs
            exact le_trans (Real.rpow_le_rpow_of_nonpos hη hηu (le_of_lt hs)) (le_max_left _ _)
        dsimp only [C_pow]; linarith
      exact mul_le_mul hpow (hΦ_bd u) (abs_nonneg _) (by
        have : 0 ≤ η ^ (2 * (z0.re - 1)) := Real.rpow_nonneg (le_of_lt hη) _
        have : 0 ≤ η ^ (2 * (z0.re + 1)) := Real.rpow_nonneg (le_of_lt hη) _
        dsimp only [C_pow]; linarith [le_max_left (η ^ (2 * (z0.re - 1))) (M ^ (2 * (z0.re - 1))),
          le_max_left (η ^ (2 * (z0.re + 1))) (M ^ (2 * (z0.re + 1)))])
    have hB_int : Integrable (fun _ : ℝ => C_bd) (volume.restrict S_out) := by
      have : IsFiniteMeasure (volume.restrict S_out) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_out⟩
      exact integrable_const C_bd
    have hbound : ∀ᵐ u ∂(volume.restrict S_out), ∀ z ∈ Metric.ball z0 1, ‖F' z u‖ ≤ C_bd := by
      filter_upwards [ae_restrict_mem hS_out_meas] with u hu z hz
      obtain ⟨hηu, huM⟩ := habs_range u hu
      have habs_pos : 0 < |u| := lt_of_lt_of_le hη hηu
      have hz_re : z0.re - 1 ≤ z.re ∧ z.re ≤ z0.re + 1 := by
        have h1 : |z.re - z0.re| ≤ ‖z - z0‖ := by simpa using Complex.abs_re_le_norm (z - z0)
        have h2 : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        constructor <;> linarith [abs_le.mp (le_trans h1 (le_of_lt h2))]
      dsimp only [F', C_bd]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre : (2 * z).re = 2 * z.re := by simp
      rw [hre]
      have hlog : |Real.log (|u|)| ≤ C_log := by
        have h1 : Real.log η ≤ Real.log (|u|) := Real.log_le_log hη hηu
        have h2 : Real.log (|u|) ≤ Real.log M := Real.log_le_log habs_pos huM
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log η), le_max_left (|Real.log η|) (|Real.log M|)]
        · linarith [le_abs_self (Real.log M), le_max_right (|Real.log η|) (|Real.log M|)]
      have hpow : |u| ^ (2 * z.re) ≤ C_pow := by
        have h1 : |u| ^ (2 * z.re) ≤ |u| ^ (2 * (z0.re - 1)) + |u| ^ (2 * (z0.re + 1)) := by
          by_cases hu1 : |u| ≤ 1
          · exact le_trans (Real.rpow_le_rpow_of_exponent_ge habs_pos hu1 (by linarith))
              (le_add_of_nonneg_right (Real.rpow_nonneg (le_of_lt habs_pos) _))
          · push Not at hu1
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu1) (by linarith))
              (le_add_of_nonneg_left (Real.rpow_nonneg (le_of_lt habs_pos) _))
        have h2 : |u| ^ (2 * (z0.re - 1)) ≤ max (η ^ (2 * (z0.re - 1))) (M ^ (2 * (z0.re - 1))) := by
          by_cases hs : 0 ≤ 2 * (z0.re - 1)
          · exact le_trans (Real.rpow_le_rpow (le_of_lt habs_pos) huM hs) (le_max_right _ _)
          · push Not at hs
            exact le_trans (Real.rpow_le_rpow_of_nonpos hη hηu (le_of_lt hs)) (le_max_left _ _)
        have h3 : |u| ^ (2 * (z0.re + 1)) ≤ max (η ^ (2 * (z0.re + 1))) (M ^ (2 * (z0.re + 1))) := by
          by_cases hs : 0 ≤ 2 * (z0.re + 1)
          · exact le_trans (Real.rpow_le_rpow (le_of_lt habs_pos) huM hs) (le_max_right _ _)
          · push Not at hs
            exact le_trans (Real.rpow_le_rpow_of_nonpos hη hηu (le_of_lt hs)) (le_max_left _ _)
        dsimp only [C_pow]; linarith
      have hC_log_nn : 0 ≤ C_log := le_trans (abs_nonneg _) (le_max_left _ _)
      have hC_pow_nn : 0 ≤ C_pow := by
        have : 0 ≤ η ^ (2 * (z0.re - 1)) := Real.rpow_nonneg (le_of_lt hη) _
        have : 0 ≤ η ^ (2 * (z0.re + 1)) := Real.rpow_nonneg (le_of_lt hη) _
        dsimp only [C_pow]; linarith [le_max_left (η ^ (2 * (z0.re - 1))) (M ^ (2 * (z0.re - 1))),
          le_max_left (η ^ (2 * (z0.re + 1))) (M ^ (2 * (z0.re + 1)))]
      have h12 : 2 * |Real.log (|u|)| * |u| ^ (2 * z.re) ≤ 2 * C_log * C_pow := by
        gcongr
      exact mul_le_mul h12 (hΦ_bd u) (abs_nonneg _) (by positivity)
    have hdiff : ∀ᵐ u ∂(volume.restrict S_out), ∀ z ∈ Metric.ball z0 1,
        HasDerivAt (fun w => F w u) (F' z u) z := by
      filter_upwards [ae_restrict_mem hS_out_meas] with u hu z _
      have habs_pos : 0 < |u| := lt_of_lt_of_le hη (habs_range u hu).1
      have hne : ((|u| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt habs_pos)
      have h1 : HasDerivAt (fun w : ℂ => ((|u| : ℝ) : ℂ) ^ (2 * w))
          (((|u| : ℝ) : ℂ) ^ (2 * z) * Complex.log ((|u| : ℝ) : ℂ) * 2) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id z).const_mul (2 : ℂ)).const_cpow (Or.inl hne)
      have h2 := h1.mul_const (Φ u : ℂ)
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log (le_of_lt habs_pos)]
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z0 zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hF_int0 hF'_meas hbound hB_int hdiff).2.differentiableAt
  -- Step 3: Assemble N(z)
  refine ⟨N, ?_, ?_, ?_⟩
  · -- DifferentiableOn ℂ N {z | -1 < z.re}
    have hη_ne : ((η : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hη)
    have hlead : Differentiable ℂ (fun z : ℂ => ((2 * Φ 0 : ℝ) : ℂ) * ((η : ℝ) : ℂ) ^ (2 * z + 1)) := by
      intro z
      have h1 : HasDerivAt (fun w : ℂ => ((η : ℝ) : ℂ) ^ (2 * w + 1))
          (((η : ℝ) : ℂ) ^ (2 * z + 1) * Complex.log ((η : ℝ) : ℂ) * 2) z := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id z).const_mul (2 : ℂ)).add_const 1).const_cpow (Or.inl hη_ne)
      exact (h1.const_mul _).differentiableAt
    have hlin : Differentiable ℂ (fun z : ℂ => 2 * z + 1) :=
      (differentiable_id.const_mul 2).add (differentiable_const 1)
    exact hlead.differentiableOn.add (hlin.differentiableOn.mul (hI_rem_holo.add hI_outer_holo.differentiableOn))
  · -- N (-1/2) = 2 * Φ 0
    dsimp only [N]
    have h0 : 2 * (-(1 / 2 : ℂ)) + 1 = 0 := by ring
    rw [h0, Complex.cpow_zero, mul_one, zero_mul, add_zero]
  · -- Identity on Re(z) > -1/2
    intro z hz
    have h2z1_ne : 2 * z + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    -- Compute ∫_{S_in} |u|^{2z} du = 2 * η^{2z+1} / (2z + 1)
    have hint_lead : (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z)) =
        ((2 : ℝ) : ℂ) * ((η : ℝ) : ℂ) ^ (2 * z + 1) / (2 * z + 1) := by
      have hre : -1 < (2 * z).re := by simp; linarith
      have hpos_int : (∫ u in Ioc 0 η, ((|u| : ℝ) : ℂ) ^ (2 * z)) =
          ((η : ℝ) : ℂ) ^ (2 * z + 1) / (2 * z + 1) := by
        rw [← intervalIntegral.integral_of_le (le_of_lt hη)]
        have hcongr : (∫ u in (0 : ℝ)..η, ((|u| : ℝ) : ℂ) ^ (2 * z)) =
            ∫ u in (0 : ℝ)..η, ((u : ℝ) : ℂ) ^ (2 * z) := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
          rw [uIoc_of_le (le_of_lt hη)] at hu
          rw [abs_of_pos hu.1]
        rw [hcongr, integral_cpow (Or.inl hre), Complex.ofReal_zero, Complex.zero_cpow h2z1_ne, sub_zero]
      have hneg_int : (∫ u in Ico (-η) 0, ((|u| : ℝ) : ℂ) ^ (2 * z)) =
          ∫ u in Ioc 0 η, ((|u| : ℝ) : ℂ) ^ (2 * z) := by
        rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ioc,
          ← measurePreserving_neg_real.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
            (fun u : ℝ => (Ioc 0 η).indicator (fun x => ((|x| : ℝ) : ℂ) ^ (2 * z)) u)]
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        dsimp only
        by_cases hu : u ∈ Ico (-η) 0
        · have hneg : -u ∈ Ioc 0 η := ⟨by linarith [hu.2], by linarith [hu.1]⟩
          rw [indicator_of_mem hu, indicator_of_mem hneg, abs_neg]
        · have hneg : -u ∉ Ioc 0 η := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_notMem hu, indicator_of_notMem hneg]
      have hint_in_abs : IntegrableOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z)) S_in volume := by
        have hdom := integrableOn_abs_rpow_Icc hη (by linarith : -1 < 2 * z.re)
        refine hdom.mono' ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu0
        have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos habs_pos]
        simp [Complex.mul_re]
      have hae_in : (Ico (-η) 0 ∪ Ioc 0 η : Set ℝ) =ᵐ[volume] S_in := by
        have hdiff : S_in \ (Ico (-η) 0 ∪ Ioc 0 η) ⊆ ({0} : Set ℝ) := by
          intro u hu
          have h1 := hu.1; have h2 := hu.2
          simp only [mem_singleton_iff]; by_contra h0
          rcases lt_or_gt_of_ne h0 with hlt | hgt
          · exact h2 (Or.inl ⟨h1.1, hlt⟩)
          · exact h2 (Or.inr ⟨hgt, h1.2⟩)
        have hsub : Ico (-η) 0 ∪ Ioc 0 η ⊆ S_in := by
          intro u hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton 0), ?_⟩)
        exact measure_mono_null (fun u hu => (hu.2 (hsub hu.1)).elim) measure_empty
      have hdisj : Disjoint (Ico (-η) 0) (Ioc 0 η) := Set.disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
      rw [← setIntegral_congr_set hae_in,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_in_abs.mono_set (fun u hu => ⟨hu.1, by linarith [hu.2]⟩))
          (hint_in_abs.mono_set (fun u hu => ⟨by linarith [hu.1], hu.2⟩)),
        hneg_int, hpos_int]
      push_cast; ring
    -- Split Icc (-M) M = S_in ∪ S_out_open (strictly disjoint)
    have hint_all : IntegrableOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) (Icc (-M) M) volume := by
      have hM : 0 < M := lt_of_lt_of_le hη hηM
      have hdom := (integrableOn_abs_rpow_Icc hM (by linarith : -1 < 2 * z.re)).const_mul C₀
      refine hdom.mono'
        (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _).mul
          (Complex.continuous_ofReal.measurable.comp hΦ_meas)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu0
      have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
      have hre : (2 * z).re = 2 * z.re := by simp
      rw [hre, mul_comm C₀]
      exact mul_le_mul_of_nonneg_left (hΦ_bd u) (Real.rpow_nonneg (abs_nonneg _) _)
    have hsplit : (∫ u in Icc (-M) M, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) =
        (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) + I_outer z := by
      let S_out' : Set ℝ := Ico (-M) (-η) ∪ Ioc η M
      have hS_out'_meas : MeasurableSet S_out' := measurableSet_Ico.union measurableSet_Ioc
      have hunion : S_in ∪ S_out' = Icc (-M) M := by
        ext u; simp only [S_in, S_out', mem_union, mem_Icc, mem_Ico, mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
        · intro ⟨h1, h2⟩
          by_cases hlt : u < -η
          · exact Or.inr (Or.inl ⟨h1, hlt⟩)
          · by_cases hgt : η < u
            · exact Or.inr (Or.inr ⟨hgt, h2⟩)
            · exact Or.inl ⟨by linarith, by linarith⟩
      have hdisj' : Disjoint S_in S_out' := Set.disjoint_left.mpr fun u h1 h2 => by
        rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith [h1.1, h1.2]
      have hae_out : S_out' =ᵐ[volume] S_out := by
        have hsub : S_out' ⊆ S_out := by
          intro u hu; rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, le_of_lt h2⟩
          · exact Or.inr ⟨le_of_lt h1, h2⟩
        have hdiff : S_out \ S_out' ⊆ ({-η, η} : Set ℝ) := by
          intro u hu
          have h1 := hu.1; have h2 := hu.2
          simp only [mem_insert_iff, mem_singleton_iff]
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; by_contra hne; exact h2 (Or.inl ⟨ha, lt_of_le_of_ne hb hne⟩)
          · right; by_contra hne; exact h2 (Or.inr ⟨lt_of_le_of_ne ha (Ne.symm hne), hb⟩)
        refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
        · exact measure_mono_null hdiff ((Set.toFinite ({-η, η} : Set ℝ)).measure_zero volume)
        · exact measure_mono_null (fun u hu => (hu.2 (hsub hu.1)).elim) measure_empty
      rw [← hunion, setIntegral_union hdisj' hS_out'_meas
        (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_left))
        (hint_all.mono_set (by rw [← hunion]; exact Set.subset_union_right))]
      congr 1
      exact setIntegral_congr_set hae_out
    have hS_in_split : (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) =
        ((Φ 0 : ℝ) : ℂ) * (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z)) + I_rem z := by
      have hint_in : IntegrableOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) S_in volume :=
        hint_all.mono_set (fun u ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩)
      have hint_c : IntegrableOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ 0 : ℝ) : ℂ)) S_in volume := by
        have hdom := (integrableOn_abs_rpow_Icc hη (by linarith : -1 < 2 * z.re)).const_mul (|Φ 0|)
        refine hdom.mono'
          (((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const _).mul
            measurable_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu0
        have habs_pos : 0 < |u| := abs_pos.mpr (Set.mem_compl_singleton_iff.mp hu0)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos habs_pos, Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.mul_re, mul_comm]
      have heq : (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ)) =
          fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ 0 : ℝ) : ℂ) +
            ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ) := by
        funext u; push_cast; ring
      have hint_r : IntegrableOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ)) S_in volume := by
        have hdiff : (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ u - Φ 0 : ℝ) : ℂ)) =
            fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ) -
              ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ 0 : ℝ) : ℂ) := by
          funext u; push_cast; ring
        rw [hdiff]; exact hint_in.sub hint_c
      rw [heq, integral_add hint_c hint_r]
      have hmul : (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z) * ((Φ 0 : ℝ) : ℂ)) =
          ((Φ 0 : ℝ) : ℂ) * (∫ u in S_in, ((|u| : ℝ) : ℂ) ^ (2 * z)) := by
        rw [← integral_const_mul]; congr 1; funext u; ring
      rw [hmul]
    rw [hsplit, hS_in_split, hint_lead]
    dsimp only [N]
    push_cast
    field_simp
    ring

/-- Auxiliary 3D shell volume bound on the `+y₁` cap `{y ∈ ℝ³ : y₁ ≥ δ/2}`. -/
lemma volume_3d_axis1_pos_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 ≤ ε)
    {h : (ℝ × ℝ × ℝ) → ℝ}
    (h_meas : Measurable h)
    (h_bd : ∀ y : ℝ × ℝ × ℝ, y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 → |h y| ≤ δ / 4)
    (h_lip1 : ∀ a b y2 y3 : ℝ, a ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 → b ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 →
      |h (a, y2, y3) - h (b, y2, y3)| ≤ (1 / 3 : ℝ) * |a - b|) :
    volume {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 ∧ δ / 2 ≤ y.1 ∧
      |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2| ≤ ε} ≤
      ENNReal.ofReal (10 * δ * ε) := by
  let A : Set (ℝ × ℝ × ℝ) := {y | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 ∧ δ / 2 ≤ y.1 ∧
    |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2| ≤ ε}
  have hA_meas : MeasurableSet A := by
    have hm1 : Measurable (fun y : ℝ × ℝ × ℝ => y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by fun_prop
    have hm2 : Measurable (fun y : ℝ × ℝ × ℝ => |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2|) :=
      continuous_abs.measurable.comp (((hm1.add (h_meas.pow_const 2)).sub measurable_const))
    exact (measurableSet_le hm1 measurable_const).inter
      ((measurableSet_le measurable_const measurable_fst).inter (measurableSet_le hm2 measurable_const))
  have hvol_eq : volume A = ∫⁻ y23 : ℝ × ℝ, ∫⁻ y1 : ℝ, A.indicator 1 (y1, y23) ∂volume ∂volume := by
    rw [← lintegral_indicator_one hA_meas, Measure.volume_eq_prod]
    exact lintegral_prod_symm (A.indicator (1 : (ℝ × ℝ × ℝ) → ENNReal))
      ((measurable_const.indicator hA_meas).aemeasurable)
  rw [hvol_eq]
  let Q : Set (ℝ × ℝ) := Icc (-δ) δ ×ˢ Icc (-δ) δ
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hslice : ∀ y23 : ℝ × ℝ,
      (∫⁻ y1 : ℝ, A.indicator 1 (y1, y23) ∂volume) ≤
        Q.indicator (fun _ => ENNReal.ofReal (12 * ε / (5 * δ))) y23 := by
    intro y23
    rcases y23 with ⟨y2, y3⟩
    by_cases hmem : (y2, y3) ∈ Q
    · rw [indicator_of_mem hmem]
      let S : Set ℝ := {y1 : ℝ | (y1, y2, y3) ∈ A}
      have hS_meas : MeasurableSet S := hA_meas.preimage (measurable_id.prodMk measurable_const)
      have h1 : (∫⁻ y1 : ℝ, A.indicator 1 (y1, y2, y3) ∂volume) = volume S := by
        rw [← lintegral_indicator_one hS_meas]
        refine lintegral_congr fun y1 => ?_
        by_cases hy : (y1, y2, y3) ∈ A
        · rw [indicator_of_mem hy, indicator_of_mem (show y1 ∈ S from hy)]; rfl
        · rw [indicator_of_notMem hy, indicator_of_notMem (show y1 ∉ S from hy)]
      rw [h1]
      refine volume_of_diam_le fun x hx x' hx' => ?_
      by_cases hle : x ≤ x'
      · have hnn : 0 ≤ 12 * ε / (5 * δ) := by positivity
        linarith
      · push Not at hle
        have hx_sq : x ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 := hx.1
        have hx'_sq : x' ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 := hx'.1
        have hhx : |h (x, y2, y3)| ≤ δ / 4 := h_bd (x, y2, y3) hx_sq
        have hhx' : |h (x', y2, y3)| ≤ δ / 4 := h_bd (x', y2, y3) hx'_sq
        have hlip : |h (x, y2, y3) - h (x', y2, y3)| ≤ (1 / 3 : ℝ) * (x - x') := by
          simpa [abs_of_pos (sub_pos.mpr hle)] using h_lip1 x x' y2 y3 hx_sq hx'_sq
        have hsq_diff : |(h (x, y2, y3)) ^ 2 - (h (x', y2, y3)) ^ 2| ≤ (δ / 6) * (x - x') := by
          have hfac : (h (x, y2, y3)) ^ 2 - (h (x', y2, y3)) ^ 2 =
              (h (x, y2, y3) + h (x', y2, y3)) * (h (x, y2, y3) - h (x', y2, y3)) := by ring
          rw [hfac, abs_mul]
          have hsum : |h (x, y2, y3) + h (x', y2, y3)| ≤ δ / 2 := by
            calc |h (x, y2, y3) + h (x', y2, y3)|
                ≤ |h (x, y2, y3)| + |h (x', y2, y3)| := abs_add_le _ _
              _ ≤ δ / 4 + δ / 4 := add_le_add hhx hhx'
              _ = δ / 2 := by ring
          calc |h (x, y2, y3) + h (x', y2, y3)| * |h (x, y2, y3) - h (x', y2, y3)|
              ≤ (δ / 2) * ((1 / 3 : ℝ) * (x - x')) :=
                mul_le_mul hsum hlip (abs_nonneg _) (by positivity)
            _ = (δ / 6) * (x - x') := by ring
        have hx2_diff : δ * (x - x') ≤ x ^ 2 - x' ^ 2 := by
          have h1 : x ^ 2 - x' ^ 2 = (x + x') * (x - x') := by ring
          rw [h1]; nlinarith [hx.2.1, hx'.2.1]
        have hval_diff : (x ^ 2 + y2 ^ 2 + y3 ^ 2 + (h (x, y2, y3)) ^ 2) -
            (x' ^ 2 + y2 ^ 2 + y3 ^ 2 + (h (x', y2, y3)) ^ 2) ≤ 2 * ε := by
          linarith [(abs_le.mp hx.2.2).2, (abs_le.mp hx'.2.2).1]
        have hstep : (5 / 6 : ℝ) * δ * (x - x') ≤ 2 * ε := by
          linarith [(abs_le.mp hsq_diff).1, hx2_diff, hval_diff]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * δ)]
        linarith
    · rw [indicator_of_notMem hmem]
      have hzero : ∀ y1 : ℝ, A.indicator (1 : (ℝ × ℝ × ℝ) → ENNReal) (y1, y2, y3) = 0 := by
        intro y1
        refine indicator_of_notMem ?_ _
        intro hy
        apply hmem
        have hsq : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 := hy.1
        have h2 : y2 ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg y1, sq_nonneg y3]
        have h3 : y3 ^ 2 ≤ δ ^ 2 := by nlinarith [sq_nonneg y1, sq_nonneg y2]
        exact ⟨abs_le.mp (by nlinarith [abs_nonneg y2, sq_abs y2]),
          abs_le.mp (by nlinarith [abs_nonneg y3, sq_abs y3])⟩
      rw [lintegral_congr hzero, lintegral_zero]
  calc (∫⁻ y23 : ℝ × ℝ, ∫⁻ y1 : ℝ, A.indicator 1 (y1, y23) ∂volume ∂volume)
      ≤ ∫⁻ y23 : ℝ × ℝ, Q.indicator (fun _ => ENNReal.ofReal (12 * ε / (5 * δ))) y23 ∂volume :=
        lintegral_mono hslice
    _ = ENNReal.ofReal (12 * ε / (5 * δ)) * volume Q := by
        rw [lintegral_indicator hQ_meas, setLIntegral_const]
    _ = ENNReal.ofReal (12 * ε / (5 * δ)) * (ENNReal.ofReal (2 * δ) * ENNReal.ofReal (2 * δ)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        congr 2 <;> ring_nf
    _ = ENNReal.ofReal (48 / 5 * δ * ε) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp; ring
    _ ≤ ENNReal.ofReal (10 * δ * ε) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- 3D thin shell volume bound `{y ∈ ℝ³ : ‖y‖² ≤ δ² ∧ |‖y‖² + h(y)² - δ²| ≤ ε}`
for any `(1/3)`-Lipschitz function `h` with `|h(y)| ≤ δ/4` on `‖y‖² ≤ δ²`. -/
lemma volume_3d_shell_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 ≤ ε) (hε_le : ε ≤ δ ^ 2 / 8)
    {h : (ℝ × ℝ × ℝ) → ℝ}
    (h_meas : Measurable h)
    (h_bd : ∀ y : ℝ × ℝ × ℝ, y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 → |h y| ≤ δ / 4)
    (h_lip : ∀ y y' : ℝ × ℝ × ℝ,
      y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 → y'.1 ^ 2 + y'.2.1 ^ 2 + y'.2.2 ^ 2 ≤ δ ^ 2 →
      |h y - h y'| ≤ (1 / 3 : ℝ) * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2)) :
    volume {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 ∧
      |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2| ≤ ε} ≤
      ENNReal.ofReal (60 * δ * ε) := by
  let E : Set (ℝ × ℝ × ℝ) := {y | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 ∧
    |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2| ≤ ε}
  have hmp_neg1 : MeasurePreserving (fun y : ℝ × ℝ × ℝ => (-y.1, y.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_neg_real.prod (MeasurePreserving.id volume)
  have hmp_rot : MeasurePreserving (fun y : ℝ × ℝ × ℝ => (y.2.1, y.2.2, y.1)) volume volume := by
    have h1 : MeasurePreserving (Prod.swap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ) volume volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
      exact Measure.measurePreserving_swap
    exact (MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := ℝ)).comp h1
  -- Helper: cap bound for any measure-preserving coordinate transform g with same squared norm
  have hcap : ∀ (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)),
      MeasurePreserving g volume volume →
      (∀ y, (g y).1 ^ 2 + (g y).2.1 ^ 2 + (g y).2.2 ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) →
      (∀ a b y2 y3, a ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 → b ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 →
        |h (g (a, y2, y3)) - h (g (b, y2, y3))| ≤ (1 / 3 : ℝ) * |a - b|) →
      volume {y : ℝ × ℝ × ℝ | g y ∈ E ∧ δ / 2 ≤ y.1} ≤ ENNReal.ofReal (10 * δ * ε) := by
    intro g hmpg hgnorm hglip
    have heq : {y : ℝ × ℝ × ℝ | g y ∈ E ∧ δ / 2 ≤ y.1} =
        {y : ℝ × ℝ × ℝ | y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 ≤ δ ^ 2 ∧ δ / 2 ≤ y.1 ∧
          |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h (g y)) ^ 2 - δ ^ 2| ≤ ε} := by
      ext y; simp only [E, Set.mem_ofPred_eq, hgnorm y]; tauto
    rw [heq]
    exact volume_3d_axis1_pos_le hδ hε0 (h_meas.comp hmpg.measurable)
      (fun y hy => h_bd (g y) (by rw [hgnorm]; exact hy)) hglip
  have hlip_axis : ∀ (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)),
      (∀ y, (g y).1 ^ 2 + (g y).2.1 ^ 2 + (g y).2.2 ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) →
      (∀ y y', ((g y).1 - (g y').1) ^ 2 + ((g y).2.1 - (g y').2.1) ^ 2 + ((g y).2.2 - (g y').2.2) ^ 2 =
        (y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2) →
      ∀ a b y2 y3, a ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 → b ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ δ ^ 2 →
        |h (g (a, y2, y3)) - h (g (b, y2, y3))| ≤ (1 / 3 : ℝ) * |a - b| := by
    intro g hgnorm hgdist a b y2 y3 ha hb
    have h1 := h_lip (g (a, y2, y3)) (g (b, y2, y3)) (by rw [hgnorm]; exact ha) (by rw [hgnorm]; exact hb)
    rw [hgdist] at h1
    simpa [Real.sqrt_sq_eq_abs] using h1
  -- Define the 6 caps of E and bound each by 10 * δ * ε
  let C1p := E ∩ {y : ℝ × ℝ × ℝ | δ / 2 ≤ y.1}
  let C1m := E ∩ {y : ℝ × ℝ × ℝ | y.1 ≤ -(δ / 2)}
  let C2p := E ∩ {y : ℝ × ℝ × ℝ | δ / 2 ≤ y.2.1}
  let C2m := E ∩ {y : ℝ × ℝ × ℝ | y.2.1 ≤ -(δ / 2)}
  let C3p := E ∩ {y : ℝ × ℝ × ℝ | δ / 2 ≤ y.2.2}
  let C3m := E ∩ {y : ℝ × ℝ × ℝ | y.2.2 ≤ -(δ / 2)}
  have hcov : E ⊆ C1p ∪ C1m ∪ C2p ∪ C2m ∪ C3p ∪ C3m := by
    intro y hy
    have hbd_y : |h y| ≤ δ / 4 := h_bd y hy.1
    have hsq_h : (h y) ^ 2 ≤ δ ^ 2 / 16 := by nlinarith [abs_le.mp hbd_y]
    have hsum_ge : (3 / 4 : ℝ) * δ ^ 2 ≤ y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 := by
      linarith [(abs_le.mp hy.2).1]
    have hpos_ge : ∀ x : ℝ, (δ / 2) ^ 2 ≤ x ^ 2 → 0 ≤ x → δ / 2 ≤ x := fun x hx hx0 => by
      by_contra hlt; push Not at hlt; nlinarith
    have hneg_le : ∀ x : ℝ, (δ / 2) ^ 2 ≤ x ^ 2 → x < 0 → x ≤ -(δ / 2) := fun x hx hxn => by
      by_contra hlt; push Not at hlt; nlinarith
    by_cases h1 : (δ / 2) ^ 2 ≤ y.1 ^ 2
    · rcases le_or_gt 0 y.1 with hp | hm
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hy, hpos_ge y.1 h1 hp⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, hneg_le y.1 h1 hm⟩))))
    · by_cases h2 : (δ / 2) ^ 2 ≤ y.2.1 ^ 2
      · rcases le_or_gt 0 y.2.1 with hp | hm
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, hpos_ge y.2.1 h2 hp⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hy, hneg_le y.2.1 h2 hm⟩))
      · have h3 : (δ / 2) ^ 2 ≤ y.2.2 ^ 2 := by nlinarith
        rcases le_or_gt 0 y.2.2 with hp | hm
        · exact Or.inl (Or.inr ⟨hy, hpos_ge y.2.2 h3 hp⟩)
        · exact Or.inr ⟨hy, hneg_le y.2.2 h3 hm⟩
  have hmeas_E : MeasurableSet E := by
    have hm1 : Measurable (fun y : ℝ × ℝ × ℝ => y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) := by fun_prop
    have hm2 : Measurable (fun y : ℝ × ℝ × ℝ => |y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 + (h y) ^ 2 - δ ^ 2|) :=
      continuous_abs.measurable.comp ((hm1.add (h_meas.pow_const 2)).sub measurable_const)
    exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  have hb1p : volume C1p ≤ ENNReal.ofReal (10 * δ * ε) :=
    hcap id (MeasurePreserving.id volume) (fun _ => rfl) (hlip_axis id (fun _ => rfl) (fun _ _ => rfl))
  have hb1m : volume C1m ≤ ENNReal.ofReal (10 * δ * ε) := by
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun y => (-y.1, y.2)
    have hpre : g ⁻¹' C1m = {y | g y ∈ E ∧ δ / 2 ≤ y.1} := by
      ext ⟨y1, y2, y3⟩; change g (y1, y2, y3) ∈ E ∧ -y1 ≤ -(δ / 2) ↔ g (y1, y2, y3) ∈ E ∧ δ / 2 ≤ y1
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hm : MeasurableSet C1m := hmeas_E.inter (measurableSet_le measurable_fst measurable_const)
    rw [← hmp_neg1.measure_preimage hm.nullMeasurableSet, hpre]
    exact hcap g hmp_neg1 (fun _ => by dsimp [g]; ring) (hlip_axis g (fun _ => by dsimp [g]; ring) (fun _ _ => by dsimp [g]; ring))
  have hb2p : volume C2p ≤ ENNReal.ofReal (10 * δ * ε) := by
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun y => (y.2.2, y.1, y.2.1)
    have hg_mp : MeasurePreserving g volume volume := hmp_rot.comp hmp_rot
    have hpre : g ⁻¹' C2p = {y | g y ∈ E ∧ δ / 2 ≤ y.1} := by
      ext ⟨y1, y2, y3⟩; rfl
    have hm : MeasurableSet C2p := hmeas_E.inter (measurableSet_le measurable_const (measurable_fst.comp measurable_snd))
    rw [← hg_mp.measure_preimage hm.nullMeasurableSet, hpre]
    exact hcap g hg_mp (fun _ => by dsimp [g]; ring) (hlip_axis g (fun _ => by dsimp [g]; ring) (fun _ _ => by dsimp [g]; ring))
  have hb2m : volume C2m ≤ ENNReal.ofReal (10 * δ * ε) := by
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun y => (y.2.2, -y.1, y.2.1)
    have hg_mp : MeasurePreserving g volume volume := (hmp_rot.comp hmp_rot).comp hmp_neg1
    have hpre : g ⁻¹' C2m = {y | g y ∈ E ∧ δ / 2 ≤ y.1} := by
      ext ⟨y1, y2, y3⟩; change g (y1, y2, y3) ∈ E ∧ -y1 ≤ -(δ / 2) ↔ g (y1, y2, y3) ∈ E ∧ δ / 2 ≤ y1
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hm : MeasurableSet C2m := hmeas_E.inter (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const)
    rw [← hg_mp.measure_preimage hm.nullMeasurableSet, hpre]
    exact hcap g hg_mp (fun _ => by dsimp [g]; ring) (hlip_axis g (fun _ => by dsimp [g]; ring) (fun _ _ => by dsimp [g]; ring))
  have hb3p : volume C3p ≤ ENNReal.ofReal (10 * δ * ε) := by
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun y => (y.2.1, y.2.2, y.1)
    have hpre : g ⁻¹' C3p = {y | g y ∈ E ∧ δ / 2 ≤ y.1} := by
      ext ⟨y1, y2, y3⟩; rfl
    have hm : MeasurableSet C3p := hmeas_E.inter (measurableSet_le measurable_const (measurable_snd.comp measurable_snd))
    rw [← hmp_rot.measure_preimage hm.nullMeasurableSet, hpre]
    exact hcap g hmp_rot (fun _ => by dsimp [g]; ring) (hlip_axis g (fun _ => by dsimp [g]; ring) (fun _ _ => by dsimp [g]; ring))
  have hb3m : volume C3m ≤ ENNReal.ofReal (10 * δ * ε) := by
    let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun y => (y.2.1, y.2.2, -y.1)
    have hg_mp : MeasurePreserving g volume volume := hmp_rot.comp hmp_neg1
    have hpre : g ⁻¹' C3m = {y | g y ∈ E ∧ δ / 2 ≤ y.1} := by
      ext ⟨y1, y2, y3⟩; change g (y1, y2, y3) ∈ E ∧ -y1 ≤ -(δ / 2) ↔ g (y1, y2, y3) ∈ E ∧ δ / 2 ≤ y1
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    have hm : MeasurableSet C3m := hmeas_E.inter (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)
    rw [← hg_mp.measure_preimage hm.nullMeasurableSet, hpre]
    exact hcap g hg_mp (fun _ => by dsimp [g]; ring) (hlip_axis g (fun _ => by dsimp [g]; ring) (fun _ _ => by dsimp [g]; ring))
  calc volume E ≤ volume (C1p ∪ C1m ∪ C2p ∪ C2m ∪ C3p ∪ C3m) := measure_mono hcov
    _ ≤ volume C1p + volume C1m + volume C2p + volume C2m + volume C3p + volume C3m := by
        grw [measure_union_le, measure_union_le, measure_union_le, measure_union_le, measure_union_le]
    _ ≤ ENNReal.ofReal (10 * δ * ε) + ENNReal.ofReal (10 * δ * ε) + ENNReal.ofReal (10 * δ * ε) +
        ENNReal.ofReal (10 * δ * ε) + ENNReal.ofReal (10 * δ * ε) + ENNReal.ofReal (10 * δ * ε) := by
        gcongr
    _ = ENNReal.ofReal (60 * δ * ε) := by
        repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Bundled orthogonal frame data at a point `w* ∈ C_1` for the 4D-to-1D pushforward density. -/
private structure C1Frame where
  s : ℝ
  δ : ℝ
  gSq : ℝ
  G : ℝ
  wStar : (ℝ × ℝ) × (ℝ × ℝ)
  v : (ℝ × ℝ) × (ℝ × ℝ)
  U : (ℝ × (ℝ × ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))
  hs : 0 < s
  hδ : 0 < δ
  hC1 : wStar.1.1 * wStar.2.1 + wStar.1.2 * wStar.2.2 = s
  h2s_le : 2 * s ≤ gSq
  hgSq_pos : 0 < gSq
  hG_pos : 0 < G
  hG_sq : G ^ 2 = gSq
  h8δG : 8 * δ ≤ G
  hv_eq : v = ((wStar.2.1 / G, wStar.2.2 / G), (wStar.1.1 / G, wStar.1.2 / G))
  hU_mp : MeasurePreserving U volume volume
  hU_norm : ∀ p : ℝ × (ℝ × ℝ × ℝ),
    (U p).1.1 ^ 2 + (U p).1.2 ^ 2 + (U p).2.1 ^ 2 + (U p).2.2 ^ 2 =
      p.1 ^ 2 + (p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2)
  hU_e1 : U (1, (0, 0, 0)) = v
  hlin_eq : ∀ p : ℝ × (ℝ × ℝ × ℝ),
    (U p).1.1 * wStar.2.1 + (U p).1.2 * wStar.2.2 +
    (U p).2.1 * wStar.1.1 + (U p).2.2 * wStar.1.2 = G * p.1

namespace C1Frame
noncomputable section

def ySq (y : ℝ × ℝ × ℝ) : ℝ := y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2
def α (F : C1Frame) : ℝ := F.s / F.gSq
def Q (F : C1Frame) (p : ℝ × (ℝ × ℝ × ℝ)) : ℝ := (F.U p).1.1 * (F.U p).2.1 + (F.U p).1.2 * (F.U p).2.2
def f (F : C1Frame) (t : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := F.G * t + F.Q (t, y)
def q (F : C1Frame) (y : ℝ × ℝ × ℝ) : ℝ := F.Q (0, y)
def β (F : C1Frame) (y : ℝ × ℝ × ℝ) : ℝ := (F.Q (1, y) - F.Q (-1, y)) / 2
def b (F : C1Frame) (y : ℝ × ℝ × ℝ) : ℝ := F.G + F.β y
def Δ (F : C1Frame) (u : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := F.b y ^ 2 - 4 * F.α * (F.q y - u)
noncomputable def t_inv (F : C1Frame) (u : ℝ) (y : ℝ × ℝ × ℝ) : ℝ := (-F.b y + Real.sqrt (F.Δ u y)) / (2 * F.α)
def M (F : C1Frame) : ℝ := 2 * F.G * F.δ
def η (F : C1Frame) : ℝ := F.G * F.δ / 8
def S (F : C1Frame) (u : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {y | (9 / 16 : ℝ) * F.G ^ 2 ≤ F.Δ u y ∧ F.t_inv u y ^ 2 + ySq y < F.δ ^ 2}
noncomputable def Φ (F : C1Frame) (u : ℝ) : ℝ := ∫ y in F.S u, (Real.sqrt (F.Δ u y))⁻¹
def Q3 (F : C1Frame) : Set (ℝ × ℝ × ℝ) := Icc (-F.δ) F.δ ×ˢ (Icc (-F.δ) F.δ ×ˢ Icc (-F.δ) F.δ)
def C₀ (F : C1Frame) : ℝ := 32 * F.δ ^ 3 / (3 * F.G)
def L (F : C1Frame) : ℝ := 24 * F.δ ^ 3 / F.G ^ 3 + 320 * F.δ ^ 2 / (3 * F.G ^ 2)


lemma hα_pos (F : C1Frame) : 0 < F.α := div_pos F.hs F.hgSq_pos

lemma hα_le (F : C1Frame) : F.α ≤ 1 / 2 := by dsimp only [α]; rw [div_le_iff₀ F.hgSq_pos]; linarith [F.h2s_le]

lemma hQ_bd (F : C1Frame) : ∀ p : ℝ × (ℝ × ℝ × ℝ), |F.Q p| ≤ (p.1 ^ 2 + ySq p.2) / 2 := by
  intro p
  have hn : (F.U p).1.1 ^ 2 + (F.U p).1.2 ^ 2 + (F.U p).2.1 ^ 2 + (F.U p).2.2 ^ 2 = p.1 ^ 2 + ySq p.2 := F.hU_norm p
  dsimp only [Q]
  rw [abs_le]
  constructor <;> nlinarith only [hn, sq_nonneg ((F.U p).1.1 + (F.U p).2.1), sq_nonneg ((F.U p).1.2 + (F.U p).2.2),
    sq_nonneg ((F.U p).1.1 - (F.U p).2.1), sq_nonneg ((F.U p).1.2 - (F.U p).2.2)]

lemma hU_split (F : C1Frame) : ∀ t y, F.U (t, y) = t • F.U (1, (0, 0, 0)) + F.U (0, y) := by
  intro t y
  have hp : (t, y) = t • ((1 : ℝ), ((0 : ℝ), (0 : ℝ), (0 : ℝ))) + ((0 : ℝ), y) := by
    rcases y with ⟨y1, y2, y3⟩
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  conv_lhs => rw [hp]
  rw [map_add, map_smul]

lemma hQ_e1 (F : C1Frame) : F.Q (1, (0, 0, 0)) = F.α := by
  dsimp only [Q, α]; rw [F.hU_e1, F.hv_eq]
  have hGne : F.G ≠ 0 := ne_of_gt F.hG_pos
  have hgsqne : F.gSq ≠ 0 := ne_of_gt F.hgSq_pos
  field_simp
  rw [F.hG_sq]; linear_combination F.gSq * F.hC1

lemma hQ_quad (F : C1Frame) : ∀ t y, F.Q (t, y) = F.α * t ^ 2 + F.β y * t + F.q y := by
  intro t y
  have hstep : ∀ r : ℝ, F.Q (r, y) =
      F.Q (1, (0, 0, 0)) * r ^ 2 +
      ((F.U (1, (0, 0, 0))).1.1 * (F.U (0, y)).2.1 + (F.U (0, y)).1.1 * (F.U (1, (0, 0, 0))).2.1 +
       (F.U (1, (0, 0, 0))).1.2 * (F.U (0, y)).2.2 + (F.U (0, y)).1.2 * (F.U (1, (0, 0, 0))).2.2) * r +
      F.Q (0, y) := by
    intro r; dsimp only [Q]; rw [F.hU_split r y]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hβ_eq : F.β y =
      (F.U (1, (0, 0, 0))).1.1 * (F.U (0, y)).2.1 + (F.U (0, y)).1.1 * (F.U (1, (0, 0, 0))).2.1 +
      (F.U (1, (0, 0, 0))).1.2 * (F.U (0, y)).2.2 + (F.U (0, y)).1.2 * (F.U (1, (0, 0, 0))).2.2 := by
    dsimp only [β]; rw [hstep 1, hstep (-1)]; ring
  rw [hstep t, F.hQ_e1, ← hβ_eq]; rfl

lemma hf_quad (F : C1Frame) : ∀ t y, F.f t y = F.α * t ^ 2 + F.b y * t + F.q y := fun t y => by
  dsimp only [f, b]; rw [F.hQ_quad]; ring

lemma hloss_eq (F : C1Frame) : ∀ p : ℝ × (ℝ × ℝ × ℝ),
    |scalarLoss F.s (F.wStar + F.U p).1 (F.wStar + F.U p).2 - scalarLoss F.s F.wStar.1 F.wStar.2| =
      (F.f p.1 p.2) ^ 2 / 2 := by
  intro p
  have h0 : scalarLoss F.s F.wStar.1 F.wStar.2 = 0 := by simp [scalarLoss, F.hC1]
  rw [h0, sub_zero, scalarLoss]
  have hdot : (F.wStar + F.U p).1.1 * (F.wStar + F.U p).2.1 + (F.wStar + F.U p).1.2 * (F.wStar + F.U p).2.2 - F.s =
      F.f p.1 p.2 := by
    have hl := F.hlin_eq p
    dsimp only [f, Q]
    simp only [Prod.fst_add, Prod.snd_add]
    linear_combination F.hC1 + hl
  rw [hdot, abs_of_nonneg (by positivity)]; ring

lemma hq_bd (F : C1Frame) : ∀ y, |F.q y| ≤ ySq y / 2 := fun y => by
  simpa [q] using F.hQ_bd (0, y)

lemma hβ_bd (F : C1Frame) : ∀ y, |F.β y| ≤ Real.sqrt (ySq y) := by
  intro y
  have hy_nn : 0 ≤ ySq y := by dsimp only [ySq]; positivity
  by_cases hy0 : ySq y = 0
  · rw [hy0, Real.sqrt_zero]
    by_contra hpos; push Not at hpos
    have hdiff : F.Q (|F.β y|, y) - F.Q (-|F.β y|, y) = 2 * |F.β y| * F.β y := by
      rw [F.hQ_quad, F.hQ_quad]; ring
    have habs : |2 * |F.β y| * F.β y| ≤ |F.β y| ^ 2 + ySq y := by
      rw [← hdiff]
      calc |F.Q (|F.β y|, y) - F.Q (-|F.β y|, y)| ≤ |F.Q (|F.β y|, y)| + |F.Q (-|F.β y|, y)| := abs_sub _ _
        _ ≤ (|F.β y| ^ 2 + ySq y) / 2 + ((-|F.β y|) ^ 2 + ySq y) / 2 := add_le_add (F.hQ_bd _) (F.hQ_bd _)
        _ = |F.β y| ^ 2 + ySq y := by ring
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos two_pos, hy0, add_zero] at habs
    nlinarith
  · set r : ℝ := Real.sqrt (ySq y)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne hy_nn (Ne.symm hy0))
    have hr_sq : r ^ 2 = ySq y := Real.sq_sqrt hy_nn
    have hdiff : F.Q (r, y) - F.Q (-r, y) = 2 * r * F.β y := by
      rw [F.hQ_quad r y, F.hQ_quad (-r) y]; ring
    have habs : |2 * r * F.β y| ≤ r ^ 2 + ySq y := by
      rw [← hdiff]
      calc |F.Q (r, y) - F.Q (-r, y)| ≤ |F.Q (r, y)| + |F.Q (-r, y)| := abs_sub _ _
        _ ≤ (r ^ 2 + ySq y) / 2 + ((-r) ^ 2 + ySq y) / 2 := add_le_add (F.hQ_bd (r, y)) (F.hQ_bd (-r, y))
        _ = r ^ 2 + ySq y := by ring
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * r)] at habs
    nlinarith [hr_sq]

lemma hQ_lip (F : C1Frame) : ∀ t y y', |t| ≤ F.δ → ySq y ≤ F.δ ^ 2 → ySq y' ≤ F.δ ^ 2 →
    |F.Q (t, y') - F.Q (t, y)| ≤ 2 * F.δ * Real.sqrt (ySq (y'.1 - y.1, y'.2.1 - y.2.1, y'.2.2 - y.2.2)) := by
  intro t y y' ht hy hy'
  have : 0 < F.δ := F.hδ
  dsimp only [ySq] at hy hy'
  set dy : ℝ × ℝ × ℝ := (y'.1 - y.1, y'.2.1 - y.2.1, y'.2.2 - y.2.2)
  have hdiff_U : F.U (t, y') = F.U (t, y) + F.U (0, dy) := by
    have hp : (t, y') = (t, y) + (0, dy) := by
      rcases y with ⟨y1, y2, y3⟩; rcases y' with ⟨y1', y2', y3'⟩
      refine Prod.ext (by simp) (Prod.ext (by simp [dy]) (Prod.ext (by simp [dy]) (by simp [dy])))
    conv_lhs => rw [hp]
    exact map_add F.U (t, y) (0, dy)
  set w := F.U (t, y); set w' := F.U (t, y'); set dw := F.U (0, dy)
  have hw_sq : w.1.1 ^ 2 + w.1.2 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 ≤ 2 * F.δ ^ 2 := by
    have h1 := F.hU_norm (t, y); dsimp only [w]
    have ht2 : t ^ 2 ≤ F.δ ^ 2 := by nlinarith only [abs_le.mp ht, F.hδ]
    linarith
  have hw'_sq : w'.1.1 ^ 2 + w'.1.2 ^ 2 + w'.2.1 ^ 2 + w'.2.2 ^ 2 ≤ 2 * F.δ ^ 2 := by
    have h1 := F.hU_norm (t, y'); dsimp only [w']
    have ht2 : t ^ 2 ≤ F.δ ^ 2 := by nlinarith only [abs_le.mp ht, F.hδ]
    linarith
  have hdw_sq : dw.1.1 ^ 2 + dw.1.2 ^ 2 + dw.2.1 ^ 2 + dw.2.2 ^ 2 = ySq dy := by
    have h1 := F.hU_norm (0, dy); dsimp only [dw, ySq]; linarith
  have hQd : F.Q (t, y') - F.Q (t, y) =
      dw.1.1 * w'.2.1 + w.1.1 * dw.2.1 + dw.1.2 * w'.2.2 + w.1.2 * dw.2.2 := by
    dsimp only [Q]
    have h1 : w'.1.1 = w.1.1 + dw.1.1 := by rw [show w' = w + dw from hdiff_U]; rfl
    have h2 : w'.1.2 = w.1.2 + dw.1.2 := by rw [show w' = w + dw from hdiff_U]; rfl
    have h3 : w'.2.1 = w.2.1 + dw.2.1 := by rw [show w' = w + dw from hdiff_U]; rfl
    have h4 : w'.2.2 = w.2.2 + dw.2.2 := by rw [show w' = w + dw from hdiff_U]; rfl
    change w'.1.1 * w'.2.1 + w'.1.2 * w'.2.2 - (w.1.1 * w.2.1 + w.1.2 * w.2.2) = _
    rw [h1, h2, h3, h4]; ring
  have hcs : (dw.1.1 * w'.2.1 + dw.2.1 * w.1.1 + dw.1.2 * w'.2.2 + dw.2.2 * w.1.2) ^ 2 ≤
      (dw.1.1 ^ 2 + dw.2.1 ^ 2 + dw.1.2 ^ 2 + dw.2.2 ^ 2) *
      (w'.2.1 ^ 2 + w.1.1 ^ 2 + w'.2.2 ^ 2 + w.1.2 ^ 2) := by
    have hlag : (dw.1.1 ^ 2 + dw.2.1 ^ 2 + dw.1.2 ^ 2 + dw.2.2 ^ 2) *
        (w'.2.1 ^ 2 + w.1.1 ^ 2 + w'.2.2 ^ 2 + w.1.2 ^ 2) -
        (dw.1.1 * w'.2.1 + dw.2.1 * w.1.1 + dw.1.2 * w'.2.2 + dw.2.2 * w.1.2) ^ 2 =
        (dw.1.1 * w.1.1 - dw.2.1 * w'.2.1) ^ 2 + (dw.1.1 * w'.2.2 - dw.1.2 * w'.2.1) ^ 2 +
        (dw.1.1 * w.1.2 - dw.2.2 * w'.2.1) ^ 2 + (dw.2.1 * w'.2.2 - dw.1.2 * w.1.1) ^ 2 +
        (dw.2.1 * w.1.2 - dw.2.2 * w.1.1) ^ 2 + (dw.1.2 * w.1.2 - dw.2.2 * w'.2.2) ^ 2 := by ring
    have hnn : 0 ≤ (dw.1.1 * w.1.1 - dw.2.1 * w'.2.1) ^ 2 + (dw.1.1 * w'.2.2 - dw.1.2 * w'.2.1) ^ 2 +
        (dw.1.1 * w.1.2 - dw.2.2 * w'.2.1) ^ 2 + (dw.2.1 * w'.2.2 - dw.1.2 * w.1.1) ^ 2 +
        (dw.2.1 * w.1.2 - dw.2.2 * w.1.1) ^ 2 + (dw.1.2 * w.1.2 - dw.2.2 * w'.2.2) ^ 2 := by positivity
    linarith
  have hsum_w : w'.2.1 ^ 2 + w.1.1 ^ 2 + w'.2.2 ^ 2 + w.1.2 ^ 2 ≤ 4 * F.δ ^ 2 := by
    linarith [hw_sq, hw'_sq, sq_nonneg w'.1.1, sq_nonneg w'.1.2, sq_nonneg w.2.1, sq_nonneg w.2.2]
  have hsq_le : (F.Q (t, y') - F.Q (t, y)) ^ 2 ≤ (2 * F.δ * Real.sqrt (ySq dy)) ^ 2 := by
    have hdy_nn : 0 ≤ ySq dy := by dsimp only [ySq]; positivity
    rw [mul_pow, Real.sq_sqrt hdy_nn]
    calc (F.Q (t, y') - F.Q (t, y)) ^ 2
        = (dw.1.1 * w'.2.1 + dw.2.1 * w.1.1 + dw.1.2 * w'.2.2 + dw.2.2 * w.1.2) ^ 2 := by rw [hQd]; ring_nf
      _ ≤ (dw.1.1 ^ 2 + dw.2.1 ^ 2 + dw.1.2 ^ 2 + dw.2.2 ^ 2) *
          (w'.2.1 ^ 2 + w.1.1 ^ 2 + w'.2.2 ^ 2 + w.1.2 ^ 2) := hcs
      _ ≤ ySq dy * (4 * F.δ ^ 2) := by
          have hdweq : dw.1.1 ^ 2 + dw.2.1 ^ 2 + dw.1.2 ^ 2 + dw.2.2 ^ 2 = ySq dy := by linarith [hdw_sq]
          rw [hdweq]
          exact mul_le_mul_of_nonneg_left hsum_w hdy_nn
      _ = (2 * F.δ) ^ 2 * ySq dy := by ring
  have hrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt

lemma hb_range (F : C1Frame) : ∀ y, ySq y ≤ F.δ ^ 2 → (7 / 8 : ℝ) * F.G ≤ F.b y ∧ F.b y ≤ (9 / 8 : ℝ) * F.G := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  intro y hy
  have h1 : |F.β y| ≤ F.δ := le_trans (F.hβ_bd y) (by simpa [Real.sqrt_sq (le_of_lt F.hδ)] using Real.sqrt_le_sqrt hy)
  dsimp only [b]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]

lemma hf'_range (F : C1Frame) : ∀ t y, |t| ≤ F.δ → ySq y ≤ F.δ ^ 2 →
    (3 / 4 : ℝ) * F.G ≤ 2 * F.α * t + F.b y ∧ 2 * F.α * t + F.b y ≤ (5 / 4 : ℝ) * F.G := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  intro t y ht hy
  obtain ⟨hb1, hb2⟩ := F.hb_range y hy
  have h2αt : |2 * F.α * t| ≤ F.δ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * F.α)]
    nlinarith only [F.hα_le, ht, abs_nonneg t]
  constructor <;> linarith [(abs_le.mp h2αt).1, (abs_le.mp h2αt).2]

lemma hΔ_eq (F : C1Frame) : ∀ t y, F.Δ (F.f t y) y = (2 * F.α * t + F.b y) ^ 2 := by
  intro t y; dsimp only [Δ]; rw [F.hf_quad t y]; ring

lemma ht_inv_left (F : C1Frame) : ∀ t y, |t| ≤ F.δ → ySq y ≤ F.δ ^ 2 → F.t_inv (F.f t y) y = t := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  intro t y ht hy
  have hf'p : 0 < 2 * F.α * t + F.b y := lt_of_lt_of_le (by positivity) (F.hf'_range t y ht hy).1
  dsimp only [t_inv]
  rw [F.hΔ_eq t y, Real.sqrt_sq (le_of_lt hf'p)]
  have hαne : F.α ≠ 0 := ne_of_gt F.hα_pos
  field_simp; ring

lemma hf_t_inv (F : C1Frame) : ∀ u y, 0 ≤ F.Δ u y → F.f (F.t_inv u y) y = u := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  intro u y hΔnn
  rw [F.hf_quad]; dsimp only [t_inv]
  have hsq : Real.sqrt (F.Δ u y) ^ 2 = F.Δ u y := Real.sq_sqrt hΔnn
  have hαne : F.α ≠ 0 := ne_of_gt F.hα_pos
  field_simp
  dsimp only [Δ] at hsq ⊢
  linear_combination hsq

lemma hη_pos (F : C1Frame) : 0 < F.η := by have : 0 < F.G := F.hG_pos; have : 0 < F.δ := F.hδ; dsimp only [η]; positivity

lemma hηM (F : C1Frame) : F.η ≤ F.M := by dsimp only [η, M]; nlinarith only [F.hG_pos, F.hδ]

lemma hS_iff (F : C1Frame) : ∀ u y, y ∈ F.S u ↔ ∃ t : ℝ, t ^ 2 + ySq y < F.δ ^ 2 ∧ F.f t y = u := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  intro u y
  constructor
  · rintro ⟨hΔge, htsq⟩
    have hΔnn : 0 ≤ F.Δ u y := le_trans (by positivity) hΔge
    exact ⟨F.t_inv u y, htsq, F.hf_t_inv u y hΔnn⟩
  · rintro ⟨t, htsq, rfl⟩
    have ht_bd : |t| ≤ F.δ := by
      have hy_nn : 0 ≤ ySq y := by dsimp only [ySq]; positivity
      have h1 : t ^ 2 ≤ F.δ ^ 2 := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt F.hδ)] at h2
    have hy_bd : ySq y ≤ F.δ ^ 2 := by linarith [sq_nonneg t]
    refine ⟨?_, ?_⟩
    · rw [F.hΔ_eq t y]
      have hf'1 := (F.hf'_range t y ht_bd hy_bd).1
      nlinarith only [hf'1, F.hG_pos]
    · rw [F.ht_inv_left t y ht_bd hy_bd]; exact htsq

lemma hS_u_bd (F : C1Frame) : ∀ u y, y ∈ F.S u → |u| ≤ F.M := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u y hy
  obtain ⟨t, htsq, rfl⟩ := (F.hS_iff u y).mp hy
  have h1 : |t| ≤ F.δ := by
    have hy_nn : 0 ≤ ySq y := by dsimp only [ySq]; positivity
    have hs1 : t ^ 2 ≤ F.δ ^ 2 := by linarith
    have hs2 := Real.sqrt_le_sqrt hs1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt F.hδ)] at hs2
  have h2 : |F.Q (t, y)| ≤ F.δ ^ 2 / 2 := le_trans (F.hQ_bd (t, y)) (by linarith)
  dsimp only [f, M]
  calc |F.G * t + F.Q (t, y)| ≤ |F.G * t| + |F.Q (t, y)| := abs_add_le _ _
    _ = F.G * |t| + |F.Q (t, y)| := by rw [abs_mul, abs_of_pos F.hG_pos]
    _ ≤ F.G * F.δ + F.δ ^ 2 / 2 := add_le_add (mul_le_mul_of_nonneg_left h1 (le_of_lt F.hG_pos)) h2
    _ ≤ 2 * F.G * F.δ := by nlinarith only [F.h8δG, F.hδ]

lemma hS_y_box (F : C1Frame) : ∀ u, F.S u ⊆ F.Q3 := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u y hy
  have hy_sq : ySq y < F.δ ^ 2 := by linarith [hy.2, sq_nonneg (F.t_inv u y)]
  dsimp only [ySq] at hy_sq
  have hbd_c : ∀ x : ℝ, x ^ 2 ≤ F.δ ^ 2 → x ∈ Icc (-F.δ) F.δ := fun x hx => by
    have h1 := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt F.hδ)] at h1
    exact abs_le.mp h1
  exact ⟨hbd_c y.1 (by linarith [sq_nonneg y.2.1, sq_nonneg y.2.2]),
    hbd_c y.2.1 (by linarith [sq_nonneg y.1, sq_nonneg y.2.2]),
    hbd_c y.2.2 (by linarith [sq_nonneg y.1, sq_nonneg y.2.1])⟩

lemma hΔ_eta (F : C1Frame) : ∀ u y, |u| ≤ F.η → ySq y ≤ F.δ ^ 2 →
    (9 / 16 : ℝ) * F.G ^ 2 ≤ F.Δ u y ∧ F.Δ u y ≤ (25 / 16 : ℝ) * F.G ^ 2 := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u y hu hy
  obtain ⟨hb1, hb2⟩ := F.hb_range y hy
  have hq1 : |F.q y| ≤ F.δ ^ 2 / 2 := le_trans (F.hq_bd y) (by linarith)
  have h4αq : |4 * F.α * (F.q y - u)| ≤ 2 * (F.δ ^ 2 / 2 + F.η) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * F.α)]
    have hsub : |F.q y - u| ≤ F.δ ^ 2 / 2 + F.η := le_trans (abs_sub _ _) (add_le_add hq1 hu)
    nlinarith only [F.hα_le, hsub, abs_nonneg (F.q y - u)]
  have hbound : 2 * (F.δ ^ 2 / 2 + F.η) ≤ (3 / 64 : ℝ) * F.G ^ 2 := by
    dsimp only [η]; nlinarith only [F.h8δG, F.hδ, F.hG_pos]
  dsimp only [Δ]
  have hb1_sq : (49 / 64 : ℝ) * F.G ^ 2 ≤ F.b y ^ 2 := by nlinarith only [hb1, F.hG_pos]
  have hb2_sq : F.b y ^ 2 ≤ (81 / 64 : ℝ) * F.G ^ 2 := by nlinarith only [hb1, hb2, F.hG_pos]
  constructor <;> linarith [(abs_le.mp h4αq).1, (abs_le.mp h4αq).2]

lemma ht_inv_bd_eta (F : C1Frame) : ∀ u y, |u| ≤ F.η → ySq y ≤ F.δ ^ 2 → |F.t_inv u y| ≤ F.δ / 4 := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u y hu hy
  have hΔ1 := (F.hΔ_eta u y hu hy).1
  have hΔnn : 0 ≤ F.Δ u y := le_trans (by positivity) hΔ1
  have hf_val : F.f (F.t_inv u y) y = u := F.hf_t_inv u y hΔnn
  have hf0 : |F.f 0 y| ≤ F.G * F.δ / 16 := by
    dsimp only [f]; rw [mul_zero, zero_add]
    have h1 : |F.Q (0, y)| ≤ F.δ ^ 2 / 2 := le_trans (F.hQ_bd (0, y)) (by linarith)
    nlinarith only [h1, F.h8δG, F.hδ]
  -- F.f(t, y) - F.f(0, y) = t * (F.α * t + F.b y); note √F.Δ = 2 F.α t + F.b y ≥ 3/4 F.G and F.b y ≥ 7/8 F.G,
  -- so F.α * t + F.b y = (F.b y + √F.Δ) / 2 ≥ (7/8 + 3/4)/2 F.G = 13/16 F.G > 3/4 F.G!
  have hfac : F.f (F.t_inv u y) y - F.f 0 y = F.t_inv u y * ((F.b y + Real.sqrt (F.Δ u y)) / 2) := by
    rw [F.hf_quad, F.hf_quad]; dsimp only [t_inv]
    have hsq : Real.sqrt (F.Δ u y) ^ 2 = F.Δ u y := Real.sq_sqrt hΔnn
    have hαne : F.α ≠ 0 := ne_of_gt F.hα_pos
    field_simp; ring
  have hslope : (3 / 4 : ℝ) * F.G ≤ (F.b y + Real.sqrt (F.Δ u y)) / 2 := by
    have hb1 := (F.hb_range y hy).1
    have hsq1 : (3 / 4 : ℝ) * F.G ≤ Real.sqrt (F.Δ u y) := by
      have := Real.sqrt_le_sqrt hΔ1
      rw [show (9 / 16 : ℝ) * F.G ^ 2 = ((3 / 4 : ℝ) * F.G) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
      exact this
    linarith
  have hnum : |F.f (F.t_inv u y) y - F.f 0 y| ≤ (3 / 16 : ℝ) * F.G * F.δ := by
    rw [hf_val]
    calc |u - F.f 0 y| ≤ |u| + |F.f 0 y| := abs_sub _ _
      _ ≤ F.η + F.G * F.δ / 16 := add_le_add hu hf0
      _ = (3 / 16 : ℝ) * F.G * F.δ := by dsimp only [η]; ring
  rw [hfac, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hslope)] at hnum
  nlinarith only [hnum, hslope, abs_nonneg (F.t_inv u y), F.hG_pos]

lemma hQ_cont (F : C1Frame) : Continuous F.Q := by
  unfold Q
  exact (((continuous_fst.comp (continuous_fst.comp F.U.continuous)).mul
    (continuous_fst.comp (continuous_snd.comp F.U.continuous))).add
    ((continuous_snd.comp (continuous_fst.comp F.U.continuous)).mul
    (continuous_snd.comp (continuous_snd.comp F.U.continuous))))

lemma hΔ_cont (F : C1Frame) : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Δ p.1 p.2) := by
  dsimp only [Δ, b, β, q]
  have hq_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Q (0, p.2)) := F.hQ_cont.comp (continuous_const.prodMk continuous_snd)
  have h1_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Q (1, p.2)) := F.hQ_cont.comp (continuous_const.prodMk continuous_snd)
  have hm1_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Q (-1, p.2)) := F.hQ_cont.comp (continuous_const.prodMk continuous_snd)
  fun_prop

lemma ht_inv_cont (F : C1Frame) : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.t_inv p.1 p.2) := by
  dsimp only [t_inv, b, β]
  have h1_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Q (1, p.2)) := F.hQ_cont.comp (continuous_const.prodMk continuous_snd)
  have hm1_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.Q (-1, p.2)) := F.hQ_cont.comp (continuous_const.prodMk continuous_snd)
  have hsq_c : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => Real.sqrt (F.Δ p.1 p.2)) := Real.continuous_sqrt.comp F.hΔ_cont
  fun_prop

lemma hS_joint_meas (F : C1Frame) : MeasurableSet {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} := by
  have hm1 : MeasurableSet {p : ℝ × (ℝ × ℝ × ℝ) | (9 / 16 : ℝ) * F.G ^ 2 ≤ F.Δ p.1 p.2} :=
    measurableSet_le measurable_const F.hΔ_cont.measurable
  have hm2 : MeasurableSet {p : ℝ × (ℝ × ℝ × ℝ) | F.t_inv p.1 p.2 ^ 2 + ySq p.2 < F.δ ^ 2} :=
    measurableSet_lt ((F.ht_inv_cont.measurable.pow_const 2).add (by dsimp only [ySq]; fun_prop)) measurable_const
  exact hm1.inter hm2

lemma hS_meas (F : C1Frame) (u : ℝ) : MeasurableSet (F.S u) := by
  have hm1 : MeasurableSet {y : ℝ × ℝ × ℝ | (9 / 16 : ℝ) * F.G ^ 2 ≤ F.Δ u y} :=
    measurableSet_le measurable_const (F.hΔ_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hm2 : MeasurableSet {y : ℝ × ℝ × ℝ | F.t_inv u y ^ 2 + ySq y < F.δ ^ 2} :=
    measurableSet_lt ((((F.ht_inv_cont.comp (continuous_const.prodMk continuous_id)).measurable).pow_const 2).add
      (by change Measurable (fun y : ℝ × ℝ × ℝ => y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2); fun_prop)) measurable_const
  exact hm1.inter hm2

lemma hSu_meas (F : C1Frame) (y : ℝ × ℝ × ℝ) : MeasurableSet {u : ℝ | y ∈ F.S u} := by
  have hm1 : MeasurableSet {u : ℝ | (9 / 16 : ℝ) * F.G ^ 2 ≤ F.Δ u y} :=
    measurableSet_le measurable_const (F.hΔ_cont.comp (continuous_id.prodMk continuous_const)).measurable
  have hm2 : MeasurableSet {u : ℝ | F.t_inv u y ^ 2 + ySq y < F.δ ^ 2} :=
    measurableSet_lt (((F.ht_inv_cont.comp (continuous_id.prodMk continuous_const)).measurable.pow_const 2).add measurable_const) measurable_const
  exact hm1.inter hm2

lemma hΦ_meas (F : C1Frame) : Measurable F.Φ := by
  have hker : StronglyMeasurable (fun p : ℝ × (ℝ × ℝ × ℝ) =>
      {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1}.indicator (fun p => (Real.sqrt (F.Δ p.1 p.2))⁻¹) p) :=
    ((Real.continuous_sqrt.comp F.hΔ_cont).measurable.inv.indicator F.hS_joint_meas).stronglyMeasurable
  have hint_m : StronglyMeasurable (fun u : ℝ => ∫ y : ℝ × ℝ × ℝ,
      {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1}.indicator (fun p => (Real.sqrt (F.Δ p.1 p.2))⁻¹) (u, y)) :=
    hker.integral_prod_right'
  have hfeq : F.Φ = fun u : ℝ => ∫ y : ℝ × ℝ × ℝ,
      {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1}.indicator (fun p => (Real.sqrt (F.Δ p.1 p.2))⁻¹) (u, y) := by
    funext u; dsimp only [Φ]
    rw [← integral_indicator (F.hS_meas u)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ F.S u
    · rw [indicator_of_mem hy, indicator_of_mem (show (u, y) ∈ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show (u, y) ∉ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hy)]
  rw [hfeq]; exact hint_m.measurable

lemma hQ3_meas (F : C1Frame) : MeasurableSet F.Q3 := by dsimp only [Q3]; exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

lemma hQ3_vol (F : C1Frame) : volume F.Q3 = ENNReal.ofReal (8 * F.δ ^ 3) := by
  have : 0 < F.δ := F.hδ
  dsimp only [Q3]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  have h2 : F.δ - -F.δ = 2 * F.δ := by ring
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma hinv_bd (F : C1Frame) : ∀ u y, y ∈ F.S u → 0 ≤ (Real.sqrt (F.Δ u y))⁻¹ ∧ (Real.sqrt (F.Δ u y))⁻¹ ≤ 4 / (3 * F.G) := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u y hy
  have hsq : (3 / 4 : ℝ) * F.G ≤ Real.sqrt (F.Δ u y) := by
    have := Real.sqrt_le_sqrt hy.1
    rw [show (9 / 16 : ℝ) * F.G ^ 2 = ((3 / 4 : ℝ) * F.G) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
    exact this
  refine ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), ?_⟩
  rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) hsq) (by positivity), inv_div]
  linarith

lemma hΦ_int (F : C1Frame) : ∀ u, IntegrableOn (fun y => (Real.sqrt (F.Δ u y))⁻¹) (F.S u) volume := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u
  have hfin : volume (F.S u) < ⊤ := lt_of_le_of_lt (measure_mono (F.hS_y_box u)) (by rw [F.hQ3_vol]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict (F.S u)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  refine (integrable_const (4 / (3 * F.G))).mono'
    ((Real.continuous_sqrt.comp (F.hΔ_cont.comp (continuous_const.prodMk continuous_id))).measurable.inv).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (F.hS_meas u)] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (F.hinv_bd u y hy).1]
  exact (F.hinv_bd u y hy).2

lemma hΦ_bd (F : C1Frame) : ∀ u, |F.Φ u| ≤ F.C₀ := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u
  have hnn : 0 ≤ F.Φ u := setIntegral_nonneg (F.hS_meas u) fun y hy => (F.hinv_bd u y hy).1
  rw [abs_of_nonneg hnn]
  have hfin : volume (F.S u) < ⊤ := lt_of_le_of_lt (measure_mono (F.hS_y_box u)) (by rw [F.hQ3_vol]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict (F.S u)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  calc F.Φ u ≤ ∫ _ in F.S u, (4 / (3 * F.G) : ℝ) :=
        setIntegral_mono_on (F.hΦ_int u) (integrable_const _) (F.hS_meas u) fun y hy => (F.hinv_bd u y hy).2
    _ = (volume (F.S u)).toReal * (4 / (3 * F.G)) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ (volume F.Q3).toReal * (4 / (3 * F.G)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact ENNReal.toReal_mono (by rw [F.hQ3_vol]; exact ENNReal.ofReal_ne_top) (measure_mono (F.hS_y_box u))
    _ = F.C₀ := by rw [F.hQ3_vol, ENNReal.toReal_ofReal (by positivity)]; dsimp only [C₀]; ring

lemma hΦ_pos (F : C1Frame) : 0 < F.Φ 0 := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  let Qsmall : Set (ℝ × ℝ × ℝ) := Icc (-(F.δ / 4)) (F.δ / 4) ×ˢ (Icc (-(F.δ / 4)) (F.δ / 4) ×ˢ Icc (-(F.δ / 4)) (F.δ / 4))
  have hQs_meas : MeasurableSet Qsmall := measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hQs_sub : Qsmall ⊆ F.S 0 := by
    intro y ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩⟩
    have hysq : ySq y ≤ (3 / 16 : ℝ) * F.δ ^ 2 := by
      dsimp only [ySq]; nlinarith only [h1a, h1b, h2a, h2b, h3a, h3b, F.hδ]
    have hy_le : ySq y ≤ F.δ ^ 2 := by nlinarith only [hysq, F.hδ]
    have hΔ1 := (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hy_le).1
    have ht1 := F.ht_inv_bd_eta 0 y (by simp [le_of_lt F.hη_pos]) hy_le
    refine ⟨hΔ1, ?_⟩
    nlinarith only [abs_le.mp ht1, hysq, F.hδ]
  have hQs_vol : volume Qsmall = ENNReal.ofReal (F.δ ^ 3 / 8) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    have h2 : F.δ / 4 - -(F.δ / 4) = F.δ / 2 := by ring
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hQs_fin : volume Qsmall < ⊤ := by rw [hQs_vol]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict Qsmall) := ⟨by rw [Measure.restrict_apply_univ]; exact hQs_fin⟩
  have hlb : F.δ ^ 3 / (10 * F.G) ≤ F.Φ 0 := by
    calc F.δ ^ 3 / (10 * F.G)
        = (volume Qsmall).toReal * (4 / (5 * F.G)) := by
            rw [hQs_vol, ENNReal.toReal_ofReal (by positivity)]; ring
      _ = ∫ _ in Qsmall, (4 / (5 * F.G) : ℝ) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ ∫ y in Qsmall, (Real.sqrt (F.Δ 0 y))⁻¹ := by
          refine setIntegral_mono_on (integrable_const _) ((F.hΦ_int 0).mono_set hQs_sub) hQs_meas fun y hy => ?_
          have hysq : ySq y ≤ F.δ ^ 2 := by
            have hmem := hQs_sub hy; linarith [hmem.2, sq_nonneg (F.t_inv 0 y)]
          have hΔu := (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hysq).2
          have hΔl := (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hysq).1
          have hsq_u : Real.sqrt (F.Δ 0 y) ≤ (5 / 4 : ℝ) * F.G := by
            have := Real.sqrt_le_sqrt hΔu
            rw [show (25 / 16 : ℝ) * F.G ^ 2 = ((5 / 4 : ℝ) * F.G) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
            exact this
          have hsq_p : 0 < Real.sqrt (F.Δ 0 y) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hΔl)
          rw [le_inv_comm₀ (by positivity) hsq_p, inv_div]; linarith
      _ ≤ F.Φ 0 := setIntegral_mono_set (F.hΦ_int 0)
          (ae_restrict_of_forall_mem (F.hS_meas 0) fun y hy => (F.hinv_bd 0 y hy).1)
          (Filter.Eventually.of_forall hQs_sub)
  exact lt_of_lt_of_le (by positivity) hlb

lemma hL_nn (F : C1Frame) : 0 ≤ F.L := by have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; dsimp only [L]; positivity

lemma hΦ_lip (F : C1Frame) : ∀ u ∈ Icc (-F.η) F.η, |F.Φ u - F.Φ 0| ≤ F.L * |u| := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  intro u hu
  have hu_abs : |u| ≤ F.η := abs_le.mpr hu
  -- Lipschitz of F.t_inv(0, y) in y on ySq y ≤ F.δ²
  have ht0_lip : ∀ y y', ySq y ≤ F.δ ^ 2 → ySq y' ≤ F.δ ^ 2 →
      |F.t_inv 0 y - F.t_inv 0 y'| ≤ (1 / 3 : ℝ) * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2) := by
    intro y y' hy hy'
    have ht := F.ht_inv_bd_eta 0 y (by simp [le_of_lt F.hη_pos]) hy
    have ht' := F.ht_inv_bd_eta 0 y' (by simp [le_of_lt F.hη_pos]) hy'
    have hft := F.hf_t_inv 0 y (le_trans (by positivity) (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hy).1)
    have hft' := F.hf_t_inv 0 y' (le_trans (by positivity) (F.hΔ_eta 0 y' (by simp [le_of_lt F.hη_pos]) hy').1)
    -- F.f(t, y) - F.f(t', y) = (t - t') * (F.α * (t + t') + F.b y) = -(F.Q(t', y) - F.Q(t', y'))
    have h1 : F.f (F.t_inv 0 y) y - F.f (F.t_inv 0 y') y =
        (F.t_inv 0 y - F.t_inv 0 y') * (F.α * (F.t_inv 0 y + F.t_inv 0 y') + F.b y) := by
      rw [F.hf_quad, F.hf_quad]; ring
    have h2 : F.f (F.t_inv 0 y) y - F.f (F.t_inv 0 y') y = F.Q (F.t_inv 0 y', y') - F.Q (F.t_inv 0 y', y) := by
      rw [hft]; dsimp only [f] at hft' ⊢; linarith
    have hslope : (3 / 4 : ℝ) * F.G ≤ F.α * (F.t_inv 0 y + F.t_inv 0 y') + F.b y := by
      have hb1 := (F.hb_range y hy).1
      have hsum : |F.t_inv 0 y + F.t_inv 0 y'| ≤ F.δ / 2 := le_trans (abs_add_le _ _) (by linarith)
      have hαs : |F.α * (F.t_inv 0 y + F.t_inv 0 y')| ≤ F.δ / 4 := by
        rw [abs_mul, abs_of_pos F.hα_pos]; nlinarith only [F.hα_le, hsum, abs_nonneg (F.t_inv 0 y + F.t_inv 0 y')]
      linarith [(abs_le.mp hαs).1]
    have hql := F.hQ_lip (F.t_inv 0 y') y y' (by linarith) hy hy'
    have hdist_eq : ySq (y'.1 - y.1, y'.2.1 - y.2.1, y'.2.2 - y.2.2) =
        (y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2 := by dsimp only [ySq]; ring
    rw [hdist_eq] at hql
    have habs_eq : |F.t_inv 0 y - F.t_inv 0 y'| * (F.α * (F.t_inv 0 y + F.t_inv 0 y') + F.b y) ≤
        2 * F.δ * Real.sqrt ((y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2) := by
      rw [← abs_of_pos (lt_of_lt_of_le (by positivity) hslope), ← abs_mul, ← h1, h2]; exact hql
    nlinarith only [habs_eq, hslope, F.h8δG, F.hG_pos, F.hδ, abs_nonneg (F.t_inv 0 y - F.t_inv 0 y'),
      Real.sqrt_nonneg ((y.1 - y'.1) ^ 2 + (y.2.1 - y'.2.1) ^ 2 + (y.2.2 - y'.2.2) ^ 2)]
  -- Difference of F.t_inv(u, y)² and F.t_inv(0, y)² on ySq y ≤ F.δ²
  set ε : ℝ := (2 * F.δ / (3 * F.G)) * |u|
  have hε0 : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε_le : ε ≤ F.δ ^ 2 / 8 := by
    dsimp only [ε, η]
    have h1 : (2 * F.δ / (3 * F.G)) * |u| ≤ (2 * F.δ / (3 * F.G)) * (F.G * F.δ / 8) :=
      mul_le_mul_of_nonneg_left hu_abs (by positivity)
    have h2 : (2 * F.δ / (3 * F.G)) * (F.G * F.δ / 8) = F.δ ^ 2 / 12 := by field_simp; ring
    nlinarith only [h1, h2, F.hδ]
  have ht_sq_diff : ∀ y, ySq y ≤ F.δ ^ 2 → |F.t_inv u y ^ 2 - F.t_inv 0 y ^ 2| ≤ ε := by
    intro y hy
    have htu := F.ht_inv_bd_eta u y hu_abs hy
    have ht0 := F.ht_inv_bd_eta 0 y (by simp [le_of_lt F.hη_pos]) hy
    have hfu := F.hf_t_inv u y (le_trans (by positivity) (F.hΔ_eta u y hu_abs hy).1)
    have hf0 := F.hf_t_inv 0 y (le_trans (by positivity) (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hy).1)
    have hfac : u = (F.t_inv u y - F.t_inv 0 y) * (F.α * (F.t_inv u y + F.t_inv 0 y) + F.b y) := by
      calc u = u - 0 := (sub_zero u).symm
        _ = F.f (F.t_inv u y) y - F.f (F.t_inv 0 y) y := by rw [hfu, hf0]
        _ = (F.t_inv u y - F.t_inv 0 y) * (F.α * (F.t_inv u y + F.t_inv 0 y) + F.b y) := by
          rw [F.hf_quad, F.hf_quad]; ring
    have hslope : (3 / 4 : ℝ) * F.G ≤ F.α * (F.t_inv u y + F.t_inv 0 y) + F.b y := by
      have hb1 := (F.hb_range y hy).1
      have hsum : |F.t_inv u y + F.t_inv 0 y| ≤ F.δ / 2 := le_trans (abs_add_le _ _) (by linarith)
      have hαs : |F.α * (F.t_inv u y + F.t_inv 0 y)| ≤ F.δ / 4 := by
        rw [abs_mul, abs_of_pos F.hα_pos]; nlinarith only [F.hα_le, hsum, abs_nonneg (F.t_inv u y + F.t_inv 0 y)]
      linarith [(abs_le.mp hαs).1]
    have htdiff : |F.t_inv u y - F.t_inv 0 y| ≤ (4 / (3 * F.G)) * |u| := by
      have h1 : |F.t_inv u y - F.t_inv 0 y| * ((3 / 4 : ℝ) * F.G) ≤ |u| := by
        calc |F.t_inv u y - F.t_inv 0 y| * ((3 / 4 : ℝ) * F.G)
            ≤ |F.t_inv u y - F.t_inv 0 y| * (F.α * (F.t_inv u y + F.t_inv 0 y) + F.b y) :=
              mul_le_mul_of_nonneg_left hslope (abs_nonneg _)
          _ = |u| := by rw [← abs_of_pos (lt_of_lt_of_le (by positivity) hslope), ← abs_mul, ← hfac]
      rw [show (4 / (3 * F.G)) * |u| = |u| / ((3 / 4 : ℝ) * F.G) by field_simp,
        le_div_iff₀ (by positivity)]
      exact h1
    have hfac2 : F.t_inv u y ^ 2 - F.t_inv 0 y ^ 2 = (F.t_inv u y + F.t_inv 0 y) * (F.t_inv u y - F.t_inv 0 y) := by ring
    rw [hfac2, abs_mul]
    calc |F.t_inv u y + F.t_inv 0 y| * |F.t_inv u y - F.t_inv 0 y|
        ≤ (F.δ / 2) * ((4 / (3 * F.G)) * |u|) :=
          mul_le_mul (le_trans (abs_add_le _ _) (by linarith)) htdiff (abs_nonneg _) (by positivity)
      _ = ε := by dsimp only [ε]; ring
  -- Both F.S u \ F.S 0 and F.S 0 \ F.S u sit inside the thin 3D shell E_sh
  let E_sh : Set (ℝ × ℝ × ℝ) := {y | ySq y ≤ F.δ ^ 2 ∧ |ySq y + (F.t_inv 0 y) ^ 2 - F.δ ^ 2| ≤ ε}
  have hsub_u0 : F.S u \ F.S 0 ⊆ E_sh := by
    intro y ⟨hyu, hyn0⟩
    have hysq : ySq y ≤ F.δ ^ 2 := by linarith [hyu.2, sq_nonneg (F.t_inv u y)]
    have hΔ0 := (F.hΔ_eta 0 y (by simp [le_of_lt F.hη_pos]) hysq).1
    have hge0 : F.δ ^ 2 ≤ F.t_inv 0 y ^ 2 + ySq y := by
      by_contra hlt; push Not at hlt; exact hyn0 ⟨hΔ0, hlt⟩
    have htd := ht_sq_diff y hysq
    refine ⟨hysq, abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp htd).1, hyu.2]⟩⟩
  have hsub_0u : F.S 0 \ F.S u ⊆ E_sh := by
    intro y ⟨hy0, hynu⟩
    have hysq : ySq y ≤ F.δ ^ 2 := by linarith [hy0.2, sq_nonneg (F.t_inv 0 y)]
    have hΔu := (F.hΔ_eta u y hu_abs hysq).1
    have hgeu : F.δ ^ 2 ≤ F.t_inv u y ^ 2 + ySq y := by
      by_contra hlt; push Not at hlt; exact hynu ⟨hΔu, hlt⟩
    have htd := ht_sq_diff y hysq
    refine ⟨hysq, abs_le.mpr ⟨by linarith [(abs_le.mp htd).2], by linarith [hy0.2]⟩⟩
  have hvol_sh : volume E_sh ≤ ENNReal.ofReal (60 * F.δ * ε) :=
    volume_3d_shell_le F.hδ hε0 hε_le
      (F.ht_inv_cont.comp (continuous_const.prodMk continuous_id)).measurable
      (fun y hy => F.ht_inv_bd_eta 0 y (by simp [le_of_lt F.hη_pos]) hy) ht0_lip
  -- Split F.Φ u - F.Φ 0 into intersection + two set differences
  have hdiff_split : F.Φ u - F.Φ 0 =
      (∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)) +
      (∫ y in F.S u \ F.S 0, (Real.sqrt (F.Δ u y))⁻¹) -
      (∫ y in F.S 0 \ F.S u, (Real.sqrt (F.Δ 0 y))⁻¹) := by
    have hu_eq : F.S u = (F.S u ∩ F.S 0) ∪ (F.S u \ F.S 0) := (Set.inter_union_sdiff (F.S u) (F.S 0)).symm
    have h0_eq : F.S 0 = (F.S u ∩ F.S 0) ∪ (F.S 0 \ F.S u) := by
      rw [Set.inter_comm]; exact (Set.inter_union_sdiff (F.S 0) (F.S u)).symm
    have hdu : Disjoint (F.S u ∩ F.S 0) (F.S u \ F.S 0) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    have hd0 : Disjoint (F.S u ∩ F.S 0) (F.S 0 \ F.S u) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
    have hΦu_s : F.Φ u = (∫ y in F.S u ∩ F.S 0, (Real.sqrt (F.Δ u y))⁻¹) + (∫ y in F.S u \ F.S 0, (Real.sqrt (F.Δ u y))⁻¹) := by
      dsimp only [Φ]; conv_lhs => rw [hu_eq]
      exact setIntegral_union hdu ((F.hS_meas u).diff (F.hS_meas 0))
        ((F.hΦ_int u).mono_set Set.inter_subset_left) ((F.hΦ_int u).mono_set Set.sdiff_subset)
    have hΦ0_s : F.Φ 0 = (∫ y in F.S u ∩ F.S 0, (Real.sqrt (F.Δ 0 y))⁻¹) + (∫ y in F.S 0 \ F.S u, (Real.sqrt (F.Δ 0 y))⁻¹) := by
      dsimp only [Φ]; conv_lhs => rw [h0_eq]
      exact setIntegral_union hd0 ((F.hS_meas 0).diff (F.hS_meas u))
        ((F.hΦ_int 0).mono_set Set.inter_subset_right) ((F.hΦ_int 0).mono_set Set.sdiff_subset)
    rw [hΦu_s, hΦ0_s, integral_sub ((F.hΦ_int u).mono_set Set.inter_subset_left) ((F.hΦ_int 0).mono_set Set.inter_subset_right)]
    ring
  -- Bound each of the three pieces
  have hpiece1 : |∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)| ≤
      (24 * F.δ ^ 3 / F.G ^ 3) * |u| := by
    have hfin : volume (F.S u ∩ F.S 0) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.inter_subset_left.trans (F.hS_y_box u))) (by rw [F.hQ3_vol]; exact ENNReal.ofReal_lt_top)
    have : IsFiniteMeasure (volume.restrict (F.S u ∩ F.S 0)) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    calc |∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)|
        ≤ ∫ y in F.S u ∩ F.S 0, |(Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in F.S u ∩ F.S 0, (3 / F.G ^ 3) * |u| := by
          refine setIntegral_mono_on (((F.hΦ_int u).mono_set Set.inter_subset_left).sub
            ((F.hΦ_int 0).mono_set Set.inter_subset_right)).abs (integrable_const _)
            ((F.hS_meas u).inter (F.hS_meas 0)) fun y ⟨hyu, hy0⟩ => ?_
          have hsu : (3 / 4 : ℝ) * F.G ≤ Real.sqrt (F.Δ u y) := by
            have := Real.sqrt_le_sqrt hyu.1
            rw [show (9 / 16 : ℝ) * F.G ^ 2 = ((3 / 4 : ℝ) * F.G) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this; exact this
          have hs0 : (3 / 4 : ℝ) * F.G ≤ Real.sqrt (F.Δ 0 y) := by
            have := Real.sqrt_le_sqrt hy0.1
            rw [show (9 / 16 : ℝ) * F.G ^ 2 = ((3 / 4 : ℝ) * F.G) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this; exact this
          have hsu_p : 0 < Real.sqrt (F.Δ u y) := lt_of_lt_of_le (by positivity) hsu
          have hs0_p : 0 < Real.sqrt (F.Δ 0 y) := lt_of_lt_of_le (by positivity) hs0
          have hid : (Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹ =
              -(4 * F.α * u) / (Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) * (Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y))) := by
            have hsq1 : Real.sqrt (F.Δ u y) ^ 2 = F.Δ u y := Real.sq_sqrt (le_trans (by positivity) hyu.1)
            have hsq2 : Real.sqrt (F.Δ 0 y) ^ 2 = F.Δ 0 y := Real.sq_sqrt (le_trans (by positivity) hy0.1)
            have hΔd : F.Δ u y - F.Δ 0 y = 4 * F.α * u := by dsimp only [Δ]; ring
            have hne : Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y) ≠ 0 := ne_of_gt (add_pos hsu_p hs0_p)
            field_simp
            linear_combination hsq2 - hsq1 - hΔd
          rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * F.α),
            abs_of_pos (by positivity : 0 < Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) * (Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y)))]
          have hden : (27 / 32 : ℝ) * F.G ^ 3 ≤
              Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) * (Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y)) := by
            have h1 : (9 / 16 : ℝ) * F.G ^ 2 ≤ Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) :=
              calc (9 / 16 : ℝ) * F.G ^ 2 = ((3 / 4 : ℝ) * F.G) * ((3 / 4 : ℝ) * F.G) := by ring
                _ ≤ Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) := mul_le_mul hsu hs0 (by positivity) (le_of_lt hsu_p)
            have h2 : (3 / 2 : ℝ) * F.G ≤ Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y) := by linarith
            calc (27 / 32 : ℝ) * F.G ^ 3 = ((9 / 16 : ℝ) * F.G ^ 2) * ((3 / 2 : ℝ) * F.G) := by ring
              _ ≤ (Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y)) * (Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y)) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
          have hnum : 4 * F.α * |u| ≤ 2 * |u| := by nlinarith only [F.hα_le, abs_nonneg u]
          rw [div_le_iff₀ (by positivity)]
          have h3 : (2 : ℝ) ≤ (3 / F.G ^ 3) * ((27 / 32 : ℝ) * F.G ^ 3) := by field_simp; norm_num
          have h4 : (2 : ℝ) ≤ (3 / F.G ^ 3) * (Real.sqrt (F.Δ u y) * Real.sqrt (F.Δ 0 y) * (Real.sqrt (F.Δ u y) + Real.sqrt (F.Δ 0 y))) :=
            le_trans h3 (mul_le_mul_of_nonneg_left hden (by positivity))
          nlinarith only [hnum, h4, abs_nonneg u]
      _ = (volume (F.S u ∩ F.S 0)).toReal * ((3 / F.G ^ 3) * |u|) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (volume F.Q3).toReal * ((3 / F.G ^ 3) * |u|) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ENNReal.toReal_mono (by rw [F.hQ3_vol]; exact ENNReal.ofReal_ne_top)
            (measure_mono (Set.inter_subset_left.trans (F.hS_y_box u)))
      _ = (24 * F.δ ^ 3 / F.G ^ 3) * |u| := by
          rw [F.hQ3_vol, ENNReal.toReal_ofReal (by positivity)]; ring
  have hpiece_diff : ∀ (u' : ℝ) (T : Set (ℝ × ℝ × ℝ)), MeasurableSet T → T ⊆ F.S u' → T ⊆ E_sh →
      |∫ y in T, (Real.sqrt (F.Δ u' y))⁻¹| ≤ (160 * F.δ ^ 2 / (3 * F.G ^ 2)) * |u| := by
    intro u' T hTm hTS hTE
    have hnn : 0 ≤ ∫ y in T, (Real.sqrt (F.Δ u' y))⁻¹ :=
      setIntegral_nonneg hTm fun y hy => (F.hinv_bd u' y (hTS hy)).1
    rw [abs_of_nonneg hnn]
    have hfin : volume T < ⊤ :=
      lt_of_le_of_lt (le_trans (measure_mono hTE) hvol_sh) ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict T) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    calc (∫ y in T, (Real.sqrt (F.Δ u' y))⁻¹)
        ≤ ∫ _ in T, (4 / (3 * F.G) : ℝ) :=
          setIntegral_mono_on ((F.hΦ_int u').mono_set hTS) (integrable_const _) hTm
            fun y hy => (F.hinv_bd u' y (hTS hy)).2
      _ = (volume T).toReal * (4 / (3 * F.G)) := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (ENNReal.ofReal (60 * F.δ * ε)).toReal * (4 / (3 * F.G)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_trans (measure_mono hTE) hvol_sh)
      _ = (160 * F.δ ^ 2 / (3 * F.G ^ 2)) * |u| := by
          rw [ENNReal.toReal_ofReal (by positivity)]; dsimp only [ε]; field_simp; ring
  have hpiece2 := hpiece_diff u (F.S u \ F.S 0) ((F.hS_meas u).diff (F.hS_meas 0)) Set.sdiff_subset hsub_u0
  have hpiece3 := hpiece_diff 0 (F.S 0 \ F.S u) ((F.hS_meas 0).diff (F.hS_meas u)) Set.sdiff_subset hsub_0u
  rw [hdiff_split]
  calc |(∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)) +
        (∫ y in F.S u \ F.S 0, (Real.sqrt (F.Δ u y))⁻¹) - (∫ y in F.S 0 \ F.S u, (Real.sqrt (F.Δ 0 y))⁻¹)|
      ≤ |(∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)) +
        (∫ y in F.S u \ F.S 0, (Real.sqrt (F.Δ u y))⁻¹)| + |∫ y in F.S 0 \ F.S u, (Real.sqrt (F.Δ 0 y))⁻¹| := abs_sub _ _
    _ ≤ (|∫ y in F.S u ∩ F.S 0, ((Real.sqrt (F.Δ u y))⁻¹ - (Real.sqrt (F.Δ 0 y))⁻¹)| +
        |∫ y in F.S u \ F.S 0, (Real.sqrt (F.Δ u y))⁻¹|) + |∫ y in F.S 0 \ F.S u, (Real.sqrt (F.Δ 0 y))⁻¹| :=
        by gcongr; exact abs_add_le _ _
    _ ≤ (24 * F.δ ^ 3 / F.G ^ 3) * |u| + (160 * F.δ ^ 2 / (3 * F.G ^ 2)) * |u| + (160 * F.δ ^ 2 / (3 * F.G ^ 2)) * |u| := by
        linarith
    _ = F.L * |u| := by dsimp only [L]; ring

lemma hzeta_eq (F : C1Frame) {z : ℂ} (hz : -(1 / 2 : ℝ) < z.re) :
    zetaBall F.s F.wStar F.δ z =
      ((2 : ℝ) : ℂ) ^ (-z) * (∫ u in Icc (-F.M) F.M, ((|u| : ℝ) : ℂ) ^ (2 * z) * (F.Φ u : ℂ)) := by
  have : 0 < F.s := F.hs; have : 0 < F.δ := F.hδ; have : 0 < F.G := F.hG_pos; have : 8 * F.δ ≤ F.G := F.h8δG; have : 0 < F.α := F.hα_pos; have : F.α ≤ 1 / 2 := F.hα_le
  have : 0 < F.η := F.hη_pos
  -- Step 1: Change coordinates w = F.wStar + F.U p
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  let Ψ : (ℝ × (ℝ × ℝ × ℝ)) ≃ᵐ ((ℝ × ℝ) × (ℝ × ℝ)) :=
    F.U.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft F.wStar)
  have hΨ_mp : MeasurePreserving Ψ volume volume :=
    (measurePreserving_add_left volume F.wStar).comp F.hU_mp
  let B0 : Set (ℝ × (ℝ × ℝ × ℝ)) := {p | p.1 ^ 2 + ySq p.2 < F.δ ^ 2}
  have hB0_meas : MeasurableSet B0 :=
    measurableSet_lt ((measurable_fst.pow_const 2).add (by dsimp only [ySq]; fun_prop)) measurable_const
  have hB_meas : MeasurableSet (euclideanBall4 F.wStar F.δ) := by
    dsimp only [euclideanBall4]
    exact measurableSet_lt (by fun_prop) measurable_const
  have hstep1 : zetaBall F.s F.wStar F.δ z =
      ((2 : ℝ) : ℂ) ^ (-z) * ∫ p in B0, ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z) := by
    dsimp only [zetaBall]
    rw [← integral_indicator hB_meas, ← hΨ_mp.integral_comp Ψ.measurableEmbedding,
      ← integral_indicator hB0_meas, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hmem_iff : Ψ p ∈ euclideanBall4 F.wStar F.δ ↔ p ∈ B0 := by
      change ((F.wStar + F.U p).1.1 - F.wStar.1.1) ^ 2 + ((F.wStar + F.U p).1.2 - F.wStar.1.2) ^ 2 +
        ((F.wStar + F.U p).2.1 - F.wStar.2.1) ^ 2 + ((F.wStar + F.U p).2.2 - F.wStar.2.2) ^ 2 < F.δ ^ 2 ↔
        p.1 ^ 2 + ySq p.2 < F.δ ^ 2
      have heq : ((F.wStar + F.U p).1.1 - F.wStar.1.1) ^ 2 + ((F.wStar + F.U p).1.2 - F.wStar.1.2) ^ 2 +
          ((F.wStar + F.U p).2.1 - F.wStar.2.1) ^ 2 + ((F.wStar + F.U p).2.2 - F.wStar.2.2) ^ 2 = p.1 ^ 2 + ySq p.2 := by
        simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]; exact F.hU_norm p
      rw [heq]
    dsimp only
    by_cases hp : p ∈ B0
    · rw [indicator_of_mem (hmem_iff.mpr hp), indicator_of_mem hp]
      change ((|scalarLoss F.s (F.wStar + F.U p).1 (F.wStar + F.U p).2 - scalarLoss F.s F.wStar.1 F.wStar.2| : ℝ) : ℂ) ^ z =
        ((2 : ℝ) : ℂ) ^ (-z) * ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)
      rw [F.hloss_eq p]
      by_cases hfp : F.f p.1 p.2 = 0
      · rw [hfp, sq, mul_zero, zero_div, abs_zero]
        by_cases hz0 : z = 0
        · rw [hz0]; simp
        · have h2z0 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0
          rw [Complex.ofReal_zero, Complex.zero_cpow hz0, Complex.zero_cpow h2z0, mul_zero]
      · have habs_p : 0 < |F.f p.1 p.2| := abs_pos.mpr hfp
        have harg : (F.f p.1 p.2) ^ 2 / 2 = |F.f p.1 p.2| ^ (2 : ℝ) * (2 : ℝ)⁻¹ := by
          rw [Real.rpow_two, sq_abs, div_eq_mul_inv]
        have him : (Complex.log ((|F.f p.1 p.2| : ℝ) : ℂ) * (2 : ℂ)).im = 0 := by
          rw [← Complex.ofReal_log (le_of_lt habs_p)]; simp
        rw [harg, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
          Complex.ofReal_cpow (le_of_lt habs_p), Complex.ofReal_ofNat,
          ← Complex.cpow_mul (x := ((|F.f p.1 p.2| : ℝ) : ℂ)) (y := (2 : ℂ)) (z := z)
            (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos])]
        have hinv2 : (((2 : ℝ)⁻¹ : ℝ) : ℂ) ^ z = ((2 : ℝ) : ℂ) ^ (-z) := by
          have h2ne : ((2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have h2ine : (((2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          rw [Complex.cpow_def_of_ne_zero h2ine, Complex.cpow_def_of_ne_zero h2ne,
            ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log (by positivity), Real.log_inv]
          push_cast; ring_nf
        rw [hinv2]; push_cast; ring
    · rw [indicator_of_notMem (mt hmem_iff.mp hp), indicator_of_notMem hp, mul_zero]
  rw [hstep1]; congr 1
  -- Step 2: Fubini via the joint kernel K(u, y)
  let K (p : ℝ × (ℝ × ℝ × ℝ)) : ℂ :=
    {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1}.indicator
      (fun p => ((|p.1| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ p.1 p.2))⁻¹ : ℝ) : ℂ)) p
  have hK_int : Integrable K volume := by
    have hK_meas : AEStronglyMeasurable K volume := by
      have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|p.1| : ℝ) : ℂ) ^ (2 * z)) :=
        (Complex.continuous_ofReal.comp (continuous_abs.comp continuous_fst)).measurable.pow_const (2 * z)
      have hm2 : Measurable (fun p : ℝ × (ℝ × ℝ × ℝ) => (((Real.sqrt (F.Δ p.1 p.2))⁻¹ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((Real.continuous_sqrt.comp F.hΔ_cont).measurable.inv)
      exact ((hm1.mul hm2).indicator F.hS_joint_meas).aestronglyMeasurable
    have hM_pos : 0 < F.M := by dsimp only [M]; positivity
    have hdom_u : Integrable (fun u : ℝ => (Icc (-F.M) F.M).indicator (fun u => |u| ^ (2 * z.re) * (4 / (3 * F.G))) u) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr ((integrableOn_abs_rpow_Icc hM_pos (by linarith)).mul_const _)
    have hdom_y : Integrable (fun y : ℝ × ℝ × ℝ => F.Q3.indicator (fun _ => (1 : ℝ)) y) volume := by
      rw [integrable_indicator_iff F.hQ3_meas]
      have : IsFiniteMeasure (volume.restrict F.Q3) := ⟨by rw [Measure.restrict_apply_univ, F.hQ3_vol]; exact ENNReal.ofReal_lt_top⟩
      exact integrable_const 1
    have hdom : Integrable (fun p : ℝ × (ℝ × ℝ × ℝ) =>
        (Icc (-F.M) F.M).indicator (fun u => |u| ^ (2 * z.re) * (4 / (3 * F.G))) p.1 *
        F.Q3.indicator (fun _ => (1 : ℝ)) p.2) volume := by
      rw [Measure.volume_eq_prod]; exact hdom_u.mul_prod hdom_y
    refine hdom.mono' hK_meas ?_
    have hnull0 : volume {p : ℝ × (ℝ × ℝ × ℝ) | p.1 = 0} = 0 := by
      have hpre : {p : ℝ × (ℝ × ℝ × ℝ) | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by ext p; simp
      rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull0] with p hp0
    have hp1_ne : p.1 ≠ 0 := hp0
    by_cases hmem : p.2 ∈ F.S p.1
    · have huM : p.1 ∈ Icc (-F.M) F.M := abs_le.mp (F.hS_u_bd p.1 p.2 hmem)
      have hyQ : p.2 ∈ F.Q3 := F.hS_y_box p.1 hmem
      dsimp only [K]
      rw [indicator_of_mem (show p ∈ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hmem),
        indicator_of_mem huM, indicator_of_mem hyQ, mul_one, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hp1_ne), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (F.hinv_bd p.1 p.2 hmem).1]
      have hre : (2 * z).re = 2 * z.re := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (F.hinv_bd p.1 p.2 hmem).2 (Real.rpow_nonneg (abs_nonneg _) _)
    · dsimp only [K]
      rw [indicator_of_notMem (show p ∉ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hmem), norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  -- Integrability of the original 4D integrand on B0
  have h4D_int : Integrable (B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z))) volume := by
    have hf_cont : Continuous (fun p : ℝ × (ℝ × ℝ × ℝ) => F.f p.1 p.2) :=
      (continuous_const.mul continuous_fst).add F.hQ_cont
    have hm : AEStronglyMeasurable (B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z))) volume :=
      (((Complex.continuous_ofReal.comp (continuous_abs.comp hf_cont)).measurable.pow_const (2 * z)).indicator hB0_meas).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, Measure.volume_eq_prod,
      lintegral_prod_symm _ hm.enorm]
    have hslice_le : ∀ y : ℝ × ℝ × ℝ,
        (∫⁻ t : ℝ, ‖B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y)‖ₑ) ≤
          ∫⁻ u : ℝ, ‖K (u, y)‖ₑ := by
      intro y
      by_cases hy : ySq y < F.δ ^ 2
      · set R : ℝ := Real.sqrt (F.δ ^ 2 - ySq y)
        have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
        have hR_sq : R ^ 2 = F.δ ^ 2 - ySq y := Real.sq_sqrt (by linarith)
        have hslice_set : {t : ℝ | (t, y) ∈ B0} = Ioo (-R) R := by
          ext t; simp only [B0, Set.mem_ofPred_eq, mem_Ioo]
          constructor
          · intro h; have : t ^ 2 < R ^ 2 := by linarith
            constructor <;> nlinarith only [this, hR_pos]
          · intro ⟨h1, h2⟩; nlinarith only [h1, h2, hR_sq]
        have hlhs : (∫⁻ t : ℝ, ‖B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y)‖ₑ) =
            ∫⁻ t in Ioo (-R) R, ‖((|F.f t y| : ℝ) : ℂ) ^ (2 * z)‖ₑ := by
          rw [← lintegral_indicator measurableSet_Ioo]
          refine lintegral_congr fun t => ?_
          by_cases ht : (t, y) ∈ B0
          · have ht' : t ∈ Ioo (-R) R := by rw [← hslice_set]; exact ht
            rw [indicator_of_mem ht, indicator_of_mem ht']
          · have ht' : t ∉ Ioo (-R) R := by rw [← hslice_set]; exact ht
            rw [indicator_of_notMem ht, enorm_zero, indicator_of_notMem ht']
        have hderiv : ∀ t ∈ Ioo (-R) R, HasDerivWithinAt (fun t => F.f t y) (2 * F.α * t + F.b y) (Ioo (-R) R) t := by
          intro t _
          have h1 : HasDerivAt (fun t => F.α * t ^ 2 + F.b y * t + F.q y) (2 * F.α * t + F.b y) t :=
            (((hasDerivAt_pow 2 t).const_mul F.α).add ((hasDerivAt_id t).const_mul (F.b y)) |>.add (hasDerivAt_const t (F.q y))).congr_deriv (by ring)
          have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
          rw [hfeq]; exact h1.hasDerivWithinAt
        have hinj : InjOn (fun t => F.f t y) (Ioo (-R) R) := by
          have hsm : StrictMonoOn (fun t => F.f t y) (Ioo (-R) R) := by
            refine strictMonoOn_of_deriv_pos (convex_Ioo (-R) R) (by
              have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
              rw [hfeq]; fun_prop) fun t ht => ?_
            have ht_bd : |t| ≤ F.δ := by
              have hmem := interior_subset ht
              have hhy : 0 ≤ ySq y := by dsimp only [ySq]; positivity
              rw [abs_le]; constructor <;> nlinarith only [hmem.1, hmem.2, hR_sq, hhy, F.hδ]
            have h1 : HasDerivAt (fun t => F.f t y) (2 * F.α * t + F.b y) t := by
              have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
              rw [hfeq]
              exact (((hasDerivAt_pow 2 t).const_mul F.α).add ((hasDerivAt_id t).const_mul (F.b y)) |>.add (hasDerivAt_const t (F.q y))).congr_deriv (by ring)
            rw [h1.deriv]
            exact lt_of_lt_of_le (by positivity) (F.hf'_range t y ht_bd (le_of_lt hy)).1
          exact hsm.injOn
        have himg : (fun t => F.f t y) '' Ioo (-R) R = {u : ℝ | y ∈ F.S u} := by
          ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, F.hS_iff]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨t, by rw [← hslice_set] at ht; exact ht, rfl⟩
          · rintro ⟨t, ht, rfl⟩; exact ⟨t, by rw [← hslice_set]; exact ht, rfl⟩
        have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
          (fun u => ‖((|u| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ u y))⁻¹ : ℝ) : ℂ)‖ₑ)
        rw [hlhs]
        have heq_l : (∫⁻ t in Ioo (-R) R, ‖((|F.f t y| : ℝ) : ℂ) ^ (2 * z)‖ₑ) =
            ∫⁻ t in Ioo (-R) R, ENNReal.ofReal |2 * F.α * t + F.b y| *
              ‖((|F.f t y| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ (F.f t y) y))⁻¹ : ℝ) : ℂ)‖ₑ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have ht_bd : |t| ≤ F.δ := by
            have hhy : 0 ≤ ySq y := by dsimp only [ySq]; positivity
            rw [abs_le]; constructor <;> nlinarith only [ht.1, ht.2, hR_sq, hhy, F.hδ]
          have hf'p : 0 < 2 * F.α * t + F.b y := lt_of_lt_of_le (by positivity) (F.hf'_range t y ht_bd (le_of_lt hy)).1
          rw [F.hΔ_eq t y, Real.sqrt_sq (le_of_lt hf'p), abs_of_pos hf'p,
            ← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hf'p), ← ENNReal.ofReal_mul (le_of_lt hf'p)]
          congr 1; field_simp
        rw [heq_l, ← hcov, himg, ← lintegral_indicator (F.hSu_meas y)]
        refine le_of_eq (lintegral_congr fun u => ?_)
        by_cases hu : y ∈ F.S u
        · rw [indicator_of_mem (show u ∈ {u | y ∈ F.S u} from hu)]
          dsimp only [K]; rw [indicator_of_mem (show (u, y) ∈ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hu)]
        · rw [indicator_of_notMem (show u ∉ {u | y ∈ F.S u} from hu)]
          dsimp only [K]; rw [indicator_of_notMem (show (u, y) ∉ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hu), enorm_zero]
      · have hzero : ∀ t : ℝ, ‖B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y)‖ₑ = 0 := by
          intro t
          have hnot : (t, y) ∉ B0 := fun h => hy (by linarith [show t ^ 2 + ySq y < F.δ ^ 2 from h, sq_nonneg t])
          rw [indicator_of_notMem hnot, enorm_zero]
        simp [hzero]
    have hK_fin : (∫⁻ y : ℝ × ℝ × ℝ, ∫⁻ u : ℝ, ‖K (u, y)‖ₑ) < ⊤ := by
      rw [← lintegral_prod_symm _ hK_int.aestronglyMeasurable.enorm, ← Measure.volume_eq_prod]
      exact hasFiniteIntegral_iff_enorm.mp hK_int.hasFiniteIntegral
    exact lt_of_le_of_lt (lintegral_mono hslice_le) hK_fin
  -- Apply Fubini to both B0 integral and K integral, matching each y-slice via integral_image_eq_integral_abs_deriv_smul
  have hslice_eq : ∀ y : ℝ × ℝ × ℝ,
      (∫ t : ℝ, B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y)) =
        ∫ u : ℝ, K (u, y) := by
    intro y
    by_cases hy : ySq y < F.δ ^ 2
    · set R : ℝ := Real.sqrt (F.δ ^ 2 - ySq y)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
      have hR_sq : R ^ 2 = F.δ ^ 2 - ySq y := Real.sq_sqrt (by linarith)
      have hslice_set : {t : ℝ | (t, y) ∈ B0} = Ioo (-R) R := by
        ext t; simp only [B0, Set.mem_ofPred_eq, mem_Ioo]
        constructor
        · intro h; have : t ^ 2 < R ^ 2 := by linarith
          constructor <;> nlinarith only [this, hR_pos]
        · intro ⟨h1, h2⟩; nlinarith only [h1, h2, hR_sq]
      have hlhs : (∫ t : ℝ, B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y)) =
          ∫ t in Ioo (-R) R, ((|F.f t y| : ℝ) : ℂ) ^ (2 * z) := by
        rw [← integral_indicator measurableSet_Ioo]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only
        by_cases ht : (t, y) ∈ B0
        · rw [indicator_of_mem ht, indicator_of_mem (by rw [← hslice_set]; exact ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (by rw [← hslice_set]; exact ht)]
      have hderiv : ∀ t ∈ Ioo (-R) R, HasDerivWithinAt (fun t => F.f t y) (2 * F.α * t + F.b y) (Ioo (-R) R) t := by
        intro t _
        have h1 : HasDerivAt (fun t => F.α * t ^ 2 + F.b y * t + F.q y) (2 * F.α * t + F.b y) t :=
          (((hasDerivAt_pow 2 t).const_mul F.α).add ((hasDerivAt_id t).const_mul (F.b y)) |>.add (hasDerivAt_const t (F.q y))).congr_deriv (by ring)
        have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
        rw [hfeq]; exact h1.hasDerivWithinAt
      have hinj : InjOn (fun t => F.f t y) (Ioo (-R) R) := by
        have hsm : StrictMonoOn (fun t => F.f t y) (Ioo (-R) R) := by
          refine strictMonoOn_of_deriv_pos (convex_Ioo (-R) R) (by
            have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
            rw [hfeq]; fun_prop) fun t ht => ?_
          have ht_bd : |t| ≤ F.δ := by
            have hmem := interior_subset ht
            have hhy : 0 ≤ ySq y := by dsimp only [ySq]; positivity
            rw [abs_le]; constructor <;> nlinarith only [hmem.1, hmem.2, hR_sq, hhy, F.hδ]
          have h1 : HasDerivAt (fun t => F.f t y) (2 * F.α * t + F.b y) t := by
            have hfeq : (fun t => F.f t y) = (fun t => F.α * t ^ 2 + F.b y * t + F.q y) := funext fun t => F.hf_quad t y
            rw [hfeq]
            exact (((hasDerivAt_pow 2 t).const_mul F.α).add ((hasDerivAt_id t).const_mul (F.b y)) |>.add (hasDerivAt_const t (F.q y))).congr_deriv (by ring)
          rw [h1.deriv]
          exact lt_of_lt_of_le (by positivity) (F.hf'_range t y ht_bd (le_of_lt hy)).1
        exact hsm.injOn
      have himg : (fun t => F.f t y) '' Ioo (-R) R = {u : ℝ | y ∈ F.S u} := by
        ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, F.hS_iff]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, by rw [← hslice_set] at ht; exact ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, by rw [← hslice_set]; exact ht, rfl⟩
      have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
        (fun u => ((|u| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ u y))⁻¹ : ℝ) : ℂ))
      rw [hlhs]
      have heq_l : (∫ t in Ioo (-R) R, ((|F.f t y| : ℝ) : ℂ) ^ (2 * z)) =
          ∫ t in Ioo (-R) R, |2 * F.α * t + F.b y| •
            (((|F.f t y| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ (F.f t y) y))⁻¹ : ℝ) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht_bd : |t| ≤ F.δ := by
          have hhy : 0 ≤ ySq y := by dsimp only [ySq]; positivity
          rw [abs_le]; constructor <;> nlinarith only [ht.1, ht.2, hR_sq, hhy, F.hδ]
        have hf'p : 0 < 2 * F.α * t + F.b y := lt_of_lt_of_le (by positivity) (F.hf'_range t y ht_bd (le_of_lt hy)).1
        rw [F.hΔ_eq t y, Real.sqrt_sq (le_of_lt hf'p), abs_of_pos hf'p, Complex.real_smul, Complex.ofReal_inv]
        have hf'ne : ((2 * F.α * t + F.b y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hf'p)
        field_simp
      rw [heq_l, ← hcov, himg, ← integral_indicator (F.hSu_meas y)]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      by_cases hu : y ∈ F.S u
      · rw [indicator_of_mem (show u ∈ {u | y ∈ F.S u} from hu)]
        dsimp only [K]; rw [indicator_of_mem (show (u, y) ∈ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hu)]
      · rw [indicator_of_notMem (show u ∉ {u | y ∈ F.S u} from hu)]
        dsimp only [K]; rw [indicator_of_notMem (show (u, y) ∉ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hu)]
    · have hzero1 : ∀ t, B0.indicator (fun p : ℝ × (ℝ × ℝ × ℝ) => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y) = 0 := by
        intro t; exact indicator_of_notMem (fun h => hy (by linarith [show t ^ 2 + ySq y < F.δ ^ 2 from h, sq_nonneg t])) _
      have hzero2 : ∀ u, K (u, y) = 0 := by
        intro u; dsimp only [K]
        refine indicator_of_notMem (fun h => hy ?_) _
        linarith [h.2, sq_nonneg (F.t_inv u y)]
      simp [hzero1, hzero2]
  calc (∫ p in B0, ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z))
      = ∫ p : ℝ × (ℝ × ℝ × ℝ), B0.indicator (fun p => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) p :=
        (integral_indicator hB0_meas).symm
    _ = ∫ y : ℝ × ℝ × ℝ, ∫ t : ℝ, B0.indicator (fun p => ((|F.f p.1 p.2| : ℝ) : ℂ) ^ (2 * z)) (t, y) := by
        rw [Measure.volume_eq_prod]; exact integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])
    _ = ∫ y : ℝ × ℝ × ℝ, ∫ u : ℝ, K (u, y) := integral_congr_ae (ae_of_all _ hslice_eq)
    _ = ∫ p : ℝ × (ℝ × ℝ × ℝ), K p := by
        rw [Measure.volume_eq_prod]; exact (integral_prod_symm K (by rwa [← Measure.volume_eq_prod])).symm
    _ = ∫ u : ℝ, ∫ y : ℝ × ℝ × ℝ, K (u, y) := by
        rw [Measure.volume_eq_prod]; exact integral_prod K (by rwa [← Measure.volume_eq_prod])
    _ = ∫ u : ℝ, (Icc (-F.M) F.M).indicator (fun u => ((|u| : ℝ) : ℂ) ^ (2 * z) * (F.Φ u : ℂ)) u := by
        refine integral_congr_ae (ae_of_all _ fun u => ?_)
        have hinner : (∫ y : ℝ × ℝ × ℝ, K (u, y)) = ((|u| : ℝ) : ℂ) ^ (2 * z) * (F.Φ u : ℂ) := by
          have h1 : (∫ y : ℝ × ℝ × ℝ, K (u, y)) =
              ∫ y in F.S u, ((|u| : ℝ) : ℂ) ^ (2 * z) * (((Real.sqrt (F.Δ u y))⁻¹ : ℝ) : ℂ) := by
            rw [← integral_indicator (F.hS_meas u)]
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            by_cases hy : y ∈ F.S u
            · dsimp only [K]; rw [indicator_of_mem (show (u, y) ∈ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hy), indicator_of_mem hy]
            · dsimp only [K]; rw [indicator_of_notMem (show (u, y) ∉ {p : ℝ × (ℝ × ℝ × ℝ) | p.2 ∈ F.S p.1} from hy), indicator_of_notMem hy]
          rw [h1, integral_const_mul]
          congr 1
          exact Complex.ofRealCLM.integral_comp_comm (F.hΦ_int u)
        dsimp only
        by_cases hu : u ∈ Icc (-F.M) F.M
        · rw [indicator_of_mem hu, hinner]
        · rw [indicator_of_notMem hu, hinner]
          have hSempty : F.S u = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hu (abs_le.mp (F.hS_u_bd u y hy))
          dsimp only [Φ]; rw [hSempty]; simp
    _ = ∫ u in Icc (-F.M) F.M, ((|u| : ℝ) : ℂ) ^ (2 * z) * (F.Φ u : ℂ) := integral_indicator measurableSet_Icc

end
end C1Frame

/-- Exact 4D-to-1D pushforward reduction of `zetaBall s wStar δ z` at any `w* ∈ C_1`:
there exists a bounded measurable pushforward density `Φ : ℝ → ℝ` with `Φ 0 > 0`,
Lipschitz at `0` on `[-η, η]`, such that for every `z : ℂ` with `-(1/2) < z.re`,
`zetaBall s wStar δ z = 2^(-z) * ∫ u in Icc (-M) M, |u|^(2z) * Φ u`. -/
lemma scalar_C1_pushforward_density
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {wStar : (ℝ × ℝ) × (ℝ × ℝ)}
    (hC1 : wStar.1.1 * wStar.2.1 + wStar.1.2 * wStar.2.2 = s)
    (hδ_small : δ ≤ Real.sqrt (wStar.1.1 ^ 2 + wStar.1.2 ^ 2 + wStar.2.1 ^ 2 + wStar.2.2 ^ 2) / 8) :
    ∃ (M η C₀ L : ℝ) (Φ : ℝ → ℝ),
      0 < η ∧ η ≤ M ∧ 0 ≤ L ∧ Measurable Φ ∧
      (∀ u, |Φ u| ≤ C₀) ∧ 0 < Φ 0 ∧
      (∀ u ∈ Icc (-η) η, |Φ u - Φ 0| ≤ L * |u|) ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re →
        zetaBall s wStar δ z =
          ((2 : ℝ) : ℂ) ^ (-z) * (∫ u in Icc (-M) M, ((|u| : ℝ) : ℂ) ^ (2 * z) * (Φ u : ℂ))) := by
  set gSq : ℝ := wStar.1.1 ^ 2 + wStar.1.2 ^ 2 + wStar.2.1 ^ 2 + wStar.2.2 ^ 2
  have h2s_le : 2 * s ≤ gSq := by
    have hsq : 0 ≤ (wStar.1.1 - wStar.2.1) ^ 2 + (wStar.1.2 - wStar.2.2) ^ 2 := by positivity
    dsimp only [gSq]; linarith
  have hgSq_pos : 0 < gSq := by linarith
  set G : ℝ := Real.sqrt gSq
  have hG_pos : 0 < G := Real.sqrt_pos.mpr hgSq_pos
  have hG_sq : G ^ 2 = gSq := Real.sq_sqrt (le_of_lt hgSq_pos)
  have h8δG : 8 * δ ≤ G := by linarith
  let v : (ℝ × ℝ) × (ℝ × ℝ) := ((wStar.2.1 / G, wStar.2.2 / G), (wStar.1.1 / G, wStar.1.2 / G))
  have hv : v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1 := by
    dsimp only [v]
    have hGne : G ≠ 0 := ne_of_gt hG_pos
    field_simp
    linarith [hG_sq]
  let F : C1Frame :=
    { s, δ, gSq, G, wStar, v, U := quatRot4Equiv hv,
      hs, hδ, hC1, h2s_le, hgSq_pos, hG_pos, hG_sq, h8δG, hv_eq := rfl,
      hU_mp := measurePreserving_quatRot4 hv,
      hU_norm := by
        intro p
        have h := quatRot4_norm_sq hv p
        change (quatRot4Equiv hv p).1.1 ^ 2 + (quatRot4Equiv hv p).1.2 ^ 2 +
          (quatRot4Equiv hv p).2.1 ^ 2 + (quatRot4Equiv hv p).2.2 ^ 2 =
          p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 at h
        linarith
      hU_e1 := by
        change quatRot4Lin v (1, (0, 0, 0)) = v
        dsimp [quatRot4Lin]
        refine Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring))
      hlin_eq := by
        intro p
        have hinv := congr_arg Prod.fst (quatRot4_left_inv hv p)
        change v.1.1 * (quatRot4Equiv hv p).1.1 + v.1.2 * (quatRot4Equiv hv p).1.2 +
          v.2.1 * (quatRot4Equiv hv p).2.1 + v.2.2 * (quatRot4Equiv hv p).2.2 = p.1 at hinv
        have hmul := congr_arg (fun x => G * x) hinv
        dsimp only [v] at hmul
        have hGne : G ≠ 0 := ne_of_gt hG_pos
        calc (quatRot4Equiv hv p).1.1 * wStar.2.1 + (quatRot4Equiv hv p).1.2 * wStar.2.2 +
              (quatRot4Equiv hv p).2.1 * wStar.1.1 + (quatRot4Equiv hv p).2.2 * wStar.1.2
            = G * (wStar.2.1 / G * (quatRot4Equiv hv p).1.1 + wStar.2.2 / G * (quatRot4Equiv hv p).1.2 +
                wStar.1.1 / G * (quatRot4Equiv hv p).2.1 + wStar.1.2 / G * (quatRot4Equiv hv p).2.2) := by field_simp
          _ = G * p.1 := hmul }
  exact ⟨F.M, F.η, F.C₀, F.L, F.Φ, F.hη_pos, F.hηM, F.hL_nn, F.hΦ_meas, F.hΦ_bd, F.hΦ_pos, F.hΦ_lip,
    fun z hz => F.hzeta_eq hz⟩

/-- **Unconditional Zeta-Pole Theorem at Every Fiber Point `w* ∈ C_1`** (closes `A7-ZETA-BRIDGE`
at the global minimum rung `C_1` of MAIS-O7 directly under MAIS-A7 Definition 2.1):
for every `s > 0`, every `w* = (a*, b*) ∈ C_1` (`a* · b* = s`), and every radius
`0 < δ ≤ ‖(a*, b*)‖₂ / 8`, the local zeta integral `zetaBall s w* δ z` admits a meromorphic
continuation `Ztilde` to `{Re(z) > -1}` that:
1. agrees identically with `zetaBall s w* δ z` on `{Re(z) > -1/2}`,
2. is holomorphic on `{Re(z) > -1/2}` (zero poles in `{Re(z) > -1/2}`),
3. has an exact simple pole (`meromorphicOrderAt = -1`) at `z = -1/2`, and
4. has strictly positive real residue `res > 0` at `z = -1/2`.
Hence `(λ(w*), m(w*)) = (1/2, 1)` unconditionally at every `w* ∈ C_1`. -/
theorem scalar_C1_zeta_meromorphic_pole_half
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {wStar : (ℝ × ℝ) × (ℝ × ℝ)}
    (hC1 : wStar.1.1 * wStar.2.1 + wStar.1.2 * wStar.2.2 = s)
    (hδ_small : δ ≤ Real.sqrt (wStar.1.1 ^ 2 + wStar.1.2 ^ 2 + wStar.2.1 ^ 2 + wStar.2.2 ^ 2) / 8) :
    ∃ (Ztilde : ℂ → ℂ) (res : ℝ),
      0 < res ∧
      (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → Ztilde z = zetaBall s wStar δ z) ∧
      DifferentiableOn ℂ Ztilde {z : ℂ | -(1 / 2 : ℝ) < z.re} ∧
      MeromorphicAt Ztilde (-(1 / 2 : ℂ)) ∧
      meromorphicOrderAt Ztilde (-(1 / 2 : ℂ)) = (-1 : ℤ) ∧
      Filter.Tendsto (fun z : ℂ => (z + (1 / 2 : ℂ)) * Ztilde z)
        (𝓝[≠] (-(1 / 2 : ℂ))) (𝓝 (res : ℂ)) := by
  obtain ⟨M, η, C₀, L, Φ, hη_pos, hηM, hL_nn, hΦ_meas, hΦ_bd, hΦ_pos, hΦ_lip, hZ_eq⟩ :=
    scalar_C1_pushforward_density hs hδ hC1 hδ_small
  obtain ⟨N, hN_holo, hN_val, hN_eq⟩ :=
    zeta_1d_lipschitz_density_pole_half hη_pos hηM hL_nn hΦ_meas hΦ_bd hΦ_lip
  let Ztilde (z : ℂ) : ℂ := ((2 : ℝ) : ℂ) ^ (-z) * N z / (2 * z + 1)
  let res : ℝ := Real.sqrt 2 * Φ 0
  have hres_pos : 0 < res := mul_pos (Real.sqrt_pos.mpr two_pos) hΦ_pos
  have h2_ne : ((2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt two_pos)
  have hpow2_holo : Differentiable ℂ (fun z : ℂ => ((2 : ℝ) : ℂ) ^ (-z)) := fun z =>
    ((hasDerivAt_id z).neg.const_cpow (Or.inl h2_ne)).differentiableAt
  have hopen_m1 : IsOpen {z : ℂ | (-1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem_m1 : (-(1 / 2 : ℂ)) ∈ {z : ℂ | (-1 : ℝ) < z.re} := by
    change (-1 : ℝ) < (-(1 / 2 : ℂ)).re; norm_num
  have hN_an : AnalyticAt ℂ N (-(1 / 2 : ℂ)) :=
    hN_holo.analyticAt (hopen_m1.mem_nhds hmem_m1)
  have hpow2_an : AnalyticAt ℂ (fun z : ℂ => ((2 : ℝ) : ℂ) ^ (-z)) (-(1 / 2 : ℂ)) :=
    hpow2_holo.differentiableOn.analyticAt Filter.univ_mem
  have hnum_an : AnalyticAt ℂ (fun z : ℂ => ((2 : ℝ) : ℂ) ^ (-z) * N z / 2) (-(1 / 2 : ℂ)) :=
    (hpow2_an.mul hN_an).div analyticAt_const two_ne_zero
  have hpow2_val : ((2 : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ))) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt two_pos)]
    congr 1; push_cast; ring
  have hnum_val : ((2 : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ))) * N (-(1 / 2 : ℂ)) / 2 = (res : ℂ) := by
    rw [hpow2_val, hN_val]; dsimp only [res]; push_cast; ring
  have hnum_ne0 : ((2 : ℝ) : ℂ) ^ (-(-(1 / 2 : ℂ))) * N (-(1 / 2 : ℂ)) / 2 ≠ 0 := by
    rw [hnum_val]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hres_pos)
  have hZ_rep : ∀ z : ℂ, Ztilde z = (z - (-(1 / 2 : ℂ))) ^ (-1 : ℤ) * (((2 : ℝ) : ℂ) ^ (-z) * N z / 2) := by
    intro z; dsimp only [Ztilde]
    rw [zpow_neg_one, sub_neg_eq_add]
    have h2 : 2 * z + 1 = 2 * (z + 1 / 2) := by ring
    rw [h2, div_eq_mul_inv, mul_inv]; ring
  have hZ_mero : MeromorphicAt Ztilde (-(1 / 2 : ℂ)) := by
    have ha : MeromorphicAt (fun z : ℂ => (z - (-(1 / 2 : ℂ))) ^ (-1 : ℤ)) (-(1 / 2 : ℂ)) :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.zpow (-1)
    have hb : MeromorphicAt (fun z : ℂ => ((2 : ℝ) : ℂ) ^ (-z) * N z / 2) (-(1 / 2 : ℂ)) :=
      hnum_an.meromorphicAt
    exact (ha.mul hb).congr (Filter.Eventually.of_forall fun z => (hZ_rep z).symm)
  have hZ_ord : meromorphicOrderAt Ztilde (-(1 / 2 : ℂ)) = (-1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hZ_mero]
    refine ⟨fun z => ((2 : ℝ) : ℂ) ^ (-z) * N z / 2, hnum_an, hnum_ne0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [smul_eq_mul]; exact hZ_rep z
  have hZ_tendsto : Filter.Tendsto (fun z : ℂ => (z + (1 / 2 : ℂ)) * Ztilde z)
      (𝓝[≠] (-(1 / 2 : ℂ))) (𝓝 (res : ℂ)) := by
    have hev : (fun z : ℂ => (z + (1 / 2 : ℂ)) * Ztilde z) =ᶠ[𝓝[≠] (-(1 / 2 : ℂ))]
        (fun z : ℂ => ((2 : ℝ) : ℂ) ^ (-z) * N z / 2) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzne : z ≠ -(1 / 2 : ℂ) := hz
      have hne : z + (1 / 2 : ℂ) ≠ 0 := by
        intro h; apply hzne; linear_combination h
      rw [hZ_rep z, zpow_neg_one, sub_neg_eq_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [← hnum_val]
    exact (hnum_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  refine ⟨Ztilde, res, hres_pos, ?_, ?_, hZ_mero, hZ_ord, hZ_tendsto⟩
  · -- Agreement with zetaBall on {Re(z) > -1/2}
    intro z hz
    rw [hZ_eq z hz, hN_eq z hz]; dsimp only [Ztilde]; ring
  · -- DifferentiableOn on {Re(z) > -1/2}
    intro z hz
    change -(1 / 2 : ℝ) < z.re at hz
    have h2z1_ne : 2 * z + 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    have hN_at : DifferentiableAt ℂ N z :=
      (hN_holo z (by change (-1 : ℝ) < z.re; linarith)).differentiableAt
        (hopen_m1.mem_nhds (by change (-1 : ℝ) < z.re; linarith))
    have hden : DifferentiableAt ℂ (fun w : ℂ => 2 * w + 1) z :=
      ((differentiableAt_id.const_mul 2).add (differentiableAt_const 1))
    exact (((hpow2_holo z).mul hN_at).div hden h2z1_ne).differentiableWithinAt

/-- **Unconditional Refutation of MAIS-A7 Conjecture 3.10 Directly Under Definition 2.1**:
For the 2-layer scalar linear network (`M = N = r = 1, H = 2`) with any target `s > 0`:
1. The two critical rungs are `C_0 = {((0, 0), (0, 0))}` (loss `L_0 = s² / 2`) and
   `C_1 = {(a, b) | a · b = s}` (nonempty, loss `L_1 = 0 < L_0`).
2. At `C_0`, for every `0 < δ < √(2s)`, `zetaBall s 0 δ` is holomorphic on `{Re(z) > -1}` and has
   an exact simple pole (`meromorphicOrderAt = -1`) at `z = -1` with positive residue `2π²δ²/s > 0`,
   giving `(λ_0, m_0) = (1, 1)` attained.
3. At EVERY `w* ∈ C_1`, for every `0 < δ ≤ ‖w*‖₂ / 8`, `zetaBall s w* δ` is holomorphic on
   `{Re(z) > -1/2}` and has an exact simple pole (`meromorphicOrderAt = -1`) at `z = -1/2` with
   strictly positive real residue, giving `(λ(w*), m(w*)) = (1/2, 1)` at every `w* ∈ C_1`
   and hence `(λ_1, m_1) = (1/2, 1)` attained.
Therefore `L_0 > L_1` while `λ_0 = 1 > 1/2 = λ_1`, strictly refuting Conjecture 3.10 with zero
unproved analytic bridges (`A7-ZETA-BRIDGE` eliminated). -/
theorem conjecture_3_10_refuted_unconditional_zeta {s : ℝ} (hs : 0 < s) :
    -- (1) Loss strictly decreases from C_0 to C_1
    scalarLoss s (0, 0) (0, 0) > 0 ∧
    (∃ wStar : (ℝ × ℝ) × (ℝ × ℝ), wStar.1.1 * wStar.2.1 + wStar.1.2 * wStar.2.2 = s ∧
      scalarLoss s wStar.1 wStar.2 = 0) ∧
    -- (2) At C_0 = {(0,0)}, exact simple pole at z = -1 (λ_0 = 1, m_0 = 1)
    (∀ δ : ℝ, 0 < δ → δ ^ 2 < 2 * s →
      (∀ z : ℂ, -1 < z.re → zetaOriginCont s δ z = zetaBall s ((0, 0), (0, 0)) δ z) ∧
      DifferentiableOn ℂ (zetaOriginCont s δ) {z : ℂ | (-1 : ℝ) < z.re} ∧
      meromorphicOrderAt (zetaOriginCont s δ) (-1 : ℂ) = (-1 : ℤ) ∧
      Filter.Tendsto (fun z : ℂ => (z + 1) * zetaOriginCont s δ z)
        (𝓝[≠] (-1 : ℂ)) (𝓝 (((2 * Real.pi ^ 2 * δ ^ 2 / s : ℝ) : ℂ)))) ∧
    -- (3) At EVERY w* ∈ C_1, exact simple pole at z = -1/2 (λ(w*) = 1/2, m(w*) = 1)
    (∀ wStar : (ℝ × ℝ) × (ℝ × ℝ), wStar.1.1 * wStar.2.1 + wStar.1.2 * wStar.2.2 = s →
      ∀ δ : ℝ, 0 < δ →
        δ ≤ Real.sqrt (wStar.1.1 ^ 2 + wStar.1.2 ^ 2 + wStar.2.1 ^ 2 + wStar.2.2 ^ 2) / 8 →
        ∃ (Ztilde : ℂ → ℂ) (res : ℝ),
          0 < res ∧
          (∀ z : ℂ, -(1 / 2 : ℝ) < z.re → Ztilde z = zetaBall s wStar δ z) ∧
          DifferentiableOn ℂ Ztilde {z : ℂ | -(1 / 2 : ℝ) < z.re} ∧
          meromorphicOrderAt Ztilde (-(1 / 2 : ℂ)) = (-1 : ℤ) ∧
          Filter.Tendsto (fun z : ℂ => (z + (1 / 2 : ℂ)) * Ztilde z)
            (𝓝[≠] (-(1 / 2 : ℂ))) (𝓝 (res : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [scalarLoss]; ring_nf; positivity
  · refine ⟨((Real.sqrt s, 0), (Real.sqrt s, 0)), ?_, ?_⟩
    · simp [Real.mul_self_sqrt (le_of_lt hs)]
    · simp [scalarLoss, Real.mul_self_sqrt (le_of_lt hs)]
  · intro δ hδ hδs
    have hpole := zeta_origin_exact_simple_pole hs hδ hδs
    exact ⟨fun z hz => zetaOriginCont_eq_zetaBall hs hδ hδs hz,
      hpole.2.1, hpole.2.2.2.1, hpole.2.2.2.2⟩
  · intro wStar hC1 δ hδ hδs
    obtain ⟨Ztilde, res, hres, heq, hholo, _, hord, htend⟩ :=
      scalar_C1_zeta_meromorphic_pole_half hs hδ hC1 hδs
    exact ⟨Ztilde, res, hres, heq, hholo, hord, htend⟩

#print axioms gmLambda_strict_opposing_staircase
#print axioms gmLambda_step_sharp
#print axioms conjecture_3_10_complete_trichotomy
#print axioms conjecture_3_10_refuted_unconditional_zeta

end MAIS_O7

import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# MAIS-O67: Exact Closed-Form Generic Learning Coefficient and Multiplicity
# for One-Head Softmax Attention

Lean 4.33.0 component results for MAIS-O67 and MAIS-O66: centering, separation,
absorption inequalities, dimension counts, determinant and gap identities,
optimization and branch arithmetic. The proof note constructs the analytic
coordinates and proves the integral comparisons and face dimensions.

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
-/

namespace MAIS_O67

noncomputable section

open Finset BigOperators

/-! ## Part 1: Exact `T`-Invariance, Score-Centering, and Block-Absorption Algebra -/

/-- Exact variance identity: `∑ b, (s b - s̄)^2 = ∑ b, (s b)^2 - v * s̄^2`. -/
lemma sum_sq_sub_mean {v : ℕ} (hv : 0 < v) (s : Fin v → ℝ) :
    let m : ℝ := (∑ b : Fin v, s b) / (v : ℝ)
    ∑ b : Fin v, (s b - m) ^ 2 = (∑ b : Fin v, (s b) ^ 2) - (v : ℝ) * m ^ 2 := by
  intro m
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  have hsum : ∑ b : Fin v, s b = (v : ℝ) * m := by
    dsimp [m]; field_simp [hv0]
  calc
    ∑ b : Fin v, (s b - m) ^ 2
        = ∑ b : Fin v, ((s b) ^ 2 - 2 * m * s b + m ^ 2) := by
          refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = (∑ b : Fin v, (s b) ^ 2) - 2 * m * (∑ b : Fin v, s b) + (v : ℝ) * m ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, Finset.card_univ]
    _ = (∑ b : Fin v, (s b) ^ 2) - (v : ℝ) * m ^ 2 := by
          rw [hsum]; ring

/-- Exact score-centering decomposition for a fixed query token `a`:
    `∑ b, (s b - s a)^2 = ∑ b, (s b - s̄)^2 + v * (s a - s̄)^2`. -/
theorem score_centering_eq {v : ℕ} (hv : 0 < v) (s : Fin v → ℝ) (a : Fin v) :
    let m : ℝ := (∑ b : Fin v, s b) / (v : ℝ)
    ∑ b : Fin v, (s b - s a) ^ 2 =
      (∑ b : Fin v, (s b - m) ^ 2) + (v : ℝ) * (s a - m) ^ 2 := by
  intro m
  have hv0 : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  have hzero : ∑ b : Fin v, (s b - m) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]; field_simp [hv0]; ring
  calc
    ∑ b : Fin v, (s b - s a) ^ 2
        = ∑ b : Fin v, ((s b - m) - (s a - m)) ^ 2 := by
          refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = ∑ b : Fin v, ((s b - m) ^ 2 - 2 * (s a - m) * (s b - m) + (s a - m) ^ 2) := by
          refine Finset.sum_congr rfl fun b _ => ?_; ring
    _ = (∑ b : Fin v, (s b - m) ^ 2) - 2 * (s a - m) * (∑ b : Fin v, (s b - m))
        + (v : ℝ) * (s a - m) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          simp [Finset.sum_const, Finset.card_univ]
    _ = (∑ b : Fin v, (s b - m) ^ 2) + (v : ℝ) * (s a - m) ^ 2 := by
          rw [hzero]; ring

/-- Two-sided norm comparability between row score differences `s b - s a`
    and the centered row projection `s P`:
    `‖s P‖^2 ≤ ∑ b, (s b - s a)^2 ≤ (v + 1) * ‖s P‖^2`. -/
theorem score_centering_two_sided {v : ℕ} (hv : 0 < v) (s : Fin v → ℝ) (a : Fin v) :
    let m : ℝ := (∑ b : Fin v, s b) / (v : ℝ)
    (∑ b : Fin v, (s b - m) ^ 2) ≤ (∑ b : Fin v, (s b - s a) ^ 2) ∧
    (∑ b : Fin v, (s b - s a) ^ 2) ≤ ((v : ℝ) + 1) * (∑ b : Fin v, (s b - m) ^ 2) := by
  intro m
  have heq := score_centering_eq hv s a
  have hsingle : (s a - m) ^ 2 ≤ ∑ b : Fin v, (s b - m) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (s b - m)) (Finset.mem_univ a)
  have hv_nonneg : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
  constructor
  · rw [heq]
    have : 0 ≤ (v : ℝ) * (s a - m) ^ 2 := mul_nonneg hv_nonneg (sq_nonneg _)
    linarith
  · rw [heq]
    have : (v : ℝ) * (s a - m) ^ 2 ≤ (v : ℝ) * ∑ b : Fin v, (s b - m) ^ 2 :=
      mul_le_mul_of_nonneg_left hsingle hv_nonneg
    linarith

/-- Two-token context separation bound: for any `p, p₀ ∈ [0, 1]` and centered value vectors
    `Va, Vb, Va₀, Vb₀ : Fin v → ℝ`, letting `ℓ c = (1 - p) * Va c + p * Vb c` and
    `ℓ₀ c = (1 - p₀) * Va₀ c + p₀ * Vb₀ c`, we have
    `(p - p₀)^2 * ∑ c, (Vb₀ c - Va₀ c)^2 ≤ 3 * ∑ c, (ℓ c - ℓ₀ c)^2 + 3 * ∑ c, (Va c - Va₀ c)^2 + 3 * ∑ c, (Vb c - Vb₀ c)^2`. -/
theorem two_token_separation_bound {v : ℕ} (p p₀ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Va Vb Va₀ Vb₀ : Fin v → ℝ) :
    let ℓ : Fin v → ℝ := fun c => (1 - p) * Va c + p * Vb c
    let ℓ₀ : Fin v → ℝ := fun c => (1 - p₀) * Va₀ c + p₀ * Vb₀ c
    (p - p₀) ^ 2 * (∑ c : Fin v, (Vb₀ c - Va₀ c) ^ 2) ≤
      3 * (∑ c : Fin v, (ℓ c - ℓ₀ c) ^ 2)
      + 3 * (∑ c : Fin v, (Va c - Va₀ c) ^ 2)
      + 3 * (∑ c : Fin v, (Vb c - Vb₀ c) ^ 2) := by
  intro ℓ ℓ₀
  rw [Finset.mul_sum]
  -- Move the constants inside each sum and prove coordinatewise
  have hcoord : ∀ c : Fin v,
      (p - p₀) ^ 2 * (Vb₀ c - Va₀ c) ^ 2 ≤
        3 * (ℓ c - ℓ₀ c) ^ 2 + 3 * (Va c - Va₀ c) ^ 2 + 3 * (Vb c - Vb₀ c) ^ 2 := by
    intro c
    have hid : (p - p₀) * (Vb₀ c - Va₀ c) =
        (ℓ c - ℓ₀ c) - (1 - p) * (Va c - Va₀ c) - p * (Vb c - Vb₀ c) := by
      dsimp only [ℓ, ℓ₀]; ring
    have hcs : ∀ x y z : ℝ, (x - y - z) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 := by
      intro x y z
      nlinarith [sq_nonneg (x + y), sq_nonneg (x + z), sq_nonneg (y - z)]
    have h1 : (p - p₀) ^ 2 * (Vb₀ c - Va₀ c) ^ 2 = ((p - p₀) * (Vb₀ c - Va₀ c)) ^ 2 := by ring
    rw [h1, hid]
    have h2 := hcs (ℓ c - ℓ₀ c) ((1 - p) * (Va c - Va₀ c)) (p * (Vb c - Vb₀ c))
    have h1mp_sq : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hp_sq : p ^ 2 ≤ 1 := by nlinarith
    have h3 : ((1 - p) * (Va c - Va₀ c)) ^ 2 ≤ (Va c - Va₀ c) ^ 2 := by
      have : ((1 - p) * (Va c - Va₀ c)) ^ 2 = (1 - p) ^ 2 * (Va c - Va₀ c) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (Va c - Va₀ c)]
    have h4 : (p * (Vb c - Vb₀ c)) ^ 2 ≤ (Vb c - Vb₀ c) ^ 2 := by
      have : (p * (Vb c - Vb₀ c)) ^ 2 = p ^ 2 * (Vb c - Vb₀ c) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (Vb c - Vb₀ c)]
    linarith
  calc
    ∑ c : Fin v, (p - p₀) ^ 2 * (Vb₀ c - Va₀ c) ^ 2
        ≤ ∑ c : Fin v, (3 * (ℓ c - ℓ₀ c) ^ 2 + 3 * (Va c - Va₀ c) ^ 2 + 3 * (Vb c - Vb₀ c) ^ 2) :=
          Finset.sum_le_sum fun c _ => hcoord c
    _ = 3 * (∑ c : Fin v, (ℓ c - ℓ₀ c) ^ 2)
        + 3 * (∑ c : Fin v, (Va c - Va₀ c) ^ 2)
        + 3 * (∑ c : Fin v, (Vb c - Vb₀ c) ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Bi-Lipschitz triangular block-absorption inequality:
    for `u, v, e, M ≥ 0` with `|e - v| ≤ M * u` (modeling `e = v + A u` with `‖A‖ ≤ M`),
    `u^2 + e^2` is two-sided comparable to `u^2 + v^2` with explicit constants
    `(1 + 2 * M^2)` and `1 / (2 * (1 + M^2))`. -/
theorem triangular_absorption_bounds {u v e M : ℝ} (hv : 0 ≤ v) (he : 0 ≤ e)
    (h1 : e ≤ v + M * u) (h2 : v ≤ e + M * u) :
    u ^ 2 + e ^ 2 ≤ (1 + 2 * M ^ 2) * u ^ 2 + 2 * v ^ 2 ∧
    u ^ 2 + v ^ 2 ≤ (1 + 2 * M ^ 2) * u ^ 2 + 2 * e ^ 2 := by
  constructor
  · have hsq : e ^ 2 ≤ (v + M * u) ^ 2 := by
      simpa [sq] using mul_self_le_mul_self he h1
    nlinarith [sq_nonneg (v - M * u)]
  · have hsq : v ^ 2 ≤ (e + M * u) ^ 2 := by
      simpa [sq] using mul_self_le_mul_self hv h2
    nlinarith [sq_nonneg (e - M * u)]

/-- Exact regular coordinate count and full parameter space decomposition for `1 ≤ k ≤ v - 1`. -/
theorem regular_and_total_dimension_count (v k r : ℕ) (hk : k ≤ v - 1) (h1 : 1 ≤ v) :
    k * (v - 1) + (v - k) * k + k ^ 2 = k * (2 * v - 1) ∧
    (k * (2 * v - 1))
      + ((v - k) * r + r * (v - 1 - k) + r * k + k * r + r ^ 2)
      + (k ^ 2 + 2 * k * r + k + r)
      = v * (k + r) + (k + r) ^ 2 + (k + r) * v := by
  have hkv : k ≤ v := by omega
  have h2v : 1 ≤ 2 * v := by omega
  constructor
  · zify [hk, hkv, h1, h2v]; ring
  · zify [hk, hkv, h1, h2v]; ring

/-! ## Part 2: Conditional-Volume Algebra (Vandermonde Dyadic Gap & Rank-1 Expansion) -/

/-- Exact dyadic Vandermonde lower bound: scaling singular values `x_i ↦ 2^{-i} x_i`
    separates every ordered pair `x_i ≥ x_j ≥ 0` (`i < j`) by at least `3/4` of `(2^{-i} x_i)^2`. -/
theorem vandermonde_dyadic_gap {i j : ℕ} (hij : i < j) {xi xj : ℝ}
    (hxj : 0 ≤ xj) (hle : xj ≤ xi) :
    ((2 : ℝ)⁻¹ ^ i * xi) ^ 2 - ((2 : ℝ)⁻¹ ^ j * xj) ^ 2 ≥
      (3 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ i * xi) ^ 2 := by
  have hpow : ((2 : ℝ)⁻¹ ^ j) ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i) := by
    have hj : i + 1 ≤ j := hij
    have h1 : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hj
    rw [pow_succ'] at h1
    exact h1
  have hprod : (2 : ℝ)⁻¹ ^ j * xj ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i * xi) := by
    have h1 : (2 : ℝ)⁻¹ ^ j * xj ≤ ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ i) * xi :=
      mul_le_mul hpow hle hxj (by positivity)
    linarith
  have hsq : ((2 : ℝ)⁻¹ ^ j * xj) ^ 2 ≤ ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i * xi)) ^ 2 := by
    have ha : 0 ≤ (2 : ℝ)⁻¹ ^ j * xj := by positivity
    nlinarith
  nlinarith

/-- Exact rank-one Matrix Determinant Lemma expansion for `H(z) = det(I + z (diag(x^2) + b^T b))`:
    every summand in the expanded polynomial is manifestly nonnegative for `z ≥ 0`. -/
theorem rank_one_det_expansion {p : ℕ} (z : ℝ) (hz : 0 ≤ z)
    (x y : Fin p → ℝ) (ystar : ℝ) :
    (∏ i : Fin p, (1 + z * (x i) ^ 2)) *
      (1 + (∑ j : Fin p, z * (y j) ^ 2 / (1 + z * (x j) ^ 2)) + z * ystar ^ 2)
    = (∏ i : Fin p, (1 + z * (x i) ^ 2))
      + (∑ j : Fin p, z * (y j) ^ 2 * ∏ i ∈ Finset.univ.erase j, (1 + z * (x i) ^ 2))
      + z * ystar ^ 2 * (∏ i : Fin p, (1 + z * (x i) ^ 2)) := by
  have hpos : ∀ j : Fin p, (1 + z * (x j) ^ 2) ≠ 0 := fun j => by
    have : 0 ≤ z * (x j) ^ 2 := mul_nonneg hz (sq_nonneg _)
    linarith
  rw [mul_add, mul_add, mul_one, Finset.mul_sum]
  have hterm : ∀ j : Fin p,
      (∏ i : Fin p, (1 + z * (x i) ^ 2)) * (z * (y j) ^ 2 / (1 + z * (x j) ^ 2))
      = z * (y j) ^ 2 * ∏ i ∈ Finset.univ.erase j, (1 + z * (x i) ^ 2) := by
    intro j
    have hsplit : ∏ i : Fin p, (1 + z * (x i) ^ 2) =
        (1 + z * (x j) ^ 2) * ∏ i ∈ Finset.univ.erase j, (1 + z * (x i) ^ 2) :=
      (Finset.mul_prod_erase Finset.univ (fun i => 1 + z * (x i) ^ 2) (Finset.mem_univ j)).symm
    rw [hsplit]
    have hj := hpos j
    field_simp [hj]
  simp_rw [hterm]
  ring

theorem rank_one_det_nonneg_terms {p : ℕ} (z : ℝ) (hz : 0 ≤ z)
    (x y : Fin p → ℝ) (ystar : ℝ) :
    0 ≤ (∏ i : Fin p, (1 + z * (x i) ^ 2)) ∧
    (∀ j : Fin p, 0 ≤ z * (y j) ^ 2 * ∏ i ∈ Finset.univ.erase j, (1 + z * (x i) ^ 2)) ∧
    0 ≤ z * ystar ^ 2 * (∏ i : Fin p, (1 + z * (x i) ^ 2)) := by
  have hfac : ∀ i : Fin p, 0 ≤ 1 + z * (x i) ^ 2 := fun i => by
    have : 0 ≤ z * (x i) ^ 2 := mul_nonneg hz (sq_nonneg _)
    linarith
  refine ⟨Finset.prod_nonneg fun i _ => hfac i, fun j => ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg hz (sq_nonneg _)) (Finset.prod_nonneg fun i _ => hfac i)
  · exact mul_nonneg (mul_nonneg hz (sq_nonneg _)) (Finset.prod_nonneg fun i _ => hfac i)

/-! ## Part 3: The Master Piecewise-Linear Program `F_{k,s,r}` — Universal Closed Form -/

/-- Positive part `u_+ = max(0, u)`. -/
def posPart (u : ℝ) : ℝ := max 0 u

lemma posPart_nonneg (u : ℝ) : 0 ≤ posPart u := le_max_left 0 u
lemma le_posPart (u : ℝ) : u ≤ posPart u := le_max_right 0 u
lemma posPart_eq_of_nonneg {u : ℝ} (h : 0 ≤ u) : posPart u = u := max_eq_right h
lemma posPart_eq_zero_of_nonpos {u : ℝ} (h : u ≤ 0) : posPart u = 0 := max_eq_left h

/-- Constructive finite maximum of a base value and a `Fin p`-indexed family. -/
def finMax {p : ℕ} (base : ℝ) (f : Fin p → ℝ) : ℝ :=
  Finset.univ.fold max base f

lemma le_finMax_base {p : ℕ} (base : ℝ) (f : Fin p → ℝ) : base ≤ finMax base f := by
  unfold finMax
  suffices ∀ S : Finset (Fin p), base ≤ S.fold max base f from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

lemma le_finMax_of_mem {p : ℕ} (base : ℝ) (f : Fin p → ℝ) (j : Fin p) :
    f j ≤ finMax base f := by
  unfold finMax
  suffices ∀ S : Finset (Fin p), j ∈ S → f j ≤ S.fold max base f from this Finset.univ (Finset.mem_univ j)
  intro S hj
  induction S using Finset.induction_on with
  | empty => simp at hj
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact le_max_left _ _
    · exact le_trans (ih hjs) (le_max_right _ _)

lemma finMax_le_iff {p : ℕ} (base : ℝ) (f : Fin p → ℝ) (M : ℝ) :
    finMax base f ≤ M ↔ base ≤ M ∧ ∀ j : Fin p, f j ≤ M := by
  constructor
  · intro h
    exact ⟨le_trans (le_finMax_base base f) h, fun j => le_trans (le_finMax_of_mem base f j) h⟩
  · rintro ⟨hb, hf⟩
    unfold finMax
    suffices ∀ S : Finset (Fin p), S.fold max base f ≤ M from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simpa
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a) ih

/-- The log-determinant exponent `D(c)` from the rank-one expansion of `H(z)`. -/
def D_val {p : ℕ} (hasStar : Bool) (A B : Fin p → ℝ) (Bstar c : ℝ) : ℝ :=
  let sumH : ℝ := ∑ i : Fin p, posPart (c - A i)
  let base : ℝ := if hasStar then max sumH (c - Bstar + sumH) else sumH
  finMax base (fun m : Fin p => c - B m + ∑ i ∈ Finset.univ.erase m, posPart (c - A i))

lemma sumH_le_D_val {p : ℕ} (hasStar : Bool) (A B : Fin p → ℝ) (Bstar c : ℝ) :
    (∑ i : Fin p, posPart (c - A i)) ≤ D_val hasStar A B Bstar c := by
  unfold D_val
  refine le_trans ?_ (le_finMax_base _ _)
  cases hasStar <;> simp

lemma Bm_branch_le_D_val {p : ℕ} (hasStar : Bool) (A B : Fin p → ℝ) (Bstar c : ℝ) (m : Fin p) :
    c - B m + (∑ i ∈ Finset.univ.erase m, posPart (c - A i)) ≤ D_val hasStar A B Bstar c := by
  unfold D_val
  exact le_finMax_of_mem _ (fun m => c - B m + ∑ i ∈ Finset.univ.erase m, posPart (c - A i)) m

lemma Bstar_branch_le_D_val {p : ℕ} (A B : Fin p → ℝ) (Bstar c : ℝ) :
    c - Bstar + (∑ i : Fin p, posPart (c - A i)) ≤ D_val true A B Bstar c := by
  unfold D_val
  exact le_trans (le_max_right _ _) (le_finMax_base _ _)

/-- The SVD Jacobian radial weight `w_i = |s - r| + 1 + 2(p - 1 - i)` (0-indexed). -/
def wCoeff (s r : ℕ) (i : Fin (min s r)) : ℝ :=
  ((Int.natAbs ((s : ℤ) - (r : ℤ)) + 1 + 2 * (min s r - 1 - i.val) : ℕ) : ℝ)

lemma wCoeff_eq (s r : ℕ) (i : Fin (min s r)) :
    wCoeff s r i = (s : ℝ) + (r : ℝ) - 1 - 2 * (i.val : ℝ) := by
  unfold wCoeff
  have hi : i.val + 1 ≤ min s r := i.isLt
  have habs : Int.natAbs ((s : ℤ) - (r : ℤ)) + 2 * min s r = s + r := by
    by_cases h : s ≤ r
    · rw [min_eq_left h]
      have h1 : (s : ℤ) - (r : ℤ) ≤ 0 := by omega
      have h2 : (Int.natAbs ((s : ℤ) - (r : ℤ)) : ℤ) = -((s : ℤ) - (r : ℤ)) :=
        Int.ofNat_natAbs_of_nonpos h1
      omega
    · have h' : r ≤ s := Nat.le_of_not_le h
      rw [min_eq_right h']
      have h1 : 0 ≤ (s : ℤ) - (r : ℤ) := by omega
      have h2 : (Int.natAbs ((s : ℤ) - (r : ℤ)) : ℤ) = (s : ℤ) - (r : ℤ) :=
        Int.ofNat_natAbs_of_nonneg h1
      omega
  have hZ : ((Int.natAbs ((s : ℤ) - (r : ℤ)) + 1 + 2 * (min s r - 1 - i.val) : ℕ) : ℤ)
      = (s : ℤ) + (r : ℤ) - 1 - 2 * (i.val : ℤ) := by
    have hsub : 1 + i.val ≤ min s r := by omega
    omega
  have hR : (((Int.natAbs ((s : ℤ) - (r : ℤ)) + 1 + 2 * (min s r - 1 - i.val) : ℕ) : ℤ) : ℝ)
      = (((s : ℤ) + (r : ℤ) - 1 - 2 * (i.val : ℤ) : ℤ) : ℝ) := congrArg (Int.cast : ℤ → ℝ) hZ
  simpa [Int.cast_natCast] using hR

/-- The master piecewise-linear objective `F_{k,s,r}(A, B, B_*)` with `n = s + k`, `p = min(s, r)`. -/
def F_obj (k s r : ℕ) (A B : Fin (min s r) → ℝ) (Bstar : ℝ) : ℝ :=
  let p := min s r
  let hasStar := decide (p < r)
  let n := s + k
  (∑ i : Fin p, wCoeff s r i * A i)
  + (∑ i : Fin p, B i)
  + (if hasStar then ((r - p : ℕ) : ℝ) * Bstar else 0)
  + (n : ℝ) * D_val hasStar A B Bstar 1
  + (k : ℝ) * (∑ i : Fin p, posPart (1 - A i))
  + ∑ j : Fin p, D_val hasStar A B Bstar (1 - A j)

/-- Exact closed-form value of Branch 1 at integer `m ∈ {0, ..., 2p}`:
    `F_1(m) = r(s + 1) + m(m + 2k - 1 - r) / 2`. -/
def F_branch1 (k s r m : ℕ) : ℝ :=
  (r : ℝ) * ((s : ℝ) + 1) + (m : ℝ) * ((m : ℝ) + 2 * (k : ℝ) - 1 - (r : ℝ)) / 2

/-- Exact closed-form value of Branch 2 (for `r > s`) at integer `m ∈ {0, ..., 2s}`:
    `F_2(m) = r s + (s + k) + m(m + 2k + 1 - r) / 2`. -/
def F_branch2 (k s r m : ℕ) : ℝ :=
  (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)) + (m : ℝ) * ((m : ℝ) + 2 * (k : ℝ) + 1 - (r : ℝ)) / 2

/-- Discrete parabola minimum `min_{0 ≤ m ≤ mMax} (base + m(m - t)/2)` in closed form. -/
def parabolaMin (base : ℝ) (t : ℤ) (mMax : ℕ) : ℝ :=
  if t ≤ 0 then base
  else if (2 * (mMax : ℤ)) ≤ t then
    base + (mMax : ℝ) * ((mMax : ℝ) - (t : ℝ)) / 2
  else
    let q : ℤ := t / 2
    if t % 2 = 0 then base - (q : ℝ) ^ 2 / 2
    else base - (q : ℝ) * ((q : ℝ) + 1) / 2

/-- Exact closed-form minimum `f_opt(k, s, r)` of `F_obj` over the cone `C`. -/
def f_opt (k s r : ℕ) : ℝ :=
  let p := min s r
  let f1 := parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * p)
  if s < r then
    let f2 := parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)))
                ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
    min f1 f2
  else f1

/-! ### Step 3.1: Truncation to `0 ≤ B_i ≤ A_i ≤ 1` and `0 ≤ B_* ≤ 1` -/

lemma D_val_trunc_le {p : ℕ} (hasStar : Bool) (A B : Fin p → ℝ) (Bstar c : ℝ)
    (hc : c ≤ 1) :
    let A' : Fin p → ℝ := fun i => min (A i) 1
    let B' : Fin p → ℝ := fun i => min (B i) (A' i)
    let Bstar' : ℝ := min Bstar 1
    D_val hasStar A' B' Bstar' c ≤ D_val hasStar A B Bstar c := by
  intro A' B' Bstar'
  have hH_eq : ∀ i : Fin p, posPart (c - A' i) = posPart (c - A i) := by
    intro i
    dsimp only [A', posPart]
    by_cases h : A i ≤ 1
    · rw [min_eq_left h]
    · push Not at h
      rw [min_eq_right (le_of_lt h)]
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have hsumH : (∑ i : Fin p, posPart (c - A' i)) = (∑ i : Fin p, posPart (c - A i)) :=
    Finset.sum_congr rfl fun i _ => hH_eq i
  have hsumH_erase : ∀ m : Fin p,
      (∑ i ∈ Finset.univ.erase m, posPart (c - A' i)) =
      (∑ i ∈ Finset.univ.erase m, posPart (c - A i)) := fun m =>
    Finset.sum_congr rfl fun i _ => hH_eq i
  unfold D_val
  dsimp only
  rw [finMax_le_iff]
  constructor
  · cases hasStar
    · simp only [Bool.false_eq_true, ↓reduceIte, hsumH]
      exact sumH_le_D_val false A B Bstar c
    · simp only [↓reduceIte, hsumH, max_le_iff]
      refine ⟨sumH_le_D_val true A B Bstar c, ?_⟩
      by_cases h : Bstar ≤ 1
      · dsimp only [Bstar']
        rw [min_eq_left h]
        exact Bstar_branch_le_D_val A B Bstar c
      · push Not at h
        dsimp only [Bstar']
        rw [min_eq_right (le_of_lt h)]
        have h1 : c - 1 + ∑ i : Fin p, posPart (c - A i) ≤ ∑ i : Fin p, posPart (c - A i) := by
          linarith
        exact le_trans h1 (sumH_le_D_val true A B Bstar c)
  · intro m
    rw [hsumH_erase m]
    by_cases h : B m ≤ A' m
    · dsimp only [B']
      rw [min_eq_left h]
      exact Bm_branch_le_D_val hasStar A B Bstar c m
    · push Not at h
      dsimp only [B']
      rw [min_eq_right (le_of_lt h)]
      have h1 : c - A' m ≤ posPart (c - A' m) := le_posPart _
      rw [hH_eq m] at h1
      have h2 : c - A' m + ∑ i ∈ Finset.univ.erase m, posPart (c - A i) ≤
          ∑ i : Fin p, posPart (c - A i) := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => posPart (c - A i)) (Finset.mem_univ m)]
        linarith
      exact le_trans h2 (sumH_le_D_val hasStar A B Bstar c)

lemma D_val_zero_of_nonpos {p : ℕ} (hasStar : Bool) (A B : Fin p → ℝ) (Bstar c : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hBs : 0 ≤ Bstar) (hc : c ≤ 0) :
    D_val hasStar A B Bstar c = 0 := by
  have hH0 : ∀ i : Fin p, posPart (c - A i) = 0 := fun i =>
    posPart_eq_zero_of_nonpos (by linarith [hA i])
  have hsum0 : (∑ i : Fin p, posPart (c - A i)) = 0 := by
    simp [hH0]
  apply le_antisymm
  · unfold D_val; dsimp only
    rw [finMax_le_iff]
    constructor
    · cases hasStar
      · simp [hsum0]
      · simp [hsum0]; linarith
    · intro m
      have : (∑ i ∈ Finset.univ.erase m, posPart (c - A i)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact hH0 i
      rw [this]; linarith [hB m]
  · calc (0 : ℝ) = ∑ i : Fin p, posPart (c - A i) := hsum0.symm
      _ ≤ D_val hasStar A B Bstar c := sumH_le_D_val hasStar A B Bstar c

lemma wCoeff_pos (s r : ℕ) (i : Fin (min s r)) : 0 < wCoeff s r i := by
  unfold wCoeff
  exact Nat.cast_pos.mpr (by omega)

/-- Step 1 (Truncation): Truncating `(A, B, B_*)` to `A'_i = min(A_i, 1)`, `B'_i = min(B_i, A'_i)`,
    `B_*' = min(B_*, 1)` never increases `F_obj`, and strictly decreases it if any coordinate
    exceeds its upper bound. -/
theorem F_truncation_le (k s r : ℕ) (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hBs : 0 ≤ Bstar) :
    let p := min s r
    let A' : Fin p → ℝ := fun i => min (A i) 1
    let B' : Fin p → ℝ := fun i => min (B i) (A' i)
    let Bstar' : ℝ := min Bstar 1
    F_obj k s r A' B' Bstar' ≤ F_obj k s r A B Bstar := by
  intro p A' B' Bstar'
  have hA'_nonneg : ∀ i, 0 ≤ A' i := fun i => le_min (hA i) zero_le_one
  have hB'_nonneg : ∀ i, 0 ≤ B' i := fun i => le_min (hB i) (hA'_nonneg i)
  have hBs'_nonneg : 0 ≤ Bstar' := le_min hBs zero_le_one
  have h1 : ∑ i : Fin p, wCoeff s r i * A' i ≤ ∑ i : Fin p, wCoeff s r i * A i :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt (wCoeff_pos s r i))
  have h2 : ∑ i : Fin p, B' i ≤ ∑ i : Fin p, B i :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  have h3 : (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar' else 0) ≤
            (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar else 0) := by
    by_cases hpr : p < r
    · simp only [hpr, decide_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    · simp [hpr]
  have h4 : (s + k : ℝ) * D_val (decide (p < r)) A' B' Bstar' 1 ≤
            (s + k : ℝ) * D_val (decide (p < r)) A B Bstar 1 :=
    mul_le_mul_of_nonneg_left (D_val_trunc_le _ A B Bstar 1 le_rfl) (by positivity)
  have h5 : ∑ i : Fin p, posPart (1 - A' i) = ∑ i : Fin p, posPart (1 - A i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [A', posPart]
    by_cases h : A i ≤ 1
    · rw [min_eq_left h]
    · push Not at h
      rw [min_eq_right (le_of_lt h), max_eq_left (by linarith), max_eq_left (by linarith)]
  have h6 : ∑ j : Fin p, D_val (decide (p < r)) A' B' Bstar' (1 - A' j) ≤
            ∑ j : Fin p, D_val (decide (p < r)) A B Bstar (1 - A j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : A j ≤ 1
    · have hAj : A' j = A j := min_eq_left hj
      rw [hAj]
      exact D_val_trunc_le _ A B Bstar (1 - A j) (by linarith [hA j])
    · push Not at hj
      have hAj : A' j = 1 := min_eq_right (le_of_lt hj)
      rw [hAj, sub_self, D_val_zero_of_nonpos _ A' B' Bstar' 0 hA'_nonneg hB'_nonneg hBs'_nonneg le_rfl]
      rw [D_val_zero_of_nonpos _ A B Bstar (1 - A j) hA hB hBs (by linarith)]
  dsimp only [p] at h1 h2 h3 h4 h5 h6
  unfold F_obj
  dsimp only
  push_cast
  rw [h5]
  linarith [h1, h2, h3, h4, h6]

/-- Strict truncation: if `F_obj` attains its minimum at `(A, B, B_*)` with `A, B, B_* ≥ 0`,
    then `A_i ≤ 1`, `B_i ≤ A_i`, and (if `p < r`) `B_* ≤ 1`. -/
theorem minimizer_bounds (k s r : ℕ) (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hBs : 0 ≤ Bstar)
    (hmin : ∀ A' B' Bstar', (∀ i, 0 ≤ A' i) → (∀ i, 0 ≤ B' i) → 0 ≤ Bstar' →
      F_obj k s r A B Bstar ≤ F_obj k s r A' B' Bstar') :
    (∀ i, A i ≤ 1) ∧ (∀ i, B i ≤ A i) ∧ (min s r < r → Bstar ≤ 1) := by
  let p := min s r
  let A' : Fin p → ℝ := fun i => min (A i) 1
  let B' : Fin p → ℝ := fun i => min (B i) (A' i)
  let Bstar' : ℝ := min Bstar 1
  have hA'_nn : ∀ i, 0 ≤ A' i := fun i => le_min (hA i) zero_le_one
  have hB'_nn : ∀ i, 0 ≤ B' i := fun i => le_min (hB i) (hA'_nn i)
  have hBs'_nn : 0 ≤ Bstar' := le_min hBs zero_le_one
  have hge := hmin A' B' Bstar' hA'_nn hB'_nn hBs'_nn
  have h1 : ∑ i : Fin p, wCoeff s r i * A' i ≤ ∑ i : Fin p, wCoeff s r i * A i :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt (wCoeff_pos s r i))
  have h2 : ∑ i : Fin p, B' i ≤ ∑ i : Fin p, B i :=
    Finset.sum_le_sum fun i _ => min_le_left _ _
  have h3 : (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar' else 0) ≤
            (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar else 0) := by
    by_cases hpr : p < r
    · simp only [hpr, decide_true, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    · simp [hpr]
  have h4 : (s + k : ℝ) * D_val (decide (p < r)) A' B' Bstar' 1 ≤
            (s + k : ℝ) * D_val (decide (p < r)) A B Bstar 1 :=
    mul_le_mul_of_nonneg_left (D_val_trunc_le _ A B Bstar 1 le_rfl) (by positivity)
  have h5 : ∑ i : Fin p, posPart (1 - A' i) = ∑ i : Fin p, posPart (1 - A i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [A', posPart]
    by_cases h : A i ≤ 1
    · rw [min_eq_left h]
    · push Not at h
      rw [min_eq_right (le_of_lt h), max_eq_left (by linarith), max_eq_left (by linarith)]
  have h6 : ∑ j : Fin p, D_val (decide (p < r)) A' B' Bstar' (1 - A' j) ≤
            ∑ j : Fin p, D_val (decide (p < r)) A B Bstar (1 - A j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : A j ≤ 1
    · have hAj : A' j = A j := min_eq_left hj
      rw [hAj]
      exact D_val_trunc_le _ A B Bstar (1 - A j) (by linarith [hA j])
    · push Not at hj
      have hAj : A' j = 1 := min_eq_right (le_of_lt hj)
      rw [hAj, sub_self, D_val_zero_of_nonpos _ A' B' Bstar' 0 hA'_nn hB'_nn hBs'_nn le_rfl]
      rw [D_val_zero_of_nonpos _ A B Bstar (1 - A j) hA hB hBs (by linarith)]
  dsimp only [p] at h1 h2 h3 h4 h5 h6
  have heq1 : ∑ i : Fin p, wCoeff s r i * A' i = ∑ i : Fin p, wCoeff s r i * A i := by
    unfold F_obj at hge; dsimp only at hge; push_cast at hge; dsimp only [p]; rw [h5] at hge; linarith
  have heq2 : ∑ i : Fin p, B' i = ∑ i : Fin p, B i := by
    unfold F_obj at hge; dsimp only at hge; push_cast at hge; dsimp only [p]; rw [h5] at hge; linarith
  have heq3 : (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar' else 0) =
              (if decide (p < r) then ((r - p : ℕ) : ℝ) * Bstar else 0) := by
    unfold F_obj at hge; dsimp only at hge; push_cast at hge; dsimp only [p]; rw [h5] at hge; linarith
  have hA1 : ∀ i, A i ≤ 1 := by
    intro i
    have hterm : wCoeff s r i * A' i = wCoeff s r i * A i := by
      have hdiff : ∑ j : Fin p, (wCoeff s r j * A j - wCoeff s r j * A' j) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin p)),
          0 ≤ wCoeff s r j * A j - wCoeff s r j * A' j := fun j _ => by
        have := mul_le_mul_of_nonneg_left (min_le_left (A j) 1) (le_of_lt (wCoeff_pos s r j))
        linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
      linarith
    have hwpos := wCoeff_pos s r i
    have hAi : A' i = A i := by nlinarith
    exact hAi ▸ min_le_right (A i) 1
  have hBA : ∀ i, B i ≤ A i := by
    intro i
    have hdiff : ∑ j : Fin p, (B j - B' j) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin p)), 0 ≤ B j - B' j := fun j _ => by
      linarith [min_le_left (B j) (A' j)]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i (Finset.mem_univ i)
    have hBi : B' i = B i := by linarith
    have hAi : A' i = A i := min_eq_left (hA1 i)
    have : B' i ≤ A' i := min_le_right _ _
    linarith
  have hBs1 : p < r → Bstar ≤ 1 := by
    intro hpr
    simp only [hpr, decide_true, ↓reduceIte] at heq3
    have hrp : (0 : ℝ) < ((r - p : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hpr
    have hBse : Bstar' = Bstar := by nlinarith
    exact hBse ▸ min_le_right Bstar 1
  exact ⟨hA1, hBA, hBs1⟩

/-! ### Step 3.2: Master Dual Lower-Bound & Complementary-Slackness Identity -/

/-- Master Dual Lower-Bound with Explicit Nonnegative Slacks:
    For any dual multipliers `(α₀, αm, αstar, β₀, βm, βstar, μ)` on `D(1)`, `D(1 - A_j)`,
    and `(1 - A_j - A_i)_+`, `F_obj` decomposes as the linear dual lower bound PLUS
    explicit nonnegative slack terms capturing every complementary-slackness condition. -/
theorem F_ge_of_dual (k s r : ℕ)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA1 : ∀ i, A i ≤ 1)
    (α₀ : ℝ) (αm : Fin (min s r) → ℝ) (αstar : ℝ)
    (hαs_zero : decide (min s r < r) = false → αstar = 0)
    (hα_sum : α₀ + (∑ m : Fin (min s r), αm m) + αstar = ((s + k : ℕ) : ℝ))
    (β₀ : Fin (min s r) → ℝ) (βm : Fin (min s r) → Fin (min s r) → ℝ)
    (βstar : Fin (min s r) → ℝ)
    (hβ₀ : ∀ j, 0 ≤ β₀ j) (hβm : ∀ j m, 0 ≤ βm j m) (hβs : ∀ j, 0 ≤ βstar j)
    (hβs_zero : decide (min s r < r) = false → ∀ j, βstar j = 0)
    (hβ_sum : ∀ j, β₀ j + (∑ m : Fin (min s r), βm j m) + βstar j = 1)
    (μ : Fin (min s r) → Fin (min s r) → ℝ) :
    let p := min s r
    let hasStar := decide (p < r)
    let remBm : Fin p → ℝ := fun m => 1 - αm m - ∑ j : Fin p, βm j m
    let remBstar : ℝ := ((r - p : ℕ) : ℝ) - αstar - ∑ j : Fin p, βstar j
    let constDual : ℝ :=
      (∑ m : Fin p, αm m) + αstar
      + ∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i)
      + ∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j)
      + ∑ j : Fin p, ∑ i : Fin p, μ j i
    let coeffA : Fin p → ℝ := fun i =>
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + βstar i)
      - ∑ j : Fin p, (μ i j + μ j i)
    F_obj k s r A B Bstar ≥
      constDual
      + (∑ i : Fin p, min 0 (coeffA i))
      + (∑ i : Fin p, if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i))
      + (∑ m : Fin p, remBm m * B m)
      + (if hasStar then remBstar * Bstar else 0)
      + α₀ * (D_val hasStar A B Bstar 1 - ∑ i : Fin p, (1 - A i))
      + (∑ m : Fin p, αm m * (D_val hasStar A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))))
      + (if hasStar then αstar * (D_val hasStar A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i))) else 0)
      + ∑ j : Fin p, ∑ i : Fin p,
          (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
           + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := by
  intro p hasStar remBm remBstar constDual coeffA
  have h1A : ∀ i : Fin p, posPart (1 - A i) = 1 - A i := fun i =>
    posPart_eq_of_nonneg (by linarith [hA1 i])
  -- 1. Exact decomposition of n * D(1)
  have hD1 : ((s + k : ℕ) : ℝ) * D_val hasStar A B Bstar 1 =
      (∑ m : Fin p, αm m) + αstar
      - (∑ m : Fin p, αm m * B m)
      - (if hasStar then αstar * Bstar else 0)
      + (∑ i : Fin p, (((s + k : ℕ) : ℝ) - αm i) * (1 - A i))
      + α₀ * (D_val hasStar A B Bstar 1 - ∑ i : Fin p, (1 - A i))
      + (∑ m : Fin p, αm m * (D_val hasStar A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))))
      + (if hasStar then αstar * (D_val hasStar A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i))) else 0) := by
    have hαs_if : (if hasStar then αstar else 0) = αstar := by
      cases hs : hasStar
      · simp [hαs_zero hs]
      · simp
    have hsplit_n : ((s + k : ℕ) : ℝ) * D_val hasStar A B Bstar 1 =
        α₀ * D_val hasStar A B Bstar 1
        + (∑ m : Fin p, αm m * D_val hasStar A B Bstar 1)
        + (if hasStar then αstar * D_val hasStar A B Bstar 1 else 0) := by
      rw [← hα_sum, ← Finset.sum_mul]
      cases hs : hasStar
      · simp [hαs_zero hs]; ring
      · simp; ring
    have h1 : ∀ m : Fin p, ∑ i ∈ Finset.univ.erase m, (1 - A i) =
        (∑ i : Fin p, (1 - A i)) - (1 - A m) := fun m => by
      have := Finset.add_sum_erase Finset.univ (fun i => 1 - A i) (Finset.mem_univ m)
      linarith
    have herase_sum : ∑ m : Fin p, αm m * (∑ i ∈ Finset.univ.erase m, (1 - A i)) =
        (∑ m : Fin p, αm m) * (∑ i : Fin p, (1 - A i)) - ∑ m : Fin p, αm m * (1 - A m) := by
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_i : ∑ i : Fin p, (((s + k : ℕ) : ℝ) - αm i) * (1 - A i) =
        ((s + k : ℕ) : ℝ) * (∑ i : Fin p, (1 - A i)) - ∑ m : Fin p, αm m * (1 - A m) := by
      have hsub : ∀ i : Fin p, (((s + k : ℕ) : ℝ) - αm i) * (1 - A i) =
          ((s + k : ℕ) : ℝ) * (1 - A i) - αm i * (1 - A i) := fun i => sub_mul _ _ _
      calc ∑ i : Fin p, (((s + k : ℕ) : ℝ) - αm i) * (1 - A i)
          = ∑ i : Fin p, (((s + k : ℕ) : ℝ) * (1 - A i) - αm i * (1 - A i)) :=
              Finset.sum_congr rfl fun i _ => hsub i
        _ = (∑ i : Fin p, ((s + k : ℕ) : ℝ) * (1 - A i)) - ∑ m : Fin p, αm m * (1 - A m) :=
              Finset.sum_sub_distrib _ _
        _ = _ := by rw [← Finset.mul_sum]
    rw [hsplit_n, hsum_i]
    have hRHS_m : ∑ m : Fin p, αm m * (D_val hasStar A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))) =
        (∑ m : Fin p, αm m * D_val hasStar A B Bstar 1)
        - (∑ m : Fin p, αm m)
        + (∑ m : Fin p, αm m * B m)
        - (∑ m : Fin p, αm m * (∑ i ∈ Finset.univ.erase m, (1 - A i))) := by
      have hterm : ∀ m : Fin p, αm m * (D_val hasStar A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))) =
          αm m * D_val hasStar A B Bstar 1 - αm m + αm m * B m
          - αm m * (∑ i ∈ Finset.univ.erase m, (1 - A i)) := fun m => by ring
      calc ∑ m : Fin p, αm m * (D_val hasStar A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i)))
          = ∑ m : Fin p, (αm m * D_val hasStar A B Bstar 1 - αm m + αm m * B m
              - αm m * (∑ i ∈ Finset.univ.erase m, (1 - A i))) := Finset.sum_congr rfl fun m _ => hterm m
        _ = (∑ m : Fin p, αm m * D_val hasStar A B Bstar 1) - (∑ m : Fin p, αm m)
            + (∑ m : Fin p, αm m * B m) - (∑ m : Fin p, αm m * (∑ i ∈ Finset.univ.erase m, (1 - A i))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hRHS_m, herase_sum]
    cases hs : hasStar
    · have h0 := hαs_zero hs
      simp only [Bool.false_eq_true, ↓reduceIte, h0]
      rw [← hα_sum]; rw [h0]; ring
    · simp only [↓reduceIte]
      rw [← hα_sum]; ring
  -- 2. Lower bound on each D(1 - A j)
  have hDj : ∀ j : Fin p, D_val hasStar A B Bstar (1 - A j) ≥
      ((∑ m : Fin p, βm j m) + βstar j) * (1 - A j)
      - (∑ m : Fin p, βm j m * B m)
      - (if hasStar then βstar j * Bstar else 0)
      + ∑ i : Fin p, (1 - βm j i) * posPart (1 - A j - A i) := by
    intro j
    have hb0 : β₀ j * (∑ i : Fin p, posPart (1 - A j - A i)) ≤
        β₀ j * D_val hasStar A B Bstar (1 - A j) :=
      mul_le_mul_of_nonneg_left (sumH_le_D_val hasStar A B Bstar (1 - A j)) (hβ₀ j)
    have hbm : ∑ m : Fin p, βm j m * (1 - A j - B m + ∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i)) ≤
        ∑ m : Fin p, βm j m * D_val hasStar A B Bstar (1 - A j) :=
      Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (Bm_branch_le_D_val hasStar A B Bstar (1 - A j) m) (hβm j m)
    have hbs : (if hasStar then βstar j * (1 - A j - Bstar + ∑ i : Fin p, posPart (1 - A j - A i)) else 0) ≤
        (if hasStar then βstar j * D_val hasStar A B Bstar (1 - A j) else 0) := by
      cases hs : hasStar
      · simp
      · simp only [↓reduceIte]
        exact mul_le_mul_of_nonneg_left (Bstar_branch_le_D_val A B Bstar (1 - A j)) (hβs j)
    have hD_sum : D_val hasStar A B Bstar (1 - A j) =
        β₀ j * D_val hasStar A B Bstar (1 - A j)
        + (∑ m : Fin p, βm j m * D_val hasStar A B Bstar (1 - A j))
        + (if hasStar then βstar j * D_val hasStar A B Bstar (1 - A j) else 0) := by
      rw [← Finset.sum_mul]
      cases hs : hasStar
      · have h0 := hβs_zero hs j
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hb := hβ_sum j; rw [h0] at hb
        have hb1 : β₀ j + ∑ m : Fin p, βm j m = 1 := by linarith
        calc D_val false A B Bstar (1 - A j)
            = (β₀ j + ∑ m : Fin p, βm j m) * D_val false A B Bstar (1 - A j) := by rw [hb1, one_mul]
          _ = _ := by ring
      · simp only [↓reduceIte]
        have hb := hβ_sum j
        calc D_val true A B Bstar (1 - A j)
            = (β₀ j + (∑ m : Fin p, βm j m) + βstar j) * D_val true A B Bstar (1 - A j) := by rw [hb, one_mul]
          _ = _ := by ring
    have herase_j : ∑ m : Fin p, βm j m * (∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i)) =
        (∑ m : Fin p, βm j m) * (∑ i : Fin p, posPart (1 - A j - A i))
        - ∑ m : Fin p, βm j m * posPart (1 - A j - A m) := by
      have h1 : ∀ m : Fin p, ∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i) =
          (∑ i : Fin p, posPart (1 - A j - A i)) - posPart (1 - A j - A m) := fun m => by
        have := Finset.add_sum_erase Finset.univ (fun i => posPart (1 - A j - A i)) (Finset.mem_univ m)
        linarith
      simp_rw [h1, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hexpand_bm : ∑ m : Fin p, βm j m * (1 - A j - B m + ∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i)) =
        (∑ m : Fin p, βm j m) * (1 - A j)
        - (∑ m : Fin p, βm j m * B m)
        + (∑ m : Fin p, βm j m) * (∑ i : Fin p, posPart (1 - A j - A i))
        - ∑ m : Fin p, βm j m * posPart (1 - A j - A m) := by
      have hterm : ∀ m : Fin p, βm j m * (1 - A j - B m + ∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i)) =
          βm j m * (1 - A j) - βm j m * B m
          + βm j m * (∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i)) := fun m => by ring
      calc ∑ m : Fin p, βm j m * (1 - A j - B m + ∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i))
          = ∑ m : Fin p, (βm j m * (1 - A j) - βm j m * B m
              + βm j m * (∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i))) := Finset.sum_congr rfl fun m _ => hterm m
        _ = (∑ m : Fin p, βm j m) * (1 - A j) - (∑ m : Fin p, βm j m * B m)
            + (∑ m : Fin p, βm j m * (∑ i ∈ Finset.univ.erase m, posPart (1 - A j - A i))) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = _ := by rw [herase_j]; ring
    have h1m_sum : ∑ i : Fin p, (1 - βm j i) * posPart (1 - A j - A i) =
        (∑ i : Fin p, posPart (1 - A j - A i)) - ∑ m : Fin p, βm j m * posPart (1 - A j - A m) := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    rw [hD_sum, h1m_sum]
    cases hs : hasStar
    · have h0 := hβs_zero hs j
      rw [hs] at hb0 hbm hbs
      simp only [Bool.false_eq_true, ↓reduceIte, h0, add_zero] at hbs ⊢
      have hb := hβ_sum j; rw [h0] at hb
      have hb1 : β₀ j + ∑ m : Fin p, βm j m = 1 := by linarith
      have htot : β₀ j * (∑ i : Fin p, posPart (1 - A j - A i))
          + (∑ m : Fin p, βm j m) * (∑ i : Fin p, posPart (1 - A j - A i)) =
          ∑ i : Fin p, posPart (1 - A j - A i) := by
        rw [← add_mul, hb1, one_mul]
      linarith [hb0, hbm, hexpand_bm, htot]
    · rw [hs] at hb0 hbm hbs
      simp only [↓reduceIte] at hbs ⊢
      have hb := hβ_sum j
      have htot : β₀ j * (∑ i : Fin p, posPart (1 - A j - A i))
          + (∑ m : Fin p, βm j m) * (∑ i : Fin p, posPart (1 - A j - A i))
          + βstar j * (∑ i : Fin p, posPart (1 - A j - A i)) =
          ∑ i : Fin p, posPart (1 - A j - A i) := by
        rw [← add_mul, ← add_mul, hb, one_mul]
      have hbs' : βstar j * (1 - A j) - βstar j * Bstar + βstar j * (∑ i : Fin p, posPart (1 - A j - A i)) ≤
          βstar j * D_val true A B Bstar (1 - A j) := by
        have : βstar j * (1 - A j - Bstar + ∑ i : Fin p, posPart (1 - A j - A i)) =
            βstar j * (1 - A j) - βstar j * Bstar + βstar j * (∑ i : Fin p, posPart (1 - A j - A i)) := by ring
        linarith
      have hadd : ((∑ m : Fin p, βm j m) + βstar j) * (1 - A j) =
          (∑ m : Fin p, βm j m) * (1 - A j) + βstar j * (1 - A j) := add_mul _ _ _
      linarith [hb0, hbm, hbs', hexpand_bm, htot, hadd]
  -- 3. Sum hDj over j and split (1 - βm j i) * posPart using μ j i
  have hDsum : ∑ j : Fin p, D_val hasStar A B Bstar (1 - A j) ≥
      (∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j) * (1 - A j))
      - (∑ m : Fin p, (∑ j : Fin p, βm j m) * B m)
      - (if hasStar then (∑ j : Fin p, βstar j) * Bstar else 0)
      + (∑ j : Fin p, ∑ i : Fin p, μ j i * (1 - A j - A i))
      + ∑ j : Fin p, ∑ i : Fin p,
          (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
           + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := by
    have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hDj j
    have hswapB : ∑ j : Fin p, ∑ m : Fin p, βm j m * B m =
        ∑ m : Fin p, (∑ j : Fin p, βm j m) * B m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul]
    have hsplit_mu : ∀ j i : Fin p,
        (1 - βm j i) * posPart (1 - A j - A i) =
        μ j i * (1 - A j - A i)
        + (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
           + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := fun j i => by ring
    have hBs_sum : ∑ j : Fin p, (if hasStar then βstar j * Bstar else 0) =
        (if hasStar then (∑ j : Fin p, βstar j) * Bstar else 0) := by
      cases hasStar
      · simp
      · simp [Finset.sum_mul]
    have hsum_j' : ∑ j : Fin p,
        (((∑ m : Fin p, βm j m) + βstar j) * (1 - A j)
         - (∑ m : Fin p, βm j m * B m)
         - (if hasStar then βstar j * Bstar else 0)
         + ∑ i : Fin p, (1 - βm j i) * posPart (1 - A j - A i))
      = (∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j) * (1 - A j))
        - (∑ m : Fin p, (∑ j : Fin p, βm j m) * B m)
        - (if hasStar then (∑ j : Fin p, βstar j) * Bstar else 0)
        + (∑ j : Fin p, ∑ i : Fin p, μ j i * (1 - A j - A i))
        + ∑ j : Fin p, ∑ i : Fin p,
            (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
             + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hswapB, hBs_sum]
      have hinner : ∑ j : Fin p, ∑ i : Fin p, (1 - βm j i) * posPart (1 - A j - A i) =
          (∑ j : Fin p, ∑ i : Fin p, μ j i * (1 - A j - A i))
          + ∑ j : Fin p, ∑ i : Fin p,
              (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
               + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hsplit_mu j i
      rw [hinner]; ring
    linarith [hsum_j, hsum_j']
  -- 4. Exact algebraic identity collecting A_i, B_m, B_*, and constant terms
  have hmu_A : ∑ j : Fin p, ∑ i : Fin p, μ j i * (1 - A j - A i) =
      (∑ j : Fin p, ∑ i : Fin p, μ j i)
      - ∑ i : Fin p, (∑ j : Fin p, (μ i j + μ j i)) * A i := by
    have h1 : ∀ j i : Fin p, μ j i * (1 - A j - A i) = μ j i - μ j i * A j - μ j i * A i :=
      fun j i => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
    have h2 : ∑ j : Fin p, ∑ i : Fin p, μ j i * A j = ∑ i : Fin p, (∑ j : Fin p, μ i j) * A i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have h3 : ∑ j : Fin p, ∑ i : Fin p, μ j i * A i = ∑ i : Fin p, (∑ j : Fin p, μ j i) * A i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    rw [h2, h3]
    have h4 : ∑ i : Fin p, (∑ j : Fin p, (μ i j + μ j i)) * A i =
        (∑ i : Fin p, (∑ j : Fin p, μ i j) * A i) + (∑ i : Fin p, (∑ j : Fin p, μ j i) * A i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_add_distrib, add_mul]
    linarith
  have hA_split : ∀ i : Fin p,
      coeffA i * A i =
      min 0 (coeffA i) + (if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i)) := by
    intro i
    by_cases h : 0 ≤ coeffA i
    · rw [min_eq_left h, if_pos h]; ring
    · push Not at h
      rw [min_eq_right (le_of_lt h), if_neg (not_le_of_gt h)]; ring
  have hA_sum_split : ∑ i : Fin p, coeffA i * A i =
      (∑ i : Fin p, min 0 (coeffA i))
      + (∑ i : Fin p, if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hA_split i
  have hB_collect : (∑ m : Fin p, B m) - (∑ m : Fin p, αm m * B m) - (∑ m : Fin p, (∑ j : Fin p, βm j m) * B m) =
      ∑ m : Fin p, remBm m * B m := by
    simp only [remBm, sub_mul, one_mul, Finset.sum_sub_distrib]
  have hBs_collect :
      (if hasStar then ((r - p : ℕ) : ℝ) * Bstar else 0)
      - (if hasStar then αstar * Bstar else 0)
      - (if hasStar then (∑ j : Fin p, βstar j) * Bstar else 0) =
      (if hasStar then remBstar * Bstar else 0) := by
    cases hasStar <;> simp [remBstar]; ring
  have hA_collect :
      (∑ i : Fin p, wCoeff s r i * A i)
      + (∑ i : Fin p, (((s + k : ℕ) : ℝ) - αm i) * (1 - A i))
      + (k : ℝ) * (∑ i : Fin p, (1 - A i))
      + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j) * (1 - A j))
      - (∑ i : Fin p, (∑ j : Fin p, (μ i j + μ j i)) * A i)
      = (∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i))
        + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j))
        + ∑ i : Fin p, coeffA i * A i := by
    rw [Finset.mul_sum]
    have hmerge : ∀ i : Fin p,
        wCoeff s r i * A i + (((s + k : ℕ) : ℝ) - αm i) * (1 - A i) + (k : ℝ) * (1 - A i)
        + ((∑ m : Fin p, βm i m) + βstar i) * (1 - A i) - (∑ j : Fin p, (μ i j + μ j i)) * A i
        = (((k + (s + k) : ℕ) : ℝ) - αm i) + ((∑ m : Fin p, βm i m) + βstar i) + coeffA i * A i := by
      intro i; dsimp only [coeffA]; push_cast; ring
    have hL := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hmerge i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hL
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hL
    linarith
  unfold F_obj
  dsimp only
  simp_rw [h1A]
  dsimp only [constDual]
  linarith [hD1, hDsum, hmu_A, hA_sum_split, hB_collect, hBs_collect, hA_collect]

/-- Dropping all nonnegative slack terms from `F_ge_of_dual` gives the clean lower bound
    `F_obj k s r A B Bstar ≥ constDual + ∑ i, min 0 (coeffA i)`. -/
theorem F_ge_of_dual_lower (k s r : ℕ)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1)
    (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar)
    (α₀ : ℝ) (αm : Fin (min s r) → ℝ) (αstar : ℝ)
    (hα₀ : 0 ≤ α₀) (hαm : ∀ m, 0 ≤ αm m) (hαs : 0 ≤ αstar)
    (hαs_zero : decide (min s r < r) = false → αstar = 0)
    (hα_sum : α₀ + (∑ m : Fin (min s r), αm m) + αstar = ((s + k : ℕ) : ℝ))
    (β₀ : Fin (min s r) → ℝ) (βm : Fin (min s r) → Fin (min s r) → ℝ)
    (βstar : Fin (min s r) → ℝ)
    (hβ₀ : ∀ j, 0 ≤ β₀ j) (hβm : ∀ j m, 0 ≤ βm j m) (hβs : ∀ j, 0 ≤ βstar j)
    (hβs_zero : decide (min s r < r) = false → ∀ j, βstar j = 0)
    (hβ_sum : ∀ j, β₀ j + (∑ m : Fin (min s r), βm j m) + βstar j = 1)
    (μ : Fin (min s r) → Fin (min s r) → ℝ)
    (hμ0 : ∀ j i, 0 ≤ μ j i) (hμ1 : ∀ j i, μ j i ≤ 1 - βm j i)
    (hremBm : ∀ m, 0 ≤ 1 - αm m - ∑ j : Fin (min s r), βm j m)
    (hremBs : decide (min s r < r) = true → 0 ≤ ((r - min s r : ℕ) : ℝ) - αstar - ∑ j : Fin (min s r), βstar j) :
    let p := min s r
    let constDual : ℝ :=
      (∑ m : Fin p, αm m) + αstar
      + ∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i)
      + ∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j)
      + ∑ j : Fin p, ∑ i : Fin p, μ j i
    let coeffA : Fin p → ℝ := fun i =>
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + βstar i)
      - ∑ j : Fin p, (μ i j + μ j i)
    F_obj k s r A B Bstar ≥ constDual + ∑ i : Fin p, min 0 (coeffA i) := by
  intro p constDual coeffA
  have hmain := F_ge_of_dual k s r A B Bstar hA1 α₀ αm αstar hαs_zero hα_sum
    β₀ βm βstar hβ₀ hβm hβs hβs_zero hβ_sum μ
  have h1A : ∀ i : Fin p, posPart (1 - A i) = 1 - A i := fun i =>
    posPart_eq_of_nonneg (by linarith [hA1 i])
  have hs1 : 0 ≤ ∑ i : Fin p, if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i) :=
    Finset.sum_nonneg fun i _ => by
      by_cases h : 0 ≤ coeffA i
      · rw [if_pos h]; exact mul_nonneg h (hA0 i)
      · rw [if_neg h]; exact mul_nonneg (by linarith) (by linarith [hA1 i])
  have hs2 : 0 ≤ ∑ m : Fin p, (1 - αm m - ∑ j : Fin p, βm j m) * B m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hremBm m) (hB0 m)
  have hs3 : 0 ≤ (if decide (p < r) then (((r - p : ℕ) : ℝ) - αstar - ∑ j : Fin p, βstar j) * Bstar else 0) := by
    cases h : decide (p < r)
    · simp
    · simp only [↓reduceIte]; exact mul_nonneg (hremBs h) hBs0
  have hs4 : 0 ≤ α₀ * (D_val (decide (p < r)) A B Bstar 1 - ∑ i : Fin p, (1 - A i)) := by
    apply mul_nonneg hα₀
    have := sumH_le_D_val (decide (p < r)) A B Bstar 1
    simp_rw [h1A] at this; linarith
  have hs5 : 0 ≤ ∑ m : Fin p, αm m * (D_val (decide (p < r)) A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))) := by
    refine Finset.sum_nonneg fun m _ => mul_nonneg (hαm m) ?_
    have := Bm_branch_le_D_val (decide (p < r)) A B Bstar 1 m
    simp_rw [h1A] at this; linarith
  have hs6 : 0 ≤ (if decide (p < r) then αstar * (D_val (decide (p < r)) A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i))) else 0) := by
    cases h : decide (p < r)
    · simp
    · simp only [↓reduceIte]
      apply mul_nonneg hαs
      have := Bstar_branch_le_D_val A B Bstar 1
      simp_rw [h1A] at this; linarith
  have hs7 : 0 ≤ ∑ j : Fin p, ∑ i : Fin p,
      (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
       + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    have ha : 0 ≤ μ j i * (posPart (1 - A j - A i) - (1 - A j - A i)) :=
      mul_nonneg (hμ0 j i) (by linarith [le_posPart (1 - A j - A i)])
    have hb : 0 ≤ (1 - βm j i - μ j i) * posPart (1 - A j - A i) :=
      mul_nonneg (by linarith [hμ1 j i]) (posPart_nonneg _)
    linarith
  dsimp only [p, constDual, coeffA] at hmain hs1 hs2 hs3 hs4 hs5 hs6 hs7 ⊢
  linarith

/-! ### Step 3.3: Universal Anti-Diagonal Threshold Weight `muWeight` and Master Identity -/

/-- Canonical half-integral anti-diagonal dual weight `μ(p, t, j, i)` for `p : ℕ`, `t : ℤ`. -/
def muWeight (p : ℕ) (t : ℤ) (j i : Fin p) : ℝ :=
  if t ≤ 0 then 0
  else if (4 * (p : ℤ)) ≤ t then 1
  else if t % 2 = 1 then
    if i.val + j.val < (t / 2).toNat then 1 else 0
  else
    if i.val + j.val + 1 < (t / 2).toNat then 1
    else if i.val + j.val + 1 = (t / 2).toNat then (1 / 2 : ℝ)
    else 0

lemma muWeight_comm (p : ℕ) (t : ℤ) (j i : Fin p) : muWeight p t j i = muWeight p t i j := by
  unfold muWeight
  simp only [Nat.add_comm i.val j.val]

lemma muWeight_bounds (p : ℕ) (t : ℤ) (j i : Fin p) :
    0 ≤ muWeight p t j i ∧ muWeight p t j i ≤ 1 := by
  unfold muWeight
  split_ifs <;> norm_num

/-- Count of `j : Fin p` with `i + j < m`: equals `min p (m - i)`. -/
lemma sum_indicator_lt (p m : ℕ) (i : Fin p) :
    (∑ j : Fin p, if i.val + j.val < m then (1 : ℝ) else 0) = ((min p (m - i.val) : ℕ) : ℝ) := by
  have hcard : (Finset.univ.filter (fun j : Fin p => i.val + j.val < m)).card = min p (m - i.val) := by
    have hbij : (Finset.univ.filter (fun j : Fin p => i.val + j.val < m)).card =
        ((Finset.range p).filter (fun j => j < m - i.val)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
        exact ⟨j.isLt, by omega⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        exact ⟨⟨b, hb.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
    rw [hbij]
    have heq : (Finset.range p).filter (fun j => j < m - i.val) = Finset.range (min p (m - i.val)) := by
      ext b; simp [Finset.mem_filter, Finset.mem_range]
    rw [heq, Finset.card_range]
  rw [Finset.sum_boole, hcard]

/-- Count of `j : Fin p` with `i + j + 1 = m`: equals `1` if `m - p ≤ i ∧ i < m` (with `1 ≤ m`), else `0`. -/
lemma sum_indicator_eq (p m : ℕ) (i : Fin p) :
    (∑ j : Fin p, if i.val + j.val + 1 = m then (1 : ℝ) else 0) =
    if (m ≤ i.val + p ∧ i.val + 1 ≤ m) then 1 else 0 := by
  by_cases h : m ≤ i.val + p ∧ i.val + 1 ≤ m
  · rw [if_pos h]
    have hlt : m - 1 - i.val < p := by omega
    let j0 : Fin p := ⟨m - 1 - i.val, hlt⟩
    rw [Finset.sum_eq_single j0]
    · simp only [j0]; rw [if_pos (by omega)]
    · intro j _ hne
      rw [if_neg]; intro heq
      apply hne; apply Fin.ext; dsimp only [j0]; omega
    · intro habs; exact absurd (Finset.mem_univ j0) habs
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]; intro heq; apply h; omega

/-- Helper: `∑ i : Fin p, (min p (m - i) : ℝ)` for `m ≤ 2 * p`. -/
lemma sum_min_sub (p m : ℕ) (hm : m ≤ 2 * p) :
    (∑ i : Fin p, ((min p (m - i.val) : ℕ) : ℝ)) =
    if m ≤ p then (m : ℝ) * ((m : ℝ) + 1) / 2
    else (p : ℝ) ^ 2 - (2 * (p : ℝ) - (m : ℝ)) * (2 * (p : ℝ) - (m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ 2 * p := by omega
    have ih' := ih hm'
    have hstep : ∀ i : Fin p,
        ((min p (m + 1 - i.val) : ℕ) : ℝ) - ((min p (m - i.val) : ℕ) : ℝ) =
        if (m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1) then 1 else 0 := by
      intro i
      by_cases h : m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1
      · rw [if_pos h]
        have h1 : min p (m + 1 - i.val) = min p (m - i.val) + 1 := by omega
        rw [h1]; push_cast; ring
      · rw [if_neg h]
        have h1 : min p (m + 1 - i.val) = min p (m - i.val) := by omega
        rw [h1]; ring
    have hdiff : (∑ i : Fin p, ((min p (m + 1 - i.val) : ℕ) : ℝ))
        - (∑ i : Fin p, ((min p (m - i.val) : ℕ) : ℝ)) =
        ∑ i : Fin p, if (m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hstep i
    have hcnt : (∑ i : Fin p, if (m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1) then (1 : ℝ) else 0) =
        if m + 1 ≤ p then ((m + 1 : ℕ) : ℝ) else ((2 * p - (m + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_boole]
      have hcard : (Finset.univ.filter (fun i : Fin p => m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1)).card =
          if m + 1 ≤ p then m + 1 else 2 * p - (m + 1) := by
        have hbij : (Finset.univ.filter (fun i : Fin p => m + 1 ≤ i.val + p ∧ i.val + 1 ≤ m + 1)).card =
            ((Finset.range p).filter (fun i => m + 1 - p ≤ i ∧ i < m + 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
            exact ⟨i.isLt, by omega, by omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_range] at hb
            exact ⟨⟨b, hb.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        rw [hbij]
        have heq : (Finset.range p).filter (fun i => m + 1 - p ≤ i ∧ i < m + 1) =
            Finset.Ico (m + 1 - p) (min p (m + 1)) := by
          ext b; simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [heq, Nat.card_Ico]
        split_ifs <;> omega
      rw [hcard]; split_ifs <;> simp
    rw [hcnt] at hdiff
    by_cases hmp : m + 1 ≤ p
    · have hmp' : m ≤ p := by omega
      rw [if_pos hmp'] at ih'
      rw [if_pos hmp] at hdiff ⊢
      rw [Nat.cast_add, Nat.cast_one] at hdiff ⊢
      linarith
    · by_cases hmp' : m ≤ p
      · have hmeq : m = p := by omega
        subst hmeq
        rw [if_pos le_rfl] at ih'
        rw [if_neg hmp] at hdiff ⊢
        have hsub : ((2 * m - (m + 1) : ℕ) : ℝ) = (m : ℝ) - 1 := by
          have : m + 1 ≤ 2 * m := by omega
          zify [this]; ring
        rw [hsub] at hdiff
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      · rw [if_neg hmp'] at ih'
        rw [if_neg hmp] at hdiff ⊢
        have hsub : ((2 * p - (m + 1) : ℕ) : ℝ) = 2 * (p : ℝ) - ((m : ℝ) + 1) := by
          zify [hm]
        rw [hsub] at hdiff
        rw [Nat.cast_add, Nat.cast_one]
        linarith

/-- Helper: `∑ i : Fin p, (i : ℝ) = p * (p - 1) / 2`. -/
lemma sum_fin_val (p : ℕ) :
    (∑ i : Fin p, (i.val : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.cast_add, Nat.cast_one]; ring

/-- Helper: `∑ i : Fin p, (if q ≤ i.val then c - 2 * i else 0)` for `q ≤ p`. -/
lemma sum_fin_tail_linear (p q : ℕ) (hq : q ≤ p) (c : ℝ) :
    (∑ i : Fin p, if q ≤ i.val then c - 2 * (i.val : ℝ) else 0) =
    ((p : ℝ) - (q : ℝ)) * (c - (p : ℝ) - (q : ℝ) + 1) := by
  induction p with
  | zero =>
    have : q = 0 := by omega
    subst this; simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hqp : q ≤ p
    · rw [ih hqp, if_pos hqp]
      rw [Nat.cast_add, Nat.cast_one]; ring
    · have hqeq : q = p + 1 := by omega
      subst hqeq
      rw [if_neg (by omega)]
      have hzero : (∑ i : Fin p, if p + 1 ≤ i.val then c - 2 * (i.val : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
      rw [hzero]; rw [Nat.cast_add, Nat.cast_one]; ring

/-- Helper: count of `i : Fin p` with `m ≤ i + p ∧ i + 1 ≤ m` (for `1 ≤ m ≤ 2*p`). -/
lemma sum_diag_count (p m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * p) :
    (∑ i : Fin p, if (m ≤ i.val + p ∧ i.val + 1 ≤ m) then (1 : ℝ) else 0) =
    if m ≤ p then (m : ℝ) else 2 * (p : ℝ) - (m : ℝ) := by
  rw [Finset.sum_boole]
  have hbij : (Finset.univ.filter (fun i : Fin p => m ≤ i.val + p ∧ i.val + 1 ≤ m)).card =
      ((Finset.range p).filter (fun i => m - p ≤ i ∧ i < m)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact ⟨i.isLt, by omega, by omega⟩
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
  rw [hbij]
  have heq : (Finset.range p).filter (fun i => m - p ≤ i ∧ i < m) =
      Finset.Ico (m - p) (min p m) := by
    ext b; simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [heq, Nat.card_Ico]
  by_cases hmp : m ≤ p
  · rw [if_pos hmp]
    have : min p m - (m - p) = m := by omega
    rw [this]
  · rw [if_neg hmp]
    have : min p m - (m - p) = 2 * p - m := by omega
    rw [this]; zify [hm2]

/-- **Master `muWeight` Identity** (for all `p : ℕ` and all `t : ℤ`):
    `∑ j, ∑ i, μ(p,t,j,i) + ∑ i, min(0, t - 1 - 2i - 2 ∑ j, μ(p,t,i,j)) = p(t - p) + parabolaMin 0 t (2p)`. -/
theorem master_muWeight_identity (p : ℕ) (t : ℤ) :
    (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i)
    + (∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j))
    = (p : ℝ) * ((t : ℝ) - (p : ℝ)) + parabolaMin 0 t (2 * p) := by
  by_cases ht0 : t ≤ 0
  · -- Case A: t ≤ 0
    have hmu0 : ∀ j i : Fin p, muWeight p t j i = 0 := fun j i => by
      unfold muWeight; rw [if_pos ht0]
    simp_rw [hmu0, Finset.sum_const_zero, mul_zero, sub_zero, zero_add]
    have hmin : ∀ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ)) = (t : ℝ) - 1 - 2 * (i.val : ℝ) := by
      intro i
      have htR : (t : ℝ) ≤ 0 := by exact_mod_cast ht0
      have hiR : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      exact min_eq_right (by linarith)
    simp_rw [hmin]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    unfold parabolaMin; rw [if_pos ht0]; ring
  · push Not at ht0
    by_cases ht4 : 4 * (p : ℤ) ≤ t
    · -- Case B: 4 * p ≤ t
      have hmu1 : ∀ j i : Fin p, muWeight p t j i = 1 := fun j i => by
        unfold muWeight; rw [if_neg (by omega), if_pos ht4]
      have hinner : (∑ _j : Fin p, (1 : ℝ)) = (p : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp_rw [hmu1, hinner]
      have hmin : ∀ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * (p : ℝ)) = 0 := by
        intro i
        have hi : (i.val : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast i.isLt
        have hpos : (0 : ℤ) ≤ t - 1 - 2 * (i.val : ℤ) - 2 * (p : ℤ) := by omega
        have hposR : (0 : ℝ) ≤ (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * (p : ℝ) := by exact_mod_cast hpos
        exact min_eq_left hposR
      simp_rw [hmin, Finset.sum_const_zero, add_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold parabolaMin
      rw [if_neg (by omega), if_pos (by omega)]
      push_cast; ring
    · push Not at ht4
      -- 1 ≤ t < 4 * p
      set q : ℕ := (t / 2).toNat
      have hq_cast : (q : ℤ) = t / 2 := Int.toNat_of_nonneg (by omega)
      by_cases hodd : t % 2 = 1
      · -- Case C: t = 2 * q + 1 (odd), 0 ≤ q < 2 * p
        have ht_eq : t = 2 * (q : ℤ) + 1 := by omega
        have htR : (t : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast ht_eq
        have hq2p : q ≤ 2 * p := by omega
        have hrow : ∀ i : Fin p, (∑ j : Fin p, muWeight p t i j) = ((min p (q - i.val) : ℕ) : ℝ) := by
          intro i
          have hterm : ∀ j : Fin p, muWeight p t i j = if i.val + j.val < q then (1 : ℝ) else 0 := by
            intro j
            unfold muWeight
            rw [if_neg (by omega), if_neg (by omega), if_pos hodd]
            simp only [q, Nat.add_comm j.val i.val]
          simp_rw [hterm]
          exact sum_indicator_lt p q i
        have hdbl : (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i) =
            ∑ i : Fin p, ((min p (q - i.val) : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => hrow i
        have hmin_term : ∀ i : Fin p,
            min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) =
            if q ≤ i.val then 2 * (q : ℝ) - 2 * (i.val : ℝ) else 0 := by
          intro i
          rw [hrow i, htR]
          by_cases hqi : q ≤ i.val
          · rw [if_pos hqi]
            have h0 : min p (q - i.val) = 0 := by omega
            rw [h0, Nat.cast_zero]
            have : (q : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hqi
            rw [min_eq_right (by linarith)]; ring
          · rw [if_neg hqi]
            have hge : (0 : ℤ) ≤ 2 * (q : ℤ) - 2 * (i.val : ℤ) - 2 * ((min p (q - i.val) : ℕ) : ℤ) := by omega
            have hgeR : (0 : ℝ) ≤ 2 * (q : ℝ) - 2 * (i.val : ℝ) - 2 * ((min p (q - i.val) : ℕ) : ℝ) := by
              exact_mod_cast hge
            exact min_eq_left (by linarith)
        have hpM : parabolaMin 0 t (2 * p) = -((q : ℝ) * ((q : ℝ) + 1)) / 2 := by
          unfold parabolaMin; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hqR : ((t / 2 : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_cast.symm
          rw [hqR]; ring
        simp_rw [hmin_term]
        rw [hdbl, sum_min_sub p q hq2p, hpM, htR]
        by_cases hqp : q ≤ p
        · rw [if_pos hqp, sum_fin_tail_linear p q hqp (2 * (q : ℝ))]
          ring
        · rw [if_neg hqp]
          have htail0 : (∑ i : Fin p, if q ≤ i.val then 2 * (q : ℝ) - 2 * (i.val : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
          rw [htail0]; ring
      · -- Case D: t = 2 * q (even), 1 ≤ q < 2 * p
        have heven : t % 2 = 0 := by omega
        have ht_eq : t = 2 * (q : ℤ) := by omega
        have htR : (t : ℝ) = 2 * (q : ℝ) := by exact_mod_cast ht_eq
        have hq1 : 1 ≤ q := by omega
        have hq2p : q ≤ 2 * p := by omega
        have hq1_2p : q - 1 ≤ 2 * p := by omega
        have hrow : ∀ i : Fin p,
            (∑ j : Fin p, muWeight p t i j) =
            ((min p (q - 1 - i.val) : ℕ) : ℝ)
            + (1 / 2 : ℝ) * (if (q ≤ i.val + p ∧ i.val + 1 ≤ q) then (1 : ℝ) else 0) := by
          intro i
          have hterm : ∀ j : Fin p, muWeight p t i j =
              (if i.val + j.val < q - 1 then (1 : ℝ) else 0)
              + (1 / 2 : ℝ) * (if i.val + j.val + 1 = q then (1 : ℝ) else 0) := by
            intro j
            unfold muWeight
            rw [if_neg (by omega), if_neg (by omega), if_neg hodd]
            change (if j.val + i.val + 1 < q then (1 : ℝ)
                    else if j.val + i.val + 1 = q then 1 / 2 else 0) = _
            by_cases h1 : i.val + j.val + 1 < q
            · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; ring
            · by_cases h2 : i.val + j.val + 1 = q
              · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h2]; ring
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]; ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_lt, sum_indicator_eq]
        have hdbl : (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i) =
            (∑ i : Fin p, ((min p (q - 1 - i.val) : ℕ) : ℝ))
            + (1 / 2 : ℝ) * (∑ i : Fin p, if (q ≤ i.val + p ∧ i.val + 1 ≤ q) then (1 : ℝ) else 0) := by
          have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hrow i
          rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hmin_term : ∀ i : Fin p,
            min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) =
            if q ≤ i.val then 2 * (q : ℝ) - 1 - 2 * (i.val : ℝ) else 0 := by
          intro i
          rw [hrow i, htR]
          by_cases hqi : q ≤ i.val
          · rw [if_pos hqi]
            have h0 : min p (q - 1 - i.val) = 0 := by omega
            rw [h0, Nat.cast_zero, if_neg (by omega)]
            have : (q : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hqi
            rw [min_eq_right (by linarith)]; ring
          · rw [if_neg hqi]
            by_cases hmid : q ≤ i.val + p ∧ i.val + 1 ≤ q
            · rw [if_pos hmid]
              have hm : min p (q - 1 - i.val) = q - 1 - i.val := by omega
              rw [hm]
              have hcast : ((q - 1 - i.val : ℕ) : ℝ) = (q : ℝ) - 1 - (i.val : ℝ) := by
                have h1 : 1 ≤ q := by omega
                have h2 : i.val ≤ q - 1 := by omega
                rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
              rw [hcast]
              exact min_eq_left (by linarith)
            · rw [if_neg hmid]
              have hm : min p (q - 1 - i.val) = p := by omega
              rw [hm]
              have hge : (0 : ℤ) ≤ 2 * (q : ℤ) - 1 - 2 * (i.val : ℤ) - 2 * (p : ℤ) := by omega
              have hgeR : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * (p : ℝ) := by
                exact_mod_cast hge
              exact min_eq_left (by linarith)
        have hpM : parabolaMin 0 t (2 * p) = -(q : ℝ) ^ 2 / 2 := by
          unfold parabolaMin; dsimp only
          rw [if_neg (by omega), if_neg (by omega), if_pos heven]
          have hqR : ((t / 2 : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_cast.symm
          rw [hqR]; ring
        have hqm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by zify [hq1]
        simp_rw [hmin_term]
        rw [hdbl, sum_min_sub p (q - 1) hq1_2p, sum_diag_count p q hq1 hq2p, hpM, htR, hqm1]
        by_cases hqp : q ≤ p
        · have hqp1 : q - 1 ≤ p := by omega
          rw [if_pos hqp1, if_pos hqp, sum_fin_tail_linear p q hqp (2 * (q : ℝ) - 1)]
          ring
        · by_cases hqp1 : q - 1 ≤ p
          · have hqeq : q = p + 1 := by omega
            rw [if_pos hqp1, if_neg hqp]
            have htail0 : (∑ i : Fin p, if q ≤ i.val then 2 * (q : ℝ) - 1 - 2 * (i.val : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
            rw [htail0]
            have hqeqR : (q : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hqeq
            rw [hqeqR]; ring
          · rw [if_neg hqp1, if_neg hqp]
            have htail0 : (∑ i : Fin p, if q ≤ i.val then 2 * (q : ℝ) - 1 - 2 * (i.val : ℝ) else 0) = 0 := by
              apply Finset.sum_eq_zero; intro i _; rw [if_neg (by omega)]
            rw [htail0]; ring

/-! ### Step 3.4: Universal Lower Bound `F_obj k s r A B Bstar ≥ f_opt k s r` for All `k ≥ 1, s ≥ 0, r ≥ 1` -/

lemma parabolaMin_add (base : ℝ) (t : ℤ) (mMax : ℕ) :
    parabolaMin base t mMax = base + parabolaMin 0 t mMax := by
  unfold parabolaMin; split_ifs <;> ring

lemma min_mul_add_sub (s r : ℕ) :
    ((min s r : ℕ) : ℝ) * ((r : ℝ) + (s : ℝ) - ((min s r : ℕ) : ℝ)) = (r : ℝ) * (s : ℝ) := by
  by_cases h : s ≤ r
  · rw [min_eq_left h]; ring
  · rw [min_eq_right (Nat.le_of_not_le h)]; ring

/-- **Case 1 (`r ≤ s + k`)**: Explicit closed-form dual proves `F_obj ≥ f_1 ≥ f_opt`. -/
theorem F_ge_f1_case1 (k s r : ℕ) (hr : r ≤ s + k)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar) :
    F_obj k s r A B Bstar ≥
      parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) := by
  let p := min s r
  let t : ℤ := (r : ℤ) + 1 - 2 * (k : ℤ)
  have hpr : p ≤ r := min_le_right s r
  have hdual := F_ge_of_dual_lower k s r A B Bstar hA0 hA1 hB0 hBs0
    ((s + k - r : ℕ) : ℝ) (fun _ => 1) (if decide (p < r) then ((r - p : ℕ) : ℝ) else 0)
    (Nat.cast_nonneg _) (fun _ => zero_le_one)
    (by split_ifs <;> positivity)
    (by intro h; simp only [p, h, Bool.false_eq_true, ↓reduceIte])
    (by
      have hsum1 : (∑ _m : Fin p, (1 : ℝ)) = (p : ℝ) := by simp
      rw [hsum1]
      by_cases hlt : p < r
      · simp only [hlt, decide_true, ↓reduceIte]
        have : (s + k - r) + p + (r - p) = s + k := by omega
        exact_mod_cast this
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        have : (s + k - r) + p = s + k := by omega
        exact_mod_cast this)
    (fun _ => 1) (fun _ _ => 0) (fun _ => 0)
    (fun _ => zero_le_one) (fun _ _ => le_rfl) (fun _ => le_rfl)
    (fun _ _ => rfl) (fun _ => by simp)
    (muWeight p t)
    (fun j i => (muWeight_bounds p t j i).1)
    (fun j i => by linarith [(muWeight_bounds p t j i).2])
    (fun _ => by simp)
    (fun h => by simp only [p, h, ↓reduceIte, Finset.sum_const_zero, sub_self, le_rfl])
  dsimp only at hdual
  have hconst : (∑ _m : Fin p, (1 : ℝ))
      + (if decide (p < r) then ((r - p : ℕ) : ℝ) else 0)
      + (∑ _i : Fin p, (((k + (s + k) : ℕ) : ℝ) - 1))
      + (∑ _j : Fin p, ((∑ _m : Fin p, (0 : ℝ)) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i)
      = (r : ℝ) + (p : ℝ) * ((s : ℝ) + 2 * (k : ℝ) - 1)
        + ∑ j : Fin p, ∑ i : Fin p, muWeight p t j i := by
    have hpr_sum : (∑ _m : Fin p, (1 : ℝ)) + (if decide (p < r) then ((r - p : ℕ) : ℝ) else 0) = (r : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      by_cases hlt : p < r
      · simp only [hlt, decide_true, ↓reduceIte]
        have : p + (r - p) = r := by omega
        exact_mod_cast this
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        have : p = r := by omega
        exact_mod_cast this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero] at hpr_sum ⊢
    push_cast; linarith
  have hcoeff : ∀ i : Fin p,
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - 1) - ((∑ _m : Fin p, (0 : ℝ)) + 0)
        - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)
      = (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j := by
    intro i
    rw [wCoeff_eq]
    have h2 : ∑ j : Fin p, (muWeight p t i j + muWeight p t j i) = 2 * ∑ j : Fin p, muWeight p t i j := by
      have : ∀ j : Fin p, muWeight p t i j + muWeight p t j i = 2 * muWeight p t i j := fun j => by
        rw [muWeight_comm p t j i]; ring
      simp_rw [this, ← Finset.mul_sum]
    rw [h2]; simp only [Finset.sum_const_zero, add_zero, sub_zero]
    dsimp only [t]; push_cast; ring
  have hid := master_muWeight_identity p t
  have hmin_eq : (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - 1)
      - ((∑ _m : Fin p, (0 : ℝ)) + 0) - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)))
    = ∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) :=
    Finset.sum_congr rfl fun i _ => congrArg (min 0) (hcoeff i)
  have hrs := min_mul_add_sub s r
  rw [parabolaMin_add]
  have htR : (t : ℝ) = (r : ℝ) + 1 - 2 * (k : ℝ) := by dsimp only [t]; push_cast; ring
  dsimp only [p] at hconst hmin_eq hid hdual hrs ⊢
  rw [htR] at hid hmin_eq
  linarith

/-- Helper: count of `i : Fin p` with `q ≤ i.val` (for `q ≤ p`) equals `p - q`. -/
lemma sum_ge_count (p q : ℕ) :
    (∑ i : Fin p, if q ≤ i.val then (1 : ℝ) else 0) = ((p - q : ℕ) : ℝ) := by
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun i : Fin p => q ≤ i.val)).card = p - q := by
    have hbij : (Finset.univ.filter (fun i : Fin p => q ≤ i.val)).card =
        ((Finset.range p).filter (fun i => q ≤ i)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact ⟨i.isLt, hi⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        exact ⟨⟨b, hb.1⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb.2, rfl⟩
    rw [hbij]
    have heq : (Finset.range p).filter (fun i => q ≤ i) = Finset.Ico q p := by
      ext b; simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]
  rw [hcard]

/-- Helper: sum of anti-diagonal matching indicator on `tstar ≤ j < q, m = tstar + q - 1 - j`. -/
lemma sum_antidiag_row (p tstar q : ℕ) (hqp : q ≤ p) (j : Fin p) :
    (∑ m : Fin p, if (tstar ≤ j.val ∧ j.val < q ∧ m.val = tstar + q - 1 - j.val) then (1 : ℝ) else 0) =
    if (tstar ≤ j.val ∧ j.val < q) then 1 else 0 := by
  by_cases hj : tstar ≤ j.val ∧ j.val < q
  · rw [if_pos hj]
    have hm_lt : tstar + q - 1 - j.val < p := by omega
    let m0 : Fin p := ⟨tstar + q - 1 - j.val, hm_lt⟩
    rw [Finset.sum_eq_single m0]
    · simp only [m0]; rw [if_pos ⟨hj.1, hj.2, trivial⟩]
    · intro m _ hne
      rw [if_neg]; intro h; apply hne; exact Fin.ext h.2.2
    · intro habs; exact absurd (Finset.mem_univ m0) habs
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro m _
    rw [if_neg]; intro h; exact hj ⟨h.1, h.2.1⟩

lemma sum_antidiag_col (p tstar q : ℕ) (hqp : q ≤ p) (m : Fin p) :
    (∑ j : Fin p, if (tstar ≤ j.val ∧ j.val < q ∧ m.val = tstar + q - 1 - j.val) then (1 : ℝ) else 0) =
    if (tstar ≤ m.val ∧ m.val < q) then 1 else 0 := by
  have heq : ∀ j : Fin p,
      (tstar ≤ j.val ∧ j.val < q ∧ m.val = tstar + q - 1 - j.val) ↔
      (tstar ≤ m.val ∧ m.val < q ∧ j.val = tstar + q - 1 - m.val) := fun j => by omega
  simp_rw [heq]
  exact sum_antidiag_row p tstar q hqp m

/-- **Case 2 (`s + k < r ∧ r ≤ 2 * s`)**: Explicit anti-diagonal dual proves `F_obj ≥ f_1`. -/
theorem F_ge_f1_case2 (k s r : ℕ) (hr1 : s + k < r) (hr2 : r ≤ 2 * s)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar) :
    F_obj k s r A B Bstar ≥
      parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) := by
  let p := min s r
  have hp : p = s := min_eq_left (by omega)
  have hpr : p < r := by omega
  let q : ℕ := r - (s + k)
  have hqp : q ≤ p := by omega
  let t : ℤ := (r : ℤ) + 1 - 2 * (k : ℤ)
  let αm : Fin p → ℝ := fun m => if q ≤ m.val then 1 else 0
  let βm : Fin p → Fin p → ℝ := fun j m => if (j.val < q ∧ m.val = q - 1 - j.val) then 1 else 0
  let β₀ : Fin p → ℝ := fun j => if j.val < q then 0 else 1
  let μ : Fin p → Fin p → ℝ := fun j i => muWeight p t j i - βm j i
  have hβm_row : ∀ j : Fin p, ∑ m : Fin p, βm j m = if j.val < q then 1 else 0 := by
    intro j
    have h := sum_antidiag_row p 0 q hqp j
    simpa [βm] using h
  have hβm_col : ∀ m : Fin p, ∑ j : Fin p, βm j m = if m.val < q then 1 else 0 := by
    intro m
    have h := sum_antidiag_col p 0 q hqp m
    simpa [βm] using h
  have hβm_comm : ∀ j i : Fin p, βm j i = βm i j := by
    intro j i; dsimp only [βm]
    by_cases h : j.val < q ∧ i.val = q - 1 - j.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  -- On every matched pair (j, q - 1 - j), muWeight p t j i = 1!
  have hmu_eq1 : ∀ j i : Fin p, j.val < q ∧ i.val = q - 1 - j.val → muWeight p t j i = 1 := by
    intro j i hji
    unfold muWeight
    have ht_pos : ¬(t ≤ 0) := by omega
    have ht_lt4 : ¬(4 * (p : ℤ) ≤ t) := by omega
    rw [if_neg ht_pos, if_neg ht_lt4]
    by_cases hodd : t % 2 = 1
    · rw [if_pos hodd]
      have : i.val + j.val < (t / 2).toNat := by omega
      rw [if_pos this]
    · rw [if_neg hodd]
      have : i.val + j.val + 1 < (t / 2).toNat := by omega
      rw [if_pos this]
  have hμ0 : ∀ j i : Fin p, 0 ≤ μ j i := by
    intro j i; dsimp only [μ, βm]
    by_cases h : j.val < q ∧ i.val = q - 1 - j.val
    · rw [if_pos h, hmu_eq1 j i h]; linarith
    · rw [if_neg h]; linarith [(muWeight_bounds p t j i).1]
  have hμ1 : ∀ j i : Fin p, μ j i ≤ 1 - βm j i := fun j i => by
    dsimp only [μ]; linarith [(muWeight_bounds p t j i).2]
  have hsum_αm : ∑ m : Fin p, αm m = ((p - q : ℕ) : ℝ) := sum_ge_count p q
  have hsum_βm : ∑ j : Fin p, ∑ m : Fin p, βm j m = (q : ℝ) := by
    simp_rw [hβm_row]
    have : ∑ j : Fin p, (if j.val < q then (1 : ℝ) else 0) =
        (p : ℝ) - ∑ j : Fin p, (if q ≤ j.val then (1 : ℝ) else 0) := by
      have hsplit : ∀ j : Fin p, (if j.val < q then (1 : ℝ) else 0) + (if q ≤ j.val then 1 else 0) = 1 :=
        fun j => by by_cases h : j.val < q <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> ring
      have htot : (∑ j : Fin p, ((if j.val < q then (1 : ℝ) else 0) + (if q ≤ j.val then 1 else 0))) = (p : ℝ) := by
        simp_rw [hsplit]; simp
      rw [Finset.sum_add_distrib] at htot; linarith
    rw [this, sum_ge_count p q]
    zify [hqp]; ring
  have hdual := F_ge_of_dual_lower k s r A B Bstar hA0 hA1 hB0 hBs0
    0 αm ((r - p : ℕ) : ℝ) le_rfl
    (fun m => by dsimp only [αm]; split_ifs <;> norm_num)
    (Nat.cast_nonneg _)
    (fun h => by have hp' : min s r < r := hpr; rw [decide_eq_true hp'] at h; exact absurd h (by decide))
    (by
      rw [zero_add, hsum_αm]
      have : (p - q) + (r - p) = s + k := by omega
      exact_mod_cast this)
    β₀ βm (fun _ => 0)
    (fun j => by dsimp only [β₀]; split_ifs <;> norm_num)
    (fun j m => by dsimp only [βm]; split_ifs <;> norm_num)
    (fun _ => le_rfl)
    (fun _ _ => rfl)
    (fun j => by
      rw [hβm_row j]; dsimp only [β₀]; split_ifs <;> ring)
    μ hμ0 hμ1
    (fun m => by
      rw [hβm_col m]; dsimp only [αm]
      by_cases h : m.val < q
      · rw [if_pos h, if_neg (by omega)]; norm_num
      · rw [if_neg h, if_pos (by omega)]; norm_num)
    (fun _ => by simp only [p, Finset.sum_const_zero, sub_self, le_rfl])
  dsimp only at hdual
  have hconst : (∑ m : Fin p, αm m) + ((r - p : ℕ) : ℝ)
      + (∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i))
      + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, μ j i)
      = (r : ℝ) + (p : ℝ) * ((s : ℝ) + 2 * (k : ℝ) - 1)
        + ∑ j : Fin p, ∑ i : Fin p, muWeight p t j i := by
    have hμ_sum : ∑ j : Fin p, ∑ i : Fin p, μ j i =
        (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i) - ∑ j : Fin p, ∑ i : Fin p, βm j i := by
      simp_rw [μ, Finset.sum_sub_distrib]
    rw [hμ_sum, Finset.sum_sub_distrib]
    simp only [add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrp : ((r - p : ℕ) : ℝ) = (r : ℝ) - (p : ℝ) := by
      have : p ≤ r := le_of_lt hpr
      zify [this]
    rw [hrp]; push_cast; ring
  have hcoeff : ∀ i : Fin p,
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
        - ((∑ m : Fin p, βm i m) + 0) - ∑ j : Fin p, (μ i j + μ j i)
      = (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j := by
    intro i
    rw [wCoeff_eq, hβm_row i]
    have hμ_row : ∑ j : Fin p, (μ i j + μ j i) =
        2 * (∑ j : Fin p, muWeight p t i j) - 2 * (if i.val < q then (1 : ℝ) else 0) := by
      have hterm : ∀ j : Fin p, μ i j + μ j i = 2 * muWeight p t i j - 2 * βm i j := fun j => by
        dsimp only [μ]; rw [muWeight_comm p t j i, hβm_comm j i]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hβm_row i]
    rw [hμ_row]
    dsimp only [αm, t]
    by_cases h : i.val < q
    · rw [if_pos h, if_neg (by omega)]; push_cast; ring
    · rw [if_neg h, if_pos (by omega)]; push_cast; ring
  have hid := master_muWeight_identity p t
  have hmin_eq : (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + 0) - ∑ j : Fin p, (μ i j + μ j i)))
    = ∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) :=
    Finset.sum_congr rfl fun i _ => congrArg (min 0) (hcoeff i)
  have hrs := min_mul_add_sub s r
  rw [parabolaMin_add]
  have htR : (t : ℝ) = (r : ℝ) + 1 - 2 * (k : ℝ) := by dsimp only [t]; push_cast; ring
  dsimp only [p] at hconst hmin_eq hid hdual hrs ⊢
  rw [htR] at hid hmin_eq
  linarith

/-- **Case 3 (`s + k < r ∧ 2 * s < r`)**: Explicit dual proves `F_obj ≥ f_2`. -/
theorem F_ge_f2_case3 (k s r : ℕ) (hk : 1 ≤ k) (hr1 : s + k < r) (hr2 : 2 * s < r)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1) (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar) :
    F_obj k s r A B Bstar ≥
      parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)))
                  ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s) := by
  let p := min s r
  have hp : p = s := min_eq_left (by omega)
  have hpr : p < r := by omega
  let wstar : ℕ := min (s + k) (r - s)
  let q : ℕ := min p (r - (s + k))
  let tstar : ℕ := min p (r - (2 * s + k))
  have hqp : q ≤ p := min_le_left _ _
  have htq : tstar ≤ q := by omega
  let t : ℤ := (r : ℤ) - 1 - 2 * (k : ℤ)
  let αm : Fin p → ℝ := fun m => if q ≤ m.val then 1 else 0
  let βstar : Fin p → ℝ := fun j => if j.val < tstar then 1 else 0
  let βm : Fin p → Fin p → ℝ :=
    fun j m => if (tstar ≤ j.val ∧ j.val < q ∧ m.val = tstar + q - 1 - j.val) then 1 else 0
  let β₀ : Fin p → ℝ := fun j => if j.val < q then 0 else 1
  have hβm_row : ∀ j : Fin p, ∑ m : Fin p, βm j m = if (tstar ≤ j.val ∧ j.val < q) then 1 else 0 :=
    fun j => sum_antidiag_row p tstar q hqp j
  have hβm_col : ∀ m : Fin p, ∑ j : Fin p, βm j m = if (tstar ≤ m.val ∧ m.val < q) then 1 else 0 :=
    fun m => sum_antidiag_col p tstar q hqp m
  have hsum_αm : ∑ m : Fin p, αm m = ((p - q : ℕ) : ℝ) := sum_ge_count p q
  have hsum_lt : ∀ (m : ℕ), m ≤ p → (∑ j : Fin p, if j.val < m then (1 : ℝ) else 0) = (m : ℝ) := by
    intro m hm
    have hsplit : ∀ j : Fin p, (if j.val < m then (1 : ℝ) else 0) + (if m ≤ j.val then 1 else 0) = 1 :=
      fun j => by by_cases h : j.val < m <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> ring
    have htot : (∑ j : Fin p, ((if j.val < m then (1 : ℝ) else 0) + (if m ≤ j.val then 1 else 0))) = (p : ℝ) := by
      simp_rw [hsplit]; simp
    rw [Finset.sum_add_distrib, sum_ge_count p m] at htot
    have : ((p - m : ℕ) : ℝ) = (p : ℝ) - (m : ℝ) := by zify [hm]
    linarith
  have hsum_βstar : ∑ j : Fin p, βstar j = (tstar : ℝ) := hsum_lt tstar (le_trans htq hqp)
  -- On every matched pair (j, i), muWeight p t j i = 0!
  have hmu_eq0 : ∀ j i : Fin p, tstar ≤ j.val ∧ j.val < q ∧ i.val = tstar + q - 1 - j.val →
      muWeight p t j i = 0 := by
    intro j i hji
    unfold muWeight
    by_cases ht0 : t ≤ 0
    · rw [if_pos ht0]
    · rw [if_neg ht0]
      have ht4 : ¬(4 * (p : ℤ) ≤ t) := by omega
      rw [if_neg ht4]
      by_cases hodd : t % 2 = 1
      · rw [if_pos hodd, if_neg (by omega)]
      · rw [if_neg hodd, if_neg (by omega), if_neg (by omega)]
  have hμ1 : ∀ j i : Fin p, muWeight p t j i ≤ 1 - βm j i := by
    intro j i; dsimp only [βm]
    by_cases h : tstar ≤ j.val ∧ j.val < q ∧ i.val = tstar + q - 1 - j.val
    · rw [if_pos h, hmu_eq0 j i h]; norm_num
    · rw [if_neg h]; linarith [(muWeight_bounds p t j i).2]
  have hdual := F_ge_of_dual_lower k s r A B Bstar hA0 hA1 hB0 hBs0
    0 αm (wstar : ℝ) le_rfl
    (fun m => by dsimp only [αm]; split_ifs <;> norm_num)
    (Nat.cast_nonneg _)
    (fun h => by have hp' : min s r < r := hpr; rw [decide_eq_true hp'] at h; exact absurd h (by decide))
    (by
      rw [zero_add, hsum_αm]
      have : (p - q) + wstar = s + k := by omega
      exact_mod_cast this)
    β₀ βm βstar
    (fun j => by dsimp only [β₀]; split_ifs <;> norm_num)
    (fun j m => by dsimp only [βm]; split_ifs <;> norm_num)
    (fun j => by dsimp only [βstar]; split_ifs <;> norm_num)
    (fun h => by have hp' : min s r < r := hpr; rw [decide_eq_true hp'] at h; exact absurd h (by decide))
    (fun j => by
      rw [hβm_row j]; dsimp only [β₀, βstar]
      by_cases h1 : j.val < tstar
      · rw [if_pos (by omega), if_neg (by omega), if_pos h1]; ring
      · by_cases h2 : j.val < q
        · rw [if_pos h2, if_pos ⟨by omega, h2⟩, if_neg h1]; ring
        · rw [if_neg h2, if_neg (by omega), if_neg h1]; ring)
    (muWeight p t)
    (fun j i => (muWeight_bounds p t j i).1)
    hμ1
    (fun m => by
      rw [hβm_col m]; dsimp only [αm]
      by_cases h1 : q ≤ m.val
      · rw [if_pos h1, if_neg (by omega)]; norm_num
      · by_cases h2 : tstar ≤ m.val
        · rw [if_neg h1, if_pos ⟨h2, by omega⟩]; norm_num
        · rw [if_neg h1, if_neg (by omega)]; norm_num)
    (fun _ => by
      rw [hsum_βstar]
      have : wstar + tstar ≤ r - min s r := by omega
      have hR : (wstar : ℝ) + (tstar : ℝ) ≤ ((r - min s r : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
  dsimp only at hdual
  have hβ_tot : ∀ j : Fin p, (∑ m : Fin p, βm j m) + βstar j = if j.val < q then 1 else 0 := by
    intro j; rw [hβm_row j]; dsimp only [βstar]
    by_cases h1 : j.val < tstar
    · rw [if_neg (by omega), if_pos h1, if_pos (by omega)]; ring
    · by_cases h2 : j.val < q
      · rw [if_pos ⟨by omega, h2⟩, if_neg h1, if_pos h2]; ring
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring
  have hsum_β_tot : ∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j) = (q : ℝ) := by
    simp_rw [hβ_tot]; exact hsum_lt q hqp
  have hconst : (∑ m : Fin p, αm m) + (wstar : ℝ)
      + (∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i))
      + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j))
      + (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i)
      = ((s + k : ℕ) : ℝ) + (p : ℝ) * ((s : ℝ) + 2 * (k : ℝ)) - ((p - q : ℕ) : ℝ) + (q : ℝ)
        + ∑ j : Fin p, ∑ i : Fin p, muWeight p t j i := by
    rw [Finset.sum_sub_distrib, hsum_αm, hsum_β_tot]
    have hnw : ((p - q : ℕ) : ℝ) + (wstar : ℝ) = ((s + k : ℕ) : ℝ) := by
      have : (p - q) + wstar = s + k := by omega
      exact_mod_cast this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast at hnw ⊢; linarith
  -- Compare coeffA i with linCoeff i: equal for i < q, and +2 (still < 0!) for i ≥ q!
  have hcoeff : ∀ i : Fin p,
      min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
        - ((∑ m : Fin p, βm i m) + βstar i) - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i))
      = min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j)
        + if q ≤ i.val then 2 else 0 := by
    intro i
    rw [wCoeff_eq, hβ_tot i]
    have h2 : ∑ j : Fin p, (muWeight p t i j + muWeight p t j i) = 2 * ∑ j : Fin p, muWeight p t i j := by
      have : ∀ j : Fin p, muWeight p t i j + muWeight p t j i = 2 * muWeight p t i j := fun j => by
        rw [muWeight_comm p t j i]; ring
      simp_rw [this, ← Finset.mul_sum]
    rw [h2]
    dsimp only [αm]
    by_cases hqi : q ≤ i.val
    · rw [if_pos hqi, if_neg (by omega), if_pos hqi]
      -- For i ≥ q, necessarily q < p so q = r - (s + k), hence muWeight p t i j = 0 for all j!
      have hmu_row0 : ∑ j : Fin p, muWeight p t i j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        unfold muWeight
        by_cases ht0 : t ≤ 0
        · rw [if_pos ht0]
        · rw [if_neg ht0]
          have ht4 : ¬(4 * (p : ℤ) ≤ t) := by omega
          rw [if_neg ht4]
          by_cases hodd : t % 2 = 1
          · rw [if_pos hodd, if_neg (by omega)]
          · rw [if_neg hodd, if_neg (by omega), if_neg (by omega)]
      rw [hmu_row0]
      have hneg1 : (t : ℝ) - 1 - 2 * (i.val : ℝ) + 2 ≤ 0 := by
        have : t - 1 - 2 * (i.val : ℤ) + 2 ≤ 0 := by omega
        exact_mod_cast this
      have hneg2 : (t : ℝ) - 1 - 2 * (i.val : ℝ) ≤ 0 := by linarith
      have hlhs : (s : ℝ) + (r : ℝ) - 1 - 2 * (i.val : ℝ) - (((k + (s + k) : ℕ) : ℝ) - 1) - 0 - 2 * 0
          = (t : ℝ) - 1 - 2 * (i.val : ℝ) + 2 := by dsimp only [t]; push_cast; ring
      have hrhs : (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * 0 = (t : ℝ) - 1 - 2 * (i.val : ℝ) := by ring
      rw [hlhs, hrhs, min_eq_right hneg1, min_eq_right hneg2]
    · rw [if_neg hqi, if_pos (by omega), if_neg hqi, add_zero]
      congr 1; dsimp only [t]; push_cast; ring
  have hmin_sum : (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + βstar i) - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)))
    = (∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j))
      + 2 * ((p - q : ℕ) : ℝ) := by
    simp_rw [hcoeff]
    rw [Finset.sum_add_distrib]
    have h2cnt : (∑ i : Fin p, if q ≤ i.val then (2 : ℝ) else 0) = 2 * ((p - q : ℕ) : ℝ) := by
      have : ∀ i : Fin p, (if q ≤ i.val then (2 : ℝ) else 0) = 2 * (if q ≤ i.val then (1 : ℝ) else 0) :=
        fun i => by split_ifs <;> ring
      simp_rw [this, ← Finset.mul_sum, sum_ge_count p q]
    rw [h2cnt]
  have hid := master_muWeight_identity p t
  rw [parabolaMin_add]
  have hpR : (p : ℝ) = (s : ℝ) := by exact_mod_cast hp
  have htR : (t : ℝ) = (r : ℝ) - 1 - 2 * (k : ℝ) := by dsimp only [t]; push_cast; ring
  have hpqR : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := by zify [hqp]
  have hpM_eq : parabolaMin 0 t (2 * p) = parabolaMin 0 ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s) := by
    dsimp only [t]; rw [hp]
  dsimp only [p] at hconst hmin_sum hid hdual hpR hpqR hpM_eq ⊢
  rw [hpqR] at hconst hmin_sum
  rw [hpR] at hconst hmin_sum hid
  rw [htR] at hmin_sum hid
  rw [hpM_eq] at hid
  have hsk : ((s + k : ℕ) : ℝ) = (s : ℝ) + (k : ℝ) := by push_cast; ring
  linarith [hdual, hconst, hmin_sum, hid, hsk]

/-- **GRAND UNIVERSAL LOWER BOUND (`F_ge_f_opt`)**:
    For ALL `k ≥ 1`, `s ≥ 0`, `r ≥ 1`, and EVERY point `(A, B, B_*)` in the nonnegative cone
    (without even requiring `A_i ≤ A_{i+1}` or `A_i ≤ 1`), `F_obj k s r A B Bstar ≥ f_opt k s r`. -/
theorem F_ge_f_opt (k s r : ℕ) (hk : 1 ≤ k)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hBs : 0 ≤ Bstar) :
    F_obj k s r A B Bstar ≥ f_opt k s r := by
  -- Step 1: reduce to 0 ≤ A_i ≤ 1 via truncation
  let p := min s r
  let A' : Fin p → ℝ := fun i => min (A i) 1
  let B' : Fin p → ℝ := fun i => min (B i) (A' i)
  let Bstar' : ℝ := min Bstar 1
  have htrunc := F_truncation_le k s r A B Bstar hA hB hBs
  have hA'0 : ∀ i, 0 ≤ A' i := fun i => le_min (hA i) zero_le_one
  have hA'1 : ∀ i, A' i ≤ 1 := fun i => min_le_right _ _
  have hB'0 : ∀ i, 0 ≤ B' i := fun i => le_min (hB i) (hA'0 i)
  have hBs'0 : 0 ≤ Bstar' := le_min hBs zero_le_one
  suffices h : F_obj k s r A' B' Bstar' ≥ f_opt k s r from le_trans h htrunc
  unfold f_opt; dsimp only
  by_cases hr1 : r ≤ s + k
  · have h1 := F_ge_f1_case1 k s r hr1 A' B' Bstar' hA'0 hA'1 hB'0 hBs'0
    split_ifs
    · exact le_trans (min_le_left _ _) h1
    · exact h1
  · push Not at hr1
    have hsr : s < r := by omega
    rw [if_pos hsr]
    by_cases hr2 : r ≤ 2 * s
    · exact le_trans (min_le_left _ _) (F_ge_f1_case2 k s r hr1 hr2 A' B' Bstar' hA'0 hA'1 hB'0 hBs'0)
    · push Not at hr2
      exact le_trans (min_le_right _ _) (F_ge_f2_case3 k s r hk hr1 hr2 A' B' Bstar' hA'0 hA'1 hB'0 hBs'0)

/-! ### Step 3.5: Exact Attainment by Canonical `{0, 1/2, 1}` Witnesses (`F_eval_branch1`, `F_eval_branch2`) -/

/-- Canonical sorted `{0, 1/2, 1}` witness `A_witness p m a` with `2 ∑ (1 - A_i) = m`
    and `a` anti-diagonal `(0, 1)` pairs. -/
def A_witness (p m a : ℕ) (i : Fin p) : ℝ :=
  if i.val < (m - p) + a then 0
  else if i.val < min p m - a then (1 / 2 : ℝ)
  else 1

lemma A_witness_bounds (p m a : ℕ) (i : Fin p) :
    0 ≤ A_witness p m a i ∧ A_witness p m a i ≤ 1 := by
  unfold A_witness; split_ifs <;> norm_num

lemma A_witness_mono (p m a : ℕ) : Monotone (A_witness p m a) := by
  intro i j hij
  unfold A_witness
  have h : i.val ≤ j.val := hij
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- Exact `D_val` on Branch 1 (`B = A`, `B_* = 1`): equals `∑ i, posPart (c - A i)` for `c ≤ 1`. -/
lemma D_val_branch1 {p : ℕ} (hasStar : Bool) (A : Fin p → ℝ) (c : ℝ) (hc : c ≤ 1) :
    D_val hasStar A A 1 c = ∑ i : Fin p, posPart (c - A i) := by
  apply le_antisymm
  · unfold D_val; dsimp only; rw [finMax_le_iff]
    constructor
    · cases hasStar
      · simp
      · simp only [↓reduceIte, max_le_iff]; exact ⟨le_rfl, by linarith⟩
    · intro m
      have h1 : c - A m ≤ posPart (c - A m) := le_posPart _
      have h2 := Finset.add_sum_erase Finset.univ (fun i => posPart (c - A i)) (Finset.mem_univ m)
      linarith
  · exact sumH_le_D_val hasStar A A 1 c

/-- Exact `D_val` on Branch 2 (`hasStar = true`, `B = 0`, `B_* = 0`): equals `c + ∑ i, posPart (c - A i)` for `0 ≤ c`. -/
lemma D_val_branch2 {p : ℕ} (A : Fin p → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    D_val true A (fun _ => 0) 0 c = c + ∑ i : Fin p, posPart (c - A i) := by
  apply le_antisymm
  · unfold D_val; dsimp only; rw [finMax_le_iff]
    constructor
    · simp only [↓reduceIte, sub_zero, max_le_iff]; exact ⟨by linarith, le_rfl⟩
    · intro m
      have hnn : 0 ≤ posPart (c - A m) := posPart_nonneg _
      have h2 := Finset.add_sum_erase Finset.univ (fun i => posPart (c - A i)) (Finset.mem_univ m)
      linarith
  · simpa using Bstar_branch_le_D_val A (fun _ => 0) 0 c

/-- Helper: `∑ i : Fin p, (if i < n0 then c else 0)` and `∑ i : Fin p, (if i < n0 then i else 0)`. -/
lemma sum_fin_lt_const (p n0 : ℕ) (hn : n0 ≤ p) (c : ℝ) :
    (∑ i : Fin p, if i.val < n0 then c else 0) = (n0 : ℝ) * c := by
  have h1 : ∀ i : Fin p, (if i.val < n0 then c else 0) = c * (if i.val < n0 then (1 : ℝ) else 0) :=
    fun i => by split_ifs <;> ring
  simp_rw [h1, ← Finset.mul_sum]
  have hsplit : ∀ i : Fin p, (if i.val < n0 then (1 : ℝ) else 0) + (if n0 ≤ i.val then 1 else 0) = 1 :=
    fun i => by by_cases h : i.val < n0 <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> ring
  have htot : (∑ i : Fin p, ((if i.val < n0 then (1 : ℝ) else 0) + (if n0 ≤ i.val then 1 else 0))) = (p : ℝ) := by
    simp_rw [hsplit]; simp
  rw [Finset.sum_add_distrib, sum_ge_count p n0] at htot
  have hsub : ((p - n0 : ℕ) : ℝ) = (p : ℝ) - (n0 : ℝ) := by zify [hn]
  have hcnt : (∑ i : Fin p, if i.val < n0 then (1 : ℝ) else 0) = (n0 : ℝ) := by linarith
  rw [hcnt]; ring

lemma sum_fin_lt_val (p n0 : ℕ) (hn : n0 ≤ p) :
    (∑ i : Fin p, if i.val < n0 then (i.val : ℝ) else 0) = (n0 : ℝ) * ((n0 : ℝ) - 1) / 2 := by
  induction p with
  | zero =>
    have : n0 = 0 := by omega
    subst this; simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hnp : n0 ≤ p
    · rw [ih hnp, if_neg (by omega), add_zero]
    · have hneq : n0 = p + 1 := by omega
      subst hneq
      have hall : (∑ i : Fin p, if i.val < p + 1 then (i.val : ℝ) else 0) = ∑ i : Fin p, (i.val : ℝ) :=
        Finset.sum_congr rfl fun i _ => if_pos (by omega)
      rw [hall, sum_fin_val, if_pos (by omega)]
      rw [Nat.cast_add, Nat.cast_one]; ring

/-- Core algebraic identity for `A_witness p m a`:
    `∑ w_i A_i + (s + 2k) ∑ (1 - A_i) + ∑_{i,j} (1 - A_i - A_j)_+ = r s + m(m + 2k - r)/2`,
    completely independent of the anti-diagonal parameter `a`! -/
theorem F_main_eval_witness (k s r m a : ℕ)
    (hm : m ≤ 2 * min s r) (ha : 2 * a ≤ min m (2 * min s r - m)) :
    let p := min s r
    let A := A_witness p m a
    (∑ i : Fin p, A i) = (p : ℝ) - (m : ℝ) / 2 ∧
    (∑ i : Fin p, wCoeff s r i * A i)
      + ((s : ℝ) + 2 * (k : ℝ)) * (∑ i : Fin p, (1 - A i))
      + (∑ j : Fin p, ∑ i : Fin p, posPart (1 - A j - A i))
      = (r : ℝ) * (s : ℝ) + (m : ℝ) * ((m : ℝ) + 2 * (k : ℝ) - (r : ℝ)) / 2 := by
  intro p A
  let n0 : ℕ := (m - p) + a
  let n1 : ℕ := min p m - a
  have hle1 : n0 ≤ n1 := by omega
  have hle2 : n1 ≤ p := by omega
  have hn0p : n0 ≤ p := le_trans hle1 hle2
  have hsum_n0n1 : (n0 : ℝ) + (n1 : ℝ) = (m : ℝ) := by
    have : n0 + n1 = m := by omega
    exact_mod_cast this
  -- Rewrite A i as 1 - (1/2) * 1_{i < n0} - (1/2) * 1_{i < n1}!!
  have hA_decomp : ∀ i : Fin p,
      A i = 1 - (1 / 2 : ℝ) * (if i.val < n0 then 1 else 0)
              - (1 / 2 : ℝ) * (if i.val < n1 then 1 else 0) := by
    intro i; dsimp only [A, A_witness]
    by_cases h1 : i.val < n0
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]; ring
    · by_cases h2 : i.val < n1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; ring
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
  have hsumA : ∑ i : Fin p, A i = (p : ℝ) - (m : ℝ) / 2 := by
    simp_rw [hA_decomp]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_fin_lt_const p n0 hn0p 1, sum_fin_lt_const p n1 hle2 1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  refine ⟨hsumA, ?_⟩
  -- 1. Compute ∑ w_i A_i using hA_decomp and sum_fin_lt_val!
  have hsum_iA : ∑ i : Fin p, (i.val : ℝ) * A i =
      (p : ℝ) * ((p : ℝ) - 1) / 2
      - (1 / 2 : ℝ) * ((n0 : ℝ) * ((n0 : ℝ) - 1) / 2)
      - (1 / 2 : ℝ) * ((n1 : ℝ) * ((n1 : ℝ) - 1) / 2) := by
    have hterm : ∀ i : Fin p, (i.val : ℝ) * A i =
        (i.val : ℝ)
        - (1 / 2 : ℝ) * (if i.val < n0 then (i.val : ℝ) else 0)
        - (1 / 2 : ℝ) * (if i.val < n1 then (i.val : ℝ) else 0) := by
      intro i; rw [hA_decomp i]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [sum_fin_val p, sum_fin_lt_val p n0 hn0p, sum_fin_lt_val p n1 hle2]
  have hsum_wA : ∑ i : Fin p, wCoeff s r i * A i =
      ((s : ℝ) + (r : ℝ) - 1) * ((p : ℝ) - (m : ℝ) / 2)
      - 2 * ((p : ℝ) * ((p : ℝ) - 1) / 2
             - (1 / 2 : ℝ) * ((n0 : ℝ) * ((n0 : ℝ) - 1) / 2)
             - (1 / 2 : ℝ) * ((n1 : ℝ) * ((n1 : ℝ) - 1) / 2)) := by
    have hterm : ∀ i : Fin p, wCoeff s r i * A i =
        ((s : ℝ) + (r : ℝ) - 1) * A i - 2 * ((i.val : ℝ) * A i) := fun i => by
      rw [wCoeff_eq]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumA, hsum_iA]
  -- 2. Compute ∑_{j, i} posPart (1 - A j - A i) = n0 * n1!!
  --    Because (1 - A j - A i)_+ = (1/2) * 1_{j < n0} * 1_{i < n1} + (1/2) * 1_{j < n1} * 1_{i < n0}!!
  have hpair : ∀ j i : Fin p,
      posPart (1 - A j - A i) =
      (1 / 2 : ℝ) * (if j.val < n0 then 1 else 0) * (if i.val < n1 then 1 else 0)
      + (1 / 2 : ℝ) * (if j.val < n1 then 1 else 0) * (if i.val < n0 then 1 else 0) := by
    intro j i
    dsimp only [A, A_witness, posPart]
    by_cases hj0 : j.val < n0
    · by_cases hi0 : i.val < n0
      · rw [if_pos hj0, if_pos hi0, if_pos hj0, if_pos (by omega : i.val < n1),
            if_pos (by omega : j.val < n1), if_pos hi0]; norm_num
      · by_cases hi1 : i.val < n1
        · rw [if_pos hj0, if_neg hi0, if_pos hi1, if_pos hj0, if_pos hi1,
              if_pos (by omega : j.val < n1), if_neg hi0]; norm_num
        · rw [if_pos hj0, if_neg hi0, if_neg hi1, if_pos hj0, if_neg hi1,
              if_pos (by omega : j.val < n1), if_neg hi0]; norm_num
    · by_cases hj1 : j.val < n1
      · by_cases hi0 : i.val < n0
        · rw [if_neg hj0, if_pos hj1, if_pos hi0, if_neg hj0, if_pos (by omega : i.val < n1),
              if_pos hj1, if_pos hi0]; norm_num
        · by_cases hi1 : i.val < n1
          · rw [if_neg hj0, if_pos hj1, if_neg hi0, if_pos hi1, if_neg hj0, if_pos hi1,
                if_pos hj1, if_neg hi0]; norm_num
          · rw [if_neg hj0, if_pos hj1, if_neg hi0, if_neg hi1, if_neg hj0, if_neg hi1,
                if_pos hj1, if_neg hi0]; norm_num
      · rw [if_neg hj0, if_neg hj1, if_neg hj0, if_neg hj1]
        have hAi : 0 ≤ (if i.val < m - p + a then (0 : ℝ) else if i.val < min p m - a then 1 / 2 else 1) :=
          (A_witness_bounds p m a i).1
        rw [max_eq_left (by linarith)]; ring
  have hsum_pair : ∑ j : Fin p, ∑ i : Fin p, posPart (1 - A j - A i) = (n0 : ℝ) * (n1 : ℝ) := by
    simp_rw [hpair, Finset.sum_add_distrib]
    have hprod1 : ∑ j : Fin p, ∑ i : Fin p,
        (1 / 2 : ℝ) * (if j.val < n0 then (1 : ℝ) else 0) * (if i.val < n1 then (1 : ℝ) else 0)
        = (1 / 2 : ℝ) * ((n0 : ℝ) * (n1 : ℝ)) := by
      have h1 : ∀ j : Fin p, ∑ i : Fin p,
          (1 / 2 : ℝ) * (if j.val < n0 then (1 : ℝ) else 0) * (if i.val < n1 then (1 : ℝ) else 0)
          = (1 / 2 : ℝ) * (if j.val < n0 then (1 : ℝ) else 0) * (n1 : ℝ) := fun j => by
        rw [← Finset.mul_sum, sum_fin_lt_const p n1 hle2 1, mul_one]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_lt_const p n0 hn0p 1, mul_one]; ring
    have hprod2 : ∑ j : Fin p, ∑ i : Fin p,
        (1 / 2 : ℝ) * (if j.val < n1 then (1 : ℝ) else 0) * (if i.val < n0 then (1 : ℝ) else 0)
        = (1 / 2 : ℝ) * ((n1 : ℝ) * (n0 : ℝ)) := by
      have h1 : ∀ j : Fin p, ∑ i : Fin p,
          (1 / 2 : ℝ) * (if j.val < n1 then (1 : ℝ) else 0) * (if i.val < n0 then (1 : ℝ) else 0)
          = (1 / 2 : ℝ) * (if j.val < n1 then (1 : ℝ) else 0) * (n0 : ℝ) := fun j => by
        rw [← Finset.mul_sum, sum_fin_lt_const p n0 hn0p 1, mul_one]
      simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_lt_const p n1 hle2 1, mul_one]; ring
    rw [hprod1, hprod2]; ring
  have hsum_1mA : ∑ i : Fin p, (1 - A i) = (m : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, hsumA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hrs := min_mul_add_sub s r
  -- Now n0^2/2 + n1^2/2 + n0*n1 = (n0 + n1)^2 / 2 = m^2 / 2!!
  have hsq : ((n0 : ℝ) * ((n0 : ℝ) - 1) / 2 + (n1 : ℝ) * ((n1 : ℝ) - 1) / 2) + (n0 : ℝ) * (n1 : ℝ)
      = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [← hsum_n0n1]; ring
  rw [hsum_wA, hsum_1mA, hsum_pair]
  dsimp only [p] at hrs ⊢
  linarith [hrs, hsq]

/-- **Branch 1 Exact Evaluation**: Every canonical witness `(A_witness p m a, A_witness p m a, 1)`
    attains `F_branch1 k s r m` identically (independent of `a`). -/
theorem F_eval_branch1 (k s r m a : ℕ)
    (hm : m ≤ 2 * min s r) (ha : 2 * a ≤ min m (2 * min s r - m)) :
    let p := min s r
    let A := A_witness p m a
    F_obj k s r A A 1 = F_branch1 k s r m := by
  intro p A
  have hA_b := A_witness_bounds p m a
  have h1A : ∀ i : Fin p, posPart (1 - A i) = 1 - A i := fun i =>
    posPart_eq_of_nonneg (by linarith [(hA_b i).2])
  have hD1 := D_val_branch1 (decide (p < r)) A 1 le_rfl
  have hDj : ∀ j : Fin p, D_val (decide (p < r)) A A 1 (1 - A j) =
      ∑ i : Fin p, posPart (1 - A j - A i) := fun j =>
    D_val_branch1 (decide (p < r)) A (1 - A j) (by linarith [(hA_b j).1])
  have ⟨hsumA, hmain⟩ := F_main_eval_witness k s r m a hm ha
  have hsum_1mA : ∑ i : Fin p, (1 - A i) = (m : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, hsumA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hBs : (if decide (p < r) then ((r - p : ℕ) : ℝ) * (1 : ℝ) else 0) = (r : ℝ) - (p : ℝ) := by
    by_cases hpr : p < r
    · simp only [hpr, decide_true, ↓reduceIte, mul_one]
      have : p ≤ r := le_of_lt hpr; zify [this]
    · simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : p = r := by have := min_le_right s r; omega
      rw [this]; ring
  unfold F_obj F_branch1
  dsimp only
  change (∑ i : Fin p, wCoeff s r i * A i) + (∑ i : Fin p, A i)
    + (if decide (p < r) then ((r - p : ℕ) : ℝ) * 1 else 0)
    + ((s + k : ℕ) : ℝ) * D_val (decide (p < r)) A A 1 1
    + (k : ℝ) * (∑ i : Fin p, posPart (1 - A i))
    + (∑ j : Fin p, D_val (decide (p < r)) A A 1 (1 - A j)) = _
  rw [hD1, hBs]
  simp_rw [hDj, h1A]
  push_cast
  linarith [hsumA, hmain, hsum_1mA]

/-- **Branch 2 Exact Evaluation** (`s < r`): Every canonical witness `(A_witness s m a, 0, 0)`
    attains `F_branch2 k s r m` identically (independent of `a`). -/
theorem F_eval_branch2 (k s r m a : ℕ) (hsr : s < r)
    (hm : m ≤ 2 * min s r) (ha : 2 * a ≤ min m (2 * min s r - m)) :
    let p := min s r
    let A := A_witness p m a
    F_obj k s r A (fun _ => 0) 0 = F_branch2 k s r m := by
  intro p A
  have hp : p = s := min_eq_left (le_of_lt hsr)
  have hpr : p < r := by omega
  have hA_b := A_witness_bounds p m a
  have h1A : ∀ i : Fin p, posPart (1 - A i) = 1 - A i := fun i =>
    posPart_eq_of_nonneg (by linarith [(hA_b i).2])
  have hD1 : D_val true A (fun _ => 0) 0 1 = 1 + ∑ i : Fin p, posPart (1 - A i) :=
    D_val_branch2 A 1 zero_le_one
  have hDj : ∀ j : Fin p, D_val true A (fun _ => 0) 0 (1 - A j) =
      (1 - A j) + ∑ i : Fin p, posPart (1 - A j - A i) := fun j =>
    D_val_branch2 A (1 - A j) (by linarith [(hA_b j).2])
  have ⟨hsumA, hmain⟩ := F_main_eval_witness k s r m a hm ha
  have hsum_1mA : ∑ i : Fin p, (1 - A i) = (m : ℝ) / 2 := by
    rw [Finset.sum_sub_distrib, hsumA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  unfold F_obj F_branch2
  dsimp only
  change (∑ i : Fin p, wCoeff s r i * A i) + (∑ _i : Fin p, (0 : ℝ))
    + (if decide (p < r) then ((r - p : ℕ) : ℝ) * 0 else 0)
    + ((s + k : ℕ) : ℝ) * D_val (decide (p < r)) A (fun _ => 0) 0 1
    + (k : ℝ) * (∑ i : Fin p, posPart (1 - A i))
    + (∑ j : Fin p, D_val (decide (p < r)) A (fun _ => 0) 0 (1 - A j)) = _
  simp only [hpr, decide_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hD1]
  simp_rw [hDj, h1A, Finset.sum_add_distrib]
  push_cast
  linarith [hsumA, hmain, hsum_1mA]

/-- Helper: `parabolaMin base t mMax` is attained at an integer `m ≤ mMax`. -/
lemma parabolaMin_attained (base : ℝ) (t : ℤ) (mMax : ℕ) :
    ∃ m : ℕ, m ≤ mMax ∧ base + (m : ℝ) * ((m : ℝ) - (t : ℝ)) / 2 = parabolaMin base t mMax := by
  unfold parabolaMin
  by_cases h1 : t ≤ 0
  · refine ⟨0, Nat.zero_le _, ?_⟩; rw [if_pos h1]; simp
  · rw [if_neg h1]
    by_cases h2 : 2 * (mMax : ℤ) ≤ t
    · refine ⟨mMax, le_rfl, ?_⟩; rw [if_pos h2]
    · rw [if_neg h2]
      set q : ℕ := (t / 2).toNat
      have hq_cast : (q : ℤ) = t / 2 := Int.toNat_of_nonneg (by omega)
      have hqR : ((t / 2 : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast hq_cast.symm
      refine ⟨q, by omega, ?_⟩
      dsimp only; rw [hqR]
      by_cases he : t % 2 = 0
      · rw [if_pos he]
        have htR : (t : ℝ) = 2 * (q : ℝ) := by
          have : t = 2 * (q : ℤ) := by omega
          exact_mod_cast this
        rw [htR]; ring
      · rw [if_neg he]
        have htR : (t : ℝ) = 2 * (q : ℝ) + 1 := by
          have : t = 2 * (q : ℤ) + 1 := by omega
          exact_mod_cast this
        rw [htR]; ring

/-- **GRAND UNIVERSAL OPTIMALITY THEOREM (`F_attains_f_opt`)**:
    For ALL `k ≥ 1`, `s ≥ 0`, `r ≥ 1`, the exact minimum of `F_obj k s r` over the cone `C`
    (with `0 ≤ A_0 ≤ ... ≤ A_{p-1}`, `B_i ≥ 0`, `B_* ≥ 0`) is attained and equals `f_opt k s r`. -/
theorem F_attains_f_opt (k s r : ℕ) :
    ∃ (A B : Fin (min s r) → ℝ) (Bstar : ℝ),
      Monotone A ∧ (∀ i, 0 ≤ A i) ∧ (∀ i, 0 ≤ B i) ∧ 0 ≤ Bstar ∧
      F_obj k s r A B Bstar = f_opt k s r := by
  unfold f_opt; dsimp only
  set p := min s r
  set f1 := parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * p)
  have ⟨m1, hm1, hf1⟩ := parabolaMin_attained ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * p)
  have h1_wit : ∃ (A B : Fin p → ℝ) (Bstar : ℝ),
      Monotone A ∧ (∀ i, 0 ≤ A i) ∧ (∀ i, 0 ≤ B i) ∧ 0 ≤ Bstar ∧
      F_obj k s r A B Bstar = f1 := by
    refine ⟨A_witness p m1 0, A_witness p m1 0, 1, A_witness_mono p m1 0,
      fun i => (A_witness_bounds p m1 0 i).1,
      fun i => (A_witness_bounds p m1 0 i).1, zero_le_one, ?_⟩
    rw [F_eval_branch1 k s r m1 0 hm1 (Nat.zero_le _)]
    unfold F_branch1
    have htR : (((r : ℤ) + 1 - 2 * (k : ℤ) : ℤ) : ℝ) = (r : ℝ) + 1 - 2 * (k : ℝ) := by push_cast; ring
    dsimp only [f1]; rw [← hf1, htR]; ring
  by_cases hsr : s < r
  · rw [if_pos hsr]
    set f2 := parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)))
                ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
    by_cases h12 : f1 ≤ f2
    · rw [min_eq_left h12]; exact h1_wit
    · rw [min_eq_right (le_of_lt (not_le.mp h12))]
      have hp : p = s := min_eq_left (le_of_lt hsr)
      have ⟨m2, hm2, hf2⟩ := parabolaMin_attained ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)))
        ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
      refine ⟨A_witness p m2 0, fun _ => 0, 0, A_witness_mono p m2 0,
        fun i => (A_witness_bounds p m2 0 i).1, fun _ => le_rfl, le_rfl, ?_⟩
      rw [F_eval_branch2 k s r m2 0 hsr (by omega) (Nat.zero_le _)]
      unfold F_branch2
      have htR : (((r : ℤ) - 1 - 2 * (k : ℤ) : ℤ) : ℝ) = (r : ℝ) - 1 - 2 * (k : ℝ) := by push_cast; ring
      dsimp only [f2]; rw [← hf2, htR]; ring
  · rw [if_neg hsr]; exact h1_wit

/-! ## Part 4: Complete Closed-Form Aoyagi–Watanabe Formula, Exact Regimes, and Forcing -/

/-- Closed-form generic local learning coefficient `Λ(v, T, e, k)` (independent of `T ≥ 2`)
    for `v ≥ 2`, `k = e₀ ≥ 1`, `r = e - e₀ ≥ 1`. -/
def awLambda (v k r : ℕ) : ℝ :=
  if v ≤ k then (v : ℝ) * ((v : ℝ) - 1)
  else
    let n : ℕ := v - 1
    let s : ℕ := n - k
    let H : ℕ := r + 2 * k
    if s = 0 then
      if r < n then ((n : ℝ) * (2 * (v : ℝ) - 1) + (r : ℝ)) / 2
      else (v : ℝ) * ((v : ℝ) - 1)
    else
      let rStar : ℕ := max n (2 * s)
      if r ≤ 2 * k - 1 ∧ r < rStar then
        ((k : ℝ) * (2 * (v : ℝ) - 1) + (r : ℝ) * ((v : ℝ) - (k : ℝ))) / 2
      else if r < rStar then
        if H % 2 = 1 then
          (8 * (v : ℝ) * (H : ℝ) - ((H : ℝ) + 1) ^ 2) / 16
        else
          (8 * (v : ℝ) * (H : ℝ) - ((H : ℝ) + 1) ^ 2 + 1) / 16
      else if r = rStar then
        if s < k then (v : ℝ) * ((v : ℝ) - 1 + (k : ℝ)) / 2
        else 3 * (v : ℝ) * ((v : ℝ) - 1) / 4
      else if r ≤ 2 * k + 1 then
        ((k : ℝ) * (2 * (v : ℝ) - 1) + (r : ℝ) * (s : ℝ) + (n : ℝ)) / 2
      else if H ≤ 4 * n then
        if H % 2 = 1 then
          (v : ℝ) * ((v : ℝ) - 1) - (4 * (v : ℝ) - 3 - (H : ℝ)) ^ 2 / 16
        else
          (v : ℝ) * ((v : ℝ) - 1) - ((4 * (v : ℝ) - 3 - (H : ℝ)) ^ 2 - 1) / 16
      else
        (v : ℝ) * ((v : ℝ) - 1)

/-- Closed-form generic multiplicity `M(v, T, e, k)` (independent of `T ≥ 2`)
    for `v ≥ 2`, `k = e₀ ≥ 1`, `r = e - e₀ ≥ 1`. -/
def awMult (v k r : ℕ) : ℕ :=
  if v ≤ k then 1
  else
    let n : ℕ := v - 1
    let s : ℕ := n - k
    let H : ℕ := r + 2 * k
    if s = 0 then
      if r = n then 2 else 1
    else
      let rStar : ℕ := max n (2 * s)
      if r ≤ 2 * k - 1 ∧ r < rStar then 1
      else if r < rStar then
        if H % 2 = 1 then 1 + (H + 1 - 4 * k) / 4
        else (H + 4 - 4 * k) / 2
      else if r = rStar then
        if s < k then 2 else 2 * v - 4 * k + 1
      else if r ≤ 2 * k + 1 then 1
      else if H ≤ 4 * n then
        if H % 2 = 1 then 1 + min (H - 4 * k - 1) (4 * v - 3 - H) / 4
        else 1 + min ((H - 4 * k) / 2) ((4 * v - 2 - H) / 2)
      else 1

/-- Helper: exact evaluation of `parabolaMin` in integer parity form. -/
lemma parabolaMin_interior_even (base : ℝ) (t : ℤ) (mMax : ℕ)
    (h1 : 0 < t) (h2 : t < 2 * (mMax : ℤ)) (he : t % 2 = 0) :
    parabolaMin base t mMax = base - (t : ℝ) ^ 2 / 8 := by
  unfold parabolaMin; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos he]
  have hdiv : ((t / 2 : ℤ) : ℝ) = (t : ℝ) / 2 := by
    have : 2 * (t / 2) = t := by omega
    have hR : (2 : ℝ) * ((t / 2 : ℤ) : ℝ) = (t : ℝ) := by exact_mod_cast this
    linarith
  rw [hdiv]; ring

lemma parabolaMin_interior_odd (base : ℝ) (t : ℤ) (mMax : ℕ)
    (h1 : 0 < t) (h2 : t < 2 * (mMax : ℤ)) (ho : t % 2 = 1) :
    parabolaMin base t mMax = base - ((t : ℝ) ^ 2 - 1) / 8 := by
  unfold parabolaMin; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hdiv : ((t / 2 : ℤ) : ℝ) = ((t : ℝ) - 1) / 2 := by
    have : 2 * (t / 2) + 1 = t := by omega
    have hR : (2 : ℝ) * ((t / 2 : ℤ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast this
    linarith
  rw [hdiv]; ring

/-- **Main Closed-Form Equivalence (`awLambda_eq_f_opt`)**:
    For ALL `v ≥ 2`, `1 ≤ k ≤ v - 1`, `r ≥ 1` (with `s = v - 1 - k`),
    the closed-form Aoyagi–Watanabe formula `awLambda v k r` equals
    `(k * (2 * v - 1) + f_opt k (v - 1 - k) r) / 2`. -/
theorem awLambda_eq_f_opt (v k r : ℕ) (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) (hr1 : 1 ≤ r) :
    awLambda v k r = ((k : ℝ) * (2 * (v : ℝ) - 1) + f_opt k (v - 1 - k) r) / 2 := by
  let n : ℕ := v - 1
  let s : ℕ := n - k
  have hv_eq : (v : ℝ) = (n : ℝ) + 1 := by
    have : v = n + 1 := by omega
    exact_mod_cast this
  have hn_eq : (n : ℝ) = (s : ℝ) + (k : ℝ) := by
    have : n = s + k := by omega
    exact_mod_cast this
  unfold awLambda f_opt
  rw [if_neg (by omega)]
  dsimp only
  -- Split on s = 0 vs s ≥ 1
  by_cases hs0 : s = 0
  · rw [if_pos hs0]
    have hsr : s < r := by omega
    have hmin0 : min s r = 0 := by omega
    have hkn : k = n := by omega
    rw [if_pos hsr]
    have hf1 : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) = (r : ℝ) := by
      rw [hmin0, hs0]; unfold parabolaMin; dsimp only
      split_ifs <;> first | (exfalso; omega) | simp
    have hf2 : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s) = (k : ℝ) := by
      rw [hs0]; unfold parabolaMin; dsimp only
      split_ifs <;> first | (exfalso; omega) | simp
    rw [hf1, hf2]
    have hkR : (k : ℝ) = (n : ℝ) := by exact_mod_cast hkn
    by_cases hrn : r < n
    · rw [if_pos hrn, min_eq_left (by rw [hkR]; exact_mod_cast le_of_lt hrn), hkR]
    · rw [if_neg hrn, min_eq_right (by rw [hkR]; exact_mod_cast (by omega : n ≤ r)), hv_eq, hkR]; ring
  · rw [if_neg hs0]
    have hs1 : 1 ≤ s := by omega
    let rStar : ℕ := max n (2 * s)
    let H : ℕ := r + 2 * k
    have hHR : (H : ℝ) = (r : ℝ) + 2 * (k : ℝ) := by dsimp only [H]; push_cast; ring
    -- Case 1a: r ≤ 2k - 1 ∧ r < rStar
    by_cases hc1a : r ≤ 2 * k - 1 ∧ r < rStar
    · rw [if_pos hc1a]
      have ht1_le : (r : ℤ) + 1 - 2 * (k : ℤ) ≤ 0 := by omega
      have hf1 : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r)
          = (r : ℝ) * ((s : ℝ) + 1) := by unfold parabolaMin; rw [if_pos ht1_le]
      rw [hf1]
      by_cases hsr : s < r
      · rw [if_pos hsr]
        have ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0 := by omega
        have hf2 : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
            = (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)) := by unfold parabolaMin; rw [if_pos ht2_le]
        rw [hf2]
        have h12 : (r : ℝ) * ((s : ℝ) + 1) ≤ (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)) := by
          have : r ≤ s + k := by omega
          have hR : (r : ℝ) ≤ (s : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith
        rw [min_eq_left h12, hv_eq, hn_eq]; ring
      · rw [if_neg hsr, hv_eq, hn_eq]; ring
    · rw [if_neg hc1a]
      -- Case 1b: r < rStar (so 2k ≤ r < 2s and s > k)
      by_cases hc1b : r < rStar
      · rw [if_pos hc1b]
        have h2kr : 2 * k ≤ r := by omega
        have hr2s : r < 2 * s := by omega
        have ht1_pos : (0 : ℤ) < (r : ℤ) + 1 - 2 * (k : ℤ) := by omega
        have ht1_lt : (r : ℤ) + 1 - 2 * (k : ℤ) < 2 * ((2 * min s r : ℕ) : ℤ) := by omega
        have hpar : (H % 2 = 1) ↔ (((r : ℤ) + 1 - 2 * (k : ℤ)) % 2 = 0) := by omega
        have hf1_eq : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) =
            if H % 2 = 1 then
              (r : ℝ) * ((s : ℝ) + 1) - ((r : ℝ) + 1 - 2 * (k : ℝ)) ^ 2 / 8
            else
              (r : ℝ) * ((s : ℝ) + 1) - (((r : ℝ) + 1 - 2 * (k : ℝ)) ^ 2 - 1) / 8 := by
          by_cases hodd : H % 2 = 1
          · rw [if_pos hodd, parabolaMin_interior_even _ _ _ ht1_pos ht1_lt (hpar.mp hodd)]
            push_cast; ring
          · rw [if_neg hodd, parabolaMin_interior_odd _ _ _ ht1_pos ht1_lt (by omega)]
            push_cast; ring
        -- When s < r, show f1 ≤ f2
        have hmin_eq : (if s < r then
            min (parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r))
                (parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s))
            else parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r))
          = parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) := by
          by_cases hsr : s < r
          · rw [if_pos hsr]; apply min_eq_left
            rw [hf1_eq]
            by_cases ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0
            · -- Here r = 2k (H even) or r = 2k + 1 (H odd)
              unfold parabolaMin; rw [if_pos ht2_le]
              by_cases hreq : r = 2 * k
              · have hev : ¬(H % 2 = 1) := by omega
                rw [if_neg hev]
                have hrR : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hreq
                have hks : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : k ≤ s)
                rw [hrR]; linarith
              · have hreq1 : r = 2 * k + 1 := by omega
                have hodd : H % 2 = 1 := by omega
                rw [if_pos hodd]
                have hrR : (r : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hreq1
                have hks : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ s)
                rw [hrR]; linarith
            · have ht2_pos : (0 : ℤ) < (r : ℤ) - 1 - 2 * (k : ℤ) := by omega
              have ht2_lt : (r : ℤ) - 1 - 2 * (k : ℤ) < 2 * ((2 * s : ℕ) : ℤ) := by omega
              have hsr2 : (r : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (le_of_lt hr2s)
              by_cases hodd : H % 2 = 1
              · rw [if_pos hodd, parabolaMin_interior_even _ _ _ ht2_pos ht2_lt (by omega)]
                push_cast; linarith
              · rw [if_neg hodd, parabolaMin_interior_odd _ _ _ ht2_pos ht2_lt (by omega)]
                push_cast; linarith
          · rw [if_neg hsr]
        rw [hmin_eq, hf1_eq]
        by_cases hodd : H % 2 = 1
        · rw [if_pos hodd, if_pos hodd, hv_eq, hn_eq, hHR]; ring
        · rw [if_neg hodd, if_neg hodd, hv_eq, hn_eq, hHR]; ring
      · rw [if_neg hc1b]
        -- Now r ≥ rStar = max n (2*s), so s < r ALWAYS!
        have hsr : s < r := by omega
        rw [if_pos hsr]
        -- Case T: r = rStar
        by_cases hcT : r = rStar
        · rw [if_pos hcT]
          by_cases hsk : s < k
          · rw [if_pos hsk]
            have hrn : r = n := by omega
            have ht1_le : (r : ℤ) + 1 - 2 * (k : ℤ) ≤ 0 := by omega
            have ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0 := by omega
            have hf1 : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r)
                = (r : ℝ) * ((s : ℝ) + 1) := by unfold parabolaMin; rw [if_pos ht1_le]
            have hf2 : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
                = (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)) := by unfold parabolaMin; rw [if_pos ht2_le]
            rw [hf1, hf2]
            have hrR : (r : ℝ) = (s : ℝ) + (k : ℝ) := by
              have : r = s + k := by omega
              exact_mod_cast this
            rw [hrR, min_eq_left (by linarith), hv_eq, hn_eq]; ring
          · rw [if_neg hsk]
            have hr2s : r = 2 * s := by omega
            have hrR : (r : ℝ) = 2 * (s : ℝ) := by exact_mod_cast hr2s
            have ht1_pos : (0 : ℤ) < (r : ℤ) + 1 - 2 * (k : ℤ) := by omega
            have ht1_lt : (r : ℤ) + 1 - 2 * (k : ℤ) < 2 * ((2 * min s r : ℕ) : ℤ) := by omega
            have hf1 : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r)
                = (r : ℝ) * ((s : ℝ) + 1) - (((r : ℝ) + 1 - 2 * (k : ℝ)) ^ 2 - 1) / 8 := by
              rw [parabolaMin_interior_odd _ _ _ ht1_pos ht1_lt (by omega)]; push_cast; ring
            have hf2 : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
                = (r : ℝ) * ((s : ℝ) + 1) - (((r : ℝ) + 1 - 2 * (k : ℝ)) ^ 2 - 1) / 8 := by
              by_cases hkeq : s = k
              · have ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0 := by omega
                unfold parabolaMin; rw [if_pos ht2_le]
                have hskR : (s : ℝ) = (k : ℝ) := by exact_mod_cast hkeq
                rw [hrR, hskR]; ring
              · have ht2_pos : (0 : ℤ) < (r : ℤ) - 1 - 2 * (k : ℤ) := by omega
                have ht2_lt : (r : ℤ) - 1 - 2 * (k : ℤ) < 2 * ((2 * s : ℕ) : ℤ) := by omega
                rw [parabolaMin_interior_odd _ _ _ ht2_pos ht2_lt (by omega)]
                push_cast; rw [hrR]; ring
            rw [hf1, hf2, min_self, hv_eq, hn_eq, hrR]; ring
        · rw [if_neg hcT]
          -- Now r > rStar = max n (2*s), so f2 ≤ f1 ALWAYS!
          have hr_gt_n : n < r := by omega
          have hr_gt_2s : 2 * s < r := by omega
          have hmin_eq :
              min (parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r))
                  (parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s))
              = parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s) := by
            apply min_eq_right
            -- Prove f2 ≤ f1 directly using parabolaMin ≤ every m!
            -- Even simpler: compare f2 vs f1 in the 3 ranges of t1 = r + 1 - 2k
            have hmin_s : min s r = s := min_eq_left (le_of_lt hsr)
            rw [hmin_s]
            by_cases ht1_le : (r : ℤ) + 1 - 2 * (k : ℤ) ≤ 0
            · have ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0 := by omega
              unfold parabolaMin; rw [if_pos ht1_le, if_pos ht2_le]
              have : (s : ℝ) + (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : s + k ≤ r)
              linarith
            · by_cases ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0
              · -- Here r = 2k or r = 2k + 1 (since t1 ≥ 1 and t2 ≤ 0)
                have h1 : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
                    = (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ)) := by unfold parabolaMin; rw [if_pos ht2_le]
                rw [h1]
                have ht1_lt : (r : ℤ) + 1 - 2 * (k : ℤ) < 2 * ((2 * s : ℕ) : ℤ) := by omega
                by_cases hreq : r = 2 * k
                · rw [parabolaMin_interior_odd _ _ _ (by omega) ht1_lt (by omega)]
                  have hrR : (r : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hreq
                  have hsrR : (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : s ≤ k)
                  push_cast; rw [hrR]; linarith
                · have hreq1 : r = 2 * k + 1 := by omega
                  rw [parabolaMin_interior_even _ _ _ (by omega) ht1_lt (by omega)]
                  have hrR : (r : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hreq1
                  have hsrR : 2 * (s : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ 2 * k)
                  push_cast; rw [hrR]; linarith
              · by_cases ht1_hi : 2 * ((2 * s : ℕ) : ℤ) ≤ (r : ℤ) + 1 - 2 * (k : ℤ)
                · -- t1 ≥ 4s: f1 = r(s+1) + 2s(2s - t1)/2 = 2s^2 + 2sk + r - s, while f2 ≤ F2(2s) = 2s^2 + 2sk + s + k
                  have hf1_hi : parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * s)
                      = (r : ℝ) * ((s : ℝ) + 1) + (2 * (s : ℝ)) * (2 * (s : ℝ) - ((r : ℝ) + 1 - 2 * (k : ℝ))) / 2 := by
                    unfold parabolaMin; rw [if_neg ht1_le, if_pos ht1_hi]; push_cast; ring
                  -- Also parabolaMin f2 ≤ F2(2s) = r*s + (s+k) + 2s*(2s - (r - 1 - 2k))/2!
                  have hf2_le_2s : parabolaMin ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))) ((r : ℤ) - 1 - 2 * (k : ℤ)) (2 * s)
                      ≤ (r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))
                        + (2 * (s : ℝ)) * (2 * (s : ℝ) - ((r : ℝ) - 1 - 2 * (k : ℝ))) / 2 := by
                    by_cases ht2_hi : 2 * ((2 * s : ℕ) : ℤ) ≤ (r : ℤ) - 1 - 2 * (k : ℤ)
                    · unfold parabolaMin; rw [if_neg ht2_le, if_pos ht2_hi]; push_cast; linarith
                    · by_cases he : ((r : ℤ) - 1 - 2 * (k : ℤ)) % 2 = 0
                      · rw [parabolaMin_interior_even _ _ _ (by omega) (by omega) he]
                        push_cast; nlinarith [sq_nonneg (4 * (s : ℝ) - ((r : ℝ) - 1 - 2 * (k : ℝ)))]
                      · rw [parabolaMin_interior_odd _ _ _ (by omega) (by omega) (by omega)]
                        push_cast
                        have hdiff : (1 : ℤ) ≤ 4 * (s : ℤ) - ((r : ℤ) - 1 - 2 * (k : ℤ)) := by omega
                        have hdiffR : (1 : ℝ) ≤ 4 * (s : ℝ) - ((r : ℝ) - 1 - 2 * (k : ℝ)) := by
                          have hR : ((1 : ℤ) : ℝ) ≤ ((4 * (s : ℤ) - ((r : ℤ) - 1 - 2 * (k : ℤ)) : ℤ) : ℝ) :=
                            by exact_mod_cast hdiff
                          push_cast at hR; exact hR
                        nlinarith
                  rw [hf1_hi]
                  have h3s : 3 * (s : ℝ) + (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3 * s + k ≤ r)
                  have hgap : (r : ℝ) * ((s : ℝ) + 1) + (2 * (s : ℝ)) * (2 * (s : ℝ) - ((r : ℝ) + 1 - 2 * (k : ℝ))) / 2
                      - ((r : ℝ) * (s : ℝ) + ((s : ℝ) + (k : ℝ))
                        + (2 * (s : ℝ)) * (2 * (s : ℝ) - ((r : ℝ) - 1 - 2 * (k : ℝ))) / 2)
                      = (r : ℝ) - 3 * (s : ℝ) - (k : ℝ) := by ring
                  linarith
                · -- Both t1 and t2 are interior!
                  have hr2sR : 2 * (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_of_lt hr_gt_2s)
                  by_cases he : ((r : ℤ) - 1 - 2 * (k : ℤ)) % 2 = 0
                  · rw [parabolaMin_interior_even _ _ _ (by omega) (by omega) he,
                        parabolaMin_interior_even _ _ _ (by omega) (by omega) (by omega)]
                    push_cast; linarith
                  · rw [parabolaMin_interior_odd _ _ _ (by omega) (by omega) (by omega),
                        parabolaMin_interior_odd _ _ _ (by omega) (by omega) (by omega)]
                    push_cast; linarith
          rw [hmin_eq]
          -- Now evaluate f2 in Regimes 2a, 2b, 2c!
          by_cases hc2a : r ≤ 2 * k + 1
          · rw [if_pos hc2a]
            have ht2_le : (r : ℤ) - 1 - 2 * (k : ℤ) ≤ 0 := by omega
            unfold parabolaMin; rw [if_pos ht2_le, hn_eq]; ring
          · rw [if_neg hc2a]
            by_cases hc2b : H ≤ 4 * n
            · rw [if_pos hc2b]
              have ht2_pos : (0 : ℤ) < (r : ℤ) - 1 - 2 * (k : ℤ) := by omega
              have ht2_lt : (r : ℤ) - 1 - 2 * (k : ℤ) < 2 * ((2 * s : ℕ) : ℤ) := by omega
              by_cases hodd : H % 2 = 1
              · rw [if_pos hodd, parabolaMin_interior_even _ _ _ ht2_pos ht2_lt (by omega)]
                push_cast; rw [hv_eq, hn_eq]; ring
              · rw [if_neg hodd, parabolaMin_interior_odd _ _ _ ht2_pos ht2_lt (by omega)]
                push_cast; rw [hv_eq, hn_eq]; ring
            · rw [if_neg hc2b]
              have ht2_hi : 2 * ((2 * s : ℕ) : ℤ) ≤ (r : ℤ) - 1 - 2 * (k : ℤ) := by omega
              unfold parabolaMin; rw [if_neg (by omega), if_pos ht2_hi]
              push_cast; rw [hv_eq, hn_eq]; ring

/-- **Universal Quarter-Integer Theorem**: For ALL `v ≥ 2`, `k ≥ 1`, `r ≥ 1`,
    `4 * awLambda v k r` is an integer! -/
theorem four_mul_awLambda_int (v k r : ℕ) :
    ∃ z : ℤ, 4 * awLambda v k r = (z : ℝ) := by
  unfold awLambda
  dsimp only
  split_ifs
  · exact ⟨4 * (v : ℤ) * ((v : ℤ) - 1), by push_cast; ring⟩
  · exact ⟨2 * (((v - 1 : ℕ) : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ)), by push_cast; ring⟩
  · exact ⟨4 * (v : ℤ) * ((v : ℤ) - 1), by push_cast; ring⟩
  · exact ⟨2 * ((k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v : ℤ) - (k : ℤ))), by push_cast; ring⟩
  · let H : ℕ := r + 2 * k
    have hev : 2 ∣ (H + 1) := by omega
    rcases hev with ⟨m, hm⟩
    refine ⟨2 * (v : ℤ) * (H : ℤ) - (m : ℤ) ^ 2, ?_⟩
    have hmR : ((r + 2 * k : ℕ) : ℝ) + 1 = 2 * (m : ℝ) := by exact_mod_cast hm
    dsimp only [H]; push_cast at hmR ⊢; linear_combination -(((r : ℝ) + 2 * (k : ℝ) + 1 + 2 * (m : ℝ)) / 4) * hmR
  · let H : ℕ := r + 2 * k
    have hev : 2 ∣ H := by omega
    rcases hev with ⟨m, hm⟩
    refine ⟨2 * (v : ℤ) * (H : ℤ) - (m : ℤ) * ((m : ℤ) + 1), ?_⟩
    have hmR : ((r + 2 * k : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    dsimp only [H]; push_cast at hmR ⊢; linear_combination -(((r : ℝ) + 2 * (k : ℝ) + 2 * (m : ℝ) + 2) / 4) * hmR
  · exact ⟨2 * ((v : ℤ) * ((v : ℤ) - 1 + (k : ℤ))), by push_cast; ring⟩
  · exact ⟨3 * (v : ℤ) * ((v : ℤ) - 1), by push_cast; ring⟩
  · exact ⟨2 * ((k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * (((v - 1 - k : ℕ) : ℤ)) + ((v - 1 : ℕ) : ℤ)),
      by push_cast; ring⟩
  · let H : ℕ := r + 2 * k
    have hev : 2 ∣ (4 * (v : ℤ) - 3 - (H : ℤ)) := by omega
    rcases hev with ⟨m, hm⟩
    refine ⟨4 * (v : ℤ) * ((v : ℤ) - 1) - m ^ 2, ?_⟩
    have hmR : 4 * (v : ℝ) - 3 - ((r + 2 * k : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    push_cast at hmR ⊢; linear_combination -((4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) + 2 * (m : ℝ)) / 4) * hmR
  · let H : ℕ := r + 2 * k
    have hev : 2 ∣ (4 * (v : ℤ) - 4 - (H : ℤ)) := by omega
    rcases hev with ⟨m, hm⟩
    refine ⟨4 * (v : ℤ) * ((v : ℤ) - 1) - m * (m + 1), ?_⟩
    have hmR : 4 * (v : ℝ) - 3 - ((r + 2 * k : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      have : 4 * (v : ℤ) - 3 - (H : ℤ) = 2 * m + 1 := by omega
      exact_mod_cast this
    push_cast at hmR ⊢; linear_combination -((4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) + 2 * (m : ℝ) + 1) / 4) * hmR
  · exact ⟨4 * (v : ℤ) * ((v : ℤ) - 1), by push_cast; ring⟩

/-- **Phase Transition Theorem**: Whenever `s = v - 1 - k ≥ k` (`v ≥ 3`, `1 ≤ k`, `2*k ≤ v - 1`),
    at the phase transition `r = 2 * (v - 1 - k)` (i.e. `e + e₀ = 2(v - 1)`),
    `Λ = 3/4 * v(v - 1)` and `M = 2v - 4k + 1`. -/
theorem phase_transition_exact (v k : ℕ) (hv : 3 ≤ v) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ v - 1) :
    awLambda v k (2 * (v - 1 - k)) = 3 * (v : ℝ) * ((v : ℝ) - 1) / 4 ∧
    awMult v k (2 * (v - 1 - k)) = 2 * v - 4 * k + 1 := by
  have hs0 : v - 1 - k ≠ 0 := by omega
  have hrStar : max (v - 1) (2 * (v - 1 - k)) = 2 * (v - 1 - k) := by omega
  constructor
  · unfold awLambda; dsimp only
    rw [if_neg (by omega), if_neg hs0, hrStar, if_neg (by omega), if_neg (by omega),
        if_pos rfl, if_neg (by omega)]
  · unfold awMult; dsimp only
    rw [if_neg (by omega), if_neg hs0, hrStar, if_neg (by omega), if_neg (by omega),
        if_pos rfl, if_neg (by omega)]

/-- **Exact Saturation Theorem**: For `v ≥ 2`, `1 ≤ k ≤ v - 2` (`s = v - 1 - k ≥ 1`),
    let `rSat = 4 * (v - 1 - k) + 2 * k` (`e + e₀ = 4(v - 1)`).
    - At `r = rSat`: `Λ = v(v - 1)` and `M = 2`.
    - For `r > rSat`: `Λ = v(v - 1)` and `M = 1`.
    - For `r < rSat`: `Λ < v(v - 1)` (strictly below the ceiling). -/
theorem saturation_exact (v k r : ℕ) (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v - 2) (hr1 : 1 ≤ r) :
    let rSat : ℕ := 4 * (v - 1 - k) + 2 * k
    (r = rSat → awLambda v k r = (v : ℝ) * ((v : ℝ) - 1) ∧ awMult v k r = 2) ∧
    (rSat < r → awLambda v k r = (v : ℝ) * ((v : ℝ) - 1) ∧ awMult v k r = 1) ∧
    (r < rSat → awLambda v k r < (v : ℝ) * ((v : ℝ) - 1)) := by
  intro rSat
  have hs0 : v - 1 - k ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hH : r + 2 * k = 4 * (v - 1) := by omega
    have hHev : (r + 2 * k) % 2 = 0 := by omega
    constructor
    · unfold awLambda; dsimp only
      rw [if_neg (by omega), if_neg hs0, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have hHR : ((r + 2 * k : ℕ) : ℝ) = 4 * (v : ℝ) - 4 := by
        have : r + 2 * k + 4 = 4 * v := by omega
        have hR : ((r + 2 * k : ℕ) : ℝ) + 4 = 4 * (v : ℝ) := by exact_mod_cast this
        linarith
      rw [hHR]; ring
    · unfold awMult; dsimp only
      rw [if_neg (by omega), if_neg hs0, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      omega
  · intro hgt
    constructor
    · unfold awLambda; dsimp only
      rw [if_neg (by omega), if_neg hs0, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · unfold awMult; dsimp only
      rw [if_neg (by omega), if_neg hs0, if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro hlt
    have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    unfold awLambda; dsimp only
    rw [if_neg (by omega), if_neg hs0]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · -- 1a: r ≤ 2k - 1 and r < max (v - 1) (2(v - 1 - k)) ⇒ k(2v-1) + r(v-k) < 2v(v-1)
      have hZ : (k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v : ℤ) - (k : ℤ)) < 2 * (v : ℤ) * ((v : ℤ) - 1) := by
        have hkvZ : (k : ℤ) + 2 ≤ (v : ℤ) := by omega
        have hr1Z : (r : ℤ) ≤ 2 * (k : ℤ) - 1 := by omega
        have hr2Z : (r : ℤ) < (v : ℤ) - 1 ∨ (r : ℤ) < 2 * ((v : ℤ) - 1 - (k : ℤ)) := by omega
        rcases hr2Z with hlt1 | hlt2 <;> nlinarith
      have hR : (k : ℝ) * (2 * (v : ℝ) - 1) + (r : ℝ) * ((v : ℝ) - (k : ℝ)) < 2 * (v : ℝ) * ((v : ℝ) - 1) := by
        have h' : (((k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v : ℤ) - (k : ℤ)) : ℤ) : ℝ)
            < ((2 * (v : ℤ) * ((v : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hZ
        push_cast at h'; exact h'
      linarith
    · -- 1b, H odd
      have hHlt : (r + 2 * k : ℝ) < 2 * (v : ℝ) - 2 := by
        have : r + 2 * k < 2 * v - 2 := by omega
        have h2v : 2 ≤ 2 * v := by omega
        zify [h2v] at this; exact_mod_cast this
      push_cast; nlinarith [sq_nonneg (4 * (v : ℝ) - 1 - ((r : ℝ) + 2 * (k : ℝ)))]
    · -- 1b, H even
      have hHlt : (r + 2 * k : ℝ) < 2 * (v : ℝ) - 2 := by
        have : r + 2 * k < 2 * v - 2 := by omega
        have h2v : 2 ≤ 2 * v := by omega
        zify [h2v] at this; exact_mod_cast this
      push_cast; nlinarith [sq_nonneg (4 * (v : ℝ) - 1 - ((r : ℝ) + 2 * (k : ℝ)))]
    · -- T, s < k
      have hklt : (k : ℝ) < (v : ℝ) - 1 := by
        have : k + 1 < v := by omega
        have : (k : ℝ) + 1 < (v : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · -- T, s ≥ k: 3/4 v(v-1) < v(v-1)
      nlinarith
    · -- 2a: r ≤ 2k + 1 and k ≤ v - 2 ⇒ k(2v-1) + r(v-1-k) + (v-1) < 2v(v-1)
      have hlt' : (k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v - 1 - k : ℕ) : ℤ) + ((v - 1 : ℕ) : ℤ)
          < 2 * (v : ℤ) * ((v : ℤ) - 1) := by
        have hvk : k ≤ v - 1 := by omega
        have h1v : 1 ≤ v := by omega
        have hkv2 : (k : ℤ) + 2 ≤ (v : ℤ) := by omega
        have hrZ : (r : ℤ) ≤ 2 * (k : ℤ) + 1 := by omega
        zify [hvk, h1v]
        nlinarith
      have hR : (k : ℝ) * (2 * (v : ℝ) - 1) + (r : ℝ) * ((v - 1 - k : ℕ) : ℝ) + ((v - 1 : ℕ) : ℝ)
          < 2 * (v : ℝ) * ((v : ℝ) - 1) := by
        have h' : (((k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v - 1 - k : ℕ) : ℤ) + ((v - 1 : ℕ) : ℤ) : ℤ) : ℝ)
            < ((2 * (v : ℤ) * ((v : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hlt'
        push_cast at h'; exact h'
      linarith
    · -- 2b, H odd: (4v - 3 - H)^2 > 0 since H ≤ 4v - 5 ⇒ 4v - 3 - H ≥ 2
      have hd : 2 ≤ 4 * (v : ℝ) - 3 - ((r + 2 * k : ℕ) : ℝ) := by
        have : r + 2 * k + 5 ≤ 4 * v := by omega
        have hR : ((r + 2 * k : ℕ) : ℝ) + 5 ≤ 4 * (v : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · -- 2b, H even: r < rSat ⇒ H ≤ 4v - 6 ⇒ 4v - 3 - H ≥ 3 ⇒ (4v - 3 - H)^2 - 1 ≥ 8 > 0
      have hd : 3 ≤ 4 * (v : ℝ) - 3 - ((r + 2 * k : ℕ) : ℝ) := by
        have : r + 2 * k + 6 ≤ 4 * v := by omega
        have hR : ((r + 2 * k : ℕ) : ℝ) + 6 ≤ 4 * (v : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    · -- impossible since r < rSat ⇒ H ≤ 4n
      exfalso; omega

/-- **Branch-2 `B_m = 0` Forcing Lemma**: When `s < r` and `B_* = 0`, `D_val` is independent
    of `B_1, ..., B_s`, so `F_obj k s r A B 0 = F_obj k s r A 0 0 + ∑ m, B m`.
    Consequently, any minimizer with `B_* = 0` automatically has `B_m = 0` for all `m`. -/
theorem Bstar_zero_implies_F_splits (k s r : ℕ) (hsr : s < r)
    (A B : Fin (min s r) → ℝ) (hA1 : ∀ i, A i ≤ 1) (hB0 : ∀ i, 0 ≤ B i) :
    F_obj k s r A B 0 = F_obj k s r A (fun _ => 0) 0 + ∑ m : Fin (min s r), B m := by
  let p := min s r
  have hpr : p < r := by omega
  have hD_eq : ∀ c : ℝ, 0 ≤ c → D_val true A B 0 c = D_val true A (fun _ => 0) 0 c := by
    intro c hc
    rw [D_val_branch2 A c hc]
    apply le_antisymm
    · unfold D_val; dsimp only; rw [finMax_le_iff]
      constructor
      · simp only [↓reduceIte, sub_zero, max_le_iff]; exact ⟨by linarith, le_rfl⟩
      · intro m
        have hnn : 0 ≤ posPart (c - A m) := posPart_nonneg _
        have h2 := Finset.add_sum_erase Finset.univ (fun i => posPart (c - A i)) (Finset.mem_univ m)
        linarith [hB0 m]
    · simpa using Bstar_branch_le_D_val A B 0 c
  unfold F_obj; dsimp only
  simp only [show min s r < r from hpr, decide_true, ↓reduceIte, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [hD_eq 1 zero_le_one]
  have hDj : ∀ j : Fin (min s r), D_val true A B 0 (1 - A j) = D_val true A (fun _ => 0) 0 (1 - A j) :=
    fun j => hD_eq (1 - A j) (by linarith [hA1 j])
  simp_rw [hDj]; ring

/-- **Exact Quarter-Integer Characterization (`awLambda_not_half_int_iff`)**:
    For all `v ≥ 2, 1 ≤ k ≤ v - 1, r ≥ 1`, `awLambda v k r` is NOT a half-integer
    (`¬ ∃ z : ℤ, 2 * awLambda v k r = z`) if and only if `k ≤ v - 2` (`s = v - 1 - k ≥ 1`) and
    either:
    - Regime 1b with `H = r + 2k ≡ 1 (mod 4)` (`2k ≤ r < 2s ∧ (r + 2k) % 4 = 1`), or
    - Regime 2b with `H = r + 2k ≡ 3 (mod 4)` (`max (2k + 2) (2s + 1) ≤ r ≤ 4s + 2k ∧ (r + 2k) % 4 = 3`). -/
theorem awLambda_not_half_int_iff (v k r : ℕ) (hv : 2 ≤ v) (hk1 : 1 ≤ k) (hkv : k ≤ v - 1) (hr1 : 1 ≤ r) :
    (¬ ∃ z : ℤ, 2 * awLambda v k r = (z : ℝ)) ↔
      (k ≤ v - 2 ∧
        ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
         (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by
  have half_int_iff_odd_num : ∀ (a : ℤ), (¬ ∃ z : ℤ, ((a : ℝ) / 2) = (z : ℝ)) ↔ a % 2 = 1 := by
    intro a
    constructor
    · intro h
      by_contra hne
      have hev : 2 ∣ a := by omega
      rcases hev with ⟨m, hm⟩
      apply h; refine ⟨m, ?_⟩
      have hmR : (a : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
      linarith
    · intro hodd ⟨z, hz⟩
      have h2 : (a : ℝ) = 2 * (z : ℝ) := by linarith
      have h2Z : a = 2 * z := by exact_mod_cast h2
      omega
  have two_mul_int : ∀ (z : ℤ), ∃ w : ℤ, 2 * ((z : ℝ) / 2) = (w : ℝ) := fun z => ⟨z, by ring⟩
  unfold awLambda; dsimp only
  rw [if_neg (by omega)]
  by_cases hs0 : v - 1 - k = 0
  · rw [if_pos hs0]
    have hnot : ¬ (k ≤ v - 2 ∧
        ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
         (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by
      omega
    rw [iff_false_right hnot, not_not]
    split_ifs
    · refine ⟨((v - 1 : ℕ) : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ), ?_⟩; push_cast; ring
    · refine ⟨2 * (v : ℤ) * ((v : ℤ) - 1), ?_⟩; push_cast; ring
  · rw [if_neg hs0]
    have hkv2 : k ≤ v - 2 := by omega
    split_ifs with h1a h1b hH1 hT hsk h2a h2b hH2
    · -- 1a: half-integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      refine ⟨(k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v : ℤ) - (k : ℤ)), ?_⟩; push_cast; ring
    · -- 1b, H odd
      let H : ℕ := r + 2 * k
      have h2m : ∃ m : ℤ, (H : ℤ) + 1 = 2 * m := ⟨((H + 1) / 2 : ℕ), by omega⟩
      rcases h2m with ⟨m, hm⟩
      have hmR : ((r : ℝ) + 2 * (k : ℝ)) + 1 = 2 * (m : ℝ) := by
        have : ((H : ℤ) + 1 : ℤ) = 2 * m := hm
        have hR : (((H : ℤ) + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by exact_mod_cast this
        dsimp only [H] at hR; push_cast at hR; exact hR
      have hval : 2 * ((8 * (v : ℝ) * ((r + 2 * k : ℕ) : ℝ) - (((r + 2 * k : ℕ) : ℝ) + 1) ^ 2) / 16)
          = (((2 * (v : ℤ) * (H : ℤ) - m ^ 2 : ℤ) : ℝ) / 2) := by
        dsimp only [H]; push_cast; linear_combination -(((r : ℝ) + 2 * (k : ℝ) + 1 + 2 * (m : ℝ)) / 8) * hmR
      rw [hval, half_int_iff_odd_num]
      have hsq : (2 * (v : ℤ) * (H : ℤ) - m ^ 2) % 2 = 1 ↔ m % 2 = 1 := by
        have h1 : (2 * (v : ℤ) * (H : ℤ) - m ^ 2) % 2 = (-(m * m)) % 2 := by
          have : 2 * (v : ℤ) * (H : ℤ) - m ^ 2 = 2 * ((v : ℤ) * (H : ℤ)) + (-(m * m)) := by ring
          rw [this, Int.mul_add_emod_self_left]
        rw [h1]
        have hm2 := Int.emod_two_eq_zero_or_one m
        rcases hm2 with h0 | h1'
        · have : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
          rcases this with ⟨q, rfl⟩
          have : (-(2 * q * (2 * q))) % 2 = 0 := by
            have : -(2 * q * (2 * q)) = 2 * (-2 * q ^ 2) := by ring
            omega
          omega
        · have : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
          rcases this with ⟨q, rfl⟩
          have : (-((2 * q + 1) * (2 * q + 1))) % 2 = 1 := by
            have : -((2 * q + 1) * (2 * q + 1)) = 2 * (-2 * q ^ 2 - 2 * q - 1) + 1 := by ring
            omega
          omega
      rw [hsq]
      constructor <;> intro h <;> omega
    · -- 1b, H even: half-integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      let H : ℕ := r + 2 * k
      have hev : 2 ∣ H := by omega
      rcases hev with ⟨m, hm⟩
      have hmR : (r : ℝ) + 2 * (k : ℝ) = 2 * (m : ℝ) := by
        have hR : ((H : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by exact_mod_cast hm
        dsimp only [H] at hR; push_cast at hR; exact hR
      refine ⟨(v : ℤ) * (H : ℤ) - (m : ℤ) * ((m : ℤ) + 1) / 2, ?_⟩
      have hmq : ∃ q : ℤ, (m : ℤ) * ((m : ℤ) + 1) = 2 * q := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t : ℤ) * (2 * (t : ℤ) + 1), by push_cast; ring⟩
        · exact ⟨(2 * (t : ℤ) + 1) * ((t : ℤ) + 1), by push_cast; ring⟩
      rcases hmq with ⟨q, hq⟩
      have hqR : ((m : ℤ) * ((m : ℤ) + 1) / 2 : ℤ) = q := by omega
      rw [hqR]
      have hqR' : (m : ℝ) * ((m : ℝ) + 1) = 2 * (q : ℝ) := by exact_mod_cast hq
      dsimp only [H]; push_cast
      linear_combination -(1 / 2) * hqR' - (((r : ℝ) + 2 * (k : ℝ) + 2 * (m : ℝ) + 2) / 8) * hmR
    · -- T, s < k: half-integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      refine ⟨(v : ℤ) * ((v : ℤ) - 1 + (k : ℤ)), ?_⟩; push_cast; ring
    · -- T, s ≥ k: 3v(v-1)/4 is ALWAYS a half-integer since 2 ∣ v(v-1)!
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      have hv2 : ∃ q : ℤ, (v : ℤ) * ((v : ℤ) - 1) = 2 * q := by
        rcases Nat.even_or_odd v with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t : ℤ) * (2 * (t : ℤ) - 1), by push_cast; ring⟩
        · exact ⟨(2 * (t : ℤ) + 1) * (t : ℤ), by push_cast; ring⟩
      rcases hv2 with ⟨q, hq⟩
      have hqR : (v : ℝ) * ((v : ℝ) - 1) = 2 * (q : ℝ) := by exact_mod_cast hq
      refine ⟨3 * q, ?_⟩; push_cast; linarith
    · -- 2a: half-integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      refine ⟨(k : ℤ) * (2 * (v : ℤ) - 1) + (r : ℤ) * ((v - 1 - k : ℕ) : ℤ) + ((v - 1 : ℕ) : ℤ), ?_⟩
      push_cast; ring
    · -- 2b, H odd
      let H : ℕ := r + 2 * k
      have h2m : ∃ m : ℤ, 4 * (v : ℤ) - 3 - (H : ℤ) = 2 * m := ⟨(4 * (v : ℤ) - 3 - (H : ℤ)) / 2, by omega⟩
      rcases h2m with ⟨m, hm⟩
      have hmR : 4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) = 2 * (m : ℝ) := by
        have hR : ((4 * (v : ℤ) - 3 - (H : ℤ) : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by exact_mod_cast hm
        dsimp only [H] at hR; push_cast at hR; exact hR
      have hval : 2 * ((v : ℝ) * ((v : ℝ) - 1) - (4 * (v : ℝ) - 3 - ((r + 2 * k : ℕ) : ℝ)) ^ 2 / 16)
          = (((4 * (v : ℤ) * ((v : ℤ) - 1) - m ^ 2 : ℤ) : ℝ) / 2) := by
        push_cast; linear_combination -((4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) + 2 * (m : ℝ)) / 8) * hmR
      rw [hval, half_int_iff_odd_num]
      have hsq : (4 * (v : ℤ) * ((v : ℤ) - 1) - m ^ 2) % 2 = 1 ↔ m % 2 = 1 := by
        have h1 : (4 * (v : ℤ) * ((v : ℤ) - 1) - m ^ 2) % 2 = (-(m * m)) % 2 := by
          have : 4 * (v : ℤ) * ((v : ℤ) - 1) - m ^ 2 = 2 * (2 * (v : ℤ) * ((v : ℤ) - 1)) + (-(m * m)) := by ring
          rw [this, Int.mul_add_emod_self_left]
        rw [h1]
        rcases Int.emod_two_eq_zero_or_one m with h0 | h1'
        · rcases (⟨m / 2, by omega⟩ : ∃ q, m = 2 * q) with ⟨q, rfl⟩
          have : -(2 * q * (2 * q)) = 2 * (-2 * q ^ 2) := by ring
          omega
        · rcases (⟨m / 2, by omega⟩ : ∃ q, m = 2 * q + 1) with ⟨q, rfl⟩
          have : -((2 * q + 1) * (2 * q + 1)) = 2 * (-2 * q ^ 2 - 2 * q - 1) + 1 := by ring
          omega
      rw [hsq]
      constructor <;> intro h <;> omega
    · -- 2b, H even: half-integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      let H : ℕ := r + 2 * k
      have h2m : ∃ m : ℤ, 4 * (v : ℤ) - 3 - (H : ℤ) = 2 * m + 1 := ⟨(4 * (v : ℤ) - 4 - (H : ℤ)) / 2, by omega⟩
      rcases h2m with ⟨m, hm⟩
      have hmR : 4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) = 2 * (m : ℝ) + 1 := by
        have hR : ((4 * (v : ℤ) - 3 - (H : ℤ) : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by exact_mod_cast hm
        dsimp only [H] at hR; push_cast at hR; exact hR
      have hmq : ∃ q : ℤ, m * (m + 1) = 2 * q := by
        rcases Int.emod_two_eq_zero_or_one m with h0 | h1'
        · rcases (⟨m / 2, by omega⟩ : ∃ t, m = 2 * t) with ⟨t, rfl⟩
          exact ⟨t * (2 * t + 1), by ring⟩
        · rcases (⟨m / 2, by omega⟩ : ∃ t, m = 2 * t + 1) with ⟨t, rfl⟩
          exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      rcases hmq with ⟨q, hq⟩
      have hqR : (m : ℝ) * ((m : ℝ) + 1) = 2 * (q : ℝ) := by exact_mod_cast hq
      refine ⟨2 * (v : ℤ) * ((v : ℤ) - 1) - q, ?_⟩; push_cast
      linear_combination -(1 / 2) * hqR - ((4 * (v : ℝ) - 3 - ((r : ℝ) + 2 * (k : ℝ)) + 2 * (m : ℝ) + 1) / 8) * hmR
    · -- 2c: integer
      have hnot : ¬ (k ≤ v - 2 ∧ ((2 * k ≤ r ∧ r < 2 * (v - 1 - k) ∧ (r + 2 * k) % 4 = 1) ∨
          (max (2 * k + 2) (2 * (v - 1 - k) + 1) ≤ r ∧ r ≤ 4 * (v - 1 - k) + 2 * k ∧ (r + 2 * k) % 4 = 3))) := by omega
      rw [iff_false_right hnot, not_not]
      refine ⟨2 * (v : ℤ) * ((v : ℤ) - 1), ?_⟩; push_cast; ring

/-! ### Step 3.7: Complementary Slackness, Strict Branch Forcing & Transition Face Equations -/

/-- **Master Complementary-Slackness Theorem (`F_ge_of_dual_slack`)**:
    Whenever a feasible point `(A, B, Bstar)` attains a valid dual lower bound from `F_ge_of_dual`,
    every strictly positive dual multiplier forces its primal slack to vanish identically. -/
theorem F_ge_of_dual_slack (k s r : ℕ)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1)
    (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar)
    (α₀ : ℝ) (αm : Fin (min s r) → ℝ) (αstar : ℝ)
    (hα₀ : 0 ≤ α₀) (hαm : ∀ m, 0 ≤ αm m) (hαs : 0 ≤ αstar)
    (hαs_zero : decide (min s r < r) = false → αstar = 0)
    (hα_sum : α₀ + (∑ m : Fin (min s r), αm m) + αstar = ((s + k : ℕ) : ℝ))
    (β₀ : Fin (min s r) → ℝ) (βm : Fin (min s r) → Fin (min s r) → ℝ)
    (βstar : Fin (min s r) → ℝ)
    (hβ₀ : ∀ j, 0 ≤ β₀ j) (hβm : ∀ j m, 0 ≤ βm j m) (hβs : ∀ j, 0 ≤ βstar j)
    (hβs_zero : decide (min s r < r) = false → ∀ j, βstar j = 0)
    (hβ_sum : ∀ j, β₀ j + (∑ m : Fin (min s r), βm j m) + βstar j = 1)
    (μ : Fin (min s r) → Fin (min s r) → ℝ)
    (hμ0 : ∀ j i, 0 ≤ μ j i) (hμ1 : ∀ j i, μ j i ≤ 1 - βm j i)
    (hremBm : ∀ m, 0 ≤ 1 - αm m - ∑ j : Fin (min s r), βm j m)
    (hremBs : decide (min s r < r) = true → 0 ≤ ((r - min s r : ℕ) : ℝ) - αstar - ∑ j : Fin (min s r), βstar j)
    (hopt :
      let p := min s r
      let constDual : ℝ :=
        (∑ m : Fin p, αm m) + αstar
        + ∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i)
        + ∑ j : Fin p, ((∑ m : Fin p, βm j m) + βstar j)
        + ∑ j : Fin p, ∑ i : Fin p, μ j i
      let coeffA : Fin p → ℝ := fun i =>
        wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
        - ((∑ m : Fin p, βm i m) + βstar i)
        - ∑ j : Fin p, (μ i j + μ j i)
      F_obj k s r A B Bstar ≤ constDual + ∑ i : Fin p, min 0 (coeffA i)) :
    let p := min s r
    let coeffA : Fin p → ℝ := fun i =>
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + βstar i)
      - ∑ j : Fin p, (μ i j + μ j i)
    (∀ i, (0 < coeffA i → A i = 0) ∧ (coeffA i < 0 → A i = 1)) ∧
    (∀ m, 0 < 1 - αm m - ∑ j : Fin p, βm j m → B m = 0) ∧
    (decide (p < r) = true → 0 < ((r - p : ℕ) : ℝ) - αstar - ∑ j : Fin p, βstar j → Bstar = 0) ∧
    (0 < α₀ → (∀ m, B m ≤ A m → B m = A m) ∧ (decide (p < r) = true → Bstar ≤ 1 → Bstar = 1)) ∧
    (decide (p < r) = true → 0 < αstar → ∀ m, 0 < αm m → A m - B m = 1 - Bstar) ∧
    (∀ j i, 0 < μ j i → μ j i < 1 - βm j i → A j + A i = 1) := by
  intro p coeffA
  have hmain := F_ge_of_dual k s r A B Bstar hA1 α₀ αm αstar hαs_zero hα_sum
    β₀ βm βstar hβ₀ hβm hβs hβs_zero hβ_sum μ
  have h1A : ∀ i : Fin p, posPart (1 - A i) = 1 - A i := fun i =>
    posPart_eq_of_nonneg (by linarith [hA1 i])
  have hs1_t : ∀ i : Fin p, 0 ≤ (if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i)) := fun i => by
    by_cases h : 0 ≤ coeffA i
    · rw [if_pos h]; exact mul_nonneg h (hA0 i)
    · rw [if_neg h]; exact mul_nonneg (by linarith) (by linarith [hA1 i])
  have hs1 : 0 ≤ ∑ i : Fin p, if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i) :=
    Finset.sum_nonneg fun i _ => hs1_t i
  have hs2_t : ∀ m : Fin p, 0 ≤ (1 - αm m - ∑ j : Fin p, βm j m) * B m := fun m =>
    mul_nonneg (hremBm m) (hB0 m)
  have hs2 : 0 ≤ ∑ m : Fin p, (1 - αm m - ∑ j : Fin p, βm j m) * B m :=
    Finset.sum_nonneg fun m _ => hs2_t m
  have hs3 : 0 ≤ (if decide (p < r) then (((r - p : ℕ) : ℝ) - αstar - ∑ j : Fin p, βstar j) * Bstar else 0) := by
    cases h : decide (p < r)
    · simp
    · simp only [↓reduceIte]; exact mul_nonneg (hremBs h) hBs0
  have hD0_ge : ∑ i : Fin p, (1 - A i) ≤ D_val (decide (p < r)) A B Bstar 1 := by
    have := sumH_le_D_val (decide (p < r)) A B Bstar 1; simp_rw [h1A] at this; exact this
  have hs4 : 0 ≤ α₀ * (D_val (decide (p < r)) A B Bstar 1 - ∑ i : Fin p, (1 - A i)) :=
    mul_nonneg hα₀ (by linarith)
  have hDm_ge : ∀ m : Fin p, 1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i) ≤ D_val (decide (p < r)) A B Bstar 1 := by
    intro m; have := Bm_branch_le_D_val (decide (p < r)) A B Bstar 1 m; simp_rw [h1A] at this; exact this
  have hs5_t : ∀ m : Fin p, 0 ≤ αm m * (D_val (decide (p < r)) A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))) :=
    fun m => mul_nonneg (hαm m) (by linarith [hDm_ge m])
  have hs5 : 0 ≤ ∑ m : Fin p, αm m * (D_val (decide (p < r)) A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i))) :=
    Finset.sum_nonneg fun m _ => hs5_t m
  have hs6 : 0 ≤ (if decide (p < r) then αstar * (D_val (decide (p < r)) A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i))) else 0) := by
    cases h : decide (p < r)
    · simp
    · simp only [↓reduceIte]
      have := Bstar_branch_le_D_val A B Bstar 1; simp_rw [h1A] at this
      exact mul_nonneg hαs (by linarith)
  have hs7_t : ∀ j i : Fin p, 0 ≤ μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
      + (1 - βm j i - μ j i) * posPart (1 - A j - A i) := fun j i =>
    add_nonneg (mul_nonneg (hμ0 j i) (by linarith [le_posPart (1 - A j - A i)]))
      (mul_nonneg (by linarith [hμ1 j i]) (posPart_nonneg _))
  have hs7 : 0 ≤ ∑ j : Fin p, ∑ i : Fin p,
      (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
       + (1 - βm j i - μ j i) * posPart (1 - A j - A i)) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hs7_t j i
  have h1_0 : (∑ i : Fin p, if 0 ≤ coeffA i then coeffA i * A i else (-coeffA i) * (1 - A i)) = 0 := by linarith
  have h2_0 : (∑ m : Fin p, (1 - αm m - ∑ j : Fin p, βm j m) * B m) = 0 := by linarith
  have h3_0 : (if decide (p < r) then (((r - p : ℕ) : ℝ) - αstar - ∑ j : Fin p, βstar j) * Bstar else 0) = 0 := by linarith
  have h4_0 : α₀ * (D_val (decide (p < r)) A B Bstar 1 - ∑ i : Fin p, (1 - A i)) = 0 := by linarith
  have h5_0 : (∑ m : Fin p, αm m * (D_val (decide (p < r)) A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i)))) = 0 := by linarith
  have h6_0 : (if decide (p < r) then αstar * (D_val (decide (p < r)) A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i))) else 0) = 0 := by linarith
  have h7_0 : (∑ j : Fin p, ∑ i : Fin p,
      (μ j i * (posPart (1 - A j - A i) - (1 - A j - A i))
       + (1 - βm j i - μ j i) * posPart (1 - A j - A i))) = 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs1_t j)).mp h1_0 i (Finset.mem_univ i)
    constructor
    · intro hpos
      rw [if_pos (le_of_lt hpos)] at hi; nlinarith [hA0 i]
    · intro hneg
      rw [if_neg (not_le_of_gt hneg)] at hi; nlinarith [hA1 i]
  · intro m hpos
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs2_t j)).mp h2_0 m (Finset.mem_univ m)
    nlinarith [hB0 m]
  · intro hpr hpos
    rw [hpr] at h3_0; simp only [↓reduceIte] at h3_0
    exact (mul_eq_zero.mp h3_0).resolve_left (ne_of_gt hpos)
  · intro hα0pos
    have hD1 : D_val (decide (p < r)) A B Bstar 1 = ∑ i : Fin p, (1 - A i) := by
      have h0 : D_val (decide (p < r)) A B Bstar 1 - ∑ i : Fin p, (1 - A i) = 0 :=
        (mul_eq_zero.mp h4_0).resolve_left (ne_of_gt hα0pos)
      linarith
    constructor
    · intro m hBA
      have hdm := hDm_ge m
      have herase := Finset.add_sum_erase Finset.univ (fun i => 1 - A i) (Finset.mem_univ m)
      linarith
    · intro hpr hBs1
      have hbs := Bstar_branch_le_D_val A B Bstar 1
      simp_rw [h1A] at hbs
      rw [hpr] at hD1; linarith
  · intro hpr hαspos m hαmpos
    rw [hpr] at h6_0; simp only [↓reduceIte] at h6_0
    have hD1_s : D_val true A B Bstar 1 = 1 - Bstar + ∑ i : Fin p, (1 - A i) := by
      have h0 : D_val true A B Bstar 1 - (1 - Bstar + ∑ i : Fin p, (1 - A i)) = 0 :=
        (mul_eq_zero.mp h6_0).resolve_left (ne_of_gt hαspos)
      linarith
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs5_t j)).mp h5_0 m (Finset.mem_univ m)
    rw [hpr] at hm
    have hD1_m : D_val true A B Bstar 1 = 1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i) := by
      have h0 : D_val true A B Bstar 1 - (1 - B m + ∑ i ∈ Finset.univ.erase m, (1 - A i)) = 0 :=
        (mul_eq_zero.mp hm).resolve_left (ne_of_gt hαmpos)
      linarith
    have herase := Finset.add_sum_erase Finset.univ (fun i => 1 - A i) (Finset.mem_univ m)
    linarith
  · intro j i hμpos hμlt
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j' _ => Finset.sum_nonneg fun i' _ => hs7_t j' i')).mp h7_0 j (Finset.mem_univ j)
    have hji := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => hs7_t j i')).mp hj i (Finset.mem_univ i)
    have ht1 : 0 ≤ μ j i * (posPart (1 - A j - A i) - (1 - A j - A i)) :=
      mul_nonneg (le_of_lt hμpos) (by linarith [le_posPart (1 - A j - A i)])
    have ht2 : 0 ≤ (1 - βm j i - μ j i) * posPart (1 - A j - A i) :=
      mul_nonneg (by linarith) (posPart_nonneg _)
    have hp1 : posPart (1 - A j - A i) - (1 - A j - A i) = 0 :=
      (mul_eq_zero.mp (by linarith [hji, ht1, ht2])).resolve_left (ne_of_gt hμpos)
    have ht20 : (1 - βm j i - μ j i) * posPart (1 - A j - A i) = 0 := by linarith
    have hp2 : posPart (1 - A j - A i) = 0 :=
      (mul_eq_zero.mp ht20).resolve_left (ne_of_gt (by linarith))
    linarith

/-- **Strict Branch 1 Forcing (Case 1, `r < s + k`)**:
    Whenever `r < s + k`, every minimizer of `F_obj` satisfies `B m = A m` for all `m`
    and (if `min s r < r`) `Bstar = 1`. -/
theorem strict_branch1_forced_case1 (k s r : ℕ) (hr : r < s + k)
    (A B : Fin (min s r) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1)
    (hB0 : ∀ i, 0 ≤ B i) (hBA : ∀ i, B i ≤ A i)
    (hBs0 : 0 ≤ Bstar) (hBs1 : min s r < r → Bstar ≤ 1)
    (hopt : F_obj k s r A B Bstar ≤
      parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r)) :
    (∀ m, B m = A m) ∧ (min s r < r → Bstar = 1) := by
  let p := min s r
  let t : ℤ := (r : ℤ) + 1 - 2 * (k : ℤ)
  have hconst : (∑ _m : Fin p, (1 : ℝ)) + ((r - p : ℕ) : ℝ)
      + (∑ _i : Fin p, (((k + (s + k) : ℕ) : ℝ) - 1))
      + (∑ _j : Fin p, ((∑ _m : Fin p, (0 : ℝ)) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i)
      = (p : ℝ) * (((k + (s + k) : ℕ) : ℝ)) + ((r - p : ℕ) : ℝ)
        + ∑ j : Fin p, ∑ i : Fin p, muWeight p t j i := by simp; ring
  have hcoeff : ∀ i : Fin p,
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - 1) - ((∑ _m : Fin p, (0 : ℝ)) + 0)
        - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)
      = (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j := by
    intro i; rw [wCoeff_eq]
    have hsym : ∀ j : Fin p, muWeight p t j i = muWeight p t i j := fun j => muWeight_comm p t j i
    simp_rw [hsym, ← two_mul, ← Finset.mul_sum]
    have hz : (∑ _m : Fin p, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [hz]; dsimp only [p, t]; push_cast; ring
  have hid := master_muWeight_identity p t
  have hmin_eq : (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - 1)
      - ((∑ _m : Fin p, (0 : ℝ)) + 0) - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)))
    = ∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) :=
    Finset.sum_congr rfl fun i _ => congrArg (min 0) (hcoeff i)
  have hrs := min_mul_add_sub s r
  have hrp : ((r - min s r : ℕ) : ℝ) = (r : ℝ) - ((min s r : ℕ) : ℝ) := by
    have hle : min s r ≤ r := min_le_right _ _
    have hadd : (r - min s r) + min s r = r := Nat.sub_add_cancel hle
    have hR : (((r - min s r) + min s r : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hadd
    simp only [Nat.cast_add] at hR; linarith
  have hht : (t : ℝ) = (r : ℝ) + 1 - 2 * (k : ℝ) := by dsimp only [t]; push_cast; ring
  have hks : ((k + (s + k) : ℕ) : ℝ) = (s : ℝ) + 2 * (k : ℝ) := by push_cast; ring
  have hbound_eq :
      (∑ _m : Fin p, (1 : ℝ)) + ((r - p : ℕ) : ℝ)
      + (∑ _i : Fin p, (((k + (s + k) : ℕ) : ℝ) - 1))
      + (∑ _j : Fin p, ((∑ _m : Fin p, (0 : ℝ)) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i)
      + (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - 1)
          - ((∑ _m : Fin p, (0 : ℝ)) + 0) - ∑ j : Fin p, (muWeight p t i j + muWeight p t j i)))
      = parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) := by
    rw [parabolaMin_add, hconst, hmin_eq, add_assoc, hid]
    dsimp only [p] at hrs ⊢
    rw [hks, hrp, hht, show t = (r : ℤ) + 1 - 2 * (k : ℤ) from rfl]
    linear_combination hrs
  have hslack := F_ge_of_dual_slack k s r A B Bstar hA0 hA1 hB0 hBs0
    (((s + k - r : ℕ) : ℝ)) (fun _ => 1) ((r - p : ℕ) : ℝ)
    (Nat.cast_nonneg _) (fun _ => zero_le_one) (Nat.cast_nonneg _)
    (fun h => by have h1 : ¬(p < r) := of_decide_eq_false h; have h2 : r - p = 0 := by omega
                 rw [h2]; simp)
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hnat : (s + k - r) + min s r + (r - min s r) = s + k := by omega
        dsimp only [p]
        have hR : (((s + k - r) + min s r + (r - min s r) : ℕ) : ℝ) = ((s + k : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_add] using hR)
    (fun _ => 1) (fun _ _ => 0) (fun _ => 0)
    (fun _ => zero_le_one) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) (fun _ => by simp)
    (muWeight p t) (fun j i => (muWeight_bounds p t j i).1)
    (fun j i => by simpa using (muWeight_bounds p t j i).2)
    (fun _ => by simp) (fun _ => by dsimp only [p]; simp)
    (by dsimp only [p] at hbound_eq ⊢; linarith)
  have hα0pos : (0 : ℝ) < ((s + k - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s + k - r)
  have h4 := hslack.2.2.2.1 hα0pos
  exact ⟨fun m => h4.1 m (hBA m), fun hpr => h4.2 (decide_eq_true hpr) (hBs1 hpr)⟩

/-- **Phase Transition Forced Equations (`s ≥ k`, `r = 2s`)**:
    At the exact phase transition `r = 2s` with `s ≥ k ≥ 1`, every minimizer of `F_obj`
    satisfies the `2k - 1` independent linear equations:
    - `A i = 1` for all `s - k < i < s` (`k - 1` equations), and
    - `A m - B m = 1 - Bstar` for all `s - k ≤ m < s` (`k` equations).
    Thus the optimal face has affine dimension at most `(2s + 1) - (2k - 1) = 2v - 4k = awMult v k (2s) - 1`. -/
theorem transition_forced_eqs_s_ge_k (k s : ℕ) (hk : 1 ≤ k) (hsk : k ≤ s)
    (A B : Fin (min s (2 * s)) → ℝ) (Bstar : ℝ)
    (hA0 : ∀ i, 0 ≤ A i) (hA1 : ∀ i, A i ≤ 1)
    (hB0 : ∀ i, 0 ≤ B i) (hBs0 : 0 ≤ Bstar)
    (hopt : F_obj k s (2 * s) A B Bstar ≤
      parabolaMin (((2 * s : ℕ) : ℝ) * ((s : ℝ) + 1)) (((2 * s : ℕ) : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s (2 * s))) :
    (∀ i : Fin (min s (2 * s)), s - k < i.val → A i = 1) ∧
    (∀ m : Fin (min s (2 * s)), s - k ≤ m.val → A m - B m = 1 - Bstar) := by
  let r : ℕ := 2 * s
  let p := min s r
  have hp : p = s := min_eq_left (by omega)
  have hpr : p < r := by omega
  let q : ℕ := r - (s + k)
  have hq_eq : q = s - k := by omega
  have hqp : q ≤ p := by omega
  let t : ℤ := (r : ℤ) + 1 - 2 * (k : ℤ)
  let αm : Fin p → ℝ := fun m => if q ≤ m.val then 1 else 0
  let βm : Fin p → Fin p → ℝ := fun j m => if (j.val < q ∧ m.val = q - 1 - j.val) then 1 else 0
  let β₀ : Fin p → ℝ := fun j => if j.val < q then 0 else 1
  let μ : Fin p → Fin p → ℝ := fun j i => muWeight p t j i - βm j i
  have hβm_row : ∀ j : Fin p, ∑ m : Fin p, βm j m = if j.val < q then 1 else 0 := fun j => by
    simpa [βm] using sum_antidiag_row p 0 q hqp j
  have hβm_col : ∀ m : Fin p, ∑ j : Fin p, βm j m = if m.val < q then 1 else 0 := fun m => by
    simpa [βm] using sum_antidiag_col p 0 q hqp m
  have hβm_comm : ∀ j i : Fin p, βm j i = βm i j := fun j i => by
    dsimp only [βm]; by_cases h : j.val < q ∧ i.val = q - 1 - j.val
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have hmu_eq1 : ∀ j i : Fin p, j.val < q ∧ i.val = q - 1 - j.val → muWeight p t j i = 1 := by
    intro j i hji; unfold muWeight
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  have hμ0 : ∀ j i : Fin p, 0 ≤ μ j i := fun j i => by
    dsimp only [μ, βm]
    by_cases h : j.val < q ∧ i.val = q - 1 - j.val
    · rw [if_pos h, hmu_eq1 j i h]; norm_num
    · rw [if_neg h, sub_zero]; exact (muWeight_bounds p t j i).1
  have hμ1 : ∀ j i : Fin p, μ j i ≤ 1 - βm j i := fun j i => by
    dsimp only [μ]; linarith [(muWeight_bounds p t j i).2]
  have hsum_αm : ∑ m : Fin p, αm m = ((p - q : ℕ) : ℝ) := sum_ge_count p q
  have hsum_βm : ∑ j : Fin p, ∑ m : Fin p, βm j m = (q : ℝ) := by
    simp_rw [hβm_row]
    have hsplit : ∀ j : Fin p, (if j.val < q then (1 : ℝ) else 0) + (if q ≤ j.val then 1 else 0) = 1 :=
      fun j => by by_cases h : j.val < q <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> ring
    have htot : (∑ j : Fin p, ((if j.val < q then (1 : ℝ) else 0) + (if q ≤ j.val then 1 else 0))) = (p : ℝ) := by
      simp_rw [hsplit]; simp
    rw [Finset.sum_add_distrib, sum_ge_count p q] at htot
    have : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := by zify [hqp]
    linarith
  have hcoeff_eq : ∀ i : Fin p,
      wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + 0) - ∑ j : Fin p, (μ i j + μ j i)
      = (t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j := by
    intro i; rw [wCoeff_eq]; dsimp only [p, t, μ]
    have hμ_sum : ∑ j : Fin p, ((muWeight p t i j - βm i j) + (muWeight p t j i - βm j i)) =
        2 * (∑ j : Fin p, muWeight p t i j) - 2 * (∑ j : Fin p, βm i j) := by
      have h1 : ∀ j : Fin p, (muWeight p t i j - βm i j) + (muWeight p t j i - βm j i) =
          2 * muWeight p t i j - 2 * βm i j := fun j => by rw [muWeight_comm p t j i, hβm_comm j i]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hμ_sum, hβm_row i]
    have hαβ : αm i + (if i.val < q then (1 : ℝ) else 0) = 1 := by
      dsimp only [αm]
      by_cases h : q ≤ i.val <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> ring
    push_cast; linarith
  have hconst_eq : (∑ m : Fin p, αm m) + ((r - p : ℕ) : ℝ)
      + (∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i))
      + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, μ j i)
      = (p : ℝ) * (((k + (s + k) : ℕ) : ℝ)) + ((r - p : ℕ) : ℝ)
        + ∑ j : Fin p, ∑ i : Fin p, muWeight p t j i := by
    have h1 : ∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i) =
        (p : ℝ) * (((k + (s + k) : ℕ) : ℝ)) - ∑ i : Fin p, αm i := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ∑ j : Fin p, ∑ i : Fin p, μ j i =
        (∑ j : Fin p, ∑ i : Fin p, muWeight p t j i) - ∑ j : Fin p, ∑ i : Fin p, βm j i := by
      dsimp only [μ]; simp_rw [Finset.sum_sub_distrib]
    simp_rw [add_zero]; rw [h1, h2]; ring
  have hid := master_muWeight_identity p t
  have hmin_eq : (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
      - ((∑ m : Fin p, βm i m) + 0) - ∑ j : Fin p, (μ i j + μ j i)))
    = ∑ i : Fin p, min 0 ((t : ℝ) - 1 - 2 * (i.val : ℝ) - 2 * ∑ j : Fin p, muWeight p t i j) :=
    Finset.sum_congr rfl fun i _ => congrArg (min 0) (hcoeff_eq i)
  have hrs := min_mul_add_sub s r
  have hrp : ((r - min s r : ℕ) : ℝ) = (r : ℝ) - ((min s r : ℕ) : ℝ) := by
    have hle : min s r ≤ r := min_le_right _ _
    have hadd : (r - min s r) + min s r = r := Nat.sub_add_cancel hle
    have hR : (((r - min s r) + min s r : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hadd
    simp only [Nat.cast_add] at hR; linarith
  have htR : (t : ℝ) = (r : ℝ) + 1 - 2 * (k : ℝ) := by dsimp only [t]; push_cast; ring
  have hks : ((k + (s + k) : ℕ) : ℝ) = (s : ℝ) + 2 * (k : ℝ) := by push_cast; ring
  have hbound_eq :
      (∑ m : Fin p, αm m) + ((r - p : ℕ) : ℝ)
      + (∑ i : Fin p, (((k + (s + k) : ℕ) : ℝ) - αm i))
      + (∑ j : Fin p, ((∑ m : Fin p, βm j m) + 0))
      + (∑ j : Fin p, ∑ i : Fin p, μ j i)
      + (∑ i : Fin p, min 0 (wCoeff s r i - (((k + (s + k) : ℕ) : ℝ) - αm i)
          - ((∑ m : Fin p, βm i m) + 0) - ∑ j : Fin p, (μ i j + μ j i)))
      = parabolaMin ((r : ℝ) * ((s : ℝ) + 1)) ((r : ℤ) + 1 - 2 * (k : ℤ)) (2 * min s r) := by
    rw [parabolaMin_add, hconst_eq, hmin_eq, add_assoc, hid]
    dsimp only [p] at hrs ⊢
    rw [hks, hrp, htR, show t = (r : ℤ) + 1 - 2 * (k : ℤ) from rfl]
    linear_combination hrs
  have hslack := F_ge_of_dual_slack k s r A B Bstar hA0 hA1 hB0 hBs0
    0 αm ((r - p : ℕ) : ℝ) le_rfl
    (fun m => by dsimp only [αm]; split_ifs <;> norm_num) (Nat.cast_nonneg _)
    (fun h => by rw [decide_eq_true hpr] at h; exact absurd h (by decide))
    (by rw [zero_add, hsum_αm]
        have hnat : (p - q) + (r - p) = s + k := by omega
        have hR : (((p - q) + (r - p) : ℕ) : ℝ) = ((s + k : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR ⊢; linarith)
    β₀ βm (fun _ => 0)
    (fun j => by dsimp only [β₀]; split_ifs <;> norm_num)
    (fun j m => by dsimp only [βm]; split_ifs <;> norm_num)
    (fun _ => le_rfl) (fun _ _ => rfl)
    (fun j => by rw [hβm_row j]; dsimp only [β₀]; by_cases h : j.val < q <;> [rw [if_pos h, if_pos h]; rw [if_neg h, if_neg h]] <;> ring)
    μ hμ0 hμ1
    (fun m => by rw [hβm_col m]; dsimp only [αm]; by_cases h : q ≤ m.val <;> [rw [if_pos h, if_neg (by omega)]; rw [if_neg h, if_pos (by omega)]] <;> norm_num)
    (fun _ => by dsimp only [p]; simp)
    (by dsimp only [p, r] at hbound_eq ⊢; linarith)
  constructor
  · intro i hi
    apply (hslack.1 i).2
    dsimp only; rw [hcoeff_eq i]
    have hmu0 : ∑ j : Fin p, muWeight p t i j = 0 := by
      apply Finset.sum_eq_zero; intro j _
      unfold muWeight; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rw [hmu0]
    have hneg : (t : ℤ) - 1 - 2 * (i.val : ℤ) < 0 := by omega
    have hnegR : (t : ℝ) - 1 - 2 * (i.val : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  · intro m hm
    have hαspos : (0 : ℝ) < ((r - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - p)
    have hαmpos : (0 : ℝ) < αm m := by dsimp only [αm]; rw [if_pos (by omega)]; norm_num
    exact hslack.2.2.2.2.1 (decide_eq_true hpr) hαspos m hαmpos

end

/-! ## Axiom Audit -/
#print axioms score_centering_two_sided
#print axioms two_token_separation_bound
#print axioms triangular_absorption_bounds
#print axioms regular_and_total_dimension_count
#print axioms vandermonde_dyadic_gap
#print axioms rank_one_det_expansion
#print axioms F_truncation_le
#print axioms minimizer_bounds
#print axioms F_ge_of_dual
#print axioms F_ge_of_dual_slack
#print axioms master_muWeight_identity
#print axioms F_ge_f_opt
#print axioms F_attains_f_opt
#print axioms awLambda_eq_f_opt
#print axioms four_mul_awLambda_int
#print axioms awLambda_not_half_int_iff
#print axioms phase_transition_exact
#print axioms saturation_exact
#print axioms Bstar_zero_implies_F_splits
#print axioms strict_branch1_forced_case1
#print axioms transition_forced_eqs_s_ge_k

end MAIS_O67

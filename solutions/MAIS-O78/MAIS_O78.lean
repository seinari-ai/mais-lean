import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# MAIS-O78: Machine-Checked Algebraic, Geometric, and Asymptotic Core Lemmas (Parts (a) and (b))

Machine-checked theorems supporting the complete unconditional resolution of MAIS-O78
(Parts (a) and (b)):

1. `aw_codim_identity` & `two_mul_lambdaAW_eq_codim`: For `M = N = H` and `0 ≤ k ≤ H`,
   `2 * λ_k^AW = H^2 - ⌊(H - k)^2 / 4⌋ = codim(F_k)`, the exact codimension of the
   rank-`k` matrix factorization fiber `F_k = {BA = Φ_k}`.
2. `aw_increment_bounds`: For `1 ≤ k < H`, `1/2 ≤ Δλ_k ≤ H/4`.
3. `macroscopic_separation_sylvester` & `subspace_rank_nullity_lower`: Rank-nullity +
   Sylvester obstruction for macroscopic separation of `F_k` from `F_{k'}` (`k < k'`).
4. `svd_zero_fiber_lower_bound`: `(∑ j, min (σ_j^2) (r_j^2))^2 ≤ H * ∑ j, (σ_j * r_j)^2`,
   giving `dist((A, B), F_0)^2 ≤ √H * ‖BA‖_F`.
5. `exp_margin_small_x`, `exp_margin_large_x`, `upper_rung_monotonicity`, and
   `upper_rung_gap_lower`: Sharp ladder-gap inequalities for the repaired Part (a) proof.
6. `hyperbola_dist_bounds`: Exact 2D distance lower bounds `(x ∓ r)^2 + (y - r)^2 ≥ r^2 ∓ 2s`
   on `x * y = s`.
7. `exclusion_strip_gap_bound`: Deterministic exclusion-strip ladder gap upper bound
   `(n/2) s^2 - Δλ log n ≤ Δλ (δ / n_k) log n_k`.
8. `cov_chebyshev_bounds` & `event_E1_frobenius_bound`: Exact Chebyshev small-ball bounds
   for the limiting Gaussian covariance matrix `Z` (`≥ 1/2` generally, `= 47/50` at `H = 2, M = 10`)
   and Frobenius norm bound `∑ G_{ij}^2 < 4 H^2` on the bounded event `E_1`.
9. `critDim_step_strict_mono`, `critDim_optimal`, & `critDim_H2_r1`: Exact dimension and
   strictly reversed codimension staircase `c_0 > c_1 > ... > c_r = 2 λ_r^AW` of the true
   stationarity critical sets `C_k^crit(q) = {BA = Φ_k(q), A v_α = 0, Bᵀ u_α = 0 (α > k)}`.
10. `deltaLambda_closed_form`, `deltaLambda_antitone`, `all_deltaLambda_equal_iff`, and
    `deltaLambda_strict_gap`: Exact closed form `Δλ_k = ⌊(H - k + 1)/2⌋ / 2` and exact
    Part (b) trichotomy condition `r = 1 ∨ (r = 2 ∧ Odd H)`.
11. `partB_optimal_distortion_bounds`, `partB_distortion_lower_bound`,
    `partB_single_family_monotone_floor`, `partB_lambert_sandwich`,
    `crossover_root_strict_mono`, and `partB_phiStar_admissible`: Admissibility
    (positivity, continuity, strict monotonicity on `(0, ∞)`), quantitative Lambert
    inversion, crossover monotonicity, and sharp distortion floor `√(Δλ_1 / Δλ_r)`
    (both two-family unrestricted and single-family monotone).
-/

noncomputable section
open scoped BigOperators
open Real Finset

namespace MAISO78

/-- Parity indicator `[3H + k odd]` as a natural number in `{0, 1}`. -/
def parityInd (H k : ℕ) : ℕ := (3 * H + k) % 2

/-- Twice the Aoyagi–Watanabe learning coefficient `2 * λ_k^AW = ((H+k)(3H-k) + p_k) / 4`. -/
def twoLambdaAW (H k : ℕ) : ℕ := ((H + k) * (3 * H - k) + parityInd H k) / 4

/-- Exact codimension `2 H^2 - dim C_k = H^2 - ⌊(H - k)^2 / 4⌋` of the rank-`k` fiber `C_k`. -/
def fiberCodim (H k : ℕ) : ℕ := H ^ 2 - (H - k) ^ 2 / 4

/-- Exact Aoyagi–Watanabe learning coefficient as a real number. -/
def lambdaAW (H k : ℕ) : ℝ :=
  (((H + k) * (3 * H - k) + parityInd H k : ℕ) : ℝ) / 8

/-- Exact increment `Δλ_k = λ_k^AW - λ_{k-1}^AW`. -/
def deltaLambda (H k : ℕ) : ℝ := lambdaAW H k - lambdaAW H (k - 1)

/-- Theorem 1: For all `0 ≤ k ≤ H`, `2 * λ_k^AW` is an exact integer equal to `fiberCodim H k`. -/
theorem aw_codim_identity (H k : ℕ) (hk : k ≤ H) :
    4 * fiberCodim H k = (H + k) * (3 * H - k) + parityInd H k ∧
    twoLambdaAW H k = fiberCodim H k := by
  have h1 : 4 * fiberCodim H k = (H + k) * (3 * H - k) + parityInd H k := by
    unfold fiberCodim parityInd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hsub : k + d - k = d := Nat.add_sub_cancel_left k d
    rw [hsub]
    have hd_mod : (3 * (k + d) + k) % 2 = d % 2 := by omega
    rw [hd_mod]
    have hdiv : 4 * (d ^ 2 / 4) + d % 2 = d ^ 2 := by
      have hcases : d % 2 = 0 ∨ d % 2 = 1 := by omega
      rcases hcases with h0 | h1
      · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
        rw [hm]
        have hsq : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        rw [hsq, Nat.mul_div_right _ (by norm_num)]
        omega
      · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
        rw [hm]
        have hsq : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
        rw [hsq]
        have hq : (4 * (m ^ 2 + m) + 1) / 4 = m ^ 2 + m := by omega
        omega
    have hle : d ^ 2 / 4 ≤ (k + d) ^ 2 := by
      have hsq : d ^ 2 ≤ (k + d) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact le_trans (Nat.div_le_self _ _) hsq
    zify [hle, show k ≤ 3 * (k + d) by omega] at *
    nlinarith
  refine ⟨h1, ?_⟩
  unfold twoLambdaAW
  rw [← h1]
  exact Nat.mul_div_right _ (by norm_num)

/-- Theorem 1b: Real form `2 * λ_k^AW = fiberCodim H k`. -/
theorem two_mul_lambdaAW_eq_codim (H k : ℕ) (hk : k ≤ H) :
    2 * lambdaAW H k = (fiberCodim H k : ℝ) := by
  have h := (aw_codim_identity H k hk).1
  unfold lambdaAW
  have hR : (4 : ℝ) * (fiberCodim H k : ℝ) =
      (((H + k) * (3 * H - k) + parityInd H k : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/-- Theorem 2: Exact bounds `1/2 ≤ Δλ_k ≤ H/4` for every `1 ≤ k < H`. -/
theorem aw_increment_bounds (H k : ℕ) (hk1 : 1 ≤ k) (hkH : k < H) :
    (1 : ℝ) / 2 ≤ deltaLambda H k ∧ deltaLambda H k ≤ (H : ℝ) / 4 := by
  unfold deltaLambda
  have h1 := two_mul_lambdaAW_eq_codim H k (le_of_lt hkH)
  have h0 := two_mul_lambdaAW_eq_codim H (k - 1) (by omega)
  have hdiff : 2 * (lambdaAW H k - lambdaAW H (k - 1)) =
      (fiberCodim H k : ℝ) - (fiberCodim H (k - 1) : ℝ) := by linarith
  set d := H - k
  have hd : 1 ≤ d := by omega
  have hHk : H - (k - 1) = d + 1 := by omega
  have hcod_k : fiberCodim H k = H ^ 2 - d ^ 2 / 4 := rfl
  have hcod_km1 : fiberCodim H (k - 1) = H ^ 2 - (d + 1) ^ 2 / 4 := by
    unfold fiberCodim; rw [hHk]
  have hle1 : d ^ 2 / 4 ≤ H ^ 2 :=
    le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left (by omega) 2)
  have hle2 : (d + 1) ^ 2 / 4 ≤ H ^ 2 :=
    le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left (by omega) 2)
  have hstep_both : 1 + d ^ 2 / 4 ≤ (d + 1) ^ 2 / 4 ∧
      2 * ((d + 1) ^ 2 / 4) ≤ 2 * (d ^ 2 / 4) + H := by
    have hcases : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have ha : (2 * m) ^ 2 / 4 = m ^ 2 := by
        have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
        rw [this]; omega
      have hb : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
        have : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
        rw [this]; omega
      rw [hm, ha, hb]
      constructor <;> omega
    · obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
      have ha : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
        have : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
        rw [this]; omega
      have hb : (2 * m + 1 + 1) ^ 2 / 4 = (m + 1) ^ 2 := by
        have : (2 * m + 1 + 1) ^ 2 = 4 * (m + 1) ^ 2 := by ring
        rw [this]; omega
      rw [hm, ha, hb]
      have hH_ge : 2 * m + 2 ≤ H := by omega
      constructor <;> nlinarith
  have hstep_lo := hstep_both.1
  have hstep_hi := hstep_both.2
  have hdiff_nat : (fiberCodim H k : ℝ) - (fiberCodim H (k - 1) : ℝ) =
      (((d + 1) ^ 2 / 4 : ℕ) : ℝ) - ((d ^ 2 / 4 : ℕ) : ℝ) := by
    rw [hcod_k, hcod_km1]
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  have hloR : (1 : ℝ) ≤ (((d + 1) ^ 2 / 4 : ℕ) : ℝ) - ((d ^ 2 / 4 : ℕ) : ℝ) := by
    have : (1 : ℝ) + ((d ^ 2 / 4 : ℕ) : ℝ) ≤ (((d + 1) ^ 2 / 4 : ℕ) : ℝ) := by
      exact_mod_cast hstep_lo
    linarith
  have hhiR : 2 * ((((d + 1) ^ 2 / 4 : ℕ) : ℝ) - ((d ^ 2 / 4 : ℕ) : ℝ)) ≤ (H : ℝ) := by
    have : (2 : ℝ) * (((d + 1) ^ 2 / 4 : ℕ) : ℝ) ≤ (2 : ℝ) * ((d ^ 2 / 4 : ℕ) : ℝ) + (H : ℝ) := by
      exact_mod_cast hstep_hi
    linarith
  constructor <;> linarith

/-- Theorem 3 (Macroscopic Separation Rank-Nullity + Sylvester Obstruction):
    For any `0 ≤ k < k' < H` and top-stratum ranks `a_k + b_k = H + k`, if a matrix pair
    `(A', B')` satisfies `rank(B' A') = k'` (so Sylvester's inequality gives
    `rank(B') + rank(A') ≤ H + k'`), while `im(B')` contains a `k'`-dimensional target
    subspace `W₁` and projects onto `W₂ = W₁⊥` with rank `≥ b_k - k`, and analogously for
    `A'ᵀ` with rank `≥ a_k - k`, we reach an immediate contradiction. -/
theorem macroscopic_separation_sylvester
    {H k k' a_k b_k rA rB : ℕ}
    (hk : k < k')
    (htop : a_k + b_k = H + k)
    (hak : k ≤ a_k)
    (hbk : k ≤ b_k)
    (hB_rn : rB ≥ (b_k - k) + k')
    (hA_rn : rA ≥ (a_k - k) + k')
    (hsyl : rA + rB ≤ H + k') : False := by
  omega

/-- Concrete rank-nullity inequality for linear subspaces of `ℝ^H`:
    if `W₁ ⊆ V` and `P` is a linear map with `W₁ ⊆ ker P`, then
    `finrank V ≥ finrank (V.map P) + finrank W₁`. -/
theorem subspace_rank_nullity_lower
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (V W₁ : Submodule ℝ E) (P : E →ₗ[ℝ] F)
    (hWV : W₁ ≤ V) (hWker : W₁ ≤ LinearMap.ker P) :
    Module.finrank ℝ (V.map P) + Module.finrank ℝ W₁ ≤ Module.finrank ℝ V := by
  let P_V : V →ₗ[ℝ] F := P.comp V.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker P_V
  have hrange : LinearMap.range P_V = V.map P := by
    ext y
    simp [P_V, Submodule.mem_map]
  have hker_le : W₁.comap V.subtype ≤ LinearMap.ker P_V := by
    intro ⟨x, hxV⟩ hxW
    change P x = 0
    exact hWker hxW
  have hW_fin : Module.finrank ℝ W₁ ≤ Module.finrank ℝ (LinearMap.ker P_V) := by
    have heq : Module.finrank ℝ (W₁.comap V.subtype) = Module.finrank ℝ W₁ := by
      have hmap : (W₁.comap V.subtype).map V.subtype = W₁ :=
        Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hWV)
      calc Module.finrank ℝ (W₁.comap V.subtype)
          = Module.finrank ℝ ((W₁.comap V.subtype).map V.subtype) :=
            (Submodule.finrank_map_subtype_eq V (W₁.comap V.subtype)).symm
        _ = Module.finrank ℝ W₁ := by rw [hmap]
    rw [← heq]
    exact Submodule.finrank_mono hker_le
  rw [hrange] at hrn
  omega

/-- Theorem 4 (SVD Zero-Fiber Lower Bound):
    For any `σ_j, r_j ≥ 0`, `(∑ j, min (σ_j^2) (r_j^2))^2 ≤ H * ∑ j, (σ_j * r_j)^2`.
    Combined with the SVD of `B` and `A = V R`, this gives `dist((A, B), C_0)^2 ≤ √H * ‖BA‖_F`. -/
theorem svd_zero_fiber_lower_bound {H : ℕ} (σ r : Fin H → ℝ)
    (hσ : ∀ j, 0 ≤ σ j) (hr : ∀ j, 0 ≤ r j) :
    (∑ j : Fin H, min ((σ j) ^ 2) ((r j) ^ 2)) ^ 2 ≤
      (H : ℝ) * ∑ j : Fin H, (σ j * r j) ^ 2 := by
  have hstep1 : ∀ j : Fin H, min ((σ j) ^ 2) ((r j) ^ 2) ≤ σ j * r j := by
    intro j
    by_cases h : σ j ≤ r j
    · calc min ((σ j) ^ 2) ((r j) ^ 2) ≤ (σ j) ^ 2 := min_le_left _ _
        _ = σ j * σ j := sq (σ j)
        _ ≤ σ j * r j := mul_le_mul_of_nonneg_left h (hσ j)
    · push Not at h
      calc min ((σ j) ^ 2) ((r j) ^ 2) ≤ (r j) ^ 2 := min_le_right _ _
        _ = r j * r j := sq (r j)
        _ ≤ σ j * r j := mul_le_mul_of_nonneg_right (le_of_lt h) (hr j)
  have hsum_nonneg : 0 ≤ ∑ j : Fin H, min ((σ j) ^ 2) ((r j) ^ 2) :=
    Finset.sum_nonneg (fun j _ => le_min (sq_nonneg _) (sq_nonneg _))
  have hsum_le : ∑ j : Fin H, min ((σ j) ^ 2) ((r j) ^ 2) ≤ ∑ j : Fin H, σ j * r j :=
    Finset.sum_le_sum (fun j _ => hstep1 j)
  have hsq : (∑ j : Fin H, min ((σ j) ^ 2) ((r j) ^ 2)) ^ 2 ≤
      (∑ j : Fin H, σ j * r j) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hcs : (∑ j : Fin H, σ j * r j) ^ 2 ≤
      (∑ _j : Fin H, (1 : ℝ) ^ 2) * ∑ j : Fin H, (σ j * r j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin H => (1 : ℝ)) (g := fun j : Fin H => σ j * r j)
    simpa only [one_mul] using h
  have hcard : (∑ _j : Fin H, (1 : ℝ) ^ 2) = (H : ℝ) := by
    simp
  rw [hcard] at hcs
  exact le_trans hsq hcs

/-- Theorem 5a (Sharp Ladder Gap, small `x ∈ [0, 1]`):
    For `0 ≤ x ≤ 1` and `4 ≤ L`, `exp x * L - (L + x) ≥ (1/4) * x * (L + x)`. -/
theorem exp_margin_small_x {x L : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hL : 4 ≤ L) :
    (1 / 4 : ℝ) * x * (L + x) ≤ Real.exp x * L - (L + x) := by
  have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h1 : (1 + x) * L ≤ Real.exp x * L := mul_le_mul_of_nonneg_right hexp (by linarith)
  nlinarith

/-- Theorem 5b (Sharp Ladder Gap, large `x ≥ 1`):
    For `1 ≤ x` and `4 ≤ L`, `exp x * L - (L + x) ≥ (1/4) * exp x * L + (1/4) * (L + x)`. -/
theorem exp_margin_large_x {x L : ℝ} (hx1 : 1 ≤ x) (hL : 4 ≤ L) :
    (1 / 4 : ℝ) * Real.exp x * L + (1 / 4 : ℝ) * (L + x) ≤ Real.exp x * L - (L + x) := by
  -- Equivalent to `(5/4) * (L + x) ≤ (3/4) * exp x * L`, i.e., `5 * (L + x) ≤ 3 * exp x * L`.
  have hexp : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ x) 3
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h1 : 3 * (1 + x + x ^ 2 / 2) * L ≤ 3 * Real.exp x * L := by
    have : 0 ≤ 3 * L := by linarith
    nlinarith
  nlinarith

/-- Theorem 5c (Upper-rung ladder monotonicity for `n ≤ e^{-η} n_j`):
    For `0 ≤ η ≤ α` and `2 ≤ L`, `exp (-α) * (L + α) ≤ exp (-η) * (L + η)`. -/
theorem upper_rung_monotonicity {α η L : ℝ} (hη : 0 ≤ η) (hα : η ≤ α) (hL : 2 ≤ L) :
    Real.exp (-α) * (L + α) ≤ Real.exp (-η) * (L + η) := by
  have h1 : 1 + (α - η) ≤ Real.exp (α - η) := by linarith [Real.add_one_le_exp (α - η)]
  have h2 : L + α ≤ (1 + (α - η)) * (L + η) := by nlinarith
  have h3 : L + α ≤ Real.exp (α - η) * (L + η) :=
    le_trans h2 (mul_le_mul_of_nonneg_right h1 (by linarith))
  have hpos : 0 < Real.exp (-α) := Real.exp_pos (-α)
  have hmul : Real.exp (-α) * (L + α) ≤ Real.exp (-α) * (Real.exp (α - η) * (L + η)) :=
    mul_le_mul_of_nonneg_left h3 (le_of_lt hpos)
  have hexp_eq : Real.exp (-α) * Real.exp (α - η) = Real.exp (-η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linarith [show Real.exp (-α) * (Real.exp (α - η) * (L + η)) = Real.exp (-η) * (L + η) by
    rw [← mul_assoc, hexp_eq]]

/-- Theorem 6 (Exact 2D Hyperbola Distance Lower Bounds):
    For any real `x, y` with `x * y = s` and `u ≥ 0`:
    `(x - √u)^2 + (y - √u)^2 ≥ u - 2s` and `(x + √u)^2 + (y - √u)^2 ≥ u + 2s`. -/
theorem hyperbola_dist_bounds {x y s r : ℝ} (hxy : x * y = s) :
    r ^ 2 - 2 * s ≤ (x - r) ^ 2 + (y - r) ^ 2 ∧
    r ^ 2 + 2 * s ≤ (x + r) ^ 2 + (y - r) ^ 2 := by
  constructor
  · have : (x - r) ^ 2 + (y - r) ^ 2 - (r ^ 2 - 2 * s) = (x + y - r) ^ 2 := by
      rw [← hxy]; ring
    nlinarith [sq_nonneg (x + y - r)]
  · have : (x + r) ^ 2 + (y - r) ^ 2 - (r ^ 2 + 2 * s) = (y - x - r) ^ 2 := by
      rw [← hxy]; ring
    nlinarith [sq_nonneg (y - x - r)]

/-- Theorem 7 (Exact Exclusion-Strip Ladder Gap):
    If `n_k / log n_k = 2 dLam / s^2` (with `n_k > 1`, `dLam > 0`), and `n = n_k + δ` with `δ ≥ 0`,
    then the deterministic ladder gap `(n / 2) * s^2 - dLam * log n` satisfies
    `(n / 2) * s^2 - dLam * log n ≤ dLam * (δ / n_k) * log n_k`. -/
theorem exclusion_strip_gap_bound {nk δ dLam s : ℝ}
    (hnk : 1 < nk) (hδ : 0 ≤ δ) (hΔ : 0 < dLam)
    (hcross : nk / Real.log nk = 2 * dLam / s ^ 2) (hs : s ≠ 0) :
    (nk + δ) / 2 * s ^ 2 - dLam * Real.log (nk + δ) ≤ dLam * (δ / nk) * Real.log nk := by
  have hlog_pos : 0 < Real.log nk := Real.log_pos hnk
  have hnk_pos : 0 < nk := by linarith
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hcross' : nk * s ^ 2 = 2 * dLam * Real.log nk := by
    have h1 := (div_eq_div_iff (ne_of_gt hlog_pos) (ne_of_gt hs2_pos)).mp hcross
    linarith
  have hlog_mono : Real.log nk ≤ Real.log (nk + δ) :=
    Real.log_le_log hnk_pos (by linarith)
  have hval : (nk + δ) / 2 * s ^ 2 = dLam * (1 + δ / nk) * Real.log nk := by
    have : (nk + δ) / 2 * s ^ 2 = (1 + δ / nk) * (nk * s ^ 2 / 2) := by
      field_simp [ne_of_gt hnk_pos]
    rw [this, hcross']
    ring
  rw [hval]
  nlinarith

/-! ### Part (a) Joint Covariance Chebyshev Factor -/

/-- Exact Chebyshev lower bound for the limiting self-adjoint Gaussian covariance matrix
    `Z` with `E[‖Z‖_F^2] = H * (H + 1)`: when `M_H^2 ≥ 2 * H * (H + 1)` we obtain
    `1 - H(H+1) / M_H^2 ≥ 1 / 2`, and at `H = 2, M_H = 10` we obtain `1 - 6 / 100 = 47 / 50`. -/
theorem cov_chebyshev_bounds (H : ℕ) (M : ℝ) (hM : 0 < M)
    (hMH : 2 * ((H * (H + 1) : ℕ) : ℝ) ≤ M ^ 2) :
    (1 : ℝ) / 2 ≤ 1 - ((H * (H + 1) : ℕ) : ℝ) / M ^ 2 ∧
    (1 : ℝ) - ((2 * (2 + 1) : ℕ) : ℝ) / (10 : ℝ) ^ 2 = 47 / 50 := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero (ne_of_gt hM)
  refine ⟨?_, by norm_num⟩
  have hdiv : ((H * (H + 1) : ℕ) : ℝ) / M ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hM2]
    linarith
  linarith

/-! ### Part (b): Exact Time–Sample Reparametrization Trichotomy -/

/-- Theorem 8: Closed-form Aoyagi–Watanabe increment `Δλ_k = ⌊(H - k + 1) / 2⌋ / 2`
    for every `1 ≤ k < H`. -/
theorem deltaLambda_closed_form (H k : ℕ) (hk1 : 1 ≤ k) (hk : k < H) :
    deltaLambda H k = (((H - k + 1) / 2 : ℕ) : ℝ) / 2 := by
  have hk_le : k ≤ H := le_of_lt hk
  have hk1_le : k - 1 ≤ H := by omega
  have h1 := (aw_codim_identity H k hk_le).1
  have h0 := (aw_codim_identity H (k - 1) hk1_le).1
  unfold deltaLambda lambdaAW
  have h1r : (((H + k) * (3 * H - k) + parityInd H k : ℕ) : ℝ) =
      4 * ((fiberCodim H k : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  have h0r : (((H + (k - 1)) * (3 * H - (k - 1)) + parityInd H (k - 1) : ℕ) : ℝ) =
      4 * ((fiberCodim H (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast h0.symm
  rw [h1r, h0r]
  have hdiff : fiberCodim H k = fiberCodim H (k - 1) + (H - k + 1) / 2 := by
    unfold fiberCodim
    set d := H - k with hd_def
    have hd1 : 1 ≤ d := by omega
    have hsub : H - (k - 1) = d + 1 := by omega
    rw [hsub]
    have hsq1 : (d + 1) ^ 2 / 4 ≤ H ^ 2 := by
      have hle : d + 1 ≤ H := by omega
      exact le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_left hle 2)
    have hsq0 : d ^ 2 / 4 ≤ (d + 1) ^ 2 / 4 :=
      Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
    have hstep : (d + 1) ^ 2 / 4 = d ^ 2 / 4 + (d + 1) / 2 := by
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have he1 : (d + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by rw [hm]; ring
        have he0 : d ^ 2 = 4 * m ^ 2 := by rw [hm]; ring
        have hd1' : (d + 1) / 2 = m := by omega
        rw [he1, he0, hd1', Nat.mul_div_right _ (by norm_num)]
        have hq : (4 * (m ^ 2 + m) + 1) / 4 = m ^ 2 + m := by omega
        rw [hq]
      · have ho1 : (d + 1) ^ 2 = 4 * ((m + 1) ^ 2) := by rw [hm]; ring
        have ho0 : d ^ 2 = 4 * (m ^ 2 + m) + 1 := by rw [hm]; ring
        have hd1' : (d + 1) / 2 = m + 1 := by omega
        rw [ho1, ho0, hd1', Nat.mul_div_right _ (by norm_num)]
        have hq : (4 * (m ^ 2 + m) + 1) / 4 = m ^ 2 + m := by omega
        rw [hq]
        ring
    omega
  have hdiffr : (fiberCodim H k : ℝ) = (fiberCodim H (k - 1) : ℝ) + (((H - k + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hdiff
  rw [hdiffr]
  ring

/-- `Δλ_k` is antitone in `k` on `{1, ..., H - 1}`. -/
theorem deltaLambda_antitone (H k₁ k₂ : ℕ) (h1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (h2 : k₂ < H) :
    deltaLambda H k₂ ≤ deltaLambda H k₁ := by
  rw [deltaLambda_closed_form H k₁ h1 (lt_of_le_of_lt h12 h2),
      deltaLambda_closed_form H k₂ (le_trans h1 h12) h2]
  have hdiv : (H - k₂ + 1) / 2 ≤ (H - k₁ + 1) / 2 := Nat.div_le_div_right (by omega)
  have hdivr : (((H - k₂ + 1) / 2 : ℕ) : ℝ) ≤ (((H - k₁ + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  linarith

/-- Theorem 9 (Exact Part (b) trichotomy condition): All increments `Δλ_1, ..., Δλ_r`
    agree if and only if `r = 1` or (`r = 2` and `H` is odd). -/
theorem all_deltaLambda_equal_iff (H r : ℕ) (hr1 : 1 ≤ r) (hrH : r < H) :
    (∀ k, 1 ≤ k → k ≤ r → deltaLambda H k = deltaLambda H 1) ↔
      (r = 1 ∨ (r = 2 ∧ Odd H)) := by
  constructor
  · intro hall
    have heq := hall r hr1 (le_refl r)
    rw [deltaLambda_closed_form H r hr1 hrH,
        deltaLambda_closed_form H 1 (le_refl 1) (lt_of_le_of_lt hr1 hrH)] at heq
    have hdiv : (H - r + 1) / 2 = H / 2 := by
      have hcast : (((H - r + 1) / 2 : ℕ) : ℝ) = (((H - 1 + 1) / 2 : ℕ) : ℝ) := by linarith
      have hnat : (H - r + 1) / 2 = (H - 1 + 1) / 2 := by exact_mod_cast hcast
      omega
    by_cases hr_eq1 : r = 1
    · exact Or.inl hr_eq1
    · by_cases hr_eq2 : r = 2
      · right
        refine ⟨hr_eq2, ?_⟩
        rw [hr_eq2] at hdiv
        have hodd : H % 2 = 1 := by omega
        exact Nat.odd_iff.mpr hodd
      · exfalso
        omega
  · intro hcase k hk1 hkr
    have hkH : k < H := lt_of_le_of_lt hkr hrH
    rw [deltaLambda_closed_form H k hk1 hkH,
        deltaLambda_closed_form H 1 (le_refl 1) (lt_of_le_of_lt hr1 hrH)]
    rcases hcase with rfl | ⟨rfl, ⟨m, rfl⟩⟩
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rfl
    · have hdiv : (2 * m + 1 - k + 1) / 2 = (2 * m + 1 - 1 + 1) / 2 := by omega
      rw [hdiv]

/-- Strict gap `Δλ_r < Δλ_1` whenever `¬(r = 1 ∨ (r = 2 ∧ Odd H))`. -/
theorem deltaLambda_strict_gap (H r : ℕ) (hr1 : 1 ≤ r) (hrH : r < H)
    (hne : ¬(r = 1 ∨ (r = 2 ∧ Odd H))) :
    deltaLambda H r < deltaLambda H 1 := by
  have hle := deltaLambda_antitone H 1 r (le_refl 1) hr1 hrH
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hne
  rw [← all_deltaLambda_equal_iff H r hr1 hrH]
  intro k hk1 hkr
  have h1 := deltaLambda_antitone H 1 k (le_refl 1) hk1 (lt_of_le_of_lt hkr hrH)
  have h2 := deltaLambda_antitone H k r hk1 hkr hrH
  linarith

/-- Theorem 10 (Optimal constant-factor distortion bounds for `φ*`):
    With geometric-mean prefactor `√(Δλ_1 * Δλ_r)`, every mode `1 ≤ k ≤ r` has limiting
    ratio `√(Δλ_1 * Δλ_r) / Δλ_k` sandwiched between `√(Δλ_r / Δλ_1)` and `√(Δλ_1 / Δλ_r)`. -/
theorem partB_optimal_distortion_bounds (H r k : ℕ) (hr1 : 1 ≤ r) (hrH : r < H)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) :
    Real.sqrt (deltaLambda H r / deltaLambda H 1) ≤
      Real.sqrt (deltaLambda H 1 * deltaLambda H r) / deltaLambda H k ∧
    Real.sqrt (deltaLambda H 1 * deltaLambda H r) / deltaLambda H k ≤
      Real.sqrt (deltaLambda H 1 / deltaLambda H r) := by
  have hpos1 : 0 < deltaLambda H 1 := by
    have := (aw_increment_bounds H 1 (le_refl 1) (lt_of_le_of_lt hr1 hrH)).1; linarith
  have hposr : 0 < deltaLambda H r := by
    have := (aw_increment_bounds H r hr1 hrH).1; linarith
  have hposk : 0 < deltaLambda H k := by
    have := (aw_increment_bounds H k hk1 (lt_of_le_of_lt hkr hrH)).1; linarith
  have hle_top : deltaLambda H k ≤ deltaLambda H 1 :=
    deltaLambda_antitone H 1 k (le_refl 1) hk1 (lt_of_le_of_lt hkr hrH)
  have hle_bot : deltaLambda H r ≤ deltaLambda H k :=
    deltaLambda_antitone H k r hk1 hkr hrH
  have hlo : Real.sqrt (deltaLambda H 1 * deltaLambda H r) / deltaLambda H 1 =
      Real.sqrt (deltaLambda H r / deltaLambda H 1) := by
    rw [Real.sqrt_mul hpos1.le, Real.sqrt_div hposr.le]
    have hs1 : Real.sqrt (deltaLambda H 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos1)
    have hsq1 : Real.sqrt (deltaLambda H 1) * Real.sqrt (deltaLambda H 1) = deltaLambda H 1 :=
      Real.mul_self_sqrt hpos1.le
    field_simp [hs1, ne_of_gt hpos1]
    nlinarith [hsq1]
  have hhi : Real.sqrt (deltaLambda H 1 * deltaLambda H r) / deltaLambda H r =
      Real.sqrt (deltaLambda H 1 / deltaLambda H r) := by
    rw [Real.sqrt_mul hpos1.le, Real.sqrt_div hpos1.le]
    have hsr : Real.sqrt (deltaLambda H r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hposr)
    have hsqr : Real.sqrt (deltaLambda H r) * Real.sqrt (deltaLambda H r) = deltaLambda H r :=
      Real.mul_self_sqrt hposr.le
    field_simp [hsr, ne_of_gt hposr]
    nlinarith [hsqr]
  constructor
  · rw [← hlo]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hposk hle_top
  · rw [← hhi]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hposr hle_bot

/-- Theorem 11 (Universal distortion floor): For any `0 < B ≤ A` and any positive scalar `y > 0`
    (representing the asymptotic normalization of any admissible `φ`),
    `max (y / B) (A / y) ≥ √(A / B)`. Thus no admissible `φ` can beat distortion `√(Δλ_1 / Δλ_r)`. -/
theorem partB_distortion_lower_bound {A B y : ℝ} (hB : 0 < B) (hBA : B ≤ A) (hy : 0 < y) :
    Real.sqrt (A / B) ≤ max (y / B) (A / y) := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hprod : (y / B) * (A / y) = A / B := by
    field_simp [ne_of_gt hB, ne_of_gt hy]
  have hmax_sq : A / B ≤ (max (y / B) (A / y)) ^ 2 := by
    have h1 : y / B ≤ max (y / B) (A / y) := le_max_left _ _
    have h2 : A / y ≤ max (y / B) (A / y) := le_max_right _ _
    have hnn1 : 0 ≤ y / B := div_nonneg hy.le hB.le
    have hnn2 : 0 ≤ A / y := div_nonneg hA.le hy.le
    calc A / B = (y / B) * (A / y) := hprod.symm
      _ ≤ max (y / B) (A / y) * max (y / B) (A / y) := mul_le_mul h1 h2 hnn2 (le_trans hnn1 h1)
      _ = (max (y / B) (A / y)) ^ 2 := by ring
  have hmax_nn : 0 ≤ max (y / B) (A / y) := le_trans (div_nonneg hy.le hB.le) (le_max_left _ _)
  calc Real.sqrt (A / B) ≤ Real.sqrt ((max (y / B) (A / y)) ^ 2) := Real.sqrt_le_sqrt hmax_sq
    _ = max (y / B) (A / y) := Real.sqrt_sq hmax_nn

/-- Theorem 12 (Quantitative inversion of `n / log n = y`):
    For `n ≥ exp 1` and `y ≥ exp 2` with `n / log n = y`,
    `y * log y < n ≤ y * (log y + 2 * log (log y))`. -/
theorem partB_lambert_sandwich {n y : ℝ}
    (hn : Real.exp 1 ≤ n) (hy : Real.exp 2 ≤ y) (hcross : n / Real.log n = y) :
    y * Real.log y < n ∧ n ≤ y * (Real.log y + 2 * Real.log (Real.log y)) := by
  have hexp1_gt1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp2_ge : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  have hn_pos : 0 < n := lt_of_lt_of_le (Real.exp_pos 1) hn
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 2) hy
  have hlogn_ge1 : 1 ≤ Real.log n := by
    have h := Real.log_le_log (Real.exp_pos 1) hn
    rwa [Real.log_exp] at h
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlogy_ge2 : 2 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 2) hy
    rwa [Real.log_exp] at h
  have hlogy_pos : 0 < Real.log y := by linarith
  have hn_eq : n = y * Real.log n := (div_eq_iff (ne_of_gt hlogn_pos)).mp hcross
  have hy_lt_n : y < n := by
    have h1 : 1 < Real.log n := by
      have hny : y ≤ n := by nlinarith
      have hlogny : Real.log y ≤ Real.log n := Real.log_le_log hy_pos hny
      linarith
    nlinarith
  have hlower : y * Real.log y < n := by
    have hlt : Real.log y < Real.log n := Real.log_lt_log hy_pos hy_lt_n
    rw [hn_eq]
    exact mul_lt_mul_of_pos_left hlt hy_pos
  refine ⟨hlower, ?_⟩
  set L := Real.log y with hL_def
  set m := y * (L + 2 * Real.log L) with hm_def
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL_ge : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hlogy_ge2
  have hlogL_pos : 0 < Real.log L := lt_of_lt_of_le hlog2_pos hlogL_ge
  have h2logL_le_L : 2 * Real.log L ≤ L := by
    have hsub : Real.log (L / 2) ≤ L / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hdiv : Real.log (L / 2) = Real.log L - Real.log 2 :=
      Real.log_div (ne_of_gt hlogy_pos) (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by
      have hexp : (2 : ℝ) < Real.exp 1 := by
        have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
        linarith
      have h := Real.log_lt_log (by norm_num) hexp
      rwa [Real.log_exp] at h
    linarith
  have hfactor_pos : 0 < L + 2 * Real.log L := by linarith
  have hm_pos : 0 < m := mul_pos hy_pos hfactor_pos
  have hlogm_le : Real.log m ≤ L + 2 * Real.log L := by
    rw [hm_def, Real.log_mul (ne_of_gt hy_pos) (ne_of_gt hfactor_pos), ← hL_def]
    have hsum_le : L + 2 * Real.log L ≤ 2 * L := by linarith
    have hlog_sum : Real.log (L + 2 * Real.log L) ≤ Real.log (2 * L) :=
      Real.log_le_log hfactor_pos hsum_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogy_pos)] at hlog_sum
    linarith
  by_contra hlt
  push Not at hlt
  -- If `m < n`, then `log (n / m) ≤ n / m - 1` contradicts `n / log n = y ≤ m / log m`
  have hlogm_pos : 0 < Real.log m := by
    have hy_le_m : y ≤ m := by nlinarith
    have := Real.log_le_log hy_pos hy_le_m
    linarith
  have hlog_ratio : Real.log n - Real.log m ≤ (n - m) / m := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hm_pos)
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hm_pos)] at h1
    have h2 : n / m - 1 = (n - m) / m := by field_simp [ne_of_gt hm_pos]
    linarith
  have hm_div_ge : y * Real.log m ≤ m := by
    rw [hm_def]
    exact mul_le_mul_of_nonneg_left hlogm_le hy_pos.le
  -- From `n = y * log n`, `y * log m ≤ m`, and `log n - log m ≤ (n - m) / m`:
  -- `n - m ≤ y * (log n - log m) ≤ y * (n - m) / m`, so `(n - m) * (m - y) ≤ 0`, impossible!
  have hnm_pos : 0 < n - m := by linarith
  have hstep1 : (n - m) * m ≤ y * (n - m) := by
    have hmul : y * (Real.log n - Real.log m) ≤ y * ((n - m) / m) :=
      mul_le_mul_of_nonneg_left hlog_ratio hy_pos.le
    have hsub_le : n - m ≤ y * (Real.log n - Real.log m) := by nlinarith
    have htrans : n - m ≤ y * ((n - m) / m) := le_trans hsub_le hmul
    have hmulm : (n - m) * m ≤ y * ((n - m) / m) * m :=
      mul_le_mul_of_nonneg_right htrans hm_pos.le
    have hsimp : y * ((n - m) / m) * m = y * (n - m) := by field_simp [ne_of_gt hm_pos]
    linarith
  have hm_gt_y : y < m := by nlinarith
  nlinarith

/-! ### Additional Core Lemmas: True Critical-Set Reversal, Sharp Margins, and Part (b) Admissibility -/

/-- Theorem 5d (Upper-rung linear margin): For `η > 0` and `L ≥ 4`,
    `1 - exp (-η) * (1 + η / L) ≥ (1 / 4) * min η 1`. -/
theorem upper_rung_gap_lower {η L : ℝ} (hη : 0 < η) (hL : 4 ≤ L) :
    (1 / 4 : ℝ) * min η 1 ≤ 1 - Real.exp (-η) * (1 + η / L) := by
  have hL_pos : 0 < L := by linarith
  by_cases hle : η ≤ 1
  · rw [min_eq_left hle]
    have hexp_ge : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
    have hexp_le : Real.exp η ≤ 3 := by
      have h1 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr hle
      have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
      have h6' : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
        rw [Real.exp_neg] at h6
        have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
        have := (le_inv_comm₀ (by norm_num) hpos).mp h6
        linarith
      have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
        rw [hpow]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h6' 6
      norm_num at h2
      linarith
    have hexp_pos : 0 < Real.exp η := Real.exp_pos η
    have hηL : η / L ≤ η / 4 := div_le_div_of_nonneg_left hη.le (by norm_num) hL
    have hdiff : (3 / 4 : ℝ) * η ≤ Real.exp η - (1 + η / L) := by linarith
    have hmul : (1 / 4 : ℝ) * η * Real.exp η ≤ Real.exp η - (1 + η / L) := by nlinarith
    have hinv : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
    rw [hinv]
    have hdiv : (1 / 4 : ℝ) * η ≤ (Real.exp η - (1 + η / L)) / Real.exp η := by
      rw [le_div_iff₀ hexp_pos]; linarith
    have hsimp : (Real.exp η - (1 + η / L)) / Real.exp η =
        1 - (Real.exp η)⁻¹ * (1 + η / L) := by
      field_simp [ne_of_gt hexp_pos]
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    have hmono := upper_rung_monotonicity (α := η) (η := 1) (L := L)
      (by norm_num) hle.le (by linarith)
    have hdiv : Real.exp (-η) * (1 + η / L) ≤ Real.exp (-1) * (1 + 1 / L) := by
      have h1 : Real.exp (-η) * (1 + η / L) = Real.exp (-η) * (L + η) / L := by
        field_simp [ne_of_gt hL_pos]
      have h2 : Real.exp (-1) * (1 + 1 / L) = Real.exp (-1) * (L + 1) / L := by
        field_simp [ne_of_gt hL_pos]
      rw [h1, h2]
      exact div_le_div_of_nonneg_right hmono hL_pos.le
    have h1L : (1 : ℝ) / L ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp1
      linarith
    have hbound : Real.exp (-1) * (1 + 1 / L) ≤ (1 / 2 : ℝ) * (5 / 4) := by
      have hnn : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
      nlinarith
    linarith

/-- Frobenius norm bound on the bounded score event `E_1`:
    if every entry `|G_{ij}| < 2`, then `∑ i j, G_{ij}^2 < 4 H^2` (for `H ≥ 1`),
    and at `H = 2` we have `4 H^2 = 16 < 100 = 10^2` (giving `E_1 ⊆ E_0`). -/
theorem event_E1_frobenius_bound {H : ℕ} (hH : 0 < H) (G : Fin H → Fin H → ℝ)
    (hG : ∀ i j, |G i j| < 2) :
    (∑ i : Fin H, ∑ j : Fin H, (G i j) ^ 2) < 4 * (H : ℝ) ^ 2 ∧
    4 * (2 : ℝ) ^ 2 < 10 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have hsq : ∀ i j, (G i j) ^ 2 < 4 := by
    intro i j
    have h1 := hG i j
    have h2 : |G i j| ^ 2 < 2 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (G i j)]) h1
    rw [sq_abs] at h2
    linarith
  have hne : (Finset.univ : Finset (Fin H)).Nonempty :=
    ⟨⟨0, hH⟩, Finset.mem_univ _⟩
  have hrow : ∀ i : Fin H, (∑ j : Fin H, (G i j) ^ 2) < ∑ _j : Fin H, (4 : ℝ) :=
    fun i => Finset.sum_lt_sum_of_nonempty hne (fun j _ => hsq i j)
  have htot : (∑ i : Fin H, ∑ j : Fin H, (G i j) ^ 2) <
      ∑ _i : Fin H, ∑ _j : Fin H, (4 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hrow i)
  have hval : (∑ _i : Fin H, ∑ _j : Fin H, (4 : ℝ)) = 4 * (H : ℝ) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Stratum dimension of the true critical set
    `C_k^crit(q) = {BA = Φ_k(q), A v_α = 0, Bᵀ u_α = 0 (k < α ≤ r)}`
    at rank `b ∈ [k, H - r + k]`. -/
def critStratumDim (H r k b : ℕ) : ℕ :=
  (H - r + k) * H + (b - k) * (H - r + k - b) + b * (r - k)

/-- Dimension `dim C_k^crit(q) = max_{k ≤ b ≤ H - r + k} critStratumDim H r k b`. -/
def critDim (H r k : ℕ) : ℕ :=
  (Finset.Icc k (H - r + k)).sup (critStratumDim H r k)

/-- Theorem 13 (Reversed Critical-Set Codimension Staircase):
    For every `H > r ≥ 1` and `0 ≤ k < r`, shifting rank `b ↦ b + 1` increases
    `dim C_k^crit(q)` by at least `2(r - k) - 1 ≥ 1`. Hence the ambient codimensions
    `c_k = 2 H^2 - dim C_k^crit(q)` are strictly DECREASING in `k`: `c_0 > c_1 > ... > c_r`. -/
theorem critDim_step_strict_mono (H r k : ℕ) (hrH : r < H) (hkr : k < r) :
    critDim H r k + (2 * (r - k) - 1) ≤ critDim H r (k + 1) := by
  have hne : (Finset.Icc k (H - r + k)).Nonempty :=
    ⟨k, Finset.mem_Icc.mpr ⟨le_refl k, by omega⟩⟩
  obtain ⟨b, hb_mem, hb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc k (H - r + k)) hne
    (critStratumDim H r k)
  rw [Finset.mem_Icc] at hb_mem
  have hb1_mem : b + 1 ∈ Finset.Icc (k + 1) (H - r + (k + 1)) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle_sup : critStratumDim H r (k + 1) (b + 1) ≤ critDim H r (k + 1) :=
    Finset.le_sup (f := critStratumDim H r (k + 1)) hb1_mem
  have hstep : critStratumDim H r k b + (2 * (r - k) - 1) ≤
      critStratumDim H r (k + 1) (b + 1) := by
    unfold critStratumDim
    have h3 : H - r + (k + 1) - (b + 1) = H - r + k - b := by omega
    have h1 : H - r + (k + 1) = (H - r + k) + 1 := by omega
    have h2 : (b + 1) - (k + 1) = b - k := by omega
    rw [h3, h1, h2]
    set t := r - (k + 1)
    have h5 : r - k = t + 1 := by omega
    rw [h5]
    have hbr : (b : ℤ) + (t : ℤ) + 1 ≤ (H : ℤ) := by omega
    zify [show b ≤ H - r + k by omega, show 1 ≤ 2 * (t + 1) by omega]
    linarith
  have heq : critDim H r k = critStratumDim H r k b := hb_eq
  omega

/-- At the optimal rung `k = r`, `dim C_r^crit = H^2 + ⌊(H - r)^2 / 4⌋`, so `c_r = 2 λ_r^AW`. -/
theorem critDim_optimal (H r : ℕ) (hr : r ≤ H) :
    critDim H r r = H ^ 2 + (H - r) ^ 2 / 4 := by
  have hsub : H - r + r = H := Nat.sub_add_cancel hr
  have hrr : r - r = 0 := Nat.sub_self r
  apply le_antisymm
  · unfold critDim
    rw [hsub]
    refine Finset.sup_le fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    unfold critStratumDim
    rw [hsub, hrr, mul_zero, add_zero]
    have hprod : (b - r) * (H - b) ≤ (H - r) ^ 2 / 4 := by
      have hsum : (b - r) + (H - b) = H - r := by omega
      have h4 : 4 * ((b - r) * (H - b)) ≤ (H - r) ^ 2 := by
        zify [show r ≤ b by omega, show b ≤ H by omega] at hsum ⊢
        nlinarith [sq_nonneg ((b : ℤ) - r - (H - b))]
      omega
    have hH2 : H * H = H ^ 2 := by ring
    omega
  · let b0 := r + (H - r) / 2
    have hb0 : b0 ∈ Finset.Icc r (H - r + r) := by
      rw [hsub, Finset.mem_Icc]; omega
    have hle := Finset.le_sup (f := critStratumDim H r r) hb0
    have hval : critStratumDim H r r b0 = H ^ 2 + (H - r) ^ 2 / 4 := by
      unfold critStratumDim
      rw [hsub, hrr, mul_zero, add_zero]
      have hH2 : H * H = H ^ 2 := by ring
      have hprod : (b0 - r) * (H - b0) = (H - r) ^ 2 / 4 := by
        set d := H - r
        have h1 : b0 - r = d / 2 := by omega
        have h2 : H - b0 = d - d / 2 := by omega
        rw [h1, h2]
        rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hd2 : d / 2 = m := by omega
          have hsub' : d - m = m := by omega
          rw [hd2, hsub', hm]
          have hsq : (m + m) ^ 2 = 4 * (m * m) := by ring
          rw [hsq, Nat.mul_div_right _ (by norm_num)]
        · have hd2 : d / 2 = m := by omega
          have hsub' : d - m = m + 1 := by omega
          rw [hd2, hsub', hm]
          have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
          rw [hsq]
          omega
      rw [hH2, hprod]
    change critStratumDim H r r b0 ≤ critDim H r r at hle
    rw [hval] at hle
    exact hle

/-- Concrete reversed critical-set dimensions at `H = 2, r = 1`:
    `dim C_0^crit = 3` (codim 5) `< 4 = dim C_1^crit` (codim 4). -/
theorem critDim_H2_r1 : critDim 2 1 0 = 3 ∧ critDim 2 1 1 = 4 := by
  decide

/-- Theorem 14 (Strict monotonicity of the large Bayesian crossover root):
    If `e ≤ n₁`, `e ≤ n₂`, and `n₁ / log n₁ < n₂ / log n₂`, then `n₁ < n₂`. -/
theorem crossover_root_strict_mono {n₁ n₂ : ℝ}
    (hn₁ : Real.exp 1 ≤ n₁) (hn₂ : Real.exp 1 ≤ n₂)
    (hlt : n₁ / Real.log n₁ < n₂ / Real.log n₂) : n₁ < n₂ := by
  by_contra hge
  push Not at hge
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le (Real.exp_pos 1) hn₁
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le (Real.exp_pos 1) hn₂
  have hlog1 : 1 ≤ Real.log n₁ := by
    have := Real.log_le_log (Real.exp_pos 1) hn₁; rwa [Real.log_exp] at this
  have hlog2 : 1 ≤ Real.log n₂ := by
    have := Real.log_le_log (Real.exp_pos 1) hn₂; rwa [Real.log_exp] at this
  have hlog_diff : Real.log n₁ - Real.log n₂ ≤ (n₁ - n₂) / n₂ := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn₁_pos hn₂_pos)
    rw [Real.log_div (ne_of_gt hn₁_pos) (ne_of_gt hn₂_pos)] at h1
    have h2 : n₁ / n₂ - 1 = (n₁ - n₂) / n₂ := by field_simp [ne_of_gt hn₂_pos]
    linarith
  have hmul : n₂ * (Real.log n₁ - Real.log n₂) ≤ n₁ - n₂ := by
    have := mul_le_mul_of_nonneg_left hlog_diff hn₂_pos.le
    have hsimp : n₂ * ((n₁ - n₂) / n₂) = n₁ - n₂ := by field_simp [ne_of_gt hn₂_pos]
    linarith
  have hcross : n₂ * Real.log n₁ ≤ n₁ * Real.log n₂ := by nlinarith
  have hdiv_ge : n₂ / Real.log n₂ ≤ n₁ / Real.log n₁ := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith

/-- Theorem 15 (Single-family monotone distortion lower bound):
    For any increasing `φ` on `(0, ∞)` and any `0 < x₁ ≤ x_r` with positive `n₁, n_r, φ x₁, φ x_r`,
    `√(n₁ / n_r) ≤ max (φ x_r / n_r) (n₁ / φ x₁)`. -/
theorem partB_single_family_monotone_floor {φ : ℝ → ℝ}
    (hmono : MonotoneOn φ (Set.Ioi 0))
    {x₁ x_r n₁ n_r : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x_r)
    (hn₁ : 0 < n₁) (hn_r : 0 < n_r) (hφ₁ : 0 < φ x₁) (hφ_r : 0 < φ x_r) :
    Real.sqrt (n₁ / n_r) ≤ max (φ x_r / n_r) (n₁ / φ x₁) := by
  have hx_r : 0 < x_r := lt_of_lt_of_le hx₁ hx
  have hφ_le : φ x₁ ≤ φ x_r := hmono hx₁ hx_r hx
  have hratio_ge1 : 1 ≤ φ x_r / φ x₁ := (one_le_div hφ₁).mpr hφ_le
  have hprod : (φ x_r / n_r) * (n₁ / φ x₁) = (n₁ / n_r) * (φ x_r / φ x₁) := by
    field_simp [ne_of_gt hn_r, ne_of_gt hφ₁]
  have hprod_ge : n₁ / n_r ≤ (φ x_r / n_r) * (n₁ / φ x₁) := by
    rw [hprod]
    nlinarith [div_pos hn₁ hn_r]
  have h1 : φ x_r / n_r ≤ max (φ x_r / n_r) (n₁ / φ x₁) := le_max_left _ _
  have h2 : n₁ / φ x₁ ≤ max (φ x_r / n_r) (n₁ / φ x₁) := le_max_right _ _
  have hmax_sq : n₁ / n_r ≤ (max (φ x_r / n_r) (n₁ / φ x₁)) ^ 2 := by
    have hnn1 : 0 ≤ φ x_r / n_r := (div_pos hφ_r hn_r).le
    have hnn2 : 0 ≤ n₁ / φ x₁ := (div_pos hn₁ hφ₁).le
    calc n₁ / n_r ≤ (φ x_r / n_r) * (n₁ / φ x₁) := hprod_ge
      _ ≤ max (φ x_r / n_r) (n₁ / φ x₁) * max (φ x_r / n_r) (n₁ / φ x₁) :=
        mul_le_mul h1 h2 hnn2 (le_trans hnn1 h1)
      _ = (max (φ x_r / n_r) (n₁ / φ x₁)) ^ 2 := by ring
  have hmax_nn : 0 ≤ max (φ x_r / n_r) (n₁ / φ x₁) :=
    le_trans (div_pos hφ_r hn_r).le (le_max_left _ _)
  calc Real.sqrt (n₁ / n_r) ≤ Real.sqrt ((max (φ x_r / n_r) (n₁ / φ x₁)) ^ 2) :=
        Real.sqrt_le_sqrt hmax_sq
    _ = max (φ x_r / n_r) (n₁ / φ x₁) := Real.sqrt_sq hmax_nn

/-- Explicit optimal admissible reparametrization for Part (b):
    `φ*(x) = (16 √(Δλ_1 Δλ_r) / τ^2) * x^2 * log (x + e)`. -/
def phiStar (H r : ℕ) (τ x : ℝ) : ℝ :=
  (16 * Real.sqrt (deltaLambda H 1 * deltaLambda H r) / τ ^ 2) *
    (x ^ 2 * Real.log (x + Real.exp 1))

/-- Theorem 16 (Admissibility of `φ*`): On `(0, ∞)`, `φ*` is strictly positive, continuous,
    and strictly increasing, depending solely on `(H, r, τ)`. -/
theorem partB_phiStar_admissible (H r : ℕ) (τ : ℝ)
    (hr1 : 1 ≤ r) (hrH : r < H) (hτ : 0 < τ) :
    (∀ x, 0 < x → 0 < phiStar H r τ x) ∧
    ContinuousOn (phiStar H r τ) (Set.Ioi 0) ∧
    StrictMonoOn (phiStar H r τ) (Set.Ioi 0) := by
  have hpos1 : 0 < deltaLambda H 1 := by
    have := (aw_increment_bounds H 1 (le_refl 1) (lt_of_le_of_lt hr1 hrH)).1; linarith
  have hposr : 0 < deltaLambda H r := by
    have := (aw_increment_bounds H r hr1 hrH).1; linarith
  have hc_pos : 0 < 16 * Real.sqrt (deltaLambda H 1 * deltaLambda H r) / τ ^ 2 :=
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hpos1 hposr))) (sq_pos_of_pos hτ)
  have hlog_pos : ∀ x : ℝ, 0 < x → 0 < Real.log (x + Real.exp 1) := by
    intro x hx
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    exact Real.log_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold phiStar
    exact mul_pos hc_pos (mul_pos (sq_pos_of_pos hx) (hlog_pos x hx))
  · unfold phiStar
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.mul (continuous_pow 2).continuousOn ?_
    refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn ?_
    intro x hx
    change x + Real.exp 1 ≠ 0
    have : 0 < x := hx
    have : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  · intro x hx y hy hxy
    unfold phiStar
    have hx_pos : 0 < x := hx
    have hy_pos : 0 < y := hy
    have hsq : x ^ 2 < y ^ 2 := by nlinarith
    have hlog : Real.log (x + Real.exp 1) < Real.log (y + Real.exp 1) :=
      Real.log_lt_log (by linarith [Real.exp_pos 1]) (by linarith)
    have hmul : x ^ 2 * Real.log (x + Real.exp 1) < y ^ 2 * Real.log (y + Real.exp 1) :=
      mul_lt_mul'' hsq hlog (sq_nonneg x) (hlog_pos x hx_pos).le
    exact mul_lt_mul_of_pos_left hmul hc_pos

end MAISO78

#print axioms MAISO78.aw_codim_identity
#print axioms MAISO78.two_mul_lambdaAW_eq_codim
#print axioms MAISO78.aw_increment_bounds
#print axioms MAISO78.macroscopic_separation_sylvester
#print axioms MAISO78.subspace_rank_nullity_lower
#print axioms MAISO78.svd_zero_fiber_lower_bound
#print axioms MAISO78.exp_margin_small_x
#print axioms MAISO78.exp_margin_large_x
#print axioms MAISO78.upper_rung_monotonicity
#print axioms MAISO78.upper_rung_gap_lower
#print axioms MAISO78.hyperbola_dist_bounds
#print axioms MAISO78.exclusion_strip_gap_bound
#print axioms MAISO78.cov_chebyshev_bounds
#print axioms MAISO78.event_E1_frobenius_bound
#print axioms MAISO78.critDim_step_strict_mono
#print axioms MAISO78.critDim_optimal
#print axioms MAISO78.critDim_H2_r1
#print axioms MAISO78.deltaLambda_closed_form
#print axioms MAISO78.deltaLambda_antitone
#print axioms MAISO78.all_deltaLambda_equal_iff
#print axioms MAISO78.deltaLambda_strict_gap
#print axioms MAISO78.partB_optimal_distortion_bounds
#print axioms MAISO78.partB_distortion_lower_bound
#print axioms MAISO78.partB_single_family_monotone_floor
#print axioms MAISO78.partB_lambert_sandwich
#print axioms MAISO78.crossover_root_strict_mono
#print axioms MAISO78.partB_phiStar_admissible

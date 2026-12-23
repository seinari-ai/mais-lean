import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Core algebraic, geometric, and convex-duality pillars for MAIS-O36
(Conjecture 4.4 of MAIS-A3: global ℓ¹ dictionary recovery under independent supports).

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/

open scoped RealInnerProductSpace BigOperators

namespace MAIS_O36
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-! ### Section 1. Equiangular Gram algebra and core-sum geometry -/

/-- Exact coercivity and eigenvalue identities for the equiangular Gram matrix
`G_s = (1 - ρ) I_s + ρ 1 1ᵀ`. -/
theorem gram_coercivity_and_margin (ρ : ℝ) (s : ℕ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (v : Fin s → ℝ) :
    let ds := 1 - ρ + ρ * (s : ℝ)
    0 < ds ∧
    (1 - ρ) * ∑ i : Fin s, (v i) ^ 2 ≤
      (1 - ρ) * ∑ i : Fin s, (v i) ^ 2 + ρ * (∑ i : Fin s, v i) ^ 2 ∧
    1 - ρ * (s : ℝ) / ds = (1 - ρ) / ds ∧
    ρ * (s : ℝ) / ds < 1 := by
  intro ds
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hds : 0 < ds := by
    dsimp [ds]
    nlinarith
  refine ⟨hds, ?_, ?_, ?_⟩
  · have hsq : 0 ≤ ρ * (∑ i : Fin s, v i) ^ 2 := mul_nonneg hρ0 (sq_nonneg _)
    linarith
  · field_simp [hds.ne']
    dsimp [ds]
    ring
  · rw [div_lt_one hds]
    dsimp [ds]
    linarith

/-- Core-sum projection weight `H_s = 1 - a² s / d_s = (1 - ρ)(1 - s / N) / d_s`. -/
theorem core_sum_weight (ρ s N : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hs0 : 0 ≤ s) (hN : 0 < N) (hsN : s ≤ N) :
    let ds := 1 - ρ + ρ * s
    let a2 := ρ + (1 - ρ) / N
    0 < ds ∧
    1 - a2 * s / ds = (1 - ρ) * (1 - s / N) / ds ∧
    0 ≤ (1 - ρ) * (1 - s / N) / ds ∧
    (1 - ρ) * (1 - s / N) / ds ≤ 1 / ds := by
  intro ds a2
  have hds : 0 < ds := by
    dsimp [ds]
    nlinarith
  have hratio : s / N ≤ 1 := (div_le_one hN).mpr hsN
  have hratio0 : 0 ≤ s / N := div_nonneg hs0 hN.le
  refine ⟨hds, ?_, ?_, ?_⟩
  · have hds' : 1 - ρ + ρ * s ≠ 0 := hds.ne'
    dsimp [ds, a2]
    field_simp [hds', hN.ne']
    ring
  · apply div_nonneg _ hds.le
    exact mul_nonneg (by linarith) (by linarith)
  · apply div_le_div_of_nonneg_right _ hds.le
    nlinarith

/-! ### Section 2. Exact rescaled barrier identity -/

/-- Exact rescaled column decomposition: for unit vectors `u, φ` with `c = ⟪u, φ⟫ ∈ [3/4, 1]`,
the tangent vector `h = c⁻¹ • u - φ` is orthogonal to `φ`, satisfies `‖h‖² = c⁻² - 1`,
and obeys the rational radial barrier bound `c⁻¹ - 1 ≥ (1/3) ‖h‖²` (in fact `≥ (3/7) ‖h‖²`). -/
theorem rescaled_column_barrier {u φ : E}
    (hu : ‖u‖ = 1) (hφ : ‖φ‖ = 1)
    (hc_lo : (3 : ℝ) / 4 ≤ ⟪u, φ⟫) (hc_hi : ⟪u, φ⟫ ≤ 1) :
    let c := ⟪u, φ⟫
    let h := c⁻¹ • u - φ
    ⟪h, φ⟫ = 0 ∧
    ‖h‖ ^ 2 = c⁻¹ ^ 2 - 1 ∧
    (3 : ℝ) / 7 * ‖h‖ ^ 2 ≤ c⁻¹ - 1 ∧
    (1 : ℝ) / 3 * ‖h‖ ^ 2 ≤ c⁻¹ - 1 := by
  intro c h
  have hc_pos : 0 < c := by linarith
  have hφ_sq : ⟪φ, φ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hφ]; norm_num
  have hu_sq : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have horth : ⟪h, φ⟫ = 0 := by
    dsimp [h]
    rw [inner_sub_left, inner_smul_left, hφ_sq]
    simp only [conj_trivial]
    change c⁻¹ * c - 1 = 0
    field_simp [hc_pos.ne']
    ring
  have hnorm : ‖h‖ ^ 2 = c⁻¹ ^ 2 - 1 := by
    dsimp [h]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
      hu, hφ, inner_smul_left]
    simp only [conj_trivial]
    change (c⁻¹ * 1) ^ 2 - 2 * (c⁻¹ * c) + 1 ^ 2 = c⁻¹ ^ 2 - 1
    field_simp [hc_pos.ne']
    ring
  have hinv_le : c⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ hc_pos (by norm_num)]
    linarith
  have hinv_ge : 1 ≤ c⁻¹ := (one_le_inv₀ hc_pos).mpr hc_hi
  have hfac : c⁻¹ ^ 2 - 1 = (c⁻¹ - 1) * (c⁻¹ + 1) := by ring
  have hbar37 : (3 : ℝ) / 7 * ‖h‖ ^ 2 ≤ c⁻¹ - 1 := by
    rw [hnorm, hfac]
    nlinarith
  refine ⟨horth, hnorm, hbar37, ?_⟩
  nlinarith [sq_nonneg ‖h‖]

/-- Exact rescaled objective identity: replacing `z_j` by `z̃_j = c_j z_j` and
`u_j = c_j (φ_j + h_j)` transforms the nonnegative lasso loss identically with zero
Taylor approximation, converting radial column shrinkage into the explicit barrier
`λ ∑ z̃_j (c_j⁻¹ - 1)`. -/
theorem exact_rescaled_objective_identity
    (φ u : ι → E) (x z : ι → ℝ) (y : E) (lam : ℝ)
    (hy : y = ∑ j, x j • φ j)
    (hc : ∀ j, ⟪u j, φ j⟫ ≠ 0) :
    let c := fun j => ⟪u j, φ j⟫
    let h := fun j => (c j)⁻¹ • u j - φ j
    let zt := fun j => c j * z j
    let Δ₁ := ∑ j, x j • h j + ∑ j, (zt j - x j) • φ j
    let Δ₂ := ∑ j, (zt j - x j) • h j
    (1 / 2 : ℝ) * ‖y - ∑ j, z j • u j‖ ^ 2 + lam * ∑ j, z j - lam * ∑ j, x j =
      (1 / 2 : ℝ) * ‖Δ₁ + Δ₂‖ ^ 2 + lam * ∑ j, (zt j - x j) +
      lam * ∑ j, zt j * ((c j)⁻¹ - 1) := by
  intro c h zt Δ₁ Δ₂
  have hvec : y - ∑ j, z j • u j = -(Δ₁ + Δ₂) := by
    have hterm : ∀ j, z j • u j = zt j • φ j + zt j • h j := by
      intro j
      dsimp [zt, h]
      rw [smul_sub, smul_smul]
      have hcz : c j * z j * (c j)⁻¹ = z j := by
        dsimp [c]
        have hcj := hc j
        field_simp [hcj]
      rw [hcz]
      abel
    have hsum_u : ∑ j, z j • u j = ∑ j, zt j • φ j + ∑ j, zt j • h j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hterm j
    have hsum_Δ : Δ₁ + Δ₂ = ∑ j, (zt j - x j) • φ j + ∑ j, zt j • h j := by
      dsimp [Δ₁, Δ₂]
      have hsplit : ∑ j, x j • h j + ∑ j, (zt j - x j) • h j = ∑ j, zt j • h j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul]
        ring_nf
      calc
        ∑ j, x j • h j + ∑ j, (zt j - x j) • φ j + ∑ j, (zt j - x j) • h j
            = ∑ j, (zt j - x j) • φ j + (∑ j, x j • h j + ∑ j, (zt j - x j) • h j) := by abel
        _ = ∑ j, (zt j - x j) • φ j + ∑ j, zt j • h j := by rw [hsplit]
    have hphi : ∑ j, x j • φ j - ∑ j, zt j • φ j = -(∑ j, (zt j - x j) • φ j) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_smul, ← neg_smul]
      congr 1; ring
    rw [hy, hsum_u, hsum_Δ]
    calc
      ∑ j, x j • φ j - (∑ j, zt j • φ j + ∑ j, zt j • h j)
          = (∑ j, x j • φ j - ∑ j, zt j • φ j) - ∑ j, zt j • h j := by abel
      _ = -(∑ j, (zt j - x j) • φ j) - ∑ j, zt j • h j := by rw [hphi]
      _ = -(∑ j, (zt j - x j) • φ j + ∑ j, zt j • h j) := by abel
  have hnorm_eq : ‖y - ∑ j, z j • u j‖ ^ 2 = ‖Δ₁ + Δ₂‖ ^ 2 := by
    rw [hvec, norm_neg]
  have hpen : ∑ j, z j - ∑ j, x j = ∑ j, (zt j - x j) + ∑ j, zt j * ((c j)⁻¹ - 1) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [zt, c]
    have hcj := hc j
    field_simp [hcj]
    ring
  rw [hnorm_eq]
  linear_combination lam * hpen

/-! ### Section 3. Exact one-atom gain and additive cross-block lower bound -/

/-- Exact one-column improvement identity: adding a unit atom `w` reduces the
residual cost by `(1/2) max(⟪w, r⟫ - λ, 0)²`, attained at `z* = max(⟪w, r⟫ - λ, 0)`. -/
theorem one_atom_gain_identity {r w : E} {lam : ℝ} (hw : ‖w‖ = 1) :
    let zstar := max (⟪w, r⟫ - lam) 0
    (∀ z : ℝ, 0 ≤ z →
      (1 / 2 : ℝ) * ‖r‖ ^ 2 - (1 / 2 : ℝ) * zstar ^ 2 ≤
        (1 / 2 : ℝ) * ‖r - z • w‖ ^ 2 + lam * z) ∧
    ((1 / 2 : ℝ) * ‖r - zstar • w‖ ^ 2 + lam * zstar =
      (1 / 2 : ℝ) * ‖r‖ ^ 2 - (1 / 2 : ℝ) * zstar ^ 2) := by
  intro zstar
  have hexpand : ∀ z : ℝ,
      (1 / 2 : ℝ) * ‖r - z • w‖ ^ 2 + lam * z =
        (1 / 2 : ℝ) * ‖r‖ ^ 2 + (1 / 2 : ℝ) * z ^ 2 - (⟪w, r⟫ - lam) * z := by
    intro z
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hw, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm]
    ring
  constructor
  · intro z hz
    rw [hexpand z]
    by_cases hpos : 0 ≤ ⟪w, r⟫ - lam
    · have hzs : zstar = ⟪w, r⟫ - lam := max_eq_left hpos
      rw [hzs]
      nlinarith [sq_nonneg (z - (⟪w, r⟫ - lam))]
    · have hzs : zstar = 0 := max_eq_right (le_of_not_ge hpos)
      rw [hzs]
      nlinarith [sq_nonneg z]
  · rw [hexpand zstar]
    by_cases hpos : 0 ≤ ⟪w, r⟫ - lam
    · have hzs : zstar = ⟪w, r⟫ - lam := max_eq_left hpos
      rw [hzs]; ring
    · have hzs : zstar = 0 := max_eq_right (le_of_not_ge hpos)
      rw [hzs]; ring

/-- Four-line exact cross-block lower bound: for any dictionary `u`, any KKT-optimal code `z₀`
for `y₁` with residual `r₀ = y₁ - ∑ z₀_j u_j`, and any perturbation `y₂` and code `z ≥ 0`,
the lasso loss at `y₁ + y₂` is bounded below by the loss at `y₁` plus `⟪r₀, y₂⟫`. -/
theorem additive_cross_block_lower_bound
    (u : ι → E) (z₀ z : ι → ℝ) (y₁ y₂ : E) (lam : ℝ)
    (hz : ∀ j, 0 ≤ z j)
    (hkkt_le : ∀ j, ⟪u j, y₁ - ∑ i, z₀ i • u i⟫ ≤ lam)
    (hkkt_eq : ∀ j, z₀ j * (lam - ⟪u j, y₁ - ∑ i, z₀ i • u i⟫) = 0) :
    let r₀ := y₁ - ∑ i, z₀ i • u i
    ((1 / 2 : ℝ) * ‖y₁ + y₂ - ∑ j, z j • u j‖ ^ 2 + lam * ∑ j, z j) -
      ((1 / 2 : ℝ) * ‖r₀‖ ^ 2 + lam * ∑ j, z₀ j) ≥ ⟪r₀, y₂⟫ := by
  intro r₀
  set d : E := y₂ - ∑ j, (z j - z₀ j) • u j
  have hdecomp : y₁ + y₂ - ∑ j, z j • u j = r₀ + d := by
    have hdiff : ∑ j, z j • u j - ∑ j, z₀ j • u j = ∑ j, (z j - z₀ j) • u j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (sub_smul (z j) (z₀ j) (u j)).symm
    dsimp [r₀, d]
    calc
      y₁ + y₂ - ∑ j, z j • u j
          = (y₁ - ∑ j, z₀ j • u j) + (y₂ - (∑ j, z j • u j - ∑ j, z₀ j • u j)) := by abel
      _ = (y₁ - ∑ j, z₀ j • u j) + (y₂ - ∑ j, (z j - z₀ j) • u j) := by rw [hdiff]
  have hsq : ‖r₀ + d‖ ^ 2 = ‖r₀‖ ^ 2 + 2 * ⟪r₀, d⟫ + ‖d‖ ^ 2 := norm_add_sq_real r₀ d
  have hinner : ⟪r₀, d⟫ = ⟪r₀, y₂⟫ - ∑ j, (z j - z₀ j) * ⟪u j, r₀⟫ := by
    dsimp [d]
    rw [inner_sub_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_comm]
  have hpen : lam * ∑ j, z j - lam * ∑ j, z₀ j - ∑ j, (z j - z₀ j) * ⟪u j, r₀⟫ =
      ∑ j, z j * (lam - ⟪u j, r₀⟫) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := hkkt_eq j
    dsimp [r₀] at *
    linarith
  have hsum_nonneg : 0 ≤ ∑ j, z j * (lam - ⟪u j, r₀⟫) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hz j) (sub_nonneg.mpr (hkkt_le j))
  have hd_nonneg : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  rw [hdecomp, hsq, hinner]
  linarith

/-! ### Section 4. CLT-free tilt bound, single-event core margin, and scaling regimes -/

/-- Exact quadratic minimization for the common-tilt tangent functional. -/
theorem common_tilt_minimum (E₁ E₂ E₃ b : ℝ) (hE₂ : 0 < E₂) :
    let bstar := E₃ / E₂
    (- (1 / 2 : ℝ) * E₁ + (1 / 2 : ℝ) * bstar ^ 2 * E₂ - bstar * E₃) ≤
      (- (1 / 2 : ℝ) * E₁ + (1 / 2 : ℝ) * b ^ 2 * E₂ - b * E₃) := by
  intro bstar
  have hident :
      (- (1 / 2 : ℝ) * E₁ + (1 / 2 : ℝ) * b ^ 2 * E₂ - b * E₃) -
        (- (1 / 2 : ℝ) * E₁ + (1 / 2 : ℝ) * bstar ^ 2 * E₂ - bstar * E₃) =
      (1 / 2 : ℝ) * E₂ * (b - bstar) ^ 2 := by
    dsimp [bstar]
    field_simp [hE₂.ne']
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * E₂ * (b - bstar) ^ 2 := by positivity
  linarith

/-- Explicit tilt ratio bound at `K = 1/5` and single-event residual margin `Z_K ≥ 9/5`,
yielding `(1/2) (Z_K - 1/10 - 1)² ≥ 1/5` without any central limit theorem. -/
theorem clt_free_tilt_and_single_event_margin
    (num den a ρ s₀ T H : ℝ)
    (hnum_lo : 0 ≤ num) (hnum_hi : num ≤ (3 : ℝ) / 50)
    (hden : (33 : ℝ) / 100 ≤ den)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 144)
    (ha : Real.sqrt ρ ≤ a)
    (hs_lo : 6 / Real.sqrt ρ ≤ s₀) (hs_hi : s₀ ≤ 7 / Real.sqrt ρ)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * s₀)
    (hH : H ≤ 1 / (1 - ρ + ρ * s₀)) :
    let bK := a * (num / den)
    let ds₀ := 1 - ρ + ρ * s₀
    let ZK := a * s₀ / ds₀ - bK * T * H
    0 ≤ bK ∧ bK ≤ (1 / 5 : ℝ) * a ∧
    1 < ds₀ ∧ ds₀ ≤ 2 ∧
    (9 : ℝ) / 5 ≤ ZK ∧
    (1 : ℝ) / 5 ≤ (1 / 2 : ℝ) * (ZK - 1 / 10 - 1) ^ 2 := by
  intro bK ds₀ ZK
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have ha_pos : 0 < a := lt_of_lt_of_le hsqrt_pos ha
  have hsqrt_le : Real.sqrt ρ ≤ 1 / 12 := by
    have h1 : (1 / 12 : ℝ) = Real.sqrt (1 / 144) := by
      rw [show (1 / 144 : ℝ) = (1 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1]
    exact Real.sqrt_le_sqrt hρ1
  have hratio_lo : 0 ≤ num / den := div_nonneg hnum_lo (by linarith)
  have hratio_hi : num / den ≤ 1 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbK_lo : 0 ≤ bK := mul_nonneg ha_pos.le hratio_lo
  have hbK_hi : bK ≤ (1 / 5 : ℝ) * a := by
    dsimp [bK]; nlinarith
  have hs_pos : 0 < s₀ := lt_of_lt_of_le (div_pos (by norm_num) hsqrt_pos) hs_lo
  have hρs_hi : ρ * s₀ ≤ 7 * Real.sqrt ρ := by
    have h1 : ρ * s₀ ≤ ρ * (7 / Real.sqrt ρ) := mul_le_mul_of_nonneg_left hs_hi hρ0.le
    have h2 : ρ * (7 / Real.sqrt ρ) = 7 * Real.sqrt ρ := by
      have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ0.le
      field_simp [hsqrt_pos.ne']
      linarith
    linarith
  have hρs_lo : 6 * Real.sqrt ρ ≤ ρ * s₀ := by
    have h1 : ρ * (6 / Real.sqrt ρ) ≤ ρ * s₀ := mul_le_mul_of_nonneg_left hs_lo hρ0.le
    have h2 : ρ * (6 / Real.sqrt ρ) = 6 * Real.sqrt ρ := by
      have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ0.le
      field_simp [hsqrt_pos.ne']
      linarith
    linarith
  have hds_lo : 1 < ds₀ := by
    dsimp [ds₀]
    have : ρ < 6 * Real.sqrt ρ := by nlinarith [Real.mul_self_sqrt hρ0.le]
    linarith
  have hds_hi : ds₀ ≤ 2 := by
    dsimp [ds₀]; nlinarith
  have has_lo : 6 ≤ a * s₀ := by
    have h1 : Real.sqrt ρ * (6 / Real.sqrt ρ) ≤ a * s₀ := by
      exact mul_le_mul ha hs_lo (div_nonneg (by norm_num) hsqrt_pos.le) ha_pos.le
    have h2 : Real.sqrt ρ * (6 / Real.sqrt ρ) = 6 := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hZK_lo : (9 : ℝ) / 5 ≤ ZK := by
    dsimp [ZK]
    have hbTH : bK * T * H ≤ (2 / 5 : ℝ) * (a * s₀ / ds₀) := by
      have h1 : bK * T ≤ (2 / 5 : ℝ) * (a * s₀) := by
        have hbt : bK * T ≤ ((1 / 5 : ℝ) * a) * (2 * s₀) :=
          mul_le_mul hbK_hi hT hT0 (by positivity)
        linarith
      have h2 : bK * T * H ≤ bK * T * (1 / ds₀) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hbK_lo hT0)
      have h3 : bK * T * (1 / ds₀) ≤ ((2 / 5 : ℝ) * (a * s₀)) * (1 / ds₀) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith [show ((2 / 5 : ℝ) * (a * s₀)) * (1 / ds₀) = (2 / 5 : ℝ) * (a * s₀ / ds₀) by ring]
    have hfrac : 3 ≤ a * s₀ / ds₀ := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith
  refine ⟨hbK_lo, hbK_hi, hds_lo, hds_hi, hZK_lo, ?_⟩
  nlinarith

/-- Exponent feasibility for Theorem 2(b): for every `θ ∈ (12/13, 1)`, the open interval
`(10(1 - θ), 3θ - 2)` is nonempty and lies inside `(1 - θ, 1)`, so setting `p = m^{-θ}` and
`λ = m^{-β}` simultaneously achieves `λ < μ`, vanishing nonlinear error `λ^{1/4} K^{5/2} → 0`,
and core gain dominating auxiliary cost `p λ r ≪ λ²`. -/
theorem polynomial_rate_exponent_window (θ : ℝ) (hθ_lo : (12 : ℝ) / 13 < θ) (hθ_hi : θ < 1) :
    let β := (10 * (1 - θ) + (3 * θ - 2)) / 2
    1 - θ < β ∧ 10 * (1 - θ) < β ∧ β < 3 * θ - 2 ∧ β < θ := by
  intro β
  dsimp [β]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-! ### Section 5. Exact Bregman-dual identity and polyhedral dual residual bound -/

/-- Exact Bregman-dual perturbation identity: for any two dictionaries `φ, u`, any datum `y`,
any KKT-optimal code `zh` for `(y, φ)` with residual `rφ = y - ∑ zh_j φ_j`, and any `z ≥ 0`,
the exact loss difference decomposes into a squared norm, a nonnegative dual-slack sum,
and the single linear perturbation term `-⟪rφ, ∑ z_j (u_j - φ_j)⟫`. -/
theorem exact_bregman_dual_identity
    (φ u : ι → E) (zh z : ι → ℝ) (y : E) (lam : ℝ)
    (hkkt_eq : ∀ j, zh j * (lam - ⟪φ j, y - ∑ i, zh i • φ i⟫) = 0) :
    let rφ := y - ∑ i, zh i • φ i
    let Δ := fun j => u j - φ j
    ((1 / 2 : ℝ) * ‖y - ∑ j, z j • u j‖ ^ 2 + lam * ∑ j, z j) -
      ((1 / 2 : ℝ) * ‖rφ‖ ^ 2 + lam * ∑ j, zh j) =
      (1 / 2 : ℝ) * ‖∑ j, (z j - zh j) • φ j + ∑ j, z j • Δ j‖ ^ 2 +
      ∑ j, (lam - ⟪φ j, rφ⟫) * z j -
      ⟪rφ, ∑ j, z j • Δ j⟫ := by
  intro rφ Δ
  set w : E := ∑ j, (z j - zh j) • φ j + ∑ j, z j • Δ j
  have hdecomp : y - ∑ j, z j • u j = rφ - w := by
    have hsplit : ∑ j, z j • u j - ∑ j, zh j • φ j = w := by
      dsimp [w, Δ]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_smul, smul_sub]
      abel
    dsimp [rφ]
    calc
      y - ∑ j, z j • u j
          = (y - ∑ j, zh j • φ j) - (∑ j, z j • u j - ∑ j, zh j • φ j) := by abel
      _ = (y - ∑ j, zh j • φ j) - w := by rw [hsplit]
  have hsq : ‖rφ - w‖ ^ 2 = ‖rφ‖ ^ 2 - 2 * ⟪rφ, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real rφ w
  have hinner : ⟪rφ, w⟫ = ∑ j, (z j - zh j) * ⟪φ j, rφ⟫ + ⟪rφ, ∑ j, z j • Δ j⟫ := by
    dsimp [w]
    rw [inner_add_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, real_inner_comm]
  have hpen : lam * ∑ j, z j - lam * ∑ j, zh j - ∑ j, (z j - zh j) * ⟪φ j, rφ⟫ =
      ∑ j, (lam - ⟪φ j, rφ⟫) * z j := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := hkkt_eq j
    dsimp [rφ] at *
    linarith
  rw [hdecomp, hsq, hinner]
  linarith

/-- Polyhedral dual residual bound: if `r_lam` minimizes `(lam/2) ‖r‖² - ⟪y, r⟫` over the
dual feasible set and `r₀` maximizes `⟪y, r⟫` over the same set, then `‖r_lam‖ ≤ ‖r₀‖`
(hence the unscaled lasso residual satisfies `‖r_Φ(y)‖ ≤ lam * ‖r₀‖` uniformly in `lam > 0`). -/
theorem polyhedral_dual_residual_bound {y r_lam r₀ : E} {lam : ℝ}
    (hlam : 0 < lam)
    (hmin : (lam / 2) * ‖r_lam‖ ^ 2 - ⟪y, r_lam⟫ ≤ (lam / 2) * ‖r₀‖ ^ 2 - ⟪y, r₀⟫)
    (hmax : ⟪y, r_lam⟫ ≤ ⟪y, r₀⟫) :
    ‖r_lam‖ ≤ ‖r₀‖ := by
  have hsq : ‖r_lam‖ ^ 2 ≤ ‖r₀‖ ^ 2 := by
    have h1 : (lam / 2) * ‖r_lam‖ ^ 2 ≤ (lam / 2) * ‖r₀‖ ^ 2 := by linarith
    have hpos : 0 < lam / 2 := by linarith
    nlinarith
  nlinarith [norm_nonneg r_lam, norm_nonneg r₀]

/-! ### Section 6. Positive global recovery: radial bound, sphere separation, and two-branch singleton bound -/

/-- Universal radial lower bound: for unit columns `u_j` and nonnegative `z`,
`(1/2) ‖y - ∑ z_j u_j‖² + λ ∑ z_j ≥ λ ‖y‖ - (1/2) λ²`. -/
theorem universal_radial_lower_bound
    (u : ι → E) (z : ι → ℝ) (y : E) (lam : ℝ)
    (hlam : 0 ≤ lam) (hu : ∀ j, ‖u j‖ = 1) (hz : ∀ j, 0 ≤ z j) :
    lam * ‖y‖ - (1 / 2 : ℝ) * lam ^ 2 ≤
      (1 / 2 : ℝ) * ‖y - ∑ j, z j • u j‖ ^ 2 + lam * ∑ j, z j := by
  set t := ∑ j, z j
  have hnorm_sum : ‖∑ j, z j • u j‖ ≤ t := by
    calc
      ‖∑ j, z j • u j‖ ≤ ∑ j, ‖z j • u j‖ := norm_sum_le _ _
      _ = ∑ j, z j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hz j), hu j, mul_one]
  have htri : ‖y‖ - t ≤ ‖y - ∑ j, z j • u j‖ := by
    have h1 : ‖y‖ - ‖∑ j, z j • u j‖ ≤ ‖y - ∑ j, z j • u j‖ :=
      sub_le_iff_le_add.mpr (by simpa [sub_add_cancel] using norm_add_le (y - ∑ j, z j • u j) (∑ j, z j • u j))
    linarith
  by_cases h : 0 ≤ ‖y‖ - t
  · have hsq : (‖y‖ - t) ^ 2 ≤ ‖y - ∑ j, z j • u j‖ ^ 2 := by
      nlinarith [norm_nonneg (y - ∑ j, z j • u j)]
    nlinarith [sq_nonneg ((‖y‖ - t) - lam)]
  · nlinarith [sq_nonneg lam, sq_nonneg ‖y - ∑ j, z j • u j‖]

/-- Directional radial excess bound on a singleton datum `y = X v`: if every atom of `u` has
inner product at most `1 - ε` with the unit vector `v` (`0 ≤ ε ≤ 1/2`), then for `X ∈ [1, 2]`
and `λ ∈ (0, 1/4]`, the excess over the radial bound is at least `(1/2) λ ε`. -/
theorem singleton_radial_excess
    (u : ι → E) (z : ι → ℝ) (v : E) (X lam eps : ℝ)
    (hv : ‖v‖ = 1) (hz : ∀ j, 0 ≤ z j)
    (hX : 1 ≤ X) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / 2)
    (halign : ∀ j, ⟪u j, v⟫ ≤ 1 - eps) :
    (1 / 2 : ℝ) * lam * eps ≤
      ((1 / 2 : ℝ) * ‖X • v - ∑ j, z j • u j‖ ^ 2 + lam * ∑ j, z j) -
      (lam * X - (1 / 2 : ℝ) * lam ^ 2) := by
  set t := ∑ j, z j
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun j _ => hz j
  set α := ⟪∑ j, z j • u j, v⟫
  have hα : α ≤ (1 - eps) * t := by
    dsimp [α, t]
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [real_inner_smul_left]
    have := halign j
    nlinarith [hz j]
  have hproj : (X - α) ^ 2 ≤ ‖X • v - ∑ j, z j • u j‖ ^ 2 := by
    have hinner : ⟪X • v - ∑ j, z j • u j, v⟫ = X - α := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have hcs : |X - α| ≤ ‖X • v - ∑ j, z j • u j‖ := by
      rw [← hinner]
      simpa [hv] using abs_real_inner_le_norm (X • v - ∑ j, z j • u j) v
    have habs : (X - α) ^ 2 = |X - α| ^ 2 := (sq_abs _).symm
    rw [habs]
    nlinarith [abs_nonneg (X - α), norm_nonneg (X • v - ∑ j, z j • u j)]
  have h1meps : 1 / 2 ≤ 1 - eps := by linarith
  have h1meps_pos : 0 < 1 - eps := by linarith
  have hquad : (1 / 2 : ℝ) * (X - α) ^ 2 + lam * t - (lam * X - (1 / 2 : ℝ) * lam ^ 2) ≥
      (1 / 2 : ℝ) * lam * eps := by
    have hstep1 : lam / (1 - eps) * α ≤ lam * t := by
      have : lam * α ≤ lam * ((1 - eps) * t) := mul_le_mul_of_nonneg_left hα hlam0
      rw [div_mul_eq_mul_div, div_le_iff₀ h1meps_pos]
      linarith
    have hcomp :
        (1 / 2 : ℝ) * (X - α) ^ 2 + lam / (1 - eps) * α =
        (1 / 2 : ℝ) * ((X - α) - lam / (1 - eps)) ^ 2 +
          lam / (1 - eps) * X - (1 / 2 : ℝ) * (lam / (1 - eps)) ^ 2 := by
      ring
    have hdiff :
        lam / (1 - eps) * X - (1 / 2 : ℝ) * (lam / (1 - eps)) ^ 2 -
          (lam * X - (1 / 2 : ℝ) * lam ^ 2) =
        lam * eps / (1 - eps) * (X - lam * (2 - eps) / (2 * (1 - eps))) := by
      field_simp [h1meps_pos.ne']
      ring
    have hterm_ge : 1 / 2 ≤ X - lam * (2 - eps) / (2 * (1 - eps)) := by
      have hnum : lam * (2 - eps) ≤ 1 / 2 * (2 * (1 - eps)) := by nlinarith
      have hdiv : lam * (2 - eps) / (2 * (1 - eps)) ≤ 1 / 2 :=
        (div_le_iff₀ (by linarith)).mpr hnum
      linarith
    have hpref : lam * eps ≤ lam * eps / (1 - eps) := by
      rw [le_div_iff₀ h1meps_pos]
      nlinarith [mul_nonneg hlam0 heps0]
    have hmul : (1 / 2 : ℝ) * (lam * eps) ≤
        lam * eps / (1 - eps) * (X - lam * (2 - eps) / (2 * (1 - eps))) := by
      have hnonneg : 0 ≤ lam * eps := mul_nonneg hlam0 heps0
      nlinarith
    nlinarith [sq_nonneg ((X - α) - lam / (1 - eps))]
  linarith

/-- Sphere separation lemma: if two unit vectors `v₁, v₂` have `⟪v₁, v₂⟫ ≤ μ`, then no unit
vector `u` can satisfy `(1 - ⟪u, v₁⟫) + (1 - ⟪u, v₂⟫) < (1 - μ) / 2`. Consequently,
whenever the sum of alignment gaps is `< (1 - μ) / 2`, the nearest-atom map is injective
(hence a bijection on `[m]`). -/
theorem sphere_separation_bijection {u v₁ v₂ : E} {μ : ℝ}
    (hu : ‖u‖ = 1) (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hcoh : ⟪v₁, v₂⟫ ≤ μ) :
    (1 - μ) / 2 ≤ (1 - ⟪u, v₁⟫) + (1 - ⟪u, v₂⟫) := by
  have hv12 : 2 * (1 - μ) ≤ ‖v₁ - v₂‖ ^ 2 := by
    rw [norm_sub_sq_real, hv₁, hv₂]
    linarith
  have hu1 : ‖v₁ - u‖ ^ 2 = 2 * (1 - ⟪u, v₁⟫) := by
    rw [norm_sub_sq_real, hv₁, hu, real_inner_comm]
    ring
  have hu2 : ‖u - v₂‖ ^ 2 = 2 * (1 - ⟪u, v₂⟫) := by
    rw [norm_sub_sq_real, hu, hv₂]
    ring
  have htri : ‖v₁ - v₂‖ ≤ ‖v₁ - u‖ + ‖u - v₂‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (v₁ - u) (u - v₂)
  have hsq : ‖v₁ - v₂‖ ^ 2 ≤ 2 * (‖v₁ - u‖ ^ 2 + ‖u - v₂‖ ^ 2) := by
    have h1 : ‖v₁ - v₂‖ ^ 2 ≤ (‖v₁ - u‖ + ‖u - v₂‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖v₁ - u‖ - ‖u - v₂‖)]
  linarith

/-- Two-branch singleton lower bound for the Bregman-dual bootstrap (Theorem 3(b)):
for any `t₁, t₂ ≥ 0`, `X ≥ 1`, `λ ∈ (0, 1/4]`, `s = sin θ ∈ [0, 1/4]`, `c = cos θ ∈ [0, 1]`,
with `s² + c² = 1`, the orthogonal-decomposition singleton penalty is at least
`(1/32) min(λ s, s²)`. -/
theorem two_branch_singleton_bound (t₁ t₂ X lam s c : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hX : 1 ≤ X) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (_hunit : s ^ 2 + c ^ 2 = 1) :
    (1 / 32 : ℝ) * min (lam * s) (s ^ 2) ≤
      (1 / 2 : ℝ) * (max (X - t₁ * c - (3 / 8 : ℝ) * t₂) 0) ^ 2 +
      (1 / 2 : ℝ) * (max (t₁ * s - t₂) 0) ^ 2 +
      lam * (t₁ + t₂) - (lam * X - (1 / 2 : ℝ) * lam ^ 2) := by
  set u := t₁ * c + (3 / 8 : ℝ) * t₂
  have hXu_eq : X - t₁ * c - (3 / 8 : ℝ) * t₂ = X - u := by dsimp [u]; ring
  rw [hXu_eq]
  have hu_le : u ≤ t₁ + t₂ := by
    dsimp [u]; nlinarith
  have hbase : lam * X - (1 / 2 : ℝ) * lam ^ 2 ≤
      (1 / 2 : ℝ) * (max (X - u) 0) ^ 2 + lam * u := by
    by_cases hXu : 0 ≤ X - u
    · rw [max_eq_left hXu]
      nlinarith [sq_nonneg ((X - u) - lam)]
    · rw [max_eq_right (le_of_not_ge hXu)]
      nlinarith [sq_nonneg lam]
  have hbase_extra : (5 / 8 : ℝ) * lam * t₂ ≤
      (1 / 2 : ℝ) * (max (X - u) 0) ^ 2 + lam * (t₁ + t₂) - (lam * X - (1 / 2 : ℝ) * lam ^ 2) := by
    have hdiff : u + (5 / 8 : ℝ) * t₂ ≤ t₁ + t₂ := by
      dsimp [u]; nlinarith
    have hmul : lam * u + (5 / 8 : ℝ) * lam * t₂ ≤ lam * (t₁ + t₂) := by nlinarith
    linarith
  have hmax2_nonneg : 0 ≤ (1 / 2 : ℝ) * (max (t₁ * s - t₂) 0) ^ 2 := by positivity
  have hmin_le_ls : min (lam * s) (s ^ 2) ≤ lam * s := min_le_left _ _
  have hmin_le_s2 : min (lam * s) (s ^ 2) ≤ s ^ 2 := min_le_right _ _
  have hls0 : 0 ≤ lam * s := mul_nonneg hlam0 hs0
  by_cases ht1_big : (1 / 2 : ℝ) ≤ t₁
  · by_cases ht2_big : (1 / 2 : ℝ) * t₁ * s ≤ t₂
    · have hts : (1 / 4 : ℝ) * s ≤ t₂ := by nlinarith only [ht1_big, ht2_big, hs0]
      have h1 : (5 / 32 : ℝ) * lam * s ≤ (5 / 8 : ℝ) * lam * t₂ := by
        nlinarith only [hts, hlam0]
      linarith only [h1, hbase_extra, hmax2_nonneg, hmin_le_ls, hls0]
    · have hlt : t₂ < (1 / 2 : ℝ) * t₁ * s := lt_of_not_ge ht2_big
      have hgap : (1 / 4 : ℝ) * s ≤ t₁ * s - t₂ := by nlinarith only [ht1_big, hlt, hs0]
      have hgap0 : 0 ≤ t₁ * s - t₂ := by nlinarith only [hgap, hs0]
      have hmax2 : (1 / 32 : ℝ) * s ^ 2 ≤ (1 / 2 : ℝ) * (max (t₁ * s - t₂) 0) ^ 2 := by
        rw [max_eq_left hgap0]
        nlinarith only [hgap, hs0]
      have hbase2 : 0 ≤ (1 / 2 : ℝ) * (max (X - u) 0) ^ 2 + lam * (t₁ + t₂) -
          (lam * X - (1 / 2 : ℝ) * lam ^ 2) := by
        nlinarith only [hbase_extra, hlam0, ht₂]
      linarith only [hmax2, hbase2, hmin_le_s2]
  · by_cases ht2_half : (1 / 2 : ℝ) ≤ t₂
    · have h1 : (1 / 32 : ℝ) * (lam * s) ≤ (5 / 8 : ℝ) * lam * t₂ := by
        nlinarith only [ht2_half, hlam0, hs0, hs1]
      linarith only [h1, hbase_extra, hmax2_nonneg, hmin_le_ls]
    · have ht1_lt : t₁ < 1 / 2 := lt_of_not_ge ht1_big
      have ht2_lt : t₂ < 1 / 2 := lt_of_not_ge ht2_half
      have hu_hi : u ≤ 11 / 16 := by
        dsimp [u]; nlinarith only [ht1_lt, ht2_lt, ht₁, hc0, hc1]
      have hXu_lo : (5 / 16 : ℝ) ≤ X - u := by linarith only [hX, hu_hi]
      have hgap1 : (1 / 16 : ℝ) ≤ X - u - lam := by linarith only [hXu_lo, hlam1]
      have hmax1 : (1 / 2 : ℝ) * (X - u - lam) ^ 2 ≤
          (1 / 2 : ℝ) * (max (X - u) 0) ^ 2 + lam * u - (lam * X - (1 / 2 : ℝ) * lam ^ 2) := by
        rw [max_eq_left (by linarith only [hXu_lo])]
        ring_nf; linarith
      have hgap_sq : (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (X - u - lam) ^ 2 := by
        nlinarith only [hgap1]
      have htiny : (1 / 32 : ℝ) * s ^ 2 ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ 2 := by
        nlinarith only [hs0, hs1]
      have hlam_diff : lam * u ≤ lam * (t₁ + t₂) := mul_le_mul_of_nonneg_left hu_le hlam0
      linarith only [hmax1, hgap_sq, htiny, hlam_diff, hmax2_nonneg, hmin_le_s2]

#print axioms gram_coercivity_and_margin
#print axioms core_sum_weight
#print axioms rescaled_column_barrier
#print axioms exact_rescaled_objective_identity
#print axioms one_atom_gain_identity
#print axioms additive_cross_block_lower_bound
#print axioms common_tilt_minimum
#print axioms clt_free_tilt_and_single_event_margin
#print axioms polynomial_rate_exponent_window
#print axioms exact_bregman_dual_identity
#print axioms polyhedral_dual_residual_bound
#print axioms universal_radial_lower_bound
#print axioms singleton_radial_excess
#print axioms sphere_separation_bijection
#print axioms two_branch_singleton_bound

end
end MAIS_O36

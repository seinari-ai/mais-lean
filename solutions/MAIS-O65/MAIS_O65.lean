import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# MAIS-O65: Learning Coefficients of Modular Addition under Cross-Entropy

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Lean 4.33.0 checks the algebra and arithmetic used in these results.
The analytic and geometric arguments are in the note:

1. **Exact centered-logit Fourier-block annihilation**: the 4 left-nullspace functionals
   of `(M_cos, M_sin)` yield a `4×4` integer matrix `D_u0` of determinant `-2 ≠ 0`
   (explicit integer inverse over denominator `2`), proving `δu₀'(±k) = δu₀''(±k) = 0`
   for every non-resonant frequency `k` uniformly for all odd `p ≥ 5`.
2. **Arithmetic of the centered Jacobian rank and learning coefficient formulas** at the scaled
   Fourier point `w^{F,β}_{2p-1}` for all odd `p ≥ 3`:
   - `p = 3` (all `H ≥ 5`): `λ = 9`, `m = 1` (submersion onto `ℝ^{18}`)
   - `p ≥ 5, 3 ∤ p` (`H = 2p - 1`): `λ = 3(p - 1)^2`, `m = 1`
   - `p ≥ 9, 3 ∣ p` (`H = 2p - 1`): `λ = 3(p - 1)^2 - 1`, `m = 1`
3. **Cubic rescaling, radius arithmetic and abstract stabilization**:
   - The cubic rescaling `T_β(u, V) = (β^(1/3) • u, β^(1/3) • V)` satisfies
     `f_{T_β w}(a, b) = β • f_w(a, b)` exactly, giving a bijection `W₀^1 ↔ W₀^β`.
   - Under the radius schedule `R_β = (1 + β) R_p`, the pulled-back radius is
     `R̃(β) = (β^(2/3) + β^(-1/3)) R_p → +∞` as `β → ∞`.
   - **Abstract finite-image stabilization theorem**: any function `L : X → α` with finite
     image on a nonempty set `S ⊆ X` has ball-restricted minimum `min_{x ∈ S, ‖x‖ ≤ R̃(β)} L(x)`
     eventually constant and equal to the global minimum `min_{x ∈ S} L(x)` for all `β ≥ β₀`.
-/

namespace MAIS_O65

open Matrix Filter Topology Real

/-! ## Part 1: Exact `4×4` Annihilation of `δu₀` on Every Non-Resonant Frequency -/

/-- The `4×4` system induced by `Lnull_cos[0..1]` and `Lnull_sin[0..1]` on
    `(c_k(a), s_k(a), c_k(b), s_k(b))` for any non-resonant frequency `k`. -/
def D_u0 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ -1,  0,  1,  0;
       0,  1,  0,  1;
       0, -1,  1,  0;
      -1,  0,  0,  1 ]

def D_u0_inv2 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ -1,  1,  1, -1;
       1,  1, -1, -1;
       1,  1,  1, -1;
      -1,  1,  1,  1 ]

theorem D_u0_invertible : D_u0_inv2 * D_u0 = (2 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

/-- Any real vector `(ca, sa, cb, sb)` annihilated by `D_u0` is identically zero. -/
theorem delta_u0_mode_zero (ca sa cb sb : ℝ)
    (h1 : -ca + cb = 0) (h2 : sa + sb = 0)
    (h3 : -sa + cb = 0) (h4 : -ca + sb = 0) :
    ca = 0 ∧ sa = 0 ∧ cb = 0 ∧ sb = 0 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## Part 2: Exact Centered Rank and Learning Coefficient Formulas -/

def rank_ce_wF (p : ℕ) : ℕ :=
  if p = 3 then 18
  else if 3 ∣ p then 6 * p ^ 2 - 12 * p + 4
  else 6 * p ^ 2 - 12 * p + 6

def nullity_ce_wF (p : ℕ) : ℕ :=
  if p = 3 then 27
  else if 3 ∣ p then 9 * p - 4
  else 9 * p - 6

theorem rank_ce_add_nullity (p : ℕ) (hp : 3 ≤ p) :
    rank_ce_wF p + nullity_ce_wF p = 3 * p * (2 * p - 1) := by
  unfold rank_ce_wF nullity_ce_wF
  have h12 : 12 * p ≤ 6 * p ^ 2 := by nlinarith
  have h1 : 1 ≤ 2 * p := by omega
  have h6 : 6 ≤ 9 * p := by omega
  have h4 : 4 ≤ 9 * p := by omega
  split_ifs with h3
  · subst h3; decide
  · zify [h12, h1, h4]; ring
  · zify [h12, h1, h6]; ring

theorem lambda_ce_nonres (p : ℕ) (hp : 5 ≤ p) (h3 : ¬ 3 ∣ p) :
    (rank_ce_wF p : ℚ) / 2 = 3 * ((p : ℚ) - 1) ^ 2 := by
  unfold rank_ce_wF
  have hp3 : p ≠ 3 := by omega
  rw [if_neg hp3, if_neg h3]
  have h12 : 12 * p ≤ 6 * p ^ 2 := by nlinarith
  push_cast [Nat.cast_sub h12]
  ring

theorem lambda_ce_res (p : ℕ) (hp : 9 ≤ p) (h3 : 3 ∣ p) :
    (rank_ce_wF p : ℚ) / 2 = 3 * ((p : ℚ) - 1) ^ 2 - 1 := by
  unfold rank_ce_wF
  have hp3 : p ≠ 3 := by omega
  rw [if_neg hp3, if_pos h3]
  have h12 : 12 * p ≤ 6 * p ^ 2 := by nlinarith
  push_cast [Nat.cast_sub h12]
  ring

theorem p3_ce_submersive : rank_ce_wF 3 = 3 ^ 2 * (3 - 1) := by decide

/-- At `p = 5`, adding one generic tiny unit `(u₁₀, 0)` raises the centered rank from `96` to `100 = 5²·4`,
    beating the dead-unit bound `48 + 9/4 = 50.25`. -/
theorem p5_ce_one_unit_ceiling :
    rank_ce_wF 5 + (5 - 1) = 5 ^ 2 * (5 - 1) ∧
    (5 ^ 2 * (5 - 1) : ℚ) / 2 < (rank_ce_wF 5 : ℚ) / 2 + (2 * 5 - 1 : ℚ) / 4 := by
  constructor
  · decide
  · unfold rank_ce_wF; norm_num

/-! ## Part 3: Cubic Homogeneity, Ball Exhaustion, and `β → ∞` Stabilization -/

/-- The quadratic modular-addition network map `f_w(a, b, c) = ∑_j V_{c,j} (u'_j(a) + u''_j(b))^2`. -/
def evalNet {p H : ℕ} (u₁ u₂ : Fin H → Fin p → ℝ) (V : Fin p → Fin H → ℝ)
    (a b c : Fin p) : ℝ :=
  ∑ j : Fin H, V c j * (u₁ j a + u₂ j b) ^ 2

/-- Cubic rescaling `T_β(u₁, u₂, V) = (β^(1/3) u₁, β^(1/3) u₂, β^(1/3) V)` scales `f_w` by `β`. -/
theorem evalNet_cubic_scale {p H : ℕ} (u₁ u₂ : Fin H → Fin p → ℝ) (V : Fin p → Fin H → ℝ)
    (β : ℝ) (hβ : 0 < β) (a b c : Fin p) :
    evalNet (fun j x => β ^ ((1 : ℝ) / 3) * u₁ j x)
            (fun j y => β ^ ((1 : ℝ) / 3) * u₂ j y)
            (fun z j => β ^ ((1 : ℝ) / 3) * V z j) a b c =
      β * evalNet u₁ u₂ V a b c := by
  unfold evalNet
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcube : (β ^ ((1 : ℝ) / 3)) ^ 3 = β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  calc
    β ^ ((1 : ℝ) / 3) * V c j * (β ^ ((1 : ℝ) / 3) * u₁ j a + β ^ ((1 : ℝ) / 3) * u₂ j b) ^ 2
        = (β ^ ((1 : ℝ) / 3)) ^ 3 * (V c j * (u₁ j a + u₂ j b) ^ 2) := by ring
    _ = β * (V c j * (u₁ j a + u₂ j b) ^ 2) := by rw [hcube]

/-- Under `T_β`, the ball `‖T_β w‖ ≤ (1 + β) R_p` pulls back to `‖w‖ ≤ (β^(2/3) + β^(-1/3)) R_p`. -/
theorem pullback_radius_iff {R_p nw β : ℝ} (hβ : 0 < β) :
    β ^ ((1 : ℝ) / 3) * nw ≤ (1 + β) * R_p ↔
      nw ≤ (β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p := by
  have hpos : 0 < β ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hβ _
  have h1 : β ^ ((1 : ℝ) / 3) * β ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add hβ]; norm_num
  have h2 : β ^ ((1 : ℝ) / 3) * β ^ ((2 : ℝ) / 3) = β := by
    rw [← Real.rpow_add hβ]; norm_num
  have hmul : β ^ ((1 : ℝ) / 3) * ((β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p) = (1 + β) * R_p := by
    calc
      β ^ ((1 : ℝ) / 3) * ((β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p)
          = (β ^ ((1 : ℝ) / 3) * β ^ ((2 : ℝ) / 3) + β ^ ((1 : ℝ) / 3) * β ^ (-(1 : ℝ) / 3)) * R_p := by ring
      _ = (β + 1) * R_p := by rw [h2, h1]
      _ = (1 + β) * R_p := by ring
  constructor
  · intro h
    have h' : β ^ ((1 : ℝ) / 3) * nw ≤ β ^ ((1 : ℝ) / 3) * ((β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p) := by
      rw [hmul]; exact h
    exact le_of_mul_le_mul_left h' hpos
  · intro h
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left h hpos.le

/-- The pulled-back radius `(β^(2/3) + β^(-1/3)) * R_p` tends to `+∞` as `β → ∞`. -/
theorem pullback_radius_tendsto_atTop {R_p : ℝ} (hR : 0 < R_p) :
    Tendsto (fun β : ℝ => (β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p) atTop atTop := by
  have h1 : Tendsto (fun β : ℝ => β ^ ((2 : ℝ) / 3)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have h2 : ∀ᶠ β : ℝ in atTop, β ^ ((2 : ℝ) / 3) * R_p ≤ (β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3)) * R_p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hnn : 0 ≤ β ^ (-(1 : ℝ) / 3) := (Real.rpow_pos_of_pos hβ _).le
    nlinarith
  exact tendsto_atTop_mono' atTop h2 (h1.atTop_mul_const hR)

/-- Abstract finite-image stabilization theorem:
    If `L : X → α` (into a linear order `α`) takes only finitely many values on a nonempty
    subset `S ⊆ X`, and `norm : X → ℝ`, then there exists `R₀ : ℝ` such that for all `R ≥ R₀`,
    the minimum of `L` on `{x ∈ S | norm x ≤ R}` exists and equals the global minimum of `L` on `S`. -/
theorem finite_image_ball_stabilization {X α : Type*} [LinearOrder α]
    (S : Set X) (hS : S.Nonempty) (norm : X → ℝ) (L : X → α)
    (hfin : (L '' S).Finite) :
    ∃ (m : α) (R₀ : ℝ),
      (m ∈ L '' S ∧ ∀ x ∈ S, m ≤ L x) ∧
      ∀ R ≥ R₀, (∃ x ∈ S, norm x ≤ R ∧ L x = m) ∧ (∀ x ∈ S, norm x ≤ R → m ≤ L x) := by
  have hne : (L '' S).Nonempty := hS.image L
  obtain ⟨m, hm_mem, hm_le⟩ := hfin.exists_minimal hne
  have hm_all : ∀ x ∈ S, m ≤ L x := by
    intro x hx
    have hmem : L x ∈ L '' S := ⟨x, hx, rfl⟩
    by_contra hlt
    have hlt' : L x < m := lt_of_not_ge hlt
    exact (not_le_of_gt hlt') (hm_le hmem (le_of_lt hlt'))
  obtain ⟨x₀, hx₀S, hx₀L⟩ := hm_mem
  refine ⟨m, norm x₀, ⟨⟨x₀, hx₀S, hx₀L⟩, hm_all⟩, ?_⟩
  intro R hR
  exact ⟨⟨x₀, hx₀S, hR, hx₀L⟩, fun x hx _ => hm_all x hx⟩

/-- Exact cokernel dimension of `P df_{w^F_{2p-1}}` inside `1_p^⊥ ⊗ ℝ^{p²}`. -/
def coker_dim_ce (p : ℕ) : ℕ :=
  p ^ 2 * (p - 1) - rank_ce_wF p

/-- Generic extra-unit submersion count `d_p`: `(p-2)(p-4)` if `3 ∤ p`, `(p-3)²` if `3 ∣ p`. -/
def d_sub_ce (p : ℕ) : ℕ :=
  if 3 ∣ p then (p - 3) ^ 2 else (p - 2) * (p - 4)

theorem coker_dim_ce_nonres (p : ℕ) (hp : 5 ≤ p) (h3 : ¬ 3 ∣ p) :
    (coker_dim_ce p : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 6 * p + 6) := by
  unfold coker_dim_ce rank_ce_wF
  have hp3 : p ≠ 3 := by omega
  rw [if_neg hp3, if_neg h3]
  have h12 : 12 * p ≤ 6 * p ^ 2 := by nlinarith
  have hle : 6 * p ^ 2 - 12 * p + 6 ≤ p ^ 2 * (p - 1) := by
    zify [h12, (show 1 ≤ p by omega)]
    nlinarith
  zify [hle, h12, (show 1 ≤ p by omega)]
  ring

theorem coker_dim_ce_res (p : ℕ) (hp : 9 ≤ p) (h3 : 3 ∣ p) :
    (coker_dim_ce p : ℤ) = ((p : ℤ) - 1) * ((p : ℤ) ^ 2 - 6 * p + 6) + 2 := by
  unfold coker_dim_ce rank_ce_wF
  have hp3 : p ≠ 3 := by omega
  rw [if_neg hp3, if_pos h3]
  have h12 : 12 * p ≤ 6 * p ^ 2 := by nlinarith
  have hle : 6 * p ^ 2 - 12 * p + 4 ≤ p ^ 2 * (p - 1) := by
    zify [h12, (show 1 ≤ p by omega)]
    nlinarith
  zify [hle, h12, (show 1 ≤ p by omega)]
  ring

theorem d_sub_ce_mul_ge_coker (p : ℕ) (hp : 5 ≤ p) :
    coker_dim_ce p ≤ d_sub_ce p * (p - 1) := by
  unfold d_sub_ce
  by_cases h3 : 3 ∣ p
  · rw [if_pos h3]
    have hp9 : 9 ≤ p ∨ p = 6 := by
      rcases h3 with ⟨k, rfl⟩
      omega
    rcases hp9 with hp9 | rfl
    · have hc := coker_dim_ce_res p hp9 h3
      zify [(show 1 ≤ p by omega), (show 3 ≤ p by omega)]
      rw [hc]; nlinarith
    · unfold coker_dim_ce rank_ce_wF; decide
  · rw [if_neg h3]
    have hc := coker_dim_ce_nonres p hp h3
    zify [(show 1 ≤ p by omega), (show 2 ≤ p by omega), (show 4 ≤ p by omega)]
    rw [hc]; nlinarith

/-! ## Part 4: Global Submersion Plateau for `H ≥ p²(2p - 1)` and All `β > 0` -/

/-- For every `β > 0`, the pullback radius multiplier `β^(2/3) + β^(-1/3)` strictly exceeds `1`,
    so `w^F_H` (norm `< R_p`) lies strictly inside the pulled-back ball for every finite `β > 0`. -/
theorem pullback_factor_gt_one {β : ℝ} (hβ : 0 < β) :
    1 < β ^ ((2 : ℝ) / 3) + β ^ (-(1 : ℝ) / 3) := by
  set u := β ^ ((1 : ℝ) / 3) with hu_def
  have hu : 0 < u := Real.rpow_pos_of_pos hβ _
  have hu2 : β ^ ((2 : ℝ) / 3) = u ^ 2 := by
    rw [hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
  have hum : β ^ (-(1 : ℝ) / 3) = u⁻¹ := by
    rw [hu_def, ← Real.rpow_neg hβ.le]; ring_nf
  rw [hu2, hum]
  have hpoly : 0 < u * (u - 1) ^ 2 + (u - 1) ^ 2 + u ^ 2 := by positivity
  have hmul : u < u ^ 3 + 1 := by nlinarith
  have hdiv : 1 < (u ^ 3 + 1) / u := (one_lt_div hu).2 hmul
  have heq : (u ^ 3 + 1) / u = u ^ 2 + u⁻¹ := by field_simp
  linarith

/-- Exact Kronecker–Minkowski–AM-GM exponent cancellation and `< 1/2` integrability threshold
    for `K ≥ 2p - 1` disjoint blocks of `p²` units (`H ≥ p²(2p - 1)`). -/
theorem global_plateau_exponent_lt_half (p K : ℕ) (hp : 3 ≤ p) (hK : 2 * p - 1 ≤ K) :
    ((2 : ℝ) / ((K : ℝ) * (p : ℝ) ^ 2)) * (((p : ℝ) ^ 2 * ((p : ℝ) - 1)) / 2) =
      ((p : ℝ) - 1) / (K : ℝ) ∧
    ((p : ℝ) - 1) / (K : ℝ) < 1 / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  constructor
  · field_simp
  · rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have hK' : (2 * p - 1 : ℝ) ≤ K := by
      have : 1 ≤ 2 * p := by omega
      exact_mod_cast hK
    linarith

/-- Pointwise quadratic-polynomial negative-power bound via AM-GM / square completion:
    every real quadratic `a t² + b t + c` with `a ≠ 0` and `γ > 0` admits two real centers
    `r₁, r₂` (independent of `t`) such that `|a t² + b t + c|^{-γ}` is dominated by
    `(|a|^{-γ} / 2) * (|t - r₁|^{-2γ} + |t - r₂|^{-2γ})` for all `t ∉ {r₁, r₂}`. -/
theorem quadratic_neg_rpow_bound {a b c γ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) :
    ∃ r₁ r₂ : ℝ, ∀ t : ℝ, t ≠ r₁ → t ≠ r₂ →
      |a * t ^ 2 + b * t + c| ^ (-γ) ≤
        (|a| ^ (-γ) / 2) * (|t - r₁| ^ (-2 * γ) + |t - r₂| ^ (-2 * γ)) := by
  have ha_pos : 0 < |a| := abs_pos.2 ha
  by_cases hdisc : 0 ≤ b ^ 2 - 4 * a * c
  · set s := Real.sqrt (b ^ 2 - 4 * a * c)
    refine ⟨(-b + s) / (2 * a), (-b - s) / (2 * a), fun t ht1 ht2 => ?_⟩
    have hs2 : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
    have hfact : a * t ^ 2 + b * t + c =
        a * (t - (-b + s) / (2 * a)) * (t - (-b - s) / (2 * a)) := by
      field_simp; nlinarith
    have h1 : 0 < |t - (-b + s) / (2 * a)| := abs_pos.2 (sub_ne_zero.2 ht1)
    have h2 : 0 < |t - (-b - s) / (2 * a)| := abs_pos.2 (sub_ne_zero.2 ht2)
    rw [hfact, abs_mul, abs_mul, Real.mul_rpow (mul_nonneg ha_pos.le h1.le) h2.le,
        Real.mul_rpow ha_pos.le h1.le]
    set x := |t - (-b + s) / (2 * a)| ^ (-γ)
    set y := |t - (-b - s) / (2 * a)| ^ (-γ)
    have hx2 : x ^ 2 = |t - (-b + s) / (2 * a)| ^ (-2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]; ring_nf
    have hy2 : y ^ 2 = |t - (-b - s) / (2 * a)| ^ (-2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]; ring_nf
    have hamgm : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
    rw [← hx2, ← hy2]
    have haγ : 0 ≤ |a| ^ (-γ) := (Real.rpow_pos_of_pos ha_pos _).le
    calc
      |a| ^ (-γ) * x * y = |a| ^ (-γ) * (x * y) := by ring
      _ ≤ |a| ^ (-γ) * ((x ^ 2 + y ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm haγ
      _ = |a| ^ (-γ) / 2 * (x ^ 2 + y ^ 2) := by ring
  · have hdisc' : b ^ 2 - 4 * a * c < 0 := lt_of_not_ge hdisc
    refine ⟨-b / (2 * a), -b / (2 * a), fun t ht1 _ => ?_⟩
    have h1 : 0 < |t - -b / (2 * a)| := abs_pos.2 (sub_ne_zero.2 ht1)
    have hcomp : a * t ^ 2 + b * t + c =
        a * ((t - -b / (2 * a)) ^ 2 + (4 * a * c - b ^ 2) / (4 * a ^ 2)) := by
      field_simp; ring
    have hrem : 0 < (4 * a * c - b ^ 2) / (4 * a ^ 2) :=
      div_pos (by linarith) (by positivity)
    have hsum_pos : 0 < (t - -b / (2 * a)) ^ 2 + (4 * a * c - b ^ 2) / (4 * a ^ 2) :=
      add_pos (sq_pos_of_ne_zero (sub_ne_zero.2 ht1)) hrem
    have hge : |a| * |t - -b / (2 * a)| ^ 2 ≤ |a * t ^ 2 + b * t + c| := by
      rw [hcomp, abs_mul, sq_abs, abs_of_pos hsum_pos]
      nlinarith
    have hpow : |a * t ^ 2 + b * t + c| ^ (-γ) ≤ (|a| * |t - -b / (2 * a)| ^ 2) ^ (-γ) := by
      have hpos_lhs : 0 < |a| * |t - -b / (2 * a)| ^ 2 := mul_pos ha_pos (sq_pos_of_pos h1)
      have hpos_rhs : 0 < |a * t ^ 2 + b * t + c| := lt_of_lt_of_le hpos_lhs hge
      rw [Real.rpow_neg hpos_rhs.le, Real.rpow_neg hpos_lhs.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs γ) (Real.rpow_le_rpow hpos_lhs.le hge hγ.le)
    have hsimp : (|a| * |t - -b / (2 * a)| ^ 2) ^ (-γ) =
        |a| ^ (-γ) * |t - -b / (2 * a)| ^ (-2 * γ) := by
      rw [Real.mul_rpow ha_pos.le (sq_nonneg _), ← Real.rpow_natCast,
          ← Real.rpow_mul h1.le]
      ring_nf
    linarith

/-- Column-wise quadratic expansion of `(u₁(a) + t e₁(a) + u₂(b) + t e₂(b))²` showing its
    `t²`-coefficient is `(e₁(a) + e₂(b))²`, independent of `(u₁, u₂)`. -/
theorem quad_feature_leading_coeff (u₁ u₂ e₁ e₂ t : ℝ) :
    ((u₁ + t * e₁) + (u₂ + t * e₂)) ^ 2 =
      t ^ 2 * (e₁ + e₂) ^ 2 + 2 * t * (u₁ + u₂) * (e₁ + e₂) + (u₁ + u₂) ^ 2 := by
  ring

/-! ## Part 5: Explicit Rational Width-3 Solution at `p = 3` and Width-Deficit Sub-Fourier Bound -/

/-- Rational `cos(2π k / 3)` on `Fin 3`: `1` at `0`, `-1/2` at `1, 2`. -/
noncomputable def cos3R (k : Fin 3) : ℝ :=
  if k = 0 then 1 else -(1 : ℝ) / 2

noncomputable def w3_u1 (r a : Fin 3) : ℝ := cos3R (a - r) - (1 : ℝ) / 8
noncomputable def w3_u2 (r b : Fin 3) : ℝ := cos3R (b - r) - (1 : ℝ) / 8
noncomputable def w3_V  (c r : Fin 3) : ℝ := (4 : ℝ) / 9 * cos3R (c - 2 * r)

/-- Each output column of `w3_V` is already centered (`∑ c, V c r = 0`). -/
theorem p3_width3_centered (r : Fin 3) : ∑ c : Fin 3, w3_V c r = 0 := by
  fin_cases r <;> simp [Fin.sum_univ_three, w3_V, cos3R] <;> norm_num

/-- Exact rational width-3 centered solution `w^*_3 ∈ W_0^1(3, 3)` for modular addition mod 3
    (matching Gauss's 3-multiplication scheme with exact additive-junk cancellation). -/
theorem p3_width3_exact_fit (a b c : Fin 3) :
    evalNet w3_u1 w3_u2 w3_V a b c = (if a + b = c then (1 : ℝ) else 0) - 1 / 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [evalNet, Fin.sum_univ_three, w3_u1, w3_u2, w3_V, cos3R] <;> norm_num

/-- Centered width-deficit strict sub-Fourier bound (using the sharp centered dead-unit cost `(p - 1)/2`):
    any exact centered fit `w* ∈ W_0^1(p, 2p - 1 - k)` with `k ≥ 2` and odd `p ≥ 5` pads with `k` dead units
    to strictly beat `λ_CE(w^{F,β}_{2p-1})`. -/
theorem centered_sub_fourier_from_width_deficit (p k : ℕ) (hp : 5 ≤ p) (hk : 2 ≤ k)
    (hres : 3 ∣ p → 9 ≤ p) :
    ((3 * p - 3 : ℚ) * (2 * p - 1 - k : ℚ)) / 2 + (k : ℚ) * (p - 1 : ℚ) / 2 <
      (rank_ce_wF p : ℚ) / 2 := by
  have hp_q : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hk_q : (2 : ℚ) ≤ k := by exact_mod_cast hk
  by_cases h3 : 3 ∣ p
  · have hp9 : 9 ≤ p := hres h3
    have hp9_q : (9 : ℚ) ≤ p := by exact_mod_cast hp9
    rw [lambda_ce_res p hp9 h3]
    nlinarith
  · rw [lambda_ce_nonres p hp h3]
    nlinarith

/-! ## Part 6: Sharp Centered Dead-Unit Slope `(p - 1)/2`, Exact Minimal Submersion Ramp, and Cauchy–Binet Local Plateau -/

/-- In centered cross-entropy, killing `P V_j = 0` (`p - 1` real constraints) costs `(p - 1)/2`,
    strictly beating the squared-error dead-unit slope `(2p - 1)/4` by `1/4` per unit for all `p`. -/
theorem ce_dead_unit_lt_mse (p : ℕ) :
    ((p : ℚ) - 1) / 2 + 1 / 4 = (2 * (p : ℚ) - 1) / 4 ∧
    ((p : ℚ) - 1) / 2 < (2 * (p : ℚ) - 1) / 4 := by
  constructor <;> linarith

/-- Exact minimal submersion extra-unit count for `3 ∤ p`: `s₀(p) = p² - 6p + 6` (written `p² + 6 - 6p` in `ℕ`). -/
def s0_ce (p : ℕ) : ℕ := p ^ 2 + 6 - 6 * p

/-- For every odd `p ≥ 5` with `3 ∤ p`, the centered dead-unit ramp
    `λ_CE(w^{F,β}_{2p-1}) + s * (p - 1)/2` hits the submersion plateau `p²(p - 1)/2`
    at the exact minimal extra-unit count `s = s₀(p) = p² - 6p + 6`. -/
theorem s0_ce_exact_nonres (p : ℕ) (hp : 5 ≤ p) (h3 : ¬ 3 ∣ p) :
    (rank_ce_wF p : ℚ) / 2 + (s0_ce p : ℚ) * (((p : ℚ) - 1) / 2) =
      (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 2 := by
  rw [lambda_ce_nonres p hp h3]
  unfold s0_ce
  have hle : 6 * p ≤ p ^ 2 + 6 := by nlinarith
  push_cast [Nat.cast_sub hle]
  ring

/-- For every odd `p ≥ 9` with `3 ∣ p`, at `s = p² - 6p + 6` the centered dead-unit ramp lies
    strictly below the submersion plateau by exactly `1`. -/
theorem s0_ce_res_below_plateau (p : ℕ) (hp : 9 ≤ p) (h3 : 3 ∣ p) :
    (rank_ce_wF p : ℚ) / 2 + (s0_ce p : ℚ) * (((p : ℚ) - 1) / 2) =
      (p : ℚ) ^ 2 * ((p : ℚ) - 1) / 2 - 1 := by
  rw [lambda_ce_res p hp h3]
  unfold s0_ce
  have hle : 6 * p ≤ p ^ 2 + 6 := by nlinarith
  push_cast [Nat.cast_sub hle]
  ring

/-- Cauchy–Binet local plateau threshold at `w^{F,β}_H`: because the `2p - 1` base Fourier units
    already span a `(2p - 1)`-dimensional subspace of `ℝ^{p²}`, `K = 2p - 1` disjoint blocks of
    `M' = (p - 1)²` extra units give the exact same `< 1/2` integrability exponent at width
    `(2p - 1) + (2p - 1)(p - 1)² = (2p - 1)(p² - 2p + 2) < p²(2p - 1)`. -/
theorem local_plateau_exponent_lt_half (p K : ℕ) (hp : 3 ≤ p) (hK : 2 * p - 1 ≤ K) :
    ((2 : ℝ) / ((K : ℝ) * ((p : ℝ) - 1) ^ 2)) * ((((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 1)) / 2) =
      ((p : ℝ) - 1) / (K : ℝ) ∧
    ((p : ℝ) - 1) / (K : ℝ) < 1 / 2 := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  constructor
  · field_simp
  · rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
    have hK' : (2 * p - 1 : ℝ) ≤ K := by
      have : 1 ≤ 2 * p := by omega
      exact_mod_cast hK
    linarith

theorem local_plateau_lt_global (p : ℕ) (hp : 3 ≤ p) :
    (2 * p - 1) + (2 * p - 1) * (p - 1) ^ 2 < p ^ 2 * (2 * p - 1) := by
  have h1 : 1 ≤ 2 * p := by omega
  have h2 : 1 ≤ p := by omega
  zify [h1, h2]
  nlinarith

/-! ## Part 7: Exact Integer Cokernel at `p = 5`, Constructive `H = 10` Submersion & Multiplicity-Jump Witnesses -/

/-- Twice the exact real-Fourier product table on `ℤ/5ℤ` in basis `[1, cos1, sin1, cos2, sin2]`:
    `2 * (e_i * e_j) = ∑_k mul5_2x i j k * e_k`. -/
def mul5_2x (i j k : Fin 5) : ℤ :=
  match i.val, j.val, k.val with
  | 0, jv, kv => if jv = kv then 2 else 0
  | iv, 0, kv => if iv = kv then 2 else 0
  -- cos1 * cos1 = (1 + cos2)/2
  | 1, 1, 0 => 1 | 1, 1, 3 => 1
  -- cos1 * sin1 = sin2/2
  | 1, 2, 4 => 1 | 2, 1, 4 => 1
  -- cos1 * cos2 = (cos1 + cos2)/2
  | 1, 3, 1 => 1 | 1, 3, 3 => 1 | 3, 1, 1 => 1 | 3, 1, 3 => 1
  -- cos1 * sin2 = (sin1 - sin2)/2
  | 1, 4, 2 => 1 | 1, 4, 4 => -1 | 4, 1, 2 => 1 | 4, 1, 4 => -1
  -- sin1 * sin1 = (1 - cos2)/2
  | 2, 2, 0 => 1 | 2, 2, 3 => -1
  -- sin1 * cos2 = (sin(3) + sin(-1))/2 = (-sin2 - sin1)/2
  | 2, 3, 2 => -1 | 2, 3, 4 => -1 | 3, 2, 2 => -1 | 3, 2, 4 => -1
  -- sin1 * sin2 = (cos1 - cos(3))/2 = (cos1 - cos2)/2
  | 2, 4, 1 => 1 | 2, 4, 3 => -1 | 4, 2, 1 => 1 | 4, 2, 3 => -1
  -- cos2 * cos2 = (1 + cos(4))/2 = (1 + cos1)/2
  | 3, 3, 0 => 1 | 3, 3, 1 => 1
  -- cos2 * sin2 = sin(4)/2 = -sin1/2
  | 3, 4, 2 => -1 | 4, 3, 2 => -1
  -- sin2 * sin2 = (1 - cos(4))/2 = (1 - cos1)/2
  | 4, 4, 0 => 1 | 4, 4, 1 => -1
  | _, _, _ => 0

def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3
def sum5 (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

/-- Exact `2 * (u * v)` in the `ℤ/5ℤ` real Fourier basis. -/
def mulPoly5_2x (u v : Fin 5 → ℤ) (k : Fin 5) : ℤ :=
  sum5 fun i => sum5 fun j => u i * v j * mul5_2x i j k

/-- Exact `2 * n(u1, u2)` in the `5 × 5` real Fourier basis on `ℤ/5ℤ × ℤ/5ℤ`. -/
def nFourier5_2x (u1 u2 : Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  (if j = 0 then mulPoly5_2x u1 u1 i else 0) +
  (if i = 0 then mulPoly5_2x u2 u2 j else 0) +
  4 * u1 i * u2 j

/-- The 4 exact sparse integer cokernel functionals of `P df_{w^F_9}` at `p = 5`
    indexed by `(idx : Fin 4, ch : Fin 4, i : Fin 5, j : Fin 5)`. -/
def coker_p5 (idx ch : Fin 4) (i j : Fin 5) : ℤ :=
  match idx.val, ch.val, i.val, j.val with
  -- coker 0
  | 0, 1, 0, 3 => 2  | 0, 1, 1, 2 => 1  | 0, 1, 1, 4 => 1  | 0, 1, 2, 1 => -1
  | 0, 1, 2, 3 => -1 | 0, 1, 3, 0 => -2 | 0, 1, 3, 2 => 1  | 0, 1, 4, 1 => -1
  | 0, 2, 0, 3 => -2 | 0, 2, 1, 2 => -1 | 0, 2, 1, 3 => -1 | 0, 2, 2, 1 => 1
  | 0, 2, 2, 4 => -1 | 0, 2, 3, 0 => 2  | 0, 2, 3, 1 => 1  | 0, 2, 4, 2 => 1
  -- coker 1
  | 1, 0, 0, 2 => 2  | 1, 0, 1, 4 => -1 | 1, 0, 2, 0 => 2  | 1, 0, 2, 3 => -1
  | 1, 0, 3, 2 => -1 | 1, 0, 4, 1 => -1
  | 1, 1, 0, 1 => 2  | 1, 1, 0, 2 => -2 | 1, 1, 0, 3 => 2  | 1, 1, 1, 0 => 2
  | 1, 1, 1, 2 => 1  | 1, 1, 1, 3 => -1 | 1, 1, 2, 0 => -2 | 1, 1, 2, 1 => -1
  | 1, 1, 2, 3 => -2 | 1, 1, 2, 4 => 1  | 1, 1, 3, 0 => -2 | 1, 1, 3, 1 => -1
  | 1, 1, 3, 3 => -1 | 1, 1, 4, 1 => -2 | 1, 1, 4, 2 => 1  | 1, 1, 4, 4 => -1
  | 1, 2, 0, 1 => -2 | 1, 2, 0, 3 => -2 | 1, 2, 1, 0 => -2 | 1, 2, 1, 2 => -1
  | 1, 2, 2, 1 => 1  | 1, 2, 2, 4 => -2 | 1, 2, 3, 0 => 2  | 1, 2, 3, 1 => 2
  | 1, 2, 3, 3 => 1  | 1, 2, 4, 4 => 1
  -- coker 2
  | 2, 0, 0, 3 => 2  | 2, 0, 1, 1 => -1 | 2, 0, 1, 3 => -1 | 2, 0, 2, 2 => -1
  | 2, 0, 2, 4 => -1 | 2, 0, 3, 0 => 2  | 2, 0, 3, 1 => -1 | 2, 0, 4, 2 => -1
  | 2, 2, 0, 4 => -2 | 2, 2, 1, 4 => 1  | 2, 2, 2, 3 => -1 | 2, 2, 3, 2 => -1
  | 2, 2, 4, 0 => -2 | 2, 2, 4, 1 => 1
  | 2, 3, 0, 3 => -2 | 2, 3, 0, 4 => 2  | 2, 3, 1, 1 => 1  | 2, 3, 1, 3 => 1
  | 2, 3, 1, 4 => 1  | 2, 3, 2, 2 => 1  | 2, 3, 2, 3 => -1 | 2, 3, 2, 4 => 1
  | 2, 3, 3, 0 => -2 | 2, 3, 3, 1 => 1  | 2, 3, 3, 2 => -1 | 2, 3, 4, 0 => 2
  | 2, 3, 4, 1 => 1  | 2, 3, 4, 2 => 1
  -- coker 3
  | 3, 0, 0, 1 => 2  | 3, 0, 1, 0 => -2 | 3, 0, 1, 3 => -1 | 3, 0, 2, 4 => 1
  | 3, 0, 3, 1 => 1  | 3, 0, 3, 4 => 1  | 3, 0, 4, 2 => -1 | 3, 0, 4, 3 => -1
  | 3, 3, 0, 1 => -2 | 3, 3, 1, 0 => 2  | 3, 3, 1, 4 => -1 | 3, 3, 2, 3 => -1
  | 3, 3, 3, 2 => 1  | 3, 3, 3, 4 => -1 | 3, 3, 4, 1 => 1  | 3, 3, 4, 3 => 1
  | _, _, _, _ => 0

/-- The 9 Fourier units `(2*u1, 2*u2, Vc)` of `w^F_9` at `p = 5` (scaled to integers). -/
def wF9_u1_2x (u : Fin 9) (i : Fin 5) : ℤ :=
  match u.val, i.val with
  | 0, 0 => 1
  | 1, 1 => 2 | 2, 2 => 2 | 3, 2 => 2 | 4, 1 => 2
  | 5, 3 => 2 | 6, 4 => 2 | 7, 4 => 2 | 8, 3 => 2
  | _, _ => 0

def wF9_u2_2x (u : Fin 9) (i : Fin 5) : ℤ :=
  match u.val, i.val with
  | 0, 0 => 1
  | 1, 1 => 2 | 2, 2 => -2 | 3, 1 => 2 | 4, 2 => 2
  | 5, 3 => 2 | 6, 4 => -2 | 7, 3 => 2 | 8, 4 => 2
  | _, _ => 0

def wF9_Vc (u : Fin 9) (ch : Fin 4) : ℤ :=
  match u.val, ch.val with
  | 0, _ => -2
  | 1, 0 => 1 | 2, 0 => 1
  | 3, 1 => 1 | 4, 1 => 1
  | 5, 2 => 1 | 6, 2 => 1
  | 7, 3 => 1 | 8, 3 => 1
  | _, _ => 0

/-- Exact verification that all 4 integer cokernel vectors annihilate all 126 centered Jacobian
    columns of `P df_{w^F_9}` (`∂u₁`, `∂u₂`, `∂V_c` across all 9 units). -/
theorem p5_coker4_annihilates :
    (∀ idx : Fin 4, ∀ u : Fin 9, ∀ k : Fin 5,
      (sum4 fun ch => wF9_Vc u ch *
        (sum5 (fun i => coker_p5 idx ch i 0 * mulPoly5_2x (wF9_u1_2x u) (fun t => if t = k then 1 else 0) i) +
         sum5 (fun i => coker_p5 idx ch k i * (2 * wF9_u2_2x u i)))) = 0) ∧
    (∀ idx : Fin 4, ∀ u : Fin 9, ∀ k : Fin 5,
      (sum4 fun ch => wF9_Vc u ch *
        (sum5 (fun i => coker_p5 idx ch 0 i * mulPoly5_2x (wF9_u2_2x u) (fun t => if t = k then 1 else 0) i) +
         sum5 (fun i => coker_p5 idx ch i k * (2 * wF9_u1_2x u i)))) = 0) ∧
    (∀ idx : Fin 4, ∀ u : Fin 9, ∀ ch : Fin 4,
      (sum5 fun i => sum5 fun j =>
        coker_p5 idx ch i j * nFourier5_2x (wF9_u1_2x u) (wF9_u2_2x u) i j) = 0) := by
  decide

/-- The 4 integer cokernel vectors are linearly independent (exact `4 × 4` minor `det = -16 ≠ 0`). -/
def coker_p5_piv : Matrix (Fin 4) (Fin 4) ℤ :=
  fun idx col =>
    match col.val with
    | 0 => coker_p5 idx 0 0 1
    | 1 => coker_p5 idx 0 0 2
    | 2 => coker_p5 idx 0 0 3
    | _ => coker_p5 idx 1 0 3

theorem p5_coker4_indep : Matrix.det coker_p5_piv = -16 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  decide

/-- Exact `2 * M(u1, u2)` (`4 × 4` cokernel coupling matrix of an extra unit `(u1, u2, V_10)` at `p = 5, H = 10`). -/
def M_p5_2x (u1 u2 : Fin 5 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun idx ch => sum5 fun i => sum5 fun j => coker_p5 idx ch i j * nFourier5_2x u1 u2 i j

/-- Explicit 1-unit submersion witness at `p = 5, H = 10`: `u₁' = cos(ωa)`, `u₁'' = cos(2ωb)`.
    `M_p5_2x` has exact determinant `-64 = 2⁴ · (-4) ≠ 0`, proving `rank(P df) = 100`. -/
def uSub_p5_1 : Fin 5 → ℤ := fun i => if i.val = 1 then 1 else 0
def uSub_p5_2 : Fin 5 → ℤ := fun i => if i.val = 3 then 1 else 0

theorem p5_H10_submersion_witness : Matrix.det (M_p5_2x uSub_p5_1 uSub_p5_2) = -64 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three]
  decide

/-- Explicit smooth corank-1 hypersurface witness at `p = 5, H = 10`:
    the purely additive unit `u₀ = (0, cos(ωb) + sin(ωb) + cos(2ωb))` satisfies
    `M_p5_2x u₀ * (1, 1, 1, 1)ᵀ = 0` (`det = 0`), top-left `3 × 3` minor `64 = 2³ · 8 ≠ 0`
    (exact rank `3`), and directional derivative `d/dt det M(u₀ + t (e₁, 0))|_{t=0} = -16 ≠ 0`. -/
def uSing_p5_1 : Fin 5 → ℤ := fun _ => 0
def uSing_p5_2 : Fin 5 → ℤ := fun i => if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 then 1 else 0

def M_p5_sing_top3 : Matrix (Fin 3) (Fin 3) ℤ :=
  fun r c => M_p5_2x uSing_p5_1 uSing_p5_2 ⟨r.val, by omega⟩ ⟨c.val, by omega⟩

theorem p5_H10_corank1_witness :
    (∀ idx : Fin 4, sum4 (fun ch => M_p5_2x uSing_p5_1 uSing_p5_2 idx ch) = 0) ∧
    Matrix.det (M_p5_2x uSing_p5_1 uSing_p5_2) = 0 ∧
    Matrix.det M_p5_sing_top3 = 64 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide
  · rw [Matrix.det_fin_three]; decide

/-- Exact 1-parameter family `M(u₀ + t (e₁, 0))` over `ℝ` along the perturbation `u₁'(a) = t cos(ωa)`:
    each entry agrees with `M_p5_2x / 2` for every `k : ℤ`, and its exact determinant polynomial is
    `12 t⁵ - 76 t⁴ + 128 t³ - 24 t² - 16 t`, with nonzero linear coefficient `-16` at `t = 0`. -/
def M_p5_line (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun idx ch =>
    match idx.val, ch.val with
    | 0, 1 => -t ^ 2 + 2 * t + 2
    | 0, 2 => t ^ 2 - 4 * t - 2
    | 1, 0 => -2
    | 1, 1 => 7 - t ^ 2
    | 1, 2 => t ^ 2 - 2 * t - 5
    | 2, 0 => t ^ 2 - 4 * t + 2
    | 2, 3 => -t ^ 2 + 4 * t - 2
    | 3, 0 => 3 - 2 * t
    | 3, 3 => -3
    | _, _ => 0

def M_p5_c2 : Matrix (Fin 4) (Fin 4) ℤ :=
  fun idx ch =>
    match idx.val, ch.val with
    | 0, 1 => -2 | 0, 2 => 2
    | 1, 1 => -2 | 1, 2 => 2
    | 2, 0 => 2  | 2, 3 => -2
    | _, _ => 0

def M_p5_c1 : Matrix (Fin 4) (Fin 4) ℤ :=
  fun idx ch =>
    match idx.val, ch.val with
    | 0, 1 => 4  | 0, 2 => -8
    | 1, 2 => -4
    | 2, 0 => -8 | 2, 3 => 8
    | 3, 0 => -4
    | _, _ => 0

def M_p5_c0 : Matrix (Fin 4) (Fin 4) ℤ :=
  fun idx ch =>
    match idx.val, ch.val with
    | 0, 1 => 4  | 0, 2 => -4
    | 1, 0 => -4 | 1, 1 => 14 | 1, 2 => -10
    | 2, 0 => 4  | 2, 3 => -4
    | 3, 0 => 6  | 3, 3 => -6
    | _, _ => 0

theorem M_p5_2x_e1_quad (k : ℤ) (idx ch : Fin 4) :
    M_p5_2x (fun i => if i.val = 1 then k else 0) uSing_p5_2 idx ch =
      k ^ 2 * M_p5_2x uSub_p5_1 (fun _ => 0) idx ch +
      k * (sum5 fun i => sum5 fun j => coker_p5 idx ch i j * (4 * uSub_p5_1 i * uSing_p5_2 j)) +
      M_p5_2x uSing_p5_1 uSing_p5_2 idx ch := by
  have hscale : ∀ r : Fin 5, (if r.val = 1 then k else 0) = k * uSub_p5_1 r := by
    intro r; unfold uSub_p5_1; split_ifs <;> ring
  have hmul : ∀ i : Fin 5,
      mulPoly5_2x (fun r => if r.val = 1 then k else 0) (fun r => if r.val = 1 then k else 0) i =
        k ^ 2 * mulPoly5_2x uSub_p5_1 uSub_p5_1 i := by
    intro i; simp only [mulPoly5_2x, sum5, hscale]; ring
  have hzero : ∀ i : Fin 5, mulPoly5_2x (fun _ => 0) (fun _ => 0) i = 0 := by
    intro i; simp [mulPoly5_2x, sum5]
  have hzero_s : ∀ i : Fin 5, mulPoly5_2x uSing_p5_1 uSing_p5_1 i = 0 := by
    intro i; simp [mulPoly5_2x, sum5, uSing_p5_1]
  have hpoint : ∀ i j : Fin 5,
      nFourier5_2x (fun r => if r.val = 1 then k else 0) uSing_p5_2 i j =
        k ^ 2 * nFourier5_2x uSub_p5_1 (fun _ => 0) i j +
        k * (4 * uSub_p5_1 i * uSing_p5_2 j) +
        nFourier5_2x uSing_p5_1 uSing_p5_2 i j := by
    intro i j
    simp only [nFourier5_2x, hmul, hzero, hzero_s]
    simp only [uSing_p5_1, hscale]
    split_ifs <;> ring
  simp only [M_p5_2x, sum5, hpoint]
  ring

theorem M_p5_line_2x_coeffs :
    (∀ idx ch : Fin 4, M_p5_2x uSub_p5_1 (fun _ => 0) idx ch = M_p5_c2 idx ch) ∧
    (∀ idx ch : Fin 4,
      (sum5 fun i => sum5 fun j => coker_p5 idx ch i j * (4 * uSub_p5_1 i * uSing_p5_2 j)) =
        M_p5_c1 idx ch) ∧
    (∀ idx ch : Fin 4, M_p5_2x uSing_p5_1 uSing_p5_2 idx ch = M_p5_c0 idx ch) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro idx ch <;> fin_cases idx <;> fin_cases ch <;> decide

theorem M_p5_line_matches_int (k : ℤ) (idx ch : Fin 4) :
    (M_p5_2x (fun i => if i.val = 1 then k else 0) uSing_p5_2 idx ch : ℝ) =
      2 * M_p5_line (k : ℝ) idx ch := by
  rw [M_p5_2x_e1_quad k idx ch, M_p5_line_2x_coeffs.1 idx ch, M_p5_line_2x_coeffs.2.1 idx ch,
      M_p5_line_2x_coeffs.2.2 idx ch]
  fin_cases idx <;> fin_cases ch <;> norm_num [M_p5_c2, M_p5_c1, M_p5_c0, M_p5_line] <;> ring

theorem M_p5_line_det (t : ℝ) :
    Matrix.det (M_p5_line t) =
      12 * t ^ 5 - 76 * t ^ 4 + 128 * t ^ 3 - 24 * t ^ 2 - 16 * t := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have h1 : ∀ a : Fin 3, (Fin.succ a).val = a.val + 1 := fun _ => rfl
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs0 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs1 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs0, hs1, hs2]
  dsimp only [M_p5_line]
  norm_num
  ring

/-! ## Part 8: Exact Centered Rank-18 Certificate for `w^*_3` at `p = 3` -/

/-- Exact `144 * P df_{w^*_3}` on the 18 centered output equations `(c ∈ {0, 1}, a, b ∈ Fin 3)`
    and the 18 pivot columns `[0..10, 12, 13, 15, 16, 18, 19, 20]`. -/
def cos3_2x (k : Fin 3) : ℤ := if k = 0 then 2 else -1
def w3_u_8x (r x : Fin 3) : ℤ := 4 * cos3_2x (x - r) - 1
def w3_V_9x (c r : Fin 3) : ℤ := 2 * cos3_2x (c - 2 * r)

def w3_pivCols (i : Fin 18) : ℕ :=
  match i.val with
  | 0  => 0  | 1  => 1  | 2  => 2  | 3  => 3  | 4  => 4
  | 5  => 5  | 6  => 6  | 7  => 7  | 8  => 8  | 9  => 9
  | 10 => 10 | 11 => 12 | 12 => 13 | 13 => 15 | 14 => 16
  | 15 => 18 | 16 => 19 | _  => 20

/-- Entry of `144 * J(w^*_3)` at row `row = 9*c + 3*a + b` and variable column `col ∈ 0..23`. -/
def w3_J_144x (row : Fin 18) (col : ℕ) : ℤ :=
  let c : Fin 3 := ⟨row.val / 9, by omega⟩
  let a : Fin 3 := ⟨(row.val % 9) / 3, by omega⟩
  let b : Fin 3 := ⟨row.val % 3, by omega⟩
  if h1 : col < 9 then
    let r : Fin 3 := ⟨col / 3, by omega⟩
    let a0 : Fin 3 := ⟨col % 3, by omega⟩
    if a = a0 then 4 * w3_V_9x c r * (w3_u_8x r a + w3_u_8x r b) else 0
  else if h2 : col < 18 then
    let col' := col - 9
    let r : Fin 3 := ⟨col' / 3, by omega⟩
    let b0 : Fin 3 := ⟨col' % 3, by omega⟩
    if b = b0 then 4 * w3_V_9x c r * (w3_u_8x r a + w3_u_8x r b) else 0
  else if h3 : col < 24 then
    let col' := col - 18
    let c0 : Fin 3 := ⟨col' / 3, by omega⟩
    let r : Fin 3 := ⟨col' % 3, by omega⟩
    if c = c0 then (w3_u_8x r a + w3_u_8x r b) ^ 2 * 9 / 4 else 0
  else 0

def w3_J18 : Matrix (Fin 18) (Fin 18) ℤ :=
  fun r c => w3_J_144x r (w3_pivCols c)

def w3_J18_inv_data : Array (Array ℤ) := #[
  #[396, 1170, 486, -2070, 540, -90, -1890, -1170, 36, -648, 1440, 288, 360, -630, 2430, 1800, -810, -342],
  #[-396, 270, 666, 918, -252, 90, 450, 1170, -324, -720, 720, 648, 1152, -378, 2250, 1080, 2250, -522],
  #[-1188, 2070, 1386, 2070, -180, 1890, 1386, 1890, -1548, -2304, 3240, 3168, 3240, -1530, 4770, 3168, 4770, -1674],
  #[252, -918, -90, -270, 396, -666, -1170, -450, 324, -126, 234, 2160, 450, -324, -18, 1080, 630, -198],
  #[-540, 2070, 90, -1170, -396, -486, 1170, 1890, -36, -1170, 2430, 2520, 270, -1044, -198, 360, 3690, -378],
  #[180, -2070, -1890, -2070, 1188, -1386, -1890, -1386, 1548, -1350, 1170, 2880, 1170, -1116, 1782, 2880, 1782, -126],
  #[-432, 2880, 468, -360, -720, 1620, 1980, 540, -792, -9, 135, 576, -945, 495, 1260, -1800, -1980, 324],
  #[720, 360, -1620, -2880, 432, -468, -540, -1980, 792, 1215, -585, -360, -2745, 423, 108, -2520, -3780, 1116],
  #[360, 0, 180, 0, -360, -180, 180, -180, 0, 1305, -1575, -2160, -1575, 945, -2340, -2160, -2340, 1476],
  #[1584, -4140, -3276, -900, 720, -3060, -900, -1980, 1584, 1656, -2880, -1368, -1800, 900, -5580, -2880, -2340, 1332],
  #[792, -1152, -936, -1800, -72, -720, -720, -1800, 1224, 1584, -2088, -2088, -2520, 1152, -2520, -2520, -2520, 1152],
  #[72, 1800, 720, 1152, -792, 936, 1800, 720, -1224, 1224, -720, -1800, -936, 792, -1152, -720, -1800, -72],
  #[-720, 900, 3060, 4140, -1584, 3276, 1980, 900, -1584, 180, -900, -2520, 1260, 72, 1908, -360, -1980, -252],
  #[-792, -360, 1800, 2880, -360, 720, 288, 1800, -792, -1314, 630, 360, 1710, -450, 360, 2736, 3600, -1152],
  #[360, -2880, -720, 360, 792, -1800, -1800, -288, 792, -90, -1170, -360, 990, -522, -1440, 1800, 2448, -360],
  #[-256, 320, 320, 320, -160, 800, 320, 800, -160, -512, 640, 640, 640, -320, 1600, 640, 1600, -320],
  #[-160, 320, 800, 320, -256, 320, 800, 320, -160, 160, -320, -800, -320, 256, -320, -800, -320, 160],
  #[-160, 800, 320, 800, -160, 320, 320, 320, -256, -80, 400, 160, 400, -80, 160, 160, 160, -128]
]

def w3_J18_inv : Matrix (Fin 18) (Fin 18) ℤ :=
  fun r c => (w3_J18_inv_data.getD r.val #[]).getD c.val 0

/-- Machine-checked proof that `P df_{w^*_3}` has exact full rank `18` (`w^*_3` is a submersion
    onto `1_3^⊥ ⊗ ℝ^9`, giving exact local pair `(9, 1)`). -/
theorem p3_width3_centered_rank_18 :
    w3_J18_inv * w3_J18 = (186624 : ℤ) • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by
  decide

/-! ## Part 9: Exact `ℤ[√5]` Width-8 Interior Witness at `p = 5` and All-`β` Strict Sub-Fourier / Sub-Plateau Bounds -/

/-- Exact arithmetic in `ℤ[√5]` represented as pairs `(a, b)` for `a + b√5`. -/
abbrev Z5 := ℤ × ℤ

def z5_add (x y : Z5) : Z5 := (x.1 + y.1, x.2 + y.2)
def z5_mul (x y : Z5) : Z5 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def z5_sq  (x : Z5) : Z5 := z5_mul x x

def w5_X40 : Array (Array Z5) := #[
  #[(0, 0), (10, -10), (20, 0), (-20, 0), (-10, 10)],
  #[(-40, 0), (40, 0), (80, -40), (80, -40), (40, 0)],
  #[(-40, 0), (200, -80), (40, 0), (-520, 240), (-80, 40)],
  #[(-20, 0), (-20, 0), (20, 0), (20, 0), (0, -20)],
  #[(-20, 0), (100, -40), (20, 0), (40, -20), (60, -40)],
  #[(20, 0), (20, 0), (20, 0), (20, 0), (20, 0)],
  #[(-20, 0), (-20, 0), (-40, 20), (20, 0), (-40, 20)],
  #[(15, 0), (-5, -10), (25, 0), (30, 5), (-15, -20)]
]

def w5_Y40 : Array (Array Z5) := #[
  #[(-20, 0), (-10, 10), (0, 0), (10, -10), (20, 0)],
  #[(-80, 40), (-40, 0), (40, 0), (-40, 0), (-80, 40)],
  #[(-160, 80), (280, -120), (320, -160), (560, -240), (400, -160)],
  #[(20, 4), (0, -16), (-20, 4), (-20, 4), (20, 4)],
  #[(-40, 20), (-20, 0), (-100, 40), (20, 0), (-60, 40)],
  #[(20, 0), (20, 0), (20, 0), (20, 0), (20, 0)],
  #[(-20, 0), (40, -20), (20, 0), (20, 0), (40, -20)],
  #[(10, 15), (-35, -10), (-5, 10), (-25, 0), (5, 10)]
]

def w5_V160 : Array (Array Z5) := #[
  #[(0, -32), (35, 15), (18, 8), (-200, 0), (60, 28), (-160, 0), (40, 0), (2688, -1152)],
  #[(80, 16), (-15, -5), (-7, -3), (100, 20), (0, 0), (170, -70), (40, 40), (-1792, 768)],
  #[(-80, -16), (-15, -5), (18, 8), (0, 40), (-60, -28), (-10, 30), (40, 0), (1408, -640)],
  #[(0, 32), (35, 15), (18, 8), (0, -40), (-40, -16), (-10, -30), (-60, -20), (-512, 256)],
  #[(0, 0), (-40, -20), (-47, -21), (100, -20), (40, 16), (170, 70), (-60, -20), (-1792, 768)]
]

def w5_getX (j : Fin 8) (a : Fin 5) : Z5 := (w5_X40.getD j.val #[]).getD a.val (0, 0)
def w5_getY (j : Fin 8) (b : Fin 5) : Z5 := (w5_Y40.getD j.val #[]).getD b.val (0, 0)
def w5_getV (c : Fin 5) (j : Fin 8) : Z5 := (w5_V160.getD c.val #[]).getD j.val (0, 0)

def w5_eval256000 (a b c : Fin 5) : Z5 :=
  (List.finRange 8).foldl
    (fun acc j => z5_add acc (z5_mul (w5_getV c j) (z5_sq (z5_add (w5_getX j a) (w5_getY j b)))))
    (0, 0)

/-- Exact verification of all 125 modular-addition equations for `W^*_bal ∈ W_0(5, 8) ⊆ W_0^1(5, 8)`
    over `ℤ[√5]` (scaled by `160 * 40² = 256000`). -/
theorem p5_width8_exact_fit :
    ∀ a b c : Fin 5, w5_eval256000 a b c = (if a + b = c then (256000, 0) else (0, 0)) := by
  decide

/-- Exact `ℤ[√5]` squared norm numerator over denominator `25600`:
    `16 * (∑ X40² + ∑ Y40²) + ∑ V160² = 80 * (819277, -359586)`. -/
def w5_norm_sq_25600 : Z5 :=
  let sX := (List.finRange 8).foldl (fun acc j =>
    (List.finRange 5).foldl (fun a2 x => z5_add a2 (z5_sq (w5_getX j x))) acc) (0, 0)
  let sY := (List.finRange 8).foldl (fun acc j =>
    (List.finRange 5).foldl (fun a2 y => z5_add a2 (z5_sq (w5_getY j y))) acc) (0, 0)
  let sV := (List.finRange 5).foldl (fun acc c =>
    (List.finRange 8).foldl (fun a2 j => z5_add a2 (z5_sq (w5_getV c j))) acc) (0, 0)
  z5_add (16 * (sX.1 + sY.1), 16 * (sX.2 + sY.2)) sV

theorem p5_width8_norm_sq_exact :
    w5_norm_sq_25600 = (80 * 819277, 80 * (-359586)) := by
  decide

/-- Strict interiority `‖W^*_bal‖² < R_5² = (1 + √(451/10))²` in `ℝ`:
    consequently `‖W^*_bal‖ < R_5 < R̃(β)` for EVERY `β > 0`. -/
theorem p5_width8_norm_lt_R5 :
    ((819277 : ℝ) - 359586 * Real.sqrt 5) / 320 < (1 + Real.sqrt (451 / 10)) ^ 2 := by
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h45_lo : (6.715 : ℝ) < Real.sqrt (451 / 10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : ((819277 : ℝ) - 359586 * Real.sqrt 5) / 320 < 48 := by nlinarith
  have h2 : (48 : ℝ) < (1 + Real.sqrt (451 / 10)) ^ 2 := by nlinarith
  linarith

/-- Sharp centered dead-unit padding of `W^*_bal` (`λ_1 = 45`) strictly beats `λ_CE(w^{F,β}_9) = 48`
    at `H = 9` (`47 < 48`) and strictly beats the submersion plateau `50` at `H = 10` (`49 < 50`). -/
theorem p5_width8_sub_fourier_and_sub_plateau :
    (45 : ℚ) + 1 * ((5 - 1 : ℚ) / 2) < (rank_ce_wF 5 : ℚ) / 2 ∧
    (45 : ℚ) + 2 * ((5 - 1 : ℚ) / 2) < (5 ^ 2 * (5 - 1) : ℚ) / 2 := by
  unfold rank_ce_wF
  norm_num

/-! ## Cartier certificate and the finite chamber formula -/

/-- Four iterated trace rows from the sparse coefficient computation. -/
def traceRows : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 2, 1, 1; 1, 1, 0, 2; 2, 0, 2, 0; 2, 2, 1, 0]

theorem traceRows_det : traceRows.det = 2 ∧ traceRows.det % 3 ≠ 0 := by
  have h : traceRows.det = 2 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide
  exact ⟨h, by rw [h]; decide⟩

/-- The two powers on the radial variable in the Fourier computation. -/
theorem p5_radial_exponents (s : ℕ) :
    ((4 * s : ℤ) - 1 - 4 = -1 ↔ s = 1) ∧
    (2 ≤ s → 3 ≤ (4 * s : ℤ) - 1 - 4) ∧ (96 + 4 : ℚ) / 2 = 50 := by
  refine ⟨by omega, by omega, by norm_num⟩

/-- Eliminating the per-unit scale has exactly zero residual power. -/
theorem ce_projective_density (p : ℕ) (hp : 1 ≤ p) :
    (2 * p - 1 : ℕ) - 1 = 2 * (p - 1) := by omega

/-- An interior nonnegative combination lies on the least-cost face iff it
uses no rays with positive excess. Includes rays parallel to the time slice. -/
theorem chamber_face {ι : Type*} [Fintype ι] (rate : ℚ) (a b c : ι → ℚ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, rate * a i ≤ b i) :
    (∑ i, c i * b i) = rate * (∑ i, c i * a i) ↔
      ∀ i, c i = 0 ∨ b i = rate * a i := by
  have he : (∑ i, c i * (b i - rate * a i)) =
      (∑ i, c i * b i) - rate * (∑ i, c i * a i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← sub_eq_zero, ← he, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hc i) (sub_nonneg.mpr (h i)))]
  simp [mul_eq_zero, sub_eq_zero]

open scoped Classical

/-- Threshold products in the integer formula count exactly the numerator
of the first occupied cost, including the case that it equals the cap. -/
theorem chamber_threshold_count {ι : Type*} [Fintype ι] (active : ι → Prop)
    (cost : ι → ℕ) (k cap : ℕ) (hcap : k ≤ cap)
    (hle : ∀ i, active i → k ≤ cost i) (hit : ∃ i, active i ∧ cost i = k) :
    (Finset.range cap |>.filter fun j => ∀ i, active i → j < cost i).card = k := by
  classical
  obtain ⟨x, hx, ex⟩ := hit
  suffices (Finset.range cap |>.filter fun j => ∀ i, active i → j < cost i) = Finset.range k by
    rw [this, Finset.card_range]
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun e => ex ▸ e.2 x hx,
    fun e => ⟨lt_of_lt_of_le e hcap, fun i hi => lt_of_lt_of_le e (hle i hi)⟩⟩

/-- The dual threshold count selects the greatest number of tied rays. -/
theorem chamber_tie_count {ι : Type*} [Fintype ι] (first : ι → Prop)
    (ties : ι → ℕ) (m n : ℕ) (hm : m ≤ n)
    (hle : ∀ i, first i → ties i ≤ m) (hit : ∃ i, first i ∧ ties i = m) :
    (Finset.range n |>.filter fun j => ∃ i, first i ∧ j < ties i).card = m := by
  classical
  obtain ⟨x, hx, ex⟩ := hit
  suffices (Finset.range n |>.filter fun j => ∃ i, first i ∧ j < ties i) = Finset.range m by
    rw [this, Finset.card_range]
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, i, hi, h⟩
    exact lt_of_lt_of_le h (hle i hi)
  · intro h
    exact ⟨lt_of_lt_of_le h hm, x, hx, by rwa [ex]⟩

#print axioms traceRows_det
#print axioms p5_radial_exponents
#print axioms ce_projective_density
#print axioms chamber_face
#print axioms chamber_threshold_count
#print axioms chamber_tie_count
#print axioms M_p5_2x_e1_quad
#print axioms M_p5_line_2x_coeffs

#print axioms D_u0_invertible
#print axioms delta_u0_mode_zero
#print axioms rank_ce_add_nullity
#print axioms lambda_ce_nonres
#print axioms lambda_ce_res
#print axioms p3_ce_submersive
#print axioms p5_ce_one_unit_ceiling
#print axioms coker_dim_ce_nonres
#print axioms coker_dim_ce_res
#print axioms d_sub_ce_mul_ge_coker
#print axioms evalNet_cubic_scale
#print axioms pullback_radius_iff
#print axioms pullback_radius_tendsto_atTop
#print axioms pullback_factor_gt_one
#print axioms global_plateau_exponent_lt_half
#print axioms quadratic_neg_rpow_bound
#print axioms quad_feature_leading_coeff
#print axioms finite_image_ball_stabilization
#print axioms p3_width3_centered
#print axioms p3_width3_exact_fit
#print axioms centered_sub_fourier_from_width_deficit
#print axioms ce_dead_unit_lt_mse
#print axioms s0_ce_exact_nonres
#print axioms s0_ce_res_below_plateau
#print axioms local_plateau_exponent_lt_half
#print axioms local_plateau_lt_global
#print axioms p5_coker4_annihilates
#print axioms p5_coker4_indep
#print axioms p5_H10_submersion_witness
#print axioms p5_H10_corank1_witness
#print axioms M_p5_line_matches_int
#print axioms M_p5_line_det
#print axioms p3_width3_centered_rank_18
#print axioms p5_width8_exact_fit
#print axioms p5_width8_norm_sq_exact
#print axioms p5_width8_norm_lt_R5
#print axioms p5_width8_sub_fourier_and_sub_plateau

end MAIS_O65

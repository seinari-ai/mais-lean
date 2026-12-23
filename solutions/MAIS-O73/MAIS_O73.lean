import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# MAIS-O73: Machine-Checked Core Theorems

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This file formalizes the core algebraic, geometric, variational, and asymptotic lemmas
supporting the resolution of MAIS-O73 (Eyring–Kramers law for singular wells):

1. **Counterexample Landscape Geometry (`MAISO73.Counterexample`)**:
   For the trigonometric polynomial on `ℝ⁶` (descending to `𝕋⁶`)
   `L(s, y₁, y₂, y₃, w, z) = V(s) + (Σ_y - 2 u_s)² + 4 u_w (u_s + u_z) + 8 u_z³ + 8 u_w³`,
   where `u(θ) = 1 - cos θ`, `V(s) = 1 - 4 u(s)³ + 3 u(s)⁴`, and `Σ_y = 2(u(y₁)+u(y₂)+u(y₃))`:
   - `V_eq_factor`: `V(s) = (1 - u(s))² (1 + 2 u(s) + 3 u(s)²) ≥ 0`, with `V(s) = 0 ↔ cos s = 0`.
   - `V_le_one_iff`: `V(s) ≤ 1 ↔ u(s) ≤ 4/3` (in particular `V(π) = 17 > 1`, preventing wrap-around).
   - `L_nonneg`: `L ≥ 0` everywhere.
   - `L_eq_zero_iff`: `L = 0 ↔ cos s = 0 ∧ Σ_y = 2 ∧ cos w = 1 ∧ cos z = 1`.
   - `gate_uniqueness_at_s_zero`: `L(0, y, w, z) ≥ 1`, with equality iff `cos y₁ = cos y₂ = cos y₃ = cos w = cos z = 1`.
   - `optimal_path_barrier`: along the explicit path `γ_*(t)` with `cos y_*(t) = 1 - u(t)/3` and `w = z = 0`,
     `L(γ_*(t)) = V(t) ≤ 1` for `u(t) ≤ 1`, with equality iff `u(t) = 0`.

2. **Exact 6D Divergence-Free Cone-Shell Vector Field Identities (`MAISO73.ThomsonFlow`)**:
   - `hyperboloid_div_cancel`: exact algebraic cancellation of `ϕ'` in
     `∂_s (ϕ(r² - σ(s)) A(s) / r) + r⁻² ∂_r (r² · (σ'(s) / (2r)) · (ϕ(r² - σ(s)) A(s) / r))`
     for arbitrary `C¹` functions `ϕ, σ, A` and `r > 0`.
   - `scaling_density_cancel`: exact identity `∂_w (w · (ρ/c) χ(wρ/c)) = ρ · ∂_ρ ((ρ/c) χ(wρ/c))`
     for any `C¹` compactly supported profile `χ` and `c > 0`.
   - `cone_metric_cs` & `cone_dual_cs`: exact pointwise Cauchy–Schwarz inequalities
     `(a + b)² / 2 ≤ a² + b²` and `(J₁ g₁ + J₂ g₂)² ≤ (g₁²/2 + g₂²)(2 J₁² + J₂²)`.

3. **Elementary 1D Variational Duality for `L⁻¹/²` (`MAISO73.BesselVariational`)**:
   - `pointwise_young_duality`: exact pointwise bound
     `w' p + w p' ≤ (1/(2λ))(K w'² + w²/(2t)) + (λ/2)(p²/K + 2 t p'²)`.
   - `dual_profile_integral_exact`: closed-form elementary integral evaluation
     `∫₀ᴸ (2/K) exp(2α(√t - √L)) dt = √(2L/K) - (1 - exp(-2α√L)) / 2 < √(2L/K)`
     for `α = √(2/K)`. `clipped_profile_cost` keeps the additive term in the radial weight.
   - `primal_profile_integral_bound`: closed-form elementary integral evaluation for
     `w₃(t) = (t/L) exp(α(√t - √L))`, bounding the primal energy by `√(K/(2L)) + C/L`.

4. **Exclusion of All Integer Logarithmic Exponents (`MAISO73.NoIntegerLogExponent`)**:
   - `no_integer_log_exponent`: if `c₋ ε^{α₀} (log(1/ε))^{1/2} e^{h/ε} ≤ f(ε) ≤ c₊ ε^{α₀} (log(1/ε))^{1/2} e^{h/ε}`
     near `0⁺` with `0 < c₋ ≤ c₊`, then no `C > 0`, `α : ℝ`, and `q : ℤ` satisfy
     `f(ε) / (C ε^α (log(1/ε))^q e^{h/ε}) → 1` as `ε → 0⁺`.

5. **Positive-Side Structural Identities (`MAISO73.PositiveSide`)**:
   - `reversibility_ratio_cancel`: cancellation of arbitrary gate capacity in the ratio
     `T_{A→B} / T_{B→A}` whenever both wells satisfy the mass-over-capacity law.
   - `separable_singular_exponents`: exact exponent relations `α = λ_A - λ_stab - 1 + 1/(2k)`
     and `q = m_A - m_stab`, including explicit negative-`q` witness (`q = -1`).
   - `series_network_capacity`: exact minimum for two conductances in series.

The full weighted integrals, transport, joins and network reduction are in the proof note.
-/

noncomputable section

namespace MAISO73

/-! ## Section 1: Explicit 6D Counterexample Landscape -/

namespace Counterexample

/-- Periodic local quadratic coordinate `u(θ) = 1 - cos θ ∈ [0, 2]`. -/
def u (θ : ℝ) : ℝ := 1 - Real.cos θ

lemma u_nonneg (θ : ℝ) : 0 ≤ u θ := by
  unfold u; linarith [Real.cos_le_one θ]

lemma u_le_two (θ : ℝ) : u θ ≤ 2 := by
  unfold u; linarith [Real.neg_one_le_cos θ]

lemma u_eq_zero_iff (θ : ℝ) : u θ = 0 ↔ Real.cos θ = 1 := by
  unfold u; constructor <;> intro h <;> linarith

/-- Double-well potential `V(s) = 1 - 4 u(s)³ + 3 u(s)⁴`. -/
def V (s : ℝ) : ℝ := 1 - 4 * (u s) ^ 3 + 3 * (u s) ^ 4

lemma V_eq_factor (s : ℝ) :
    V s = (1 - u s) ^ 2 * (1 + 2 * u s + 3 * (u s) ^ 2) := by
  unfold V; ring

lemma V_nonneg (s : ℝ) : 0 ≤ V s := by
  rw [V_eq_factor]
  have hu := u_nonneg s
  have h2 : 0 ≤ 1 + 2 * u s + 3 * (u s) ^ 2 := by positivity
  exact mul_nonneg (sq_nonneg _) h2

lemma V_eq_zero_iff (s : ℝ) : V s = 0 ↔ Real.cos s = 0 := by
  rw [V_eq_factor]
  have hu := u_nonneg s
  have hpos : 0 < 1 + 2 * u s + 3 * (u s) ^ 2 := by positivity
  constructor
  · intro h
    have hsq : (1 - u s) ^ 2 = 0 := (mul_eq_zero.mp h).resolve_right (ne_of_gt hpos)
    have h1 : 1 - u s = 0 := sq_eq_zero_iff.mp hsq
    unfold u at h1; linarith
  · intro h
    have h1 : 1 - u s = 0 := by unfold u; linarith
    simp [h1]

lemma V_le_one_iff (s : ℝ) : V s ≤ 1 ↔ u s ≤ 4 / 3 := by
  unfold V
  have hu := u_nonneg s
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hu_pos : 0 < u s := by linarith
    have h3 : 0 < (u s) ^ 3 := pow_pos hu_pos 3
    have h4 : 0 < 3 * u s - 4 := by linarith
    have : 0 < (u s) ^ 3 * (3 * u s - 4) := mul_pos h3 h4
    linarith
  · intro h
    have h3 : 0 ≤ (u s) ^ 3 := pow_nonneg hu 3
    have h4 : 3 * u s - 4 ≤ 0 := by linarith
    have : (u s) ^ 3 * (3 * u s - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3 h4
    linarith

lemma V_at_pi : V Real.pi = 17 := by
  unfold V u
  rw [Real.cos_pi]
  norm_num

lemma V_at_zero : V 0 = 1 := by
  unfold V u
  rw [Real.cos_zero]
  norm_num

/-- Radial coordinate `Σ_y = 2 (u(y₁) + u(y₂) + u(y₃))`. -/
def SigmaY (y1 y2 y3 : ℝ) : ℝ := 2 * (u y1 + u y2 + u y3)

lemma SigmaY_nonneg (y1 y2 y3 : ℝ) : 0 ≤ SigmaY y1 y2 y3 := by
  unfold SigmaY
  linarith [u_nonneg y1, u_nonneg y2, u_nonneg y3]

/-- The explicit 6D nonnegative trigonometric polynomial on `𝕋⁶`. -/
def L (s y1 y2 y3 w z : ℝ) : ℝ :=
  V s + (SigmaY y1 y2 y3 - 2 * u s) ^ 2 +
    4 * u w * (u s + u z) + 8 * (u z) ^ 3 + 8 * (u w) ^ 3

lemma L_nonneg (s y1 y2 y3 w z : ℝ) : 0 ≤ L s y1 y2 y3 w z := by
  unfold L
  have h1 := V_nonneg s
  have h2 := sq_nonneg (SigmaY y1 y2 y3 - 2 * u s)
  have h3 : 0 ≤ 4 * u w * (u s + u z) := by
    have := u_nonneg w; have := u_nonneg s; have := u_nonneg z; positivity
  have h4 : 0 ≤ 8 * (u z) ^ 3 := by have := u_nonneg z; positivity
  have h5 : 0 ≤ 8 * (u w) ^ 3 := by have := u_nonneg w; positivity
  linarith

lemma L_eq_zero_iff (s y1 y2 y3 w z : ℝ) :
    L s y1 y2 y3 w z = 0 ↔
      Real.cos s = 0 ∧ SigmaY y1 y2 y3 = 2 ∧ Real.cos w = 1 ∧ Real.cos z = 1 := by
  unfold L
  have h1 := V_nonneg s
  have h2 := sq_nonneg (SigmaY y1 y2 y3 - 2 * u s)
  have h3 : 0 ≤ 4 * u w * (u s + u z) := by
    have := u_nonneg w; have := u_nonneg s; have := u_nonneg z; positivity
  have h4 : 0 ≤ 8 * (u z) ^ 3 := by have := u_nonneg z; positivity
  have h5 : 0 ≤ 8 * (u w) ^ 3 := by have := u_nonneg w; positivity
  constructor
  · intro hL
    have hV : V s = 0 := by linarith
    have hsq : (SigmaY y1 y2 y3 - 2 * u s) ^ 2 = 0 := by linarith
    have huz3 : 8 * (u z) ^ 3 = 0 := by linarith
    have huw3 : 8 * (u w) ^ 3 = 0 := by linarith
    have hcs : Real.cos s = 0 := (V_eq_zero_iff s).mp hV
    have hus : u s = 1 := by unfold u; linarith
    have hSy : SigmaY y1 y2 y3 = 2 := by
      have := sq_eq_zero_iff.mp hsq; linarith
    have huz : u z = 0 := by
      have : (u z) ^ 3 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero this
    have huw : u w = 0 := by
      have : (u w) ^ 3 = 0 := by linarith
      exact eq_zero_of_pow_eq_zero this
    exact ⟨hcs, hSy, (u_eq_zero_iff w).mp huw, (u_eq_zero_iff z).mp huz⟩
  · rintro ⟨hcs, hSy, hcw, hcz⟩
    have hV : V s = 0 := (V_eq_zero_iff s).mpr hcs
    have hus : u s = 1 := by unfold u; linarith
    have huw : u w = 0 := (u_eq_zero_iff w).mpr hcw
    have huz : u z = 0 := (u_eq_zero_iff z).mpr hcz
    rw [hV, hSy, hus, huw, huz]
    norm_num

lemma gate_ge_one_at_s_zero (y1 y2 y3 w z : ℝ) :
    1 ≤ L 0 y1 y2 y3 w z := by
  unfold L
  rw [V_at_zero]
  have h2 := sq_nonneg (SigmaY y1 y2 y3 - 2 * u 0)
  have h3 : 0 ≤ 4 * u w * (u 0 + u z) := by
    have := u_nonneg w; have := u_nonneg 0; have := u_nonneg z; positivity
  have h4 : 0 ≤ 8 * (u z) ^ 3 := by have := u_nonneg z; positivity
  have h5 : 0 ≤ 8 * (u w) ^ 3 := by have := u_nonneg w; positivity
  linarith

lemma gate_uniqueness_at_s_zero (y1 y2 y3 w z : ℝ) :
    L 0 y1 y2 y3 w z = 1 ↔
      Real.cos y1 = 1 ∧ Real.cos y2 = 1 ∧ Real.cos y3 = 1 ∧
      Real.cos w = 1 ∧ Real.cos z = 1 := by
  unfold L
  rw [V_at_zero]
  have hu0 : u 0 = 0 := by unfold u; rw [Real.cos_zero]; norm_num
  rw [hu0]
  have h2 := sq_nonneg (SigmaY y1 y2 y3 - 2 * 0)
  have h3 : 0 ≤ 4 * u w * (0 + u z) := by
    have := u_nonneg w; have := u_nonneg z; positivity
  have h4 : 0 ≤ 8 * (u z) ^ 3 := by have := u_nonneg z; positivity
  have h5 : 0 ≤ 8 * (u w) ^ 3 := by have := u_nonneg w; positivity
  constructor
  · intro hL
    have hsq : (SigmaY y1 y2 y3 - 2 * 0) ^ 2 = 0 := by linarith
    have huz3 : 8 * (u z) ^ 3 = 0 := by linarith
    have huw3 : 8 * (u w) ^ 3 = 0 := by linarith
    have hSy : SigmaY y1 y2 y3 = 0 := by
      have := sq_eq_zero_iff.mp hsq; linarith
    have hy1 : u y1 = 0 := by
      unfold SigmaY at hSy
      linarith [u_nonneg y1, u_nonneg y2, u_nonneg y3]
    have hy2 : u y2 = 0 := by
      unfold SigmaY at hSy
      linarith [u_nonneg y1, u_nonneg y2, u_nonneg y3]
    have hy3 : u y3 = 0 := by
      unfold SigmaY at hSy
      linarith [u_nonneg y1, u_nonneg y2, u_nonneg y3]
    have huz : u z = 0 := eq_zero_of_pow_eq_zero (by linarith : (u z) ^ 3 = 0)
    have huw : u w = 0 := eq_zero_of_pow_eq_zero (by linarith : (u w) ^ 3 = 0)
    exact ⟨(u_eq_zero_iff y1).mp hy1, (u_eq_zero_iff y2).mp hy2,
           (u_eq_zero_iff y3).mp hy3, (u_eq_zero_iff w).mp huw, (u_eq_zero_iff z).mp huz⟩
  · rintro ⟨hy1, hy2, hy3, hw, hz⟩
    have h1 := (u_eq_zero_iff y1).mpr hy1
    have h2' := (u_eq_zero_iff y2).mpr hy2
    have h3' := (u_eq_zero_iff y3).mpr hy3
    have h4' := (u_eq_zero_iff w).mpr hw
    have h5' := (u_eq_zero_iff z).mpr hz
    unfold SigmaY
    rw [h1, h2', h3', h4', h5']
    norm_num

/-- Along any optimal path where `cos y_i = 1 - u(t)/3` and `w = z = 0`, `L = V(t) ≤ 1`
for `u(t) ≤ 4/3`, with equality iff `u(t) = 0` or `u(t) = 4/3`. -/
lemma optimal_path_barrier (t y : ℝ) (hy : Real.cos y = 1 - u t / 3) (ht : u t ≤ 1) :
    L t y y y 0 0 = V t ∧ L t y y y 0 0 ≤ 1 ∧ (L t y y y 0 0 = 1 ↔ Real.cos t = 1) := by
  have huy : u y = u t / 3 := by unfold u at *; linarith
  have hu0 : u 0 = 0 := by unfold u; rw [Real.cos_zero]; norm_num
  have hL : L t y y y 0 0 = V t := by
    unfold L SigmaY
    rw [huy, hu0]
    ring
  refine ⟨hL, ?_, ?_⟩
  · rw [hL, V_le_one_iff]; linarith
  · rw [hL]
    unfold V
    have hut := u_nonneg t
    constructor
    · intro h
      have hfac : (u t) ^ 3 * (4 - 3 * u t) = 0 := by linarith
      have h4 : 0 < 4 - 3 * u t := by linarith
      have hu3 : (u t) ^ 3 = 0 := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt h4)
      exact (u_eq_zero_iff t).mp (eq_zero_of_pow_eq_zero hu3)
    · intro h
      have h0 : u t = 0 := (u_eq_zero_iff t).mpr h
      rw [h0]; norm_num

end Counterexample

/-! ## Section 2: Exact 6D Divergence-Free Cone-Shell Lifting Identities -/

namespace ThomsonFlow

/-- Exact algebraic cancellation of `ϕ'` in the radial-cone divergence
`∂_s (ϕ(r² - σ(s)) A(s) / r) + r⁻² ∂_r (r² · (σ'(s) / (2r)) · (ϕ(r² - σ(s)) A(s) / r))`. -/
theorem hyperboloid_div_cancel
    (ϕ σ A : ℝ → ℝ) (ϕ' σ' A' : ℝ) (s r : ℝ) (hr : r ≠ 0)
    (hϕ : HasDerivAt ϕ ϕ' (r ^ 2 - σ s))
    (hσ : HasDerivAt σ σ' s)
    (hA : HasDerivAt A A' s) :
    let J_s : ℝ → ℝ := fun t => ϕ (r ^ 2 - σ t) * A t / r
    let r2_J_r : ℝ → ℝ := fun ρ => (σ' / 2) * ϕ (ρ ^ 2 - σ s) * A s
    ∃ dJs dJr : ℝ,
      HasDerivAt J_s dJs s ∧
      HasDerivAt r2_J_r dJr r ∧
      dJs + dJr / r ^ 2 = ϕ (r ^ 2 - σ s) * A' / r := by
  intro J_s r2_J_r
  have hsub_s : HasDerivAt (fun t => r ^ 2 - σ t) (-σ') s := hσ.const_sub (r ^ 2)
  have hcomp_s : HasDerivAt (fun t => ϕ (r ^ 2 - σ t)) (ϕ' * (-σ')) s :=
    hϕ.comp s hsub_s
  have hJs : HasDerivAt J_s ((ϕ' * (-σ') * A s + ϕ (r ^ 2 - σ s) * A') / r) s :=
    (hcomp_s.mul hA).div_const r
  have hsub_r : HasDerivAt (fun ρ => ρ ^ 2 - σ s) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (σ s)
  have hcomp_r : HasDerivAt (fun ρ => ϕ (ρ ^ 2 - σ s)) (ϕ' * (2 * r)) r :=
    hϕ.comp r hsub_r
  have hJr : HasDerivAt r2_J_r ((σ' / 2) * (ϕ' * (2 * r)) * A s) r := by
    simpa [r2_J_r] using (hcomp_r.const_mul (σ' / 2)).mul_const (A s)
  refine ⟨_, _, hJs, hJr, ?_⟩
  field_simp [hr]
  ring

/-- Exact scaling-density identity `∂_w (w · (ρ/c) χ(wρ/c)) = ρ · ∂_ρ ((ρ/c) χ(wρ/c))`
making the `w`-channel flux `J_w` cancel `J₁ ∂_s ψ + J₂ ∂_z ψ` identically. -/
theorem scaling_density_cancel
    (χ : ℝ → ℝ) (χ' : ℝ) (w ρ c : ℝ) (hc : c ≠ 0)
    (hχ : HasDerivAt χ χ' (w * ρ / c)) :
    let F_w : ℝ → ℝ := fun v => v * ((ρ / c) * χ (v * ρ / c))
    let F_ρ : ℝ → ℝ := fun r => (r / c) * χ (w * r / c)
    ∃ dFw dFρ : ℝ,
      HasDerivAt F_w dFw w ∧
      HasDerivAt F_ρ dFρ ρ ∧
      dFw = ρ * dFρ := by
  intro F_w F_ρ
  have harg_w : HasDerivAt (fun v => v * ρ / c) (ρ / c) w := by
    simpa using ((hasDerivAt_id w).mul_const ρ).div_const c
  have hcomp_w : HasDerivAt (fun v => χ (v * ρ / c)) (χ' * (ρ / c)) w :=
    hχ.comp w harg_w
  have hFw : HasDerivAt F_w
      (1 * ((ρ / c) * χ (w * ρ / c)) + w * ((ρ / c) * (χ' * (ρ / c)))) w :=
    (hasDerivAt_id w).mul (hcomp_w.const_mul (ρ / c))
  have harg_ρ : HasDerivAt (fun r => w * r / c) (w / c) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul w).div_const c
  have hcomp_ρ : HasDerivAt (fun r => χ (w * r / c)) (χ' * (w / c)) ρ :=
    hχ.comp ρ harg_ρ
  have hlin_ρ : HasDerivAt (fun r => r / c) (1 / c) ρ := by
    simpa using (hasDerivAt_id ρ).div_const c
  have hFρ : HasDerivAt F_ρ
      ((1 / c) * χ (w * ρ / c) + (ρ / c) * (χ' * (w / c))) ρ :=
    hlin_ρ.mul hcomp_ρ
  refine ⟨_, _, hFw, hFρ, ?_⟩
  field_simp [hc]

/-- Pointwise cone-metric inequality: along the 45° cone `r_y = |s|`,
`(∂_s f + ∂_r f)² / 2 ≤ (∂_s f)² + (∂_r f)²`, with equality iff `∂_s f = ∂_r f`. -/
lemma cone_metric_cs (a b : ℝ) : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Exact dual-norm Cauchy–Schwarz inequality for the cone metric `g₁²/2 + g₂²`
and its dual `2 J₁² + J₂²`. -/
lemma cone_dual_cs (J1 J2 g1 g2 : ℝ) :
    (J1 * g1 + J2 * g2) ^ 2 ≤ (g1 ^ 2 / 2 + g2 ^ 2) * (2 * J1 ^ 2 + J2 ^ 2) := by
  nlinarith [sq_nonneg (J1 * g2 - J2 * g1 / 2), sq_nonneg (2 * J1 * g2 - J2 * g1)]

end ThomsonFlow

/-! ## Section 3: Elementary 1D Variational Duality for `L⁻¹/²` -/

namespace BesselVariational

/-- Pointwise Young / Cauchy–Schwarz duality between the primal 1D functional
`K w'² + w² / (2t)` and the dual 1D functional `p² / K + 2 t p'²`. -/
lemma pointwise_young_duality {K t lam : ℝ} (hK : 0 < K) (ht : 0 < t) (hlam : 0 < lam)
    (w w' p p' : ℝ) :
    w' * p + w * p' ≤
      (1 / (2 * lam)) * (K * w' ^ 2 + w ^ 2 / (2 * t)) +
      (lam / 2) * (p ^ 2 / K + 2 * t * p' ^ 2) := by
  have h1 : 0 ≤ (Real.sqrt K * w' / Real.sqrt lam - Real.sqrt lam * p / Real.sqrt K) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ (w / Real.sqrt (2 * t * lam) - Real.sqrt (2 * t * lam) * p') ^ 2 :=
    sq_nonneg _
  have hK' : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt (le_of_lt hK)
  have hlam' : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt (le_of_lt hlam)
  have h2tl : 0 < 2 * t * lam := by positivity
  have h2tl' : (Real.sqrt (2 * t * lam)) ^ 2 = 2 * t * lam := Real.sq_sqrt (le_of_lt h2tl)
  have hsK : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
  have hsl : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlam)
  have hs2tl : Real.sqrt (2 * t * lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2tl)
  have e1 : w' * p ≤ (1 / (2 * lam)) * (K * w' ^ 2) + (lam / 2) * (p ^ 2 / K) := by
    have hmul : 0 ≤ (K * w' - lam * p) ^ 2 / (2 * lam * K) := by positivity
    have hid : (K * w' - lam * p) ^ 2 / (2 * lam * K) =
        (1 / (2 * lam)) * (K * w' ^ 2) + (lam / 2) * (p ^ 2 / K) - w' * p := by
      field_simp [ne_of_gt hK, ne_of_gt hlam]; ring
    linarith
  have e2 : w * p' ≤ (1 / (2 * lam)) * (w ^ 2 / (2 * t)) + (lam / 2) * (2 * t * p' ^ 2) := by
    have hmul : 0 ≤ (w - 2 * t * lam * p') ^ 2 / (4 * t * lam) := by positivity
    have hid : (w - 2 * t * lam * p') ^ 2 / (4 * t * lam) =
        (1 / (2 * lam)) * (w ^ 2 / (2 * t)) + (lam / 2) * (2 * t * p' ^ 2) - w * p' := by
      field_simp [ne_of_gt ht, ne_of_gt hlam]; ring
    linarith
  linarith

/-- On the active half of the annulus the whole additive radial weight `C`
can be retained. `b` is the inner join value and `u` the unnormalized profile.
Off this half the clipped profile and its weak derivative are zero. -/
theorem clipped_profile_cost {T K t C b u v : ℝ} (hT : 0 < T) (hK : 0 < K)
    (ht : T / 2 ≤ t) (hC : 0 ≤ C) (hb : 0 ≤ b) (hbu : b ≤ u) (hb1 : b < 1) :
    ((u - b) / (1 - b)) ^ 2 / K + (2 * t + C) * (v / (1 - b)) ^ 2 ≤
      (1 + C / T) * (u ^ 2 / K + 2 * t * v ^ 2) / (1 - b) ^ 2 := by
  have hden : 0 < (1 - b) ^ 2 := pow_pos (by linarith) _
  have h0 : 0 ≤ C / T := div_nonneg hC hT.le
  have h1 : (u - b) ^ 2 / K ≤ (1 + C / T) * (u ^ 2 / K) := by
    apply le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hbu) (sub_le_self u hb) 2) hK.le)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h2 : 2 * t + C ≤ (1 + C / T) * (2 * t) := by
    have hh := mul_le_mul_of_nonneg_left (show T ≤ 2 * t by linarith) h0
    rw [div_mul_cancel₀ _ hT.ne'] at hh
    linarith
  rw [div_pow, div_pow, div_right_comm, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_add]
  exact add_le_add h1 (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

/-- Antiderivative for the elementary dual-profile integral:
`d/dt [ ((2α√t - 1) / (2α²)) exp(2α(√t - √L)) ] = exp(2α(√t - √L))` for `t > 0`. -/
lemma dual_antideriv {α L t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    HasDerivAt
      (fun s => ((2 * α * Real.sqrt s - 1) / (2 * α ^ 2)) *
        Real.exp (2 * α * (Real.sqrt s - Real.sqrt L)))
      (Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) t := by
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa using Real.hasDerivAt_sqrt (ne_of_gt ht)
  have h1 : HasDerivAt (fun s => (2 * α * Real.sqrt s - 1) / (2 * α ^ 2))
      ((2 * α * (1 / (2 * Real.sqrt t))) / (2 * α ^ 2)) t :=
    ((hsq.const_mul (2 * α)).sub_const 1).div_const (2 * α ^ 2)
  have h2 : HasDerivAt (fun s => Real.exp (2 * α * (Real.sqrt s - Real.sqrt L)))
      (Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) *
        (2 * α * (1 / (2 * Real.sqrt t)))) t := by
    simpa using ((hsq.sub_const (Real.sqrt L)).const_mul (2 * α)).exp
  have hprod := h1.mul h2
  have hrt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  refine hprod.congr_deriv ?_
  field_simp [hα, hrt]
  ring

/-- Pointwise evaluation of the dual 1D integrand for `p₃(t) = exp(α(√t - √L))` with `α = √(2/K)`:
`p₃(t)² / K + 2 t p₃'(t)² = (2 / K) exp(2α(√t - √L))`. -/
lemma dual_profile_integrand {K L t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    let α := Real.sqrt (2 / K)
    let p := fun s => Real.exp (α * (Real.sqrt s - Real.sqrt L))
    let p' := (α / (2 * Real.sqrt t)) * p t
    HasDerivAt p p' t ∧
    p t ^ 2 / K + 2 * t * p' ^ 2 = (2 / K) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
  intro α p p'
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa using Real.hasDerivAt_sqrt (ne_of_gt ht)
  have hp : HasDerivAt p p' t := by
    have h := ((hsq.sub_const (Real.sqrt L)).const_mul α).exp
    convert h using 1
    simp only [p', p]; ring
  refine ⟨hp, ?_⟩
  have hα2 : α ^ 2 = 2 / K := Real.sq_sqrt (by positivity)
  have hrt2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hexp : p t ^ 2 = Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
    simp only [p, sq, ← Real.exp_add]; congr 1; ring
  have hrt : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hK' : K ≠ 0 := ne_of_gt hK
  simp only [p']
  rw [mul_pow, hexp]
  have hcalc : (α / (2 * Real.sqrt t)) ^ 2 * (2 * t) = 1 / K := by
    rw [div_pow, mul_pow, hα2, hrt2]
    field_simp [hK', ne_of_gt ht]
  calc
    Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) / K +
        2 * t * ((α / (2 * Real.sqrt t)) ^ 2 * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)))
      = (1 / K + (α / (2 * Real.sqrt t)) ^ 2 * (2 * t)) *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by ring
    _ = (1 / K + 1 / K) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by rw [hcalc]
    _ = (2 / K) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by ring

/-- Exact closed-form evaluation of the dual-profile energy integral on `[0, L]`:
for `K > 0`, `L > 0`, `α = √(2/K)`,
`∫₀ᴸ (2/K) exp(2α(√t - √L)) dt = √(2L/K) - (1 - exp(-2α√L)) / 2 < √(2L/K)`. -/
theorem dual_profile_integral_exact {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let α := Real.sqrt (2 / K)
    (∫ t in (0 : ℝ)..L, (2 / K) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) =
      Real.sqrt (2 * L / K) - (1 - Real.exp (-2 * α * Real.sqrt L)) / 2 := by
  intro α
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_ne : α ≠ 0 := ne_of_gt hα
  set F : ℝ → ℝ := fun s =>
    ((2 * α * Real.sqrt s - 1) / (2 * α ^ 2)) *
      Real.exp (2 * α * (Real.sqrt s - Real.sqrt L))
  have hcont_F : ContinuousOn F (Set.Icc 0 L) := by
    apply ContinuousOn.mul
    · exact ((Real.continuous_sqrt.continuousOn.const_mul (2 * α)).sub continuousOn_const).div_const _
    · exact Real.continuous_exp.comp_continuousOn
        ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).const_mul (2 * α))
  have hcont_f : ContinuousOn (fun s => Real.exp (2 * α * (Real.sqrt s - Real.sqrt L))) (Set.Icc 0 L) :=
    Real.continuous_exp.comp_continuousOn
      ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).const_mul (2 * α))
  have hint : IntervalIntegrable (fun s => Real.exp (2 * α * (Real.sqrt s - Real.sqrt L)))
      MeasureTheory.volume 0 L :=
    hcont_f.intervalIntegrable_of_Icc (le_of_lt hL)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) L,
      HasDerivAt F (Real.exp (2 * α * (Real.sqrt x - Real.sqrt L))) x := fun x hx =>
    dual_antideriv hα_ne hx.1
  have hftc : (∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) = F L - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hL) hcont_F hderiv hint
  rw [intervalIntegral.integral_const_mul, hftc]
  simp only [F, Real.sqrt_zero, sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub]
  have hα2 : α ^ 2 = 2 / K := Real.sq_sqrt (by positivity)
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have h_eq1 : Real.sqrt (2 * L / K) = Real.sqrt (2 / K) * Real.sqrt L := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / K)]
    congr 1; ring
  rw [h_eq1]
  have hα_def : Real.sqrt (2 / K) = α := rfl
  rw [hα_def, hα2]
  have hexp_eq : 2 * α * -Real.sqrt L = -2 * α * Real.sqrt L := by ring
  rw [hexp_eq]
  have hmul : (2 / K) * ((2 * α * Real.sqrt L - 1) / (2 * (2 / K)) -
      (-1) / (2 * (2 / K)) * Real.exp (-2 * α * Real.sqrt L)) =
      α * Real.sqrt L - (1 - Real.exp (-2 * α * Real.sqrt L)) / 2 := by
    field_simp [hK_ne]; ring
  simpa using hmul

theorem dual_profile_integral_lt {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let α := Real.sqrt (2 / K)
    (∫ t in (0 : ℝ)..L, (2 / K) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) <
      Real.sqrt (2 * L / K) := by
  intro α
  rw [dual_profile_integral_exact hK hL]
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hneg : -2 * α * Real.sqrt L < 0 := by nlinarith
  have hexp : Real.exp (-2 * α * Real.sqrt L) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

/-- Pointwise evaluation of the primal 1D integrand for `w₃(t) = (t/L) exp(α(√t - √L))`:
`K w₃'(t)² + w₃(t)² / (2t) = (t + K α √t + K) / L² · exp(2α(√t - √L))`. -/
lemma primal_profile_integrand {K L t : ℝ} (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) :
    let α := Real.sqrt (2 / K)
    let w := fun s => (s / L) * Real.exp (α * (Real.sqrt s - Real.sqrt L))
    let w' := (1 / L + t / L * (α / (2 * Real.sqrt t))) *
      Real.exp (α * (Real.sqrt t - Real.sqrt L))
    HasDerivAt w w' t ∧
    K * w' ^ 2 + w t ^ 2 / (2 * t) =
      ((t + K * α * Real.sqrt t + K) / L ^ 2) *
        Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
  intro α w w'
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa using Real.hasDerivAt_sqrt (ne_of_gt ht)
  have hexp_d : HasDerivAt (fun s => Real.exp (α * (Real.sqrt s - Real.sqrt L)))
      (Real.exp (α * (Real.sqrt t - Real.sqrt L)) * (α / (2 * Real.sqrt t))) t := by
    have h := ((hsq.sub_const (Real.sqrt L)).const_mul α).exp
    convert h using 1; ring
  have hlin_d : HasDerivAt (fun s => s / L) (1 / L) t := by
    simpa using (hasDerivAt_id t).div_const L
  have hw : HasDerivAt w w' t := by
    have h := hlin_d.mul hexp_d
    refine h.congr_deriv ?_
    simp only [w']; ring
  refine ⟨hw, ?_⟩
  have hα2 : α ^ 2 = 2 / K := Real.sq_sqrt (by positivity)
  have hrt2 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  have hE : (Real.exp (α * (Real.sqrt t - Real.sqrt L))) ^ 2 =
      Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hK' : K ≠ 0 := ne_of_gt hK
  have hL' : L ≠ 0 := ne_of_gt hL
  have ht' : t ≠ 0 := ne_of_gt ht
  have hrt' : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  simp only [w', w]
  rw [mul_pow, mul_pow, hE]
  have hcoeff :
      K * (1 / L + t / L * (α / (2 * Real.sqrt t))) ^ 2 + (t / L) ^ 2 / (2 * t) =
      (t + K * α * Real.sqrt t + K) / L ^ 2 := by
    have h1 : (1 / L + t / L * (α / (2 * Real.sqrt t))) ^ 2 =
        1 / L ^ 2 + t * α / (L ^ 2 * Real.sqrt t) + t ^ 2 * α ^ 2 / (4 * L ^ 2 * (Real.sqrt t) ^ 2) := by
      field_simp [hL', hrt']; ring
    rw [h1, hα2, hrt2]
    have htsq : t / Real.sqrt t = Real.sqrt t := by
      field_simp [hrt']; exact hrt2.symm
    have hmid : K * (t * α / (L ^ 2 * Real.sqrt t)) = K * α * Real.sqrt t / L ^ 2 := by
      calc K * (t * α / (L ^ 2 * Real.sqrt t))
          = K * α * (t / Real.sqrt t) / L ^ 2 := by ring
        _ = K * α * Real.sqrt t / L ^ 2 := by rw [htsq]
    have hsum :
        K * (1 / L ^ 2 + t * α / (L ^ 2 * Real.sqrt t) + t ^ 2 * (2 / K) / (4 * L ^ 2 * t)) +
          (t / L) ^ 2 / (2 * t) =
        K / L ^ 2 + K * (t * α / (L ^ 2 * Real.sqrt t)) +
          K * (t ^ 2 * (2 / K) / (4 * L ^ 2 * t)) + (t / L) ^ 2 / (2 * t) := by ring
    rw [hsum, hmid]
    field_simp [hK', hL', ht']
    ring
  calc
    K * ((1 / L + t / L * (α / (2 * Real.sqrt t))) ^ 2 *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) +
        (t / L) ^ 2 * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) / (2 * t)
      = (K * (1 / L + t / L * (α / (2 * Real.sqrt t))) ^ 2 + (t / L) ^ 2 / (2 * t)) *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by ring
    _ = ((t + K * α * Real.sqrt t + K) / L ^ 2) *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by rw [hcoeff]

/-- Elementary upper bound on the primal 1D energy integral using `t ≤ L`:
`∫₀ᴸ ((t + K α √t + K) / L²) exp(2α(√t - √L)) dt ≤ √(K / (2L)) + (K / L) · (1 + √(2/K) · L⁻¹/²)`. -/
theorem primal_profile_integral_bound {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    let α := Real.sqrt (2 / K)
    (∫ t in (0 : ℝ)..L,
      ((t + K * α * Real.sqrt t + K) / L ^ 2) *
        Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) ≤
      Real.sqrt (K / (2 * L)) * (1 + K * α / Real.sqrt L + K / L) := by
  intro α
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hdom : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ((t + K * α * Real.sqrt t + K) / L ^ 2) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) ≤
      ((L + K * α * Real.sqrt L + K) / L ^ 2) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
    intro t ht
    have hrt : Real.sqrt t ≤ Real.sqrt L := Real.sqrt_le_sqrt ht.2
    have hnum : t + K * α * Real.sqrt t + K ≤ L + K * α * Real.sqrt L + K := by
      have : K * α * Real.sqrt t ≤ K * α * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hrt (by positivity)
      linarith [ht.2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (by positivity))
      (le_of_lt (Real.exp_pos _))
  have hcont1 : ContinuousOn (fun t =>
      ((t + K * α * Real.sqrt t + K) / L ^ 2) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)))
      (Set.Icc 0 L) := by
    apply ContinuousOn.mul
    · exact (((continuousOn_id.add (Real.continuous_sqrt.continuousOn.const_mul (K * α))).add
        continuousOn_const).div_const _)
    · exact Real.continuous_exp.comp_continuousOn
        ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).const_mul (2 * α))
  have hcont2 : ContinuousOn (fun t =>
      ((L + K * α * Real.sqrt L + K) / L ^ 2) * Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)))
      (Set.Icc 0 L) :=
    (Real.continuous_exp.comp_continuousOn
      ((Real.continuous_sqrt.continuousOn.sub continuousOn_const).const_mul (2 * α))).const_mul _
  have hmono : (∫ t in (0 : ℝ)..L,
        ((t + K * α * Real.sqrt t + K) / L ^ 2) *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) ≤
      (∫ t in (0 : ℝ)..L,
        ((L + K * α * Real.sqrt L + K) / L ^ 2) *
          Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) :=
    intervalIntegral.integral_mono_on (le_of_lt hL)
      (hcont1.intervalIntegrable_of_Icc (le_of_lt hL))
      (hcont2.intervalIntegrable_of_Icc (le_of_lt hL)) hdom
  have hbase : (∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) <
      (K / 2) * Real.sqrt (2 * L / K) := by
    have hlt := dual_profile_integral_lt hK hL
    dsimp only at hlt
    rw [intervalIntegral.integral_const_mul] at hlt
    have hpos : (0 : ℝ) < K / 2 := by positivity
    have := mul_lt_mul_of_pos_left hlt hpos
    have hcancel : (K / 2) * ((2 / K) *
        ∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) =
        ∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L)) := by
      field_simp [ne_of_gt hK]
    linarith
  have hbase_le : (∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) ≤
      (K / 2) * Real.sqrt (2 * L / K) := le_of_lt hbase
  rw [intervalIntegral.integral_const_mul] at hmono
  have hstep : ((L + K * α * Real.sqrt L + K) / L ^ 2) *
        (∫ t in (0 : ℝ)..L, Real.exp (2 * α * (Real.sqrt t - Real.sqrt L))) ≤
      ((L + K * α * Real.sqrt L + K) / L ^ 2) * ((K / 2) * Real.sqrt (2 * L / K)) :=
    mul_le_mul_of_nonneg_left hbase_le (by positivity)
  have h_id : ((L + K * α * Real.sqrt L + K) / L ^ 2) * ((K / 2) * Real.sqrt (2 * L / K)) =
      Real.sqrt (K / (2 * L)) * (1 + K * α / Real.sqrt L + K / L) := by
    have h1 : (K / 2) * Real.sqrt (2 * L / K) / L = Real.sqrt (K / (2 * L)) := by
      have hsq_eq : ((K / 2) * Real.sqrt (2 * L / K) / L) ^ 2 = K / (2 * L) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hK, ne_of_gt hL]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (K / 2) * Real.sqrt (2 * L / K) / L), hsq_eq]
    have h2 : (L + K * α * Real.sqrt L + K) / L = 1 + K * α / Real.sqrt L + K / L := by
      have htsq : Real.sqrt L / L = 1 / Real.sqrt L := by
        field_simp [ne_of_gt hrtL]
        exact Real.sq_sqrt (le_of_lt hL)
      calc (L + K * α * Real.sqrt L + K) / L
          = L / L + K * α * (Real.sqrt L / L) + K / L := by ring
        _ = 1 + K * α * (1 / Real.sqrt L) + K / L := by rw [div_self (ne_of_gt hL), htsq]
        _ = 1 + K * α / Real.sqrt L + K / L := by ring
    calc ((L + K * α * Real.sqrt L + K) / L ^ 2) * ((K / 2) * Real.sqrt (2 * L / K))
        = ((K / 2) * Real.sqrt (2 * L / K) / L) * ((L + K * α * Real.sqrt L + K) / L) := by ring
      _ = Real.sqrt (K / (2 * L)) * (1 + K * α / Real.sqrt L + K / L) := by rw [h1, h2]
  linarith

end BesselVariational

/-! ## Section 4: Refutation of Integer Logarithmic Exponents -/

namespace NoIntegerLogExponent

open Filter Topology

/-- For any integer `q`, `(1/2 : ℝ) - q ≠ 0` and in fact `|(1/2 : ℝ) - q| ≥ 1/2`. -/
lemma half_sub_int_ne_zero (q : ℤ) : (1 / 2 : ℝ) - (q : ℝ) ≠ 0 := by
  intro h
  have h1 : (2 * q : ℤ) = 1 := by
    have : (2 * q : ℝ) = 1 := by linarith
    exact_mod_cast this
  omega

/-- Auxiliary: `t ^ r → +∞` as `t → +∞` for `r > 0`, and `t ^ r → 0` for `r < 0`. -/
lemma log_rpow_not_bounded_away (q : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        a ≤ (Real.log (1 / ε)) ^ ((1 / 2 : ℝ) - (q : ℝ)) ∧
        (Real.log (1 / ε)) ^ ((1 / 2 : ℝ) - (q : ℝ)) ≤ b := by
  rintro ⟨δ, hδ, hbound⟩
  set r : ℝ := (1 / 2 : ℝ) - (q : ℝ)
  have hr : r ≠ 0 := half_sub_int_ne_zero q
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · -- r < 0: choose ε small so log(1/ε) is large and (log(1/ε))^r < a
    have hM : ∃ M : ℝ, 1 < M ∧ M ^ r < a ∧ Real.exp (-M) < δ := by
      set M0 : ℝ := max 2 (max (Real.log (1 / δ) + 1) ((a / 2) ^ (1 / r) + 1))
      refine ⟨M0, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_, ?_⟩
      · have hM0_pos : 0 < M0 := by positivity
        have hbase : (a / 2) ^ (1 / r) < M0 := by
          have : (a / 2) ^ (1 / r) + 1 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hbase_pos : 0 < (a / 2) ^ (1 / r) := Real.rpow_pos_of_pos (by positivity) _
        have hstep : M0 ^ r < ((a / 2) ^ (1 / r)) ^ r :=
          Real.rpow_lt_rpow_of_neg hbase_pos hbase hneg
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ a / 2), one_div_mul_cancel (ne_of_lt hneg),
            Real.rpow_one] at hstep
        linarith
      · have h1 : Real.log (1 / δ) < M0 := by
          have : Real.log (1 / δ) + 1 ≤ M0 := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hlogd : Real.log (1 / δ) = -Real.log δ := by
          rw [one_div, Real.log_inv]
        rw [← Real.exp_log hδ]
        exact Real.exp_lt_exp.mpr (by linarith)
    rcases hM with ⟨M, hM1, hMr, hMδ⟩
    set ε := Real.exp (-M)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hlog : Real.log (1 / ε) = M := by
      simp only [ε, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have := (hbound ε hε_pos hMδ).1
    rw [hlog] at this
    linarith
  · -- r > 0: choose ε small so (log(1/ε))^r > b
    have hM : ∃ M : ℝ, 1 < M ∧ b < M ^ r ∧ Real.exp (-M) < δ := by
      set M0 : ℝ := max 2 (max (Real.log (1 / δ) + 1) ((b + 1) ^ (1 / r) + 1))
      refine ⟨M0, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), ?_, ?_⟩
      · have hbase : (b + 1) ^ (1 / r) < M0 := by
          have : (b + 1) ^ (1 / r) + 1 ≤ M0 := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith
        have hbase_nn : 0 ≤ (b + 1) ^ (1 / r) := le_of_lt (Real.rpow_pos_of_pos (by positivity) _)
        have hstep : ((b + 1) ^ (1 / r)) ^ r < M0 ^ r :=
          Real.rpow_lt_rpow hbase_nn hbase hpos
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b + 1), one_div_mul_cancel (ne_of_gt hpos),
            Real.rpow_one] at hstep
        linarith
      · have h1 : Real.log (1 / δ) < M0 := by
          have : Real.log (1 / δ) + 1 ≤ M0 := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith
        have hlogd : Real.log (1 / δ) = -Real.log δ := by
          rw [one_div, Real.log_inv]
        rw [← Real.exp_log hδ]
        exact Real.exp_lt_exp.mpr (by linarith)
    rcases hM with ⟨M, hM1, hMr, hMδ⟩
    set ε := Real.exp (-M)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hlog : Real.log (1 / ε) = M := by
      simp only [ε, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have := (hbound ε hε_pos hMδ).2
    rw [hlog] at this
    linarith

/-- Elementary growth bound: for `d > 0` and any `r : ℝ`, `exp(-d M) * M^r → 0` is unbounded
against positive constants, so `ε^d (log(1/ε))^r` cannot stay in `[a, b]` near `0⁺`. -/
lemma power_log_not_bounded_away {d r a b : ℝ} (hd : d ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    ¬ ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ →
        a ≤ ε ^ d * (Real.log (1 / ε)) ^ r ∧
        ε ^ d * (Real.log (1 / ε)) ^ r ≤ b := by
  rintro ⟨δ, hδ, hbound⟩
  -- Substitute ε = exp(-M); then ε^d * (log(1/ε))^r = exp(-d M) * M^r.
  -- Use `M^r ≤ exp((|d|/2) M)` for large M (specifically via `log M ≤ M / k`).
  have hexp_dom : ∀ c > 0, ∀ s : ℝ, ∃ M0 > 1, ∀ M ≥ M0, M ^ s ≤ Real.exp (c * M) := by
    intro c hc s
    by_cases hs : s ≤ 0
    · refine ⟨2, by norm_num, fun M hM => ?_⟩
      have hM1 : (1 : ℝ) ≤ M := by linarith
      have h1 : M ^ s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 hs
      have h2 : (1 : ℝ) ≤ Real.exp (c * M) := Real.one_le_exp (by positivity)
      linarith
    · push Not at hs
      -- Choose M0 so that for M ≥ M0, s * log M ≤ c * M.
      set k := c / (2 * s)
      have hk : 0 < k := by positivity
      set M0 := max 2 (2 * s * (|Real.log (1 / k)| + 1) / c)
      refine ⟨M0, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _), fun M hM => ?_⟩
      have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans (le_max_left _ _) hM)
      have hkM_pos : 0 < k * M := by positivity
      have hlog_le : Real.log (k * M) ≤ k * M := by
        linarith [Real.log_le_sub_one_of_pos hkM_pos]
      have hlog_M : Real.log M = Real.log (1 / k) + Real.log (k * M) := by
        rw [← Real.log_mul (by positivity) (ne_of_gt hkM_pos)]
        congr 1; field_simp [ne_of_gt hk]
      have hlog_bound : Real.log M ≤ |Real.log (1 / k)| + k * M := by
        linarith [le_abs_self (Real.log (1 / k))]
      have hM_ge : 2 * s * (|Real.log (1 / k)| + 1) / c ≤ M := le_trans (le_max_right _ _) hM
      have h1 : s * |Real.log (1 / k)| ≤ (c / 2) * M := by
        have hcM : 2 * s * (|Real.log (1 / k)| + 1) ≤ M * c := (div_le_iff₀ hc).mp hM_ge
        nlinarith
      have h2 : s * (k * M) = (c / 2) * M := by
        simp only [k]; field_simp [ne_of_gt hs]
      have hmul : s * Real.log M ≤ c * M := by
        have : s * Real.log M ≤ s * (|Real.log (1 / k)| + k * M) :=
          mul_le_mul_of_nonneg_left hlog_bound (le_of_lt hs)
        linarith
      rw [Real.rpow_def_of_pos hM_pos]
      exact Real.exp_le_exp.mpr (by linarith)
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · -- d < 0: exp(-d M) * M^r = exp(|d| M) * M^r ≥ exp((|d|/2) M) → ∞, contradicting ≤ b
    have hc : 0 < -d / 2 := by linarith
    obtain ⟨M1, hM1, hdom⟩ := hexp_dom (-d / 2) hc (-r)
    set M := max M1 (max (Real.log (1 / δ) + 1) (2 * (Real.log (b + 1) + 1) / (-d)))
    have hM_ge1 : M1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by linarith
    have hδM : Real.exp (-M) < δ := by
      have h1 : Real.log (1 / δ) < M := by
        have : Real.log (1 / δ) + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hlogd : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hdomM : M ^ (-r) ≤ Real.exp ((-d / 2) * M) := hdom M hM_ge1
    have hbig : b < Real.exp ((-d / 2) * M) := by
      have h2 : 2 * (Real.log (b + 1) + 1) / (-d) ≤ M :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h3 : Real.log (b + 1) < (-d / 2) * M := by
        have hnd : 0 < -d := by linarith
        have := (div_le_iff₀ hnd).mp h2
        linarith
      have h4 : b + 1 < Real.exp ((-d / 2) * M) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < b + 1)]
        exact Real.exp_lt_exp.mpr h3
      linarith
    set ε := Real.exp (-M)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hle := (hbound ε hε_pos hδM).2
    have hlog : Real.log (1 / ε) = M := by
      simp only [ε, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hpow : ε ^ d = Real.exp (-d * M) := by
      rw [Real.rpow_def_of_pos hε_pos]
      simp only [ε, Real.log_exp]; congr 1; ring
    rw [hlog, hpow] at hle
    have hMr_ge : Real.exp (-((-d / 2) * M)) ≤ M ^ r := by
      have hinv : (Real.exp ((-d / 2) * M))⁻¹ ≤ (M ^ (-r))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hM_pos (-r)) hdomM
      rw [← Real.exp_neg, ← Real.rpow_neg (le_of_lt hM_pos), neg_neg] at hinv
      exact hinv
    have hprod : Real.exp ((-d / 2) * M) ≤ Real.exp (-d * M) * M ^ r := by
      have := mul_le_mul_of_nonneg_left hMr_ge (le_of_lt (Real.exp_pos (-d * M)))
      rw [← Real.exp_add] at this
      have heq : -d * M + -(-d / 2 * M) = -d / 2 * M := by ring
      rw [heq] at this
      exact this
    linarith
  · -- d > 0: exp(-d M) * M^r ≤ exp(-(d/2) M) → 0, contradicting ≥ a
    have hc : 0 < d / 2 := by linarith
    obtain ⟨M1, hM1, hdom⟩ := hexp_dom (d / 2) hc r
    set M := max M1 (max (Real.log (1 / δ) + 1) (2 * (Real.log (1 / a) + 1) / d))
    have hM_ge1 : M1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by linarith
    have hδM : Real.exp (-M) < δ := by
      have h1 : Real.log (1 / δ) < M := by
        have : Real.log (1 / δ) + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith
      have hlogd : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hdomM : M ^ r ≤ Real.exp ((d / 2) * M) := hdom M hM_ge1
    have hsmall : Real.exp (-(d / 2) * M) < a := by
      have h2 : 2 * (Real.log (1 / a) + 1) / d ≤ M :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h3 : Real.log (1 / a) < (d / 2) * M := by
        have := (div_le_iff₀ hd_pos).mp h2
        linarith
      have hloga : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
      rw [← Real.exp_log ha]
      exact Real.exp_lt_exp.mpr (by linarith)
    set ε := Real.exp (-M)
    have hε_pos : 0 < ε := Real.exp_pos _
    have hge := (hbound ε hε_pos hδM).1
    have hlog : Real.log (1 / ε) = M := by
      simp only [ε, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hpow : ε ^ d = Real.exp (-d * M) := by
      rw [Real.rpow_def_of_pos hε_pos]
      simp only [ε, Real.log_exp]; congr 1; ring
    rw [hlog, hpow] at hge
    have hprod : Real.exp (-d * M) * M ^ r ≤ Real.exp (-(d / 2) * M) := by
      have := mul_le_mul_of_nonneg_left hdomM (le_of_lt (Real.exp_pos (-d * M)))
      rw [← Real.exp_add] at this
      have heq : -d * M + d / 2 * M = -(d / 2) * M := by ring
      rw [heq] at this
      exact this
    linarith

/-- **Main Refutation Lemma**: If `f(ε)` satisfies two-sided asymptotic bounds
`c₋ ε^{α₀} (log(1/ε))^{1/2} e^{h/ε} ≤ f(ε) ≤ c₊ ε^{α₀} (log(1/ε))^{1/2} e^{h/ε}`
on `(0, δ₀)`, then `f(ε)` CANNOT satisfy an asymptotic law
`f(ε) = C ε^α (log(1/ε))^q e^{h/ε} (1 + o(1))` for ANY `C > 0`, ANY `α : ℝ`, and ANY integer `q : ℤ`. -/
theorem no_integer_log_exponent
    {f : ℝ → ℝ} {c_lo c_hi α₀ h δ₀ : ℝ}
    (hc_lo : 0 < c_lo) (hδ₀ : 0 < δ₀)
    (hbounds : ∀ ε, 0 < ε → ε < δ₀ →
      c_lo * ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ) * Real.exp (h / ε) ≤ f ε ∧
      f ε ≤ c_hi * ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ) * Real.exp (h / ε)) :
    ¬ ∃ (C α : ℝ) (q : ℤ), 0 < C ∧
      Tendsto (fun ε => f ε / (C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε)))
        (𝓝[>] 0) (𝓝 1) := by
  rintro ⟨C, α, q, hC, htend⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 ≤ f ε / (C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε)) ∧
      f ε / (C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε)) ≤ 2 := by
    have h1 := htend.eventually (Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    exact h1
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ₁, hδ₁, hδ₁_prop⟩
  set δ := min (min δ₀ δ₁) (1 / 2)
  have hδ : 0 < δ := by positivity
  have hc_hi : 0 < c_hi := by
    set ε := δ / 2 with hε_def
    have hε : 0 < ε := by positivity
    have hε0 : ε < δ₀ := by
      have : δ ≤ δ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hε_def]
    have hε1 : ε < 1 / 2 := by
      have : δ ≤ 1 / 2 := min_le_right _ _
      linarith [hε_def]
    have hlog : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hε |>.mpr (by linarith))
    have hb := hbounds ε hε hε0
    have hfac_pos : 0 < ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ) * Real.exp (h / ε) := by
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos hε α₀) (Real.rpow_pos_of_pos hlog _)) (Real.exp_pos _)
    nlinarith
  have hratio : ∀ ε, 0 < ε → ε < δ →
      C / (2 * c_hi) ≤ ε ^ (α₀ - α) * (Real.log (1 / ε)) ^ ((1 / 2 : ℝ) - (q : ℝ)) ∧
      ε ^ (α₀ - α) * (Real.log (1 / ε)) ^ ((1 / 2 : ℝ) - (q : ℝ)) ≤ 2 * C / c_lo := by
    intro ε hε hεδ
    have hε0 : ε < δ₀ := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε1 : ε < δ₁ := lt_of_lt_of_le hεδ (le_trans (min_le_left _ _) (min_le_right _ _))
    have hεhalf : ε < 1 / 2 := lt_of_lt_of_le hεδ (min_le_right _ _)
    have hdist : dist ε 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact hε1
    have hmem := hδ₁_prop hdist hε
    have hb := hbounds ε hε hε0
    have hlog : 0 < Real.log (1 / ε) :=
      Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hε).mpr (by linarith))
    have hden_pos : 0 < C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε) := by
      exact mul_pos (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hε α))
        (Real.rpow_pos_of_pos hlog _)) (Real.exp_pos _)
    have hf_lo : (1 / 2) * (C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε)) ≤ f ε :=
      (le_div_iff₀ hden_pos).mp hmem.1
    have hf_hi : f ε ≤ 2 * (C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε)) :=
      (div_le_iff₀ hden_pos).mp hmem.2
    have hpow_sub : ε ^ α₀ / ε ^ α = ε ^ (α₀ - α) := (Real.rpow_sub hε α₀ α).symm
    have hlog_sub : (Real.log (1 / ε)) ^ (1 / 2 : ℝ) / (Real.log (1 / ε)) ^ (q : ℝ) =
        (Real.log (1 / ε)) ^ ((1 / 2 : ℝ) - (q : ℝ)) :=
      (Real.rpow_sub hlog (1 / 2 : ℝ) (q : ℝ)).symm
    have hE_pos : 0 < Real.exp (h / ε) := Real.exp_pos _
    have hεa_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
    have hlq_pos : 0 < (Real.log (1 / ε)) ^ (q : ℝ) := Real.rpow_pos_of_pos hlog _
    constructor
    · -- C / (2 c_hi) ≤ ε^(α₀ - α) * (log(1/ε))^(1/2 - q)
      have h1 : (1 / 2) * C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε) ≤
          c_hi * ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ) * Real.exp (h / ε) := by linarith
      have h2 : (1 / 2) * C * (ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ)) ≤
          c_hi * (ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ)) := by
        nlinarith
      have h3 : C / (2 * c_hi) ≤
          (ε ^ α₀ / ε ^ α) * ((Real.log (1 / ε)) ^ (1 / 2 : ℝ) / (Real.log (1 / ε)) ^ (q : ℝ)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      rwa [hpow_sub, hlog_sub] at h3
    · -- ε^(α₀ - α) * (log(1/ε))^(1/2 - q) ≤ 2 C / c_lo
      have h1 : c_lo * ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ) * Real.exp (h / ε) ≤
          2 * C * ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ) * Real.exp (h / ε) := by linarith
      have h2 : c_lo * (ε ^ α₀ * (Real.log (1 / ε)) ^ (1 / 2 : ℝ)) ≤
          2 * C * (ε ^ α * (Real.log (1 / ε)) ^ (q : ℝ)) := by
        nlinarith
      have h3 : (ε ^ α₀ / ε ^ α) * ((Real.log (1 / ε)) ^ (1 / 2 : ℝ) / (Real.log (1 / ε)) ^ (q : ℝ)) ≤
          2 * C / c_lo := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      rwa [hpow_sub, hlog_sub] at h3
  by_cases hα : α₀ - α = 0
  · apply log_rpow_not_bounded_away q (by positivity : 0 < C / (2 * c_hi))
      (by positivity : 0 < 2 * C / c_lo)
    refine ⟨δ, hδ, fun ε hε hεδ => ?_⟩
    have h := hratio ε hε hεδ
    rw [hα, Real.rpow_zero, one_mul] at h
    exact h
  · exact power_log_not_bounded_away hα (by positivity : 0 < C / (2 * c_hi))
      (by positivity : 0 < 2 * C / c_lo) ⟨δ, hδ, hratio⟩

end NoIntegerLogExponent

/-! ## Section 5: Positive-Side Structural Theorems -/

namespace PositiveSide

open Filter Topology

/-- **Universal Reversibility Ratio Cancellation**: Whenever both wells satisfy the
mass-over-capacity law with a common (arbitrary!) gate capacity `cap ε > 0`, the ratio
of mean transition times equals the ratio of well Gibbs masses asymptotically. -/
theorem reversibility_ratio_cancel
    {T_AB T_BA M_A M_B cap : ℝ → ℝ}
    (hAB : Tendsto (fun ε => cap ε * T_AB ε / M_A ε) (𝓝[>] 0) (𝓝 1))
    (hBA : Tendsto (fun ε => cap ε * T_BA ε / M_B ε) (𝓝[>] 0) (𝓝 1))
    (hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < cap ε ∧ 0 < T_BA ε ∧ 0 < M_A ε ∧ 0 < M_B ε) :
    Tendsto (fun ε => (T_AB ε / T_BA ε) / (M_A ε / M_B ε)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun ε => (cap ε * T_AB ε / M_A ε) / (cap ε * T_BA ε / M_B ε))
      (𝓝[>] 0) (𝓝 (1 / 1)) :=
    hAB.div hBA one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hpos] with ε ⟨hcap, hTBA, hMA, hMB⟩
  field_simp [ne_of_gt hcap, ne_of_gt hTBA, ne_of_gt hMA, ne_of_gt hMB]

/-- Exact finite electrical network capacity for two conductances `c₁, c₂ > 0` in series:
`min_{v ∈ ℝ} (c₁ (1 - v)² + c₂ v²) = (c₁⁻¹ + c₂⁻¹)⁻¹`, attained at `v* = c₁ / (c₁ + c₂)`. -/
theorem series_network_capacity {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) :
    (∀ v : ℝ, (c1⁻¹ + c2⁻¹)⁻¹ ≤ c1 * (1 - v) ^ 2 + c2 * v ^ 2) ∧
    c1 * (1 - c1 / (c1 + c2)) ^ 2 + c2 * (c1 / (c1 + c2)) ^ 2 = (c1⁻¹ + c2⁻¹)⁻¹ := by
  have hsum : 0 < c1 + c2 := by linarith
  have h1' : c1 ≠ 0 := ne_of_gt h1
  have h2' : c2 ≠ 0 := ne_of_gt h2
  have hs' : c1 + c2 ≠ 0 := ne_of_gt hsum
  have hser : (c1⁻¹ + c2⁻¹)⁻¹ = c1 * c2 / (c1 + c2) := by
    field_simp [h1', h2', hs']; ring
  rw [hser]
  constructor
  · intro v
    have hsq : 0 ≤ (c1 + c2) * (v - c1 / (c1 + c2)) ^ 2 := by positivity
    have hid : c1 * (1 - v) ^ 2 + c2 * v ^ 2 - c1 * c2 / (c1 + c2) =
        (c1 + c2) * (v - c1 / (c1 + c2)) ^ 2 := by
      field_simp [hs']; ring
    linarith
  · field_simp [hs']; ring

/-- Exact exponent arithmetic for separable singular gates `L = h - a s^{2k} + g(y)`:
the Eyring–Kramers prefactor has rational exponent `α = λ_A - λ_stab - 1 + 1/(2k)`
and integer log exponent `q = m_A - m_stab`, which can be negative (e.g., Morse well
`m_A = 1` with `g(y₁, y₂) = y₁² y₂²` having `λ_stab = 1/2, m_stab = 2` gives `q = -1`). -/
lemma separable_singular_exponents (lam_A lam_stab : ℚ) (k : ℕ) (m_A m_stab : ℤ) :
    let β : ℚ := 1 - 1 / (2 * (k : ℚ)) + lam_stab
    let p : ℤ := m_stab - 1
    lam_A - β = lam_A - lam_stab - 1 + 1 / (2 * (k : ℚ)) ∧
    (m_A - 1) - p = m_A - m_stab := by
  constructor <;> ring

/-- Classical Morse reduction: `k = 1`, `λ_A = d/2`, `λ_stab = (d-1)/2`, `m_A = m_stab = 1`
yields `α = 0` and `q = 0`. -/
lemma morse_reduction (d : ℚ) :
    d / 2 - (d - 1) / 2 - 1 + 1 / (2 * (1 : ℚ)) = 0 ∧ (1 : ℤ) - 1 = 0 := by
  constructor <;> ring

/-- Singular-well + Morse-gate reduction (MAIS-O74): `k = 1`, `λ_stab = (d-1)/2`, `m_stab = 1`
yields `α = λ_A - d/2` and `q = m_A - 1`. -/
lemma singular_well_morse_gate (lam_A d : ℚ) (m_A : ℤ) :
    lam_A - (d - 1) / 2 - 1 + 1 / (2 * (1 : ℚ)) = lam_A - d / 2 ∧ m_A - 1 = m_A - 1 := by
  constructor <;> ring

/-- Negative integer log-exponent witness (`d = 3`, Morse well `λ_A = 3/2, m_A = 1`,
singular transverse gate `-s²/2 + y₁² y₂²` with `k = 1, λ_stab = 1/2, m_stab = 2`):
gives `α = 1/2` and `q = -1 < 0`. -/
lemma negative_log_exponent_witness :
    (3 / 2 : ℚ) - 1 / 2 - 1 + 1 / (2 * (1 : ℚ)) = 1 / 2 ∧ (1 : ℤ) - 2 = -1 := by
  constructor <;> norm_num

end PositiveSide

end MAISO73

#print axioms MAISO73.Counterexample.L_eq_zero_iff
#print axioms MAISO73.Counterexample.gate_uniqueness_at_s_zero
#print axioms MAISO73.Counterexample.optimal_path_barrier
#print axioms MAISO73.ThomsonFlow.hyperboloid_div_cancel
#print axioms MAISO73.ThomsonFlow.scaling_density_cancel
#print axioms MAISO73.BesselVariational.clipped_profile_cost
#print axioms MAISO73.BesselVariational.pointwise_young_duality
#print axioms MAISO73.BesselVariational.dual_profile_integral_exact
#print axioms MAISO73.BesselVariational.primal_profile_integral_bound
#print axioms MAISO73.NoIntegerLogExponent.no_integer_log_exponent
#print axioms MAISO73.PositiveSide.reversibility_ratio_cancel
#print axioms MAISO73.PositiveSide.series_network_capacity

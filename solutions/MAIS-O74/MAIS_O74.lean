import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MAIS-O74: Eyring–Kramers Prefactor for a Singular Well and Morse Gate(s)

The 26 named theorems check Gaussian and monomial integrals, algebraic identities,
network inequalities and explicit benchmarks. The proof note supplies the topology,
diffusion estimates and asymptotics. The final axiom queries select 21 results.
-/

namespace MAIS_O74

open Real MeasureTheory Finset
open scoped BigOperators

/-! ## Section 1: Morse-Saddle Gaussian Capacity & Remainder Mechanics -/

/-- Exact 1D unstable Gaussian resistance integral:
    `∫ s, exp(-μ * s^2 / (2 * ε)) = √(2 * π * ε / μ)`. -/
theorem morse_unstable_integral {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    (∫ s : ℝ, Real.exp (-(μ * s ^ 2 / (2 * ε)))) = Real.sqrt (2 * Real.pi * ε / μ) := by
  have hrew : (fun s : ℝ => Real.exp (-(μ * s ^ 2 / (2 * ε)))) =
      (fun s : ℝ => Real.exp (-(μ / (2 * ε)) * s ^ 2)) := by
    ext s; congr 1; ring
  rw [hrew, integral_gaussian]
  congr 1
  field_simp [hμ.ne', hε.ne']

/-- Exact product of `(d - 1)` 1D stable Gaussian integrals for positive eigenvalues `λ j > 0`. -/
theorem morse_stable_integral_prod {m : ℕ} {lam : Fin m → ℝ} {ε : ℝ}
    (hlam : ∀ j, 0 < lam j) (hε : 0 < ε) :
    (∏ j : Fin m, ∫ y : ℝ, Real.exp (-(lam j * y ^ 2 / (2 * ε)))) =
      (2 * Real.pi * ε) ^ ((m : ℝ) / 2) / Real.sqrt (∏ j : Fin m, lam j) := by
  have hterm : ∀ j : Fin m,
      (∫ y : ℝ, Real.exp (-(lam j * y ^ 2 / (2 * ε)))) =
        Real.sqrt (2 * Real.pi * ε) / Real.sqrt (lam j) := by
    intro j
    rw [morse_unstable_integral (hlam j) hε, Real.sqrt_div (by positivity)]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ lam j := fun j _ => (hlam j).le
  rw [← Real.sqrt_prod Finset.univ hprod_nonneg]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The Morse-saddle local conductance constant `c_z = μ * (2π)^(d/2 - 1) / √(μ * ∏ λ_j)`. -/
noncomputable def morseConductance (d : ℕ) (μ detAbs : ℝ) : ℝ :=
  μ * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1) / Real.sqrt detAbs

/-- Exact Morse-saddle Gaussian capacity ratio in arbitrary dimension `d = m + 1 ≥ 1`:
    `ε * (∏_{j=1}^m ∫ exp(-λ_j y_j^2/(2ε))) / (∫ exp(-μ s^2/(2ε))) = c_z * ε^(d/2)`. -/
theorem morse_capacity_prefactor {m : ℕ} {μ : ℝ} {lam : Fin m → ℝ} {ε : ℝ}
    (hμ : 0 < μ) (hlam : ∀ j, 0 < lam j) (hε : 0 < ε) :
    ε * (∏ j : Fin m, ∫ y : ℝ, Real.exp (-(lam j * y ^ 2 / (2 * ε)))) /
      (∫ s : ℝ, Real.exp (-(μ * s ^ 2 / (2 * ε)))) =
      morseConductance (m + 1) μ (μ * ∏ j : Fin m, lam j) * ε ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  rw [morse_stable_integral_prod hlam hε, morse_unstable_integral hμ hε]
  unfold morseConductance
  have hP : 0 < ∏ j : Fin m, lam j := Finset.prod_pos (fun j _ => hlam j)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsqrt_det : Real.sqrt (μ * ∏ j : Fin m, lam j) =
      Real.sqrt μ * Real.sqrt (∏ j : Fin m, lam j) := Real.sqrt_mul hμ.le _
  have hsqrt_u : Real.sqrt (2 * Real.pi * ε / μ) =
      Real.sqrt (2 * Real.pi) * Real.sqrt ε / Real.sqrt μ := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul h2pi.le]
  have hpow_split : (2 * Real.pi * ε) ^ ((m : ℝ) / 2) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) * ε ^ ((m : ℝ) / 2) :=
    Real.mul_rpow h2pi.le hε.le
  have h2pi_exp : (2 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2 - 1) =
      (2 * Real.pi) ^ ((m : ℝ) / 2) / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub h2pi]
    congr 1; push_cast; ring
  have hε_exp : ε ^ (((m + 1 : ℕ) : ℝ) / 2) = ε * ε ^ ((m : ℝ) / 2) / Real.sqrt ε := by
    have h1 : ε * ε ^ ((m : ℝ) / 2) = ε ^ (1 + (m : ℝ) / 2) := by
      rw [Real.rpow_add hε, Real.rpow_one]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_sub hε]
    congr 1; push_cast; ring
  have hμ_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
  rw [hsqrt_det, hsqrt_u, hpow_split, h2pi_exp, hε_exp]
  have hne1 : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hne2 : Real.sqrt (∏ j : Fin m, lam j) ≠ 0 := (Real.sqrt_pos.mpr hP).ne'
  have hne3 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi).ne'
  have hne4 : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp [hne1, hne2, hne3, hne4]
  nlinarith [hμ_sq]

/-- Exact Schur-complement quadratic form lower bound:
    for self-adjoint positive-definite `D` with inverse `Dinv` (`D * Dinv = I`, `Dinvᵀ = Dinv`),
    `a u² + 2 u ⟨b, v⟩ + ⟨v, D v⟩ ≥ (a - ⟨b, Dinv b⟩) u²`. -/
theorem schur_complement_lower_bound {n : ℕ}
    (a u : ℝ) (b v : Fin n → ℝ) (D Dinv : Fin n → Fin n → ℝ)
    (hDsym : ∀ i j, D i j = D j i)
    (hDpos : ∀ w : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, w i * D i j * w j)
    (hDinv : ∀ i k, (∑ j, D i j * Dinv j k) = if i = k then 1 else 0) :
    (a - ∑ i, ∑ j, b i * Dinv i j * b j) * u ^ 2 ≤
      a * u ^ 2 + 2 * u * (∑ i, b i * v i) + ∑ i, ∑ j, v i * D i j * v j := by
  let y : Fin n → ℝ := fun i => ∑ k, Dinv i k * b k
  let w : Fin n → ℝ := fun i => v i + u * y i
  have hDy : ∀ i, (∑ j, D i j * y j) = b i := by
    intro i
    calc ∑ j, D i j * ∑ k, Dinv j k * b k
        = ∑ j, ∑ k, (D i j * Dinv j k) * b k := by
            congr 1; ext j; rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = ∑ k, (∑ j, D i j * Dinv j k) * b k := by
            rw [Finset.sum_comm]; congr 1; ext k; rw [Finset.sum_mul]
      _ = ∑ k, (if i = k then (1 : ℝ) else 0) * b k := by
            congr 1; ext k; rw [hDinv i k]
      _ = b i := by simp
  have h1 : (∑ i, ∑ j, v i * D i j * y j) = ∑ i, b i * v i := by
    calc ∑ i, ∑ j, v i * D i j * y j
        = ∑ i, v i * ∑ j, D i j * y j := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = ∑ i, v i * b i := by congr 1; ext i; rw [hDy i]
      _ = ∑ i, b i * v i := by congr 1; ext i; ring
  have h2 : (∑ i, ∑ j, y i * D i j * v j) = ∑ i, b i * v i := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, y i * D i j * v j
        = ∑ j, ∑ i, v j * D j i * y i := by
            congr 1; ext j; congr 1; ext i; rw [hDsym i j]; ring
      _ = ∑ i, b i * v i := h1
  have h3 : (∑ i, ∑ j, y i * D i j * y j) = ∑ i, ∑ j, b i * Dinv i j * b j := by
    calc ∑ i, ∑ j, y i * D i j * y j
        = ∑ i, y i * ∑ j, D i j * y j := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
      _ = ∑ i, (∑ k, Dinv i k * b k) * b i := by
            congr 1; ext i; rw [hDy i]
      _ = ∑ i, ∑ k, b i * Dinv i k * b k := by
            congr 1; ext i; rw [Finset.sum_mul]; congr 1; ext k; ring
  have hexpand :
      (∑ i, ∑ j, w i * D i j * w j) =
        (∑ i, ∑ j, v i * D i j * v j) +
        u * (∑ i, ∑ j, v i * D i j * y j) +
        u * (∑ i, ∑ j, y i * D i j * v j) +
        u ^ 2 * (∑ i, ∑ j, y i * D i j * y j) := by
    have hterm : ∀ i j, w i * D i j * w j =
        v i * D i j * v j + u * (v i * D i j * y j) +
        u * (y i * D i j * v j) + u ^ 2 * (y i * D i j * y j) := by
      intro i j; dsimp [w]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnn := hDpos w
  rw [hexpand, h1, h2, h3] at hnn
  linarith

/-- Odd-parity cancellation on centered intervals `[-r, r]`:
    eliminates the linear `O(r)` metric-distortion error in the capacity bounds. -/
theorem odd_interval_integral_zero (f : ℝ → ℝ) (hodd : ∀ s, f (-s) = -f s) (r : ℝ) :
    (∫ s in (-r)..r, f s) = 0 := by
  have hcomp : (∫ s in (-r)..r, f (-s)) = ∫ s in (-r)..r, f s := by
    have := intervalIntegral.integral_comp_neg (a := -r) (b := r) f
    simp only [neg_neg] at this
    exact this
  have hneg : (∫ s in (-r)..r, f (-s)) = -(∫ s in (-r)..r, f s) := by
    simp_rw [hodd, intervalIntegral.integral_neg]
  linarith

/-! ## Section 2: Volume-to-Mass Laplace Transfer, Igusa Residue, & Classical Reduction -/

/-- Exact Igusa-residue ↔ volume-coefficient ↔ Gibbs-mass identity:
    if `c_res = λ_A * (m_A - 1)! * a_A`, then `a_A * Γ(λ_A + 1) = Γ(λ_A) / (m_A - 1)! * c_res`. -/
theorem igusa_residue_to_gibbs_mass {lamA aA cRes : ℝ} {mA : ℕ}
    (hlam : 0 < lamA)
    (hres : cRes = lamA * ((Nat.factorial (mA - 1) : ℕ) : ℝ) * aA) :
    aA * Real.Gamma (lamA + 1) =
      Real.Gamma lamA / ((Nat.factorial (mA - 1) : ℕ) : ℝ) * cRes := by
  have hfac : ((Nat.factorial (mA - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (mA - 1)
  rw [Real.Gamma_add_one hlam.ne', hres]
  field_simp [hfac]

/-- Exact singular Eyring–Kramers prefactor `C_A` from `(a_A, λ_A)` and Morse gate data
    `(d, μ_-, |det H_z|)`. -/
noncomputable def eyringKramersPrefactor (d : ℕ) (aA lamA μ detAbs : ℝ) : ℝ :=
  aA * Real.Gamma (lamA + 1) / morseConductance d μ detAbs

/-- Explicit closed form matching MAIS-O74 Conjecture 3.5:
    `C_A = a_A * Γ(λ_A + 1) * √|det H_z| / (μ_- * (2π)^(d/2 - 1))`. -/
theorem eyringKramersPrefactor_closed_form (d : ℕ) (aA lamA μ detAbs : ℝ) :
    eyringKramersPrefactor d aA lamA μ detAbs =
      aA * Real.Gamma (lamA + 1) * Real.sqrt detAbs /
        (μ * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1)) := by
  unfold eyringKramersPrefactor morseConductance
  rw [div_div_eq_mul_div]

/-- Classical Eyring–Kramers reduction: when `K_A = {w_A}` is a nondegenerate minimum,
    `λ_A = d/2`, `m_A = 1`, and `a_A = (2π)^(d/2) / (Γ(d/2 + 1) √(det H_A))`, the prefactor
    reduces identically to `(2π / μ_-) √(|det H_z| / det H_A)`. -/
theorem classical_eyring_kramers_reduction {d : ℕ} {μ detHz detHA : ℝ}
    (hμ : 0 < μ) (hHz : 0 < detHz) (hHA : 0 < detHA) :
    let aA := (2 * Real.pi) ^ ((d : ℝ) / 2) / (Real.Gamma ((d : ℝ) / 2 + 1) * Real.sqrt detHA)
    eyringKramersPrefactor d aA ((d : ℝ) / 2) μ detHz =
      (2 * Real.pi / μ) * Real.sqrt (detHz / detHA) := by
  intro aA
  rw [eyringKramersPrefactor_closed_form]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (2 * Real.pi) ^ ((d : ℝ) / 2) =
      (2 * Real.pi) * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1) := by
    conv_lhs => rw [show (d : ℝ) / 2 = 1 + ((d : ℝ) / 2 - 1) by ring]
    rw [Real.rpow_add h2pi, Real.rpow_one]
  rw [Real.sqrt_div hHz.le]
  dsimp only [aA]
  rw [hpow]
  have hne1 : Real.sqrt detHA ≠ 0 := (Real.sqrt_pos.mpr hHA).ne'
  have hne2 : (2 * Real.pi) ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
  field_simp [hG, hne1, hne2, hμ.ne']

/-- Reversibility cancellation: the ratio of forward and backward mean transition times
    across the same Morse gate (or network conductance `cEff > 0`) cancels all gate data. -/
theorem reversibility_ratio_cancellation {aA aB lamA lamB cEff : ℝ} (hc : 0 < cEff) :
    (aA * Real.Gamma (lamA + 1) / cEff) / (aB * Real.Gamma (lamB + 1) / cEff) =
      (aA * Real.Gamma (lamA + 1)) / (aB * Real.Gamma (lamB + 1)) := by
  field_simp [hc.ne']

/-- Torus period rescaling invariance on `𝕋_m^d = (ℝ / 2πmℤ)^d` (`m > 0`):
    under `L̃(x) = L_m(m x)`, `ã_A = m^(-d) a_A`, `μ̃_- = m² μ_-`, `|det H̃_z| = m^(2d) |det H_z|`,
    and the Brownian-time rescaled prefactor satisfies `m² * C̃_A = C_A`. -/
theorem period_rescaling_invariance {d : ℕ} {m aA lamA μ detAbs : ℝ}
    (hm : 0 < m) (hμ : 0 < μ) (hdet : 0 < detAbs) :
    m ^ 2 * eyringKramersPrefactor d (m ^ (-(d : ℝ)) * aA) lamA (m ^ 2 * μ) (m ^ (2 * d) * detAbs) =
      eyringKramersPrefactor d aA lamA μ detAbs := by
  rw [eyringKramersPrefactor_closed_form, eyringKramersPrefactor_closed_form]
  have hsqrt : Real.sqrt (m ^ (2 * d) * detAbs) = m ^ d * Real.sqrt detAbs := by
    rw [Real.sqrt_mul (by positivity), show m ^ (2 * d) = (m ^ d) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hpow : m ^ (-(d : ℝ)) * m ^ d = 1 := by
    rw [← Real.rpow_natCast m d, ← Real.rpow_add hm]
    simp
  rw [hsqrt]
  have hne : m ^ 2 ≠ 0 := by positivity
  calc m ^ 2 * (m ^ (-(d : ℝ)) * aA * Real.Gamma (lamA + 1) * (m ^ d * Real.sqrt detAbs) /
          (m ^ 2 * μ * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1)))
      = (m ^ (-(d : ℝ)) * m ^ d) *
          (aA * Real.Gamma (lamA + 1) * Real.sqrt detAbs /
            (μ * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1))) := by
          field_simp [hne]
    _ = aA * Real.Gamma (lamA + 1) * Real.sqrt detAbs /
          (μ * (2 * Real.pi) ^ ((d : ℝ) / 2 - 1)) := by rw [hpow, one_mul]

/-! ## Section 3: Multi-Gate Morse-Saddle Network Effective Conductance -/

/-- Discrete Dirichlet energy of a finite weighted multigraph (resistor network) of Morse saddles. -/
def networkEnergy {M E : ℕ} (c : Fin E → ℝ) (u v : Fin E → Fin M) (V : Fin M → ℝ) : ℝ :=
  ∑ e : Fin E, c e * (V (u e) - V (v e)) ^ 2

/-- Parallel Morse gates: when every saddle `e ∈ Fin N` connects `U_A` (vertex `0`) directly
    to `U_B` (vertex `1`), every admissible voltage has energy equal to `∑ e, c e`. -/
theorem parallel_gates_conductance {N : ℕ} (c : Fin N → ℝ) (V : Fin 2 → ℝ)
    (h0 : V 0 = 1) (h1 : V 1 = 0) :
    networkEnergy c (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) V = ∑ e : Fin N, c e := by
  unfold networkEnergy
  simp [h0, h1]

/-- Series Morse gates (sharp lower bound): for `N ≥ 1` saddles in series `0 - 1 - ⋯ - N`
    with conductances `c_e > 0` and any voltage with `V 0 = 1, V N = 0`,
    `∑ c_e (V_e - V_{e+1})² ≥ (∑ c_e⁻¹)⁻¹`. -/
theorem series_gates_lower_bound {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ)
    (hc : ∀ e, 0 < c e) (V : Fin (N + 1) → ℝ)
    (h0 : V ⟨0, Nat.succ_pos N⟩ = 1) (h1 : V ⟨N, Nat.lt_succ_self N⟩ = 0) :
    (∑ e : Fin N, (c e)⁻¹)⁻¹ ≤
      ∑ e : Fin N, c e * (V e.castSucc - V e.succ) ^ 2 := by
  have hsum_inv_pos : 0 < ∑ e : Fin N, (c e)⁻¹ :=
    Finset.sum_pos (fun e _ => inv_pos.mpr (hc e)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have htele : (∑ e : Fin N, (V e.castSucc - V e.succ)) = 1 := by
    have ht : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
        (∑ i : Fin k, (f i.castSucc - f i.succ)) = f ⟨0, Nat.succ_pos k⟩ - f ⟨k, Nat.lt_succ_self k⟩ := by
      intro k
      induction k with
      | zero => intro f; simp
      | succ k ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hih := ih (fun i => f i.castSucc)
        dsimp at hih
        rw [hih]
        have hlast : (Fin.last k).castSucc = ⟨k, by omega⟩ := rfl
        have hlast2 : (Fin.last k).succ = ⟨k + 1, by omega⟩ := rfl
        have h0eq : (0 : Fin (k + 1 + 1)) = ⟨0, Nat.succ_pos (k + 1)⟩ := rfl
        rw [hlast, hlast2, h0eq]
        ring
    rw [ht N V, h0, h1, sub_zero]
  have hcs :
      (∑ e : Fin N, (V e.castSucc - V e.succ)) ^ 2 ≤
        (∑ e : Fin N, (c e)⁻¹) * (∑ e : Fin N, c e * (V e.castSucc - V e.succ) ^ 2) := by
    have hrewrite :
        (∑ e : Fin N, (V e.castSucc - V e.succ)) =
          ∑ e : Fin N, (1 / Real.sqrt (c e)) * (Real.sqrt (c e) * (V e.castSucc - V e.succ)) := by
      congr 1; ext e
      have hne : Real.sqrt (c e) ≠ 0 := (Real.sqrt_pos.mpr (hc e)).ne'
      field_simp [hne]
    rw [hrewrite]
    calc (∑ e : Fin N, (1 / Real.sqrt (c e)) * (Real.sqrt (c e) * (V e.castSucc - V e.succ))) ^ 2
        ≤ (∑ e : Fin N, (1 / Real.sqrt (c e)) ^ 2) *
            (∑ e : Fin N, (Real.sqrt (c e) * (V e.castSucc - V e.succ)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ e : Fin N, (c e)⁻¹) * (∑ e : Fin N, c e * (V e.castSucc - V e.succ) ^ 2) := by
          congr 1
          · congr 1; ext e; rw [div_pow, one_pow, Real.sq_sqrt (hc e).le, one_div]
          · congr 1; ext e; rw [mul_pow, Real.sq_sqrt (hc e).le]
  rw [htele, one_pow, mul_comm] at hcs
  exact (inv_le_iff_one_le_mul₀ hsum_inv_pos).mpr hcs

/-- Series Morse gates (exact attainment): the harmonic potential attains `(∑ c_e⁻¹)⁻¹`. -/
theorem series_gates_attained {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (hc : ∀ e, 0 < c e) :
    ∃ V : Fin (N + 1) → ℝ,
      V ⟨0, Nat.succ_pos N⟩ = 1 ∧ V ⟨N, Nat.lt_succ_self N⟩ = 0 ∧
      (∑ e : Fin N, c e * (V e.castSucc - V e.succ) ^ 2) = (∑ e : Fin N, (c e)⁻¹)⁻¹ := by
  let R : ℝ := ∑ e : Fin N, (c e)⁻¹
  have hR : 0 < R := Finset.sum_pos (fun e _ => inv_pos.mpr (hc e)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let V : Fin (N + 1) → ℝ := fun i =>
    1 - (∑ e ∈ Finset.univ.filter (fun e : Fin N => e.val < i.val), (c e)⁻¹) / R
  refine ⟨V, ?_, ?_, ?_⟩
  · simp [V]
  · simp [V, R, div_self hR.ne']
  · have hdiff : ∀ e : Fin N, V e.castSucc - V e.succ = (c e)⁻¹ / R := by
      intro e
      have hset : Finset.univ.filter (fun j : Fin N => j.val < e.val + 1) =
          insert e (Finset.univ.filter (fun j : Fin N => j.val < e.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · exact Or.inr hlt
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | hlt) <;> omega
      have hnotmem : e ∉ Finset.univ.filter (fun j : Fin N => j.val < e.val) := by simp
      change 1 - (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < e.val), (c j)⁻¹) / R -
        (1 - (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < e.val + 1), (c j)⁻¹) / R) =
        (c e)⁻¹ / R
      rw [hset, Finset.sum_insert hnotmem]
      ring
    simp_rw [hdiff]
    calc ∑ e : Fin N, c e * ((c e)⁻¹ / R) ^ 2
        = ∑ e : Fin N, (c e)⁻¹ / R ^ 2 := by
            congr 1; ext e
            field_simp [(hc e).ne', hR.ne']
      _ = (∑ e : Fin N, (c e)⁻¹) / R ^ 2 := by rw [← Finset.sum_div]
      _ = R⁻¹ := by dsimp [R]; field_simp [hR.ne']

/-- Rayleigh monotonicity: increasing saddle conductances increases network energy. -/
theorem rayleigh_energy_monotone {M E : ℕ} (c c' : Fin E → ℝ) (u v : Fin E → Fin M)
    (hcc : ∀ e, c e ≤ c' e) (V : Fin M → ℝ) :
    networkEnergy c u v V ≤ networkEnergy c' u v V := by
  unfold networkEnergy
  exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_right (hcc e) (sq_nonneg _))

/-! ## Section 4: Exact 2D Monomial-Crossing Sublevel Volume Integral -/

/-- Exact quadrant sublevel-volume integral for `x₁² x₂² < s` on `[0, δ]²` (`0 < s < δ⁴`):
    `∫ x in 0..δ, min δ (√s / x) = (1/2) √s log(1/s) + √s (1 + 2 log δ)`.
    Multiplying by 4 quadrants gives `V(s) = 2 √s log(1/s) + 4 √s (1 + 2 log δ)`. -/
theorem monomial_2d_quadrant_volume {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hsmall : s < δ ^ 4) :
    (∫ x in (0 : ℝ)..δ, min δ (Real.sqrt s / x)) =
      (1 / 2) * Real.sqrt s * Real.log (1 / s) + Real.sqrt s * (1 + 2 * Real.log δ) := by
  let x0 : ℝ := Real.sqrt s / δ
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt : x0 < δ := by
    dsimp [x0]
    rw [div_lt_iff₀ hδ]
    have hsq : Real.sqrt s < δ ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith [show (δ ^ 2) ^ 2 = δ ^ 4 by ring]
    linarith [show δ * δ = δ ^ 2 by ring]
  have hint1 : IntervalIntegrable (fun x : ℝ => min δ (Real.sqrt s / x)) volume 0 x0 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => δ) volume 0 x0 := intervalIntegrable_const
    refine hconst.congr ?_
    intro x hx
    rw [Set.uIoc_of_le hx0_pos.le] at hx
    have hx_pos : 0 < x := hx.1
    have hx_le : x ≤ x0 := hx.2
    symm
    apply min_eq_left
    rw [le_div_iff₀ hx_pos]
    have : δ * x ≤ δ * x0 := mul_le_mul_of_nonneg_left hx_le hδ.le
    dsimp [x0] at this
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  have hint2 : IntervalIntegrable (fun x : ℝ => min δ (Real.sqrt s / x)) volume x0 δ := by
    have hrec : IntervalIntegrable (fun x : ℝ => Real.sqrt s * x⁻¹) volume x0 δ :=
      (intervalIntegral.intervalIntegrable_inv (fun x hx => by
        rw [Set.uIcc_of_le hx0_lt.le] at hx
        exact (lt_of_lt_of_le hx0_pos hx.1).ne') continuousOn_id).const_mul (Real.sqrt s)
    refine hrec.congr ?_
    intro x hx
    rw [Set.uIoc_of_le hx0_lt.le] at hx
    have hx_pos : 0 < x := lt_trans hx0_pos hx.1
    dsimp only
    rw [← div_eq_mul_inv]
    symm
    apply min_eq_right
    rw [div_le_iff₀ hx_pos]
    have : δ * x0 ≤ δ * x := mul_le_mul_of_nonneg_left hx.1.le hδ.le
    dsimp [x0] at this
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : (∫ x in (0 : ℝ)..x0, min δ (Real.sqrt s / x)) = Real.sqrt s := by
    have hcongr : (∫ x in (0 : ℝ)..x0, min δ (Real.sqrt s / x)) = ∫ _ in (0 : ℝ)..x0, δ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le hx0_pos.le] at hx
      apply min_eq_left
      rw [le_div_iff₀ hx.1]
      have : δ * x ≤ δ * x0 := mul_le_mul_of_nonneg_left hx.2 hδ.le
      dsimp [x0] at this
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [x0]; field_simp [hδ.ne']
  have hI2 : (∫ x in x0..δ, min δ (Real.sqrt s / x)) = Real.sqrt s * Real.log (δ / x0) := by
    have hcongr : (∫ x in x0..δ, min δ (Real.sqrt s / x)) =
        ∫ x in x0..δ, Real.sqrt s * x⁻¹ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hx
      rw [Set.uIoc_of_le hx0_lt.le] at hx
      rw [← div_eq_mul_inv]
      apply min_eq_right
      rw [div_le_iff₀ (lt_trans hx0_pos hx.1)]
      have : δ * x0 ≤ δ * x := mul_le_mul_of_nonneg_left hx.1.le hδ.le
      dsimp [x0] at this
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hx0_pos hδ]
  rw [hI1, hI2]
  have hlog : Real.log (δ / x0) = (1 / 2) * Real.log (1 / s) + 2 * Real.log δ := by
    have hratio : δ / x0 = δ ^ 2 / Real.sqrt s := by
      dsimp [x0]; field_simp [hδ.ne', (Real.sqrt_pos.mpr hs).ne']
    rw [hratio, Real.log_div (by positivity) (Real.sqrt_pos.mpr hs).ne',
      Real.log_pow, Real.log_sqrt hs.le, Real.log_div one_ne_zero hs.ne', Real.log_one]
    push_cast; ring
  rw [hlog]; ring

/-! ## Section 5: Global Real-Analytic Monomial-Crossing Torus Benchmarks -/

/-- The 4-parallel-gate real-analytic monomial-crossing potential on `𝕋²`:
    `L₀(x₁, x₂) = (1 - cos x₁)(1 - cos x₂)(2 + cos x₁ + cos x₂)`. -/
noncomputable def L0 (x y : ℝ) : ℝ :=
  (1 - Real.cos x) * (1 - Real.cos y) * (2 + Real.cos x + Real.cos y)

/-- Positive tilt breaking the 4-fold degeneracy to a unique Morse saddle at `(π, -π/2)`. -/
noncomputable def tilt (x y : ℝ) : ℝ :=
  1 + (1 / 4) * (1 + Real.cos x) + (1 / 4) * (1 + Real.sin y)

/-- The unique-Morse-gate real-analytic monomial-crossing potential on `𝕋²`. -/
noncomputable def Lmon (x y : ℝ) : ℝ :=
  L0 x y * tilt x y

theorem tilt_ge_one (x y : ℝ) : 1 ≤ tilt x y := by
  unfold tilt
  linarith [Real.neg_one_le_cos x, Real.neg_one_le_sin y]

theorem L0_nonneg (x y : ℝ) : 0 ≤ L0 x y := by
  unfold L0
  have h1 : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]
  have h2 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  have h3 : 0 ≤ 2 + Real.cos x + Real.cos y := by
    linarith [Real.neg_one_le_cos x, Real.neg_one_le_cos y]
  exact mul_nonneg (mul_nonneg h1 h2) h3

theorem Lmon_nonneg (x y : ℝ) : 0 ≤ Lmon x y :=
  mul_nonneg (L0_nonneg x y) (by linarith [tilt_ge_one x y])

/-- Exact characterization of the zero set `W₀ = K_A ⊔ K_B`:
    `Lmon x y = 0 ↔ cos x = 1 ∨ cos y = 1 ∨ (cos x = -1 ∧ cos y = -1)`. -/
theorem Lmon_eq_zero_iff (x y : ℝ) :
    Lmon x y = 0 ↔ Real.cos x = 1 ∨ Real.cos y = 1 ∨ (Real.cos x = -1 ∧ Real.cos y = -1) := by
  unfold Lmon L0
  have ht : tilt x y ≠ 0 := by linarith [tilt_ge_one x y]
  rw [mul_eq_zero, or_iff_left ht, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro ((h1 | h2) | h3)
    · left; linarith
    · right; left; linarith
    · right; right
      have hx := Real.neg_one_le_cos x
      have hy := Real.neg_one_le_cos y
      constructor <;> linarith
  · rintro (h1 | h2 | ⟨hx, hy⟩)
    · left; left; linarith
    · left; right; linarith
    · right; linarith

/-- Separating curve lower bound for `L0`: on `cos x + cos y = -1`, `L0 x y ≥ 2`,
    with equality iff `(cos x = -1 ∧ cos y = 0) ∨ (cos x = 0 ∧ cos y = -1)` (the 4 saddles). -/
theorem L0_separating_curve_bound {x y : ℝ} (hsep : Real.cos x + Real.cos y = -1) :
    2 ≤ L0 x y ∧
      (L0 x y = 2 ↔ (Real.cos x = -1 ∧ Real.cos y = 0) ∨ (Real.cos x = 0 ∧ Real.cos y = -1)) := by
  have hcy : Real.cos y = -1 - Real.cos x := by linarith
  have hval : L0 x y = 2 - Real.cos x * (Real.cos x + 1) := by
    unfold L0; rw [hcy]; ring
  have hcx_ge : -1 ≤ Real.cos x := Real.neg_one_le_cos x
  have hcx_le : Real.cos x ≤ 0 := by linarith [Real.neg_one_le_cos y]
  have hprod : Real.cos x * (Real.cos x + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hcx_le (by linarith)
  constructor
  · linarith
  · rw [hval]
    constructor
    · intro heq
      have hz : Real.cos x * (Real.cos x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hz with hx0 | hx1
      · right; exact ⟨hx0, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> rw [hx] <;> ring

/-- Separating curve lower bound for `Lmon`: on `cos x + cos y = -1`, `Lmon x y ≥ 2`,
    with equality iff `cos x = -1 ∧ sin y = -1` (the unique saddle `z* = (π, -π/2) mod 2π`). -/
theorem Lmon_separating_curve_unique {x y : ℝ} (hsep : Real.cos x + Real.cos y = -1) :
    2 ≤ Lmon x y ∧ (Lmon x y = 2 ↔ Real.cos x = -1 ∧ Real.sin y = -1) := by
  have ⟨hL0_ge, hL0_eq⟩ := L0_separating_curve_bound hsep
  have ht_ge := tilt_ge_one x y
  constructor
  · unfold Lmon; nlinarith
  · constructor
    · intro heq
      unfold Lmon at heq
      have hL0_is_2 : L0 x y = 2 := by nlinarith
      have ht_is_1 : tilt x y = 1 := by nlinarith
      unfold tilt at ht_is_1
      have hx := Real.neg_one_le_cos x
      have hy := Real.neg_one_le_sin y
      constructor <;> linarith
    · rintro ⟨hx, hsy⟩
      have hcy : Real.cos y = 0 := by linarith
      have hL0 : L0 x y = 2 := hL0_eq.mpr (Or.inl ⟨hx, hcy⟩)
      have ht : tilt x y = 1 := by unfold tilt; rw [hx, hsy]; ring
      unfold Lmon; rw [hL0, ht, mul_one]

/-- Attaining path upper bound: along `γ*(t) = (π, -π t)` (`t ∈ [0, 1]`),
    `Lmon (π, -π t) ≤ 2`, with equality iff `t = 1/2` (i.e. `z* = (π, -π/2)`). -/
theorem Lmon_attaining_path_unique {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Lmon Real.pi (-Real.pi * t) ≤ 2 ∧
      (Lmon Real.pi (-Real.pi * t) = 2 ↔ t = 1 / 2) := by
  have hs_nonpos : Real.sin (-Real.pi * t) ≤ 0 := by
    rw [neg_mul, Real.sin_neg]
    have hnn : 0 ≤ Real.sin (Real.pi * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    linarith
  have hs_ge : -1 ≤ Real.sin (-Real.pi * t) := Real.neg_one_le_sin _
  have hval : Lmon Real.pi (-Real.pi * t) =
      2 * (Real.sin (-Real.pi * t)) ^ 2 * (1 + (1 / 4) * (1 + Real.sin (-Real.pi * t))) := by
    unfold Lmon L0 tilt
    rw [Real.cos_pi]
    have hsq : 1 - (Real.cos (-Real.pi * t)) ^ 2 = (Real.sin (-Real.pi * t)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (-Real.pi * t)]
    have hfac : (1 - (-1 : ℝ)) * (1 - Real.cos (-Real.pi * t)) *
        (2 + (-1 : ℝ) + Real.cos (-Real.pi * t)) =
        2 * (1 - (Real.cos (-Real.pi * t)) ^ 2) := by ring
    rw [hfac, hsq]; ring
  set s := Real.sin (-Real.pi * t) with hs_def
  have hdiff : 2 - 2 * s ^ 2 * (1 + (1 / 4) * (1 + s)) =
      -(s + 1) * (s ^ 2 + 4 * s - 4) / 2 := by ring
  have hquad : s ^ 2 + 4 * s - 4 < 0 := by nlinarith
  have hle : Lmon Real.pi (-Real.pi * t) ≤ 2 := by
    rw [hval]; nlinarith
  constructor
  · exact hle
  · constructor
    · intro heq
      rw [hval] at heq
      have hs_eq : s = -1 := by nlinarith
      have hsin_pi : Real.sin (Real.pi * t) = 1 := by
        rw [hs_def, neg_mul, Real.sin_neg] at hs_eq; linarith
      have hangle : Real.pi * t = Real.pi / 2 := by
        have hcos0 : Real.cos (Real.pi * t) = 0 := by
          have := Real.sin_sq_add_cos_sq (Real.pi * t)
          rw [hsin_pi] at this
          nlinarith
        have hmem1 : Real.pi * t ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        have hmem2 : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
        exact Real.strictAntiOn_cos.injOn hmem1 hmem2 (by rw [hcos0, Real.cos_pi_div_two])
      nlinarith [Real.pi_pos]
    · intro ht
      rw [hval, hs_def, ht]
      have harg : -Real.pi * (1 / 2 : ℝ) = -(Real.pi / 2) := by ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
      norm_num

/-- Exact value, vanishing gradient, and diagonal Hessian `diag(3/2, -7/2)` of `Lmon`
    at the unique Morse saddle `z* = (π, -π/2)`. -/
theorem Lmon_saddle_value : Lmon Real.pi (-(Real.pi / 2)) = 2 := by
  unfold Lmon L0 tilt
  rw [Real.cos_pi, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

theorem Lmon_saddle_grad_and_hessian :
    deriv (fun x => Lmon x (-(Real.pi / 2))) Real.pi = 0 ∧
    deriv (fun y => Lmon Real.pi y) (-(Real.pi / 2)) = 0 ∧
    deriv (deriv (fun x => Lmon x (-(Real.pi / 2)))) Real.pi = 3 / 2 ∧
    deriv (deriv (fun y => Lmon Real.pi y)) (-(Real.pi / 2)) = -(7 / 2) ∧
    deriv (fun y => deriv (fun x => Lmon x y) Real.pi) (-(Real.pi / 2)) = 0 := by
  have hx_simp : (fun x => Lmon x (-(Real.pi / 2))) =
      (fun x => (1 - Real.cos x) * (2 + Real.cos x) * (1 + (1 / 4) * (1 + Real.cos x))) := by
    ext x; unfold Lmon L0 tilt
    rw [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hy_simp : (fun y => Lmon Real.pi y) =
      (fun y => 2 * (1 - Real.cos y) * (1 + Real.cos y) * (1 + (1 / 4) * (1 + Real.sin y))) := by
    ext y; unfold Lmon L0 tilt
    rw [Real.cos_pi]; ring
  have hdx : ∀ x, HasDerivAt
      (fun x => (1 - Real.cos x) * (2 + Real.cos x) * (1 + (1 / 4) * (1 + Real.cos x)))
      (Real.sin x * ((1 + 2 * Real.cos x) * (1 + (1 / 4) * (1 + Real.cos x)) -
        (1 / 4) * (1 - Real.cos x) * (2 + Real.cos x))) x := by
    intro x
    have hc := Real.hasDerivAt_cos x
    have h1 : HasDerivAt (fun x => 1 - Real.cos x) (Real.sin x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hc).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => 2 + Real.cos x) (-Real.sin x) x :=
      ((hasDerivAt_const x (2 : ℝ)).add hc).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => 1 + (1 / 4) * (1 + Real.cos x)) (-(1 / 4) * Real.sin x) x :=
      ((hasDerivAt_const x (1 : ℝ)).add
        (((hasDerivAt_const x (1 : ℝ)).add hc).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
    have h12 : HasDerivAt (fun x => (1 - Real.cos x) * (2 + Real.cos x))
        (Real.sin x * (1 + 2 * Real.cos x)) x :=
      (h1.mul h2).congr_deriv (by ring)
    exact (h12.mul h3).congr_deriv (by ring)
  have hdx_eq : deriv (fun x => Lmon x (-(Real.pi / 2))) =
      fun x => Real.sin x * ((1 + 2 * Real.cos x) * (1 + (1 / 4) * (1 + Real.cos x)) -
        (1 / 4) * (1 - Real.cos x) * (2 + Real.cos x)) := by
    rw [hx_simp]; ext x; exact (hdx x).deriv
  have hdy : ∀ y, HasDerivAt
      (fun y => 2 * (1 - Real.cos y) * (1 + Real.cos y) * (1 + (1 / 4) * (1 + Real.sin y)))
      (4 * Real.sin y * Real.cos y * (1 + (1 / 4) * (1 + Real.sin y)) +
        (1 / 2) * (1 - (Real.cos y) ^ 2) * Real.cos y) y := by
    intro y
    have hc := Real.hasDerivAt_cos y
    have hs := Real.hasDerivAt_sin y
    have h1 : HasDerivAt (fun y => 2 * (1 - Real.cos y)) (2 * Real.sin y) y :=
      (((hasDerivAt_const y (1 : ℝ)).sub hc).const_mul (2 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => 1 + Real.cos y) (-Real.sin y) y :=
      ((hasDerivAt_const y (1 : ℝ)).add hc).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y => 1 + (1 / 4) * (1 + Real.sin y)) ((1 / 4) * Real.cos y) y :=
      ((hasDerivAt_const y (1 : ℝ)).add
        (((hasDerivAt_const y (1 : ℝ)).add hs).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
    have h12 : HasDerivAt (fun y => 2 * (1 - Real.cos y) * (1 + Real.cos y))
        (4 * Real.sin y * Real.cos y) y :=
      (h1.mul h2).congr_deriv (by ring)
    exact (h12.mul h3).congr_deriv (by ring)
  have hdy_eq : deriv (fun y => Lmon Real.pi y) =
      fun y => 4 * Real.sin y * Real.cos y * (1 + (1 / 4) * (1 + Real.sin y)) +
        (1 / 2) * (1 - (Real.cos y) ^ 2) * Real.cos y := by
    rw [hy_simp]; ext y; exact (hdy y).deriv
  have hdx_y_zero : ∀ y, deriv (fun x => Lmon x y) Real.pi = 0 := by
    intro y
    have hc := Real.hasDerivAt_cos Real.pi
    have h1 : HasDerivAt (fun x => 1 - Real.cos x) 0 Real.pi := by
      exact ((hasDerivAt_const Real.pi (1 : ℝ)).sub hc).congr_deriv (by rw [Real.sin_pi]; ring)
    have h2 : HasDerivAt (fun x => 2 + Real.cos x + Real.cos y) 0 Real.pi := by
      exact (((hasDerivAt_const Real.pi (2 : ℝ)).add hc).add
        (hasDerivAt_const Real.pi (Real.cos y))).congr_deriv (by rw [Real.sin_pi]; ring)
    have h3 : HasDerivAt (fun x => tilt x y) 0 Real.pi := by
      unfold tilt
      exact (((hasDerivAt_const Real.pi (1 : ℝ)).add
        (((hasDerivAt_const Real.pi (1 : ℝ)).add hc).const_mul (1 / 4 : ℝ))).add
        (hasDerivAt_const Real.pi ((1 / 4) * (1 + Real.sin y)))).congr_deriv
        (by rw [Real.sin_pi]; ring)
    have hL : HasDerivAt (fun x => Lmon x y) 0 Real.pi := by
      unfold Lmon L0
      exact (((h1.mul (hasDerivAt_const Real.pi (1 - Real.cos y))).mul h2).mul h3).congr_deriv
        (by ring)
    exact hL.deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hdx_eq]; simp [Real.sin_pi]
  · rw [hdy_eq]; simp [Real.cos_neg, Real.cos_pi_div_two]
  · rw [hdx_eq]
    have hs := Real.hasDerivAt_sin Real.pi
    have hc := Real.hasDerivAt_cos Real.pi
    have hA : HasDerivAt (fun x => 1 + 2 * Real.cos x) 0 Real.pi := by
      exact ((hasDerivAt_const Real.pi (1 : ℝ)).add (hc.const_mul (2 : ℝ))).congr_deriv
        (by rw [Real.sin_pi]; ring)
    have hB : HasDerivAt (fun x => 1 + (1 / 4) * (1 + Real.cos x)) 0 Real.pi := by
      exact ((hasDerivAt_const Real.pi (1 : ℝ)).add
        (((hasDerivAt_const Real.pi (1 : ℝ)).add hc).const_mul (1 / 4 : ℝ))).congr_deriv
        (by rw [Real.sin_pi]; ring)
    have hC : HasDerivAt (fun x => (1 / 4) * (1 - Real.cos x)) 0 Real.pi := by
      exact (((hasDerivAt_const Real.pi (1 : ℝ)).sub hc).const_mul (1 / 4 : ℝ)).congr_deriv
        (by rw [Real.sin_pi]; ring)
    have hD : HasDerivAt (fun x => 2 + Real.cos x) 0 Real.pi := by
      exact ((hasDerivAt_const Real.pi (2 : ℝ)).add hc).congr_deriv
        (by rw [Real.sin_pi]; ring)
    have hddx : HasDerivAt
        (fun x => Real.sin x * ((1 + 2 * Real.cos x) * (1 + (1 / 4) * (1 + Real.cos x)) -
          (1 / 4) * (1 - Real.cos x) * (2 + Real.cos x)))
        (3 / 2) Real.pi := by
      exact (hs.mul ((hA.mul hB).sub (hC.mul hD))).congr_deriv (by
        rw [Real.sin_pi, Real.cos_pi]; norm_num)
    exact hddx.deriv
  · rw [hdy_eq]
    have hs := Real.hasDerivAt_sin (-(Real.pi / 2))
    have hc := Real.hasDerivAt_cos (-(Real.pi / 2))
    have h1 : HasDerivAt
        (fun y => 4 * Real.sin y * Real.cos y * (1 + (1 / 4) * (1 + Real.sin y)))
        (-4) (-(Real.pi / 2)) := by
      have ha : HasDerivAt (fun y => 4 * Real.sin y) (4 * Real.cos (-(Real.pi / 2))) (-(Real.pi / 2)) :=
        hs.const_mul 4
      have hb : HasDerivAt (fun y => 1 + (1 / 4) * (1 + Real.sin y))
          ((1 / 4) * Real.cos (-(Real.pi / 2))) (-(Real.pi / 2)) :=
        ((hasDerivAt_const _ (1 : ℝ)).add
          (((hasDerivAt_const _ (1 : ℝ)).add hs).const_mul (1 / 4 : ℝ))).congr_deriv (by ring)
      exact ((ha.mul hc).mul hb).congr_deriv (by
        rw [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]; norm_num)
    have h2 : HasDerivAt
        (fun y => (1 / 2) * (1 - (Real.cos y) ^ 2) * Real.cos y)
        (1 / 2) (-(Real.pi / 2)) := by
      have hsq : HasDerivAt (fun y => (1 / 2) * (1 - (Real.cos y) ^ 2))
          (Real.cos (-(Real.pi / 2)) * Real.sin (-(Real.pi / 2))) (-(Real.pi / 2)) :=
        (((hasDerivAt_const _ (1 : ℝ)).sub (hc.pow 2)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      exact (hsq.mul hc).congr_deriv (by
        rw [Real.sin_neg, Real.sin_pi_div_two, Real.cos_neg, Real.cos_pi_div_two]; norm_num)
    exact (h1.add h2).congr_deriv (by norm_num) |>.deriv
  · simp_rw [hdx_y_zero]
    exact deriv_const (-(Real.pi / 2)) (0 : ℝ)

/-- Exact closed-form Eyring–Kramers prefactor for `Lmon`:
    `a_A = 4/√7`, `λ_A = 1/2`, `d = 2`, `μ_- = 7/2`, `|det H_z| = 21/4`,
    yielding `C = 2√(3π)/7`. -/
theorem Lmon_exact_prefactor :
    eyringKramersPrefactor 2 (4 / Real.sqrt 7) (1 / 2) (7 / 2) (21 / 4) =
      2 * Real.sqrt (3 * Real.pi) / 7 := by
  rw [eyringKramersPrefactor_closed_form]
  have hG : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h21 : Real.sqrt (21 / 4 : ℝ) = Real.sqrt 7 * Real.sqrt 3 / 2 := by
    rw [show (21 / 4 : ℝ) = (7 * 3) / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h3pi : Real.sqrt (3 * Real.pi) = Real.sqrt 3 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [hG, h21, h3pi]
  norm_num
  have h7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h7]
  ring

/-- Exact closed-form Eyring–Kramers prefactor for the 4-parallel-gate benchmark `L0`:
    `a_A = 2`, `λ_A = 1/2`, `d = 2`, 4 saddles each with `μ_- = 4, |det H| = 4` (`c_j = 2`),
    total parallel conductance `C_eff = 8`, yielding `C₀ = √π / 8`. -/
theorem L0_four_gate_exact_prefactor :
    (2 * Real.Gamma ((1 / 2 : ℝ) + 1)) /
      (∑ _ : Fin 4, morseConductance 2 4 4) = Real.sqrt Real.pi / 8 := by
  unfold morseConductance
  have hG : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hG, h4]
  norm_num
  ring

#print axioms morse_unstable_integral
#print axioms morse_stable_integral_prod
#print axioms morse_capacity_prefactor
#print axioms schur_complement_lower_bound
#print axioms odd_interval_integral_zero
#print axioms igusa_residue_to_gibbs_mass
#print axioms classical_eyring_kramers_reduction
#print axioms reversibility_ratio_cancellation
#print axioms period_rescaling_invariance
#print axioms parallel_gates_conductance
#print axioms series_gates_lower_bound
#print axioms series_gates_attained
#print axioms rayleigh_energy_monotone
#print axioms monomial_2d_quadrant_volume
#print axioms Lmon_eq_zero_iff
#print axioms L0_separating_curve_bound
#print axioms Lmon_separating_curve_unique
#print axioms Lmon_attaining_path_unique
#print axioms Lmon_saddle_grad_and_hessian
#print axioms Lmon_exact_prefactor
#print axioms L0_four_gate_exact_prefactor

end MAIS_O74

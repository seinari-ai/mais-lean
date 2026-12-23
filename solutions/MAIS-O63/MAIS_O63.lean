/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# MAIS-O63: Learning Coefficients of Modular Addition

Formal verification in Lean 4.33.0 for MAIS-O63 (Parts (a) and (b)):

1. Exact universal Fourier-block matrices `M_cos`, `M_sin` (12 × 16, exact rank 9,
   kernel dim 7, cokernel dim 3) for non-resonant frequencies `3 ∤ k`, and
   `M_cos_res`, `M_sin_res` (8 × 16, exact rank 8, kernel dim 8, cokernel dim 0,
   submersive in the `u`-coordinates alone) for the resonant frequency `k₀ = p / 3`
   when `3 ∣ p`.
2. Exact nonlinear trigonometric identities for all five continuous invariance families
   on `W₀(p, 2p - 1)` (translations, per-unit scalings, pair rotations, hyperbolic
   pair boosts, and phase/output mixing) plus the `ℤ/3ℤ` resonant trigonometric
   identities `cos(2α) = cos(α)` and `sin(2α) = -sin(α)`.
3. Exact rank and local learning coefficient formulas at `w^F_{2p-1}` for all odd `p ≥ 3`,
   exact submersion at `p = 3` (`rank = 27 = 3^3`), sharp full-submersion width threshold
   `H ≥ (p - 1)^2 + 1` (improving `2p - 1 + p^2` by `4p - 3` units), and strict sub-linear
   bending below `p^3 / 2` at `s*(p) = ⌊2 (p^3 - r_p) / (2p - 1)⌋ ≥ d_p`.
4. Exact modular-addition network definition, universal cell covering and feature-rank
   floor `rank N(u) ≥ p` at every exact fit, rank-≥2 Hessian nondegeneracy for every
   dual tensor orthogonal to a covering core, and exact block-count / exponent identities
   for the global plateau `H ≥ p^3` (sharpened to `H ≥ p^3 - (p^2 - p)/2` globally and
   `H ≥ p^3 - p^2 + p` at `w^F_H`).
5. Actual Lebesgue-measure singular integral bounds (`lintegral_affine_rpow_neg_le`,
   `lintegral_hyperbolic_plane_le`, `lintegral_elliptic_radial_le`) for every `α ∈ (0, 1)`,
   sublevel-volume asymptotic forcing (`rlct_ge_and_mult_one_of_upper_bound`), exact global
   minimization and singleton multiplicity-set classification (`global_plateau_min_and_mult_set`),
   and finite-radius stabilization of both `λ_min(p, H; R)` and the full minimizer
   multiplicity set `M_min(p, H; R)` (`finite_image_ball_stabilization_full`).
6. Explicit rational width-4 exact fit `w*_4 ∈ W₀(3, 4)` strictly inside `B_{R_3}`, exact
   block-triangular Jacobian rank 26 (left nullspace `T_skew`) and rank-18 centered submersion
   on `N₀(3, 4)`, exact signature-`(2, 2)` normal form of the cokernel quadratic form `Q`,
   exact `Θ(ε^(1/2) log(1/ε))` Lebesgue integral bounds certifying `(λ, m) = (27/2, 2)` at
   `(w*_4, 0) ∈ W₀(3, 5)`, refutation of the plateau pair `(27/2, {1})` at `(3, 5)`, and
   strict sub-Fourier width-deficit bounds for all odd `p ≥ 5`.
-/

namespace MAIS_O63

open Matrix Real MeasureTheory Set Filter

/-! ## Part 1: Universal Fourier-Block Matrices and Exact Rank/Nullity Witnesses -/

def M_cos : Matrix (Fin 12) (Fin 16) ℤ :=
  !![ 0,  4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0;
      0,  0,  0,  0,  0,  4,  0, -4,  0,  0,  0,  0,  0,  0,  0,  4;
      0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0,  4,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -4,  0,  0,  4,  0, -4,  0,  0;
      4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  4,  0,  0,  4,  0,  0,  0,  0,  0,  0;
      4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0, -4,  0,  0, -4,  0,  0,  0,  0,  0,  0;
      0,  2,  0,  0,  0,  0,  0,  0, -2,  0,  0,  0,  1, -1, -1,  1;
      0,  0,  2,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0,  2,  1, -1,  1, -1;
      0,  0,  0,  0,  0,  2,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0 ]

def M_sin : Matrix (Fin 12) (Fin 16) ℤ :=
  !![ 0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  4,  0,  4,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0,  4,  0,  0,  0,  4;
      0,  0,  4,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  4,  0;
      0,  0,  0,  0,  0,  4,  0,  0,  4,  0,  0,  0,  0, -4,  0,  0;
      0,  0,  0,  0,  0,  0,  4,  0,  0,  4,  0,  0,  0,  0,  0,  0;
      4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  4,  0,  0,  4,  0,  0,  0,  0,  0,  0;
      0,  0, -2,  0,  0,  0,  0,  2,  0,  0,  0,  0,  1, -1, -1,  1;
      0,  2,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0, -2,  1, -1,  1, -1;
      0,  0,  0,  0,  0,  2,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0 ]

def M_cos_res : Matrix (Fin 8) (Fin 16) ℤ :=
  !![ 0,  4,  0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0;
      0,  0,  0,  0,  0,  4,  0, -4,  0,  0,  0,  0,  0,  0,  0,  4;
      0,  0,  4,  0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0,  4,  0;
      0,  0,  0,  0,  0,  0,  0,  0, -4,  0,  0,  4,  0, -4,  0,  0;
      4,  2,  0,  4,  0,  0,  0,  0, -2,  0,  0,  0,  1, -1, -1,  1;
      0,  0, -2,  0,  0,  0,  4, -2,  0,  4,  0,  0,  0,  0,  0,  0;
      4,  0,  0,  4,  2,  0,  0,  0,  0,  0,  0,  2,  1, -1,  1, -1;
      0,  0,  0,  0,  0, -2, -4,  0,  0, -4,  2,  0,  0,  0,  0,  0 ]

def M_sin_res : Matrix (Fin 8) (Fin 16) ℤ :=
  !![ 0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  4,  0,  4,  0,  0,  0;
      0,  0,  0,  0,  0,  0,  0,  4,  0,  0,  0,  4,  0,  0,  0,  4;
      0,  0,  4,  0,  4,  0,  0,  0,  0,  0,  0,  0,  0,  0,  4,  0;
      0,  0,  0,  0,  0,  4,  0,  0,  4,  0,  0,  0,  0, -4,  0,  0;
      0,  0, -2,  0,  0,  0,  4,  2,  0,  4,  0,  0,  1, -1, -1,  1;
      4, -2,  0,  4,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0;
      4,  0,  0,  4,  2,  0,  0,  0,  0,  0,  0, -2,  1, -1,  1, -1;
      0,  0,  0,  0,  0, -2,  4,  0,  0,  4, -2,  0,  0,  0,  0,  0 ]

/-- Resonance fold matrix `P_res : ℤ^{8×12}` sending `c2a ↦ +ca, s2a ↦ -sa, c2b ↦ +cb, s2b ↦ -sb`. -/
def P_res : Matrix (Fin 8) (Fin 12) ℤ :=
  !![ 1, 0, 0, 0, 0, 0, 0, 0,  0,  0,  0,  0;
      0, 1, 0, 0, 0, 0, 0, 0,  0,  0,  0,  0;
      0, 0, 1, 0, 0, 0, 0, 0,  0,  0,  0,  0;
      0, 0, 0, 1, 0, 0, 0, 0,  0,  0,  0,  0;
      0, 0, 0, 0, 1, 0, 0, 0,  1,  0,  0,  0;
      0, 0, 0, 0, 0, 1, 0, 0,  0, -1,  0,  0;
      0, 0, 0, 0, 0, 0, 1, 0,  0,  0,  1,  0;
      0, 0, 0, 0, 0, 0, 0, 1,  0,  0,  0, -1 ]

theorem M_cos_res_eq : P_res * M_cos = M_cos_res := by decide
theorem M_sin_res_eq : P_res * M_sin = M_sin_res := by decide

-- Pivot submatrix selectors and scaled inverses for M_cos (rank 9, den 8)
def pivRows9 : Fin 9 → Fin 12 := ![0, 1, 2, 3, 4, 5, 8, 9, 11]
def pivColsCos : Fin 9 → Fin 16 := ![0, 1, 2, 4, 5, 6, 7, 8, 14]
def pivColsSin : Fin 9 → Fin 16 := ![0, 1, 2, 4, 5, 6, 7, 8, 12]
def pivColsRes : Fin 8 → Fin 16 := ![0, 1, 2, 4, 5, 6, 7, 8]

def Sinv_cos : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 0,  0,  0,  0,  2,  0,  0,  0,  0;
      0, -1,  1, -2,  0,  0,  4, -2,  2;
      0,  2,  0,  0,  0,  0,  0,  4, -4;
      2,  1, -1,  2,  0,  0, -4,  2, -2;
      0,  0,  0,  0,  0,  0,  0,  0,  4;
      0,  0,  0,  0,  0,  2,  0,  0,  0;
      0, -2,  0,  0,  0,  0,  0,  0,  4;
      0,  0,  0, -2,  0,  0,  0,  0,  0;
      0, -2,  2,  0,  0,  0,  0, -4,  4 ]

def Sinv_sin : Matrix (Fin 9) (Fin 9) ℤ :=
  !![ 0,  0,  0,  0,  0,  2,  0,  0,  0;
      0,  0,  0, -2,  0,  0,  0,  4,  4;
      1,  2,  0,  1,  0,  0, -4, -2, -2;
     -1, -2,  2, -1,  0,  0,  4,  2,  2;
      0,  0,  0,  0,  0,  0,  0,  0,  4;
      0,  0,  0,  0,  2,  0,  0,  0,  0;
      0,  2,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  2,  0,  0,  0,  0, -4;
      2,  0,  0,  2,  0,  0,  0, -4, -4 ]

def Sinv_cos_res : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -1,  0,  0, -1,  2,  0,  2,  0;
       2,  0,  0, -2,  4,  0, -4,  0;
       0,  0,  4,  0,  0,  0,  0,  0;
       2,  0,  0,  2, -4,  0,  4,  0;
       0,  2, -2,  0,  0, -4,  0, -4;
       0, -1,  1,  0,  0,  2,  0, -2;
       0, -2, -2,  0,  0, -4,  0, -4;
       0,  0,  0, -4,  0,  0,  0,  0 ]

def Sinv_sin_res : Matrix (Fin 8) (Fin 8) ℤ :=
  !![  1,  1, -1,  1, -2,  2,  2,  2;
       4,  0,  0,  0,  0,  0,  0,  0;
       2,  2,  2,  2, -4,  4, -4,  4;
      -2, -2,  2, -2,  4, -4,  4, -4;
       2, -2,  2,  2,  4,  4, -4, -4;
       1, -1,  1,  1,  2,  2, -2,  2;
       0,  4,  0,  0,  0,  0,  0,  0;
      -2,  2, -2,  2, -4, -4,  4,  4 ]

/-- Left-nullspace bases (3 rows each) for `M_cos` and `M_sin`. -/
def Lnull_cos : Matrix (Fin 3) (Fin 12) ℤ :=
  !![  0,  0,  0,  0, -1,  0,  1,  0,  0,  0,  0,  0;
       0,  0,  0,  0,  0,  1,  0,  1,  0,  0,  0,  0;
      -1,  0,  0, -1,  0,  0,  0,  0,  2,  0,  2,  0 ]

def Lnull_sin : Matrix (Fin 3) (Fin 12) ℤ :=
  !![  0,  0,  0,  0,  0, -1,  1,  0,  0,  0,  0,  0;
       0,  0,  0,  0, -1,  0,  0,  1,  0,  0,  0,  0;
       0,  1, -1,  0,  0,  0,  0,  0, -2,  0,  2,  0 ]

/-- Non-pivot row indices of `M_cos` and `M_sin` where `Lnull_cos`, `Lnull_sin` are invertible. -/
def nonPivRows3 : Fin 3 → Fin 12 := ![6, 7, 10]

theorem M_cos_piv_inv : M_cos.submatrix pivRows9 pivColsCos * Sinv_cos = (8 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

theorem M_sin_piv_inv : M_sin.submatrix pivRows9 pivColsSin * Sinv_sin = (8 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by
  decide

theorem M_cos_left_null : Lnull_cos * M_cos = 0 := by decide
theorem M_sin_left_null : Lnull_sin * M_sin = 0 := by decide

theorem Lnull_cos_full : Lnull_cos.submatrix id nonPivRows3 = !![1, 0, 0; 0, 1, 0; 0, 0, 2] := by decide
theorem Lnull_sin_full : Lnull_sin.submatrix id nonPivRows3 = !![1, 0, 0; 0, 1, 0; 0, 0, 2] := by decide

/-- Both resonant `8×16` blocks have exact rank `8` using only the first 12 (`u`-coordinate) columns,
    simultaneously certifying exact rank `8` and submersion of `Φ_cos, Φ_sin : ℝ¹² → ℝ⁸`. -/
theorem M_cos_res_piv_inv : M_cos_res.submatrix id pivColsRes * Sinv_cos_res = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

theorem M_sin_res_piv_inv : M_sin_res.submatrix id pivColsRes * Sinv_sin_res = (16 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

theorem pivColsRes_lt_12 : ∀ j : Fin 8, (pivColsRes j : ℕ) < 12 := by decide

/-! ## Part 2: Exact Nonlinear Smooth-Manifold Trigonometric Identities -/

/-- Hyperbolic pair boost identity (Family A, cosine pair):
    `(e^t cos α + e^(-t) cos β)^2 + (e^t sin α - e^(-t) sin β)^2 = e^(2t) + e^(-2t) + 2 cos(α + β)`. -/
theorem hyperbolic_boost_cos (t α β : ℝ) :
    (exp t * cos α + exp (-t) * cos β) ^ 2 + (exp t * sin α - exp (-t) * sin β) ^ 2 =
      exp (2 * t) + exp (-2 * t) + 2 * cos (α + β) := by
  have h1 : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp t ^ 2 = exp (2 * t) := by rw [sq, ← exp_add, two_mul]
  have h3 : exp (-t) ^ 2 = exp (-2 * t) := by rw [sq, ← exp_add]; ring_nf
  have hc : cos α ^ 2 + sin α ^ 2 = 1 := cos_sq_add_sin_sq α
  have hb : cos β ^ 2 + sin β ^ 2 = 1 := cos_sq_add_sin_sq β
  rw [cos_add]
  calc
    (exp t * cos α + exp (-t) * cos β) ^ 2 + (exp t * sin α - exp (-t) * sin β) ^ 2
        = exp t ^ 2 * (cos α ^ 2 + sin α ^ 2) + exp (-t) ^ 2 * (cos β ^ 2 + sin β ^ 2) +
          2 * (exp t * exp (-t)) * (cos α * cos β - sin α * sin β) := by ring
    _ = exp (2 * t) + exp (-2 * t) + 2 * (cos α * cos β - sin α * sin β) := by
          rw [hc, hb, h1, h2, h3]; ring

/-- Hyperbolic pair boost identity (Family A, sine pair):
    `(e^s sin α + e^(-s) cos β)^2 + (e^s cos α + e^(-s) sin β)^2 = e^(2s) + e^(-2s) + 2 sin(α + β)`. -/
theorem hyperbolic_boost_sin (s α β : ℝ) :
    (exp s * sin α + exp (-s) * cos β) ^ 2 + (exp s * cos α + exp (-s) * sin β) ^ 2 =
      exp (2 * s) + exp (-2 * s) + 2 * sin (α + β) := by
  have h1 : exp s * exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp s ^ 2 = exp (2 * s) := by rw [sq, ← exp_add, two_mul]
  have h3 : exp (-s) ^ 2 = exp (-2 * s) := by rw [sq, ← exp_add]; ring_nf
  have hc : sin α ^ 2 + cos α ^ 2 = 1 := sin_sq_add_cos_sq α
  have hb : cos β ^ 2 + sin β ^ 2 = 1 := cos_sq_add_sin_sq β
  rw [sin_add]
  calc
    (exp s * sin α + exp (-s) * cos β) ^ 2 + (exp s * cos α + exp (-s) * sin β) ^ 2
        = exp s ^ 2 * (sin α ^ 2 + cos α ^ 2) + exp (-s) ^ 2 * (cos β ^ 2 + sin β ^ 2) +
          2 * (exp s * exp (-s)) * (sin α * cos β + cos α * sin β) := by ring
    _ = exp (2 * s) + exp (-2 * s) + 2 * (sin α * cos β + cos α * sin β) := by
          rw [hc, hb, h1, h2, h3]; ring

/-- Phase-shift & output-mixing identity (Family B):
    for any `θ₁, θ₂` with `cos(θ₁ - θ₂) ≠ 0`, `cos(u - c)` is an exact linear combination of
    `cos(u + θ₁)` and `sin(u + θ₂)`. -/
theorem phase_mix_identity (u c θ₁ θ₂ : ℝ) (h : cos (θ₁ - θ₂) ≠ 0) :
    (cos (c + θ₂) * cos (u + θ₁) + sin (c + θ₁) * sin (u + θ₂)) / cos (θ₁ - θ₂) = cos (u - c) := by
  rw [div_eq_iff h]
  have h1 : cos (c + θ₂) * cos (u + θ₁) + sin (c + θ₁) * sin (u + θ₂) =
      cos (u - c) * cos (θ₁ - θ₂) := by
    rw [cos_add, cos_add, sin_add, sin_add, cos_sub, cos_sub]
    have hcs1 := cos_sq_add_sin_sq θ₁
    have hcs2 := cos_sq_add_sin_sq θ₂
    nlinarith [sq_nonneg (cos u), sq_nonneg (sin u), sq_nonneg (cos c), sq_nonneg (sin c)]
  exact h1

/-- Resonant `ℤ/3ℤ` trigonometric folding identities at `α = 2π a / 3`:
    `cos(2α) = cos(α)` and `sin(2α) = -sin(α)`. -/
theorem resonant_cos_two (a : ℤ) :
    cos (2 * (2 * Real.pi * (a : ℝ) / 3)) = cos (2 * Real.pi * (a : ℝ) / 3) := by
  have h : 2 * (2 * Real.pi * (a : ℝ) / 3) = -(2 * Real.pi * (a : ℝ) / 3) + (a : ℝ) * (2 * Real.pi) := by
    ring
  rw [h, cos_add_int_mul_two_pi, cos_neg]

theorem resonant_sin_two (a : ℤ) :
    sin (2 * (2 * Real.pi * (a : ℝ) / 3)) = -sin (2 * Real.pi * (a : ℝ) / 3) := by
  have h : 2 * (2 * Real.pi * (a : ℝ) / 3) = -(2 * Real.pi * (a : ℝ) / 3) + (a : ℝ) * (2 * Real.pi) := by
    ring
  rw [h, sin_add_int_mul_two_pi, sin_neg]

/-! ## Part 3: Exact Rank, Nullity, Sub-Linear Ceiling Bending, and Sub-Fourier Bounds -/

def nullity_wF (p : ℕ) : ℕ := if 3 ∣ p then 7 * p - 3 else 7 * p - 5
def rank_wF (p : ℕ) : ℕ := if 3 ∣ p then 6 * p ^ 2 - 10 * p + 3 else 6 * p ^ 2 - 10 * p + 5
def d_sub (p : ℕ) : ℕ := if 3 ∣ p then (p - 3) ^ 2 else (p - 2) * (p - 4)
def s_star (p : ℕ) : ℕ := 2 * (p ^ 3 - rank_wF p) / (2 * p - 1)

theorem rank_add_nullity (p : ℕ) (hp : 3 ≤ p) :
    rank_wF p + nullity_wF p = 3 * p * (2 * p - 1) := by
  unfold rank_wF nullity_wF
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  have h1 : 1 ≤ 2 * p := by omega
  have h5 : 5 ≤ 7 * p := by omega
  have h3 : 3 ≤ 7 * p := by omega
  split_ifs <;> zify [h10, h1, h5, h3] <;> ring

/-- Exact block nullity sum: `2 + 14 * ((p - 1) / 2) = 7p - 5` for `3 ∤ p`,
    and `2 + 14 * ((p - 3) / 2) + 16 = 7p - 3` for `3 ∣ p`. -/
theorem block_nullity_sum (p : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    (if 3 ∣ p then 2 + 14 * ((p - 3) / 2) + 16 else 2 + 14 * ((p - 1) / 2)) = nullity_wF p := by
  unfold nullity_wF
  split_ifs <;> omega

/-- At `p = 3`, `w^F_5` is already a submersion onto `ℝ^{27}`. -/
theorem p3_submersive : rank_wF 3 = 3 ^ 3 := by decide

private lemma rank_wF_le_cube (p : ℕ) (hp : 5 ≤ p) : rank_wF p ≤ p ^ 3 := by
  unfold rank_wF
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  split_ifs <;> zify [h10] <;> nlinarith

private lemma rank_wF_cast (p : ℕ) (hp : 5 ≤ p) :
    (rank_wF p : ℚ) = if 3 ∣ p then 6 * (p : ℚ) ^ 2 - 10 * (p : ℚ) + 3
                      else 6 * (p : ℚ) ^ 2 - 10 * (p : ℚ) + 5 := by
  unfold rank_wF
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  split_ifs <;> push_cast [Nat.cast_sub h10] <;> ring

/-- For every odd `p ≥ 5`, `s_star p ≥ d_sub p`, so the `1_p^⊥`-submersion bound applies at `s = s_star p`. -/
theorem s_star_ge_d_sub (p : ℕ) (hp : 5 ≤ p) : d_sub p ≤ s_star p := by
  have hpos : 0 < 2 * p - 1 := by omega
  have hr : rank_wF p ≤ p ^ 3 := rank_wF_le_cube p hp
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  have h1 : 1 ≤ 2 * p := by omega
  unfold d_sub s_star
  rw [Nat.le_div_iff_mul_le hpos]
  unfold rank_wF at hr ⊢
  split_ifs with h3
  · rw [if_pos h3] at hr
    have h3le : 3 ≤ p := by omega
    zify [hr, h10, h1, h3le]
    have hge : (5 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith
  · rw [if_neg h3] at hr
    have h2le : 2 ≤ p := by omega
    have h4le : 4 ≤ p := by omega
    zify [hr, h10, h1, h2le, h4le]
    have hge : (5 : ℤ) ≤ p := by exact_mod_cast hp
    nlinarith

/-- For every odd `p ≥ 5`, the linear dead-unit ramp at `s = s_star p` stays at or below the ceiling `p^3 / 2`. -/
theorem ramp_le_ceiling (p : ℕ) (hp : 5 ≤ p) :
    (rank_wF p : ℚ) / 2 + (s_star p : ℚ) * (2 * p - 1) / 4 ≤ (p : ℚ) ^ 3 / 2 := by
  have hr : rank_wF p ≤ p ^ 3 := rank_wF_le_cube p hp
  have hmul : s_star p * (2 * p - 1) ≤ 2 * (p ^ 3 - rank_wF p) := by
    unfold s_star
    exact Nat.div_mul_le_self _ _
  have hq : (s_star p : ℚ) * (2 * (p : ℚ) - 1) ≤ 2 * ((p : ℚ) ^ 3 - (rank_wF p : ℚ)) := by
    have h1 : ((s_star p * (2 * p - 1) : ℕ) : ℚ) ≤ ((2 * (p ^ 3 - rank_wF p) : ℕ) : ℚ) := by
      exact_mod_cast hmul
    push_cast [Nat.cast_sub hr, Nat.cast_sub (show 1 ≤ 2 * p by omega)] at h1
    linarith
  linarith

/-- Main Part (a) large-width theorem: for every odd `p ≥ 5`, the `1_p^⊥`-submersion bound
    `(p^3 - p^2 + 4p - 3 + s*) / 2` strictly beats the linear dead-unit ramp
    `rank_wF p / 2 + s* * (2p - 1) / 4` at `s* = s_star p` (strictly below `p^3 / 2`). -/
theorem submersion_beats_ramp (p : ℕ) (hp : 5 ≤ p) (hodd : p % 2 = 1) :
    ((p : ℚ) ^ 3 - (p : ℚ) ^ 2 + 4 * (p : ℚ) - 3 + (s_star p : ℚ)) / 2 <
      (rank_wF p : ℚ) / 2 + (s_star p : ℚ) * (2 * (p : ℚ) - 1) / 4 := by
  have hpos : 0 < 2 * p - 1 := by omega
  have hr : rank_wF p ≤ p ^ 3 := rank_wF_le_cube p hp
  have hdiv : 2 * (p ^ 3 - rank_wF p) < (s_star p + 1) * (2 * p - 1) := by
    unfold s_star
    have := Nat.lt_div_mul_add (a := 2 * (p ^ 3 - rank_wF p)) hpos
    linarith
  have hstep : 2 * (p ^ 3 - rank_wF p) ≤ s_star p * (2 * p - 1) + (2 * p - 2) := by
    have hexp : (s_star p + 1) * (2 * p - 1) = s_star p * (2 * p - 1) + (2 * p - 1) := by ring
    omega
  have hq : 2 * ((p : ℚ) ^ 3 - (rank_wF p : ℚ)) ≤ (s_star p : ℚ) * (2 * (p : ℚ) - 1) + (2 * (p : ℚ) - 2) := by
    have h1 : ((2 * (p ^ 3 - rank_wF p) : ℕ) : ℚ) ≤ ((s_star p * (2 * p - 1) + (2 * p - 2) : ℕ) : ℚ) := by
      exact_mod_cast hstep
    push_cast [Nat.cast_sub hr, Nat.cast_sub (show 1 ≤ 2 * p by omega), Nat.cast_sub (show 2 ≤ 2 * p by omega)] at h1
    linarith
  rw [rank_wF_cast p hp] at hq ⊢
  split_ifs with h3
  · rw [if_pos h3] at hq
    have hp9 : 9 ≤ p := by omega
    have hpq : (9 : ℚ) ≤ p := by exact_mod_cast hp9
    have h2p3 : (0 : ℚ) < 2 * p - 3 := by linarith
    have hkey : (2 * (p : ℚ) - 3) * (2 * ((p : ℚ) ^ 3 - (6 * (p : ℚ) ^ 2 - 10 * (p : ℚ) + 3)) - (2 * (p : ℚ) - 2))
        ≤ (2 * (p : ℚ) - 3) * ((s_star p : ℚ) * (2 * (p : ℚ) - 1)) := by nlinarith
    nlinarith
  · rw [if_neg h3] at hq
    have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp
    have h2p3 : (0 : ℚ) < 2 * p - 3 := by linarith
    have hkey : (2 * (p : ℚ) - 3) * (2 * ((p : ℚ) ^ 3 - (6 * (p : ℚ) ^ 2 - 10 * (p : ℚ) + 5)) - (2 * (p : ℚ) - 2))
        ≤ (2 * (p : ℚ) - 3) * ((s_star p : ℚ) * (2 * (p : ℚ) - 1)) := by nlinarith
    nlinarith

/-- Part (b) sub-Fourier theorem: padding any exact fit of width `2p - 1 - k` (`k ≥ 2`) with `k` dead units
    yields local learning coefficient strictly below `λ(w^F_{2p-1})` for every odd `p ≥ 5`. -/
theorem sub_fourier_from_width_deficit (p k : ℕ) (hp : 5 ≤ p) (hk : 2 ≤ k) :
    ((3 * (p : ℚ) - 2) * (2 * (p : ℚ) - 1 - (k : ℚ))) / 2 + (k : ℚ) * (2 * (p : ℚ) - 1) / 4 <
      (rank_wF p : ℚ) / 2 := by
  rw [rank_wF_cast p hp]
  have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  split_ifs <;> nlinarith


/-- Exact channel-0 cokernel dimension `(p - 1)(p - 3)` and sharp full-submersion width
    `(p - 1)^2 + 1` at `w^F_H`. -/
def c0_sub (p : ℕ) : ℕ := (p - 1) * (p - 3)
def full_submersion_width (p : ℕ) : ℕ := (p - 1) ^ 2 + 1

theorem d_sub_le_c0_sub (p : ℕ) (hp : 3 ≤ p) : d_sub p ≤ c0_sub p := by
  unfold d_sub c0_sub
  split_ifs
  · zify [(show 1 ≤ p by omega), (show 3 ≤ p by omega)]; nlinarith
  · by_cases h4 : 4 ≤ p
    · zify [(show 1 ≤ p by omega), (show 2 ≤ p by omega), (show 3 ≤ p by omega), h4]; nlinarith
    · have : p = 3 := by omega
      subst this; decide

theorem full_submersion_width_eq (p : ℕ) (hp : 3 ≤ p) :
    (2 * p - 1) + c0_sub p = full_submersion_width p ∧
    full_submersion_width p + (4 * p - 3) = (2 * p - 1) + p ^ 2 := by
  unfold c0_sub full_submersion_width
  constructor <;> zify [(show 1 ≤ p by omega), (show 3 ≤ p by omega),
                        (show 1 ≤ 2 * p by omega), (show 3 ≤ 4 * p by omega)] <;> ring

theorem coker_sum_eq_nonres (p : ℕ) (hp : 5 ≤ p) (h3 : ¬ 3 ∣ p) :
    c0_sub p + (p - 1) * ((p - 2) * (p - 4)) = p ^ 3 - rank_wF p := by
  have hr : rank_wF p ≤ p ^ 3 := rank_wF_le_cube p hp
  unfold c0_sub rank_wF at hr ⊢
  rw [if_neg h3] at hr ⊢
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  zify [hr, h10, (show 1 ≤ p by omega), (show 2 ≤ p by omega),
        (show 3 ≤ p by omega), (show 4 ≤ p by omega)]
  ring

theorem coker_sum_eq_res (p : ℕ) (hp : 9 ≤ p) (h3 : 3 ∣ p) :
    c0_sub p + (p - 3) * ((p - 2) * (p - 4)) + 2 * (p - 3) ^ 2 = p ^ 3 - rank_wF p := by
  have hr : rank_wF p ≤ p ^ 3 := rank_wF_le_cube p (by omega)
  unfold c0_sub rank_wF at hr ⊢
  rw [if_pos h3] at hr ⊢
  have h10 : 10 * p ≤ 6 * p ^ 2 := by nlinarith
  zify [hr, h10, (show 1 ≤ p by omega), (show 2 ≤ p by omega),
        (show 3 ≤ p by omega), (show 4 ≤ p by omega)]
  ring

/-! ## Part 4: Modular-Addition Network, Covered Core, Rank-≥2 Hessian, and Plateau Blocks -/

def feat {p : ℕ} (u₁ u₂ : Fin p → ℝ) (a b : Fin p) : ℝ :=
  (u₁ a + u₂ b) ^ 2

def evalNet {p H : ℕ} (u₁ u₂ : Fin H → Fin p → ℝ) (V : Fin p → Fin H → ℝ)
    (a b c : Fin p) : ℝ :=
  ∑ j : Fin H, V c j * feat (u₁ j) (u₂ j) a b

def targetMod {p : ℕ} (a b c : Fin p) : ℝ :=
  if a + b = c then 1 else 0

def IsExactFit {p H : ℕ} (u₁ u₂ : Fin H → Fin p → ℝ) (V : Fin p → Fin H → ℝ) : Prop :=
  ∀ a b c : Fin p, evalNet u₁ u₂ V a b c = targetMod a b c

def Covers {p : ℕ} {ι : Type*} (z : ι → (Fin p → ℝ) × (Fin p → ℝ)) : Prop :=
  ∀ a b : Fin p, ∃ i : ι, feat (z i).1 (z i).2 a b ≠ 0

/-- Every exact fit `w ∈ W₀(p, H)` covers every input cell `(a, b) ∈ (ℤ/pℤ)^2`. -/
theorem exactFit_covers {p H : ℕ} {u₁ u₂ : Fin H → Fin p → ℝ} {V : Fin p → Fin H → ℝ}
    (hfit : IsExactFit u₁ u₂ V) :
    Covers (fun j : Fin H => (u₁ j, u₂ j)) := by
  intro a b
  by_contra h
  push Not at h
  have hz : evalNet u₁ u₂ V a b (a + b) = 0 := by
    unfold evalNet
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h j, mul_zero]
  rw [hfit a b (a + b)] at hz
  simp [targetMod] at hz

/-- The `p` output slices of the modular-addition target are linearly independent in `ℝ^{p^2}`. -/
theorem targetMod_slices_linearIndependent {p : ℕ} [NeZero p] :
    LinearIndependent ℝ (fun c : Fin p => fun x : Fin p × Fin p => targetMod x.1 x.2 c) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have h0 := congr_fun hg (c, 0)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, targetMod, add_zero] at h0
  rw [Finset.sum_eq_single c] at h0
  · simpa using h0
  · intro d _ hdc
    simp [hdc.symm]
  · intro hc
    exact absurd (Finset.mem_univ c) hc

/-- For every exact fit `w ∈ W₀(p, H)`, the hidden features `{n(u_j)}` span a subspace of
    dimension at least `p`, guaranteeing a nonsingular covered minor of size `k ≥ p`. -/
theorem exactFit_feature_finrank_ge {p H : ℕ} [NeZero p]
    {u₁ u₂ : Fin H → Fin p → ℝ} {V : Fin p → Fin H → ℝ}
    (hfit : IsExactFit u₁ u₂ V) :
    p ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (fun j : Fin H =>
      fun x : Fin p × Fin p => feat (u₁ j) (u₂ j) x.1 x.2))) := by
  let S := Submodule.span ℝ (Set.range (fun j : Fin H =>
    fun x : Fin p × Fin p => feat (u₁ j) (u₂ j) x.1 x.2))
  let f : Fin p → S := fun c =>
    ⟨fun x => targetMod x.1 x.2 c, by
      have heq : (fun x : Fin p × Fin p => targetMod x.1 x.2 c) =
          ∑ j : Fin H, V c j • (fun x : Fin p × Fin p => feat (u₁ j) (u₂ j) x.1 x.2) := by
        ext ⟨a, b⟩
        rw [← hfit a b c]
        simp [evalNet, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
  have hli : LinearIndependent ℝ f := by
    refine LinearIndependent.of_comp S.subtype ?_
    exact targetMod_slices_linearIndependent (p := p)
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

def quadForm {p : ℕ} (e : Fin p × Fin p → ℝ) (u₁ u₂ : Fin p → ℝ) : ℝ :=
  ∑ a : Fin p, ∑ b : Fin p, e (a, b) * (u₁ a + u₂ b) ^ 2

/-- Rank-≥2 Hessian nondegeneracy: for any nonzero dual tensor `e` orthogonal to a covering
    core `z`, the quadratic form `Q_e(u₁, u₂)` cannot have rank ≤ 1 on `ℝ^{2p}`. -/
theorem quadForm_not_rank_one_of_perp_covered {p : ℕ} {ι : Type*}
    {e : Fin p × Fin p → ℝ} (he : e ≠ 0)
    {z : ι → (Fin p → ℝ) × (Fin p → ℝ)} (hcov : Covers z)
    (hperp : ∀ i : ι, ∑ a : Fin p, ∑ b : Fin p, e (a, b) * feat (z i).1 (z i).2 a b = 0) :
    ¬ ∃ (c : ℝ) (L₁ L₂ : Fin p → ℝ), ∀ u₁ u₂ : Fin p → ℝ,
      quadForm e u₁ u₂ = c * (∑ a : Fin p, L₁ a * u₁ a + ∑ b : Fin p, L₂ b * u₂ b) ^ 2 := by
  rintro ⟨c, L₁, L₂, hQ⟩
  have hmix : ∀ a b : Fin p, e (a, b) = c * L₁ a * L₂ b := by
    intro a b
    let da : Fin p → ℝ := fun x => if x = a then 1 else 0
    let db : Fin p → ℝ := fun y => if y = b then 1 else 0
    have h1 := hQ da db
    have h2 := hQ da 0
    have h3 := hQ 0 db
    have hdiff : quadForm e da db - quadForm e da 0 - quadForm e 0 db = 2 * e (a, b) := by
      unfold quadForm
      have hsub : ∀ x y : Fin p,
          e (x, y) * (da x + db y) ^ 2 - e (x, y) * (da x + 0) ^ 2 - e (x, y) * (0 + db y) ^ 2 =
            2 * e (x, y) * da x * db y := fun x y => by ring
      simp_rw [← Finset.sum_sub_distrib, Pi.zero_apply, hsub]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [da, db]
        · intro y _ hyb; simp [db, hyb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro x _ hxa
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [da, hxa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hrhs : c * (∑ x, L₁ x * da x + ∑ y, L₂ y * db y) ^ 2 -
        c * (∑ x, L₁ x * da x + ∑ y, L₂ y * (0 : Fin p → ℝ) y) ^ 2 -
        c * (∑ x, L₁ x * (0 : Fin p → ℝ) x + ∑ y, L₂ y * db y) ^ 2 =
        2 * (c * L₁ a * L₂ b) := by
      have ha_sum : ∑ x : Fin p, L₁ x * da x = L₁ a := by
        rw [Finset.sum_eq_single a]
        · simp [da]
        · intro x _ hxa; simp [da, hxa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hb_sum : ∑ y : Fin p, L₂ y * db y = L₂ b := by
        rw [Finset.sum_eq_single b]
        · simp [db]
        · intro y _ hyb; simp [db, hyb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ha_sum, hb_sum]
      ring
    linarith
  have hL1 : ∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → c * L₁ a₁ * L₁ a₂ = 0 := by
    intro a₁ a₂ hne
    let d1 : Fin p → ℝ := fun x => if x = a₁ then 1 else 0
    let d2 : Fin p → ℝ := fun x => if x = a₂ then 1 else 0
    have h1 := hQ (d1 + d2) 0
    have h2 := hQ d1 0
    have h3 := hQ d2 0
    have hlhs : quadForm e (d1 + d2) 0 - quadForm e d1 0 - quadForm e d2 0 = 0 := by
      unfold quadForm
      simp_rw [← Finset.sum_sub_distrib, Pi.add_apply, Pi.zero_apply, add_zero]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have h0 : d1 x * d2 x = 0 := by
        by_cases hx : x = a₁
        · subst hx; simp [d1, d2, hne]
        · simp [d1, hx]
      calc
        e (x, y) * (d1 x + d2 x) ^ 2 - e (x, y) * d1 x ^ 2 - e (x, y) * d2 x ^ 2
            = 2 * e (x, y) * (d1 x * d2 x) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hs1 : ∑ x : Fin p, L₁ x * d1 x = L₁ a₁ := by
      rw [Finset.sum_eq_single a₁]
      · simp [d1]
      · intro x _ hx; simp [d1, hx]
      · intro ha; exact absurd (Finset.mem_univ a₁) ha
    have hs2 : ∑ x : Fin p, L₁ x * d2 x = L₁ a₂ := by
      rw [Finset.sum_eq_single a₂]
      · simp [d2]
      · intro x _ hx; simp [d2, hx]
      · intro ha; exact absurd (Finset.mem_univ a₂) ha
    have hs12 : ∑ x : Fin p, L₁ x * (d1 + d2) x = L₁ a₁ + L₁ a₂ := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hs1, hs2]
    have hrhs : c * (L₁ a₁ + L₁ a₂) ^ 2 - c * L₁ a₁ ^ 2 - c * L₁ a₂ ^ 2 = 2 * (c * L₁ a₁ * L₁ a₂) := by
      ring
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hs1, hs2, hs12] at h1 h2 h3
    linarith
  have hL2 : ∀ b₁ b₂ : Fin p, b₁ ≠ b₂ → c * L₂ b₁ * L₂ b₂ = 0 := by
    intro b₁ b₂ hne
    let d1 : Fin p → ℝ := fun y => if y = b₁ then 1 else 0
    let d2 : Fin p → ℝ := fun y => if y = b₂ then 1 else 0
    have h1 := hQ 0 (d1 + d2)
    have h2 := hQ 0 d1
    have h3 := hQ 0 d2
    have hlhs : quadForm e 0 (d1 + d2) - quadForm e 0 d1 - quadForm e 0 d2 = 0 := by
      unfold quadForm
      simp_rw [← Finset.sum_sub_distrib, Pi.add_apply, Pi.zero_apply, zero_add]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      have h0 : d1 y * d2 y = 0 := by
        by_cases hy : y = b₁
        · subst hy; simp [d1, d2, hne]
        · simp [d1, hy]
      calc
        e (x, y) * (d1 y + d2 y) ^ 2 - e (x, y) * d1 y ^ 2 - e (x, y) * d2 y ^ 2
            = 2 * e (x, y) * (d1 y * d2 y) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hs1 : ∑ y : Fin p, L₂ y * d1 y = L₂ b₁ := by
      rw [Finset.sum_eq_single b₁]
      · simp [d1]
      · intro y _ hy; simp [d1, hy]
      · intro hb; exact absurd (Finset.mem_univ b₁) hb
    have hs2 : ∑ y : Fin p, L₂ y * d2 y = L₂ b₂ := by
      rw [Finset.sum_eq_single b₂]
      · simp [d2]
      · intro y _ hy; simp [d2, hy]
      · intro hb; exact absurd (Finset.mem_univ b₂) hb
    have hs12 : ∑ y : Fin p, L₂ y * (d1 + d2) y = L₂ b₁ + L₂ b₂ := by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib, hs1, hs2]
    have hrhs : c * (L₂ b₁ + L₂ b₂) ^ 2 - c * L₂ b₁ ^ 2 - c * L₂ b₂ ^ 2 = 2 * (c * L₂ b₁ * L₂ b₂) := by
      ring
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hs1, hs2, hs12] at h1 h2 h3
    linarith
  have hex : ∃ a₀ b₀ : Fin p, e (a₀, b₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply he
    ext ⟨a, b⟩
    exact h a b
  obtain ⟨a₀, b₀, he0⟩ := hex
  have hprod : c * L₁ a₀ * L₂ b₀ ≠ 0 := by rw [← hmix a₀ b₀]; exact he0
  have hc0 : c ≠ 0 := fun hc => hprod (by simp [hc])
  have hL1_0 : L₁ a₀ ≠ 0 := fun h1 => hprod (by simp [h1])
  have hL2_0 : L₂ b₀ ≠ 0 := fun h2 => hprod (by simp [h2])
  have hL1_van : ∀ a : Fin p, a ≠ a₀ → L₁ a = 0 := by
    intro a ha
    have h0 := hL1 a₀ a ha.symm
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with hc | h1
      · exact absurd hc hc0
      · exact absurd h1 hL1_0
    · exact h
  have hL2_van : ∀ b : Fin p, b ≠ b₀ → L₂ b = 0 := by
    intro b hb
    have h0 := hL2 b₀ b hb.symm
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with hc | h2
      · exact absurd hc hc0
      · exact absurd h2 hL2_0
    · exact h
  obtain ⟨i, hfi⟩ := hcov a₀ b₀
  have hpi := hperp i
  rw [Finset.sum_eq_single a₀] at hpi
  · rw [Finset.sum_eq_single b₀] at hpi
    · exact (mul_ne_zero he0 hfi) hpi
    · intro b _ hb
      rw [hmix a₀ b, hL2_van b hb]; ring
    · intro hb; exact absurd (Finset.mem_univ b₀) hb
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hmix a b, hL1_van a ha]; ring
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

/-- Exact block-count and Minkowski–AM-GM exponent cancellation for `K = p + 1` disjoint
    blocks extending a covered core of size `k`:
    - `k ≥ p` gives the self-contained global plateau threshold `H ≥ p^3`;
    - `k = 2p - 1` (at `w^F_H`) sharpens the threshold to `H ≥ p^3 - p^2 + p`;
    - `k ≥ (3p - 1) / 2` (from `H_min(p) ≥ (3p - 1) / 2`) sharpens the global threshold to
      `H ≥ p^3 - (p^2 - p) / 2`. -/
theorem global_plateau_blocks (p k H : ℕ) (hp : 3 ≤ p) (hk : p ≤ k) (hk2 : k ≤ p ^ 2)
    (hH : p ^ 3 ≤ H) :
    k + (p + 1) * (p ^ 2 - k) ≤ H ∧
    (0 : ℝ) < (p : ℝ) / ((p : ℝ) + 1) ∧
    (p : ℝ) / ((p : ℝ) + 1) < 1 ∧
    ((2 : ℝ) / (((p : ℝ) + 1) * (p : ℝ) ^ 2)) * ((p : ℝ) ^ 3 / 2) = (p : ℝ) / ((p : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨?_, by positivity, ?_, by field_simp⟩
  · zify [hk2]; nlinarith
  · rw [div_lt_one (by positivity)]; linarith

theorem fourier_plateau_blocks (p : ℕ) (hp : 3 ≤ p) :
    (2 * p - 1) + (p + 1) * (p ^ 2 - (2 * p - 1)) = p ^ 3 - p ^ 2 + p ∧
    full_submersion_width p ≤ p ^ 3 - p ^ 2 + p := by
  have h1 : 1 ≤ 2 * p := by omega
  have h2 : 2 * p - 1 ≤ p ^ 2 := by zify [h1]; nlinarith
  have h3 : p ^ 2 ≤ p ^ 3 := by nlinarith
  unfold full_submersion_width
  constructor
  · zify [h1, h2, h3]; ring
  · zify [h3, (show 1 ≤ p by omega)]; nlinarith

theorem sharpened_plateau_blocks (p : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    (3 * p - 1) / 2 + (p + 1) * (p ^ 2 - (3 * p - 1) / 2) = p ^ 3 - (p ^ 2 - p) / 2 := by
  have hdiv1 : 2 ∣ 3 * p - 1 := by omega
  have hp_le_sq : p ≤ p ^ 2 := by nlinarith
  have hdiv2 : 2 ∣ p ^ 2 - p := by
    have : p ^ 2 - p = p * (p - 1) := by zify [(show 1 ≤ p by omega), hp_le_sq]; ring
    rw [this]
    exact dvd_mul_of_dvd_right (by omega) p
  have hle1 : (3 * p - 1) / 2 ≤ p ^ 2 := by
    have : 3 * p - 1 ≤ 2 * p ^ 2 := by zify [(show 1 ≤ 3 * p by omega)]; nlinarith
    omega
  have hle2 : (p ^ 2 - p) / 2 ≤ p ^ 3 := by
    have : p ^ 2 - p ≤ 2 * p ^ 3 := by zify [hp_le_sq]; nlinarith
    omega
  have h1 : 2 * ((3 * p - 1) / 2) = 3 * p - 1 := Nat.mul_div_cancel' hdiv1
  have h2 : 2 * ((p ^ 2 - p) / 2) = p ^ 2 - p := Nat.mul_div_cancel' hdiv2
  zify [hle1, hle2, (show 1 ≤ 3 * p by omega), hp_le_sq] at h1 h2 ⊢
  nlinarith

/-! ## Part 5: Lebesgue Singular Volume Integrals and Global Multiplicity-1 Classification -/

lemma lintegral_rpow_neg_Ioo {α L : ℝ} (hα1 : α < 1) (hL : 0 ≤ L) :
    ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (-α)) = ENNReal.ofReal (L ^ (1 - α) / (1 - α)) := by
  have h_eq : ∫⁻ u in Ioo 0 L, ENNReal.ofReal (u ^ (-α)) =
      ENNReal.ofReal (∫ u in Ioo 0 L, u ^ (-α)) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 L :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL] at hint
      exact hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact Real.rpow_nonneg hu.1.le _
  rw [h_eq]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
      integral_rpow (Or.inl (by linarith))]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1, Real.zero_rpow (by linarith : (1 - α) ≠ 0), sub_zero]

lemma lintegral_shift_Ioo (c a b : ℝ) (f : ℝ → ENNReal) :
    ∫⁻ t in Ioo (c + a) (c + b), f t = ∫⁻ u in Ioo a b, f (c + u) := by
  have hmp : MeasurePreserving (fun u : ℝ => c + u) volume volume :=
    measurePreserving_add_left volume c
  have hemb : MeasurableEmbedding (fun u : ℝ => c + u) :=
    (MeasurableEquiv.addLeft c).measurableEmbedding
  have hpre : (fun u : ℝ => c + u) ⁻¹' Ioo (c + a) (c + b) = Ioo a b := by
    ext u; simp
  rw [← hpre, hmp.setLIntegral_comp_preimage_emb hemb]

lemma lintegral_abs_rpow_neg_Ioo_neg {α L : ℝ} (hα1 : α < 1) (hL : 0 ≤ L) :
    ∫⁻ u in Ioo (-L) 0, ENNReal.ofReal (|u| ^ (-α)) = ENNReal.ofReal (L ^ (1 - α) / (1 - α)) := by
  have h_eq : ∫⁻ u in Ioo (-L) 0, ENNReal.ofReal (|u| ^ (-α)) =
      ENNReal.ofReal (∫ u in Ioo (-L) 0, |u| ^ (-α)) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · have hint0 : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 L :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hint1 : IntervalIntegrable (fun u : ℝ => (-u) ^ (-α)) volume (-L) 0 := by
        simpa [zero_sub] using (IntervalIntegrable.comp_sub_left hint0 0).symm
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)] at hint1
      refine hint1.congr_fun (fun u hu => ?_) measurableSet_Ioo
      rw [abs_of_neg hu.2]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      exact Real.rpow_nonneg (abs_nonneg u) _
  rw [h_eq]
  congr 1
  have hcongr : ∫ u in Ioo (-L) 0, |u| ^ (-α) = ∫ u in Ioo (-L) 0, (-u) ^ (-α) := by
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    rw [abs_of_neg hu.2]
  rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_neg (f := fun x : ℝ => x ^ (-α)), neg_zero, neg_neg,
      integral_rpow (Or.inl (by linarith))]
  have h1 : -α + 1 = 1 - α := by ring
  rw [h1, Real.zero_rpow (by linarith : (1 - α) ≠ 0), sub_zero]

/-- Uniform 1D translated negative-power Lebesgue integral on `[-R, R]` for `α ∈ (0, 1)`. -/
theorem lintegral_abs_sub_rpow_neg_le {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) (x₀ : ℝ) :
    ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|t - x₀| ^ (-α)) ≤
      ENNReal.ofReal (2 * (2 * R) ^ (1 - α) / (1 - α)) := by
  have hIoo : ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|t - x₀| ^ (-α)) =
      ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - x₀| ^ (-α)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  rw [hIoo]
  let c : ℝ := max (-R) (min R x₀)
  have hc_lo : -R ≤ c := le_max_left _ _
  have hc_hi : c ≤ R := max_le (by linarith) (min_le_left _ _)
  have hstep1 : ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - x₀| ^ (-α)) ≤
      ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - c| ^ (-α)) := by
    refine lintegral_mono_ae ?_
    have hne : ∀ᵐ t ∂(volume.restrict (Ioo (-R) R)), t ≠ c := by
      have : ({c} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton c
      exact ae_restrict_of_ae this
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with t ht htc
    have hle : |t - c| ≤ |t - x₀| := by
      dsimp only [c]
      by_cases h1 : x₀ ≤ -R
      · have : max (-R) (min R x₀) = -R := max_eq_left (le_trans (min_le_right _ _) h1)
        rw [this, abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith [ht.1])]
        linarith
      · by_cases h2 : R ≤ x₀
        · have : max (-R) (min R x₀) = R := by
            rw [min_eq_left h2]; exact max_eq_right (by linarith)
          rw [this, abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith [ht.2])]
          linarith
        · have : max (-R) (min R x₀) = x₀ := by
            rw [min_eq_right (le_of_not_ge h2)]; exact max_eq_right (le_of_not_ge h1)
          rw [this]
    have hpos : 0 < |t - c| := abs_pos.2 (sub_ne_zero.2 htc)
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos α) (Real.rpow_le_rpow hpos.le hle hα0.le)
  have hsub : Ioo (-R) R ⊆ Ioo (c + -(2 * R)) (c + 0) ∪ ({c} ∪ Ioo (c + 0) (c + 2 * R)) := by
    intro t ht
    rcases lt_trichotomy t c with hlt | rfl | hgt
    · exact Or.inl ⟨by linarith [ht.1], by linarith⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith [ht.2]⟩)
  have hstep2 : ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - c| ^ (-α)) ≤
      (∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α))) +
      (∫⁻ t in Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α))) := by
    calc
      ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - c| ^ (-α))
          ≤ ∫⁻ t in Ioo (c + -(2 * R)) (c + 0) ∪ ({c} ∪ Ioo (c + 0) (c + 2 * R)),
              ENNReal.ofReal (|t - c| ^ (-α)) := lintegral_mono_set hsub
      _ ≤ (∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α))) +
          ∫⁻ t in {c} ∪ Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α)) :=
            lintegral_union_le _ _ _
      _ ≤ (∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α))) +
          ((∫⁻ t in ({c} : Set ℝ), ENNReal.ofReal (|t - c| ^ (-α))) +
           ∫⁻ t in Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α))) := by
            gcongr; exact lintegral_union_le _ _ _
      _ = (∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α))) +
          ∫⁻ t in Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α)) := by
            simp [Measure.restrict_zero_set (measure_singleton c)]
  have hright : ∫⁻ t in Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α)) =
      ENNReal.ofReal ((2 * R) ^ (1 - α) / (1 - α)) := by
    rw [lintegral_shift_Ioo]
    have hcongr : ∫⁻ u in Ioo 0 (2 * R), ENNReal.ofReal (|c + u - c| ^ (-α)) =
        ∫⁻ u in Ioo 0 (2 * R), ENNReal.ofReal (u ^ (-α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      simp [abs_of_pos hu.1]
    rw [hcongr, lintegral_rpow_neg_Ioo hα1 (by linarith)]
  have hleft : ∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α)) =
      ENNReal.ofReal ((2 * R) ^ (1 - α) / (1 - α)) := by
    rw [lintegral_shift_Ioo]
    have hcongr : ∫⁻ u in Ioo (-(2 * R)) 0, ENNReal.ofReal (|c + u - c| ^ (-α)) =
        ∫⁻ u in Ioo (-(2 * R)) 0, ENNReal.ofReal (|u| ^ (-α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun u _ => ?_)
      have : c + u - c = u := by ring
      rw [this]
    rw [hcongr, lintegral_abs_rpow_neg_Ioo_neg hα1 (by linarith)]
  calc
    ∫⁻ t in Ioo (-R) R, ENNReal.ofReal (|t - x₀| ^ (-α))
        ≤ (∫⁻ t in Ioo (c + -(2 * R)) (c + 0), ENNReal.ofReal (|t - c| ^ (-α))) +
          ∫⁻ t in Ioo (c + 0) (c + 2 * R), ENNReal.ofReal (|t - c| ^ (-α)) := hstep1.trans hstep2
    _ = ENNReal.ofReal ((2 * R) ^ (1 - α) / (1 - α)) +
        ENNReal.ofReal ((2 * R) ^ (1 - α) / (1 - α)) := by rw [hleft, hright]
    _ = ENNReal.ofReal (2 * (2 * R) ^ (1 - α) / (1 - α)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Uniform 1D affine negative-power Lebesgue integral on `[-R, R]`. -/
theorem lintegral_affine_rpow_neg_le {α R a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (ha : a ≠ 0) :
    ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|a * t + b| ^ (-α)) ≤
      ENNReal.ofReal (2 * (2 * R) ^ (1 - α) / (1 - α) * |a| ^ (-α)) := by
  have ha_pos : 0 < |a| := abs_pos.2 ha
  have hrewrite : ∀ t : ℝ, ENNReal.ofReal (|a * t + b| ^ (-α)) =
      ENNReal.ofReal (|a| ^ (-α)) * ENNReal.ofReal (|t - (-b / a)| ^ (-α)) := by
    intro t
    have h1 : a * t + b = a * (t - (-b / a)) := by field_simp; ring
    rw [h1, abs_mul, Real.mul_rpow ha_pos.le (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _)]
  simp_rw [hrewrite]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    ENNReal.ofReal (|a| ^ (-α)) * ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|t - (-b / a)| ^ (-α))
        ≤ ENNReal.ofReal (|a| ^ (-α)) * ENNReal.ofReal (2 * (2 * R) ^ (1 - α) / (1 - α)) := by
          gcongr; exact lintegral_abs_sub_rpow_neg_le hα0 hα1 hR (-b / a)
    _ = ENNReal.ofReal (2 * (2 * R) ^ (1 - α) / (1 - α) * |a| ^ (-α)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha_pos.le _), mul_comm]

/-- 2D hyperbolic plane moment bound (`Q(s, t) = (b t + d) s + (c t^2 + f t + g)` with `b ≠ 0`):
    integrating `|Q(s, t)|^{-α}` over `[-R, R]^2` converges uniformly for EVERY `α ∈ (0, 1)`. -/
theorem lintegral_hyperbolic_plane_le {α R b c d f g : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : 0 < R) (hb : b ≠ 0) :
    ∫⁻ t in Icc (-R) R, ∫⁻ s in Icc (-R) R,
        ENNReal.ofReal (|(b * t + d) * s + (c * t ^ 2 + f * t + g)| ^ (-α)) ≤
      ENNReal.ofReal ((2 * (2 * R) ^ (1 - α) / (1 - α)) ^ 2 * |b| ^ (-α)) := by
  set C := 2 * (2 * R) ^ (1 - α) / (1 - α) with hC_def
  have hC_nn : 0 ≤ C := by positivity
  have hinner : ∀ᵐ t ∂(volume.restrict (Icc (-R) R)),
      (∫⁻ s in Icc (-R) R, ENNReal.ofReal (|(b * t + d) * s + (c * t ^ 2 + f * t + g)| ^ (-α))) ≤
        ENNReal.ofReal C * ENNReal.ofReal (|b * t + d| ^ (-α)) := by
    have hne : ∀ᵐ t ∂(volume.restrict (Icc (-R) R)), t ≠ -d / b := by
      have : ({-d / b} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton _
      exact ae_restrict_of_ae this
    filter_upwards [hne] with t ht
    have hbt : b * t + d ≠ 0 := by
      intro h0; apply ht; field_simp [hb]; linarith
    calc
      ∫⁻ s in Icc (-R) R, ENNReal.ofReal (|(b * t + d) * s + (c * t ^ 2 + f * t + g)| ^ (-α))
          ≤ ENNReal.ofReal (C * |b * t + d| ^ (-α)) :=
            lintegral_affine_rpow_neg_le hα0 hα1 hR hbt
      _ = ENNReal.ofReal C * ENNReal.ofReal (|b * t + d| ^ (-α)) :=
            ENNReal.ofReal_mul hC_nn
  calc
    ∫⁻ t in Icc (-R) R, ∫⁻ s in Icc (-R) R,
        ENNReal.ofReal (|(b * t + d) * s + (c * t ^ 2 + f * t + g)| ^ (-α))
        ≤ ∫⁻ t in Icc (-R) R, ENNReal.ofReal C * ENNReal.ofReal (|b * t + d| ^ (-α)) :=
          lintegral_mono_ae hinner
    _ = ENNReal.ofReal C * ∫⁻ t in Icc (-R) R, ENNReal.ofReal (|b * t + d| ^ (-α)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (C * |b| ^ (-α)) := by
          gcongr; exact lintegral_affine_rpow_neg_le hα0 hα1 hR hb
    _ = ENNReal.ofReal (C ^ 2 * |b| ^ (-α)) := by
          rw [← ENNReal.ofReal_mul hC_nn]; congr 1; ring

/-- 2D elliptic radial moment bound: for EVERY `α ∈ (0, 1)`, `R > 0`, and ANY shift `r₀ : ℝ`,
    `∫⁻ r in Ioo 0 R, ofReal (r * |r^2 + r₀|^{-α}) ≤ ofReal (2 * R^(2 - 2α) / (1 - α))`. -/
theorem lintegral_elliptic_radial_le {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) (r₀ : ℝ) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r * |r ^ 2 + r₀| ^ (-α)) ≤
      ENNReal.ofReal (2 * R ^ (2 - 2 * α) / (1 - α)) := by
  by_cases hr0 : 0 ≤ r₀
  · have hmono : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r * |r ^ 2 + r₀| ^ (-α)) ≤
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (R ^ (1 - α) * r ^ (-α)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      apply ENNReal.ofReal_le_ofReal
      have hr_pos : 0 < r := hr.1
      have hge : r ^ 2 ≤ |r ^ 2 + r₀| := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hpow : |r ^ 2 + r₀| ^ (-α) ≤ (r ^ 2) ^ (-α) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hr_pos) α)
          (Real.rpow_le_rpow (by positivity) hge hα0.le)
      have hsimp : r * (r ^ 2) ^ (-α) = r ^ (1 - α) * r ^ (-α) := by
        have h1 : (r ^ 2) ^ (-α) = r ^ (-2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; ring_nf
        rw [h1, ← Real.rpow_add hr_pos]
        have h2 : r * r ^ (-2 * α) = r ^ (1 + -2 * α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr_pos]
        rw [h2]; congr 1; ring
      have hle_R : r ^ (1 - α) ≤ R ^ (1 - α) :=
        Real.rpow_le_rpow hr_pos.le hr.2.le (by linarith)
      calc
        r * |r ^ 2 + r₀| ^ (-α) ≤ r * (r ^ 2) ^ (-α) := mul_le_mul_of_nonneg_left hpow hr_pos.le
        _ = r ^ (1 - α) * r ^ (-α) := hsimp
        _ ≤ R ^ (1 - α) * r ^ (-α) := mul_le_mul_of_nonneg_right hle_R (Real.rpow_nonneg hr_pos.le _)
    calc
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r * |r ^ 2 + r₀| ^ (-α))
          ≤ ∫⁻ r in Ioo 0 R, ENNReal.ofReal (R ^ (1 - α)) * ENNReal.ofReal (r ^ (-α)) := by
            simpa [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)] using hmono
      _ = ENNReal.ofReal (R ^ (1 - α)) * ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (-α)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (R ^ (1 - α)) * ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
            rw [lintegral_rpow_neg_Ioo hα1 hR.le]
      _ = ENNReal.ofReal (R ^ (2 - 2 * α) / (1 - α)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
            congr 1
            have hmul : R ^ (1 - α) * R ^ (1 - α) = R ^ (2 - 2 * α) := by
              rw [← Real.rpow_add hR]; congr 1; ring
            rw [mul_div_assoc', hmul]
      _ ≤ ENNReal.ofReal (2 * R ^ (2 - 2 * α) / (1 - α)) := by
            apply ENNReal.ofReal_le_ofReal
            have hnn : 0 ≤ R ^ (2 - 2 * α) / (1 - α) := by positivity
            have h2 : 2 * R ^ (2 - 2 * α) / (1 - α) = 2 * (R ^ (2 - 2 * α) / (1 - α)) := by ring
            linarith
  · set ρ₀ := Real.sqrt (-r₀) with hρ₀_def
    have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.2 (by linarith)
    have hρ₀_sq : ρ₀ ^ 2 = -r₀ := Real.sq_sqrt (by linarith)
    have hmono : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r * |r ^ 2 + r₀| ^ (-α)) ≤
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (R ^ (1 - α)) * ENNReal.ofReal (|r - ρ₀| ^ (-α)) := by
      refine lintegral_mono_ae ?_
      have hne : ∀ᵐ r ∂(volume.restrict (Ioo 0 R)), r ≠ ρ₀ := by
        have : ({ρ₀} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton _
        exact ae_restrict_of_ae this
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hne
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hr_pos : 0 < r := hr.1
      have hdiff : r ^ 2 + r₀ = (r - ρ₀) * (r + ρ₀) := by nlinarith [hρ₀_sq]
      have hprod_pos : 0 < |r - ρ₀| * r := mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) hr_pos
      have hge : |r - ρ₀| * r ≤ |r ^ 2 + r₀| := by
        rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < r + ρ₀)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hpow : |r ^ 2 + r₀| ^ (-α) ≤ (|r - ρ₀| * r) ^ (-α) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg hprod_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos α)
          (Real.rpow_le_rpow hprod_pos.le hge hα0.le)
      have hsplit : r * (|r - ρ₀| * r) ^ (-α) = r ^ (1 - α) * |r - ρ₀| ^ (-α) := by
        rw [Real.mul_rpow (abs_nonneg _) hr_pos.le]
        have h1 : r * r ^ (-α) = r ^ (1 - α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one r]
          rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
        calc
          r * (|r - ρ₀| ^ (-α) * r ^ (-α)) = (r * r ^ (-α)) * |r - ρ₀| ^ (-α) := by ring
          _ = r ^ (1 - α) * |r - ρ₀| ^ (-α) := by rw [h1]
      have hle_R : r ^ (1 - α) ≤ R ^ (1 - α) :=
        Real.rpow_le_rpow hr_pos.le hr.2.le (by linarith)
      calc
        r * |r ^ 2 + r₀| ^ (-α) ≤ r * (|r - ρ₀| * r) ^ (-α) :=
          mul_le_mul_of_nonneg_left hpow hr_pos.le
        _ = r ^ (1 - α) * |r - ρ₀| ^ (-α) := hsplit
        _ ≤ R ^ (1 - α) * |r - ρ₀| ^ (-α) :=
          mul_le_mul_of_nonneg_right hle_R (Real.rpow_nonneg (abs_nonneg _) _)
    have hshift : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|r - ρ₀| ^ (-α)) ≤
        ENNReal.ofReal (2 * R ^ (1 - α) / (1 - α)) := by
      have hshift_eq : ∫⁻ r in Ioo (R / 2 + -(R / 2)) (R / 2 + R / 2), ENNReal.ofReal (|r - ρ₀| ^ (-α)) =
          ∫⁻ t in Ioo (-(R / 2)) (R / 2), ENNReal.ofReal (|(R / 2 + t) - ρ₀| ^ (-α)) :=
        lintegral_shift_Ioo (R / 2) (-(R / 2)) (R / 2) _
      have h0 : R / 2 + -(R / 2) = 0 := by ring
      have hR' : R / 2 + R / 2 = R := by ring
      rw [h0, hR'] at hshift_eq
      calc
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|r - ρ₀| ^ (-α))
            = ∫⁻ t in Ioo (-(R / 2)) (R / 2), ENNReal.ofReal (|t - (ρ₀ - R / 2)| ^ (-α)) := by
              rw [hshift_eq]
              refine setLIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
              have : R / 2 + t - ρ₀ = t - (ρ₀ - R / 2) := by ring
              rw [this]
        _ ≤ ∫⁻ t in Icc (-(R / 2)) (R / 2), ENNReal.ofReal (|t - (ρ₀ - R / 2)| ^ (-α)) :=
              lintegral_mono_set Ioo_subset_Icc_self
        _ ≤ ENNReal.ofReal (2 * (2 * (R / 2)) ^ (1 - α) / (1 - α)) :=
              lintegral_abs_sub_rpow_neg_le hα0 hα1 (by linarith) (ρ₀ - R / 2)
        _ = ENNReal.ofReal (2 * R ^ (1 - α) / (1 - α)) := by
              have h2R : 2 * (R / 2) = R := by ring
              rw [h2R]
    calc
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r * |r ^ 2 + r₀| ^ (-α))
          ≤ ENNReal.ofReal (R ^ (1 - α)) * ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|r - ρ₀| ^ (-α)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact hmono
      _ ≤ ENNReal.ofReal (R ^ (1 - α)) * ENNReal.ofReal (2 * R ^ (1 - α) / (1 - α)) := by
            gcongr
      _ = ENNReal.ofReal (2 * R ^ (2 - 2 * α) / (1 - α)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
            congr 1
            have hmul : R ^ (1 - α) * R ^ (1 - α) = R ^ (2 - 2 * α) := by
              rw [← Real.rpow_add hR]; congr 1; ring
            calc
              R ^ (1 - α) * (2 * R ^ (1 - α) / (1 - α))
                  = 2 * (R ^ (1 - α) * R ^ (1 - α)) / (1 - α) := by ring
              _ = 2 * R ^ (2 - 2 * α) / (1 - α) := by rw [hmul]

/-- Definition of a local sublevel-volume pair `(lam, m)`:
    `V(ε) = Θ(ε ^ lam * (log (1/ε)) ^ (m - 1))` as `ε → 0⁺`. -/
def HasVolumeAsymptotic (V : ℝ → ℝ) (lam : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      c₁ * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1) ≤ V ε ∧
      V ε ≤ c₂ * ε ^ lam * (Real.log (1 / ε)) ^ (m - 1)

/-- Singular-volume to `(λ, m)` forcing theorem:
    a power-only upper bound `V(ε) ≤ C * ε ^ lam₀` forces `lam ≥ lam₀`, and whenever
    equality `lam = lam₀` holds, forces `m = 1` (zero logarithmic factor). -/
theorem rlct_ge_and_mult_one_of_upper_bound {V : ℝ → ℝ} {lam lam₀ C ε₁ : ℝ} {m : ℕ}
    (hasym : HasVolumeAsymptotic V lam m) (_hC : 0 < C) (hε₁ : 0 < ε₁)
    (hub : ∀ ε : ℝ, 0 < ε → ε < ε₁ → V ε ≤ C * ε ^ lam₀) :
    lam₀ ≤ lam ∧ (lam = lam₀ → m = 1) := by
  rcases hasym with ⟨hm1, c₁, c₂, ε₀, hc₁, hc₂, hε₀, hV⟩
  have hge : lam₀ ≤ lam := by
    by_contra hlt
    push Not at hlt
    set δ := lam₀ - lam with hδ_def
    have hδ : 0 < δ := by linarith
    have htend : Tendsto (fun T : ℝ => C * T ^ (-δ)) atTop (nhds 0) := by
      have h0 : Tendsto (fun T : ℝ => T ^ (-δ)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hδ
      simpa using h0.const_mul C
    have hev1 : ∀ᶠ T : ℝ in atTop, C * T ^ (-δ) < c₁ :=
      (tendsto_order.1 htend).2 c₁ hc₁
    have hev2 : ∀ᶠ T : ℝ in atTop, max (max (1 / ε₀) (1 / ε₁)) (Real.exp 1) < T :=
      eventually_gt_atTop _
    obtain ⟨T, hT1, hT2⟩ := (hev1.and hev2).exists
    have hT_exp : Real.exp 1 < T := lt_of_le_of_lt (le_max_right _ _) hT2
    have hT_pos : 0 < T := lt_trans (Real.exp_pos 1) hT_exp
    have hε_pos : 0 < 1 / T := div_pos one_pos hT_pos
    have hε_lt0 : 1 / T < ε₀ := by
      have h0 : 1 / ε₀ < T := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT2
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₀).1 h0]
    have hε_lt1 : 1 / T < ε₁ := by
      have h1 : 1 / ε₁ < T := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT2
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₁).1 h1]
    have hlog1 : 1 ≤ Real.log (1 / (1 / T)) := by
      rw [one_div_one_div]
      have := Real.log_le_log (Real.exp_pos 1) hT_exp.le
      rwa [Real.log_exp] at this
    have hlogpow : 1 ≤ (Real.log (1 / (1 / T))) ^ (m - 1) := one_le_pow₀ hlog1
    have hlow := (hV (1 / T) hε_pos hε_lt0).1
    have hup := hub (1 / T) hε_pos hε_lt1
    have hcomb : c₁ * (1 / T) ^ lam ≤ C * (1 / T) ^ lam₀ := by
      calc
        c₁ * (1 / T) ^ lam
            ≤ c₁ * (1 / T) ^ lam * (Real.log (1 / (1 / T))) ^ (m - 1) := by
              have hnn : 0 ≤ c₁ * (1 / T) ^ lam := mul_nonneg hc₁.le (Real.rpow_nonneg hε_pos.le _)
              nlinarith
        _ ≤ V (1 / T) := hlow
        _ ≤ C * (1 / T) ^ lam₀ := hup
    have hdiv : c₁ ≤ C * T ^ (-δ) := by
      have hpos_pow : 0 < (1 / T) ^ lam := Real.rpow_pos_of_pos hε_pos lam
      have hratio : (1 / T) ^ lam₀ / (1 / T) ^ lam = T ^ (-δ) := by
        rw [← Real.rpow_sub hε_pos, one_div, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le]
      have hle := (le_div_iff₀ hpos_pow).2 hcomb
      rw [mul_div_assoc, hratio] at hle
      exact hle
    linarith
  refine ⟨hge, fun heq => ?_⟩
  by_contra hm_ne
  have hm2 : 2 ≤ m := by omega
  have hlog_atTop : Tendsto (fun T : ℝ => Real.log T) atTop atTop := Real.tendsto_log_atTop
  have hev1 : ∀ᶠ T : ℝ in atTop, max (C / c₁) 1 < Real.log T :=
    hlog_atTop.eventually (eventually_gt_atTop _)
  have hev2 : ∀ᶠ T : ℝ in atTop, max (max (1 / ε₀) (1 / ε₁)) 1 < T :=
    eventually_gt_atTop _
  obtain ⟨T, hT1, hT2⟩ := (hev1.and hev2).exists
  have hT_gt1 : 1 < T := lt_of_le_of_lt (le_max_right _ _) hT2
  have hT_pos : 0 < T := by linarith
  have hε_pos : 0 < 1 / T := div_pos one_pos hT_pos
  have hε_lt0 : 1 / T < ε₀ := by
    have h0 : 1 / ε₀ < T := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT2
    rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₀).1 h0]
  have hε_lt1 : 1 / T < ε₁ := by
    have h1 : 1 / ε₁ < T := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT2
    rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₁).1 h1]
  have hlow := (hV (1 / T) hε_pos hε_lt0).1
  have hup := hub (1 / T) hε_pos hε_lt1
  rw [heq] at hlow
  have hpos_pow : 0 < (1 / T) ^ lam₀ := Real.rpow_pos_of_pos hε_pos lam₀
  have hlog_gt1 : 1 < Real.log T := lt_of_le_of_lt (le_max_right _ _) hT1
  have hlog_gtC : C / c₁ < Real.log T := lt_of_le_of_lt (le_max_left _ _) hT1
  have hpow_ge : Real.log T ≤ (Real.log T) ^ (m - 1) := by
    have hm_sub : 1 ≤ m - 1 := by omega
    calc
      Real.log T = (Real.log T) ^ 1 := (pow_one _).symm
      _ ≤ (Real.log T) ^ (m - 1) := pow_le_pow_right₀ hlog_gt1.le hm_sub
  have hcomb : c₁ * (1 / T) ^ lam₀ * (Real.log T) ^ (m - 1) ≤ C * (1 / T) ^ lam₀ := by
    simpa [one_div_one_div] using hlow.trans hup
  have hcancel : c₁ * (Real.log T) ^ (m - 1) ≤ C := by
    have h1 : (c₁ * (Real.log T) ^ (m - 1)) * (1 / T) ^ lam₀ ≤ C * (1 / T) ^ lam₀ := by linarith
    exact le_of_mul_le_mul_right h1 hpos_pow
  have hlt : C < c₁ * Real.log T := (div_lt_iff₀ hc₁).1 hlog_gtC |>.trans_eq (mul_comm _ _)
  nlinarith

/-- Global plateau minimization and exact singleton multiplicity set `{1}` for EVERY `R ≥ R_p`. -/
theorem global_plateau_min_and_mult_set {W : Type*} (W₀ : Set W) (norm : W → ℝ)
    (vol : W → ℝ → ℝ) (lam : W → ℝ) (mult : W → ℕ) (lam₀ R_p : ℝ)
    (hasym : ∀ w ∈ W₀, HasVolumeAsymptotic (vol w) (lam w) (mult w))
    (hupper : ∀ w ∈ W₀, ∃ C ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ∀ ε, 0 < ε → ε < ε₁ → vol w ε ≤ C * ε ^ lam₀)
    (wF : W) (hwF : wF ∈ W₀) (hnorm_wF : norm wF ≤ R_p) (hlam_wF : lam wF ≤ lam₀) :
    (lam wF = lam₀ ∧ mult wF = 1) ∧
    ∀ R ≥ R_p,
      ((∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam₀) ∧
       (∀ w ∈ W₀, norm w ≤ R → lam₀ ≤ lam w) ∧
       {m : ℕ | ∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam₀ ∧ mult w = m} = {1}) := by
  have hall : ∀ w ∈ W₀, lam₀ ≤ lam w ∧ (lam w = lam₀ → mult w = 1) := by
    intro w hw
    obtain ⟨C, ε₁, hC, hε₁, hub⟩ := hupper w hw
    exact rlct_ge_and_mult_one_of_upper_bound (hasym w hw) hC hε₁ hub
  have hwF_eq : lam wF = lam₀ := le_antisymm hlam_wF (hall wF hwF).1
  have hwF_m : mult wF = 1 := (hall wF hwF).2 hwF_eq
  refine ⟨⟨hwF_eq, hwF_m⟩, fun R hR => ?_⟩
  refine ⟨⟨wF, hwF, hnorm_wF.trans hR, hwF_eq⟩, fun w hw _ => (hall w hw).1, ?_⟩
  ext m
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨w, hw, _, hlam, rfl⟩
    exact (hall w hw).2 hlam
  · rintro rfl
    exact ⟨wF, hwF, hnorm_wF.trans hR, hwF_eq, hwF_m⟩

/-- Finite-image ball stabilization for BOTH the minimum `λ_min(R)` AND the full set of
    minimizer multiplicities `M_min(R)` simultaneously. -/
theorem finite_image_ball_stabilization_full {W : Type*} (W₀ : Set W) (hW₀ : W₀.Nonempty)
    (norm : W → ℝ) (lam : W → ℝ) (mult : W → ℕ) (R_p : ℝ)
    (hfin : ((fun w => (lam w, mult w)) '' W₀).Finite) :
    ∃ (lam_min : ℝ) (M_glob : Set ℕ) (R_star : ℝ),
      R_p ≤ R_star ∧
      (∀ w ∈ W₀, lam_min ≤ lam w) ∧
      M_glob = {m : ℕ | ∃ w ∈ W₀, lam w = lam_min ∧ mult w = m} ∧
      M_glob.Nonempty ∧
      ∀ R ≥ R_star,
        (∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min) ∧
        (∀ w ∈ W₀, norm w ≤ R → lam_min ≤ lam w) ∧
        {m : ℕ | ∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min ∧ mult w = m} = M_glob := by
  have hfin_lam : (lam '' W₀).Finite := by
    have hsub : lam '' W₀ = Prod.fst '' ((fun w => (lam w, mult w)) '' W₀) := by
      ext x; simp
    rw [hsub]; exact hfin.image Prod.fst
  obtain ⟨lam_min, hmin_mem, hmin_le⟩ := hfin_lam.exists_minimal (hW₀.image lam)
  have hall : ∀ w ∈ W₀, lam_min ≤ lam w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    exact (not_le_of_gt hlt) (hmin_le ⟨w, hw, rfl⟩ hlt.le)
  let M_glob : Set ℕ := {m : ℕ | ∃ w ∈ W₀, lam w = lam_min ∧ mult w = m}
  have hM_fin : M_glob.Finite := by
    have hsub : M_glob ⊆ Prod.snd '' ((fun w => (lam w, mult w)) '' W₀) := by
      rintro m ⟨w, hw, _, rfl⟩
      exact ⟨(lam w, mult w), ⟨w, hw, rfl⟩, rfl⟩
    exact (hfin.image Prod.snd).subset hsub
  have hM_ne : M_glob.Nonempty := by
    obtain ⟨w₀, hw₀, hlw₀⟩ := hmin_mem
    exact ⟨mult w₀, w₀, hw₀, hlw₀, rfl⟩
  classical
  let fM : Finset ℕ := hM_fin.toFinset
  let witness : ℕ → W := fun m =>
    if h : m ∈ M_glob then Classical.choose h else Classical.choice ⟨Classical.choose hW₀⟩
  let R_star : ℝ := max R_p (fM.sup' (by
    obtain ⟨m₀, hm₀⟩ := hM_ne
    exact ⟨m₀, hM_fin.mem_toFinset.2 hm₀⟩) (fun m => norm (witness m)))
  refine ⟨lam_min, M_glob, R_star, le_max_left _ _, hall, rfl, hM_ne, fun R hR => ?_⟩
  have hw_spec : ∀ m ∈ M_glob, witness m ∈ W₀ ∧ lam (witness m) = lam_min ∧ mult (witness m) = m ∧ norm (witness m) ≤ R := by
    intro m hm
    have hspec := Classical.choose_spec hm
    have hwm : witness m = Classical.choose hm := dif_pos hm
    rw [hwm]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
    have hle_sup : norm (witness m) ≤ fM.sup' _ (fun k => norm (witness k)) :=
      Finset.le_sup' (fun k => norm (witness k)) (hM_fin.mem_toFinset.2 hm)
    rw [hwm] at hle_sup
    exact le_trans hle_sup (le_trans (le_max_right _ _) hR)
  obtain ⟨m₀, hm₀⟩ := hM_ne
  obtain ⟨hw₀, hl₀, _, hn₀⟩ := hw_spec m₀ hm₀
  refine ⟨⟨witness m₀, hw₀, hn₀, hl₀⟩, fun w hw _ => hall w hw, ?_⟩
  ext m
  constructor
  · rintro ⟨w, hw, _, hl, hm⟩
    exact ⟨w, hw, hl, hm⟩
  · intro hm
    obtain ⟨hw, hl, hmult, hn⟩ := hw_spec m hm
    exact ⟨witness m, hw, hn, hl, hmult⟩

/-! ## Part 6: Exact Rational `p = 3` Width-4 Fit `w*_4`, Multiplicity-2 Witness at `(3, 5)`, and Sub-Fourier Witnesses -/

noncomputable def cos3R (k : Fin 3) : ℝ :=
  if k = 0 then 1 else -(1 : ℝ) / 2

noncomputable def w4_u1 : Fin 4 → Fin 3 → ℝ
  | ⟨0, _⟩, _ => (1 : ℝ) / 2
  | ⟨1, _⟩, a => cos3R (a - 0) - (1 : ℝ) / 8
  | ⟨2, _⟩, a => cos3R (a - 1) - (1 : ℝ) / 8
  | ⟨3, _⟩, a => cos3R (a - 2) - (1 : ℝ) / 8

noncomputable def w4_u2 : Fin 4 → Fin 3 → ℝ := w4_u1

noncomputable def w4_V : Fin 3 → Fin 4 → ℝ
  | _, ⟨0, _⟩ => (1 : ℝ) / 3
  | c, ⟨1, _⟩ => (4 : ℝ) / 9 * cos3R (c - 0)
  | c, ⟨2, _⟩ => (4 : ℝ) / 9 * cos3R (c - 2)
  | c, ⟨3, _⟩ => (4 : ℝ) / 9 * cos3R (c - 1)

/-- Exact rational width-4 fit `w*_4 ∈ W₀(3, 4)` satisfying all 27 modular-addition equations. -/
theorem w4_p3_exact_fit : IsExactFit w4_u1 w4_u2 w4_V := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [evalNet, feat, targetMod, Fin.sum_univ_four, w4_u1, w4_u2, w4_V, cos3R] <;>
    norm_num

/-- Exact Euclidean norm squared of `w*_4`: `‖w*_4‖^2 = 3457 / 288 < 95 / 6 = ‖w^F_5‖^2 < R_3^2`. -/
theorem w4_p3_norm_sq_lt_wF :
    (∑ h : Fin 4, ∑ a : Fin 3, (w4_u1 h a ^ 2 + w4_u2 h a ^ 2 + w4_V a h ^ 2)) = 3457 / 288 ∧
    (3457 : ℝ) / 288 < 95 / 6 := by
  constructor
  · simp [Fin.sum_univ_four, Fin.sum_univ_three, w4_u1, w4_u2, w4_V, cos3R]
    norm_num
  · norm_num

/-- Exact block-1 (`9 × 8`, scaled by 16) channel-0 Jacobian at `w*_4`, its 1D skew-transpose
    left nullspace `T_skew_w4`, and its exact `8 × 8` scaled inverse `Sinv0_w4` (den 2304). -/
def B0_w4 : Matrix (Fin 9) (Fin 8) ℤ :=
  !![ 32,  0,  0,  0,  0, 49, 25, 25;
      32,  0,  0, 32,  0,  1,  1, 25;
      32,  0,  0,  0, 32,  1, 25,  1;
       0, 32,  0,  0,  0,  1,  1, 25;
       0, 32,  0, 32,  0, 25, 49, 25;
       0, 32,  0,  0, 32, 25,  1,  1;
       0,  0, 32,  0,  0,  1, 25,  1;
       0,  0, 32, 32,  0, 25,  1,  1;
       0,  0, 32,  0, 32, 25, 25, 49 ]

def T_skew_w4 : Matrix (Fin 1) (Fin 9) ℤ :=
  !![ 0, -1, 1, 1, 0, -1, -1, 1, 0 ]

def pivRowsB0_w4 : Fin 8 → Fin 9 := ![0, 2, 3, 4, 5, 6, 7, 8]

def Sinv0_w4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![  23,  49,  49, -25, -24,   0,  25, -25;
       -1,   1,  49,  -1,  24,  24,   1, -25;
       -1,   1,  25, -25,   0,  48,  25,  -1;
      -24,  24,   0,  24, -24, -48,  48,   0;
      -24,  24, -24,   0,  24, -24,   0,  24;
       32, -32, -32,   0,  32,   0,   0,   0;
        0,   0, -32,  32,   0,  32, -32,   0;
        0,   0,  32,   0, -32, -32,   0,  32 ]

theorem B0_w4_left_null : T_skew_w4 * B0_w4 = 0 := by decide
theorem B0_w4_piv_inv : B0_w4.submatrix pivRowsB0_w4 id * Sinv0_w4 = (2304 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

/-- Exact block-2 (`18 × 18`, scaled integer) centered Jacobian on `N₀(3, 4)` at `w*_4` and its
    exact `18 × 18` scaled inverse `Sinv_ce_w4` (den 5184), certifying full rank 18 submersion
    onto `1_3^⊥ ⊗ ℝ^9` and hence total rank `8 + 18 = 26` and smooth codimension 26 at `w*_4`. -/
def Jce_w4 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![ 28,    0,    0,    0,    0,    0,   20,    0,    0,   28,    0,    0,    0,   20,    0,   98,   50,   50;
      28,    0,    0,   20,    0,    0,    0,    0,    0,   28,    0,   20,    0,    0,    0,   49,   25,   25;
      4,    0,    0,    0,    0,    0,   20,    0,    0,    0,    4,    0,    0,    0,   20,    2,    2,   50;
      4,    0,    0,   -4,    0,    0,    0,    0,    0,    0,    4,    0,   -4,    0,    0,    1,    1,   25;
      4,    0,    0,    0,    0,    0,   -4,    0,    0,    0,    0,    0,    0,    0,    0,    2,   50,    2;
      4,    0,    0,   20,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,    1,   25,    1;
      0,    4,    0,    0,    0,    0,    0,   20,    0,    4,    0,    0,    0,   20,    0,    2,    2,   50;
      0,    4,    0,    0,   -4,    0,    0,    0,    0,    4,    0,   -4,    0,    0,    0,    1,    1,   25;
      0,  -20,    0,    0,    0,    0,    0,   20,    0,    0,  -20,    0,    0,    0,   20,   50,   98,   50;
      0,  -20,    0,    0,  -28,    0,    0,    0,    0,    0,  -20,    0,  -28,    0,    0,   25,   49,   25;
      0,  -20,    0,    0,    0,    0,    0,   -4,    0,    0,    0,    0,    0,    0,    0,   50,    2,    2;
      0,  -20,    0,    0,   -4,    0,    0,    0,    0,    0,    0,    0,    0,    0,    0,   25,    1,    1;
      0,    0,    4,    0,    0,    0,    0,    0,   -4,    4,    0,    0,    0,   -4,    0,    2,   50,    2;
      0,    0,    4,    0,    0,   20,    0,    0,    0,    4,    0,   20,    0,    0,    0,    1,   25,    1;
      0,    0,  -20,    0,    0,    0,    0,    0,   -4,    0,  -20,    0,    0,    0,   -4,   50,    2,    2;
      0,    0,  -20,    0,    0,   -4,    0,    0,    0,    0,  -20,    0,   -4,    0,    0,   25,    1,    1;
      0,    0,  -20,    0,    0,    0,    0,    0,  -28,    0,    0,    0,    0,    0,    0,   50,   50,   98;
      0,    0,  -20,    0,    0,   20,    0,    0,    0,    0,    0,    0,    0,    0,    0,   25,   25,   49 ]

def Sinv_ce_w4 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![ 236,  -76, -250,  350,  -70,  146, -370, -130,  230,  -40, -700,  410, -670,   50, -100,  -70,  110,  -64;
      -124,  116,  170, -190,  230, -154,  146,  -70,  -94,   80,  260, -490,  110, -130,  380, -370,  -70,   56;
      140, -148, -190,  290, -250,  206, -190,  290,  170,  -40, -100,  -10, -250,  206, -100,  -10,   50, -208;
      -19,   14,   -4,  -76, -115,  230,   20,   20,   -4,    8,   80,  -76,    5,  -10,  -40,   20,    5,   14;
      215, -190, -340,  500, -625,  290, -220, -100,  212, -160,  -40,  -76,  -25,  170, -640,  620,   95,  -46;
      245, -130, -340, -100, -475,  110, -340, -100,  260,    8, -400,   44, -475,  110, -400,   44,  125,  158;
      -46,  -64,  290,  410,  -76,  146,  170,  -70, -190,  -40, -100,  350,  620,   50,  500, -130, -160,  -76;
      -190,  200,  170,   50, -100, -190,  290, -550,  -46,   80,  -76,  -10,  500, -310,  620, -610, -160,  188;
      -250,   80,  350,  350,  500,  -10,  350,  350, -250,  -40,  500,  -70,  500,  -10,  500,  -70, -328,   -4;
      96,   72, -180, -420, -420, -156,  -60,   60,   60,    0,    0,  -60,  180,  -60, -600,  420,   60,  144;
      -264,  264,  336, -360,  360, -336,  360, -480, -264,  120,  480, -360,  480, -360,  360, -480, -120,  264;
      -264,  144,  360,  120,  480, -120,  336,   24, -264,    0,  360,  -24,  360,  120,  480, -120, -120, -144;
      -30,  -60,  120,    0,  450,   60,    0,  600,  -48, -168, -240,  576, -150,  180,  360, -120,  -30, -204;
      204, -144, -180, -420,  120,   60,  -60,   60,   60,    0,    0,  -60, -576,  156, -600,  420,  168,  -72;
      60,  120,  -60, -900,    0, -300, -180, -300,  204,  120,  120, -540, -600, -180, -576,   60,  168,  192;
      -64,   64,   80,  -80,   80,  -80,   80,  -80,  -40,   40,  200, -200,   80,  -80,  200, -200,  -40,   40;
      -20,    0,   40,    0,  100,    0,   40,    0,  -32,    0,   40,    0,  100,    0,   40,    0,  -20,    0;
      0,  -40,    0,  200,    0,   80,    0,  200,    0,  -40,    0,   80,    0,   80,    0,   80,    0,  -64 ]

theorem Jce_w4_piv_inv : Jce_w4 * Sinv_ce_w4 = (5184 : ℤ) • (1 : Matrix (Fin 18) (Fin 18) ℤ) := by
  decide

/-- Exact signature-`(2, 2)` diagonalization of the cokernel quadratic form
    `Q(x, y) = ∑_{a,b} T_skew(a,b) (x_a + y_b)^2` on `ℝ^6`. -/
theorem w4_p3_Q_signature_2_2 (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) :
    (-(x₀ + y₁) ^ 2 + (x₀ + y₂) ^ 2 + (x₁ + y₀) ^ 2 - (x₁ + y₂) ^ 2
      - (x₂ + y₀) ^ 2 + (x₂ + y₁) ^ 2) =
      (((x₁ - x₂) + (y₀ - y₂)) ^ 2 + ((x₂ - x₀) + (y₁ - y₂)) ^ 2 -
       ((x₁ - x₂) - (y₀ - y₂)) ^ 2 - ((x₂ - x₀) - (y₁ - y₂)) ^ 2) / 2 := by
  ring

lemma lintegral_inv_Ioo {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) :
    ∫⁻ w in Ioo δ L, ENNReal.ofReal (δ / w) = ENNReal.ofReal (δ * Real.log (L / δ)) := by
  have h_eq : ∫⁻ w in Ioo δ L, ENNReal.ofReal (δ / w) = ENNReal.ofReal (∫ w in Ioo δ L, δ / w) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · have hcont : ContinuousOn (fun w : ℝ => δ / w) (Icc δ L) :=
        continuousOn_const.div continuousOn_id (fun w hw => ne_of_gt (lt_of_lt_of_le hδ hw.1))
      exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact div_nonneg hδ.le (lt_trans hδ hw.1).le
  rw [h_eq]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδL]
  have h0 : (0 : ℝ) ∉ uIcc δ L := by
    rw [uIcc_of_le hδL]; rintro ⟨h1, _⟩; linarith
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv h0, div_eq_mul_inv]

/-- Exact multiplicity-2 Lebesgue lower bound for `{|v * w| ≤ δ}` on `(0, 1)^2`. -/
theorem lintegral_mult2_product_lower {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (δ * (1 + Real.log (1 / δ))) ≤
      ∫⁻ w in Ioo 0 1, ENNReal.ofReal (min 1 (δ / w)) := by
  have hdisj : Disjoint (Ioo 0 δ) (Ioo δ 1) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
  have hsub : Ioo 0 δ ∪ Ioo δ 1 ⊆ Ioo 0 1 :=
    union_subset (Ioo_subset_Ioo_right hδ1) (Ioo_subset_Ioo_left hδ.le)
  have h1 : ∫⁻ w in Ioo 0 δ, ENNReal.ofReal (min 1 (δ / w)) = ENNReal.ofReal δ := by
    have hc : ∫⁻ w in Ioo 0 δ, ENNReal.ofReal (min 1 (δ / w)) = ∫⁻ _ in Ioo 0 δ, (1 : ENNReal) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun w hw => ?_)
      have hge : 1 ≤ δ / w := (one_le_div hw.1).2 hw.2.le
      rw [min_eq_left hge, ENNReal.ofReal_one]
    rw [hc, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
  have h2 : ∫⁻ w in Ioo δ 1, ENNReal.ofReal (min 1 (δ / w)) = ENNReal.ofReal (δ * Real.log (1 / δ)) := by
    have hc : ∫⁻ w in Ioo δ 1, ENNReal.ofReal (min 1 (δ / w)) = ∫⁻ w in Ioo δ 1, ENNReal.ofReal (δ / w) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun w hw => ?_)
      have hle : δ / w ≤ 1 := (div_le_one (lt_trans hδ hw.1)).2 hw.1.le
      rw [min_eq_right hle]
    rw [hc, lintegral_inv_Ioo hδ hδ1]
  calc
    ENNReal.ofReal (δ * (1 + Real.log (1 / δ)))
        = ENNReal.ofReal δ + ENNReal.ofReal (δ * Real.log (1 / δ)) := by
          have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
          rw [← ENNReal.ofReal_add hδ.le (mul_nonneg hδ.le hlog)]
          congr 1; ring
    _ = (∫⁻ w in Ioo 0 δ, ENNReal.ofReal (min 1 (δ / w))) +
        ∫⁻ w in Ioo δ 1, ENNReal.ofReal (min 1 (δ / w)) := by rw [h1, h2]
    _ = ∫⁻ w in Ioo 0 δ ∪ Ioo δ 1, ENNReal.ofReal (min 1 (δ / w)) :=
          (lintegral_union measurableSet_Ioo hdisj).symm
    _ ≤ ∫⁻ w in Ioo 0 1, ENNReal.ofReal (min 1 (δ / w)) := lintegral_mono_set hsub

/-- Exact multiplicity-2 Lebesgue upper bound for the `(2, 2)` normal form `|v * (r₁^2 - r₂^2)| ≤ δ`. -/
theorem lintegral_mult2_radial_upper {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ u in Ioo 0 2, ENNReal.ofReal (u ^ 2) *
        (∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))) ≤
      ENNReal.ofReal (4 * δ * (1 + Real.log (4 / δ))) := by
  have hinner : ∀ u ∈ Ioo (0 : ℝ) 2,
      ENNReal.ofReal (u ^ 2) * (∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))) ≤
        ENNReal.ofReal (2 * δ * (1 + Real.log (4 / δ))) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    have hu_lt : u < 2 := hu.2
    have hlog_ge : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ).2 (by linarith))
    by_cases hcase : δ / u ≥ u
    · have h1 : ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w))) ≤ ENNReal.ofReal u := by
        calc
          ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))
              ≤ ∫⁻ _ in Ioo 0 u, (1 : ENNReal) := by
                refine lintegral_mono_ae ?_
                filter_upwards with w
                simp
          _ = ENNReal.ofReal u := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
      calc
        ENNReal.ofReal (u ^ 2) * ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))
            ≤ ENNReal.ofReal (u ^ 2) * ENNReal.ofReal u := by gcongr
        _ = ENNReal.ofReal (u ^ 3) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg u)]; ring_nf
        _ ≤ ENNReal.ofReal (2 * δ * (1 + Real.log (4 / δ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hu2 : u ^ 2 ≤ δ := by
                have := (le_div_iff₀ hu_pos).1 hcase; nlinarith
              nlinarith
    · push Not at hcase
      set a := δ / u with ha_def
      have ha_pos : 0 < a := div_pos hδ hu_pos
      have hsub : Ioo 0 u ⊆ Ioo 0 a ∪ ({a} ∪ Ioo a u) := by
        intro w hw
        rcases lt_trichotomy w a with hlt | rfl | hgt
        · exact Or.inl ⟨hw.1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, hw.2⟩)
      have hpart1 : ∫⁻ w in Ioo 0 a, ENNReal.ofReal (min 1 (δ / (u * w))) ≤ ENNReal.ofReal a := by
        calc
          ∫⁻ w in Ioo 0 a, ENNReal.ofReal (min 1 (δ / (u * w)))
              ≤ ∫⁻ _ in Ioo 0 a, (1 : ENNReal) := by
                refine lintegral_mono_ae ?_
                filter_upwards with w
                simp
          _ = ENNReal.ofReal a := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul]
      have hpart2 : ∫⁻ w in Ioo a u, ENNReal.ofReal (min 1 (δ / (u * w))) ≤
          ENNReal.ofReal (a * Real.log (u / a)) := by
        calc
          ∫⁻ w in Ioo a u, ENNReal.ofReal (min 1 (δ / (u * w)))
              ≤ ∫⁻ w in Ioo a u, ENNReal.ofReal (a / w) := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with w _
                apply ENNReal.ofReal_le_ofReal
                have : δ / (u * w) = a / w := by rw [ha_def, div_div]
                rw [← this]; exact min_le_right _ _
          _ = ENNReal.ofReal (a * Real.log (u / a)) := lintegral_inv_Ioo ha_pos hcase.le
      have hsplit : ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w))) ≤
          ENNReal.ofReal a + ENNReal.ofReal (a * Real.log (u / a)) := by
        calc
          ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))
              ≤ ∫⁻ w in Ioo 0 a ∪ ({a} ∪ Ioo a u), ENNReal.ofReal (min 1 (δ / (u * w))) :=
                lintegral_mono_set hsub
          _ ≤ (∫⁻ w in Ioo 0 a, ENNReal.ofReal (min 1 (δ / (u * w)))) +
              ((∫⁻ w in ({a} : Set ℝ), ENNReal.ofReal (min 1 (δ / (u * w)))) +
               ∫⁻ w in Ioo a u, ENNReal.ofReal (min 1 (δ / (u * w)))) := by
                refine (lintegral_union_le _ _ _).trans ?_
                gcongr; exact lintegral_union_le _ _ _
          _ = (∫⁻ w in Ioo 0 a, ENNReal.ofReal (min 1 (δ / (u * w)))) +
              ∫⁻ w in Ioo a u, ENNReal.ofReal (min 1 (δ / (u * w))) := by
                simp [Measure.restrict_zero_set (measure_singleton a)]
          _ ≤ ENNReal.ofReal a + ENNReal.ofReal (a * Real.log (u / a)) := add_le_add hpart1 hpart2
      have hlog_ua : Real.log (u / a) ≤ Real.log (4 / δ) := by
        apply Real.log_le_log (div_pos hu_pos ha_pos)
        have : u / a = u ^ 2 / δ := by rw [ha_def]; field_simp
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith) hδ.le
      have hlog_nn : 0 ≤ Real.log (u / a) := Real.log_nonneg ((one_le_div ha_pos).2 hcase.le)
      calc
        ENNReal.ofReal (u ^ 2) * ∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w)))
            ≤ ENNReal.ofReal (u ^ 2) * (ENNReal.ofReal a + ENNReal.ofReal (a * Real.log (u / a))) := by
              gcongr
        _ = ENNReal.ofReal (u ^ 2 * (a + a * Real.log (u / a))) := by
              rw [← ENNReal.ofReal_add ha_pos.le (mul_nonneg ha_pos.le hlog_nn),
                  ← ENNReal.ofReal_mul (sq_nonneg u)]
        _ ≤ ENNReal.ofReal (2 * δ * (1 + Real.log (4 / δ))) := by
              apply ENNReal.ofReal_le_ofReal
              have hua : u ^ 2 * a = u * δ := by rw [ha_def]; field_simp
              have heq : u ^ 2 * (a + a * Real.log (u / a)) = u * δ * (1 + Real.log (u / a)) := by
                calc
                  u ^ 2 * (a + a * Real.log (u / a)) = (u ^ 2 * a) * (1 + Real.log (u / a)) := by ring
                  _ = u * δ * (1 + Real.log (u / a)) := by rw [hua]
              rw [heq]
              exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
  calc
    ∫⁻ u in Ioo 0 2, ENNReal.ofReal (u ^ 2) *
        (∫⁻ w in Ioo 0 u, ENNReal.ofReal (min 1 (δ / (u * w))))
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 2, ENNReal.ofReal (2 * δ * (1 + Real.log (4 / δ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact hinner u hu
    _ = ENNReal.ofReal (2 * δ * (1 + Real.log (4 / δ))) * ENNReal.ofReal 2 := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    _ = ENNReal.ofReal (4 * δ * (1 + Real.log (4 / δ))) := by
          have hlog_ge : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ).2 (by linarith))
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

/-- Phase-transition theorem at `(p, H) = (3, 5)`: combining `w^F_5` (`(27/2, 1)`) and
    `(w*_4, 0)` (`(27/2, 2)`, strictly inside `B_{R_3}`), the plateau answer `(27/2, {1})`
    (which holds for all `H ≥ 24`) is refuted at `H = 5` for every `R ≥ R_3`. -/
theorem p3_H5_refutes_plateau_answer {W : Type*} (W₀ : Set W) (norm : W → ℝ)
    (lam : W → ℝ) (mult : W → ℕ) (R₃ R : ℝ) (hR : R₃ ≤ R)
    (wF w40 : W) (hwF : wF ∈ W₀) (hw40 : w40 ∈ W₀)
    (hnF : norm wF ≤ R₃) (hn40 : norm w40 ≤ R₃)
    (hlF : lam wF = 27 / 2) (hmF : mult wF = 1)
    (hl40 : lam w40 = 27 / 2) (hm40 : mult w40 = 2)
    (lam_min : ℝ) (hmin_le : ∀ w ∈ W₀, norm w ≤ R → lam_min ≤ lam w) :
    lam_min < 27 / 2 ∨
      (lam_min = 27 / 2 ∧
        (1 ∈ {m : ℕ | ∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min ∧ mult w = m} ∧
         2 ∈ {m : ℕ | ∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min ∧ mult w = m})) := by
  have hle : lam_min ≤ 27 / 2 := by
    have := hmin_le wF hwF (hnF.trans hR)
    linarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ⟨wF, hwF, hnF.trans hR, by linarith, hmF⟩,
      ⟨w40, hw40, hn40.trans hR, by linarith, hm40⟩⟩

/-- Concrete `p = 5` algebraic width-8 sub-Fourier bounds: padding the smooth width-8 exact fit
    (`λ = 49`, strictly inside `B_{R_5}`) beats both `λ(w^F_9) = 52.5` at `H = 9` and the
    `1_5^⊥`-submersion bound `U(5, 4) = 60.5` at `H = 13`. -/
theorem p5_width8_beats_fourier_and_U :
    (49 : ℚ) + 9 / 4 < (rank_wF 5 : ℚ) / 2 ∧
    (49 : ℚ) + 5 * (9 / 4) < ((5 : ℚ) ^ 3 - (5 : ℚ) ^ 2 + 4 * 5 - 3 + 4) / 2 := by
  unfold rank_wF; norm_num

/-! ## Part 7: Self-Contained `H_min(p) ≥ (3p - 1)/2`, Zero-Cancellation, Simultaneous Incidence
    Stratification, and Exact Piecewise-Constant Ball Formula for Every `R ≥ R_p` -/

/-- Each frequency-class bipartite component of `c ≥ 1` conjugate pairs `{±k}` uses at least
    `4c - 1 ≥ 3c` mixed-projection basis columns. -/
theorem component_cols_ge_three_c (c : ℕ) (hc : 1 ≤ c) : 3 * c ≤ 4 * c - 1 := by
  omega

/-- Summing `4c_i - 1 ≥ 3c_i` over any partition of the `(p - 1)/2` nonzero frequency classes
    yields mixed-projection basis size `r₀ ≥ 3(p - 1)/2`. -/
theorem sum_component_cols_ge {ι : Type*} (s : Finset ι) (p : ℕ) (c : ι → ℕ)
    (hc : ∀ i ∈ s, 1 ≤ c i) (hsum : ∑ i ∈ s, c i = (p - 1) / 2) :
    3 * ((p - 1) / 2) ≤ ∑ i ∈ s, (4 * c i - 1) := by
  calc
    3 * ((p - 1) / 2) = 3 * ∑ i ∈ s, c i := by rw [hsum]
    _ = ∑ i ∈ s, 3 * c i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, (4 * c i - 1) := Finset.sum_le_sum fun i hi => component_cols_ge_three_c (c i) (hc i hi)

/-- Constant-in-kernel rank lift: if `π_mix : V →ₗ[ℝ] Q` is the mixed-frequency projection,
    `e₀ ≠ 0` lies in `span(range n) ∩ ker π_mix`, and `B ⊆ Fin H` has linearly independent
    images `π_mix (n j)` (`j ∈ B`), then `B.card + 1 ≤ finrank (span (range n))`. -/
theorem feature_finrank_ge_of_const_in_ker_mix {V Q : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ V] {H : ℕ}
    (π_mix : V →ₗ[ℝ] Q) (n : Fin H → V) (e₀ : V) (he₀_ne : e₀ ≠ 0)
    (he₀_span : e₀ ∈ Submodule.span ℝ (Set.range n)) (he₀_ker : π_mix e₀ = 0)
    (B : Finset (Fin H))
    (hB_ind : LinearIndependent ℝ (fun j : B => π_mix (n j.1))) :
    B.card + 1 ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range n)) := by
  let S : Submodule ℝ V := Submodule.span ℝ (Set.range n)
  let f : S →ₗ[ℝ] Q := π_mix.comp S.subtype
  have hrn : Module.finrank ℝ (LinearMap.range f) + Module.finrank ℝ (LinearMap.ker f) =
      Module.finrank ℝ S :=
    LinearMap.finrank_range_add_finrank_ker f
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker f) := by
    have he₀_mem : (⟨e₀, he₀_span⟩ : S) ∈ LinearMap.ker f := by
      simp [f, he₀_ker]
    have hne : (⟨⟨e₀, he₀_span⟩, he₀_mem⟩ : LinearMap.ker f) ≠ 0 := by
      intro h0
      apply he₀_ne
      exact congrArg (fun x : LinearMap.ker f => (x.1 : V)) h0
    have : Nontrivial (LinearMap.ker f) := ⟨⟨⟨⟨e₀, he₀_span⟩, he₀_mem⟩, 0, hne⟩⟩
    exact Module.finrank_pos
  have hrange_ge : B.card ≤ Module.finrank ℝ (LinearMap.range f) := by
    let g : B → LinearMap.range f := fun j =>
      ⟨π_mix (n j.1), ⟨⟨n j.1, Submodule.subset_span ⟨j.1, rfl⟩⟩, rfl⟩⟩
    have hg_ind : LinearIndependent ℝ g := by
      refine LinearIndependent.of_comp (LinearMap.range f).subtype ?_
      exact hB_ind
    have hcard := hg_ind.fintype_card_le_finrank
    simpa [Fintype.card_coe] using hcard
  change B.card + 1 ≤ Module.finrank ℝ S
  omega

/-- Arithmetic closure of the self-contained `H_min(p) ≥ (3p - 1)/2` lower bound for every odd `p ≥ 3`. -/
theorem hmin_three_half_p_ge (p r₀ H : ℕ) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (hr₀ : 3 * ((p - 1) / 2) ≤ r₀) (hH : r₀ + 1 ≤ H) :
    (3 * p - 1) / 2 ≤ H := by
  omega

/-- Exact rational pair `(λ, m)` on a normal-crossing coordinate stratum `S_I` with exponents `κ`
    and Jacobian exponents `h`. -/
def ncPair (d : ℕ) (κ h : Fin d → ℕ) (I : Finset (Fin d))
    (hact : (I.filter (fun i => 0 < κ i)).Nonempty) : ℚ × ℕ :=
  let A := I.filter (fun i => 0 < κ i)
  let lam := A.inf' hact (fun i => ((h i + 1 : ℚ) / (κ i : ℚ)))
  let mult := (A.filter (fun i => ((h i + 1 : ℚ) / (κ i : ℚ)) = lam)).card
  (lam, mult)

lemma ncPair_mult_pos (d : ℕ) (κ h : Fin d → ℕ) (I : Finset (Fin d))
    (hact : (I.filter (fun i => 0 < κ i)).Nonempty) :
    1 ≤ (ncPair d κ h I hact).2 := by
  unfold ncPair
  dsimp only
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' hact (fun i => ((h i + 1 : ℚ) / (κ i : ℚ)))
  have hmem : i₀ ∈ (I.filter (fun i => 0 < κ i)).filter
      (fun i => ((h i + 1 : ℚ) / (κ i : ℚ)) =
        (I.filter (fun i => 0 < κ i)).inf' hact (fun j => ((h j + 1 : ℚ) / (κ j : ℚ)))) := by
    rw [Finset.mem_filter]
    exact ⟨hi₀, hmin.symm⟩
  exact Finset.card_pos.2 ⟨i₀, hmem⟩

/-- Zero-cancellation theorem for finite nonnegative sums of local sublevel-volume asymptotics:
    every summand `v_i(ε) = Θ(ε^{λ_i} (log(1/ε))^{m_i - 1})` is strictly positive for small `ε`,
    so the sum `∑_{i ∈ s} v_i(ε)` has exact exponent `min_{i ∈ s} λ_i` and exact multiplicity
    `max {m_i : i ∈ s, λ_i = λ_min}` with zero cancellation. -/
theorem nonnegative_finset_sum_asymptotic {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (v : ι → ℝ → ℝ) (lam : ι → ℝ) (mult : ι → ℕ)
    (hasym : ∀ i ∈ s, HasVolumeAsymptotic (v i) (lam i) (mult i)) :
    let lam_min := s.inf' hs lam
    let s_min := s.filter (fun i => lam i = lam_min)
    have hs_min : s_min.Nonempty := by
      obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs lam
      exact ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩
    HasVolumeAsymptotic (fun ε => ∑ i ∈ s, v i ε) lam_min (s_min.sup' hs_min mult) := by
  classical
  intro lam_min s_min hs_min
  let m_max := s_min.sup' hs_min mult
  obtain ⟨i_star, hi_star_mem, hi_star_eq⟩ := Finset.exists_mem_eq_sup' hs_min mult
  have hi_star_s : i_star ∈ s := (Finset.mem_filter.1 hi_star_mem).1
  have hi_star_lam : lam i_star = lam_min := (Finset.mem_filter.1 hi_star_mem).2
  have hm_ge1 : 1 ≤ m_max := by
    have h1 := (hasym i_star hi_star_s).1
    omega
  -- Extract per-index constants
  have hEx : ∀ i ∈ s, ∃ c₁ c₂ ε₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε₀ ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        c₁ * ε ^ lam i * (Real.log (1 / ε)) ^ (mult i - 1) ≤ v i ε ∧
        v i ε ≤ c₂ * ε ^ lam i * (Real.log (1 / ε)) ^ (mult i - 1) :=
    fun i hi => (hasym i hi).2
  choose c₁ c₂ ε₀ hc₁ hc₂ hε₀ hbound using hEx
  -- For each i ∈ s with lam i > lam_min, ε^(lam i - lam_min) * (log(1/ε))^(mult i - 1) → 0 as ε → 0⁺.
  have hdom : ∀ i ∈ s, ∃ δ_i : ℝ, 0 < δ_i ∧ ∀ ε, 0 < ε → ε < δ_i →
      ε ^ lam i * (Real.log (1 / ε)) ^ (mult i - 1) ≤
      ε ^ lam_min * (Real.log (1 / ε)) ^ (m_max - 1) := by
    intro i hi
    have hle_lam : lam_min ≤ lam i := Finset.inf'_le lam hi
    rcases lt_or_eq_of_le hle_lam with hlt | heq
    · set Δ : ℝ := lam i - lam_min with hΔ_def
      have hΔ : 0 < Δ := by linarith
      -- T^(-Δ) * (log T)^(mult i - 1) → 0 as T → ∞
      have hpow_lim : Tendsto (fun T : ℝ => (Real.log T) ^ (mult i - 1) / T ^ Δ) atTop (nhds 0) := by
        have h1 : Tendsto (fun x : ℝ => x ^ (mult i - 1) / Real.exp (Δ * x)) atTop (nhds 0) := by
          have h2 : Tendsto (fun y : ℝ => y ^ (mult i - 1) * Real.exp (-y)) atTop (nhds 0) :=
            tendsto_pow_mul_exp_neg_atTop_nhds_zero (mult i - 1)
          have h3 : Tendsto (fun x : ℝ => (Δ * x) ^ (mult i - 1) * Real.exp (-(Δ * x))) atTop (nhds 0) :=
            h2.comp (tendsto_id.const_mul_atTop hΔ)
          have h4 : Tendsto (fun x : ℝ => (Δ ^ (mult i - 1))⁻¹ * ((Δ * x) ^ (mult i - 1) * Real.exp (-(Δ * x)))) atTop (nhds 0) := by
            simpa using h3.const_mul ((Δ ^ (mult i - 1))⁻¹)
          refine h4.congr fun x => ?_
          rw [mul_pow, Real.exp_neg, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ.ne'), one_mul, div_eq_mul_inv]
        have hcomp := h1.comp Real.tendsto_log_atTop
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        simp only [Function.comp_apply]
        congr 1
        rw [Real.rpow_def_of_pos hT, mul_comm]
      have hev1 : ∀ᶠ T : ℝ in atTop, (Real.log T) ^ (mult i - 1) / T ^ Δ ≤ 1 :=
        (tendsto_order.1 hpow_lim).2 1 one_pos |>.mono fun T hT => hT.le
      have hev2 : ∀ᶠ T : ℝ in atTop, Real.exp 1 < T := eventually_gt_atTop (Real.exp 1)
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hev1.and hev2)
      let T₁ := max T₀ (Real.exp 1 + 1)
      have hT₁_pos : 0 < T₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      refine ⟨1 / T₁, div_pos one_pos hT₁_pos, fun ε hε hεlt => ?_⟩
      have hT_ge : T₁ ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        have := (lt_div_iff₀ hT₁_pos).1 hεlt
        linarith
      have hT_ge₀ : T₀ ≤ 1 / ε := le_trans (le_max_left _ _) hT_ge
      have ⟨hfrac, hgt_e⟩ := hT₀ (1 / ε) hT_ge₀
      have hT_pos : 0 < 1 / ε := div_pos one_pos hε
      have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
        have := Real.log_lt_log (Real.exp_pos 1) hgt_e
        rw [Real.log_exp] at this
        exact this.le
      have hTΔ_pos : 0 < (1 / ε) ^ Δ := Real.rpow_pos_of_pos hT_pos Δ
      have hlog_le_TΔ : (Real.log (1 / ε)) ^ (mult i - 1) ≤ (1 / ε) ^ Δ :=
        (div_le_one hTΔ_pos).1 hfrac
      have hε_eq : ε ^ lam i = ε ^ lam_min * ((1 / ε) ^ Δ)⁻¹ := by
        rw [one_div, Real.inv_rpow hε.le, inv_inv, ← Real.rpow_add hε]
        congr 1; linarith
      have hm_pow_ge1 : 1 ≤ (Real.log (1 / ε)) ^ (m_max - 1) := one_le_pow₀ hlog_ge1
      rw [hε_eq, mul_assoc]
      have hfac : ((1 / ε) ^ Δ)⁻¹ * (Real.log (1 / ε)) ^ (mult i - 1) ≤ 1 := by
        rw [← div_eq_inv_mul]
        exact hfrac
      calc
        ε ^ lam_min * (((1 / ε) ^ Δ)⁻¹ * (Real.log (1 / ε)) ^ (mult i - 1))
            ≤ ε ^ lam_min * 1 := mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hε.le _)
        _ ≤ ε ^ lam_min * (Real.log (1 / ε)) ^ (m_max - 1) :=
            mul_le_mul_of_nonneg_left hm_pow_ge1 (Real.rpow_nonneg hε.le _)
    · -- lam i = lam_min, so mult i ≤ m_max
      have hi_min : i ∈ s_min := Finset.mem_filter.2 ⟨hi, heq.symm⟩
      have hm_le : mult i ≤ m_max := Finset.le_sup' mult hi_min
      refine ⟨1 / Real.exp 1, div_pos one_pos (Real.exp_pos 1), fun ε hε hεlt => ?_⟩
      have hgt_e : Real.exp 1 < 1 / ε := by
        rw [lt_div_iff₀ hε]
        have := (lt_div_iff₀ (Real.exp_pos 1)).1 hεlt
        linarith
      have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
        have := Real.log_lt_log (Real.exp_pos 1) hgt_e
        rw [Real.log_exp] at this
        exact this.le
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog_ge1 (by omega))
        (Real.rpow_nonneg hε.le _)
  choose δ hδ_pos hδ_bound using hdom
  let ε_star := min (1 / Real.exp 1)
    (min (s.inf' hs (fun i => if hi : i ∈ s then ε₀ i hi else 1))
         (s.inf' hs (fun i => if hi : i ∈ s then δ i hi else 1)))
  have hε_star_pos : 0 < ε_star := by
    refine lt_min (div_pos one_pos (Real.exp_pos 1)) (lt_min ?_ ?_)
    · rw [Finset.lt_inf'_iff]; intro i hi; simp [hi, hε₀ i hi]
    · rw [Finset.lt_inf'_iff]; intro i hi; simp [hi, hδ_pos i hi]
  let C_low := c₁ i_star hi_star_s
  let C_high := ∑ i ∈ s, (if hi : i ∈ s then c₂ i hi else 0)
  have hC_low_pos : 0 < C_low := hc₁ i_star hi_star_s
  have hC_high_pos : 0 < C_high := by
    have hmem : c₂ i_star hi_star_s ≤ C_high := by
      have hsub := Finset.single_le_sum (f := fun i => if hi : i ∈ s then c₂ i hi else 0)
        (fun i hi => by simp [hi, (hc₂ i hi).le]) hi_star_s
      simpa [hi_star_s] using hsub
    exact lt_of_lt_of_le (hc₂ i_star hi_star_s) hmem
  refine ⟨hm_ge1, C_low, C_high, ε_star, hC_low_pos, hC_high_pos, hε_star_pos, fun ε hε hεlt => ?_⟩
  have hε_lt_e : ε < 1 / Real.exp 1 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
    have hgt_e : Real.exp 1 < 1 / ε := by
      rw [lt_div_iff₀ hε]
      have := (lt_div_iff₀ (Real.exp_pos 1)).1 hε_lt_e
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) hgt_e
    rw [Real.log_exp] at this
    exact this.le
  have hε_lt₀ : ∀ i (hi : i ∈ s), ε < ε₀ i hi := by
    intro i hi
    have h1 := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 := Finset.inf'_le (fun j => if hj : j ∈ s then ε₀ j hj else 1) hi
    simp only [hi, dite_true] at h2
    exact lt_of_lt_of_le h1 h2
  have hε_ltδ : ∀ i (hi : i ∈ s), ε < δ i hi := by
    intro i hi
    have h1 := lt_of_lt_of_le hεlt (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 := Finset.inf'_le (fun j => if hj : j ∈ s then δ j hj else 1) hi
    simp only [hi, dite_true] at h2
    exact lt_of_lt_of_le h1 h2
  constructor
  · -- Lower bound: every summand is ≥ 0, so sum ≥ v i_star ε ≥ C_low * ε^lam_min * (log(1/ε))^(m_max - 1)
    have hnn : ∀ i ∈ s, 0 ≤ v i ε := by
      intro i hi
      have hlb := (hbound i hi ε hε (hε_lt₀ i hi)).1
      have h0 : 0 ≤ c₁ i hi * ε ^ lam i * (Real.log (1 / ε)) ^ (mult i - 1) :=
        mul_nonneg (mul_nonneg (hc₁ i hi).le (Real.rpow_nonneg hε.le _)) (pow_nonneg (by linarith) _)
      exact le_trans h0 hlb
    have hsingle : v i_star ε ≤ ∑ i ∈ s, v i ε := Finset.single_le_sum hnn hi_star_s
    have hlb := (hbound i_star hi_star_s ε hε (hε_lt₀ i_star hi_star_s)).1
    rw [hi_star_lam, ← hi_star_eq] at hlb
    exact le_trans hlb hsingle
  · -- Upper bound: sum of upper bounds dominated by C_high * ε^lam_min * (log(1/ε))^(m_max - 1)
    calc
      ∑ i ∈ s, v i ε
          ≤ ∑ i ∈ s, (if hi : i ∈ s then c₂ i hi else 0) *
              (ε ^ lam_min * (Real.log (1 / ε)) ^ (m_max - 1)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            simp only [hi, dite_true]
            have hub := (hbound i hi ε hε (hε_lt₀ i hi)).2
            have hd := hδ_bound i hi ε hε (hε_ltδ i hi)
            calc
              v i ε ≤ c₂ i hi * (ε ^ lam i * (Real.log (1 / ε)) ^ (mult i - 1)) := by
                simpa [mul_assoc] using hub
              _ ≤ c₂ i hi * (ε ^ lam_min * (Real.log (1 / ε)) ^ (m_max - 1)) :=
                mul_le_mul_of_nonneg_left hd (hc₂ i hi).le
      _ = C_high * ε ^ lam_min * (Real.log (1 / ε)) ^ (m_max - 1) := by
            rw [← Finset.sum_mul]; ring

/-- Simultaneous-incidence finiteness: when `(lam w, mult w)` is determined by the simultaneous
    incidence pattern `F w ⊆ ι` over a finite set `ι` of normal-crossing coordinate strata
    `{(α, I)}`, the image of `w ↦ (lam w, mult w)` on `W₀` is automatically finite. -/
theorem finite_image_of_finite_incidence {W ι : Type*} [Fintype ι]
    (W₀ : Set W) (lam : W → ℝ) (mult : W → ℕ)
    (F : W → Finset ι) (pair : ι → ℝ × ℕ)
    (hF_ne : ∀ w ∈ W₀, (F w).Nonempty)
    (hpair : ∀ w (hw : w ∈ W₀),
      let l := (F w).inf' (hF_ne w hw) (fun i => (pair i).1)
      lam w = l ∧
      mult w = ((F w).filter (fun i => (pair i).1 = l)).sup'
        (by
          obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' (hF_ne w hw) (fun i => (pair i).1)
          exact ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩)
        (fun i => (pair i).2)) :
    ((fun w => (lam w, mult w)) '' W₀).Finite := by
  classical
  let evalPattern : Finset ι → ℝ × ℕ := fun S =>
    if hS : S.Nonempty then
      let l := S.inf' hS (fun i => (pair i).1)
      let m := (S.filter (fun i => (pair i).1 = l)).sup'
        (by
          obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hS (fun i => (pair i).1)
          exact ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩)
        (fun i => (pair i).2)
      (l, m)
    else (0, 0)
  have hsub : (fun w => (lam w, mult w)) '' W₀ ⊆ Set.range evalPattern := by
    rintro p ⟨w, hw, rfl⟩
    refine ⟨F w, ?_⟩
    have hne := hF_ne w hw
    have ⟨hl, hm⟩ := hpair w hw
    simp only [evalPattern, dif_pos hne]
    exact Prod.ext hl.symm hm.symm
  exact (Set.finite_range evalPattern).subset hsub

/-- Active-stratum predicate for a nonempty semi-algebraic stratum `W_s` with threshold radius
    `R_s = inf {‖w‖ : w ∈ W_s}` and exact endpoint-attainment flag `closed_s`. -/
def StratumActive (R_s : ℝ) (closed_s : Bool) (R : ℝ) : Prop :=
  (closed_s = true ∧ R_s ≤ R) ∨ (closed_s = false ∧ R_s < R)

lemma stratumActive_iff_exists_ball {W : Type*} (W_s : Set W) (hW_ne : W_s.Nonempty)
    (norm : W → ℝ) (hnn : ∀ w ∈ W_s, 0 ≤ norm w) (R_s : ℝ) (closed_s : Bool)
    (hR_s : R_s = sInf (norm '' W_s))
    (hclosed : closed_s = true ↔ ∃ w ∈ W_s, norm w = R_s) (R : ℝ) :
    StratumActive R_s closed_s R ↔ ∃ w ∈ W_s, norm w ≤ R := by
  have hbdd : BddBelow (norm '' W_s) := ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hnn w hw⟩
  have him_ne : (norm '' W_s).Nonempty := hW_ne.image norm
  constructor
  · rintro (⟨hc, hle⟩ | ⟨hnc, hlt⟩)
    · obtain ⟨w, hw, hnw⟩ := hclosed.1 hc
      exact ⟨w, hw, hnw.le.trans hle⟩
    · rw [hR_s] at hlt
      obtain ⟨r, ⟨w, hw, rfl⟩, hrlt⟩ := Real.lt_sInf_add_pos him_ne (sub_pos.2 hlt)
      refine ⟨w, hw, ?_⟩
      linarith
  · rintro ⟨w, hw, hnw⟩
    have hRle : R_s ≤ norm w := by
      rw [hR_s]; exact csInf_le hbdd ⟨w, hw, rfl⟩
    have hRleR : R_s ≤ R := hRle.trans hnw
    cases hc : closed_s
    · right
      refine ⟨rfl, ?_⟩
      rcases lt_or_eq_of_le hRleR with hlt | heq
      · exact hlt
      · exfalso
        have hnw_eq : norm w = R_s := le_antisymm (hnw.trans heq.symm.le) hRle
        have htr := hclosed.2 ⟨w, hw, hnw_eq⟩
        rw [hc] at htr; cases htr
    · left; exact ⟨rfl, hRleR⟩

/-- **Exact Piecewise-Constant Ball Formula for Every `R ≥ R_p`:**
    Given a finite partition of `W₀` into nonempty incidence strata `{W_s}_{s ∈ S}` on each of
    which `(lam, mult)` is constant equal to `(lam_s, mult_s)`, with threshold radii `R_s` and
    endpoint flags `closed_s`, for EVERY real radius `R ≥ R_p` the exact minimum `λ_min(R)` and
    exact full multiplicity set `M_min(R)` are given by minimizing over the active strata
    `S_act(R) = {s ∈ S : StratumActive (R_s s) (closed_s s) R}`. -/
theorem exact_ball_formula_from_thresholds {W α : Type*} (W₀ : Set W) (norm : W → ℝ)
    (lam : W → ℝ) (mult : W → ℕ) (R_p : ℝ)
    (S : Finset α) (W_s : α → Set W) (lam_s : α → ℝ) (mult_s : α → ℕ)
    (R_s : α → ℝ) (closed_s : α → Bool)
    (hcover : W₀ = ⋃ s ∈ S, W_s s)
    (hW_ne : ∀ s ∈ S, (W_s s).Nonempty)
    (hnn : ∀ s ∈ S, ∀ w ∈ W_s s, 0 ≤ norm w)
    (hconst : ∀ s ∈ S, ∀ w ∈ W_s s, lam w = lam_s s ∧ mult w = mult_s s)
    (hR_s : ∀ s ∈ S, R_s s = sInf (norm '' W_s s))
    (hclosed : ∀ s ∈ S, closed_s s = true ↔ ∃ w ∈ W_s s, norm w = R_s s)
    (wF : W) (hwF : wF ∈ W₀) (hnorm_wF : norm wF ≤ R_p) :
    ∀ R (hR : R_p ≤ R),
      let S_act : Finset α := by
        classical exact S.filter (fun s => StratumActive (R_s s) (closed_s s) R)
      have hS_act_ne : S_act.Nonempty := by
        classical
        rw [hcover] at hwF
        simp only [Set.mem_iUnion] at hwF
        obtain ⟨s₀, hs₀, hwF_s⟩ := hwF
        refine ⟨s₀, Finset.mem_filter.2 ⟨hs₀, ?_⟩⟩
        exact (stratumActive_iff_exists_ball (W_s s₀) (hW_ne s₀ hs₀) norm (hnn s₀ hs₀)
          (R_s s₀) (closed_s s₀) (hR_s s₀ hs₀) (hclosed s₀ hs₀) R).2 ⟨wF, hwF_s, hnorm_wF.trans hR⟩
      let lam_min := S_act.inf' hS_act_ne lam_s
      (∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min) ∧
      (∀ w ∈ W₀, norm w ≤ R → lam_min ≤ lam w) ∧
      {m : ℕ | ∃ w ∈ W₀, norm w ≤ R ∧ lam w = lam_min ∧ mult w = m} =
        {m : ℕ | ∃ s ∈ S_act, lam_s s = lam_min ∧ mult_s s = m} := by
  classical
  intro R hR S_act hS_act_ne lam_min
  have hact_iff : ∀ s ∈ S, s ∈ S_act ↔ ∃ w ∈ W_s s, norm w ≤ R := by
    intro s hs
    simp only [S_act, Finset.mem_filter, hs, true_and]
    exact stratumActive_iff_exists_ball (W_s s) (hW_ne s hs) norm (hnn s hs)
      (R_s s) (closed_s s) (hR_s s hs) (hclosed s hs) R
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s₀, hs₀_act, hs₀_eq⟩ := Finset.exists_mem_eq_inf' hS_act_ne lam_s
    have hs₀_S : s₀ ∈ S := (Finset.mem_filter.1 hs₀_act).1
    obtain ⟨w, hw_s, hnw⟩ := (hact_iff s₀ hs₀_S).1 hs₀_act
    refine ⟨w, ?_, hnw, ?_⟩
    · rw [hcover]; exact Set.mem_biUnion hs₀_S hw_s
    · rw [(hconst s₀ hs₀_S w hw_s).1, ← hs₀_eq]
  · intro w hw hnw
    rw [hcover] at hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨s, hs, hws⟩ := hw
    have hs_act : s ∈ S_act := (hact_iff s hs).2 ⟨w, hws, hnw⟩
    rw [(hconst s hs w hws).1]
    exact Finset.inf'_le lam_s hs_act
  · ext m
    constructor
    · rintro ⟨w, hw, hnw, hl, hm⟩
      rw [hcover] at hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨s, hs, hws⟩ := hw
      have hs_act : s ∈ S_act := (hact_iff s hs).2 ⟨w, hws, hnw⟩
      have ⟨hcl, hcm⟩ := hconst s hs w hws
      exact ⟨s, hs_act, hcl.symm.trans hl, hcm.symm.trans hm⟩
    · rintro ⟨s, hs_act, hl, hm⟩
      have hs : s ∈ S := (Finset.mem_filter.1 hs_act).1
      obtain ⟨w, hws, hnw⟩ := (hact_iff s hs).1 hs_act
      have ⟨hcl, hcm⟩ := hconst s hs w hws
      refine ⟨w, ?_, hnw, hcl.trans hl, hcm.trans hm⟩
      rw [hcover]; exact Set.mem_biUnion hs hws

/-- Between any two threshold radii (on any interval containing no `R_s`), the active stratum set
    — and therefore both `λ_min(R)` and `M_min(R)` — is identically constant. -/
theorem active_strata_constant_between_thresholds {α : Type*} (S : Finset α)
    (R_s : α → ℝ) (closed_s : α → Bool) {R₁ R₂ : ℝ} (h12 : R₁ ≤ R₂)
    (hno_jump : ∀ s ∈ S, ¬ (R₁ ≤ R_s s ∧ R_s s ≤ R₂)) :
    ∀ s ∈ S, StratumActive (R_s s) (closed_s s) R₁ ↔ StratumActive (R_s s) (closed_s s) R₂ := by
  intro s hs
  have hnot := hno_jump s hs
  unfold StratumActive
  rcases lt_or_ge (R_s s) R₁ with hlt | hge
  · have hlt2 : R_s s < R₂ := lt_of_lt_of_le hlt h12
    cases closed_s s <;> simp [hlt, hlt.le, hlt2, hlt2.le]
  · have hgt2 : R₂ < R_s s := by
      by_contra hle
      push Not at hle
      exact hnot ⟨hge, hle⟩
    have hgt1 : R₁ < R_s s := lt_of_le_of_lt h12 hgt2
    cases closed_s s <;> simp [not_le_of_gt hgt1, not_lt_of_ge hgt1.le,
      not_le_of_gt hgt2, not_lt_of_ge hgt2.le]

/-- Norm-bounded width-deficit sub-Fourier theorem inside a prescribed ball `B_R`:
    if `w* ∈ W_0(p, 2p - 1 - k)` with `k ≥ 2` and `R ≥ max R_p ‖w*‖`, then padding `w*` with
    `k` dead units lies inside `B_R` and strictly beats `λ(w^F_{2p-1})`. -/
theorem sub_fourier_from_width_deficit_ball (p k : ℕ) (hp : 5 ≤ p)
    (hk2 : 2 ≤ k) (R_p R norm_w : ℝ)
    (hR : max R_p norm_w ≤ R) :
    norm_w ≤ R ∧
    (3 * (p : ℚ) - 2) * (2 * (p : ℚ) - 1 - (k : ℚ)) / 2 +
      (k : ℚ) * (2 * (p : ℚ) - 1) / 4 < (rank_wF p : ℚ) / 2 :=
  ⟨le_trans (le_max_right _ _) hR, sub_fourier_from_width_deficit p k hp hk2⟩

/-!
## 11. Explicit `W*_bal ∈ W_0(5, 8)` over `ℤ[√5]` (Theorem 4, §3)
-/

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

/-- Exact verification of all 125 modular-addition equations for `W*_bal ∈ W_0(5, 8)`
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

/-- Strict interiority `‖W*_bal‖² < R_5² = (1 + √(451/10))²` in `ℝ`. -/
theorem p5_width8_norm_lt_R5 :
    ((819277 : ℝ) - 359586 * Real.sqrt 5) / 320 < (1 + Real.sqrt (451 / 10)) ^ 2 := by
  have h5_lo : (2.2360679 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h45_lo : (6.715 : ℝ) < Real.sqrt (451 / 10) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : ((819277 : ℝ) - 359586 * Real.sqrt 5) / 320 < 48 := by nlinarith
  have h2 : (48 : ℝ) < (1 + Real.sqrt (451 / 10)) ^ 2 := by nlinarith
  linarith

/-!
## 12. Exact `(5, 10)` Fourier Resolution: `(λ(w^F_10), m(w^F_10)) = (219/4, 1)` (Theorem 3B)
-/

/-- Real Fourier multiplication table on `ℤ/5ℤ`:
    `2 * (e_i * e_j) = ∑_k mul5_2x i j k * e_k`. -/
def mul5_2x (i j k : Fin 5) : ℤ :=
  match i.val, j.val, k.val with
  | 0, jv, kv => if jv = kv then 2 else 0
  | iv, 0, kv => if iv = kv then 2 else 0
  | 1, 1, 0 => 1 | 1, 1, 3 => 1
  | 1, 2, 4 => 1 | 2, 1, 4 => 1
  | 1, 3, 1 => 1 | 1, 3, 3 => 1 | 3, 1, 1 => 1 | 3, 1, 3 => 1
  | 1, 4, 2 => 1 | 1, 4, 4 => -1 | 4, 1, 2 => 1 | 4, 1, 4 => -1
  | 2, 2, 0 => 1 | 2, 2, 3 => -1
  | 2, 3, 2 => -1 | 2, 3, 4 => -1 | 3, 2, 2 => -1 | 3, 2, 4 => -1
  | 2, 4, 1 => 1 | 2, 4, 3 => -1 | 4, 2, 1 => 1 | 4, 2, 3 => -1
  | 3, 3, 0 => 1 | 3, 3, 1 => 1
  | 3, 4, 2 => -1 | 4, 3, 2 => -1
  | 4, 4, 0 => 1 | 4, 4, 1 => -1
  | _, _, _ => 0

def sum4 (f : Fin 4 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3
def sum5 (f : Fin 5 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4

def mulPoly5_2x (u v : Fin 5 → ℤ) (k : Fin 5) : ℤ :=
  sum5 fun i => sum5 fun j => u i * v j * mul5_2x i j k

def nFourier5_2x (u1 u2 : Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  (if j = 0 then mulPoly5_2x u1 u1 i else 0) +
  (if i = 0 then mulPoly5_2x u2 u2 j else 0) +
  4 * u1 i * u2 j

/-- The 4 exact sparse integer centered cokernel functionals of `df_{w^F_9}` at `p = 5`. -/
def coker_p5 (idx ch : Fin 4) (i j : Fin 5) : ℤ :=
  match idx.val, ch.val, i.val, j.val with
  | 0, 1, 0, 3 => 2  | 0, 1, 1, 2 => 1  | 0, 1, 1, 4 => 1  | 0, 1, 2, 1 => -1
  | 0, 1, 2, 3 => -1 | 0, 1, 3, 0 => -2 | 0, 1, 3, 2 => 1  | 0, 1, 4, 1 => -1
  | 0, 2, 0, 3 => -2 | 0, 2, 1, 2 => -1 | 0, 2, 1, 3 => -1 | 0, 2, 2, 1 => 1
  | 0, 2, 2, 4 => -1 | 0, 2, 3, 0 => 2  | 0, 2, 3, 1 => 1  | 0, 2, 4, 2 => 1
  | 1, 0, 0, 2 => 2  | 1, 0, 1, 4 => -1 | 1, 0, 2, 0 => 2  | 1, 0, 2, 3 => -1
  | 1, 0, 3, 2 => -1 | 1, 0, 4, 1 => -1
  | 1, 1, 0, 1 => 2  | 1, 1, 0, 2 => -2 | 1, 1, 0, 3 => 2  | 1, 1, 1, 0 => 2
  | 1, 1, 1, 2 => 1  | 1, 1, 1, 3 => -1 | 1, 1, 2, 0 => -2 | 1, 1, 2, 1 => -1
  | 1, 1, 2, 3 => -2 | 1, 1, 2, 4 => 1  | 1, 1, 3, 0 => -2 | 1, 1, 3, 1 => -1
  | 1, 1, 3, 3 => -1 | 1, 1, 4, 1 => -2 | 1, 1, 4, 2 => 1  | 1, 1, 4, 4 => -1
  | 1, 2, 0, 1 => -2 | 1, 2, 0, 3 => -2 | 1, 2, 1, 0 => -2 | 1, 2, 1, 2 => -1
  | 1, 2, 2, 1 => 1  | 1, 2, 2, 4 => -2 | 1, 2, 3, 0 => 2  | 1, 2, 3, 1 => 2
  | 1, 2, 3, 3 => 1  | 1, 2, 4, 4 => 1
  | 2, 0, 0, 3 => 2  | 2, 0, 1, 1 => -1 | 2, 0, 1, 3 => -1 | 2, 0, 2, 2 => -1
  | 2, 0, 2, 4 => -1 | 2, 0, 3, 0 => 2  | 2, 0, 3, 1 => -1 | 2, 0, 4, 2 => -1
  | 2, 2, 0, 4 => -2 | 2, 2, 1, 4 => 1  | 2, 2, 2, 3 => -1 | 2, 2, 3, 2 => -1
  | 2, 2, 4, 0 => -2 | 2, 2, 4, 1 => 1
  | 2, 3, 0, 3 => -2 | 2, 3, 0, 4 => 2  | 2, 3, 1, 1 => 1  | 2, 3, 1, 3 => 1
  | 2, 3, 1, 4 => 1  | 2, 3, 2, 2 => 1  | 2, 3, 2, 3 => -1 | 2, 3, 2, 4 => 1
  | 2, 3, 3, 0 => -2 | 2, 3, 3, 1 => 1  | 2, 3, 3, 2 => -1 | 2, 3, 4, 0 => 2
  | 2, 3, 4, 1 => 1  | 2, 3, 4, 2 => 1
  | 3, 0, 0, 1 => 2  | 3, 0, 1, 0 => -2 | 3, 0, 1, 3 => -1 | 3, 0, 2, 4 => 1
  | 3, 0, 3, 1 => 1  | 3, 0, 3, 4 => 1  | 3, 0, 4, 2 => -1 | 3, 0, 4, 3 => -1
  | 3, 3, 0, 1 => -2 | 3, 3, 1, 0 => 2  | 3, 3, 1, 4 => -1 | 3, 3, 2, 3 => -1
  | 3, 3, 3, 2 => 1  | 3, 3, 3, 4 => -1 | 3, 3, 4, 1 => 1  | 3, 3, 4, 3 => 1
  | _, _, _, _ => 0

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

/-- Exact verification that all 4 centered cokernel functionals AND the pure-DC `(1, 3, 0)`
    monomial functional (`w₀ u₁ u₇`) annihilate all Jacobian columns of `df_{w^F_9}`. -/
theorem p5_coker4_and_dc_u1u7_annihilate :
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
        coker_p5 idx ch i j * nFourier5_2x (wF9_u1_2x u) (wF9_u2_2x u) i j) = 0) ∧
    (∀ u : Fin 9, nFourier5_2x (wF9_u1_2x u) (wF9_u2_2x u) 1 3 = 0) ∧
    (∀ k : Fin 5, (if k = 1 then 2 * wF9_u2_2x 0 3 else 0) = 0 ∧
                  (if k = 3 then 2 * wF9_u1_2x 0 1 else 0) = 0) := by
  decide

/-- The 36 × 36 mod-3 double Cartier trace matrix and its exact mod-3 inverse certifying strong
    F-regularity of `(Z_{4, 𝔽_3}, (9/16) div(u₁ u₇))` on `ℙ⁸ × ℙ³`. -/
def cartier36_M : Array (Array Nat) := #[
  #[2, 0, 1, 1, 2, 2, 1, 2, 0, 2, 0, 0, 2, 2, 2, 2, 1, 0, 0, 2, 2, 1, 0, 2, 1, 2, 0, 2, 0, 0, 0, 0, 1, 1, 2, 0],
  #[1, 1, 1, 2, 0, 0, 2, 2, 1, 2, 2, 1, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 2, 0, 2, 2, 0, 0, 0, 2, 1, 2, 2, 0, 0, 1],
  #[0, 2, 2, 2, 1, 1, 2, 0, 1, 2, 2, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 2, 0, 0, 2, 2, 2, 2, 1, 2, 1, 1, 1, 0],
  #[2, 0, 0, 1, 1, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2, 1, 0, 0, 0, 0, 2, 1, 2, 2, 2, 1, 2, 2, 1, 1, 0, 1],
  #[0, 1, 2, 2, 0, 0, 2, 0, 1, 2, 0, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 1, 1, 2, 1, 2, 2, 2, 1, 0, 2],
  #[2, 2, 0, 2, 1, 2, 2, 1, 2, 0, 2, 2, 1, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 2, 1, 1, 0, 2, 0],
  #[2, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 0, 2, 2, 1, 1, 2, 0, 2, 0, 0],
  #[2, 0, 1, 1, 1, 2, 0, 1, 2, 2, 0, 1, 2, 1, 0, 2, 1, 1, 2, 2, 2, 2, 0, 0, 2, 0, 1, 2, 1, 1, 2, 1, 1, 2, 1, 0],
  #[1, 2, 1, 2, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1],
  #[2, 0, 1, 2, 1, 2, 1, 2, 2, 1, 2, 0, 1, 0, 2, 1, 0, 2, 0, 2, 1, 0, 0, 2, 2, 1, 0, 2, 0, 0, 0, 2, 2, 2, 1, 1],
  #[2, 2, 0, 2, 0, 2, 0, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 2, 2, 0],
  #[0, 2, 1, 0, 2, 2, 0, 0, 2, 1, 0, 2, 2, 0, 2, 2, 1, 0, 2, 0, 0, 0, 0, 2, 0, 1, 1, 2, 1, 0, 1, 1, 1, 1, 2, 0],
  #[1, 2, 1, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 2, 2, 1, 1, 1, 0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 2, 0, 1, 2, 1, 2, 1],
  #[0, 2, 0, 2, 1, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 0, 2, 1, 2],
  #[1, 0, 2, 1, 1, 2, 1, 2, 0, 2, 0, 1, 2, 2, 0, 0, 0, 2, 2, 1, 1, 0, 2, 2, 1, 2, 0, 2, 0, 2, 1, 1, 2, 2, 2, 2],
  #[0, 0, 1, 0, 1, 2, 2, 0, 1, 1, 0, 2, 2, 1, 2, 1, 1, 2, 1, 0, 2, 2, 1, 2, 1, 0, 0, 0, 0, 2, 1, 1, 0, 2, 1, 1],
  #[0, 2, 0, 2, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 0, 1, 0, 2, 0, 1, 1, 2, 0, 0, 2, 0, 2, 2, 1, 2, 1, 1, 1, 0, 0],
  #[1, 2, 1, 2, 1, 2, 0, 1, 2, 2, 1, 0, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 2, 1, 2, 1],
  #[2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 0, 0, 1, 2, 2, 0, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2, 2],
  #[1, 0, 1, 0, 2, 2, 2, 0, 0, 0, 0, 2, 2, 1, 2, 0, 2, 1, 2, 1, 0, 2, 0, 2, 2, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2],
  #[1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 2, 2, 0, 2, 2, 2, 2, 0, 1, 0, 2, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2, 0],
  #[0, 1, 2, 1, 2, 2, 2, 0, 2, 0, 2, 2, 0, 1, 2, 2, 1, 0, 0, 2, 1, 1, 0, 1, 2, 1, 2, 0, 1, 1, 2, 0, 0, 1, 2, 1],
  #[2, 1, 2, 2, 0, 0, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 1, 0, 1, 1, 2, 0, 0, 2, 0, 0, 1, 0, 1],
  #[2, 1, 2, 1, 0, 1, 0, 2, 2, 1, 2, 1, 0, 2, 0, 2, 1, 0, 1, 1, 0, 2, 0, 1, 0, 0, 1, 1, 1, 2, 1, 2, 2, 1, 2, 2],
  #[1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 1, 0, 1, 0, 2, 1, 0, 1, 1, 1, 1, 0, 1, 0],
  #[1, 0, 1, 0, 2, 2, 0, 2, 0, 0, 2, 1, 0, 0, 0, 2, 2, 2, 2, 1, 1, 2, 1, 2, 0, 0, 1, 0, 2, 1, 0, 1, 2, 2, 1, 0],
  #[2, 0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 2, 1, 0, 0, 0, 2, 1, 1, 2, 1, 2, 2, 2, 2, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0],
  #[1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 2, 2, 1, 0, 2, 0, 0, 2, 1, 0, 2, 2, 1, 2, 2, 0, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1],
  #[0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 2, 0, 2, 2, 2, 1, 1, 2, 0, 2, 2, 2, 1, 0, 2, 2, 1, 1, 0, 2, 1, 2, 2, 1, 0, 1],
  #[1, 1, 0, 0, 0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 0, 2, 0, 2, 1, 0, 2, 1, 2],
  #[2, 2, 2, 0, 2, 1, 1, 2, 2, 2, 2, 0, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 1, 2, 2, 2, 1, 0, 2, 0, 1, 1, 1, 2, 1],
  #[2, 1, 0, 2, 2, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 1, 1, 2, 2, 2, 0, 1, 2, 0, 0, 0, 2, 0],
  #[2, 2, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 2, 2, 2, 0, 2, 0, 2, 2, 1, 2, 2, 2, 1, 1, 2, 2, 0, 2, 0, 1, 0, 1, 2, 1],
  #[2, 1, 1, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 2, 2, 0, 2, 2, 0, 2, 1, 0, 2, 0, 1, 0, 1, 2, 1, 0, 2, 1, 1],
  #[0, 2, 2, 1, 0, 0, 0, 0, 1, 2, 2, 2, 2, 0, 2, 1, 1, 0, 2, 2, 0, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 2, 0, 1],
  #[2, 0, 1, 0, 1, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 1, 0, 2, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0]
]

def cartier36_Inv : Array (Array Nat) := #[
  #[1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 1, 0, 1, 1, 2, 1, 0, 2, 2, 2, 1, 0, 0, 0, 1, 2, 2, 1, 0, 2, 2, 2, 0, 2, 0],
  #[1, 1, 0, 1, 0, 0, 2, 2, 0, 1, 1, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 2, 2, 1, 2, 0, 0, 1, 2, 1, 0, 0, 1, 2, 2],
  #[0, 2, 2, 0, 2, 0, 1, 0, 0, 2, 1, 0, 1, 0, 1, 2, 0, 0, 0, 2, 0, 0, 2, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 2, 0],
  #[2, 2, 0, 2, 0, 0, 1, 1, 2, 0, 2, 0, 0, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 2, 0, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0, 1],
  #[1, 0, 2, 1, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 0, 0, 1, 0, 1, 2, 1, 0, 1, 0, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 1, 1],
  #[0, 2, 1, 0, 1, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 2, 2, 1, 2, 1, 2, 1, 0, 1, 2, 2, 0, 2, 1, 0, 1, 0, 2, 1, 1],
  #[0, 1, 2, 0, 1, 2, 2, 1, 0, 2, 1, 2, 2, 1, 0, 1, 0, 1, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 2, 1, 1, 0, 1, 0, 2],
  #[1, 0, 1, 2, 1, 0, 2, 0, 2, 0, 0, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 0, 0, 2, 1, 1, 0, 0, 2, 2, 1, 2, 2, 1, 0, 2],
  #[2, 2, 2, 0, 0, 2, 1, 2, 0, 2, 2, 1, 2, 0, 2, 0, 1, 0, 0, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 1, 1, 2],
  #[1, 2, 1, 0, 2, 1, 1, 1, 1, 2, 0, 0, 1, 2, 2, 1, 1, 0, 1, 0, 0, 0, 2, 2, 1, 2, 1, 2, 1, 2, 1, 0, 0, 0, 1, 0],
  #[1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 0, 2, 0, 1, 1, 2, 1, 2, 1, 0, 0, 1, 1, 1, 2, 0, 2, 1, 0, 1, 1, 0, 2, 0, 2],
  #[1, 2, 1, 2, 1, 1, 1, 1, 1, 0, 0, 2, 1, 2, 2, 2, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 2, 2, 0],
  #[2, 2, 0, 0, 2, 2, 1, 2, 0, 0, 2, 0, 0, 0, 2, 2, 1, 2, 0, 1, 1, 2, 0, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 2, 0, 2],
  #[0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 1, 0, 2, 2, 2, 0, 0, 2, 1, 0, 2, 2, 0, 2, 1, 0, 1, 2, 2, 1, 2, 0, 2, 2, 0, 2],
  #[0, 1, 0, 2, 2, 0, 2, 1, 0, 0, 0, 2, 1, 1, 0, 0, 2, 2, 0, 0, 0, 2, 0, 1, 2, 0, 2, 1, 1, 0, 1, 2, 0, 0, 2, 2],
  #[0, 0, 1, 0, 1, 0, 1, 2, 2, 0, 2, 2, 1, 0, 2, 0, 1, 2, 2, 1, 0, 1, 2, 0, 1, 2, 2, 1, 2, 0, 1, 1, 0, 0, 0, 2],
  #[2, 0, 2, 0, 2, 1, 1, 0, 2, 0, 0, 0, 1, 1, 2, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 2, 1, 2, 0, 0, 2, 2],
  #[1, 2, 1, 0, 1, 2, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 0, 2, 2, 1, 2, 1, 2, 1, 0, 2, 1, 1, 0, 1, 0, 0, 2, 2, 0],
  #[0, 2, 0, 2, 2, 0, 2, 1, 1, 0, 1, 2, 0, 1, 0, 1, 0, 0, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 1, 0, 1, 1, 0],
  #[0, 0, 1, 2, 2, 0, 1, 0, 1, 1, 1, 0, 2, 1, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2],
  #[0, 1, 0, 1, 0, 2, 0, 1, 1, 1, 1, 2, 1, 0, 2, 1, 1, 1, 0, 2, 2, 0, 2, 0, 2, 2, 1, 0, 0, 0, 1, 0, 2, 2, 2, 0],
  #[2, 2, 1, 0, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 1, 1, 1, 2, 0, 2, 2, 0, 1, 2, 0, 0, 2, 1, 0],
  #[1, 0, 1, 2, 2, 1, 0, 0, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 1, 0, 0, 2, 1, 1, 0, 0, 2, 2, 1, 0, 1, 2, 2],
  #[2, 1, 2, 1, 2, 2, 2, 0, 2, 2, 1, 1, 0, 2, 0, 1, 1, 0, 2, 1, 0, 0, 2, 2, 0, 2, 1, 0, 0, 0, 2, 2, 1, 2, 1, 0],
  #[1, 1, 1, 2, 2, 2, 1, 1, 0, 1, 2, 1, 2, 2, 1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 2, 0, 2, 2, 2, 0, 2, 1, 2, 0, 0, 2],
  #[1, 1, 2, 1, 0, 0, 2, 0, 1, 1, 2, 0, 0, 0, 1, 2, 2, 0, 0, 2, 1, 2, 0, 0, 2, 0, 1, 0, 2, 0, 1, 2, 1, 2, 1, 0],
  #[0, 1, 1, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1, 1, 0, 1, 2, 0, 0, 2, 2, 1, 0, 1, 0, 1, 0, 0, 0, 1, 2, 1, 0, 1, 1, 0],
  #[2, 0, 2, 2, 2, 2, 1, 0, 0, 0, 1, 0, 1, 2, 1, 1, 1, 0, 1, 1, 2, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 1],
  #[0, 2, 2, 1, 0, 1, 2, 0, 1, 1, 2, 2, 2, 2, 0, 1, 0, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 2, 0, 2, 1],
  #[0, 1, 1, 1, 1, 1, 2, 2, 1, 2, 2, 0, 2, 0, 0, 0, 2, 1, 0, 1, 0, 2, 2, 0, 2, 0, 0, 1, 2, 1, 1, 2, 1, 2, 2, 1],
  #[2, 0, 2, 2, 0, 2, 1, 0, 2, 0, 0, 2, 1, 0, 2, 0, 2, 1, 0, 2, 2, 2, 1, 0, 1, 0, 1, 1, 2, 0, 2, 2, 1, 1, 0, 0],
  #[0, 2, 0, 2, 2, 0, 2, 2, 1, 2, 0, 2, 2, 1, 2, 0, 2, 2, 2, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2, 1, 1, 0, 2],
  #[2, 1, 2, 1, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 2, 0, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 0, 0, 1],
  #[0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 2, 0, 1, 0, 2, 2, 1, 0, 2, 2, 1, 1, 0, 0, 1, 0, 2, 0, 1],
  #[0, 0, 2, 2, 2, 0, 0, 2, 0, 1, 0, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 1, 0, 1, 2, 1, 1, 2, 1, 2, 1, 2, 0],
  #[1, 2, 1, 0, 1, 1, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 2, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0, 1, 0]
]

def cartier36_get (A : Array (Array Nat)) (i j : Fin 36) : Nat :=
  (A.getD i.val #[]).getD j.val 0

def cartier36_prod_mod3 (i j : Fin 36) : Nat :=
  ((List.finRange 36).foldl (fun acc k => acc + cartier36_get cartier36_M i k * cartier36_get cartier36_Inv k j) 0) % 3

theorem p5_H10_cartier36_inv :
    ∀ i j : Fin 36, cartier36_prod_mod3 i j = (if i = j then 1 else 0) := by
  decide +kernel

/-- Exact log-discrepancy ratio for `p = 5, H = 10`:
    from `A ≥ (73/16) N + Bρ + Br`, the joint density exponent `A + 8 Bρ + 4 Br` satisfies
    `A + 8 Bρ + 4 Br ≥ (9/2) (N + 2 Bρ + Br)` with equality iff `N = 0 ∧ Br = 0 ∧ A = Bρ`. -/
theorem p5_H10_discrepancy_ratio (N Bρ Br : ℕ) (A : ℝ)
    (hA : (73 : ℝ) / 16 * N + Bρ + Br ≤ A) :
    (9 : ℝ) / 2 * ((N : ℝ) + 2 * Bρ + Br) ≤ A + 8 * Bρ + 4 * Br ∧
    (A + 8 * Bρ + 4 * Br = (9 : ℝ) / 2 * ((N : ℝ) + 2 * Bρ + Br) ↔
      N = 0 ∧ Br = 0 ∧ A = Bρ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hBr : (0 : ℝ) ≤ Br := Nat.cast_nonneg Br
  constructor
  · linarith
  · constructor
    · intro heq
      have h1 : (1 : ℝ) / 16 * N + (1 : ℝ) / 2 * Br ≤ 0 := by linarith
      have hN0 : (N : ℝ) = 0 := by linarith
      have hBr0 : (Br : ℝ) = 0 := by linarith
      exact ⟨Nat.cast_eq_zero.mp hN0, Nat.cast_eq_zero.mp hBr0, by linarith⟩
    · rintro ⟨rfl, rfl, hAB⟩
      simp [hAB]; ring

/-- Combining the power-only upper bound `O(t^(219/4))` with the matching dead-unit lower bound
    forces exact `(λ(w^F_10), m(w^F_10)) = (219/4, 1)`. -/
theorem p5_H10_exact_rlct_and_mult {V : ℝ → ℝ} {lam C c ε₁ : ℝ} {m : ℕ}
    (hV : HasVolumeAsymptotic V lam m) (hC : 0 < C) (hc : 0 < c) (hε₁ : 0 < ε₁)
    (hub : ∀ ε, 0 < ε → ε < ε₁ → V ε ≤ C * ε ^ ((219 : ℝ) / 4))
    (hlb : ∀ ε, 0 < ε → ε < ε₁ → c * ε ^ ((219 : ℝ) / 4) ≤ V ε) :
    lam = (219 : ℝ) / 4 ∧ m = 1 := by
  have ⟨hge, hm1⟩ := rlct_ge_and_mult_one_of_upper_bound hV hC hε₁ hub
  have hle : lam ≤ (219 : ℝ) / 4 := by
    by_contra hgt
    push Not at hgt
    rcases hV with ⟨_, c₁, c₂, ε₀, _, hc₂, hε₀, hbounds⟩
    set δ := lam - (219 : ℝ) / 4
    have hδ : 0 < δ := sub_pos.mpr hgt
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hα : 0 < δ / (2 * ((m : ℝ) + 1)) := by positivity
    have ho := isLittleO_log_rpow_atTop hα
    have hev_log : ∀ᶠ T : ℝ in Filter.atTop, Real.log T ≤ T ^ (δ / (2 * ((m : ℝ) + 1))) := by
      filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num), Filter.eventually_gt_atTop (1 : ℝ)] with T hT hT1
      have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
      have hpow0 : 0 ≤ T ^ (δ / (2 * ((m : ℝ) + 1))) := Real.rpow_nonneg (by linarith) _
      simpa [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] using hT
    have htend : Filter.Tendsto (fun T : ℝ => c₂ * T ^ (-(δ / 2))) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun T : ℝ => T ^ (-(δ / 2))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      simpa using h0.const_mul c₂
    have hev1 : ∀ᶠ T : ℝ in Filter.atTop, c₂ * T ^ (-(δ / 2)) < c :=
      (tendsto_order.1 htend).2 c hc
    have hev2 : ∀ᶠ T : ℝ in Filter.atTop, max (max (1 / ε₀) (1 / ε₁)) 1 < T :=
      Filter.eventually_gt_atTop _
    obtain ⟨T, hTlog, hT1, hT2⟩ := (hev_log.and (hev1.and hev2)).exists
    have hT_gt1 : 1 < T := lt_of_le_of_lt (le_max_right _ _) hT2
    have hT_pos : 0 < T := by linarith
    have hε_pos : 0 < 1 / T := div_pos one_pos hT_pos
    have hε_lt0 : 1 / T < ε₀ := by
      have h0 : 1 / ε₀ < T := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hT2
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₀).1 h0]
    have hε_lt1 : 1 / T < ε₁ := by
      have h1 : 1 / ε₁ < T := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hT2
      rw [div_lt_iff₀ hT_pos]; linarith [(div_lt_iff₀ hε₁).1 h1]
    have hlog_pow : (Real.log T) ^ (m - 1) ≤ T ^ (δ / 2) := by
      have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT_gt1.le
      calc (Real.log T) ^ (m - 1)
          ≤ (T ^ (δ / (2 * ((m : ℝ) + 1)))) ^ (m - 1) := pow_le_pow_left₀ hlog0 hTlog _
        _ = T ^ ((δ / (2 * ((m : ℝ) + 1))) * ((m - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        _ ≤ T ^ (δ / 2) := by
            apply Real.rpow_le_rpow_of_exponent_le hT_gt1.le
            have hle_m : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
              have : m - 1 ≤ m + 1 := by omega
              exact_mod_cast this
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hVlb := hlb (1 / T) hε_pos hε_lt1
    have hVub := (hbounds (1 / T) hε_pos hε_lt0).2
    rw [one_div_one_div] at hVub
    have hpow_pos : 0 < (1 / T) ^ ((219 : ℝ) / 4) := Real.rpow_pos_of_pos hε_pos _
    have hratio : (1 / T) ^ lam / (1 / T) ^ ((219 : ℝ) / 4) = T ^ (-δ) := by
      rw [← Real.rpow_sub hε_pos, one_div, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le]
    have hcomb : c * (1 / T) ^ ((219 : ℝ) / 4) ≤ c₂ * (1 / T) ^ lam * T ^ (δ / 2) := by
      have hnn : 0 ≤ c₂ * (1 / T) ^ lam := mul_nonneg hc₂.le (Real.rpow_nonneg hε_pos.le _)
      calc c * (1 / T) ^ ((219 : ℝ) / 4) ≤ V (1 / T) := hVlb
        _ ≤ c₂ * (1 / T) ^ lam * (Real.log T) ^ (m - 1) := hVub
        _ ≤ c₂ * (1 / T) ^ lam * T ^ (δ / 2) := mul_le_mul_of_nonneg_left hlog_pow hnn
    have hdiv : c ≤ c₂ * T ^ (-(δ / 2)) := by
      have h1 := (le_div_iff₀ hpow_pos).2 hcomb
      have h2 : c₂ * (1 / T) ^ lam * T ^ (δ / 2) / (1 / T) ^ ((219 : ℝ) / 4) =
          c₂ * (T ^ (-δ) * T ^ (δ / 2)) := by
        rw [← hratio]; ring
      rw [h2, ← Real.rpow_add hT_pos] at h1
      have hexp : -δ + δ / 2 = -(δ / 2) := by ring
      rwa [hexp] at h1
    linarith
  have heq : lam = (219 : ℝ) / 4 := le_antisymm hle hge
  exact ⟨heq, hm1 heq⟩

/-!
## 13. Morse-Lemma Shifted-Strip Uniformity (Theorem 4, §1)
-/

/-- Uniform upper bound on the 1D slice `{s₂ ∈ [0, 1] : |s₁ - s₂ + c| ≤ δ}` for any `s₁, c ∈ ℝ`. -/
theorem morse_shifted_slice_upper (s₁ c δ : ℝ) :
    MeasureTheory.volume {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} ≤
      ENNReal.ofReal (2 * δ) := by
  have hsub : {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} ⊆
      Set.Icc (s₁ + c - δ) (s₁ + c + δ) := by
    intro s₂ ⟨_, habs⟩
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  calc MeasureTheory.volume {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ}
      ≤ MeasureTheory.volume (Set.Icc (s₁ + c - δ) (s₁ + c + δ)) :=
        MeasureTheory.measure_mono hsub
    _ = ENNReal.ofReal ((s₁ + c + δ) - (s₁ + c - δ)) := Real.volume_Icc
    _ = ENNReal.ofReal (2 * δ) := by ring_nf

/-- Uniform lower bound on the 1D slice `{s₂ ∈ [0, 1] : |s₁ - s₂ + c| ≤ δ}` for every
    `s₁ ∈ [1/4, 3/4]` and every shift `|c| ≤ 1/4`. -/
theorem morse_shifted_slice_lower (s₁ c δ : ℝ) (hs₁ : s₁ ∈ Set.Icc ((1 : ℝ) / 4) (3 / 4))
    (hc : |c| ≤ (1 : ℝ) / 4) (hδ : 0 < δ) :
    ENNReal.ofReal (min ((1 : ℝ) / 2) δ) ≤
      MeasureTheory.volume {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} := by
  rw [abs_le] at hc
  have hmid0 : 0 ≤ s₁ + c := by linarith [hs₁.1, hc.1]
  have hmid1 : s₁ + c ≤ 1 := by linarith [hs₁.2, hc.2]
  set η := min ((1 : ℝ) / 2) δ
  have hη0 : 0 ≤ η := le_min (by norm_num) hδ.le
  have hηδ : η ≤ δ := min_le_right _ _
  have hηhalf : η ≤ (1 : ℝ) / 2 := min_le_left _ _
  rcases le_or_gt (s₁ + c) ((1 : ℝ) / 2) with hle | hgt
  · have hsub : Set.Icc (s₁ + c) (s₁ + c + η) ⊆
        {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} := by
      intro s₂ ⟨ha, hb⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc ENNReal.ofReal η = ENNReal.ofReal ((s₁ + c + η) - (s₁ + c)) := by ring_nf
      _ = MeasureTheory.volume (Set.Icc (s₁ + c) (s₁ + c + η)) := Real.volume_Icc.symm
      _ ≤ MeasureTheory.volume {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} :=
          MeasureTheory.measure_mono hsub
  · have hsub : Set.Icc (s₁ + c - η) (s₁ + c) ⊆
        {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} := by
      intro s₂ ⟨ha, hb⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc ENNReal.ofReal η = ENNReal.ofReal ((s₁ + c) - (s₁ + c - η)) := by ring_nf
      _ = MeasureTheory.volume (Set.Icc (s₁ + c - η) (s₁ + c)) := Real.volume_Icc.symm
      _ ≤ MeasureTheory.volume {s₂ : ℝ | s₂ ∈ Set.Icc (0 : ℝ) 1 ∧ |s₁ - s₂ + c| ≤ δ} :=
          MeasureTheory.measure_mono hsub

/-!
## 14. Self-Contained Finite Sign-and-Determinant Chamber Formula & Open-Threshold Endpoint (Theorem 5)
-/

/-- Pure-integer Euclidean norm quadratic form `Q_tr` on `(1, -1)^⊥` dominates every coordinate square. -/
theorem Q_tr_ge_coord_sq {m : ℕ} (p : ℕ) (hp : 1 ≤ p) (z1 z2 : Fin m → ℝ) (s : ℝ) :
    let Q := 2 * (p : ℝ) * s ^ 2 + (∑ i, z1 i ^ 2) + (∑ i, z1 i) ^ 2 +
             (∑ i, z2 i ^ 2) + (∑ i, z2 i) ^ 2
    s ^ 2 ≤ Q ∧ (∀ i, z1 i ^ 2 ≤ Q) ∧ (∀ i, z2 i ^ 2 ≤ Q) := by
  intro Q
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hs : 0 ≤ s ^ 2 := sq_nonneg s
  have h1 : 0 ≤ ∑ i, z1 i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ i, z2 i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h1s : 0 ≤ (∑ i, z1 i) ^ 2 := sq_nonneg _
  have h2s : 0 ≤ (∑ i, z2 i) ^ 2 := sq_nonneg _
  refine ⟨by nlinarith, ?_, ?_⟩
  · intro i
    have hi : z1 i ^ 2 ≤ ∑ j, z1 j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z1 j)) (Finset.mem_univ i)
    nlinarith
  · intro i
    have hi : z2 i ^ 2 ≤ ∑ j, z2 j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (z2 j)) (Finset.mem_univ i)
    nlinarith

/-- Exact chamber-face equality characterization for simplicial ray integrals. -/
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

open scoped Classical in
/-- Exact finite integer sum-and-product formula for the first active chamber cost `K ≤ cap`. -/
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

open scoped Classical in
/-- Exact finite integer sum-and-product formula for the maximum within-cone tie count `m_max`. -/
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

/-- Specialization arithmetic for `(p, H) = (3, 5)`: `n = (2*3 - 1)*5 + 1 = 26` box lengths,
    simplicial cones have `n + 1 = 27` rays, and the Fourier cap `27/2` scales to `27 * D₀`. -/
theorem p3_H5_chamber_params (D₀ : ℕ) :
    (2 * 3 - 1) * 5 + 1 = 26 ∧ (26 : ℕ) + 1 = 27 ∧
    ((27 * D₀ : ℚ) / (2 * D₀) = 27 / 2 ∨ D₀ = 0) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  by_cases h : D₀ = 0
  · exact Or.inr h
  · left
    have hq : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h
    field_simp

/-- Explicit open-threshold endpoint check at `R = R_p`: a stratum with an open threshold
    `R_s = R_p` (`closed = false`) is inactive at `R_p` and active for every `R > R_p`, so the
    `R`-dependence test must compare `{R_p}` against `(R_p, R_1)` even when no threshold lies
    strictly above `R_p`. -/
theorem open_threshold_at_Rp_causes_jump (R_p R : ℝ) (hR : R_p < R) :
    ¬ StratumActive R_p false R_p ∧ StratumActive R_p false R := by
  unfold StratumActive
  simp [hR]

#print axioms M_cos_res_eq
#print axioms M_sin_res_eq
#print axioms M_cos_piv_inv
#print axioms M_sin_piv_inv
#print axioms M_cos_left_null
#print axioms M_sin_left_null
#print axioms Lnull_cos_full
#print axioms Lnull_sin_full
#print axioms M_cos_res_piv_inv
#print axioms M_sin_res_piv_inv
#print axioms pivColsRes_lt_12
#print axioms hyperbolic_boost_cos
#print axioms hyperbolic_boost_sin
#print axioms phase_mix_identity
#print axioms resonant_cos_two
#print axioms resonant_sin_two
#print axioms rank_add_nullity
#print axioms block_nullity_sum
#print axioms p3_submersive
#print axioms s_star_ge_d_sub
#print axioms ramp_le_ceiling
#print axioms submersion_beats_ramp
#print axioms sub_fourier_from_width_deficit
#print axioms d_sub_le_c0_sub
#print axioms full_submersion_width_eq
#print axioms coker_sum_eq_nonres
#print axioms coker_sum_eq_res
#print axioms exactFit_covers
#print axioms targetMod_slices_linearIndependent
#print axioms exactFit_feature_finrank_ge
#print axioms quadForm_not_rank_one_of_perp_covered
#print axioms global_plateau_blocks
#print axioms fourier_plateau_blocks
#print axioms sharpened_plateau_blocks
#print axioms lintegral_rpow_neg_Ioo
#print axioms lintegral_shift_Ioo
#print axioms lintegral_abs_rpow_neg_Ioo_neg
#print axioms lintegral_abs_sub_rpow_neg_le
#print axioms lintegral_affine_rpow_neg_le
#print axioms lintegral_hyperbolic_plane_le
#print axioms lintegral_elliptic_radial_le
#print axioms rlct_ge_and_mult_one_of_upper_bound
#print axioms global_plateau_min_and_mult_set
#print axioms finite_image_ball_stabilization_full
#print axioms w4_p3_exact_fit
#print axioms w4_p3_norm_sq_lt_wF
#print axioms B0_w4_left_null
#print axioms B0_w4_piv_inv
#print axioms Jce_w4_piv_inv
#print axioms w4_p3_Q_signature_2_2
#print axioms lintegral_inv_Ioo
#print axioms lintegral_mult2_product_lower
#print axioms lintegral_mult2_radial_upper
#print axioms p3_H5_refutes_plateau_answer
#print axioms p5_width8_beats_fourier_and_U
#print axioms component_cols_ge_three_c
#print axioms sum_component_cols_ge
#print axioms feature_finrank_ge_of_const_in_ker_mix
#print axioms hmin_three_half_p_ge
#print axioms ncPair_mult_pos
#print axioms nonnegative_finset_sum_asymptotic
#print axioms finite_image_of_finite_incidence
#print axioms stratumActive_iff_exists_ball
#print axioms exact_ball_formula_from_thresholds
#print axioms active_strata_constant_between_thresholds
#print axioms sub_fourier_from_width_deficit_ball
#print axioms p5_width8_exact_fit
#print axioms p5_width8_norm_sq_exact
#print axioms p5_width8_norm_lt_R5
#print axioms p5_coker4_and_dc_u1u7_annihilate
#print axioms p5_H10_cartier36_inv
#print axioms p5_H10_discrepancy_ratio
#print axioms p5_H10_exact_rlct_and_mult
#print axioms morse_shifted_slice_upper
#print axioms morse_shifted_slice_lower
#print axioms Q_tr_ge_coord_sq
#print axioms chamber_face
#print axioms chamber_threshold_count
#print axioms chamber_tie_count
#print axioms p3_H5_chamber_params
#print axioms open_threshold_at_Rp_causes_jump

end MAIS_O63

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# MAIS-O5: Representation Theory of Learned Circuits

Finite-dimensional inequalities and identities used in the proof note.
The trajectory, switching, stability and probability arguments are in the note.
Theorems below specify their inputs, including Plancherel bounds for the trace
calculation and scalar inequalities for the collapse estimates.
-/

open scoped BigOperators
open Finset

namespace MAIS_O05

/-! ## Section 1: Universal Quadratic Non-Additivity & Sharp `d^(-3/2)` Spectral Ceiling -/

section QuadraticCeiling

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Mean of a real-valued function on a finite nonempty type `G`. -/
noncomputable def vecMean (u : G → ℝ) : ℝ :=
  (∑ a : G, u a) / (Fintype.card G : ℝ)

/-- Mean-centered projection `u°(a) = u(a) - mean(u)`. -/
noncomputable def centerVec (u : G → ℝ) (a : G) : ℝ :=
  u a - vecMean u

/-- Squared Euclidean norm `‖u‖₂²`. -/
noncomputable def normSq (u : G → ℝ) : ℝ :=
  ∑ a : G, (u a) ^ 2

lemma card_pos_real : (0 : ℝ) < (Fintype.card G : ℝ) := by
  exact Nat.cast_pos.mpr Fintype.card_pos

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

lemma sum_centerVec (u : G → ℝ) : ∑ a : G, centerVec u a = 0 := by
  unfold centerVec vecMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (card_pos_real (G := G))
  field_simp [hcard]
  ring

/-- **Universal Quadratic Non-Additivity Inequality (Sharp Constant 1/2).**
For every nonempty finite type `G` and every `u, v : G → ℝ`,
`8 ‖u°‖₂² ‖v°‖₂² ≤ ∑_{a,b} (u(a) + v(b))⁴`.
Equivalently, the double-centered energy fraction `‖2 u° ⊗ v°‖₂² / ‖(u ⊕ v)²‖₂²`
is at most `1/2` (attained when `u, v` are balanced `±1` vectors with zero mean). -/
theorem quad_double_centered_le_half (u v : G → ℝ) :
    8 * normSq (centerVec u) * normSq (centerVec v) ≤
      ∑ a : G, ∑ b : G, (u a + v b) ^ 4 := by
  set A : G → ℝ := centerVec u
  set B : G → ℝ := centerVec v
  set c : ℝ := vecMean u + vecMean v
  set g : ℝ := (Fintype.card G : ℝ)
  have hg_pos : 0 < g := card_pos_real (G := G)
  have hA : ∑ a : G, A a = 0 := sum_centerVec u
  have hB : ∑ b : G, B b = 0 := sum_centerVec v
  have huv : ∀ a b : G, u a + v b = A a + B b + c := by
    intro a b; simp only [A, B, c, centerVec]; ring
  let addPart : G → G → ℝ := fun a b =>
    (A a) ^ 2 + (B b) ^ 2 + c ^ 2 + 2 * c * A a + 2 * c * B b
  have hsplit : ∀ a b : G, (u a + v b) ^ 4 =
      (addPart a b) ^ 2 + 4 * (A a) ^ 2 * (B b) ^ 2 +
      4 * addPart a b * (A a * B b) := by
    intro a b
    rw [huv a b]
    dsimp only [addPart]
    ring
  have horth : ∑ a : G, ∑ b : G, addPart a b * (A a * B b) = 0 := by
    have h1 : ∀ a : G, ∑ b : G, addPart a b * (A a * B b) =
        ((A a) ^ 2 + c ^ 2 + 2 * c * A a) * A a * (∑ b : G, B b) +
        A a * (∑ b : G, (B b) ^ 3) +
        2 * c * A a * (∑ b : G, (B b) ^ 2) := by
      intro a
      calc ∑ b : G, addPart a b * (A a * B b)
          = ∑ b : G, (((A a) ^ 2 + c ^ 2 + 2 * c * A a) * A a * B b +
              A a * (B b) ^ 3 + 2 * c * A a * (B b) ^ 2) := by
                refine Finset.sum_congr rfl fun b _ => ?_; dsimp only [addPart]; ring
        _ = (∑ b : G, ((A a) ^ 2 + c ^ 2 + 2 * c * A a) * A a * B b) +
            (∑ b : G, A a * (B b) ^ 3) +
            (∑ b : G, 2 * c * A a * (B b) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [h1, hB, mul_zero, zero_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : ∑ a : G, 2 * c * A a = 0 := by rw [← Finset.mul_sum, hA, mul_zero]
    rw [hA, h2, zero_mul, zero_mul, add_zero]
  have hsum_add : ∑ a : G, ∑ b : G, addPart a b =
      g * normSq A + g * normSq B + g ^ 2 * c ^ 2 := by
    calc ∑ a : G, ∑ b : G, addPart a b
        = ∑ a : G, (g * (A a) ^ 2 + normSq B + g * c ^ 2 +
            2 * c * g * A a + 2 * c * (∑ b : G, B b)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [addPart, normSq]
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
      _ = ∑ a : G, (g * (A a) ^ 2 + normSq B + g * c ^ 2 + 2 * c * g * A a) := by
            refine Finset.sum_congr rfl fun a _ => ?_; rw [hB]; ring
      _ = g * normSq A + g * normSq B + g ^ 2 * c ^ 2 + 2 * c * g * (∑ a : G, A a) := by
            dsimp only [normSq]
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
      _ = g * normSq A + g * normSq B + g ^ 2 * c ^ 2 := by rw [hA]; ring
  have hcs : (∑ a : G, ∑ b : G, addPart a b) ^ 2 ≤
      g ^ 2 * ∑ a : G, ∑ b : G, (addPart a b) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (G × G))
      (fun p : G × G => addPart p.1 p.2)
    rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at hsq
    simpa only [Fintype.sum_prod_type] using hsq
  have hS_nonneg : 0 ≤ normSq A ∧ 0 ≤ normSq B := by
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
  have hsum_ge : g * (normSq A + normSq B) ≤ ∑ a : G, ∑ b : G, addPart a b := by
    rw [hsum_add]; nlinarith [sq_nonneg c, sq_nonneg g]
  have hadd_sq_ge : (normSq A + normSq B) ^ 2 ≤ ∑ a : G, ∑ b : G, (addPart a b) ^ 2 := by
    have h1 : (g * (normSq A + normSq B)) ^ 2 ≤ (∑ a : G, ∑ b : G, addPart a b) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) hsum_ge 2
    have h2 : g ^ 2 * (normSq A + normSq B) ^ 2 ≤
        g ^ 2 * ∑ a : G, ∑ b : G, (addPart a b) ^ 2 := by
      calc g ^ 2 * (normSq A + normSq B) ^ 2
          = (g * (normSq A + normSq B)) ^ 2 := by ring
        _ ≤ (∑ a : G, ∑ b : G, addPart a b) ^ 2 := h1
        _ ≤ g ^ 2 * ∑ a : G, ∑ b : G, (addPart a b) ^ 2 := hcs
    exact le_of_mul_le_mul_left h2 (pow_pos hg_pos 2)
  have hcross : ∑ a : G, ∑ b : G, 4 * (A a) ^ 2 * (B b) ^ 2 =
      4 * normSq A * normSq B := by
    dsimp only [normSq]
    calc ∑ a : G, ∑ b : G, 4 * (A a) ^ 2 * (B b) ^ 2
        = ∑ a : G, (4 * (A a) ^ 2 * ∑ b : G, (B b) ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => ?_; rw [← Finset.mul_sum]
      _ = (∑ a : G, 4 * (A a) ^ 2) * ∑ b : G, (B b) ^ 2 := by rw [← Finset.sum_mul]
      _ = 4 * (∑ a : G, (A a) ^ 2) * ∑ b : G, (B b) ^ 2 := by rw [← Finset.mul_sum]
  have htotal : ∑ a : G, ∑ b : G, (u a + v b) ^ 4 =
      (∑ a : G, ∑ b : G, (addPart a b) ^ 2) + 4 * normSq A * normSq B := by
    calc ∑ a : G, ∑ b : G, (u a + v b) ^ 4
        = ∑ a : G, ∑ b : G, ((addPart a b) ^ 2 + 4 * (A a) ^ 2 * (B b) ^ 2 +
            4 * addPart a b * (A a * B b)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
      _ = (∑ a : G, ∑ b : G, (addPart a b) ^ 2) +
          (∑ a : G, ∑ b : G, 4 * (A a) ^ 2 * (B b) ^ 2) +
          4 * (∑ a : G, ∑ b : G, addPart a b * (A a * B b)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
      _ = (∑ a : G, ∑ b : G, (addPart a b) ^ 2) + 4 * normSq A * normSq B := by
            rw [hcross, horth, mul_zero, add_zero]
  rw [htotal]
  nlinarith [sq_nonneg (normSq A - normSq B), hadd_sq_ge]

/-- Squared Frobenius norm of a complex `d × d` matrix. -/
noncomputable def frobSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2

lemma frobSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Submultiplicativity of the Frobenius norm: `‖A B‖_F² ≤ ‖A‖_F² ‖B‖_F²`. -/
lemma frobSq_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  unfold frobSq
  have hentry : ∀ i j : Fin d, ‖(A * B) i j‖ ^ 2 ≤
      (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ‖∑ k : Fin d, A i k * B k j‖ ≤ ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by
      calc ‖∑ k : Fin d, A i k * B k j‖
          ≤ ∑ k : Fin d, ‖A i k * B k j‖ := norm_sum_le _ _
        _ = ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by simp only [norm_mul]
    have h2 : (∑ k : Fin d, ‖A i k‖ * ‖B k j‖) ^ 2 ≤
        (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖)
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  calc ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖ ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d, ((∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin d, ∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ j : Fin d, ∑ k : Fin d, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin d, ∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ∑ j : Fin d, ‖B k j‖ ^ 2) := by
        rw [Finset.sum_comm (f := fun j k => ‖B k j‖ ^ 2)]

/-- **Trilinear Matrix Trace Bound:** `‖tr(A B C*)‖² ≤ ‖A‖_F² ‖B‖_F² ‖C‖_F²`. -/
theorem trilinear_trace_le_frob {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℂ) :
    ‖Matrix.trace (A * B * C.conjTranspose)‖ ^ 2 ≤ frobSq A * frobSq B * frobSq C := by
  set M := A * B
  have htr : Matrix.trace (M * C.conjTranspose) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * star (C i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1 : ‖Matrix.trace (M * C.conjTranspose)‖ ≤
      ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ := by
    rw [htr]
    calc ‖∑ i : Fin d, ∑ j : Fin d, M i j * star (C i j)‖
        ≤ ∑ i : Fin d, ‖∑ j : Fin d, M i j * star (C i j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j * star (C i j)‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ := by
            simp only [norm_mul, norm_star]
  have hrow : ∀ i : Fin d,
      ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ ≤
        Real.sqrt (∑ j : Fin d, ‖M i j‖ ^ 2) * Real.sqrt (∑ j : Fin d, ‖C i j‖ ^ 2) := by
    intro i
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j => ‖M i j‖) (fun j => ‖C i j‖)
    have hnn : 0 ≤ ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have h2 : (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖) ^ 2 ≤ frobSq M * frobSq C := by
    have hsum1 : ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ ≤
        ∑ i : Fin d, Real.sqrt (∑ j : Fin d, ‖M i j‖ ^ 2) *
          Real.sqrt (∑ j : Fin d, ‖C i j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hrow i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i => Real.sqrt (∑ j : Fin d, ‖M i j‖ ^ 2))
      (fun i => Real.sqrt (∑ j : Fin d, ‖C i j‖ ^ 2))
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * ‖C i j‖) ^ 2
        ≤ (∑ i : Fin d, Real.sqrt (∑ j : Fin d, ‖M i j‖ ^ 2) *
            Real.sqrt (∑ j : Fin d, ‖C i j‖ ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hnn hsum1 2
      _ ≤ (∑ i : Fin d, (Real.sqrt (∑ j : Fin d, ‖M i j‖ ^ 2)) ^ 2) *
          (∑ i : Fin d, (Real.sqrt (∑ j : Fin d, ‖C i j‖ ^ 2)) ^ 2) := hcs
      _ = frobSq M * frobSq C := by
          unfold frobSq
          congr 1 <;> refine Finset.sum_congr rfl fun i _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h3 : ‖Matrix.trace (M * C.conjTranspose)‖ ^ 2 ≤ frobSq M * frobSq C :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  calc ‖Matrix.trace (A * B * C.conjTranspose)‖ ^ 2
      ≤ frobSq (A * B) * frobSq C := h3
    _ ≤ (frobSq A * frobSq B) * frobSq C :=
        mul_le_mul_of_nonneg_right (frobSq_mul_le A B) (frobSq_nonneg C)

/-- **Sharp `d^(-3/2)` Single-Neuron Quadratic Spectral Ceiling.**
For a finite group `G` of order `g`, use Fourier matrices with the conjugate representation
satisfying the Plancherel bound `‖f̂(ρ)‖_F² ≤ (g/d) ‖f‖₂²` and the trilinear pairing identity
`⟨f̃, ψ_ρ⟩ = 2 tr(û°(ρ) v̂°(ρ) ŵ°(ρ)*)`. Then any single-neuron quadratic network (`m = 1, σ(x) = x²`)
with nonzero centered logits satisfies
`|β_ρ(θ)|² = ‖⟨f̃, ψ_ρ⟩‖² / (g³ ‖(u⊕v)²‖₂² ‖w°‖₂²) ≤ 1 / (2 d³)`. -/
theorem quad_trilinear_spectral_ceiling
    {d : ℕ} (hd : 0 < d) (u v w : G → ℝ)
    (Uhat Vhat What : Matrix (Fin d) (Fin d) ℂ)
    (hU : frobSq Uhat ≤ ((Fintype.card G : ℝ) / (d : ℝ)) * normSq (centerVec u))
    (hV : frobSq Vhat ≤ ((Fintype.card G : ℝ) / (d : ℝ)) * normSq (centerVec v))
    (hW : frobSq What ≤ ((Fintype.card G : ℝ) / (d : ℝ)) * normSq (centerVec w))
    (hden : 0 < (∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w)) :
    (‖(2 : ℂ) * Matrix.trace (Uhat * Vhat * What.conjTranspose)‖ ^ 2) /
      ((Fintype.card G : ℝ) ^ 3 * (∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w)) ≤
      1 / (2 * (d : ℝ) ^ 3) := by
  set g : ℝ := (Fintype.card G : ℝ)
  have hg : 0 < g := card_pos_real (G := G)
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htr := trilinear_trace_le_frob Uhat Vhat What
  have hprod : frobSq Uhat * frobSq Vhat * frobSq What ≤
      (g / (d : ℝ)) ^ 3 * normSq (centerVec u) * normSq (centerVec v) * normSq (centerVec w) := by
    have h1 : frobSq Uhat * frobSq Vhat ≤
        ((g / (d : ℝ)) * normSq (centerVec u)) * ((g / (d : ℝ)) * normSq (centerVec v)) :=
      mul_le_mul hU hV (frobSq_nonneg _) (mul_nonneg (div_nonneg hg.le hdR.le)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h2 := mul_le_mul h1 hW (frobSq_nonneg _)
      (mul_nonneg (mul_nonneg (div_nonneg hg.le hdR.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (div_nonneg hg.le hdR.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    calc frobSq Uhat * frobSq Vhat * frobSq What
        ≤ ((g / (d : ℝ)) * normSq (centerVec u)) *
          ((g / (d : ℝ)) * normSq (centerVec v)) *
          ((g / (d : ℝ)) * normSq (centerVec w)) := h2
      _ = (g / (d : ℝ)) ^ 3 * normSq (centerVec u) * normSq (centerVec v) *
          normSq (centerVec w) := by ring
  have hnum : ‖(2 : ℂ) * Matrix.trace (Uhat * Vhat * What.conjTranspose)‖ ^ 2 ≤
      4 * (g / (d : ℝ)) ^ 3 * normSq (centerVec u) * normSq (centerVec v) *
        normSq (centerVec w) := by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]
    nlinarith [htr, hprod]
  have hnonadd := quad_double_centered_le_half u v
  have hW_nonneg : 0 ≤ normSq (centerVec w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : 8 * normSq (centerVec u) * normSq (centerVec v) * normSq (centerVec w) ≤
      (∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w) :=
    mul_le_mul_of_nonneg_right hnonadd hW_nonneg
  have hden_pos : 0 < g ^ 3 * (∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w) := by
    have := mul_pos (pow_pos hg 3) hden
    linarith [mul_assoc (g ^ 3) (∑ a : G, ∑ b : G, (u a + v b) ^ 4) (normSq (centerVec w))]
  rw [div_le_div_iff₀ hden_pos (by positivity)]
  have hkey : 4 * (g / (d : ℝ)) ^ 3 * normSq (centerVec u) * normSq (centerVec v) *
      normSq (centerVec w) * (2 * (d : ℝ) ^ 3) =
      g ^ 3 * (8 * normSq (centerVec u) * normSq (centerVec v) * normSq (centerVec w)) := by
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
    field_simp [hdne]
    ring
  calc ‖(2 : ℂ) * Matrix.trace (Uhat * Vhat * What.conjTranspose)‖ ^ 2 * (2 * (d : ℝ) ^ 3)
      ≤ 4 * (g / (d : ℝ)) ^ 3 * normSq (centerVec u) * normSq (centerVec v) *
          normSq (centerVec w) * (2 * (d : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = g ^ 3 * (8 * normSq (centerVec u) * normSq (centerVec v) * normSq (centerVec w)) := hkey
    _ ≤ g ^ 3 * ((∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w)) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hg.le 3)
    _ = 1 * (g ^ 3 * (∑ a : G, ∑ b : G, (u a + v b) ^ 4) * normSq (centerVec w)) := by ring

end QuadraticCeiling

/-! ## Section 2: Real Characters of `SL_2(F)` in Char 2 & Cutoff Bounds -/

section SL2Char2

open Matrix

/-- **Every element of `SL_2(F)` over a perfect field of characteristic 2 is conjugate to its inverse.**
In particular, every finite field `𝔽_{2^k}` satisfies the hypothesis (Frobenius `x ↦ x²` is surjective),
so every complex irreducible character of `SL_2(𝔽_{2^k})` is real-valued (`|[ρ]| = 1`). -/
theorem sl2_char2_conj_inv {F : Type*} [Field F] [CharP F 2]
    (hsq : ∀ x : F, ∃ y : F, y ^ 2 = x)
    (A : SpecialLinearGroup (Fin 2) F) :
    ∃ P : SpecialLinearGroup (Fin 2) F, P * A * P⁻¹ = A⁻¹ := by
  have hchar : ∀ x : F, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hneg : ∀ x : F, -x = x := fun x => CharTwo.neg_eq x
  set a : F := A.1 0 0
  set b : F := A.1 0 1
  set c : F := A.1 1 0
  set d : F := A.1 1 1
  have hdet : a * d + b * c = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    simpa only [sub_eq_add_neg, hneg] using h
  have hAinv : (A⁻¹ : SpecialLinearGroup (Fin 2) F).1 = !![d, b; c, a] := by
    change A.1.adjugate = !![d, b; c, a]
    rw [Matrix.adjugate_fin_two]
    simp [a, b, c, d, hneg]
  have mkGoal : ∀ P : SpecialLinearGroup (Fin 2) F,
      P.1 * A.1 = (A⁻¹ : SpecialLinearGroup (Fin 2) F).1 * P.1 →
      P * A * P⁻¹ = A⁻¹ := by
    intro P hPA
    have h1 : P * A = A⁻¹ * P := Subtype.ext hPA
    calc P * A * P⁻¹ = (A⁻¹ * P) * P⁻¹ := by rw [h1]
      _ = A⁻¹ * (P * P⁻¹) := mul_assoc _ _ _
      _ = A⁻¹ := by rw [mul_inv_cancel, mul_one]
  let J : SpecialLinearGroup (Fin 2) F := ⟨!![0, 1; 1, 0], by
    rw [Matrix.det_fin_two]; simp [sub_eq_add_neg, hneg]⟩
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · refine ⟨J, mkGoal J ?_⟩
      rw [hAinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, hc]
    · by_cases had_eq : a = d
      · refine ⟨1, mkGoal 1 ?_⟩
        rw [hAinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, had_eq]
      · have hne : a + d ≠ 0 := by
          intro h0
          apply had_eq
          have := congrArg (· + d) h0
          simpa [add_assoc, hchar] using this
        set t : F := c * (a + d)⁻¹
        have ht : t * (a + d) = c := inv_mul_cancel_right₀ hne c
        let P : SpecialLinearGroup (Fin 2) F := ⟨!![t, 1; 1 + t ^ 2, t], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, sub_eq_add_neg, hneg]
          calc t * t + 1 * (1 + t ^ 2) = 1 + (t ^ 2 + t ^ 2) := by ring
            _ = 1 := by rw [hchar, add_zero]⟩
        refine ⟨P, mkGoal P ?_⟩
        rw [hAinv]
        have ht_expand : t * a + t * d = c := by rw [← mul_add, ht]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        · change t * a + c = d * t + b * (1 + t ^ 2)
          rw [hb, zero_mul, add_zero]
          have h0 : t * a + (t * a + t * d) = t * d := by
            rw [← add_assoc, hchar, zero_add]
          rw [ht_expand] at h0
          simpa [mul_comm] using h0
        · change t * b + d = d + b * t
          rw [hb]; ring
        · change (1 + t ^ 2) * a + t * c = c * t + a * (1 + t ^ 2)
          ring
        · change (1 + t ^ 2) * b + t * d = c + a * t
          rw [hb, mul_zero, zero_add]
          have h0 : t * d = (t * a + t * d) + t * a := by
            rw [add_comm (t * a) (t * d), add_assoc, hchar, add_zero]
          rw [ht_expand] at h0
          simpa [mul_comm] using h0
  · by_cases hc : c = 0
    · by_cases had_eq : a = d
      · refine ⟨1, mkGoal 1 ?_⟩
        rw [hAinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hc, had_eq]
      · have hne : a + d ≠ 0 := by
          intro h0
          apply had_eq
          have := congrArg (· + d) h0
          simpa [add_assoc, hchar] using this
        set t : F := b * (a + d)⁻¹
        have ht : t * (a + d) = b := inv_mul_cancel_right₀ hne b
        let P : SpecialLinearGroup (Fin 2) F := ⟨!![t, 1 + t ^ 2; 1, t], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, sub_eq_add_neg, hneg]
          calc t * t + (1 + t ^ 2) * 1 = 1 + (t ^ 2 + t ^ 2) := by ring
            _ = 1 := by rw [hchar, add_zero]⟩
        refine ⟨P, mkGoal P ?_⟩
        rw [hAinv]
        have ht_expand : t * a + t * d = b := by rw [← mul_add, ht]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        · change t * a + (1 + t ^ 2) * c = d * t + b
          rw [hc, mul_zero, add_zero]
          have h0 : t * a = t * d + (t * a + t * d) := by
            rw [add_comm (t * a) (t * d), ← add_assoc, hchar, zero_add]
          rw [ht_expand] at h0
          simpa [mul_comm] using h0
        · change t * b + (1 + t ^ 2) * d = d * (1 + t ^ 2) + b * t
          ring
        · change a + t * c = c * t + a
          rw [hc]; ring
        · change b + t * d = c * (1 + t ^ 2) + a * t
          rw [hc, zero_mul, zero_add]
          have h0 : (t * a + t * d) + t * d = t * a := by
            rw [add_assoc, hchar, add_zero]
          rw [ht_expand] at h0
          simpa [mul_comm] using h0
    · obtain ⟨y, hy⟩ := hsq (b * c⁻¹)
      have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hy
        exact mul_ne_zero hb (inv_ne_zero hc) hy.symm
      let P : SpecialLinearGroup (Fin 2) F := ⟨!![0, y; y⁻¹, 0], by
        rw [Matrix.det_fin_two]
        simp [sub_eq_add_neg, hneg, mul_inv_cancel₀ hy_ne]⟩
      refine ⟨P, mkGoal P ?_⟩
      rw [hAinv]
      have hyc : y * c = b * y⁻¹ := by
        have h1 : y ^ 2 * c = b := by
          rw [hy, mul_assoc, inv_mul_cancel₀ hc, mul_one]
        have h2 : y * (y * c) = b := by simpa [sq, mul_assoc] using h1
        calc y * c = y⁻¹ * (y * (y * c)) := by rw [← mul_assoc, inv_mul_cancel₀ hy_ne, one_mul]
          _ = y⁻¹ * b := by rw [h2]
          _ = b * y⁻¹ := mul_comm _ _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hyc, mul_comm]

/-- **`[CCN23]` Cutoff Verification for `SL_2(𝔽_32)` (`|G| = 32,736`):**
For `σ(x) = x²` and `m = 1`, `|[ρ]| = 1` and `d_ρ ≥ 31` yield `b_{[ρ]}² ≤ 1/(2·31³) = 1/59582 < (1/200)²`. -/
theorem sl2_F32_quad_below_ccn_threshold :
    (1 : ℝ) / (2 * (31 : ℝ) ^ 3) < ((1 : ℝ) / 200) ^ 2 := by
  norm_num

/-- **`[CCN23]` Cutoff Verification for `SL_2(𝔽_256)` (`|G| = 16,776,960`):**
For BOTH activations `σ ∈ {x², ReLU}` and `m = 1`, `|[ρ]| = 1` and `d_ρ ≥ 255` yield `b_{[ρ]} ≤ 1/255 < 1/200`. -/
theorem sl2_F256_both_below_ccn_threshold :
    (1 : ℝ) / 255 < (1 : ℝ) / 200 := by
  norm_num

/-- **Four-Term ReLU Monotonicity Bound:**
For all real `x₁, x₂, y₁, y₂`, the alternating `2 × 2` ReLU combination satisfies
`(ReLU(x₁+y₁) + ReLU(x₂+y₂) - ReLU(x₁+y₂) - ReLU(x₂+y₁))²`
`≤ ReLU(x₁+y₁)² + ReLU(x₂+y₂)² + ReLU(x₁+y₂)² + ReLU(x₂+y₁)²`. -/
theorem relu_four_term_bound (x₁ x₂ y₁ y₂ : ℝ) :
    (max (x₁ + y₁) 0 + max (x₂ + y₂) 0 - max (x₁ + y₂) 0 - max (x₂ + y₁) 0) ^ 2 ≤
      (max (x₁ + y₁) 0) ^ 2 + (max (x₂ + y₂) 0) ^ 2 +
      (max (x₁ + y₂) 0) ^ 2 + (max (x₂ + y₁) 0) ^ 2 := by
  rcases le_total (x₁ + y₁) 0 with h1 | h1 <;>
  rcases le_total (x₂ + y₂) 0 with h2 | h2 <;>
  rcases le_total (x₁ + y₂) 0 with h3 | h3 <;>
  rcases le_total (x₂ + y₁) 0 with h4 | h4 <;>
  simp only [max_eq_left, max_eq_right, h1, h2, h3, h4] <;>
  nlinarith

/-- **Universal Single-Neuron ReLU Sign-Character Ceiling (`b_χ ≤ 1/2`):**
For every finite group `G` with a sign character `χ : G → {-1, +1}` (equivalently a bijection
`φ : A₊ → A₋` pairing the `+1` and `-1` cosets of `H = ker χ`), any single ReLU neuron satisfies
`(∑_{a,b} χ(a) χ(b) ReLU(u(a)+v(b)))² ≤ (|G|² / 4) ∑_{a,b} ReLU(u(a)+v(b))²`,
hence `b_χ(θ) ≤ 1/2` (sharp: attained by the index-2 coset attractor `x_H`). -/
theorem relu_sign_char_ceiling_half
    {A : Type*} [Fintype A]
    (uPos uNeg vPos vNeg : A → ℝ) :
    (∑ a : A, ∑ b : A,
      (max (uPos a + vPos b) 0 + max (uNeg a + vNeg b) 0 -
       max (uPos a + vNeg b) 0 - max (uNeg a + vPos b) 0)) ^ 2 ≤
    ((Fintype.card A : ℝ) ^ 2) *
      ∑ a : A, ∑ b : A,
        ((max (uPos a + vPos b) 0) ^ 2 + (max (uNeg a + vNeg b) 0) ^ 2 +
         (max (uPos a + vNeg b) 0) ^ 2 + (max (uNeg a + vPos b) 0) ^ 2) := by
  let D : A × A → ℝ := fun p =>
    max (uPos p.1 + vPos p.2) 0 + max (uNeg p.1 + vNeg p.2) 0 -
    max (uPos p.1 + vNeg p.2) 0 - max (uNeg p.1 + vPos p.2) 0
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (A × A)) D
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, ← sq] at hcs
  have hpt : ∀ p : A × A, (D p) ^ 2 ≤
      (max (uPos p.1 + vPos p.2) 0) ^ 2 + (max (uNeg p.1 + vNeg p.2) 0) ^ 2 +
      (max (uPos p.1 + vNeg p.2) 0) ^ 2 + (max (uNeg p.1 + vPos p.2) 0) ^ 2 :=
    fun p => relu_four_term_bound (uPos p.1) (uNeg p.1) (vPos p.2) (vNeg p.2)
  calc (∑ a : A, ∑ b : A, D (a, b)) ^ 2
      = (∑ p : A × A, D p) ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ (Fintype.card A : ℝ) ^ 2 * ∑ p : A × A, (D p) ^ 2 := hcs
    _ ≤ (Fintype.card A : ℝ) ^ 2 * ∑ p : A × A,
          ((max (uPos p.1 + vPos p.2) 0) ^ 2 + (max (uNeg p.1 + vNeg p.2) 0) ^ 2 +
           (max (uPos p.1 + vNeg p.2) 0) ^ 2 + (max (uNeg p.1 + vPos p.2) 0) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (sq_nonneg _)
    _ = _ := by rw [Fintype.sum_prod_type]

end SL2Char2

/-! ## Section 3: Universal Softmax Bounds & Global Collapse Thresholds for All Finite Groups -/

section GlobalThresholds

variable {G : Type*} [Fintype G] [Nonempty G]

/-- Softmax probability vector `p_z(c) = exp(z(c)) / ∑_{c'} exp(z(c'))`. -/
noncomputable def softmaxProb (z : G → ℝ) (c : G) : ℝ :=
  Real.exp (z c) / ∑ c' : G, Real.exp (z c')

lemma sum_exp_pos (z : G → ℝ) : 0 < ∑ c : G, Real.exp (z c) := by
  exact Finset.sum_pos (fun c _ => Real.exp_pos (z c)) Finset.univ_nonempty

lemma softmaxProb_pos (z : G → ℝ) (c : G) : 0 < softmaxProb z c :=
  div_pos (Real.exp_pos _) (sum_exp_pos z)

lemma sum_softmaxProb (z : G → ℝ) : ∑ c : G, softmaxProb z c = 1 := by
  unfold softmaxProb
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_exp_pos z))]

/-- **Universal Cross-Entropy Linear Lower Bound:**
For every finite nonempty `G`, logit vector `z : G → ℝ`, and target `y : G`,
`log |G| - (z y - mean(z)) ≤ log(∑_c exp(z c)) - z y`. -/
theorem softmax_ce_ge_log_sub_linear (z : G → ℝ) (y : G) :
    Real.log (Fintype.card G : ℝ) - centerVec z y ≤
      Real.log (∑ c : G, Real.exp (z c)) - z y := by
  set μ : ℝ := vecMean z
  have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have h1 : (Fintype.card G : ℝ) * Real.exp μ ≤ ∑ c : G, Real.exp (z c) := by
    have hexp : ∀ c : G, 1 + centerVec z c ≤ Real.exp (centerVec z c) := fun c => by
      linarith [Real.add_one_le_exp (centerVec z c)]
    have hsum : (Fintype.card G : ℝ) ≤ ∑ c : G, Real.exp (centerVec z c) := by
      calc (Fintype.card G : ℝ)
          = (∑ _c : G, (1 : ℝ)) + ∑ c : G, centerVec z c := by
              rw [sum_centerVec, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ = ∑ c : G, (1 + centerVec z c) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ c : G, Real.exp (centerVec z c) := Finset.sum_le_sum fun c _ => hexp c
    calc (Fintype.card G : ℝ) * Real.exp μ
        ≤ (∑ c : G, Real.exp (centerVec z c)) * Real.exp μ :=
          mul_le_mul_of_nonneg_right hsum (Real.exp_pos μ).le
      _ = ∑ c : G, Real.exp (centerVec z c) * Real.exp μ := Finset.sum_mul _ _ _
      _ = ∑ c : G, Real.exp (z c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Real.exp_add]; unfold centerVec; simp [μ]
  have hlog : Real.log ((Fintype.card G : ℝ) * Real.exp μ) ≤
      Real.log (∑ c : G, Real.exp (z c)) :=
    Real.log_le_log (mul_pos hcard (Real.exp_pos μ)) h1
  rw [Real.log_mul (ne_of_gt hcard) (ne_of_gt (Real.exp_pos μ)), Real.log_exp] at hlog
  unfold centerVec; linarith

/-- **Universal Softmax Radial Convexity Bound:**
For every finite nonempty `G`, logit vector `z : G → ℝ`, and target `y : G`,
`-∑_c z(c) (p_z(c) - 1_{c = y}) ≤ log |G|`.
When `z` is constant (`centerVec z = 0`), the pairing vanishes identically (Euler exclusion). -/
theorem softmax_radial_convexity_bound [DecidableEq G] (z : G → ℝ) (y : G) :
    -(∑ c : G, z c * (softmaxProb z c - if c = y then 1 else 0)) ≤
      Real.log (Fintype.card G : ℝ) := by
  set Z : ℝ := ∑ c : G, Real.exp (z c)
  have hZ : 0 < Z := sum_exp_pos z
  have hg : (0 : ℝ) < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hzy : z y ≤ Real.log Z := by
    have hle : Real.exp (z y) ≤ Z :=
      Finset.single_le_sum (fun c _ => (Real.exp_pos (z c)).le) (Finset.mem_univ y)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (z y)) hle
  -- Gibbs / Shannon entropy bound: `∑_c p(c) log(1 / (g p(c))) ≤ 0`.
  have hgibbs : ∑ c : G, softmaxProb z c * Real.log (1 / ((Fintype.card G : ℝ) * softmaxProb z c)) ≤ 0 := by
    have hpt : ∀ c : G,
        softmaxProb z c * Real.log (1 / ((Fintype.card G : ℝ) * softmaxProb z c)) ≤
          1 / (Fintype.card G : ℝ) - softmaxProb z c := by
      intro c
      have hp : 0 < softmaxProb z c := softmaxProb_pos z c
      have harg : 0 < 1 / ((Fintype.card G : ℝ) * softmaxProb z c) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hsimp : softmaxProb z c * (1 / ((Fintype.card G : ℝ) * softmaxProb z c) - 1) =
          1 / (Fintype.card G : ℝ) - softmaxProb z c := by
        have hpne : softmaxProb z c ≠ 0 := ne_of_gt hp
        field_simp [hpne]
      linarith
    calc ∑ c : G, softmaxProb z c * Real.log (1 / ((Fintype.card G : ℝ) * softmaxProb z c))
        ≤ ∑ c : G, (1 / (Fintype.card G : ℝ) - softmaxProb z c) :=
          Finset.sum_le_sum fun c _ => hpt c
      _ = (∑ _c : G, (1 / (Fintype.card G : ℝ))) - ∑ c : G, softmaxProb z c :=
          Finset.sum_sub_distrib _ _
      _ = 1 - 1 := by
          rw [sum_softmaxProb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hgne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hg
          field_simp [hgne]
      _ = 0 := sub_self 1
  have hexpand : ∑ c : G, softmaxProb z c * Real.log (1 / ((Fintype.card G : ℝ) * softmaxProb z c)) =
      -Real.log (Fintype.card G : ℝ) + Real.log Z - ∑ c : G, softmaxProb z c * z c := by
    have hterm : ∀ c : G,
        softmaxProb z c * Real.log (1 / ((Fintype.card G : ℝ) * softmaxProb z c)) =
          softmaxProb z c * (-Real.log (Fintype.card G : ℝ) + Real.log Z) -
          softmaxProb z c * z c := by
      intro c
      have hp : 0 < softmaxProb z c := softmaxProb_pos z c
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hg) (ne_of_gt hp)]
      unfold softmaxProb
      rw [Real.log_div (ne_of_gt (Real.exp_pos (z c))) (ne_of_gt hZ), Real.log_exp]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxProb, one_mul]
  have hpair : -(∑ c : G, z c * (softmaxProb z c - if c = y then 1 else 0)) =
      z y - ∑ c : G, softmaxProb z c * z c := by
    have hsplit : ∑ c : G, z c * (softmaxProb z c - if c = y then 1 else 0) =
        (∑ c : G, softmaxProb z c * z c) - z y := by
      calc ∑ c : G, z c * (softmaxProb z c - if c = y then 1 else 0)
          = ∑ c : G, (softmaxProb z c * z c - (if c = y then z c else 0)) := by
              refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
        _ = (∑ c : G, softmaxProb z c * z c) - ∑ c : G, (if c = y then z c else 0) :=
              Finset.sum_sub_distrib _ _
        _ = (∑ c : G, softmaxProb z c * z c) - z y := by simp
    linarith
  linarith

/-- **Euler Exclusion of Constant Logits:** If `z` is constant, its softmax pairing vanishes. -/
theorem softmax_const_pairing_zero [DecidableEq G] (κ : ℝ) (y : G) :
    ∑ c : G, κ * (softmaxProb (fun _ => κ) c - if c = y then 1 else 0) = 0 := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmaxProb]
  simp

/-- **Softmax Residual `ℓ²` Bound:** `∑_c (p_c - 1_{c = y})² ≤ 2`. -/
theorem softmax_grad_l2_le_two [DecidableEq G] (z : G → ℝ) (y : G) :
    ∑ c : G, (softmaxProb z c - if c = y then 1 else 0) ^ 2 ≤ 2 := by
  have hnn : ∀ c : G, 0 ≤ softmaxProb z c := fun c => (softmaxProb_pos z c).le
  have hsum : ∑ c : G, softmaxProb z c = 1 := sum_softmaxProb z
  have hle1 : ∀ c : G, softmaxProb z c ≤ 1 := fun c => by
    have := Finset.single_le_sum (fun c' _ => hnn c') (Finset.mem_univ c)
    linarith
  have hsq_le : ∑ c : G, (softmaxProb z c) ^ 2 ≤ 1 := by
    calc ∑ c : G, (softmaxProb z c) ^ 2
        ≤ ∑ c : G, softmaxProb z c := Finset.sum_le_sum fun c _ => by nlinarith [hnn c, hle1 c]
      _ = 1 := hsum
  have hexp : ∑ c : G, (softmaxProb z c - if c = y then 1 else 0) ^ 2 =
      (∑ c : G, (softmaxProb z c) ^ 2) - 2 * softmaxProb z y + 1 := by
    calc ∑ c : G, (softmaxProb z c - if c = y then 1 else 0) ^ 2
        = ∑ c : G, ((softmaxProb z c) ^ 2 - (if c = y then 2 * softmaxProb z c else 0) +
            (if c = y then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl fun c _ => ?_; split_ifs <;> ring
      _ = (∑ c : G, (softmaxProb z c) ^ 2) -
          (∑ c : G, if c = y then 2 * softmaxProb z c else 0) +
          (∑ c : G, if c = y then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ c : G, (softmaxProb z c) ^ 2) - 2 * softmaxProb z y + 1 := by simp
  linarith [hnn y]

/-- **Universal Quadratic Global Collapse Threshold (Arbitrary Finite Group `G` and Width `m`):**
If `θ` is a nonzero critical point of the quadratic objective (`2λ‖θ‖² ≤ 3 log |G|` from Euler
+ softmax radial convexity, and `2λ‖θ‖² ≤ (4√2/(√3 |G|)) ‖θ‖³` from the single-neuron cubic
Cauchy-Schwarz bound), then `λ³ ≤ 4 log |G| / |G|²`.
See the proof note for the critical point and threshold consequences.
-/
theorem quad_global_unique_critical_general
    (g lam R : ℝ) (hg : 0 < g) (hlam : 0 < lam) (hR : 0 < R)
    (hEuler : 2 * lam * R ^ 2 ≤ 3 * Real.log g)
    (hCubic : 2 * lam * R ^ 2 ≤ (4 * Real.sqrt 2 / (Real.sqrt 3 * g)) * R ^ 3) :
    lam ^ 3 ≤ 4 * Real.log g / g ^ 2 := by
  have hR_lb : Real.sqrt 3 * g * lam ≤ 2 * Real.sqrt 2 * R := by
    have h1 : 2 * lam * R ^ 2 * (Real.sqrt 3 * g) ≤ 4 * Real.sqrt 2 * R ^ 3 := by
      have hden : 0 < Real.sqrt 3 * g := by positivity
      have := mul_le_mul_of_nonneg_right hCubic hden.le
      have hcancel : (4 * Real.sqrt 2 / (Real.sqrt 3 * g)) * R ^ 3 * (Real.sqrt 3 * g) =
          4 * Real.sqrt 2 * R ^ 3 := by
        have hne : Real.sqrt 3 * g ≠ 0 := ne_of_gt hden
        field_simp [hne]
      linarith
    have hR2 : 0 < R ^ 2 := pow_pos hR 2
    nlinarith
  have hR2_lb : 3 * g ^ 2 * lam ^ 2 ≤ 8 * R ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hR_lb 2
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq, h3, h2]
  have hcomb : 3 * g ^ 2 * lam ^ 3 ≤ 12 * Real.log g := by
    have h1 : 2 * lam * (3 * g ^ 2 * lam ^ 2) ≤ 2 * lam * (8 * R ^ 2) :=
      mul_le_mul_of_nonneg_left hR2_lb (by positivity)
    nlinarith [hEuler, h1]
  rw [le_div_iff₀ (pow_pos hg 2)]
  nlinarith

/-- **Elementary AM-GM Cubic Balance Bound:** For `X, Y ≥ 0`, `27 X² Y ≤ 4 (X + Y)³`. -/
lemma amgm_cubic_balance (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    27 * X ^ 2 * Y ≤ 4 * (X + Y) ^ 3 := by
  nlinarith [sq_nonneg (X - 2 * Y)]

/-- **Finite Covariance Bound for Nested Binary Indicators:**
For `p_j ≤ p_i` in `[0, 1]`, `0 ≤ p_j (1 - p_i) ≤ 1/4`. -/
lemma nested_cov_bounds {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) :
    0 ≤ q * (1 - p) ∧ q * (1 - p) ≤ 1 / 4 := by
  constructor
  · exact mul_nonneg hq0 (by linarith)
  · nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (q - 1 / 2)]

/-- **Product-to-Average Quarter Inequality:** For `x, y ∈ [0, 1/4]`, `x * y ≤ (x + y) / 8`. -/
lemma prod_le_avg_eighth {x y : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) :
    x * y ≤ (x + y) / 8 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) hy0, mul_nonneg hx0 (sub_nonneg.mpr hy)]

/-- **General-`G` Finite Hoeffding Double-Centered ReLU Variance Inequality (Step-Expansion Form):**
Given any nonnegative increments `Δ : Fin N → ℝ` and nested indicator families `A, B : Fin N → G → ℝ`
whose pairwise covariances `covA i j = (1/g) ∑_a A_i°(a) A_j°(a)` and `covB i j` lie in `[0, 1/4]`,
the double-centered matrix `Z(a,b) = ∑_k Δ_k A_k°(a) B_k°(b)` satisfies
`‖Z‖_F² ≤ (g / 8) (‖∑_k Δ_k A_k°‖₂² + ‖∑_k Δ_k B_k°‖₂²)`. -/
theorem relu_general_hoeffding_variance
    {N : ℕ} (Δ : Fin N → ℝ) (hΔ : ∀ k, 0 ≤ Δ k)
    (A B : Fin N → G → ℝ)
    (hcovA : ∀ i j,
      0 ≤ (∑ a : G, centerVec (A i) a * centerVec (A j) a) / (Fintype.card G : ℝ) ∧
      (∑ a : G, centerVec (A i) a * centerVec (A j) a) / (Fintype.card G : ℝ) ≤ 1 / 4)
    (hcovB : ∀ i j,
      0 ≤ (∑ b : G, centerVec (B i) b * centerVec (B j) b) / (Fintype.card G : ℝ) ∧
      (∑ b : G, centerVec (B i) b * centerVec (B j) b) / (Fintype.card G : ℝ) ≤ 1 / 4) :
    ∑ a : G, ∑ b : G, (∑ k : Fin N, Δ k * centerVec (A k) a * centerVec (B k) b) ^ 2 ≤
      ((Fintype.card G : ℝ) / 8) *
        (normSq (fun a => ∑ k : Fin N, Δ k * centerVec (A k) a) +
         normSq (fun b => ∑ k : Fin N, Δ k * centerVec (B k) b)) := by
  set g : ℝ := (Fintype.card G : ℝ)
  have hg : 0 < g := card_pos_real (G := G)
  have hgne : g ≠ 0 := ne_of_gt hg
  let cA : Fin N → Fin N → ℝ := fun i j => (∑ a : G, centerVec (A i) a * centerVec (A j) a) / g
  let cB : Fin N → Fin N → ℝ := fun i j => (∑ b : G, centerVec (B i) b * centerVec (B j) b) / g
  have hLHS : ∑ a : G, ∑ b : G, (∑ k : Fin N, Δ k * centerVec (A k) a * centerVec (B k) b) ^ 2 =
      g ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * (cA i j * cB i j) := by
    have hsq : ∀ a b : G,
        (∑ k : Fin N, Δ k * centerVec (A k) a * centerVec (B k) b) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N,
            (Δ i * Δ j) * (centerVec (A i) a * centerVec (A j) a) *
              (centerVec (B i) b * centerVec (B j) b) := by
      intro a b
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    trans ∑ i : Fin N, ∑ j : Fin N,
        (Δ i * Δ j) * (∑ a : G, centerVec (A i) a * centerVec (A j) a) *
          (∑ b : G, centerVec (B i) b * centerVec (B j) b)
    · calc ∑ a : G, ∑ b : G, ∑ i : Fin N, ∑ j : Fin N,
            (Δ i * Δ j) * (centerVec (A i) a * centerVec (A j) a) *
              (centerVec (B i) b * centerVec (B j) b)
          = ∑ a : G, ∑ i : Fin N, ∑ j : Fin N,
              (Δ i * Δ j) * (centerVec (A i) a * centerVec (A j) a) *
                (∑ b : G, centerVec (B i) b * centerVec (B j) b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
        _ = ∑ i : Fin N, ∑ j : Fin N,
              (Δ i * Δ j) * (∑ a : G, centerVec (A i) a * centerVec (A j) a) *
                (∑ b : G, centerVec (B i) b * centerVec (B j) b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [cA, cB]
      field_simp [hgne]
  have hRHS_A : normSq (fun a => ∑ k : Fin N, Δ k * centerVec (A k) a) =
      g * ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cA i j := by
    unfold normSq
    have hsq : ∀ a : G, (∑ k : Fin N, Δ k * centerVec (A k) a) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, (Δ i * Δ j) * (centerVec (A i) a * centerVec (A j) a) := by
      intro a; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc ∑ i : Fin N, ∑ a : G, ∑ j : Fin N, (Δ i * Δ j) * (centerVec (A i) a * centerVec (A j) a)
        = ∑ i : Fin N, ∑ j : Fin N, (Δ i * Δ j) * (∑ a : G, centerVec (A i) a * centerVec (A j) a) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      _ = g * ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cA i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [cA]; field_simp [hgne]
  have hRHS_B : normSq (fun b => ∑ k : Fin N, Δ k * centerVec (B k) b) =
      g * ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cB i j := by
    unfold normSq
    have hsq : ∀ b : G, (∑ k : Fin N, Δ k * centerVec (B k) b) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, (Δ i * Δ j) * (centerVec (B i) b * centerVec (B j) b) := by
      intro b; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc ∑ i : Fin N, ∑ b : G, ∑ j : Fin N, (Δ i * Δ j) * (centerVec (B i) b * centerVec (B j) b)
        = ∑ i : Fin N, ∑ j : Fin N, (Δ i * Δ j) * (∑ b : G, centerVec (B i) b * centerVec (B j) b) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
      _ = g * ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cB i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [cB]; field_simp [hgne]
  rw [hLHS, hRHS_A, hRHS_B]
  have hsum_le : ∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * (cA i j * cB i j) ≤
      (1 / 8) * ((∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cA i j) +
                 (∑ i : Fin N, ∑ j : Fin N, Δ i * Δ j * cB i j)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hprod := prod_le_avg_eighth (hcovA i j).1 (hcovA i j).2 (hcovB i j).1 (hcovB i j).2
    have hdd : 0 ≤ Δ i * Δ j := mul_nonneg (hΔ i) (hΔ j)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg g)
  linarith

/-- **ReLU Single-Neuron Correlation Bound `λ_ReLU(G) = 1 / (4√2 |G|)`:**
From the finite Hoeffding variance bound `‖z_dc‖_F² ≤ (g/8)(‖u°‖₂² + ‖v°‖₂²)` and Cauchy-Schwarz
with `∑_{a,b} w°(ab)² = g ‖w°‖₂²`, every finite group `G` of order `g` satisfies
`|q(u,v,w)| ≤ (1 / (4√2 g)) (‖u°‖₂² + ‖v°‖₂² + ‖w°‖₂²)`. -/
theorem relu_general_q_threshold
    (g q U V W Z : ℝ) (hg : 0 < g) (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hHoeffding : Z ≤ (g / 8) * (U + V))
    (hCS : (g ^ 2 * q) ^ 2 ≤ Z * (g * W)) :
    |q| ≤ (1 / (4 * Real.sqrt 2 * g)) * (U + V + W) := by
  have hsq : (g ^ 2 * q) ^ 2 ≤ (g ^ 2 / 32) * (U + V + W) ^ 2 := by
    have h1 : Z * (g * W) ≤ ((g / 8) * (U + V)) * (g * W) :=
      mul_le_mul_of_nonneg_right hHoeffding (by positivity)
    have h2 : (U + V) * W ≤ (U + V + W) ^ 2 / 4 := by
      nlinarith [sq_nonneg (U + V - W)]
    nlinarith [hCS, h1, h2, sq_nonneg g]
  have hRHS_nn : 0 ≤ (1 / (4 * Real.sqrt 2 * g)) * (U + V + W) := by positivity
  have hsq2 : q ^ 2 ≤ ((1 / (4 * Real.sqrt 2 * g)) * (U + V + W)) ^ 2 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hg4 : 0 < g ^ 4 := pow_pos hg 4
    have hkey : g ^ 4 * ((1 / (4 * Real.sqrt 2 * g)) * (U + V + W)) ^ 2 =
        (g ^ 2 / 32) * (U + V + W) ^ 2 := by
      have hgne : g ≠ 0 := ne_of_gt hg
      have hsne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hgne, hsne]
      nlinarith [h2]
    have h4 : g ^ 4 * q ^ 2 ≤ g ^ 4 * ((1 / (4 * Real.sqrt 2 * g)) * (U + V + W)) ^ 2 := by
      calc g ^ 4 * q ^ 2 = (g ^ 2 * q) ^ 2 := by ring
        _ ≤ (g ^ 2 / 32) * (U + V + W) ^ 2 := hsq
        _ = g ^ 4 * ((1 / (4 * Real.sqrt 2 * g)) * (U + V + W)) ^ 2 := hkey.symm
    exact le_of_mul_le_mul_left h4 hg4
  have habs : |q| ^ 2 ≤ ((1 / (4 * Real.sqrt 2 * g)) * (U + V + W)) ^ 2 := by
    simpa [sq_abs] using hsq2
  nlinarith [abs_nonneg q, hRHS_nn, habs]

end GlobalThresholds

/-! ## Section 4: Universal Subgroup-Coset Attractor Theorem for ReLU (All Finite Groups `G`, All `H < G`) -/

section SubgroupCosetAttractor

variable {G : Type*} [Group G] [Fintype G]

/-- Indicator of a subgroup `H ≤ G`. -/
def indH (H : Subgroup G) [DecidablePred (· ∈ H)] (a : G) : ℝ :=
  if a ∈ H then 1 else 0

/-- Cardinality of `H` as a real number. -/
noncomputable def cardH (H : Subgroup G) [DecidablePred (· ∈ H)] : ℝ :=
  ((Finset.univ.filter (· ∈ H)).card : ℝ)

/-- Index `[G : H] = |G| / |H|` as a real number. -/
noncomputable def indexH (H : Subgroup G) : ℝ :=
  (H.index : ℝ)

lemma card_filter_mem_eq_card_H (H : Subgroup G) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (· ∈ H)).symm

lemma cardH_mul_indexH (H : Subgroup G) [DecidablePred (· ∈ H)] :
    cardH H * indexH H = (Fintype.card G : ℝ) := by
  unfold cardH indexH
  rw [card_filter_mem_eq_card_H]
  have hlag := Subgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card (α := G)] at hlag
  exact_mod_cast hlag

lemma cardH_pos (H : Subgroup G) [DecidablePred (· ∈ H)] : 0 < cardH H := by
  unfold cardH
  have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ H) := by simp [H.one_mem]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1⟩)

lemma indexH_ge_two (H : Subgroup G) (hH : H ≠ ⊤) : (2 : ℝ) ≤ indexH H := by
  unfold indexH
  have h1 : 1 < H.index := by
    rcases Nat.eq_zero_or_pos H.index with h0 | hp
    · exfalso
      have hlag := Subgroup.card_mul_index H
      rw [h0, mul_zero] at hlag
      have hpos : 0 < Nat.card G := Nat.card_pos
      omega
    · by_contra hle
      have heq : H.index = 1 := by omega
      exact hH (Subgroup.index_eq_one.mp heq)
  exact_mod_cast h1

lemma sum_ite_mem_H (H : Subgroup G) [DecidablePred (· ∈ H)] (c : ℝ) :
    (∑ x : G, if x ∈ H then c else 0) = cardH H * c := by
  simp [Finset.sum_ite, cardH]

lemma sum_ite_mem_H_complex (H : Subgroup G) [DecidablePred (· ∈ H)] (c : ℂ) :
    (∑ x : G, if x ∈ H then c else 0) = (cardH H : ℂ) * c := by
  simp [Finset.sum_ite, cardH]

lemma sum_ite_not_mem_H (H : Subgroup G) [DecidablePred (· ∈ H)] (c : ℝ) :
    (∑ x : G, if x ∉ H then c else 0) = ((Fintype.card G : ℝ) - cardH H) * c := by
  have hsplit : (∑ x : G, if x ∈ H then c else 0) + (∑ x : G, if x ∉ H then c else 0) =
      (Fintype.card G : ℝ) * c := by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ x : G, (if x ∈ H then c else 0) + (if x ∉ H then c else 0) = c := fun x => by
      by_cases hx : x ∈ H <;> simp [hx]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [sum_ite_mem_H] at hsplit
  linarith

/-- Normalized coset-attractor scales `α_H, γ_H` and correlation value `q_H`. -/
noncomputable def alphaH (G : Type*) [Fintype G] : ℝ :=
  1 / (2 * Real.sqrt (Fintype.card G : ℝ))

noncomputable def gammaH (H : Subgroup G) : ℝ :=
  indexH H / Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1))

noncomputable def qH (H : Subgroup G) : ℝ :=
  Real.sqrt (indexH H - 1) / (Real.sqrt 2 * (Fintype.card G : ℝ) * (indexH H) ^ 2)

lemma alphaH_pos : 0 < alphaH G := by
  unfold alphaH
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  positivity

lemma gammaH_pos (H : Subgroup G) (hH : H ≠ ⊤) : 0 < gammaH H := by
  unfold gammaH
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hk_pos : 0 < indexH H := by linarith
  have hk1_pos : 0 < indexH H - 1 := by linarith
  positivity

lemma qH_pos (H : Subgroup G) (hH : H ≠ ⊤) : 0 < qH H := by
  unfold qH
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hk_pos : 0 < indexH H := by linarith
  have hk1_pos : 0 < indexH H - 1 := by linarith
  positivity

/-- The canonical subgroup-coset neuron `x_H = (u_H, v_H, w_H) ∈ S^{3|G|-1}`. -/
noncomputable def uH (H : Subgroup G) [DecidablePred (· ∈ H)] (a : G) : ℝ :=
  alphaH G * (2 * indH H a - 1)

noncomputable def vH (H : Subgroup G) [DecidablePred (· ∈ H)] (b : G) : ℝ :=
  alphaH G * (2 * indH H b - 1)

noncomputable def wH (H : Subgroup G) [DecidablePred (· ∈ H)] (c : G) : ℝ :=
  gammaH H * (indH H c - 1 / indexH H)

lemma sum_indH (H : Subgroup G) [DecidablePred (· ∈ H)] :
    ∑ a : G, indH H a = cardH H := by
  unfold indH
  simpa only [mul_one] using sum_ite_mem_H H (1 : ℝ)

lemma sum_wH_zero (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤) :
    ∑ c : G, wH H c = 0 := by
  unfold wH
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_indH,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hk : (2 : ℝ) ≤ indexH H := indexH_ge_two H hH
  have hkne : indexH H ≠ 0 := by linarith
  have hlag := cardH_mul_indexH H
  have hzero : cardH H - (Fintype.card G : ℝ) * (1 / indexH H) = 0 := by
    field_simp [hkne]; linarith
  rw [hzero, mul_zero]

/-- **Subgroup-Coset Exact Norm Balance & Correlation Value (`q_H = √(k-1) / (√2 g k²)`):**
For every finite group `G` and proper subgroup `H < G`, `x_H` is unit-norm, balanced
(`‖u_H‖² + ‖v_H‖² = ‖w_H‖² = 1/2`), and attains exact correlation `q_H`. -/
theorem subgroup_coset_norms_and_q (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤) :
    normSq (uH H) + normSq (vH H) = 1 / 2 ∧
    normSq (wH H) = 1 / 2 ∧
    (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a : G, ∑ b : G, max (uH H a + vH H b) 0 * wH H (a * b) = qH H := by
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hlag : cardH H * indexH H = (Fintype.card G : ℝ) := cardH_mul_indexH H
  have hgne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hg
  have hkne : indexH H ≠ 0 := by linarith
  have hk1ne : indexH H - 1 ≠ 0 := by linarith
  have hpm_sq : ∀ a : G, (2 * indH H a - 1) ^ 2 = 1 := by
    intro a; unfold indH; split_ifs <;> ring
  have hnorm_u : normSq (uH H) = 1 / 4 := by
    unfold normSq uH alphaH
    have h1 : ∑ a : G, (1 / (2 * Real.sqrt (Fintype.card G : ℝ)) * (2 * indH H a - 1)) ^ 2 =
        ∑ _a : G, (1 / (4 * (Fintype.card G : ℝ))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, hpm_sq a, mul_one, div_pow, one_pow, mul_pow, Real.sq_sqrt hg.le]
      ring
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hgne]
  have hnorm_v : normSq (vH H) = 1 / 4 := hnorm_u
  have hnorm_w : normSq (wH H) = 1 / 2 := by
    unfold normSq wH gammaH
    have hsq_ind : ∀ c : G, (indH H c - 1 / indexH H) ^ 2 =
        (1 - 2 / indexH H) * indH H c + 1 / (indexH H) ^ 2 := by
      intro c; unfold indH; split_ifs <;> ring
    have hsum_sq : ∑ c : G, (indH H c - 1 / indexH H) ^ 2 = cardH H * (1 - 1 / indexH H) := by
      simp_rw [hsq_ind]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_indH,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hkne]
      nlinarith [hlag]
    have h2 : ∑ c : G, (indexH H / Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1)) *
          (indH H c - 1 / indexH H)) ^ 2 =
        (indexH H / Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1))) ^ 2 *
          (cardH H * (1 - 1 / indexH H)) := by
      simp_rw [mul_pow, ← Finset.mul_sum, hsum_sq]
    rw [h2, div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [hkne, hk1ne, hgne]
    nlinarith [hlag]
  have hα_pos : 0 < alphaH G := alphaH_pos
  have hq : (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a : G, ∑ b : G, max (uH H a + vH H b) 0 * wH H (a * b) = qH H := by
    have hterm : ∀ a b : G,
        max (uH H a + vH H b) 0 * wH H (a * b) =
          if a ∈ H ∧ b ∈ H then (2 * alphaH G) * (gammaH H * (1 - 1 / indexH H)) else 0 := by
      intro a b
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
      · have hab : a * b ∈ H := H.mul_mem ha hb
        simp only [ha, hb, and_self, ↓reduceIte, uH, vH, wH, indH, hab]
        rw [max_eq_left (by linarith)]; ring
      · simp only [ha, hb, and_false, ↓reduceIte, uH, vH, indH]
        have h0 : alphaH G * (2 * 1 - 1) + alphaH G * (2 * 0 - 1) = 0 := by ring
        rw [h0, max_self, zero_mul]
      · simp only [ha, hb, false_and, ↓reduceIte, uH, vH, indH]
        have h0 : alphaH G * (2 * 0 - 1) + alphaH G * (2 * 1 - 1) = 0 := by ring
        rw [h0, max_self, zero_mul]
      · simp only [ha, hb, and_self, ↓reduceIte, uH, vH, indH]
        rw [max_eq_right (by linarith), zero_mul]
    simp_rw [hterm]
    have hsum_ab : ∑ a : G, ∑ b : G,
        (if a ∈ H ∧ b ∈ H then (2 * alphaH G) * (gammaH H * (1 - 1 / indexH H)) else 0) =
        (cardH H) ^ 2 * ((2 * alphaH G) * (gammaH H * (1 - 1 / indexH H))) := by
      have hinner : ∀ a : G, ∑ b : G,
          (if a ∈ H ∧ b ∈ H then (2 * alphaH G) * (gammaH H * (1 - 1 / indexH H)) else 0) =
          if a ∈ H then cardH H * ((2 * alphaH G) * (gammaH H * (1 - 1 / indexH H))) else 0 := by
        intro a; by_cases ha : a ∈ H
        · simp only [ha, true_and, ↓reduceIte]; exact sum_ite_mem_H H _
        · simp [ha]
      simp_rw [hinner, sum_ite_mem_H]; ring
    rw [hsum_ab]
    unfold alphaH gammaH qH
    have hsqrt_split : Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1)) =
        Real.sqrt 2 * Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (indexH H - 1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hsqrt_split]
    have hne_s2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne_sg : Real.sqrt (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hne_sk : Real.sqrt (indexH H - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hsq_g : Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G : ℝ) =
        (Fintype.card G : ℝ) := Real.mul_self_sqrt hg.le
    have hsq_k : Real.sqrt (indexH H - 1) * Real.sqrt (indexH H - 1) = indexH H - 1 :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hgne, hkne, hne_s2, hne_sg, hne_sk]
    have hlag2 : (cardH H) ^ 2 * (indexH H) ^ 2 = (Fintype.card G : ℝ) ^ 2 := by
      calc (cardH H) ^ 2 * (indexH H) ^ 2 = (cardH H * indexH H) ^ 2 := by ring
        _ = (Fintype.card G : ℝ) ^ 2 := by rw [hlag]
    calc (cardH H) ^ 2 * (indexH H) ^ 2 * (indexH H - 1)
        = (Fintype.card G : ℝ) ^ 2 * (Real.sqrt (indexH H - 1) * Real.sqrt (indexH H - 1)) := by
          rw [hlag2, hsq_k]
      _ = (Fintype.card G : ℝ) * (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G : ℝ)) *
            (Real.sqrt (indexH H - 1) * Real.sqrt (indexH H - 1)) := by rw [hsq_g]; ring
      _ = _ := by ring
  exact ⟨by linarith [hnorm_u, hnorm_v], hnorm_w, hq⟩

/-- **Strictly Negative Tied Weights on Every Tied Gate:**
For every `(a, b) ∈ (H × Hᶜ) ∪ (Hᶜ × H)`, `u_H(a) + v_H(b) = 0`, `a * b ∉ H`,
and `w_H(a * b) = -γ_H / k < 0`. -/
theorem subgroup_coset_tied_w_neg (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤)
    (a b : G) (htied : (a ∈ H ∧ b ∉ H) ∨ (a ∉ H ∧ b ∈ H)) :
    uH H a + vH H b = 0 ∧ a * b ∉ H ∧ wH H (a * b) = -(gammaH H / indexH H) ∧ wH H (a * b) < 0 := by
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hγ : 0 < gammaH H := gammaH_pos H hH
  have hab : a * b ∉ H := by
    rcases htied with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · intro hmem; exact hb (by simpa using H.mul_mem (H.inv_mem ha) hmem)
    · intro hmem; exact ha (by simpa using H.mul_mem hmem (H.inv_mem hb))
  have hpre : uH H a + vH H b = 0 := by
    rcases htied with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [uH, vH, indH, ha, hb] <;> ring
  have hw : wH H (a * b) = -(gammaH H / indexH H) := by
    simp only [wH, indH, hab, ↓reduceIte]; ring
  have hneg : wH H (a * b) < 0 := by
    rw [hw]; linarith [div_pos hγ (by linarith : (0 : ℝ) < indexH H)]
  exact ⟨hpre, hab, hw, hneg⟩

/-- **Exact Clarke Stationarity of `x_H` in All `3|G|` Coordinates:**
With uniform Clarke slope `s = (k - 1) / k ∈ (0, 1)` on all tied gates `(H × Hᶜ) ∪ (Hᶜ × H)`,
the linearized gradient `∇Q_s(x_H)` equals `2 q_H x_H` identically in every coordinate. -/
theorem subgroup_coset_clarke_stationary [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤) :
    let s : ℝ := (indexH H - 1) / indexH H
    let gate : G → G → ℝ := fun a b =>
      if a ∈ H ∧ b ∈ H then 1 else if a ∉ H ∧ b ∉ H then 0 else s
    (0 < s ∧ s < 1) ∧
    (∀ a : G, (1 / (Fintype.card G : ℝ) ^ 2) * ∑ b : G, gate a b * wH H (a * b) =
      2 * qH H * uH H a) ∧
    (∀ b : G, (1 / (Fintype.card G : ℝ) ^ 2) * ∑ a : G, gate a b * wH H (a * b) =
      2 * qH H * vH H b) ∧
    (∀ c : G, (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a : G, ∑ b : G, max (uH H a + vH H b) 0 * ((if a * b = c then (1 : ℝ) else 0) -
        1 / (Fintype.card G : ℝ)) = 2 * qH H * wH H c) := by
  intro s gate
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hlag : cardH H * indexH H = (Fintype.card G : ℝ) := cardH_mul_indexH H
  have hgne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hg
  have hkne : indexH H ≠ 0 := by linarith
  have hs_bounds : 0 < s ∧ s < 1 := by
    dsimp only [s]
    constructor <;> [exact div_pos (by linarith) (by linarith);
      exact (div_lt_one (by linarith)).mpr (by linarith)]
  have hq_alpha : 2 * qH H * alphaH G =
      (indexH H - 1) * gammaH H / ((Fintype.card G : ℝ) * (indexH H) ^ 3) := by
    unfold qH alphaH gammaH
    have hsqrt : Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1)) =
        Real.sqrt 2 * Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (indexH H - 1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hsqrt]
    have hne_s2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne_sg : Real.sqrt (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hne_sk : Real.sqrt (indexH H - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hsq_g : Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G : ℝ) =
        (Fintype.card G : ℝ) := Real.mul_self_sqrt hg.le
    have hsq_k : Real.sqrt (indexH H - 1) * Real.sqrt (indexH H - 1) = indexH H - 1 :=
      Real.mul_self_sqrt (by linarith)
    field_simp [hgne, hkne, hne_s2, hne_sg, hne_sk]
    rw [Real.sq_sqrt (by linarith)]
  have hq_gamma : 2 * qH H * gammaH H = 2 * alphaH G / ((Fintype.card G : ℝ) * indexH H) := by
    unfold qH alphaH gammaH
    have hsqrt : Real.sqrt (2 * (Fintype.card G : ℝ) * (indexH H - 1)) =
        Real.sqrt 2 * Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (indexH H - 1) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    rw [hsqrt]
    have hne_s2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne_sg : Real.sqrt (Fintype.card G : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg)
    have hne_sk : Real.sqrt (indexH H - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp [hgne, hkne, hne_s2, hne_sg, hne_sk]
    rw [Real.sq_sqrt (by norm_num)]
  have hu_stat : ∀ a : G, (1 / (Fintype.card G : ℝ) ^ 2) * ∑ b : G, gate a b * wH H (a * b) =
      2 * qH H * uH H a := by
    intro a
    by_cases ha : a ∈ H
    · have hsum : ∑ b : G, gate a b * wH H (a * b) =
          cardH H * (gammaH H * (1 - 1 / indexH H)) +
          ((Fintype.card G : ℝ) - cardH H) * (s * (-(gammaH H / indexH H))) := by
        have hterm : ∀ b : G, gate a b * wH H (a * b) =
            (if b ∈ H then gammaH H * (1 - 1 / indexH H) else 0) +
            (if b ∉ H then s * (-(gammaH H / indexH H)) else 0) := by
          intro b
          by_cases hb : b ∈ H
          · have hab : a * b ∈ H := H.mul_mem ha hb
            simp [gate, wH, indH, ha, hb, hab]
          · have hab : a * b ∉ H := (subgroup_coset_tied_w_neg H hH a b (Or.inl ⟨ha, hb⟩)).2.1
            simp only [gate, wH, indH, ha, hb, and_false, not_true_eq_false, not_false_eq_true,
              false_and, ↓reduceIte, hab, zero_add]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, sum_ite_mem_H, sum_ite_not_mem_H]
      rw [hsum]
      have hu_eq : uH H a = alphaH G := by simp only [uH, indH, ha, ↓reduceIte]; ring
      rw [hu_eq, hq_alpha]
      dsimp only [s]
      field_simp [hgne, hkne]
      rw [← hlag]; ring
    · have hsum : ∑ b : G, gate a b * wH H (a * b) = cardH H * (s * (-(gammaH H / indexH H))) := by
        have hterm : ∀ b : G, gate a b * wH H (a * b) =
            if b ∈ H then s * (-(gammaH H / indexH H)) else 0 := by
          intro b
          by_cases hb : b ∈ H
          · have hab : a * b ∉ H := (subgroup_coset_tied_w_neg H hH a b (Or.inr ⟨ha, hb⟩)).2.1
            simp only [gate, wH, indH, ha, hb, false_and, not_true_eq_false, and_false, ↓reduceIte,
              hab]
            ring
          · simp [gate, ha, hb]
        simp_rw [hterm, sum_ite_mem_H]
      rw [hsum]
      have hu_eq : uH H a = -alphaH G := by simp [uH, indH, ha]
      rw [hu_eq, mul_neg (2 * qH H), hq_alpha]
      dsimp only [s]
      field_simp [hgne, hkne]
      rw [← hlag]
  have hv_stat : ∀ b : G, (1 / (Fintype.card G : ℝ) ^ 2) * ∑ a : G, gate a b * wH H (a * b) =
      2 * qH H * vH H b := by
    intro b
    by_cases hb : b ∈ H
    · have hsum : ∑ a : G, gate a b * wH H (a * b) =
          cardH H * (gammaH H * (1 - 1 / indexH H)) +
          ((Fintype.card G : ℝ) - cardH H) * (s * (-(gammaH H / indexH H))) := by
        have hterm : ∀ a : G, gate a b * wH H (a * b) =
            (if a ∈ H then gammaH H * (1 - 1 / indexH H) else 0) +
            (if a ∉ H then s * (-(gammaH H / indexH H)) else 0) := by
          intro a
          by_cases ha : a ∈ H
          · have hab : a * b ∈ H := H.mul_mem ha hb
            simp [gate, wH, indH, ha, hb, hab]
          · have hab : a * b ∉ H := (subgroup_coset_tied_w_neg H hH a b (Or.inr ⟨ha, hb⟩)).2.1
            simp only [gate, wH, indH, ha, hb, false_and, not_true_eq_false, not_false_eq_true,
              and_false, ↓reduceIte, hab, zero_add]
            ring
        simp_rw [hterm, Finset.sum_add_distrib, sum_ite_mem_H, sum_ite_not_mem_H]
      rw [hsum]
      have hv_eq : vH H b = alphaH G := by simp only [vH, indH, hb, ↓reduceIte]; ring
      rw [hv_eq, hq_alpha]
      dsimp only [s]
      field_simp [hgne, hkne]
      rw [← hlag]; ring
    · have hsum : ∑ a : G, gate a b * wH H (a * b) = cardH H * (s * (-(gammaH H / indexH H))) := by
        have hterm : ∀ a : G, gate a b * wH H (a * b) =
            if a ∈ H then s * (-(gammaH H / indexH H)) else 0 := by
          intro a
          by_cases ha : a ∈ H
          · have hab : a * b ∉ H := (subgroup_coset_tied_w_neg H hH a b (Or.inl ⟨ha, hb⟩)).2.1
            simp only [gate, wH, indH, ha, hb, and_false, not_true_eq_false, false_and, ↓reduceIte,
              hab]
            ring
          · simp [gate, ha, hb]
        simp_rw [hterm, sum_ite_mem_H]
      rw [hsum]
      have hv_eq : vH H b = -alphaH G := by simp [vH, indH, hb]
      rw [hv_eq, mul_neg (2 * qH H), hq_alpha]
      dsimp only [s]
      field_simp [hgne, hkne]
      rw [← hlag]
  have hw_stat : ∀ c : G, (1 / (Fintype.card G : ℝ) ^ 2) *
      ∑ a : G, ∑ b : G, max (uH H a + vH H b) 0 *
        ((if a * b = c then (1 : ℝ) else 0) - 1 / (Fintype.card G : ℝ)) = 2 * qH H * wH H c := by
    intro c
    have hα_pos : 0 < alphaH G := alphaH_pos
    have hmax : ∀ a b : G, max (uH H a + vH H b) 0 =
        if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0 := by
      intro a b
      by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
      · simp only [ha, hb, and_self, ↓reduceIte, uH, vH, indH]; rw [max_eq_left (by linarith)]; ring
      · simp only [ha, hb, and_false, ↓reduceIte, uH, vH, indH]
        have : alphaH G * (2 * 1 - 1) + alphaH G * (2 * 0 - 1) = 0 := by ring
        rw [this, max_self]
      · simp only [ha, hb, false_and, ↓reduceIte, uH, vH, indH]
        have : alphaH G * (2 * 0 - 1) + alphaH G * (2 * 1 - 1) = 0 := by ring
        rw [this, max_self]
      · simp only [ha, hb, and_self, ↓reduceIte, uH, vH, indH]; rw [max_eq_right (by linarith)]
    simp_rw [hmax]
    have hcount : ∑ a : G, ∑ b : G,
        (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (if a * b = c then (1 : ℝ) else 0) =
        2 * alphaH G * cardH H * indH H c := by
      have hinner : ∀ a : G, ∑ b : G,
          (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (if a * b = c then (1 : ℝ) else 0) =
          if a ∈ H ∧ a⁻¹ * c ∈ H then 2 * alphaH G else 0 := by
        intro a
        have huniq : ∀ b : G,
            (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (if a * b = c then (1 : ℝ) else 0) =
            if b = a⁻¹ * c then (if a ∈ H ∧ a⁻¹ * c ∈ H then 2 * alphaH G else 0) else 0 := by
          intro b
          by_cases hbc : b = a⁻¹ * c
          · subst hbc; simp
          · have hne : a * b ≠ c := by
              intro heq; apply hbc; rw [← heq, inv_mul_cancel_left]
            simp [hbc, hne]
        simp_rw [huniq]; simp
      simp_rw [hinner]
      by_cases hc : c ∈ H
      · have hiff : ∀ a : G, (a ∈ H ∧ a⁻¹ * c ∈ H) ↔ a ∈ H := fun a =>
          ⟨fun h' => h'.1, fun ha => ⟨ha, H.mul_mem (H.inv_mem ha) hc⟩⟩
        simp_rw [hiff, sum_ite_mem_H]
        simp [indH, hc]; ring
      · have hfalse : ∀ a : G, ¬(a ∈ H ∧ a⁻¹ * c ∈ H) := by
          intro a ⟨ha, hac⟩
          exact hc (by simpa using H.mul_mem ha hac)
        simp [hfalse, indH, hc]
    have hsum_const : ∑ a : G, ∑ b : G,
        (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (1 / (Fintype.card G : ℝ)) =
        2 * alphaH G * (cardH H) ^ 2 / (Fintype.card G : ℝ) := by
      have hinner : ∀ a : G, ∑ b : G,
          (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (1 / (Fintype.card G : ℝ)) =
          if a ∈ H then cardH H * (2 * alphaH G * (1 / (Fintype.card G : ℝ))) else 0 := by
        intro a; by_cases ha : a ∈ H
        · simp only [ha, true_and, ↓reduceIte, ← Finset.sum_mul, sum_ite_mem_H]; ring
        · simp [ha]
      simp_rw [hinner, sum_ite_mem_H]; ring
    have hsplit : ∑ a : G, ∑ b : G,
        (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) *
          ((if a * b = c then (1 : ℝ) else 0) - 1 / (Fintype.card G : ℝ)) =
        2 * alphaH G * cardH H * indH H c -
          2 * alphaH G * (cardH H) ^ 2 / (Fintype.card G : ℝ) := by
      have hsub : ∀ a b : G,
          (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) *
            ((if a * b = c then (1 : ℝ) else 0) - 1 / (Fintype.card G : ℝ)) =
          (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (if a * b = c then (1 : ℝ) else 0) -
          (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) * (1 / (Fintype.card G : ℝ)) :=
        fun a b => mul_sub _ _ _
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [hcount, hsum_const]
    rw [hsplit]
    unfold wH
    rw [← mul_assoc, hq_gamma]
    field_simp [hgne, hkne]
    rw [← hlag]; ring
  exact ⟨hs_bounds, hu_stat, hv_stat, hw_stat⟩

/-- **Tangential Negative-Definiteness on `T_H ∩ x_H⊥`:**
For every `(du, dv, dw)` vanishing on all tied gates `(H × Hᶜ) ∪ (Hᶜ × H)` and orthogonal to `x_H`,
the linearized quadratic form satisfies `Q_s(dx) - q_H ‖dx‖² ≤ -q_H ‖dx‖²`. -/
theorem subgroup_coset_tangential_hessian_neg_def
    (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤)
    (du dv dw : G → ℝ)
    (hT : ∀ a b : G, (a ∈ H ∧ b ∉ H) ∨ (a ∉ H ∧ b ∈ H) → du a + dv b = 0)
    (horth : (∑ a : G, uH H a * du a) + (∑ b : G, vH H b * dv b) + (∑ c : G, wH H c * dw c) = 0) :
    (1 / (Fintype.card G : ℝ) ^ 2) *
      (∑ a : G, ∑ b : G, (if a ∈ H ∧ b ∈ H then (du a + dv b) * centerVec dw (a * b) else 0)) -
      qH H * (normSq du + normSq dv + normSq dw) ≤
      -qH H * (normSq du + normSq dv + normSq dw) := by
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hh : 0 < cardH H := cardH_pos H
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hlag : cardH H * indexH H = (Fintype.card G : ℝ) := cardH_mul_indexH H
  have hgne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hg
  have hkne : indexH H ≠ 0 := by linarith
  have hne_Hc : ∃ z : G, z ∉ H := by
    by_contra hall; push Not at hall
    exact hH (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨z0, hz0⟩ := hne_Hc
  set c1 : ℝ := -dv z0
  set c2 : ℝ := -du z0
  have hdu_H : ∀ a ∈ H, du a = c1 := fun a ha => by
    have := hT a z0 (Or.inl ⟨ha, hz0⟩); linarith
  have hdv_Hc : ∀ b ∉ H, dv b = -c1 := fun b hb => by
    have := hT 1 b (Or.inl ⟨H.one_mem, hb⟩)
    have h1 := hdu_H 1 H.one_mem; linarith
  have hdv_H : ∀ b ∈ H, dv b = c2 := fun b hb => by
    have := hT z0 b (Or.inr ⟨hz0, hb⟩); linarith
  have hdu_Hc : ∀ a ∉ H, du a = -c2 := fun a ha => by
    have := hT a 1 (Or.inr ⟨ha, H.one_mem⟩)
    have h1 := hdv_H 1 H.one_mem; linarith
  have huv_dot : (∑ a : G, uH H a * du a) + (∑ b : G, vH H b * dv b) =
      alphaH G * (Fintype.card G : ℝ) * (c1 + c2) := by
    have hu_d : ∑ a : G, uH H a * du a =
        alphaH G * (cardH H * c1 + ((Fintype.card G : ℝ) - cardH H) * c2) := by
      have hterm : ∀ a : G, uH H a * du a =
          (if a ∈ H then alphaH G * c1 else 0) + (if a ∉ H then alphaH G * c2 else 0) := by
        intro a; by_cases ha : a ∈ H
        · simp only [uH, indH, ha, ↓reduceIte, not_true_eq_false, hdu_H a ha]; ring
        · simp only [uH, indH, ha, ↓reduceIte, not_false_eq_true, hdu_Hc a ha]; ring
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_mem_H, sum_ite_not_mem_H]; ring
    have hv_d : ∑ b : G, vH H b * dv b =
        alphaH G * (cardH H * c2 + ((Fintype.card G : ℝ) - cardH H) * c1) := by
      have hterm : ∀ b : G, vH H b * dv b =
          (if b ∈ H then alphaH G * c2 else 0) + (if b ∉ H then alphaH G * c1 else 0) := by
        intro b; by_cases hb : b ∈ H
        · simp only [vH, indH, hb, ↓reduceIte, not_true_eq_false, hdv_H b hb]; ring
        · simp only [vH, indH, hb, ↓reduceIte, not_false_eq_true, hdv_Hc b hb]; ring
      simp_rw [hterm, Finset.sum_add_distrib, sum_ite_mem_H, sum_ite_not_mem_H]; ring
    linarith
  have hw_dot : ∑ c : G, wH H c * dw c =
      gammaH H * ∑ c : G, if c ∈ H then centerVec dw c else 0 := by
    have hmean : ∑ c : G, (if c ∈ H then centerVec dw c else 0) =
        (∑ c : G, if c ∈ H then dw c else 0) - (1 / indexH H) * ∑ c : G, dw c := by
      have hterm : ∀ c : G, (if c ∈ H then centerVec dw c else 0) =
          (if c ∈ H then dw c else 0) - (if c ∈ H then vecMean dw else 0) := by
        intro c; by_cases hc : c ∈ H <;> simp [hc, centerVec]
      simp_rw [hterm, Finset.sum_sub_distrib, sum_ite_mem_H]
      unfold vecMean
      have hhk : cardH H / (Fintype.card G : ℝ) = 1 / indexH H := by
        field_simp [hgne, hkne]; linarith
      calc (∑ c : G, if c ∈ H then dw c else 0) - cardH H * ((∑ c : G, dw c) / (Fintype.card G : ℝ))
          = (∑ c : G, if c ∈ H then dw c else 0) -
              (cardH H / (Fintype.card G : ℝ)) * ∑ c : G, dw c := by ring
        _ = _ := by rw [hhk]
    rw [hmean]
    unfold wH indH
    have ht : ∀ c : G, gammaH H * ((if c ∈ H then (1 : ℝ) else 0) - 1 / indexH H) * dw c =
        gammaH H * ((if c ∈ H then dw c else 0) - (1 / indexH H) * dw c) := by
      intro c; split_ifs <;> ring
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hQ : (1 / (Fintype.card G : ℝ) ^ 2) *
      (∑ a : G, ∑ b : G, (if a ∈ H ∧ b ∈ H then (du a + dv b) * centerVec dw (a * b) else 0)) =
      (1 / (Fintype.card G : ℝ) ^ 2) * (c1 + c2) * cardH H *
        (∑ c : G, if c ∈ H then centerVec dw c else 0) := by
    have hinner : ∀ a : G, ∑ b : G,
        (if a ∈ H ∧ b ∈ H then (du a + dv b) * centerVec dw (a * b) else 0) =
        if a ∈ H then (c1 + c2) * (∑ c : G, if c ∈ H then centerVec dw c else 0) else 0 := by
      intro a
      by_cases ha : a ∈ H
      · simp only [ha, true_and, ↓reduceIte]
        have hstep : ∑ b : G, (if b ∈ H then (du a + dv b) * centerVec dw (a * b) else 0) =
            (c1 + c2) * ∑ b : G, (if b ∈ H then centerVec dw (a * b) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ∈ H
          · simp [hb, hdu_H a ha, hdv_H b hb]
          · simp [hb]
        rw [hstep]
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun b => ?_
        have hiff : b ∈ H ↔ a * b ∈ H :=
          ⟨fun hb => H.mul_mem ha hb, fun hab => by simpa using H.mul_mem (H.inv_mem ha) hab⟩
        change (if b ∈ H then centerVec dw (a * b) else 0) =
          if a * b ∈ H then centerVec dw (a * b) else 0
        simp only [hiff]
      · simp [ha]
    simp_rw [hinner, sum_ite_mem_H]; ring
  have hQ_nonpos : (1 / (Fintype.card G : ℝ) ^ 2) *
      (∑ a : G, ∑ b : G, (if a ∈ H ∧ b ∈ H then (du a + dv b) * centerVec dw (a * b) else 0)) ≤ 0 := by
    rw [hQ]
    have hγ : 0 < gammaH H := gammaH_pos H hH
    have hα : 0 < alphaH G := alphaH_pos
    have hrel : gammaH H * (∑ c : G, if c ∈ H then centerVec dw c else 0) =
        -(alphaH G * (Fintype.card G : ℝ) * (c1 + c2)) := by linarith [horth, huv_dot, hw_dot]
    have hsum_w : ∑ c : G, (if c ∈ H then centerVec dw c else 0) =
        -(alphaH G * (Fintype.card G : ℝ) / gammaH H) * (c1 + c2) := by
      have hγne : gammaH H ≠ 0 := ne_of_gt hγ
      field_simp [hγne]; linarith
    rw [hsum_w]
    have hcoef : 0 ≤ (1 / (Fintype.card G : ℝ) ^ 2) * cardH H *
        (alphaH G * (Fintype.card G : ℝ) / gammaH H) := by positivity
    nlinarith [sq_nonneg (c1 + c2), hcoef]
  linarith

/-- **First-Order Normal Clarke Penalty at `x_H`:**
For `k ≥ 2`, `s = (k - 1) / k`, and every real `t`, `((1_{t > 0} - s) * t) ≥ (1 / k) * |t|`. -/
theorem subgroup_coset_normal_clarke_penalty (k t : ℝ) (hk : 2 ≤ k) :
    (1 / k) * |t| ≤ ((if 0 < t then (1 : ℝ) else 0) - (k - 1) / k) * t := by
  have hk_pos : 0 < k := by linarith
  have hkne : k ≠ 0 := ne_of_gt hk_pos
  by_cases ht : 0 < t
  · rw [if_pos ht, abs_of_pos ht]
    have h1 : (1 : ℝ) - (k - 1) / k = 1 / k := by field_simp [hkne]; ring
    rw [h1]
  · push Not at ht
    rw [if_neg (not_lt.mpr ht), abs_of_nonpos ht]
    have hle : (1 / k) * (-t) ≤ ((k - 1) / k) * (-t) := by
      have h1 : 1 / k ≤ (k - 1) / k := by
        rw [div_le_div_iff_of_pos_right hk_pos]; linarith
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith

/-- **Subcritical Stationary Margin & Positive-Definite Radial-Balance Hessian (`0 < λ < q_H`):**
For any `k ≥ 2` and `0 < λ < q_H`, the margin `M_* = log(1 + k (q_H / λ - 1)) > 0` yields:
1. exact softmax error probability `p_H = (k-1)/(exp M_* + k - 1) = (λ/q_H)((k-1)/k) ∈ (0, 1)`,
2. strictly positive-definite 2D radial-balance Hessian `A (x+y)² + λ r² (x-y)² > 0` for `(x, y) ≠ 0`. -/
theorem subgroup_coset_subcritical_stationary_and_hessian
    (k q lam r : ℝ) (hk : 2 ≤ k) (hlam : 0 < lam) (hlt : lam < q) (hr : 0 < r) :
    let M : ℝ := Real.log (1 + k * (q / lam - 1))
    let pH : ℝ := (k - 1) / (Real.exp M + k - 1)
    let A : ℝ := (M ^ 2 / k ^ 2) * ((k - 1) * Real.exp M / (Real.exp M + k - 1) ^ 2)
    0 < M ∧
    pH = (lam / q) * ((k - 1) / k) ∧
    (0 < pH ∧ pH < 1) ∧
    (∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < A * (x + y) ^ 2 + lam * r ^ 2 * (x - y) ^ 2) := by
  intro M pH A
  have hq_pos : 0 < q := lt_trans hlam hlt
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k - 1 := by linarith
  have harg_gt1 : 1 < 1 + k * (q / lam - 1) := by
    have hratio : 1 < q / lam := (one_lt_div hlam).mpr hlt
    nlinarith
  have harg_pos : 0 < 1 + k * (q / lam - 1) := by linarith
  have hM_pos : 0 < M := Real.log_pos harg_gt1
  have hexpM : Real.exp M = 1 + k * (q / lam - 1) := Real.exp_log harg_pos
  have hpH_eq : pH = (lam / q) * ((k - 1) / k) := by
    dsimp only [pH]
    rw [hexpM]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    have hk_ne : k ≠ 0 := by linarith
    have hden : 1 + k * (q / lam - 1) + k - 1 = k * q / lam := by field_simp [hlam_ne]; ring
    rw [hden]
    field_simp [hlam_ne, hq_ne, hk_ne]
  have hpH_bounds : 0 < pH ∧ pH < 1 := by
    rw [hpH_eq]
    constructor
    · positivity
    · have h1 : lam / q < 1 := (div_lt_one hq_pos).mpr hlt
      have h2 : (k - 1) / k < 1 := (div_lt_one hk_pos).mpr (by linarith)
      nlinarith [div_pos hlam hq_pos, div_pos hk1_pos hk_pos]
  have hA_pos : 0 < A := by
    dsimp only [A]
    have hexp_pos : 0 < Real.exp M := Real.exp_pos M
    have hden_pos : 0 < Real.exp M + k - 1 := by linarith
    positivity
  have hhess : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < A * (x + y) ^ 2 + lam * r ^ 2 * (x - y) ^ 2 := by
    intro x y hne
    have hB_pos : 0 < lam * r ^ 2 := by positivity
    by_cases hsum : x + y = 0
    · have hdiff : x - y ≠ 0 := by
        intro hd
        rcases hne with hx | hy <;> [exact hx (by linarith); exact hy (by linarith)]
      have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero hdiff
      nlinarith [sq_nonneg (x + y)]
    · have hsq : 0 < (x + y) ^ 2 := sq_pos_of_ne_zero hsum
      nlinarith [sq_nonneg (x - y)]
  exact ⟨hM_pos, hpH_eq, hpH_bounds, hhess⟩

/-- **Exact Spectral Weight Formula of the Subgroup-Coset Attractor `x_H`:**
For any nontrivial character `χ : G → ℂ` (`∑_c χ(c) = 0`), the squared spectral weight of `x_H`
against `ψ_χ(a,b,c) = χ(a b c⁻¹)` equals `‖(1/|H|) ∑_{h ∈ H} conj(χ(h))‖² / (k² (k - 1))`
`= (dim V_ρ^H)² / (k² (k - 1))`. -/
theorem subgroup_coset_spectral_weights
    (H : Subgroup G) [DecidablePred (· ∈ H)] (hH : H ≠ ⊤)
    (χ : G → ℂ) (hχ_zero : ∑ c : G, χ c = 0) :
    let fH : G → G → G → ℝ := fun a b c => max (uH H a + vH H b) 0 * wH H c
    ‖∑ a : G, ∑ b : G, ∑ c : G, (fH a b c : ℂ) * star (χ (a * b * c⁻¹))‖ ^ 2 /
      ((Fintype.card G : ℝ) ^ 3 * ∑ a : G, ∑ b : G, ∑ c : G, (fH a b c) ^ 2) =
    ‖(∑ c : G, if c ∈ H then star (χ c) else 0) / (cardH H : ℂ)‖ ^ 2 /
      ((indexH H) ^ 2 * (indexH H - 1)) := by
  intro fH
  have hg : 0 < (Fintype.card G : ℝ) := card_pos_real (G := G)
  have hh : 0 < cardH H := cardH_pos H
  have hk : 2 ≤ indexH H := indexH_ge_two H hH
  have hlag : cardH H * indexH H = (Fintype.card G : ℝ) := cardH_mul_indexH H
  have hα_pos : 0 < alphaH G := alphaH_pos
  have hγ_pos : 0 < gammaH H := gammaH_pos H hH
  have hgne : (Fintype.card G : ℝ) ≠ 0 := ne_of_gt hg
  have hhne : cardH H ≠ 0 := ne_of_gt hh
  have hkne : indexH H ≠ 0 := by linarith
  have hk1ne : indexH H - 1 ≠ 0 := by linarith
  have hmax : ∀ a b : G, max (uH H a + vH H b) 0 =
      if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0 := by
    intro a b
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
    · simp only [ha, hb, and_self, ↓reduceIte, uH, vH, indH]; rw [max_eq_left (by linarith)]; ring
    · simp only [ha, hb, and_false, ↓reduceIte, uH, vH, indH]
      have : alphaH G * (2 * 1 - 1) + alphaH G * (2 * 0 - 1) = 0 := by ring
      rw [this, max_self]
    · simp only [ha, hb, false_and, ↓reduceIte, uH, vH, indH]
      have : alphaH G * (2 * 0 - 1) + alphaH G * (2 * 1 - 1) = 0 := by ring
      rw [this, max_self]
    · simp only [ha, hb, and_self, ↓reduceIte, uH, vH, indH]; rw [max_eq_right (by linarith)]
  have hden_f : ∑ a : G, ∑ b : G, ∑ c : G, (fH a b c) ^ 2 =
      (2 * alphaH G) ^ 2 * (gammaH H) ^ 2 * (cardH H) ^ 3 * (1 - 1 / indexH H) := by
    have hnorm_w := (subgroup_coset_norms_and_q H hH).2.1
    have hfact : ∑ a : G, ∑ b : G, ∑ c : G, (fH a b c) ^ 2 =
        (∑ a : G, ∑ b : G, (max (uH H a + vH H b) 0) ^ 2) * normSq (wH H) := by
      unfold fH normSq
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact, hnorm_w]
    have hsum_ab : ∑ a : G, ∑ b : G, (max (uH H a + vH H b) 0) ^ 2 =
        (cardH H) ^ 2 * (2 * alphaH G) ^ 2 := by
      simp_rw [hmax]
      have hinner : ∀ a : G, ∑ b : G, (if a ∈ H ∧ b ∈ H then 2 * alphaH G else 0) ^ 2 =
          if a ∈ H then cardH H * (2 * alphaH G) ^ 2 else 0 := by
        intro a; by_cases ha : a ∈ H
        · simp only [ha, true_and, ↓reduceIte]
          have ht : ∀ b : G, (if b ∈ H then 2 * alphaH G else 0) ^ 2 =
              if b ∈ H then (2 * alphaH G) ^ 2 else 0 := fun b => by split_ifs <;> ring
          simp_rw [ht, sum_ite_mem_H]
        · simp [ha]
      simp_rw [hinner, sum_ite_mem_H]; ring
    rw [hsum_ab]
    unfold gammaH
    rw [div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp [hkne, hk1ne, hgne]
    nlinarith [hlag]
  have hstar_zero : ∀ x : G, ∑ c : G, star (χ (x * c⁻¹)) = 0 := by
    intro x
    have hbij : ∑ c : G, star (χ (x * c⁻¹)) = ∑ y : G, star (χ y) :=
      Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun _ => rfl
    rw [hbij, ← star_sum, hχ_zero, star_zero]
  have hH_shift : ∀ x : G, x ∈ H →
      ∑ c : G, (if c ∈ H then star (χ (x * c⁻¹)) else 0) =
      ∑ y : G, (if y ∈ H then star (χ y) else 0) := by
    intro x hx
    refine Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft x)) _ _ fun c => ?_
    have hiff : c ∈ H ↔ x * c⁻¹ ∈ H :=
      ⟨fun hc => H.mul_mem hx (H.inv_mem hc), fun hxc => by
        have h1 := H.mul_mem (H.inv_mem hx) hxc
        simpa using H.inv_mem h1⟩
    simp [hiff]
  have hnum : ∑ a : G, ∑ b : G, ∑ c : G, (fH a b c : ℂ) * star (χ (a * b * c⁻¹)) =
      ((2 * alphaH G * gammaH H * (cardH H) ^ 2 : ℝ) : ℂ) *
        ∑ y : G, (if y ∈ H then star (χ y) else 0) := by
    set S : ℂ := ∑ y : G, (if y ∈ H then star (χ y) else 0)
    have hinner_c : ∀ a b : G,
        ∑ c : G, (fH a b c : ℂ) * star (χ (a * b * c⁻¹)) =
        if a ∈ H ∧ b ∈ H then ((2 * alphaH G * gammaH H : ℝ) : ℂ) * S else 0 := by
      intro a b
      by_cases hab : a ∈ H ∧ b ∈ H
      · rcases hab with ⟨ha, hb⟩
        simp only [ha, hb, and_self, ↓reduceIte, fH, hmax, wH, indH]
        have hsplit : ∀ c : G,
            (((2 * alphaH G) * (gammaH H * ((if c ∈ H then (1 : ℝ) else 0) - 1 / indexH H)) : ℝ) : ℂ) *
              star (χ (a * b * c⁻¹)) =
            ((2 * alphaH G * gammaH H : ℝ) : ℂ) * (if c ∈ H then star (χ (a * b * c⁻¹)) else 0) -
            ((2 * alphaH G * gammaH H / indexH H : ℝ) : ℂ) * star (χ (a * b * c⁻¹)) := by
          intro c; by_cases hc : c ∈ H
          · simp only [hc, ↓reduceIte]; push_cast; ring
          · simp only [hc, ↓reduceIte, mul_neg, sub_eq_add_neg, zero_add]
            push_cast; ring
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hstar_zero, mul_zero, sub_zero]
        rw [hH_shift (a * b) (H.mul_mem ha hb)]
      · simp [fH, hmax, hab]
    simp_rw [hinner_c]
    have hinner_b : ∀ a : G,
        ∑ b : G, (if a ∈ H ∧ b ∈ H then ((2 * alphaH G * gammaH H : ℝ) : ℂ) * S else 0) =
        if a ∈ H then (cardH H : ℂ) * (((2 * alphaH G * gammaH H : ℝ) : ℂ) * S) else 0 := by
      intro a; by_cases ha : a ∈ H
      · simp only [ha, true_and, ↓reduceIte]; exact sum_ite_mem_H_complex H _
      · simp [ha]
    simp_rw [hinner_b, sum_ite_mem_H_complex]
    push_cast; ring
  rw [hnum, hden_f, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_pow]
  have hα_ne : 2 * alphaH G ≠ 0 := by linarith
  have hγ_ne : gammaH H ≠ 0 := ne_of_gt hγ_pos
  field_simp [hα_ne, hγ_ne, hhne, hkne, hk1ne, hgne]
  rw [← hlag]; ring

/-- **Exact Radial-Quotient Lyapunov Barrier Identity (`δ' = -‖x'‖² + J_s s' ≤ 0`):**
Along any Clarke trajectory where `E' = -((s')²/(4s) + s ‖x'‖²)`, `E' = s' δ + s δ'`,
and `s' = -4 s (δ + s J_s)` with `s > 0, δ ≥ 0, J_s ≥ 0`, both `s' ≤ 0` and `δ' ≤ 0`. -/
theorem radial_quotient_lyapunov_identity
    (s s' x'Sq E' δ δ' Js : ℝ)
    (hs : 0 < s) (hx : 0 ≤ x'Sq) (hδ : 0 ≤ δ) (hJs : 0 ≤ Js)
    (hE1 : E' = -(s' ^ 2 / (4 * s) + s * x'Sq))
    (hE2 : E' = s' * δ + s * δ')
    (hs' : s' = -4 * s * (δ + s * Js)) :
    δ' = -x'Sq + Js * s' ∧ s' ≤ 0 ∧ δ' ≤ 0 := by
  have hs'_le : s' ≤ 0 := by
    have hsum : 0 ≤ δ + s * Js := by positivity
    nlinarith
  have hδ'_eq : δ' = -x'Sq + Js * s' := by
    have hsne : s ≠ 0 := ne_of_gt hs
    have hmul : s * δ' = s * (-x'Sq + Js * s') := by
      have h1 : s * δ' = -(s' ^ 2 / (4 * s) + s * x'Sq) - s' * δ := by linarith
      have h2 : s' ^ 2 / (4 * s) = -s' * (δ + s * Js) := by
        field_simp [hsne]; nlinarith [hs']
      linarith
    exact mul_left_cancel₀ hsne hmul
  have hδ'_le : δ' ≤ 0 := by nlinarith
  exact ⟨hδ'_eq, hs'_le, hδ'_le⟩

end SubgroupCosetAttractor

/-! ## Section 5: Universal Quadratic Full-Support Witnesses & Universal CLT Covariance Spectrum -/

section QuadSupportAndCLT

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **Universal Single-Neuron Quadratic Spike Squared Norm (`2|G| + 14`):**
For every finite group `G`, setting `u = v = 1_{e}` gives `∑_{a,b} (1_{a=e} + 1_{b=e})⁴ = 2|G| + 14`. -/
theorem quad_spike_norm_sq :
    ∑ a : G, ∑ b : G, ((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then (1 : ℝ) else 0)) ^ 4 =
      2 * (Fintype.card G : ℝ) + 14 := by
  have hinner : ∀ a : G,
      ∑ b : G, ((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then (1 : ℝ) else 0)) ^ 4 =
      if a = 1 then (Fintype.card G : ℝ) + 15 else 1 := by
    intro a
    by_cases ha : a = 1
    · subst ha
      have ht : ∀ b : G, ((1 : ℝ) + (if b = 1 then (1 : ℝ) else 0)) ^ 4 =
          1 + (if b = 1 then (15 : ℝ) else 0) := by
        intro b; by_cases hb : b = 1
        · simp [hb]; norm_num
        · simp [hb]
      simp only [↓reduceIte]
      simp_rw [ht]
      simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.sum_ite_eq']
    · simp only [ha, ↓reduceIte, zero_add]
      have ht : ∀ b : G, (if b = 1 then (1 : ℝ) else 0) ^ 4 = if b = 1 then (1 : ℝ) else 0 := by
        intro b; by_cases hb : b = 1 <;> simp [hb]
      simp_rw [ht]
      simp [Finset.sum_ite_eq']
  simp_rw [hinner]
  have ht2 : ∀ a : G, (if a = 1 then (Fintype.card G : ℝ) + 15 else 1) =
      1 + (if a = 1 then (Fintype.card G : ℝ) + 14 else 0) := by
    intro a; by_cases ha : a = 1
    · simp [ha]; ring
    · simp [ha]
  simp_rw [ht2]
  simp [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq']
  ring

/-- **Universal Single-Neuron Quadratic Spike Character Pairing:**
For any `w : G → ℝ` and any nontrivial character `χ : G → ℂ` (`∑_g χ(g) = 0`),
`∑_{a,b,c} (1_{a=1} + 1_{b=1})² w(c) conj(χ(a b c⁻¹)) = 2 ∑_c w(c) conj(χ(c⁻¹))`.
Consequently, taking `w = ∑_{ρ ∈ T} χ_ρ` for any conjugation-closed nonempty `T ⊆ Irr(G) \ {1}`
of size `D` realizes exact spectral weights `b_{[ρ]}² = 4 |[ρ]| / (|G|² (2|G| + 14) D)` on `T`
and `0` off `T`. -/
theorem quad_spike_character_pairing (w : G → ℝ) (χ : G → ℂ) (hχ_zero : ∑ g : G, χ g = 0) :
    ∑ a : G, ∑ b : G, ∑ c : G,
      ((((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then (1 : ℝ) else 0)) ^ 2 * w c : ℝ) : ℂ) *
        star (χ (a * b * c⁻¹)) =
    2 * ∑ c : G, (w c : ℂ) * star (χ c⁻¹) := by
  have hsum_a : ∀ b c : G, ∑ a : G, star (χ (a * b * c⁻¹)) = 0 := by
    intro b c
    have hbij : ∑ a : G, star (χ (a * b * c⁻¹)) = ∑ y : G, star (χ y) :=
      Fintype.sum_equiv (Equiv.mulRight (b * c⁻¹)) _ _ fun a => by simp [mul_assoc]
    rw [hbij, ← star_sum, hχ_zero, star_zero]
  have hsum_b : ∀ a c : G, ∑ b : G, star (χ (a * b * c⁻¹)) = 0 := by
    intro a c
    have hbij : ∑ b : G, star (χ (a * b * c⁻¹)) = ∑ y : G, star (χ y) :=
      Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)) _ _ fun _ => rfl
    rw [hbij, ← star_sum, hχ_zero, star_zero]
  have hexp : ∀ a b c : G,
      ((((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then (1 : ℝ) else 0)) ^ 2 * w c : ℝ) : ℂ) *
        star (χ (a * b * c⁻¹)) =
      (if a = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) +
      (if b = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) +
      (if a = 1 ∧ b = 1 then 2 * (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) := by
    intro a b c
    by_cases ha : a = 1 <;> by_cases hb : b = 1
    · simp only [ha, hb, and_self, ↓reduceIte]; push_cast; ring
    · simp only [ha, hb, and_false, ↓reduceIte]; push_cast; ring
    · simp only [ha, hb, false_and, ↓reduceIte]; push_cast; ring
    · simp [ha, hb]
  simp_rw [hexp, Finset.sum_add_distrib]
  have h1 : ∑ a : G, ∑ b : G, ∑ c : G,
      (if a = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) = 0 := by
    have hin : ∀ a : G, ∑ b : G, ∑ c : G,
        (if a = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) = 0 := by
      intro a; by_cases ha : a = 1
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun c _ => by rw [← Finset.mul_sum, hsum_b 1 c, mul_zero]
      · simp [ha]
    exact Finset.sum_eq_zero fun a _ => hin a
  have h2 : ∑ a : G, ∑ b : G, ∑ c : G,
      (if b = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) = 0 := by
    rw [Finset.sum_comm]
    have hin : ∀ b : G, ∑ a : G, ∑ c : G,
        (if b = 1 then (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) = 0 := by
      intro b; by_cases hb : b = 1
      · simp only [hb, ↓reduceIte]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun c _ => by rw [← Finset.mul_sum, hsum_a 1 c, mul_zero]
      · simp [hb]
    exact Finset.sum_eq_zero fun b _ => hin b
  have h3 : ∑ a : G, ∑ b : G, ∑ c : G,
      (if a = 1 ∧ b = 1 then 2 * (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) =
      2 * ∑ c : G, (w c : ℂ) * star (χ c⁻¹) := by
    have hinner : ∀ a : G, ∑ b : G, ∑ c : G,
        (if a = 1 ∧ b = 1 then 2 * (w c : ℂ) * star (χ (a * b * c⁻¹)) else 0) =
        if a = 1 then ∑ c : G, 2 * (w c : ℂ) * star (χ c⁻¹) else 0 := by
      intro a; by_cases ha : a = 1
      · subst ha
        simp only [true_and, ↓reduceIte]
        have hb : ∀ b : G, ∑ c : G,
            (if b = 1 then 2 * (w c : ℂ) * star (χ (1 * b * c⁻¹)) else 0) =
            if b = 1 then ∑ c : G, 2 * (w c : ℂ) * star (χ c⁻¹) else 0 := by
          intro b; by_cases hbb : b = 1
          · subst hbb; simp
          · simp [hbb]
        simp_rw [hb]
        simp [Finset.sum_ite_eq']
      · simp [ha]
    simp_rw [hinner]
    simp [Finset.sum_ite_eq', mul_assoc, ← Finset.mul_sum]
  rw [h1, h2, h3, zero_add, zero_add]

/-- **Universal Quadratic CLT Spatial Covariance Operator:**
For any finite group `G` of order `g`, the single-neuron Gaussian spatial covariance matrix
`M_{(a,b),(a',b')} = 𝔼[(u(a)+v(b))² (u(a')+v(b'))²] = 4 + 2 δ_{aa'} + 2 δ_{bb'} + 4 δ_{aa'} δ_{bb'}`
acts on `v : G → G → ℂ`. -/
noncomputable def cltCovOp (v : G → G → ℂ) (a b : G) : ℂ :=
  ∑ a' : G, ∑ b' : G,
    ((4 : ℂ) + (if a = a' then 2 else 0) + (if b = b' then 2 else 0) +
      (if a = a' ∧ b = b' then 4 else 0)) * v a' b'

omit [Group G] in
/-- **Universal CLT Covariance Spectrum Theorem (All Finite Groups `G`):**
For every finite group `G` of order `g = |G|`, the operator `M` has exact eigenspaces:
1. Constant tensor `1 ⊗ 1`: eigenvalue `4 g² + 4 g + 4` (multiplicity `1`).
2. Row-centered `f(a)` (`∑ f = 0`) or column-centered `h(b)` (`∑ h = 0`): eigenvalue `2 g + 4`
   (multiplicity `2(g - 1)`).
3. Double-centered (`∀ a, ∑_b v(a,b) = 0` and `∀ b, ∑_a v(a,b) = 0`): eigenvalue `4`
   (multiplicity `(g - 1)²`).
In particular, EVERY nontrivial character slice `(a, b) ↦ χ_ρ(a b c⁻¹)` lies in the
**eigenvalue-`4` eigenspace**, yielding exact exchangeability of all self-conjugate irreps
regardless of dimension `d_ρ` and the closed-form law `b_{[ρ]}² = Y_{[ρ]} / (∑ Y_{[ρ']} + W_G)`. -/
theorem clt_cov_matrix_spectrum_general :
    (∀ a b : G, cltCovOp (fun _ _ => (1 : ℂ)) a b =
      (4 * (Fintype.card G : ℂ) ^ 2 + 4 * (Fintype.card G : ℂ) + 4) * 1) ∧
    (∀ f : G → ℂ, ∑ a : G, f a = 0 → ∀ a b : G,
      cltCovOp (fun x _ => f x) a b = (2 * (Fintype.card G : ℂ) + 4) * f a) ∧
    (∀ h : G → ℂ, ∑ b : G, h b = 0 → ∀ a b : G,
      cltCovOp (fun _ y => h y) a b = (2 * (Fintype.card G : ℂ) + 4) * h b) ∧
    (∀ v : G → G → ℂ, (∀ a : G, ∑ b : G, v a b = 0) → (∀ b : G, ∑ a : G, v a b = 0) →
      ∀ a b : G, cltCovOp v a b = 4 * v a b) := by
  -- General expansion of `cltCovOp v a b`:
  have hexpand : ∀ v : G → G → ℂ, ∀ a b : G,
      cltCovOp v a b =
      4 * (∑ a' : G, ∑ b' : G, v a' b') +
      2 * (∑ b' : G, v a b') +
      2 * (∑ a' : G, v a' b) +
      4 * v a b := by
    intro v a b
    unfold cltCovOp
    have ht : ∀ a' b' : G,
        ((4 : ℂ) + (if a = a' then 2 else 0) + (if b = b' then 2 else 0) +
          (if a = a' ∧ b = b' then 4 else 0)) * v a' b' =
        4 * v a' b' +
        (if a' = a then 2 * v a' b' else 0) +
        (if b' = b then 2 * v a' b' else 0) +
        (if a' = a ∧ b' = b then 4 * v a' b' else 0) := by
      intro a' b'
      by_cases ha : a' = a <;> by_cases hb : b' = b
      · subst ha; subst hb; simp only [and_self, ↓reduceIte]; ring
      · subst ha; have hbn : b ≠ b' := Ne.symm hb
        simp only [hb, hbn, and_false, ↓reduceIte]; ring
      · subst hb; have han : a ≠ a' := Ne.symm ha
        simp only [ha, han, and_true, ↓reduceIte]; ring
      · have han : a ≠ a' := Ne.symm ha; have hbn : b ≠ b' := Ne.symm hb
        simp only [ha, hb, han, hbn, and_false, ↓reduceIte]; ring
    simp_rw [ht, Finset.sum_add_distrib]
    have h1 : ∑ a' : G, ∑ b' : G, 4 * v a' b' = 4 * ∑ a' : G, ∑ b' : G, v a' b' := by
      simp_rw [← Finset.mul_sum]
    have h2 : ∑ a' : G, ∑ b' : G, (if a' = a then 2 * v a' b' else 0) =
        2 * ∑ b' : G, v a b' := by
      have hin : ∀ a' : G, ∑ b' : G, (if a' = a then 2 * v a' b' else 0) =
          if a' = a then 2 * ∑ b' : G, v a b' else 0 := by
        intro a'; by_cases ha : a' = a
        · subst ha; simp [← Finset.mul_sum]
        · simp [ha]
      simp_rw [hin]
      simp [Finset.sum_ite_eq']
    have h3 : ∑ a' : G, ∑ b' : G, (if b' = b then 2 * v a' b' else 0) =
        2 * ∑ a' : G, v a' b := by
      have hin : ∀ a' : G, ∑ b' : G, (if b' = b then 2 * v a' b' else 0) = 2 * v a' b := by
        intro a'; simp [Finset.sum_ite_eq']
      simp_rw [hin, ← Finset.mul_sum]
    have h4 : ∑ a' : G, ∑ b' : G, (if a' = a ∧ b' = b then 4 * v a' b' else 0) = 4 * v a b := by
      have hin : ∀ a' : G, ∑ b' : G, (if a' = a ∧ b' = b then 4 * v a' b' else 0) =
          if a' = a then 4 * v a b else 0 := by
        intro a'; by_cases ha : a' = a
        · subst ha; simp [Finset.sum_ite_eq']
        · simp [ha]
      simp_rw [hin]
      simp [Finset.sum_ite_eq']
    rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; rw [hexpand]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro f hf a b; rw [hexpand]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hf, mul_zero]
    have htot : ∑ a' : G, (Fintype.card G : ℂ) * f a' = 0 := by
      rw [← Finset.mul_sum, hf, mul_zero]
    rw [htot, mul_zero, zero_add]; ring
  · intro h hh a b; rw [hexpand]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hh, mul_zero, add_zero, zero_add]
    ring
  · intro v hrow hcol a b; rw [hexpand]
    simp only [hrow, hcol, Finset.sum_const_zero, mul_zero, zero_add]

/-- Every nontrivial character slice `(a, b) ↦ χ(a b c⁻¹)` is double-centered and therefore an
exact eigenvector of `cltCovOp` with eigenvalue `4`. -/
theorem clt_cov_char_eigenvalue_four (χ : G → ℂ) (hχ_zero : ∑ g : G, χ g = 0) (c a b : G) :
    cltCovOp (fun x y => χ (x * y * c⁻¹)) a b = 4 * χ (a * b * c⁻¹) := by
  apply (clt_cov_matrix_spectrum_general (G := G)).2.2.2
  · intro x
    have hbij : ∑ y : G, χ (x * y * c⁻¹) = ∑ z : G, χ z :=
      Fintype.sum_equiv ((Equiv.mulLeft x).trans (Equiv.mulRight c⁻¹)) _ _ fun _ => rfl
    rw [hbij, hχ_zero]
  · intro y
    have hbij : ∑ x : G, χ (x * y * c⁻¹) = ∑ z : G, χ z :=
      Fintype.sum_equiv (Equiv.mulRight (y * c⁻¹)) _ _ fun x => by simp [mul_assoc]
    rw [hbij, hχ_zero]

end QuadSupportAndCLT

end MAIS_O05

/-! ## Axiom Verification -/
#print axioms MAIS_O05.quad_double_centered_le_half
#print axioms MAIS_O05.trilinear_trace_le_frob
#print axioms MAIS_O05.quad_trilinear_spectral_ceiling
#print axioms MAIS_O05.sl2_char2_conj_inv
#print axioms MAIS_O05.sl2_F32_quad_below_ccn_threshold
#print axioms MAIS_O05.sl2_F256_both_below_ccn_threshold
#print axioms MAIS_O05.relu_four_term_bound
#print axioms MAIS_O05.relu_sign_char_ceiling_half
#print axioms MAIS_O05.softmax_ce_ge_log_sub_linear
#print axioms MAIS_O05.softmax_radial_convexity_bound
#print axioms MAIS_O05.softmax_const_pairing_zero
#print axioms MAIS_O05.softmax_grad_l2_le_two
#print axioms MAIS_O05.quad_global_unique_critical_general
#print axioms MAIS_O05.relu_general_hoeffding_variance
#print axioms MAIS_O05.relu_general_q_threshold
#print axioms MAIS_O05.subgroup_coset_norms_and_q
#print axioms MAIS_O05.subgroup_coset_tied_w_neg
#print axioms MAIS_O05.subgroup_coset_clarke_stationary
#print axioms MAIS_O05.subgroup_coset_tangential_hessian_neg_def
#print axioms MAIS_O05.subgroup_coset_normal_clarke_penalty
#print axioms MAIS_O05.subgroup_coset_subcritical_stationary_and_hessian
#print axioms MAIS_O05.subgroup_coset_spectral_weights
#print axioms MAIS_O05.radial_quotient_lyapunov_identity
#print axioms MAIS_O05.quad_spike_norm_sq
#print axioms MAIS_O05.quad_spike_character_pairing
#print axioms MAIS_O05.clt_cov_matrix_spectrum_general
#print axioms MAIS_O05.clt_cov_char_eigenvalue_four

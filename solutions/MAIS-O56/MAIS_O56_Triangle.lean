/-
MAIS-O56 (Part 1): The 6-neuron Equilateral Triangle Trap for S_3.
Exact algebraic, representation-theoretic, margin, KKT, critical-manifold,
and equivariance theorems for the 4-torus family PhiTri(α, t0, t1, t2) in width 6.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O56_Triangle

/-! ## 1. The group S_3, its multiplication table, and irreducible characters -/

/-- Explicit indexing of `S_3` by `Fin 6`:
  0 = id, 1 = (0 1 2), 2 = (0 2 1), 3 = (0 1), 4 = (1 2), 5 = (0 2). -/
def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 4 | 2, 4 => 5 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 0 | 3, 4 => 1 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 5 | 4, 2 => 3 | 4, 3 => 2 | 4, 4 => 0 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def inv6 : Fin 6 → Fin 6
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5

def toPerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1
  | 2 => Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2
  | 3 => Equiv.swap (0 : Fin 3) 1
  | 4 => Equiv.swap (1 : Fin 3) 2
  | 5 => Equiv.swap (0 : Fin 3) 2

theorem toPerm_mul (a b : Fin 6) : toPerm (mul6 a b) = toPerm a * toPerm b := by
  fin_cases a <;> fin_cases b <;> decide

theorem toPerm_inv (a : Fin 6) : toPerm (inv6 a) = (toPerm a)⁻¹ := by
  fin_cases a <;> decide

theorem toPerm_bijective : Function.Bijective toPerm := by
  have hinj : Function.Injective toPerm := by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  refine ⟨hinj, ?_⟩
  have hcard : Fintype.card (Fin 6) = Fintype.card (Equiv.Perm (Fin 3)) := by decide
  exact (Fintype.bijective_iff_injective_and_card toPerm).mpr ⟨hinj, hcard⟩ |>.2

theorem mul6_assoc (a b c : Fin 6) : mul6 (mul6 a b) c = mul6 a (mul6 b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem mul6_inv_left (a : Fin 6) : mul6 (inv6 a) a = 0 := by
  fin_cases a <;> decide

theorem mul6_inv_right (a : Fin 6) : mul6 a (inv6 a) = 0 := by
  fin_cases a <;> decide

/-- Sign character χ_sgn : S_3 → {±1}. -/
def chiSgn : Fin 6 → ℝ
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1 | 5 => -1

/-- Standard 2D character χ_std : S_3 → {2, -1, 0}. -/
def chiStd : Fin 6 → ℝ
  | 0 => 2 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 0

/-- Class-function character templates ψ_ρ(a,b,c) = χ_ρ(a b c⁻¹). -/
def psiSgn (a b c : Fin 6) : ℝ := chiSgn (mul6 (mul6 a b) (inv6 c))
def psiStd (a b c : Fin 6) : ℝ := chiStd (mul6 (mul6 a b) (inv6 c))

private def chiSgnZ : Fin 6 → Int
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1 | 5 => -1

private def chiStdZ : Fin 6 → Int
  | 0 => 2 | 1 => -1 | 2 => -1 | 3 => 0 | 4 => 0 | 5 => 0

private lemma chiSgn_eq_cast (g : Fin 6) : chiSgn g = (chiSgnZ g : ℝ) := by
  fin_cases g <;> simp [chiSgn, chiSgnZ]

private lemma chiStd_eq_cast (g : Fin 6) : chiStd g = (chiStdZ g : ℝ) := by
  fin_cases g <;> simp [chiStd, chiStdZ]

theorem psiSgn_norm_sq : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (psiSgn a b c) ^ 2 = 216 := by
  have hZ : (∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (chiSgnZ (mul6 (mul6 a b) (inv6 c))) ^ 2) = 216 := by decide
  have hcast : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (psiSgn a b c) ^ 2 =
      ((∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (chiSgnZ (mul6 (mul6 a b) (inv6 c))) ^ 2 : Int) : ℝ) := by
    simp only [psiSgn, chiSgn_eq_cast]; push_cast; rfl
  rw [hcast, hZ]; norm_num

theorem psiStd_norm_sq : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (psiStd a b c) ^ 2 = 216 := by
  have hZ : (∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (chiStdZ (mul6 (mul6 a b) (inv6 c))) ^ 2) = 216 := by decide
  have hcast : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (psiStd a b c) ^ 2 =
      ((∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (chiStdZ (mul6 (mul6 a b) (inv6 c))) ^ 2 : Int) : ℝ) := by
    simp only [psiStd, chiStd_eq_cast]; push_cast; rfl
  rw [hcast, hZ]; norm_num

theorem psi_orthog : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, psiSgn a b c * psiStd a b c = 0 := by
  have hZ : (∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      chiSgnZ (mul6 (mul6 a b) (inv6 c)) * chiStdZ (mul6 (mul6 a b) (inv6 c))) = 0 := by decide
  have hcast : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, psiSgn a b c * psiStd a b c =
      ((∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        chiSgnZ (mul6 (mul6 a b) (inv6 c)) * chiStdZ (mul6 (mul6 a b) (inv6 c)) : Int) : ℝ) := by
    simp only [psiSgn, psiStd, chiSgn_eq_cast, chiStd_eq_cast]; push_cast; rfl
  rw [hcast, hZ]; norm_num

/-! ## 2. Exact real orthogonal standard representation ρ : S_3 → O(2) -/

/-- Matrix entries ρ(g)_{i,j} in the orthonormal basis
  e₁ = (1, -1, 0)/√2, e₂ = (1, 1, -2)/√6 of {x ∈ ℝ³ : ∑ x_i = 0}. -/
def rho (g : Fin 6) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => match g with
    | 0 => 1 | 1 => -1/2 | 2 => -1/2 | 3 => -1 | 4 => 1/2 | 5 => 1/2
  | 0, 1 => match g with
    | 0 => 0 | 1 => -Real.sqrt 3 / 2 | 2 => Real.sqrt 3 / 2
    | 3 => 0 | 4 => Real.sqrt 3 / 2 | 5 => -Real.sqrt 3 / 2
  | 1, 0 => match g with
    | 0 => 0 | 1 => Real.sqrt 3 / 2 | 2 => -Real.sqrt 3 / 2
    | 3 => 0 | 4 => Real.sqrt 3 / 2 | 5 => -Real.sqrt 3 / 2
  | 1, 1 => match g with
    | 0 => 1 | 1 => -1/2 | 2 => -1/2 | 3 => 1 | 4 => -1/2 | 5 => -1/2

private lemma sq_sqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma mul_sqrt3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- Exact `2 * ρ(g)_{i,j} = a + b √3` integer encoding for instant kernel verification. -/
private def rhoZ (g : Fin 6) : Fin 2 → Fin 2 → Int × Int
  | 0, 0 => match g with | 0 => (2, 0) | 1 => (-1, 0) | 2 => (-1, 0) | 3 => (-2, 0) | 4 => (1, 0) | 5 => (1, 0)
  | 0, 1 => match g with | 0 => (0, 0) | 1 => (0, -1) | 2 => (0, 1) | 3 => (0, 0) | 4 => (0, 1) | 5 => (0, -1)
  | 1, 0 => match g with | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, -1) | 3 => (0, 0) | 4 => (0, 1) | 5 => (0, -1)
  | 1, 1 => match g with | 0 => (2, 0) | 1 => (-1, 0) | 2 => (-1, 0) | 3 => (2, 0) | 4 => (-1, 0) | 5 => (-1, 0)

private def z3Mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def z3Add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
private def z3Eval (x : Int × Int) : ℝ := (x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 3

private lemma rho_eq_z3 (g : Fin 6) (i j : Fin 2) : rho g i j = z3Eval (rhoZ g i j) / 2 := by
  fin_cases g <;> fin_cases i <;> fin_cases j <;> simp [rho, rhoZ, z3Eval]

private lemma z3Eval_mul (x y : Int × Int) : z3Eval x * z3Eval y = z3Eval (z3Mul x y) := by
  have h3 := sq_sqrt3
  simp only [z3Eval, z3Mul]; push_cast
  linear_combination (x.2 : ℝ) * (y.2 : ℝ) * h3

private lemma z3Eval_add (x y : Int × Int) : z3Eval x + z3Eval y = z3Eval (z3Add x y) := by
  simp only [z3Eval, z3Add]; push_cast; ring

theorem rho_mul (a b : Fin 6) (i j : Fin 2) :
    ∑ k : Fin 2, rho a i k * rho b k j = rho (mul6 a b) i j := by
  have hZ : ∀ a b : Fin 6, ∀ i j : Fin 2,
      z3Add (z3Mul (rhoZ a i 0) (rhoZ b 0 j)) (z3Mul (rhoZ a i 1) (rhoZ b 1 j)) =
      (2 * (rhoZ (mul6 a b) i j).1, 2 * (rhoZ (mul6 a b) i j).2) := by decide
  simp only [Fin.sum_univ_two, rho_eq_z3]
  have h1 : z3Eval (rhoZ a i 0) / 2 * (z3Eval (rhoZ b 0 j) / 2) +
            z3Eval (rhoZ a i 1) / 2 * (z3Eval (rhoZ b 1 j) / 2) =
      z3Eval (z3Add (z3Mul (rhoZ a i 0) (rhoZ b 0 j)) (z3Mul (rhoZ a i 1) (rhoZ b 1 j))) / 4 := by
    rw [← z3Eval_add, ← z3Eval_mul, ← z3Eval_mul]; ring
  rw [h1, hZ a b i j]
  simp only [z3Eval]; push_cast; ring

theorem rho_orthog (g : Fin 6) (i j : Fin 2) :
    ∑ k : Fin 2, rho g i k * rho g j k = if i = j then 1 else 0 := by
  have hZ : ∀ g : Fin 6, ∀ i j : Fin 2,
      z3Add (z3Mul (rhoZ g i 0) (rhoZ g j 0)) (z3Mul (rhoZ g i 1) (rhoZ g j 1)) =
      if i = j then (4, 0) else (0, 0) := by decide
  simp only [Fin.sum_univ_two, rho_eq_z3]
  have h1 : z3Eval (rhoZ g i 0) / 2 * (z3Eval (rhoZ g j 0) / 2) +
            z3Eval (rhoZ g i 1) / 2 * (z3Eval (rhoZ g j 1) / 2) =
      z3Eval (z3Add (z3Mul (rhoZ g i 0) (rhoZ g j 0)) (z3Mul (rhoZ g i 1) (rhoZ g j 1))) / 4 := by
    rw [← z3Eval_add, ← z3Eval_mul, ← z3Eval_mul]; ring
  rw [h1, hZ g i j]
  split_ifs <;> simp [z3Eval]

theorem rho_inv (g : Fin 6) (i j : Fin 2) : rho (inv6 g) i j = rho g j i := by
  have hZ : ∀ g : Fin 6, ∀ i j : Fin 2, rhoZ (inv6 g) i j = rhoZ g j i := by decide
  simp only [rho_eq_z3, hZ]

theorem rho_trace_eq_chiStd (g : Fin 6) : rho g 0 0 + rho g 1 1 = chiStd g := by
  fin_cases g <;> simp [rho, chiStd] <;> ring

theorem schur_orthog (i j k l : Fin 2) :
    ∑ g : Fin 6, rho g i j * rho g k l = if i = k ∧ j = l then 3 else 0 := by
  have hZ : ∀ i j k l : Fin 2,
      z3Add (z3Add (z3Add (z3Mul (rhoZ 0 i j) (rhoZ 0 k l)) (z3Mul (rhoZ 1 i j) (rhoZ 1 k l)))
                   (z3Add (z3Mul (rhoZ 2 i j) (rhoZ 2 k l)) (z3Mul (rhoZ 3 i j) (rhoZ 3 k l))))
            (z3Add (z3Mul (rhoZ 4 i j) (rhoZ 4 k l)) (z3Mul (rhoZ 5 i j) (rhoZ 5 k l))) =
      if i = k ∧ j = l then (12, 0) else (0, 0) := by decide
  simp only [Fin.sum_univ_six, rho_eq_z3]
  have h1 :
      z3Eval (rhoZ 0 i j) / 2 * (z3Eval (rhoZ 0 k l) / 2) +
      z3Eval (rhoZ 1 i j) / 2 * (z3Eval (rhoZ 1 k l) / 2) +
      z3Eval (rhoZ 2 i j) / 2 * (z3Eval (rhoZ 2 k l) / 2) +
      z3Eval (rhoZ 3 i j) / 2 * (z3Eval (rhoZ 3 k l) / 2) +
      z3Eval (rhoZ 4 i j) / 2 * (z3Eval (rhoZ 4 k l) / 2) +
      z3Eval (rhoZ 5 i j) / 2 * (z3Eval (rhoZ 5 k l) / 2) =
      z3Eval (z3Add (z3Add (z3Add (z3Mul (rhoZ 0 i j) (rhoZ 0 k l)) (z3Mul (rhoZ 1 i j) (rhoZ 1 k l)))
                           (z3Add (z3Mul (rhoZ 2 i j) (rhoZ 2 k l)) (z3Mul (rhoZ 3 i j) (rhoZ 3 k l))))
                    (z3Add (z3Mul (rhoZ 4 i j) (rhoZ 4 k l)) (z3Mul (rhoZ 5 i j) (rhoZ 5 k l)))) / 4 := by
    simp only [← z3Eval_add, ← z3Eval_mul]; ring
  rw [h1, hZ i j k l]
  split_ifs
  · simp [z3Eval]; norm_num
  · simp [z3Eval]

theorem rho_sum_zero (i j : Fin 2) : ∑ g : Fin 6, rho g i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [rho, Fin.sum_univ_six] <;> ring

theorem rho_orthog_chiSgn (i j : Fin 2) : ∑ g : Fin 6, rho g i j * chiSgn g = 0 := by
  fin_cases i <;> fin_cases j <;> simp [rho, chiSgn, Fin.sum_univ_six] <;> ring

/-! ## 3. Network architecture, logits, margins, and spectral weights -/

/-- Parameters of a width-`m` quadratic network on `S_3`: `(u_i, v_i, w_i)` for `i : Fin m`. -/
@[ext]
structure Param (m : ℕ) where
  u : Fin m → Fin 6 → ℝ
  v : Fin m → Fin 6 → ℝ
  w : Fin m → Fin 6 → ℝ

def logit {m : ℕ} (θ : Param m) (a b c : Fin 6) : ℝ :=
  ∑ i : Fin m, (θ.u i a + θ.v i b) ^ 2 * θ.w i c

def centeredLogit {m : ℕ} (θ : Param m) (a b c : Fin 6) : ℝ :=
  logit θ a b c - (1 / 6 : ℝ) * ∑ c' : Fin 6, logit θ a b c'

def margin {m : ℕ} (θ : Param m) (a b c : Fin 6) : ℝ :=
  logit θ a b (mul6 a b) - logit θ a b c

def normSq {m : ℕ} (θ : Param m) : ℝ :=
  ∑ i : Fin m, ∑ g : Fin 6, (θ.u i g ^ 2 + θ.v i g ^ 2 + θ.w i g ^ 2)

def logitNormSq {m : ℕ} (θ : Param m) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (centeredLogit θ a b c) ^ 2

def innerSgn {m : ℕ} (θ : Param m) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, centeredLogit θ a b c * psiSgn a b c

def innerStd {m : ℕ} (θ : Param m) : ℝ :=
  ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, centeredLogit θ a b c * psiStd a b c

def bSgnSq {m : ℕ} (θ : Param m) : ℝ :=
  (innerSgn θ) ^ 2 / (logitNormSq θ * 216)

def bStdSq {m : ℕ} (θ : Param m) : ℝ :=
  (innerStd θ) ^ 2 / (logitNormSq θ * 216)

/-- Exact scale constant κ = (2/3)^(1/3). -/
def κ : ℝ := (2 / 3 : ℝ) ^ (1 / 3 : ℝ)

lemma κ_pos : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _

lemma κ_cube : κ ^ 3 = 2 / 3 := by
  unfold κ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

/-! ## 4. The 6-neuron Equilateral Triangle Family Φ_△(α, t_0, t_1, t_2) -/

/-- Unit vector `e(θ) = (cos θ, sin θ) ∈ ℝ²`. -/
def unitVec (θ : ℝ) : Fin 2 → ℝ
  | 0 => Real.cos θ
  | 1 => Real.sin θ

/-- Equilateral triangle left vectors `p_j(α) = e(α + 2π j / 3)` for `j : Fin 3`. -/
def pTri (α : ℝ) (j : Fin 3) : Fin 2 → ℝ :=
  unitVec (α + (j : ℕ) * (2 * Real.pi / 3))

/-- Fixed right vector `r_0 = (1, 0)`. -/
def r0 : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

/-- Hidden orthonormal basis vector `q_{j,s}(t_j)` for `s : Fin 2`. -/
def qHid (t : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0 => unitVec t
  | 1 => unitVec (t + Real.pi / 2)

/-- Pair index `j ∈ Fin 3` and basis index `s ∈ Fin 2` for neuron `i ∈ Fin 6`. -/
def pairOf (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
def slotOf (i : Fin 6) : Fin 2 := ⟨i.val % 2, by omega⟩

/-- The 6-neuron Equilateral Triangle network `Φ_△(α, t) ∈ Param 6`. -/
def phiTri (α : ℝ) (t : Fin 3 → ℝ) : Param 6 where
  u i a := κ * ∑ r1 : Fin 2, ∑ r2 : Fin 2, pTri α (pairOf i) r1 * rho a r1 r2 * qHid (t (pairOf i)) (slotOf i) r2
  v i b := κ * ∑ r1 : Fin 2, ∑ r2 : Fin 2, qHid (t (pairOf i)) (slotOf i) r1 * rho b r1 r2 * r0 r2
  w i c := κ * ∑ r1 : Fin 2, ∑ r2 : Fin 2, pTri α (pairOf i) r1 * rho c r1 r2 * r0 r2

/-! ### Elementary frame identities for the equilateral triangle and orthonormal pairs -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -Real.sqrt 3 / 2 := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]; ring

lemma pTri_sum_zero (α : ℝ) (k : Fin 2) : ∑ j : Fin 3, pTri α j k = 0 := by
  fin_cases k <;>
    simp [pTri, unitVec, Fin.sum_univ_three, Real.cos_add, Real.sin_add]
  · have h1 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    rw [h1, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three]
    ring
  · have h1 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    rw [h1, cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three]
    ring

lemma pTri_tight_frame (α : ℝ) (k l : Fin 2) :
    ∑ j : Fin 3, pTri α j k * pTri α j l = if k = l then 3 / 2 else 0 := by
  have hcs := Real.sin_sq_add_cos_sq α
  have h3 := sq_sqrt3
  have h1 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
  fin_cases k <;> fin_cases l <;>
    simp [pTri, unitVec, Fin.sum_univ_three, Real.cos_add, Real.sin_add, h1,
      cos_two_pi_div_three, sin_two_pi_div_three, cos_four_pi_div_three, sin_four_pi_div_three]
  · linear_combination (3 / 2) * hcs + (1 / 2) * (Real.sin α) ^ 2 * h3
  · linear_combination -(1 / 2) * Real.cos α * Real.sin α * h3
  · linear_combination -(1 / 2) * Real.cos α * Real.sin α * h3
  · linear_combination (3 / 2) * hcs + (1 / 2) * (Real.cos α) ^ 2 * h3

lemma pTri_norm_sq (α : ℝ) (j : Fin 3) :
    ∑ k : Fin 2, (pTri α j k) ^ 2 = 1 := by
  simp [pTri, unitVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma qHid_complete (t : ℝ) (k l : Fin 2) :
    ∑ s : Fin 2, qHid t s k * qHid t s l = if k = l then 1 else 0 := by
  have hcs := Real.sin_sq_add_cos_sq t
  fin_cases k <;> fin_cases l <;>
    simp [qHid, unitVec, Fin.sum_univ_two, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;>
    nlinarith

lemma qHid_norm_sq (t : ℝ) (s : Fin 2) :
    ∑ k : Fin 2, (qHid t s k) ^ 2 = 1 := by
  fin_cases s <;> simp [qHid, unitVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-! ### Exact closed-form logits, spectral weights, margins, and norm of Φ_△ -/

private lemma pair_sum_sq (α : ℝ) (t : Fin 3 → ℝ) (j : Fin 3) (a b : Fin 6) :
    ∑ s : Fin 2,
      (κ * (∑ r1 : Fin 2, ∑ r2 : Fin 2, pTri α j r1 * rho a r1 r2 * qHid (t j) s r2) +
       κ * (∑ r1 : Fin 2, ∑ r2 : Fin 2, qHid (t j) s r1 * rho b r1 r2 * r0 r2)) ^ 2 =
    κ ^ 2 * (2 + 2 * ∑ r1 : Fin 2, pTri α j r1 * rho (mul6 a b) r1 0) := by
  set x0 : ℝ := ∑ r1 : Fin 2, pTri α j r1 * rho a r1 0 + rho b 0 0
  set x1 : ℝ := ∑ r1 : Fin 2, pTri α j r1 * rho a r1 1 + rho b 1 0
  have hterm : ∀ s : Fin 2,
      (κ * (∑ r1 : Fin 2, ∑ r2 : Fin 2, pTri α j r1 * rho a r1 r2 * qHid (t j) s r2) +
       κ * (∑ r1 : Fin 2, ∑ r2 : Fin 2, qHid (t j) s r1 * rho b r1 r2 * r0 r2)) =
      κ * (x0 * qHid (t j) s 0 + x1 * qHid (t j) s 1) := by
    intro s
    simp only [x0, x1, r0, Fin.sum_univ_two]
    ring
  simp_rw [hterm]
  have hsq : ∑ s : Fin 2, (κ * (x0 * qHid (t j) s 0 + x1 * qHid (t j) s 1)) ^ 2 =
      κ ^ 2 * (x0 ^ 2 + x1 ^ 2) := by
    have h00 := qHid_complete (t j) 0 0
    have h01 := qHid_complete (t j) 0 1
    have h11 := qHid_complete (t j) 1 1
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq] at h00 h01 h11 ⊢
    linear_combination κ ^ 2 * x0 ^ 2 * h00 + 2 * κ ^ 2 * x0 * x1 * h01 + κ ^ 2 * x1 ^ 2 * h11
  rw [hsq]
  congr 1
  have ha00 := rho_orthog a 0 0
  have ha01 := rho_orthog a 0 1
  have ha11 := rho_orthog a 1 1
  have hb_col : rho b 0 0 ^ 2 + rho b 1 0 ^ 2 = 1 := by
    have hbi := rho_orthog (inv6 b) 0 0
    simp only [Fin.sum_univ_two, rho_inv, ↓reduceIte] at hbi
    linarith
  have hp := pTri_norm_sq α j
  have hm0 := rho_mul a b 0 0
  have hm1 := rho_mul a b 1 0
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq] at ha00 ha01 ha11 hp hm0 hm1
  simp only [x0, x1, Fin.sum_univ_two]
  linear_combination
    pTri α j 0 ^ 2 * ha00 + 2 * pTri α j 0 * pTri α j 1 * ha01 + pTri α j 1 ^ 2 * ha11 +
    hp + hb_col + 2 * pTri α j 0 * hm0 + 2 * pTri α j 1 * hm1

/-- **Theorem 1 (Exact logits of Φ_△).**
For every `(α, t) ∈ ℝ⁴` and every `(a, b, c) ∈ S_3³`,
`f_{Φ_△(α,t)}(a, b)(c) = 2 * ρ((ab)⁻¹ c)_{0,0}`. -/
theorem logit_phiTri (α : ℝ) (t : Fin 3 → ℝ) (a b c : Fin 6) :
    logit (phiTri α t) a b c = 2 * rho (mul6 (inv6 (mul6 a b)) c) 0 0 := by
  unfold logit
  have hsplit : ∀ f : Fin 6 → ℝ,
      ∑ i : Fin 6, f i = ∑ j : Fin 3, ∑ s : Fin 2, f ⟨2 * j.val + s.val, by omega⟩ := by
    intro f; simp [Fin.sum_univ_six, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  rw [hsplit]
  have hpair : ∀ j : Fin 3,
      ∑ s : Fin 2, ( (phiTri α t).u ⟨2 * j.val + s.val, by omega⟩ a +
                     (phiTri α t).v ⟨2 * j.val + s.val, by omega⟩ b ) ^ 2 *
                   (phiTri α t).w ⟨2 * j.val + s.val, by omega⟩ c =
      (κ ^ 2 * (2 + 2 * ∑ r1 : Fin 2, pTri α j r1 * rho (mul6 a b) r1 0)) *
      (κ * ∑ r1 : Fin 2, pTri α j r1 * rho c r1 0) := by
    intro j
    have hw : ∀ s : Fin 2,
        (phiTri α t).w ⟨2 * j.val + s.val, by omega⟩ c =
        κ * ∑ r1 : Fin 2, pTri α j r1 * rho c r1 0 := by
      intro s
      have hp : pairOf ⟨2 * j.val + s.val, by omega⟩ = j := by
        ext; simp [pairOf]; omega
      simp [phiTri, hp, r0, Fin.sum_univ_two]
    simp_rw [hw, ← Finset.sum_mul]
    congr 1
    have hps := pair_sum_sq α t j a b
    convert hps using 2 with s
    have hp : pairOf ⟨2 * j.val + s.val, by omega⟩ = j := by ext; simp [pairOf]; omega
    have hs : slotOf ⟨2 * j.val + s.val, by omega⟩ = s := by ext; simp [slotOf]; omega
    simp [phiTri, hp, hs]
  simp_rw [hpair]
  have hp0 := pTri_sum_zero α 0
  have hp1 := pTri_sum_zero α 1
  have htf00 := pTri_tight_frame α 0 0
  have htf01 := pTri_tight_frame α 0 1
  have htf11 := pTri_tight_frame α 1 1
  have hprod := rho_mul (inv6 (mul6 a b)) c 0 0
  simp only [Fin.sum_univ_two, rho_inv] at hprod
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq] at hp0 hp1 htf00 htf01 htf11 ⊢
  have hk3 := κ_cube
  linear_combination
    2 * κ ^ 3 * rho c 0 0 * hp0 + 2 * κ ^ 3 * rho c 1 0 * hp1 +
    2 * κ ^ 3 * rho (mul6 a b) 0 0 * rho c 0 0 * htf00 +
    2 * κ ^ 3 * (rho (mul6 a b) 0 0 * rho c 1 0 + rho (mul6 a b) 1 0 * rho c 0 0) * htf01 +
    2 * κ ^ 3 * rho (mul6 a b) 1 0 * rho c 1 0 * htf11 +
    3 * (rho (mul6 a b) 0 0 * rho c 0 0 + rho (mul6 a b) 1 0 * rho c 1 0) * hk3 +
    2 * hprod

/-- Centering leaves `f_{Φ_△}` unchanged: `∑_c f_{Φ_△}(a,b)(c) = 0`. -/
theorem centeredLogit_phiTri (α : ℝ) (t : Fin 3 → ℝ) (a b c : Fin 6) :
    centeredLogit (phiTri α t) a b c = 2 * rho (mul6 (inv6 (mul6 a b)) c) 0 0 := by
  unfold centeredLogit
  simp_rw [logit_phiTri]
  have hsum : ∑ c' : Fin 6, 2 * rho (mul6 (inv6 (mul6 a b)) c') 0 0 = 0 := by
    have h0 := rho_sum_zero 0 0
    have hbij : ∀ x : Fin 6, ∑ c' : Fin 6, rho (mul6 x c') 0 0 = ∑ g : Fin 6, rho g 0 0 := by
      intro x; fin_cases x <;> simp [mul6, Fin.sum_univ_six] <;> ring
    rw [← Finset.mul_sum, hbij, h0, mul_zero]
  rw [hsum]; ring

/-- **Theorem 2 (Exact spectral weights of Φ_△).**
On the entire 4-torus `Φ_△(ℝ⁴)`: `‖f‖² = 72`, `b_sgn = 0` identically, `b_std² = 1/2` identically. -/
theorem logitNormSq_phiTri (α : ℝ) (t : Fin 3 → ℝ) :
    logitNormSq (phiTri α t) = 432 := by
  unfold logitNormSq
  simp_rw [centeredLogit_phiTri]
  have hinner : ∀ x : Fin 6, ∑ c : Fin 6, (2 * rho (mul6 x c) 0 0) ^ 2 = 12 := by
    intro x
    have h00 := schur_orthog 0 0 0 0
    have hbij : ∑ c : Fin 6, rho (mul6 x c) 0 0 ^ 2 = ∑ g : Fin 6, rho g 0 0 * rho g 0 0 := by
      fin_cases x <;> simp [mul6, Fin.sum_univ_six, sq] <;> ring
    have : ∑ c : Fin 6, (2 * rho (mul6 x c) 0 0) ^ 2 = 4 * ∑ c : Fin 6, rho (mul6 x c) 0 0 ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [this, hbij, h00]; norm_num
  have : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6, (2 * rho (mul6 (inv6 (mul6 a b)) c) 0 0) ^ 2 =
      ∑ _a : Fin 6, ∑ _b : Fin 6, (12 : ℝ) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner _
  rw [this]; norm_num

theorem innerSgn_phiTri_zero (α : ℝ) (t : Fin 3 → ℝ) :
    innerSgn (phiTri α t) = 0 := by
  unfold innerSgn
  simp_rw [centeredLogit_phiTri]
  have hrel : ∀ a b c : Fin 6,
      chiSgn (mul6 (mul6 a b) (inv6 c)) = chiSgn (mul6 (inv6 (mul6 a b)) c) := by
    have hZ : ∀ x c : Fin 6, chiSgnZ (mul6 x (inv6 c)) = chiSgnZ (mul6 (inv6 x) c) := by decide
    intro a b c; simp only [chiSgn_eq_cast, hZ]
  simp_rw [psiSgn, hrel]
  have hinner : ∀ x : Fin 6, ∑ c : Fin 6, 2 * rho (mul6 x c) 0 0 * chiSgn (mul6 x c) = 0 := by
    intro x
    have hs := rho_orthog_chiSgn 0 0
    have hbij : ∑ c : Fin 6, rho (mul6 x c) 0 0 * chiSgn (mul6 x c) =
        ∑ g : Fin 6, rho g 0 0 * chiSgn g := by
      fin_cases x <;> simp [mul6, Fin.sum_univ_six] <;> ring
    have : ∑ c : Fin 6, 2 * rho (mul6 x c) 0 0 * chiSgn (mul6 x c) =
        2 * ∑ c : Fin 6, rho (mul6 x c) 0 0 * chiSgn (mul6 x c) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    rw [this, hbij, hs, mul_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hinner _

theorem bSgnSq_phiTri_zero (α : ℝ) (t : Fin 3 → ℝ) :
    bSgnSq (phiTri α t) = 0 := by
  unfold bSgnSq
  rw [innerSgn_phiTri_zero]
  norm_num

theorem bStdSq_phiTri (α : ℝ) (t : Fin 3 → ℝ) :
    bStdSq (phiTri α t) = 1 / 2 := by
  unfold bStdSq
  rw [logitNormSq_phiTri]
  have hinner : innerStd (phiTri α t) = 216 := by
    unfold innerStd
    simp_rw [centeredLogit_phiTri]
    have hrel : ∀ a b c : Fin 6,
        psiStd a b c = chiStd (mul6 (inv6 (mul6 a b)) c) := by
      have hZ : ∀ x c : Fin 6, chiStdZ (mul6 x (inv6 c)) = chiStdZ (mul6 (inv6 x) c) := by decide
      intro a b c; unfold psiStd; simp only [chiStd_eq_cast, hZ]
    simp_rw [hrel]
    have h1 : ∀ x : Fin 6, ∑ c : Fin 6, 2 * rho (mul6 x c) 0 0 * chiStd (mul6 x c) = 6 := by
      intro x
      have hbij : ∑ c : Fin 6, 2 * rho (mul6 x c) 0 0 * chiStd (mul6 x c) =
          ∑ g : Fin 6, 2 * rho g 0 0 * chiStd g := by
        fin_cases x <;> simp [mul6, Fin.sum_univ_six] <;> ring
      rw [hbij]; simp [rho, chiStd, Fin.sum_univ_six]; norm_num
    have : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        2 * rho (mul6 (inv6 (mul6 a b)) c) 0 0 * chiStd (mul6 (inv6 (mul6 a b)) c) =
        ∑ _a : Fin 6, ∑ _b : Fin 6, (6 : ℝ) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 _
    rw [this]; norm_num
  rw [hinner]; norm_num

/-! ### Exact margins, parameter norm, and normalized margin of Φ_△ -/

/-- **Theorem 3 (Exact margins of Φ_△).**
On the entire 4-torus `Φ_△(ℝ⁴)`:
- `q = 1` on the 72 active triples `(ab)⁻¹ c ∈ {4, 5}` (i.e. `(1 2)` and `(0 2)`),
- `q = 3` on the 72 triples `(ab)⁻¹ c ∈ {1, 2}` (3-cycles),
- `q = 4` on the 36 triples `(ab)⁻¹ c = 3` (transposition `(0 1)`). -/
theorem margin_phiTri (α : ℝ) (t : Fin 3 → ℝ) (a b c : Fin 6) :
    margin (phiTri α t) a b c =
      match mul6 (inv6 (mul6 a b)) c with
      | 0 => 0 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 1 | 5 => 1 := by
  unfold margin
  rw [logit_phiTri, logit_phiTri, mul6_inv_left]
  generalize mul6 (inv6 (mul6 a b)) c = g
  fin_cases g <;> simp [rho] <;> norm_num

/-- Active set predicate: `(ab)⁻¹ c ∈ {4, 5}` (72 triples). -/
def isActive (a b c : Fin 6) : Bool :=
  let g := mul6 (inv6 (mul6 a b)) c
  g == 4 || g == 5

theorem active_card :
    (Finset.univ.filter fun x : Fin 6 × Fin 6 × Fin 6 => isActive x.1 x.2.1 x.2.2).card = 72 := by
  decide

/-- **Theorem 4 (Exact norm and normalized margin of Φ_△).** -/
theorem normSq_phiTri (α : ℝ) (t : Fin 3 → ℝ) :
    normSq (phiTri α t) = 54 * κ ^ 2 := by
  unfold normSq
  have hneuron : ∀ i : Fin 6,
      ∑ g : Fin 6, ((phiTri α t).u i g ^ 2 + (phiTri α t).v i g ^ 2 + (phiTri α t).w i g ^ 2) =
      9 * κ ^ 2 := by
    intro i
    have hnorm_mat : ∀ (p q : Fin 2 → ℝ),
        (∑ k : Fin 2, p k ^ 2 = 1) → (∑ k : Fin 2, q k ^ 2 = 1) →
        ∑ g : Fin 6, (∑ r1 : Fin 2, ∑ r2 : Fin 2, p r1 * rho g r1 r2 * q r2) ^ 2 = 3 := by
      intro p q hp hq
      have hs0000 := schur_orthog 0 0 0 0
      have hs0001 := schur_orthog 0 0 0 1
      have hs0010 := schur_orthog 0 0 1 0
      have hs0011 := schur_orthog 0 0 1 1
      have hs0101 := schur_orthog 0 1 0 1
      have hs0110 := schur_orthog 0 1 1 0
      have hs0111 := schur_orthog 0 1 1 1
      have hs1010 := schur_orthog 1 0 1 0
      have hs1011 := schur_orthog 1 0 1 1
      have hs1111 := schur_orthog 1 1 1 1
      simp only [Fin.sum_univ_two, Fin.sum_univ_six, ↓reduceIte, Fin.reduceEq,
        and_self, and_false, false_and] at hp hq hs0000 hs0001 hs0010 hs0011 hs0101 hs0110 hs0111 hs1010 hs1011 hs1111 ⊢
      linear_combination
        (p 0 * q 0) ^ 2 * hs0000 + (p 0 * q 1) ^ 2 * hs0101 +
        (p 1 * q 0) ^ 2 * hs1010 + (p 1 * q 1) ^ 2 * hs1111 +
        2 * (p 0 * q 0) * (p 0 * q 1) * hs0001 + 2 * (p 0 * q 0) * (p 1 * q 0) * hs0010 +
        2 * (p 0 * q 0) * (p 1 * q 1) * hs0011 + 2 * (p 0 * q 1) * (p 1 * q 0) * hs0110 +
        2 * (p 0 * q 1) * (p 1 * q 1) * hs0111 + 2 * (p 1 * q 0) * (p 1 * q 1) * hs1011 +
        3 * (q 0 ^ 2 + q 1 ^ 2) * hp + 3 * hq
    have hu : ∑ g : Fin 6, (phiTri α t).u i g ^ 2 = 3 * κ ^ 2 := by
      have hm := hnorm_mat (pTri α (pairOf i)) (qHid (t (pairOf i)) (slotOf i))
        (pTri_norm_sq α (pairOf i)) (qHid_norm_sq (t (pairOf i)) (slotOf i))
      have : ∑ g : Fin 6, (phiTri α t).u i g ^ 2 =
          κ ^ 2 * ∑ g : Fin 6, (∑ r1 : Fin 2, ∑ r2 : Fin 2,
            pTri α (pairOf i) r1 * rho g r1 r2 * qHid (t (pairOf i)) (slotOf i) r2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by simp [phiTri]; ring
      rw [this, hm]; ring
    have hv : ∑ g : Fin 6, (phiTri α t).v i g ^ 2 = 3 * κ ^ 2 := by
      have hr0 : ∑ k : Fin 2, r0 k ^ 2 = 1 := by simp [r0, Fin.sum_univ_two]
      have hm := hnorm_mat (qHid (t (pairOf i)) (slotOf i)) r0
        (qHid_norm_sq (t (pairOf i)) (slotOf i)) hr0
      have : ∑ g : Fin 6, (phiTri α t).v i g ^ 2 =
          κ ^ 2 * ∑ g : Fin 6, (∑ r1 : Fin 2, ∑ r2 : Fin 2,
            qHid (t (pairOf i)) (slotOf i) r1 * rho g r1 r2 * r0 r2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by simp [phiTri]; ring
      rw [this, hm]; ring
    have hw : ∑ g : Fin 6, (phiTri α t).w i g ^ 2 = 3 * κ ^ 2 := by
      have hr0 : ∑ k : Fin 2, r0 k ^ 2 = 1 := by simp [r0, Fin.sum_univ_two]
      have hm := hnorm_mat (pTri α (pairOf i)) r0 (pTri_norm_sq α (pairOf i)) hr0
      have : ∑ g : Fin 6, (phiTri α t).w i g ^ 2 =
          κ ^ 2 * ∑ g : Fin 6, (∑ r1 : Fin 2, ∑ r2 : Fin 2,
            pTri α (pairOf i) r1 * rho g r1 r2 * r0 r2) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by simp [phiTri]; ring
      rw [this, hm]; ring
    simp only [Finset.sum_add_distrib, hu, hv, hw]; ring
  simp_rw [hneuron]; simp; ring

/-- Exact value of the normalized margin: `(‖Φ_△‖²)^3 = (108 √6)²`, so `γ* = 1 / (108 √6)`. -/
theorem normMargin_phiTri_sq : (54 * κ ^ 2) ^ 3 = (108 * Real.sqrt 6) ^ 2 := by
  have hk3 := κ_cube
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hk6 : (κ ^ 2) ^ 3 = 4 / 9 := by
    calc (κ ^ 2) ^ 3 = (κ ^ 3) ^ 2 := by ring
      _ = (2 / 3) ^ 2 := by rw [hk3]
      _ = 4 / 9 := by norm_num
  calc (54 * κ ^ 2) ^ 3 = 54 ^ 3 * (κ ^ 2) ^ 3 := by ring
    _ = 54 ^ 3 * (4 / 9) := by rw [hk6]
    _ = 108 ^ 2 * 6 := by norm_num
    _ = 108 ^ 2 * Real.sqrt 6 ^ 2 := by rw [h6]
    _ = (108 * Real.sqrt 6) ^ 2 := by ring

/-! ## 5. Exact uniform KKT equation and exact critical manifold of L_λ -/

/-- Exact gradient of a weighted logit sum `∑_{a,b,c} r(a,b,c) f_θ(a,b)(c)`. -/
def gradWeighted {m : ℕ} (r : Fin 6 → Fin 6 → Fin 6 → ℝ) (θ : Param m) : Param m where
  u i a := 2 * ∑ b : Fin 6, ∑ c : Fin 6, r a b c * (θ.u i a + θ.v i b) * θ.w i c
  v i b := 2 * ∑ a : Fin 6, ∑ c : Fin 6, r a b c * (θ.u i a + θ.v i b) * θ.w i c
  w i c := ∑ a : Fin 6, ∑ b : Fin 6, r a b c * (θ.u i a + θ.v i b) ^ 2

private lemma sum_mul6_left (x : Fin 6) (f : Fin 6 → ℝ) :
    ∑ g : Fin 6, f (mul6 x g) = ∑ g : Fin 6, f g := by
  fin_cases x <;> simp only [mul6, Fin.sum_univ_six, Fin.isValue] <;> ring

private lemma sum_mul6_right (x : Fin 6) (f : Fin 6 → ℝ) :
    ∑ g : Fin 6, f (mul6 g x) = ∑ g : Fin 6, f g := by
  have hL : ∀ g : Fin 6, mul6 (mul6 g x) (inv6 x) = g := by
    intro g; rw [mul6_assoc, mul6_inv_right]; fin_cases g <;> rfl
  have hR : ∀ g : Fin 6, mul6 (mul6 g (inv6 x)) x = g := by
    intro g; rw [mul6_assoc, mul6_inv_left]; fin_cases g <;> rfl
  exact Fintype.sum_equiv ⟨fun g => mul6 g x, fun g => mul6 g (inv6 x), hL, hR⟩ _ _ (fun _ => rfl)

private lemma sum_inv6 (f : Fin 6 → ℝ) :
    ∑ g : Fin 6, f (inv6 g) = ∑ g : Fin 6, f g := by
  simp only [inv6, Fin.sum_univ_six, Fin.isValue]; ring

/-- Class-weight kernel `r_ker(m1, m2)` depending only on `g = (ab)⁻¹ c`:
  `r(e) = 2 p1 + 2 p2 + p3`, `r(4)=r(5)=-p1`, `r(1)=r(2)=-p2`, `r(3)=-p3`. -/
def triKernel (p1 p2 p3 : ℝ) (a b c : Fin 6) : ℝ :=
  match mul6 (inv6 (mul6 a b)) c with
  | 0 => 2 * p1 + 2 * p2 + p3
  | 1 => -p2 | 2 => -p2 | 3 => -p3 | 4 => -p1 | 5 => -p1

private lemma rho_lin_sum (b00 b01 b10 b11 : ℝ) :
    ∑ g : Fin 6, (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) = 0 := by
  simp only [rho, Fin.sum_univ_six]; ring

private lemma schur_bilin (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    ∑ g : Fin 6,
      (a00 * rho g 0 0 + a01 * rho g 0 1 + a10 * rho g 1 0 + a11 * rho g 1 1) *
      (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) =
    3 * (a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [rho, Fin.sum_univ_six]
  linear_combination (a01 * b01 + a10 * b10) * h3

private lemma schur_bilin_const (k0 a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    ∑ g : Fin 6,
      (k0 + (a00 * rho g 0 0 + a01 * rho g 0 1 + a10 * rho g 1 0 + a11 * rho g 1 1)) *
      (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) =
    3 * (a00 * b00 + a01 * b01 + a10 * b10 + a11 * b11) := by
  have hsplit : ∀ g : Fin 6,
      (k0 + (a00 * rho g 0 0 + a01 * rho g 0 1 + a10 * rho g 1 0 + a11 * rho g 1 1)) *
      (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) =
      k0 * (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) +
      (a00 * rho g 0 0 + a01 * rho g 0 1 + a10 * rho g 1 0 + a11 * rho g 1 1) *
      (b00 * rho g 0 0 + b01 * rho g 0 1 + b10 * rho g 1 0 + b11 * rho g 1 1) := fun g => by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, rho_lin_sum, mul_zero, zero_add]
  exact schur_bilin a00 a01 a10 a11 b00 b01 b10 b11

/-- Key single-neuron gradient identity for ANY diagonal right-kernel `triKernel p1 p2 p3`.
For `M_r = ∑_g r(g) ρ(g) = diag(p1 + 3 p2 + 2 p3, 3 p1 + 3 p2)`,
`gradWeighted (triKernel p1 p2 p3) (c • Φ_△)` equals `6 (p1 + 3 p2 + 2 p3) κ c² • Φ_△`! -/
private lemma triKernel_grad_u (p1 p2 p3 c : ℝ) (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 6) (a : Fin 6) :
    2 * ∑ b : Fin 6, ∑ d : Fin 6, triKernel p1 p2 p3 a b d *
        (c * (phiTri α t).u i a + c * (phiTri α t).v i b) * (c * (phiTri α t).w i d) =
    6 * (p1 + 3 * p2 + 2 * p3) * κ * c ^ 2 * (phiTri α t).u i a := by
  set P := pTri α (pairOf i)
  set Q := qHid (t (pairOf i)) (slotOf i)
  have hsum_d : ∀ b : Fin 6,
      ∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d =
      κ * (p1 + 3 * p2 + 2 * p3) * (P 0 * rho (mul6 a b) 0 0 + P 1 * rho (mul6 a b) 1 0) := by
    intro b
    have hmul : ∀ g : Fin 6,
        (phiTri α t).w i (mul6 (mul6 a b) g) =
        κ * (P 0 * (rho (mul6 a b) 0 0 * rho g 0 0 + rho (mul6 a b) 0 1 * rho g 1 0) +
             P 1 * (rho (mul6 a b) 1 0 * rho g 0 0 + rho (mul6 a b) 1 1 * rho g 1 0)) := by
      intro g
      have h0 := rho_mul (mul6 a b) g 0 0
      have h1 := rho_mul (mul6 a b) g 1 0
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [phiTri, P, r0, Fin.sum_univ_two, ← h0, ← h1]
      ring
    -- Reindex d = mul6 (mul6 a b) g
    have hbij : ∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d =
        ∑ g : Fin 6, triKernel p1 p2 p3 a b (mul6 (mul6 a b) g) *
          (phiTri α t).w i (mul6 (mul6 a b) g) := by
      generalize mul6 a b = x
      fin_cases x <;> simp [mul6, Fin.sum_univ_six] <;> ring
    rw [hbij]
    have hker : ∀ g : Fin 6, triKernel p1 p2 p3 a b (mul6 (mul6 a b) g) =
        match g with
        | 0 => 2 * p1 + 2 * p2 + p3 | 1 => -p2 | 2 => -p2 | 3 => -p3 | 4 => -p1 | 5 => -p1 := by
      intro g; unfold triKernel
      have hinv : mul6 (inv6 (mul6 a b)) (mul6 (mul6 a b) g) = g := by
        rw [← mul6_assoc, mul6_inv_left]; fin_cases g <;> rfl
      rw [hinv]
    simp_rw [hker, hmul]
    simp [rho, Fin.sum_univ_six]
    ring
  have h1 : 2 * ∑ b : Fin 6, ∑ d : Fin 6, triKernel p1 p2 p3 a b d *
      (c * (phiTri α t).u i a + c * (phiTri α t).v i b) * (c * (phiTri α t).w i d) =
      2 * c ^ 2 * ∑ b : Fin 6, ((phiTri α t).u i a + (phiTri α t).v i b) *
        (∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [h1]
  simp_rw [hsum_d]
  -- Expand rho(a*b) and sum over b using Schur orthogonality!
  have hvb : ∀ b : Fin 6, (phiTri α t).v i b = κ * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0) := by
    intro b; simp only [phiTri, Q, r0, Fin.sum_univ_two]; ring
  have hrhoab : ∀ b : Fin 6,
      P 0 * rho (mul6 a b) 0 0 + P 1 * rho (mul6 a b) 1 0 =
      (P 0 * rho a 0 0 + P 1 * rho a 1 0) * rho b 0 0 +
      (P 0 * rho a 0 1 + P 1 * rho a 1 1) * rho b 1 0 := by
    intro b
    have h0 := rho_mul a b 0 0
    have h1 := rho_mul a b 1 0
    simp only [Fin.sum_univ_two] at h0 h1
    rw [← h0, ← h1]; ring
  simp_rw [hvb, hrhoab]
  set A0 := P 0 * rho a 0 0 + P 1 * rho a 1 0
  set A1 := P 0 * rho a 0 1 + P 1 * rho a 1 1
  set M := p1 + 3 * p2 + 2 * p3
  have hsum_b : ∑ b : Fin 6,
      ((phiTri α t).u i a + κ * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0)) *
        (κ * M * (A0 * rho b 0 0 + A1 * rho b 1 0)) =
      κ * M * (3 * (κ * Q 0 * A0 + κ * Q 1 * A1)) := by
    have hrew : ∀ b : Fin 6,
        ((phiTri α t).u i a + κ * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0)) *
          (κ * M * (A0 * rho b 0 0 + A1 * rho b 1 0)) =
        κ * M * (((phiTri α t).u i a +
          ((κ * Q 0) * rho b 0 0 + 0 * rho b 0 1 + (κ * Q 1) * rho b 1 0 + 0 * rho b 1 1)) *
          (A0 * rho b 0 0 + 0 * rho b 0 1 + A1 * rho b 1 0 + 0 * rho b 1 1)) := fun b => by ring
    simp_rw [hrew, ← Finset.mul_sum, schur_bilin_const]
    ring
  rw [hsum_b]
  have hu_eq : (phiTri α t).u i a = κ * (Q 0 * A0 + Q 1 * A1) := by
    simp only [phiTri, P, Q, A0, A1, Fin.sum_univ_two]; ring
  rw [hu_eq]; ring

private lemma triKernel_grad_v (p1 p2 p3 c : ℝ) (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 6) (b : Fin 6) :
    2 * ∑ a : Fin 6, ∑ d : Fin 6, triKernel p1 p2 p3 a b d *
        (c * (phiTri α t).u i a + c * (phiTri α t).v i b) * (c * (phiTri α t).w i d) =
    6 * (p1 + 3 * p2 + 2 * p3) * κ * c ^ 2 * (phiTri α t).v i b := by
  set P := pTri α (pairOf i)
  set Q := qHid (t (pairOf i)) (slotOf i)
  have hsum_d : ∀ a : Fin 6,
      ∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d =
      κ * (p1 + 3 * p2 + 2 * p3) * (P 0 * rho (mul6 a b) 0 0 + P 1 * rho (mul6 a b) 1 0) := by
    intro a
    have hmul : ∀ g : Fin 6,
        (phiTri α t).w i (mul6 (mul6 a b) g) =
        κ * (P 0 * (rho (mul6 a b) 0 0 * rho g 0 0 + rho (mul6 a b) 0 1 * rho g 1 0) +
             P 1 * (rho (mul6 a b) 1 0 * rho g 0 0 + rho (mul6 a b) 1 1 * rho g 1 0)) := by
      intro g
      have h0 := rho_mul (mul6 a b) g 0 0
      have h1 := rho_mul (mul6 a b) g 1 0
      simp only [Fin.sum_univ_two] at h0 h1
      simp only [phiTri, P, r0, Fin.sum_univ_two, ← h0, ← h1]; ring
    have hbij : ∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d =
        ∑ g : Fin 6, triKernel p1 p2 p3 a b (mul6 (mul6 a b) g) *
          (phiTri α t).w i (mul6 (mul6 a b) g) := by
      generalize mul6 a b = x
      fin_cases x <;> simp [mul6, Fin.sum_univ_six] <;> ring
    rw [hbij]
    have hker : ∀ g : Fin 6, triKernel p1 p2 p3 a b (mul6 (mul6 a b) g) =
        match g with
        | 0 => 2 * p1 + 2 * p2 + p3 | 1 => -p2 | 2 => -p2 | 3 => -p3 | 4 => -p1 | 5 => -p1 := by
      intro g; unfold triKernel
      have hinv : mul6 (inv6 (mul6 a b)) (mul6 (mul6 a b) g) = g := by
        rw [← mul6_assoc, mul6_inv_left]; fin_cases g <;> rfl
      rw [hinv]
    simp_rw [hker, hmul]; simp [rho, Fin.sum_univ_six]; ring
  have h1 : 2 * ∑ a : Fin 6, ∑ d : Fin 6, triKernel p1 p2 p3 a b d *
      (c * (phiTri α t).u i a + c * (phiTri α t).v i b) * (c * (phiTri α t).w i d) =
      2 * c ^ 2 * ∑ a : Fin 6, ((phiTri α t).u i a + (phiTri α t).v i b) *
        (∑ d : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).w i d) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [h1]; simp_rw [hsum_d]
  have hua : ∀ a : Fin 6, (phiTri α t).u i a =
      κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
           (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1) := by
    intro a; simp only [phiTri, P, Q, Fin.sum_univ_two]; ring
  have hrhoab : ∀ a : Fin 6,
      P 0 * rho (mul6 a b) 0 0 + P 1 * rho (mul6 a b) 1 0 =
      (P 0 * rho b 0 0) * rho a 0 0 + (P 0 * rho b 1 0) * rho a 0 1 +
      (P 1 * rho b 0 0) * rho a 1 0 + (P 1 * rho b 1 0) * rho a 1 1 := by
    intro a
    have h0 := rho_mul a b 0 0
    have h1 := rho_mul a b 1 0
    simp only [Fin.sum_univ_two] at h0 h1
    rw [← h0, ← h1]; ring
  simp_rw [hua, hrhoab]
  have hp := pTri_norm_sq α (pairOf i)
  simp only [Fin.sum_univ_two] at hp
  set M := p1 + 3 * p2 + 2 * p3
  have hsum_a : ∑ a : Fin 6,
      (κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
            (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1) + (phiTri α t).v i b) *
        (κ * M * ((P 0 * rho b 0 0) * rho a 0 0 + (P 0 * rho b 1 0) * rho a 0 1 +
                  (P 1 * rho b 0 0) * rho a 1 0 + (P 1 * rho b 1 0) * rho a 1 1)) =
      κ * M * (3 * κ * (P 0 ^ 2 + P 1 ^ 2) * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0)) := by
    have hrew : ∀ a : Fin 6,
        (κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
              (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1) + (phiTri α t).v i b) *
          (κ * M * ((P 0 * rho b 0 0) * rho a 0 0 + (P 0 * rho b 1 0) * rho a 0 1 +
                    (P 1 * rho b 0 0) * rho a 1 0 + (P 1 * rho b 1 0) * rho a 1 1)) =
        κ * M * (((phiTri α t).v i b +
          ((κ * P 0 * Q 0) * rho a 0 0 + (κ * P 0 * Q 1) * rho a 0 1 +
           (κ * P 1 * Q 0) * rho a 1 0 + (κ * P 1 * Q 1) * rho a 1 1)) *
          ((P 0 * rho b 0 0) * rho a 0 0 + (P 0 * rho b 1 0) * rho a 0 1 +
           (P 1 * rho b 0 0) * rho a 1 0 + (P 1 * rho b 1 0) * rho a 1 1)) := fun a => by ring
    simp_rw [hrew, ← Finset.mul_sum, schur_bilin_const]
    ring
  rw [hsum_a]
  have hv_eq : (phiTri α t).v i b = κ * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0) := by
    simp only [phiTri, Q, r0, Fin.sum_univ_two]; ring
  rw [hv_eq]
  linear_combination 6 * c ^ 2 * κ ^ 2 * M * (Q 0 * rho b 0 0 + Q 1 * rho b 1 0) * hp

private lemma triKernel_grad_w (p1 p2 p3 c : ℝ) (α : ℝ) (t : Fin 3 → ℝ) (i : Fin 6) (d : Fin 6) :
    ∑ a : Fin 6, ∑ b : Fin 6, triKernel p1 p2 p3 a b d *
        (c * (phiTri α t).u i a + c * (phiTri α t).v i b) ^ 2 =
    6 * (p1 + 3 * p2 + 2 * p3) * κ * c ^ 2 * (phiTri α t).w i d := by
  set P := pTri α (pairOf i)
  set Q := qHid (t (pairOf i)) (slotOf i)
  -- For fixed d, write b = mul6 (inv6 a) (mul6 d (inv6 g)) so (ab)^{-1} d = g!
  -- Actually even simpler: ∑_{a,b} r((ab)^{-1} d) (u(a)^2 + 2 u(a) v(b) + v(b)^2)
  -- The u(a)^2 and v(b)^2 sums vanish because ∑_g r(g) = 0!
  have hsum_zero_b : ∀ a : Fin 6, ∑ b : Fin 6, triKernel p1 p2 p3 a b d = 0 := by
    intro a
    have hbij : ∑ b : Fin 6, triKernel p1 p2 p3 a b d =
        ∑ g : Fin 6, triKernel p1 p2 p3 a (mul6 (mul6 (inv6 a) d) (inv6 g)) d := by
      rw [sum_inv6 (fun g => triKernel p1 p2 p3 a (mul6 (mul6 (inv6 a) d) g) d),
          sum_mul6_left (mul6 (inv6 a) d) (fun b => triKernel p1 p2 p3 a b d)]
    have heq : ∀ a d g : Fin 6, mul6 (inv6 (mul6 a (mul6 (mul6 (inv6 a) d) (inv6 g)))) d = g := by decide
    rw [hbij]; simp only [triKernel, heq, Fin.sum_univ_six]; ring
  have hsum_zero_a : ∀ b : Fin 6, ∑ a : Fin 6, triKernel p1 p2 p3 a b d = 0 := by
    intro b
    have hbij : ∑ a : Fin 6, triKernel p1 p2 p3 a b d =
        ∑ g : Fin 6, triKernel p1 p2 p3 (mul6 (mul6 d (inv6 g)) (inv6 b)) b d := by
      rw [sum_inv6 (fun g => triKernel p1 p2 p3 (mul6 (mul6 d g) (inv6 b)) b d),
          sum_mul6_left d (fun x => triKernel p1 p2 p3 (mul6 x (inv6 b)) b d),
          sum_mul6_right (inv6 b) (fun a => triKernel p1 p2 p3 a b d)]
    have heq : ∀ b d g : Fin 6, mul6 (inv6 (mul6 (mul6 (mul6 d (inv6 g)) (inv6 b)) b)) d = g := by decide
    rw [hbij]; simp only [triKernel, heq, Fin.sum_univ_six]; ring
  have hcross : ∑ a : Fin 6, ∑ b : Fin 6, triKernel p1 p2 p3 a b d *
        (c * (phiTri α t).u i a + c * (phiTri α t).v i b) ^ 2 =
      2 * c ^ 2 * ∑ a : Fin 6, (phiTri α t).u i a *
        (∑ b : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).v i b) := by
    have hsplit : ∀ a b : Fin 6,
        triKernel p1 p2 p3 a b d * (c * (phiTri α t).u i a + c * (phiTri α t).v i b) ^ 2 =
        (c * (phiTri α t).u i a) ^ 2 * triKernel p1 p2 p3 a b d +
        (c * (phiTri α t).v i b) ^ 2 * triKernel p1 p2 p3 a b d +
        2 * c ^ 2 * ((phiTri α t).u i a * (triKernel p1 p2 p3 a b d * (phiTri α t).v i b)) := by
      intro a b; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin 6, ∑ b : Fin 6, (c * (phiTri α t).u i a) ^ 2 * triKernel p1 p2 p3 a b d = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hsum_zero_b a, mul_zero]
    have h2 : ∑ a : Fin 6, ∑ b : Fin 6, (c * (phiTri α t).v i b) ^ 2 * triKernel p1 p2 p3 a b d = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, hsum_zero_a b, mul_zero]
    rw [h1, h2, zero_add, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hcross]
  -- Evaluate inner sum over b: reindex b = mul6 (inv6 a) (mul6 d (inv6 g)), so (ab)^{-1} d = g!
  have hinner : ∀ a : Fin 6,
      ∑ b : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).v i b =
      κ * (p1 + 3 * p2 + 2 * p3) *
        (Q 0 * rho (mul6 (inv6 a) d) 0 0 + Q 1 * rho (mul6 (inv6 a) d) 1 0) := by
    intro a
    have hbij : ∑ b : Fin 6, triKernel p1 p2 p3 a b d * (phiTri α t).v i b =
        ∑ g : Fin 6, triKernel p1 p2 p3 a (mul6 (mul6 (inv6 a) d) (inv6 g)) d *
          (phiTri α t).v i (mul6 (mul6 (inv6 a) d) (inv6 g)) := by
      generalize mul6 (inv6 a) d = x
      fin_cases x <;> simp [mul6, inv6, Fin.sum_univ_six] <;> ring
    rw [hbij]
    have hker : ∀ g : Fin 6,
        triKernel p1 p2 p3 a (mul6 (mul6 (inv6 a) d) (inv6 g)) d =
        match g with
        | 0 => 2 * p1 + 2 * p2 + p3 | 1 => -p2 | 2 => -p2 | 3 => -p3 | 4 => -p1 | 5 => -p1 := by
      intro g; unfold triKernel
      have heq : ∀ a d g : Fin 6, mul6 (inv6 (mul6 a (mul6 (mul6 (inv6 a) d) (inv6 g)))) d = g := by decide
      rw [heq a d g]
    have hvg : ∀ g : Fin 6,
        (phiTri α t).v i (mul6 (mul6 (inv6 a) d) (inv6 g)) =
        κ * (Q 0 * (rho (mul6 (inv6 a) d) 0 0 * rho g 0 0 + rho (mul6 (inv6 a) d) 0 1 * rho g 0 1) +
             Q 1 * (rho (mul6 (inv6 a) d) 1 0 * rho g 0 0 + rho (mul6 (inv6 a) d) 1 1 * rho g 0 1)) := by
      intro g
      have h0 := rho_mul (mul6 (inv6 a) d) (inv6 g) 0 0
      have h1 := rho_mul (mul6 (inv6 a) d) (inv6 g) 1 0
      simp only [Fin.sum_univ_two, rho_inv] at h0 h1
      simp only [phiTri, Q, r0, Fin.sum_univ_two, ← h0, ← h1]; ring
    simp_rw [hker, hvg]; simp [rho, Fin.sum_univ_six]; ring
  simp_rw [hinner]
  have hua : ∀ a : Fin 6, (phiTri α t).u i a =
      κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
           (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1) := by
    intro a; simp only [phiTri, P, Q, Fin.sum_univ_two]; ring
  have hrho_ad : ∀ a : Fin 6,
      Q 0 * rho (mul6 (inv6 a) d) 0 0 + Q 1 * rho (mul6 (inv6 a) d) 1 0 =
      (Q 0 * rho d 0 0) * rho a 0 0 + (Q 1 * rho d 0 0) * rho a 0 1 +
      (Q 0 * rho d 1 0) * rho a 1 0 + (Q 1 * rho d 1 0) * rho a 1 1 := by
    intro a
    have h0 := rho_mul (inv6 a) d 0 0
    have h1 := rho_mul (inv6 a) d 1 0
    simp only [Fin.sum_univ_two, rho_inv] at h0 h1
    rw [← h0, ← h1]; ring
  simp_rw [hua, hrho_ad]
  have hq := qHid_norm_sq (t (pairOf i)) (slotOf i)
  simp only [Fin.sum_univ_two] at hq
  set M := p1 + 3 * p2 + 2 * p3
  have hsum_a : ∑ a : Fin 6,
      (κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
            (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1)) *
        (κ * M * ((Q 0 * rho d 0 0) * rho a 0 0 + (Q 1 * rho d 0 0) * rho a 0 1 +
                  (Q 0 * rho d 1 0) * rho a 1 0 + (Q 1 * rho d 1 0) * rho a 1 1)) =
      κ ^ 2 * M * (3 * (Q 0 ^ 2 + Q 1 ^ 2) * (P 0 * rho d 0 0 + P 1 * rho d 1 0)) := by
    have hrew : ∀ a : Fin 6,
        (κ * ((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
              (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1)) *
          (κ * M * ((Q 0 * rho d 0 0) * rho a 0 0 + (Q 1 * rho d 0 0) * rho a 0 1 +
                    (Q 0 * rho d 1 0) * rho a 1 0 + (Q 1 * rho d 1 0) * rho a 1 1)) =
        κ ^ 2 * M * (((P 0 * Q 0) * rho a 0 0 + (P 0 * Q 1) * rho a 0 1 +
                      (P 1 * Q 0) * rho a 1 0 + (P 1 * Q 1) * rho a 1 1) *
                     ((Q 0 * rho d 0 0) * rho a 0 0 + (Q 1 * rho d 0 0) * rho a 0 1 +
                      (Q 0 * rho d 1 0) * rho a 1 0 + (Q 1 * rho d 1 0) * rho a 1 1)) := fun a => by ring
    simp_rw [hrew, ← Finset.mul_sum, schur_bilin]
    ring
  rw [hsum_a]
  have hw_eq : (phiTri α t).w i d = κ * (P 0 * rho d 0 0 + P 1 * rho d 1 0) := by
    simp only [phiTri, P, r0, Fin.sum_univ_two]; ring
  rw [hw_eq]
  linear_combination 6 * c ^ 2 * κ ^ 2 * M * (P 0 * rho d 0 0 + P 1 * rho d 1 0) * hq

/-- Uniform KKT multiplier `μ₀ = κ² / 2` on the 72 active constraints. -/
def μ₀ : ℝ := κ ^ 2 / 2

/-- **Theorem 5 (Exact Uniform KKT Equation on the 4-torus Φ_△(ℝ⁴)).**
`μ₀ * ∑_{k ∈ A_△} ∇ q_k(Φ_△(α, t)) = 2 * Φ_△(α, t)` for ALL `(α, t) ∈ ℝ⁴`. -/
theorem kkt_phiTri (α : ℝ) (t : Fin 3 → ℝ) :
    let g := gradWeighted (triKernel μ₀ 0 0) (phiTri α t)
    (∀ i a, g.u i a = 2 * (phiTri α t).u i a) ∧
    (∀ i b, g.v i b = 2 * (phiTri α t).v i b) ∧
    (∀ i d, g.w i d = 2 * (phiTri α t).w i d) := by
  have hcoef : 6 * (μ₀ + 3 * 0 + 2 * 0) * κ * 1 ^ 2 = 2 := by
    unfold μ₀
    have hk3 := κ_cube
    nlinarith
  refine ⟨fun i a => ?_, fun i b => ?_, fun i d => ?_⟩
  · have h := triKernel_grad_u μ₀ 0 0 1 α t i a
    simp only [one_mul, gradWeighted] at h ⊢; rw [h, hcoef]
  · have h := triKernel_grad_v μ₀ 0 0 1 α t i b
    simp only [one_mul, gradWeighted] at h ⊢; rw [h, hcoef]
  · have h := triKernel_grad_w μ₀ 0 0 1 α t i d
    simp only [one_mul, gradWeighted] at h ⊢; rw [h, hcoef]

/-- Exact scalar weight-decay curve `λ(c)` on the 4-torus critical manifold `c • Φ_△(ℝ⁴)`. -/
def lamTri (c : ℝ) : ℝ :=
  (κ * c / 12) *
    (Real.exp (-c ^ 3) + 3 * Real.exp (-3 * c ^ 3) + 2 * Real.exp (-4 * c ^ 3)) /
    (1 + 2 * Real.exp (-c ^ 3) + 2 * Real.exp (-3 * c ^ 3) + Real.exp (-4 * c ^ 3))

/-- **Theorem 6 (Exact Critical Manifold of L_λ for all small λ > 0).**
At `θ = c • Φ_△(α, t)` (for any `c > 0` and any `(α, t) ∈ ℝ⁴`), the exact cross-entropy
residual kernel is `(-1/36) * triKernel p1 p2 p3` with `p1 = e^{-c³}/Z`, `p2 = e^{-3c³}/Z`,
`p3 = e^{-4c³}/Z`, and `-∇ L_0(θ) = 2 * lamTri(c) * θ`, so `∇ L_{lamTri(c)}(c • Φ_△(α, t)) = 0`
identically on the entire 4-torus! -/
theorem critical_L_lambda_phiTri (c : ℝ) (α : ℝ) (t : Fin 3 → ℝ) :
    let Z := 1 + 2 * Real.exp (-c ^ 3) + 2 * Real.exp (-3 * c ^ 3) + Real.exp (-4 * c ^ 3)
    let p1 := Real.exp (-c ^ 3) / (36 * Z)
    let p2 := Real.exp (-3 * c ^ 3) / (36 * Z)
    let p3 := Real.exp (-4 * c ^ 3) / (36 * Z)
    let θc : Param 6 := ⟨fun i a => c * (phiTri α t).u i a,
                         fun i b => c * (phiTri α t).v i b,
                         fun i d => c * (phiTri α t).w i d⟩
    let g := gradWeighted (triKernel p1 p2 p3) θc
    (∀ i a, g.u i a = 2 * lamTri c * θc.u i a) ∧
    (∀ i b, g.v i b = 2 * lamTri c * θc.v i b) ∧
    (∀ i d, g.w i d = 2 * lamTri c * θc.w i d) := by
  intro Z p1 p2 p3 θc g
  have hZ : 0 < Z := by
    have h1 := Real.exp_pos (-c ^ 3)
    have h2 := Real.exp_pos (-3 * c ^ 3)
    have h3 := Real.exp_pos (-4 * c ^ 3)
    linarith
  have hcoef : 6 * (p1 + 3 * p2 + 2 * p3) * κ * c ^ 2 = 2 * lamTri c * c := by
    simp only [p1, p2, p3, lamTri, Z]
    have hZne : Z ≠ 0 := ne_of_gt hZ
    field_simp [hZne]
    ring
  refine ⟨fun i a => ?_, fun i b => ?_, fun i d => ?_⟩
  · have h := triKernel_grad_u p1 p2 p3 c α t i a
    simp only [g, gradWeighted, θc] at h ⊢
    rw [h, hcoef]; ring
  · have h := triKernel_grad_v p1 p2 p3 c α t i b
    simp only [g, gradWeighted, θc] at h ⊢
    rw [h, hcoef]; ring
  · have h := triKernel_grad_w p1 p2 p3 c α t i d
    simp only [g, gradWeighted, θc] at h ⊢
    rw [h, hcoef]; ring

/-! ## 6. Exact Hidden-Basis Orthogonal Equivariance -/

/-- Hidden-basis rotation `V_t` acting orthogonally on `(u, v)` of each pair `j` and fixing `w`. -/
def hiddenRot (t : Fin 3 → ℝ) (θ : Param 6) : Param 6 where
  u i a :=
    let j := pairOf i
    let i0 : Fin 6 := ⟨2 * j.val, by omega⟩
    let i1 : Fin 6 := ⟨2 * j.val + 1, by omega⟩
    if slotOf i = 0 then
      Real.cos (t j) * θ.u i0 a + Real.sin (t j) * θ.u i1 a
    else
      -Real.sin (t j) * θ.u i0 a + Real.cos (t j) * θ.u i1 a
  v i b :=
    let j := pairOf i
    let i0 : Fin 6 := ⟨2 * j.val, by omega⟩
    let i1 : Fin 6 := ⟨2 * j.val + 1, by omega⟩
    if slotOf i = 0 then
      Real.cos (t j) * θ.v i0 b + Real.sin (t j) * θ.v i1 b
    else
      -Real.sin (t j) * θ.v i0 b + Real.cos (t j) * θ.v i1 b
  w i c := θ.w i c

/-- `hiddenRot t` maps `Φ_△(α, 0)` exactly to `Φ_△(α, t)`. -/
theorem hiddenRot_phiTri (α : ℝ) (t : Fin 3 → ℝ) :
    hiddenRot t (phiTri α 0) = phiTri α t := by
  ext i g
  · fin_cases i <;>
      simp [hiddenRot, phiTri, pairOf, slotOf, Fin.sum_univ_two, qHid, unitVec,
        Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring
  · fin_cases i <;>
      simp [hiddenRot, phiTri, pairOf, slotOf, Fin.sum_univ_two, qHid, unitVec,
        Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring
  · fin_cases i <;> simp [hiddenRot, phiTri, pairOf, slotOf]

private lemma hiddenRot_u_vals (t : Fin 3 → ℝ) (θ : Param 6) (g : Fin 6) :
    (hiddenRot t θ).u 0 g = Real.cos (t 0) * θ.u 0 g + Real.sin (t 0) * θ.u 1 g ∧
    (hiddenRot t θ).u 1 g = -Real.sin (t 0) * θ.u 0 g + Real.cos (t 0) * θ.u 1 g ∧
    (hiddenRot t θ).u 2 g = Real.cos (t 1) * θ.u 2 g + Real.sin (t 1) * θ.u 3 g ∧
    (hiddenRot t θ).u 3 g = -Real.sin (t 1) * θ.u 2 g + Real.cos (t 1) * θ.u 3 g ∧
    (hiddenRot t θ).u 4 g = Real.cos (t 2) * θ.u 4 g + Real.sin (t 2) * θ.u 5 g ∧
    (hiddenRot t θ).u 5 g = -Real.sin (t 2) * θ.u 4 g + Real.cos (t 2) * θ.u 5 g := by
  simp [hiddenRot, pairOf, slotOf]

private lemma hiddenRot_v_vals (t : Fin 3 → ℝ) (θ : Param 6) (g : Fin 6) :
    (hiddenRot t θ).v 0 g = Real.cos (t 0) * θ.v 0 g + Real.sin (t 0) * θ.v 1 g ∧
    (hiddenRot t θ).v 1 g = -Real.sin (t 0) * θ.v 0 g + Real.cos (t 0) * θ.v 1 g ∧
    (hiddenRot t θ).v 2 g = Real.cos (t 1) * θ.v 2 g + Real.sin (t 1) * θ.v 3 g ∧
    (hiddenRot t θ).v 3 g = -Real.sin (t 1) * θ.v 2 g + Real.cos (t 1) * θ.v 3 g ∧
    (hiddenRot t θ).v 4 g = Real.cos (t 2) * θ.v 4 g + Real.sin (t 2) * θ.v 5 g ∧
    (hiddenRot t θ).v 5 g = -Real.sin (t 2) * θ.v 4 g + Real.cos (t 2) * θ.v 5 g := by
  simp [hiddenRot, pairOf, slotOf]

/-- `hiddenRot t` is an exact isometry of `Param 6`: `‖hiddenRot t θ‖² = ‖θ‖²`. -/
theorem hiddenRot_normSq (t : Fin 3 → ℝ) (θ : Param 6) :
    normSq (hiddenRot t θ) = normSq θ := by
  unfold normSq
  have c0 := Real.sin_sq_add_cos_sq (t 0)
  have c1 := Real.sin_sq_add_cos_sq (t 1)
  have c2 := Real.sin_sq_add_cos_sq (t 2)
  have hrot : ∀ (a b x y : ℝ), a ^ 2 + b ^ 2 = 1 →
      (b * x + a * y) ^ 2 + (-a * x + b * y) ^ 2 = x ^ 2 + y ^ 2 := by
    intro a b x y h; linear_combination (x ^ 2 + y ^ 2) * h
  have hcol : ∀ g : Fin 6,
      ∑ i : Fin 6, ((hiddenRot t θ).u i g ^ 2 + (hiddenRot t θ).v i g ^ 2 + (hiddenRot t θ).w i g ^ 2) =
      ∑ i : Fin 6, (θ.u i g ^ 2 + θ.v i g ^ 2 + θ.w i g ^ 2) := by
    intro g
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hiddenRot_u_vals t θ g
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hiddenRot_v_vals t θ g
    simp only [Fin.sum_univ_six]
    rw [u0, u1, u2, u3, u4, u5, v0, v1, v2, v3, v4, v5]
    have hw' : ∀ i : Fin 6, (hiddenRot t θ).w i g = θ.w i g := fun _ => rfl
    simp only [hw']
    have hu0 := hrot _ _ (θ.u 0 g) (θ.u 1 g) c0
    have hu1 := hrot _ _ (θ.u 2 g) (θ.u 3 g) c1
    have hu2 := hrot _ _ (θ.u 4 g) (θ.u 5 g) c2
    have hv0 := hrot _ _ (θ.v 0 g) (θ.v 1 g) c0
    have hv1 := hrot _ _ (θ.v 2 g) (θ.v 3 g) c1
    have hv2 := hrot _ _ (θ.v 4 g) (θ.v 5 g) c2
    linarith
  calc ∑ i : Fin 6, ∑ g : Fin 6,
        ((hiddenRot t θ).u i g ^ 2 + (hiddenRot t θ).v i g ^ 2 + (hiddenRot t θ).w i g ^ 2)
      = ∑ g : Fin 6, ∑ i : Fin 6,
        ((hiddenRot t θ).u i g ^ 2 + (hiddenRot t θ).v i g ^ 2 + (hiddenRot t θ).w i g ^ 2) := Finset.sum_comm
    _ = ∑ g : Fin 6, ∑ i : Fin 6, (θ.u i g ^ 2 + θ.v i g ^ 2 + θ.w i g ^ 2) :=
        Finset.sum_congr rfl fun g _ => hcol g
    _ = ∑ i : Fin 6, ∑ g : Fin 6, (θ.u i g ^ 2 + θ.v i g ^ 2 + θ.w i g ^ 2) := Finset.sum_comm

/-- `hiddenRot t` preserves `logit` pointwise for any pair-shared `w` (in particular near `Φ_△`). -/
theorem hiddenRot_logit_eq (t : Fin 3 → ℝ) (θ : Param 6)
    (hw : θ.w 0 = θ.w 1 ∧ θ.w 2 = θ.w 3 ∧ θ.w 4 = θ.w 5) (a b c : Fin 6) :
    logit (hiddenRot t θ) a b c = logit θ a b c := by
  unfold logit
  have c0 := Real.sin_sq_add_cos_sq (t 0)
  have c1 := Real.sin_sq_add_cos_sq (t 1)
  have c2 := Real.sin_sq_add_cos_sq (t 2)
  have hw0 : θ.w 1 c = θ.w 0 c := congrFun hw.1.symm c
  have hw1 : θ.w 3 c = θ.w 2 c := congrFun hw.2.1.symm c
  have hw2 : θ.w 5 c = θ.w 4 c := congrFun hw.2.2.symm c
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hiddenRot_u_vals t θ a
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := hiddenRot_v_vals t θ b
  simp only [Fin.sum_univ_six]
  rw [u0, u1, u2, u3, u4, u5, v0, v1, v2, v3, v4, v5]
  have hw' : ∀ i : Fin 6, (hiddenRot t θ).w i c = θ.w i c := fun _ => rfl
  simp only [hw', hw0, hw1, hw2]
  linear_combination
    ((θ.u 0 a + θ.v 0 b) ^ 2 + (θ.u 1 a + θ.v 1 b) ^ 2) * θ.w 0 c * c0 +
    ((θ.u 2 a + θ.v 2 b) ^ 2 + (θ.u 3 a + θ.v 3 b) ^ 2) * θ.w 2 c * c1 +
    ((θ.u 4 a + θ.v 4 b) ^ 2 + (θ.u 5 a + θ.v 5 b) ^ 2) * θ.w 4 c * c2

end MAIS_O56_Triangle

#print axioms MAIS_O56_Triangle.logit_phiTri
#print axioms MAIS_O56_Triangle.bSgnSq_phiTri_zero
#print axioms MAIS_O56_Triangle.bStdSq_phiTri
#print axioms MAIS_O56_Triangle.margin_phiTri
#print axioms MAIS_O56_Triangle.normSq_phiTri
#print axioms MAIS_O56_Triangle.kkt_phiTri
#print axioms MAIS_O56_Triangle.critical_L_lambda_phiTri
#print axioms MAIS_O56_Triangle.hiddenRot_phiTri
#print axioms MAIS_O56_Triangle.hiddenRot_normSq
#print axioms MAIS_O56_Triangle.hiddenRot_logit_eq

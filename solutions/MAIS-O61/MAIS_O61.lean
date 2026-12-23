/-
MAIS-O61: Representation Selection Pilot — Formal Algebraic, Equivariance,
Combinatorial Ceiling, Spectral, and Dynamical Verification in Lean 4.33.0.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O61

/-! ## 1. Finite-group one-hidden-layer architecture, loss, and exact Adam operator -/

/-- Parameters of a width-`m` one-hidden-layer network on a finite group `G`. -/
structure Params (G : Type*) (m : ℕ) where
  u : Fin m → G → ℝ
  v : Fin m → G → ℝ
  w : Fin m → G → ℝ

@[ext]
theorem Params.ext {G : Type*} {m : ℕ} {θ₁ θ₂ : Params G m}
    (hu : θ₁.u = θ₂.u) (hv : θ₁.v = θ₂.v) (hw : θ₁.w = θ₂.w) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; simp_all

def actQuad (x : ℝ) : ℝ := x ^ 2
def dActQuad (x : ℝ) : ℝ := 2 * x

def actRelu (x : ℝ) : ℝ := max x 0
def dActRelu (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem dActQuad_mul_self (x : ℝ) : dActQuad x * x = 2 * actQuad x := by
  unfold dActQuad actQuad; ring

theorem dActRelu_mul_self (x : ℝ) : dActRelu x * x = actRelu x := by
  unfold dActRelu actRelu
  split_ifs with h
  · rw [one_mul, max_eq_left (le_of_lt h)]
  · rw [zero_mul, max_eq_right (not_lt.mp h)]

/-- Scalar scaling `c • θ` of network parameters. -/
def scaleParams {G : Type*} {m : ℕ} (c : ℝ) (θ : Params G m) : Params G m where
  u i g := c * θ.u i g
  v i g := c * θ.v i g
  w i g := c * θ.w i g

/-- Logits `f_θ(a,b)(c) = ∑_i σ(u_i(a) + v_i(b)) w_i(c)`. -/
def logits {G : Type*} {m : ℕ} (σ : ℝ → ℝ) (θ : Params G m) (a b c : G) : ℝ :=
  ∑ i : Fin m, σ (θ.u i a + θ.v i b) * θ.w i c

theorem logits_scale_quad {G : Type*} {m : ℕ} (c : ℝ) (θ : Params G m) (a b x : G) :
    logits actQuad (scaleParams c θ) a b x = c ^ 3 * logits actQuad θ a b x := by
  unfold logits scaleParams actQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem logits_scale_relu {G : Type*} {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (θ : Params G m) (a b x : G) :
    logits actRelu (scaleParams c θ) a b x = c ^ 2 * logits actRelu θ a b x := by
  unfold logits scaleParams actRelu
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : max (c * θ.u i a + c * θ.v i b) 0 = c * max (θ.u i a + θ.v i b) 0 := by
    rw [← mul_add, mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h1]; ring

/-- Squared Euclidean parameter norm `‖θ‖₂²`. -/
def sqNorm {G : Type*} [Fintype G] {m : ℕ} (θ : Params G m) : ℝ :=
  ∑ i : Fin m, (∑ g : G, (θ.u i g) ^ 2 + ∑ g : G, (θ.v i g) ^ 2 + ∑ g : G, (θ.w i g) ^ 2)

theorem sqNorm_nonneg {G : Type*} [Fintype G] {m : ℕ} (θ : Params G m) : 0 ≤ sqNorm θ := by
  unfold sqNorm
  apply Finset.sum_nonneg; intro i _
  have h1 : 0 ≤ ∑ g : G, (θ.u i g) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∑ g : G, (θ.v i g) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h3 : 0 ≤ ∑ g : G, (θ.w i g) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- Full-table cross-entropy loss `L_0(θ)`. -/
def ceLoss {G : Type*} [Fintype G] [Group G] {m : ℕ} (σ : ℝ → ℝ) (θ : Params G m) : ℝ :=
  (1 / ((Fintype.card G : ℝ) ^ 2)) *
    ∑ a : G, ∑ b : G,
      (Real.log (∑ c : G, Real.exp (logits σ θ a b c)) - logits σ θ a b (a * b))

/-- Penalized objective `L_λ(θ) = L_0(θ) + λ ‖θ‖₂²`. -/
def totalLoss {G : Type*} [Fintype G] [Group G] {m : ℕ}
    (σ : ℝ → ℝ) (lam : ℝ) (θ : Params G m) : ℝ :=
  ceLoss σ θ + lam * sqNorm θ

/-- Softmax residual `(p_θ(c | a, b) - 1_{c = ab}) / |G|²`. -/
def softmaxResidual {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ : ℝ → ℝ) (θ : Params G m) (a b c : G) : ℝ :=
  ((Real.exp (logits σ θ a b c) / ∑ c' : G, Real.exp (logits σ θ a b c')) -
    if c = a * b then 1 else 0) / ((Fintype.card G : ℝ) ^ 2)

theorem softmaxResidual_sum_zero {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ : ℝ → ℝ) (θ : Params G m) (a b : G) :
    ∑ c : G, softmaxResidual σ θ a b c = 0 := by
  unfold softmaxResidual
  rw [← Finset.sum_div]
  have hden : (∑ c' : G, Real.exp (logits σ θ a b c')) ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty)
  have h1 : ∑ c : G, (Real.exp (logits σ θ a b c) / ∑ c' : G, Real.exp (logits σ θ a b c') -
      if c = a * b then (1 : ℝ) else 0) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self hden]
    simp
  rw [h1, zero_div]

/-- Exact analytical gradient `∇ L_λ(θ)` (using `dσ`, with `dActRelu 0 = 0`). -/
def lossGrad {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam : ℝ) (θ : Params G m) : Params G m where
  u i a :=
    (∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
      2 * lam * θ.u i a
  v i b :=
    (∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
      2 * lam * θ.v i b
  w i c :=
    (∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c) +
      2 * lam * θ.w i c

/-- Coordinatewise Adam state `(θ, m₁, m₂)`. -/
structure AdamState (G : Type*) (m : ℕ) where
  θ : Params G m
  m1 : Params G m
  m2 : Params G m

@[ext]
theorem AdamState.ext {G : Type*} {m : ℕ} {s₁ s₂ : AdamState G m}
    (hθ : s₁.θ = s₂.θ) (hm1 : s₁.m1 = s₂.m1) (hm2 : s₁.m2 = s₂.m2) : s₁ = s₂ := by
  cases s₁; cases s₂; simp_all

def adamCoordUpdate (lr β1 β2 eps : ℝ) (step : ℕ) (x f s g : ℝ) : ℝ × ℝ × ℝ :=
  let f' := β1 * f + (1 - β1) * g
  let s' := β2 * s + (1 - β2) * g ^ 2
  let fhat := f' / (1 - β1 ^ step)
  let shat := s' / (1 - β2 ^ step)
  let x' := x - lr * fhat / (Real.sqrt shat + eps)
  (x', f', s')

/-- One full-batch Adam step at iteration `step ≥ 1`. -/
def adamStep {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam lr β1 β2 eps : ℝ) (step : ℕ) (st : AdamState G m) : AdamState G m :=
  let g := lossGrad σ dσ lam st.θ
  { θ := {
      u := fun i a => (adamCoordUpdate lr β1 β2 eps step (st.θ.u i a) (st.m1.u i a) (st.m2.u i a) (g.u i a)).1
      v := fun i b => (adamCoordUpdate lr β1 β2 eps step (st.θ.v i b) (st.m1.v i b) (st.m2.v i b) (g.v i b)).1
      w := fun i c => (adamCoordUpdate lr β1 β2 eps step (st.θ.w i c) (st.m1.w i c) (st.m2.w i c) (g.w i c)).1
    }
    m1 := {
      u := fun i a => (adamCoordUpdate lr β1 β2 eps step (st.θ.u i a) (st.m1.u i a) (st.m2.u i a) (g.u i a)).2.1
      v := fun i b => (adamCoordUpdate lr β1 β2 eps step (st.θ.v i b) (st.m1.v i b) (st.m2.v i b) (g.v i b)).2.1
      w := fun i c => (adamCoordUpdate lr β1 β2 eps step (st.θ.w i c) (st.m1.w i c) (st.m2.w i c) (g.w i c)).2.1
    }
    m2 := {
      u := fun i a => (adamCoordUpdate lr β1 β2 eps step (st.θ.u i a) (st.m1.u i a) (st.m2.u i a) (g.u i a)).2.2
      v := fun i b => (adamCoordUpdate lr β1 β2 eps step (st.θ.v i b) (st.m1.v i b) (st.m2.v i b) (g.v i b)).2.2
      w := fun i c => (adamCoordUpdate lr β1 β2 eps step (st.θ.w i c) (st.m1.w i c) (st.m2.w i c) (g.w i c)).2.2
    } }

/-- Iterated full-batch Adam for `T` updates. -/
def adamIter {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam lr β1 β2 eps : ℝ) : ℕ → AdamState G m → AdamState G m
  | 0, st => st
  | k + 1, st => adamStep σ dσ lam lr β1 β2 eps (k + 1) (adamIter σ dσ lam lr β1 β2 eps k st)

def sqDist {G : Type*} [Fintype G] {m : ℕ} (θ₁ θ₂ : Params G m) : ℝ :=
  ∑ i : Fin m,
    (∑ g : G, (θ₁.u i g - θ₂.u i g) ^ 2 +
     ∑ g : G, (θ₁.v i g - θ₂.v i g) ^ 2 +
     ∑ g : G, (θ₁.w i g - θ₂.w i g) ^ 2)

/-! ## 2. Theorem 1: Exact Automorphism Equivariance of Full-Batch Adam -/

/-- Automorphism action `θ^α` defined by `u_i^α(g) = u_i(α⁻¹(g))`, etc. -/
def actParams {G : Type*} [Mul G] {m : ℕ} (α : G ≃* G) (θ : Params G m) : Params G m where
  u i g := θ.u i (α.symm g)
  v i g := θ.v i (α.symm g)
  w i g := θ.w i (α.symm g)

def actAdam {G : Type*} [Mul G] {m : ℕ} (α : G ≃* G) (st : AdamState G m) : AdamState G m where
  θ := actParams α st.θ
  m1 := actParams α st.m1
  m2 := actParams α st.m2

theorem logits_aut_equiv {G : Type*} [Mul G] {m : ℕ} (σ : ℝ → ℝ) (α : G ≃* G)
    (θ : Params G m) (a b c : G) :
    logits σ (actParams α θ) a b c = logits σ θ (α.symm a) (α.symm b) (α.symm c) := rfl

theorem sqNorm_aut_inv {G : Type*} [Fintype G] [Mul G] {m : ℕ} (α : G ≃* G) (θ : Params G m) :
    sqNorm (actParams α θ) = sqNorm θ := by
  unfold sqNorm actParams
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : ∑ g : G, (θ.u i (α.symm g)) ^ 2 = ∑ g : G, (θ.u i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ.u i g) ^ 2)
  have hv : ∑ g : G, (θ.v i (α.symm g)) ^ 2 = ∑ g : G, (θ.v i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ.v i g) ^ 2)
  have hw : ∑ g : G, (θ.w i (α.symm g)) ^ 2 = ∑ g : G, (θ.w i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ.w i g) ^ 2)
  rw [hu, hv, hw]

theorem sqDist_aut_inv {G : Type*} [Fintype G] [Mul G] {m : ℕ} (α : G ≃* G) (θ₁ θ₂ : Params G m) :
    sqDist (actParams α θ₁) (actParams α θ₂) = sqDist θ₁ θ₂ := by
  unfold sqDist actParams
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : ∑ g : G, (θ₁.u i (α.symm g) - θ₂.u i (α.symm g)) ^ 2 =
      ∑ g : G, (θ₁.u i g - θ₂.u i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ₁.u i g - θ₂.u i g) ^ 2)
  have hv : ∑ g : G, (θ₁.v i (α.symm g) - θ₂.v i (α.symm g)) ^ 2 =
      ∑ g : G, (θ₁.v i g - θ₂.v i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ₁.v i g - θ₂.v i g) ^ 2)
  have hw : ∑ g : G, (θ₁.w i (α.symm g) - θ₂.w i (α.symm g)) ^ 2 =
      ∑ g : G, (θ₁.w i g - θ₂.w i g) ^ 2 :=
    Equiv.sum_comp α.symm.toEquiv (fun g => (θ₁.w i g - θ₂.w i g) ^ 2)
  rw [hu, hv, hw]

theorem ceLoss_aut_inv {G : Type*} [Fintype G] [Group G] {m : ℕ}
    (σ : ℝ → ℝ) (α : G ≃* G) (θ : Params G m) :
    ceLoss σ (actParams α θ) = ceLoss σ θ := by
  unfold ceLoss
  congr 1
  have hinner : ∀ a b : G,
      Real.log (∑ c : G, Real.exp (logits σ (actParams α θ) a b c)) -
        logits σ (actParams α θ) a b (a * b) =
      Real.log (∑ c : G, Real.exp (logits σ θ (α.symm a) (α.symm b) c)) -
        logits σ θ (α.symm a) (α.symm b) (α.symm a * α.symm b) := by
    intro a b
    have hsum : ∑ c : G, Real.exp (logits σ (actParams α θ) a b c) =
        ∑ c : G, Real.exp (logits σ θ (α.symm a) (α.symm b) c) :=
      Equiv.sum_comp α.symm.toEquiv (fun c => Real.exp (logits σ θ (α.symm a) (α.symm b) c))
    rw [hsum, logits_aut_equiv, map_mul α.symm a b]
  simp_rw [hinner]
  calc ∑ a : G, ∑ b : G,
        (Real.log (∑ c : G, Real.exp (logits σ θ (α.symm a) (α.symm b) c)) -
          logits σ θ (α.symm a) (α.symm b) (α.symm a * α.symm b))
      = ∑ a : G, ∑ b : G,
        (Real.log (∑ c : G, Real.exp (logits σ θ (α.symm a) b c)) -
          logits σ θ (α.symm a) b (α.symm a * b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Equiv.sum_comp α.symm.toEquiv
          (fun b => Real.log (∑ c : G, Real.exp (logits σ θ (α.symm a) b c)) -
            logits σ θ (α.symm a) b (α.symm a * b))
    _ = ∑ a : G, ∑ b : G,
        (Real.log (∑ c : G, Real.exp (logits σ θ a b c)) -
          logits σ θ a b (a * b)) :=
        Equiv.sum_comp α.symm.toEquiv
          (fun a => ∑ b : G, (Real.log (∑ c : G, Real.exp (logits σ θ a b c)) -
            logits σ θ a b (a * b)))

theorem totalLoss_aut_inv {G : Type*} [Fintype G] [Group G] {m : ℕ}
    (σ : ℝ → ℝ) (lam : ℝ) (α : G ≃* G) (θ : Params G m) :
    totalLoss σ lam (actParams α θ) = totalLoss σ lam θ := by
  unfold totalLoss
  rw [ceLoss_aut_inv, sqNorm_aut_inv]

theorem softmaxResidual_aut_equiv {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ : ℝ → ℝ) (α : G ≃* G) (θ : Params G m) (a b c : G) :
    softmaxResidual σ (actParams α θ) a b c =
      softmaxResidual σ θ (α.symm a) (α.symm b) (α.symm c) := by
  unfold softmaxResidual
  have hsum : ∑ c' : G, Real.exp (logits σ (actParams α θ) a b c') =
      ∑ c' : G, Real.exp (logits σ θ (α.symm a) (α.symm b) c') :=
    Equiv.sum_comp α.symm.toEquiv (fun c' => Real.exp (logits σ θ (α.symm a) (α.symm b) c'))
  have hind : (if c = a * b then (1 : ℝ) else 0) =
      (if α.symm c = α.symm a * α.symm b then (1 : ℝ) else 0) := by
    rw [← map_mul α.symm a b]
    exact if_congr α.symm.injective.eq_iff.symm rfl rfl
  rw [logits_aut_equiv, hsum, hind]

theorem lossGrad_aut_equiv {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam : ℝ) (α : G ≃* G) (θ : Params G m) :
    lossGrad σ dσ lam (actParams α θ) = actParams α (lossGrad σ dσ lam θ) := by
  ext i g
  · change (∑ b : G, (∑ c : G, softmaxResidual σ (actParams α θ) g b c * θ.w i (α.symm c)) *
        dσ (θ.u i (α.symm g) + θ.v i (α.symm b))) + 2 * lam * θ.u i (α.symm g) =
      (∑ b : G, (∑ c : G, softmaxResidual σ θ (α.symm g) b c * θ.w i c) *
        dσ (θ.u i (α.symm g) + θ.v i b)) + 2 * lam * θ.u i (α.symm g)
    congr 1
    have h1 : ∀ b : G,
        (∑ c : G, softmaxResidual σ (actParams α θ) g b c * θ.w i (α.symm c)) *
          dσ (θ.u i (α.symm g) + θ.v i (α.symm b)) =
        (∑ c : G, softmaxResidual σ θ (α.symm g) (α.symm b) c * θ.w i c) *
          dσ (θ.u i (α.symm g) + θ.v i (α.symm b)) := by
      intro b; congr 1
      simp_rw [softmaxResidual_aut_equiv]
      exact Equiv.sum_comp α.symm.toEquiv
        (fun c => softmaxResidual σ θ (α.symm g) (α.symm b) c * θ.w i c)
    simp_rw [h1]
    exact Equiv.sum_comp α.symm.toEquiv
      (fun b => (∑ c : G, softmaxResidual σ θ (α.symm g) b c * θ.w i c) *
        dσ (θ.u i (α.symm g) + θ.v i b))
  · change (∑ a : G, (∑ c : G, softmaxResidual σ (actParams α θ) a g c * θ.w i (α.symm c)) *
        dσ (θ.u i (α.symm a) + θ.v i (α.symm g))) + 2 * lam * θ.v i (α.symm g) =
      (∑ a : G, (∑ c : G, softmaxResidual σ θ a (α.symm g) c * θ.w i c) *
        dσ (θ.u i a + θ.v i (α.symm g))) + 2 * lam * θ.v i (α.symm g)
    congr 1
    have h1 : ∀ a : G,
        (∑ c : G, softmaxResidual σ (actParams α θ) a g c * θ.w i (α.symm c)) *
          dσ (θ.u i (α.symm a) + θ.v i (α.symm g)) =
        (∑ c : G, softmaxResidual σ θ (α.symm a) (α.symm g) c * θ.w i c) *
          dσ (θ.u i (α.symm a) + θ.v i (α.symm g)) := by
      intro a; congr 1
      simp_rw [softmaxResidual_aut_equiv]
      exact Equiv.sum_comp α.symm.toEquiv
        (fun c => softmaxResidual σ θ (α.symm a) (α.symm g) c * θ.w i c)
    simp_rw [h1]
    exact Equiv.sum_comp α.symm.toEquiv
      (fun a => (∑ c : G, softmaxResidual σ θ a (α.symm g) c * θ.w i c) *
        dσ (θ.u i a + θ.v i (α.symm g)))
  · change (∑ a : G, ∑ b : G, σ (θ.u i (α.symm a) + θ.v i (α.symm b)) *
        softmaxResidual σ (actParams α θ) a b g) + 2 * lam * θ.w i (α.symm g) =
      (∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) *
        softmaxResidual σ θ a b (α.symm g)) + 2 * lam * θ.w i (α.symm g)
    congr 1
    simp_rw [softmaxResidual_aut_equiv]
    calc ∑ a : G, ∑ b : G,
          σ (θ.u i (α.symm a) + θ.v i (α.symm b)) *
            softmaxResidual σ θ (α.symm a) (α.symm b) (α.symm g)
        = ∑ a : G, ∑ b : G,
          σ (θ.u i (α.symm a) + θ.v i b) *
            softmaxResidual σ θ (α.symm a) b (α.symm g) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact Equiv.sum_comp α.symm.toEquiv
            (fun b => σ (θ.u i (α.symm a) + θ.v i b) *
              softmaxResidual σ θ (α.symm a) b (α.symm g))
      _ = ∑ a : G, ∑ b : G,
          σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b (α.symm g) :=
          Equiv.sum_comp α.symm.toEquiv
            (fun a => ∑ b : G, σ (θ.u i a + θ.v i b) *
              softmaxResidual σ θ a b (α.symm g))

/-- **Theorem 1a (One-step full-batch Adam equivariance):**
    For every finite group `G`, automorphism `α : G ≃* G`, activation `(σ, dσ)`
    (including `x²` and `ReLU` with `ReLU'(0) = 0`), width `m`, decay `λ`, and Adam
    hyperparameters, one Adam update commutes exactly with `actAdam α`. -/
theorem adamStep_aut_equiv {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam lr β1 β2 eps : ℝ) (step : ℕ) (α : G ≃* G) (st : AdamState G m) :
    adamStep σ dσ lam lr β1 β2 eps step (actAdam α st) =
      actAdam α (adamStep σ dσ lam lr β1 β2 eps step st) := by
  unfold adamStep actAdam
  dsimp only
  rw [lossGrad_aut_equiv]
  ext i g <;> rfl

/-- **Theorem 1b (Finite-horizon full-batch Adam equivariance):**
    For every `T : ℕ`, `T` steps of full-batch Adam from `θ₀^α` equal `(θ_T)^α`. -/
theorem adamIter_aut_equiv {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam lr β1 β2 eps : ℝ) (T : ℕ) (α : G ≃* G) (st : AdamState G m) :
    adamIter σ dσ lam lr β1 β2 eps T (actAdam α st) =
      actAdam α (adamIter σ dσ lam lr β1 β2 eps T st) := by
  induction T with
  | zero => rfl
  | succ k ih =>
    simp only [adamIter, ih, adamStep_aut_equiv]

/-- **Theorem 1c (Exact stopping-rule invariance):**
    Both the strict and clamped relative loss and parameter changes at every step `t`
    are identically invariant under every group automorphism `α : G ≃* G`. -/
theorem stopping_metrics_aut_inv {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (lam lr β1 β2 eps : ℝ) (t : ℕ) (α : G ≃* G) (st : AdamState G m) :
    let st_t := adamIter σ dσ lam lr β1 β2 eps t st
    let st_next := adamStep σ dσ lam lr β1 β2 eps (t + 1) st_t
    let st_t' := adamIter σ dσ lam lr β1 β2 eps t (actAdam α st)
    let st_next' := adamStep σ dσ lam lr β1 β2 eps (t + 1) st_t'
    totalLoss σ lam st_next'.θ = totalLoss σ lam st_next.θ ∧
    totalLoss σ lam st_t'.θ = totalLoss σ lam st_t.θ ∧
    sqNorm st_t'.θ = sqNorm st_t.θ ∧
    sqDist st_next'.θ st_t'.θ = sqDist st_next.θ st_t.θ := by
  dsimp only
  rw [adamIter_aut_equiv, adamStep_aut_equiv]
  exact ⟨totalLoss_aut_inv σ lam α _, totalLoss_aut_inv σ lam α _,
    sqNorm_aut_inv α _, sqDist_aut_inv α _ _⟩

/-! ## 3. Theorem 2: Exact Width-2 ReLU Impossibility & Sharp Accuracy Ceiling -/

/-- Entry `(a, b)` is strictly classified as `a * b` by network `θ`. -/
def isCorrect {G : Type*} [Group G] {m : ℕ} (σ : ℝ → ℝ) (θ : Params G m) (a b : G) : Prop :=
  ∀ c : G, c ≠ a * b → logits σ θ a b c < logits σ θ a b (a * b)

lemma width2_relu_active_pos {G : Type*} [Group G] (hnt : Nontrivial G)
    (θ : Params G 2) (a b : G) (hc : isCorrect actRelu θ a b) :
    0 < actRelu (θ.u 0 a + θ.v 0 b) + actRelu (θ.u 1 a + θ.v 1 b) := by
  rcases exists_ne (a * b) with ⟨c', hc'⟩
  have hlt := hc c' hc'
  have h0 : 0 ≤ actRelu (θ.u 0 a + θ.v 0 b) := le_max_right _ 0
  have h1 : 0 ≤ actRelu (θ.u 1 a + θ.v 1 b) := le_max_right _ 0
  by_contra hle; push Not at hle
  have hz0 : actRelu (θ.u 0 a + θ.v 0 b) = 0 := by linarith
  have hz1 : actRelu (θ.u 1 a + θ.v 1 b) = 0 := by linarith
  unfold logits at hlt
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hz0, hz1] at hlt
  simp at hlt

/-- Normalized ray angle `t(a, b) = h₁(a, b) / (h₀(a, b) + h₁(a, b)) ∈ [0, 1]`. -/
def rayParam {G : Type*} (θ : Params G 2) (a b : G) : ℝ :=
  actRelu (θ.u 1 a + θ.v 1 b) /
    (actRelu (θ.u 0 a + θ.v 0 b) + actRelu (θ.u 1 a + θ.v 1 b))

lemma rayParam_bounds {G : Type*} [Group G] (hnt : Nontrivial G)
    (θ : Params G 2) (a b : G) (hc : isCorrect actRelu θ a b) :
    0 ≤ rayParam θ a b ∧ rayParam θ a b ≤ 1 := by
  have hpos := width2_relu_active_pos hnt θ a b hc
  have h0 : 0 ≤ actRelu (θ.u 0 a + θ.v 0 b) := le_max_right _ 0
  have h1 : 0 ≤ actRelu (θ.u 1 a + θ.v 1 b) := le_max_right _ 0
  unfold rayParam
  exact ⟨div_nonneg h1 (le_of_lt hpos), (div_le_one hpos).mpr (by linarith)⟩

/-- Strict disjointness of winning ray intervals for distinct group elements `c₁ ≠ c₂`. -/
lemma width2_relu_ray_intervals_disjoint {G : Type*} [Group G] (hnt : Nontrivial G)
    (θ : Params G 2) (c₁ c₂ : G) (h12 : c₁ ≠ c₂)
    (a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : G)
    (h1 : a₁ * b₁ = c₁ ∧ isCorrect actRelu θ a₁ b₁)
    (h2 : a₂ * b₂ = c₂ ∧ isCorrect actRelu θ a₂ b₂)
    (h1' : a₁' * b₁' = c₁ ∧ isCorrect actRelu θ a₁' b₁')
    (h2' : a₂' * b₂' = c₂ ∧ isCorrect actRelu θ a₂' b₂')
    (hlt : rayParam θ a₁ b₁ < rayParam θ a₂ b₂) :
    rayParam θ a₁' b₁' < rayParam θ a₂' b₂' := by
  set dw0 := θ.w 0 c₁ - θ.w 0 c₂
  set dw1 := θ.w 1 c₁ - θ.w 1 c₂
  -- At any pair (a, b), (1 - t) * dw0 + t * dw1 = (logits(c1) - logits(c2)) / (h0 + h1)
  have haff : ∀ a b : G, isCorrect actRelu θ a b →
      (1 - rayParam θ a b) * dw0 + rayParam θ a b * dw1 =
        (logits actRelu θ a b c₁ - logits actRelu θ a b c₂) /
          (actRelu (θ.u 0 a + θ.v 0 b) + actRelu (θ.u 1 a + θ.v 1 b)) := by
    intro a b hc
    have hpos := ne_of_gt (width2_relu_active_pos hnt θ a b hc)
    unfold rayParam logits
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    field_simp [hpos]
    ring
  have hpos_c1 : ∀ a b : G, a * b = c₁ → isCorrect actRelu θ a b →
      0 < (1 - rayParam θ a b) * dw0 + rayParam θ a b * dw1 := by
    intro a b hab hc
    rw [haff a b hc]
    apply div_pos _ (width2_relu_active_pos hnt θ a b hc)
    have := hc c₂ (hab ▸ h12.symm)
    rw [hab] at this; linarith
  have hneg_c2 : ∀ a b : G, a * b = c₂ → isCorrect actRelu θ a b →
      (1 - rayParam θ a b) * dw0 + rayParam θ a b * dw1 < 0 := by
    intro a b hab hc
    rw [haff a b hc]
    apply div_neg_of_neg_of_pos _ (width2_relu_active_pos hnt θ a b hc)
    have := hc c₁ (hab ▸ h12)
    rw [hab] at this; linarith
  have hp1 := hpos_c1 a₁ b₁ h1.1 h1.2
  have hn2 := hneg_c2 a₂ b₂ h2.1 h2.2
  have hp1' := hpos_c1 a₁' b₁' h1'.1 h1'.2
  have hn2' := hneg_c2 a₂' b₂' h2'.1 h2'.2
  -- From hp1 and hn2 with t1 < t2: (t2 - t1) * (dw1 - dw0) < 0, hence dw1 - dw0 < 0
  have hslope : dw1 - dw0 < 0 := by
    have hdiff : (rayParam θ a₂ b₂ - rayParam θ a₁ b₁) * (dw1 - dw0) < 0 := by linarith
    nlinarith
  -- From hp1' and hn2': (t2' - t1') * (dw1 - dw0) < 0, hence t1' < t2'
  have hdiff' : (rayParam θ a₂' b₂' - rayParam θ a₁' b₁') * (dw1 - dw0) < 0 := by linarith
  nlinarith

/-- Translating a ray cut `t(a, b) < τ` or `τ < t(a, b)` into an exact additive threshold
    `A(a) + B(b)` where `A(a) = (1 - τ) u₁(a) - τ u₀(a)` and `B(b) = (1 - τ) v₁(b) - τ v₀(b)`. -/
lemma rayParam_cut_to_additive {G : Type*} [Group G] (hnt : Nontrivial G)
    (θ : Params G 2) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (a b : G)
    (hc : isCorrect actRelu θ a b) :
    let A : G → ℝ := fun x => (1 - τ) * θ.u 1 x - τ * θ.u 0 x
    let B : G → ℝ := fun y => (1 - τ) * θ.v 1 y - τ * θ.v 0 y
    (rayParam θ a b < τ → A a + B b < 0) ∧ (τ < rayParam θ a b → 0 < A a + B b) := by
  intro A B
  have hpos := width2_relu_active_pos hnt θ a b hc
  have h0nn : 0 ≤ actRelu (θ.u 0 a + θ.v 0 b) := le_max_right _ 0
  have h1nn : 0 ≤ actRelu (θ.u 1 a + θ.v 1 b) := le_max_right _ 0
  constructor
  · intro hlt
    have hmul : actRelu (θ.u 1 a + θ.v 1 b) <
        τ * (actRelu (θ.u 0 a + θ.v 0 b) + actRelu (θ.u 1 a + θ.v 1 b)) :=
      (div_lt_iff₀ hpos).mp hlt
    have hlin : (1 - τ) * actRelu (θ.u 1 a + θ.v 1 b) < τ * actRelu (θ.u 0 a + θ.v 0 b) := by
      linarith
    have h0pos : 0 < actRelu (θ.u 0 a + θ.v 0 b) := by nlinarith
    have hx0 : actRelu (θ.u 0 a + θ.v 0 b) = θ.u 0 a + θ.v 0 b := by
      unfold actRelu at h0pos ⊢
      rcases le_total (θ.u 0 a + θ.v 0 b) 0 with hle | hge
      · rw [max_eq_right hle] at h0pos; linarith
      · exact max_eq_left hge
    have hx1 : θ.u 1 a + θ.v 1 b ≤ actRelu (θ.u 1 a + θ.v 1 b) := le_max_left _ 0
    have h1le : (1 - τ) * (θ.u 1 a + θ.v 1 b) ≤ (1 - τ) * actRelu (θ.u 1 a + θ.v 1 b) :=
      mul_le_mul_of_nonneg_left hx1 (by linarith)
    rw [hx0] at hlin
    dsimp only [A, B]; linarith
  · intro hgt
    have hmul : τ * (actRelu (θ.u 0 a + θ.v 0 b) + actRelu (θ.u 1 a + θ.v 1 b)) <
        actRelu (θ.u 1 a + θ.v 1 b) :=
      (lt_div_iff₀ hpos).mp hgt
    have hlin : τ * actRelu (θ.u 0 a + θ.v 0 b) < (1 - τ) * actRelu (θ.u 1 a + θ.v 1 b) := by
      linarith
    have h1pos : 0 < actRelu (θ.u 1 a + θ.v 1 b) := by nlinarith
    have hx1 : actRelu (θ.u 1 a + θ.v 1 b) = θ.u 1 a + θ.v 1 b := by
      unfold actRelu at h1pos ⊢
      rcases le_total (θ.u 1 a + θ.v 1 b) 0 with hle | hge
      · rw [max_eq_right hle] at h1pos; linarith
      · exact max_eq_left hge
    have hx0 : θ.u 0 a + θ.v 0 b ≤ actRelu (θ.u 0 a + θ.v 0 b) := le_max_left _ 0
    have h0le : τ * (θ.u 0 a + θ.v 0 b) ≤ τ * actRelu (θ.u 0 a + θ.v 0 b) :=
      mul_le_mul_of_nonneg_left hx0 (le_of_lt hτ0)
    rw [hx1] at hlin
    dsimp only [A, B]; linarith

/-- **Lemma 2a (Ferrers Diagonal Square Mismatch Lower Bound):**
    For any finite group `G` of order `n`, any subset `R ⊆ G`, and any additive
    threshold `A(a) + B(b)`, the number of pairs `(a, b) ∈ G × G` disagreeing with
    the threshold is at least `(n - |R|) * |R|`. -/
theorem ferrers_mismatch_lower_bound {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (A B : G → ℝ) (R : Finset G) :
    let n := Fintype.card G
    let k := n - R.card
    let mis := (Finset.univ : Finset (G × G)).filter (fun p =>
      (p.1 * p.2 ∈ R ∧ A p.1 + B p.2 ≤ 0) ∨ (p.1 * p.2 ∉ R ∧ 0 < A p.1 + B p.2))
    k * R.card ≤ mis.card := by
  classical
  intro n k mis
  let eG : Fin n ≃ G := (Fintype.equivFin G).symm
  let σA := Tuple.sort (fun i : Fin n => A (eG i))
  let σB := Tuple.sort (fun i : Fin n => B (eG i))
  let aSeq : Fin n → G := fun i => eG (σA i)
  let bSeq : Fin n → G := fun i => eG (σB i)
  have haMono : Monotone (fun i => A (aSeq i)) := Tuple.monotone_sort (fun i => A (eG i))
  have hbMono : Monotone (fun i => B (bSeq i)) := Tuple.monotone_sort (fun i => B (eG i))
  let eA : Fin n ≃ G := Equiv.ofBijective aSeq (eG.bijective.comp σA.bijective)
  let eB : Fin n ≃ G := Equiv.ofBijective bSeq (eG.bijective.comp σB.bijective)
  let S_le := (Finset.univ : Finset (Fin n)).filter (fun i => A (aSeq i) + B (bSeq i) ≤ 0)
  let p := S_le.card
  have hp_le : p ≤ n := by simpa [p, n] using Finset.card_le_univ S_le
  have hS_le_lt : ∀ i : Fin n, A (aSeq i) + B (bSeq i) ≤ 0 ↔ i.val < p := by
    have hdown : ∀ i j : Fin n, i ≤ j → j ∈ S_le → i ∈ S_le := by
      intro i j hij hj
      simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := haMono hij; have := hbMono hij; linarith
    have hcard_lt : ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < p)).card = p := by
      refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range p)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        have hmp : m < p := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hmp hp_le⟩, by simp [hmp], rfl⟩
    have hsub : S_le ⊆ (Finset.univ : Finset (Fin n)).filter (fun i => i.val < p) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle_sub : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)) ⊆ S_le := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hdown j i hj hi
      have hcard_i : (Finset.univ.filter (fun j : Fin n => j.val ≤ i.val)).card = i.val + 1 := by
        refine (Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_).trans (Finset.card_range (i.val + 1))
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro x _ y _ h; exact Fin.ext h
        · intro m hm
          have hmi : m ≤ i.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact ⟨⟨m, lt_of_le_of_lt hmi i.isLt⟩,
            by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmi, rfl⟩
      have hle_p : i.val + 1 ≤ p := by
        rw [← hcard_i]; exact Finset.card_le_card hle_sub
      omega
    have heq : S_le = (Finset.univ : Finset (Fin n)).filter (fun i => i.val < p) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt])
    intro i; simpa [S_le] using Finset.ext_iff.mp heq i
  let P := (Finset.univ : Finset G).filter (fun a => (eA.symm a).val < p)
  let Q := (Finset.univ : Finset G).filter (fun b => (eB.symm b).val < p)
  let Pc := (Finset.univ : Finset G).filter (fun a => p ≤ (eA.symm a).val)
  let Qc := (Finset.univ : Finset G).filter (fun b => p ≤ (eB.symm b).val)
  have hP_card : P.card = p := by
    refine (Finset.card_bij (fun a _ => (eA.symm a).val) ?_ ?_ ?_).trans (Finset.card_range p)
    · intro a ha; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Finset.mem_range.mpr ha
    · intro a₁ _ a₂ _ h; exact eA.symm.injective (Fin.ext h)
    · intro m hm
      have hmp : m < p := Finset.mem_range.mp hm
      exact ⟨eA ⟨m, lt_of_lt_of_le hmp hp_le⟩, by simp [P, hmp], by simp⟩
  have hQ_card : Q.card = p := by
    refine (Finset.card_bij (fun b _ => (eB.symm b).val) ?_ ?_ ?_).trans (Finset.card_range p)
    · intro b hb; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_range.mpr hb
    · intro b₁ _ b₂ _ h; exact eB.symm.injective (Fin.ext h)
    · intro m hm
      have hmp : m < p := Finset.mem_range.mp hm
      exact ⟨eB ⟨m, lt_of_lt_of_le hmp hp_le⟩, by simp [Q, hmp], by simp⟩
  have hPc_card : Pc.card = n - p := by
    have hd : Disjoint P Pc := by rw [Finset.disjoint_filter]; intro a _ h1 h2; omega
    have hu : P ∪ Pc = Finset.univ := by
      ext a; simp only [P, Pc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge _ _
    have htot := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, hP_card] at htot
    change n = p + Pc.card at htot; omega
  have hQc_card : Qc.card = n - p := by
    have hd : Disjoint Q Qc := by rw [Finset.disjoint_filter]; intro b _ h1 h2; omega
    have hu : Q ∪ Qc = Finset.univ := by
      ext b; simp only [Q, Qc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge _ _
    have htot := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, hQ_card] at htot
    change n = p + Qc.card at htot; omega
  have hPQ_le : ∀ a ∈ P, ∀ b ∈ Q, A a + B b ≤ 0 := by
    intro a ha b hb
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hlt : max (eA.symm a).val (eB.symm b).val < p := max_lt ha hb
    let idx : Fin n := ⟨max (eA.symm a).val (eB.symm b).val, lt_of_lt_of_le hlt hp_le⟩
    have h1 : A a ≤ A (aSeq idx) := by
      have : a = aSeq (eA.symm a) := (eA.apply_symm_apply a).symm
      rw [this]; exact haMono (le_max_left _ _)
    have h2 : B b ≤ B (bSeq idx) := by
      have : b = bSeq (eB.symm b) := (eB.apply_symm_apply b).symm
      rw [this]; exact hbMono (le_max_right _ _)
    have h3 : A (aSeq idx) + B (bSeq idx) ≤ 0 := (hS_le_lt idx).mpr hlt
    linarith
  have hPcQc_gt : ∀ a ∈ Pc, ∀ b ∈ Qc, 0 < A a + B b := by
    intro a ha b hb
    simp only [Pc, Qc, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hge : p ≤ min (eA.symm a).val (eB.symm b).val := le_min ha hb
    let idx : Fin n := ⟨min (eA.symm a).val (eB.symm b).val,
      lt_of_le_of_lt (min_le_left _ _) (eA.symm a).isLt⟩
    have h1 : A (aSeq idx) ≤ A a := by
      have : a = aSeq (eA.symm a) := (eA.apply_symm_apply a).symm
      rw [this]; exact haMono (min_le_left _ _)
    have h2 : B (bSeq idx) ≤ B b := by
      have : b = bSeq (eB.symm b) := (eB.apply_symm_apply b).symm
      rw [this]; exact hbMono (min_le_right _ _)
    have h3 : 0 < A (aSeq idx) + B (bSeq idx) := by
      by_contra hle; push Not at hle
      have hidx_lt : idx.val < p := (hS_le_lt idx).mp hle
      have hidx_ge : p ≤ idx.val := hge
      omega
    linarith
  let B_blk := (P ×ˢ Q).filter (fun q : G × G => q.1 * q.2 ∈ R)
  let C_blk := (Pc ×ˢ Qc).filter (fun q : G × G => q.1 * q.2 ∈ R)
  let C_mis := (Pc ×ˢ Qc).filter (fun q : G × G => q.1 * q.2 ∉ R)
  let D_blk := (P ×ˢ Qc).filter (fun q : G × G => q.1 * q.2 ∈ R)
  have hsub_mis : B_blk ∪ C_mis ⊆ mis := by
    intro q hq
    simp only [mis, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hq with hb | hc
    · simp only [B_blk, Finset.mem_filter, Finset.mem_product] at hb
      exact Or.inl ⟨hb.2, hPQ_le q.1 hb.1.1 q.2 hb.1.2⟩
    · simp only [C_mis, Finset.mem_filter, Finset.mem_product] at hc
      exact Or.inr ⟨hc.2, hPcQc_gt q.1 hc.1.1 q.2 hc.1.2⟩
  have hdisj_BC : Disjoint B_blk C_mis := by
    rw [Finset.disjoint_left]; intro q hb hc
    simp only [B_blk, C_mis, Finset.mem_filter, Finset.mem_product, P, Pc,
      Finset.mem_univ, true_and] at hb hc; omega
  have hmis_ge : B_blk.card + C_mis.card ≤ mis.card := by
    rw [← Finset.card_union_of_disjoint hdisj_BC]; exact Finset.card_le_card hsub_mis
  have hC_tot : C_blk.card + C_mis.card = (n - p) * (n - p) := by
    have hd : Disjoint C_blk C_mis := by
      rw [Finset.disjoint_filter]; intro q _ h1 h2; exact h2 h1
    have hu : C_blk ∪ C_mis = Pc ×ˢ Qc := by
      ext q; simp only [C_blk, C_mis, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_product, hPc_card, hQc_card]
  have hBD : B_blk.card + D_blk.card = p * R.card := by
    have hd : Disjoint B_blk D_blk := by
      rw [Finset.disjoint_left]; intro q hb hd'
      simp only [B_blk, D_blk, Finset.mem_filter, Finset.mem_product, Q, Qc,
        Finset.mem_univ, true_and] at hb hd'; omega
    have hu : B_blk ∪ D_blk = (P ×ˢ (Finset.univ : Finset G)).filter (fun q : G × G => q.1 * q.2 ∈ R) := by
      ext q; simp only [B_blk, D_blk, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Q, Qc, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro (⟨⟨h1, _⟩, h3⟩ | ⟨⟨h1, _⟩, h3⟩) <;> exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        by_cases hlt : (eB.symm q.2).val < p
        · exact Or.inl ⟨⟨h1, hlt⟩, h3⟩
        · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
    have hbij : ((P ×ˢ (Finset.univ : Finset G)).filter (fun q : G × G => q.1 * q.2 ∈ R)).card =
        (P ×ˢ R).card := by
      refine Finset.card_bij (fun q _ => (q.1, q.1 * q.2)) ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hq ⊢; exact ⟨hq.1, hq.2⟩
      · intro q₁ _ q₂ _ h
        have h1 : q₁.1 = q₂.1 := (Prod.mk.inj h).1
        have h2 : q₁.1 * q₁.2 = q₂.1 * q₂.2 := (Prod.mk.inj h).2
        rw [h1] at h2; exact Prod.ext h1 (mul_left_cancel h2)
      · intro q hq; simp only [Finset.mem_product] at hq
        exact ⟨(q.1, q.1⁻¹ * q.2), by simp [hq.1, hq.2], by simp⟩
    rw [hbij, Finset.card_product, hP_card]
  have hCD : C_blk.card + D_blk.card = (n - p) * R.card := by
    have hd : Disjoint C_blk D_blk := by
      rw [Finset.disjoint_left]; intro q hc hd'
      simp only [C_blk, D_blk, Finset.mem_filter, Finset.mem_product, P, Pc,
        Finset.mem_univ, true_and] at hc hd'; omega
    have hu : C_blk ∪ D_blk = ((Finset.univ : Finset G) ×ˢ Qc).filter (fun q : G × G => q.1 * q.2 ∈ R) := by
      ext q; simp only [C_blk, D_blk, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        P, Pc, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨⟨_, h2⟩, h3⟩ | ⟨⟨_, h2⟩, h3⟩) <;> exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩
        by_cases hlt : (eA.symm q.1).val < p
        · exact Or.inr ⟨⟨hlt, h2⟩, h3⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, h3⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
    have hbij : (((Finset.univ : Finset G) ×ˢ Qc).filter (fun q : G × G => q.1 * q.2 ∈ R)).card =
        (R ×ˢ Qc).card := by
      refine Finset.card_bij (fun q _ => (q.1 * q.2, q.2)) ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.2, hq.1⟩
      · intro q₁ _ q₂ _ h
        have h2 : q₁.2 = q₂.2 := (Prod.mk.inj h).2
        have h1 : q₁.1 * q₁.2 = q₂.1 * q₂.2 := (Prod.mk.inj h).1
        rw [h2] at h1; exact Prod.ext (mul_right_cancel h1) h2
      · intro q hq; simp only [Finset.mem_product] at hq
        exact ⟨(q.1 * q.2⁻¹, q.2), by simp [hq.1, hq.2], by simp⟩
    rw [hbij, Finset.card_product, hQc_card, mul_comm]
  have hR_le : R.card ≤ n := by simpa [n] using Finset.card_le_univ R
  zify [hp_le, hR_le] at hmis_ge hC_tot hBD hCD ⊢
  have hsq : (0 : ℤ) ≤ ((p : ℤ) - (k : ℤ)) ^ 2 := sq_nonneg _
  have hk_eq : (k : ℤ) = (n : ℤ) - (R.card : ℤ) := by omega
  nlinarith

open Classical in
/-- **Theorem 2b (Universal Sharp Width-2 ReLU Accuracy Ceiling):**
    For EVERY finite group `G` of order `n ≥ 2` and EVERY width-2 ReLU network `θ`,
    the number of strictly correctly classified entries in `G × G` is at most
    `n² - (n / 2) * (n - n / 2)`.
    In particular:
    - On `C₅` (`n = 5`): at most `19 / 25 = 76%` accuracy.
    - On `S₃` (`n = 6`): at most `27 / 36 = 75%` accuracy.
    - For EVERY finite group `G` with `|G| ≥ 2`: `100%` accuracy is impossible. -/
theorem width2_relu_accuracy_ceiling {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (θ : Params G 2) :
    let n := Fintype.card G
    let correct := (Finset.univ : Finset (G × G)).filter (fun p => isCorrect actRelu θ p.1 p.2)
    correct.card ≤ n * n - (n / 2) * (n - n / 2) := by
  intro n correct
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let winOf : G → Finset (G × G) := fun c => correct.filter (fun p => p.1 * p.2 = c)
  let W : Finset G := Finset.univ.filter (fun c => (winOf c).Nonempty)
  have hwin_le : ∀ c : G, (winOf c).card ≤ n := by
    intro c
    have hsub : winOf c ⊆ (Finset.univ : Finset (G × G)).filter (fun p => p.1 * p.2 = c) := by
      intro p hp; simp only [winOf, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
    have hcard : ((Finset.univ : Finset (G × G)).filter (fun p => p.1 * p.2 = c)).card = n := by
      refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans Finset.card_univ
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h2 : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [hp₁, ← hp₂, h1]
        exact Prod.ext h1 (mul_left_cancel h2)
      · intro a _; exact ⟨(a, a⁻¹ * c), by simp, rfl⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  have hcorrect_sum : correct.card = ∑ c ∈ W, (winOf c).card := by
    have hpart : correct = W.biUnion winOf := by
      ext p
      simp only [Finset.mem_biUnion, W, winOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hp
        refine ⟨p.1 * p.2, ?_, hp, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    rw [hpart, Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    change Disjoint (winOf c₁) (winOf c₂)
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [winOf, Finset.mem_filter] at hp1 hp2
    exact hne (hp1.2.symm.trans hp2.2)
  set k := n / 2
  by_cases hWm : W.card ≤ k
  · have h1 : correct.card ≤ W.card * n := by
      rw [hcorrect_sum]
      calc ∑ c ∈ W, (winOf c).card ≤ ∑ _c ∈ W, n := Finset.sum_le_sum (fun c _ => hwin_le c)
        _ = W.card * n := by simp
    have hkn : k ≤ n := Nat.div_le_self n 2
    have hkk : k * n ≤ n * n - k * (n - k) := by
      have hsub_le : k * (n - k) ≤ n * n := Nat.mul_le_mul hkn (Nat.sub_le n k)
      have hkn2 : 2 * k ≤ n := Nat.mul_div_le n 2
      zify [hkn, hsub_le]
      nlinarith
    exact h1.trans ((Nat.mul_le_mul_right n hWm).trans hkk)
  · push Not at hWm
    have hW_card : W.card > k := hWm
    let witness : ∀ c : G, c ∈ W → G × G := fun c hc =>
      (Finset.mem_filter.mp hc).2.choose
    have hwit_mem : ∀ c (hc : c ∈ W), witness c hc ∈ winOf c := fun c hc =>
      (Finset.mem_filter.mp hc).2.choose_spec
    let repRay : W → ℝ := fun c => rayParam θ (witness c.1 c.2).1 (witness c.1 c.2).2
    let eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let σW := Tuple.sort (fun i : Fin W.card => repRay (eW i))
    let cSeq : Fin W.card → W := fun i => eW (σW i)
    have hcMono : Monotone (fun i => repRay (cSeq i)) := Tuple.monotone_sort (fun i : Fin W.card => repRay (eW i))
    let eC : Fin W.card ≃ W := Equiv.ofBijective cSeq (eW.bijective.comp σW.bijective)
    -- Split W into L = first k classes and R = G \ L
    let L : Finset G := (Finset.univ.filter (fun i : Fin W.card => i.val < k)).image (fun i => (cSeq i).1)
    let R : Finset G := Finset.univ \ L
    have hL_card : L.card = k := by
      have hinj : Function.Injective (fun i : Fin W.card => (cSeq i).1) :=
        Subtype.val_injective.comp eC.injective
      rw [Finset.card_image_of_injective _ hinj]
      refine (Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_).trans (Finset.card_range k)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i _ j _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hmk hW_card⟩, by simp [hmk], rfl⟩
    have hR_card : R.card = n - k := by
      simp [R, Finset.card_sdiff, hL_card, n]
    -- Strictly ordered witness rays: for i < j in Fin W.card, repRay(cSeq i) < repRay(cSeq j)
    have hstrict_rep : ∀ i j : Fin W.card, i < j → repRay (cSeq i) < repRay (cSeq j) := by
      intro i j hij
      have hle := hcMono (le_of_lt hij)
      have hne_c : (cSeq i).1 ≠ (cSeq j).1 := fun h => ne_of_lt hij (eC.injective (Subtype.ext h))
      have hne_r : repRay (cSeq i) ≠ repRay (cSeq j) := by
        intro heq
        -- Equal rayParam implies proportional (h0, h1) so same unique maximizer, contradiction!
        set p1 := witness (cSeq i).1 (cSeq i).2
        set p2 := witness (cSeq j).1 (cSeq j).2
        have hm1 := hwit_mem (cSeq i).1 (cSeq i).2
        have hm2 := hwit_mem (cSeq j).1 (cSeq j).2
        simp only [winOf, correct, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
        have hpos1 := width2_relu_active_pos hnt θ p1.1 p1.2 hm1.1
        have hpos2 := width2_relu_active_pos hnt θ p2.1 p2.2 hm2.1
        have hlt1 := hm1.1 (cSeq j).1 (by rw [hm1.2]; exact hne_c.symm)
        have hlt2 := hm2.1 (cSeq i).1 (by rw [hm2.2]; exact hne_c)
        rw [hm1.2] at hlt1; rw [hm2.2] at hlt2
        -- Both (1-t)dw0 + t dw1 > 0 and < 0 at the same t!
        have heq_aff : ∀ p : G × G, isCorrect actRelu θ p.1 p.2 →
            (1 - rayParam θ p.1 p.2) * (θ.w 0 (cSeq i).1 - θ.w 0 (cSeq j).1) +
            rayParam θ p.1 p.2 * (θ.w 1 (cSeq i).1 - θ.w 1 (cSeq j).1) =
            (logits actRelu θ p.1 p.2 (cSeq i).1 - logits actRelu θ p.1 p.2 (cSeq j).1) /
              (actRelu (θ.u 0 p.1 + θ.v 0 p.2) + actRelu (θ.u 1 p.1 + θ.v 1 p.2)) := by
          intro p hp
          have hpos := ne_of_gt (width2_relu_active_pos hnt θ p.1 p.2 hp)
          unfold rayParam logits; rw [Fin.sum_univ_two, Fin.sum_univ_two]
          field_simp [hpos]; ring
        have hpos_val : 0 < (1 - repRay (cSeq i)) * (θ.w 0 (cSeq i).1 - θ.w 0 (cSeq j).1) +
            repRay (cSeq i) * (θ.w 1 (cSeq i).1 - θ.w 1 (cSeq j).1) := by
          change 0 < (1 - rayParam θ p1.1 p1.2) * _ + rayParam θ p1.1 p1.2 * _
          rw [heq_aff p1 hm1.1]; exact div_pos (by linarith) hpos1
        have hneg_val : (1 - repRay (cSeq j)) * (θ.w 0 (cSeq i).1 - θ.w 0 (cSeq j).1) +
            repRay (cSeq j) * (θ.w 1 (cSeq i).1 - θ.w 1 (cSeq j).1) < 0 := by
          change (1 - rayParam θ p2.1 p2.2) * _ + rayParam θ p2.1 p2.2 * _ < 0
          rw [heq_aff p2 hm2.1]; exact div_neg_of_neg_of_pos (by linarith) hpos2
        rw [heq] at hpos_val; linarith
      exact lt_of_le_of_ne hle hne_r
    -- Every pair in winOf(cSeq i) (i < k) has rayParam < every pair in winOf(cSeq j) (j ≥ k)
    let L_pairs := correct.filter (fun p => p.1 * p.2 ∈ L)
    let R_pairs := correct.filter (fun p => p.1 * p.2 ∈ R)
    have hL_ne : L_pairs.Nonempty := by
      have hk_pos : 0 < k := by omega
      let i0 : Fin W.card := ⟨0, lt_trans hk_pos hW_card⟩
      have hm := hwit_mem (cSeq i0).1 (cSeq i0).2
      simp only [winOf, Finset.mem_filter] at hm
      refine ⟨witness (cSeq i0).1 (cSeq i0).2, ?_⟩
      simp only [L_pairs, Finset.mem_filter]
      refine ⟨hm.1, ?_⟩
      rw [hm.2]
      exact Finset.mem_image.mpr ⟨i0, by simp [i0, hk_pos], rfl⟩
    have hR_ne : R_pairs.Nonempty := by
      let ik : Fin W.card := ⟨k, hW_card⟩
      have hm := hwit_mem (cSeq ik).1 (cSeq ik).2
      simp only [winOf, Finset.mem_filter] at hm
      refine ⟨witness (cSeq ik).1 (cSeq ik).2, ?_⟩
      simp only [R_pairs, Finset.mem_filter]
      refine ⟨hm.1, ?_⟩
      rw [hm.2]
      simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, L, Finset.mem_image,
        Finset.mem_filter, not_exists, not_and]
      intro i hi heq
      have hidx : i = ik := eC.injective (Subtype.ext heq)
      subst hidx; simp [ik] at hi
    have hsep_all : ∀ p₁ ∈ L_pairs, ∀ p₂ ∈ R_pairs, rayParam θ p₁.1 p₁.2 < rayParam θ p₂.1 p₂.2 := by
      intro p₁ hp₁ p₂ hp₂
      simp only [L_pairs, R_pairs, correct, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases Finset.mem_image.mp hp₁.2 with ⟨i, hi, hi_eq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hc2_W : p₂.1 * p₂.2 ∈ W := by
        simp only [W, winOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂.1⟩, rfl⟩⟩
      let j : Fin W.card := eC.symm ⟨p₂.1 * p₂.2, hc2_W⟩
      have hj_eq : (cSeq j).1 = p₂.1 * p₂.2 := by
        have := eC.apply_symm_apply ⟨p₂.1 * p₂.2, hc2_W⟩
        exact congrArg Subtype.val this
      have hj_ge : k ≤ j.val := by
        by_contra hlt; push Not at hlt
        have hmemL : p₂.1 * p₂.2 ∈ L :=
          Finset.mem_image.mpr ⟨j, by simp [hlt], hj_eq⟩
        simp only [R, Finset.mem_sdiff] at hp₂
        exact hp₂.2.2 hmemL
      have hij : i < j := by exact Fin.lt_def.mpr (lt_of_lt_of_le hi hj_ge)
      have h12 : (cSeq i).1 ≠ (cSeq j).1 := fun h => ne_of_lt hij (eC.injective (Subtype.ext h))
      have hrep := hstrict_rep i j hij
      have hw1 := hwit_mem (cSeq i).1 (cSeq i).2
      have hw2 := hwit_mem (cSeq j).1 (cSeq j).2
      simp only [winOf, correct, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact width2_relu_ray_intervals_disjoint hnt θ (cSeq i).1 (cSeq j).1 h12
        _ _ _ _ p₁.1 p₁.2 p₂.1 p₂.2
        ⟨hw1.2, hw1.1⟩ ⟨hw2.2, hw2.1⟩ ⟨hi_eq.symm, hp₁.1⟩ ⟨hj_eq.symm, hp₂.1⟩ hrep
    -- Pick τ = (max_{L_pairs} rayParam + min_{R_pairs} rayParam) / 2 ∈ (0, 1)
    let tL := (L_pairs.image (fun p => rayParam θ p.1 p.2)).max' (hL_ne.image _)
    let tR := (R_pairs.image (fun p => rayParam θ p.1 p.2)).min' (hR_ne.image _)
    have htL_mem : ∃ p₁ ∈ L_pairs, rayParam θ p₁.1 p₁.2 = tL := by
      have := Finset.max'_mem (L_pairs.image (fun p => rayParam θ p.1 p.2)) (hL_ne.image _)
      exact Finset.mem_image.mp this
    have htR_mem : ∃ p₂ ∈ R_pairs, rayParam θ p₂.1 p₂.2 = tR := by
      have := Finset.min'_mem (R_pairs.image (fun p => rayParam θ p.1 p.2)) (hR_ne.image _)
      exact Finset.mem_image.mp this
    rcases htL_mem with ⟨pL, hpL, hpL_eq⟩
    rcases htR_mem with ⟨pR, hpR, hpR_eq⟩
    have htL_lt_tR : tL < tR := by rw [← hpL_eq, ← hpR_eq]; exact hsep_all pL hpL pR hpR
    have htL_nn : 0 ≤ tL := by
      rw [← hpL_eq]
      exact (rayParam_bounds hnt θ pL.1 pL.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).1).2).1
    have htR_le1 : tR ≤ 1 := by
      rw [← hpR_eq]
      exact (rayParam_bounds hnt θ pR.1 pR.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hpR).1).2).2
    let τ := (tL + tR) / 2
    have hτ0 : 0 < τ := by dsimp only [τ]; linarith
    have hτ1 : τ < 1 := by dsimp only [τ]; linarith
    let A : G → ℝ := fun x => (1 - τ) * θ.u 1 x - τ * θ.u 0 x
    let B : G → ℝ := fun y => (1 - τ) * θ.v 1 y - τ * θ.v 0 y
    let mis := (Finset.univ : Finset (G × G)).filter (fun p =>
      (p.1 * p.2 ∈ R ∧ A p.1 + B p.2 ≤ 0) ∨ (p.1 * p.2 ∉ R ∧ 0 < A p.1 + B p.2))
    -- Every correct pair is disjoint from mis
    have hdisj : Disjoint correct mis := by
      rw [Finset.disjoint_left]; intro p hp hmis
      simp only [mis, Finset.mem_filter, Finset.mem_univ, true_and] at hmis
      have hcp : isCorrect actRelu θ p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hcut := rayParam_cut_to_additive hnt θ τ hτ0 hτ1 p.1 p.2 hcp
      rcases hmis with ⟨hR_in, hle⟩ | ⟨hR_out, hgt⟩
      · have hpR' : p ∈ R_pairs := Finset.mem_filter.mpr ⟨hp, hR_in⟩
        have hge : tR ≤ rayParam θ p.1 p.2 :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p, hpR', rfl⟩)
        have hpos : 0 < A p.1 + B p.2 := hcut.2 (by dsimp only [τ]; linarith)
        linarith
      · have hL_in : p.1 * p.2 ∈ L := by
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hR_out
          exact hR_out
        have hpL' : p ∈ L_pairs := Finset.mem_filter.mpr ⟨hp, hL_in⟩
        have hle' : rayParam θ p.1 p.2 ≤ tL :=
          Finset.le_max' (L_pairs.image (fun q => rayParam θ q.1 q.2)) _
            (Finset.mem_image.mpr ⟨p, hpL', rfl⟩)
        have hneg : A p.1 + B p.2 < 0 := hcut.1 (by dsimp only [τ]; linarith)
        linarith
    have hferr := ferrers_mismatch_lower_bound A B R
    dsimp only at hferr
    have hk_eq : n - R.card = k := by
      have hk_le : k ≤ n := Nat.div_le_self n 2
      omega
    change (n - R.card) * R.card ≤ mis.card at hferr
    rw [hk_eq, hR_card] at hferr
    have htot : correct.card + mis.card ≤ n * n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (correct ∪ mis).card ≤ (Finset.univ : Finset (G × G)).card := Finset.card_le_univ _
        _ = n * n := by simp [n]
    omega

open Classical in
/-- Corollary 2c: On `C₅` (`n = 5`), NO width-2 ReLU network can classify more than
    `19` of the `25` entries (`76%`). -/
theorem width2_relu_c5_ceiling (θ : Params (Multiplicative (ZMod 5)) 2) :
    ((Finset.univ : Finset (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))).filter
      (fun p => isCorrect actRelu θ p.1 p.2)).card ≤ 19 := by
  have h := width2_relu_accuracy_ceiling (G := Multiplicative (ZMod 5)) (by decide) θ
  dsimp only at h
  have hcard : Fintype.card (Multiplicative (ZMod 5)) = 5 := by decide
  rw [hcard] at h
  exact h

open Classical in
/-- Corollary 2d: On `S₃` (`n = 6`), NO width-2 ReLU network can classify more than
    `27` of the `36` entries (`75%`). -/
theorem width2_relu_s3_ceiling (θ : Params (Equiv.Perm (Fin 3)) 2) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))).filter
      (fun p => isCorrect actRelu θ p.1 p.2)).card ≤ 27 := by
  have h := width2_relu_accuracy_ceiling (G := Equiv.Perm (Fin 3)) (by decide) θ
  dsimp only at h
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [hcard] at h
  exact h

open Classical in
/-- Corollary 2e: For EVERY finite group `G` with `|G| ≥ 2`, `100%` accuracy is impossible
    for ANY width-2 ReLU network. -/
theorem width2_relu_no_perfect_classifier {G : Type*} [Fintype G] [Group G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) (θ : Params G 2) :
    ¬ (∀ a b : G, isCorrect actRelu θ a b) := by
  intro hall
  have h := width2_relu_accuracy_ceiling hG θ
  dsimp only at h
  have hfull : ((Finset.univ : Finset (G × G)).filter (fun p => isCorrect actRelu θ p.1 p.2)).card =
      Fintype.card G * Fintype.card G := by
    have : (Finset.univ : Finset (G × G)).filter (fun p => isCorrect actRelu θ p.1 p.2) = Finset.univ := by
      ext p; simp [hall p.1 p.2]
    rw [this]; simp
  rw [hfull] at h
  have hpos : 0 < (Fintype.card G / 2) * (Fintype.card G - Fintype.card G / 2) :=
    Nat.mul_pos (by omega) (by omega)
  have hle : (Fintype.card G / 2) * (Fintype.card G - Fintype.card G / 2) ≤
      Fintype.card G * Fintype.card G :=
    Nat.mul_le_mul (Nat.div_le_self _ 2) (Nat.sub_le _ _)
  omega

/-! ## 4. Theorem 3: Exact `S₃` & `C₅` Representation Theory, Observables, and Bounds -/

/-- Exact sign and standard characters on `S₃ = Equiv.Perm (Fin 3)`. -/
def chiSgn (g : Equiv.Perm (Fin 3)) : ℝ := (Equiv.Perm.sign g : ℤ)

def chiStd (g : Equiv.Perm (Fin 3)) : ℝ :=
  ((Finset.univ.filter (fun x : Fin 3 => g x = x)).card : ℝ) - 1

/-- Character functions `ψ_ρ(a, b, c) = χ_ρ(a b c⁻¹)` on `S₃³`. -/
def psiSgn (a b c : Equiv.Perm (Fin 3)) : ℝ := chiSgn (a * b * c⁻¹)
def psiStd (a b c : Equiv.Perm (Fin 3)) : ℝ := chiStd (a * b * c⁻¹)

/-- Exact character orthogonality in `L²(S₃³)`:
    `⟨ψ_sgn, ψ_sgn⟩ = 216`, `⟨ψ_std, ψ_std⟩ = 216`, `⟨ψ_sgn, ψ_std⟩ = 0`,
    and both characters have zero sum over `S₃`. -/
theorem s3_char_orthogonality :
    (∑ g : Equiv.Perm (Fin 3), chiSgn g = 0) ∧
    (∑ g : Equiv.Perm (Fin 3), chiStd g = 0) ∧
    (∑ g : Equiv.Perm (Fin 3), chiSgn g * chiSgn g = 6) ∧
    (∑ g : Equiv.Perm (Fin 3), chiStd g * chiStd g = 6) ∧
    (∑ g : Equiv.Perm (Fin 3), chiSgn g * chiStd g = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [chiSgn, chiStd]
    norm_cast

theorem s3_psi_orthogonality :
    (∑ a : Equiv.Perm (Fin 3), ∑ b : Equiv.Perm (Fin 3), ∑ c : Equiv.Perm (Fin 3),
      psiSgn a b c * psiSgn a b c = 216) ∧
    (∑ a : Equiv.Perm (Fin 3), ∑ b : Equiv.Perm (Fin 3), ∑ c : Equiv.Perm (Fin 3),
      psiStd a b c * psiStd a b c = 216) ∧
    (∑ a : Equiv.Perm (Fin 3), ∑ b : Equiv.Perm (Fin 3), ∑ c : Equiv.Perm (Fin 3),
      psiSgn a b c * psiStd a b c = 0) := by
  have hred : ∀ f : Equiv.Perm (Fin 3) → ℝ,
      ∑ a : Equiv.Perm (Fin 3), ∑ b : Equiv.Perm (Fin 3), ∑ c : Equiv.Perm (Fin 3),
        f (a * b * c⁻¹) = 36 * ∑ g : Equiv.Perm (Fin 3), f g := by
    intro f
    have hinner : ∀ a b : Equiv.Perm (Fin 3),
        ∑ c : Equiv.Perm (Fin 3), f (a * b * c⁻¹) = ∑ g : Equiv.Perm (Fin 3), f g := by
      intro a b
      let e : Equiv.Perm (Fin 3) ≃ Equiv.Perm (Fin 3) :=
        (Equiv.inv _).trans (Equiv.mulLeft (a * b))
      exact Equiv.sum_comp e f
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by norm_cast
    rw [hcard]; ring
  rcases s3_char_orthogonality with ⟨_, _, h1, h2, h12⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := hred (fun g => chiSgn g * chiSgn g)
    change ∑ a, ∑ b, ∑ c, chiSgn (a * b * c⁻¹) * chiSgn (a * b * c⁻¹) = 216
    rw [h, h1]; norm_num
  · have h := hred (fun g => chiStd g * chiStd g)
    change ∑ a, ∑ b, ∑ c, chiStd (a * b * c⁻¹) * chiStd (a * b * c⁻¹) = 216
    rw [h, h2]; norm_num
  · have h := hred (fun g => chiSgn g * chiStd g)
    change ∑ a, ∑ b, ∑ c, chiSgn (a * b * c⁻¹) * chiStd (a * b * c⁻¹) = 0
    rw [h, h12]; norm_num

/-- Exact isotypic projectors on `ℝ^{S₃}`: `P_triv`, `P_sgn`, `P_std`. -/
def projTrivS3 (x : Equiv.Perm (Fin 3) → ℝ) (_g : Equiv.Perm (Fin 3)) : ℝ :=
  (1 / 6) * ∑ h : Equiv.Perm (Fin 3), x h

def projSgnS3 (x : Equiv.Perm (Fin 3) → ℝ) (g : Equiv.Perm (Fin 3)) : ℝ :=
  (1 / 6) * chiSgn g * ∑ h : Equiv.Perm (Fin 3), chiSgn h * x h

def projStdS3 (x : Equiv.Perm (Fin 3) → ℝ) (g : Equiv.Perm (Fin 3)) : ℝ :=
  x g - projTrivS3 x g - projSgnS3 x g

theorem s3_projectors_complete (x : Equiv.Perm (Fin 3) → ℝ) (g : Equiv.Perm (Fin 3)) :
    projTrivS3 x g + projSgnS3 x g + projStdS3 x g = x g := by
  unfold projStdS3; ring

theorem s3_projectors_orthogonal_pythagoras (x : Equiv.Perm (Fin 3) → ℝ) :
    let xc := fun g => x g - projTrivS3 x g
    ∑ g : Equiv.Perm (Fin 3), (xc g) ^ 2 =
      ∑ g : Equiv.Perm (Fin 3), (projSgnS3 xc g) ^ 2 +
      ∑ g : Equiv.Perm (Fin 3), (projStdS3 xc g) ^ 2 := by
  intro xc
  rcases s3_char_orthogonality with ⟨_, _, hsq_sgn, _, _⟩
  have htriv_xc : ∀ g, projTrivS3 xc g = 0 := by
    intro g
    simp only [projTrivS3, xc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by norm_cast
    rw [hcard]; ring
  have hcross : ∑ g : Equiv.Perm (Fin 3), projSgnS3 xc g * projStdS3 xc g = 0 := by
    set S := ∑ h : Equiv.Perm (Fin 3), chiSgn h * xc h
    have hstd_eq : ∀ g, projStdS3 xc g = xc g - (1 / 6) * chiSgn g * S := by
      intro g; unfold projStdS3 projSgnS3; rw [htriv_xc g]; ring
    simp_rw [hstd_eq]
    unfold projSgnS3
    have hcalc : ∑ g : Equiv.Perm (Fin 3), ((1 / 6) * chiSgn g * S) * (xc g - (1 / 6) * chiSgn g * S) =
        (1 / 6) * S * (∑ g, chiSgn g * xc g) - (1 / 36) * S ^ 2 * (∑ g, chiSgn g * chiSgn g) := by
      calc ∑ g : Equiv.Perm (Fin 3), ((1 / 6) * chiSgn g * S) * (xc g - (1 / 6) * chiSgn g * S)
          = ∑ g : Equiv.Perm (Fin 3),
              ((1 / 6) * S * (chiSgn g * xc g) - (1 / 36) * S ^ 2 * (chiSgn g * chiSgn g)) :=
            Finset.sum_congr rfl fun g _ => by ring
        _ = (∑ g : Equiv.Perm (Fin 3), (1 / 6) * S * (chiSgn g * xc g)) -
            (∑ g : Equiv.Perm (Fin 3), (1 / 36) * S ^ 2 * (chiSgn g * chiSgn g)) :=
            Finset.sum_sub_distrib _ _
        _ = (1 / 6) * S * (∑ g, chiSgn g * xc g) - (1 / 36) * S ^ 2 * (∑ g, chiSgn g * chiSgn g) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hcalc, hsq_sgn]; ring
  have hsq : ∀ g, (xc g) ^ 2 = (projSgnS3 xc g) ^ 2 + (projStdS3 xc g) ^ 2 +
      2 * (projSgnS3 xc g * projStdS3 xc g) := by
    intro g
    have hde : xc g = projSgnS3 xc g + projStdS3 xc g := by
      have := s3_projectors_complete xc g; rw [htriv_xc g, zero_add] at this; exact this.symm
    rw [hde]; ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]
  ring

/-- **Theorem 3b (General Shift-Invariance of Character Correlations):**
    For any finite group `G`, any function `χ : G → ℝ` with zero sum `∑ g, χ g = 0`,
    and any per-input shift `s : G → G → ℝ`, adding `s a b` to the logits leaves the
    inner product with `ψ_χ(a, b, c) = χ(a * b * c⁻¹)` identically unchanged. -/
theorem char_corr_shift_invariant {G : Type*} [Fintype G] [Group G]
    (χ : G → ℝ) (hχ : ∑ g : G, χ g = 0) (f : G → G → G → ℝ) (s : G → G → ℝ) :
    ∑ a : G, ∑ b : G, ∑ c : G, (f a b c + s a b) * χ (a * b * c⁻¹) =
      ∑ a : G, ∑ b : G, ∑ c : G, f a b c * χ (a * b * c⁻¹) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hzero : ∑ c : G, s a b * χ (a * b * c⁻¹) = 0 := by
    rw [← Finset.mul_sum]
    let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft (a * b))
    have hcomp : ∑ c : G, χ (a * b * c⁻¹) = ∑ g : G, χ g := Equiv.sum_comp e χ
    rw [hcomp, hχ, mul_zero]
  calc ∑ c : G, (f a b c + s a b) * χ (a * b * c⁻¹)
      = ∑ c : G, (f a b c * χ (a * b * c⁻¹) + s a b * χ (a * b * c⁻¹)) := by
        refine Finset.sum_congr rfl fun c _ => by ring
    _ = (∑ c : G, f a b c * χ (a * b * c⁻¹)) + ∑ c : G, s a b * χ (a * b * c⁻¹) :=
        Finset.sum_add_distrib
    _ = ∑ c : G, f a b c * χ (a * b * c⁻¹) := by rw [hzero, add_zero]

/-- **Theorem 3c (General Bessel Bound & Key-Set Cardinality Bound):**
    For any finite orthonormal family `e_1, ..., e_K` in `ℝ^N` and any vector `x ∈ ℝ^N`,
    `∑_k ⟨x, e_k⟩² ≤ ‖x‖²`. Consequently, for normalized squared correlations `b_j²` with
    `∑_j b_j² ≤ 1` and threshold `ε > 0`, `|K_ε| ≤ ε⁻²`. -/
theorem bessel_finite {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : κ → ι → ℝ)
    (horth : ∀ j k : κ, ∑ i : ι, e j i * e k i = if j = k then 1 else 0)
    (x : ι → ℝ) :
    ∑ k : κ, (∑ i : ι, x i * e k i) ^ 2 ≤ ∑ i : ι, (x i) ^ 2 := by
  set c : κ → ℝ := fun k => ∑ i : ι, x i * e k i
  have hnn : 0 ≤ ∑ i : ι, (x i - ∑ k : κ, c k * e k i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hexp : ∑ i : ι, (x i - ∑ k : κ, c k * e k i) ^ 2 =
      (∑ i : ι, (x i) ^ 2) - 2 * (∑ k : κ, (c k) ^ 2) +
        ∑ j : κ, ∑ k : κ, c j * c k * (∑ i : ι, e j i * e k i) := by
    have h1 : ∀ i : ι, (x i - ∑ k : κ, c k * e k i) ^ 2 =
        (x i) ^ 2 - 2 * (∑ k : κ, c k * (x i * e k i)) +
          ∑ j : κ, ∑ k : κ, c j * c k * (e j i * e k i) := by
      intro i
      have hsq : (∑ k : κ, c k * e k i) ^ 2 =
          ∑ j : κ, ∑ k : κ, c j * c k * (e j i * e k i) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcross : x i * ∑ k : κ, c k * e k i = ∑ k : κ, c k * (x i * e k i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith [sq_sub_sq (x i) (∑ k : κ, c k * e k i), hsq, hcross]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc2 : ∑ i : ι, ∑ k : κ, c k * (x i * e k i) = ∑ k : κ, (c k) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, sq]
    have hjk : ∑ i : ι, ∑ j : κ, ∑ k : κ, c j * c k * (e j i * e k i) =
        ∑ j : κ, ∑ k : κ, c j * c k * (∑ i : ι, e j i * e k i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
    rw [hc2, hjk]
  have hdiag : ∑ j : κ, ∑ k : κ, c j * c k * (∑ i : ι, e j i * e k i) = ∑ k : κ, (c k) ^ 2 := by
    simp_rw [horth]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [sq]
  rw [hdiag] at hexp
  linarith

theorem key_set_card_le_inv_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : κ → ℝ) (hbessel : ∑ k : κ, (b k) ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter (fun k : κ => ε ≤ b k)).card : ℝ) ≤ 1 / ε ^ 2 := by
  let K := Finset.univ.filter (fun k : κ => ε ≤ b k)
  have h1 : (K.card : ℝ) * ε ^ 2 ≤ ∑ k ∈ K, (b k) ^ 2 := by
    calc (K.card : ℝ) * ε ^ 2 = ∑ _k ∈ K, ε ^ 2 := by simp
      _ ≤ ∑ k ∈ K, (b k) ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hke : ε ≤ b k := (Finset.mem_filter.mp hk).2
        nlinarith
  have h2 : ∑ k ∈ K, (b k) ^ 2 ≤ ∑ k : κ, (b k) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun k => sq_nonneg (b k))
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [le_div_iff₀ hε2]
  linarith

/-- **Theorem 3d (Mutual Exclusivity of Neuron Purity for `δ < 1/2`):**
    If orthogonal isotypic energies `E₁, E₂ ≥ 0` satisfy `E₁ + E₂ ≤ E` with `E > 0`
    and `δ < 1/2`, a neuron cannot simultaneously have `E₁ ≥ (1 - δ) E` and `E₂ ≥ (1 - δ) E`.
    Hence the sum of pure-neuron multiplicities across all nontrivial classes is at most `1`. -/
theorem purity_mutually_exclusive {E E₁ E₂ δ : ℝ} (hE : 0 < E) (hδ : δ < 1 / 2)
    (hsum : E₁ + E₂ ≤ E) (h1 : (1 - δ) * E ≤ E₁) (h2 : (1 - δ) * E ≤ E₂) : False := by
  nlinarith

/-- Exact doubling automorphism `α₂(x) = 2x` on `C₅ = Multiplicative (ZMod 5)`. -/
def c5Aut2 : Multiplicative (ZMod 5) ≃* Multiplicative (ZMod 5) where
  toFun x := Multiplicative.ofAdd (2 * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (3 * Multiplicative.toAdd x)
  left_inv x := by
    change Multiplicative.ofAdd (3 * (2 * Multiplicative.toAdd x)) = x
    have h : (3 : ZMod 5) * (2 * Multiplicative.toAdd x) = Multiplicative.toAdd x := by
      ring_nf; decide +revert
    rw [h]; rfl
  right_inv x := by
    change Multiplicative.ofAdd (2 * (3 * Multiplicative.toAdd x)) = x
    have h : (2 : ZMod 5) * (3 * Multiplicative.toAdd x) = Multiplicative.toAdd x := by
      ring_nf; decide +revert
    rw [h]; rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (2 * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (2 * Multiplicative.toAdd x + 2 * Multiplicative.toAdd y)
    rw [mul_add]

/-! ## 5. Theorem 4: Dynamical & Spectral Theorems Explaining the Pilot -/

/-- **Theorem 4a (Strict Positivity of Cross-Entropy for Every `|G| ≥ 2`):**
    `L_0(θ) > 0` for EVERY parameter `θ`, so `0` is never attained at finite norm. -/
theorem ceLoss_pos {G : Type*} [Fintype G] [Group G] {m : ℕ}
    (hG : 2 ≤ Fintype.card G) (σ : ℝ → ℝ) (θ : Params G m) :
    0 < ceLoss σ θ := by
  classical
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  unfold ceLoss
  apply mul_pos
  · apply div_pos one_pos
    have : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card G)
    positivity
  · apply Finset.sum_pos _ Finset.univ_nonempty
    intro a _
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro b _
    rcases exists_ne (a * b) with ⟨c', hc'⟩
    have hsum_gt : Real.exp (logits σ θ a b (a * b)) <
        ∑ c : G, Real.exp (logits σ θ a b c) := by
      have hsub : ({a * b, c'} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
      have h2 : ∑ c ∈ ({a * b, c'} : Finset G), Real.exp (logits σ θ a b c) ≤
          ∑ c : G, Real.exp (logits σ θ a b c) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
      rw [Finset.sum_pair hc'.symm] at h2
      linarith [Real.exp_pos (logits σ θ a b c')]
    have hlog := Real.log_lt_log (Real.exp_pos _) hsum_gt
    rw [Real.log_exp] at hlog
    linarith

/-- **Theorem 4b (Radial Descent at Every Strict Classifier for `σ = x²`, `λ = 0`):**
    For quadratic activation with `λ = 0`, at EVERY strict classifier `θ`, the Euler
    inner product `⟨θ, ∇ L_0(θ)⟩` is strictly negative (in particular `∇ L_0(θ) ≠ 0`,
    so `L_0` has NO stationary point on the set of strict classifiers). -/
theorem quad_radial_deriv_neg {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (hG : 2 ≤ Fintype.card G) (θ : Params G m)
    (hclass : ∀ a b : G, isCorrect actQuad θ a b) :
    let g := lossGrad actQuad dActQuad 0 θ
    ∑ i : Fin m, (∑ a : G, θ.u i a * g.u i a + ∑ b : G, θ.v i b * g.v i b +
      ∑ c : G, θ.w i c * g.w i c) < 0 := by
  intro g
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- Step 1: Euler identity gives ⟨θ, ∇ L_0(θ)⟩ = 3 * ∑_{a,b,c} res(a,b,c) * logits(a,b,c)
  have heuler :
      ∑ i : Fin m, (∑ a : G, θ.u i a * g.u i a + ∑ b : G, θ.v i b * g.v i b +
        ∑ c : G, θ.w i c * g.w i c) =
      3 * ∑ a : G, ∑ b : G, ∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b c := by
    have hneuron : ∀ i : Fin m,
        ∑ a : G, θ.u i a * g.u i a + ∑ b : G, θ.v i b * g.v i b + ∑ c : G, θ.w i c * g.w i c =
        3 * ∑ a : G, ∑ b : G, ∑ c : G,
          softmaxResidual actQuad θ a b c * (actQuad (θ.u i a + θ.v i b) * θ.w i c) := by
      intro i
      have hu : ∑ a : G, θ.u i a * g.u i a =
          ∑ a : G, ∑ b : G, ∑ c : G,
            softmaxResidual actQuad θ a b c * θ.w i c * (dActQuad (θ.u i a + θ.v i b) * θ.u i a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g, lossGrad, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hv : ∑ b : G, θ.v i b * g.v i b =
          ∑ a : G, ∑ b : G, ∑ c : G,
            softmaxResidual actQuad θ a b c * θ.w i c * (dActQuad (θ.u i a + θ.v i b) * θ.v i b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [g, lossGrad, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hw : ∑ c : G, θ.w i c * g.w i c =
          ∑ a : G, ∑ b : G, ∑ c : G,
            softmaxResidual actQuad θ a b c * (actQuad (θ.u i a + θ.v i b) * θ.w i c) := by
        have hswap : ∑ c : G, θ.w i c * g.w i c =
            ∑ c : G, ∑ a : G, ∑ b : G,
              softmaxResidual actQuad θ a b c * (actQuad (θ.u i a + θ.v i b) * θ.w i c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [g, lossGrad, mul_zero, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hu, hv, hw]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hd := dActQuad_mul_self (θ.u i a + θ.v i b)
      unfold dActQuad actQuad at hd ⊢
      ring
    simp_rw [hneuron, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold logits
    rw [Finset.mul_sum]
  rw [heuler]
  -- Step 2: At every (a, b), ∑_c res(a,b,c) * logits(a,b,c) < 0 because a*b is the strict max
  suffices hneg : ∑ a : G, ∑ b : G, ∑ c : G,
      softmaxResidual actQuad θ a b c * logits actQuad θ a b c < 0 by linarith
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro a _
  apply Finset.sum_neg _ Finset.univ_nonempty
  intro b _
  have hsum0 := softmaxResidual_sum_zero actQuad θ a b
  have hshift : ∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b c =
      ∑ c : G, softmaxResidual actQuad θ a b c *
        (logits actQuad θ a b c - logits actQuad θ a b (a * b)) := by
    have : ∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b (a * b) = 0 := by
      rw [← Finset.sum_mul, hsum0, zero_mul]
    calc ∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b c
        = (∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b c) -
          ∑ c : G, softmaxResidual actQuad θ a b c * logits actQuad θ a b (a * b) := by
          rw [this, sub_zero]
      _ = ∑ c : G, softmaxResidual actQuad θ a b c *
            (logits actQuad θ a b c - logits actQuad θ a b (a * b)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
  rw [hshift]
  rcases exists_ne (a * b) with ⟨c', hc'⟩
  have hterm_le : ∀ c : G, softmaxResidual actQuad θ a b c *
      (logits actQuad θ a b c - logits actQuad θ a b (a * b)) ≤ 0 := by
    intro c
    by_cases hceq : c = a * b
    · subst hceq; simp
    · have hres_pos : 0 < softmaxResidual actQuad θ a b c := by
        unfold softmaxResidual
        simp only [if_neg hceq, sub_zero]
        apply div_pos
        · exact div_pos (Real.exp_pos _)
            (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
        · have : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card G)
          positivity
      have hdiff_neg : logits actQuad θ a b c - logits actQuad θ a b (a * b) < 0 := by
        linarith [hclass a b c hceq]
      exact le_of_lt (mul_neg_of_pos_of_neg hres_pos hdiff_neg)
  have hterm_lt : softmaxResidual actQuad θ a b c' *
      (logits actQuad θ a b c' - logits actQuad θ a b (a * b)) < 0 := by
    have hres_pos : 0 < softmaxResidual actQuad θ a b c' := by
      unfold softmaxResidual
      simp only [if_neg hc', sub_zero]
      apply div_pos
      · exact div_pos (Real.exp_pos _)
          (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
      · have : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card G)
        positivity
    exact mul_neg_of_pos_of_neg hres_pos (by linarith [hclass a b c' hc'])
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c => softmaxResidual actQuad θ a b c * (logits actQuad θ a b c - logits actQuad θ a b (a * b)))
    (Finset.mem_univ c')
  have hrest : ∑ c ∈ Finset.univ.erase c',
      softmaxResidual actQuad θ a b c * (logits actQuad θ a b c - logits actQuad θ a b (a * b)) ≤ 0 :=
    Finset.sum_nonpos (fun c _ => hterm_le c)
  linarith

/-- **Theorem 4c (Exact Weight-Decay Stationary-Point Laws for `λ > 0`):**
    At EVERY stationary point `∇ L_λ(θ) = 0` with `λ > 0`, for EVERY neuron `i`:
    1. Output centering: `∑_c w_i(c) = 0`;
    2. Input-shift balance: `∑_a u_i(a) = ∑_b v_i(b)`;
    3. Exact norm balance: `‖u_i‖² + ‖v_i‖² = 2 ‖w_i‖²` (quadratic) and
       `‖u_i‖² + ‖v_i‖² = ‖w_i‖²` (ReLU, valid everywhere under `ReLU'(0) = 0`). -/
theorem stationary_w_sum_zero {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (θ : Params G m)
    (hstat : ∀ i c, (lossGrad σ dσ lam θ).w i c = 0) (i : Fin m) :
    ∑ c : G, θ.w i c = 0 := by
  have hsum : ∑ c : G, (lossGrad σ dσ lam θ).w i c = 0 :=
    Finset.sum_eq_zero (fun c _ => hstat i c)
  simp only [lossGrad, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hce : ∑ c : G, ∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.mul_sum, softmaxResidual_sum_zero, mul_zero]
  rw [hce, zero_add] at hsum
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  exact (mul_eq_zero.mp hsum).resolve_left h2lam

theorem stationary_uv_sum_eq {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (θ : Params G m)
    (hu : ∀ i a, (lossGrad σ dσ lam θ).u i a = 0)
    (hv : ∀ i b, (lossGrad σ dσ lam θ).v i b = 0) (i : Fin m) :
    ∑ a : G, θ.u i a = ∑ b : G, θ.v i b := by
  have hsu : ∑ a : G, (lossGrad σ dσ lam θ).u i a = 0 := Finset.sum_eq_zero (fun a _ => hu i a)
  have hsv : ∑ b : G, (lossGrad σ dσ lam θ).v i b = 0 := Finset.sum_eq_zero (fun b _ => hv i b)
  simp only [lossGrad, Finset.sum_add_distrib, ← Finset.mul_sum] at hsu hsv
  rw [Finset.sum_comm] at hsv
  have hdiff : 2 * lam * (∑ a : G, θ.u i a - ∑ b : G, θ.v i b) = 0 := by linarith
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  linarith [(mul_eq_zero.mp hdiff).resolve_left h2lam]

theorem stationary_norm_balance {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    (σ dσ : ℝ → ℝ) (k : ℝ) (hdeg : ∀ x : ℝ, dσ x * x = k * σ x)
    {lam : ℝ} (hlam : lam ≠ 0) (θ : Params G m)
    (hstat : lossGrad σ dσ lam θ = ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩) (i : Fin m) :
    ∑ a : G, (θ.u i a) ^ 2 + ∑ b : G, (θ.v i b) ^ 2 = k * ∑ c : G, (θ.w i c) ^ 2 := by
  have hu0 : ∀ a, (lossGrad σ dσ lam θ).u i a = 0 := fun a => by
    have := congrFun (congrFun (congrArg Params.u hstat) i) a; exact this
  have hv0 : ∀ b, (lossGrad σ dσ lam θ).v i b = 0 := fun b => by
    have := congrFun (congrFun (congrArg Params.v hstat) i) b; exact this
  have hw0 : ∀ c, (lossGrad σ dσ lam θ).w i c = 0 := fun c => by
    have := congrFun (congrFun (congrArg Params.w hstat) i) c; exact this
  have hsu : ∑ a : G, θ.u i a * (lossGrad σ dσ lam θ).u i a = 0 :=
    Finset.sum_eq_zero (fun a _ => by rw [hu0 a, mul_zero])
  have hsv : ∑ b : G, θ.v i b * (lossGrad σ dσ lam θ).v i b = 0 :=
    Finset.sum_eq_zero (fun b _ => by rw [hv0 b, mul_zero])
  have hsw : ∑ c : G, θ.w i c * (lossGrad σ dσ lam θ).w i c = 0 :=
    Finset.sum_eq_zero (fun c _ => by rw [hw0 c, mul_zero])
  set J := ∑ a : G, ∑ b : G, ∑ c : G,
      softmaxResidual σ θ a b c * θ.w i c * σ (θ.u i a + θ.v i b)
  have hce_uv :
      (∑ a : G, θ.u i a * ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
      (∑ b : G, θ.v i b * ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) =
      k * J := by
    have h1 : ∑ a : G, θ.u i a * ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b) =
        ∑ a : G, ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * θ.u i a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have h2' : ∑ b : G, θ.v i b * ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b) =
        ∑ a : G, ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * θ.v i b) := by
      calc ∑ b : G, θ.v i b * ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)
          = ∑ b : G, ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * θ.v i b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ = _ := Finset.sum_comm
    rw [h1, h2', ← Finset.sum_add_distrib]
    dsimp only [J]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hadd : (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * θ.u i a) +
        (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * θ.v i b) =
        (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * (dσ (θ.u i a + θ.v i b) * (θ.u i a + θ.v i b)) := by ring
    rw [hadd, hdeg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hce_w :
      ∑ c : G, θ.w i c * ∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c = J := by
    calc ∑ c : G, θ.w i c * ∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c
        = ∑ c : G, ∑ a : G, ∑ b : G, softmaxResidual σ θ a b c * θ.w i c * σ (θ.u i a + θ.v i b) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : G, ∑ c : G, ∑ b : G, softmaxResidual σ θ a b c * θ.w i c * σ (θ.u i a + θ.v i b) :=
          Finset.sum_comm
      _ = J := by
          dsimp only [J]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hsu' : (∑ a : G, θ.u i a * ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
      2 * lam * ∑ a : G, (θ.u i a) ^ 2 = 0 := by
    have : ∑ a : G, θ.u i a * (lossGrad σ dσ lam θ).u i a =
        (∑ a : G, θ.u i a * ∑ b : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
        2 * lam * ∑ a : G, (θ.u i a) ^ 2 := by
      simp only [lossGrad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => by ring
    linarith
  have hsv' : (∑ b : G, θ.v i b * ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
      2 * lam * ∑ b : G, (θ.v i b) ^ 2 = 0 := by
    have : ∑ b : G, θ.v i b * (lossGrad σ dσ lam θ).v i b =
        (∑ b : G, θ.v i b * ∑ a : G, (∑ c : G, softmaxResidual σ θ a b c * θ.w i c) * dσ (θ.u i a + θ.v i b)) +
        2 * lam * ∑ b : G, (θ.v i b) ^ 2 := by
      simp only [lossGrad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  have hsw' : (∑ c : G, θ.w i c * ∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c) +
      2 * lam * ∑ c : G, (θ.w i c) ^ 2 = 0 := by
    have : ∑ c : G, θ.w i c * (lossGrad σ dσ lam θ).w i c =
        (∑ c : G, θ.w i c * ∑ a : G, ∑ b : G, σ (θ.u i a + θ.v i b) * softmaxResidual σ θ a b c) +
        2 * lam * ∑ c : G, (θ.w i c) ^ 2 := by
      simp only [lossGrad, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  have hdiff : 2 * lam * (∑ a : G, (θ.u i a) ^ 2 + ∑ b : G, (θ.v i b) ^ 2 - k * ∑ c : G, (θ.w i c) ^ 2) = 0 := by
    have hkJ : k * (J + 2 * lam * ∑ c : G, (θ.w i c) ^ 2) = 0 := by rw [← hce_w, hsw', mul_zero]
    linarith [hsu', hsv', hce_uv, hkJ]
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  linarith [(mul_eq_zero.mp hdiff).resolve_left h2lam]

theorem stationary_norm_balance_quad {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    {lam : ℝ} (hlam : lam ≠ 0) (θ : Params G m)
    (hstat : lossGrad actQuad dActQuad lam θ = ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩) (i : Fin m) :
    ∑ a : G, (θ.u i a) ^ 2 + ∑ b : G, (θ.v i b) ^ 2 = 2 * ∑ c : G, (θ.w i c) ^ 2 :=
  stationary_norm_balance actQuad dActQuad 2 dActQuad_mul_self hlam θ hstat i

theorem stationary_norm_balance_relu {G : Type*} [Fintype G] [Group G] [DecidableEq G] {m : ℕ}
    {lam : ℝ} (hlam : lam ≠ 0) (θ : Params G m)
    (hstat : lossGrad actRelu dActRelu lam θ = ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩) (i : Fin m) :
    ∑ a : G, (θ.u i a) ^ 2 + ∑ b : G, (θ.v i b) ^ 2 = ∑ c : G, (θ.w i c) ^ 2 := by
  simpa using stationary_norm_balance actRelu dActRelu 1 (by intro x; simpa using dActRelu_mul_self x) hlam θ hstat i

/-- **Theorem 4d (Everywhere-Active ReLU Neurons Have Zero Character Correlation):**
    For ANY finite group `G` and ANY nontrivial character `χ : G → ℝ` (`∑ g, χ g = 0`),
    a ReLU neuron that is nonnegative on all of `G × G` has ZERO inner product with
    `ψ_χ(a, b, c) = χ(a * b * c⁻¹)`. Thus every ReLU neuron carrying nontrivial character
    weight MUST cross the kink hyperplane `u(a) + v(b) = 0` on `G × G`. -/
theorem relu_everywhere_active_zero_char_corr {G : Type*} [Fintype G] [Group G]
    (χ : G → ℝ) (hχ : ∑ g : G, χ g = 0)
    (u v w : G → ℝ) (hact : ∀ a b : G, 0 ≤ u a + v b) :
    ∑ a : G, ∑ b : G, ∑ c : G, actRelu (u a + v b) * w c * χ (a * b * c⁻¹) = 0 := by
  have heq : ∀ a b c : G,
      actRelu (u a + v b) * w c * χ (a * b * c⁻¹) =
        u a * w c * χ (a * b * c⁻¹) + v b * w c * χ (a * b * c⁻¹) := by
    intro a b c
    rw [show actRelu (u a + v b) = u a + v b from max_eq_left (hact a b)]
    ring
  simp_rw [heq, Finset.sum_add_distrib]
  have h1 : ∑ a : G, ∑ b : G, ∑ c : G, u a * w c * χ (a * b * c⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum]
    let e : G ≃ G := (Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)
    have hcomp : ∑ b : G, χ (a * b * c⁻¹) = ∑ g : G, χ g := Equiv.sum_comp e χ
    rw [hcomp, hχ, mul_zero]
  have h2 : ∑ a : G, ∑ b : G, ∑ c : G, v b * w c * χ (a * b * c⁻¹) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← Finset.mul_sum]
    let e : G ≃ G := (Equiv.mulRight b).trans (Equiv.mulRight c⁻¹)
    have hcomp : ∑ a : G, χ (a * b * c⁻¹) = ∑ g : G, χ g := Equiv.sum_comp e χ
    rw [hcomp, hχ, mul_zero]
  rw [h1, h2, add_zero]

/-- **Theorem 4e (Exact Single-Neuron Pure Quadratic Character-Mass Ceiling `1/9`):**
    For a single pure frequency-`k` quadratic neuron with bias sum `s = u₀ + v₀` and
    Fourier amplitudes `A = ‖u_k‖, B = ‖v_k‖`, the exact character mass satisfies
    `b² = (25/4) A² B² / (25 (s² + (A²+B²)/2)² + 25 s² (A²+B²) + (25/8)(A⁴+B⁴) + 25 A² B²) ≤ 1/9`,
    with equality iff `s = 0` and `A² = B² > 0`. -/
theorem pure_single_neuron_char_mass_le_one_ninth (s A B : ℝ) :
    let num := (25 / 4 : ℝ) * A ^ 2 * B ^ 2
    let den := 25 * (s ^ 2 + (A ^ 2 + B ^ 2) / 2) ^ 2 + 25 * s ^ 2 * (A ^ 2 + B ^ 2) +
      (25 / 8 : ℝ) * (A ^ 4 + B ^ 4) + 25 * A ^ 2 * B ^ 2
    9 * num ≤ den := by
  intro num den
  have hdiff : den - 9 * num =
      25 * s ^ 4 + 50 * s ^ 2 * (A ^ 2 + B ^ 2) + (75 / 8 : ℝ) * (A ^ 2 - B ^ 2) ^ 2 := by
    dsimp only [num, den]; ring
  have hnn : 0 ≤ 25 * s ^ 4 + 50 * s ^ 2 * (A ^ 2 + B ^ 2) + (75 / 8 : ℝ) * (A ^ 2 - B ^ 2) ^ 2 := by
    positivity
  linarith

theorem pure_single_neuron_char_mass_attains_one_ninth (A : ℝ) :
    let s : ℝ := 0
    let num := (25 / 4 : ℝ) * A ^ 2 * A ^ 2
    let den := 25 * (s ^ 2 + (A ^ 2 + A ^ 2) / 2) ^ 2 + 25 * s ^ 2 * (A ^ 2 + A ^ 2) +
      (25 / 8 : ℝ) * (A ^ 4 + A ^ 4) + 25 * A ^ 2 * A ^ 2
    9 * num = den := by
  ring

/-- **Theorem 4f (Exact 1D Adam Kink-Chattering Obstruction):**
    For the piecewise-linear kink objective `f(x) = a * max(x, 0) + b * min(x, 0)` with
    `a > 0 > b` (so `x = 0` is the unique global minimum and Clarke stationary point),
    under the convention `ReLU'(0) = 0`, the subgradient selection `g(x) = if 0 < x then a else b`
    is bounded away from `0` everywhere (`|g(x)| ≥ min(a, -b) > 0`). Hence full-batch Adam
    with ANY fixed learning rate `lr > 0` admits NO fixed point `(x, f, s)` with `x' = x`,
    `f' = f`, `s' = s`. -/
theorem adam_1d_kink_no_fixed_point {a b lr β1 β2 eps : ℝ}
    (ha : 0 < a) (hb : b < 0) (hlr : 0 < lr)
    (hβ1 : 0 ≤ β1) (hβ1lt : β1 < 1) (hβ2 : 0 ≤ β2) (hβ2lt : β2 < 1) (heps : 0 < eps)
    {step : ℕ} (hstep : 1 ≤ step) (x f s : ℝ) :
    let g := if 0 < x then a else b
    let res := adamCoordUpdate lr β1 β2 eps step x f s g
    ¬ (res.1 = x ∧ res.2.1 = f ∧ res.2.2 = s) := by
  intro g res ⟨hx, hf, _⟩
  have hg_ne : g ≠ 0 := by
    dsimp only [g]; split_ifs
    · exact ne_of_gt ha
    · exact ne_of_lt hb
  have h1b1 : 0 < 1 - β1 := by linarith
  have h1b1p : 0 < 1 - β1 ^ step := by
    have : β1 ^ step < 1 := pow_lt_one₀ hβ1 hβ1lt (by omega)
    linarith
  have h1b2p : 0 < 1 - β2 ^ step := by
    have : β2 ^ step < 1 := pow_lt_one₀ hβ2 hβ2lt (by omega)
    linarith
  have hf_eq : f = g := by
    dsimp only [res, adamCoordUpdate] at hf
    have : (1 - β1) * (g - f) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (ne_of_gt h1b1)
    linarith
  dsimp only [res, adamCoordUpdate] at hx
  have hf'_eq : β1 * f + (1 - β1) * g = g := by rw [hf_eq]; ring
  rw [hf'_eq] at hx
  have hden_pos : 0 < Real.sqrt ((β2 * s + (1 - β2) * g ^ 2) / (1 - β2 ^ step)) + eps :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps
  have hnum_ne : lr * (g / (1 - β1 ^ step)) ≠ 0 :=
    mul_ne_zero (ne_of_gt hlr) (div_ne_zero hg_ne (ne_of_gt h1b1p))
  have hdiv_ne : lr * (g / (1 - β1 ^ step)) /
      (Real.sqrt ((β2 * s + (1 - β2) * g ^ 2) / (1 - β2 ^ step)) + eps) ≠ 0 :=
    div_ne_zero hnum_ne (ne_of_gt hden_pos)
  exact hdiv_ne (by linarith)

/-- **Theorem 4g (Diverging-Ray Relative-Step Lower Bound):**
    Along any trajectory with step norm `≥ c > 0` and parameter norm `≤ R₀ + C * t` (`R₀ ≥ 0, C > 0`),
    if the relative parameter change drops below `tol > 0`, then `t > (c / tol - R₀) / C`.
    In particular, for `c = C = lr = 10⁻³`, `R₀ = 0`, `tol = 10⁻⁷`, this forces `t > 10⁷`,
    exceeding the `2 · 10⁴` pilot horizon by a factor of `500`. -/
theorem adam_ray_rel_step_lower_bound {c R₀ C tol step_norm pnorm : ℝ} {t : ℝ}
    (hC : 0 < C) (htol : 0 < tol)
    (hstep : c ≤ step_norm) (hp_pos : 0 < pnorm) (hp_le : pnorm ≤ R₀ + C * t)
    (hrel : step_norm / pnorm < tol) :
    (c / tol - R₀) / C < t := by
  have h1 : c < tol * pnorm := by
    have := (div_lt_iff₀ hp_pos).mp hrel
    linarith
  have h2 : c / tol < pnorm := (div_lt_iff₀ htol).mpr (by linarith)
  have h3 : c / tol - R₀ < C * t := by linarith
  exact (div_lt_iff₀ hC).mpr (by linarith)

end MAIS_O61

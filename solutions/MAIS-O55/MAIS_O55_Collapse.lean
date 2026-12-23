/-
MAIS-O55 (Part 2): Softmax convexity, Euler exclusion of nonzero logit-silent
critical points (both quadratic and ReLU), and the global unique critical point
theorem for quadratic S_3 networks (λ > ((log 6)/9)^{1/3}, including λ ≥ 3/5).

Prepared by Seinari's AI-assisted research group (Talya and Sara).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators
noncomputable section

namespace MAIS_O55_Collapse

def mul6 : Fin 6 → Fin 6 → Fin 6
  | 0, b => b
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 5 | 2, 4 => 1 | 2, 5 => 3
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 1 | 3, 3 => 4 | 3, 4 => 0 | 3, 5 => 2
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 5 | 4, 3 => 0 | 4, 4 => 3 | 4, 5 => 1
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

def inv6 : Fin 6 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5

def χ_sgn : Fin 6 → ℝ
  | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -1

def χ_std : Fin 6 → ℝ
  | 0 => 2 | 1 => 0 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => 0

def ψ_sgn (a b c : Fin 6) : ℝ := χ_sgn (mul6 (mul6 a b) (inv6 c))
def ψ_std (a b c : Fin 6) : ℝ := χ_std (mul6 (mul6 a b) (inv6 c))

/-! ## 1. Convexity of log-sum-exp and softmax radial bounds -/

/-- Softmax probability vector for logits `z : Fin 6 → ℝ`. -/
def softmax (z : Fin 6 → ℝ) (c : Fin 6) : ℝ :=
  Real.exp (z c) / ∑ c' : Fin 6, Real.exp (z c')

lemma sum_exp_pos (z : Fin 6 → ℝ) : 0 < ∑ c' : Fin 6, Real.exp (z c') :=
  Finset.sum_pos (fun c _ => Real.exp_pos (z c)) ⟨0, Finset.mem_univ 0⟩

lemma softmax_pos (z : Fin 6 → ℝ) (c : Fin 6) : 0 < softmax z c :=
  div_pos (Real.exp_pos (z c)) (sum_exp_pos z)

lemma sum_softmax (z : Fin 6 → ℝ) : ∑ c : Fin 6, softmax z c = 1 := by
  unfold softmax
  rw [← Finset.sum_div]
  exact div_self (sum_exp_pos z).ne'

/-- Convexity of log-sum-exp (Gibbs / KL nonnegativity):
    for any `z : Fin 6 → ℝ` and any target `y : Fin 6`,
    `∑_c (1_{c=y} - softmax z c) * z c ≤ log 6`.
    Proof: `∑_c p_c (z_y - z_c) = ∑_c p_c log(p_y / p_c) = log p_y - ∑_c p_c log p_c ≤ 0 + log 6`
    Wait: even simpler! By `exp(x) ≥ 1 + x` applied to `x = -z c + log(∑ exp z) - log 6`?
    Actually: `∑_c p_c z_c - z_y + log(∑_c exp(z_c)) - z_y` — use `log(u) ≤ u - 1` directly!
    For `u_c = 1 / (6 * p_c)`: `∑_c p_c log(1/(6 p_c)) ≤ ∑_c p_c (1/(6 p_c) - 1) = 1 - 1 = 0`,
    and `log(1/(6 p_c)) = -log 6 - z_c + log(∑ exp z)`.
    Summing with `p_c` gives `-log 6 - ∑ p_c z_c + log(∑ exp z) ≤ 0`,
    while `z_y ≤ log(∑ exp z)` (since `exp(z_y) ≤ ∑ exp z`)!
    Therefore `z_y - ∑ p_c z_c ≤ log(∑ exp z) - ∑ p_c z_c ≤ log 6`!! -/
theorem softmax_radial_le_log6 (z : Fin 6 → ℝ) (y : Fin 6) :
    z y - ∑ c : Fin 6, softmax z c * z c ≤ Real.log 6 := by
  set S := ∑ c' : Fin 6, Real.exp (z c')
  have hS : 0 < S := sum_exp_pos z
  -- Step 1: z y ≤ log S (since exp (z y) ≤ S)
  have hzy : z y ≤ Real.log S := by
    rw [← Real.exp_le_exp, Real.exp_log hS]
    exact Finset.single_le_sum (fun c _ => (Real.exp_pos (z c)).le) (Finset.mem_univ y)
  -- Step 2: log S - ∑ p_c z_c ≤ log 6 via log(1/(6 p_c)) ≤ 1/(6 p_c) - 1
  have hkl : Real.log S - ∑ c : Fin 6, softmax z c * z c ≤ Real.log 6 := by
    have hterm : ∀ c : Fin 6, softmax z c * (Real.log S - z c - Real.log 6) ≤ 1 / 6 - softmax z c := by
      intro c
      have hp : 0 < softmax z c := softmax_pos z c
      have hu : 0 < 1 / (6 * softmax z c) := by positivity
      have hlog : Real.log (1 / (6 * softmax z c)) ≤ 1 / (6 * softmax z c) - 1 :=
        Real.log_le_sub_one_of_pos hu
      have hlog_eq : Real.log (1 / (6 * softmax z c)) = Real.log S - z c - Real.log 6 := by
        unfold softmax
        have he : 0 < Real.exp (z c) := Real.exp_pos (z c)
        have harg : 1 / (6 * (Real.exp (z c) / S)) = S / (6 * Real.exp (z c)) := by
          field_simp [hS.ne', he.ne']
        rw [harg, Real.log_div hS.ne' (by positivity), Real.log_mul (by norm_num) he.ne', Real.log_exp]
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hrhs : softmax z c * (1 / (6 * softmax z c) - 1) = 1 / 6 - softmax z c := by
        field_simp [hp.ne']
      linarith
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hterm c
    have hlhs : ∑ c : Fin 6, softmax z c * (Real.log S - z c - Real.log 6) =
        Real.log S - Real.log 6 - ∑ c : Fin 6, softmax z c * z c := by
      have : ∀ c, softmax z c * (Real.log S - z c - Real.log 6) =
          softmax z c * (Real.log S - Real.log 6) - softmax z c * z c := fun c => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmax, one_mul]
    have hrhs : ∑ c : Fin 6, (1 / 6 - softmax z c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sum_softmax]
      norm_num
    linarith
  linarith

/-- Lower bound for cross-entropy minus `log 6` via Jensen (`exp(t) ≥ 1 + t`):
    `log(∑_c exp(z_c)) - z_y ≥ log 6 - (z_y - (∑_c z_c)/6)`. -/
theorem ce_ge_log6_sub_centered (z : Fin 6 → ℝ) (y : Fin 6) :
    Real.log (∑ c : Fin 6, Real.exp (z c)) - z y ≥
      Real.log 6 - (z y - (∑ c : Fin 6, z c) / 6) := by
  set m := (∑ c : Fin 6, z c) / 6
  have hsum : ∑ c : Fin 6, Real.exp (z c - m) ≥ 6 := by
    have hpt : ∀ c : Fin 6, Real.exp (z c - m) ≥ 1 + (z c - m) := fun c => by
      linarith [Real.add_one_le_exp (z c - m)]
    calc ∑ c : Fin 6, Real.exp (z c - m)
        ≥ ∑ c : Fin 6, (1 + (z c - m)) := Finset.sum_le_sum fun c _ => hpt c
      _ = 6 := by simp only [Fin.sum_univ_six, m]; ring
  have hlog : Real.log 6 ≤ Real.log (∑ c : Fin 6, Real.exp (z c - m)) :=
    Real.log_le_log (by norm_num) hsum
  have hfac : ∑ c : Fin 6, Real.exp (z c - m) = Real.exp (-m) * ∑ c : Fin 6, Real.exp (z c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hfac, Real.log_mul (Real.exp_pos (-m)).ne' (sum_exp_pos z).ne', Real.log_exp] at hlog
  linarith

/-- `ℓ₂` norm bound on the softmax residual `r_c = 1_{c=y} - p_c`: `∑_c r_c² ≤ 2`. -/
lemma residual_norm_sq_le_two (z : Fin 6 → ℝ) (y : Fin 6) :
    ∑ c : Fin 6, ((if c = y then (1 : ℝ) else 0) - softmax z c) ^ 2 ≤ 2 := by
  have hp0 : ∀ c, 0 ≤ softmax z c := fun c => (softmax_pos z c).le
  have hp1 : ∀ c, softmax z c ≤ 1 := fun c => by
    have := Finset.single_le_sum (fun c' _ => hp0 c') (Finset.mem_univ c)
    rw [sum_softmax] at this; exact this
  have hsum_sq : ∑ c : Fin 6, (softmax z c) ^ 2 ≤ 1 := by
    calc ∑ c : Fin 6, (softmax z c) ^ 2
        ≤ ∑ c : Fin 6, softmax z c :=
          Finset.sum_le_sum fun c _ => by nlinarith [hp0 c, hp1 c]
      _ = 1 := sum_softmax z
  have hexp : ∑ c : Fin 6, ((if c = y then (1 : ℝ) else 0) - softmax z c) ^ 2 =
      1 - 2 * softmax z y + ∑ c : Fin 6, (softmax z c) ^ 2 := by
    have hpt : ∀ c : Fin 6, ((if c = y then (1 : ℝ) else 0) - softmax z c) ^ 2 =
        (if c = y then (1 : ℝ) else 0) - 2 * (if c = y then softmax z c else 0) + (softmax z c) ^ 2 := by
      intro c; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith [hp0 y]

/-! ## 2. Euler identities & Global Unique Critical Point Theorem for `σ(x) = x²` -/

/-- A width-`m` network parameter `θ = (u, v, w)`. -/
structure Net (m : ℕ) where
  u : Fin m → Fin 6 → ℝ
  v : Fin m → Fin 6 → ℝ
  w : Fin m → Fin 6 → ℝ

def netNormSq {m : ℕ} (θ : Net m) : ℝ :=
  ∑ i : Fin m, (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2 + ∑ c : Fin 6, θ.w i c ^ 2)

def quadLogits {m : ℕ} (θ : Net m) (a b c : Fin 6) : ℝ :=
  ∑ i : Fin m, (θ.u i a + θ.v i b) ^ 2 * θ.w i c

def reluLogits {m : ℕ} (θ : Net m) (a b c : Fin 6) : ℝ :=
  ∑ i : Fin m, max 0 (θ.u i a + θ.v i b) * θ.w i c

def centerL (f : Fin 6 → Fin 6 → Fin 6 → ℝ) (a b c : Fin 6) : ℝ :=
  f a b c - (∑ c' : Fin 6, f a b c') / 6

/-- Radial directional derivative `⟨θ, ∇L_λ(θ)⟩` for `σ(x) = x²` (by degree-3 homogeneity of `quadLogits`):
    `⟨θ, ∇L_λ(θ)⟩ = 2λ‖θ‖² + (3/36) ∑_{a,b,c} (softmax(f(a,b))(c) - 1_{c=ab}) * f̃(a,b,c)`. -/
def quadRadialDeriv {m : ℕ} (lam : ℝ) (θ : Net m) : ℝ :=
  2 * lam * netNormSq θ +
    (3 / 36 : ℝ) * ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      (softmax (quadLogits θ a b) c - (if c = mul6 a b then 1 else 0)) * centerL (quadLogits θ) a b c

/-- Radial directional derivative `⟨θ, v⟩` for EVERY Clarke subgradient `v ∈ ∂_C L_λ(θ)` with `σ = ReLU`
    (by degree-2 homogeneity of every Clarke branch):
    `⟨θ, v⟩ = 2λ‖θ‖² + (2/36) ∑_{a,b,c} (softmax(f(a,b))(c) - 1_{c=ab}) * f̃(a,b,c)`. -/
def reluRadialDeriv {m : ℕ} (lam : ℝ) (θ : Net m) : ℝ :=
  2 * lam * netNormSq θ +
    (2 / 36 : ℝ) * ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      (softmax (reluLogits θ a b) c - (if c = mul6 a b then 1 else 0)) * centerL (reluLogits θ) a b c

/-- **Euler exclusion (quadratic):** No nonzero critical point has vanishing centered logits. -/
theorem euler_silent_unique_zero_quad {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Net m)
    (hsilent : ∀ a b c, centerL (quadLogits θ) a b c = 0)
    (hcrit : quadRadialDeriv lam θ = 0) :
    netNormSq θ = 0 := by
  unfold quadRadialDeriv at hcrit
  simp only [hsilent, mul_zero, Finset.sum_const_zero, add_zero] at hcrit
  nlinarith

/-- **Euler exclusion (ReLU):** No nonzero Clarke critical point has vanishing centered logits. -/
theorem euler_silent_unique_zero_relu {m : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Net m)
    (hsilent : ∀ a b c, centerL (reluLogits θ) a b c = 0)
    (hcrit : reluRadialDeriv lam θ = 0) :
    netNormSq θ = 0 := by
  unfold reluRadialDeriv at hcrit
  simp only [hsilent, mul_zero, Finset.sum_const_zero, add_zero] at hcrit
  nlinarith

/-- Elementary cubic AM-GM inequality: for `A ≥ 0, B ≥ 0`, `A * √B ≤ (2 / (3√3)) * (A + B)^{3/2}`,
    equivalently `27 * A² * B ≤ 4 * (A + B)³`. -/
lemma amgm_cubic_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    27 * A ^ 2 * B ≤ 4 * (A + B) ^ 3 := by
  have h : 4 * (A + B) ^ 3 - 27 * A ^ 2 * B = (A - 2 * B) ^ 2 * (4 * A + B) := by ring
  nlinarith [sq_nonneg (A - 2 * B)]

/-- `ℓ₃ ≤ ℓ₂` for nonnegative numbers: `(∑ x_i^{3/2})² ≤ (∑ x_i)³` (for `x_i = R_i²`). -/
lemma sum_rpow_three_halves_le {m : ℕ} (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin m, x i * Real.sqrt (x i)) ^ 2 ≤ (∑ i : Fin m, x i) ^ 3 := by
  have hS : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg fun i _ => hx i
  have hpt : ∀ i : Fin m, x i * Real.sqrt (x i) ≤ x i * Real.sqrt (∑ j : Fin m, x j) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (hx i)
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i))
  have hsum : ∑ i : Fin m, x i * Real.sqrt (x i) ≤ (∑ i : Fin m, x i) * Real.sqrt (∑ j : Fin m, x j) := by
    calc ∑ i : Fin m, x i * Real.sqrt (x i)
        ≤ ∑ i : Fin m, x i * Real.sqrt (∑ j : Fin m, x j) := Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin m, x i) * Real.sqrt (∑ j : Fin m, x j) := (Finset.sum_mul _ _ _).symm
  have h0 : 0 ≤ ∑ i : Fin m, x i * Real.sqrt (x i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (Real.sqrt_nonneg _)
  have hsq : (∑ i : Fin m, x i * Real.sqrt (x i)) ^ 2 ≤
      ((∑ i : Fin m, x i) * Real.sqrt (∑ j : Fin m, x j)) ^ 2 := by nlinarith
  have hrhs : ((∑ i : Fin m, x i) * Real.sqrt (∑ j : Fin m, x j)) ^ 2 = (∑ i : Fin m, x i) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hS]; ring
  linarith

/-- **Global Unique Critical Point Theorem for `σ(x) = x²` on `S_3` (arbitrary width `m ≥ 1`):**
    For EVERY `λ > 0` with `9 * λ³ > log 6` (in particular, every `λ ≥ 3/5`),
    every critical point `θ` of `L_λ` satisfies `θ = 0` (`netNormSq θ = 0`). -/
theorem quad_global_unique_critical {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (hgt : Real.log 6 < 9 * lam ^ 3) (θ : Net m)
    (hcrit : quadRadialDeriv lam θ = 0) :
    netNormSq θ = 0 := by
  -- Step 1: Upper bound `2 * lam * netNormSq θ ≤ 3 * log 6` from `softmax_radial_le_log6`
  have hsum_ce : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
        centerL (quadLogits θ) a b c ≤ 36 * Real.log 6 := by
    have hrow : ∀ a b : Fin 6,
        ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
          centerL (quadLogits θ) a b c ≤ Real.log 6 := by
      intro a b
      have hconst : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_softmax, sub_self]
      have heq : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
            centerL (quadLogits θ) a b c =
          quadLogits θ a b (mul6 a b) - ∑ c : Fin 6, softmax (quadLogits θ a b) c * quadLogits θ a b c := by
        unfold centerL
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hconst, zero_mul, sub_zero]
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [heq]
      exact softmax_radial_le_log6 (quadLogits θ a b) (mul6 a b)
    calc ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
              centerL (quadLogits θ) a b c
        ≤ ∑ _a : Fin 6, ∑ _b : Fin 6, Real.log 6 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hrow a b
      _ = 36 * Real.log 6 := by simp; ring
  have hradial_eq : 2 * lam * netNormSq θ =
      (3 / 36 : ℝ) * ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
          centerL (quadLogits θ) a b c := by
    unfold quadRadialDeriv at hcrit
    have hneg : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        (softmax (quadLogits θ a b) c - (if c = mul6 a b then (1 : ℝ) else 0)) *
          centerL (quadLogits θ) a b c =
        -(∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
          ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
            centerL (quadLogits θ) a b c) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    linarith
  have hupper : 2 * lam * netNormSq θ ≤ 3 * Real.log 6 := by linarith
  -- Step 2: Upper bound the radial derivative by `(2√2 / (3√3)) * (netNormSq θ)^{3/2}`
  -- i.e. `(2 * lam * netNormSq θ)² ≤ (8 / 27) * (netNormSq θ)³`
  let R2 : Fin m → ℝ := fun i =>
    ∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2 + ∑ c : Fin 6, θ.w i c ^ 2
  have hR2_nonneg : ∀ i, 0 ≤ R2 i := fun i =>
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hR2_sum : ∑ i : Fin m, R2 i = netNormSq θ := rfl
  -- Bound each pair `(a,b)` by Cauchy-Schwarz on `c` and triangle inequality over `i`
  have hpair_bd : ∀ a b : Fin 6,
      ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
          centerL (quadLogits θ) a b c ≤
        Real.sqrt 2 * ∑ i : Fin m, (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
    intro a b
    -- Express centerL(quadLogits θ) a b c = ∑ i, (u_i(a)+v_i(b))^2 * (w_i(c) - mean(w_i))
    have hsplit : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
          centerL (quadLogits θ) a b c =
        ∑ i : Fin m, (θ.u i a + θ.v i b) ^ 2 *
          ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) * θ.w i c := by
      have hconst : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_softmax, sub_self]
      have h1 : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
            centerL (quadLogits θ) a b c =
          ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
            quadLogits θ a b c := by
        unfold centerL
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hconst, zero_mul, sub_zero]
      rw [h1]
      unfold quadLogits
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6))
      (fun c => (if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c)
      (fun c => θ.w i c)
    have hr2 := residual_norm_sq_le_two (quadLogits θ a b) (mul6 a b)
    have hw0 : 0 ≤ ∑ c : Fin 6, θ.w i c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs2 : (∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) * θ.w i c) ^ 2 ≤
        2 * ∑ c : Fin 6, θ.w i c ^ 2 := le_trans hcs (mul_le_mul_of_nonneg_right hr2 hw0)
    have hlin : ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) * θ.w i c ≤
        Real.sqrt 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hcs2)
    have hsq0 : 0 ≤ (θ.u i a + θ.v i b) ^ 2 := sq_nonneg _
    calc (θ.u i a + θ.v i b) ^ 2 *
            ∑ c : Fin 6, ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) * θ.w i c
        ≤ (θ.u i a + θ.v i b) ^ 2 * (Real.sqrt 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2)) :=
          mul_le_mul_of_nonneg_left hlin hsq0
      _ = Real.sqrt 2 * ((θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2)) := by ring
  -- Sum hpair_bd over a, b and swap sum with i
  have hsum_ab : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
      ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
        centerL (quadLogits θ) a b c ≤
      12 * Real.sqrt 2 * ∑ i : Fin m, (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2) *
        Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
    have h1 : ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
        ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
          centerL (quadLogits θ) a b c ≤
        Real.sqrt 2 * ∑ a : Fin 6, ∑ b : Fin 6, ∑ i : Fin m,
          (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => hpair_bd a b
    have hswap : ∑ a : Fin 6, ∑ b : Fin 6, ∑ i : Fin m,
        (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) =
        ∑ i : Fin m, (∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2) *
          Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
      calc ∑ a : Fin 6, ∑ b : Fin 6, ∑ i : Fin m, (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c, θ.w i c ^ 2)
          = ∑ a : Fin 6, ∑ i : Fin m, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c, θ.w i c ^ 2) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2 * Real.sqrt (∑ c, θ.w i c ^ 2) :=
            Finset.sum_comm
        _ = ∑ i : Fin m, (∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2) * Real.sqrt (∑ c, θ.w i c ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
    have huv_bd : ∀ i : Fin m, ∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2 ≤
        12 * (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2) := by
      intro i
      have hpt : ∀ a b : Fin 6, (θ.u i a + θ.v i b) ^ 2 ≤ 2 * (θ.u i a ^ 2 + θ.v i b ^ 2) := fun a b => by
        nlinarith [sq_nonneg (θ.u i a - θ.v i b)]
      calc ∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2
          ≤ ∑ a : Fin 6, ∑ b : Fin 6, 2 * (θ.u i a ^ 2 + θ.v i b ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
        _ = 12 * (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2) := by
            simp only [Fin.sum_univ_six]; ring
    have h2 : ∑ i : Fin m, (∑ a : Fin 6, ∑ b : Fin 6, (θ.u i a + θ.v i b) ^ 2) *
          Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) ≤
        12 * ∑ i : Fin m, (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2) *
          Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_right (huv_bd i) (Real.sqrt_nonneg (∑ c : Fin 6, θ.w i c ^ 2))
      linarith
    have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [hswap] at h1
    calc ∑ a : Fin 6, ∑ b : Fin 6, ∑ c : Fin 6,
            ((if c = mul6 a b then (1 : ℝ) else 0) - softmax (quadLogits θ a b) c) *
              centerL (quadLogits θ) a b c
        ≤ Real.sqrt 2 * (12 * ∑ i : Fin m, (∑ a, θ.u i a ^ 2 + ∑ b, θ.v i b ^ 2) *
            Real.sqrt (∑ c, θ.w i c ^ 2)) := le_trans h1 (mul_le_mul_of_nonneg_left h2 hrt2)
      _ = 12 * Real.sqrt 2 * ∑ i : Fin m, (∑ a, θ.u i a ^ 2 + ∑ b, θ.v i b ^ 2) *
            Real.sqrt (∑ c, θ.w i c ^ 2) := by ring
  -- Bound each neuron by cubic AM-GM: (A_i) * √(B_i) ≤ (2 / (3√3)) * R2_i * √(R2_i)
  have hneuron_bd : ∀ i : Fin m,
      (∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2) * Real.sqrt (∑ c : Fin 6, θ.w i c ^ 2) ≤
        (2 / (3 * Real.sqrt 3)) * (R2 i * Real.sqrt (R2 i)) := by
    intro i
    set A := ∑ a : Fin 6, θ.u i a ^ 2 + ∑ b : Fin 6, θ.v i b ^ 2
    set B := ∑ c : Fin 6, θ.w i c ^ 2
    have hA : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hAB : R2 i = A + B := rfl
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hcub := amgm_cubic_sq hA hB
    have hsq_le : (A * Real.sqrt B) ^ 2 ≤ ((2 / (3 * Real.sqrt 3)) * ((A + B) * Real.sqrt (A + B))) ^ 2 := by
      have hl : (A * Real.sqrt B) ^ 2 = A ^ 2 * B := by rw [mul_pow, Real.sq_sqrt hB]
      have hr : ((2 / (3 * Real.sqrt 3)) * ((A + B) * Real.sqrt (A + B))) ^ 2 = (4 / 27) * (A + B) ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (add_nonneg hA hB)]
        field_simp [h3.ne']
        rw [h3sq]; ring
      rw [hl, hr]; linarith
    have hr0 : 0 ≤ (2 / (3 * Real.sqrt 3)) * ((A + B) * Real.sqrt (A + B)) := by positivity
    rw [hAB]
    by_contra hlt; push Not at hlt
    have : ((2 / (3 * Real.sqrt 3)) * ((A + B) * Real.sqrt (A + B))) ^ 2 < (A * Real.sqrt B) ^ 2 := by
      nlinarith
    linarith
  have hlower_raw : 2 * lam * netNormSq θ ≤
      (2 * Real.sqrt 2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i) := by
    have hsum_n : ∑ i : Fin m, (∑ a, θ.u i a ^ 2 + ∑ b, θ.v i b ^ 2) * Real.sqrt (∑ c, θ.w i c ^ 2) ≤
        (2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hneuron_bd i
    have hrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have h1 := mul_le_mul_of_nonneg_left hsum_n (show 0 ≤ 12 * Real.sqrt 2 by positivity)
    have h2 : (3 / 36 : ℝ) * (12 * Real.sqrt 2 * ((2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i))) =
        (2 * Real.sqrt 2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i) := by ring
    linarith
  -- Combine upper and lower bounds to force netNormSq θ = 0!
  have hN0 : 0 ≤ netNormSq θ := Finset.sum_nonneg fun i _ => hR2_nonneg i
  by_contra hne
  have hNpos : 0 < netNormSq θ := lt_of_le_of_ne hN0 (Ne.symm hne)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_bd : (2 * lam * netNormSq θ) ^ 2 ≤ (8 / 27 : ℝ) * (netNormSq θ) ^ 3 := by
    have h1 : (2 * lam * netNormSq θ) ^ 2 ≤
        ((2 * Real.sqrt 2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i)) ^ 2 := by
      have h0 : 0 ≤ 2 * lam * netNormSq θ := by positivity
      nlinarith
    have h2 : ((2 * Real.sqrt 2 / (3 * Real.sqrt 3)) * ∑ i : Fin m, R2 i * Real.sqrt (R2 i)) ^ 2 =
        (8 / 27 : ℝ) * (∑ i : Fin m, R2 i * Real.sqrt (R2 i)) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      ring
    have h3 := sum_rpow_three_halves_le R2 hR2_nonneg
    rw [hR2_sum] at h3
    rw [h2] at h1
    linarith
  -- From 4 * lam² * N² ≤ (8/27) * N³ and N > 0, get N ≥ (27/2) * lam²
  have hN_ge : (27 / 2 : ℝ) * lam ^ 2 ≤ netNormSq θ := by
    nlinarith [sq_pos_of_pos hNpos]
  -- Combine with 2 * lam * N ≤ 3 * log 6 -> 27 * lam³ ≤ 3 * log 6 -> 9 * lam³ ≤ log 6, contradiction!
  have hcontra : 27 * lam ^ 3 ≤ 3 * Real.log 6 := by nlinarith
  linarith

/-- Explicit rational threshold corollary: `log 6 < 243/125 = 9 * (3/5)^3`, so for every `λ ≥ 3/5`,
    `θ = 0` is the unique critical point of `L_λ` at ANY width `m ≥ 1`. -/
theorem quad_global_unique_critical_three_fifths {m : ℕ} {lam : ℝ} (hlam : 3 / 5 ≤ lam) (θ : Net m)
    (hcrit : quadRadialDeriv lam θ = 0) :
    netNormSq θ = 0 := by
  have hlam_pos : 0 < lam := by linarith
  have hlog6 : Real.log 6 < 243 / 125 := by
    -- Real.log 6 < 1.944: since exp(1.944) > 6; use (1 + x/n)^n or Real.exp_one_gt_d9!
    -- Even simpler: exp(1) > 2.718 -> exp(2) > 7.387, wait: 243/125 = 1.944;
    -- e^{1.944} > (1 + 1.944/4)^4 = (1.486)^4 = 4.876 (too small), use Taylor: 1 + x + x²/2 + x³/6 + x⁴/24!
    -- For x = 1.944: 1 + 1.944 + 1.8895 + 1.2244 + 0.595 = 6.652 > 6!!
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h4 : ∑ i ∈ Finset.range 5, ((243 / 125 : ℝ) ^ i) / (Nat.factorial i) ≤ Real.exp (243 / 125) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
    norm_num at h4
    linarith
  have h9 : Real.log 6 < 9 * lam ^ 3 := by
    have hpow : (3 / 5 : ℝ) ^ 3 ≤ lam ^ 3 := pow_le_pow_left₀ (by norm_num) hlam 3
    have : 9 * (3 / 5 : ℝ) ^ 3 = 243 / 125 := by norm_num
    linarith
  exact quad_global_unique_critical hlam_pos h9 θ hcrit

end MAIS_O55_Collapse

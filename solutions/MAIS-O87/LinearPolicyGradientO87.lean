import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# MAIS-O87: Negative Resolution and Strong Probe Divergence for Linear Policy Gradient

Machine-checked Lean 4.33.0 (`--trust=0`) verification of the complete structural,
combinatorial, MDP-Bellman, and ODE-asymptotic pillars resolving **MAIS-O87**
(MAIS-A8, Question 6.2) in strengthened form:

For every line length `L ≥ 4`, every positive diversity `ε ∈ (0, 1]`, and every finite
initialization `w(0) = (a(0), b(0), d(0)) ∈ ℝ³`, the linear policy-gradient flow
`w' = ∇ J_ε(w)` satisfies
  `P(t) = a(t) + ⌈L / 2⌉ b(t) → -∞`   as `t → +∞`,
so the off-distribution probe probability `σ(P(t)) → 0` and, for every probability law
on initializations (in particular `N(0, σ² I₃)`), `q^{RL}_ε(t; σ, L) → 0`.
-/

namespace LinearPolicyGradientO87

open Real Filter Topology MeasureTheory

noncomputable section

/-! ## Section 1: Logistic function inequalities -/

/-- Standard logistic function `σ(z) = (1 + exp (-z))⁻¹`. -/
def logistic (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

lemma logistic_pos (z : ℝ) : 0 < logistic z := by
  unfold logistic
  positivity

lemma logistic_lt_one (z : ℝ) : logistic z < 1 := by
  unfold logistic
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-z)]

lemma one_sub_logistic (z : ℝ) : 1 - logistic z = (1 + Real.exp z)⁻¹ := by
  unfold logistic
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  have h2 : 0 < 1 + Real.exp z := by positivity
  have hmul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1.ne', h2.ne']
  nlinarith [hmul]

lemma one_sub_logistic_le_exp_neg (z : ℝ) : 1 - logistic z ≤ Real.exp (-z) := by
  rw [one_sub_logistic, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos z) (by linarith)

lemma logistic_ge_half {z : ℝ} (hz : 0 ≤ z) : (1 : ℝ) / 2 ≤ logistic z := by
  unfold logistic
  rw [one_div]
  apply inv_anti₀ (by positivity)
  have : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma logistic_mul_one_sub_ge {z : ℝ} (hz : 0 ≤ z) :
    (1 : ℝ) / 4 * Real.exp (-z) ≤ logistic z * (1 - logistic z) := by
  rw [one_sub_logistic, Real.exp_neg]
  have h1 : (1 : ℝ) / 2 ≤ logistic z := logistic_ge_half hz
  have h2 : (1 : ℝ) / 2 * (Real.exp z)⁻¹ ≤ (1 + Real.exp z)⁻¹ := by
    have hexp : 1 ≤ Real.exp z := Real.one_le_exp hz
    have hpos : 0 < 1 + Real.exp z := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have hinv : (2 * Real.exp z)⁻¹ ≤ (1 + Real.exp z)⁻¹ :=
      inv_anti₀ hpos (by linarith)
    calc (Real.exp z)⁻¹ = 2 * (2 * Real.exp z)⁻¹ := by
            rw [mul_inv]; field_simp [(Real.exp_pos z).ne']
      _ ≤ 2 * (1 + Real.exp z)⁻¹ := by linarith
      _ = (1 + Real.exp z)⁻¹ * 2 := by ring
  nlinarith [inv_pos.mpr (Real.exp_pos z)]

/-! ## Section 2: Coin-line MDP, Bellman monotonicity, and adjacent-state avoidance bounds -/

/-- One-step clipped transition on `{0, ..., L}`: right (`true`) or left (`false`). -/
def stepPos (L p : ℕ) (goRight : Bool) : ℕ :=
  if goRight then min (p + 1) L else p - 1

lemma stepPos_le (L p : ℕ) (hp : p ≤ L) (b : Bool) : stepPos L p b ≤ L := by
  cases b
  · simp [stepPos]; omega
  · simp [stepPos]

/-- Trajectory after `t` steps of action sequence `act : ℕ → Bool` starting from `p₀`. -/
def traj (L p₀ : ℕ) (act : ℕ → Bool) : ℕ → ℕ
  | 0 => p₀
  | t + 1 => stepPos L (traj L p₀ act t) (act t)

/-- Number of left actions (`false`) taken in the first `t` steps. -/
def leftCount (act : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => leftCount act t + if act t then 0 else 1

/-- Position lower bound along any trajectory staying strictly below `c ≤ L`. -/
lemma traj_add_two_leftCount_ge (L c p₀ : ℕ) (hc : c ≤ L) (act : ℕ → Bool) :
    ∀ t, (∀ s < t, traj L p₀ act s < c) →
      p₀ + t ≤ traj L p₀ act t + 2 * leftCount act t := by
  intro t
  induction t with
  | zero => intro _; simp [traj, leftCount]
  | succ t ih =>
    intro hlt
    have ih' := ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs))
    have ht : traj L p₀ act t < c := hlt t (Nat.lt_succ_self t)
    cases hact : act t
    · simp only [traj, leftCount, hact, stepPos, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [traj, leftCount, hact, stepPos, ↓reduceIte]
      have hmin : min (traj L p₀ act t + 1) L = traj L p₀ act t + 1 := by omega
      rw [hmin]
      omega

/-- Every failed path of length `H = 2 L` starting below `c ≤ L` takes at least `⌈(L+1)/2⌉`
    left steps (`2 * N₋ ≥ L + 1`, hence `N₋ ≥ 3` for `L ≥ 4`). -/
theorem failed_path_left_steps_ge (L c p₀ : ℕ) (hc : c ≤ L) (act : ℕ → Bool)
    (hfail : ∀ t ≤ 2 * L, traj L p₀ act t < c) :
    L + 1 ≤ 2 * leftCount act (2 * L) := by
  have h := traj_add_two_leftCount_ge L c p₀ hc act (2 * L)
    (fun s hs => hfail s (le_of_lt hs))
  have hend : traj L p₀ act (2 * L) < c := hfail (2 * L) le_rfl
  omega

/-- For `L ≥ 4`, every failed path below `c` makes at least `3` left moves. -/
theorem failed_path_left_steps_ge_three (L c p₀ : ℕ) (hL : 4 ≤ L) (hc : c ≤ L) (act : ℕ → Bool)
    (hfail : ∀ t ≤ 2 * L, traj L p₀ act t < c) :
    3 ≤ leftCount act (2 * L) := by
  have h := failed_path_left_steps_ge L c p₀ hc act hfail
  omega

/-- For `c = 1` and `p₀ = 0`, any failed path must take left (`false`) at every single step. -/
theorem failed_path_c_eq_one_all_left (L : ℕ) (hL : 1 ≤ L) (act : ℕ → Bool)
    (hfail : ∀ t ≤ 2 * L, traj L 0 act t < 1) :
    ∀ t < 2 * L, act t = false := by
  intro t ht
  have h0 : traj L 0 act t = 0 := by have := hfail t (le_of_lt ht); omega
  have h1 : traj L 0 act (t + 1) = 0 := by have := hfail (t + 1) (by omega); omega
  cases hact : act t
  · rfl
  · simp only [traj, hact, h0, stepPos, ↓reduceIte] at h1
    omega

/-- Bellman value function `V L c r h s`: probability of hitting coin `c` within `h` steps
    from position `s`, where `r p` is the probability of stepping right at state `p`. -/
def bellmanV (L c : ℕ) (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, s => if s = c then 1 else 0
  | h + 1, s =>
      if s = c then 1
      else (1 - r s) * bellmanV L c r h (s - 1) + r s * bellmanV L c r h (min (s + 1) L)

lemma bellmanV_mem_Icc (L c : ℕ) (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h s, 0 ≤ bellmanV L c r h s ∧ bellmanV L c r h s ≤ 1 := by
  intro h
  induction h with
  | zero =>
    intro s; unfold bellmanV; split_ifs <;> constructor <;> linarith
  | succ h ih =>
    intro s; unfold bellmanV; split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · have h1 := ih (s - 1)
      have h2 := ih (min (s + 1) L)
      have hrs := hr s
      constructor <;> nlinarith

lemma bellmanV_succ_of_ne (L c : ℕ) (r : ℕ → ℝ) (h s : ℕ) (hsc : s ≠ c) :
    bellmanV L c r (h + 1) s =
      (1 - r s) * bellmanV L c r h (s - 1) + r s * bellmanV L c r h (min (s + 1) L) := by
  simp [bellmanV, hsc]

lemma bellmanV_mono_horizon (L c : ℕ) (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h s, bellmanV L c r h s ≤ bellmanV L c r (h + 1) s := by
  intro h
  induction h with
  | zero =>
    intro s
    by_cases hsc : s = c
    · simp [bellmanV, hsc]
    · rw [bellmanV_succ_of_ne L c r 0 s hsc]
      have h0 : bellmanV L c r 0 s = 0 := by simp [bellmanV, hsc]
      rw [h0]
      have h1 := (bellmanV_mem_Icc L c r hr 0 (s - 1)).1
      have h2 := (bellmanV_mem_Icc L c r hr 0 (min (s + 1) L)).1
      have hrs := hr s
      nlinarith
  | succ h ih =>
    intro s
    by_cases hsc : s = c
    · simp [bellmanV, hsc]
    · rw [bellmanV_succ_of_ne L c r (h + 1) s hsc, bellmanV_succ_of_ne L c r h s hsc]
      have h1 := ih (s - 1)
      have h2 := ih (min (s + 1) L)
      have hrs := hr s
      nlinarith

/-- Below the coin (`s ≤ u ≤ c ≤ L`), the Bellman value function is nondecreasing in position. -/
theorem bellmanV_mono_below (L c : ℕ) (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h s u, s ≤ u → u ≤ c → bellmanV L c r h s ≤ bellmanV L c r h u := by
  intro h
  induction h with
  | zero =>
    intro s u hsu huc
    by_cases hsc : s = c
    · have : u = c := by omega
      simp [bellmanV, hsc, this]
    · simp only [bellmanV, hsc, ↓reduceIte]
      split_ifs <;> linarith
  | succ h ih =>
    intro s u hsu huc
    by_cases heq : s = u
    · subst heq; exact le_rfl
    · have hslt : s < u := by omega
      have hsc : s ≠ c := by omega
      rw [bellmanV_succ_of_ne L c r h s hsc]
      have h1 : bellmanV L c r h (s - 1) ≤ bellmanV L c r h u := ih (s - 1) u (by omega) huc
      have hmin : min (s + 1) L ≤ u := by omega
      have h2 : bellmanV L c r h (min (s + 1) L) ≤ bellmanV L c r h u := ih _ u hmin huc
      have h3 : bellmanV L c r h u ≤ bellmanV L c r (h + 1) u :=
        bellmanV_mono_horizon L c r hr h u
      have hrs := hr s
      nlinarith

/-- Above the coin (`c ≤ u ≤ s`), the Bellman value function is nonincreasing in position. -/
theorem bellmanV_anti_above (L c : ℕ) (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h u s, c ≤ u → u ≤ s → s ≤ L → bellmanV L c r h s ≤ bellmanV L c r h u := by
  intro h
  induction h with
  | zero =>
    intro u s hcu hus _
    by_cases hsc : s = c
    · have : u = c := by omega
      simp [bellmanV, hsc, this]
    · simp only [bellmanV, hsc, ↓reduceIte]
      split_ifs <;> linarith
  | succ h ih =>
    intro u s hcu hus hsL
    by_cases heq : s = u
    · subst heq; exact le_rfl
    · have hult : u < s := by omega
      have hsc : s ≠ c := by omega
      rw [bellmanV_succ_of_ne L c r h s hsc]
      have h1 : bellmanV L c r h (s - 1) ≤ bellmanV L c r h u :=
        ih u (s - 1) hcu (by omega) (by omega)
      have h2 : bellmanV L c r h (min (s + 1) L) ≤ bellmanV L c r h u :=
        ih u (min (s + 1) L) hcu (by omega) (by omega)
      have h3 : bellmanV L c r h u ≤ bellmanV L c r (h + 1) u :=
        bellmanV_mono_horizon L c r hr h u
      have hrs := hr s
      nlinarith

/-- Left-adjacent avoidance bound: for every `s < c` and every horizon `h`,
    the failure probability `1 - V_h(s, c)` is at least `(1 - r(c-1))^h`. -/
theorem bellmanV_avoid_below (L c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
    (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h s, s < c → (1 - r (c - 1)) ^ h ≤ 1 - bellmanV L c r h s := by
  intro h
  induction h with
  | zero =>
    intro s hs
    have hsc : s ≠ c := by omega
    simp [bellmanV, hsc]
  | succ h ih =>
    intro s hs
    have hsc : s ≠ c := by omega
    have hq_nonneg : 0 ≤ 1 - r (c - 1) := by linarith [(hr (c - 1)).2]
    have hq_le_one : 1 - r (c - 1) ≤ 1 := by linarith [(hr (c - 1)).1]
    simp only [bellmanV, hsc, ↓reduceIte]
    have hrs := hr s
    by_cases hlast : s = c - 1
    · subst hlast
      have h1 : (1 - r (c - 1)) ^ h ≤ 1 - bellmanV L c r h (c - 1 - 1) :=
        ih (c - 1 - 1) (by omega)
      have h2 : bellmanV L c r h (min (c - 1 + 1) L) ≤ 1 :=
        (bellmanV_mem_Icc L c r hr h _).2
      rw [pow_succ']
      nlinarith
    · have h1 : (1 - r (c - 1)) ^ h ≤ 1 - bellmanV L c r h (s - 1) :=
        ih (s - 1) (by omega)
      have h2 : (1 - r (c - 1)) ^ h ≤ 1 - bellmanV L c r h (min (s + 1) L) :=
        ih (min (s + 1) L) (by omega)
      have hpow : (1 - r (c - 1)) ^ (h + 1) ≤ (1 - r (c - 1)) ^ h := by
        rw [pow_succ']
        nlinarith [pow_nonneg hq_nonneg h]
      nlinarith

/-- Right-adjacent avoidance bound: for every `s > c` (`c < L`) and every horizon `h`,
    the failure probability `1 - V_h(s, c)` is at least `r(c+1)^h`. -/
theorem bellmanV_avoid_above (L c : ℕ) (hcL : c < L)
    (r : ℕ → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) :
    ∀ h s, c < s → s ≤ L → (r (c + 1)) ^ h ≤ 1 - bellmanV L c r h s := by
  intro h
  induction h with
  | zero =>
    intro s hs _
    have hsc : s ≠ c := by omega
    simp [bellmanV, hsc]
  | succ h ih =>
    intro s hs hsL
    have hsc : s ≠ c := by omega
    have hr_nonneg : 0 ≤ r (c + 1) := (hr (c + 1)).1
    have hr_le_one : r (c + 1) ≤ 1 := (hr (c + 1)).2
    simp only [bellmanV, hsc, ↓reduceIte]
    have hrs := hr s
    by_cases hfirst : s = c + 1
    · subst hfirst
      have h1 : bellmanV L c r h (c + 1 - 1) ≤ 1 :=
        (bellmanV_mem_Icc L c r hr h _).2
      have h2 : (r (c + 1)) ^ h ≤ 1 - bellmanV L c r h (min (c + 1 + 1) L) :=
        ih (min (c + 1 + 1) L) (by omega) (by omega)
      rw [pow_succ']
      nlinarith
    · have h1 : (r (c + 1)) ^ h ≤ 1 - bellmanV L c r h (s - 1) :=
        ih (s - 1) (by omega) (by omega)
      have h2 : (r (c + 1)) ^ h ≤ 1 - bellmanV L c r h (min (s + 1) L) :=
        ih (min (s + 1) L) (by omega) (by omega)
      have hpow : (r (c + 1)) ^ (h + 1) ≤ (r (c + 1)) ^ h := by
        rw [pow_succ']
        nlinarith [pow_nonneg hr_nonneg h]
      nlinarith

/-! ## Section 3: Monotone parameter combinations, adjacent-logit dichotomy, and exclusion -/

/-- Exact sign function `y(p, c) = sign(c - p)`. -/
def actionSign (p c : ℕ) : ℝ :=
  if p < c then 1 else if c < p then -1 else 0

lemma actionSign_mul_sub (p c : ℕ) :
    actionSign p c * ((c : ℝ) - (p : ℝ)) = |(c : ℝ) - (p : ℝ)| := by
  unfold actionSign
  split_ifs with h1 h2
  · have h : (0 : ℝ) < (c : ℝ) - (p : ℝ) := by
      have : (p : ℝ) < (c : ℝ) := by exact_mod_cast h1
      linarith
    rw [one_mul, abs_of_pos h]
  · have h : (c : ℝ) - (p : ℝ) < 0 := by
      have : (c : ℝ) < (p : ℝ) := by exact_mod_cast h2
      linarith
    rw [abs_of_neg h]; ring
  · have h : p = c := by omega
    subst h; simp

lemma abs_sub_ge_one_of_ne {p c : ℕ} (hne : p ≠ c) : (1 : ℝ) ≤ |(c : ℝ) - (p : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 : (p : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h1 : (c : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Monotone combinations `A' = d' - b' > 0`, `R' = A' - a' ≥ 0`, `S' = A' + a' ≥ 0`,
    and the arclength bound `(a')² + (b')² + (d')² ≤ (1 + 2 L²) (A')²`. -/
theorem monotone_combinations (L : ℕ) (hL : 1 ≤ L)
    (μ : ℕ → ℝ) (κ : ℕ → ℕ → ℝ)
    (hμ : ∀ c ∈ Finset.Icc 1 L, 0 < μ c)
    (hκ : ∀ c ∈ Finset.Icc 1 L, ∀ p ∈ Finset.range (L + 1), p ≠ c → 0 < κ p c) :
    let a' := ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1), μ c * κ p c * actionSign p c
    let b' := ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1), μ c * κ p c * actionSign p c * (p : ℝ)
    let d' := ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1), μ c * κ p c * actionSign p c * (c : ℝ)
    let A' := d' - b'
    0 < A' ∧ 0 ≤ A' - a' ∧ 0 ≤ A' + a' ∧
      a' ^ 2 + b' ^ 2 + d' ^ 2 ≤ (1 + 2 * (L : ℝ) ^ 2) * A' ^ 2 := by
  intro a' b' d' A'
  have hA_eq : A' = ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1),
      μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by
    simp only [A', d', b', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro p _
    calc μ c * κ p c * actionSign p c * (c : ℝ) - μ c * κ p c * actionSign p c * (p : ℝ)
        = μ c * κ p c * (actionSign p c * ((c : ℝ) - (p : ℝ))) := by ring
      _ = μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by rw [actionSign_mul_sub]
  have hterm_nonneg : ∀ c ∈ Finset.Icc 1 L, ∀ p ∈ Finset.range (L + 1),
      0 ≤ μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by
    intro c hc p hp
    by_cases hpc : p = c
    · subst hpc; simp
    · have h1 := hμ c hc
      have h2 := hκ c hc p hp hpc
      have h3 : 0 ≤ |(c : ℝ) - (p : ℝ)| := abs_nonneg _
      positivity
  have hA_pos : 0 < A' := by
    rw [hA_eq]
    apply Finset.sum_pos'
    · intro c hc; exact Finset.sum_nonneg (hterm_nonneg c hc)
    · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩
      apply Finset.sum_pos'
      · exact hterm_nonneg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        have h1 := hμ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
        have h2 := hκ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩) 0 (Finset.mem_range.mpr (by omega)) (by omega)
        simp only [Nat.cast_one, Nat.cast_zero, sub_zero, abs_one, mul_one]
        positivity
  have habs_a : |a'| ≤ A' := by
    rw [hA_eq]
    calc |a'| ≤ ∑ c ∈ Finset.Icc 1 L, |∑ p ∈ Finset.range (L + 1), μ c * κ p c * actionSign p c| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1), |μ c * κ p c * actionSign p c| := by
            apply Finset.sum_le_sum; intro c _; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1), μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by
            apply Finset.sum_le_sum; intro c hc
            apply Finset.sum_le_sum; intro p hp
            by_cases hpc : p = c
            · subst hpc; simp [actionSign]
            · have h1 := hμ c hc
              have h2 := hκ c hc p hp hpc
              have h3 : |actionSign p c| = 1 := by
                unfold actionSign
                split_ifs with hlt hgt
                · norm_num
                · norm_num
                · omega
              rw [abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2, h3, mul_one]
              have h4 := abs_sub_ge_one_of_ne hpc
              nlinarith [mul_pos h1 h2]
  have habs_b : |b'| ≤ (L : ℝ) * A' := by
    rw [hA_eq, Finset.mul_sum]
    calc |b'| ≤ ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1),
            |μ c * κ p c * actionSign p c * (p : ℝ)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.Icc 1 L, (L : ℝ) * ∑ p ∈ Finset.range (L + 1),
            μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by
            apply Finset.sum_le_sum; intro c hc
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro p hp
            by_cases hpc : p = c
            · subst hpc; simp [actionSign]
            · have h1 := hμ c hc
              have h2 := hκ c hc p hp hpc
              have h3 : |actionSign p c| = 1 := by
                unfold actionSign
                split_ifs with hlt hgt
                · norm_num
                · norm_num
                · omega
              have hpL : (p : ℝ) ≤ (L : ℝ) := by
                have : p ≤ L := by have := Finset.mem_range.mp hp; omega
                exact_mod_cast this
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2, h3, mul_one,
                  abs_of_nonneg (Nat.cast_nonneg p)]
              have h4 := abs_sub_ge_one_of_ne hpc
              have h5 : (p : ℝ) ≤ (L : ℝ) * |(c : ℝ) - (p : ℝ)| := by
                nlinarith [Nat.cast_nonneg (α := ℝ) p]
              have h6 : 0 < μ c * κ p c := mul_pos h1 h2
              calc μ c * κ p c * (p : ℝ) ≤ μ c * κ p c * ((L : ℝ) * |(c : ℝ) - (p : ℝ)|) :=
                    mul_le_mul_of_nonneg_left h5 (le_of_lt h6)
                _ = (L : ℝ) * (μ c * κ p c * |(c : ℝ) - (p : ℝ)|) := by ring
  have habs_d : |d'| ≤ (L : ℝ) * A' := by
    rw [hA_eq, Finset.mul_sum]
    calc |d'| ≤ ∑ c ∈ Finset.Icc 1 L, ∑ p ∈ Finset.range (L + 1),
            |μ c * κ p c * actionSign p c * (c : ℝ)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun c _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.Icc 1 L, (L : ℝ) * ∑ p ∈ Finset.range (L + 1),
            μ c * κ p c * |(c : ℝ) - (p : ℝ)| := by
            apply Finset.sum_le_sum; intro c hc
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro p hp
            by_cases hpc : p = c
            · subst hpc; simp [actionSign]
            · have h1 := hμ c hc
              have h2 := hκ c hc p hp hpc
              have h3 : |actionSign p c| = 1 := by
                unfold actionSign
                split_ifs with hlt hgt
                · norm_num
                · norm_num
                · omega
              have hcL : (c : ℝ) ≤ (L : ℝ) := by
                have : c ≤ L := (Finset.mem_Icc.mp hc).2
                exact_mod_cast this
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h1, abs_of_pos h2, h3, mul_one,
                  abs_of_nonneg (Nat.cast_nonneg c)]
              have h4 := abs_sub_ge_one_of_ne hpc
              have h5 : (c : ℝ) ≤ (L : ℝ) * |(c : ℝ) - (p : ℝ)| := by
                nlinarith [Nat.cast_nonneg (α := ℝ) c]
              have h6 : 0 < μ c * κ p c := mul_pos h1 h2
              calc μ c * κ p c * (c : ℝ) ≤ μ c * κ p c * ((L : ℝ) * |(c : ℝ) - (p : ℝ)|) :=
                    mul_le_mul_of_nonneg_left h5 (le_of_lt h6)
                _ = (L : ℝ) * (μ c * κ p c * |(c : ℝ) - (p : ℝ)|) := by ring
  refine ⟨hA_pos, ?_, ?_, ?_⟩
  · linarith [(abs_le.mp habs_a).2]
  · linarith [(abs_le.mp habs_a).1]
  · have ha2 : a' ^ 2 ≤ A' ^ 2 := by nlinarith [abs_le.mp habs_a]
    have hb2 : b' ^ 2 ≤ ((L : ℝ) * A') ^ 2 := by nlinarith [abs_le.mp habs_b]
    have hd2 : d' ^ 2 ≤ ((L : ℝ) * A') ^ 2 := by nlinarith [abs_le.mp habs_d]
    nlinarith

/-- Helper: if a continuous function `u : ℝ → ℝ` satisfies `|u t| → +∞` as `t → +∞`, then
    either `u t → +∞` or `u t → -∞`. -/
lemma continuous_abs_atTop_dichotomy {u : ℝ → ℝ} (hu : Continuous u)
    (habs : Tendsto (fun t => |u t|) atTop atTop) :
    Tendsto u atTop atTop ∨ Tendsto u atTop atBot := by
  have h1 : ∀ᶠ t in atTop, (1 : ℝ) ≤ |u t| := (tendsto_atTop.mp habs) 1
  rcases Filter.eventually_atTop.mp h1 with ⟨T, hT⟩
  have hne : ∀ t ≥ T, u t ≠ 0 := by
    intro t ht h0; have := hT t ht; rw [h0, abs_zero] at this; linarith
  by_cases hpos : 0 < u T
  · left
    have hall : ∀ t ≥ T, 0 < u t := by
      intro t ht
      by_contra hle
      push Not at hle
      have hlt : u t < 0 := lt_of_le_of_ne hle (hne t ht)
      have h0mem : (0 : ℝ) ∈ Set.Icc (u t) (u T) := ⟨le_of_lt hlt, le_of_lt hpos⟩
      have hconn : Set.Icc (u t) (u T) ⊆ u '' Set.Icc T t :=
        intermediate_value_Icc' ht hu.continuousOn
      rcases hconn h0mem with ⟨s, hs, hus⟩
      exact hne s hs.1 hus
    rw [tendsto_atTop]
    intro M
    rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp habs) M) with ⟨T', hT'⟩
    refine Filter.eventually_atTop.mpr ⟨max T T', fun t ht => ?_⟩
    have hgt := hall t (le_trans (le_max_left T T') ht)
    have hM := hT' t (le_trans (le_max_right T T') ht)
    rwa [abs_of_pos hgt] at hM
  · right
    push Not at hpos
    have hneg : u T < 0 := lt_of_le_of_ne hpos (hne T le_rfl)
    have hall : ∀ t ≥ T, u t < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have hgt : 0 < u t := lt_of_le_of_ne hge (hne t ht).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (u T) (u t) := ⟨le_of_lt hneg, le_of_lt hgt⟩
      have hconn : Set.Icc (u T) (u t) ⊆ u '' Set.Icc T t :=
        intermediate_value_Icc ht hu.continuousOn
      rcases hconn h0mem with ⟨s, hs, hus⟩
      exact hne s hs.1 hus
    rw [tendsto_atBot]
    intro M
    rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp habs) (-M)) with ⟨T', hT'⟩
    refine Filter.eventually_atTop.mpr ⟨max T T', fun t ht => ?_⟩
    have hlt := hall t (le_trans (le_max_left T T') ht)
    have hM := hT' t (le_trans (le_max_right T T') ht)
    rw [abs_of_neg hlt] at hM
    linarith

/-- Lemma 1 (adjacent-logit dichotomy): if a continuous logit `u` has either
    `σ(u) (1 - σ(u))^H → 0` or `σ(u)^H (1 - σ(u)) → 0`, then `u → +∞` or `u → -∞`. -/
theorem adj_logit_dichotomy {u : ℝ → ℝ} (hu : Continuous u) (H : ℕ)
    (hvan : Tendsto (fun t => logistic (u t) * (1 - logistic (u t)) ^ H) atTop (nhds 0) ∨
            Tendsto (fun t => (logistic (u t)) ^ H * (1 - logistic (u t))) atTop (nhds 0)) :
    Tendsto u atTop atTop ∨ Tendsto u atTop atBot := by
  apply continuous_abs_atTop_dichotomy hu
  rw [tendsto_atTop]
  intro M
  set K : ℝ := max M 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hbound : ∀ x : ℝ, |x| ≤ K →
      (1 + Real.exp K)⁻¹ ≤ logistic x ∧ (1 + Real.exp K)⁻¹ ≤ 1 - logistic x := by
    intro x hx
    have hle : x ≤ K := (abs_le.mp hx).2
    have hge : -K ≤ x := (abs_le.mp hx).1
    constructor
    · unfold logistic
      apply inv_anti₀ (by positivity)
      linarith [Real.exp_le_exp.mpr (show -x ≤ K by linarith)]
    · rw [one_sub_logistic]
      apply inv_anti₀ (by positivity)
      linarith [Real.exp_le_exp.mpr hle]
  set δ : ℝ := ((1 + Real.exp K)⁻¹) ^ (H + 1)
  have hδ : 0 < δ := by positivity
  have h_ev : ∀ᶠ t in atTop, K < |u t| := by
    rcases hvan with hL | hR
    · have hlt := (tendsto_order.mp hL).2 δ hδ
      filter_upwards [hlt] with t ht
      by_contra hle
      push Not at hle
      have ⟨hb1, hb2⟩ := hbound (u t) hle
      have hge : δ ≤ logistic (u t) * (1 - logistic (u t)) ^ H := by
        have hpow : ((1 + Real.exp K)⁻¹) ^ H ≤ (1 - logistic (u t)) ^ H :=
          pow_le_pow_left₀ (by positivity) hb2 H
        calc δ = (1 + Real.exp K)⁻¹ * ((1 + Real.exp K)⁻¹) ^ H := pow_succ' _ H
          _ ≤ logistic (u t) * (1 - logistic (u t)) ^ H :=
              mul_le_mul hb1 hpow (by positivity) (le_of_lt (logistic_pos _))
      linarith
    · have hlt := (tendsto_order.mp hR).2 δ hδ
      filter_upwards [hlt] with t ht
      by_contra hle
      push Not at hle
      have ⟨hb1, hb2⟩ := hbound (u t) hle
      have hge : δ ≤ (logistic (u t)) ^ H * (1 - logistic (u t)) := by
        have hpow : ((1 + Real.exp K)⁻¹) ^ H ≤ (logistic (u t)) ^ H :=
          pow_le_pow_left₀ (by positivity) hb1 H
        calc δ = ((1 + Real.exp K)⁻¹) ^ H * (1 + Real.exp K)⁻¹ := pow_succ _ H
          _ ≤ (logistic (u t)) ^ H * (1 - logistic (u t)) :=
              mul_le_mul hpow hb2 (by positivity) (pow_nonneg (le_of_lt (logistic_pos _)) H)
      linarith
  filter_upwards [h_ev] with t ht
  exact le_trans (le_max_left M 1) (le_of_lt ht)

/-- Barrier lemma for a `C¹` function: if `b' t < 0` whenever `t ≥ T₁` and `0 ≤ b t`, then
    either `b` stays nonnegative (and nonincreasing) for all `t ≥ T₁`, or `b` stays strictly
    negative from some `T₂ ≥ T₁` onward. -/
lemma barrier_nonpos_or_always_nonneg {b b' : ℝ → ℝ}
    (hb : ∀ t, HasDerivAt b (b' t) t) (T₁ : ℝ)
    (hneg : ∀ t ≥ T₁, 0 ≤ b t → b' t < 0) :
    (∀ t ≥ T₁, 0 ≤ b t ∧ b t ≤ b T₁) ∨ (∃ T₂ ≥ T₁, ∀ t ≥ T₂, b t < 0) := by
  have hcont : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  by_cases hex : ∃ t₂ ≥ T₁, b t₂ < 0
  · right
    rcases hex with ⟨t₂, ht₂, hbt₂⟩
    refine ⟨t₂, ht₂, fun t ht => ?_⟩
    by_contra hge
    push Not at hge
    let S := {s : ℝ | s ∈ Set.Icc t₂ t ∧ 0 ≤ b s}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow S := ⟨t₂, fun s hs => hs.1.1⟩
    set s₀ := sInf S
    have hs₀_ge : t₂ ≤ s₀ := le_csInf hS_ne (fun s hs => hs.1.1)
    have hs₀_le : s₀ ≤ t := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hge⟩
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hcont)
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hbs₀_ge : 0 ≤ b s₀ := hs₀_mem.2
    have hs₀_gt : t₂ < s₀ := by
      rcases eq_or_lt_of_le hs₀_ge with heq | hlt
      · exfalso; rw [← heq] at hbs₀_ge; linarith
      · exact hlt
    have hbs₀_le : b s₀ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hev : ∀ᶠ s in 𝓝 s₀, 0 < b s := hcont.continuousAt.eventually (Ioi_mem_nhds hpos)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      set s₁ := max t₂ (s₀ - δ / 2)
      have hs₁_lt : s₁ < s₀ := max_lt hs₀_gt (by linarith)
      have hs₁_dist : dist s₁ s₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : s₀ - δ / 2 ≤ s₁ := le_max_right _ _
        linarith
      have hs₁_mem : s₁ ∈ S :=
        ⟨⟨le_max_left _ _, le_trans (le_of_lt hs₁_lt) hs₀_le⟩, le_of_lt (hball hs₁_dist)⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs₁_mem) hs₁_lt
    have hbs₀ : b s₀ = 0 := le_antisymm hbs₀_le hbs₀_ge
    have hderiv_neg : b' s₀ < 0 := hneg s₀ (le_trans ht₂ hs₀_ge) hbs₀_ge
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hb s₀))
    have hev_neg : ∀ᶠ s in 𝓝[≠] s₀, slope b s₀ s < 0 :=
      hslope.eventually (Iio_mem_nhds hderiv_neg)
    rw [eventually_nhdsWithin_iff] at hev_neg
    rcases Metric.eventually_nhds_iff.mp hev_neg with ⟨δ, hδ, hball⟩
    set s₁ := max t₂ (s₀ - δ / 2)
    have hs₁_lt : s₁ < s₀ := max_lt hs₀_gt (by linarith)
    have hs₁_ne : s₁ ≠ s₀ := ne_of_lt hs₁_lt
    have hs₁_dist : dist s₁ s₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : s₀ - δ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hsl : slope b s₀ s₁ < 0 := hball hs₁_dist hs₁_ne
    rw [slope_def_field, hbs₀, sub_zero, div_lt_iff_of_neg (by linarith)] at hsl
    have hbs₁_pos : 0 < b s₁ := by linarith
    have hs₁_mem : s₁ ∈ S :=
      ⟨⟨le_max_left _ _, le_trans (le_of_lt hs₁_lt) hs₀_le⟩, le_of_lt hbs₁_pos⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs₁_mem) hs₁_lt
  · left
    push Not at hex
    intro t ht
    have hle : b t ≤ b T₁ := by
      rcases eq_or_lt_of_le ht with heq | hlt
      · subst heq; exact le_rfl
      · rcases exists_hasDerivAt_eq_slope b b' hlt hcont.continuousOn
          (fun x _ => hb x) with ⟨ξ, hξ, hslope⟩
        have hderiv : b' ξ < 0 := hneg ξ (le_of_lt hξ.1) (hex ξ (le_of_lt hξ.1))
        have hpos : 0 < t - T₁ := by linarith
        have hdiv : (b t - b T₁) / (t - T₁) < 0 := by linarith
        have hneg_num : b t - b T₁ < 0 := (div_lt_iff₀ hpos).mp hdiv |>.trans_eq (by ring)
        linarith
    exact ⟨hex t ht, hle⟩

/-- Helper: a `C¹` function whose derivative is eventually strictly negative cannot tend to `+∞`. -/
lemma not_tendsto_atTop_of_eventually_deriv_neg {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (T : ℝ) (hneg : ∀ t ≥ T, f' t < 0)
    (htop : Tendsto f atTop atTop) : False := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp htop) (f T + 1)) with ⟨T', hT'⟩
  set t := max (T + 1) T'
  have ht_gt : T < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have h1 : f T + 1 ≤ f t := hT' t (le_max_right _ _)
  rcases exists_hasDerivAt_eq_slope f f' ht_gt hcont.continuousOn
    (fun x _ => hf x) with ⟨ξ, hξ, hslope⟩
  have hderiv : f' ξ < 0 := hneg ξ (le_of_lt hξ.1)
  have hpos : 0 < t - T := by linarith
  have hdiv : (f t - f T) / (t - T) < 0 := by linarith
  have hneg_num : f t - f T < 0 := (div_lt_iff₀ hpos).mp hdiv |>.trans_eq (by ring)
  linarith

/-- Helper: exponential ratio comparison `log (A / B + 1) < x - y → A exp(-x) < B exp(-y)`. -/
lemma exp_ratio_lt {A B x y : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : Real.log (A / B + 1) < x - y) : A * Real.exp (-x) < B * Real.exp (-y) := by
  have hpos_arg : 0 < A / B + 1 := by positivity
  have hrat : A / B < Real.exp (x - y) := by
    calc A / B < A / B + 1 := by linarith
      _ = Real.exp (Real.log (A / B + 1)) := (Real.exp_log hpos_arg).symm
      _ < Real.exp (x - y) := Real.exp_lt_exp.mpr h
  rw [div_lt_iff₀ hB] at hrat
  have heq : Real.exp (x - y) * Real.exp (-x) = Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos_e : 0 < Real.exp (-x) := Real.exp_pos _
  calc A * Real.exp (-x) < (Real.exp (x - y) * B) * Real.exp (-x) := by nlinarith
    _ = B * Real.exp (-y) := by rw [mul_assoc, mul_comm B, ← mul_assoc, heq]; ring

/-- Lemma 2 (Exclusion of all-positive-infinity adjacent logits): under the exact failed-path
    upper bounds and adjacent-state lower bounds (with `L ≥ 4`, `n ≥ 3`, `H ≥ 2`), no trajectory
    can have `A(t) → +∞` together with every adjacent logit `ℓ_c(t) → +∞` and `q_c(t) → +∞`. -/
theorem exclusion_lemma (L n H : ℕ) (hL : 4 ≤ L) (hn : 3 ≤ n) (hH : 2 ≤ H)
    (a b d a' b' d' : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (a' t) t)
    (hb : ∀ t, HasDerivAt b (b' t) t)
    (hd : ∀ t, HasDerivAt d (d' t) t)
    (μ : ℕ → ℝ) (hμ_pos : ∀ c ∈ Finset.Icc 1 L, 0 < μ c)
    (C K : ℝ) (hC : 0 < C) (hK : 0 < K)
    (hA_top : Tendsto (fun t => d t - b t) atTop atTop)
    (hℓ_top : ∀ c ∈ Finset.Icc 1 L,
      Tendsto (fun t => a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop)
    (hq_top : ∀ c ∈ Finset.Icc 1 (L - 1),
      Tendsto (fun t => a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop)
    (h_b_ge : ∀ t, 0 ≤ b t → 0 ≤ a t + d t → 0 < d t - b t →
      b' t ≤ (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t)) -
              μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) ∧
      a' t ≤ C * Real.exp (-(H : ℝ) * (a t + d t)) +
              (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t)) -
              μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) ∧
      d' t ≤ C * Real.exp (-(H : ℝ) * (a t + d t)) +
              (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t)) -
              μ 1 * K * Real.exp (-(a t + 2 * b t + d t)))
    (h_b_lt : ∀ t, b t < 0 → 0 < d t - b t →
      (∀ c ∈ Finset.Icc 1 (L - 1), 0 ≤ a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) →
      ∀ g ∈ ({a' t, b' t, d' t} : Set ℝ),
        g ≤ (∑ c ∈ Finset.Icc 1 (L - 1),
              μ c * (C * Real.exp (-(n : ℝ) * (a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) -
                     K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)))) +
            μ L * C * Real.exp (-(n : ℝ) * (a t + ((L - 1 : ℕ) : ℝ) * b t + (L : ℝ) * d t))) :
    False := by
  have hμ1 : 0 < μ 1 := hμ_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hℓ1_top : Tendsto (fun t => a t + d t) atTop atTop := by
    simpa using hℓ_top 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hq1_top : Tendsto (fun t => a t + 2 * b t + d t) atTop atTop := by
    have h := hq_top 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    simpa [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] using h
  -- Step 1: for large t, whenever b t ≥ 0 we have b' t < 0.
  set M₁ : ℝ := max 1 (Real.log ((L : ℝ) * C / (μ 1 * K) + 1))
  have h_evA : ∀ᶠ t in atTop, M₁ < d t - b t := (tendsto_atTop.mp hA_top) (M₁ + 1) |>.mono fun t ht => by linarith
  have h_evh : ∀ᶠ t in atTop, (0 : ℝ) ≤ a t + d t := (tendsto_atTop.mp hℓ1_top) 0
  rcases Filter.eventually_atTop.mp (h_evA.and h_evh) with ⟨T₁, hT₁⟩
  have hb_neg_at_nonneg : ∀ t ≥ T₁, 0 ≤ b t → b' t < 0 := by
    intro t ht hbt
    have ⟨hAt, hht⟩ := hT₁ t ht
    have hAt_pos : 0 < d t - b t := lt_of_le_of_lt (by linarith [le_max_left (1 : ℝ) (Real.log ((L : ℝ) * C / (μ 1 * K) + 1))]) hAt
    have hbd := (h_b_ge t hbt hht hAt_pos).1
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_diff : M₁ < (n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t) := by
      have h1 : (n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)
          = ((n : ℝ) - 1) * (a t + d t) + ((n : ℝ) - 2) * b t + (n : ℝ) * (d t - b t) := by ring
      rw [h1]
      nlinarith
    have hratio : (L : ℝ) * C / (μ 1 * K) < Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) := by
      have hlog : Real.log ((L : ℝ) * C / (μ 1 * K) + 1) < (n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t) :=
        lt_of_le_of_lt (le_max_right _ _) hexp_diff
      have hpos_arg : 0 < (L : ℝ) * C / (μ 1 * K) + 1 := by positivity
      calc (L : ℝ) * C / (μ 1 * K) < (L : ℝ) * C / (μ 1 * K) + 1 := by linarith
        _ = Real.exp (Real.log ((L : ℝ) * C / (μ 1 * K) + 1)) := (Real.exp_log hpos_arg).symm
        _ < Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) := Real.exp_lt_exp.mpr hlog
    rw [div_lt_iff₀ (by positivity)] at hratio
    have hmul : (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t))
        < μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
      have hpos_e : 0 < Real.exp (-(n : ℝ) * (a t + d t + d t)) := Real.exp_pos _
      have heq : Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) *
          Real.exp (-(n : ℝ) * (a t + d t + d t)) = Real.exp (-(a t + 2 * b t + d t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t))
          < (Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) * (μ 1 * K)) *
              Real.exp (-(n : ℝ) * (a t + d t + d t)) := by nlinarith
        _ = μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
              rw [mul_assoc, mul_comm (μ 1 * K), ← mul_assoc, heq]; ring
    linarith
  -- Step 2: Apply the barrier lemma to split into (b ≥ 0 bounded) vs (eventually b < 0).
  rcases barrier_nonpos_or_always_nonneg hb T₁ hb_neg_at_nonneg with h_always | ⟨T₂, hT₂, h_ev_neg⟩
  · -- Case 1: b t ∈ [0, b T₁] for all t ≥ T₁; then a' t < 0 and d' t < 0 eventually.
    set B := b T₁
    set M₂ := max 1 (Real.log (2 * (L : ℝ) * C / (μ 1 * K) + 1))
    set M₃ := max 0 (2 * B + Real.log (2 * C / (μ 1 * K) + 1))
    have hevA2 : ∀ᶠ t in atTop, M₂ < d t - b t :=
      ((tendsto_atTop.mp hA_top) (M₂ + 1)).mono fun t ht => by linarith
    have hevh2 : ∀ᶠ t in atTop, M₃ < a t + d t :=
      ((tendsto_atTop.mp hℓ1_top) (M₃ + 1)).mono fun t ht => by linarith
    rcases Filter.eventually_atTop.mp (hevA2.and hevh2) with ⟨T₃, hT₃⟩
    have h_sum_neg : ∀ t ≥ max T₁ T₃, a' t + d' t < 0 := by
      intro t ht
      have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
      have ht3 : T₃ ≤ t := le_trans (le_max_right _ _) ht
      have ⟨hbt_ge, hbt_le⟩ := h_always t ht1
      have ⟨hAt, hht⟩ := hT₃ t ht3
      have hAt_pos : 0 < d t - b t := lt_of_le_of_lt (by linarith [le_max_left (1 : ℝ) (Real.log (2 * (L : ℝ) * C / (μ 1 * K) + 1))]) hAt
      have hht_ge : 0 ≤ a t + d t := le_trans (le_max_left 0 _) (le_of_lt hht)
      have ⟨_, ha_bd, hd_bd⟩ := h_b_ge t hbt_ge hht_ge hAt_pos
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hHR : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      -- Bound C * exp(-H h) < (1/2) μ₁ K exp(-q₁)
      have hterm1 : C * Real.exp (-(H : ℝ) * (a t + d t)) <
          (1 / 2) * (μ 1 * K * Real.exp (-(a t + 2 * b t + d t))) := by
        have hdiff : Real.log (2 * C / (μ 1 * K) + 1) <
            (H : ℝ) * (a t + d t) - (a t + 2 * b t + d t) := by
          have h1 : (H : ℝ) * (a t + d t) - (a t + 2 * b t + d t)
              = ((H : ℝ) - 1) * (a t + d t) - 2 * b t := by ring
          have h2 : 2 * B + Real.log (2 * C / (μ 1 * K) + 1) < a t + d t :=
            lt_of_le_of_lt (le_max_right _ _) hht
          rw [h1]; nlinarith
        have hpos_arg : 0 < 2 * C / (μ 1 * K) + 1 := by positivity
        have hrat : 2 * C / (μ 1 * K) < Real.exp ((H : ℝ) * (a t + d t) - (a t + 2 * b t + d t)) := by
          calc 2 * C / (μ 1 * K) < 2 * C / (μ 1 * K) + 1 := by linarith
            _ = Real.exp (Real.log (2 * C / (μ 1 * K) + 1)) := (Real.exp_log hpos_arg).symm
            _ < Real.exp ((H : ℝ) * (a t + d t) - (a t + 2 * b t + d t)) := Real.exp_lt_exp.mpr hdiff
        rw [div_lt_iff₀ (by positivity)] at hrat
        have heq : Real.exp ((H : ℝ) * (a t + d t) - (a t + 2 * b t + d t)) *
            Real.exp (-(H : ℝ) * (a t + d t)) = Real.exp (-(a t + 2 * b t + d t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpos_e : 0 < Real.exp (-(H : ℝ) * (a t + d t)) := Real.exp_pos _
        have hmul : 2 * C * Real.exp (-(H : ℝ) * (a t + d t)) <
            μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
          calc 2 * C * Real.exp (-(H : ℝ) * (a t + d t))
              < (Real.exp ((H : ℝ) * (a t + d t) - (a t + 2 * b t + d t)) * (μ 1 * K)) *
                  Real.exp (-(H : ℝ) * (a t + d t)) := by nlinarith
            _ = μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
                  rw [mul_assoc, mul_comm (μ 1 * K), ← mul_assoc, heq]; ring
        linarith
      -- Bound L * C * exp(-n (h + d)) < (1/2) μ₁ K exp(-q₁)
      have hterm2 : (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t)) <
          (1 / 2) * (μ 1 * K * Real.exp (-(a t + 2 * b t + d t))) := by
        have hdiff : Real.log (2 * (L : ℝ) * C / (μ 1 * K) + 1) <
            (n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t) := by
          have h1 : (n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)
              = ((n : ℝ) - 1) * (a t + d t) + ((n : ℝ) - 2) * b t + (n : ℝ) * (d t - b t) := by ring
          have h2 : Real.log (2 * (L : ℝ) * C / (μ 1 * K) + 1) < d t - b t :=
            lt_of_le_of_lt (le_max_right _ _) hAt
          rw [h1]; nlinarith
        have hpos_arg : 0 < 2 * (L : ℝ) * C / (μ 1 * K) + 1 := by positivity
        have hrat : 2 * (L : ℝ) * C / (μ 1 * K) <
            Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) := by
          calc 2 * (L : ℝ) * C / (μ 1 * K) < 2 * (L : ℝ) * C / (μ 1 * K) + 1 := by linarith
            _ = Real.exp (Real.log (2 * (L : ℝ) * C / (μ 1 * K) + 1)) := (Real.exp_log hpos_arg).symm
            _ < Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) := Real.exp_lt_exp.mpr hdiff
        rw [div_lt_iff₀ (by positivity)] at hrat
        have heq : Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) *
            Real.exp (-(n : ℝ) * (a t + d t + d t)) = Real.exp (-(a t + 2 * b t + d t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpos_e : 0 < Real.exp (-(n : ℝ) * (a t + d t + d t)) := Real.exp_pos _
        have hmul : 2 * (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t)) <
            μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
          calc 2 * (L : ℝ) * C * Real.exp (-(n : ℝ) * (a t + d t + d t))
              < (Real.exp ((n : ℝ) * (a t + d t + d t) - (a t + 2 * b t + d t)) * (μ 1 * K)) *
                  Real.exp (-(n : ℝ) * (a t + d t + d t)) := by nlinarith
            _ = μ 1 * K * Real.exp (-(a t + 2 * b t + d t)) := by
                  rw [mul_assoc, mul_comm (μ 1 * K), ← mul_assoc, heq]; ring
        linarith
      linarith
    exact not_tendsto_atTop_of_eventually_deriv_neg
      (fun t => (ha t).add (hd t)) (max T₁ T₃) h_sum_neg hℓ1_top
  · -- Case 2: b t < 0 for all t ≥ T₂; then every coordinate of ∇J is eventually strictly negative.
    have hμLm1 : 0 < μ (L - 1) := hμ_pos (L - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hμL : 0 < μ L := hμ_pos L (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    set M_q := max 1 (Real.log (2 * C / K + 1))
    set M_A := max 1 (Real.log (2 * μ L * C / (μ (L - 1) * K) + 1))
    have hev_all_q : ∀ᶠ t in atTop,
        ∀ c ∈ Finset.Icc 1 (L - 1), M_q < a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t := by
      rw [Filter.eventually_all_finset]
      intro c hc
      exact ((tendsto_atTop.mp (hq_top c hc)) (M_q + 1)).mono fun t ht => by linarith
    have hev_A : ∀ᶠ t in atTop, M_A < d t - b t :=
      ((tendsto_atTop.mp hA_top) (M_A + 1)).mono fun t ht => by linarith
    rcases Filter.eventually_atTop.mp (hev_all_q.and hev_A) with ⟨T₃, hT₃⟩
    have hq1_neg : ∀ t ≥ max T₂ T₃, a' t + 2 * b' t + d' t < 0 := by
      intro t ht
      have ht2 : T₂ ≤ t := le_trans (le_max_left _ _) ht
      have ht3 : T₃ ≤ t := le_trans (le_max_right _ _) ht
      have hbt : b t < 0 := h_ev_neg t ht2
      have ⟨hq_gt, hAt⟩ := hT₃ t ht3
      have hAt_pos : 0 < d t - b t := lt_of_le_of_lt (by linarith [le_max_left (1 : ℝ) (Real.log (2 * μ L * C / (μ (L - 1) * K) + 1))]) hAt
      have hq_nonneg : ∀ c ∈ Finset.Icc 1 (L - 1),
          0 ≤ a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t := fun c hc =>
        le_of_lt (lt_of_le_of_lt (by linarith [le_max_left 1 (Real.log (2 * C / K + 1))]) (hq_gt c hc))
      have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      -- Each c ∈ [1, L - 1] contributes ≤ -(1/2) μ_c K exp(-q_c)
      have hterm_c : ∀ c ∈ Finset.Icc 1 (L - 1),
          μ c * (C * Real.exp (-(n : ℝ) * (a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) -
                 K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)))
          ≤ -(1 / 2) * μ c * K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        have hμc : 0 < μ c := hμ_pos c (Finset.mem_Icc.mpr ⟨hc1, by have := (Finset.mem_Icc.mp hc).2; omega⟩)
        set qc := a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t
        set ℓc := a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t
        have hℓ_gt : qc < ℓc := by
          have hc_cast : ((c - 1 : ℕ) : ℝ) + 2 = ((c + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show (c - 1) + 2 = c + 1 by omega)
          have hdiff : ℓc - qc = -2 * b t := by
            simp only [ℓc, qc]
            nlinarith [hc_cast]
          linarith
        have hqc_gt : M_q < qc := hq_gt c hc
        have hdiff : Real.log (2 * C / K + 1) < (n : ℝ) * ℓc - qc := by
          have h1 : Real.log (2 * C / K + 1) < qc := lt_of_le_of_lt (le_max_right _ _) hqc_gt
          have h2 : 0 < qc := lt_of_le_of_lt (by linarith [le_max_left (1 : ℝ) (Real.log (2 * C / K + 1))]) hqc_gt
          nlinarith
        have hmul : (2 * C) * Real.exp (-(n : ℝ) * ℓc) < K * Real.exp (-qc) := by
          simpa [neg_mul] using exp_ratio_lt (by positivity) hK hdiff
        have hsub : C * Real.exp (-(n : ℝ) * ℓc) - K * Real.exp (-qc) ≤ -(1 / 2) * K * Real.exp (-qc) := by
          linarith
        calc μ c * (C * Real.exp (-(n : ℝ) * ℓc) - K * Real.exp (-qc))
            ≤ μ c * (-(1 / 2) * K * Real.exp (-qc)) := mul_le_mul_of_nonneg_left hsub (le_of_lt hμc)
          _ = -(1 / 2) * μ c * K * Real.exp (-qc) := by ring
      -- Compare c = L positive term with c = L - 1 negative term via ℓ_L = q_{L-1} + A
      set qLm1 := a t + (((L - 1) + 1 : ℕ) : ℝ) * b t + ((L - 1 : ℕ) : ℝ) * d t
      set ℓL := a t + ((L - 1 : ℕ) : ℝ) * b t + (L : ℝ) * d t
      have hℓL_eq : ℓL = qLm1 + (d t - b t) := by
        have hL1 : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
          exact_mod_cast (show (L - 1) + 1 = L by omega)
        have hL2 : (((L - 1) + 1 : ℕ) : ℝ) = (L : ℝ) := by
          exact_mod_cast (show (L - 1) + 1 = L by omega)
        simp only [ℓL, qLm1, hL2]
        nlinarith [hL1]
      have hqLm1_pos : 0 < qLm1 := by
        have := hq_gt (L - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        linarith [le_max_left (1 : ℝ) (Real.log (2 * C / K + 1))]
      have hterm_L : μ L * C * Real.exp (-(n : ℝ) * ℓL) <
          (1 / 2) * μ (L - 1) * K * Real.exp (-qLm1) := by
        have hdiff : Real.log (2 * μ L * C / (μ (L - 1) * K) + 1) < (n : ℝ) * ℓL - qLm1 := by
          have h1 : Real.log (2 * μ L * C / (μ (L - 1) * K) + 1) < d t - b t :=
            lt_of_le_of_lt (le_max_right _ _) hAt
          rw [hℓL_eq]; nlinarith
        have hmul : (2 * μ L * C) * Real.exp (-(n : ℝ) * ℓL) <
            (μ (L - 1) * K) * Real.exp (-qLm1) := by
          simpa [neg_mul] using exp_ratio_lt (by positivity) (by positivity) hdiff
        linarith
      -- Sum over c ∈ [1, L - 1] is ≤ -(1/2) μ_{L-1} K exp(-q_{L-1}), so total RHS < 0!
      have hsum_le :
          (∑ c ∈ Finset.Icc 1 (L - 1),
            μ c * (C * Real.exp (-(n : ℝ) * (a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) -
                   K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t))))
          ≤ -(1 / 2) * μ (L - 1) * K * Real.exp (-qLm1) := by
        calc _ ≤ ∑ c ∈ Finset.Icc 1 (L - 1),
                -(1 / 2) * μ c * K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) :=
              Finset.sum_le_sum hterm_c
          _ ≤ -(1 / 2) * μ (L - 1) * K * Real.exp (-qLm1) := by
              have hmem : L - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
              rw [← Finset.add_sum_erase _ _ hmem]
              have hrest : ∑ c ∈ (Finset.Icc 1 (L - 1)).erase (L - 1),
                  -(1 / 2) * μ c * K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) ≤ 0 := by
                apply Finset.sum_nonpos
                intro c hc
                have hc' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hc)
                have hμc := hμ_pos c (Finset.mem_Icc.mpr ⟨hc'.1, by omega⟩)
                have hexp : 0 < Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) := Real.exp_pos _
                have hpos : 0 < (1 / 2) * μ c * K * Real.exp (-(a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t)) := by positivity
                linarith
              linarith
      have hcoord_neg : ∀ g ∈ ({a' t, b' t, d' t} : Set ℝ), g < 0 := fun g hg =>
        lt_of_le_of_lt (h_b_lt t hbt hAt_pos hq_nonneg g hg) (by linarith)
      have ha_neg : a' t < 0 := hcoord_neg (a' t) (by simp)
      have hb_neg : b' t < 0 := hcoord_neg (b' t) (by simp)
      have hd_neg : d' t < 0 := hcoord_neg (d' t) (by simp)
      linarith
    have hq1_deriv : ∀ t, HasDerivAt (fun s => a s + 2 * b s + d s) (a' t + 2 * b' t + d' t) t :=
      fun t => ((ha t).add ((hb t).const_mul 2)).add (hd t)
    exact not_tendsto_atTop_of_eventually_deriv_neg hq1_deriv (max T₂ T₃) hq1_neg hq1_top

/-! ## Section 4: Strengthened probe divergence `P(t) → -∞` and refutation of MAIS-O87 -/

/-- Algebraic bridge (strengthened Section 6): for any `L ≥ 4`, `k = (L + 1) / 2 ≥ 2`,
    and any lower bound `P = a + k b ≥ -M`, if `R = A - a ≥ R₀`, `S = A + a ≥ S₀`, and `A > 0`,
    then EVERY adjacent logit `ℓ_c` (`1 ≤ c ≤ L`) and `q_c` (`1 ≤ c < L`) is bounded below by
    `A / k - C₀(L, R₀, S₀, M)`. -/
theorem probe_ge_implies_all_adj_large (L : ℕ) (hL : 4 ≤ L) (a b d R₀ S₀ M : ℝ)
    (hM : 0 ≤ M)
    (hA : 0 < d - b)
    (hR : R₀ ≤ (d - b) - a)
    (hS : S₀ ≤ (d - b) + a)
    (hP : -M ≤ a + (((L + 1) / 2 : ℕ) : ℝ) * b) :
    let k : ℕ := (L + 1) / 2
    let A := d - b
    let C₀ := max (|S₀| + M) ((L : ℝ) * (|R₀| + M) + 2 * M)
    (∀ c ∈ Finset.Icc 1 L, A / (k : ℝ) - C₀ ≤ a + ((c - 1 : ℕ) : ℝ) * b + (c : ℝ) * d) ∧
    (∀ c ∈ Finset.Icc 1 (L - 1), A / (k : ℝ) - C₀ ≤ a + ((c + 1 : ℕ) : ℝ) * b + (c : ℝ) * d) := by
  intro k A C₀
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
  set P := a + (k : ℝ) * b
  by_cases hb : 0 ≤ b
  · -- Case b ≥ 0: h = a + d ≥ (A - M) / k + ((k - 1)/k) S₀ ≥ A / k - (|S₀| + M)
    have hkb : (k : ℝ) * b ≤ A + P - S₀ := by
      have : A + a = A + P - (k : ℝ) * b := by ring
      linarith
    have hh_ge : A / (k : ℝ) - (|S₀| + M) ≤ a + d := by
      have h1 : (k : ℝ) * (a + d) = (k : ℝ) * P + (k : ℝ) * A - ((k : ℝ) - 1) * ((k : ℝ) * b) := by
        simp only [P, A]; ring
      have h2 : (k : ℝ) * (a + d) ≥ A + P + ((k : ℝ) - 1) * S₀ := by nlinarith
      have h3 : -|S₀| ≤ S₀ := neg_abs_le S₀
      have h4 : (k : ℝ) * (A / (k : ℝ) - (|S₀| + M)) = A - (k : ℝ) * |S₀| - (k : ℝ) * M := by
        field_simp [hk_pos.ne']
        ring
      nlinarith [abs_nonneg S₀]
    have hd_pos : 0 < d := by linarith
    have hC₀_ge : |S₀| + M ≤ C₀ := le_max_left _ _
    constructor
    · intro c hc
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
      have hcm1 : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : a + d ≤ a + ((c - 1 : ℕ) : ℝ) * b + (c : ℝ) * d := by nlinarith
      linarith
    · intro c hc
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hc).1
      have hcp1 : (0 : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : a + d ≤ a + ((c + 1 : ℕ) : ℝ) * b + (c : ℝ) * d := by nlinarith
      linarith
  · -- Case b < 0: set B = -b > 0
    push Not at hb
    set B := -b
    have hB : 0 < B := by linarith
    have hkB : (k : ℝ) * B ≤ A - P - R₀ := by
      have : A - a = A - P - (k : ℝ) * B := by simp only [P, B, A]; ring
      linarith
    have hD_ge : R₀ - M ≤ b + d := by
      have : b + d = (A - a) + P + ((k : ℝ) - 2) * B := by simp only [P, B, A]; ring
      nlinarith
    have hq1_ge : A / (k : ℝ) - (|R₀| + 2 * M) ≤ a + 2 * b + d := by
      have hq1_id : a + 2 * b + d = P + A + ((k : ℝ) - 3) * B := by simp only [P, B, A]; ring
      have hA_div : A / (k : ℝ) ≤ A / 2 := div_le_div_of_nonneg_left (le_of_lt hA) (by positivity) hk_ge2
      have hR_neg : -|R₀| ≤ R₀ := neg_abs_le R₀
      by_cases hk3 : (3 : ℝ) ≤ (k : ℝ)
      · have hA_le : A / (k : ℝ) ≤ A := by
          rw [div_le_iff₀ hk_pos]; nlinarith
        nlinarith [abs_nonneg R₀]
      · have hk_eq2 : k = 2 := by
          have : ¬ (3 ≤ k) := by
            intro h3; apply hk3; exact_mod_cast h3
          omega
        have hk_real : (k : ℝ) = 2 := by exact_mod_cast hk_eq2
        have h2B : 2 * B ≤ A - P - R₀ := by rw [hk_real] at hkB; exact hkB
        rw [hq1_id, hk_real]
        nlinarith [abs_nonneg R₀]
    have hC₀_ge : (L : ℝ) * (|R₀| + M) + 2 * M ≤ C₀ := le_max_right _ _
    have hq_all : ∀ c ∈ Finset.Icc 1 (L - 1),
        A / (k : ℝ) - C₀ ≤ a + ((c + 1 : ℕ) : ℝ) * b + (c : ℝ) * d := by
      intro c hc
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hcL : c ≤ L - 1 := (Finset.mem_Icc.mp hc).2
      have hqc_id : a + ((c + 1 : ℕ) : ℝ) * b + (c : ℝ) * d
          = (a + 2 * b + d) + ((c - 1 : ℕ) : ℝ) * (b + d) := by
        have h1 : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by
          have : (c - 1) + 1 = c := by omega
          exact_mod_cast this
        have h2 : ((c + 1 : ℕ) : ℝ) = (c : ℝ) + 1 := by push_cast; ring
        rw [h2]; nlinarith [h1]
      have hcm1_le : ((c - 1 : ℕ) : ℝ) ≤ (L : ℝ) - 1 := by
        have : (c - 1) + 1 ≤ L := by omega
        have h' : (((c - 1) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast this
        push_cast at h'; linarith
      have hcm1_nonneg : (0 : ℝ) ≤ ((c - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hD_lb : -(|R₀| + M) ≤ b + d := by linarith [neg_abs_le R₀]
      have hprod : -(((L : ℝ) - 1) * (|R₀| + M)) ≤ ((c - 1 : ℕ) : ℝ) * (b + d) := by
        nlinarith [abs_nonneg R₀]
      rw [hqc_id]
      nlinarith [abs_nonneg R₀]
    refine ⟨?_, hq_all⟩
    intro c hc
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hcL : c ≤ L := (Finset.mem_Icc.mp hc).2
    by_cases hlast : c = L
    · rw [hlast]
      have hLm1 : L - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hqLm1 := hq_all (L - 1) hLm1
      have hℓL_id : a + ((L - 1 : ℕ) : ℝ) * b + (L : ℝ) * d
          = (a + (((L - 1) + 1 : ℕ) : ℝ) * b + ((L - 1 : ℕ) : ℝ) * d) + A := by
        have h1 : ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) := by
          exact_mod_cast (show (L - 1) + 1 = L by omega)
        have h2 : (((L - 1) + 1 : ℕ) : ℝ) = (L : ℝ) := by
          exact_mod_cast (show (L - 1) + 1 = L by omega)
        simp only [A, h2]; nlinarith [h1]
      linarith [hA]
    · have hcmem : c ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨hc1, by omega⟩
      have hqc := hq_all c hcmem
      have hℓ_gt : a + ((c + 1 : ℕ) : ℝ) * b + (c : ℝ) * d
          < a + ((c - 1 : ℕ) : ℝ) * b + (c : ℝ) * d := by
        have hc_cast : ((c - 1 : ℕ) : ℝ) + 2 = ((c + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (c - 1) + 2 = c + 1 by omega)
        nlinarith [hc_cast, hb]
      linarith

/-- **Main Theorem (Strengthened MAIS-O87)**: Under the monotone bounds `A → +∞`, `R ≥ R₀`,
    `S ≥ S₀`, the adjacent-logit dichotomy (Lemma 1), and the exclusion of all-`+∞` adjacent
    logits (Lemma 2), the probe logit `P(t) = a(t) + ⌈L/2⌉ b(t)` diverges to `-∞`, hence
    `σ(P(t)) → 0` as `t → +∞`. -/
theorem probe_logit_tendsto_atBot (L : ℕ) (hL : 4 ≤ L)
    (a b d : ℝ → ℝ) (R₀ S₀ : ℝ)
    (hA_top : Tendsto (fun t => d t - b t) atTop atTop)
    (hR : ∀ t ≥ 0, R₀ ≤ (d t - b t) - a t)
    (hS : ∀ t ≥ 0, S₀ ≤ (d t - b t) + a t)
    (hℓ_dich : ∀ c ∈ Finset.Icc 1 L,
      Tendsto (fun t => a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop ∨
      Tendsto (fun t => a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atBot)
    (hq_dich : ∀ c ∈ Finset.Icc 1 (L - 1),
      Tendsto (fun t => a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop ∨
      Tendsto (fun t => a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atBot)
    (h_excl : ¬ ((∀ c ∈ Finset.Icc 1 L,
        Tendsto (fun t => a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop) ∧
      (∀ c ∈ Finset.Icc 1 (L - 1),
        Tendsto (fun t => a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop))) :
    Tendsto (fun t => a t + (((L + 1) / 2 : ℕ) : ℝ) * b t) atTop atBot := by
  rw [tendsto_atBot]
  intro M_raw
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  set M : ℝ := max (-M_raw) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hfreq : ∀ T : ℝ, ∃ t ≥ T, -M ≤ a t + (((L + 1) / 2 : ℕ) : ℝ) * b t := by
    intro T
    rcases hnot T with ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    have : -M ≤ M_raw := by
      have : -M_raw ≤ M := le_max_left _ _
      linarith
    linarith
  set k : ℕ := (L + 1) / 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 2 ≤ k := by dsimp [k]; omega
    exact_mod_cast (show 0 < k by omega)
  set C₀ : ℝ := max (|S₀| + M) ((L : ℝ) * (|R₀| + M) + 2 * M)
  have hall_ℓ : ∀ c ∈ Finset.Icc 1 L,
      Tendsto (fun t => a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop := by
    intro c hc
    rcases hℓ_dich c hc with htop | hbot
    · exact htop
    · exfalso
      rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp hA_top) ((k : ℝ) * (C₀ + 1))) with ⟨T₁, hT₁⟩
      rcases Filter.eventually_atTop.mp ((tendsto_atBot.mp hbot) 0) with ⟨T₂, hT₂⟩
      rcases hfreq (max 0 (max T₁ T₂)) with ⟨t, ht, hPt⟩
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have ht1 : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have ht2 : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have hAt : (k : ℝ) * (C₀ + 1) ≤ d t - b t := hT₁ t ht1
      have hC₀_nonneg : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
      have hAt_pos : 0 < d t - b t := by nlinarith
      have hbd := (probe_ge_implies_all_adj_large L hL (a t) (b t) (d t) R₀ S₀ M hM
        hAt_pos (hR t ht0) (hS t ht0) hPt).1 c hc
      have h1 : 1 ≤ (d t - b t) / (k : ℝ) - C₀ := by
        have : C₀ + 1 ≤ (d t - b t) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
        linarith
      have hle0 : a t + ((c - 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t ≤ 0 := hT₂ t ht2
      linarith
  have hall_q : ∀ c ∈ Finset.Icc 1 (L - 1),
      Tendsto (fun t => a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t) atTop atTop := by
    intro c hc
    rcases hq_dich c hc with htop | hbot
    · exact htop
    · exfalso
      rcases Filter.eventually_atTop.mp ((tendsto_atTop.mp hA_top) ((k : ℝ) * (C₀ + 1))) with ⟨T₁, hT₁⟩
      rcases Filter.eventually_atTop.mp ((tendsto_atBot.mp hbot) 0) with ⟨T₂, hT₂⟩
      rcases hfreq (max 0 (max T₁ T₂)) with ⟨t, ht, hPt⟩
      have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
      have ht1 : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
      have ht2 : T₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
      have hAt : (k : ℝ) * (C₀ + 1) ≤ d t - b t := hT₁ t ht1
      have hC₀_nonneg : 0 ≤ C₀ := le_trans (by positivity) (le_max_left _ _)
      have hAt_pos : 0 < d t - b t := by nlinarith
      have hbd := (probe_ge_implies_all_adj_large L hL (a t) (b t) (d t) R₀ S₀ M hM
        hAt_pos (hR t ht0) (hS t ht0) hPt).2 c hc
      have h1 : 1 ≤ (d t - b t) / (k : ℝ) - C₀ := by
        have : C₀ + 1 ≤ (d t - b t) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr (by linarith)
        linarith
      have hle0 : a t + ((c + 1 : ℕ) : ℝ) * b t + (c : ℝ) * d t ≤ 0 := hT₂ t ht2
      linarith
  exact h_excl ⟨hall_ℓ, hall_q⟩

/-- Corollary 1: the probe probability `σ(P(t))` tends to `0` (deterministic intended action). -/
theorem probe_policy_tendsto_zero {P : ℝ → ℝ} (hP : Tendsto P atTop atBot) :
    Tendsto (fun t => logistic (P t)) atTop (nhds 0) := by
  unfold logistic
  have hneg : Tendsto (fun t => -P t) atTop atTop := tendsto_neg_atBot_atTop.comp hP
  have hexp : Tendsto (fun t => 1 + Real.exp (-P t)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp hneg)
  exact tendsto_inv_atTop_zero.comp hexp

/-- Corollary 2 (Negative answer to MAIS-O87): for ANY finite measure `ν` (in particular any
    probability law `N(0, σ² I₃)` on initializations), if `P ω t → -∞` for every `ω`, then
    the misgeneralization probability `ν.real {ω | 0 < P ω t} → 0` as `t → +∞`. -/
theorem misgen_prob_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (P : Ω → ℝ → ℝ)
    (hmeas : ∀ t : ℝ, MeasurableSet {ω : Ω | 0 < P ω t})
    (hbot : ∀ ω : Ω, Tendsto (P ω) atTop atBot) :
    Tendsto (fun t : ℝ => ν.real {ω : Ω | 0 < P ω t}) atTop (nhds 0) := by
  have heq : ∀ t : ℝ, ν.real {ω : Ω | 0 < P ω t} =
      ∫ ω, Set.indicator {ω : Ω | 0 < P ω t} (1 : Ω → ℝ) ω ∂ν := by
    intro t
    exact (integral_indicator_one (hmeas t)).symm
  simp_rw [heq]
  have hzero : nhds (0 : ℝ) = nhds (∫ _ : Ω, (0 : ℝ) ∂ν) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun t =>
      (measurable_const.indicator (hmeas t)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t =>
      Filter.Eventually.of_forall fun ω => by
        by_cases h : 0 < P ω t
        · simp [Set.indicator, h]
        · simp [Set.indicator, h]
  · exact integrable_const (1 : ℝ)
  · exact Filter.Eventually.of_forall fun ω => by
      have hev : ∀ᶠ t in atTop, P ω t ≤ 0 := (tendsto_atBot.mp (hbot ω)) 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with t ht
      have hnot : ¬ (0 < P ω t) := not_lt_of_ge ht
      simp [Set.indicator, hnot]

#print axioms failed_path_left_steps_ge
#print axioms failed_path_left_steps_ge_three
#print axioms failed_path_c_eq_one_all_left
#print axioms bellmanV_mono_below
#print axioms bellmanV_anti_above
#print axioms bellmanV_avoid_below
#print axioms bellmanV_avoid_above
#print axioms monotone_combinations
#print axioms adj_logit_dichotomy
#print axioms exclusion_lemma
#print axioms probe_ge_implies_all_adj_large
#print axioms probe_logit_tendsto_atBot
#print axioms probe_policy_tendsto_zero
#print axioms misgen_prob_tendsto_zero

end
end LinearPolicyGradientO87

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAIS-O32: Selector comparisons, multi-tape marked draws, multi-anchor resolution,
# and graph-exponent combinatorics.

Prepared by Seinari's AI-assisted research group (Talya and Sara).
All theorems are verified with `--trust=0`, zero proof holes, and standard axioms.
-/

namespace Selector

noncomputable def value : List ℕ → ℝ → ℝ
  | [], _ => 0
  | d :: ds, t => (d : ℝ) + t * value ds t

/-- The digit below a positive real, including exact integers. -/
theorem digit (x : ℝ) (hx : 0 < x) : ∃ d : ℕ, (d : ℝ) < x ∧ x ≤ (d : ℝ) + 1 := by
  have h : 0 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
  refine ⟨⌈x⌉₊ - 1, Nat.lt_ceil.mp (Nat.sub_lt h (by decide)), ?_⟩
  have he : ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h
  rw [he]
  exact Nat.le_ceil x

/-- A strict expansion: the first digit is less than x, every later digit is bounded by D. -/
theorem expand (N D : ℕ) (u : ℝ) (hu : 0 < u) (hd : 1 ≤ u * D)
    (x : ℝ) (hx : 0 < x) :
    ∃ (d : ℕ) (ds : List ℕ), (d : ℝ) < x ∧ ds.length = N ∧ (∀ e ∈ ds, e ≤ D) ∧
      0 < x - value (d :: ds) u ∧ x - value (d :: ds) u ≤ u^N := by
  induction N generalizing x with
  | zero =>
    obtain ⟨d, h, h'⟩ := digit x hx
    refine ⟨d, [], h, rfl, by simp, ?_, ?_⟩ <;> simp only [value, mul_zero, add_zero, pow_zero] <;> linarith
  | succ n ih =>
    obtain ⟨d, h, h'⟩ := digit x hx
    have hp : 0 < (x - d) / u := div_pos (sub_pos.mpr h) hu
    have hD : (x - d) / u ≤ D := (div_le_iff₀ hu).mpr (by nlinarith)
    obtain ⟨e, es, he, hl, hds, h₁, h₂⟩ := ih _ hp
    have heD : e ≤ D := by exact_mod_cast (he.trans_le hD).le
    refine ⟨d, e :: es, h, by simp [hl], by simpa using And.intro heD hds, ?_, ?_⟩
    · have hh := mul_pos hu h₁
      rw [mul_sub, mul_div_cancel₀ _ hu.ne'] at hh
      rw [value]
      linarith
    · have hh := mul_le_mul_of_nonneg_left h₂ hu.le
      rw [mul_sub, mul_div_cancel₀ _ hu.ne'] at hh
      rw [value, pow_succ']
      linarith

theorem nonneg (ds : List ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ value ds u := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih => rw [value]; positivity

theorem mono (ds : List ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : value ds u ≤ value ds v := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [value, value]
    exact add_le_add_right (mul_le_mul h ih (nonneg ds hu) (hu.trans h)) _

/-- Geometric-series bounds in invariant form: B ≥ D/(1-u), C ≥ B/(1-u). -/
theorem bounds (ds : List ℕ) (D : ℕ) (u v B C : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : D + u*B ≤ B) (hc : B + u*C ≤ C)
    (ha : ∀ e ∈ ds, e ≤ D) :
    value ds u ≤ B ∧ value ds u - value ds v ≤ (u-v)*C := by
  induction ds with
  | nil => simpa [value] using And.intro hB (mul_nonneg (sub_nonneg.mpr hvu) hC)
  | cons d ds ih =>
    have hu := hv.trans hvu
    obtain ⟨hd, ht⟩ : d ≤ D ∧ ∀ e ∈ ds, e ≤ D := by simpa using ha
    obtain ⟨i, j⟩ := ih ht
    have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
    constructor
    · rw [value]
      exact (add_le_add hd' (mul_le_mul_of_nonneg_left i hu)).trans hb
    · rw [value, value]
      have hi := mul_le_mul_of_nonneg_left i (sub_nonneg.mpr hvu)
      have hj := mul_le_mul_of_nonneg_left j hv
      have hc' := mul_le_mul_of_nonneg_left (show B + v*C ≤ C by nlinarith) (sub_nonneg.mpr hvu)
      linarith

/-- Taking the common selector mass out preserves the direction of optimality. -/
theorem compare (w K F y : ℝ) (hw : 0 < w) (h : w*(K-y) ≤ w*(K-F)) : F ≤ y := by
  linarith [le_of_mul_le_mul_left h hw]

/-- If all strict digit tests are respected, the measured target can drop by at most
one mesh plus the anchor drift times C. Here M scales the target before digitization. -/
theorem transfer (N D : ℕ) (u v B C M y z : ℝ) (hu : 0 < u) (hv : 0 ≤ v)
    (hd : 1 ≤ u * D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : D + u*B ≤ B) (hc : B + u*C ≤ C)
    (hm : 0 < M) (hy : 0 < y) (hy' : y ≤ 1)
    (test : ∀ (d : ℕ) (ds : List ℕ), (d : ℝ) < M → ds.length = N → (∀ e ∈ ds, e ≤ D) →
      value (d :: ds) u < M*y → value (d :: ds) v ≤ M*z) :
    M*(y-z) ≤ u^N + max (u-v) 0 * C := by
  obtain ⟨d, ds, hd₀, hl, ha, h₁, h₂⟩ := expand N D u hu hd _ (mul_pos hm hy)
  have ht := test d ds (hd₀.trans_le (by nlinarith)) hl ha (by linarith)
  rcases le_total v u with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    obtain ⟨i, j⟩ := bounds ds D u v B C hv h hB hC hb hc ha
    have hi := mul_le_mul_of_nonneg_left i (sub_nonneg.mpr h)
    have hj := mul_le_mul_of_nonneg_left j hv
    have hc' := mul_le_mul_of_nonneg_left (show B + v*C ≤ C by nlinarith) (sub_nonneg.mpr h)
    rw [value] at ht h₂
    linarith
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith [mono (d :: ds) hu.le h]

/-- Apply transfer to the anchor and then to any other target. -/
theorem absorb (u v y z M C R : ℝ) (hm : 0 < M) (hc : 2*C ≤ M) (hr : 0 ≤ R)
    (anchor : M*(u-v) ≤ R + max (u-v) 0 * C)
    (target : M*(y-z) ≤ R + max (u-v) 0 * C) : y-z ≤ 2*R/M := by
  apply (le_div_iff₀ hm).mpr
  rcases le_total v u with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)] at anchor target
    linarith [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h)]
  · rw [max_eq_right (sub_nonpos.mpr h)] at target
    linarith

/-- A query family for one target and the fixed anchor, expressed as forced branch comparisons. -/
def Respects (N D : ℕ) (u v M y z : ℝ) : Prop :=
  ∀ (d : ℕ) (ds : List ℕ), (d : ℝ) < M → ds.length = N → (∀ e ∈ ds, e ≤ D) →
    value (d :: ds) u < M*y → value (d :: ds) v ≤ M*z

/-- Two-sided resolution, including boundary targets. -/
theorem resolution (N D : ℕ) (u v B C M y z : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hu' : u ≤ 1)
    (hd : 1 ≤ u * D) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : D + u*B ≤ B) (hc : B + u*C ≤ C)
    (hm : 0 < M) (hl : 2*C ≤ M) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (a : Respects N D u v M u v) (t : Respects N D u v M y z)
    (c : Respects N D u v M (1-y) (1-z)) : |y-z| ≤ 2*u^N/M := by
  have anchor := transfer N D u v B C M u v hu hv hd hB hC hb hc hm hu hu' a
  have oneSide : ∀ x w : ℝ, 0 ≤ w → x ≤ 1 → Respects N D u v M x w → x-w ≤ 2*u^N/M := by
    intro x w hw hx test
    rcases lt_or_ge 0 x with xp|xn
    · exact absorb u v x w M C (u^N) hm hl (by positivity) anchor
        (transfer N D u v B C M x w hu hv hd hB hC hb hc hm xp hx test)
    · exact (sub_nonpos.mpr (xn.trans hw)).trans (by positivity)
  exact abs_le.mpr ⟨by linarith [oneSide (1-y) (1-z) (by linarith) (by linarith) c],
    oneSide y z hz hy' t⟩

/-- Decision trees for active attempts. Success can occur on a hit; the strategy on a
miss may depend on all previous outcomes. An unattempted suffix is allowed. -/
inductive Attempt : ℕ → Type where
  | stop {n : ℕ} : Attempt n
  | draw {n : ℕ} (hit miss : Attempt n) : Attempt (n+1)
  | win {n : ℕ} : Attempt n → Attempt (n+1)

noncomputable def failure (v : ℝ) : {n : ℕ} → Attempt n → ℝ
  | _, .stop => 1
  | _, .draw hit miss => (1-v) * failure v hit + v * failure v miss
  | _, .win miss => v * failure v miss

/-- Marked draws bound the success probability even with early stopping or overlap. -/
theorem failure_bound {n : ℕ} (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 1) (t : Attempt n) :
    v^n ≤ failure v t := by
  induction t with
  | stop => exact pow_le_one₀ hv hv'
  | draw hit miss ih im =>
    rw [failure, pow_succ']
    exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hv') ((pow_nonneg hv _).trans ih))
      (mul_le_mul_of_nonneg_left im hv)
  | win miss im => rw [failure, pow_succ']; exact mul_le_mul_of_nonneg_left im hv

def allAttempts : (n : ℕ) → Attempt n
  | 0 => .stop
  | n+1 => .win (allAttempts n)

theorem attainable (n : ℕ) (v : ℝ) : failure v (allAttempts n) = v^n := by
  induction n with
  | zero => simp [allAttempts, failure]
  | succ n ih => rw [allAttempts, failure, ih, pow_succ']

end Selector

/-!
## Multi-tape marked draws (cycle continuations and multi-tape escape-winning chains)
-/
namespace MultiTape

open Finset

/-- Adaptive decision trees over `t` independent tapes with per-tape draw budgets `rem`. -/
inductive MultiAttempt (t : ℕ) : (Fin t → ℕ) → Type where
  | stop {rem : Fin t → ℕ} : MultiAttempt t rem
  | draw {rem : Fin t → ℕ} (i : Fin t) (h : 0 < rem i)
      (hit miss : MultiAttempt t (Function.update rem i (rem i - 1))) : MultiAttempt t rem
  | win {rem : Fin t → ℕ} (i : Fin t) (h : 0 < rem i)
      (miss : MultiAttempt t (Function.update rem i (rem i - 1))) : MultiAttempt t rem

noncomputable def multiFailure {t : ℕ} (v : Fin t → ℝ) : {rem : Fin t → ℕ} → MultiAttempt t rem → ℝ
  | _, .stop => 1
  | _, .draw i _ hit miss => (1 - v i) * multiFailure v hit + v i * multiFailure v miss
  | _, .win i _ miss => v i * multiFailure v miss

lemma prod_pow_update {t : ℕ} (v : Fin t → ℝ) (rem : Fin t → ℕ) (i : Fin t) (h : 0 < rem i) :
    ∏ j : Fin t, v j ^ rem j = v i * ∏ j : Fin t, v j ^ Function.update rem i (rem i - 1) j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => v j ^ rem j) (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => v j ^ Function.update rem i (rem i - 1) j)
    (Finset.mem_univ i)]
  have hpow : v i ^ rem i = v i * v i ^ (rem i - 1) := by
    have : rem i = (rem i - 1) + 1 := (Nat.sub_add_cancel h).symm
    conv_lhs => rw [this, pow_succ']
  have hprod : ∏ j ∈ Finset.univ.erase i, v j ^ rem j =
      ∏ j ∈ Finset.univ.erase i, v j ^ Function.update rem i (rem i - 1) j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hne]
  simp only [Function.update_self]
  rw [hpow, hprod, mul_assoc]

/-- Multi-tape marked-draw lower bound: even with adaptive interleaving across tapes,
early stopping, and overlapping blocks, failure probability is at least `∏ i, (v i)^(rem i)`. -/
theorem multi_failure_bound {t : ℕ} (v : Fin t → ℝ)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1)
    {rem : Fin t → ℕ} (tr : MultiAttempt t rem) :
    ∏ i : Fin t, v i ^ rem i ≤ multiFailure v tr := by
  induction tr with
  | @stop rem =>
    rw [multiFailure]
    exact Finset.prod_le_one (fun i _ => pow_nonneg (hv0 i) _) (fun i _ => pow_le_one₀ (hv0 i) (hv1 i))
  | @draw rem i h hit miss ih im =>
    rw [multiFailure, prod_pow_update v rem i h]
    have h1 : 0 ≤ (1 - v i) * multiFailure v hit := by
      have hpos : 0 ≤ ∏ j : Fin t, v j ^ Function.update rem i (rem i - 1) j :=
        Finset.prod_nonneg (fun j _ => pow_nonneg (hv0 j) _)
      exact mul_nonneg (sub_nonneg.mpr (hv1 i)) (hpos.trans ih)
    exact le_add_of_nonneg_of_le h1 (mul_le_mul_of_nonneg_left im (hv0 i))
  | @win rem i h miss im =>
    rw [multiFailure, prod_pow_update v rem i h]
    exact mul_le_mul_of_nonneg_left im (hv0 i)

lemma multiFailure_cast {t : ℕ} (v : Fin t → ℝ) {r1 r2 : Fin t → ℕ} (h : r1 = r2)
    (tr : MultiAttempt t r1) :
    multiFailure v (h ▸ tr) = multiFailure v tr := by
  subst h; rfl

/-- Exhausting a single tape `i` for `k` draws from an initial continuation. -/
def exhaustOne {t : ℕ} (i : Fin t) :
    (k : ℕ) → (base : Fin t → ℕ) → MultiAttempt t base →
      MultiAttempt t (Function.update base i (base i + k))
  | 0, base, cont =>
    have h0 : base = Function.update base i (base i + 0) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    h0 ▸ cont
  | k + 1, base, cont =>
    have hpos : 0 < Function.update base i (base i + (k + 1)) i := by simp
    have hupd : Function.update base i (base i + k) =
        Function.update (Function.update base i (base i + (k + 1))) i
          (Function.update base i (base i + (k + 1)) i - 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    MultiAttempt.win i hpos (hupd ▸ exhaustOne i k base cont)

theorem multi_attainable_step {t : ℕ} (v : Fin t → ℝ) (i : Fin t) (k : ℕ)
    (base : Fin t → ℕ) (cont : MultiAttempt t base) :
    multiFailure v (exhaustOne i k base cont) = v i ^ k * multiFailure v cont := by
  induction k with
  | zero =>
    unfold exhaustOne
    rw [multiFailure_cast, pow_zero, one_mul]
  | succ k ih =>
    unfold exhaustOne
    rw [multiFailure, multiFailure_cast, ih, pow_succ', mul_assoc]

/-- Cycle specialization: `j` attempts on a cycle of `g` distinct pairs yield failure ≥ `(∏ v)^j`. -/
theorem cycle_failure_bound {g : ℕ} (v : Fin g → ℝ)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) (j : ℕ)
    (tr : MultiAttempt g (fun _ => j)) :
    (∏ i : Fin g, v i) ^ j ≤ multiFailure v tr := by
  rw [← Finset.prod_pow]
  exact multi_failure_bound v hv0 hv1 tr

end MultiTape

/-!
## Multi-anchor, multi-scale selector resolution
-/
namespace MultiScale

open Finset

/-- Evaluation of a monomial `∏ i, z_i ^ a_i`. -/
noncomputable def monoVal {t : ℕ} (a : Fin t → ℕ) (z : Fin t → ℝ) : ℝ :=
  ∏ i : Fin t, z i ^ a i

/-- Evaluation of a digit list against a list of monomial scales `scales`, with leading integer `d`. -/
noncomputable def scaleVal {t : ℕ} : List (Fin t → ℕ) → List ℕ → (Fin t → ℝ) → ℝ
  | [], _, _ => 0
  | _, [], _ => 0
  | a :: as, e :: es, z => (e : ℝ) * monoVal a z + scaleVal as es z

lemma pow_sub_le_mul {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (h : y ≤ x) (n : ℕ) :
    x ^ n - y ^ n ≤ (n : ℝ) * x ^ (n - 1) * (x - y) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have h1 : x ^ (m + 2) - y ^ (m + 2) =
          x * (x ^ (m + 1) - y ^ (m + 1)) + (x - y) * y ^ (m + 1) := by ring
      rw [h1]
      have h2 : y ^ (m + 1) ≤ x ^ (m + 1) := pow_le_pow_left₀ hy h _
      have h3 : (x - y) * y ^ (m + 1) ≤ (x - y) * x ^ (m + 1) :=
        mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)
      have h4 : x * (x ^ (m + 1) - y ^ (m + 1)) ≤ x * (((m + 1 : ℕ) : ℝ) * x ^ m * (x - y)) :=
        mul_le_mul_of_nonneg_left ih hx.le
      have h5 : x * (((m + 1 : ℕ) : ℝ) * x ^ m * (x - y)) + (x - y) * x ^ (m + 1) =
          ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) * (x - y) := by
        push_cast; rw [pow_succ']; ring
      simpa only [Nat.add_sub_cancel] using (add_le_add h4 h3).trans_eq h5

/-- Global perturbation bound for a single monomial on `[0, 1]^t`:
`∏ u_i^{a_i} - ∏ v_i^{a_i} ≤ (∑ a_i / u_i) * (∏ u_i^{a_i}) * Δ` whenever `u_i - v_i ≤ Δ`. -/
theorem mono_diff_bound {t : ℕ} (a : Fin t → ℕ) (u v : Fin t → ℝ) (Δ : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) (hΔ : 0 ≤ Δ) (hd : ∀ i, u i - v i ≤ Δ) :
    monoVal a u - monoVal a v ≤ (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u * Δ := by
  -- Clamp `w i = min (u i) (v i)`: then `0 ≤ w i ≤ u i`, `w i ≤ v i`, and `u i - w i ≤ Δ`.
  let w : Fin t → ℝ := fun i => min (u i) (v i)
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_min (hu i).le (hv i)
  have hwu : ∀ i, w i ≤ u i := fun i => min_le_left _ _
  have hwv : ∀ i, w i ≤ v i := fun i => min_le_right _ _
  have hwd : ∀ i, u i - w i ≤ Δ := fun i => by
    dsimp [w]
    rcases le_total (u i) (v i) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; exact hd i
  have hmv : monoVal a w ≤ monoVal a v :=
    Finset.prod_le_prod (fun i _ => pow_nonneg (hw0 i) _)
      (fun i _ => pow_le_pow_left₀ (hw0 i) (hwv i) _)
  -- Prove the bound for `(u, w)` over any `s : Finset (Fin t)` by Finset induction.
  suffices hgen : ∀ s : Finset (Fin t),
      (∏ i ∈ s, u i ^ a i) - (∏ i ∈ s, w i ^ a i) ≤
        (∑ i ∈ s, (a i : ℝ) / u i) * (∏ i ∈ s, u i ^ a i) * Δ by
    have h0 := hgen Finset.univ
    unfold monoVal at *
    linarith
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hsplit : u j ^ a j * (∏ i ∈ s, u i ^ a i) - w j ^ a j * (∏ i ∈ s, w i ^ a i) =
        (u j ^ a j - w j ^ a j) * (∏ i ∈ s, u i ^ a i) +
        w j ^ a j * ((∏ i ∈ s, u i ^ a i) - (∏ i ∈ s, w i ^ a i)) := by ring
    rw [hsplit]
    have hPu : 0 ≤ ∏ i ∈ s, u i ^ a i := Finset.prod_nonneg (fun i _ => pow_nonneg (hu i).le _)
    have hterm1 : (u j ^ a j - w j ^ a j) * (∏ i ∈ s, u i ^ a i) ≤
        ((a j : ℝ) / u j) * (u j ^ a j * (∏ i ∈ s, u i ^ a i)) * Δ := by
      have hp := pow_sub_le_mul (hu j) (hw0 j) (hwu j) (a j)
      have hp' : u j ^ a j - w j ^ a j ≤ ((a j : ℝ) / u j) * u j ^ a j * Δ := by
        cases h : a j with
        | zero => simp
        | succ m =>
          have hpow : (u j) ^ (m + 1) / u j = u j ^ m := by
            rw [pow_succ', mul_div_cancel_left₀ _ (hu j).ne']
          have hmul : (((m + 1 : ℕ) : ℝ) / u j) * u j ^ (m + 1) =
              ((m + 1 : ℕ) : ℝ) * u j ^ m := by
            rw [div_mul_eq_mul_div, mul_div_assoc, hpow]
          rw [hmul]
          have hp2 : u j ^ (m + 1) - w j ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * u j ^ m * (u j - w j) := by
            simpa [h] using hp
          exact hp2.trans (mul_le_mul_of_nonneg_left (hwd j)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hu j).le _)))
      have hmul2 := mul_le_mul_of_nonneg_right hp' hPu
      linarith
    have hterm2 : w j ^ a j * ((∏ i ∈ s, u i ^ a i) - (∏ i ∈ s, w i ^ a i)) ≤
        (∑ i ∈ s, (a i : ℝ) / u i) * (u j ^ a j * (∏ i ∈ s, u i ^ a i)) * Δ := by
      have hwpow : w j ^ a j ≤ u j ^ a j := pow_le_pow_left₀ (hw0 j) (hwu j) _
      have hsum_nn : 0 ≤ (∑ i ∈ s, (a i : ℝ) / u i) * (∏ i ∈ s, u i ^ a i) * Δ := by
        apply mul_nonneg
        · exact mul_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (hu i).le)) hPu
        · exact hΔ
      have hstep1 : w j ^ a j * ((∏ i ∈ s, u i ^ a i) - (∏ i ∈ s, w i ^ a i)) ≤
          w j ^ a j * ((∑ i ∈ s, (a i : ℝ) / u i) * (∏ i ∈ s, u i ^ a i) * Δ) :=
        mul_le_mul_of_nonneg_left ih (pow_nonneg (hw0 j) _)
      have hstep2 : w j ^ a j * ((∑ i ∈ s, (a i : ℝ) / u i) * (∏ i ∈ s, u i ^ a i) * Δ) ≤
          u j ^ a j * ((∑ i ∈ s, (a i : ℝ) / u i) * (∏ i ∈ s, u i ^ a i) * Δ) :=
        mul_le_mul_of_nonneg_right hwpow hsum_nn
      linarith
    linarith

/-- Perturbation bound for a digit sum over arbitrary monomial scales. -/
theorem scaleVal_diff_bound {t : ℕ} (scales : List (Fin t → ℕ)) (ds : List ℕ) (D : ℕ)
    (u v : Fin t → ℝ) (Δ : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) (hΔ : 0 ≤ Δ) (hd : ∀ i, u i - v i ≤ Δ)
    (hlen : ds.length = scales.length) (hD : ∀ e ∈ ds, e ≤ D) :
    scaleVal scales ds u - scaleVal scales ds v ≤
      (D : ℝ) * (scales.map (fun a => (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u)).sum * Δ := by
  induction scales generalizing ds with
  | nil =>
    cases ds with
    | nil => simp [scaleVal]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ds with
    | nil => simp at hlen
    | cons e es =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have heD : (e : ℝ) ≤ D := by exact_mod_cast hD e (by simp)
      have hesD : ∀ x ∈ es, x ≤ D := fun x hx => hD x (by simp [hx])
      have htail := ih es hlen hesD
      have hhead := mono_diff_bound a u v Δ hu hv hΔ hd
      have hnn : 0 ≤ (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u * Δ := by
        apply mul_nonneg
        · exact mul_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (hu i).le))
            (Finset.prod_nonneg (fun i _ => pow_nonneg (hu i).le _))
        · exact hΔ
      have h1 : (e : ℝ) * monoVal a u - (e : ℝ) * monoVal a v ≤
          (D : ℝ) * ((∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u) * Δ := by
        have hm1 : (e : ℝ) * (monoVal a u - monoVal a v) ≤
            (e : ℝ) * ((∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u * Δ) :=
          mul_le_mul_of_nonneg_left hhead (Nat.cast_nonneg e)
        have hm2 : (e : ℝ) * ((∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u * Δ) ≤
            (D : ℝ) * ((∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u * Δ) :=
          mul_le_mul_of_nonneg_right heD hnn
        linarith
      simp only [scaleVal, List.map_cons, List.sum_cons]
      linarith

/-- Step-ratio condition for a list of positive scales starting from `prev`. -/
def ValidScales (D : ℕ) : ℝ → List ℝ → Prop
  | _, [] => True
  | prev, s :: ss => 0 < s ∧ prev ≤ s * (D : ℝ) ∧ ValidScales D s ss

/-- Terminal scale (mesh) of a list of scales starting from `prev`. -/
def lastScale : ℝ → List ℝ → ℝ
  | prev, [] => prev
  | _, s :: ss => lastScale s ss

/-- Strict greedy digitization against any valid list of positive scales. -/
theorem greedy_expand (D : ℕ) (prev : ℝ) (ss : List ℝ) (hp : 0 < prev) (hv : ValidScales D prev ss)
    (x : ℝ) (hx : 0 < x) (hxle : x ≤ prev) :
    ∃ ds : List ℕ, ds.length = ss.length ∧ (∀ e ∈ ds, e ≤ D) ∧
      0 < x - (List.zipWith (fun (e : ℕ) (s : ℝ) => (e : ℝ) * s) ds ss).sum ∧
      x - (List.zipWith (fun (e : ℕ) (s : ℝ) => (e : ℝ) * s) ds ss).sum ≤ lastScale prev ss := by
  induction ss generalizing prev x with
  | nil =>
    exact ⟨[], rfl, by simp, by simpa using hx, by simpa [lastScale] using hxle⟩
  | cons s ss ih =>
    obtain ⟨hs, hrat, hvt⟩ := hv
    have hxdiv : 0 < x / s := div_pos hx hs
    obtain ⟨e, he1, he2⟩ := Selector.digit (x / s) hxdiv
    have heD : e ≤ D := by
      have hxs : x / s ≤ (D : ℝ) := (div_le_iff₀ hs).mpr (hxle.trans (by linarith))
      exact_mod_cast (he1.trans_le hxs).le
    have hrem_pos : 0 < x - (e : ℝ) * s := by
      have := (lt_div_iff₀ hs).mp he1; linarith
    have hrem_le : x - (e : ℝ) * s ≤ s := by
      have := (div_le_iff₀ hs).mp he2; linarith
    obtain ⟨es, hlen, hesD, hpos, hle⟩ := ih s hs hvt (x - (e : ℝ) * s) hrem_pos hrem_le
    refine ⟨e :: es, by simp [hlen], by simpa using And.intro heD hesD, ?_, ?_⟩
    · simp only [List.zipWith_cons_cons, List.sum_cons]; linarith
    · simp only [List.zipWith_cons_cons, List.sum_cons, lastScale]; linarith

lemma scaleVal_eq_zipWith {t : ℕ} (scales : List (Fin t → ℕ)) (ds : List ℕ) (z : Fin t → ℝ) :
    scaleVal scales ds z =
      (List.zipWith (fun (e : ℕ) (s : ℝ) => (e : ℝ) * s) ds (scales.map (fun a => monoVal a z))).sum := by
  induction scales generalizing ds with
  | nil => simp [scaleVal]
  | cons a as ih =>
    cases ds with
    | nil => simp [scaleVal]
    | cons e es => simp [scaleVal, ih]

/-- Multi-anchor query family: forced branch comparisons for a fixed scale list. -/
def RespectsScales {t : ℕ} (scales : List (Fin t → ℕ)) (D : ℕ)
    (u v : Fin t → ℝ) (M y z : ℝ) : Prop :=
  ∀ (d : ℕ) (ds : List ℕ), (d : ℝ) < M → ds.length = scales.length → (∀ e ∈ ds, e ≤ D) →
    (d : ℝ) + scaleVal scales ds u < M * y → (d : ℝ) + scaleVal scales ds v ≤ M * z

/-- Transfer lemma for arbitrary multi-anchor monomial scales. -/
theorem multi_transfer {t : ℕ} (scales : List (Fin t → ℕ)) (D : ℕ)
    (u v : Fin t → ℝ) (C M y z Δ : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 ≤ v i) (hΔ : 0 ≤ Δ) (hd : ∀ i, u i - v i ≤ Δ)
    (hvalid : ValidScales D 1 (scales.map (fun a => monoVal a u)))
    (hC : (D : ℝ) * (scales.map (fun a => (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u)).sum ≤ C)
    (hm : 0 < M) (hy : 0 < y) (hy' : y ≤ 1)
    (test : RespectsScales scales D u v M y z) :
    M * (y - z) ≤ lastScale 1 (scales.map (fun a => monoVal a u)) + Δ * C := by
  obtain ⟨d, hd1, hd2⟩ := Selector.digit (M * y) (mul_pos hm hy)
  have hrem_pos : 0 < M * y - (d : ℝ) := sub_pos.mpr hd1
  have hrem_le : M * y - (d : ℝ) ≤ 1 := by linarith
  obtain ⟨ds, hlen, hdsD, hpos, hle⟩ :=
    greedy_expand D 1 (scales.map (fun a => monoVal a u)) one_pos hvalid (M * y - (d : ℝ)) hrem_pos hrem_le
  rw [List.length_map] at hlen
  rw [← scaleVal_eq_zipWith] at hpos hle
  have hdM : (d : ℝ) < M := hd1.trans_le (by nlinarith)
  have ht := test d ds hdM hlen hdsD (by linarith)
  have hdiff := scaleVal_diff_bound scales ds D u v Δ hu hv hΔ hd hlen hdsD
  have hC' : (D : ℝ) * (scales.map (fun a => (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u)).sum * Δ ≤
      Δ * C := by
    have := mul_le_mul_of_nonneg_right hC hΔ
    linarith
  linarith

/-- Full two-sided multi-anchor, multi-scale resolution theorem.
If all `t` anchor queries plus target `y` and complement `1 - y` are respected and `2 * C ≤ M`,
then `|y - z| ≤ 2 * R / M` where `R` is the terminal scale mesh. -/
theorem multi_resolution {t : ℕ} (scales : List (Fin t → ℕ)) (D : ℕ)
    (u v : Fin t → ℝ) (C M y z : ℝ)
    (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hvalid : ValidScales D 1 (scales.map (fun a => monoVal a u)))
    (hC : (D : ℝ) * (scales.map (fun a => (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u)).sum ≤ C)
    (hm : 0 < M) (hl : 2 * C ≤ M)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (anchors : ∀ i : Fin t, RespectsScales scales D u v M (u i) (v i))
    (target : RespectsScales scales D u v M y z)
    (comp : RespectsScales scales D u v M (1 - y) (1 - z)) :
    |y - z| ≤ 2 * lastScale 1 (scales.map (fun a => monoVal a u)) / M := by
  set R := lastScale 1 (scales.map (fun a => monoVal a u))
  have hR : 0 ≤ R := by
    have hpos_last : ∀ (p : ℝ) (ss : List ℝ), 0 < p → ValidScales D p ss → 0 ≤ lastScale p ss := by
      intro p ss hp hv'
      induction ss generalizing p with
      | nil => exact hp.le
      | cons s ss ih => exact ih s hv'.1 hv'.2.2
    exact hpos_last 1 _ one_pos hvalid
  -- Let Δ = max(0, max_i (u i - v i)).
  let Δ : ℝ := Finset.univ.fold max 0 (fun i : Fin t => u i - v i)
  have hΔ0 : 0 ≤ Δ := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  have hΔi : ∀ i : Fin t, u i - v i ≤ Δ := fun i =>
    (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  -- Bound M * Δ ≤ R + Δ * C, hence Δ * C ≤ R.
  have hMΔ : M * Δ ≤ R + Δ * C := by
    have hcases : Δ = 0 ∨ ∃ i : Fin t, Δ = u i - v i := by
      -- Prove the general fold max attainment lemma on any Finset
      have hfold : ∀ s : Finset (Fin t),
          s.fold max 0 (fun i => u i - v i) = 0 ∨ ∃ i ∈ s, s.fold max 0 (fun i => u i - v i) = u i - v i := by
        intro s
        induction s using Finset.induction_on with
        | empty => left; simp
        | @insert j s hj ih =>
          rw [Finset.fold_insert hj]
          rcases le_total (u j - v j) (s.fold max 0 (fun i => u i - v i)) with h | h
          · rw [max_eq_right h]
            rcases ih with h0 | ⟨i, hi, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨i, Finset.mem_insert_of_mem hi, heq⟩
          · rw [max_eq_left h]
            exact Or.inr ⟨j, Finset.mem_insert_self j s, rfl⟩
      rcases hfold Finset.univ with h0 | ⟨i, _, hi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, hi⟩
    rcases hcases with h0 | ⟨i, hi⟩
    · rw [h0]; linarith
    · have ht := multi_transfer scales D u v C M (u i) (v i) Δ hu hv hΔ0 hΔi hvalid hC hm (hu i) (hu1 i) (anchors i)
      rw [← hi] at ht
      exact ht
  have hΔC : Δ * C ≤ R := by
    have hCnn : 0 ≤ C := by
      have hsum_nn : 0 ≤ (D : ℝ) * (scales.map (fun a => (∑ i : Fin t, (a i : ℝ) / u i) * monoVal a u)).sum := by
        apply mul_nonneg (Nat.cast_nonneg D)
        apply List.sum_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        exact mul_nonneg (Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (hu i).le))
          (Finset.prod_nonneg (fun i _ => pow_nonneg (hu i).le _))
      exact hsum_nn.trans hC
    have h2 : 2 * (Δ * C) ≤ M * Δ := by nlinarith
    linarith
  have oneSide : ∀ x w : ℝ, 0 ≤ w → x ≤ 1 → RespectsScales scales D u v M x w → x - w ≤ 2 * R / M := by
    intro x w hw hx test
    rcases lt_or_ge 0 x with xp | xn
    · have ht := multi_transfer scales D u v C M x w Δ hu hv hΔ0 hΔi hvalid hC hm xp hx test
      exact (le_div_iff₀ hm).mpr (by linarith)
    · exact (sub_nonpos.mpr (xn.trans hw)).trans (by positivity)
  exact abs_le.mpr ⟨by linarith [oneSide (1 - y) (1 - z) (by linarith) (by linarith) comp],
    oneSide y z hz hy' target⟩

end MultiScale

/-!
## Graph-exponent combinatorics, end-component invariant, active-step recurrence,
## and sharpened deterministic resolution bound
-/
namespace GraphExponent

open Finset

/-- Excess invariant `Φ(U) = |U| - |S(U)|` on subsets of `Fin S × Fin A`. -/
def excess {S A : ℕ} (U : Finset (Fin S × Fin A)) : ℕ :=
  U.card - (U.image Prod.fst).card

/-- Every nonempty state in `S(U)` has at least one pair in `U`, so `|S(U)| ≤ |U|`. -/
lemma states_card_le {S A : ℕ} (U : Finset (Fin S × Fin A)) :
    (U.image Prod.fst).card ≤ U.card :=
  Finset.card_image_le

/-- Excess of the full state-action set `Fin S × Fin A` equals `r = S * (A - 1)` when `A ≥ 1`. -/
theorem excess_univ {S A : ℕ} (hA : 1 ≤ A) :
    excess (Finset.univ : Finset (Fin S × Fin A)) = S * (A - 1) := by
  unfold excess
  have h1 : (Finset.univ : Finset (Fin S × Fin A)).card = S * A := by simp
  have h2 : ((Finset.univ : Finset (Fin S × Fin A)).image Prod.fst).card = S := by
    have himg : (Finset.univ : Finset (Fin S × Fin A)).image Prod.fst = Finset.univ := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(s, ⟨0, hA⟩), rfl⟩
    rw [himg, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Key monotonicity of the end-component excess: if `U₁ ⊆ U₂` and `U₂ \ U₁` contains
at least one pair `(u, c)` whose state `u` already lies in `S(U₁)`, then `Φ(U₁) < Φ(U₂)`. -/
theorem excess_strict_mono {S A : ℕ} (U₁ U₂ : Finset (Fin S × Fin A))
    (hsub : U₁ ⊆ U₂) (e : Fin S × Fin A) (he2 : e ∈ U₂) (he1 : e ∉ U₁)
    (hstate : e.1 ∈ U₁.image Prod.fst) :
    excess U₁ < excess U₂ := by
  unfold excess
  have hle1 : (U₁.image Prod.fst).card ≤ U₁.card := Finset.card_image_le
  -- Every new state in S(U₂) \ S(U₁) comes from some element of (U₂ \ U₁) \ {e}.
  have hnew_states : (U₂.image Prod.fst) \ (U₁.image Prod.fst) ⊆
      ((U₂ \ U₁).erase e).image Prod.fst := by
    intro s hs
    rcases Finset.mem_sdiff.mp hs with ⟨hs2, hs1⟩
    rcases Finset.mem_image.mp hs2 with ⟨p, hp2, rfl⟩
    refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨hp2, ?_⟩⟩
    · intro hpe; subst hpe; exact hs1 hstate
    · intro hp1; exact hs1 (Finset.mem_image.mpr ⟨p, hp1, rfl⟩)
  have hcard_new : ((U₂.image Prod.fst) \ (U₁.image Prod.fst)).card ≤ ((U₂ \ U₁).erase e).card :=
    (Finset.card_le_card hnew_states).trans Finset.card_image_le
  have he_sdiff : e ∈ U₂ \ U₁ := Finset.mem_sdiff.mpr ⟨he2, he1⟩
  have herase : ((U₂ \ U₁).erase e).card + 1 = (U₂ \ U₁).card :=
    Finset.card_erase_add_one he_sdiff
  have hS_sub : U₁.image Prod.fst ⊆ U₂.image Prod.fst := Finset.image_subset_image hsub
  have hS_split : ((U₂.image Prod.fst) \ (U₁.image Prod.fst)).card + (U₁.image Prod.fst).card =
      (U₂.image Prod.fst).card := Finset.card_sdiff_add_card_eq_card hS_sub
  have hU_split : (U₂ \ U₁).card + U₁.card = U₂.card := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Any strictly increasing chain of closed end components `U_0 ⊂ U_1 ⊂ ... ⊂ U_{m-1}`
satisfies `m ≤ S * (A - 1) + 1`, so adding the stochastic cycle `C_0 ⊂ U_0` gives at most `r + 2` levels. -/
theorem ec_chain_length_le {S A : ℕ} (hA : 1 ≤ A)
    (U : List (Finset (Fin S × Fin A)))
    (hstep : ∀ i (hi : i + 1 < U.length),
      U[i] ⊆ U[i + 1] ∧ ∃ e ∈ U[i + 1], e ∉ U[i] ∧ e.1 ∈ (U[i]).image Prod.fst) :
    U.length ≤ S * (A - 1) + 1 := by
  have hmono : ∀ i (hi : i < U.length), i ≤ excess (U[i]) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < U.length := Nat.lt_of_succ_lt hk
      have h1 := ih hk'
      obtain ⟨hsub, e, he2, he1, hst⟩ := hstep k hk
      have h2 := excess_strict_mono U[k] U[k + 1] hsub e he2 he1 hst
      omega
  cases hlen : U.length with
  | zero => omega
  | succ m =>
    have hm : m < U.length := by omega
    have h1 := hmono m hm
    have h2 : excess U[m] ≤ S * (A - 1) := by
      have hle_univ : U[m] ⊆ Finset.univ := Finset.subset_univ _
      -- Note: excess is not monotone for arbitrary subsets, only bounded by |U[m]| - |S(U[m])|
      -- Actually for ANY subset U ⊆ Fin S × Fin A, every state s ∈ S(U) has at most A pairs in U,
      -- so |U| ≤ A * |S(U)|, hence |U| - |S(U)| ≤ (A - 1) * |S(U)| ≤ (A - 1) * S!
      have hfib : U[m].card ≤ (U[m].image Prod.fst).card * A := by
        have hsub_prod : U[m] ⊆ (U[m].image Prod.fst) ×ˢ (Finset.univ : Finset (Fin A)) := by
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ p.2⟩
        calc U[m].card ≤ ((U[m].image Prod.fst) ×ˢ (Finset.univ : Finset (Fin A))).card :=
              Finset.card_le_card hsub_prod
          _ = (U[m].image Prod.fst).card * A := by simp
      have hScard : (U[m].image Prod.fst).card ≤ S := by
        calc (U[m].image Prod.fst).card ≤ (Finset.univ : Finset (Fin S)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = S := by simp
      unfold excess
      set k := (U[m].image Prod.fst).card
      have hmul : k * (A - 1) ≤ S * (A - 1) := Nat.mul_le_mul_right (A - 1) hScard
      have hmul2 : k * A = k * (A - 1) + k := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hA)).symm
      omega
    omega

/-- Chain length bound by girth: if every strictly increasing chain `C_0 ⊂ C_1 ⊂ ... ⊂ C_{k-1}`
inside a universe of size `d` starts with `|C_0| ≥ g`, then `k ≤ d - g + 1`. -/
theorem chain_length_le_sub_girth {α : Type*} [DecidableEq α] [Fintype α]
    (g : ℕ) (C : List (Finset α))
    (hnonempty : 0 < C.length)
    (hbase : g ≤ C[0].card)
    (hstrict : ∀ i (hi : i + 1 < C.length), C[i] ⊂ C[i + 1]) :
    C.length ≤ Fintype.card α - g + 1 := by
  have hgrow : ∀ i (hi : i < C.length), g + i ≤ C[i].card := by
    intro i
    induction i with
    | zero => intro _; simpa using hbase
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 := Finset.card_lt_card (hstrict k hk)
      omega
  have hlast : g + (C.length - 1) ≤ C[C.length - 1].card :=
    hgrow (C.length - 1) (Nat.sub_lt hnonempty Nat.one_pos)
  have hcard : C[C.length - 1].card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- Closed-form polynomial upper bound for the active-step Pascal recurrence:
if `H(0, k) ≤ B`, `H(n, 0) ≤ B`, and `H(n+1, k+1) ≤ H(n+1, k) + c + H(n, k+1)`,
then `H(n, k) ≤ (B + c) * (n + 1)^k` for all `n, k : ℕ`. -/
theorem active_step_poly_bound (H : ℕ → ℕ → ℕ) (B c : ℕ)
    (h0k : ∀ k, H 0 k ≤ B)
    (hn0 : ∀ n, H n 0 ≤ B)
    (hrec : ∀ n k, H (n + 1) (k + 1) ≤ H (n + 1) k + c + H n (k + 1)) :
    ∀ n k, H n k + c ≤ (B + c) * (n + 1) ^ k := by
  intro n k
  induction k generalizing n with
  | zero =>
    have := hn0 n
    simp only [pow_zero, mul_one]
    omega
  | succ k ihk =>
    induction n with
    | zero =>
      have := h0k (k + 1)
      simp only [zero_add, one_pow, mul_one]
      omega
    | succ n ihn =>
      have h1 := hrec n k
      have h2 := ihk (n + 1)
      have hpow : (n + 2) ^ k + (n + 1) ^ (k + 1) ≤ (n + 2) ^ (k + 1) := by
        have hle : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        have hstep : (n + 1) ^ (k + 1) = (n + 1) * (n + 1) ^ k := by rw [pow_succ']
        have hstep2 : (n + 2) ^ (k + 1) = (n + 2) * (n + 2) ^ k := by rw [pow_succ']
        rw [hstep, hstep2]
        nlinarith
      calc H (n + 1) (k + 1) + c
          ≤ (H (n + 1) k + c) + (H n (k + 1) + c) := by omega
        _ ≤ (B + c) * (n + 2) ^ k + (B + c) * (n + 1) ^ (k + 1) := add_le_add h2 ihn
        _ = (B + c) * ((n + 2) ^ k + (n + 1) ^ (k + 1)) := by ring
        _ ≤ (B + c) * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left (B + c) hpow

/-- Sharpened deterministic comparison inequality: if `η ∈ [0, 1]` satisfies
`(1 - η)^N ≥ η` for `N ≥ 1`, then `η ≤ (Real.log N + 1) / N`. -/
theorem det_upper_bound_ineq {η : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hη1 : η ≤ 1) (hcmp : η ≤ (1 - η) ^ N) :
    η ≤ (Real.log (N : ℝ) + 1) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_contra hgt
  push Not at hgt
  have hNη : Real.log (N : ℝ) + 1 < (N : ℝ) * η := by
    have := (div_lt_iff₀ hNpos).mp hgt
    linarith
  have h1 : 1 - η ≤ Real.exp (-η) := by
    have := Real.add_one_le_exp (-η)
    linarith
  have hpow : (1 - η) ^ N ≤ Real.exp (-((N : ℝ) * η)) := by
    calc (1 - η) ^ N ≤ (Real.exp (-η)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = Real.exp ((N : ℝ) * (-η)) := (Real.exp_nat_mul (-η) N).symm
      _ = Real.exp (-((N : ℝ) * η)) := by ring_nf
  have hexp_lt : Real.exp (-((N : ℝ) * η)) < Real.exp (-(Real.log (N : ℝ) + 1)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
  have hexp_eq : Real.exp (-(Real.log (N : ℝ) + 1)) = ((N : ℝ) * Real.exp 1)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hNpos, ← mul_inv]
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hinv_le : ((N : ℝ) * Real.exp 1)⁻¹ ≤ (Real.log (N : ℝ) + 1) / (N : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hNpos]
    have : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) * Real.exp 1 := by nlinarith
    nlinarith
  linarith

section StochActive
open Classical in
/-- Subadditivity of stochastic-active counts under union: if `t ∈ A ∪ B` is stochastic-active
in `A ∪ B`, it remains stochastic-active in whichever of `A` or `B` contains it. -/
theorem stochActive_union_le (isStoch : ℕ → Prop)
    (A B : Finset ℕ) :
    ((A ∪ B).filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ A ∪ B, t' < t → t' < s)).card ≤
    (A.filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ A, t' < t → t' < s)).card +
    (B.filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ B, t' < t → t' < s)).card := by
  have hsub :
      (A ∪ B).filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ A ∪ B, t' < t → t' < s) ⊆
      (A.filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ A, t' < t → t' < s)) ∪
      (B.filter (fun t => ∃ s ≤ t, isStoch s ∧ ∀ t' ∈ B, t' < t → t' < s)) := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htAB, s, hsle, hsS, hprev⟩
    rcases Finset.mem_union.mp htAB with htA | htB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨htA, s, hsle, hsS, fun t' ht' hlt => hprev t' (Finset.mem_union_left _ ht') hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨htB, s, hsle, hsS, fun t' ht' hlt => hprev t' (Finset.mem_union_right _ ht') hlt⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
end StochActive

/-- Base-case bound for stochastic-active intervals: if all stochastic steps occur in a finite
set `S`, then any `A` has at most `|S|` stochastic-active points (since witnesses are injective). -/
theorem stochActive_le_stoch_card (S A : Finset ℕ) :
    (A.filter (fun t => ∃ s ∈ S, s ≤ t ∧ ∀ t' ∈ A, t' < t → t' < s)).card ≤ S.card := by
  classical
  let P := A.filter (fun t => ∃ s ∈ S, s ≤ t ∧ ∀ t' ∈ A, t' < t → t' < s)
  have hwit : ∀ t ∈ P, ∃ s ∈ S, s ≤ t ∧ ∀ t' ∈ A, t' < t → t' < s :=
    fun t ht => (Finset.mem_filter.mp ht).2
  let f : ℕ → ℕ := fun t => if h : t ∈ P then Classical.choose (hwit t h) else 0
  have hf_mem : ∀ t ∈ P, f t ∈ S := fun t ht => by
    simp only [f, dif_pos ht]
    exact (Classical.choose_spec (hwit t ht)).1
  have hf_inj : Set.InjOn f P := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht₁' : t₁ ∈ P := ht₁
    have ht₂' : t₂ ∈ P := ht₂
    have h₁ := Classical.choose_spec (hwit t₁ ht₁')
    have h₂ := Classical.choose_spec (hwit t₂ ht₂')
    have hf1 : f t₁ = Classical.choose (hwit t₁ ht₁') := dif_pos ht₁'
    have hf2 : f t₂ = Classical.choose (hwit t₂ ht₂') := dif_pos ht₂'
    have hch : Classical.choose (hwit t₁ ht₁') = Classical.choose (hwit t₂ ht₂') :=
      hf1.symm.trans (heq.trans hf2)
    have ht₁A : t₁ ∈ A := (Finset.mem_filter.mp ht₁').1
    have ht₂A : t₂ ∈ A := (Finset.mem_filter.mp ht₂').1
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have ha := h₂.2.2 t₁ ht₁A hlt
      have hb := h₁.2.1
      omega
    · rfl
    · have ha := h₁.2.2 t₂ ht₂A hgt
      have hb := h₂.2.1
      omega
  exact Finset.card_le_card_of_injOn f hf_mem hf_inj

/-- Algebraic self-loop invariance inside a stay layer: if `v = η * v + (1 - η) * w`
with `η < 1`, then `v = w` identically. -/
theorem selfLoop_eq {η v w : ℝ} (hη : η < 1) (h : v = η * v + (1 - η) * w) : v = w := by
  have h1 : (1 - η) * (v - w) = 0 := by linarith
  have hne : 1 - η ≠ 0 := by linarith
  rcases mul_eq_zero.mp h1 with h0 | hvw
  · exact absurd h0 hne
  · linarith

/-- One-step perturbation bound at an exit state where the perturbed pair `(s₀, a₀)`
moves to `w` with probability `1 - η` and self-loops to `z` with probability `η`. -/
theorem exit_step_bound {η v_det w_det v_eta w_eta z_eta : ℝ} {h : ℕ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hw_det0 : 0 ≤ w_det) (hw_det1 : w_det ≤ 1)
    (hz0 : 0 ≤ z_eta) (hz1 : z_eta ≤ 1)
    (hv_det : v_det = w_det)
    (hv_eta : v_eta = (1 - η) * w_eta + η * z_eta)
    (hih : |w_eta - w_det| ≤ (h : ℝ) * η) :
    |v_eta - v_det| ≤ ((h + 1 : ℕ) : ℝ) * η := by
  have hdiff : v_eta - v_det = (1 - η) * (w_eta - w_det) + η * (z_eta - w_det) := by
    rw [hv_eta, hv_det]; ring
  rw [hdiff]
  have htri : |(1 - η) * (w_eta - w_det) + η * (z_eta - w_det)| ≤
      |(1 - η) * (w_eta - w_det)| + |η * (z_eta - w_det)| := abs_add_le _ _
  have h1 : |(1 - η) * (w_eta - w_det)| ≤ (h : ℝ) * η := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - η)]
    have hle1 : (1 - η) * |w_eta - w_det| ≤ 1 * ((h : ℝ) * η) :=
      mul_le_mul (by linarith) hih (abs_nonneg _) (by positivity)
    linarith
  have h2 : |η * (z_eta - w_det)| ≤ η := by
    rw [abs_mul, abs_of_nonneg hη0]
    have hzw : |z_eta - w_det| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  push_cast
  linarith

/-- Well-founded layer-DAG induction for the deterministic self-loop perturbation:
every state `x` has value difference bounded by `h x * η`, where `h x` counts the
maximum number of perturbed exit steps along any trajectory from `x`. -/
theorem selfLoop_dag_bound {Q : Type*} (rk h : Q → ℕ) (V_det V_eta : Q → ℝ) (η : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hdet0 : ∀ x, 0 ≤ V_det x) (hdet1 : ∀ x, V_det x ≤ 1)
    (heta0 : ∀ x, 0 ≤ V_eta x) (heta1 : ∀ x, V_eta x ≤ 1)
    (hstep : ∀ x,
      V_eta x = V_det x ∨
      (∃ y, rk y < rk x ∧ h y ≤ h x ∧ V_det x = V_det y ∧ V_eta x = V_eta y) ∨
      (∃ y z, rk y < rk x ∧ h y + 1 ≤ h x ∧
        V_det x = V_det y ∧ V_eta x = (1 - η) * V_eta y + η * V_eta z)) :
    ∀ x, |V_eta x - V_det x| ≤ (h x : ℝ) * η := by
  have hmain : ∀ n : ℕ, ∀ x : Q, rk x ≤ n → |V_eta x - V_det x| ≤ (h x : ℝ) * η := by
    intro n
    induction n with
    | zero =>
      intro x hrx
      rcases hstep x with heq | ⟨y, hry, _⟩ | ⟨y, _, hry, _⟩
      · rw [heq, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hη0
      · omega
      · omega
    | succ n ih =>
      intro x hrx
      rcases hstep x with heq | ⟨y, hry, hhy, hdv, hev⟩ | ⟨y, z, hry, hhy, hdv, hev⟩
      · rw [heq, sub_self, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) hη0
      · have hy := ih y (by omega)
        rw [hdv, hev]
        have hcast : (h y : ℝ) ≤ (h x : ℝ) := by exact_mod_cast hhy
        exact hy.trans (mul_le_mul_of_nonneg_right hcast hη0)
      · have hy := ih y (by omega)
        have hbound := exit_step_bound hη0 hη1 (hdet0 y) (hdet1 y) (heta0 z) (heta1 z) hdv hev hy
        have hcast : ((h y + 1 : ℕ) : ℝ) ≤ (h x : ℝ) := by exact_mod_cast hhy
        exact hbound.trans (mul_le_mul_of_nonneg_right hcast hη0)
  intro x
  exact hmain (rk x) x le_rfl

/-- Strict-optimum preservation for deterministic kernels: because deterministic optimal
values lie in `{0, 1}`, any perturbation with uniform error at most `H * η < 1/2`
preserves every strict inequality between competing first actions. -/
theorem det_lower_preserve_opt {H : ℕ} {η V_det₁ V_det₂ V_eta₁ V_eta₂ : ℝ}
    (hdet₁ : V_det₁ = 0 ∨ V_det₁ = 1) (hdet₂ : V_det₂ = 0 ∨ V_det₂ = 1)
    (hgt : V_det₂ < V_det₁)
    (h1 : |V_eta₁ - V_det₁| ≤ (H : ℝ) * η)
    (h2 : |V_eta₂ - V_det₂| ≤ (H : ℝ) * η)
    (hη : 2 * (H : ℝ) * η < 1) :
    V_eta₂ < V_eta₁ := by
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rcases hdet₁ with rfl | rfl <;> rcases hdet₂ with rfl | rfl <;> linarith

/-- A first hit at history index `h` consumes word symbol `a`. After `d` consecutive
checks starting one step later, the marked pair agrees, as does the validity of every
step strictly before the mark in this window. No successor of the mark is needed. -/
theorem marked_window {S A : Type*} (word hist : ℕ → S × A) (valid : S × A → S → Prop)
    (a h d : ℕ) (hit : hist h = word a)
    (checks : ∀ j < d, hist (h + 1 + j) = word (a + 1 + j)) :
    hist (h + d) = word (a + d) ∧
      ∀ j < d, (valid (hist (h + j)) (hist (h + j + 1)).1 ↔
        valid (word (a + j)) (word (a + j + 1)).1) := by
  have matchAt (i : ℕ) (hi : i ≤ d) : hist (h + i) = word (a + i) := by
    cases i with
    | zero => exact hit
    | succ j => simpa only [Nat.add_assoc, Nat.add_comm 1 j] using checks j hi
  refine ⟨matchAt d le_rfl, fun j hj => ?_⟩
  rw [matchAt j hj.le, Nat.add_assoc h j 1, matchAt (j + 1) hj, Nat.add_assoc a j 1]

/-- Exact bucket decoding for the register-payload construction:
when a long `C₁`-run has `3 * m` full cycles of length `g ≥ 1` plus at most `3 * g - 1`
boundary steps from flanking simple paths, dividing by `3 * g` recovers `m` exactly. -/
theorem bucket_decode_exact {g m s : ℕ} (hg : 1 ≤ g) (hs : s < 3 * g) :
    (3 * g * m + s) / (3 * g) = m := by
  have hpos : 0 < 3 * g := by omega
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hs, add_zero]

/-- Register buckets `B₀ + (r - 2) * ℓ + i` uniquely decode `(r, i)` for `2 ≤ r` and `1 ≤ i ≤ ℓ`. -/
theorem register_bucket_injective {B₀ ℓ r₁ r₂ i₁ i₂ : ℕ}
    (h1 : 1 ≤ i₁) (h1' : i₁ ≤ ℓ) (h2 : 1 ≤ i₂) (h2' : i₂ ≤ ℓ)
    (hr1 : 2 ≤ r₁) (hr2 : 2 ≤ r₂)
    (heq : B₀ + (r₁ - 2) * ℓ + i₁ = B₀ + (r₂ - 2) * ℓ + i₂) :
    r₁ = r₂ ∧ i₁ = i₂ := by
  have hsub : (r₁ - 2) * ℓ + (i₁ - 1) = (r₂ - 2) * ℓ + (i₂ - 1) := by omega
  have hℓ : 0 < ℓ := by omega
  have dec (q i : ℕ) (hi : i ≤ ℓ) : (q * ℓ + (i - 1)) / ℓ = q := by
    have hlt : i - 1 < ℓ := by omega
    rw [mul_comm, Nat.mul_add_div hℓ, Nat.div_eq_of_lt hlt, add_zero]
  have hq := congrArg (· / ℓ) hsub
  rw [dec _ _ h1', dec _ _ h2'] at hq
  rw [hq] at hsub
  constructor <;> omega

/-- Register buckets, the sentinel bucket `B₀ + K * ℓ`, and payload buckets `≥ B₀ + (K + 1) * ℓ`
are strictly separated in increasing order. -/
theorem register_sentinel_payload_disjoint {B₀ K ℓ r i p : ℕ}
    (hℓ : 1 ≤ ℓ) (hr1 : 2 ≤ r) (hr2 : r ≤ K) (_hi1 : 1 ≤ i) (hi2 : i ≤ ℓ)
    (hp : B₀ + (K + 1) * ℓ ≤ p) :
    B₀ + (r - 2) * ℓ + i < B₀ + K * ℓ ∧ B₀ + K * ℓ < p := by
  have h1 : (r - 2) * ℓ + i ≤ (K - 1) * ℓ := by
    have : r - 2 ≤ K - 2 := by omega
    have hmul : (r - 2) * ℓ ≤ (K - 2) * ℓ := Nat.mul_le_mul_right ℓ this
    have hk : (K - 2) * ℓ + ℓ = (K - 1) * ℓ := by
      have : K - 2 + 1 = K - 1 := by omega
      rw [← this, Nat.add_mul, one_mul]
    omega
  have hk2 : (K - 1) * ℓ + ℓ = K * ℓ := by
    conv_rhs => rw [show K = (K - 1) + 1 by omega, Nat.add_mul, one_mul]
  have hk3 : K * ℓ + ℓ = (K + 1) * ℓ := by rw [Nat.add_mul, one_mul]
  constructor <;> omega

/-- Dyadic stage overlap for arbitrary chain height `K ≥ 1`:
the bottom exponent `2^(K+4) * K^2 * ℓ^K` of stage `ℓ` strictly exceeds
the top base exponent `4 * K^2 * (2 * ℓ)^K` of stage `2 * ℓ` plus any `A * ℓ^(K-1)`
auxiliary term once `A < 2^(K+2) * K^2 * ℓ`. -/
theorem dyadic_stage_overlap {K ℓ A : ℕ} (hK : 1 ≤ K) (hℓ : A < 2 ^ (K + 2) * K ^ 2 * ℓ) :
    4 * K ^ 2 * (2 * ℓ) ^ K + A * ℓ ^ (K - 1) < 2 ^ (K + 4) * K ^ 2 * ℓ ^ K := by
  have hpow : (2 * ℓ) ^ K = 2 ^ K * ℓ ^ K := mul_pow 2 ℓ K
  have hsplit : ℓ ^ K = ℓ * ℓ ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  have h1 : 4 * K ^ 2 * (2 * ℓ) ^ K = 2 ^ (K + 2) * K ^ 2 * ℓ ^ K := by
    rw [hpow, show 2 ^ (K + 2) = 4 * 2 ^ K by rw [pow_add]; ring]
    ring
  have h2 : A * ℓ ^ (K - 1) < 2 ^ (K + 2) * K ^ 2 * ℓ ^ K := by
    rw [hsplit]
    have hpos : 0 < ℓ ^ (K - 1) := Nat.pow_pos (by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
      · simp at hℓ
      · exact hpos)
    calc A * ℓ ^ (K - 1) < (2 ^ (K + 2) * K ^ 2 * ℓ) * ℓ ^ (K - 1) :=
          Nat.mul_lt_mul_of_pos_right hℓ hpos
      _ = 2 ^ (K + 2) * K ^ 2 * (ℓ * ℓ ^ (K - 1)) := by ring
  have h3 : 2 ^ (K + 4) = 4 * 2 ^ (K + 2) := by rw [show K + 4 = (K + 2) + 2 by omega, pow_add]; ring
  rw [h1, h3]
  have h4 : 2 ^ (K + 2) * K ^ 2 * ℓ ^ K + 2 ^ (K + 2) * K ^ 2 * ℓ ^ K ≤
      4 * 2 ^ (K + 2) * K ^ 2 * ℓ ^ K := by
    have : 4 * 2 ^ (K + 2) * K ^ 2 * ℓ ^ K =
        2 * (2 ^ (K + 2) * K ^ 2 * ℓ ^ K) + 2 * (2 ^ (K + 2) * K ^ 2 * ℓ ^ K) := by ring
    omega
  omega

/-- Separate maximization over a finite nonempty policy set preserves uniform error bounds:
if `|f σ - g σ| ≤ M` for all `σ ∈ s`, then `|sup' f - sup' g| ≤ M`. -/
theorem sup_abs_diff_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) (M : ℝ) (h : ∀ σ ∈ s, |f σ - g σ| ≤ M) :
    |s.sup' hs f - s.sup' hs g| ≤ M := by
  have h1 : s.sup' hs f - s.sup' hs g ≤ M := by
    have hle : s.sup' hs f ≤ s.sup' hs g + M := by
      apply Finset.sup'_le hs f
      intro σ hσ
      have hfg := (abs_le.mp (h σ hσ)).2
      have hgs : g σ ≤ s.sup' hs g := Finset.le_sup' g hσ
      linarith
    linarith
  have h2 : s.sup' hs g - s.sup' hs f ≤ M := by
    have hle : s.sup' hs g ≤ s.sup' hs f + M := by
      apply Finset.sup'_le hs g
      intro σ hσ
      have hfg := (abs_le.mp (h σ hσ)).1
      have hfs : f σ ≤ s.sup' hs f := Finset.le_sup' f hσ
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Removing adjacent duplicates from a list. -/
def dedupAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then dedupAdj (y :: xs) else x :: dedupAdj (y :: xs)

lemma dedupAdj_mem {α : Type*} [DecidableEq α] {x : α} {L : List α} :
    x ∈ dedupAdj L → x ∈ L := by
  induction L with
  | nil => intro h; exact h
  | cons a rest ih =>
    cases rest with
    | nil => intro h; exact h
    | cons b xs =>
      simp only [dedupAdj]
      split_ifs
      · intro h; exact List.mem_cons_of_mem a (ih h)
      · intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih h')

lemma dedupAdj_ne_nil {α : Type*} [DecidableEq α] {x : α} {L : List α} :
    dedupAdj (x :: L) ≠ [] := by
  induction L generalizing x with
  | nil => simp [dedupAdj]
  | cons y xs ih =>
    simp only [dedupAdj]
    split_ifs
    · exact ih
    · exact List.cons_ne_nil _ _

lemma dedupAdj_head {α : Type*} [DecidableEq α] {x : α} {L : List α} :
    (dedupAdj (x :: L)).head (dedupAdj_ne_nil) = x := by
  induction L generalizing x with
  | nil => simp [dedupAdj]
  | cons y xs ih =>
    simp only [dedupAdj]
    split_ifs with h
    · subst h; exact ih
    · rfl

lemma dedupAdj_chain_strict {α : Type*} [DecidableEq α] (L : List (Finset α))
    (hmono : ∀ i (hi : i + 1 < L.length), L[i] ⊆ L[i + 1]) :
    ∀ i (hi : i + 1 < (dedupAdj L).length), (dedupAdj L)[i] ⊂ (dedupAdj L)[i + 1] := by
  induction L with
  | nil => intro i hi; simp [dedupAdj] at hi
  | cons a rest ih =>
    cases rest with
    | nil => intro i hi; simp [dedupAdj] at hi
    | cons b xs =>
      have hmono' : ∀ i (hi : i + 1 < (b :: xs).length), (b :: xs)[i] ⊆ (b :: xs)[i + 1] := by
        intro i hi
        exact hmono (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hab : a ⊆ b := hmono 0 (by simp)
      simp only [dedupAdj]
      split_ifs with h
      · exact ih hmono'
      · intro i hi
        cases i with
        | zero =>
          have hne : dedupAdj (b :: xs) ≠ [] := dedupAdj_ne_nil
          have hhead : (dedupAdj (b :: xs))[0]'(List.length_pos_iff.mpr hne) = b := by
            have := dedupAdj_head (x := b) (L := xs)
            simpa [List.head_eq_getElem] using this
          simpa [hhead] using Finset.ssubset_iff_subset_ne.mpr ⟨hab, h⟩
        | succ k =>
          exact ih hmono' k (by simpa using hi)

lemma dedupAdj_length_ge_of_mem {α : Type*} [DecidableEq α] (e : α) (D : List (Finset α))
    (hstrict : ∀ i (hi : i + 1 < D.length), D[i] ⊂ D[i + 1])
    (hmem : ∀ x ∈ D, e ∈ x) :
    (dedupAdj (D.map (fun s => s ∪ {e}))).length = D.length := by
  induction D with
  | nil => simp [dedupAdj]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dedupAdj]
    | cons b xs =>
      have hstrict' : ∀ i (hi : i + 1 < (b :: xs).length), (b :: xs)[i] ⊂ (b :: xs)[i + 1] :=
        fun i hi => hstrict (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hab : a ⊂ b := hstrict 0 (by simp)
      have hae : a ∪ {e} = a := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (hmem a (by simp)))
      have hbe : b ∪ {e} = b := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr (hmem b (by simp)))
      have hne : a ∪ {e} ≠ b ∪ {e} := by rw [hae, hbe]; exact hab.ne
      simp only [List.map_cons, dedupAdj, if_neg hne, List.length_cons]
      have htail := ih hstrict' (fun x hx => hmem x (by simp [hx]))
      rw [List.map_cons] at htail
      exact congrArg Nat.succ htail

lemma dedupAdj_length_ge_sub_one {α : Type*} [DecidableEq α] (e : α) (D : List (Finset α))
    (hstrict : ∀ i (hi : i + 1 < D.length), D[i] ⊂ D[i + 1]) :
    D.length - 1 ≤ (dedupAdj (D.map (fun s => s ∪ {e}))).length := by
  induction D with
  | nil => simp [dedupAdj]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dedupAdj]
    | cons b xs =>
      have hstrict' : ∀ i (hi : i + 1 < (b :: xs).length), (b :: xs)[i] ⊂ (b :: xs)[i + 1] :=
        fun i hi => hstrict (i + 1) (by simpa using Nat.succ_lt_succ hi)
      have hab : a ⊂ b := hstrict 0 (by simp)
      simp only [List.map_cons, dedupAdj]
      split_ifs with heq
      · have heb : e ∈ b := by
          by_contra hnb
          have hsub : b ⊆ a := by
            intro z hz
            have hz1 : z ∈ a ∪ {e} := heq ▸ Finset.mem_union_left _ hz
            rcases Finset.mem_union.mp hz1 with hza | hze
            · exact hza
            · exact absurd (Finset.mem_singleton.mp hze ▸ hz) hnb
          exact hab.not_subset hsub
        have hmem_all : ∀ x ∈ (b :: xs), e ∈ x := by
          have hidx : ∀ k (hk : k < (b :: xs).length), e ∈ (b :: xs)[k] := by
            intro k
            induction k with
            | zero => intro _; exact heb
            | succ k ihk =>
              intro hk
              exact (hstrict' k hk).subset (ihk (Nat.lt_of_succ_lt hk))
          intro x hx
          rcases List.mem_iff_getElem.mp hx with ⟨k, hk, rfl⟩
          exact hidx k hk
        have hfull := dedupAdj_length_ge_of_mem e (b :: xs) hstrict' hmem_all
        simp only [List.map_cons, List.length_cons] at hfull ⊢
        omega
      · have htail := ih hstrict'
        simp only [List.map_cons, List.length_cons] at htail ⊢
        omega

/-- Combinatorial core of `κ_min(E_det) = κ^*_det(E_det)`: given any strictly increasing chain `D`
of sets with `|D[0]| ≥ 2` and any element `e`, prepending `{e}` to `dedupAdj (D.map (· ∪ {e}))`
produces a strictly increasing chain starting at `{e}` of length at least `D.length`. -/
theorem selfLoop_chain_ge {α : Type*} [DecidableEq α] (e : α) (D : List (Finset α))
    (hne : 0 < D.length)
    (hcard : 2 ≤ D[0].card)
    (hstrict : ∀ i (hi : i + 1 < D.length), D[i] ⊂ D[i + 1]) :
    ∃ C : List (Finset α),
      D.length ≤ C.length ∧
      (∃ hc : 0 < C.length, C[0] = {e}) ∧
      (∀ x ∈ C, x = {e} ∨ ∃ y ∈ D, x = y ∪ {e}) ∧
      (∀ i (hi : i + 1 < C.length), C[i] ⊂ C[i + 1]) := by
  cases D with
  | nil => simp at hne
  | cons a rest =>
    let M := dedupAdj ((a :: rest).map (fun s => s ∪ {e}))
    refine ⟨{e} :: M, ?_, ⟨by simp, rfl⟩, ?_, ?_⟩
    · have hlen := dedupAdj_length_ge_sub_one e (a :: rest) hstrict
      simp only [M, List.length_cons] at hlen ⊢
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxM
      · exact Or.inl rfl
      · right
        rcases List.mem_map.mp (dedupAdj_mem hxM) with ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    · have hmono : ∀ i (hi : i + 1 < ((a :: rest).map (fun s => s ∪ {e})).length),
          ((a :: rest).map (fun s => s ∪ {e}))[i] ⊆ ((a :: rest).map (fun s => s ∪ {e}))[i + 1] := by
        intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact Finset.union_subset_union_left (hstrict i hi).subset
      have hMstrict := dedupAdj_chain_strict _ hmono
      intro i hi
      cases i with
      | zero =>
        have hMne : M ≠ [] := dedupAdj_ne_nil
        have hMhead : M[0]'(List.length_pos_iff.mpr hMne) = a ∪ {e} := by
          have := dedupAdj_head (x := a ∪ {e}) (L := rest.map (fun s => s ∪ {e}))
          simpa [M, List.head_eq_getElem] using this
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hMhead]
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.subset_union_right, ?_⟩
        intro heq
        have hle : a.card ≤ (a ∪ {e}).card := Finset.card_le_card Finset.subset_union_left
        rw [← heq, Finset.card_singleton] at hle
        simp only [List.getElem_cons_zero] at hcard
        omega
      | succ k =>
        exact hMstrict k (by simpa only [M, List.length_cons, Nat.add_lt_add_iff_right] using hi)

end GraphExponent

/-!
## Transcendental separation via Eisenstein polynomials and Pigeonhole
-/
namespace TranscendentalSep

open Polynomial Finset

/-- Monic Eisenstein-at-2 polynomial of degree `T ≥ 2`:
`X^T + ∑_{j=0}^{T-2} (2 * d j) X^(j+1) - (4 * d₀ + 2)`. -/
noncomputable def eisensteinPoly (T : ℕ) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) : ℤ[X] :=
  X ^ T + ∑ j : Fin (T - 1), C (2 * (d j : ℤ)) * X ^ (j.1 + 1) - C (4 * (d₀ : ℤ) + 2)

lemma eisensteinPoly_coeff (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) (k : ℕ) :
    (eisensteinPoly T d d₀).coeff k =
      (if k = T then (1 : ℤ) else 0) +
      (if h : 1 ≤ k ∧ k < T then 2 * (d ⟨k - 1, by omega⟩ : ℤ) else 0) -
      (if k = 0 then 4 * (d₀ : ℤ) + 2 else 0) := by
  unfold eisensteinPoly
  rw [coeff_sub, coeff_add, coeff_X_pow, coeff_C, finsetSum_coeff]
  have hsum : ∑ j : Fin (T - 1), (C (2 * (d j : ℤ)) * X ^ (j.1 + 1)).coeff k =
      if h : 1 ≤ k ∧ k < T then 2 * (d ⟨k - 1, by omega⟩ : ℤ) else 0 := by
    simp only [coeff_C_mul_X_pow]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
      · simp [Nat.sub_add_cancel hk.1]
      · intro b _ hne
        rw [if_neg]
        intro heq
        apply hne
        apply Fin.ext
        change b.1 = k - 1
        omega
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro heq
      apply hk
      have hb : b.1 < T - 1 := b.2
      omega
  rw [hsum]

theorem eisensteinPoly_natDegree (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) :
    (eisensteinPoly T d d₀).natDegree = T := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [eisensteinPoly_coeff T hT d d₀ k]
    have h1 : k ≠ T := by omega
    have h2 : ¬(1 ≤ k ∧ k < T) := by omega
    have h3 : k ≠ 0 := by omega
    simp [h1, h2, h3]
  · rw [eisensteinPoly_coeff T hT d d₀ T]
    have h3 : T ≠ 0 := by omega
    simp [h3]

theorem eisensteinPoly_monic (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) :
    (eisensteinPoly T d d₀).Monic := by
  unfold Monic leadingCoeff
  rw [eisensteinPoly_natDegree T hT d d₀, eisensteinPoly_coeff T hT d d₀ T]
  have h3 : T ≠ 0 := by omega
  simp [h3]

theorem eisensteinPoly_irreducible (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) :
    Irreducible (eisensteinPoly T d d₀) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hprime2 : Prime (2 : ℤ) := by
    refine ⟨by decide, by rw [Int.isUnit_iff]; decide, ?_⟩
    intro a b hab
    have h0 : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd hab
    rw [Int.mul_emod] at h0
    have ha0 : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb0 : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha0 with ha | ha
    · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
    · rcases hb0 with hb | hb
      · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
      · rw [ha, hb] at h0; omega
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hprime2.ne_zero).mpr hprime2
  have hPtop : P ≠ ⊤ := hPprime.ne_top
  have hmon : (eisensteinPoly T d d₀).Monic := eisensteinPoly_monic T hT d d₀
  have hdeg : (eisensteinPoly T d d₀).natDegree = T := eisensteinPoly_natDegree T hT d d₀
  have heis : (eisensteinPoly T d d₀).IsEisensteinAt P := by
    apply hmon.isEisensteinAt_of_mem_of_notMem hPtop
    · intro n hn
      rw [hdeg] at hn
      rw [eisensteinPoly_coeff T hT d d₀ n, Ideal.mem_span_singleton]
      by_cases hn0 : n = 0
      · subst hn0
        have h1 : (0 : ℕ) ≠ T := by omega
        have h2 : ¬(1 ≤ 0 ∧ 0 < T) := by omega
        rw [if_neg h1, dif_neg h2, if_pos rfl]
        exact ⟨-(2 * (d₀ : ℤ) + 1), by ring⟩
      · have h1 : n ≠ T := by omega
        have h2 : 1 ≤ n ∧ n < T := by omega
        rw [if_neg h1, dif_pos h2, if_neg hn0]
        exact ⟨(d ⟨n - 1, by omega⟩ : ℤ), by ring⟩
    · rw [eisensteinPoly_coeff T hT d d₀ 0]
      have h1 : (0 : ℕ) ≠ T := by omega
      have h2 : ¬(1 ≤ 0 ∧ 0 < T) := by omega
      rw [if_neg h1, dif_neg h2, if_pos rfl]
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨k, hk⟩
      omega
  exact heis.irreducible hPprime hmon.isPrimitive (by omega)

/-- Two distinct monic irreducible integer polynomials share no real root. -/
theorem monic_irreducible_roots_disjoint {f g : ℤ[X]}
    (hf_mon : f.Monic) (hg_mon : g.Monic)
    (hf_irr : Irreducible f) (hg_irr : Irreducible g)
    (hne : f ≠ g) (α : ℝ) (hf0 : aeval α f = 0) (hg0 : aeval α g = 0) : False := by
  let fq : ℚ[X] := f.map (Int.castRingHom ℚ)
  let gq : ℚ[X] := g.map (Int.castRingHom ℚ)
  have hfq_irr : Irreducible fq :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_mon.isPrimitive).mp hf_irr
  have hgq_irr : Irreducible gq :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg_mon.isPrimitive).mp hg_irr
  have hfq_mon : fq.Monic := hf_mon.map _
  have hgq_mon : gq.Monic := hg_mon.map _
  have hne_q : fq ≠ gq := by
    intro heq
    apply hne
    ext n
    have := congrArg (fun p => p.coeff n) heq
    simp only [fq, gq, coeff_map, Int.coe_castRingHom] at this
    exact Int.cast_injective this
  have hnot_assoc : ¬Associated fq gq := fun hassoc =>
    hne_q (eq_of_monic_of_associated hfq_mon hgq_mon hassoc)
  have hgcd_unit : IsUnit (EuclideanDomain.gcd fq gq) := by
    rcases hfq_irr.dvd_iff.mp (EuclideanDomain.gcd_dvd_left fq gq) with h | h
    · exact h
    · exfalso
      have hdvd : fq ∣ gq := dvd_trans h.dvd (EuclideanDomain.gcd_dvd_right fq gq)
      rcases hgq_irr.dvd_iff.mp hdvd with hfu | hassoc
      · exact hfq_irr.not_isUnit hfu
      · exact hnot_assoc hassoc.symm
  obtain ⟨w, hw⟩ := hgcd_unit
  have hbez := EuclideanDomain.gcd_eq_gcd_ab fq gq
  have huv : fq * (EuclideanDomain.gcdA fq gq * (w⁻¹ : ℚ[X]ˣ)) +
      gq * (EuclideanDomain.gcdB fq gq * (w⁻¹ : ℚ[X]ˣ)) = 1 := by
    have h1 : (fq * EuclideanDomain.gcdA fq gq + gq * EuclideanDomain.gcdB fq gq) * (w⁻¹ : ℚ[X]ˣ) = 1 := by
      rw [← hbez, ← hw]
      exact Units.mul_inv w
    calc fq * (EuclideanDomain.gcdA fq gq * (w⁻¹ : ℚ[X]ˣ)) +
          gq * (EuclideanDomain.gcdB fq gq * (w⁻¹ : ℚ[X]ˣ))
        = (fq * EuclideanDomain.gcdA fq gq + gq * EuclideanDomain.gcdB fq gq) * (w⁻¹ : ℚ[X]ˣ) := by ring
      _ = 1 := h1
  have heval_map : ∀ p : ℤ[X], aeval α (p.map (Int.castRingHom ℚ)) = aeval α p := by
    intro p
    simp only [aeval_def, eval₂_map]
    congr 1
  have hfq0 : aeval α fq = 0 := by rw [heval_map, hf0]
  have hgq0 : aeval α gq = 0 := by rw [heval_map, hg0]
  have h1 := congrArg (aeval α) huv
  simp only [map_add, map_mul, map_one, hfq0, hgq0, zero_mul, add_zero] at h1
  exact zero_ne_one h1

lemma eisensteinPoly_aeval (T : ℕ) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) (x : ℝ) :
    aeval x (eisensteinPoly T d d₀) =
      x ^ T + ∑ j : Fin (T - 1), (2 * (d j : ℝ)) * x ^ (j.1 + 1) - (4 * (d₀ : ℝ) + 2) := by
  unfold eisensteinPoly
  rw [aeval_def, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_C]
  simp only [eval₂_mul, eval₂_X_pow, eval₂_ofNat, eval₂_natCast, eq_intCast,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]

/-- `eisensteinPoly T d d₀` is strictly increasing on `(0, ∞)` since `T ≥ 2` and all `d j ≥ 0`. -/
theorem eisensteinPoly_strictMonoOn (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ) :
    StrictMonoOn (fun x : ℝ => aeval x (eisensteinPoly T d d₀)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  simp only [eisensteinPoly_aeval]
  have hpow : x ^ T < y ^ T := pow_lt_pow_left₀ hxy hx0.le (by omega)
  have hsum : ∑ j : Fin (T - 1), 2 * (d j : ℝ) * x ^ (j.1 + 1) ≤
      ∑ j : Fin (T - 1), 2 * (d j : ℝ) * y ^ (j.1 + 1) := by
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left
    · exact pow_le_pow_left₀ hx0.le hxy.le _
    · positivity
  linarith

/-- Any `eisensteinPoly` taking opposite signs at `0 < a < b` has a unique real root in `(a, b)`,
and separates `(0, α)` from `(α, ∞)` globally on `(0, ∞)`. -/
theorem eisensteinPoly_unique_root_in (T : ℕ) (hT : 2 ≤ T) (d : Fin (T - 1) → ℕ) (d₀ : ℕ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hfa : aeval a (eisensteinPoly T d d₀) < 0)
    (hfb : 0 < aeval b (eisensteinPoly T d d₀)) :
    ∃ α ∈ Set.Ioo a b,
      aeval α (eisensteinPoly T d d₀) = 0 ∧
      (∀ x : ℝ, 0 < x → x < α → aeval x (eisensteinPoly T d d₀) < 0) ∧
      (∀ x : ℝ, α < x → 0 < aeval x (eisensteinPoly T d d₀)) := by
  let f : ℝ → ℝ := fun x => aeval x (eisensteinPoly T d d₀)
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hc : Continuous f := by
      have hfeq : f = fun x : ℝ =>
          x ^ T + ∑ j : Fin (T - 1), (2 * (d j : ℝ)) * x ^ (j.1 + 1) - (4 * (d₀ : ℝ) + 2) := by
        ext x; exact eisensteinPoly_aeval T d d₀ x
      rw [hfeq]
      fun_prop
    exact hc.continuousOn
  have h0mem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨hfa.le, hfb.le⟩
  obtain ⟨α, hαIcc, hα0⟩ := intermediate_value_Icc hab.le hcont h0mem
  have hαa : a < α := by
    rcases lt_or_eq_of_le hαIcc.1 with h | rfl
    · exact h
    · linarith
  have hαb : α < b := by
    rcases lt_or_eq_of_le hαIcc.2 with h | rfl
    · exact h
    · linarith
  have hmono := eisensteinPoly_strictMonoOn T hT d d₀
  refine ⟨α, ⟨hαa, hαb⟩, hα0, ?_, ?_⟩
  · intro x hx hlt
    have := hmono hx (ha.trans hαa) hlt
    linarith
  · intro x hgt
    have := hmono (ha.trans hαa) ((ha.trans hαa).trans hgt) hgt
    linarith

/-- Pigeonhole gap lemma: `N ≥ 2` pairwise distinct real numbers in `(a, b)` contain two
elements `r i < r j` separated by at most `(b - a) / (N - 1)`. -/
theorem pigeonhole_min_gap {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (r : Fin N → ℝ)
    (hinj : Function.Injective r) (hmem : ∀ i, r i ∈ Set.Ioo a b) :
    ∃ i j : Fin N, r i < r j ∧ r j - r i ≤ (b - a) / ((N - 1 : ℕ) : ℝ) := by
  let S : Finset ℝ := Finset.univ.image r
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let L : List ℝ := S.sort (· ≤ ·)
  have hLlen : L.length = N := by rw [Finset.length_sort, hScard]
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have htele : ∀ m (hm : m < L.length),
      ∑ k : Fin m, (L[k.1 + 1]'(by omega) - L[k.1]'(by omega)) =
        L[m]'hm - L[0]'(by omega) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith
  have hsum_lt : ∑ k : Fin (N - 1), (L[k.1 + 1]'(by omega) - L[k.1]'(by omega)) < b - a := by
    rw [htele (N - 1) (by omega)]
    have h0mem : L[0]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hlastmem : L[N - 1]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    rcases Finset.mem_image.mp h0mem with ⟨i0, _, hi0⟩
    rcases Finset.mem_image.mp hlastmem with ⟨i1, _, hi1⟩
    have h0 := (hmem i0).1
    have h1 := (hmem i1).2
    linarith
  have hex : ∃ k : Fin (N - 1),
      L[k.1 + 1]'(by omega) - L[k.1]'(by omega) ≤ (b - a) / ((N - 1 : ℕ) : ℝ) := by
    by_contra hall
    push Not at hall
    have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hge : ∑ _k : Fin (N - 1), ((b - a) / ((N - 1 : ℕ) : ℝ)) <
        ∑ k : Fin (N - 1), (L[k.1 + 1]'(by omega) - L[k.1]'(by omega)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      · intro k _; exact hall k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hpos.ne'] at hge
    linarith
  obtain ⟨k, hk⟩ := hex
  have hle : L[k.1]'(by omega) ≤ L[k.1 + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hLsorted k.1 (k.1 + 1) (by omega) (by omega) (by omega)
  have hne : L[k.1]'(by omega) ≠ L[k.1 + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hLnodup k.1 (k.1 + 1) (by omega) (by omega) (by omega)
  have hlt : L[k.1]'(by omega) < L[k.1 + 1]'(by omega) := lt_of_le_of_ne hle hne
  have hm1 : L[k.1]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hm2 : L[k.1 + 1]'(by omega) ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  rcases Finset.mem_image.mp hm1 with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hm2 with ⟨j, _, hj⟩
  refine ⟨i, j, ?_, ?_⟩ <;> linarith

/-- Bracketing a parameter `p ∈ (α₁, α₂)` by two strictly increasing polynomials forces
`|p' - p| ≤ α₂ - α₁` whenever `p' > 0` respects both polynomial signs. -/
theorem bracket_forces_dist {f₁ f₂ : ℝ → ℝ} {α₁ α₂ p p' : ℝ}
    (hα₁ : 0 < α₁) (hp' : 0 < p')
    (h1 : α₁ < p) (h2 : p < α₂)
    (hm1 : StrictMonoOn f₁ (Set.Ioi 0)) (hm2 : StrictMonoOn f₂ (Set.Ioi 0))
    (hr1 : f₁ α₁ = 0) (hr2 : f₂ α₂ = 0)
    (hs1 : 0 ≤ f₁ p') (hs2 : f₂ p' ≤ 0) :
    |p' - p| ≤ α₂ - α₁ := by
  have hge : α₁ ≤ p' := by
    by_contra hlt
    push Not at hlt
    have := hm1 hp' hα₁ hlt
    linarith
  have hle : p' ≤ α₂ := by
    by_contra hgt
    push Not at hgt
    have hα₂ : 0 < α₂ := hα₁.trans (h1.trans h2)
    have := hm2 hα₂ hp' hgt
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TranscendentalSep

#print axioms Selector.resolution
#print axioms Selector.failure_bound
#print axioms Selector.attainable
#print axioms Selector.digit
#print axioms Selector.expand
#print axioms Selector.nonneg
#print axioms Selector.mono
#print axioms Selector.bounds
#print axioms Selector.compare
#print axioms Selector.transfer
#print axioms Selector.absorb
#print axioms MultiTape.multi_failure_bound
#print axioms MultiTape.multi_attainable_step
#print axioms MultiTape.cycle_failure_bound
#print axioms MultiScale.mono_diff_bound
#print axioms MultiScale.scaleVal_diff_bound
#print axioms MultiScale.greedy_expand
#print axioms MultiScale.multi_transfer
#print axioms MultiScale.multi_resolution
#print axioms GraphExponent.excess_univ
#print axioms GraphExponent.excess_strict_mono
#print axioms GraphExponent.ec_chain_length_le
#print axioms GraphExponent.chain_length_le_sub_girth
#print axioms GraphExponent.active_step_poly_bound
#print axioms GraphExponent.det_upper_bound_ineq
#print axioms GraphExponent.stochActive_union_le
#print axioms GraphExponent.stochActive_le_stoch_card
#print axioms GraphExponent.selfLoop_eq
#print axioms GraphExponent.exit_step_bound
#print axioms GraphExponent.selfLoop_dag_bound
#print axioms GraphExponent.det_lower_preserve_opt
#print axioms GraphExponent.marked_window
#print axioms GraphExponent.bucket_decode_exact
#print axioms GraphExponent.register_bucket_injective
#print axioms GraphExponent.register_sentinel_payload_disjoint
#print axioms GraphExponent.dyadic_stage_overlap
#print axioms GraphExponent.sup_abs_diff_le
#print axioms GraphExponent.selfLoop_chain_ge
#print axioms TranscendentalSep.eisensteinPoly_natDegree
#print axioms TranscendentalSep.eisensteinPoly_monic
#print axioms TranscendentalSep.eisensteinPoly_irreducible
#print axioms TranscendentalSep.monic_irreducible_roots_disjoint
#print axioms TranscendentalSep.eisensteinPoly_strictMonoOn
#print axioms TranscendentalSep.eisensteinPoly_unique_root_in
#print axioms TranscendentalSep.pigeonhole_min_gap
#print axioms TranscendentalSep.bracket_forces_dist


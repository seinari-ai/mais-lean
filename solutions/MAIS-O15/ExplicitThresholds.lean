import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Explicit thresholds in parametric bounded Löb (MAIS-O15)

Component theorems:
- Integer domination and the polylogarithmic fixed point.
- `finite_size_bound`: from a finite family with a certified growth split and
  a tail theorem in the large case, the least joint search height bounds the
  cutoff and proof length for every internally regular member. The expansion
  function in `Regular` is the actual one. The syntax classification and proof
  compiler that establish the hypotheses are given in the proof note.
- `single_certificate_pbl` and `shifted_budget_pbl`: accounting implications
  in the abstract charged calculus `BoundedSystem`. The former takes the
  certificate for the actual expansion; the latter uses the majorant.
  The two identity bounds assume the stated internal proof-cost inequalities.
- Lower-bound components: pigeonhole counting, consistency, a proof-length
  transfer inequality, and elementary facts about a halting-time budget.
- General efficient proof systems `S` (A1:86–148): unconditional external
  specialization from quantifier distribution and consistency
  (`external_specialization_of_qd`), unconditional monotone numeral-length
  lower bound (`lam_log_lower_bound`), exact c.e.-separation criterion for
  size-only bounds (`separator_of_size_bound`, `size_bound_of_separator`),
  oscillating monotone numeral-length counterexample (`oscLam`, `f_osc`,
  `oscLam_high_subseq`, `oscLam_low_subseq`, `oscLam_pbl_fails`), and the
  padded-tail counterexample refuting polynomial `Λ` on general `S`
  (`dag_check_linear_bound`, `dag_nonzero_branching_bound`,
  `padded_system_preserves_rules`, `padded_system_no_poly_lambda`).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*
-/

namespace ExplicitThresholds

/-! ## Section 1: Elementary integer exp-log domination and fixed-point bounds -/

section Arithmetic

lemma add_one_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
    calc
      q + 1 + 1 ≤ 2 * (q + 1) := by omega
      _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (q + 1) := by ring

/-- Pure integer inequality `u ^ r ≤ r ^ r * 2 ^ u` for all `u, r : ℕ`. -/
theorem pow_le_pow_mul_two_pow (u r : ℕ) : u ^ r ≤ r ^ r * 2 ^ u := by
  rcases r with _ | r
  · simpa using Nat.one_le_two_pow
  · set R := r + 1
    have hR : 0 < R := Nat.succ_pos r
    set q := u / R
    have hu : u ≤ R * (q + 1) := by
      have hdiv := Nat.div_add_mod u R
      have hmod := Nat.mod_lt u hR
      dsimp only [q]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hq : q + 1 ≤ 2 ^ q := add_one_le_two_pow q
    have hqr : q * R ≤ u := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le u R
    calc
      u ^ R ≤ (R * (q + 1)) ^ R := Nat.pow_le_pow_left hu R
      _ = R ^ R * (q + 1) ^ R := Nat.mul_pow R (q + 1) R
      _ ≤ R ^ R * (2 ^ q) ^ R := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq R)
      _ = R ^ R * 2 ^ (q * R) := by rw [← Nat.pow_mul]
      _ ≤ R ^ R * 2 ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hqr)

lemma add_pow_le_two_pow_mul (a b r : ℕ) : (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  rcases le_total a b with h | h
  · have h1 : a + b ≤ 2 * b := by omega
    calc
      (a + b) ^ r ≤ (2 * b) ^ r := Nat.pow_le_pow_left h1 r
      _ = 2 ^ r * b ^ r := Nat.mul_pow 2 b r
      _ ≤ 2 ^ r * (a ^ r + b ^ r) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · have h1 : a + b ≤ 2 * a := by omega
    calc
      (a + b) ^ r ≤ (2 * a) ^ r := Nat.pow_le_pow_left h1 r
      _ = 2 ^ r * a ^ r := Nat.mul_pow 2 a r
      _ ≤ 2 ^ r * (a ^ r + b ^ r) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- Exact integer shift inequality for `Nat.log 2`:
`Nat.log 2 x ≤ Nat.log 2 (x / 2^t) + t` for all `x, t : ℕ`. -/
theorem log2_le_log2_div_pow_add (x t : ℕ) :
    Nat.log 2 x ≤ Nat.log 2 (x / 2 ^ t) + t := by
  by_cases hx : x = 0
  · subst hx; simp
  · set y := x / 2 ^ t
    have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hlt_mul : x < (y + 1) * 2 ^ t := by
      have hdiv := Nat.div_add_mod x (2 ^ t)
      have hmod := Nat.mod_lt x hpow_pos
      dsimp only [y]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / 2 ^ t)]
      omega
    have hy_lt : y + 1 ≤ 2 ^ (Nat.log 2 y + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
    have hx_lt : x < 2 ^ (Nat.log 2 y + 1 + t) := by
      calc
        x < (y + 1) * 2 ^ t := hlt_mul
        _ ≤ 2 ^ (Nat.log 2 y + 1) * 2 ^ t := Nat.mul_le_mul_right _ hy_lt
        _ = 2 ^ (Nat.log 2 y + 1 + t) := by rw [← Nat.pow_add]
    have hlog_lt : Nat.log 2 x < Nat.log 2 y + 1 + t :=
      Nat.log_lt_of_lt_pow hx hx_lt
    omega

/-- Linear `Nat.log 2` bound: `Nat.log 2 x ≤ x / 2^t + t` for all `x, t : ℕ`. -/
theorem log2_le_div_pow_add (x t : ℕ) : Nat.log 2 x ≤ x / 2 ^ t + t := by
  have h1 := log2_le_log2_div_pow_add x t
  have h2 : Nat.log 2 (x / 2 ^ t) ≤ x / 2 ^ t := Nat.log_le_self 2 (x / 2 ^ t)
  omega

/-- Power `Nat.log 2` bound: for all `x, t : ℕ` and `r ≥ 1`,
`(Nat.log 2 x) ^ r ≤ 2^r * t^r + (2*r)^r * (x / 2^t)`. -/
theorem log2_pow_le_div_pow_add (x t r : ℕ) (hr : 1 ≤ r) :
    (Nat.log 2 x) ^ r ≤ 2 ^ r * t ^ r + (2 * r) ^ r * (x / 2 ^ t) := by
  have hlog := log2_le_log2_div_pow_add x t
  set y := x / 2 ^ t
  have hpow : (Nat.log 2 x) ^ r ≤ (Nat.log 2 y + t) ^ r := Nat.pow_le_pow_left hlog r
  have hsplit := add_pow_le_two_pow_mul (Nat.log 2 y) t r
  have hcore : (Nat.log 2 y) ^ r ≤ r ^ r * y := by
    by_cases hy : y = 0
    · rw [hy, Nat.log_zero_right, Nat.zero_pow (by omega : 0 < r)]
      exact Nat.zero_le _
    · calc
        (Nat.log 2 y) ^ r ≤ r ^ r * 2 ^ (Nat.log 2 y) := pow_le_pow_mul_two_pow (Nat.log 2 y) r
        _ ≤ r ^ r * y := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hy)
  calc
    (Nat.log 2 x) ^ r ≤ 2 ^ r * ((Nat.log 2 y) ^ r + t ^ r) := hpow.trans hsplit
    _ = 2 ^ r * (Nat.log 2 y) ^ r + 2 ^ r * t ^ r := by ring
    _ ≤ 2 ^ r * (r ^ r * y) + 2 ^ r * t ^ r :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hcore) _
    _ = 2 ^ r * t ^ r + (2 * r) ^ r * y := by rw [Nat.mul_pow]; ring

/-- Uniform-cost binary numeral-length function `lam a c₀ k := a * Nat.log 2 k + c₀`. -/
def lam (a c₀ k : ℕ) : ℕ := a * Nat.log 2 k + c₀

/-- Explicit threshold for linear-vs-logarithmic domination:
for any integer `s ≥ 2`, `A + B * lam a c₀ k ≤ k` for all `k ≥ K_lin`.
Notice the leading coefficient of `A` is `s / (s - 1)` (approaching `1` as `s` grows). -/
def K_lin (a c₀ A B s : ℕ) : ℕ :=
  let t := Nat.log 2 (s * a * B) + 1
  ((A + B * (a * t + c₀)) * s) / (s - 1) + 1

theorem linear_lam_domination (a c₀ A B s k : ℕ) (hs : 2 ≤ s)
    (hk : K_lin a c₀ A B s ≤ k) :
    A + B * lam a c₀ k ≤ k := by
  set t := Nat.log 2 (s * a * B) + 1
  have h2t : s * a * B ≤ 2 ^ t :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s * a * B))
  have hlog : Nat.log 2 k ≤ k / 2 ^ t + t := log2_le_div_pow_add k t
  have hmul : s * (a * B * (k / 2 ^ t)) ≤ k := by
    calc
      s * (a * B * (k / 2 ^ t)) = (s * a * B) * (k / 2 ^ t) := by ring
      _ ≤ 2 ^ t * (k / 2 ^ t) := Nat.mul_le_mul_right _ h2t
      _ ≤ k := Nat.mul_div_le k (2 ^ t)
  have hdiv : a * B * (k / 2 ^ t) ≤ k / s := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < s)]
    rw [Nat.mul_comm]
    exact hmul
  have hB : B * lam a c₀ k ≤ k / s + B * (a * t + c₀) := by
    unfold lam
    have h1 : B * (a * Nat.log 2 k + c₀) ≤ B * (a * (k / 2 ^ t + t) + c₀) :=
      Nat.mul_le_mul_left B (Nat.add_le_add_right (Nat.mul_le_mul_left a hlog) c₀)
    have h2 : B * (a * (k / 2 ^ t + t) + c₀) = a * B * (k / 2 ^ t) + B * (a * t + c₀) := by ring
    omega
  have hk_mul : (A + B * (a * t + c₀)) * s ≤ (s - 1) * k := by
    have hk' : ((A + B * (a * t + c₀)) * s) / (s - 1) + 1 ≤ k := hk
    have hrem := Nat.div_add_mod ((A + B * (a * t + c₀)) * s) (s - 1)
    have hmod := Nat.mod_lt ((A + B * (a * t + c₀)) * s) (by omega : 0 < s - 1)
    have hle : (A + B * (a * t + c₀)) * s ≤
        (s - 1) * (((A + B * (a * t + c₀)) * s) / (s - 1) + 1) := by
      have : (s - 1) * (((A + B * (a * t + c₀)) * s) / (s - 1) + 1) =
             (s - 1) * (((A + B * (a * t + c₀)) * s) / (s - 1)) + (s - 1) := by ring
      omega
    exact hle.trans (Nat.mul_le_mul_left (s - 1) hk')
  have hfinal : A + B * (a * t + c₀) + k / s ≤ k := by
    have hs1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have hEq : (s - 1) * k + k = s * k := by
      cases s with
      | zero => omega
      | succ m => simp [Nat.add_mul]
    have hs_pos : 0 < s := by omega
    exact Nat.le_of_mul_le_mul_left
      (by nlinarith : s * (A + B * (a * t + c₀) + k / s) ≤ s * k) hs_pos
  omega

/-- Explicit threshold for polynomial-in-`lam` domination:
for any degree `r ≥ 1`, `A + B * (lam a c₀ k)^r ≤ k` for all `k ≥ K_poly`. -/
def K_poly (a c₀ r A B : ℕ) : ℕ :=
  let C := 2 * B * (2 * a) ^ r * (2 * r) ^ r
  let t := Nat.log 2 C + 1
  2 * (A + B * (2 ^ r * c₀ ^ r + (2 * a) ^ r * 2 ^ r * t ^ r))

theorem poly_lam_domination (a c₀ r A B k : ℕ) (hr : 1 ≤ r)
    (hk : K_poly a c₀ r A B ≤ k) :
    A + B * (lam a c₀ k) ^ r ≤ k := by
  set C := 2 * B * (2 * a) ^ r * (2 * r) ^ r
  set t := Nat.log 2 C + 1
  have h2t : C ≤ 2 ^ t := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  have hlam : (lam a c₀ k) ^ r ≤ (2 * a) ^ r * (Nat.log 2 k) ^ r + 2 ^ r * c₀ ^ r := by
    unfold lam
    calc
      (a * Nat.log 2 k + c₀) ^ r
          ≤ 2 ^ r * ((a * Nat.log 2 k) ^ r + c₀ ^ r) := add_pow_le_two_pow_mul _ _ r
      _ = (2 * a) ^ r * (Nat.log 2 k) ^ r + 2 ^ r * c₀ ^ r := by
          rw [Nat.mul_pow, Nat.mul_pow]; ring
  have hlogpow := log2_pow_le_div_pow_add k t r hr
  have hmain : B * (2 * a) ^ r * ((2 * r) ^ r * (k / 2 ^ t)) ≤ k / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      B * (2 * a) ^ r * ((2 * r) ^ r * (k / 2 ^ t)) * 2
          = C * (k / 2 ^ t) := by ring
      _ ≤ 2 ^ t * (k / 2 ^ t) := Nat.mul_le_mul_right _ h2t
      _ ≤ k := Nat.mul_div_le k (2 ^ t)
  have hB : B * (lam a c₀ k) ^ r ≤
      B * (2 ^ r * c₀ ^ r + (2 * a) ^ r * 2 ^ r * t ^ r) + k / 2 := by
    have h1 := Nat.mul_le_mul_left B hlam
    have h2 := Nat.mul_le_mul_left (B * (2 * a) ^ r) hlogpow
    have h3 : B * ((2 * a) ^ r * (Nat.log 2 k) ^ r + 2 ^ r * c₀ ^ r)
            = B * (2 * a) ^ r * (Nat.log 2 k) ^ r + B * (2 ^ r * c₀ ^ r) := by ring
    have h4 : B * (2 * a) ^ r * (2 ^ r * t ^ r + (2 * r) ^ r * (k / 2 ^ t))
            = B * ((2 * a) ^ r * 2 ^ r * t ^ r) + B * (2 * a) ^ r * ((2 * r) ^ r * (k / 2 ^ t)) := by ring
    have h5 : B * (2 ^ r * c₀ ^ r + (2 * a) ^ r * 2 ^ r * t ^ r)
            = B * (2 ^ r * c₀ ^ r) + B * ((2 * a) ^ r * 2 ^ r * t ^ r) := by ring
    omega
  have hk' : 2 * (A + B * (2 ^ r * c₀ ^ r + (2 * a) ^ r * 2 ^ r * t ^ r)) ≤ k := hk
  omega

/-- Polynomial budget `f(k) = k^s` (`s ≥ 1`): threshold scales as `(K_poly)^{1/s}`. -/
theorem poly_budget_domination (a c₀ r s A B k : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hk : K_poly a c₀ r A B ≤ k ^ s) :
    A + B * (lam a c₀ k) ^ r ≤ k ^ s := by
  have hk_le : k ≤ k ^ s := Nat.le_self_pow (by omega : s ≠ 0) k
  have hlam_mono : lam a c₀ k ≤ lam a c₀ (k ^ s) := by
    unfold lam
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.log_mono_right hk_le)) c₀
  have h1 : A + B * (lam a c₀ k) ^ r ≤ A + B * (lam a c₀ (k ^ s)) ^ r :=
    Nat.add_le_add_left (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hlam_mono r)) A
  exact h1.trans (poly_lam_domination a c₀ r A B (k ^ s) hr hk)

/-- Polylog budget `f(k) = (lam a c₀ k)^s` (`s > r`): single-exponential threshold in `A^{1/s}`. -/
theorem polylog_budget_domination (a c₀ r s A B m k : ℕ) (hrs : r + 1 ≤ s)
    (hmA : 2 * A ≤ m ^ s) (hlam_m : m ≤ lam a c₀ k) (hlam_B : 2 * B ≤ lam a c₀ k) :
    A + B * (lam a c₀ k) ^ r ≤ (lam a c₀ k) ^ s := by
  set L := lam a c₀ k
  have h1 : 2 * A ≤ L ^ s := hmA.trans (Nat.pow_le_pow_left hlam_m s)
  have h2 : 2 * B * L ^ r ≤ L ^ s := by
    by_cases hB : B = 0
    · subst hB; simp
    · have hLpos : 1 ≤ L := by omega
      have hpow : L ^ (r + 1) ≤ L ^ s := Nat.pow_le_pow_right hLpos hrs
      calc
        2 * B * L ^ r ≤ L * L ^ r := Nat.mul_le_mul_right _ hlam_B
        _ = L ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ L ^ s := hpow
  have h2B : 2 * B * L ^ r = 2 * (B * L ^ r) := by ring
  omega

/-- Exponential budget `f(k) = 2^k`: logarithmic threshold `k ≥ Nat.log 2 (K_poly) + 1`. -/
theorem exp_budget_domination (a c₀ r A B k : ℕ) (hr : 1 ≤ r)
    (hk : Nat.log 2 (K_poly a c₀ r A B) + 1 ≤ k) :
    A + B * (lam a c₀ k) ^ r ≤ 2 ^ k := by
  have h2k : K_poly a c₀ r A B ≤ 2 ^ k := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K_poly a c₀ r A B)
    exact (le_of_lt hlt).trans (Nat.pow_le_pow_right (by decide) hk)
  have hk_le : k ≤ 2 ^ k := le_trans (Nat.le_succ k) (add_one_le_two_pow k)
  have hlam_mono : lam a c₀ k ≤ lam a c₀ (2 ^ k) := by
    unfold lam
    exact Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.log_mono_right hk_le)) c₀
  have h1 : A + B * (lam a c₀ k) ^ r ≤ A + B * (lam a c₀ (2 ^ k)) ^ r :=
    Nat.add_le_add_left (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hlam_mono r)) A
  exact h1.trans (poly_lam_domination a c₀ r A B (2 ^ k) hr h2k)

/-- Subadditivity of `Nat.log 2` for sums:
`Nat.log 2 (u + v + 2) ≤ Nat.log 2 (u + 2) + Nat.log 2 (v + 2) + 1`. -/
lemma log2_add_le (u v : ℕ) :
    Nat.log 2 (u + v + 2) ≤ Nat.log 2 (u + 2) + Nat.log 2 (v + 2) + 1 := by
  have hu : u + 2 < 2 ^ (Nat.log 2 (u + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u + 2)
  have hv : v + 2 < 2 ^ (Nat.log 2 (v + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (v + 2)
  have hprod : u + v + 2 < (u + 2) * (v + 2) := by nlinarith
  have hpow : (u + 2) * (v + 2) < 2 ^ (Nat.log 2 (u + 2) + Nat.log 2 (v + 2) + 2) := by
    have h1 : (u + 2) * (v + 2) < 2 ^ (Nat.log 2 (u + 2) + 1) * 2 ^ (Nat.log 2 (v + 2) + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hu hv
    rw [← Nat.pow_add] at h1
    have hEq : Nat.log 2 (u + 2) + 1 + (Nat.log 2 (v + 2) + 1) =
               Nat.log 2 (u + 2) + Nat.log 2 (v + 2) + 2 := by ring
    rwa [hEq] at h1
  have hlt : Nat.log 2 (u + v + 2) < Nat.log 2 (u + 2) + Nat.log 2 (v + 2) + 2 :=
    Nat.log_lt_of_lt_pow (by omega) (hprod.trans hpow)
  omega

/-- Constructive explicit fixed point for `M ≥ L + C * (n + Nat.log 2 (M + 2) + 1)^d`,
keeping exact coefficient `1` on `L` and polynomial growth `(n + log L)^d` in `n`. -/
def polylogFP (L n C d : ℕ) : ℕ :=
  let t := Nat.log 2 (2 * C * 2 ^ d * (2 * d) ^ d) + 1
  let Δ := 2 * (C * 2 ^ d * (n + Nat.log 2 (L + 2) + 2) ^ d + C * 2 ^ d * 2 ^ d * t ^ d + 1)
  L + Δ

theorem polylogFP_spec (L n C d : ℕ) (hd : 1 ≤ d) :
    L + C * (n + Nat.log 2 (polylogFP L n C d + 2) + 1) ^ d ≤ polylogFP L n C d := by
  unfold polylogFP
  set t := Nat.log 2 (2 * C * 2 ^ d * (2 * d) ^ d) + 1
  set Δ := 2 * (C * 2 ^ d * (n + Nat.log 2 (L + 2) + 2) ^ d + C * 2 ^ d * 2 ^ d * t ^ d + 1)
  have hlog_sum : Nat.log 2 (L + Δ + 2) ≤ Nat.log 2 (L + 2) + Nat.log 2 (Δ + 2) + 1 :=
    log2_add_le L Δ
  have hbase : n + Nat.log 2 (L + Δ + 2) + 1 ≤
      (n + Nat.log 2 (L + 2) + 2) + Nat.log 2 (Δ + 2) := by omega
  have hpow1 : (n + Nat.log 2 (L + Δ + 2) + 1) ^ d ≤
      2 ^ d * ((n + Nat.log 2 (L + 2) + 2) ^ d + (Nat.log 2 (Δ + 2)) ^ d) :=
    (Nat.pow_le_pow_left hbase d).trans (add_pow_le_two_pow_mul _ _ d)
  have hlogpow := log2_pow_le_div_pow_add (Δ + 2) t d hd
  have h2t : 2 * C * 2 ^ d * (2 * d) ^ d ≤ 2 ^ t :=
    le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hhalf : C * 2 ^ d * ((2 * d) ^ d * ((Δ + 2) / 2 ^ t)) ≤ (Δ + 2) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    calc
      C * 2 ^ d * ((2 * d) ^ d * ((Δ + 2) / 2 ^ t)) * 2
          = (2 * C * 2 ^ d * (2 * d) ^ d) * ((Δ + 2) / 2 ^ t) := by ring
      _ ≤ 2 ^ t * ((Δ + 2) / 2 ^ t) := Nat.mul_le_mul_right _ h2t
      _ ≤ Δ + 2 := Nat.mul_div_le (Δ + 2) (2 ^ t)
  have hC : C * (n + Nat.log 2 (L + Δ + 2) + 1) ^ d ≤
      C * 2 ^ d * (n + Nat.log 2 (L + 2) + 2) ^ d + C * 2 ^ d * 2 ^ d * t ^ d + (Δ + 2) / 2 := by
    have h1 := Nat.mul_le_mul_left C hpow1
    have h2 := Nat.mul_le_mul_left (C * 2 ^ d) hlogpow
    have h3 : C * (2 ^ d * ((n + Nat.log 2 (L + 2) + 2) ^ d + (Nat.log 2 (Δ + 2)) ^ d))
            = C * 2 ^ d * (n + Nat.log 2 (L + 2) + 2) ^ d + C * 2 ^ d * (Nat.log 2 (Δ + 2)) ^ d := by ring
    have h4 : C * 2 ^ d * (2 ^ d * t ^ d + (2 * d) ^ d * ((Δ + 2) / 2 ^ t))
            = C * 2 ^ d * 2 ^ d * t ^ d + C * 2 ^ d * ((2 * d) ^ d * ((Δ + 2) / 2 ^ t)) := by ring
    omega
  change L + C * (n + Nat.log 2 (L + Δ + 2) + 1) ^ d ≤ L + Δ
  omega

/-- Exact formula for `polylogFP`: coefficient `1` on `L`, polynomial in `n + log L`. -/
theorem polylogFP_eq (L n C d : ℕ) :
    polylogFP L n C d =
      L + 2 * (C * 2 ^ d * (n + Nat.log 2 (L + 2) + 2) ^ d +
        C * 2 ^ d * 2 ^ d * (Nat.log 2 (2 * C * 2 ^ d * (2 * d) ^ d) + 1) ^ d + 1) := rfl

/-- Elementary numeral-length bound: `k > 2^(R / a + 1)` implies `R ≤ lam a c₀ k`. -/
theorem const_le_lam_of_gt_pow (a c₀ R k : ℕ) (ha : 1 ≤ a)
    (hk : 2 ^ (R / a + 1) < k) :
    R ≤ lam a c₀ k := by
  have hlog : R / a + 1 ≤ Nat.log 2 k := by
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_lt hk)
  unfold lam
  have hdiv := Nat.div_add_mod R a
  have hmod := Nat.mod_lt R (by omega : 0 < a)
  have hmul : a * (R / a + 1) ≤ a * Nat.log 2 k := Nat.mul_le_mul_left a hlog
  have : a * (R / a + 1) = a * (R / a) + a := by ring
  omega

end Arithmetic

/-! ## Uniform finite search with no regularity witness supplied as input -/

/-- External consequence of the internal certificates, for the chosen expansion `E`. -/
def Regular (E len f : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ K, ∀ k : ℕ, K < k → E (2 * len k) + b * len k ≤ f k

theorem excludes_bounded_ratio {E len f : ℕ → ℕ} (hpos : ∀ k, 0 < len k)
    (h : Regular E len f) (hsmall : ∃ C K : ℕ, ∀ k, K < k → f k ≤ C * len k) : False := by
  obtain ⟨C, K, hK⟩ := hsmall
  obtain ⟨J, hJ⟩ := h (C + 1) (by omega)
  let n := J + K + 1
  have h₁ := hK n (by unfold n; omega)
  have h₂ := hJ n (by unfold n; omega)
  rw [Nat.add_mul, one_mul] at h₂
  have := hpos n
  omega

/-- `small i w` is a checked bounded-ratio certificate indexed by search position
`w`. `tail i k l` is a checked tail proof with threshold `k` and length `l`.
Specialize the finite type to the syntactically bounded premise instances. -/
def Covered {I : Type*} (small : I → ℕ → Prop) (tail : I → ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∀ i, (∃ w ≤ n, small i w) ∨ (∃ k ≤ n, ∃ l ≤ n, tail i k l)

theorem finite_size_bound {I : Type*} [Fintype I] (E len : ℕ → ℕ) (f : I → ℕ → ℕ)
    (small : I → ℕ → Prop) (large : I → Prop) (tail : I → ℕ → ℕ → Prop)
    (hpos : ∀ k, 0 < len k)
    (sound : ∀ i w, small i w → ∃ C K : ℕ, ∀ k, K < k → f i k ≤ C * len k)
    (split : ∀ i, (∃ w, small i w) ∨ large i)
    (compile : ∀ i, large i → ∃ k l, tail i k l) :
    ∃ n, Covered small tail n ∧ (∀ m, Covered small tail m → n ≤ m) ∧
      ∀ i, Regular E len (f i) → ∃ k ≤ n, ∃ l ≤ n, tail i k l := by
  classical
  have each : ∀ i, ∃ n : ℕ, (∃ w ≤ n, small i w) ∨ (∃ k ≤ n, ∃ l ≤ n, tail i k l) := by
    intro i
    rcases split i with ⟨w, hw⟩ | hi
    · exact ⟨w, Or.inl ⟨w, le_rfl, hw⟩⟩
    · obtain ⟨k, l, hl⟩ := compile i hi
      exact ⟨max k l, Or.inr ⟨k, le_max_left _ _, l, le_max_right _ _, hl⟩⟩
  choose height cert using each
  have ex : ∃ n, Covered small tail n := by
    refine ⟨Finset.univ.sup height, ?_⟩
    intro i
    have hi : height i ≤ Finset.univ.sup height := Finset.le_sup (Finset.mem_univ i)
    rcases cert i with ⟨w, hw, hw'⟩ | ⟨k, hk, l, hl, ht⟩
    · exact Or.inl ⟨w, hw.trans hi, hw'⟩
    · exact Or.inr ⟨k, hk.trans hi, l, hl.trans hi, ht⟩
  have h := Nat.find_spec ex
  refine ⟨Nat.find ex, h, fun _ hm => Nat.find_min' ex hm, ?_⟩
  intro i hi
  rcases h i with ⟨w, _, hw⟩ | ht
  · exact (excludes_bounded_ratio hpos hi (sound i w hw)).elim
  · exact ht

/-! ## Section 2: Abstract resource-bounded proof system and factored PBL -/

section BoundedSystem

/-- An abstract calculus with charged tail operations. Its rules are hypotheses,
including the guarded specialization and proof-length accounting. -/
structure BoundedSystem where
  Formula : Type
  ParamFormula : Type
  plen : ParamFormula → ℕ
  flen : Formula → ℕ
  pImp : ParamFormula → ParamFormula → ParamFormula
  cImp : Formula → ParamFormula → ParamFormula
  all : ParamFormula → Formula
  box : (ℕ → ℕ) → ParamFormula → ParamFormula
  boxC : ℕ → Formula → Formula
  /-- `Prov N φ`: `S ⊢_{≤ N} φ`. -/
  Prov : ℕ → Formula → Prop
  /-- `ProvTail K N φ`: `S ⊢_{≤ N} ∀ k > K, φ(k)`. -/
  ProvTail : ℕ → ℕ → ParamFormula → Prop
  /-- `ProvCmp K N u v`: `S ⊢_{≤ N} ∀ k > K, u(k) ≤ v(k)`. -/
  ProvCmp : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  /-- Uniform-cost numeral-length function `λ(k) = a_lam * ⌊log₂ k⌋ + c_lam`. -/
  a_lam : ℕ
  c_lam : ℕ
  ha_lam : 1 ≤ a_lam
  /-- Expansion function `E` and its certified monotone upper bound `E_sharp`. -/
  E : ℕ → ℕ
  E_sharp : ℕ → ℕ
  E_le_sharp : ∀ m, E m ≤ E_sharp m
  E_sharp_mono : ∀ {m n}, m ≤ n → E_sharp m ≤ E_sharp n
  /-- Explicit per-rule symbol-length constants:
  quantifier distribution `C_qd`, implication distribution `c_imp`, projection/gluing `c_proj`,
  parametric diagonalization cost `d_param`, and assembly step cost `c_step`. -/
  C_qd : ℕ
  c_imp : ℕ
  c_proj : ℕ
  d_param : ℕ → ℕ
  c_step : ℕ → ℕ
  /-- Monotonicity in proof length and tail threshold. -/
  prov_mono : ∀ {N₁ N₂ φ}, N₁ ≤ N₂ → Prov N₁ φ → Prov N₂ φ
  provTail_mono : ∀ {K₁ K₂ N₁ N₂ φ}, K₁ ≤ K₂ → N₁ ≤ N₂ → ProvTail K₁ N₁ φ → ProvTail K₂ N₂ φ
  cmp_mono : ∀ {K₁ K₂ L₁ L₂ u v}, K₁ ≤ K₂ → L₁ ≤ L₂ → ProvCmp K₁ L₁ u v → ProvCmp K₂ L₂ u v
  /-- Bounded necessitation on closed sentences. -/
  bounded_nec : ∀ {N φ}, Prov N φ → Prov (E N) (boxC N φ)
  /-- Parametric diagonal lemma + internalized forward implication + bounded inner
  necessitation + standing expansion certificate + reverse fixed-point chaining
  (with the reflection premise `H := ∀ k, □_{f(k)} p(k) → p(k)` kept as an
  assumption, never expanded inside the universal proof). -/
  diag_factored :
    ∀ (p : ParamFormula) (f g price : ℕ → ℕ) (γ f_size : ℕ),
      (price = E ∨ price = E_sharp) →
      ∃ ψ : ParamFormula,
        let n_fwd := d_param (plen p + γ) + c_proj
        let D₀ := C_qd + 2 * n_fwd + 2 * c_imp
        let N₃ := E n_fwd + c_step (plen p + γ)
        ∀ (K₁ L_cmp : ℕ),
          ProvCmp K₁ L_cmp (fun k => g k + price (g k) + D₀ + lam a_lam c_lam k) f →
          let N₅ := N₃ + L_cmp + c_step (plen p + γ + f_size + Nat.log 2 (K₁ + 2))
          ProvTail K₁ N₅ (cImp (all (pImp (box f p) p)) ψ) ∧
          ProvTail K₁ N₅ (cImp (all (pImp (box f p) p)) (pImp (box g ψ) p))
  /-- Guarded quantifier distribution on `H → ψ(k)` followed by closed-antecedent
  implication distribution against `□_L H`. -/
  factored_qd_mp :
    ∀ {K₁ N₅ L cost_qd : ℕ} {H : Formula} {ψ : ParamFormula},
      ProvTail K₁ N₅ (cImp H ψ) →
      Prov (E L) (boxC L H) →
      ProvTail K₁ (E L + E N₅ + cost_qd)
        (box (fun k => L + C_qd + 2 * N₅ + c_imp + lam a_lam c_lam k) ψ)
  /-- Tail box-budget enlargement from an internal comparison certificate. -/
  box_enlarge :
    ∀ {K₁ K₂ N L_cmp : ℕ} {u v : ℕ → ℕ} {ψ : ParamFormula},
      K₁ ≤ K₂ →
      ProvTail K₁ N (box u ψ) →
      ProvCmp K₂ L_cmp u v →
      ProvTail K₂ (N + L_cmp + c_proj) (box v ψ)
  /-- Final modus ponens assembling `∀ k > K₂, p(k)`. -/
  final_mp :
    ∀ {K₁ K₂ N_a L N_b : ℕ} {H : Formula} {g : ℕ → ℕ} {ψ p : ParamFormula},
      K₁ ≤ K₂ →
      ProvTail K₁ N_a (cImp H (pImp (box g ψ) p)) →
      Prov L H →
      ProvTail K₂ N_b (box g ψ) →
      ProvTail K₂ (N_a + L + N_b + c_proj) p
  /-- Transitivity of internal comparison certificates. -/
  cmp_trans :
    ∀ {K₁ K₂ L₁ L₂ : ℕ} {u w v : ℕ → ℕ},
      ProvCmp K₁ L₁ u w →
      ProvCmp K₂ L₂ w v →
      ProvCmp (max K₁ K₂) (L₁ + L₂ + c_proj) u v
  /-- Elementary `lam`-threshold certificates in `S` (justified by `const_le_lam_of_gt_pow`). -/
  cmp_add_lam_le_two_lam :
    ∀ (R : ℕ),
      ProvCmp (2 ^ (R / a_lam + 1)) (c_step (Nat.log 2 (R + 2)))
        (fun k => R + lam a_lam c_lam k) (fun k => 2 * lam a_lam c_lam k)
  cmp_two_lam_bridge :
    ∀ (D₀ : ℕ),
      ProvCmp (2 ^ (D₀ / a_lam + 1)) (c_step (Nat.log 2 (D₀ + 2)))
        (fun k => 2 * lam a_lam c_lam k + E (2 * lam a_lam c_lam k) + D₀ + lam a_lam c_lam k)
        (fun k => E (2 * lam a_lam c_lam k) + 4 * lam a_lam c_lam k)
  /-- Constant shift comparison: if `A ≤ M`, then `S` proves `∀ k > 0, A + λ(k) ≤ M + λ(k)`. -/
  cmp_shift_le :
    ∀ {A M : ℕ}, A ≤ M →
      ProvCmp 0 (c_step (Nat.log 2 (M + 2)))
        (fun k => A + lam a_lam c_lam k) (fun k => M + lam a_lam c_lam k)

/-- Conditional charged bound, using the actual expansion at `b = 4`.
This lemma takes the certificate as input. The finite-search result above
uses a different construction and needs no such input. -/
theorem single_certificate_pbl
    (S : BoundedSystem) (p : S.ParamFormula) (f : ℕ → ℕ) (f_size L K_reg L_reg cost_qd : ℕ)
    (hPrem : S.Prov L (S.all (S.pImp (S.box f p) p)))
    (hReg4 : S.ProvCmp K_reg L_reg
      (fun k => S.E (2 * lam S.a_lam S.c_lam k) + 4 * lam S.a_lam S.c_lam k) f) :
    let n_fwd := S.d_param (S.plen p + 1) + S.c_proj
    let D₀ := S.C_qd + 2 * n_fwd + 2 * S.c_imp
    let K₁ := max (2 ^ (D₀ / S.a_lam + 1)) K_reg
    let L_cmp := S.c_step (Nat.log 2 (D₀ + 2)) + L_reg + S.c_proj
    let N₃ := S.E n_fwd + S.c_step (S.plen p + 1)
    let N₅ := N₃ + L_cmp + S.c_step (S.plen p + 1 + f_size + Nat.log 2 (K₁ + 2))
    let R := L + S.C_qd + 2 * N₅ + S.c_imp
    let k_hat := max K₁ (2 ^ (R / S.a_lam + 1))
    let Λ := N₅ + L + (S.E L + S.E N₅ + cost_qd + S.c_step (Nat.log 2 (R + 2)) + S.c_proj) + S.c_proj
    S.ProvTail k_hat Λ p := by
  intro n_fwd D₀ K₁ L_cmp N₃ N₅ R k_hat Λ
  set g : ℕ → ℕ := fun k => 2 * lam S.a_lam S.c_lam k
  have hCmp1 : S.ProvCmp K₁ L_cmp
      (fun k => g k + S.E (g k) + D₀ + lam S.a_lam S.c_lam k) f :=
    S.cmp_trans (S.cmp_two_lam_bridge D₀) hReg4
  obtain ⟨ψ, hDiag⟩ := S.diag_factored p f g S.E 1 f_size (Or.inl rfl)
  have ⟨hFact, hChain⟩ := hDiag K₁ L_cmp hCmp1
  have hNecPrem := S.bounded_nec hPrem
  have hBox1 := S.factored_qd_mp (cost_qd := cost_qd) hFact hNecPrem
  have hCmp2 : S.ProvCmp k_hat (S.c_step (Nat.log 2 (R + 2)))
      (fun k => R + lam S.a_lam S.c_lam k) g :=
    S.cmp_mono (le_max_right K₁ _) le_rfl (S.cmp_add_lam_le_two_lam R)
  have hBox2 := S.box_enlarge (le_max_left K₁ _) hBox1 hCmp2
  exact S.final_mp (le_max_left K₁ _) hChain hPrem hBox2

/-- **Theorem 2 (Shifted-Budget Factored-Premise Theorem).**
Using the shifted budget `g(k) = M + λ(k)`, all three internal comparisons collapse to
ONE comparison certificate `g(k) + E_sharp(g(k)) + D₀ + λ(k) ≤ f(k)` on `k > K₁` and
ONE scalar fixed-point condition `L + C_qd + 2 * N₅ + c_imp ≤ M`. -/
theorem shifted_budget_pbl
    (S : BoundedSystem) (p : S.ParamFormula) (f : ℕ → ℕ)
    (f_size L M K₁ L_cmp cost_qd : ℕ)
    (hPrem : S.Prov L (S.all (S.pImp (S.box f p) p)))
    (hCmp : S.ProvCmp K₁ L_cmp
      (fun k => (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
        (S.C_qd + 2 * (S.d_param (S.plen p + Nat.log 2 (M + 2) + 1) + S.c_proj) + 2 * S.c_imp) +
        lam S.a_lam S.c_lam k) f)
    (hFP : L + S.C_qd +
      2 * (S.E (S.d_param (S.plen p + Nat.log 2 (M + 2) + 1) + S.c_proj) +
        S.c_step (S.plen p + Nat.log 2 (M + 2) + 1) + L_cmp +
        S.c_step (S.plen p + Nat.log 2 (M + 2) + 1 + f_size + Nat.log 2 (K₁ + 2))) +
      S.c_imp ≤ M) :
    let γ := Nat.log 2 (M + 2) + 1
    let n_fwd := S.d_param (S.plen p + γ) + S.c_proj
    let N₃ := S.E n_fwd + S.c_step (S.plen p + γ)
    let N₅ := N₃ + L_cmp + S.c_step (S.plen p + γ + f_size + Nat.log 2 (K₁ + 2))
    let Λ := N₅ + L + (S.E L + S.E N₅ + cost_qd + S.c_step (Nat.log 2 (M + 2)) + S.c_proj) + S.c_proj
    S.ProvTail K₁ Λ p := by
  intro γ n_fwd N₃ N₅ Λ
  set g : ℕ → ℕ := fun k => M + lam S.a_lam S.c_lam k
  have hAssoc : S.plen p + (Nat.log 2 (M + 2) + 1) = S.plen p + Nat.log 2 (M + 2) + 1 := by ring
  obtain ⟨ψ, hDiag⟩ := S.diag_factored p f g S.E_sharp γ f_size (Or.inr rfl)
  have hCmp' : S.ProvCmp K₁ L_cmp
      (fun k => g k + S.E_sharp (g k) +
        (S.C_qd + 2 * (S.d_param (S.plen p + γ) + S.c_proj) + 2 * S.c_imp) +
        lam S.a_lam S.c_lam k) f := by
    simpa [g, γ, hAssoc] using hCmp
  have ⟨hFact, hChain⟩ := hDiag K₁ L_cmp hCmp'
  have hNecPrem := S.bounded_nec hPrem
  have hBox1 := S.factored_qd_mp (cost_qd := cost_qd) hFact hNecPrem
  have hFP' : L + S.C_qd + 2 * N₅ + S.c_imp ≤ M := by
    simpa [N₅, N₃, n_fwd, γ, hAssoc] using hFP
  have hCmp2 : S.ProvCmp K₁ (S.c_step (Nat.log 2 (M + 2)))
      (fun k => L + S.C_qd + 2 * N₅ + S.c_imp + lam S.a_lam S.c_lam k) g :=
    S.cmp_mono (Nat.zero_le K₁) le_rfl (S.cmp_shift_le hFP')
  have hBox2 := S.box_enlarge le_rfl hBox1 hCmp2
  exact S.final_mp le_rfl hChain hPrem hBox2

/-! ## Section 3: End-to-end explicit polynomial/linear bounds for `f(k) = k` -/

/-- **Corollary 2a (MAIS-O15 Target: Identity Budget + Certified Linear Expansion).**
Suppose `E_sharp(m) = α * m + β` (certified linear expansion), `f(k) = k`, and the
parametric diagonalization and assembly costs satisfy a polynomial bound
`N_5(M) ≤ C_poly * (|p| + log(M+2) + 1)^q` with `q ≥ 1`.
Then for EVERY integer `s ≥ 2`, there is an EXPLICIT closed-form threshold `k̂` and
final proof length `Λ` such that:
- `S ⊢_{≤ Λ} ∀ k > k̂, p(k)`,
- `k̂` is **linear in `L`** (leading factor `s/(s-1) * (α + 1) * L`) and **polynomial in `L + |p|`**,
- `Λ` is **linear in `L`** (leading factor `(α + 1) * L`) and **polynomial in `L + |p|`**. -/
theorem identity_linear_bounds
    (S : BoundedSystem) (p : S.ParamFormula) (L α β s C_poly q cost_qd : ℕ)
    (hs : 2 ≤ s) (hq : 1 ≤ q)
    (hLinE : ∀ m, S.E_sharp m = α * m + β)
    (hPrem : S.Prov L (S.all (S.pImp (S.box id p) p)))
    (hCmpLin : ∀ (M D₀ : ℕ),
      let A := (α + 1) * M + D₀ + β
      let B := α + 2
      S.ProvCmp (K_lin S.a_lam S.c_lam A B s)
        (S.c_step (Nat.log 2 (A + B + 2)))
        (fun k => (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
          D₀ + lam S.a_lam S.c_lam k) id)
    (hPolyCost : ∀ (M : ℕ),
      let γ := Nat.log 2 (M + 2) + 1
      let n_fwd := S.d_param (S.plen p + γ) + S.c_proj
      let D₀ := S.C_qd + 2 * n_fwd + 2 * S.c_imp
      let A := (α + 1) * M + D₀ + β
      let B := α + 2
      let K₁ := K_lin S.a_lam S.c_lam A B s
      let L_cmp := S.c_step (Nat.log 2 (A + B + 2))
      let N₅ := S.E n_fwd + S.c_step (S.plen p + γ) + L_cmp +
                S.c_step (S.plen p + γ + 1 + Nat.log 2 (K₁ + 2))
      S.C_qd + 2 * N₅ + S.c_imp ≤ C_poly * (S.plen p + Nat.log 2 (M + 2) + 1) ^ q) :
    let M := polylogFP L (S.plen p) C_poly q
    let γ := Nat.log 2 (M + 2) + 1
    let n_fwd := S.d_param (S.plen p + γ) + S.c_proj
    let D₀ := S.C_qd + 2 * n_fwd + 2 * S.c_imp
    let A := (α + 1) * M + D₀ + β
    let B := α + 2
    let k_hat := K_lin S.a_lam S.c_lam A B s
    let L_cmp := S.c_step (Nat.log 2 (A + B + 2))
    let N₅ := S.E n_fwd + S.c_step (S.plen p + γ) + L_cmp +
              S.c_step (S.plen p + γ + 1 + Nat.log 2 (k_hat + 2))
    let Λ := N₅ + L + (S.E L + S.E N₅ + cost_qd + S.c_step (Nat.log 2 (M + 2)) + S.c_proj) + S.c_proj
    S.ProvTail k_hat Λ p ∧
    M = L + 2 * (C_poly * 2 ^ q * (S.plen p + Nat.log 2 (L + 2) + 2) ^ q +
        C_poly * 2 ^ q * 2 ^ q * (Nat.log 2 (2 * C_poly * 2 ^ q * (2 * q) ^ q) + 1) ^ q + 1) ∧
    (∀ k, k_hat ≤ k → (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
      D₀ + lam S.a_lam S.c_lam k ≤ k) ∧
    Λ ≤ (α + 1) * L + β + (α + 1) * N₅ + β + cost_qd + S.c_step (Nat.log 2 (M + 2)) + 2 * S.c_proj := by
  intro M γ n_fwd D₀ A B k_hat L_cmp N₅ Λ
  have hAssoc : S.plen p + (Nat.log 2 (M + 2) + 1) = S.plen p + Nat.log 2 (M + 2) + 1 := by ring
  have hFP : L + S.C_qd + 2 * N₅ + S.c_imp ≤ M := by
    have h1 := hPolyCost M
    have h2 := polylogFP_spec L (S.plen p) C_poly q hq
    dsimp only [M, γ, n_fwd, D₀, A, B, k_hat, L_cmp, N₅] at h1 ⊢
    omega
  have hProv : S.ProvTail k_hat Λ p := by
    have hCmpM : S.ProvCmp k_hat L_cmp
        (fun k => (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
          D₀ + lam S.a_lam S.c_lam k) id := hCmpLin M D₀
    have hRes := shifted_budget_pbl S p id 1 L M k_hat L_cmp cost_qd hPrem
      (by simpa only [D₀, n_fwd, γ, hAssoc] using hCmpM)
      (by simpa only [N₅, n_fwd, γ, hAssoc] using hFP)
    simpa only [N₅, n_fwd, γ, Λ] using hRes
  refine ⟨hProv, polylogFP_eq L (S.plen p) C_poly q, ?_, ?_⟩
  · intro k hk
    have hdom := linear_lam_domination S.a_lam S.c_lam A B s k hs hk
    rw [hLinE]
    have hEq : (M + lam S.a_lam S.c_lam k) + (α * (M + lam S.a_lam S.c_lam k) + β) +
               D₀ + lam S.a_lam S.c_lam k = A + B * lam S.a_lam S.c_lam k := by
      dsimp [A, B]; ring
    omega
  · have hEL : S.E L ≤ α * L + β := by rw [← hLinE L]; exact S.E_le_sharp L
    have hEN5 : S.E N₅ ≤ α * N₅ + β := by rw [← hLinE N₅]; exact S.E_le_sharp N₅
    have hαL : (α + 1) * L = α * L + L := by ring
    have hαN5 : (α + 1) * N₅ = α * N₅ + N₅ := by ring
    dsimp only [Λ]
    omega

/-- **Corollary 2b (Identity Budget + Certified Polynomial Expansion of Degree `r ≥ 1`).**
For ANY certified polynomial expansion bound `E_sharp(m) = α * m^r + β` (`r ≥ 1`),
both the threshold `k̂` and final proof length `Λ` remain polynomial in `L + |p|`
(specifically degree `r` in `L`). -/
theorem identity_poly_bounds
    (S : BoundedSystem) (p : S.ParamFormula) (L α β r C_poly q cost_qd : ℕ)
    (hr : 1 ≤ r) (hq : 1 ≤ q)
    (hPolyE : ∀ m, S.E_sharp m = α * m ^ r + β)
    (hPrem : S.Prov L (S.all (S.pImp (S.box id p) p)))
    (hCmpPoly : ∀ (M D₀ : ℕ),
      let A := α * 2 ^ r * M ^ r + M + D₀ + β
      let B := α * 2 ^ r + 2
      S.ProvCmp (K_poly S.a_lam S.c_lam r A B)
        (S.c_step (Nat.log 2 (A + B + 2)))
        (fun k => (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
          D₀ + lam S.a_lam S.c_lam k) id)
    (hPolyCost : ∀ (M : ℕ),
      let γ := Nat.log 2 (M + 2) + 1
      let n_fwd := S.d_param (S.plen p + γ) + S.c_proj
      let D₀ := S.C_qd + 2 * n_fwd + 2 * S.c_imp
      let A := α * 2 ^ r * M ^ r + M + D₀ + β
      let B := α * 2 ^ r + 2
      let K₁ := K_poly S.a_lam S.c_lam r A B
      let L_cmp := S.c_step (Nat.log 2 (A + B + 2))
      let N₅ := S.E n_fwd + S.c_step (S.plen p + γ) + L_cmp +
                S.c_step (S.plen p + γ + 1 + Nat.log 2 (K₁ + 2))
      S.C_qd + 2 * N₅ + S.c_imp ≤ C_poly * (S.plen p + Nat.log 2 (M + 2) + 1) ^ q) :
    let M := polylogFP L (S.plen p) C_poly q
    let γ := Nat.log 2 (M + 2) + 1
    let n_fwd := S.d_param (S.plen p + γ) + S.c_proj
    let D₀ := S.C_qd + 2 * n_fwd + 2 * S.c_imp
    let A := α * 2 ^ r * M ^ r + M + D₀ + β
    let B := α * 2 ^ r + 2
    let k_hat := K_poly S.a_lam S.c_lam r A B
    let L_cmp := S.c_step (Nat.log 2 (A + B + 2))
    let N₅ := S.E n_fwd + S.c_step (S.plen p + γ) + L_cmp +
              S.c_step (S.plen p + γ + 1 + Nat.log 2 (k_hat + 2))
    let Λ := N₅ + L + (S.E L + S.E N₅ + cost_qd + S.c_step (Nat.log 2 (M + 2)) + S.c_proj) + S.c_proj
    S.ProvTail k_hat Λ p ∧
    (∀ k, k_hat ≤ k → (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
      D₀ + lam S.a_lam S.c_lam k ≤ k) ∧
    Λ ≤ α * L ^ r + L + β + α * N₅ ^ r + N₅ + β + cost_qd + S.c_step (Nat.log 2 (M + 2)) + 2 * S.c_proj := by
  intro M γ n_fwd D₀ A B k_hat L_cmp N₅ Λ
  have hAssoc : S.plen p + (Nat.log 2 (M + 2) + 1) = S.plen p + Nat.log 2 (M + 2) + 1 := by ring
  have hFP : L + S.C_qd + 2 * N₅ + S.c_imp ≤ M := by
    have h1 := hPolyCost M
    have h2 := polylogFP_spec L (S.plen p) C_poly q hq
    dsimp only [M, γ, n_fwd, D₀, A, B, k_hat, L_cmp, N₅] at h1 ⊢
    omega
  have hProv : S.ProvTail k_hat Λ p := by
    have hCmpM : S.ProvCmp k_hat L_cmp
        (fun k => (M + lam S.a_lam S.c_lam k) + S.E_sharp (M + lam S.a_lam S.c_lam k) +
          D₀ + lam S.a_lam S.c_lam k) id := hCmpPoly M D₀
    have hRes := shifted_budget_pbl S p id 1 L M k_hat L_cmp cost_qd hPrem
      (by simpa only [D₀, n_fwd, γ, hAssoc] using hCmpM)
      (by simpa only [N₅, n_fwd, γ, hAssoc] using hFP)
    simpa only [N₅, n_fwd, γ, Λ] using hRes
  refine ⟨hProv, ?_, ?_⟩
  · intro k hk
    have hdom := poly_lam_domination S.a_lam S.c_lam r A B k hr hk
    rw [hPolyE]
    have hpow := add_pow_le_two_pow_mul M (lam S.a_lam S.c_lam k) r
    have hlam_le : lam S.a_lam S.c_lam k ≤ (lam S.a_lam S.c_lam k) ^ r :=
      Nat.le_self_pow (by omega : r ≠ 0) (lam S.a_lam S.c_lam k)
    have h1 : α * (M + lam S.a_lam S.c_lam k) ^ r ≤
        α * 2 ^ r * M ^ r + α * 2 ^ r * (lam S.a_lam S.c_lam k) ^ r := by
      have := Nat.mul_le_mul_left α hpow
      linarith
    have h2 : (M + lam S.a_lam S.c_lam k) + (α * (M + lam S.a_lam S.c_lam k) ^ r + β) +
              D₀ + lam S.a_lam S.c_lam k ≤ A + B * (lam S.a_lam S.c_lam k) ^ r := by
      dsimp [A, B]
      nlinarith
    exact h2.trans hdom
  · have hEL : S.E L ≤ α * L ^ r + β := by rw [← hPolyE L]; exact S.E_le_sharp L
    have hEN5 : S.E N₅ ≤ α * N₅ ^ r + β := by rw [← hPolyE N₅]; exact S.E_le_sharp N₅
    dsimp [Λ]
    omega

end BoundedSystem

/-! ## Section 4: Matching sharp lower bounds -/

section LowerBounds

/-- Strings of length at most `m'` over an alphabet of size `σ`. -/
abbrev StringsLe (σ m' : ℕ) := (j : Fin (m' + 1)) × (Fin j.val → Fin σ)

lemma sum_pow_lt_pow (σ m' : ℕ) (hσ : 2 ≤ σ) :
    (∑ j ∈ Finset.range (m' + 1), σ ^ j) < σ ^ (m' + 1) := by
  induction m' with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : σ ^ (k + 1) + σ ^ (k + 1) ≤ σ * σ ^ (k + 1) := by
      have : 2 * σ ^ (k + 1) ≤ σ * σ ^ (k + 1) := Nat.mul_le_mul_right _ hσ
      omega
    have hpow : σ * σ ^ (k + 1) = σ ^ (k + 1 + 1) := by ring
    omega

/-- **Theorem 3a (Pigeonhole Counting for Incompressible Bounded-Henkin Sentences).**
Over any finite alphabet of size `σ ≥ 2`, if `σ ^ (m' + 1) ≤ 2 ^ n`, then for ANY
injective family of `2 ^ n` sentences `θ : Fin (2 ^ n) → Formula` and ANY proof
decoder `decode : StringsLe σ m' → Option Formula`, there exists an index `s` such
that `θ s` has NO proof of length at most `m'`. -/
theorem pigeonhole_unproved_sentence
    {Formula : Type} (σ m' n : ℕ) (hσ : 2 ≤ σ) (hn : σ ^ (m' + 1) ≤ 2 ^ n)
    (θ : Fin (2 ^ n) → Formula) (hInj : Function.Injective θ)
    (decode : StringsLe σ m' → Option Formula) :
    ∃ s : Fin (2 ^ n), ∀ w : StringsLe σ m', decode w ≠ some (θ s) := by
  by_contra hAll
  push Not at hAll
  choose f hf using hAll
  have hfInj : Function.Injective f := by
    intro s₁ s₂ heq
    have h1 := hf s₁
    have h2 := hf s₂
    rw [heq] at h1
    exact hInj (Option.some.inj (h1.symm.trans h2))
  have hcard_le : Fintype.card (Fin (2 ^ n)) ≤ Fintype.card (StringsLe σ m') :=
    Fintype.card_le_of_injective f hfInj
  have hcard_str : Fintype.card (StringsLe σ m') = ∑ j ∈ Finset.range (m' + 1), σ ^ j := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => σ ^ j) (m' + 1)]
  rw [Fintype.card_fin, hcard_str] at hcard_le
  have hlt := sum_pow_lt_pow σ m' hσ
  omega

/-- **Theorem 3b (Threshold Lower Bound from Consistency Alone).**
If `S` is consistent and proves `¬ p(m)`, then any valid tail threshold `k̂` with
`S ⊢ ∀ k > k̂, p(k)` MUST satisfy `m ≤ k̂`. -/
theorem henkin_threshold_lower_bound
    {Formula : Type} (Thm : Formula → Prop) (neg : Formula → Formula)
    (hCons : ∀ φ, ¬ (Thm φ ∧ Thm (neg φ)))
    (p : ℕ → Formula) (m k_hat : ℕ)
    (hRefute : Thm (neg (p m)))
    (hTail : ∀ k, k_hat < k → Thm (p k)) :
    m ≤ k_hat := by
  by_contra hlt
  have hm : k_hat < m := Nat.lt_of_not_ge hlt
  exact hCons (p m) ⟨hTail m hm, hRefute⟩

/-- **Theorem 3c (Transfer of Ordinary Löb Proof-Length Lower Bounds `F_S` to `Λ`).**
For any constant formula `p(k) ≡ P`, if `∀ k > k̂, P` has a proof of length `Λ` and
instantiating it at `k = k̂ + 1` adds at most `spec_cost` symbols, then
`Λ + spec_cost` bounds the shortest proof length `min_len P` from above. -/
theorem lambda_transfer_from_F
    {Formula : Type} (Prov : ℕ → Formula → Prop) (P : Formula)
    (min_len Λ spec_cost : ℕ)
    (hMin : ∀ N, Prov N P → min_len ≤ N)
    (hSpec : Prov (Λ + spec_cost) P) :
    min_len ≤ Λ + spec_cost :=
  hMin (Λ + spec_cost) hSpec

/-- **Theorem 3d (Busy-Beaver Uncomputability Obstruction Outside `B`).**
For any halting step count `t : ℕ`, the halting-gated budget
  `f_halt t k := if t < k then k else 0`
and predicate `p_halt t k := (t < k)` satisfy:
1. `f_halt t` agrees with `id` for all `k > t` (hence is internally regular whenever `id` is),
2. for every `k`, whenever `f_halt t k > 0` we have `p_halt t k` (so `□_{f(k)} p(k) → p(k)`
   holds vacuously at `k ≤ t` where `f(k) = 0`, and trivially at `k > t`),
3. every valid threshold `k̂` with `∀ k > k̂, p_halt t k` satisfies `t ≤ k̂`. -/
def f_halt (t k : ℕ) : ℕ := if t < k then k else 0

theorem busy_beaver_obstruction (t : ℕ) :
    (∀ k, t < k → f_halt t k = k) ∧
    (∀ k, 0 < f_halt t k → t < k) ∧
    (∀ k_hat, (∀ k, k_hat < k → t < k) → t ≤ k_hat) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    simp [f_halt, hk]
  · intro k hk
    by_contra hle
    simp [f_halt, hle] at hk
  · intro k_hat hTail
    by_contra hlt
    have ht : k_hat < t := Nat.lt_of_not_ge hlt
    have := hTail t ht
    omega

end LowerBounds

/-! ## Section 5: General efficient proof systems `S` (A1:86–148) -/

section GeneralSystems

/-- **Theorem 5a (Unconditional External Specialization for Every Efficient `S`).**
For any consistent proof system `S` with quantifier distribution (`hQD`) and
finite-check refutation of false bounded provability claims (`hFiniteCheck`, A1:135, 358),
every standard numeral instance of a universally proved statement has an actual `S`-proof
within the quantifier-distribution bound `B m`, with no assumptions on Hilbert records
or binary syntax. -/
theorem external_specialization_of_qd
    {Formula : Type} (Thm : Formula → Prop) (Prov : ℕ → Formula → Prop)
    (box : ℕ → Formula → Formula) (neg : Formula → Formula)
    (hCons : ∀ φ, ¬ (Thm φ ∧ Thm (neg φ)))
    (hFiniteCheck : ∀ b φ, ¬ Prov b φ → Thm (neg (box b φ)))
    (φ : ℕ → Formula) (B : ℕ → ℕ)
    (hQD : ∀ m, Thm (box (B m) (φ m))) :
    ∀ m, Prov (B m) (φ m) := by
  intro m
  by_contra hNot
  exact hCons (box (B m) (φ m)) ⟨hQD m, hFiniteCheck (B m) (φ m) hNot⟩

/-- **Theorem 5b (Unconditional Two-Sided Lower Bound on Monotone Numeral Length).**
In any consistent proof system over a finite alphabet of size `σ ≥ 2`, if numerals are
distinct strings `numStr : ℕ → List (Fin σ)` whose length function `lam k = (numStr k).length + 1`
is monotone (A1:148), then `Nat.log σ (k + 1) + 1 ≤ lam k` for every `k`. -/
theorem lam_log_lower_bound
    (σ : ℕ) (hσ : 2 ≤ σ) (lam : ℕ → ℕ)
    (numStr : ℕ → List (Fin σ))
    (hInj : Function.Injective numStr)
    (hLen : ∀ k, (numStr k).length + 1 = lam k)
    (hMono : Monotone lam)
    (k : ℕ) :
    Nat.log σ (k + 1) + 1 ≤ lam k := by
  have hPos : 1 ≤ lam k := by
    have := hLen k
    omega
  have hlen_le : ∀ j : Fin (k + 1), (numStr j.val).length < lam k := by
    intro j
    have h1 := hLen j.val
    have h2 : lam j.val ≤ lam k := hMono (Nat.le_of_lt_succ j.isLt)
    omega
  let embed : Fin (k + 1) → StringsLe σ (lam k - 1) := fun j =>
    ⟨⟨(numStr j.val).length, by have := hlen_le j; omega⟩,
     fun i => (numStr j.val)[i.val]'(by exact i.isLt)⟩
  have hEmbedInj : Function.Injective embed := by
    intro a b hab
    have hfst : (numStr a.val).length = (numStr b.val).length := by
      have h1 := congrArg (fun x => x.1.val) hab
      exact h1
    have hlist : numStr a.val = numStr b.val := by
      apply List.ext_getElem hfst
      intro i hia hib
      have hdep : ∀ (n m : ℕ) (hn : n < lam k - 1 + 1) (hm : m < lam k - 1 + 1)
          (hnm : n = m) (f : Fin n → Fin σ) (g : Fin m → Fin σ),
          (⟨⟨n, hn⟩, f⟩ : StringsLe σ (lam k - 1)) = ⟨⟨m, hm⟩, g⟩ →
          ∀ (idx : ℕ) (hidx : idx < n), f ⟨idx, hidx⟩ = g ⟨idx, hnm ▸ hidx⟩ := by
        intro n m hn hm hnm
        subst hnm
        intro f g hfg idx hidx
        have hfg' : f = g := eq_of_heq (Sigma.mk.inj_iff.mp hfg).2
        rw [hfg']
      exact hdep (numStr a.val).length (numStr b.val).length
        (by have := hlen_le a; omega) (by have := hlen_le b; omega) hfst
        (fun i => (numStr a.val)[i.val]'i.isLt)
        (fun i => (numStr b.val)[i.val]'i.isLt) hab i hia
    exact Fin.ext (hInj hlist)
  have hcard_le : Fintype.card (Fin (k + 1)) ≤ Fintype.card (StringsLe σ (lam k - 1)) :=
    Fintype.card_le_of_injective embed hEmbedInj
  have hcard_str : Fintype.card (StringsLe σ (lam k - 1)) =
      ∑ j ∈ Finset.range (lam k - 1 + 1), σ ^ j := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => σ ^ j) (lam k - 1 + 1)]
  rw [Fintype.card_fin, hcard_str] at hcard_le
  have hlt_pow : k + 1 < σ ^ lam k := by
    have h1 := sum_pow_lt_pow σ (lam k - 1) hσ
    have h2 : lam k - 1 + 1 = lam k := by omega
    rw [h2] at h1 hcard_le
    omega
  have hlog : Nat.log σ (k + 1) < lam k :=
    Nat.log_lt_of_lt_pow (by omega) hlt_pow
  omega

/-- **Theorem 5c (Exact Computability Criterion for Size-Only Bounds).**
Fix a budget type `Budget` with size function `Size`, regularity predicate `Reg`,
and finite-input validity predicate `ValidAt f L P B` (monotone in `B`), where
`PBL f ↔ ∀ L P, ∃ B, ValidAt f L P B`.
1. If a size-only bound `T L P F` covers every `f` with `Reg f`, then
   `sep f n := ∃ L ≤ n, ∃ P ≤ n, ¬ ValidAt f L P (T L P (Size f))` separates `¬PBL`
   from `Reg`.
2. Conversely, if a witness-indexed separator `sep : Budget → ℕ → Prop` marks every
   `f` with `¬PBL f` and never marks any `f` with `Reg f`, then on every finite size slice
   `S : Finset Budget`, the least joint height `n` at which every `f ∈ S` is marked by
   `sep f n ∨ ValidAt f L P n` exists and bounds every `f ∈ S` with `Reg f`. -/
theorem separator_of_size_bound
    {Budget : Type*} (Size : Budget → ℕ) (Reg : Budget → Prop)
    (ValidAt : Budget → ℕ → ℕ → ℕ → Prop)
    (T : ℕ → ℕ → ℕ → ℕ)
    (hBound : ∀ f L P, Reg f → ValidAt f L P (T L P (Size f))) :
    let PBL : Budget → Prop := fun f => ∀ L P, ∃ B, ValidAt f L P B
    let sep : Budget → ℕ → Prop :=
      fun f n => ∃ L ≤ n, ∃ P ≤ n, ¬ ValidAt f L P (T L P (Size f))
    (∀ f, ¬ PBL f → ∃ n, sep f n) ∧ (∀ f n, Reg f → ¬ sep f n) := by
  intro PBL sep
  refine ⟨?_, ?_⟩
  · intro f hNotPBL
    simp only [PBL, not_forall, not_exists] at hNotPBL
    rcases hNotPBL with ⟨L, P, hNoB⟩
    exact ⟨max L P, L, le_max_left L P, P, le_max_right L P, hNoB (T L P (Size f))⟩
  · intro f n hReg ⟨L, _, P, _, hNotValid⟩
    exact hNotValid (hBound f L P hReg)

theorem size_bound_of_separator
    {Budget : Type*} (Reg : Budget → Prop)
    (ValidAt : Budget → ℕ → ℕ → ℕ → Prop)
    (hValidMono : ∀ f L P B₁ B₂, B₁ ≤ B₂ → ValidAt f L P B₁ → ValidAt f L P B₂)
    (sep : Budget → ℕ → Prop)
    (hSepMono : ∀ f n₁ n₂, n₁ ≤ n₂ → sep f n₁ → sep f n₂)
    (hCoverFail : ∀ f, ¬ (∀ L P, ∃ B, ValidAt f L P B) → ∃ n, sep f n)
    (hDisjointReg : ∀ f n, Reg f → ¬ sep f n)
    (S : Finset Budget) (L P : ℕ) :
    ∃ T : ℕ, ∀ f ∈ S, Reg f → ValidAt f L P T := by
  classical
  have hEach : ∀ f ∈ S, ∃ n, sep f n ∨ ValidAt f L P n := by
    intro f _
    by_cases hPBL : ∀ L' P', ∃ B, ValidAt f L' P' B
    · rcases hPBL L P with ⟨B, hB⟩
      exact ⟨B, Or.inr hB⟩
    · rcases hCoverFail f hPBL with ⟨n, hn⟩
      exact ⟨n, Or.inl hn⟩
  choose g hg using fun f : {x // x ∈ S} => hEach f.1 f.2
  let T : ℕ := S.attach.sup g
  refine ⟨T, ?_⟩
  intro f hf hReg
  have hle : g ⟨f, hf⟩ ≤ T := Finset.le_sup (f := g) (Finset.mem_attach S ⟨f, hf⟩)
  rcases hg ⟨f, hf⟩ with hSep | hVal
  · exfalso
    exact hDisjointReg f T hReg (hSepMono f (g ⟨f, hf⟩) T hle hSep)
  · exact hValidMono f L P (g ⟨f, hf⟩) T hle hVal

/-! ### Counterexample 1: Oscillating monotone numeral length refuting the growth split -/

/-- Anchor exponent `A r = 2 ^ (6 * r + 4)`: `A 0 = 16`, `A (r + 1) = 64 * A r`. -/
def oscAnchor (r : ℕ) : ℕ := 2 ^ (6 * r + 4)

/-- Block index `r` for `m ≥ 16`: `Nat.log 2 m = 6 * r + 4 + rem` with `rem < 6`. -/
def oscBlock (m : ℕ) : ℕ := (Nat.log 2 m - 4) / 6

/-- Oscillating monotone envelope on the log scale `m = Nat.log 2 (k + 1)`. -/
def oscPsi (m : ℕ) : ℕ :=
  if m < 16 then m / 4 + 3
  else max (4 * oscAnchor (oscBlock m) + 4) (m / 4 + 3)

/-- Concrete computable monotone numeral length `oscLam k ∈ [⌊log₁₆(k+1)⌋+3, 4⌊log₂(k+1)⌋+4]`. -/
def oscLam (k : ℕ) : ℕ := oscPsi (Nat.log 2 (k + 1))

/-- The canonical `B`-term `f_osc k = 2 ^ (oscLam (oscLam k))`. -/
def f_osc (k : ℕ) : ℕ := 2 ^ oscLam (oscLam k)

lemma oscAnchor_ge_16 (r : ℕ) : 16 ≤ oscAnchor r := by
  unfold oscAnchor
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (6 * r + 4) := Nat.pow_le_pow_right (by omega) (by omega)

lemma oscAnchor_mod_six (r : ℕ) : oscAnchor r % 6 = 4 := by
  unfold oscAnchor
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow : 2 ^ (6 * (r + 1) + 4) = 64 * 2 ^ (6 * r + 4) := by
      have : 6 * (r + 1) + 4 = (6 * r + 4) + 6 := by omega
      rw [this, pow_add]
      ring
    rw [hpow]
    omega

lemma oscAnchor_le_of_ge_16 {m : ℕ} (hm : 16 ≤ m) :
    oscAnchor (oscBlock m) ≤ m := by
  have hlog4 : 4 ≤ Nat.log 2 m := by
    have h1 : 2 ^ 4 ≤ m := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).2 h1
  have hexp : 6 * oscBlock m + 4 ≤ Nat.log 2 m := by
    unfold oscBlock
    omega
  calc oscAnchor (oscBlock m) = 2 ^ (6 * oscBlock m + 4) := rfl
    _ ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ m := Nat.pow_log_le_self 2 (by omega)

lemma oscPsi_mono : Monotone oscPsi := by
  intro m₁ m₂ hle
  unfold oscPsi
  split_ifs with h1 h2 h2
  · omega
  · have hanch : 16 ≤ oscAnchor (oscBlock m₂) := oscAnchor_ge_16 _
    have : m₁ / 4 + 3 ≤ 4 * oscAnchor (oscBlock m₂) + 4 := by omega
    exact le_trans this (le_max_left _ _)
  · omega
  · have hlog : Nat.log 2 m₁ ≤ Nat.log 2 m₂ := Nat.log_mono_right hle
    have hblk : oscBlock m₁ ≤ oscBlock m₂ := by
      unfold oscBlock
      exact Nat.div_le_div_right (Nat.sub_le_sub_right hlog 4)
    have hanch : oscAnchor (oscBlock m₁) ≤ oscAnchor (oscBlock m₂) := by
      unfold oscAnchor
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact max_le_max (by omega) (by omega)

theorem oscLam_mono : Monotone oscLam := by
  intro a b hab
  exact oscPsi_mono (Nat.log_mono_right (by omega))

lemma oscPsi_bounds (m : ℕ) : m / 4 + 3 ≤ oscPsi m ∧ oscPsi m ≤ 4 * m + 4 := by
  unfold oscPsi
  split_ifs with h
  · constructor <;> omega
  · have hm : 16 ≤ m := by omega
    have hanch := oscAnchor_le_of_ge_16 hm
    constructor
    · exact le_max_right _ _
    · exact max_le (by omega) (by omega)

lemma nat_log_16_eq_div_4 (n : ℕ) : Nat.log 16 n = Nat.log 2 n / 4 := by
  by_cases hn : n = 0
  · subst hn; simp
  · apply le_antisymm
    · have h1 : 16 ^ Nat.log 16 n ≤ n := Nat.pow_log_le_self 16 hn
      have h2 : 2 ^ (4 * Nat.log 16 n) ≤ n := by
        rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]
        exact h1
      have h3 : 4 * Nat.log 16 n ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by omega) hn).2 h2
      omega
    · have h1 : 4 * (Nat.log 2 n / 4) ≤ Nat.log 2 n := by omega
      have h2 : 16 ^ (Nat.log 2 n / 4) ≤ n := by
        calc 16 ^ (Nat.log 2 n / 4) = 2 ^ (4 * (Nat.log 2 n / 4)) := by
              rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
          _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by omega) h1
          _ ≤ n := Nat.pow_log_le_self 2 hn
      exact (Nat.le_log_iff_pow_le (by omega) hn).2 h2

theorem oscLam_bounds (k : ℕ) :
    Nat.log 16 (k + 1) + 3 ≤ oscLam k ∧ oscLam k ≤ 4 * Nat.log 2 (k + 1) + 4 := by
  rw [nat_log_16_eq_div_4]
  exact oscPsi_bounds (Nat.log 2 (k + 1))

theorem f_osc_mono : Monotone f_osc := by
  intro a b hab
  exact Nat.pow_le_pow_right (by omega) (oscLam_mono (oscLam_mono hab))

lemma oscBlock_two_pow_anchor (r : ℕ) :
    oscAnchor (oscBlock (2 ^ oscAnchor r)) = 2 ^ oscAnchor r := by
  have hlog : Nat.log 2 (2 ^ oscAnchor r) = oscAnchor r := Nat.log_pow (by omega) (oscAnchor r)
  have hge : 16 ≤ oscAnchor r := oscAnchor_ge_16 r
  have hmod : oscAnchor r % 6 = 4 := oscAnchor_mod_six r
  have hEq : 6 * oscBlock (2 ^ oscAnchor r) + 4 = oscAnchor r := by
    unfold oscBlock
    rw [hlog]
    omega
  change 2 ^ (6 * oscBlock (2 ^ oscAnchor r) + 4) = 2 ^ oscAnchor r
  rw [hEq]

lemma oscBlock_anchor_add_two (r : ℕ) : oscBlock (oscAnchor r + 2) = r := by
  have hge : 16 ≤ oscAnchor r := oscAnchor_ge_16 r
  have hlog : Nat.log 2 (oscAnchor r + 2) = 6 * r + 4 := by
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by omega)
      have h1 : oscAnchor r = 2 ^ (6 * r + 4) := rfl
      have h2 : 2 ^ (6 * r + 4 + 1) = 2 * 2 ^ (6 * r + 4) := by ring
      omega
    · apply (Nat.le_log_iff_pow_le (by omega) (by omega)).2
      show oscAnchor r ≤ oscAnchor r + 2
      omega
  unfold oscBlock
  rw [hlog]
  omega

/-- On the high subsequence `k_high r = 2 ^ (2 ^ A_r) - 1`, `f_osc k / oscLam k ≥ 2 ^ A_r → ∞`. -/
theorem oscLam_high_subseq (C J : ℕ) :
    ∃ k > J, C * oscLam k < f_osc k := by
  let r := max C J + 1
  let A := oscAnchor r
  have hA16 : 16 ≤ A := oscAnchor_ge_16 r
  have hA_gt_r : r < A := by
    change r < 2 ^ (6 * r + 4)
    have := add_one_le_two_pow (6 * r + 4)
    omega
  let k := 2 ^ (2 ^ A) - 1
  have hk_pos : 1 ≤ 2 ^ (2 ^ A) := Nat.one_le_pow _ _ (by omega)
  have hk1 : k + 1 = 2 ^ (2 ^ A) := by omega
  have h2A_ge16 : 16 ≤ 2 ^ A := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) (by omega)
  have hk_gt_J : J < k := by
    have h1 : A + 1 ≤ 2 ^ A := add_one_le_two_pow A
    have h2 : 2 ^ A + 1 ≤ 2 ^ (2 ^ A) := add_one_le_two_pow (2 ^ A)
    omega
  have hlam_k : oscLam k = 4 * 2 ^ A + 4 := by
    unfold oscLam
    rw [hk1, Nat.log_pow (by omega)]
    unfold oscPsi
    rw [if_neg (by omega), oscBlock_two_pow_anchor r]
    have : 2 ^ A / 4 + 3 ≤ 4 * 2 ^ A + 4 := by omega
    exact max_eq_left this
  have hlog_lam : Nat.log 2 (oscLam k + 1) = A + 2 := by
    rw [hlam_k]
    apply le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply Nat.log_lt_of_lt_pow (by omega)
      have h1 : 2 ^ (A + 2 + 1) = 8 * 2 ^ A := by ring
      omega
    · apply (Nat.le_log_iff_pow_le (by omega) (by omega)).2
      have h1 : 2 ^ (A + 2) = 4 * 2 ^ A := by ring
      omega
  have hlam_lam : oscLam (oscLam k) = 4 * A + 4 := by
    change oscPsi (Nat.log 2 (oscLam k + 1)) = 4 * A + 4
    rw [hlog_lam]
    unfold oscPsi
    rw [if_neg (by omega), oscBlock_anchor_add_two r]
    have : (A + 2) / 4 + 3 ≤ 4 * A + 4 := by omega
    exact max_eq_left this
  have hf_k : f_osc k = 16 * (2 ^ A) ^ 4 := by
    unfold f_osc
    rw [hlam_lam]
    rw [pow_add, mul_comm 4 A, pow_mul]
    norm_num
    ring
  refine ⟨k, hk_gt_J, ?_⟩
  rw [hlam_k, hf_k]
  have hC_lt : C < 2 ^ A := by
    have := add_one_le_two_pow A
    omega
  have h1 : 4 * 2 ^ A + 4 ≤ 8 * 2 ^ A := by omega
  have h2 : C * (4 * 2 ^ A + 4) ≤ 2 ^ A * (8 * 2 ^ A) :=
    Nat.mul_le_mul (le_of_lt hC_lt) h1
  have h3 : 8 * (2 ^ A) ^ 2 < 16 * (2 ^ A) ^ 4 := by
    have hpow2 : 1 ≤ (2 ^ A) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h4 : 2 ^ A * (8 * 2 ^ A) = 8 * (2 ^ A) ^ 2 := by ring
  omega

/-- On the low subsequence `k_low r = 2 ^ (2 ^ (32 * A_r)) - 1`, `f_osc` drops double-exponentially
below `log_σ (k_low r - K_hat)`, triggering `pigeonhole_unproved_sentence` for every alphabet `σ ≥ 2`
and every candidate threshold `K_hat`. -/
theorem oscLam_low_subseq (σ K_hat : ℕ) :
    ∃ r : ℕ,
      let M := 2 ^ (2 ^ (32 * oscAnchor r)) - 1
      let n := 2 ^ (32 * oscAnchor r) - 1
      K_hat + 2 ^ n ≤ M ∧ σ ^ (f_osc M + 1) ≤ 2 ^ n := by
  let b := Nat.log 2 σ + 1
  have hσ_le : σ ≤ 2 ^ b := by
    have hlt : σ < 2 ^ (Nat.log 2 σ + 1) := Nat.lt_pow_succ_log_self (by omega) σ
    exact le_of_lt hlt
  let r := max K_hat b + 1
  refine ⟨r, ?_⟩
  generalize hA_eq : oscAnchor r = A
  have hA16 : 16 ≤ A := hA_eq ▸ oscAnchor_ge_16 r
  have hA_gt_r : r < A := by
    rw [← hA_eq]
    change r < 2 ^ (6 * r + 4)
    have := add_one_le_two_pow (6 * r + 4)
    omega
  set E := 2 ^ (32 * A) with hE_def
  have hE_ge2 : 2 ≤ E := by
    rw [hE_def]
    have := add_one_le_two_pow (32 * A)
    omega
  set M := 2 ^ E - 1 with hM_def
  set n := E - 1 with hn_def
  have hM1 : M + 1 = 2 ^ E := by
    have h1 : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by omega)
    omega
  have hlogM : Nat.log 2 (M + 1) = E := by
    rw [hM1, Nat.log_pow (by omega)]
  have hlamM_bounds : 2 ^ (32 * A - 2) + 3 ≤ oscLam M ∧ oscLam M ≤ 4 * E + 4 := by
    have hb := oscPsi_bounds E
    have heq : oscLam M = oscPsi E := by unfold oscLam; rw [hlogM]
    rw [heq]
    have hdiv : E / 4 = 2 ^ (32 * A - 2) := by
      rw [hE_def]
      have : 32 * A = (32 * A - 2) + 2 := by omega
      rw [this, pow_add]
      norm_num
    omega
  have hlog_lamM_ge : 32 * A - 2 ≤ Nat.log 2 (oscLam M + 1) := by
    apply (Nat.le_log_iff_pow_le (by omega) (by omega)).2
    omega
  have hlog_lamM_le : Nat.log 2 (oscLam M + 1) ≤ 32 * A + 2 := by
    apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (by omega)
    have h1 : 2 ^ (32 * A + 2 + 1) = 8 * E := by rw [hE_def]; ring
    omega
  have hblk_lamM : oscBlock (Nat.log 2 (oscLam M + 1)) = r := by
    have hlo : 6 * r + 8 ≤ Nat.log 2 (Nat.log 2 (oscLam M + 1)) := by
      apply (Nat.le_log_iff_pow_le (by omega) (by omega)).2
      have h1 : 2 ^ (6 * r + 8) = 16 * A := by
        rw [← hA_eq]
        change 2 ^ (6 * r + 8) = 16 * 2 ^ (6 * r + 4)
        have : 6 * r + 8 = (6 * r + 4) + 4 := by omega
        rw [this, pow_add]; ring
      omega
    have hhi : Nat.log 2 (Nat.log 2 (oscLam M + 1)) < 6 * r + 10 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have h1 : 2 ^ (6 * r + 10) = 64 * A := by
        rw [← hA_eq]
        change 2 ^ (6 * r + 10) = 64 * 2 ^ (6 * r + 4)
        have : 6 * r + 10 = (6 * r + 4) + 6 := by omega
        rw [this, pow_add]; ring
      omega
    unfold oscBlock
    omega
  have hlam_lamM_le : oscLam (oscLam M) ≤ 8 * A + 3 := by
    change oscPsi (Nat.log 2 (oscLam M + 1)) ≤ 8 * A + 3
    unfold oscPsi
    rw [if_neg (by omega), hblk_lamM, hA_eq]
    exact max_le (by omega) (by omega)
  have hfM_le : f_osc M ≤ 2 ^ (8 * A + 3) :=
    Nat.pow_le_pow_right (by omega) hlam_lamM_le
  refine ⟨?_, ?_⟩
  · show K_hat + 2 ^ n ≤ M
    have hK_le : K_hat + 1 ≤ 2 ^ n := by
      have h1 : 32 * A + 1 ≤ E := by rw [hE_def]; exact add_one_le_two_pow (32 * A)
      have h2 : n + 1 ≤ 2 ^ n := add_one_le_two_pow n
      omega
    have hpow : 2 ^ E = 2 * 2 ^ n := by
      have : E = n + 1 := by omega
      rw [this, pow_succ]
      ring
    omega
  · show σ ^ (f_osc M + 1) ≤ 2 ^ n
    have h1 : σ ^ (f_osc M + 1) ≤ 2 ^ (b * (f_osc M + 1)) := by
      calc σ ^ (f_osc M + 1) ≤ (2 ^ b) ^ (f_osc M + 1) := Nat.pow_le_pow_left hσ_le _
        _ = 2 ^ (b * (f_osc M + 1)) := (pow_mul 2 b (f_osc M + 1)).symm
    have h2 : b * (f_osc M + 1) ≤ n := by
      have hb_le : b ≤ 2 ^ A := by
        have := add_one_le_two_pow A
        omega
      have hf1 : f_osc M + 1 ≤ 2 ^ (8 * A + 4) := by
        have : 2 ^ (8 * A + 4) = 2 * 2 ^ (8 * A + 3) := by ring
        have hpos : 1 ≤ 2 ^ (8 * A + 3) := Nat.one_le_pow _ _ (by omega)
        omega
      have hprod : b * (f_osc M + 1) ≤ 2 ^ (9 * A + 4) := by
        calc b * (f_osc M + 1) ≤ 2 ^ A * 2 ^ (8 * A + 4) := Nat.mul_le_mul hb_le hf1
          _ = 2 ^ (9 * A + 4) := by rw [← pow_add]; congr 1; omega
      have h3 : 2 ^ (9 * A + 4) + 1 ≤ E := by
        rw [hE_def]
        have hstep : 2 ^ (9 * A + 4 + 1) ≤ 2 ^ (32 * A) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have : 2 ^ (9 * A + 4 + 1) = 2 * 2 ^ (9 * A + 4) := by ring
        have hpos : 1 ≤ 2 ^ (9 * A + 4) := Nat.one_le_pow _ _ (by omega)
        omega
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Complete divergence corollary: for `f_osc`, no finite threshold `K_hat` admits proofs of
length `≤ f_osc k` for all `k > K_hat` of an injective Henkin family `H : ℕ → Formula`. -/
theorem oscLam_pbl_fails
    {Formula : Type} (σ : ℕ) (hσ : 2 ≤ σ)
    (H : ℕ → Formula) (hInj : Function.Injective H)
    (decode : (m' : ℕ) → StringsLe σ m' → Option Formula)
    (hDecMono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ (w : StringsLe σ m₁),
      ∃ w' : StringsLe σ m₂, decode m₂ w' = decode m₁ w)
    (K_hat : ℕ) :
    ∃ k > K_hat, ∀ w : StringsLe σ (f_osc k), decode (f_osc k) w ≠ some (H k) := by
  rcases oscLam_low_subseq σ K_hat with ⟨r, hKM, hσBound⟩
  set M := 2 ^ (2 ^ (32 * oscAnchor r)) - 1
  set n := 2 ^ (32 * oscAnchor r) - 1
  let θ : Fin (2 ^ n) → Formula := fun s => H (K_hat + 1 + s.val)
  have hθInj : Function.Injective θ := by
    intro s₁ s₂ heq
    have := hInj heq
    exact Fin.ext (by omega)
  rcases pigeonhole_unproved_sentence σ (f_osc M) n hσ hσBound θ hθInj (decode (f_osc M)) with
    ⟨s, hs⟩
  refine ⟨K_hat + 1 + s.val, by omega, ?_⟩
  intro w hw
  have hk_le_M : K_hat + 1 + s.val ≤ M := by
    have hsLt : s.val < 2 ^ n := s.isLt
    change K_hat + 2 ^ n ≤ M at hKM
    omega
  have hf_le : f_osc (K_hat + 1 + s.val) ≤ f_osc M := f_osc_mono hk_le_M
  rcases hDecMono (f_osc (K_hat + 1 + s.val)) (f_osc M) hf_le w with ⟨w', hw'⟩
  exact hs w' (hw'.trans hw)

/-! ### Counterexample 2: Padded-tail system `S₀^(W)` refuting polynomial `Λ` on general `S` -/

/-- **Theorem 5d (Linear-Cost Verification Inequality on Charged-Identifier DAG Abbreviations).**
For every degree `d : ℕ`, there exists a constant `C` such that for all `2 ≤ m₀ ≤ m`,
  `(m₀ / Nat.log 2 m₀) * (Nat.log 2 (Nat.log 2 (m + 4) + 2)) ^ d ≤ C * m`. -/
theorem dag_check_linear_bound (d : ℕ) :
    ∃ C : ℕ, ∀ m₀ m : ℕ, 2 ≤ m₀ → m₀ ≤ m →
      (m₀ / Nat.log 2 m₀) * (Nat.log 2 (Nat.log 2 (m + 4) + 2)) ^ d ≤ C * m := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, ?_⟩
    intro m₀ m _ hm
    simp only [pow_zero, mul_one, one_mul]
    exact le_trans (Nat.div_le_self m₀ _) hm
  · have hd1 : 1 ≤ d := by omega
    let t := Nat.log 2 (4 * (2 * d) ^ d) + 1
    let C := 10 * 2 ^ (2 * 2 ^ d * t ^ d)
    have hC1 : 1 ≤ C := by
      have : 1 ≤ 2 ^ (2 * 2 ^ d * t ^ d) := Nat.one_le_pow _ _ (by omega)
      omega
    refine ⟨C, ?_⟩
    intro m₀ m hm₀ hm
    let u := Nat.log 2 (m + 4) + 2
    let L := Nat.log 2 u
    have hlog_m₀_pos : 1 ≤ Nat.log 2 m₀ := by
      exact (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    by_cases hcase : L ^ d ≤ Nat.log 2 m₀
    · calc (m₀ / Nat.log 2 m₀) * L ^ d
          ≤ (m₀ / Nat.log 2 m₀) * Nat.log 2 m₀ := Nat.mul_le_mul_left _ hcase
        _ ≤ m₀ := Nat.div_mul_le_self m₀ _
        _ ≤ m := hm
        _ ≤ C * m := Nat.le_mul_of_pos_left m (by omega)
    · have hlt_log : Nat.log 2 m₀ < L ^ d := Nat.lt_of_not_ge hcase
      have hm₀_lt : m₀ < 2 ^ (L ^ d) := Nat.lt_pow_of_log_lt (by omega) hlt_log
      have hdiv_le : m₀ / Nat.log 2 m₀ ≤ 2 ^ (L ^ d) :=
        le_trans (Nat.div_le_self m₀ _) (le_of_lt hm₀_lt)
      have hLd_le : L ^ d ≤ 2 ^ (L ^ d) := by
        have := add_one_le_two_pow (L ^ d)
        omega
      have hprod : (m₀ / Nat.log 2 m₀) * L ^ d ≤ 2 ^ (2 * L ^ d) := by
        calc (m₀ / Nat.log 2 m₀) * L ^ d
            ≤ 2 ^ (L ^ d) * 2 ^ (L ^ d) := Nat.mul_le_mul hdiv_le hLd_le
          _ = 2 ^ (2 * L ^ d) := by rw [← pow_add]; congr 1; omega
      have hlogpow : L ^ d ≤ 2 ^ d * t ^ d + (2 * d) ^ d * (u / 2 ^ t) :=
        log2_pow_le_div_pow_add u t d hd1
      have h2t_ge : 4 * (2 * d) ^ d ≤ 2 ^ t :=
        le_of_lt (Nat.lt_pow_succ_log_self (by omega) (4 * (2 * d) ^ d))
      have hdiv_u : 2 * ((2 * d) ^ d * (u / 2 ^ t)) ≤ u / 2 := by
        have h1 : 4 * (2 * d) ^ d * (u / 2 ^ t) ≤ 2 ^ t * (u / 2 ^ t) :=
          Nat.mul_le_mul_right _ h2t_ge
        have h2 : 2 ^ t * (u / 2 ^ t) ≤ u := Nat.mul_div_le u (2 ^ t)
        have h3 : 4 * ((2 * d) ^ d * (u / 2 ^ t)) = 4 * (2 * d) ^ d * (u / 2 ^ t) := by ring
        omega
      have hexp : 2 * L ^ d ≤ 2 * 2 ^ d * t ^ d + (Nat.log 2 (m + 4) + 1) := by
        have : u / 2 ≤ Nat.log 2 (m + 4) + 1 := by omega
        nlinarith
      have h2m : 2 ^ (Nat.log 2 (m + 4) + 1) ≤ 10 * m := by
        have h1 : 2 ^ Nat.log 2 (m + 4) ≤ m + 4 := Nat.pow_log_le_self 2 (by omega)
        have h2 : 2 ^ (Nat.log 2 (m + 4) + 1) = 2 * 2 ^ Nat.log 2 (m + 4) := by ring
        omega
      calc (m₀ / Nat.log 2 m₀) * L ^ d
          ≤ 2 ^ (2 * L ^ d) := hprod
        _ ≤ 2 ^ (2 * 2 ^ d * t ^ d + (Nat.log 2 (m + 4) + 1)) :=
            Nat.pow_le_pow_right (by omega) hexp
        _ = 2 ^ (2 * 2 ^ d * t ^ d) * 2 ^ (Nat.log 2 (m + 4) + 1) := pow_add _ _ _
        _ ≤ 2 ^ (2 * 2 ^ d * t ^ d) * (10 * m) := Nat.mul_le_mul_left _ h2m
        _ = C * m := by dsimp [C]; ring

/-- Expansion tree obtained by unrolling nonzero-negation edges of a conclusion-reachable DAG. -/
inductive ExpTree (V : Type) : Type
  | leaf : ExpTree V
  | node (u : V) (children : List (ExpTree V)) : ExpTree V

/-- Number of leaves (`¬` occurrences in the expanded conclusion). -/
def ExpTree.leaves {V : Type} : ExpTree V → ℕ
  | .leaf => 1
  | .node _ cs => (cs.map ExpTree.leaves).sum

/-- Set of internal DAG node labels appearing in the expansion tree `t`. -/
def ExpTree.labels {V : Type} [DecidableEq V] : ExpTree V → Finset V
  | .leaf => ∅
  | .node u cs => insert u (cs.foldr (fun c acc => c.labels ∪ acc) ∅)

/-- Every internal node labeled `u` has out-degree `d u ≥ 1`. -/
def ExpTree.HasConsistentDeg {V : Type} (d : V → ℕ) : ExpTree V → Prop
  | .leaf => True
  | .node u cs => cs.length = d u ∧ 1 ≤ d u ∧ ∀ c ∈ cs, c.HasConsistentDeg d

lemma ExpTree.one_le_leaves {V : Type} (d : V → ℕ) :
    ∀ t : ExpTree V, t.HasConsistentDeg d → 1 ≤ t.leaves
  | .leaf, _ => by simp [ExpTree.leaves]
  | .node _ cs, h => by
      simp only [ExpTree.HasConsistentDeg] at h
      rcases h with ⟨hlen, hd, hcs⟩
      cases cs with
      | nil => simp at hlen; omega
      | cons c rest =>
          have hc : 1 ≤ c.leaves := ExpTree.one_le_leaves d c (hcs c (by simp))
          simp [ExpTree.leaves]
          omega

lemma list_sum_sub_one_add_length {α : Type} (g : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, 1 ≤ g a) → (l.map (fun a => g a - 1)).sum + l.length = (l.map g).sum
  | [], _ => by simp
  | a :: rest, h => by
      have ha : 1 ≤ g a := h a (by simp)
      have hrest := list_sum_sub_one_add_length g rest (fun b hb => h b (by simp [hb]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

lemma finset_sum_union_le_add {V : Type} [DecidableEq V] (s₁ s₂ : Finset V) (f : V → ℕ) :
    ∑ v ∈ s₁ ∪ s₂, f v ≤ (∑ v ∈ s₁, f v) + ∑ v ∈ s₂, f v := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  omega

lemma finset_sum_insert_le {V : Type} [DecidableEq V] (u : V) (s : Finset V) (f : V → ℕ) :
    ∑ v ∈ insert u s, f v ≤ f u + ∑ v ∈ s, f v := by
  by_cases hu : u ∈ s
  · rw [Finset.insert_eq_of_mem hu]
    omega
  · rw [Finset.sum_insert hu]

/-- **Theorem 5d' (Expansion-Tree Nonzero Branching Bound).**
On the conclusion-reachable nonzero-negation sub-DAG unrolled into an expansion tree `t`,
the sum of branching excesses `∑_{u ∈ V₊} (d⁺(u) - 1)` is bounded by `leaves(t) - 1 = cnt_neg(φ) - 1`. -/
theorem dag_nonzero_branching_bound {V : Type} [DecidableEq V]
    (d : V → ℕ) : ∀ t : ExpTree V, t.HasConsistentDeg d →
      ∑ u ∈ t.labels, (d u - 1) ≤ t.leaves - 1
  | .leaf, _ => by simp [ExpTree.labels, ExpTree.leaves]
  | .node u cs, h => by
      simp only [ExpTree.HasConsistentDeg] at h
      rcases h with ⟨hlen, hd, hcs⟩
      have hfold : ∀ l : List (ExpTree V),
          (∀ c ∈ l, c.HasConsistentDeg d) →
          (∀ c ∈ l, ∑ v ∈ c.labels, (d v - 1) ≤ c.leaves - 1) →
          ∑ v ∈ l.foldr (fun c acc => c.labels ∪ acc) ∅, (d v - 1) ≤
            (l.map (fun c => c.leaves - 1)).sum := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons c rest ih =>
            intro hdeg hind
            simp only [List.foldr_cons, List.map_cons, List.sum_cons]
            have h1 := finset_sum_union_le_add c.labels
              (rest.foldr (fun x acc => x.labels ∪ acc) ∅) (fun v => d v - 1)
            have h2 := hind c (by simp)
            have h3 := ih (fun x hx => hdeg x (by simp [hx])) (fun x hx => hind x (by simp [hx]))
            omega
      have hsub := hfold cs hcs (fun c hc => dag_nonzero_branching_bound d c (hcs c hc))
      have hge1 : ∀ c ∈ cs, 1 ≤ c.leaves := fun c hc => ExpTree.one_le_leaves d c (hcs c hc)
      have hsum := list_sum_sub_one_add_length ExpTree.leaves cs hge1
      have hins := finset_sum_insert_le u (cs.foldr (fun c acc => c.labels ∪ acc) ∅) (fun v => d v - 1)
      simp only [ExpTree.labels, ExpTree.leaves]
      omega

/-- Minimal formula AST modeling the syntactic structure used by the padded-tail
transformation `S₀ ↦ S₀^(W)`. -/
inductive SFormula : Type
  | eqVar : SFormula
  | eqNum (k : ℕ) : SFormula
  | box (b : ℕ) (φ : SFormula) : SFormula
  | neg (φ : SFormula) : SFormula
  | imp (φ ψ : SFormula) : SFormula
  | all (φ : SFormula) : SFormula
  | tail (k_hat : ℕ) (φ : SFormula) : SFormula

def SFormula.subst : SFormula → ℕ → SFormula
  | .eqVar, k => .eqNum k
  | .eqNum m, _ => .eqNum m
  | .box b φ, _ => .box b φ
  | .neg φ, k => .neg (φ.subst k)
  | .imp φ ψ, k => .imp (φ.subst k) (ψ.subst k)
  | .all φ, k => .all (φ.subst k)
  | .tail k_hat φ, k => .tail k_hat (φ.subst k)

def SFormula.hasTail : SFormula → Bool
  | .eqVar => false
  | .eqNum _ => false
  | .box _ _ => false
  | .neg φ => φ.hasTail
  | .imp φ ψ => φ.hasTail || ψ.hasTail
  | .all φ => φ.hasTail
  | .tail _ _ => true

def SFormula.negCount : SFormula → ℕ
  | .eqVar => 0
  | .eqNum _ => 0
  | .box _ _ => 0
  | .neg φ => φ.negCount + 1
  | .imp φ ψ => φ.negCount + ψ.negCount
  | .all φ => φ.negCount
  | .tail _ φ => φ.negCount

def padWeight (φ : SFormula) : ℕ :=
  if φ.hasTail then 2 ^ φ.negCount else 0

lemma hasTail_subst (φ : SFormula) (k : ℕ) : (φ.subst k).hasTail = φ.hasTail := by
  induction φ with
  | eqVar | eqNum _ | box _ _ => rfl
  | neg _ ih => exact ih
  | imp _ _ ih1 ih2 => simp [SFormula.subst, SFormula.hasTail, ih1, ih2]
  | all _ ih => exact ih
  | tail _ _ _ => rfl

lemma negCount_subst (φ : SFormula) (k : ℕ) : (φ.subst k).negCount = φ.negCount := by
  induction φ with
  | eqVar | eqNum _ | box _ _ => rfl
  | neg _ ih => simp [SFormula.subst, SFormula.negCount, ih]
  | imp _ _ ih1 ih2 => simp [SFormula.subst, SFormula.negCount, ih1, ih2]
  | all _ ih => exact ih
  | tail _ _ ih => exact ih

lemma padWeight_imp_right (φ ψ : SFormula) : padWeight ψ ≤ padWeight (.imp φ ψ) := by
  unfold padWeight
  cases hψ : ψ.hasTail
  · simp
  · simp [SFormula.hasTail, SFormula.negCount, hψ]
    exact Nat.pow_le_pow_right (by omega) (by omega)

lemma padWeight_subst_le_all (φ : SFormula) (k : ℕ) :
    padWeight (φ.subst k) ≤ padWeight (.all φ) := by
  unfold padWeight
  simp [SFormula.hasTail, SFormula.negCount, hasTail_subst, negCount_subst]
  exact le_rfl

lemma padWeight_box (b : ℕ) (φ : SFormula) : padWeight (.box b φ) = 0 := by
  simp [padWeight, SFormula.hasTail]

def iterNeg : ℕ → SFormula → SFormula
  | 0, φ => φ
  | n + 1, φ => .neg (iterNeg n φ)

lemma iterNeg_hasTail (n : ℕ) : (iterNeg n .eqVar).hasTail = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

lemma iterNeg_negCount (n : ℕ) : (iterNeg n .eqVar).negCount = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterNeg, SFormula.negCount, ih]

/-- Propositional tautology `p_n(k) := (¬^n (k = k) → ¬^n (k = k))` with `|p_n| = O(n)`,
`hasTail = false`, `negCount = 2 * n`, and an `O(n)` Enderton Hilbert proof via a single
abbreviation `def u0 := ¬^n (k = k)`. -/
def tautNeg (n : ℕ) : SFormula :=
  .imp (iterNeg n .eqVar) (iterNeg n .eqVar)

lemma tautNeg_hasTail (n : ℕ) : (tautNeg n).hasTail = false := by
  simp [tautNeg, SFormula.hasTail, iterNeg_hasTail]

lemma tautNeg_negCount (n : ℕ) : (tautNeg n).negCount = 2 * n := by
  simp [tautNeg, SFormula.negCount, iterNeg_negCount]
  omega

/-- Padded proof provability predicate `ProvW Prov₀ N φ`: an `S₀`-proof of length `N₀`
followed by a separator and at least `padWeight φ` padding symbols, total length `≤ N`. -/
def ProvW (Prov₀ : ℕ → SFormula → Prop) (N : ℕ) (φ : SFormula) : Prop :=
  ∃ N₀ r : ℕ, Prov₀ N₀ φ ∧ padWeight φ ≤ r ∧ N₀ + 1 + r ≤ N

/-- **Theorem 5e (Padded-Tail System Preserves A1 Uniform Box Rules with Identical Constants
and Refutes Polynomial `Λ` for `f(k) = k`).** -/
theorem padded_system_preserves_rules
    (Prov₀ : ℕ → SFormula → Prop) (c₀ C₀ : ℕ) (logk : ℕ → ℕ)
    (hImp₀ : ∀ a b φ ψ, Prov₀ a (.imp φ ψ) → Prov₀ b φ → Prov₀ (a + b + c₀) ψ)
    (hQD₀ : ∀ N φ k, Prov₀ N (.all φ) → Prov₀ (C₀ + 2 * N + logk k) (φ.subst k)) :
    (∀ a b φ, a ≤ b → ProvW Prov₀ a φ → ProvW Prov₀ b φ) ∧
    (∀ a b φ ψ, ProvW Prov₀ a (.imp φ ψ) → ProvW Prov₀ b φ →
      ProvW Prov₀ (a + b + c₀) ψ) ∧
    (∀ N φ k, ProvW Prov₀ N (.all φ) →
      ProvW Prov₀ (C₀ + 2 * N + logk k) (φ.subst k)) ∧
    (∀ n k_hat N, ProvW Prov₀ N (.tail k_hat (tautNeg n)) →
      2 ^ (2 * n) ≤ N) ∧
    (∀ n N₀, Prov₀ N₀ (.all (.imp (.box 0 (tautNeg n)) (tautNeg n))) →
      ProvW Prov₀ (N₀ + 1)
        (.all (.imp (.box 0 (tautNeg n)) (tautNeg n)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b φ hab ⟨N₀, r, hP, hr, hlen⟩
    exact ⟨N₀, r, hP, hr, by omega⟩
  · intro a b φ ψ ⟨N₁, r₁, hP₁, hr₁, hlen₁⟩ ⟨N₂, r₂, hP₂, _, hlen₂⟩
    exact ⟨N₁ + N₂ + c₀, r₁, hImp₀ N₁ N₂ φ ψ hP₁ hP₂,
      le_trans (padWeight_imp_right φ ψ) hr₁, by omega⟩
  · intro N φ k ⟨N₀, r, hP, hr, hlen⟩
    exact ⟨C₀ + 2 * N₀ + logk k, r, hQD₀ N₀ φ k hP,
      le_trans (padWeight_subst_le_all φ k) hr, by omega⟩
  · intro n k_hat N ⟨N₀, r, _, hr, hlen⟩
    have hw : padWeight (.tail k_hat (tautNeg n)) = 2 ^ (2 * n) := by
      simp [padWeight, SFormula.hasTail, SFormula.negCount, tautNeg_negCount]
    omega
  · intro n N₀ hP
    refine ⟨N₀, 0, hP, ?_, by omega⟩
    simp [padWeight, SFormula.hasTail, tautNeg_hasTail]

/-- No polynomial bound `C * (L + |p_n| + 1) ^ d` can dominate `2 ^ (2 * n)` when
`L ≤ a₁ * n + b₁` and `|p_n| ≤ a₂ * n + b₂`. -/
theorem padded_system_no_poly_lambda (C d a₁ b₁ a₂ b₂ : ℕ) :
    ∃ n : ℕ, C * ((a₁ * n + b₁) + (a₂ * n + b₂) + 1) ^ d < 2 ^ (2 * n) := by
  let A := a₁ + a₂ + 1
  let B := b₁ + b₂ + 1
  let M := C * (A + B) ^ d * d ^ d + 1
  refine ⟨M, ?_⟩
  have hlin : (a₁ * M + b₁) + (a₂ * M + b₂) + 1 ≤ (A + B) * M := by
    have hM1 : 1 ≤ M := by omega
    dsimp only [A, B]
    nlinarith
  have hpow : ((a₁ * M + b₁) + (a₂ * M + b₂) + 1) ^ d ≤ (A + B) ^ d * M ^ d := by
    calc ((a₁ * M + b₁) + (a₂ * M + b₂) + 1) ^ d
        ≤ ((A + B) * M) ^ d := Nat.pow_le_pow_left hlin d
      _ = (A + B) ^ d * M ^ d := mul_pow _ _ _
  have hMd : M ^ d ≤ d ^ d * 2 ^ M := pow_le_pow_mul_two_pow M d
  have h1 : C * ((a₁ * M + b₁) + (a₂ * M + b₂) + 1) ^ d ≤
      C * (A + B) ^ d * d ^ d * 2 ^ M := by
    calc C * ((a₁ * M + b₁) + (a₂ * M + b₂) + 1) ^ d
        ≤ C * ((A + B) ^ d * M ^ d) := Nat.mul_le_mul_left C hpow
      _ ≤ C * ((A + B) ^ d * (d ^ d * 2 ^ M)) :=
          Nat.mul_le_mul_left C (Nat.mul_le_mul_left _ hMd)
      _ = C * (A + B) ^ d * d ^ d * 2 ^ M := by ring
  have h2 : M ≤ 2 ^ M := by
    have := add_one_le_two_pow M
    omega
  have h3 : C * (A + B) ^ d * d ^ d < 2 ^ M := by omega
  have h4 : 2 ^ (2 * M) = 2 ^ M * 2 ^ M := by
    have : 2 * M = M + M := by omega
    rw [this, pow_add]
  have hpos : 0 < 2 ^ M := Nat.pos_of_ne_zero (by positivity)
  nlinarith

end GeneralSystems

end ExplicitThresholds

#print axioms ExplicitThresholds.pow_le_pow_mul_two_pow
#print axioms ExplicitThresholds.log2_le_div_pow_add
#print axioms ExplicitThresholds.log2_pow_le_div_pow_add
#print axioms ExplicitThresholds.linear_lam_domination
#print axioms ExplicitThresholds.poly_lam_domination
#print axioms ExplicitThresholds.poly_budget_domination
#print axioms ExplicitThresholds.polylog_budget_domination
#print axioms ExplicitThresholds.exp_budget_domination
#print axioms ExplicitThresholds.polylogFP_spec
#print axioms ExplicitThresholds.excludes_bounded_ratio
#print axioms ExplicitThresholds.finite_size_bound
#print axioms ExplicitThresholds.single_certificate_pbl
#print axioms ExplicitThresholds.shifted_budget_pbl
#print axioms ExplicitThresholds.identity_linear_bounds
#print axioms ExplicitThresholds.identity_poly_bounds
#print axioms ExplicitThresholds.pigeonhole_unproved_sentence
#print axioms ExplicitThresholds.henkin_threshold_lower_bound
#print axioms ExplicitThresholds.lambda_transfer_from_F
#print axioms ExplicitThresholds.busy_beaver_obstruction
#print axioms ExplicitThresholds.external_specialization_of_qd
#print axioms ExplicitThresholds.lam_log_lower_bound
#print axioms ExplicitThresholds.separator_of_size_bound
#print axioms ExplicitThresholds.size_bound_of_separator
#print axioms ExplicitThresholds.oscLam_mono
#print axioms ExplicitThresholds.oscLam_bounds
#print axioms ExplicitThresholds.oscLam_high_subseq
#print axioms ExplicitThresholds.oscLam_low_subseq
#print axioms ExplicitThresholds.oscLam_pbl_fails
#print axioms ExplicitThresholds.dag_check_linear_bound
#print axioms ExplicitThresholds.dag_nonzero_branching_bound
#print axioms ExplicitThresholds.padded_system_preserves_rules
#print axioms ExplicitThresholds.padded_system_no_poly_lambda

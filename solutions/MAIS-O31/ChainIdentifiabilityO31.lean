import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# MAIS-O31: Complete Characterization of Single-Intervention Identifiability in a Binary Chain

Machine-checked Lean 4.33.0 (`--trust=0`) verification of the full-strength resolution of
**MAIS-O31** (Question 4.10 of MAIS-A2) for arbitrary chain length `m = n + 1 ≥ 1`,
arbitrary single intervention site `C_j` (`j = d + 1`, `0 ≤ d ≤ n`), arbitrary margin
`λ ∈ (0, 1/3)` (plus exact boundary and `λ = 1/3` analyses), and arbitrary utility `u`
satisfying margins (M2)–(M3).
-/

namespace MAIS_O31

noncomputable section

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Binary Chain CBN, Local Interventions, and Marginalization -/

/-- A binary conditional probability table for one edge `C_{k+2} → C_{k+1}`:
`a = P(C_{k+1} = 1 | C_{k+2} = 0)` and `b = P(C_{k+1} = 1 | C_{k+2} = 1)`. -/
structure Edge where
  a : ℝ
  b : ℝ

/-- Slope `b - a` of an edge transition. -/
def Edge.slope (e : Edge) : ℝ := e.b - e.a

/-- Affine transfer along a single edge. -/
def evalEdge (e : Edge) (x : ℝ) : ℝ := (1 - x) * e.a + x * e.b

lemma evalEdge_eq_add_mul (e : Edge) (x : ℝ) : evalEdge e x = e.a + e.slope * x := by
  unfold evalEdge Edge.slope; ring

lemma evalEdge_zero (e : Edge) : evalEdge e 0 = e.a := by unfold evalEdge; ring
lemma evalEdge_one (e : Edge) : evalEdge e 1 = e.b := by unfold evalEdge; ring

/-- A binary causal chain `C_{n+1} → C_n → ... → C_1` with `n` edges (`2n + 1` table parameters).
Node `0` is `C_1` (the utility parent), node `d` is `C_{d+1}`, and node `n` is the root `C_{n+1}`. -/
structure ChainModel (n : ℕ) where
  root : ℝ
  edges : Fin n → Edge

/-- Drop the bottom node `C_1` and bottom edge `C_2 → C_1`, leaving `C_{n+2} → ... → C_2`. -/
def ChainModel.tail {n : ℕ} (M : ChainModel (n + 1)) : ChainModel n where
  root := M.root
  edges := fun k => M.edges k.succ

/-- Margins (M1) and (M4) for a single edge. -/
def ValidEdge (lam : ℝ) (e : Edge) : Prop :=
  lam ≤ e.a ∧ e.a ≤ 1 - lam ∧ lam ≤ e.b ∧ e.b ≤ 1 - lam ∧ lam ≤ |e.b - e.a|

/-- Strict interior of (M1) and (M4) for a single edge. -/
def InteriorEdge (lam : ℝ) (e : Edge) : Prop :=
  lam < e.a ∧ e.a < 1 - lam ∧ lam < e.b ∧ e.b < 1 - lam ∧ lam < |e.b - e.a|

lemma InteriorEdge.valid {lam : ℝ} {e : Edge} (h : InteriorEdge lam e) : ValidEdge lam e :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

/-- Margin class `M_chain(s, λ)`: (M1) and (M4) on the chain graph. -/
def ValidModel {n : ℕ} (lam : ℝ) (M : ChainModel n) : Prop :=
  lam ≤ M.root ∧ M.root ≤ 1 - lam ∧ ∀ k : Fin n, ValidEdge lam (M.edges k)

/-- Strict interior of the margin class `M_chain(s, λ)`. -/
def InteriorModel {n : ℕ} (lam : ℝ) (M : ChainModel n) : Prop :=
  lam < M.root ∧ M.root < 1 - lam ∧ ∀ k : Fin n, InteriorEdge lam (M.edges k)

lemma InteriorModel.valid {n : ℕ} {lam : ℝ} {M : ChainModel n} (h : InteriorModel lam M) :
    ValidModel lam M :=
  ⟨h.1.le, h.2.1.le, fun k => (h.2.2 k).valid⟩

/-- Utility `u : Bool × Bool → ℝ` on `(D, C_1)` taking values in `[0, 1]`. -/
structure Utility where
  u : Bool → Bool → ℝ

/-- Utility gap `g(z) = u(1, z) - u(0, z)`. -/
def Utility.gap (U : Utility) (z : Bool) : ℝ := U.u true z - U.u false z

/-- Margins (M2)–(M3) and range `[0, 1]` on the utility function. -/
def ValidUtility (lam : ℝ) (U : Utility) : Prop :=
  (∀ d z, 0 ≤ U.u d z ∧ U.u d z ≤ 1) ∧
  lam ≤ |U.gap false| ∧ lam ≤ |U.gap true| ∧ U.gap false * U.gap true < 0

/-- Decision threshold `t = -g(0) / (g(1) - g(0)) ∈ (0, 1)`. -/
def Utility.threshold (U : Utility) : ℝ :=
  -U.gap false / (U.gap true - U.gap false)

lemma ValidUtility.gap_diff_ne_zero {lam : ℝ} {U : Utility} (hU : ValidUtility lam U) :
    U.gap true - U.gap false ≠ 0 := by
  intro h
  have h1 : U.gap true = U.gap false := sub_eq_zero.mp h
  have hneg := hU.2.2.2
  rw [h1] at hneg
  linarith [mul_self_nonneg (U.gap false)]

lemma ValidUtility.threshold_bounds {lam : ℝ} {U : Utility} (hlam : 0 < lam)
    (hU : ValidUtility lam U) :
    lam / (1 + lam) ≤ U.threshold ∧ U.threshold ≤ 1 / (1 + lam) ∧
    0 < U.threshold ∧ U.threshold < 1 := by
  have h0_le : |U.gap false| ≤ 1 := by
    rw [abs_le]; unfold Utility.gap
    have h00 := hU.1 false false; have h10 := hU.1 true false
    constructor <;> linarith
  have h1_le : |U.gap true| ≤ 1 := by
    rw [abs_le]; unfold Utility.gap
    have h01 := hU.1 false true; have h11 := hU.1 true true
    constructor <;> linarith
  have hlam0 : lam ≤ |U.gap false| := hU.2.1
  have hlam1 : lam ≤ |U.gap true| := hU.2.2.1
  have hneg : U.gap false * U.gap true < 0 := hU.2.2.2
  have h1plam : 0 < 1 + lam := by linarith
  rcases lt_trichotomy (U.gap false) 0 with hg0 | hg0 | hg0
  · have hg1 : 0 < U.gap true := by nlinarith
    have habs0 : |U.gap false| = -U.gap false := abs_of_neg hg0
    have habs1 : |U.gap true| = U.gap true := abs_of_pos hg1
    have hden : 0 < U.gap true - U.gap false := by linarith
    have ht : U.threshold = -U.gap false / (U.gap true - U.gap false) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht, div_le_div_iff₀ h1plam hden]; nlinarith
    · rw [ht, div_le_div_iff₀ hden h1plam]; nlinarith
    · rw [ht]; exact div_pos (by linarith) hden
    · rw [ht, div_lt_one hden]; linarith
  · rw [hg0, zero_mul] at hneg; linarith
  · have hg1 : U.gap true < 0 := by nlinarith
    have habs0 : |U.gap false| = U.gap false := abs_of_pos hg0
    have habs1 : |U.gap true| = -U.gap true := abs_of_neg hg1
    have hden : U.gap true - U.gap false < 0 := by linarith
    have hden' : 0 < U.gap false - U.gap true := by linarith
    have ht : U.threshold = U.gap false / (U.gap false - U.gap true) := by
      unfold Utility.threshold
      rw [show U.gap true - U.gap false = -(U.gap false - U.gap true) by ring, neg_div_neg_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht, div_le_div_iff₀ h1plam hden']; nlinarith
    · rw [ht, div_le_div_iff₀ hden' h1plam]; nlinarith
    · rw [ht]; exact div_pos hg0 hden'
    · rw [ht, div_lt_one hden']; linarith

/-- The four local interventions on a binary variable. -/
inductive LocalInt : Type
  | id
  | do0
  | do1
  | flip
  deriving DecidableEq

instance : Fintype LocalInt where
  elems := {.id, .do0, .do1, .flip}
  complete := fun x => by cases x <;> simp

lemma sum_localInt (f : LocalInt → ℝ) :
    (∑ i : LocalInt, f i) = f .id + f .do0 + f .do1 + f .flip := by
  change (Finset.sum {.id, .do0, .do1, .flip} f) = _
  simp [add_assoc]

/-- Probability of `C_j = 1` immediately after applying local intervention `i` to natural marginal `r`. -/
def intervenedProb (r : ℝ) : LocalInt → ℝ
  | .id => r
  | .do0 => 0
  | .do1 => 1
  | .flip => 1 - r

/-- Map `f_i : Bool → Bool` representing local intervention `i`. -/
def LocalInt.apply : LocalInt → Bool → Bool
  | .id, b => b
  | .do0, _ => false
  | .do1, _ => true
  | .flip, b => !b

lemma intervenedProb_affine (a b q : ℝ) (i : LocalInt) :
    intervenedProb ((1 - q) * a + q * b) i =
      (1 - q) * intervenedProb a i + q * intervenedProb b i := by
  cases i <;> simp only [intervenedProb] <;> ring

/-- Natural marginal `P_M(C_{k+1} = 1)` propagated down from the root `C_{n+1}`. -/
def upstreamVal {n : ℕ} (M : ChainModel n) : (k : ℕ) → k ≤ n → ℝ
  | k, _ =>
    if h : k < n then
      evalEdge (M.edges ⟨k, h⟩) (upstreamVal M (k + 1) h)
    else
      M.root
termination_by k _ => n - k

lemma upstreamVal_top {n : ℕ} (M : ChainModel n) : upstreamVal M n le_rfl = M.root := by
  unfold upstreamVal; simp

lemma upstreamVal_step {n : ℕ} (M : ChainModel n) (k : ℕ) (hk : k < n) :
    upstreamVal M k hk.le = evalEdge (M.edges ⟨k, hk⟩) (upstreamVal M (k + 1) hk) := by
  conv_lhs => unfold upstreamVal
  simp [hk]

lemma upstreamVal_tail {n : ℕ} (M : ChainModel (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ n), upstreamVal M.tail k hk = upstreamVal M (k + 1) (Nat.succ_le_succ hk)
  | k, hk => by
    by_cases h : k < n
    · rw [upstreamVal_step M.tail k h, upstreamVal_step M (k + 1) (Nat.succ_lt_succ h)]
      rw [upstreamVal_tail M (k + 1) h]
      rfl
    · have hkn : k = n := Nat.le_antisymm hk (Nat.not_lt.mp h)
      subst hkn
      rw [upstreamVal_top, upstreamVal_top]; rfl
termination_by k _ => n - k

/-- Downstream composite transfer map `T : [0,1] → [0,1]` from node `d` (`C_{d+1}`) to `0` (`C_1`). -/
def downstreamTransfer {n : ℕ} (M : ChainModel n) : (d : ℕ) → d ≤ n → ℝ → ℝ
  | 0, _, x => x
  | k + 1, hk, x =>
    downstreamTransfer M k (Nat.le_of_succ_le hk) (evalEdge (M.edges ⟨k, hk⟩) x)

lemma downstreamTransfer_succ_eq_evalEdge_tail {n : ℕ} (M : ChainModel (n + 1)) :
    ∀ (d : ℕ) (hd : d ≤ n) (x : ℝ),
      downstreamTransfer M (d + 1) (Nat.succ_le_succ hd) x =
        evalEdge (M.edges 0) (downstreamTransfer M.tail d hd x)
  | 0, _, x => rfl
  | k + 1, hk, x => by
    unfold downstreamTransfer
    rw [downstreamTransfer_succ_eq_evalEdge_tail M k (Nat.le_of_succ_le hk)]
    rfl

/-- Intercept `A = T(0) = P_M(C_1 = 1; do(C_j = 0))`. -/
def transA {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) : ℝ :=
  downstreamTransfer M d hd 0

/-- Slope `B = T(1) - T(0)`. -/
def transB {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) : ℝ :=
  downstreamTransfer M d hd 1 - downstreamTransfer M d hd 0

lemma downstreamTransfer_affine {n : ℕ} (M : ChainModel n) :
    ∀ (d : ℕ) (hd : d ≤ n) (x : ℝ),
      downstreamTransfer M d hd x = transA M d hd + transB M d hd * x
  | 0, _, x => by simp only [transA, transB, downstreamTransfer]; ring
  | k + 1, hk, x => by
    have ih := downstreamTransfer_affine M k (Nat.le_of_succ_le hk)
    simp only [transA, transB, downstreamTransfer]
    rw [ih (evalEdge (M.edges ⟨k, hk⟩) x), ih (evalEdge (M.edges ⟨k, hk⟩) 0),
        ih (evalEdge (M.edges ⟨k, hk⟩) 1)]
    unfold evalEdge; ring

lemma transB_succ {n : ℕ} (M : ChainModel n) (k : ℕ) (hk : k + 1 ≤ n) :
    transB M (k + 1) hk = transB M k (Nat.le_of_succ_le hk) * (M.edges ⟨k, hk⟩).slope := by
  conv_lhs => unfold transB; simp only [downstreamTransfer]
  rw [downstreamTransfer_affine M k (Nat.le_of_succ_le hk) (evalEdge (M.edges ⟨k, hk⟩) 1),
      downstreamTransfer_affine M k (Nat.le_of_succ_le hk) (evalEdge (M.edges ⟨k, hk⟩) 0)]
  unfold evalEdge Edge.slope; ring

lemma transB_zero {n : ℕ} (M : ChainModel n) : transB M 0 (Nat.zero_le n) = 1 := by
  unfold transB downstreamTransfer; ring

lemma transA_zero {n : ℕ} (M : ChainModel n) : transA M 0 (Nat.zero_le n) = 0 := rfl

lemma transB_abs_ge_pow {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 ≤ lam)
    (hM : ValidModel lam M) :
    ∀ (d : ℕ) (hd : d ≤ n), lam ^ d ≤ |transB M d hd|
  | 0, _ => by simp [transB_zero]
  | k + 1, hk => by
    rw [transB_succ, abs_mul, pow_succ]
    have ih := transB_abs_ge_pow hlam hM k (Nat.le_of_succ_le hk)
    have he : lam ≤ |(M.edges ⟨k, hk⟩).slope| := (hM.2.2 ⟨k, hk⟩).2.2.2.2
    exact mul_le_mul ih he hlam (abs_nonneg _)

lemma transB_ne_zero {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 < lam)
    (hM : ValidModel lam M) (d : ℕ) (hd : d ≤ n) : transB M d hd ≠ 0 := by
  have h1 : 0 < lam ^ d := pow_pos hlam d
  have h2 := transB_abs_ge_pow hlam.le hM d hd
  intro h0; rw [h0, abs_zero] at h2; linarith

lemma downstreamTransfer_upstreamVal {n : ℕ} (M : ChainModel n) :
    ∀ (d : ℕ) (hd : d ≤ n),
      downstreamTransfer M d hd (upstreamVal M d hd) = upstreamVal M 0 (Nat.zero_le n)
  | 0, _ => rfl
  | k + 1, hk => by
    unfold downstreamTransfer
    rw [← upstreamVal_step M k hk]
    exact downstreamTransfer_upstreamVal M k (Nat.le_of_succ_le hk)

lemma upstreamVal_bounds {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 ≤ lam)
    (hM : ValidModel lam M) :
    ∀ (k : ℕ) (hk : k ≤ n), lam ≤ upstreamVal M k hk ∧ upstreamVal M k hk ≤ 1 - lam
  | k, hk => by
    by_cases h : k < n
    · rw [upstreamVal_step M k h]
      have ih := upstreamVal_bounds hlam hM (k + 1) h
      have he := hM.2.2 ⟨k, h⟩
      unfold evalEdge
      have h0 : 0 ≤ upstreamVal M (k + 1) h := le_trans hlam ih.1
      have h1 : 0 ≤ 1 - upstreamVal M (k + 1) h := by linarith [ih.2]
      constructor <;> nlinarith [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
    · have hkn : k = n := Nat.le_antisymm hk (Nat.not_lt.mp h)
      subst hkn; rw [upstreamVal_top]; exact ⟨hM.1, hM.2.1⟩
termination_by k _ => n - k

/-- Probability of a binary outcome `b` given success probability `p`. -/
def bernoulliProb (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Local mechanism probability at node `k` under local intervention `i` at node `d`. -/
def intervenedFactor {n : ℕ} (M : ChainModel n) (d : ℕ) (i : LocalInt)
    (c : Fin (n + 1) → Bool) (k : Fin (n + 1)) : ℝ :=
  let p := if h : k.1 < n then
      if c ⟨k.1 + 1, by omega⟩ then (M.edges ⟨k.1, h⟩).b else (M.edges ⟨k.1, h⟩).a
    else M.root
  if k.1 = d then
    ∑ v : Bool, if i.apply v = c k then bernoulliProb p v else 0
  else
    bernoulliProb p (c k)

/-- Full causal Bayesian network joint distribution `P_M(c; σ_i)` on `{0,1}^{n+1}`. -/
def jointProb {n : ℕ} (M : ChainModel n) (d : ℕ) (i : LocalInt)
    (c : Fin (n + 1) → Bool) : ℝ :=
  ∏ k : Fin (n + 1), intervenedFactor M d i c k

private lemma sum_factor_bool_eq_one (p : ℝ) (i : LocalInt) (h : Prop) [Decidable h] :
    (∑ b : Bool, if h then (∑ v : Bool, if i.apply v = b then bernoulliProb p v else 0)
      else bernoulliProb p b) = 1 := by
  by_cases hh : h <;> cases i <;> simp [hh, LocalInt.apply, bernoulliProb]

private lemma factor_true_eq (p : ℝ) (i : LocalInt) :
    (∑ v : Bool, if i.apply v = true then bernoulliProb p v else 0) = intervenedProb p i := by
  cases i <;> simp [LocalInt.apply, bernoulliProb, intervenedProb]

private lemma factor_id_eq (p : ℝ) (b : Bool) :
    (∑ v : Bool, if LocalInt.id.apply v = b then bernoulliProb p v else 0) = bernoulliProb p b := by
  cases b <;> simp [LocalInt.apply, bernoulliProb]

/-- Exact marginalization of the full `2^(n+1)`-state CBN joint distribution:
`∑_c P_M(c; σ_i) = 1` and `∑_{c : c_0 = true} P_M(c; σ_i) = T(intervenedProb(r, i))`. -/
theorem cbn_marginal_eq_downstreamTransfer :
    ∀ {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (i : LocalInt),
      (∑ c : Fin (n + 1) → Bool, jointProb M d i c) = 1 ∧
      (∑ c : Fin (n + 1) → Bool, if c 0 then jointProb M d i c else 0) =
        downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)
  | 0, M, d, hd, i => by
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun f => f 0
        invFun := fun b _ => b
        left_inv := fun f => funext fun j => by fin_cases j; rfl
        right_inv := fun _ => rfl }
    have hjp : ∀ b : Bool, jointProb M 0 i (e.symm b) =
        ∑ v : Bool, if i.apply v = b then bernoulliProb M.root v else 0 := by
      intro b; unfold jointProb intervenedFactor; simp [e]
    constructor
    · rw [← Equiv.sum_comp e.symm]
      simp_rw [hjp]
      simpa using sum_factor_bool_eq_one M.root i True
    · rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
      have ht0 : e.symm true 0 = true := rfl
      have hf0 : e.symm false 0 = false := rfl
      simp only [ht0, hf0, ↓reduceIte, Bool.false_eq_true, add_zero]
      rw [hjp true, factor_true_eq, downstreamTransfer, upstreamVal_top]
  | n + 1, M, d, hd, i => by
    let e : (Fin (n + 2) → Bool) ≃ Bool × (Fin (n + 1) → Bool) :=
      { toFun := fun c => (c 0, fun j => c j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun c => by ext j; refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun ⟨b, g⟩ => by ext <;> simp }
    have hcons_next : ∀ (b : Bool) (g : Fin (n + 1) → Bool) (j : Fin (n + 1)) (hj : j.1 < n),
        Fin.cons (α := fun _ => Bool) b g ⟨j.succ.1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ hj)⟩ =
          g ⟨j.1 + 1, Nat.succ_lt_succ hj⟩ := fun b g j hj =>
      Fin.cons_succ (α := fun _ => Bool) b g ⟨j.1 + 1, Nat.succ_lt_succ hj⟩
    have hsplit_zero : ∀ b g,
        jointProb M 0 i (Fin.cons b g) =
          (∑ v : Bool, if i.apply v = b then
            bernoulliProb (if g 0 then (M.edges 0).b else (M.edges 0).a) v else 0) *
          jointProb M.tail 0 .id g := by
      intro b g
      unfold jointProb
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold intervenedFactor; simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        unfold intervenedFactor ChainModel.tail
        have hne : j.succ.1 ≠ 0 := Nat.succ_ne_zero j.1
        simp only [hne, ↓reduceIte, Fin.cons_succ]
        by_cases hj : j.1 < n
        · have hj1 : j.succ.1 < n + 1 := Nat.succ_lt_succ hj
          simp only [hj, hj1, ↓reduceDIte]
          rw [hcons_next b g j hj]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceIte, factor_id_eq, Fin.val_succ]; rfl
          · simp only [hj0, ↓reduceIte]; rfl
        · have hj1 : ¬ (j.succ.1 < n + 1) := by rw [Fin.val_succ]; omega
          simp only [hj, hj1, ↓reduceDIte]
          by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceIte, factor_id_eq]
          · simp only [hj0, ↓reduceIte]
    have hsplit_succ : ∀ d' b g,
        jointProb M (d' + 1) i (Fin.cons b g) =
          bernoulliProb (if g 0 then (M.edges 0).b else (M.edges 0).a) b *
          jointProb M.tail d' i g := by
      intro d' b g
      unfold jointProb
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) ?_ ?_
      · unfold intervenedFactor; simp
      · refine Finset.prod_congr rfl fun j _ => ?_
        unfold intervenedFactor ChainModel.tail
        have heq : (j.succ.1 = d' + 1) ↔ (j.1 = d') := Nat.succ_inj
        simp only [Fin.cons_succ, heq]
        by_cases hj : j.1 < n
        · have hj1 : j.succ.1 < n + 1 := Nat.succ_lt_succ hj
          simp only [hj, hj1, ↓reduceDIte]
          rw [hcons_next b g j hj]; rfl
        · have hj1 : ¬ (j.succ.1 < n + 1) := by rw [Fin.val_succ]; omega
          simp only [hj, hj1, ↓reduceDIte]
    cases d with
    | zero =>
      have ih := cbn_marginal_eq_downstreamTransfer M.tail 0 (Nat.zero_le n) .id
      have hsum_false : (∑ g : Fin (n + 1) → Bool,
          if g 0 then 0 else jointProb M.tail 0 .id g) = 1 - upstreamVal M.tail 0 (Nat.zero_le n) := by
        have hadd : (∑ g : Fin (n + 1) → Bool,
            ((if g 0 then jointProb M.tail 0 .id g else 0) +
             (if g 0 then 0 else jointProb M.tail 0 .id g))) = 1 := by
          convert ih.1 using 1
          refine Finset.sum_congr rfl fun g _ => ?_; cases g 0 <;> simp
        rw [Finset.sum_add_distrib, ih.2] at hadd
        simp only [downstreamTransfer, intervenedProb] at hadd; linarith
      constructor
      · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
        have he_symm : ∀ p : Bool × (Fin (n + 1) → Bool), e.symm p = Fin.cons p.1 p.2 := fun _ => rfl
        simp_rw [he_symm, hsplit_zero, ← Finset.sum_mul]
        have h1 : ∀ g : Fin (n + 1) → Bool,
            (∑ b : Bool, ∑ v : Bool, if i.apply v = b then
              bernoulliProb (if g 0 then (M.edges 0).b else (M.edges 0).a) v else 0) = 1 :=
          fun g => by simpa using sum_factor_bool_eq_one _ i True
        simp_rw [h1, one_mul]; exact ih.1
      · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
        have he_symm : ∀ p : Bool × (Fin (n + 1) → Bool), e.symm p = Fin.cons p.1 p.2 := fun _ => rfl
        simp_rw [he_symm, Fin.cons_zero]
        simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
        simp_rw [hsplit_zero, factor_true_eq]
        have hsep : ∀ g : Fin (n + 1) → Bool,
            intervenedProb (if g 0 then (M.edges 0).b else (M.edges 0).a) i *
              jointProb M.tail 0 .id g =
            intervenedProb (M.edges 0).a i * (if g 0 then 0 else jointProb M.tail 0 .id g) +
            intervenedProb (M.edges 0).b i * (if g 0 then jointProb M.tail 0 .id g else 0) := by
          intro g; cases g 0 <;> simp
        simp_rw [hsep, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_false, ih.2]
        simp only [downstreamTransfer, intervenedProb]
        rw [upstreamVal_step M 0 (Nat.zero_lt_succ n), ← upstreamVal_tail M 0 (Nat.zero_le n)]
        have h0eq : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0eq]
        unfold evalEdge
        cases i <;> dsimp only [intervenedProb] <;> ring
    | succ d' =>
      have hd' : d' ≤ n := Nat.le_of_succ_le_succ hd
      have ih := cbn_marginal_eq_downstreamTransfer M.tail d' hd' i
      set q := downstreamTransfer M.tail d' hd' (intervenedProb (upstreamVal M.tail d' hd') i)
      have hsum_false : (∑ g : Fin (n + 1) → Bool,
          if g 0 then 0 else jointProb M.tail d' i g) = 1 - q := by
        have hadd : (∑ g : Fin (n + 1) → Bool,
            ((if g 0 then jointProb M.tail d' i g else 0) +
             (if g 0 then 0 else jointProb M.tail d' i g))) = 1 := by
          convert ih.1 using 1
          refine Finset.sum_congr rfl fun g _ => ?_; cases g 0 <;> simp
        rw [Finset.sum_add_distrib, ih.2] at hadd; linarith
      constructor
      · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
        have he_symm : ∀ p : Bool × (Fin (n + 1) → Bool), e.symm p = Fin.cons p.1 p.2 := fun _ => rfl
        simp_rw [he_symm, hsplit_succ d', ← Finset.sum_mul]
        have h1 : ∀ g : Fin (n + 1) → Bool,
            (∑ b : Bool, bernoulliProb (if g 0 then (M.edges 0).b else (M.edges 0).a) b) = 1 :=
          fun g => by simp [bernoulliProb]
        simp_rw [h1, one_mul]; exact ih.1
      · rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
        have he_symm : ∀ p : Bool × (Fin (n + 1) → Bool), e.symm p = Fin.cons p.1 p.2 := fun _ => rfl
        simp_rw [he_symm, Fin.cons_zero]
        simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
        simp_rw [hsplit_succ d', bernoulliProb]
        simp only [↓reduceIte]
        have hsep : ∀ g : Fin (n + 1) → Bool,
            (if g 0 then (M.edges 0).b else (M.edges 0).a) * jointProb M.tail d' i g =
            (M.edges 0).a * (if g 0 then 0 else jointProb M.tail d' i g) +
            (M.edges 0).b * (if g 0 then jointProb M.tail d' i g else 0) := by
          intro g; cases g 0 <;> simp
        simp_rw [hsep, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_false, ih.2]
        rw [downstreamTransfer_succ_eq_evalEdge_tail M d' hd', ← upstreamVal_tail M d' hd']
        unfold evalEdge; ring

/-! ## Section 2: Mixtures, Optimal Policies, Positive Ray Lemma, and Exact Equivalence -/

/-- A mixture `σ ∈ Σ_W` over the four local interventions on `W = {C_j}`. -/
structure Mixture where
  w : LocalInt → ℝ
  nonneg : ∀ i, 0 ≤ w i
  sum_one : ∑ i : LocalInt, w i = 1

/-- Rational mixtures supported only on `{id, do0, do1}` (excluding `flip`). -/
def Mixture.isThreeProfileRat (σ : Mixture) : Prop :=
  σ.w .flip = 0 ∧ ∀ i : LocalInt, ∃ q : ℚ, (q : ℝ) = σ.w i

/-- Intervened endpoint probability `P_M(C_1 = 1; σ)` under mixture `σ`. -/
def endpointProb {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (σ : Mixture) : ℝ :=
  ∑ i : LocalInt, σ.w i * downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)

/-- Expected utility `V_M(π; σ)` directly from the full `2^(n+1)`-state CBN joint distribution. -/
def expectedUtility {n : ℕ} (M : ChainModel n) (d : ℕ) (U : Utility) (σ : Mixture)
    (pi : ℝ) : ℝ :=
  ∑ i : LocalInt, σ.w i *
    ∑ c : Fin (n + 1) → Bool, jointProb M d i c *
      ((1 - pi) * U.u false (c 0) + pi * U.u true (c 0))

/-- Advantage functional `Δ_M(σ) = (g(1) - g(0)) * (P_M(C_1 = 1; σ) - t)`. -/
def advantage {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) (σ : Mixture) : ℝ :=
  (U.gap true - U.gap false) * (endpointProb M d hd σ - U.threshold)

lemma expectedUtility_decomp {n : ℕ} {lam : ℝ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n)
    {U : Utility} (hU : ValidUtility lam U) (σ : Mixture) (pi : ℝ) :
    expectedUtility M d U σ pi =
      (1 - endpointProb M d hd σ) * U.u false false +
      endpointProb M d hd σ * U.u false true +
      pi * advantage M d hd U σ := by
  have hden : U.gap true - U.gap false ≠ 0 := hU.gap_diff_ne_zero
  have hpi_i : ∀ i : LocalInt,
      (∑ c : Fin (n + 1) → Bool, jointProb M d i c *
        ((1 - pi) * U.u false (c 0) + pi * U.u true (c 0))) =
      let p := downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)
      (1 - p) * U.u false false + p * U.u false true +
      pi * ((1 - p) * U.gap false + p * U.gap true) := by
    intro i
    have hm := cbn_marginal_eq_downstreamTransfer M d hd i
    set p := downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)
    have hfalse : (∑ c : Fin (n + 1) → Bool, if c 0 then 0 else jointProb M d i c) = 1 - p := by
      have hadd : (∑ c : Fin (n + 1) → Bool,
          ((if c 0 then jointProb M d i c else 0) +
           (if c 0 then 0 else jointProb M d i c))) = 1 := by
        convert hm.1 using 1
        refine Finset.sum_congr rfl fun c _ => ?_; cases c 0 <;> simp
      rw [Finset.sum_add_distrib, hm.2] at hadd; linarith
    have hsplit : ∀ c : Fin (n + 1) → Bool,
        jointProb M d i c * ((1 - pi) * U.u false (c 0) + pi * U.u true (c 0)) =
        ((1 - pi) * U.u false false + pi * U.u true false) *
          (if c 0 then 0 else jointProb M d i c) +
        ((1 - pi) * U.u false true + pi * U.u true true) *
          (if c 0 then jointProb M d i c else 0) := by
      intro c; cases c 0 <;> simp <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hfalse, hm.2]
    unfold Utility.gap; ring
  unfold expectedUtility advantage endpointProb
  simp_rw [hpi_i]
  have hsumw : ∑ i : LocalInt, σ.w i = 1 := σ.sum_one
  have h1 : ∑ i : LocalInt, σ.w i *
      ((1 - downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) * U.u false false +
       downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i) * U.u false true +
       pi * ((1 - downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) * U.gap false +
             downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i) * U.gap true)) =
      (1 - ∑ i : LocalInt, σ.w i * downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) *
        U.u false false +
      (∑ i : LocalInt, σ.w i * downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) *
        U.u false true +
      pi * ((1 - ∑ i : LocalInt, σ.w i * downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) *
        U.gap false +
        (∑ i : LocalInt, σ.w i * downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i)) *
        U.gap true) := by
    simp_rw [sum_localInt] at hsumw ⊢
    linear_combination (hsumw) * (U.u false false + pi * U.gap false)
  rw [h1]
  have hgap : ∀ p : ℝ, (1 - p) * U.gap false + p * U.gap true =
      (U.gap true - U.gap false) * (p - U.threshold) := by
    intro p; unfold Utility.threshold; field_simp [hden]; ring
  rw [hgap]

/-- A policy `π ∈ [0, 1]` is optimal for `(M, σ)` if it maximizes expected utility. -/
def IsOptimalPolicy {n : ℕ} (M : ChainModel n) (d : ℕ) (U : Utility) (σ : Mixture)
    (pi : ℝ) : Prop :=
  0 ≤ pi ∧ pi ≤ 1 ∧ ∀ pi' : ℝ, 0 ≤ pi' → pi' ≤ 1 →
    expectedUtility M d U σ pi' ≤ expectedUtility M d U σ pi

/-- Two models share an optimal-policy family over all mixtures `σ ∈ Σ_W`. -/
def SharesOptimalPolicy {n : ℕ} (M M' : ChainModel n) (d : ℕ) (U : Utility) : Prop :=
  ∀ σ : Mixture, ∃ pi : ℝ, IsOptimalPolicy M d U σ pi ∧ IsOptimalPolicy M' d U σ pi

/-- Two models share an optimal-policy family over rational mixtures of `{id, do0, do1}` alone. -/
def SharesOptimalPolicyThreeRat {n : ℕ} (M M' : ChainModel n) (d : ℕ) (U : Utility) : Prop :=
  ∀ σ : Mixture, σ.isThreeProfileRat →
    ∃ pi : ℝ, IsOptimalPolicy M d U σ pi ∧ IsOptimalPolicy M' d U σ pi

lemma sharesOptimalPolicy_implies_threeRat {n : ℕ} {M M' : ChainModel n} {d : ℕ} {U : Utility}
    (h : SharesOptimalPolicy M M' d U) : SharesOptimalPolicyThreeRat M M' d U :=
  fun σ _ => h σ

lemma isOptimalPolicy_iff {n : ℕ} {lam : ℝ} {M : ChainModel n} {d : ℕ} {hd : d ≤ n}
    {U : Utility} (hU : ValidUtility lam U) (σ : Mixture) (pi : ℝ) :
    IsOptimalPolicy M d U σ pi ↔
      0 ≤ pi ∧ pi ≤ 1 ∧
      (0 < advantage M d hd U σ → pi = 1) ∧
      (advantage M d hd U σ < 0 → pi = 0) := by
  unfold IsOptimalPolicy
  simp_rw [expectedUtility_decomp M d hd hU σ]
  constructor
  · rintro ⟨h0, h1, hopt⟩
    refine ⟨h0, h1, ?_, ?_⟩
    · intro hpos
      have hle := hopt 1 zero_le_one le_rfl
      nlinarith
    · intro hneg
      have hle := hopt 0 le_rfl zero_le_one
      nlinarith
  · rintro ⟨h0, h1, hpos, hneg⟩
    refine ⟨h0, h1, fun pi' h0' h1' => ?_⟩
    rcases lt_trichotomy (advantage M d hd U σ) 0 with h | h | h
    · rw [hneg h]; nlinarith
    · rw [h]; linarith
    · rw [hpos h]; nlinarith

/-- Sign characterization: sharing an optimal policy at `σ` is equivalent to
`(P_M(C_1=1; σ) - t) * (P_{M'}(C_1=1; σ) - t) ≥ 0`. -/
lemma sharesOptimalPolicy_at_iff {n : ℕ} {lam : ℝ} {M M' : ChainModel n} {d : ℕ} {hd : d ≤ n}
    {U : Utility} (hU : ValidUtility lam U) (σ : Mixture) :
    (∃ pi : ℝ, IsOptimalPolicy M d U σ pi ∧ IsOptimalPolicy M' d U σ pi) ↔
      0 ≤ (endpointProb M d hd σ - U.threshold) * (endpointProb M' d hd σ - U.threshold) := by
  have hden : U.gap true - U.gap false ≠ 0 := hU.gap_diff_ne_zero
  have hsq : 0 < (U.gap true - U.gap false) ^ 2 := sq_pos_of_ne_zero hden
  simp_rw [isOptimalPolicy_iff (hd := hd) hU σ]
  constructor
  · rintro ⟨pi, ⟨_, _, hp1, hn1⟩, ⟨_, _, hp2, hn2⟩⟩
    have hprod : 0 ≤ advantage M d hd U σ * advantage M' d hd U σ := by
      by_contra hlt; push Not at hlt
      rcases lt_trichotomy (advantage M d hd U σ) 0 with h1 | h1 | h1
      · have h2 : 0 < advantage M' d hd U σ := by nlinarith
        have := hn1 h1; have := hp2 h2; linarith
      · rw [h1, zero_mul] at hlt; linarith
      · have h2 : advantage M' d hd U σ < 0 := by nlinarith
        have := hp1 h1; have := hn2 h2; linarith
    unfold advantage at hprod
    have hmul : advantage M d hd U σ * advantage M' d hd U σ =
        (U.gap true - U.gap false) ^ 2 *
          ((endpointProb M d hd σ - U.threshold) * (endpointProb M' d hd σ - U.threshold)) := by
      unfold advantage; ring
    rw [← hmul] at *
    nlinarith
  · intro hprod
    have hadv : 0 ≤ advantage M d hd U σ * advantage M' d hd U σ := by
      unfold advantage
      have hmul : (U.gap true - U.gap false) * (endpointProb M d hd σ - U.threshold) *
          ((U.gap true - U.gap false) * (endpointProb M' d hd σ - U.threshold)) =
          (U.gap true - U.gap false) ^ 2 *
            ((endpointProb M d hd σ - U.threshold) * (endpointProb M' d hd σ - U.threshold)) := by ring
      rw [hmul]; exact mul_nonneg hsq.le hprod
    by_cases h1 : 0 < advantage M d hd U σ ∨ 0 < advantage M' d hd U σ
    · refine ⟨1, ⟨zero_le_one, le_rfl, fun _ => rfl, fun hn => ?_⟩,
        ⟨zero_le_one, le_rfl, fun _ => rfl, fun hn => ?_⟩⟩
      · rcases h1 with hp | hp <;> nlinarith
      · rcases h1 with hp | hp <;> nlinarith
    · push Not at h1
      refine ⟨0, ⟨le_rfl, zero_le_one, fun hp => by linarith [h1.1], fun _ => rfl⟩,
        ⟨le_rfl, zero_le_one, fun hp => by linarith [h1.2], fun _ => rfl⟩⟩

/-- Shifted score `α = T(0) - t` and `β = T(1) - t`. -/
def shiftedAlpha {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : ℝ :=
  transA M d hd - U.threshold

def shiftedBeta {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : ℝ :=
  transA M d hd + transB M d hd - U.threshold

lemma shifted_endpointProb {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility)
    (σ : Mixture) :
    endpointProb M d hd σ - U.threshold =
      σ.w .id * ((1 - upstreamVal M d hd) * shiftedAlpha M d hd U +
                 upstreamVal M d hd * shiftedBeta M d hd U) +
      σ.w .do0 * shiftedAlpha M d hd U +
      σ.w .do1 * shiftedBeta M d hd U +
      σ.w .flip * (upstreamVal M d hd * shiftedAlpha M d hd U +
                   (1 - upstreamVal M d hd) * shiftedBeta M d hd U) := by
  unfold endpointProb shiftedAlpha shiftedBeta
  have hsum := σ.sum_one
  simp_rw [sum_localInt] at hsum ⊢
  simp_rw [intervenedProb, downstreamTransfer_affine M d hd]
  linear_combination U.threshold * hsum

/-- Negation (`flip`) is an exact affine combination of `id`, `do0`, and `do1`. -/
lemma flip_redundant {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) :
    (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) .flip) - U.threshold) =
      (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) .do0) - U.threshold) +
      (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) .do1) - U.threshold) -
      (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) .id) - U.threshold) := by
  simp_rw [intervenedProb, downstreamTransfer_affine M d hd]; ring

/-- Segment-det lemma over rational weights: if `a > 0 > b` and `(1-q)a + qb` never has strictly
opposite sign to `(1-q)c + qd` for rational `q ∈ [0, 1]`, then `c ≥ 0 ≥ d` and `a * d = b * c`. -/
lemma rat_segment_det {a b c d : ℝ} (ha : 0 < a) (hb : b < 0)
    (h : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → 0 ≤ ((1 - (q : ℝ)) * a + (q : ℝ) * b) *
      ((1 - (q : ℝ)) * c + (q : ℝ) * d)) :
    0 ≤ c ∧ d ≤ 0 ∧ a * d = b * c := by
  have hc : 0 ≤ c := by
    have h0 := h 0 le_rfl zero_le_one; simp at h0; nlinarith
  have hd : d ≤ 0 := by
    have h1 := h 1 zero_le_one le_rfl; simp at h1; nlinarith
  have hab : 0 < a - b := by linarith
  set qstar : ℝ := a / (a - b)
  have hq0 : 0 < qstar := div_pos ha hab
  have hq1 : qstar < 1 := (div_lt_one hab).mpr (by linarith)
  have heq : a * d = b * c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `(1 - qstar) * c + qstar * d = (a*d - b*c)/(a - b) < 0`
      -- Pick rational `q < qstar` close enough that `(1-q)a + qb > 0` while `(1-q)c + qd < 0`.
      have hcd : c - d > 0 ∨ c - d = 0 := by
        rcases lt_or_eq_of_le (show 0 ≤ c - d by linarith) with hpos | heq0
        · exact Or.inl hpos
        · exact Or.inr heq0.symm
      have hval_star : (1 - qstar) * c + qstar * d < 0 := by
        have hrew : (1 - qstar) * c + qstar * d = (a * d - b * c) / (a - b) := by
          unfold qstar; field_simp [hab.ne']; ring
        rw [hrew]; exact div_neg_of_neg_of_pos (by linarith) hab
      -- If `c = 0`, then `d < 0`; any rational `q ∈ (0, qstar)` works!
      -- Generally, for `q` close to `qstar` from below:
      have hlo : max 0 (qstar - (-( (1 - qstar) * c + qstar * d)) / (c - d + 1)) < qstar := by
        apply max_lt hq0
        have hpos : 0 < (-((1 - qstar) * c + qstar * d)) / (c - d + 1) :=
          div_pos (by linarith) (by linarith)
        linarith
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hlo
      have hq_nonneg : (0 : ℚ) ≤ q := by
        exact_mod_cast (le_trans (le_max_left _ _) hqlo.le)
      have hq_le_one : q ≤ 1 := by
        exact_mod_cast (le_trans hqhi.le hq1.le)
      have hpos1 : 0 < (1 - (q : ℝ)) * a + (q : ℝ) * b := by
        have : (1 - (q : ℝ)) * a + (q : ℝ) * b = (a - b) * (qstar - (q : ℝ)) := by
          unfold qstar; field_simp [hab.ne']; ring
        rw [this]; exact mul_pos hab (by linarith)
      have hneg2 : (1 - (q : ℝ)) * c + (q : ℝ) * d < 0 := by
        have hdiff : ((1 - (q : ℝ)) * c + (q : ℝ) * d) - ((1 - qstar) * c + qstar * d) =
            (c - d) * (qstar - (q : ℝ)) := by ring
        have hbound : qstar - (q : ℝ) < (-((1 - qstar) * c + qstar * d)) / (c - d + 1) := by
          have := lt_of_le_of_lt (le_max_right _ _) hqlo; linarith
        have hcd1 : 0 < c - d + 1 := by linarith
        have hmul : (c - d) * (qstar - (q : ℝ)) < -((1 - qstar) * c + qstar * d) := by
          have h1 : (c - d) * (qstar - (q : ℝ)) ≤ (c - d + 1) * (qstar - (q : ℝ)) := by nlinarith
          have h2 : (c - d + 1) * (qstar - (q : ℝ)) < -((1 - qstar) * c + qstar * d) := by
            rwa [lt_div_iff₀' hcd1] at hbound
          linarith
        linarith
      have := h q hq_nonneg hq_le_one
      nlinarith
    · -- Opposite-sign case `a * d > b * c`: `(1 - qstar) * c + qstar * d > 0`, pick rational `q > qstar`.
      have hval_star : 0 < (1 - qstar) * c + qstar * d := by
        have hrew : (1 - qstar) * c + qstar * d = (a * d - b * c) / (a - b) := by
          unfold qstar; field_simp [hab.ne']; ring
        rw [hrew]; exact div_pos (by linarith) hab
      have hhi : qstar < min 1 (qstar + ((1 - qstar) * c + qstar * d) / (c - d + 1)) := by
        apply lt_min hq1
        have hpos : 0 < ((1 - qstar) * c + qstar * d) / (c - d + 1) :=
          div_pos hval_star (by linarith)
        linarith
      obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn hhi
      have hq_nonneg : (0 : ℚ) ≤ q := by
        exact_mod_cast (le_trans hq0.le hqlo.le)
      have hq_le_one : q ≤ 1 := by
        exact_mod_cast (le_trans hqhi.le (min_le_left _ _))
      have hneg1 : (1 - (q : ℝ)) * a + (q : ℝ) * b < 0 := by
        have : (1 - (q : ℝ)) * a + (q : ℝ) * b = (a - b) * (qstar - (q : ℝ)) := by
          unfold qstar; field_simp [hab.ne']; ring
        rw [this]; exact mul_neg_of_pos_of_neg hab (by linarith)
      have hpos2 : 0 < (1 - (q : ℝ)) * c + (q : ℝ) * d := by
        have hdiff : ((1 - qstar) * c + qstar * d) - ((1 - (q : ℝ)) * c + (q : ℝ) * d) =
            (c - d) * ((q : ℝ) - qstar) := by ring
        have hbound : (q : ℝ) - qstar < ((1 - qstar) * c + qstar * d) / (c - d + 1) := by
          have := lt_of_lt_of_le hqhi (min_le_right _ _); linarith
        have hcd1 : 0 < c - d + 1 := by linarith
        have hmul : (c - d) * ((q : ℝ) - qstar) < (1 - qstar) * c + qstar * d := by
          have h1 : (c - d) * ((q : ℝ) - qstar) ≤ (c - d + 1) * ((q : ℝ) - qstar) := by nlinarith
          have h2 : (c - d + 1) * ((q : ℝ) - qstar) < (1 - qstar) * c + qstar * d := by
            rwa [lt_div_iff₀' hcd1] at hbound
          linarith
        linarith
      have := h q hq_nonneg hq_le_one
      nlinarith
  exact ⟨hc, hd, heq⟩

/-- Helper: if `v_0 = 0`, `v_1 > 0` (or `< 0`), and rational mixtures with `v_0, v_1` preserve sign
against `(v'_0, v'_1)`, then `v'_0 = 0`. -/
lemma rat_zero_endpoint {b c d : ℝ}
    (h : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → 0 ≤ ((q : ℝ) * b) * ((1 - (q : ℝ)) * c + (q : ℝ) * d)) :
    (0 < b → 0 ≤ c) ∧ (b < 0 → c ≤ 0) := by
  constructor
  · intro hbp
    by_contra hc; push Not at hc
    have hhi : (0 : ℝ) < min 1 ((-c) / (|d| - c + 1)) := by
      apply lt_min zero_lt_one
      exact div_pos (by linarith) (by linarith [abs_nonneg d])
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hhi
    have hq_ge : (0 : ℚ) ≤ q := by exact_mod_cast hq0.le
    have hq_le : q ≤ 1 := by exact_mod_cast (le_trans hq1.le (min_le_left _ _))
    have h1 : 0 < (q : ℝ) * b := mul_pos hq0 hbp
    have hbound : (q : ℝ) < (-c) / (|d| - c + 1) := lt_of_lt_of_le hq1 (min_le_right _ _)
    have hden : 0 < |d| - c + 1 := by linarith [abs_nonneg d]
    have h2 : (1 - (q : ℝ)) * c + (q : ℝ) * d < 0 := by
      have hmul : (q : ℝ) * (|d| - c + 1) < -c := (lt_div_iff₀ hden).mp hbound
      have hdle : d ≤ |d| := le_abs_self d
      nlinarith
    have := h q hq_ge hq_le
    nlinarith
  · intro hbn
    by_contra hc; push Not at hc
    have hhi : (0 : ℝ) < min 1 (c / (|d| + c + 1)) := by
      apply lt_min zero_lt_one
      exact div_pos hc (by linarith [abs_nonneg d])
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn hhi
    have hq_ge : (0 : ℚ) ≤ q := by exact_mod_cast hq0.le
    have hq_le : q ≤ 1 := by exact_mod_cast (le_trans hq1.le (min_le_left _ _))
    have h1 : (q : ℝ) * b < 0 := mul_neg_of_pos_of_neg hq0 hbn
    have hbound : (q : ℝ) < c / (|d| + c + 1) := lt_of_lt_of_le hq1 (min_le_right _ _)
    have hden : 0 < |d| + c + 1 := by linarith [abs_nonneg d]
    have h2 : 0 < (1 - (q : ℝ)) * c + (q : ℝ) * d := by
      have hmul : (q : ℝ) * (|d| + c + 1) < c := (lt_div_iff₀ hden).mp hbound
      have hdge : -|d| ≤ d := neg_abs_le d
      nlinarith
    have := h q hq_ge hq_le
    nlinarith

/-- Two-profile rational mixture between `i₁` and `i₂` with weight `q ∈ [0, 1] ∩ ℚ` on `i₂`. -/
def twoProfileRatMixture (i₁ i₂ : LocalInt) (hne : i₁ ≠ i₂) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Mixture where
  w := fun i => if i = i₁ then 1 - (q : ℝ) else if i = i₂ then (q : ℝ) else 0
  nonneg := fun i => by
    by_cases h1 : i = i₁
    · rw [if_pos h1]; exact sub_nonneg.mpr (by exact_mod_cast hq1)
    · rw [if_neg h1]
      by_cases h2 : i = i₂
      · rw [if_pos h2]; exact_mod_cast hq0
      · rw [if_neg h2]
  sum_one := by
    rw [sum_localInt]
    cases i₁ <;> cases i₂ <;> first | exact (hne rfl).elim | simp

lemma twoProfileRatMixture_isThree {i₁ i₂ : LocalInt} (hne : i₁ ≠ i₂)
    (h1 : i₁ ≠ .flip) (h2 : i₂ ≠ .flip) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (twoProfileRatMixture i₁ i₂ hne q hq0 hq1).isThreeProfileRat := by
  constructor
  · simp [twoProfileRatMixture, h1.symm, h2.symm]
  · intro i
    dsimp only [twoProfileRatMixture]
    by_cases hi1 : i = i₁
    · exact ⟨1 - q, by rw [if_pos hi1]; push_cast; rfl⟩
    · by_cases hi2 : i = i₂
      · exact ⟨q, by rw [if_neg hi1, if_pos hi2]⟩
      · exact ⟨0, by rw [if_neg hi1, if_neg hi2]; push_cast; rfl⟩

lemma endpointProb_twoProfile {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility)
    {i₁ i₂ : LocalInt} (hne : i₁ ≠ i₂) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    endpointProb M d hd (twoProfileRatMixture i₁ i₂ hne q hq0 hq1) - U.threshold =
      (1 - (q : ℝ)) * (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i₁) - U.threshold) +
      (q : ℝ) * (downstreamTransfer M d hd (intervenedProb (upstreamVal M d hd) i₂) - U.threshold) := by
  unfold endpointProb twoProfileRatMixture
  rw [sum_localInt]
  cases i₁ <;> cases i₂ <;> first | exact (hne rfl).elim | (simp; ring)

/-- The three disjoint chambers partitioning `M_chain(s, λ)`. -/
def Straddling {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : Prop :=
  shiftedAlpha M d hd U * shiftedBeta M d hd U < 0

def UpperClosed {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : Prop :=
  0 ≤ shiftedAlpha M d hd U ∧ 0 ≤ shiftedBeta M d hd U

def LowerClosed {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : Prop :=
  shiftedAlpha M d hd U ≤ 0 ∧ shiftedBeta M d hd U ≤ 0

def UpperOpen {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : Prop :=
  0 < shiftedAlpha M d hd U ∧ 0 < shiftedBeta M d hd U

def LowerOpen {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : Prop :=
  shiftedAlpha M d hd U < 0 ∧ shiftedBeta M d hd U < 0

/-- Threshold preimage `x_* = (t - A) / B`. -/
def thresholdPreimage {n : ℕ} (M : ChainModel n) (d : ℕ) (hd : d ≤ n) (U : Utility) : ℝ :=
  (U.threshold - transA M d hd) / transB M d hd

/-- Exact chamber partition: every valid model belongs to a unique one of
`Straddling`, `UpperClosed`, or `LowerClosed`. -/
theorem chamber_partition {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 < lam)
    (hM : ValidModel lam M) (d : ℕ) (hd : d ≤ n) (U : Utility) :
    (Straddling M d hd U ∨ UpperClosed M d hd U ∨ LowerClosed M d hd U) ∧
    ¬(Straddling M d hd U ∧ UpperClosed M d hd U) ∧
    ¬(Straddling M d hd U ∧ LowerClosed M d hd U) ∧
    ¬(UpperClosed M d hd U ∧ LowerClosed M d hd U) := by
  have hB : transB M d hd ≠ 0 := transB_ne_zero hlam hM d hd
  have hdiff : shiftedBeta M d hd U - shiftedAlpha M d hd U ≠ 0 := by
    unfold shiftedAlpha shiftedBeta; simpa using hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Straddling UpperClosed LowerClosed
    rcases le_or_gt 0 (shiftedAlpha M d hd U) with ha | ha <;>
    rcases le_or_gt 0 (shiftedBeta M d hd U) with hb | hb
    · exact Or.inr (Or.inl ⟨ha, hb⟩)
    · rcases eq_or_lt_of_le ha with ha0 | hap
      · exact Or.inr (Or.inr ⟨ha0.symm.le, hb.le⟩)
      · exact Or.inl (mul_neg_of_pos_of_neg hap hb)
    · rcases eq_or_lt_of_le hb with hb0 | hbp
      · exact Or.inr (Or.inr ⟨ha.le, hb0.symm.le⟩)
      · exact Or.inl (mul_neg_of_neg_of_pos ha hbp)
    · exact Or.inr (Or.inr ⟨ha.le, hb.le⟩)
  · rintro ⟨hs, ⟨ha, hb⟩⟩; unfold Straddling at hs; nlinarith
  · rintro ⟨hs, ⟨ha, hb⟩⟩; unfold Straddling at hs; nlinarith
  · rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
    have ha0 : shiftedAlpha M d hd U = 0 := le_antisymm ha2 ha1
    have hb0 : shiftedBeta M d hd U = 0 := le_antisymm hb2 hb1
    exact hdiff (by linarith)

/-- Endpoint `j = 1` (`d = 0`): EVERY valid model is in the straddling chamber! -/
theorem endpoint_d0_straddling {n : ℕ} {lam : ℝ} (hlam : 0 < lam) {U : Utility}
    (hU : ValidUtility lam U) (M : ChainModel n) :
    Straddling M 0 (Nat.zero_le n) U := by
  have ht := hU.threshold_bounds hlam
  unfold Straddling shiftedAlpha shiftedBeta
  rw [transA_zero, transB_zero]
  nlinarith [ht.2.2.1, ht.2.2.2]

/-- Core Theorem 1A (Straddling Chamber Complete Invariant):
For any valid `M` in `Straddling` and any valid `M'`, the following are equivalent:
(i) `M, M'` share an optimal-policy family over ALL mixtures `σ ∈ Σ_W`;
(ii) `M, M'` share an optimal-policy family over rational mixtures of `{id, do0, do1}` alone;
(iii) `r' = r` and `∃ c > 0, (α', β') = c (α, β)`;
(iv) `r' = r`, `sgn(B') = sgn(B)` (i.e. `B * B' > 0`), and `x_*' = x_*`. -/
theorem straddling_equivalence {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hS : Straddling M d hd U) :
    (SharesOptimalPolicy M M' d U ↔
      upstreamVal M' d hd = upstreamVal M d hd ∧
      ∃ c : ℝ, 0 < c ∧ shiftedAlpha M' d hd U = c * shiftedAlpha M d hd U ∧
        shiftedBeta M' d hd U = c * shiftedBeta M d hd U) ∧
    (SharesOptimalPolicyThreeRat M M' d U ↔
      upstreamVal M' d hd = upstreamVal M d hd ∧
      ∃ c : ℝ, 0 < c ∧ shiftedAlpha M' d hd U = c * shiftedAlpha M d hd U ∧
        shiftedBeta M' d hd U = c * shiftedBeta M d hd U) ∧
    ((∃ c : ℝ, 0 < c ∧ shiftedAlpha M' d hd U = c * shiftedAlpha M d hd U ∧
        shiftedBeta M' d hd U = c * shiftedBeta M d hd U) ↔
      0 < transB M d hd * transB M' d hd ∧
      thresholdPreimage M' d hd U = thresholdPreimage M d hd U) := by
  have hB : transB M d hd ≠ 0 := transB_ne_zero hlam hM d hd
  have hB' : transB M' d hd ≠ 0 := transB_ne_zero hlam hM' d hd
  set α := shiftedAlpha M d hd U
  set β := shiftedBeta M d hd U
  set α' := shiftedAlpha M' d hd U
  set β' := shiftedBeta M' d hd U
  set r := upstreamVal M d hd
  set r' := upstreamVal M' d hd
  have hαβ : α * β < 0 := hS
  have hαne : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; linarith
  have hβne : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; linarith
  -- Forward direction from ThreeRat to positive scaling + r' = r:
  have hThree_to_inv : SharesOptimalPolicyThreeRat M M' d U →
      r' = r ∧ ∃ c : ℝ, 0 < c ∧ α' = c * α ∧ β' = c * β := by
    intro hRat
    have hseg : ∀ (i₁ i₂ : LocalInt) (hne : i₁ ≠ i₂) (_ : i₁ ≠ .flip) (_ : i₂ ≠ .flip)
        (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
        0 ≤ ((1 - (q : ℝ)) * (downstreamTransfer M d hd (intervenedProb r i₁) - U.threshold) +
             (q : ℝ) * (downstreamTransfer M d hd (intervenedProb r i₂) - U.threshold)) *
            ((1 - (q : ℝ)) * (downstreamTransfer M' d hd (intervenedProb r' i₁) - U.threshold) +
             (q : ℝ) * (downstreamTransfer M' d hd (intervenedProb r' i₂) - U.threshold)) := by
      intro i₁ i₂ hne h1 h2 q hq0 hq1
      have h1' := (sharesOptimalPolicy_at_iff (hd := hd) hU
        (twoProfileRatMixture i₁ i₂ hne q hq0 hq1)).mp
        (hRat _ (twoProfileRatMixture_isThree hne h1 h2 q hq0 hq1))
      rwa [endpointProb_twoProfile, endpointProb_twoProfile] at h1'
    have hval0 : downstreamTransfer M d hd (intervenedProb r .do0) - U.threshold = α := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedAlpha, α]
    have hval1 : downstreamTransfer M d hd (intervenedProb r .do1) - U.threshold = β := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedBeta, β]
    have hval0' : downstreamTransfer M' d hd (intervenedProb r' .do0) - U.threshold = α' := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedAlpha, α']
    have hval1' : downstreamTransfer M' d hd (intervenedProb r' .do1) - U.threshold = β' := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedBeta, β']
    have hvalid : downstreamTransfer M d hd (intervenedProb r .id) - U.threshold =
        (1 - r) * α + r * β := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedAlpha, shiftedBeta, α, β]; ring
    have hvalid' : downstreamTransfer M' d hd (intervenedProb r' .id) - U.threshold =
        (1 - r') * α' + r' * β' := by
      simp [intervenedProb, downstreamTransfer_affine, shiftedAlpha, shiftedBeta, α', β']; ring
    -- Step 1: Segment (do0, do1) gives `α * β' = β * α'` and matching signs.
    have hscale : ∃ c : ℝ, 0 < c ∧ α' = c * α ∧ β' = c * β := by
      rcases lt_or_gt_of_ne hαne with hαn | hαp
      · have hβp : 0 < β := by nlinarith
        have hdet := rat_segment_det hβp hαn (c := β') (d := α') fun q hq0 hq1 => by
          have := hseg .do1 .do0 (by decide) (by decide) (by decide) q hq0 hq1
          rwa [hval1, hval0, hval1', hval0'] at this
        have hc_nonneg : 0 ≤ β' / β := div_nonneg hdet.1 hβp.le
        have hβ'eq : β' = (β' / β) * β := by field_simp [hβne]
        have hα'eq : α' = (β' / β) * α := by
          field_simp [hβne]; linarith [hdet.2.2]
        have hc_pos : 0 < β' / β := by
          rcases eq_or_lt_of_le hc_nonneg with hc0 | hcp
          · exfalso
            have h1 : β' = 0 := by rw [hβ'eq, ← hc0, zero_mul]
            have h2 : α' = 0 := by rw [hα'eq, ← hc0, zero_mul]
            have : transB M' d hd = β' - α' := by unfold β' α' shiftedBeta shiftedAlpha; ring
            exact hB' (by linarith)
          · exact hcp
        exact ⟨β' / β, hc_pos, hα'eq, hβ'eq⟩
      · have hβn : β < 0 := by nlinarith
        have hdet := rat_segment_det hαp hβn (c := α') (d := β') fun q hq0 hq1 => by
          have := hseg .do0 .do1 (by decide) (by decide) (by decide) q hq0 hq1
          rwa [hval0, hval1, hval0', hval1'] at this
        have hc_nonneg : 0 ≤ α' / α := div_nonneg hdet.1 hαp.le
        have hα'eq : α' = (α' / α) * α := by field_simp [hαne]
        have hβ'eq : β' = (α' / α) * β := by
          field_simp [hαne]; linarith [hdet.2.2]
        have hc_pos : 0 < α' / α := by
          rcases eq_or_lt_of_le hc_nonneg with hc0 | hcp
          · exfalso
            have h1 : α' = 0 := by rw [hα'eq, ← hc0, zero_mul]
            have h2 : β' = 0 := by rw [hβ'eq, ← hc0, zero_mul]
            have : transB M' d hd = β' - α' := by unfold β' α' shiftedBeta shiftedAlpha; ring
            exact hB' (by linarith)
          · exact hcp
        exact ⟨α' / α, hc_pos, hα'eq, hβ'eq⟩
    obtain ⟨c, hcpos, hα'eq, hβ'eq⟩ := hscale
    -- Step 2: Segment involving `id` pins `(1 - r') * α' + r' * β' = c * ((1 - r) * α + r * β)`.
    set v := (1 - r) * α + r * β
    set v' := (1 - r') * α' + r' * β'
    have hv'_eq : v' = c * v := by
      rcases lt_trichotomy v 0 with hvn | hv0 | hvp
      · rcases lt_or_gt_of_ne hαne with hαn | hαp
        · have hβp : 0 < β := by nlinarith
          have hdet := rat_segment_det hβp hvn (c := β') (d := v') fun q hq0 hq1 => by
            have := hseg .do1 .id (by decide) (by decide) (by decide) q hq0 hq1
            rwa [hval1, hvalid, hval1', hvalid'] at this
          have : β * v' = β * (c * v) := by rw [hdet.2.2, hβ'eq]; ring
          exact mul_left_cancel₀ hβne this
        · have hdet := rat_segment_det hαp hvn (c := α') (d := v') fun q hq0 hq1 => by
            have := hseg .do0 .id (by decide) (by decide) (by decide) q hq0 hq1
            rwa [hval0, hvalid, hval0', hvalid'] at this
          have : α * v' = α * (c * v) := by rw [hdet.2.2, hα'eq]; ring
          exact mul_left_cancel₀ hαne this
      · rw [hv0, mul_zero]
        have h0_do0 := rat_zero_endpoint (b := α) (c := v') (d := α') fun q hq0 hq1 => by
          have := hseg .id .do0 (by decide) (by decide) (by decide) q hq0 hq1
          rw [hvalid, hval0, hvalid', hval0', hv0] at this
          simpa using this
        have h0_do1 := rat_zero_endpoint (b := β) (c := v') (d := β') fun q hq0 hq1 => by
          have := hseg .id .do1 (by decide) (by decide) (by decide) q hq0 hq1
          rw [hvalid, hval1, hvalid', hval1', hv0] at this
          simpa using this
        rcases lt_or_gt_of_ne hαne with hαn | hαp
        · have hβp : 0 < β := by nlinarith
          exact le_antisymm (h0_do0.2 hαn) (h0_do1.1 hβp)
        · have hβn : β < 0 := by nlinarith
          exact le_antisymm (h0_do1.2 hβn) (h0_do0.1 hαp)
      · rcases lt_or_gt_of_ne hαne with hαn | hαp
        · have hdet := rat_segment_det hvp hαn (c := v') (d := α') fun q hq0 hq1 => by
            have := hseg .id .do0 (by decide) (by decide) (by decide) q hq0 hq1
            rwa [hvalid, hval0, hvalid', hval0'] at this
          have : α * v' = α * (c * v) := by rw [← hdet.2.2, hα'eq]; ring
          exact mul_left_cancel₀ hαne this
        · have hβn : β < 0 := by nlinarith
          have hdet := rat_segment_det hvp hβn (c := v') (d := β') fun q hq0 hq1 => by
            have := hseg .id .do1 (by decide) (by decide) (by decide) q hq0 hq1
            rwa [hvalid, hval1, hvalid', hval1'] at this
          have : β * v' = β * (c * v) := by rw [← hdet.2.2, hβ'eq]; ring
          exact mul_left_cancel₀ hβne this
    have hr' : r' = r := by
      have hsub : c * ((r' - r) * (β - α)) = 0 := by
        have h1 : v' = c * ((1 - r') * α + r' * β) := by unfold v'; rw [hα'eq, hβ'eq]; ring
        have h2 : c * ((1 - r') * α + r' * β) = c * ((1 - r) * α + r * β) := by
          rw [← h1, hv'_eq]
        linarith
      have hba : β - α ≠ 0 := by
        have : β - α = transB M d hd := by unfold β α shiftedBeta shiftedAlpha; ring
        rw [this]; exact hB
      have hzero := (mul_eq_zero.mp hsub).resolve_left hcpos.ne'
      have hr0 := (mul_eq_zero.mp hzero).resolve_right hba
      linarith
    exact ⟨hr', c, hcpos, hα'eq, hβ'eq⟩
  -- Converse from positive scaling + r' = r to ALL mixtures `σ ∈ Σ_W`:
  have hinv_to_all : (r' = r ∧ ∃ c : ℝ, 0 < c ∧ α' = c * α ∧ β' = c * β) →
      SharesOptimalPolicy M M' d U := by
    rintro ⟨hr', c, hcpos, hα'eq, hβ'eq⟩ σ
    rw [sharesOptimalPolicy_at_iff (hd := hd) hU σ]
    rw [shifted_endpointProb M d hd U σ, shifted_endpointProb M' d hd U σ]
    have hscale_all : (σ.w .id * ((1 - r') * α' + r' * β') + σ.w .do0 * α' + σ.w .do1 * β' +
        σ.w .flip * (r' * α' + (1 - r') * β')) =
        c * (σ.w .id * ((1 - r) * α + r * β) + σ.w .do0 * α + σ.w .do1 * β +
        σ.w .flip * (r * α + (1 - r) * β)) := by
      rw [hr', hα'eq, hβ'eq]; ring
    change 0 ≤ (σ.w .id * ((1 - r) * α + r * β) + σ.w .do0 * α + σ.w .do1 * β +
        σ.w .flip * (r * α + (1 - r) * β)) *
        (σ.w .id * ((1 - r') * α' + r' * β') + σ.w .do0 * α' + σ.w .do1 * β' +
        σ.w .flip * (r' * α' + (1 - r') * β'))
    rw [hscale_all]
    have : ∀ x : ℝ, 0 ≤ x * (c * x) := fun x => by
      have : x * (c * x) = c * x ^ 2 := by ring
      rw [this]; exact mul_nonneg hcpos.le (sq_nonneg x)
    exact this _
  -- Equivalence of projective ray with `(sgn(B') = sgn(B), x_*' = x_*)`:
  have hray_iff : (∃ c : ℝ, 0 < c ∧ α' = c * α ∧ β' = c * β) ↔
      0 < transB M d hd * transB M' d hd ∧
      thresholdPreimage M' d hd U = thresholdPreimage M d hd U := by
    have hB_eq : transB M d hd = β - α := by unfold β α shiftedBeta shiftedAlpha; ring
    have hB'_eq : transB M' d hd = β' - α' := by unfold β' α' shiftedBeta shiftedAlpha; ring
    constructor
    · rintro ⟨c, hcpos, hα'eq, hβ'eq⟩
      have hB'c : transB M' d hd = c * transB M d hd := by rw [hB'_eq, hB_eq, hα'eq, hβ'eq]; ring
      constructor
      · rw [hB'c]
        have : transB M d hd * (c * transB M d hd) = c * (transB M d hd) ^ 2 := by ring
        rw [this]; exact mul_pos hcpos (sq_pos_of_ne_zero hB)
      · unfold thresholdPreimage
        have hnum' : U.threshold - transA M' d hd = -α' := by unfold α' shiftedAlpha; ring
        have hnum : U.threshold - transA M d hd = -α := by unfold α shiftedAlpha; ring
        rw [hnum', hnum, hα'eq, hB'c]
        field_simp [hB, hcpos.ne']
    · rintro ⟨hBB', hx⟩
      refine ⟨transB M' d hd / transB M d hd, ?_, ?_, ?_⟩
      · have hdiv : transB M' d hd / transB M d hd =
            (transB M d hd * transB M' d hd) / (transB M d hd) ^ 2 := by
          field_simp [hB]
        rw [hdiv]; exact div_pos hBB' (sq_pos_of_ne_zero hB)
      · unfold thresholdPreimage at hx
        have hnum' : U.threshold - transA M' d hd = -α' := by unfold α' shiftedAlpha; ring
        have hnum : U.threshold - transA M d hd = -α := by unfold α shiftedAlpha; ring
        rw [hnum', hnum] at hx
        have h1 : (-α') * transB M d hd = (-α) * transB M' d hd := by
          rwa [div_eq_div_iff hB' hB] at hx
        field_simp [hB]; linarith
      · unfold thresholdPreimage at hx
        have hnum' : U.threshold - transA M' d hd = -α' := by unfold α' shiftedAlpha; ring
        have hnum : U.threshold - transA M d hd = -α := by unfold α shiftedAlpha; ring
        rw [hnum', hnum] at hx
        have h1 : (-α') * transB M d hd = (-α) * transB M' d hd := by
          rwa [div_eq_div_iff hB' hB] at hx
        field_simp [hB]
        have h2 : β' * transB M d hd - β * transB M' d hd =
            (α' + transB M' d hd) * transB M d hd - (α + transB M d hd) * transB M' d hd := by
          rw [hB_eq, hB'_eq]; ring
        linarith
  exact ⟨⟨fun h => hThree_to_inv (sharesOptimalPolicy_implies_threeRat h), hinv_to_all⟩,
    ⟨hThree_to_inv, fun h => sharesOptimalPolicy_implies_threeRat (hinv_to_all h)⟩,
    hray_iff⟩

/-- Core Theorem 1B (Upper Same-Side Chamber Exact Equivalence, including boundaries):
For any valid `M ∈ UpperClosed` and any valid `M'`, sharing an optimal policy over `Σ_W`
(or even rational mixtures of `{do0, do1}`) is equivalent to `M' ∈ UpperClosed`. -/
theorem upperClosed_equivalence {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hUp : UpperClosed M d hd U) :
    (SharesOptimalPolicy M M' d U ↔ UpperClosed M' d hd U) ∧
    (SharesOptimalPolicyThreeRat M M' d U ↔ UpperClosed M' d hd U) := by
  have hB : transB M d hd ≠ 0 := transB_ne_zero hlam hM d hd
  have hrm := upstreamVal_bounds hlam.le hM d hd
  have hrm' := upstreamVal_bounds hlam.le hM' d hd
  have hUp_to_all : UpperClosed M' d hd U → SharesOptimalPolicy M M' d U := by
    intro hUp' σ
    rw [sharesOptimalPolicy_at_iff (hd := hd) hU σ]
    rw [shifted_endpointProb M d hd U σ, shifted_endpointProb M' d hd U σ]
    have hnonneg : ∀ (a b r : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ r → r ≤ 1 →
        0 ≤ σ.w .id * ((1 - r) * a + r * b) + σ.w .do0 * a + σ.w .do1 * b +
          σ.w .flip * (r * a + (1 - r) * b) := by
      intro a b r ha hb hr0 hr1
      have h1 : 0 ≤ (1 - r) * a + r * b := by nlinarith
      have h2 : 0 ≤ r * a + (1 - r) * b := by nlinarith
      have hw := σ.nonneg
      nlinarith [hw .id, hw .do0, hw .do1, hw .flip]
    exact mul_nonneg (hnonneg _ _ _ hUp.1 hUp.2 (le_trans hlam.le hrm.1) (by linarith [hrm.2]))
      (hnonneg _ _ _ hUp'.1 hUp'.2 (le_trans hlam.le hrm'.1) (by linarith [hrm'.2]))
  have hThree_to_Up : SharesOptimalPolicyThreeRat M M' d U → UpperClosed M' d hd U := by
    intro hRat
    have hseg : ∀ (q : ℚ), 0 ≤ q → q ≤ 1 →
        0 ≤ ((1 - (q : ℝ)) * shiftedAlpha M d hd U + (q : ℝ) * shiftedBeta M d hd U) *
            ((1 - (q : ℝ)) * shiftedAlpha M' d hd U + (q : ℝ) * shiftedBeta M' d hd U) := by
      intro q hq0 hq1
      have h1 := (sharesOptimalPolicy_at_iff (hd := hd) hU
        (twoProfileRatMixture .do0 .do1 (by decide) q hq0 hq1)).mp
        (hRat _ (twoProfileRatMixture_isThree (by decide) (by decide) (by decide) q hq0 hq1))
      rw [endpointProb_twoProfile, endpointProb_twoProfile] at h1
      simpa [intervenedProb, downstreamTransfer_affine, shiftedAlpha, shiftedBeta] using h1
    have hdiff : shiftedBeta M d hd U - shiftedAlpha M d hd U ≠ 0 := by
      unfold shiftedAlpha shiftedBeta; simpa using hB
    constructor
    · rcases eq_or_lt_of_le hUp.1 with hα0 | hαp
      · have hβp : 0 < shiftedBeta M d hd U := by
          rcases eq_or_lt_of_le hUp.2 with hβ0 | hβp
          · exfalso; exact hdiff (by linarith)
          · exact hβp
        exact (rat_zero_endpoint (b := shiftedBeta M d hd U) (c := shiftedAlpha M' d hd U)
          (d := shiftedBeta M' d hd U) fun q hq0 hq1 => by
            have := hseg q hq0 hq1; rw [← hα0] at this; simpa using this).1 hβp
      · have h0 := hseg 0 le_rfl zero_le_one; simp at h0; nlinarith
    · rcases eq_or_lt_of_le hUp.2 with hβ0 | hβp
      · have hαp : 0 < shiftedAlpha M d hd U := by
          rcases eq_or_lt_of_le hUp.1 with hα0 | hαp
          · exfalso; exact hdiff (by linarith)
          · exact hαp
        exact (rat_zero_endpoint (b := shiftedAlpha M d hd U) (c := shiftedBeta M' d hd U)
          (d := shiftedAlpha M' d hd U) fun q hq0 hq1 => by
            have := hseg (1 - q) (by linarith) (by linarith)
            push_cast at this
            rw [← hβ0] at this
            have hrew : ((1 - (1 - (q : ℝ))) * shiftedAlpha M d hd U + (1 - (q : ℝ)) * 0) *
                ((1 - (1 - (q : ℝ))) * shiftedAlpha M' d hd U + (1 - (q : ℝ)) * shiftedBeta M' d hd U) =
                ((q : ℝ) * shiftedAlpha M d hd U) *
                ((1 - (q : ℝ)) * shiftedBeta M' d hd U + (q : ℝ) * shiftedAlpha M' d hd U) := by ring
            rwa [hrew] at this).1 hαp
      · have h1 := hseg 1 zero_le_one le_rfl; simp at h1; nlinarith
  exact ⟨⟨fun h => hThree_to_Up (sharesOptimalPolicy_implies_threeRat h), hUp_to_all⟩,
    ⟨hThree_to_Up, fun h => sharesOptimalPolicy_implies_threeRat (hUp_to_all h)⟩⟩

/-- Core Theorem 1C (Lower Same-Side Chamber Exact Equivalence, including boundaries):
For any valid `M ∈ LowerClosed` and any valid `M'`, sharing an optimal policy over `Σ_W`
(or even rational mixtures of `{do0, do1}`) is equivalent to `M' ∈ LowerClosed`. -/
theorem lowerClosed_equivalence {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hLo : LowerClosed M d hd U) :
    (SharesOptimalPolicy M M' d U ↔ LowerClosed M' d hd U) ∧
    (SharesOptimalPolicyThreeRat M M' d U ↔ LowerClosed M' d hd U) := by
  have hB : transB M d hd ≠ 0 := transB_ne_zero hlam hM d hd
  have hrm := upstreamVal_bounds hlam.le hM d hd
  have hrm' := upstreamVal_bounds hlam.le hM' d hd
  have hLo_to_all : LowerClosed M' d hd U → SharesOptimalPolicy M M' d U := by
    intro hLo' σ
    rw [sharesOptimalPolicy_at_iff (hd := hd) hU σ]
    rw [shifted_endpointProb M d hd U σ, shifted_endpointProb M' d hd U σ]
    have hnonpos : ∀ (a b r : ℝ), a ≤ 0 → b ≤ 0 → 0 ≤ r → r ≤ 1 →
        σ.w .id * ((1 - r) * a + r * b) + σ.w .do0 * a + σ.w .do1 * b +
          σ.w .flip * (r * a + (1 - r) * b) ≤ 0 := by
      intro a b r ha hb hr0 hr1
      have h1 : (1 - r) * a + r * b ≤ 0 := by nlinarith
      have h2 : r * a + (1 - r) * b ≤ 0 := by nlinarith
      have hw := σ.nonneg
      nlinarith [hw .id, hw .do0, hw .do1, hw .flip]
    exact mul_nonneg_of_nonpos_of_nonpos
      (hnonpos _ _ _ hLo.1 hLo.2 (le_trans hlam.le hrm.1) (by linarith [hrm.2]))
      (hnonpos _ _ _ hLo'.1 hLo'.2 (le_trans hlam.le hrm'.1) (by linarith [hrm'.2]))
  have hThree_to_Lo : SharesOptimalPolicyThreeRat M M' d U → LowerClosed M' d hd U := by
    intro hRat
    have hseg : ∀ (q : ℚ), 0 ≤ q → q ≤ 1 →
        0 ≤ ((1 - (q : ℝ)) * shiftedAlpha M d hd U + (q : ℝ) * shiftedBeta M d hd U) *
            ((1 - (q : ℝ)) * shiftedAlpha M' d hd U + (q : ℝ) * shiftedBeta M' d hd U) := by
      intro q hq0 hq1
      have h1 := (sharesOptimalPolicy_at_iff (hd := hd) hU
        (twoProfileRatMixture .do0 .do1 (by decide) q hq0 hq1)).mp
        (hRat _ (twoProfileRatMixture_isThree (by decide) (by decide) (by decide) q hq0 hq1))
      rw [endpointProb_twoProfile, endpointProb_twoProfile] at h1
      simpa [intervenedProb, downstreamTransfer_affine, shiftedAlpha, shiftedBeta] using h1
    have hdiff : shiftedBeta M d hd U - shiftedAlpha M d hd U ≠ 0 := by
      unfold shiftedAlpha shiftedBeta; simpa using hB
    constructor
    · rcases eq_or_lt_of_le hLo.1 with hα0 | hαn
      · have hβn : shiftedBeta M d hd U < 0 := by
          rcases eq_or_lt_of_le hLo.2 with hβ0 | hβn
          · exfalso; exact hdiff (by linarith)
          · exact hβn
        exact (rat_zero_endpoint (b := shiftedBeta M d hd U) (c := shiftedAlpha M' d hd U)
          (d := shiftedBeta M' d hd U) fun q hq0 hq1 => by
            have := hseg q hq0 hq1; rw [hα0] at this; simpa using this).2 hβn
      · have h0 := hseg 0 le_rfl zero_le_one; simp at h0; nlinarith
    · rcases eq_or_lt_of_le hLo.2 with hβ0 | hβn
      · have hαn : shiftedAlpha M d hd U < 0 := by
          rcases eq_or_lt_of_le hLo.1 with hα0 | hαn
          · exfalso; exact hdiff (by linarith)
          · exact hαn
        exact (rat_zero_endpoint (b := shiftedAlpha M d hd U) (c := shiftedBeta M' d hd U)
          (d := shiftedAlpha M' d hd U) fun q hq0 hq1 => by
            have := hseg (1 - q) (by linarith) (by linarith)
            push_cast at this
            rw [hβ0] at this
            have hrew : ((1 - (1 - (q : ℝ))) * shiftedAlpha M d hd U + (1 - (q : ℝ)) * 0) *
                ((1 - (1 - (q : ℝ))) * shiftedAlpha M' d hd U + (1 - (q : ℝ)) * shiftedBeta M' d hd U) =
                ((q : ℝ) * shiftedAlpha M d hd U) *
                ((1 - (q : ℝ)) * shiftedBeta M' d hd U + (q : ℝ) * shiftedAlpha M' d hd U) := by ring
            rwa [hrew] at this).2 hαn
      · have h1 := hseg 1 zero_le_one le_rfl; simp at h1; nlinarith
  exact ⟨⟨fun h => hThree_to_Lo (sharesOptimalPolicy_implies_threeRat h), hLo_to_all⟩,
    ⟨hThree_to_Lo, fun h => sharesOptimalPolicy_implies_threeRat (hLo_to_all h)⟩⟩

/-- Exact Equivalence Relation Theorem: `SharesOptimalPolicy` is reflexive, commutative,
and transitive on the ENTIRE margin class `M_chain(s, λ)` (including all chamber boundaries). -/
theorem sharesOptimalPolicy_equiv_on_valid {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U) :
    (∀ M : ChainModel n, ValidModel lam M → SharesOptimalPolicy M M d U) ∧
    (∀ M M' : ChainModel n, SharesOptimalPolicy M M' d U → SharesOptimalPolicy M' M d U) ∧
    (∀ M₁ M₂ M₃ : ChainModel n, ValidModel lam M₁ → ValidModel lam M₂ → ValidModel lam M₃ →
      SharesOptimalPolicy M₁ M₂ d U → SharesOptimalPolicy M₂ M₃ d U →
      SharesOptimalPolicy M₁ M₃ d U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ σ
    rw [sharesOptimalPolicy_at_iff (hd := hd) hU σ]
    exact mul_self_nonneg _
  · intro M M' h σ
    obtain ⟨pi, h1, h2⟩ := h σ
    exact ⟨pi, h2, h1⟩
  · intro M₁ M₂ M₃ h1 h2 h3 h12 h23
    rcases (chamber_partition hlam h1 d hd U).1 with hS | hUp | hLo
    · have ⟨hr12, c₁, hc₁, hα12, hβ12⟩ := (straddling_equivalence hlam h1 h2 d hd hU hS).1.mp h12
      have hS2 : Straddling M₂ d hd U := by
        unfold Straddling at hS ⊢; rw [hα12, hβ12]
        have : (c₁ * shiftedAlpha M₁ d hd U) * (c₁ * shiftedBeta M₁ d hd U) =
            c₁ ^ 2 * (shiftedAlpha M₁ d hd U * shiftedBeta M₁ d hd U) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hc₁) hS
      have ⟨hr23, c₂, hc₂, hα23, hβ23⟩ := (straddling_equivalence hlam h2 h3 d hd hU hS2).1.mp h23
      exact (straddling_equivalence hlam h1 h3 d hd hU hS).1.mpr
        ⟨hr23.trans hr12, c₂ * c₁, mul_pos hc₂ hc₁,
          by rw [hα23, hα12]; ring, by rw [hβ23, hβ12]; ring⟩
    · have hUp2 := (upperClosed_equivalence hlam h1 h2 d hd hU hUp).1.mp h12
      have hUp3 := (upperClosed_equivalence hlam h2 h3 d hd hU hUp2).1.mp h23
      exact (upperClosed_equivalence hlam h1 h3 d hd hU hUp).1.mpr hUp3
    · have hLo2 := (lowerClosed_equivalence hlam h1 h2 d hd hU hLo).1.mp h12
      have hLo3 := (lowerClosed_equivalence hlam h2 h3 d hd hU hLo2).1.mp h23
      exact (lowerClosed_equivalence hlam h1 h3 d hd hU hLo).1.mpr hLo3

/-- Positive Identifiability (Intervened Node Marginal `P_M(C_j = 1)`):
In the straddling chamber, `r = P_M(C_j = 1)` is `Σ_W`-identifiable (even from rational
mixtures of `{id, do0, do1}` alone). -/
theorem marginal_j_identified_in_straddling {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hS : Straddling M d hd U) (hEq : SharesOptimalPolicyThreeRat M M' d U) :
    upstreamVal M' d hd = upstreamVal M d hd :=
  ((straddling_equivalence hlam hM hM' d hd hU hS).2.1.mp hEq).1

/-- Positive Identifiability (Root Parameter `p_m = P_M(C_m = 1)` when `W = {C_m}`):
In the straddling chamber, `p_m` is `Σ_W`-identifiable. -/
theorem root_identified_in_straddling {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    {U : Utility} (hU : ValidUtility lam U)
    (hS : Straddling M n le_rfl U) (hEq : SharesOptimalPolicyThreeRat M M' n U) :
    M'.root = M.root := by
  have h := marginal_j_identified_in_straddling hlam hM hM' n le_rfl hU hS hEq
  rwa [upstreamVal_top, upstreamVal_top] at h

/-- Positive Identifiability at `j = 1` (`d = 0`): `P_M(C_1 = 1)` is identified EVERYWHERE.
In particular, for `m = 1` (`n = 0`), the unique parameter `p_1` is identified EVERYWHERE. -/
theorem endpoint_d0_marginal_identified {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 < lam) (hM : ValidModel lam M) (hM' : ValidModel lam M')
    {U : Utility} (hU : ValidUtility lam U) (hEq : SharesOptimalPolicyThreeRat M M' 0 U) :
    upstreamVal M' 0 (Nat.zero_le n) = upstreamVal M 0 (Nat.zero_le n) :=
  marginal_j_identified_in_straddling hlam hM hM' 0 (Nat.zero_le n) hU
    (endpoint_d0_straddling hlam hU M) hEq

/-! ## Section 3: Complete Non-Identifiability Constructions (General `m` and `j`) -/

/-- Updating a single edge `k` in a `ChainModel n`. -/
def ChainModel.updateEdge {n : ℕ} (M : ChainModel n) (k : Fin n) (e' : Edge) : ChainModel n where
  root := M.root
  edges := Function.update M.edges k e'

/-- Downstream transfer `T_{k₁ ← k₂}` from node `k₂` down to node `k₁` (`k₁ ≤ k₂ ≤ n`). -/
def partialTransfer {n : ℕ} (M : ChainModel n) : (k₁ k₂ : ℕ) → k₁ ≤ k₂ → k₂ ≤ n → ℝ → ℝ
  | k₁, k₂, h12, h2n, x =>
    if h : k₁ < k₂ then
      partialTransfer M k₁ (k₂ - 1) (by omega) (by omega)
        (evalEdge (M.edges ⟨k₂ - 1, by omega⟩) x)
    else
      x
termination_by k₁ k₂ _ _ _ => k₂ - k₁

lemma partialTransfer_refl {n : ℕ} (M : ChainModel n) (k : ℕ) (hk : k ≤ n) (x : ℝ) :
    partialTransfer M k k le_rfl hk x = x := by
  unfold partialTransfer; simp

lemma partialTransfer_zero_eq {n : ℕ} (M : ChainModel n) :
    ∀ (d : ℕ) (hd : d ≤ n) (x : ℝ),
      partialTransfer M 0 d (Nat.zero_le d) hd x = downstreamTransfer M d hd x
  | 0, _, x => by unfold partialTransfer downstreamTransfer; simp
  | k + 1, hk, x => by
    conv_lhs => unfold partialTransfer
    have hlt : 0 < k + 1 := Nat.zero_lt_succ k
    simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel]
    exact partialTransfer_zero_eq M k (Nat.le_of_succ_le hk) _

lemma partialTransfer_comp {n : ℕ} (M : ChainModel n) :
    ∀ (k₁ k₂ k₃ : ℕ) (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) (h3n : k₃ ≤ n) (x : ℝ),
      partialTransfer M k₁ k₂ h12 (le_trans h23 h3n) (partialTransfer M k₂ k₃ h23 h3n x) =
      partialTransfer M k₁ k₃ (le_trans h12 h23) h3n x
  | k₁, k₂, k₃, h12, h23, h3n, x => by
    by_cases h : k₂ < k₃
    · have hinner : partialTransfer M k₂ k₃ h23 h3n x =
          partialTransfer M k₂ (k₃ - 1) (by omega) (by omega)
            (evalEdge (M.edges ⟨k₃ - 1, by omega⟩) x) := by
        conv_lhs => unfold partialTransfer
        simp only [h, ↓reduceDIte]
      have houter : partialTransfer M k₁ k₃ (le_trans h12 h23) h3n x =
          partialTransfer M k₁ (k₃ - 1) (by omega) (by omega)
            (evalEdge (M.edges ⟨k₃ - 1, by omega⟩) x) := by
        conv_lhs => unfold partialTransfer
        simp only [show k₁ < k₃ by omega, ↓reduceDIte]
      rw [hinner, houter]
      exact partialTransfer_comp M k₁ k₂ (k₃ - 1) h12 (by omega) (by omega) _
    · have h23eq : k₂ = k₃ := Nat.le_antisymm h23 (Nat.not_lt.mp h)
      subst h23eq; rw [partialTransfer_refl]
termination_by _ k₂ k₃ _ _ _ _ => k₃ - k₂

lemma partialTransfer_step_top {n : ℕ} (M : ChainModel n) (k₁ k₂ : ℕ)
    (h12 : k₁ ≤ k₂) (hk2 : k₂ + 1 ≤ n) (x : ℝ) :
    partialTransfer M k₁ (k₂ + 1) (by omega) hk2 x =
      partialTransfer M k₁ k₂ h12 (Nat.le_of_succ_le hk2) (evalEdge (M.edges ⟨k₂, hk2⟩) x) := by
  conv_lhs => unfold partialTransfer
  have hlt : k₁ < k₂ + 1 := by omega
  simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel]

lemma partialTransfer_eq_of_edges_agree {n : ℕ} (M M' : ChainModel n) :
    ∀ (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n)
      (_ : ∀ j : Fin n, k₁ ≤ j.1 → j.1 < k₂ → M'.edges j = M.edges j) (x : ℝ),
      partialTransfer M' k₁ k₂ h12 h2n x = partialTransfer M k₁ k₂ h12 h2n x
  | k₁, k₂, h12, h2n, hag, x => by
    by_cases h : k₁ < k₂
    · conv_lhs => unfold partialTransfer
      conv_rhs => unfold partialTransfer
      simp only [h, ↓reduceDIte]
      have hedge : M'.edges ⟨k₂ - 1, by omega⟩ = M.edges ⟨k₂ - 1, by omega⟩ :=
        hag ⟨k₂ - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      rw [hedge]
      exact partialTransfer_eq_of_edges_agree M M' k₁ (k₂ - 1) (by omega) (by omega)
        (fun j h1 h2 => hag j h1 (by omega)) _
    · have heq : k₁ = k₂ := Nat.le_antisymm h12 (Nat.not_lt.mp h)
      subst heq; rw [partialTransfer_refl, partialTransfer_refl]
termination_by k₁ k₂ _ _ _ _ => k₂ - k₁

lemma partialTransfer_bounds {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 < lam)
    (hM : ValidModel lam M) :
    ∀ (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) {x : ℝ},
      0 < x → x < 1 → 0 < partialTransfer M k₁ k₂ h12 h2n x ∧
        partialTransfer M k₁ k₂ h12 h2n x < 1
  | k₁, k₂, h12, h2n, x, hx0, hx1 => by
    by_cases h : k₁ < k₂
    · conv_lhs => unfold partialTransfer
      conv_rhs => unfold partialTransfer
      simp only [h, ↓reduceDIte]
      have he := hM.2.2 ⟨k₂ - 1, by omega⟩
      have hy0 : 0 < evalEdge (M.edges ⟨k₂ - 1, by omega⟩) x := by
        unfold evalEdge; nlinarith [he.1, he.2.2.1]
      have hy1 : evalEdge (M.edges ⟨k₂ - 1, by omega⟩) x < 1 := by
        unfold evalEdge; nlinarith [he.2.1, he.2.2.2.1]
      exact partialTransfer_bounds hlam hM k₁ (k₂ - 1) (by omega) (by omega) hy0 hy1
    · have heq : k₁ = k₂ := Nat.le_antisymm h12 (Nat.not_lt.mp h)
      subst heq; rw [partialTransfer_refl]; exact ⟨hx0, hx1⟩
termination_by k₁ k₂ _ _ _ _ _ => k₂ - k₁

lemma transB_updateEdge {n : ℕ} (M : ChainModel n) (k : Fin n) (e' : Edge) :
    ∀ (d : ℕ) (hd : d ≤ n),
      transB (M.updateEdge k e') d hd * (M.edges k).slope =
        if k.1 < d then transB M d hd * e'.slope else transB M d hd * (M.edges k).slope
  | 0, _ => by simp [transB_zero]
  | m + 1, hm => by
    rw [transB_succ, transB_succ]
    have ih := transB_updateEdge M k e' m (Nat.le_of_succ_le hm)
    by_cases hkm : k.1 = m
    · have hkeq : k = ⟨m, hm⟩ := Fin.ext hkm
      subst hkeq
      have hnotlt : ¬ (m < m) := lt_irrefl _
      have hlt : m < m + 1 := Nat.lt_succ_self _
      simp only [hnotlt, ↓reduceIte] at ih
      simp only [hlt, ↓reduceIte, ChainModel.updateEdge, Function.update_self]
      have hBeq : transB (M.updateEdge ⟨m, hm⟩ e') m (Nat.le_of_succ_le hm) =
          transB M m (Nat.le_of_succ_le hm) := by
        unfold transB
        have h1 := partialTransfer_eq_of_edges_agree M (M.updateEdge ⟨m, hm⟩ e') 0 m
          (Nat.zero_le _) (Nat.le_of_succ_le hm) (fun j _ hj => by
            have hne : j ≠ ⟨m, hm⟩ := fun h => by rw [h] at hj; exact lt_irrefl _ hj
            simp [ChainModel.updateEdge, Function.update_of_ne hne])
        rw [← partialTransfer_zero_eq, ← partialTransfer_zero_eq,
            ← partialTransfer_zero_eq, ← partialTransfer_zero_eq, h1 1, h1 0]
      change transB (M.updateEdge ⟨m, hm⟩ e') m (Nat.le_of_succ_le hm) * e'.slope * (M.edges ⟨m, hm⟩).slope = _
      rw [hBeq]; ring
    · have hne : (⟨m, hm⟩ : Fin n) ≠ k := fun h => hkm (congrArg Fin.val h).symm
      have hedge : (M.updateEdge k e').edges ⟨m, hm⟩ = M.edges ⟨m, hm⟩ := by
        simp [ChainModel.updateEdge, Function.update_of_ne hne]
      rw [hedge]
      have hiff : (k.1 < m + 1) ↔ (k.1 < m) := by omega
      by_cases hlt : k.1 < m
      · simp only [hlt, ↓reduceIte] at ih
        simp only [hiff.mpr hlt, ↓reduceIte]
        calc transB (M.updateEdge k e') m (Nat.le_of_succ_le hm) * (M.edges ⟨m, hm⟩).slope * (M.edges k).slope
            = (transB (M.updateEdge k e') m (Nat.le_of_succ_le hm) * (M.edges k).slope) * (M.edges ⟨m, hm⟩).slope := by ring
          _ = (transB M m (Nat.le_of_succ_le hm) * e'.slope) * (M.edges ⟨m, hm⟩).slope := by rw [ih]
          _ = transB M m (Nat.le_of_succ_le hm) * (M.edges ⟨m, hm⟩).slope * e'.slope := by ring
      · simp only [hlt, ↓reduceIte] at ih
        simp only [hiff.not.mpr hlt, ↓reduceIte]
        calc transB (M.updateEdge k e') m (Nat.le_of_succ_le hm) * (M.edges ⟨m, hm⟩).slope * (M.edges k).slope
            = (transB (M.updateEdge k e') m (Nat.le_of_succ_le hm) * (M.edges k).slope) * (M.edges ⟨m, hm⟩).slope := by ring
          _ = (transB M m (Nat.le_of_succ_le hm) * (M.edges k).slope) * (M.edges ⟨m, hm⟩).slope := by rw [ih]
          _ = transB M m (Nat.le_of_succ_le hm) * (M.edges ⟨m, hm⟩).slope * (M.edges k).slope := by ring

lemma upstreamVal_eq_of_upper_agree {n : ℕ} (M M' : ChainModel n)
    (hroot : M'.root = M.root) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ j : Fin n, k ≤ j.1 → M'.edges j = M.edges j) →
      upstreamVal M' k hk = upstreamVal M k hk
  | k, hk, hag => by
    by_cases h : k < n
    · rw [upstreamVal_step M' k h, upstreamVal_step M k h, hag ⟨k, h⟩ le_rfl]
      rw [upstreamVal_eq_of_upper_agree M M' hroot (k + 1) h (fun j hj => hag j (by omega))]
    · have hkn : k = n := Nat.le_antisymm hk (Nat.not_lt.mp h)
      subst hkn; rw [upstreamVal_top, upstreamVal_top, hroot]
termination_by k _ _ => n - k

/-- Core Theorem 2A (Straddling Chamber Downstream Pivot Non-Identifiability):
For EVERY `n`, EVERY `1 ≤ d ≤ n` (`j ≥ 2`), EVERY `λ ∈ (0, 1/3)`, EVERY interior model `M`
in `Straddling`, and EVERY downstream edge `k < d`, an explicit pivot deformation at edge `k`
produces an interior model `M'` sharing optimal policies over ALL `σ ∈ Σ_W` such that:
- `a'_k ≠ a_k` and `b'_k ≠ b_k` (neither coordinate of edge `k` is identified),
- `A' ≠ A` and `B' ≠ B` (the composite transfer map is NOT identified),
- if `P_M(C_1 = 1) ≠ t`, then `P_{M'}(C_1 = 1) ≠ P_M(C_1 = 1)` (the endpoint marginal is NOT identified). -/
theorem straddling_downstream_pivot_not_identified {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam : 0 < lam) (hM : InteriorModel lam M) (d : ℕ) (hd : d ≤ n)
    {U : Utility} (hU : ValidUtility lam U) (hS : Straddling M d hd U)
    (k : Fin n) (hkd : k.1 < d) :
    ∃ M' : ChainModel n, InteriorModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      (M'.edges k).a ≠ (M.edges k).a ∧ (M'.edges k).b ≠ (M.edges k).b ∧
      transA M' d hd ≠ transA M d hd ∧ transB M' d hd ≠ transB M d hd ∧
      (upstreamVal M 0 (Nat.zero_le n) ≠ U.threshold →
        upstreamVal M' 0 (Nat.zero_le n) ≠ upstreamVal M 0 (Nat.zero_le n)) := by
  have hMv := hM.valid
  have hB : transB M d hd ≠ 0 := transB_ne_zero hlam hMv d hd
  set xstar := thresholdPreimage M d hd U
  have hxstar_bounds : 0 < xstar ∧ xstar < 1 := by
    unfold xstar thresholdPreimage
    have hαβ : (transA M d hd - U.threshold) * (transA M d hd + transB M d hd - U.threshold) < 0 := hS
    rcases lt_or_gt_of_ne hB with hBn | hBp
    · have h1 : transA M d hd + transB M d hd - U.threshold < 0 ∧ 0 < transA M d hd - U.threshold := by
        constructor <;> nlinarith
      constructor
      · exact div_pos_of_neg_of_neg (by linarith [h1.2]) hBn
      · rw [div_lt_one_of_neg hBn]; linarith [h1.1]
    · have h1 : transA M d hd - U.threshold < 0 ∧ 0 < transA M d hd + transB M d hd - U.threshold := by
        constructor <;> nlinarith
      constructor
      · exact div_pos (by linarith [h1.1]) hBp
      · rw [div_lt_one hBp]; linarith [h1.2]
  set xk1 := partialTransfer M (k.1 + 1) d (by omega) hd xstar
  have hxk1 : 0 < xk1 ∧ xk1 < 1 :=
    partialTransfer_bounds hlam hMv (k.1 + 1) d (by omega) hd hxstar_bounds.1 hxstar_bounds.2
  have hek := hM.2.2 k
  set e := M.edges k
  have hsl_gt : lam < |e.b - e.a| := hek.2.2.2.2
  have hmargin : 0 < min (min (e.a - lam) (1 - lam - e.a))
      (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)) := by
    apply lt_min (lt_min (by linarith [hek.1]) (by linarith [hek.2.1]))
      (lt_min (lt_min (by linarith [hek.2.2.1]) (by linarith [hek.2.2.2.1])) (by linarith))
  set eps := (min (min (e.a - lam) (1 - lam - e.a))
      (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam))) / 2
  have heps_pos : 0 < eps := by unfold eps; linarith
  have heps_lt_a1 : eps < e.a - lam := by
    have : eps * 2 ≤ e.a - lam := by
      unfold eps; linarith [min_le_left (min (e.a - lam) (1 - lam - e.a))
        (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)),
        min_le_left (e.a - lam) (1 - lam - e.a)]
    linarith
  have heps_lt_a2 : eps < 1 - lam - e.a := by
    have : eps * 2 ≤ 1 - lam - e.a := by
      unfold eps; linarith [min_le_left (min (e.a - lam) (1 - lam - e.a))
        (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)),
        min_le_right (e.a - lam) (1 - lam - e.a)]
    linarith
  have heps_lt_b1 : eps < e.b - lam := by
    have : eps * 2 ≤ e.b - lam := by
      unfold eps; linarith [min_le_right (min (e.a - lam) (1 - lam - e.a))
        (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)),
        min_le_left (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam),
        min_le_left (e.b - lam) (1 - lam - e.b)]
    linarith
  have heps_lt_b2 : eps < 1 - lam - e.b := by
    have : eps * 2 ≤ 1 - lam - e.b := by
      unfold eps; linarith [min_le_right (min (e.a - lam) (1 - lam - e.a))
        (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)),
        min_le_left (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam),
        min_le_right (e.b - lam) (1 - lam - e.b)]
    linarith
  have heps_lt_sl : eps < |e.b - e.a| - lam := by
    have : eps * 2 ≤ |e.b - e.a| - lam := by
      unfold eps; linarith [min_le_right (min (e.a - lam) (1 - lam - e.a))
        (min (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)),
        min_le_right (min (e.b - lam) (1 - lam - e.b)) (|e.b - e.a| - lam)]
    linarith
  -- Pivot edge `k` around `xk1`:
  let e' : Edge := ⟨e.a + eps * xk1, e.b - eps * (1 - xk1)⟩
  let M' : ChainModel n := M.updateEdge k e'
  have he'_slope : e'.slope = e.slope - eps := by unfold e' Edge.slope; ring
  have he'_same_sign : 0 < e.slope * e'.slope ∧ lam < |e'.b - e'.a| := by
    have hdiff : e'.b - e'.a = (e.b - e.a) - eps := by unfold e'; ring
    rcases lt_or_gt_of_ne (show e.b - e.a ≠ 0 by
        intro h0; rw [h0, abs_zero] at hsl_gt; linarith) with hneg | hpos
    · have habs : |e.b - e.a| = -(e.b - e.a) := abs_of_neg hneg
      have hneg' : e'.b - e'.a < -lam := by linarith
      constructor
      · unfold Edge.slope; nlinarith
      · rw [abs_of_neg (by linarith)]; linarith
    · have habs : |e.b - e.a| = e.b - e.a := abs_of_pos hpos
      have hpos' : lam < e'.b - e'.a := by linarith
      constructor
      · unfold Edge.slope; nlinarith
      · rw [abs_of_pos (by linarith)]; linarith
  have hM'_int : InteriorModel lam M' := by
    refine ⟨hM.1, hM.2.1, fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk
      simp only [M', ChainModel.updateEdge, Function.update_self]
      refine ⟨?_, ?_, ?_, ?_, he'_same_sign.2⟩
      · unfold e'; nlinarith [hxk1.1, hxk1.2]
      · unfold e'; nlinarith [hxk1.1, hxk1.2]
      · unfold e'; nlinarith [hxk1.1, hxk1.2]
      · unfold e'; nlinarith [hxk1.1, hxk1.2]
    · simp only [M', ChainModel.updateEdge, Function.update_of_ne hjk]
      exact hM.2.2 j
  have hM'_val := hM'_int.valid
  -- Show `upstreamVal M' d hd = upstreamVal M d hd` (since `k < d`):
  have hr_eq : upstreamVal M' d hd = upstreamVal M d hd :=
    upstreamVal_eq_of_upper_agree M M' rfl d hd fun j hj => by
      have hne : j ≠ k := fun h => by rw [h] at hj; omega
      simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
  -- Show `downstreamTransfer M' d hd xstar = U.threshold`:
  have hT'_xstar : downstreamTransfer M' d hd xstar = U.threshold := by
    rw [← partialTransfer_zero_eq]
    rw [← partialTransfer_comp M' 0 (k.1 + 1) d (Nat.zero_le _) (by omega) hd xstar]
    have htop_eq : partialTransfer M' (k.1 + 1) d (by omega) hd xstar = xk1 :=
      partialTransfer_eq_of_edges_agree M M' (k.1 + 1) d (by omega) hd (fun j hj _ => by
        have hne : j ≠ k := fun h => by rw [h] at hj; omega
        simp [M', ChainModel.updateEdge, Function.update_of_ne hne]) xstar
    rw [htop_eq, partialTransfer_step_top M' 0 k.1 (Nat.zero_le _) (by omega) xk1]
    have hpivot : evalEdge (M'.edges ⟨k.1, by omega⟩) xk1 = evalEdge e xk1 := by
      have hkfin : (⟨k.1, by omega⟩ : Fin n) = k := Fin.ext rfl
      rw [hkfin]
      simp only [M', ChainModel.updateEdge, Function.update_self]
      unfold evalEdge e'; ring
    rw [hpivot]
    have hbot_eq := partialTransfer_eq_of_edges_agree M M' 0 k.1 (Nat.zero_le _) (by omega)
      (fun j _ hj => by
        have hne : j ≠ k := fun h => by rw [h] at hj; exact lt_irrefl _ hj
        simp [M', ChainModel.updateEdge, Function.update_of_ne hne]) (evalEdge e xk1)
    rw [hbot_eq, ← partialTransfer_step_top M 0 k.1 (Nat.zero_le _) (by omega) xk1]
    unfold xk1
    rw [partialTransfer_comp M 0 (k.1 + 1) d (Nat.zero_le _) (by omega) hd xstar,
        partialTransfer_zero_eq, downstreamTransfer_affine]
    unfold xstar thresholdPreimage
    field_simp [hB]; ring
  -- Show `B' * B > 0` and `B' ≠ B`:
  have hB_rel : transB M' d hd * e.slope = transB M d hd * e'.slope := by
    have := transB_updateEdge M k e' d hd
    simpa [M', hkd] using this
  have he_sl_ne : e.slope ≠ 0 := by
    intro h0; unfold Edge.slope at h0; rw [h0, abs_zero] at hsl_gt; linarith
  have hBB'_pos : 0 < transB M d hd * transB M' d hd := by
    have hmul : (transB M d hd * transB M' d hd) * e.slope ^ 2 =
        (transB M d hd) ^ 2 * (e.slope * e'.slope) := by
      calc (transB M d hd * transB M' d hd) * e.slope ^ 2
          = transB M d hd * (transB M' d hd * e.slope) * e.slope := by ring
        _ = transB M d hd * (transB M d hd * e'.slope) * e.slope := by rw [hB_rel]
        _ = (transB M d hd) ^ 2 * (e.slope * e'.slope) := by ring
    have hrhs : 0 < (transB M d hd) ^ 2 * (e.slope * e'.slope) :=
      mul_pos (sq_pos_of_ne_zero hB) he'_same_sign.1
    have hsq : 0 < e.slope ^ 2 := sq_pos_of_ne_zero he_sl_ne
    nlinarith
  have hB'_ne : transB M' d hd ≠ transB M d hd := by
    intro hEq
    rw [hEq, he'_slope] at hB_rel
    have : transB M d hd * eps = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hB h1
    · linarith
  have hxstar'_eq : thresholdPreimage M' d hd U = xstar := by
    have hB' : transB M' d hd ≠ 0 := transB_ne_zero hlam hM'_val d hd
    rw [downstreamTransfer_affine] at hT'_xstar
    unfold thresholdPreimage
    rw [div_eq_iff hB']; linarith
  have hShares : SharesOptimalPolicy M M' d U := by
    have hst := straddling_equivalence hlam hMv hM'_val d hd hU hS
    exact hst.1.mpr ⟨hr_eq, hst.2.2.mpr ⟨hBB'_pos, hxstar'_eq⟩⟩
  have hA'_ne : transA M' d hd ≠ transA M d hd := by
    intro hAeq
    have h1 : transA M' d hd + transB M' d hd * xstar = U.threshold := by
      rwa [downstreamTransfer_affine] at hT'_xstar
    have h2 : transA M d hd + transB M d hd * xstar = U.threshold := by
      unfold xstar thresholdPreimage; field_simp [hB]; ring
    have : (transB M' d hd - transB M d hd) * xstar = 0 := by linarith
    rcases mul_eq_zero.mp this with h1' | h2'
    · exact hB'_ne (sub_eq_zero.mp h1')
    · linarith [hxstar_bounds.1]
  refine ⟨M', hM'_int, hShares, ?_, ?_, hA'_ne, hB'_ne, ?_⟩
  · simp only [M', ChainModel.updateEdge, Function.update_self, e']
    intro h; nlinarith [hxk1.1, heps_pos]
  · simp only [M', ChainModel.updateEdge, Function.update_self, e']
    intro h; nlinarith [hxk1.2, heps_pos]
  · intro hm_ne
    rw [← downstreamTransfer_upstreamVal M d hd, ← downstreamTransfer_upstreamVal M' d hd, hr_eq]
    rw [downstreamTransfer_affine M d hd, downstreamTransfer_affine M' d hd]
    have h1 : transA M' d hd + transB M' d hd * xstar = U.threshold := by
      rwa [downstreamTransfer_affine] at hT'_xstar
    have h2 : transA M d hd + transB M d hd * xstar = U.threshold := by
      unfold xstar thresholdPreimage; field_simp [hB]; ring
    have hdiff : (transA M' d hd + transB M' d hd * upstreamVal M d hd) -
        (transA M d hd + transB M d hd * upstreamVal M d hd) =
        (transB M' d hd - transB M d hd) * (upstreamVal M d hd - xstar) := by linarith
    intro hEq
    have hzero : (transB M' d hd - transB M d hd) * (upstreamVal M d hd - xstar) = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with h1' | h2'
    · exact hB'_ne (sub_eq_zero.mp h1')
    · apply hm_ne
      rw [← downstreamTransfer_upstreamVal M d hd, downstreamTransfer_affine]
      have : upstreamVal M d hd = xstar := by linarith
      rw [this]; exact h2

/-- Lipschitz bound: changing `root` by `eps` moves `upstreamVal` by at most `|eps|`. -/
lemma upstreamVal_lipschitz_root {n : ℕ} {lam : ℝ} {M M' : ChainModel n}
    (hlam : 0 ≤ lam) (hM : ValidModel lam M) (hedges : M'.edges = M.edges) :
    ∀ (k : ℕ) (hk : k ≤ n), |upstreamVal M' k hk - upstreamVal M k hk| ≤ |M'.root - M.root|
  | k, hk => by
    by_cases h : k < n
    · rw [upstreamVal_step M' k h, upstreamVal_step M k h, hedges]
      have ih := upstreamVal_lipschitz_root hlam hM hedges (k + 1) h
      have he := hM.2.2 ⟨k, h⟩
      have hdiff : evalEdge (M.edges ⟨k, h⟩) (upstreamVal M' (k + 1) h) -
          evalEdge (M.edges ⟨k, h⟩) (upstreamVal M (k + 1) h) =
          (M.edges ⟨k, h⟩).slope * (upstreamVal M' (k + 1) h - upstreamVal M (k + 1) h) := by
        unfold evalEdge Edge.slope; ring
      rw [hdiff, abs_mul]
      have hsl_le : |(M.edges ⟨k, h⟩).slope| ≤ 1 := by
        unfold Edge.slope; rw [abs_le]; constructor <;> linarith [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
      calc |(M.edges ⟨k, h⟩).slope| * |upstreamVal M' (k + 1) h - upstreamVal M (k + 1) h|
          ≤ 1 * |M'.root - M.root| :=
            mul_le_mul hsl_le ih (abs_nonneg _) zero_le_one
        _ = |M'.root - M.root| := one_mul _
    · have hkn : k = n := Nat.le_antisymm hk (Nat.not_lt.mp h)
      subst hkn; rw [upstreamVal_top, upstreamVal_top]
termination_by k _ => n - k

/-- Lipschitz bound: shifting one edge `e_m` by `(eps, eps)` moves `upstreamVal` by at most `|eps|`. -/
lemma upstreamVal_lipschitz_shift {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam : 0 ≤ lam) (hM : ValidModel lam M) (m : Fin n) (eps : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      |upstreamVal (M.updateEdge m ⟨(M.edges m).a + eps, (M.edges m).b + eps⟩) k hk -
        upstreamVal M k hk| ≤ |eps|
  | k, hk => by
    set M' := M.updateEdge m ⟨(M.edges m).a + eps, (M.edges m).b + eps⟩
    by_cases h : k < n
    · rw [upstreamVal_step M' k h, upstreamVal_step M k h]
      have ih := upstreamVal_lipschitz_shift hlam hM m eps (k + 1) h
      by_cases hkm : (⟨k, h⟩ : Fin n) = m
      · have htop : upstreamVal M' (k + 1) h = upstreamVal M (k + 1) h :=
          upstreamVal_eq_of_upper_agree M M' rfl (k + 1) h fun j hj => by
            have hne : j ≠ m := fun hjm => by rw [hjm, ← hkm] at hj; dsimp only at hj; omega
            simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
        rw [hkm, htop]
        simp only [M', ChainModel.updateEdge, Function.update_self]
        have hdiff : evalEdge ⟨(M.edges m).a + eps, (M.edges m).b + eps⟩ (upstreamVal M (k + 1) h) -
            evalEdge (M.edges m) (upstreamVal M (k + 1) h) = eps := by
          unfold evalEdge; ring
        rw [hdiff]
      · simp only [M', ChainModel.updateEdge, Function.update_of_ne hkm]
        have he := hM.2.2 ⟨k, h⟩
        change |evalEdge (M.edges ⟨k, h⟩) (upstreamVal M' (k + 1) h) -
            evalEdge (M.edges ⟨k, h⟩) (upstreamVal M (k + 1) h)| ≤ |eps|
        have hdiff : evalEdge (M.edges ⟨k, h⟩) (upstreamVal M' (k + 1) h) -
            evalEdge (M.edges ⟨k, h⟩) (upstreamVal M (k + 1) h) =
            (M.edges ⟨k, h⟩).slope * (upstreamVal M' (k + 1) h - upstreamVal M (k + 1) h) := by
          unfold evalEdge Edge.slope; ring
        rw [hdiff, abs_mul]
        have hsl_le : |(M.edges ⟨k, h⟩).slope| ≤ 1 := by
          unfold Edge.slope; rw [abs_le]; constructor <;> linarith [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
        calc |(M.edges ⟨k, h⟩).slope| * |upstreamVal M' (k + 1) h - upstreamVal M (k + 1) h|
            ≤ 1 * |eps| := mul_le_mul hsl_le ih (abs_nonneg _) zero_le_one
          _ = |eps| := one_mul _
    · have hkn : k = n := Nat.le_antisymm hk (Nat.not_lt.mp h)
      subst hkn; rw [upstreamVal_top, upstreamVal_top]
      have : M'.root = M.root := rfl
      rw [this, sub_self, abs_zero]; exact abs_nonneg eps
termination_by k _ => n - k

/-- Core Theorem 2B (Straddling Chamber Upstream Non-Identifiability when `d < n`, i.e., `j < m`):
For EVERY interior model `M` (in ANY chamber!), when `d < n`:
1. The root `p_m` is NOT identified (`∃ M'` sharing all optimal policies with `M'.root ≠ M.root`).
2. Every upstream edge `k` (`d ≤ k < n`) has BOTH `a_k` and `b_k` NOT identified.
In fact, `M'` preserves `upstreamVal M' d hd = upstreamVal M d hd` AND all downstream edges
(hence `transA`, `transB`, and `P_M(C_1 = 1; σ)` for EVERY `σ ∈ Σ_W` are identically preserved!). -/
theorem upstream_not_identified_when_d_lt_n {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam : 0 < lam) (hM : InteriorModel lam M) (d : ℕ) (hdn : d < n)
    {U : Utility} (hU : ValidUtility lam U) :
    (∃ M' : ChainModel n, InteriorModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      M'.root ≠ M.root) ∧
    (∀ k : Fin n, d ≤ k.1 → ∃ M' : ChainModel n, InteriorModel lam M' ∧
      SharesOptimalPolicy M M' d U ∧
      (M'.edges k).a ≠ (M.edges k).a ∧ (M'.edges k).b ≠ (M.edges k).b) := by
  have hMv := hM.valid
  have hsame_beh : ∀ M' : ChainModel n,
      (∀ j : Fin n, j.1 < d → M'.edges j = M.edges j) →
      upstreamVal M' d hdn.le = upstreamVal M d hdn.le →
      SharesOptimalPolicy M M' d U := by
    intro M' hdown hr σ
    rw [sharesOptimalPolicy_at_iff (hd := hdn.le) hU σ]
    have hT : ∀ x, downstreamTransfer M' d hdn.le x = downstreamTransfer M d hdn.le x := fun x => by
      rw [← partialTransfer_zero_eq, ← partialTransfer_zero_eq]
      exact partialTransfer_eq_of_edges_agree M M' 0 d (Nat.zero_le d) hdn.le
        (fun j _ hj => hdown j hj) x
    have hep : endpointProb M' d hdn.le σ = endpointProb M d hdn.le σ := by
      unfold endpointProb
      refine Finset.sum_congr rfl fun i _ => by rw [hr, hT]
    rw [hep]; exact mul_self_nonneg _
  set ed := M.edges ⟨d, hdn⟩
  have hed := hM.2.2 ⟨d, hdn⟩
  have hmargin_d : 0 < min (min (ed.a - lam) (1 - lam - ed.a))
      (min (min (ed.b - lam) (1 - lam - ed.b)) (|ed.b - ed.a| - lam)) :=
    lt_min (lt_min (by linarith [hed.1]) (by linarith [hed.2.1]))
      (lt_min (lt_min (by linarith [hed.2.2.1]) (by linarith [hed.2.2.2.1])) (by linarith [hed.2.2.2.2]))
  have hmd_pos : 0 < min (min (ed.a - lam) (1 - lam - ed.a)) (min (ed.b - lam) (1 - lam - ed.b)) :=
    lt_min (lt_min (by linarith [hed.1]) (by linarith [hed.2.1]))
      (lt_min (by linarith [hed.2.2.1]) (by linarith [hed.2.2.2.1]))
  set md := min (min (ed.a - lam) (1 - lam - ed.a)) (min (ed.b - lam) (1 - lam - ed.b))
  have hsl_d_le : |ed.slope| ≤ 1 := by
    unfold Edge.slope; rw [abs_le]; constructor <;> linarith [hed.1, hed.2.1, hed.2.2.1, hed.2.2.2.1]
  constructor
  · -- 1. Vary `M.root` by `eps`, compensate at edge `d` by shifting both `(a_d, b_d)` by `-delta * ed.slope`.
    have hrm : 0 < min (M.root - lam) (1 - lam - M.root) :=
      lt_min (by linarith [hM.1]) (by linarith [hM.2.1])
    set eps := min (min (M.root - lam) (1 - lam - M.root)) md / 2
    have heps_pos : 0 < eps := div_pos (lt_min hrm hmd_pos) two_pos
    have heps_r : eps < min (M.root - lam) (1 - lam - M.root) := by
      have : eps * 2 ≤ min (M.root - lam) (1 - lam - M.root) := by unfold eps; linarith [min_le_left (min (M.root - lam) (1 - lam - M.root)) md]
      linarith
    have heps_md : eps < md := by
      have : eps * 2 ≤ md := by unfold eps; linarith [min_le_right (min (M.root - lam) (1 - lam - M.root)) md]
      linarith
    let M1 : ChainModel n := ⟨M.root + eps, M.edges⟩
    set delta := upstreamVal M1 (d + 1) hdn - upstreamVal M (d + 1) hdn
    have hdelta_le : |delta| ≤ eps := by
      have hlip := upstreamVal_lipschitz_root hlam.le hMv (M' := M1) rfl (d + 1) hdn
      have hrootdiff : |M1.root - M.root| = eps := by
        show |(M.root + eps) - M.root| = eps; rw [add_sub_cancel_left, abs_of_pos heps_pos]
      rwa [hrootdiff] at hlip
    set shift := -delta * ed.slope
    have hshift_lt : |shift| < md := by
      have h1 : |shift| = |delta| * |ed.slope| := by unfold shift; rw [abs_mul, abs_neg]
      rw [h1]
      calc |delta| * |ed.slope| ≤ eps * 1 := mul_le_mul hdelta_le hsl_d_le (abs_nonneg _) heps_pos.le
        _ = eps := mul_one eps
        _ < md := heps_md
    let M' : ChainModel n := M1.updateEdge ⟨d, hdn⟩ ⟨ed.a + shift, ed.b + shift⟩
    have hM'_int : InteriorModel lam M' := by
      refine ⟨?_, ?_, fun j => ?_⟩
      · show lam < M.root + eps; linarith [hM.1]
      · show M.root + eps < 1 - lam; linarith [le_trans (min_le_right (M.root - lam) (1 - lam - M.root)) le_rfl]
      · by_cases hjd : j = ⟨d, hdn⟩
        · subst hjd
          simp only [M', ChainModel.updateEdge, Function.update_self]
          have hs_abs := abs_lt.mp hshift_lt
          have hm1 : md ≤ ed.a - lam := le_trans (min_le_left _ _) (min_le_left _ _)
          have hm2 : md ≤ 1 - lam - ed.a := le_trans (min_le_left _ _) (min_le_right _ _)
          have hm3 : md ≤ ed.b - lam := le_trans (min_le_right _ _) (min_le_left _ _)
          have hm4 : md ≤ 1 - lam - ed.b := le_trans (min_le_right _ _) (min_le_right _ _)
          refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
          have : (ed.b + shift) - (ed.a + shift) = ed.b - ed.a := by ring
          rw [this]; exact hed.2.2.2.2
        · simp only [M', M1, ChainModel.updateEdge, Function.update_of_ne hjd]; exact hM.2.2 j
    have hr_eq : upstreamVal M' d hdn.le = upstreamVal M d hdn.le := by
      rw [upstreamVal_step M' d hdn, upstreamVal_step M d hdn]
      have htop : upstreamVal M' (d + 1) hdn = upstreamVal M1 (d + 1) hdn :=
        upstreamVal_eq_of_upper_agree M1 M' rfl (d + 1) hdn fun j hj => by
          have hne : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
          simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
      rw [htop]
      simp only [M', ChainModel.updateEdge, Function.update_self]
      unfold evalEdge shift Edge.slope delta ed; ring
    have hdown : ∀ j : Fin n, j.1 < d → M'.edges j = M.edges j := fun j hj => by
      have hne : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
      simp [M', M1, ChainModel.updateEdge, Function.update_of_ne hne]
    exact ⟨M', hM'_int, hsame_beh M' hdown hr_eq, by show M.root + eps ≠ M.root; linarith⟩
  · -- 2. Vary any upstream edge `k` (`d ≤ k.1 < n`).
    intro k hdk
    by_cases hkd_eq : k.1 = d
    · -- Edge `d` itself: pivot around `q_{d+1} = upstreamVal M (d + 1) hdn ∈ (0, 1)`.
      have hkfin : k = ⟨d, hdn⟩ := Fin.ext hkd_eq
      subst hkfin
      set q := upstreamVal M (d + 1) hdn
      have hqb := upstreamVal_bounds hlam.le hMv (d + 1) hdn
      have hq0 : 0 < q := lt_of_lt_of_le hlam hqb.1
      have hq1 : q < 1 := by linarith [hqb.2]
      set eps := min md (|ed.b - ed.a| - lam) / 2
      have heps_pos : 0 < eps := div_pos (lt_min hmd_pos (by linarith [hed.2.2.2.2])) two_pos
      have heps_md : eps < md := by
        have : eps * 2 ≤ md := by unfold eps; linarith [min_le_left md (|ed.b - ed.a| - lam)]
        linarith
      have heps_sl : eps < |ed.b - ed.a| - lam := by
        have : eps * 2 ≤ |ed.b - ed.a| - lam := by unfold eps; linarith [min_le_right md (|ed.b - ed.a| - lam)]
        linarith
      let ed' : Edge := ⟨ed.a + eps * q, ed.b - eps * (1 - q)⟩
      let M' : ChainModel n := M.updateEdge ⟨d, hdn⟩ ed'
      have hM'_int : InteriorModel lam M' := by
        refine ⟨hM.1, hM.2.1, fun j => ?_⟩
        by_cases hjd : j = ⟨d, hdn⟩
        · subst hjd
          simp only [M', ChainModel.updateEdge, Function.update_self]
          have hm1 : md ≤ ed.a - lam := le_trans (min_le_left _ _) (min_le_left _ _)
          have hm2 : md ≤ 1 - lam - ed.a := le_trans (min_le_left _ _) (min_le_right _ _)
          have hm3 : md ≤ ed.b - lam := le_trans (min_le_right _ _) (min_le_left _ _)
          have hm4 : md ≤ 1 - lam - ed.b := le_trans (min_le_right _ _) (min_le_right _ _)
          refine ⟨by unfold ed'; nlinarith, by unfold ed'; nlinarith,
            by unfold ed'; nlinarith, by unfold ed'; nlinarith, ?_⟩
          have hdiff : ed'.b - ed'.a = (ed.b - ed.a) - eps := by unfold ed'; ring
          rw [hdiff]
          rcases lt_or_gt_of_ne (show ed.b - ed.a ≠ 0 by
              intro h0; have hsl := hed.2.2.2.2; change lam < |ed.b - ed.a| at hsl
              rw [h0, abs_zero] at hsl; linarith) with hneg | hpos
          · rw [abs_of_neg hneg] at heps_sl; rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos hpos] at heps_sl; rw [abs_of_pos (by linarith)]; linarith
        · simp only [M', ChainModel.updateEdge, Function.update_of_ne hjd]; exact hM.2.2 j
      have hr_eq : upstreamVal M' d hdn.le = upstreamVal M d hdn.le := by
        rw [upstreamVal_step M' d hdn, upstreamVal_step M d hdn]
        have htop : upstreamVal M' (d + 1) hdn = q :=
          upstreamVal_eq_of_upper_agree M M' rfl (d + 1) hdn fun j hj => by
            have hne : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
            simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
        rw [htop]
        simp only [M', ChainModel.updateEdge, Function.update_self]
        unfold evalEdge ed' q ed; ring
      have hdown : ∀ j : Fin n, j.1 < d → M'.edges j = M.edges j := fun j hj => by
        have hne : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
        simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
      refine ⟨M', hM'_int, hsame_beh M' hdown hr_eq, ?_, ?_⟩
      · simp only [M', ChainModel.updateEdge, Function.update_self, ed']; intro h; nlinarith
      · simp only [M', ChainModel.updateEdge, Function.update_self, ed']; intro h; nlinarith
    · -- Strictly higher edge `k` (`d < k.1`): shift `(a_k, b_k)` by `(eps, eps)`, compensate at edge `d`.
      have hdk_lt : d < k.1 := by omega
      have hne_kd : k ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hdk_lt; dsimp only at hdk_lt; omega
      set ek := M.edges k
      have hek := hM.2.2 k
      set mk := min (min (ek.a - lam) (1 - lam - ek.a)) (min (ek.b - lam) (1 - lam - ek.b))
      have hmk_pos : 0 < mk :=
        lt_min (lt_min (by linarith [hek.1]) (by linarith [hek.2.1]))
          (lt_min (by linarith [hek.2.2.1]) (by linarith [hek.2.2.2.1]))
      set eps := min mk md / 2
      have heps_pos : 0 < eps := div_pos (lt_min hmk_pos hmd_pos) two_pos
      have heps_mk : eps < mk := by
        have : eps * 2 ≤ mk := by unfold eps; linarith [min_le_left mk md]
        linarith
      have heps_md : eps < md := by
        have : eps * 2 ≤ md := by unfold eps; linarith [min_le_right mk md]
        linarith
      let M1 : ChainModel n := M.updateEdge k ⟨ek.a + eps, ek.b + eps⟩
      set delta := upstreamVal M1 (d + 1) hdn - upstreamVal M (d + 1) hdn
      have hdelta_le : |delta| ≤ eps := by
        have hlip := upstreamVal_lipschitz_shift hlam.le hMv k eps (d + 1) hdn
        rwa [abs_of_pos heps_pos] at hlip
      set shift := -delta * ed.slope
      have hshift_lt : |shift| < md := by
        have h1 : |shift| = |delta| * |ed.slope| := by unfold shift; rw [abs_mul, abs_neg]
        rw [h1]
        calc |delta| * |ed.slope| ≤ eps * 1 := mul_le_mul hdelta_le hsl_d_le (abs_nonneg _) heps_pos.le
          _ = eps := mul_one eps
          _ < md := heps_md
      let M' : ChainModel n := M1.updateEdge ⟨d, hdn⟩ ⟨ed.a + shift, ed.b + shift⟩
      have hM'_int : InteriorModel lam M' := by
        refine ⟨hM.1, hM.2.1, fun j => ?_⟩
        by_cases hjd : j = ⟨d, hdn⟩
        · subst hjd
          simp only [M', ChainModel.updateEdge, Function.update_self]
          have hs_abs := abs_lt.mp hshift_lt
          have hm1 : md ≤ ed.a - lam := le_trans (min_le_left _ _) (min_le_left _ _)
          have hm2 : md ≤ 1 - lam - ed.a := le_trans (min_le_left _ _) (min_le_right _ _)
          have hm3 : md ≤ ed.b - lam := le_trans (min_le_right _ _) (min_le_left _ _)
          have hm4 : md ≤ 1 - lam - ed.b := le_trans (min_le_right _ _) (min_le_right _ _)
          refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
          have : (ed.b + shift) - (ed.a + shift) = ed.b - ed.a := by ring
          rw [this]; exact hed.2.2.2.2
        · simp only [M', ChainModel.updateEdge, Function.update_of_ne hjd]
          by_cases hjk : j = k
          · subst hjk
            simp only [M1, ChainModel.updateEdge, Function.update_self]
            have hm1 : mk ≤ ek.a - lam := le_trans (min_le_left _ _) (min_le_left _ _)
            have hm2 : mk ≤ 1 - lam - ek.a := le_trans (min_le_left _ _) (min_le_right _ _)
            have hm3 : mk ≤ ek.b - lam := le_trans (min_le_right _ _) (min_le_left _ _)
            have hm4 : mk ≤ 1 - lam - ek.b := le_trans (min_le_right _ _) (min_le_right _ _)
            refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
            have : (ek.b + eps) - (ek.a + eps) = ek.b - ek.a := by ring
            rw [this]; exact hek.2.2.2.2
          · simp only [M1, ChainModel.updateEdge, Function.update_of_ne hjk]; exact hM.2.2 j
      have hr_eq : upstreamVal M' d hdn.le = upstreamVal M d hdn.le := by
        rw [upstreamVal_step M' d hdn, upstreamVal_step M d hdn]
        have htop : upstreamVal M' (d + 1) hdn = upstreamVal M1 (d + 1) hdn :=
          upstreamVal_eq_of_upper_agree M1 M' rfl (d + 1) hdn fun j hj => by
            have hne : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
            simp [M', ChainModel.updateEdge, Function.update_of_ne hne]
        rw [htop]
        simp only [M', ChainModel.updateEdge, Function.update_self]
        unfold evalEdge shift Edge.slope delta ed; ring
      have hdown : ∀ j : Fin n, j.1 < d → M'.edges j = M.edges j := fun j hj => by
        have hne1 : j ≠ ⟨d, hdn⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
        have hne2 : j ≠ k := fun h => by rw [h] at hj; omega
        simp [M', M1, ChainModel.updateEdge, Function.update_of_ne hne1, Function.update_of_ne hne2]
      refine ⟨M', hM'_int, hsame_beh M' hdown hr_eq, ?_, ?_⟩
      · simp only [M', M1, ChainModel.updateEdge, Function.update_of_ne hne_kd, Function.update_self]
        intro h; linarith
      · simp only [M', M1, ChainModel.updateEdge, Function.update_of_ne hne_kd, Function.update_self]
        intro h; linarith

lemma transB_abs_le_one {n : ℕ} {lam : ℝ} {M : ChainModel n} (hlam : 0 ≤ lam)
    (hM : ValidModel lam M) : ∀ (d : ℕ) (hd : d ≤ n), |transB M d hd| ≤ 1
  | 0, _ => by simp [transB_zero]
  | r + 1, hr => by
    rw [transB_succ, abs_mul]
    have ih := transB_abs_le_one hlam hM r (Nat.le_of_succ_le hr)
    have he := hM.2.2 ⟨r, hr⟩
    have hsl : |(M.edges ⟨r, hr⟩).slope| ≤ 1 := by
      unfold Edge.slope; rw [abs_le]; constructor <;> linarith [he.1, he.2.1, he.2.2.1, he.2.2.2.1]
    calc |transB M r _| * |(M.edges ⟨r, hr⟩).slope| ≤ 1 * 1 :=
          mul_le_mul ih hsl (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Helper: changing edge `k` by at most `δ` in both coordinates changes `downstreamTransfer`
at any `x ∈ [0, 1]` by at most `δ`. -/
lemma downstreamTransfer_lipschitz_edge {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam : 0 ≤ lam) (hM : ValidModel lam M) (k : Fin n) (e' : Edge) (δ : ℝ)
    (hda : |e'.a - (M.edges k).a| ≤ δ) (hdb : |e'.b - (M.edges k).b| ≤ δ) :
    ∀ (d : ℕ) (hd : d ≤ n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      |downstreamTransfer (M.updateEdge k e') d hd x - downstreamTransfer M d hd x| ≤ δ
  | 0, _, x, _, _ => by
    simp only [downstreamTransfer, sub_self, abs_zero]
    exact le_trans (abs_nonneg _) hda
  | m + 1, hm, x, hx0, hx1 => by
    simp only [downstreamTransfer]
    by_cases hkm : k = ⟨m, hm⟩
    · subst hkm
      have hbelow : ∀ y, downstreamTransfer (M.updateEdge ⟨m, hm⟩ e') m (Nat.le_of_succ_le hm) y =
          downstreamTransfer M m (Nat.le_of_succ_le hm) y := fun y => by
        rw [← partialTransfer_zero_eq, ← partialTransfer_zero_eq]
        exact partialTransfer_eq_of_edges_agree M (M.updateEdge ⟨m, hm⟩ e') 0 m
          (Nat.zero_le m) (Nat.le_of_succ_le hm) (fun j _ hj => by
            have hne : j ≠ ⟨m, hm⟩ := fun h => by rw [h] at hj; dsimp only at hj; omega
            simp [ChainModel.updateEdge, Function.update_of_ne hne]) y
      rw [hbelow, downstreamTransfer_affine M m (Nat.le_of_succ_le hm),
          downstreamTransfer_affine M m (Nat.le_of_succ_le hm)]
      simp only [ChainModel.updateEdge, Function.update_self]
      have hdiff : (transA M m (Nat.le_of_succ_le hm) + transB M m (Nat.le_of_succ_le hm) * evalEdge e' x) -
          (transA M m (Nat.le_of_succ_le hm) + transB M m (Nat.le_of_succ_le hm) * evalEdge (M.edges ⟨m, hm⟩) x) =
          transB M m (Nat.le_of_succ_le hm) *
            ((1 - x) * (e'.a - (M.edges ⟨m, hm⟩).a) + x * (e'.b - (M.edges ⟨m, hm⟩).b)) := by
        unfold evalEdge; ring
      rw [hdiff, abs_mul]
      have hB_le : |transB M m (Nat.le_of_succ_le hm)| ≤ 1 :=
        transB_abs_le_one hlam hM m (Nat.le_of_succ_le hm)
      have hconv : |(1 - x) * (e'.a - (M.edges ⟨m, hm⟩).a) + x * (e'.b - (M.edges ⟨m, hm⟩).b)| ≤ δ := by
        calc |(1 - x) * (e'.a - (M.edges ⟨m, hm⟩).a) + x * (e'.b - (M.edges ⟨m, hm⟩).b)|
            ≤ |(1 - x) * (e'.a - (M.edges ⟨m, hm⟩).a)| + |x * (e'.b - (M.edges ⟨m, hm⟩).b)| :=
              abs_add_le _ _
          _ = (1 - x) * |e'.a - (M.edges ⟨m, hm⟩).a| + x * |e'.b - (M.edges ⟨m, hm⟩).b| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hx0]
          _ ≤ (1 - x) * δ + x * δ := by nlinarith
          _ = δ := by ring
      calc |transB M m (Nat.le_of_succ_le hm)| *
            |(1 - x) * (e'.a - (M.edges ⟨m, hm⟩).a) + x * (e'.b - (M.edges ⟨m, hm⟩).b)|
          ≤ 1 * δ := mul_le_mul hB_le hconv (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ
    · have hedge : (M.updateEdge k e').edges ⟨m, hm⟩ = M.edges ⟨m, hm⟩ := by
        simp [ChainModel.updateEdge, Function.update_of_ne (Ne.symm hkm)]
      rw [hedge]
      have he := hM.2.2 ⟨m, hm⟩
      have hy0 : 0 ≤ evalEdge (M.edges ⟨m, hm⟩) x := by unfold evalEdge; nlinarith [he.1, he.2.2.1]
      have hy1 : evalEdge (M.edges ⟨m, hm⟩) x ≤ 1 := by unfold evalEdge; nlinarith [he.2.1, he.2.2.2.1]
      exact downstreamTransfer_lipschitz_edge hlam hM k e' δ hda hdb m (Nat.le_of_succ_le hm)
        (evalEdge (M.edges ⟨m, hm⟩) x) hy0 hy1

private lemma exists_avoid_three (x y z r : ℝ) (hr : 0 < r) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧ s ≠ x ∧ s ≠ y ∧ s ≠ z := by
  let S : Finset ℝ := {0, r / 3, 2 * r / 3, r}
  let T : Finset ℝ := {x, y, z}
  have hScard : S.card = 4 := by
    have h01 : (0 : ℝ) ≠ r / 3 := by linarith
    have h02 : (0 : ℝ) ≠ 2 * r / 3 := by linarith
    have h03 : (0 : ℝ) ≠ r := by linarith
    have h12 : r / 3 ≠ 2 * r / 3 := by linarith
    have h13 : r / 3 ≠ r := by linarith
    have h23 : 2 * r / 3 ≠ r := by linarith
    simp [S, h01, h02, h03, h12, h13, h23]
  have hTcard : T.card ≤ 3 := by
    calc T.card ≤ ({y, z} : Finset ℝ).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({z} : Finset ℝ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 3 := by simp
  obtain ⟨s, hsS, hsT⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : T.card < S.card)
  have hbounds : 0 ≤ s ∧ s ≤ r := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hsS
    rcases hsS with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hsT
  exact ⟨s, hbounds.1, hbounds.2, hsT.1, hsT.2.1, hsT.2.2⟩

/-- Every valid edge `(a, b)` for `λ ∈ (0, 1/3)` admits a convex perturbation `e' = (1-t)e + t*c`
(with `0 < t ≤ 1`) moving BOTH `a` and `b` and changing `b - a` while staying inside `ValidEdge lam`. -/
lemma validEdge_nontrivial_target {lam : ℝ} (hlam0 : 0 < lam) (hlam3 : lam < 1 / 3)
    {e : Edge} (he : ValidEdge lam e) :
    ∃ c : Edge, ValidEdge lam c ∧ c.a ≠ e.a ∧ c.b ≠ e.b ∧ c.slope ≠ e.slope ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 →
        ValidEdge lam ⟨(1 - t) * e.a + t * c.a, (1 - t) * e.b + t * c.b⟩) := by
  set r := (1 / 3 - lam) / 2
  have hr : 0 < r := by unfold r; linarith
  have hr_eq : r = (1 / 3 - lam) / 2 := rfl
  rcases le_or_gt 0 (e.b - e.a) with hpos | hneg
  · have hba : lam ≤ e.b - e.a := by
      have h := he.2.2.2.2; rwa [abs_of_nonneg hpos] at h
    obtain ⟨s, hs0, hsr, hs1, hs2, hs3⟩ :=
      exists_avoid_three (1 / 3 - e.a) (e.b - 2 / 3) ((e.slope - 1 / 3) / 2) r hr
    let c : Edge := ⟨1 / 3 - s, 2 / 3 + s⟩
    have hc1 : lam ≤ c.a := by change lam ≤ 1 / 3 - s; linarith
    have hc2 : c.a ≤ 1 - lam := by change 1 / 3 - s ≤ 1 - lam; linarith
    have hc3 : lam ≤ c.b := by change lam ≤ 2 / 3 + s; linarith
    have hc4 : c.b ≤ 1 - lam := by change 2 / 3 + s ≤ 1 - lam; linarith
    have hc5 : lam ≤ c.b - c.a := by change lam ≤ (2 / 3 + s) - (1 / 3 - s); linarith
    have hvc : ValidEdge lam c := ⟨hc1, hc2, hc3, hc4, by rw [abs_of_nonneg (by linarith)]; exact hc5⟩
    refine ⟨c, hvc, by change 1 / 3 - s ≠ e.a; intro h; exact hs1 (by linarith),
      by change 2 / 3 + s ≠ e.b; intro h; exact hs2 (by linarith),
      by change (2 / 3 + s) - (1 / 3 - s) ≠ e.slope; intro h; exact hs3 (by linarith),
      fun t ht0 ht1 => ?_⟩
    have hdiff : ((1 - t) * e.b + t * c.b) - ((1 - t) * e.a + t * c.a) =
        (1 - t) * (e.b - e.a) + t * (c.b - c.a) := by ring
    refine ⟨by nlinarith [he.1], by nlinarith [he.2.1], by nlinarith [he.2.2.1],
      by nlinarith [he.2.2.2.1], ?_⟩
    rw [hdiff, abs_of_nonneg (by nlinarith)]; nlinarith
  · have hab : lam ≤ e.a - e.b := by
      have h := he.2.2.2.2; rw [abs_of_neg hneg] at h; linarith
    obtain ⟨s, hs0, hsr, hs1, hs2, hs3⟩ :=
      exists_avoid_three (e.a - 2 / 3) (1 / 3 - e.b) ((-e.slope - 1 / 3) / 2) r hr
    let c : Edge := ⟨2 / 3 + s, 1 / 3 - s⟩
    have hc1 : lam ≤ c.a := by change lam ≤ 2 / 3 + s; linarith
    have hc2 : c.a ≤ 1 - lam := by change 2 / 3 + s ≤ 1 - lam; linarith
    have hc3 : lam ≤ c.b := by change lam ≤ 1 / 3 - s; linarith
    have hc4 : c.b ≤ 1 - lam := by change 1 / 3 - s ≤ 1 - lam; linarith
    have hc5 : lam ≤ c.a - c.b := by change lam ≤ (2 / 3 + s) - (1 / 3 - s); linarith
    have hvc : ValidEdge lam c := ⟨hc1, hc2, hc3, hc4, by rw [abs_of_neg (by linarith)]; linarith⟩
    refine ⟨c, hvc, by change 2 / 3 + s ≠ e.a; intro h; exact hs1 (by linarith),
      by change 1 / 3 - s ≠ e.b; intro h; exact hs2 (by linarith),
      by change (1 / 3 - s) - (2 / 3 + s) ≠ e.slope; intro h; exact hs3 (by linarith),
      fun t ht0 ht1 => ?_⟩
    have hdiff : ((1 - t) * e.b + t * c.b) - ((1 - t) * e.a + t * c.a) =
        -((1 - t) * (e.a - e.b) + t * (c.a - c.b)) := by ring
    refine ⟨by nlinarith [he.1], by nlinarith [he.2.1], by nlinarith [he.2.2.1],
      by nlinarith [he.2.2.2.1], ?_⟩
    rw [hdiff, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith

/-- Core Theorem 2C (Same-Side Chamber Total Non-Identifiability — EVERY valid model in
`UpperOpen ∪ LowerOpen`, even on `(M1)`/`(M4)` boundaries!):
For `λ ∈ (0, 1/3)`, EVERY valid model `M` in `UpperOpen ∪ LowerOpen` has:
1. Root `p_m`, node marginal `r = P_M(C_j = 1)`, and endpoint marginal `P_M(C_1 = 1)` NOT identified;
2. Every edge `k : Fin n` has BOTH `a_k` and `b_k` NOT identified;
3. If `d ≥ 1`, `transB` is NOT identified (hence the composite transfer map `(A, B)` is NOT identified). -/
theorem sameSide_no_coord_identified {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam0 : 0 < lam) (hlam3 : lam < 1 / 3) (hM : ValidModel lam M)
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hSS : UpperOpen M d hd U ∨ LowerOpen M d hd U) :
    (∃ M' : ChainModel n, ValidModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      M'.root ≠ M.root ∧
      upstreamVal M' d hd ≠ upstreamVal M d hd ∧
      upstreamVal M' 0 (Nat.zero_le n) ≠ upstreamVal M 0 (Nat.zero_le n)) ∧
    (∀ k : Fin n, ∃ M' : ChainModel n, ValidModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      (M'.edges k).a ≠ (M.edges k).a ∧ (M'.edges k).b ≠ (M.edges k).b ∧
      (k.1 < d → transB M' d hd ≠ transB M d hd)) := by
  -- Helper: any `M'` with `ValidModel lam M'` whose `α', β'` stay in the same open half-chamber
  -- shares all optimal policies with `M`.
  have hsame_from_close : ∀ M' : ChainModel n, ValidModel lam M' →
      |transA M' d hd - transA M d hd| < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| →
      |(transA M' d hd + transB M' d hd) - (transA M d hd + transB M d hd)| <
        min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| →
      SharesOptimalPolicy M M' d U := by
    intro M' hM' hA hAB
    rcases hSS with hUp | hLo
    · have hUp' : UpperClosed M' d hd U := by
        have h1 : |shiftedAlpha M' d hd U - shiftedAlpha M d hd U| < shiftedAlpha M d hd U := by
          have : shiftedAlpha M' d hd U - shiftedAlpha M d hd U = transA M' d hd - transA M d hd := by
            unfold shiftedAlpha; ring
          rw [this]; calc _ < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| := hA
            _ ≤ |shiftedAlpha M d hd U| := min_le_left _ _
            _ = shiftedAlpha M d hd U := abs_of_pos hUp.1
        have h2 : |shiftedBeta M' d hd U - shiftedBeta M d hd U| < shiftedBeta M d hd U := by
          have : shiftedBeta M' d hd U - shiftedBeta M d hd U =
              (transA M' d hd + transB M' d hd) - (transA M d hd + transB M d hd) := by
            unfold shiftedBeta; ring
          rw [this]; calc _ < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| := hAB
            _ ≤ |shiftedBeta M d hd U| := min_le_right _ _
            _ = shiftedBeta M d hd U := abs_of_pos hUp.2
        have ha := (abs_lt.mp h1).1; have hb := (abs_lt.mp h2).1
        exact ⟨by linarith, by linarith⟩
      exact (upperClosed_equivalence hlam0 hM hM' d hd hU ⟨hUp.1.le, hUp.2.le⟩).1.mpr hUp'
    · have hLo' : LowerClosed M' d hd U := by
        have h1 : |shiftedAlpha M' d hd U - shiftedAlpha M d hd U| < -shiftedAlpha M d hd U := by
          have : shiftedAlpha M' d hd U - shiftedAlpha M d hd U = transA M' d hd - transA M d hd := by
            unfold shiftedAlpha; ring
          rw [this]; calc _ < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| := hA
            _ ≤ |shiftedAlpha M d hd U| := min_le_left _ _
            _ = -shiftedAlpha M d hd U := abs_of_neg hLo.1
        have h2 : |shiftedBeta M' d hd U - shiftedBeta M d hd U| < -shiftedBeta M d hd U := by
          have : shiftedBeta M' d hd U - shiftedBeta M d hd U =
              (transA M' d hd + transB M d hd) - (transA M d hd + transB M d hd) +
              (transB M' d hd - transB M d hd) := by unfold shiftedBeta; ring
          have hrew : shiftedBeta M' d hd U - shiftedBeta M d hd U =
              (transA M' d hd + transB M' d hd) - (transA M d hd + transB M d hd) := by
            unfold shiftedBeta; ring
          rw [hrew]; calc _ < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| := hAB
            _ ≤ |shiftedBeta M d hd U| := min_le_right _ _
            _ = -shiftedBeta M d hd U := abs_of_neg hLo.2
        have ha := (abs_lt.mp h1).2; have hb := (abs_lt.mp h2).2
        exact ⟨by linarith, by linarith⟩
      exact (lowerClosed_equivalence hlam0 hM hM' d hd hU ⟨hLo.1.le, hLo.2.le⟩).1.mpr hLo'
  have hgap_pos : 0 < min |shiftedAlpha M d hd U| |shiftedBeta M d hd U| := by
    rcases hSS with hUp | hLo
    · exact lt_min (abs_pos.mpr hUp.1.ne') (abs_pos.mpr hUp.2.ne')
    · exact lt_min (abs_pos.mpr hLo.1.ne) (abs_pos.mpr hLo.2.ne)
  constructor
  · -- 1. Change `root` only (leaves `transA, transB` completely unchanged, moves `root`, `r`, `P(C_1=1)`).
    let r' : ℝ := if M.root = 1 / 2 then lam else 1 / 2
    have hr'_ne : r' ≠ M.root := by
      unfold r'; split_ifs with h
      · linarith
      · exact Ne.symm h
    have hr'_val : lam ≤ r' ∧ r' ≤ 1 - lam := by
      unfold r'; split_ifs <;> constructor <;> linarith
    let M' : ChainModel n := ⟨r', M.edges⟩
    have hM' : ValidModel lam M' := ⟨hr'_val.1, hr'_val.2, hM.2.2⟩
    have hA_eq : transA M' d hd = transA M d hd := by
      unfold transA; rw [← partialTransfer_zero_eq, ← partialTransfer_zero_eq]
      exact partialTransfer_eq_of_edges_agree M M' 0 d (Nat.zero_le d) hd (fun _ _ _ => rfl) 0
    have hB_eq : transB M' d hd = transB M d hd := by
      unfold transB; rw [← partialTransfer_zero_eq, ← partialTransfer_zero_eq,
        ← partialTransfer_zero_eq, ← partialTransfer_zero_eq]
      have h1 := partialTransfer_eq_of_edges_agree M M' 0 d (Nat.zero_le d) hd (fun _ _ _ => rfl)
      rw [h1 1, h1 0]
    have hShares : SharesOptimalPolicy M M' d U :=
      hsame_from_close M' hM' (by rw [hA_eq, sub_self, abs_zero]; exact hgap_pos)
        (by rw [hA_eq, hB_eq, sub_self, abs_zero]; exact hgap_pos)
    -- Show `upstreamVal M' k hk ≠ upstreamVal M k hk` for every `k ≤ n` by downward induction:
    have hup_ne : ∀ (k : ℕ) (hk : k ≤ n), upstreamVal M' k hk ≠ upstreamVal M k hk := by
      intro k hk
      induction hrem : n - k generalizing k with
      | zero =>
        have hkn : k = n := by omega
        subst hkn; rw [upstreamVal_top, upstreamVal_top]; exact hr'_ne
      | succ s ih =>
        have hkn : k < n := by omega
        have hnext := ih (k + 1) hkn (by omega)
        rw [upstreamVal_step M' k hkn, upstreamVal_step M k hkn]
        change evalEdge (M.edges ⟨k, hkn⟩) (upstreamVal M' (k + 1) hkn) ≠
          evalEdge (M.edges ⟨k, hkn⟩) (upstreamVal M (k + 1) hkn)
        rw [evalEdge_eq_add_mul, evalEdge_eq_add_mul]
        intro hEq
        have hsl_ne : (M.edges ⟨k, hkn⟩).slope ≠ 0 := by
          intro h0; have he := (hM.2.2 ⟨k, hkn⟩).2.2.2.2
          unfold Edge.slope at h0; rw [h0, abs_zero] at he; linarith
        exact hnext (mul_left_cancel₀ hsl_ne (by linarith))
    exact ⟨M', hM', hShares, hr'_ne, hup_ne d hd, hup_ne 0 (Nat.zero_le n)⟩
  · -- 2. Perturb edge `k` toward the convex target `c` by sufficiently small `t ∈ (0, 1]`.
    intro k
    obtain ⟨c, hcval, hca, hcb, hcsl, hconv⟩ := validEdge_nontrivial_target hlam0 hlam3 (hM.2.2 k)
    set g := min |shiftedAlpha M d hd U| |shiftedBeta M d hd U|
    set t := min 1 (g / 2)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hgap_pos two_pos)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_lt_g : t < g := by
      have : t ≤ g / 2 := min_le_right _ _; linarith
    let e' : Edge := ⟨(1 - t) * (M.edges k).a + t * c.a, (1 - t) * (M.edges k).b + t * c.b⟩
    let M' : ChainModel n := M.updateEdge k e'
    have hM' : ValidModel lam M' := by
      refine ⟨hM.1, hM.2.1, fun j => ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp only [M', ChainModel.updateEdge, Function.update_self]
        exact hconv t ht0 ht1
      · simp only [M', ChainModel.updateEdge, Function.update_of_ne hjk]; exact hM.2.2 j
    have hda : |e'.a - (M.edges k).a| ≤ t := by
      have hrew : e'.a - (M.edges k).a = t * (c.a - (M.edges k).a) := by unfold e'; ring
      rw [hrew, abs_mul, abs_of_pos ht0]
      have hca_le : |c.a - (M.edges k).a| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hcval.1, hcval.2.1, (hM.2.2 k).1, (hM.2.2 k).2.1]
      nlinarith
    have hdb : |e'.b - (M.edges k).b| ≤ t := by
      have hrew : e'.b - (M.edges k).b = t * (c.b - (M.edges k).b) := by unfold e'; ring
      rw [hrew, abs_mul, abs_of_pos ht0]
      have hcb_le : |c.b - (M.edges k).b| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hcval.2.2.1, hcval.2.2.2.1, (hM.2.2 k).2.2.1, (hM.2.2 k).2.2.2.1]
      nlinarith
    have hA_close : |transA M' d hd - transA M d hd| < g :=
      lt_of_le_of_lt (downstreamTransfer_lipschitz_edge hlam0.le hM k e' t hda hdb d hd 0 le_rfl zero_le_one) ht_lt_g
    have hAB_close : |(transA M' d hd + transB M' d hd) - (transA M d hd + transB M d hd)| < g := by
      have h1 : transA M' d hd + transB M' d hd = downstreamTransfer M' d hd 1 := by
        rw [downstreamTransfer_affine]; ring
      have h2 : transA M d hd + transB M d hd = downstreamTransfer M d hd 1 := by
        rw [downstreamTransfer_affine]; ring
      rw [h1, h2]
      exact lt_of_le_of_lt (downstreamTransfer_lipschitz_edge hlam0.le hM k e' t hda hdb d hd 1 zero_le_one le_rfl) ht_lt_g
    have hShares : SharesOptimalPolicy M M' d U := hsame_from_close M' hM' hA_close hAB_close
    refine ⟨M', hM', hShares, ?_, ?_, ?_⟩
    · simp only [M', ChainModel.updateEdge, Function.update_self, e']
      intro h; apply hca
      have : t * (c.a - (M.edges k).a) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ht0.ne']
    · simp only [M', ChainModel.updateEdge, Function.update_self, e']
      intro h; apply hcb
      have : t * (c.b - (M.edges k).b) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ht0.ne']
    · intro hkd hBeq
      have hrel := transB_updateEdge M k e' d hd
      simp only [hkd, ↓reduceIte] at hrel
      change transB M' d hd * (M.edges k).slope = transB M d hd * e'.slope at hrel
      rw [hBeq] at hrel
      have hBne : transB M d hd ≠ 0 := transB_ne_zero hlam0 hM d hd
      have hsl_eq : e'.slope = (M.edges k).slope := (mul_left_cancel₀ hBne hrel).symm
      have hdiff : e'.slope - (M.edges k).slope = t * (c.slope - (M.edges k).slope) := by
        unfold e' Edge.slope; ring
      have : t * (c.slope - (M.edges k).slope) = 0 := by linarith
      exact hcsl (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ht0.ne'))

/-- Full-Measure Refutation of Both Positive Halves of the Printed Heuristic (for ALL `n ≥ 1`,
`1 ≤ d ≤ n`, `λ ∈ (0, 1/3)`): at EVERY interior model off `{A = t} ∪ {A + B = t} ∪ {P(C_1 = 1) = t}`,
NEITHER the composite transfer map `(A, B)` NOR the endpoint marginal `P_M(C_1 = 1)` is
`Σ_W`-identifiable. -/
theorem heuristic_refuted_everywhere_interior {n : ℕ} {lam : ℝ} {M : ChainModel n}
    (hlam0 : 0 < lam) (hlam3 : lam < 1 / 3) (hM : InteriorModel lam M)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U)
    (hαne : shiftedAlpha M d hd U ≠ 0) (hβne : shiftedBeta M d hd U ≠ 0)
    (hm_ne : upstreamVal M 0 (Nat.zero_le n) ≠ U.threshold) :
    (∃ M' : ChainModel n, ValidModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      transB M' d hd ≠ transB M d hd) ∧
    (∃ M' : ChainModel n, ValidModel lam M' ∧ SharesOptimalPolicy M M' d U ∧
      upstreamVal M' 0 (Nat.zero_le n) ≠ upstreamVal M 0 (Nat.zero_le n)) := by
  rcases lt_or_gt_of_ne (mul_ne_zero hαne hβne) with hS | hpos
  · -- Straddling chamber: pivot at edge `0` (`0 < d`).
    have h0n : 0 < n := by omega
    obtain ⟨M', hM'int, hSh, _, _, _, hBne, hMne⟩ :=
      straddling_downstream_pivot_not_identified hlam0 hM d hd hU hS ⟨0, h0n⟩ (by dsimp only; omega)
    exact ⟨⟨M', hM'int.valid, hSh, hBne⟩, ⟨M', hM'int.valid, hSh, hMne hm_ne⟩⟩
  · -- Same-side open chamber (`UpperOpen ∨ LowerOpen`).
    have hSS : UpperOpen M d hd U ∨ LowerOpen M d hd U := by
      rcases lt_or_gt_of_ne hαne with hαn | hαp
      · exact Or.inr ⟨hαn, by nlinarith⟩
      · exact Or.inl ⟨hαp, by nlinarith⟩
    have h0n : 0 < n := by omega
    obtain ⟨⟨M₁, hM₁, hSh₁, _, _, hMne⟩, hedge⟩ :=
      sameSide_no_coord_identified hlam0 hlam3 hM.valid d hd hU hSS
    obtain ⟨M₂, hM₂, hSh₂, _, _, hBne⟩ := hedge ⟨0, h0n⟩
    exact ⟨⟨M₂, hM₂, hSh₂, hBne (by dsimp only; omega)⟩, ⟨M₁, hM₁, hSh₁, hMne⟩⟩

/-! ## Section 4: Exact Chamber Feasibility Thresholds and Lebesgue Measure Proofs -/

/-- Exact minimum reachable value of `T(x)` over all valid `d`-edge chains at margin `λ`:
`L_d(λ) = λ (1 - λ^d) / (1 - λ)`. -/
def L_chain (d : ℕ) (lam : ℝ) : ℝ := lam * (1 - lam ^ d) / (1 - lam)

/-- Exact maximum reachable value of `T(x)`: `U_d(λ) = 1 - L_d(λ)`. -/
def U_chain (d : ℕ) (lam : ℝ) : ℝ := 1 - L_chain d lam

/-- Exact minimum reachable value of `max(T(0), T(1))` (`d ≥ 1`): `M_d^-(λ) = L_d(λ) + λ^d`. -/
def M_minus (d : ℕ) (lam : ℝ) : ℝ := L_chain d lam + lam ^ d

/-- Exact maximum reachable value of `min(T(0), T(1))` (`d ≥ 1`): `M_d^+(λ) = 1 - M_d^-(λ)`. -/
def M_plus (d : ℕ) (lam : ℝ) : ℝ := 1 - M_minus d lam

lemma L_chain_zero (lam : ℝ) : L_chain 0 lam = 0 := by unfold L_chain; simp

lemma L_chain_succ (d : ℕ) {lam : ℝ} (h1 : lam ≠ 1) :
    L_chain (d + 1) lam = lam + lam * L_chain d lam := by
  unfold L_chain
  have hden : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hden]; ring

lemma U_chain_succ (d : ℕ) {lam : ℝ} (h1 : lam ≠ 1) :
    U_chain (d + 1) lam = 1 - lam - lam * L_chain d lam := by
  unfold U_chain; rw [L_chain_succ d h1]; ring

lemma L_chain_nonneg (d : ℕ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 ≤ L_chain d lam := by
  unfold L_chain
  have hpow : lam ^ d ≤ 1 := pow_le_one₀ h0 h1.le
  exact div_nonneg (mul_nonneg h0 (by linarith)) (by linarith)

/-- Exact sharp range bounds: for EVERY valid chain model `M` and `x ∈ [0, 1]`,
`L_d(λ) ≤ T(x) ≤ U_d(λ)`. -/
theorem downstreamTransfer_range_bounds :
    ∀ {n : ℕ} {lam : ℝ} (_ : 0 ≤ lam) (_ : lam < 1) {M : ChainModel n} (_ : ValidModel lam M)
      (d : ℕ) (hd : d ≤ n) {x : ℝ} (_ : 0 ≤ x) (_ : x ≤ 1),
      L_chain d lam ≤ downstreamTransfer M d hd x ∧ downstreamTransfer M d hd x ≤ U_chain d lam
  | _, _, _, _, _, _, 0, _, x, hx0, hx1 => by
    simp only [downstreamTransfer, L_chain_zero, U_chain, sub_zero]; exact ⟨hx0, hx1⟩
  | n + 1, lam, h0, h1, M, hM, d + 1, hd, x, hx0, hx1 => by
    have hd' : d ≤ n := Nat.le_of_succ_le_succ hd
    have hMtail : ValidModel lam M.tail := ⟨hM.1, hM.2.1, fun k => hM.2.2 k.succ⟩
    have ih := downstreamTransfer_range_bounds h0 h1 hMtail d hd' hx0 hx1
    set y := downstreamTransfer M.tail d hd' x
    rw [downstreamTransfer_succ_eq_evalEdge_tail M d hd' x]
    have he := hM.2.2 0
    have hy_lo : L_chain d lam ≤ y := ih.1
    have hy_hi : y ≤ 1 - L_chain d lam := ih.2
    have hL0 : 0 ≤ L_chain d lam := L_chain_nonneg d h0 h1
    have hy0 : 0 ≤ y := le_trans hL0 hy_lo
    have hy1 : y ≤ 1 := by linarith
    rw [L_chain_succ d h1.ne, U_chain_succ d h1.ne]
    unfold evalEdge
    rcases le_or_gt 0 ((M.edges 0).b - (M.edges 0).a) with hpos | hneg
    · have hba : lam ≤ (M.edges 0).b - (M.edges 0).a := by
        have h := he.2.2.2.2; rwa [abs_of_nonneg hpos] at h
      constructor
      · have hb2 : 2 * lam ≤ (M.edges 0).b := by linarith [he.1]
        nlinarith [he.1]
      · have ha2 : (M.edges 0).a ≤ 1 - 2 * lam := by linarith [he.2.2.2.1]
        nlinarith [he.2.2.2.1]
    · have hab : lam ≤ (M.edges 0).a - (M.edges 0).b := by
        have h := he.2.2.2.2; rw [abs_of_neg hneg] at h; linarith
      constructor
      · have ha2 : 2 * lam ≤ (M.edges 0).a := by linarith [he.2.2.1]
        nlinarith [he.2.2.1]
      · have hb2 : (M.edges 0).b ≤ 1 - 2 * lam := by linarith [he.2.1]
        nlinarith [he.2.1]

/-- Exact sharp endpoint bounds: `max(T(0), T(1)) ≥ M_d^-(λ)` and `min(T(0), T(1)) ≤ M_d^+(λ)`. -/
theorem downstreamTransfer_extremal_bounds {n : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1)
    {M : ChainModel n} (hM : ValidModel lam M) (d : ℕ) (hd : d ≤ n) :
    M_minus d lam ≤ max (transA M d hd) (transA M d hd + transB M d hd) ∧
    min (transA M d hd) (transA M d hd + transB M d hd) ≤ M_plus d lam := by
  have hb0 := downstreamTransfer_range_bounds h0 h1 hM d hd le_rfl zero_le_one
  have hb1 := downstreamTransfer_range_bounds h0 h1 hM d hd zero_le_one le_rfl
  have hT1 : downstreamTransfer M d hd 1 = transA M d hd + transB M d hd := by
    rw [downstreamTransfer_affine]; ring
  have hT0 : downstreamTransfer M d hd 0 = transA M d hd := rfl
  rw [hT0] at hb0; rw [hT1] at hb1
  have hBabs : lam ^ d ≤ |transB M d hd| := transB_abs_ge_pow h0 hM d hd
  have hdiff : max (transA M d hd) (transA M d hd + transB M d hd) -
      min (transA M d hd) (transA M d hd + transB M d hd) = |transB M d hd| := by
    rcases le_or_gt 0 (transB M d hd) with hp | hn
    · rw [abs_of_nonneg hp, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rw [abs_of_neg hn, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  have hmin_ge : L_chain d lam ≤ min (transA M d hd) (transA M d hd + transB M d hd) :=
    le_min hb0.1 hb1.1
  have hmax_le : max (transA M d hd) (transA M d hd + transB M d hd) ≤ U_chain d lam :=
    max_le hb0.2 hb1.2
  unfold M_plus M_minus U_chain at *
  constructor <;> linarith

/-- Helper: value of `downstreamTransfer` for a constant-step downstream chain with
edges `0 .. d-2` equal to `(c, c + s)` and edge `d - 1` equal to `(aTop, bTop)`. -/
private lemma transfer_uniform_chain {n : ℕ} (M : ChainModel n) (d : ℕ) (hpos : 0 < d) (hd : d ≤ n)
    (c s aTop bTop : ℝ) (hs1 : s ≠ 1)
    (hlow : ∀ k : Fin n, k.1 + 1 < d → M.edges k = ⟨c, c + s⟩)
    (htop : M.edges ⟨d - 1, by omega⟩ = ⟨aTop, bTop⟩) :
    transA M d hd = c * (1 - s ^ (d - 1)) / (1 - s) + s ^ (d - 1) * aTop ∧
    transA M d hd + transB M d hd = c * (1 - s ^ (d - 1)) / (1 - s) + s ^ (d - 1) * bTop := by
  cases d with
  | zero => omega
  | succ d' =>
    have hgen : ∀ (m : ℕ) (hm : m ≤ d') (y : ℝ),
        partialTransfer M 0 m (Nat.zero_le m) (by omega) y =
          c * (1 - s ^ m) / (1 - s) + s ^ m * y := by
      intro m hm y
      induction m generalizing y with
      | zero => simp [partialTransfer_refl]
      | succ r ih =>
        rw [partialTransfer_step_top M 0 r (Nat.zero_le r) (by omega) y]
        have hre : M.edges ⟨r, by omega⟩ = ⟨c, c + s⟩ := hlow ⟨r, by omega⟩ (by dsimp only; omega)
        rw [hre, ih (by omega)]
        unfold evalEdge
        have hden : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
        field_simp [hden]; ring
    have heval : ∀ x : ℝ, downstreamTransfer M (d' + 1) hd x =
        c * (1 - s ^ d') / (1 - s) + s ^ d' * evalEdge ⟨aTop, bTop⟩ x := by
      intro x
      rw [← partialTransfer_zero_eq, partialTransfer_step_top M 0 d' (Nat.zero_le _) hd x]
      simp only [Nat.add_sub_cancel] at htop
      rw [htop]
      exact hgen d' le_rfl _
    have hT0 : transA M (d' + 1) hd = downstreamTransfer M (d' + 1) hd 0 := rfl
    have hT1 : transA M (d' + 1) hd + transB M (d' + 1) hd = downstreamTransfer M (d' + 1) hd 1 := by
      rw [downstreamTransfer_affine]; ring
    simp only [Nat.add_sub_cancel]
    rw [hT1, hT0, heval 0, heval 1, evalEdge_zero, evalEdge_one]
    exact ⟨rfl, rfl⟩

/-- Continuity helper: given `L_chain d lam < t < U_chain d lam` with `lam ∈ (0, 1/3)`,
there exists `lam' ∈ (lam, 1/3)` still satisfying `L_chain d lam' < t < U_chain d lam'`. -/
private lemma exists_tighter_lam_straddling (d : ℕ) {lam t : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (hL : L_chain d lam < t) (hU : t < U_chain d lam) :
    ∃ lam' : ℝ, lam < lam' ∧ lam' < 1 / 3 ∧ L_chain d lam' < t ∧ t < U_chain d lam' := by
  have hcont : ContinuousAt (fun x => L_chain d x) lam := by
    unfold L_chain
    exact ((continuousAt_id.mul (continuousAt_const.sub (continuousAt_id.pow d))).div
      (continuousAt_const.sub continuousAt_id) (by dsimp; linarith))
  have h1 := Metric.continuousAt_iff.mp hcont (min (t - L_chain d lam) (U_chain d lam - t))
    (lt_min (by linarith) (by linarith))
  obtain ⟨δ, hδpos, hδ⟩ := h1
  set lam' := lam + min (δ / 2) ((1 / 3 - lam) / 2)
  have hlam'_gt : lam < lam' := by
    unfold lam'; linarith [lt_min (div_pos hδpos two_pos) (div_pos (by linarith : 0 < 1 / 3 - lam) two_pos)]
  have hlam'_lt : lam' < 1 / 3 := by
    unfold lam'; linarith [min_le_right (δ / 2) ((1 / 3 - lam) / 2)]
  have hdist : dist lam' lam < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    unfold lam'; linarith [min_le_left (δ / 2) ((1 / 3 - lam) / 2)]
  have hclose := hδ hdist
  rw [Real.dist_eq] at hclose
  have habs := abs_lt.mp hclose
  have hm1 : min (t - L_chain d lam) (U_chain d lam - t) ≤ t - L_chain d lam := min_le_left _ _
  have hm2 : min (t - L_chain d lam) (U_chain d lam - t) ≤ U_chain d lam - t := min_le_right _ _
  refine ⟨lam', hlam'_gt, hlam'_lt, by linarith, ?_⟩
  unfold U_chain at *; linarith

private lemma exists_tighter_lam_Mminus (d : ℕ) {lam t : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (hM : M_minus d lam < t) :
    ∃ lam' : ℝ, lam < lam' ∧ lam' < 1 / 3 ∧ M_minus d lam' < t := by
  have hcont : ContinuousAt (fun x => M_minus d x) lam := by
    unfold M_minus L_chain
    exact ((continuousAt_id.mul (continuousAt_const.sub (continuousAt_id.pow d))).div
      (continuousAt_const.sub continuousAt_id) (by dsimp; linarith)).add (continuousAt_id.pow d)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (t - M_minus d lam) (by linarith)
  set lam' := lam + min (δ / 2) ((1 / 3 - lam) / 2)
  have hlam'_gt : lam < lam' := by
    unfold lam'; linarith [lt_min (div_pos hδpos two_pos) (div_pos (by linarith : 0 < 1 / 3 - lam) two_pos)]
  have hlam'_lt : lam' < 1 / 3 := by
    unfold lam'; linarith [min_le_right (δ / 2) ((1 / 3 - lam) / 2)]
  have hdist : dist lam' lam < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    unfold lam'; linarith [min_le_left (δ / 2) ((1 / 3 - lam) / 2)]
  have hclose := (abs_lt.mp (by rw [← Real.dist_eq]; exact hδ hdist)).2
  exact ⟨lam', hlam'_gt, hlam'_lt, by linarith⟩

/-- Exact Feasibility Theorem 3A (Straddling Chamber):
For ALL `1 ≤ d ≤ n` and `λ ∈ (0, 1/3)`, the straddling chamber is nonempty (equivalently,
contains an interior model) IF AND ONLY IF `L_d(λ) < t < U_d(λ)`. -/
theorem straddling_feasible_iff {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) (U : Utility) :
    (∃ M : ChainModel n, InteriorModel lam M ∧ Straddling M d hd U) ↔
      L_chain d lam < U.threshold ∧ U.threshold < U_chain d lam := by
  constructor
  · rintro ⟨M, hMint, hS⟩
    have hb0 := downstreamTransfer_range_bounds h0.le (by linarith) hMint.valid d hd le_rfl zero_le_one
    have hb1 := downstreamTransfer_range_bounds h0.le (by linarith) hMint.valid d hd zero_le_one le_rfl
    have hT1 : downstreamTransfer M d hd 1 = transA M d hd + transB M d hd := by
      rw [downstreamTransfer_affine]; ring
    have hT0 : downstreamTransfer M d hd 0 = transA M d hd := rfl
    rw [hT0] at hb0; rw [hT1] at hb1
    unfold Straddling shiftedAlpha shiftedBeta at hS
    rcases lt_or_gt_of_ne (show transA M d hd - U.threshold ≠ 0 by
        intro h; rw [h, zero_mul] at hS; linarith) with hAn | hAp
    · have hBp : 0 < transA M d hd + transB M d hd - U.threshold := by nlinarith
      exact ⟨by linarith [hb0.1], by linarith [hb1.2]⟩
    · have hBn : transA M d hd + transB M d hd - U.threshold < 0 := by nlinarith
      exact ⟨by linarith [hb1.1], by linarith [hb0.2]⟩
  · rintro ⟨hL, hU⟩
    obtain ⟨lam', hlam_gt, hlam_lt, hL', hU'⟩ := exists_tighter_lam_straddling d h0 h3 hL hU
    have hlam'0 : 0 < lam' := lt_trans h0 hlam_gt
    have hlam'1 : lam' < 1 := by linarith
    have hpow_d : lam' ^ d = lam' ^ (d - 1) * lam' := by
      have hd_rew : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_rew, pow_succ]
    set W := lam' ^ (d - 1) * (1 - 2 * lam')
    have hWpos : 0 < W := mul_pos (pow_pos hlam'0 (d - 1)) (by linarith)
    set c : ℝ :=
      if h : d = 1 then lam'
      else
        let S := (1 - lam' ^ (d - 1)) / (1 - lam')
        let Ttar := max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2))
        (Ttar - lam' ^ d) / S
    have hc_bounds : lam' ≤ c ∧ c ≤ 1 - 2 * lam' := by
      unfold c
      split_ifs with hd_eq
      · exact ⟨le_rfl, by linarith⟩
      · have hd2 : 2 ≤ d := by omega
        have hSpos : 0 < (1 - lam' ^ (d - 1)) / (1 - lam') := by
          have hpow : lam' ^ (d - 1) < 1 := pow_lt_one₀ hlam'0.le hlam'1 (by omega)
          exact div_pos (by linarith) (by linarith)
        have hL_eq : L_chain d lam' = lam' * ((1 - lam' ^ (d - 1)) / (1 - lam')) + lam' ^ d := by
          unfold L_chain; rw [hpow_d]
          field_simp [show 1 - lam' ≠ 0 by linarith]; ring
        have hU_eq : U_chain d lam' - W =
            (1 - 2 * lam') * ((1 - lam' ^ (d - 1)) / (1 - lam')) + lam' ^ d := by
          unfold U_chain L_chain W; rw [hpow_d]
          field_simp [show 1 - lam' ≠ 0 by linarith]; ring
        have hLU : L_chain d lam' ≤ U_chain d lam' - W := by
          rw [hL_eq, hU_eq]; nlinarith
        set Ttar := max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2))
        have hTlo : L_chain d lam' ≤ Ttar := le_max_left _ _
        have hThi : Ttar ≤ U_chain d lam' - W := max_le hLU (min_le_left _ _)
        constructor
        · rw [le_div_iff₀ hSpos]; linarith [hL_eq]
        · rw [div_le_iff₀ hSpos]; linarith [hU_eq]
    let M : ChainModel n :=
      { root := 1 / 2
        edges := fun k =>
          if k.1 + 1 < d then ⟨c, c + lam'⟩
          else if k.1 = d - 1 then ⟨lam', 1 - lam'⟩
          else ⟨1 / 3, 2 / 3⟩ }
    have hMint : InteriorModel lam M := by
      refine ⟨by change lam < 1 / 2; linarith, by change 1 / 2 < 1 - lam; linarith, fun k => ?_⟩
      dsimp only [M]
      split_ifs with h1 h2
      · refine ⟨by linarith [hc_bounds.1], by linarith [hc_bounds.2],
          by linarith [hc_bounds.1], by linarith [hc_bounds.2], ?_⟩
        rw [show (c + lam') - c = lam' by ring, abs_of_pos hlam'0]; exact hlam_gt
      · refine ⟨hlam_gt, by linarith, by linarith, by linarith, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
      · refine ⟨h3, by linarith, by linarith, by linarith, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hAB := transfer_uniform_chain M d (by omega) hd c lam' lam' (1 - lam') hlam'1.ne
      (fun k hk => by dsimp only [M]; simp [hk])
      (by
        dsimp only [M]
        have hnot : ¬ (d - 1 + 1 < d) := by omega
        rw [if_neg hnot, if_pos rfl])
    have hstrad : transA M d hd < U.threshold ∧ U.threshold < transA M d hd + transB M d hd := by
      rw [hAB.2, hAB.1]
      by_cases hd_eq : d = 1
      · subst hd_eq
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_div, zero_add, one_mul]
        have hL1 : L_chain 1 lam' = lam' := by
          unfold L_chain; field_simp [show 1 - lam' ≠ 0 by linarith]
        have hU1 : U_chain 1 lam' = 1 - lam' := by unfold U_chain; rw [hL1]
        exact ⟨by linarith, by linarith⟩
      · have hSpos : 0 < (1 - lam' ^ (d - 1)) / (1 - lam') := by
          have hpow : lam' ^ (d - 1) < 1 := pow_lt_one₀ hlam'0.le hlam'1 (by omega)
          exact div_pos (by linarith) (by linarith)
        have hT0_eq : c * (1 - lam' ^ (d - 1)) / (1 - lam') + lam' ^ (d - 1) * lam' =
            max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2)) := by
          have hc_eq : c = (max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2)) -
              lam' ^ d) / ((1 - lam' ^ (d - 1)) / (1 - lam')) := by
            unfold c; simp [hd_eq]
          rw [hc_eq, ← hpow_d]
          have hrew : (max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2)) - lam' ^ d) /
              ((1 - lam' ^ (d - 1)) / (1 - lam')) * (1 - lam' ^ (d - 1)) / (1 - lam') =
              (max (L_chain d lam') (min (U_chain d lam' - W) (U.threshold - W / 2)) - lam' ^ d) /
              ((1 - lam' ^ (d - 1)) / (1 - lam')) * ((1 - lam' ^ (d - 1)) / (1 - lam')) := by ring
          rw [hrew, div_mul_cancel₀ _ hSpos.ne']; ring
        have hT1_eq : c * (1 - lam' ^ (d - 1)) / (1 - lam') + lam' ^ (d - 1) * (1 - lam') =
            (c * (1 - lam' ^ (d - 1)) / (1 - lam') + lam' ^ (d - 1) * lam') + W := by
          unfold W; ring
        rw [hT1_eq, hT0_eq]
        constructor
        · apply max_lt hL'
          exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
        · rcases le_or_gt (U.threshold - W / 2) (U_chain d lam' - W) with hmin | hmin
          · rw [min_eq_right hmin]
            have : U.threshold - W / 2 ≤ max (L_chain d lam') (U.threshold - W / 2) := le_max_right _ _
            linarith
          · rw [min_eq_left hmin.le]
            have : U_chain d lam' - W ≤ max (L_chain d lam') (U_chain d lam' - W) := le_max_right _ _
            linarith
    exact ⟨M, hMint, mul_neg_of_neg_of_pos (by unfold shiftedAlpha; linarith [hstrad.1])
      (by unfold shiftedBeta; linarith [hstrad.2])⟩

/-- Exact Feasibility Theorem 3B (Lower Same-Side Chamber):
For ALL `1 ≤ d ≤ n` and `λ ∈ (0, 1/3)`, `LowerOpen` is nonempty (contains an interior model)
IF AND ONLY IF `M_d^-(λ) < t`. -/
theorem lower_feasible_iff {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) (U : Utility) :
    (∃ M : ChainModel n, InteriorModel lam M ∧ LowerOpen M d hd U) ↔
      M_minus d lam < U.threshold := by
  constructor
  · rintro ⟨M, hMint, hLo⟩
    have hex := downstreamTransfer_extremal_bounds h0.le (by linarith) hMint.valid d hd
    have hmax : max (transA M d hd) (transA M d hd + transB M d hd) < U.threshold :=
      max_lt (by unfold LowerOpen shiftedAlpha at hLo; linarith [hLo.1])
        (by unfold LowerOpen shiftedBeta at hLo; linarith [hLo.2])
    linarith [hex.1]
  · intro hMt
    obtain ⟨lam', hlam_gt, hlam_lt, hM'⟩ := exists_tighter_lam_Mminus d h0 h3 hMt
    have hlam'0 : 0 < lam' := lt_trans h0 hlam_gt
    have hlam'1 : lam' < 1 := by linarith
    have hpow_d : lam' ^ d = lam' ^ (d - 1) * lam' := by
      have hd_rew : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_rew, pow_succ]
    let M : ChainModel n :=
      { root := 1 / 2
        edges := fun k => if k.1 < d then ⟨lam', 2 * lam'⟩ else ⟨1 / 3, 2 / 3⟩ }
    have hMint : InteriorModel lam M := by
      refine ⟨by change lam < 1 / 2; linarith, by change 1 / 2 < 1 - lam; linarith, fun k => ?_⟩
      dsimp only [M]
      split_ifs
      · refine ⟨hlam_gt, by linarith, by linarith, by linarith, ?_⟩
        rw [show 2 * lam' - lam' = lam' by ring, abs_of_pos hlam'0]; exact hlam_gt
      · refine ⟨h3, by linarith, by linarith, by linarith, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hAB := transfer_uniform_chain M d (by omega) hd lam' lam' lam' (2 * lam') hlam'1.ne
      (fun k hk => by dsimp only [M]; simp only [show k.1 < d by omega, ↓reduceIte]; congr 1; ring)
      (by dsimp only [M]; simp [show d - 1 < d by omega])
    have hT0_eq : transA M d hd = L_chain d lam' := by
      rw [hAB.1]; unfold L_chain; rw [hpow_d]
      field_simp [show 1 - lam' ≠ 0 by linarith]; ring
    have hT1_eq : transA M d hd + transB M d hd = M_minus d lam' := by
      rw [hAB.2]; unfold M_minus L_chain; rw [hpow_d]
      field_simp [show 1 - lam' ≠ 0 by linarith]; ring
    refine ⟨M, hMint, ?_, ?_⟩
    · unfold shiftedAlpha; rw [hT0_eq]
      have : L_chain d lam' < M_minus d lam' := by
        unfold M_minus; linarith [pow_pos hlam'0 d]
      linarith
    · unfold shiftedBeta; rw [hT1_eq]; linarith

/-- Exact Feasibility Theorem 3C (Upper Same-Side Chamber):
For ALL `1 ≤ d ≤ n` and `λ ∈ (0, 1/3)`, `UpperOpen` is nonempty (contains an interior model)
IF AND ONLY IF `t < M_d^+(λ)`. -/
theorem upper_feasible_iff {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) (U : Utility) :
    (∃ M : ChainModel n, InteriorModel lam M ∧ UpperOpen M d hd U) ↔
      U.threshold < M_plus d lam := by
  constructor
  · rintro ⟨M, hMint, hUp⟩
    have hex := downstreamTransfer_extremal_bounds h0.le (by linarith) hMint.valid d hd
    have hmin : U.threshold < min (transA M d hd) (transA M d hd + transB M d hd) :=
      lt_min (by unfold UpperOpen shiftedAlpha at hUp; linarith [hUp.1])
        (by unfold UpperOpen shiftedBeta at hUp; linarith [hUp.2])
    linarith [hex.2]
  · intro hMt
    have hMt' : M_minus d lam < 1 - U.threshold := by unfold M_plus at hMt; linarith
    obtain ⟨lam', hlam_gt, hlam_lt, hM'⟩ := exists_tighter_lam_Mminus d h0 h3 hMt'
    have hlam'0 : 0 < lam' := lt_trans h0 hlam_gt
    have hlam'1 : lam' < 1 := by linarith
    have hpow_d : lam' ^ d = lam' ^ (d - 1) * lam' := by
      have hd_rew : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_rew, pow_succ]
    let M : ChainModel n :=
      { root := 1 / 2
        edges := fun k => if k.1 < d then ⟨1 - 2 * lam', 1 - lam'⟩ else ⟨1 / 3, 2 / 3⟩ }
    have hMint : InteriorModel lam M := by
      refine ⟨by change lam < 1 / 2; linarith, by change 1 / 2 < 1 - lam; linarith, fun k => ?_⟩
      dsimp only [M]
      split_ifs
      · refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
        rw [show (1 - lam') - (1 - 2 * lam') = lam' by ring, abs_of_pos hlam'0]; exact hlam_gt
      · refine ⟨h3, by linarith, by linarith, by linarith, ?_⟩
        rw [abs_of_pos (by linarith)]; linarith
    have hAB := transfer_uniform_chain M d (by omega) hd (1 - 2 * lam') lam' (1 - 2 * lam') (1 - lam') hlam'1.ne
      (fun k hk => by
        dsimp only [M]; simp only [show k.1 < d by omega, ↓reduceIte]; congr 1; ring)
      (by dsimp only [M]; simp [show d - 1 < d by omega])
    have hT0_eq : transA M d hd = M_plus d lam' := by
      rw [hAB.1]; unfold M_plus M_minus L_chain; rw [hpow_d]
      field_simp [show 1 - lam' ≠ 0 by linarith]; ring
    have hT1_eq : transA M d hd + transB M d hd = U_chain d lam' := by
      rw [hAB.2]; unfold U_chain L_chain; rw [hpow_d]
      field_simp [show 1 - lam' ≠ 0 by linarith]; ring
    refine ⟨M, hMint, ?_, ?_⟩
    · unfold shiftedAlpha; rw [hT0_eq]; unfold M_plus; linarith
    · unfold shiftedBeta; rw [hT1_eq]; unfold U_chain
      have : L_chain d lam' < M_minus d lam' := by
        unfold M_minus; linarith [pow_pos hlam'0 d]
      linarith

/-- Coordinate map from `ℝ^(2n+1)` to `ChainModel n`:
coord `0` is `root`, coord `2k+1` is `(edges k).a`, coord `2k+2` is `(edges k).b`. -/
def ofCoords {n : ℕ} (θ : Fin (2 * n + 1) → ℝ) : ChainModel n where
  root := θ ⟨0, by omega⟩
  edges := fun k => ⟨θ ⟨2 * k.1 + 1, by omega⟩, θ ⟨2 * k.1 + 2, by omega⟩⟩

/-- Inverse coordinate map from `ChainModel n` to `ℝ^(2n+1)`. -/
def toCoords {n : ℕ} (M : ChainModel n) : Fin (2 * n + 1) → ℝ := fun i =>
  if h0 : i.1 = 0 then M.root
  else if (i.1 - 1) % 2 = 0 then (M.edges ⟨(i.1 - 1) / 2, by omega⟩).a
  else (M.edges ⟨(i.1 - 1) / 2, by omega⟩).b

lemma ofCoords_toCoords {n : ℕ} (M : ChainModel n) : ofCoords (toCoords M) = M := by
  cases M with
  | mk root edges =>
    unfold ofCoords toCoords
    congr 1
    funext k
    have h1 : 2 * k.1 + 1 ≠ 0 := by omega
    have h2 : 2 * k.1 + 2 ≠ 0 := by omega
    have hm1 : (2 * k.1 + 1 - 1) % 2 = 0 := by omega
    have hm2 : (2 * k.1 + 2 - 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * k.1 + 1 - 1) / 2 = k.1 := by omega
    have hd2 : (2 * k.1 + 2 - 1) / 2 = k.1 := by omega
    simp only [h1, h2, ↓reduceDIte, hm1, hm2, ↓reduceIte, hd1, hd2, Fin.eta]

lemma continuous_partialTransfer {n : ℕ} :
    ∀ (k₁ k₂ : ℕ) (h12 : k₁ ≤ k₂) (h2n : k₂ ≤ n) {f : (Fin (2 * n + 1) → ℝ) → ℝ},
      Continuous f → Continuous (fun θ => partialTransfer (ofCoords θ) k₁ k₂ h12 h2n (f θ))
  | k₁, k₂, h12, h2n, f, hf => by
    by_cases h : k₁ < k₂
    · have hrew : (fun θ => partialTransfer (ofCoords θ) k₁ k₂ h12 h2n (f θ)) =
          fun θ => partialTransfer (ofCoords θ) k₁ (k₂ - 1) (by omega) (by omega)
            (evalEdge ((ofCoords θ).edges ⟨k₂ - 1, by omega⟩) (f θ)) := by
        funext θ; conv_lhs => unfold partialTransfer
        simp only [h, ↓reduceDIte]
      rw [hrew]
      apply continuous_partialTransfer k₁ (k₂ - 1) (by omega) (by omega)
      unfold evalEdge ofCoords
      exact ((continuous_const.sub hf).mul (continuous_apply _)).add
        (hf.mul (continuous_apply _))
    · have heq : k₁ = k₂ := Nat.le_antisymm h12 (Nat.not_lt.mp h)
      subst heq
      simpa [partialTransfer_refl] using hf
termination_by k₁ k₂ _ _ _ _ => k₂ - k₁

lemma continuous_transA {n : ℕ} (d : ℕ) (hd : d ≤ n) :
    Continuous (fun θ : Fin (2 * n + 1) → ℝ => transA (ofCoords θ) d hd) := by
  have hrew : (fun θ : Fin (2 * n + 1) → ℝ => transA (ofCoords θ) d hd) =
      fun θ => partialTransfer (ofCoords θ) 0 d (Nat.zero_le d) hd 0 := by
    funext θ; unfold transA; rw [partialTransfer_zero_eq]
  rw [hrew]; exact continuous_partialTransfer 0 d (Nat.zero_le d) hd continuous_const

lemma continuous_transB {n : ℕ} (d : ℕ) (hd : d ≤ n) :
    Continuous (fun θ : Fin (2 * n + 1) → ℝ => transB (ofCoords θ) d hd) := by
  have hrew : (fun θ : Fin (2 * n + 1) → ℝ => transB (ofCoords θ) d hd) =
      fun θ => partialTransfer (ofCoords θ) 0 d (Nat.zero_le d) hd 1 -
        partialTransfer (ofCoords θ) 0 d (Nat.zero_le d) hd 0 := by
    funext θ; unfold transB; rw [partialTransfer_zero_eq, partialTransfer_zero_eq]
  rw [hrew]
  exact (continuous_partialTransfer 0 d (Nat.zero_le d) hd continuous_const).sub
    (continuous_partialTransfer 0 d (Nat.zero_le d) hd continuous_const)

lemma continuous_upstreamVal (n : ℕ) (k : ℕ) (hk : k ≤ n) :
    Continuous (fun θ : Fin (2 * n + 1) → ℝ => upstreamVal (ofCoords θ) k hk) := by
  induction hrem : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst k
    have hrew : (fun θ : Fin (2 * n + 1) → ℝ => upstreamVal (ofCoords θ) n le_rfl) =
        fun θ => θ ⟨0, by omega⟩ := by
      funext θ; rw [upstreamVal_top]; rfl
    rw [hrew]; exact continuous_apply _
  | succ r ih =>
    have h : k < n := by omega
    have hrew : (fun θ : Fin (2 * n + 1) → ℝ => upstreamVal (ofCoords θ) k hk) =
        fun θ => evalEdge ((ofCoords θ).edges ⟨k, h⟩) (upstreamVal (ofCoords θ) (k + 1) h) := by
      funext θ; exact upstreamVal_step (ofCoords θ) k h
    rw [hrew]
    have hc := ih (k + 1) h (by omega)
    unfold evalEdge ofCoords
    exact ((continuous_const.sub hc).mul (continuous_apply _)).add (hc.mul (continuous_apply _))

lemma isOpen_interiorModel {n : ℕ} (lam : ℝ) :
    IsOpen {θ : Fin (2 * n + 1) → ℝ | InteriorModel lam (ofCoords θ)} := by
  have hrew : {θ : Fin (2 * n + 1) → ℝ | InteriorModel lam (ofCoords θ)} =
      {θ | lam < θ ⟨0, by omega⟩} ∩ {θ | θ ⟨0, by omega⟩ < 1 - lam} ∩
      ⋂ k : Fin n,
        ({θ | lam < θ ⟨2 * k.1 + 1, by omega⟩} ∩ {θ | θ ⟨2 * k.1 + 1, by omega⟩ < 1 - lam} ∩
         {θ | lam < θ ⟨2 * k.1 + 2, by omega⟩} ∩ {θ | θ ⟨2 * k.1 + 2, by omega⟩ < 1 - lam} ∩
         {θ | lam < |θ ⟨2 * k.1 + 2, by omega⟩ - θ ⟨2 * k.1 + 1, by omega⟩|}) := by
    ext θ; simp [InteriorModel, InteriorEdge, ofCoords, and_assoc]
  rw [hrew]
  refine ((isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _) continuous_const)).inter (isOpen_iInter_of_finite fun k => ?_)
  have habs_cont : Continuous (fun θ : Fin (2 * n + 1) → ℝ =>
      |θ ⟨2 * k.1 + 2, by omega⟩ - θ ⟨2 * k.1 + 1, by omega⟩|) := by fun_prop
  exact ((((isOpen_lt continuous_const (continuous_apply _)).inter
    (isOpen_lt (continuous_apply _) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_apply _))).inter
    (isOpen_lt (continuous_apply _) continuous_const)).inter
    (isOpen_lt continuous_const habs_cont)

/-- Measure Theorem 4A (Positive Lebesgue Measure of Every Feasible Chamber):
In `(2n + 1)`-dimensional parameter space `ℝ^(2n+1)`, for `1 ≤ d ≤ n` and `λ ∈ (0, 1/3)`:
1. Straddling chamber has positive Lebesgue measure iff `L_d(λ) < t < U_d(λ)`.
2. Lower same-side chamber has positive Lebesgue measure iff `M_d^-(λ) < t`.
3. Upper same-side chamber has positive Lebesgue measure iff `t < M_d^+(λ)`. -/
theorem volume_chambers_pos {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) (U : Utility) :
    (L_chain d lam < U.threshold ∧ U.threshold < U_chain d lam →
      0 < volume {θ : Fin (2 * n + 1) → ℝ |
        ValidModel lam (ofCoords θ) ∧ Straddling (ofCoords θ) d hd U}) ∧
    (M_minus d lam < U.threshold →
      0 < volume {θ : Fin (2 * n + 1) → ℝ |
        ValidModel lam (ofCoords θ) ∧ LowerOpen (ofCoords θ) d hd U}) ∧
    (U.threshold < M_plus d lam →
      0 < volume {θ : Fin (2 * n + 1) → ℝ |
        ValidModel lam (ofCoords θ) ∧ UpperOpen (ofCoords θ) d hd U}) := by
  have hcα : Continuous (fun θ : Fin (2 * n + 1) → ℝ => shiftedAlpha (ofCoords θ) d hd U) :=
    (continuous_transA d hd).sub continuous_const
  have hcβ : Continuous (fun θ : Fin (2 * n + 1) → ℝ => shiftedBeta (ofCoords θ) d hd U) :=
    ((continuous_transA d hd).add (continuous_transB d hd)).sub continuous_const
  refine ⟨?_, ?_, ?_⟩
  · intro hLU
    obtain ⟨M, hMint, hS⟩ := (straddling_feasible_iff h0 h3 d hd1 hd U).mpr hLU
    have hopen : IsOpen {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ Straddling (ofCoords θ) d hd U} :=
      (isOpen_interiorModel lam).inter (isOpen_lt (hcα.mul hcβ) continuous_const)
    have hne : {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ Straddling (ofCoords θ) d hd U}.Nonempty :=
      ⟨toCoords M, by
        change InteriorModel lam (ofCoords (toCoords M)) ∧ Straddling (ofCoords (toCoords M)) d hd U
        rw [ofCoords_toCoords]; exact ⟨hMint, hS⟩⟩
    have hpos : 0 < volume {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ Straddling (ofCoords θ) d hd U} :=
      hopen.measure_pos volume hne
    exact lt_of_lt_of_le hpos (measure_mono fun θ hθ => ⟨hθ.1.valid, hθ.2⟩)
  · intro hM
    obtain ⟨M, hMint, hLo⟩ := (lower_feasible_iff h0 h3 d hd1 hd U).mpr hM
    have hopen : IsOpen {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ LowerOpen (ofCoords θ) d hd U} :=
      (isOpen_interiorModel lam).inter
        ((isOpen_lt hcα continuous_const).inter (isOpen_lt hcβ continuous_const))
    have hne : {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ LowerOpen (ofCoords θ) d hd U}.Nonempty :=
      ⟨toCoords M, by
        change InteriorModel lam (ofCoords (toCoords M)) ∧ LowerOpen (ofCoords (toCoords M)) d hd U
        rw [ofCoords_toCoords]; exact ⟨hMint, hLo⟩⟩
    have hpos := hopen.measure_pos volume hne
    exact lt_of_lt_of_le hpos (measure_mono fun θ hθ => ⟨hθ.1.valid, hθ.2⟩)
  · intro hM
    obtain ⟨M, hMint, hUp⟩ := (upper_feasible_iff h0 h3 d hd1 hd U).mpr hM
    have hopen : IsOpen {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ UpperOpen (ofCoords θ) d hd U} :=
      (isOpen_interiorModel lam).inter
        ((isOpen_lt continuous_const hcα).inter (isOpen_lt continuous_const hcβ))
    have hne : {θ : Fin (2 * n + 1) → ℝ |
        InteriorModel lam (ofCoords θ) ∧ UpperOpen (ofCoords θ) d hd U}.Nonempty :=
      ⟨toCoords M, by
        change InteriorModel lam (ofCoords (toCoords M)) ∧ UpperOpen (ofCoords (toCoords M)) d hd U
        rw [ofCoords_toCoords]; exact ⟨hMint, hUp⟩⟩
    have hpos := hopen.measure_pos volume hne
    exact lt_of_lt_of_le hpos (measure_mono fun θ hθ => ⟨hθ.1.valid, hθ.2⟩)

/-- General Fubini measure-zero lemma: the graph `{θ : Fin (m+1) → ℝ | θ i = g (i.removeNth θ)}`
of ANY measurable function `g : (Fin m → ℝ) → ℝ` has `(m + 1)`-dimensional Lebesgue measure zero. -/
lemma volume_coord_graph_eq_zero {m : ℕ} (i : Fin (m + 1))
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    volume {θ : Fin (m + 1) → ℝ | θ i = g (i.removeNth θ)} = 0 := by
  let e : (Fin (m + 1) → ℝ) ≃ᵐ (Fin m → ℝ) × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans (MeasurableEquiv.prodComm)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ => ℝ) i)
  let S : Set ((Fin m → ℝ) × ℝ) := {p | p.2 = g p.1}
  have hSm : MeasurableSet S := measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  have hpre : e ⁻¹' S = {θ : Fin (m + 1) → ℝ | θ i = g (i.removeNth θ)} := by
    ext θ; simp [e, S, MeasurableEquiv.prodComm]
  rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply hSm]
  have hslice : ∀ x : Fin m → ℝ, volume (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' S = {g x} := by ext y; simp [S]
    rw [this, Real.volume_singleton]
  simp [hslice]

private lemma continuous_insertNth_zero {m : ℕ} (i : Fin (m + 1)) :
    Continuous (fun x : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) x) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst j
    have hrew : (fun x : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) x i) =
        fun _ => 0 := by
      funext x; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 x
    rw [hrew]; exact continuous_const
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj
    rw [← hr]
    have hrew : (fun x : Fin m → ℝ =>
        Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) x (i.succAbove r)) = fun x => x r := by
      funext x; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 x r
    rw [hrew]; exact continuous_apply r

private lemma transA_one {n : ℕ} (M : ChainModel n) (h1 : 1 ≤ n) :
    transA M 1 h1 = (M.edges ⟨0, h1⟩).a := by
  simp only [transA, downstreamTransfer, evalEdge]; ring

private lemma transB_one {n : ℕ} (M : ChainModel n) (h1 : 1 ≤ n) :
    transB M 1 h1 = (M.edges ⟨0, h1⟩).b - (M.edges ⟨0, h1⟩).a := by
  simp only [transB, downstreamTransfer, evalEdge]; ring

/-- Measure Theorem 4B (Lebesgue-Null Exceptional Locus):
For EVERY `n`, `d ≤ n`, `λ ∈ (0, 1/3)`, and valid utility `U`, the entire excluded set inside
`ValidModel lam` — consisting of all `(M1)`/`(M4)` boundaries, both chamber-boundary hypersurfaces
`A = t` and `A + B = t`, and (for `n ≥ 1`) the marginal-tie hypersurface `P_M(C_1 = 1) = t` —
has `(2n + 1)`-dimensional Lebesgue measure ZERO. -/
theorem volume_exceptional_zero {n : ℕ} {lam : ℝ} (h0 : 0 < lam)
    (d : ℕ) (hd : d ≤ n) {U : Utility} (hU : ValidUtility lam U) :
    volume {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧
      (¬InteriorModel lam (ofCoords θ) ∨
       shiftedAlpha (ofCoords θ) d hd U = 0 ∨
       shiftedBeta (ofCoords θ) d hd U = 0 ∨
       (1 ≤ n ∧ upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold))} = 0 := by
  -- Helper: any hyperplane `{θ | θ i = c}` has volume 0.
  have hconst : ∀ (i : Fin (2 * n + 1)) (c : ℝ),
      volume {θ : Fin (2 * n + 1) → ℝ | θ i = c} = 0 := fun i c =>
    volume_coord_graph_eq_zero i (g := fun _ => c) measurable_const
  -- Helper: `{θ | θ i₂ - θ i₁ = c}` with `i₁ ≠ i₂` has volume 0.
  have hdiff : ∀ (i₁ i₂ : Fin (2 * n + 1)) (hne : i₁ ≠ i₂) (c : ℝ),
      volume {θ : Fin (2 * n + 1) → ℝ | θ i₂ - θ i₁ = c} = 0 := by
    intro i₁ i₂ hne c
    -- Express `i₁ = i₂.succAbove j₁` for some `j₁ : Fin (2 * n)`.
    obtain ⟨j₁, hj₁⟩ := Fin.exists_succAbove_eq hne
    have hrew : {θ : Fin (2 * n + 1) → ℝ | θ i₂ - θ i₁ = c} =
        {θ : Fin (2 * n + 1) → ℝ | θ i₂ = i₂.removeNth θ j₁ + c} := by
      ext θ; simp only [Set.mem_ofPred_eq, Fin.removeNth, hj₁]; constructor <;> intro h <;> linarith
    rw [hrew]
    exact volume_coord_graph_eq_zero i₂ (g := fun x => x j₁ + c)
      ((measurable_pi_apply j₁).add measurable_const)
  -- Helper: for `n ≥ 1`, any set `{θ | ValidModel lam (ofCoords θ) ∧ evalEdge (edges 0) (y θ) = t}`
  -- where `y θ` depends only on coords `≠ 1` and satisfies `y θ ≤ 1 - lam` has volume 0!
  have hedge0_graph : ∀ (h1n : 1 ≤ n) (y : (Fin (2 * n) → ℝ) → ℝ) (hy_meas : Measurable y),
      let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
      let i2 : Fin (2 * n + 1) := ⟨2, by omega⟩
      volume {θ : Fin (2 * n + 1) → ℝ |
        y (i1.removeNth θ) ≤ 1 - lam ∧
        (1 - y (i1.removeNth θ)) * θ i1 + y (i1.removeNth θ) * θ i2 = U.threshold} = 0 := by
    intro h1n y hy_meas
    let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
    let i2 : Fin (2 * n + 1) := ⟨2, by omega⟩
    have hne12 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
    obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq hne12
    have hsub : {θ : Fin (2 * n + 1) → ℝ |
        y (i1.removeNth θ) ≤ 1 - lam ∧
        (1 - y (i1.removeNth θ)) * θ i1 + y (i1.removeNth θ) * θ i2 = U.threshold} ⊆
        {θ : Fin (2 * n + 1) → ℝ |
          θ i1 = (U.threshold - y (i1.removeNth θ) * (i1.removeNth θ j2)) /
            (1 - y (i1.removeNth θ))} := by
      intro θ ⟨hyle, heq⟩
      simp only [Set.mem_ofPred_eq, Fin.removeNth, hj2]
      have hden : 1 - y (i1.removeNth θ) ≠ 0 := by linarith
      rw [eq_div_iff hden]
      change θ i1 * (1 - y (i1.removeNth θ)) = U.threshold - y (i1.removeNth θ) * θ i2
      linarith
    refine measure_mono_null hsub
      (volume_coord_graph_eq_zero i1
        (g := fun x => (U.threshold - y x * x j2) / (1 - y x)) ?_)
    exact (measurable_const.sub (hy_meas.mul (measurable_pi_apply j2))).div
      (measurable_const.sub hy_meas)
  -- Split into 4 null pieces via `measure_union_null`:
  -- Piece 1: boundary of `ValidModel lam` (`¬InteriorModel lam`).
  have hP1 : volume {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧ ¬InteriorModel lam (ofCoords θ)} = 0 := by
    have hsub : {θ : Fin (2 * n + 1) → ℝ |
        ValidModel lam (ofCoords θ) ∧ ¬InteriorModel lam (ofCoords θ)} ⊆
        ({θ | θ ⟨0, by omega⟩ = lam} ∪ {θ | θ ⟨0, by omega⟩ = 1 - lam}) ∪
        ⋃ k : Fin n,
          ({θ | θ ⟨2 * k.1 + 1, by omega⟩ = lam} ∪ {θ | θ ⟨2 * k.1 + 1, by omega⟩ = 1 - lam} ∪
           {θ | θ ⟨2 * k.1 + 2, by omega⟩ = lam} ∪ {θ | θ ⟨2 * k.1 + 2, by omega⟩ = 1 - lam} ∪
           {θ | θ ⟨2 * k.1 + 2, by omega⟩ - θ ⟨2 * k.1 + 1, by omega⟩ = lam} ∪
           {θ | θ ⟨2 * k.1 + 2, by omega⟩ - θ ⟨2 * k.1 + 1, by omega⟩ = -lam}) := by
      intro θ ⟨hV, hnotI⟩
      by_contra hnot
      apply hnotI
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
      refine ⟨lt_of_le_of_ne hV.1 (Ne.symm hnot.1.1), lt_of_le_of_ne hV.2.1 hnot.1.2, fun k => ?_⟩
      have hk := hV.2.2 k
      have hnk := hnot.2 k
      refine ⟨lt_of_le_of_ne hk.1 (Ne.symm hnk.1.1.1.1.1),
        lt_of_le_of_ne hk.2.1 hnk.1.1.1.1.2,
        lt_of_le_of_ne hk.2.2.1 (Ne.symm hnk.1.1.1.2),
        lt_of_le_of_ne hk.2.2.2.1 hnk.1.1.2, ?_⟩
      refine lt_of_le_of_ne hk.2.2.2.2 fun heq => ?_
      rcases eq_or_eq_neg_of_abs_eq heq.symm with hp | hm
      · exact hnk.1.2 hp
      · exact hnk.2 hm
    refine measure_mono_null hsub (measure_union_null
      (measure_union_null (hconst _ _) (hconst _ _)) (measure_iUnion_null fun k => ?_))
    have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * k.1 + 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (hconst _ _) (hconst _ _)) (hconst _ _)) (hconst _ _))
      (hdiff _ _ hne lam)) (hdiff _ _ hne (-lam))
  -- Piece 2: `shiftedAlpha = 0` (`transA = t`).
  have hP2 : volume {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧ shiftedAlpha (ofCoords θ) d hd U = 0} = 0 := by
    by_cases hd0 : d = 0
    · subst hd0
      have ht := hU.threshold_bounds h0
      have hempty : {θ : Fin (2 * n + 1) → ℝ |
          ValidModel lam (ofCoords θ) ∧ shiftedAlpha (ofCoords θ) 0 hd U = 0} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; unfold shiftedAlpha; rw [transA_zero]; linarith [ht.2.2.1]
      rw [hempty, measure_empty]
    · have h1n : 1 ≤ n := by omega
      by_cases hd1 : d = 1
      · subst hd1
        have hsub : {θ : Fin (2 * n + 1) → ℝ |
            ValidModel lam (ofCoords θ) ∧ shiftedAlpha (ofCoords θ) 1 hd U = 0} ⊆
            {θ : Fin (2 * n + 1) → ℝ | θ ⟨1, by omega⟩ = U.threshold} := by
          intro θ ⟨_, hα⟩
          unfold shiftedAlpha at hα
          rw [transA_one] at hα
          change θ ⟨1, by omega⟩ - U.threshold = 0 at hα
          change θ ⟨1, by omega⟩ = U.threshold; linarith
        exact measure_mono_null hsub (hconst ⟨1, by omega⟩ U.threshold)
      · have hd2 : 2 ≤ d := by omega
        let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
        let y : (Fin (2 * n) → ℝ) → ℝ :=
          fun x => partialTransfer (ofCoords (i1.insertNth 0 x)) 1 d (by omega) hd 0
        have hy_meas : Measurable y := by
          have hc : Continuous y :=
            (continuous_partialTransfer 1 d (by omega) hd continuous_const).comp
              (continuous_insertNth_zero i1)
          exact hc.measurable
        have hsub : {θ : Fin (2 * n + 1) → ℝ |
            ValidModel lam (ofCoords θ) ∧ shiftedAlpha (ofCoords θ) d hd U = 0} ⊆
            {θ : Fin (2 * n + 1) → ℝ |
              y (i1.removeNth θ) ≤ 1 - lam ∧
              (1 - y (i1.removeNth θ)) * θ i1 + y (i1.removeNth θ) * θ ⟨2, by omega⟩ = U.threshold} := by
          intro θ ⟨hV, hα⟩
          have hy_eq : y (i1.removeNth θ) = partialTransfer (ofCoords θ) 1 d (by omega) hd 0 := by
            unfold y
            refine partialTransfer_eq_of_edges_agree (ofCoords θ)
              (ofCoords (i1.insertNth 0 (i1.removeNth θ))) 1 d (by omega) hd (fun j hj _ => ?_) 0
            unfold ofCoords
            have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have hne2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have h1 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 1, by omega⟩ =
                θ ⟨2 * j.1 + 1, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne1
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            have h2 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 2, by omega⟩ =
                θ ⟨2 * j.1 + 2, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne2
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            dsimp only; rw [h1, h2]
          have hyle : y (i1.removeNth θ) ≤ 1 - lam := by
            rw [hy_eq]
            have htail : ∀ (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (z : ℝ), 0 ≤ z → z ≤ 1 →
                partialTransfer (ofCoords θ) 1 k hk hkn z ≤ 1 - lam ∨ k = 1 := by
              intro k hk hkn z hz0 hz1
              induction k generalizing z with
              | zero => omega
              | succ m ih =>
                by_cases hm0 : m = 0
                · exact Or.inr (by omega)
                · left
                  conv_lhs => unfold partialTransfer
                  have hlt : 1 < m + 1 := by omega
                  simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel]
                  have he := hV.2.2 ⟨m, hkn⟩
                  have hez0 : 0 ≤ evalEdge ((ofCoords θ).edges ⟨m, hkn⟩) z := by
                    unfold evalEdge; nlinarith [he.1, he.2.2.1]
                  have hez1 : evalEdge ((ofCoords θ).edges ⟨m, hkn⟩) z ≤ 1 - lam := by
                    unfold evalEdge; nlinarith [he.2.1, he.2.2.2.1]
                  rcases ih (by omega) (by omega) _ hez0 (by linarith) with hle | hm1
                  · exact hle
                  · subst hm1; rw [partialTransfer_refl]; exact hez1
            rcases htail d (by omega) hd 0 le_rfl zero_le_one with hle | hd1'
            · exact hle
            · omega
          refine ⟨hyle, ?_⟩
          rw [hy_eq]
          have hA : transA (ofCoords θ) d hd =
              (1 - partialTransfer (ofCoords θ) 1 d (by omega) hd 0) * θ i1 +
              partialTransfer (ofCoords θ) 1 d (by omega) hd 0 * θ ⟨2, by omega⟩ := by
            unfold transA
            rw [← partialTransfer_zero_eq, ← partialTransfer_comp (ofCoords θ) 0 1 d (by omega) (by omega) hd 0]
            rw [partialTransfer_step_top (ofCoords θ) 0 0 le_rfl (by omega), partialTransfer_refl]
            rfl
          unfold shiftedAlpha at hα; linarith
        exact measure_mono_null hsub (hedge0_graph h1n y hy_meas)
  -- Piece 3: `shiftedBeta = 0` (`transA + transB = t`).
  have hP3 : volume {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧ shiftedBeta (ofCoords θ) d hd U = 0} = 0 := by
    by_cases hd0 : d = 0
    · subst hd0
      have ht := hU.threshold_bounds h0
      have hempty : {θ : Fin (2 * n + 1) → ℝ |
          ValidModel lam (ofCoords θ) ∧ shiftedBeta (ofCoords θ) 0 hd U = 0} = ∅ := by
        ext θ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _; unfold shiftedBeta; rw [transA_zero, transB_zero]; linarith [ht.2.2.2]
      rw [hempty, measure_empty]
    · have h1n : 1 ≤ n := by omega
      by_cases hd1 : d = 1
      · subst hd1
        have hsub : {θ : Fin (2 * n + 1) → ℝ |
            ValidModel lam (ofCoords θ) ∧ shiftedBeta (ofCoords θ) 1 hd U = 0} ⊆
            {θ : Fin (2 * n + 1) → ℝ | θ ⟨2, by omega⟩ = U.threshold} := by
          intro θ ⟨_, hβ⟩
          unfold shiftedBeta at hβ
          rw [transA_one, transB_one] at hβ
          change θ ⟨1, by omega⟩ + (θ ⟨2, by omega⟩ - θ ⟨1, by omega⟩) - U.threshold = 0 at hβ
          change θ ⟨2, by omega⟩ = U.threshold; linarith
        exact measure_mono_null hsub (hconst ⟨2, by omega⟩ U.threshold)
      · have hd2 : 2 ≤ d := by omega
        let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
        let y : (Fin (2 * n) → ℝ) → ℝ :=
          fun x => partialTransfer (ofCoords (i1.insertNth 0 x)) 1 d (by omega) hd 1
        have hy_meas : Measurable y := by
          have hc : Continuous y :=
            (continuous_partialTransfer 1 d (by omega) hd continuous_const).comp
              (continuous_insertNth_zero i1)
          exact hc.measurable
        have hsub : {θ : Fin (2 * n + 1) → ℝ |
            ValidModel lam (ofCoords θ) ∧ shiftedBeta (ofCoords θ) d hd U = 0} ⊆
            {θ : Fin (2 * n + 1) → ℝ |
              y (i1.removeNth θ) ≤ 1 - lam ∧
              (1 - y (i1.removeNth θ)) * θ i1 + y (i1.removeNth θ) * θ ⟨2, by omega⟩ = U.threshold} := by
          intro θ ⟨hV, hβ⟩
          have hy_eq : y (i1.removeNth θ) = partialTransfer (ofCoords θ) 1 d (by omega) hd 1 := by
            unfold y
            refine partialTransfer_eq_of_edges_agree (ofCoords θ)
              (ofCoords (i1.insertNth 0 (i1.removeNth θ))) 1 d (by omega) hd (fun j hj _ => ?_) 1
            unfold ofCoords
            have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have hne2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have h1 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 1, by omega⟩ =
                θ ⟨2 * j.1 + 1, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne1
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            have h2 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 2, by omega⟩ =
                θ ⟨2 * j.1 + 2, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne2
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            dsimp only; rw [h1, h2]
          have hyle : y (i1.removeNth θ) ≤ 1 - lam := by
            rw [hy_eq]
            have htail : ∀ (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (z : ℝ), 0 ≤ z → z ≤ 1 →
                partialTransfer (ofCoords θ) 1 k hk hkn z ≤ 1 - lam ∨ k = 1 := by
              intro k hk hkn z hz0 hz1
              induction k generalizing z with
              | zero => omega
              | succ m ih =>
                by_cases hm0 : m = 0
                · exact Or.inr (by omega)
                · left
                  conv_lhs => unfold partialTransfer
                  have hlt : 1 < m + 1 := by omega
                  simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel]
                  have he := hV.2.2 ⟨m, hkn⟩
                  have hez0 : 0 ≤ evalEdge ((ofCoords θ).edges ⟨m, hkn⟩) z := by
                    unfold evalEdge; nlinarith [he.1, he.2.2.1]
                  have hez1 : evalEdge ((ofCoords θ).edges ⟨m, hkn⟩) z ≤ 1 - lam := by
                    unfold evalEdge; nlinarith [he.2.1, he.2.2.2.1]
                  rcases ih (by omega) (by omega) _ hez0 (by linarith) with hle | hm1
                  · exact hle
                  · subst hm1; rw [partialTransfer_refl]; exact hez1
            rcases htail d (by omega) hd 1 zero_le_one le_rfl with hle | hd1'
            · exact hle
            · omega
          refine ⟨hyle, ?_⟩
          rw [hy_eq]
          have hAB : transA (ofCoords θ) d hd + transB (ofCoords θ) d hd =
              (1 - partialTransfer (ofCoords θ) 1 d (by omega) hd 1) * θ i1 +
              partialTransfer (ofCoords θ) 1 d (by omega) hd 1 * θ ⟨2, by omega⟩ := by
            have h1 : transA (ofCoords θ) d hd + transB (ofCoords θ) d hd =
                downstreamTransfer (ofCoords θ) d hd 1 := by rw [downstreamTransfer_affine]; ring
            rw [h1, ← partialTransfer_zero_eq,
              ← partialTransfer_comp (ofCoords θ) 0 1 d (by omega) (by omega) hd 1]
            rw [partialTransfer_step_top (ofCoords θ) 0 0 le_rfl (by omega), partialTransfer_refl]
            rfl
          unfold shiftedBeta at hβ; linarith
        exact measure_mono_null hsub (hedge0_graph h1n y hy_meas)
  -- Piece 4: `1 ≤ n ∧ P_M(C_1 = 1) = t`.
  have hP4 : volume {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧ 1 ≤ n ∧
      upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold} = 0 := by
    by_cases h1n : 1 ≤ n
    · let i1 : Fin (2 * n + 1) := ⟨1, by omega⟩
      let y : (Fin (2 * n) → ℝ) → ℝ :=
        fun x => upstreamVal (ofCoords (i1.insertNth 0 x)) 1 h1n
      have hy_meas : Measurable y :=
        ((continuous_upstreamVal n 1 h1n).comp (continuous_insertNth_zero i1)).measurable
      have hsub : {θ : Fin (2 * n + 1) → ℝ |
          ValidModel lam (ofCoords θ) ∧ 1 ≤ n ∧
          upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold} ⊆
          {θ : Fin (2 * n + 1) → ℝ |
            y (i1.removeNth θ) ≤ 1 - lam ∧
            (1 - y (i1.removeNth θ)) * θ i1 + y (i1.removeNth θ) * θ ⟨2, by omega⟩ = U.threshold} := by
        intro θ ⟨hV, _, hm⟩
        have hy_eq : y (i1.removeNth θ) = upstreamVal (ofCoords θ) 1 h1n := by
          unfold y
          refine upstreamVal_eq_of_upper_agree (ofCoords θ)
            (ofCoords (i1.insertNth 0 (i1.removeNth θ))) ?_ 1 h1n fun j hj => ?_
          · unfold ofCoords
            have hne0 : (⟨0, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne0
            rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
          · unfold ofCoords
            have hne1 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have hne2 : (⟨2 * j.1 + 2, by omega⟩ : Fin (2 * n + 1)) ≠ i1 := by
              intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
            have h1 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 1, by omega⟩ =
                θ ⟨2 * j.1 + 1, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne1
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            have h2 : i1.insertNth 0 (i1.removeNth θ) ⟨2 * j.1 + 2, by omega⟩ =
                θ ⟨2 * j.1 + 2, by omega⟩ := by
              obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne2
              rw [← hr, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            dsimp only; rw [h1, h2]
        refine ⟨by rw [hy_eq]; exact (upstreamVal_bounds h0.le hV 1 h1n).2, ?_⟩
        rw [hy_eq]
        rw [upstreamVal_step (ofCoords θ) 0 h1n] at hm
        exact hm
      exact measure_mono_null hsub (hedge0_graph h1n y hy_meas)
    · have hempty : {θ : Fin (2 * n + 1) → ℝ |
          ValidModel lam (ofCoords θ) ∧ 1 ≤ n ∧
          upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold} = ∅ := by
        ext θ; simp [h1n]
      rw [hempty, measure_empty]
  -- Combine all 4 pieces:
  have hsub_all : {θ : Fin (2 * n + 1) → ℝ |
      ValidModel lam (ofCoords θ) ∧
      (¬InteriorModel lam (ofCoords θ) ∨
       shiftedAlpha (ofCoords θ) d hd U = 0 ∨
       shiftedBeta (ofCoords θ) d hd U = 0 ∨
       (1 ≤ n ∧ upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold))} ⊆
      {θ | ValidModel lam (ofCoords θ) ∧ ¬InteriorModel lam (ofCoords θ)} ∪
      {θ | ValidModel lam (ofCoords θ) ∧ shiftedAlpha (ofCoords θ) d hd U = 0} ∪
      {θ | ValidModel lam (ofCoords θ) ∧ shiftedBeta (ofCoords θ) d hd U = 0} ∪
      {θ | ValidModel lam (ofCoords θ) ∧ 1 ≤ n ∧
        upstreamVal (ofCoords θ) 0 (Nat.zero_le n) = U.threshold} := by
    intro θ ⟨hV, hdisj⟩
    rcases hdisj with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inl ⟨hV, h1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hV, h2⟩))
    · exact Or.inl (Or.inr ⟨hV, h3⟩)
    · exact Or.inr ⟨hV, h4⟩
  exact measure_mono_null hsub_all
    (measure_union_null (measure_union_null (measure_union_null hP1 hP2) hP3) hP4)

/-! ## Section 5: Boundary Corner Pinning, Degenerate `λ = 1/3`, and Extreme Regimes -/

/-- Boundary Corner Theorem 5A: At `m = 2, j = 2` (`n = 1, d = 1`), `λ ∈ (0, 1/3)`,
and `t ∈ (λ, 2λ)`, the boundary corner model `(p_2, a_1, b_1) = (1/2, λ, 2λ)` has ALL THREE
table coordinates uniquely pinned in `I_0^{Σ_W}(M)`, proving the generic/interior qualifier
in the non-identifiability half cannot be dropped. -/
theorem corner_pinned_m2 {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    {U : Utility} (hU : ValidUtility lam U)
    (ht1 : lam < U.threshold) (ht2 : U.threshold < 2 * lam) :
    let M : ChainModel 1 := ⟨1 / 2, fun _ => ⟨lam, 2 * lam⟩⟩
    ValidModel lam M ∧
    ∀ M' : ChainModel 1, ValidModel lam M' → SharesOptimalPolicyThreeRat M M' 1 U →
      M'.root = M.root ∧ (M'.edges 0).a = lam ∧ (M'.edges 0).b = 2 * lam := by
  let M : ChainModel 1 := ⟨1 / 2, fun _ => ⟨lam, 2 * lam⟩⟩
  have hM : ValidModel lam M := by
    refine ⟨by change lam ≤ 1 / 2; linarith, by change 1 / 2 ≤ 1 - lam; linarith, fun k => ?_⟩
    fin_cases k
    refine ⟨le_rfl, by linarith, by linarith, by linarith, ?_⟩
    rw [show 2 * lam - lam = lam by ring, abs_of_pos h0]
  have hA : transA M 1 le_rfl = lam := by rw [transA_one]
  have hB : transB M 1 le_rfl = lam := by
    rw [transB_one]; change 2 * lam - lam = lam; ring
  have hS : Straddling M 1 le_rfl U := by
    unfold Straddling shiftedAlpha shiftedBeta; rw [hA, hB]; nlinarith
  refine ⟨hM, fun M' hM' hSh => ?_⟩
  have hroot := root_identified_in_straddling h0 hM hM' hU hS hSh
  have hst := straddling_equivalence h0 hM hM' 1 le_rfl hU hS
  have ⟨hBB', hx⟩ := hst.2.2.mp (hst.2.1.mp hSh).2
  have hA' : transA M' 1 le_rfl = (M'.edges 0).a := transA_one M' le_rfl
  have hB' : transB M' 1 le_rfl = (M'.edges 0).b - (M'.edges 0).a := transB_one M' le_rfl
  have hB'pos : 0 < (M'.edges 0).b - (M'.edges 0).a := by
    rw [hB, hB'] at hBB'; nlinarith
  have he' := hM'.2.2 0
  have hba' : lam ≤ (M'.edges 0).b - (M'.edges 0).a := by
    have := he'.2.2.2.2; rwa [abs_of_pos hB'pos] at this
  -- From `x_*' = x_*`, `(t - a') / (b' - a') = (t - lam) / lam`, so
  -- `a' + ((t - lam) / lam) * (b' - a') = t = lam + ((t - lam) / lam) * lam`.
  have hxstar_pos : 0 < (U.threshold - lam) / lam := div_pos (by linarith) h0
  have heq_t : (M'.edges 0).a + ((U.threshold - lam) / lam) * ((M'.edges 0).b - (M'.edges 0).a) =
      lam + ((U.threshold - lam) / lam) * lam := by
    unfold thresholdPreimage at hx
    rw [hA, hB, hA', hB'] at hx
    have h1 : (U.threshold - (M'.edges 0).a) =
        ((U.threshold - lam) / lam) * ((M'.edges 0).b - (M'.edges 0).a) := by
      rwa [div_eq_iff hB'pos.ne'] at hx
    have h2 : ((U.threshold - lam) / lam) * lam = U.threshold - lam := div_mul_cancel₀ _ h0.ne'
    linarith
  have ha'_eq : (M'.edges 0).a = lam := by nlinarith [he'.1]
  have hb'_eq : (M'.edges 0).b = 2 * lam := by nlinarith [he'.1]
  exact ⟨hroot, ha'_eq, hb'_eq⟩

/-- Degenerate Margin Theorem 5B (`λ = 1/3` at `m = 2, j = 2`):
When `λ = 1/3` and `t ∈ (1/3, 2/3)`, EVERY valid model has ALL THREE table coordinates
`(p_2, a_1, b_1)` uniquely identified! -/
theorem lambda_one_third_m2_all_pinned {U : Utility} (hU : ValidUtility (1 / 3) U)
    (ht1 : 1 / 3 < U.threshold) (ht2 : U.threshold < 2 / 3)
    (M M' : ChainModel 1) (hM : ValidModel (1 / 3) M) (hM' : ValidModel (1 / 3) M')
    (hSh : SharesOptimalPolicyThreeRat M M' 1 U) :
    M'.root = M.root ∧ (M'.edges 0).a = (M.edges 0).a ∧ (M'.edges 0).b = (M.edges 0).b := by
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have hdiscrete : ∀ e : Edge, ValidEdge (1 / 3) e →
      (e.a = 1 / 3 ∧ e.b = 2 / 3) ∨ (e.a = 2 / 3 ∧ e.b = 1 / 3) := by
    intro e ⟨h1, h2, h3, h4, h5⟩
    rcases le_or_gt 0 (e.b - e.a) with hp | hn
    · rw [abs_of_nonneg hp] at h5; left; constructor <;> linarith
    · rw [abs_of_neg hn] at h5; right; constructor <;> linarith
  have hA : transA M 1 le_rfl = (M.edges 0).a := transA_one M le_rfl
  have hB : transB M 1 le_rfl = (M.edges 0).b - (M.edges 0).a := transB_one M le_rfl
  have hB' : transB M' 1 le_rfl = (M'.edges 0).b - (M'.edges 0).a := transB_one M' le_rfl
  have hS : Straddling M 1 le_rfl U := by
    unfold Straddling shiftedAlpha shiftedBeta; rw [hA, hB]
    rcases hdiscrete (M.edges 0) (hM.2.2 0) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> nlinarith
  have hroot := root_identified_in_straddling h13 hM hM' hU hS hSh
  have hst := straddling_equivalence h13 hM hM' 1 le_rfl hU hS
  have ⟨hBB', _⟩ := hst.2.2.mp (hst.2.1.mp hSh).2
  rw [hB, hB'] at hBB'
  rcases hdiscrete (M.edges 0) (hM.2.2 0) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases hdiscrete (M'.edges 0) (hM'.2.2 0) with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact ⟨hroot, by rw [ha, ha'], by rw [hb, hb']⟩
  · rw [ha, hb, ha', hb'] at hBB'; norm_num at hBB'
  · rw [ha, hb, ha', hb'] at hBB'; norm_num at hBB'
  · exact ⟨hroot, by rw [ha, ha'], by rw [hb, hb']⟩

/-- Extreme Regime Theorem 5C (Always-Straddling Chamber):
For `m = 2, j = 2` (`n = 1, d = 1`), `λ ∈ (1/4, 1/3)`, and `t = 1/2`, EVERY valid model in
`M_chain(s, λ)` lies in the straddling chamber, so `p_2` is identified EVERYWHERE. -/
theorem m2_lambda_gt_quarter_always_straddling {lam : ℝ} (h14 : 1 / 4 < lam)
    {U : Utility} (hU : ValidUtility lam U) (ht : U.threshold = 1 / 2)
    (M : ChainModel 1) (hM : ValidModel lam M) :
    Straddling M 1 le_rfl U ∧
    ∀ M' : ChainModel 1, ValidModel lam M' → SharesOptimalPolicyThreeRat M M' 1 U →
      M'.root = M.root := by
  have h0 : 0 < lam := by linarith
  have hA : transA M 1 le_rfl = (M.edges 0).a := transA_one M le_rfl
  have hB : transB M 1 le_rfl = (M.edges 0).b - (M.edges 0).a := transB_one M le_rfl
  have he := hM.2.2 0
  have hS : Straddling M 1 le_rfl U := by
    unfold Straddling shiftedAlpha shiftedBeta; rw [hA, hB, ht]
    rcases le_or_gt 0 ((M.edges 0).b - (M.edges 0).a) with hp | hn
    · have hba : lam ≤ (M.edges 0).b - (M.edges 0).a := by
        have := he.2.2.2.2; rwa [abs_of_nonneg hp] at this
      have ha_lt : (M.edges 0).a < 1 / 2 := by linarith [he.2.2.2.1]
      have hb_gt : 1 / 2 < (M.edges 0).b := by linarith [he.1]
      nlinarith
    · have hab : lam ≤ (M.edges 0).a - (M.edges 0).b := by
        have := he.2.2.2.2; rw [abs_of_neg hn] at this; linarith
      have hb_lt : (M.edges 0).b < 1 / 2 := by linarith [he.2.1]
      have ha_gt : 1 / 2 < (M.edges 0).a := by linarith [he.2.2.1]
      nlinarith
  exact ⟨hS, fun M' hM' hSh => root_identified_in_straddling h0 hM hM' hU hS hSh⟩

/-- Extreme Regime Theorem 5D (Always-Same-Side Chamber for Valid Utilities):
For EVERY `n ≥ 1`, `1 ≤ d ≤ n`, and `λ ∈ (0, 1/3)`, there exists a valid utility `U` satisfying
(M2)–(M3) (namely `u(1,1) = 1, u(0,1) = 0, u(1,0) = 0, u(0,0) = λ`, with threshold
`t = λ / (1 + λ) < L_d(λ)`) for which EVERY valid model in `M_chain(s, λ)` lies in `UpperOpen`
and ZERO table coordinates are identified anywhere! -/
theorem threshold_below_L_always_sameSide {n : ℕ} {lam : ℝ} (h0 : 0 < lam) (h3 : lam < 1 / 3)
    (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ n) :
    ∃ U : Utility, ValidUtility lam U ∧ U.threshold = lam / (1 + lam) ∧
      ∀ M : ChainModel n, ValidModel lam M → UpperOpen M d hd U := by
  let U : Utility := ⟨fun d z => if d && z then 1 else if (!d) && (!z) then lam else 0⟩
  have hg0 : U.gap false = -lam := by unfold Utility.gap U; simp
  have hg1 : U.gap true = 1 := by unfold Utility.gap U; simp
  have hU : ValidUtility lam U := by
    refine ⟨fun d z => ?_, ?_, ?_, ?_⟩
    · cases d <;> cases z <;> simp [U]
      exact ⟨h0.le, by linarith⟩
    · rw [hg0, abs_neg, abs_of_pos h0]
    · rw [hg1, abs_one]; linarith
    · rw [hg0, hg1]; nlinarith
  have ht : U.threshold = lam / (1 + lam) := by
    unfold Utility.threshold; rw [hg0, hg1]; ring
  have ht_lt_L : U.threshold < L_chain d lam := by
    rw [ht]
    have hL_ge : lam ≤ L_chain d lam := by
      cases d with
      | zero => omega
      | succ d' =>
        rw [L_chain_succ d' (by linarith)]
        have := L_chain_nonneg d' h0.le (by linarith)
        nlinarith
    have h1 : lam / (1 + lam) < lam := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨U, hU, ht, fun M hM => ?_⟩
  have hb0 := downstreamTransfer_range_bounds h0.le (by linarith) hM d hd le_rfl zero_le_one
  have hb1 := downstreamTransfer_range_bounds h0.le (by linarith) hM d hd zero_le_one le_rfl
  have hT1 : downstreamTransfer M d hd 1 = transA M d hd + transB M d hd := by
    rw [downstreamTransfer_affine]; ring
  have hT0 : downstreamTransfer M d hd 0 = transA M d hd := rfl
  rw [hT0] at hb0; rw [hT1] at hb1
  exact ⟨by unfold shiftedAlpha; linarith [hb0.1], by unfold shiftedBeta; linarith [hb1.1]⟩

end
end MAIS_O31

#print axioms MAIS_O31.cbn_marginal_eq_downstreamTransfer
#print axioms MAIS_O31.straddling_equivalence
#print axioms MAIS_O31.upperClosed_equivalence
#print axioms MAIS_O31.lowerClosed_equivalence
#print axioms MAIS_O31.sharesOptimalPolicy_equiv_on_valid
#print axioms MAIS_O31.root_identified_in_straddling
#print axioms MAIS_O31.marginal_j_identified_in_straddling
#print axioms MAIS_O31.straddling_downstream_pivot_not_identified
#print axioms MAIS_O31.upstream_not_identified_when_d_lt_n
#print axioms MAIS_O31.sameSide_no_coord_identified
#print axioms MAIS_O31.heuristic_refuted_everywhere_interior
#print axioms MAIS_O31.straddling_feasible_iff
#print axioms MAIS_O31.lower_feasible_iff
#print axioms MAIS_O31.upper_feasible_iff
#print axioms MAIS_O31.volume_chambers_pos
#print axioms MAIS_O31.volume_exceptional_zero
#print axioms MAIS_O31.corner_pinned_m2
#print axioms MAIS_O31.lambda_one_third_m2_all_pinned
#print axioms MAIS_O31.m2_lambda_gt_quarter_always_straddling
#print axioms MAIS_O31.threshold_below_L_always_sameSide

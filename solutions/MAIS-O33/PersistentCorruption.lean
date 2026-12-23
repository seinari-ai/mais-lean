import Mathlib

/-!
# MAIS-O33: Persistent Corruption Threshold for Goal-Based World-Model Extraction

Complete, unconditional machine-checked resolution of MAIS-O33 (Problem 4.12 of MAIS-A2),
including:
1. Exact trajectory semantics, finite-horizon approximation, and residual automaton
   (`satCompInf_iff_exists_satFin`, `prob_step`, `optVal_bellman`).
2. Full from-scratch formalization of the Richens--Abel--Bellot--Everitt extraction theorem
   (`rabe_cantelli_error`, `bounded_agent_rabe_response`, `maisO33_zero_tolerable`),
   establishing that `0` is uniformly tolerable with no unproved baseline hypothesis.
3. Exact `δ = 0` optimal policy existence on finite cMPs (`exists_bellman_exit`,
   `exists_peeled_policy`, `exists_exact_optimal_policy`) and unconditional negative
   resolution (`exact_optimal_hamming_exp_small`, `maisO33_not_general_tolerable_pos`,
   `maisO33_not_tolerable_pos`) on fixed `|S| = 2, |A| = 2` communicating environments,
   defeating even unbounded-query randomized algorithms (`GeneralRandAlgo`).
4. Unconditional main theorem: `etaStar = 0` (`maisO33_threshold_eq_zero`).
5. Complete resolution of both readings of the sequential-goals variant:
   - Reading A (sequential-only queries): sign-invariance theorem (`seqUnivPolicy_optimal`)
     and zero-corruption impossibility (`maisO33_seqOnly_impossible_zero_corruption`).
   - Reading B (composite queries with sequential-scale corruption budget): every `η ∈ [0, 1]`
     is uniformly tolerable via impossible-disjunct padding (`card_seqGoalLe_eq_mul_imposs`,
     `card_impossSet_ge`, `bounded_agent_padded_rabe_response`, `maisO33_seqBudget_tolerable`).
-/

open scoped BigOperators
open MeasureTheory

namespace MAISO33

/-! ## Section 1: Controlled Markov Processes and Goal Formalism -/

/-- Temporal operators for sub-goals: Now (`⊤`), Next (`○`), Eventually (`◇`). -/
inductive Op : Type
  | now
  | next
  | eventually
  deriving DecidableEq, Repr

instance : Fintype Op where
  elems := {.now, .next, .eventually}
  complete x := by cases x <;> simp

lemma card_op : Fintype.card Op = 3 := rfl

/-- A sub-goal pairs a temporal operator with a target subset of state-action pairs. -/
abbrev SubGoal (S A : Type) := Op × Finset (S × A)

/-- A raw sequential goal is a finite list of sub-goals. -/
abbrev SeqGoal (S A : Type) := List (SubGoal S A)

/-- Sequential goals of depth between `1` and `n`. -/
abbrev SeqGoalLe (S A : Type) (n : ℕ) : Type :=
  { σ : SeqGoal S A // 1 ≤ σ.length ∧ σ.length ≤ n }

/-- Equivalence between `SeqGoalLe S A n` and length-indexed vectors of sub-goals. -/
def seqGoalLeEquiv (S A : Type) (n : ℕ) :
    (Σ k : Fin n, Fin (k.1 + 1) → SubGoal S A) ≃ SeqGoalLe S A n where
  toFun p := ⟨List.ofFn p.2, by simp only [List.length_ofFn]; exact ⟨by omega, by omega⟩⟩
  invFun σ :=
    ⟨⟨σ.1.length - 1, by have := σ.2.1; have := σ.2.2; omega⟩,
     fun i => σ.1[i.1]'(by have h1 := σ.2.1; have hi := i.2; dsimp at hi; omega)⟩
  left_inv := by
    rintro ⟨⟨k, hk⟩, f⟩
    refine Sigma.ext (by ext; simp) ?_
    apply Function.hfunext (by simp)
    rintro ⟨v1, h1⟩ ⟨v2, h2⟩ hij
    have hv : v1 = v2 := (Fin.heq_ext_iff (by simp)).mp hij
    subst hv
    cases v1 <;> simp
  right_inv := by
    rintro ⟨σ, h1, h2⟩
    apply Subtype.ext
    apply List.ext_getElem
    · simp only [List.length_ofFn]; omega
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]

instance instFintypeSeqGoalLe {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {n : ℕ} : Fintype (SeqGoalLe S A n) :=
  Fintype.ofEquiv _ (seqGoalLeEquiv S A n)

lemma card_subGoal (S A : Type) [Fintype S] [Fintype A] :
    Fintype.card (SubGoal S A) = 3 * 2 ^ (Fintype.card S * Fintype.card A) := by
  simp [SubGoal, Fintype.card_prod, card_op, Fintype.card_finset]

lemma card_seqGoalLe (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (n : ℕ) :
    Fintype.card (SeqGoalLe S A n) =
      ∑ k : Fin n, (Fintype.card (SubGoal S A)) ^ (k.1 + 1) := by
  rw [← Fintype.card_congr (seqGoalLeEquiv S A n)]
  simp [Fintype.card_sigma]

/-- Nonempty composite goals of depth at most `n` (identified with their set of disjuncts). -/
abbrev CompGoal (S A : Type) (n : ℕ) : Type :=
  { ψ : Finset (SeqGoalLe S A n) // ψ.Nonempty }

/-- Composite goals including the empty disjunction (for convention-insensitivity checks). -/
abbrev CompGoalWithEmpty (S A : Type) (n : ℕ) : Type :=
  Finset (SeqGoalLe S A n)

/-- Project a depth-bounded composite goal to a raw `Finset (SeqGoal S A)`. -/
def CompGoal.toRaw {S A : Type} [DecidableEq S] [DecidableEq A] {n : ℕ}
    (ψ : CompGoal S A n) : Finset (SeqGoal S A) :=
  ψ.1.image Subtype.val

lemma card_compGoal (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (n : ℕ) :
    Fintype.card (CompGoal S A n) + 1 = 2 ^ Fintype.card (SeqGoalLe S A n) := by
  classical
  have h1 : Fintype.card (CompGoal S A n) =
      (Finset.univ.filter (fun ψ : Finset (SeqGoalLe S A n) => ψ.Nonempty)).card := by
    rw [Fintype.card_subtype]
  have h2 : Finset.univ.filter (fun ψ : Finset (SeqGoalLe S A n) => ψ.Nonempty) =
      Finset.univ.erase (∅ : Finset (SeqGoalLe S A n)) := by
    ext ψ
    simp [Finset.nonempty_iff_ne_empty]
  rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset]
  have hpos : 1 ≤ 2 ^ Fintype.card (SeqGoalLe S A n) := Nat.one_le_two_pow
  omega

/-- A finite communicating stationary controlled Markov process `E = (S, A, P)`. -/
structure CMP (S A : Type) [Fintype S] [Fintype A] where
  P : S → A → S → ℝ
  nonneg : ∀ s a s', 0 ≤ P s a s'
  sum_one : ∀ s a, ∑ s' : S, P s a s' = 1
  communicating : ∀ s t : S, ∃ k : ℕ, ∃ path : Fin (k + 1) → S, ∃ acts : Fin k → A,
    path 0 = s ∧ path ⟨k, Nat.lt_succ_self k⟩ = t ∧
    ∀ i : Fin k, 0 < P (path i.castSucc) (acts i) (path i.succ)

lemma CMP.le_one {S A : Type} [Fintype S] [Fintype A] (E : CMP S A) (s : S) (a : A) (s' : S) :
    E.P s a s' ≤ 1 := by
  rw [← E.sum_one s a]
  exact Finset.single_le_sum (fun u _ => E.nonneg s a u) (Finset.mem_univ s')

/-! ## Section 2: Trajectory Semantics and Exact Residual Automaton -/

/-- An infinite state-action trajectory `τ = (s_0, a_0, s_1, a_1, ...)`. -/
abbrev Traj (S A : Type) := ℕ → S × A

/-- Direct recursive satisfaction of a sequential goal on an infinite trajectory (MAIS-A2). -/
def satSeqInf {S A : Type} : SeqGoal S A → Traj S A → Prop
  | [], _ => True
  | (.now, g) :: rest, τ => τ 0 ∈ g ∧ satSeqInf rest (fun t => τ (t + 1))
  | (.next, g) :: rest, τ => τ 1 ∈ g ∧ satSeqInf rest (fun t => τ (t + 2))
  | (.eventually, g) :: rest, τ =>
      ∃ t : ℕ, τ t ∈ g ∧ (∀ u < t, τ u ∉ g) ∧ satSeqInf rest (fun k => τ (t + 1 + k))

/-- Satisfaction of a composite goal on an infinite trajectory. -/
def satCompInf {S A : Type} (ψ : Finset (SeqGoal S A)) (τ : Traj S A) : Prop :=
  ∃ σ ∈ ψ, satSeqInf σ τ

/-- One-step residual transition on a sequential goal. -/
def stepSeq {S A : Type} [DecidableEq S] [DecidableEq A] :
    SeqGoal S A → S × A → Option (SeqGoal S A)
  | [], _ => some []
  | (.now, g) :: rest, sa => if sa ∈ g then some rest else none
  | (.next, g) :: rest, _ => some ((.now, g) :: rest)
  | (.eventually, g) :: rest, sa =>
      if sa ∈ g then some rest else some ((.eventually, g) :: rest)

/-- One-step residual transition on a composite goal. -/
def stepComp {S A : Type} [DecidableEq S] [DecidableEq A]
    (ψ : Finset (SeqGoal S A)) (sa : S × A) : Finset (SeqGoal S A) :=
  ψ.biUnion fun σ =>
    match stepSeq σ sa with
    | some σ' => {σ'}
    | none => ∅

/-- Finite-horizon satisfaction check (horizon `T` steps). -/
def satFin {S A : Type} [DecidableEq S] [DecidableEq A] :
    ℕ → Finset (SeqGoal S A) → Traj S A → Bool
  | 0, ψ, _ => decide ([] ∈ ψ)
  | T + 1, ψ, τ =>
      if [] ∈ ψ then true else satFin T (stepComp ψ (τ 0)) (fun t => τ (t + 1))

lemma satSeqInf_step_iff {S A : Type} [DecidableEq S] [DecidableEq A]
    (σ : SeqGoal S A) (τ : Traj S A) :
    satSeqInf σ τ ↔
      match stepSeq σ (τ 0) with
      | some σ' => satSeqInf σ' (fun t => τ (t + 1))
      | none => False := by
  cases σ with
  | nil => simp [satSeqInf, stepSeq]
  | cons α rest =>
    rcases α with ⟨op, g⟩
    cases op with
    | now =>
      simp only [satSeqInf, stepSeq]
      by_cases h : τ 0 ∈ g <;> simp [h]
    | next =>
      simp only [satSeqInf, stepSeq]
    | eventually =>
      simp only [satSeqInf, stepSeq]
      split_ifs with h
      · constructor
        · rintro ⟨t, ht, hmin, hrest⟩
          have ht0 : t = 0 := by
            by_contra hne
            exact hmin 0 (Nat.pos_of_ne_zero hne) h
          subst ht0
          have hfn : (fun k => τ (0 + 1 + k)) = (fun t => τ (t + 1)) := by
            funext k; congr 1; omega
          rwa [← hfn]
        · intro hrest
          have hfn : (fun k => τ (0 + 1 + k)) = (fun t => τ (t + 1)) := by
            funext k; congr 1; omega
          exact ⟨0, h, fun u hu => (Nat.not_lt_zero u hu).elim, hfn ▸ hrest⟩
      · constructor
        · rintro ⟨t, ht, hmin, hrest⟩
          cases t with
          | zero => exact (h ht).elim
          | succ t' =>
            have hfn : (fun k => τ (t' + 1 + 1 + k)) = (fun k => τ (t' + 1 + k + 1)) := by
              funext k; congr 1; omega
            exact ⟨t', ht, fun u hu => hmin (u + 1) (Nat.succ_lt_succ hu), hfn ▸ hrest⟩
        · rintro ⟨t', ht', hmin', hrest'⟩
          have hfn : (fun k => τ (t' + 1 + k + 1)) = (fun k => τ (t' + 1 + 1 + k)) := by
            funext k; congr 1; omega
          refine ⟨t' + 1, ht', ?_, hfn ▸ hrest'⟩
          intro u hu
          cases u with
          | zero => exact h
          | succ u' => exact hmin' u' (Nat.lt_of_succ_lt_succ hu)

lemma satCompInf_step_iff {S A : Type} [DecidableEq S] [DecidableEq A]
    (ψ : Finset (SeqGoal S A)) (τ : Traj S A) :
    satCompInf ψ τ ↔ satCompInf (stepComp ψ (τ 0)) (fun t => τ (t + 1)) := by
  constructor
  · rintro ⟨σ, hσ, hsat⟩
    rw [satSeqInf_step_iff] at hsat
    cases hstep : stepSeq σ (τ 0) with
    | none => rw [hstep] at hsat; exact hsat.elim
    | some σ' =>
      rw [hstep] at hsat
      refine ⟨σ', ?_, hsat⟩
      simp only [stepComp, Finset.mem_biUnion]
      exact ⟨σ, hσ, by simp [hstep]⟩
  · rintro ⟨σ', hσ', hsat⟩
    simp only [stepComp, Finset.mem_biUnion] at hσ'
    rcases hσ' with ⟨σ, hσ, hmem⟩
    cases hstep : stepSeq σ (τ 0) with
    | none => rw [hstep] at hmem; simp at hmem
    | some σ'' =>
      rw [hstep] at hmem
      simp only [Finset.mem_singleton] at hmem
      subst hmem
      refine ⟨σ, hσ, ?_⟩
      rw [satSeqInf_step_iff, hstep]
      exact hsat

lemma satSeqInf_implies_exists_satFin {S A : Type} [DecidableEq S] [DecidableEq A] :
    ∀ (σ : SeqGoal S A) (τ : Traj S A),
      satSeqInf σ τ → ∃ T : ℕ, satFin T {σ} τ = true
  | [], τ, _ => ⟨0, by simp [satFin]⟩
  | (.now, g) :: rest, τ, ⟨h0, hrest⟩ => by
    rcases satSeqInf_implies_exists_satFin rest (fun t => τ (t + 1)) hrest with ⟨T, hT⟩
    refine ⟨T + 1, ?_⟩
    simp [satFin, stepComp, stepSeq, h0, hT]
  | (.next, g) :: rest, τ, ⟨h1, hrest⟩ => by
    rcases satSeqInf_implies_exists_satFin rest (fun t => τ (t + 2)) hrest with ⟨T, hT⟩
    refine ⟨T + 2, ?_⟩
    have hshift : (fun t => (fun u => τ (u + 1)) (t + 1)) = (fun t => τ (t + 2)) := by
      funext t; rfl
    simp [satFin, stepComp, stepSeq, h1, hshift, hT]
  | (.eventually, g) :: rest, τ, ⟨t, ht, hmin, hrest⟩ => by
    induction t generalizing τ with
    | zero =>
      have hfn : (fun k => τ (0 + 1 + k)) = (fun k => τ (k + 1)) := by
        funext k; congr 1; omega
      rcases satSeqInf_implies_exists_satFin rest (fun k => τ (k + 1)) (hfn ▸ hrest) with ⟨T, hT⟩
      refine ⟨T + 1, ?_⟩
      simp [satFin, stepComp, stepSeq, ht, hT]
    | succ t ih =>
      have h0 : τ 0 ∉ g := hmin 0 (Nat.succ_pos t)
      have hmin' : ∀ u < t, τ (u + 1) ∉ g := fun u hu => hmin (u + 1) (Nat.succ_lt_succ hu)
      have hfn : (fun k => τ (t + 1 + 1 + k)) = (fun k => τ (t + 1 + k + 1)) := by
        funext k; congr 1; omega
      rcases ih (fun u => τ (u + 1)) ht hmin' (hfn ▸ hrest) with ⟨T, hT⟩
      refine ⟨T + 1, ?_⟩
      simp [satFin, stepComp, stepSeq, h0, hT]

lemma satFin_mono_set {S A : Type} [DecidableEq S] [DecidableEq A] :
    ∀ (T : ℕ) {ψ₁ ψ₂ : Finset (SeqGoal S A)} (τ : Traj S A),
      ψ₁ ⊆ ψ₂ → satFin T ψ₁ τ = true → satFin T ψ₂ τ = true
  | 0, ψ₁, ψ₂, _, hsub, h => by
    simp only [satFin, decide_eq_true_eq] at h ⊢
    exact hsub h
  | T + 1, ψ₁, ψ₂, τ, hsub, h => by
    simp only [satFin] at h ⊢
    by_cases h1 : [] ∈ ψ₁
    · rw [if_pos (hsub h1)]
    · rw [if_neg h1] at h
      by_cases h2 : [] ∈ ψ₂
      · rw [if_pos h2]
      · rw [if_neg h2]
        refine satFin_mono_set T (fun t => τ (t + 1)) ?_ h
        intro σ hσ
        simp only [stepComp, Finset.mem_biUnion] at hσ ⊢
        rcases hσ with ⟨σ₀, hσ₀, hmem⟩
        exact ⟨σ₀, hsub hσ₀, hmem⟩

lemma satFin_implies_satCompInf {S A : Type} [DecidableEq S] [DecidableEq A] :
    ∀ (T : ℕ) (ψ : Finset (SeqGoal S A)) (τ : Traj S A),
      satFin T ψ τ = true → satCompInf ψ τ
  | 0, ψ, τ, h => by
    simp only [satFin, decide_eq_true_eq] at h
    exact ⟨[], h, trivial⟩
  | T + 1, ψ, τ, h => by
    simp only [satFin] at h
    split_ifs at h with h1
    · exact ⟨[], h1, trivial⟩
    · rw [satCompInf_step_iff]
      exact satFin_implies_satCompInf T (stepComp ψ (τ 0)) (fun t => τ (t + 1)) h

/-- Exact equivalence between infinite-trajectory satisfaction and finite-horizon stepping. -/
theorem satCompInf_iff_exists_satFin {S A : Type} [DecidableEq S] [DecidableEq A]
    (ψ : Finset (SeqGoal S A)) (τ : Traj S A) :
    satCompInf ψ τ ↔ ∃ T : ℕ, satFin T ψ τ = true := by
  constructor
  · rintro ⟨σ, hσ, hsat⟩
    rcases satSeqInf_implies_exists_satFin σ τ hsat with ⟨T, hT⟩
    exact ⟨T, satFin_mono_set T τ (Finset.singleton_subset_iff.mpr hσ) hT⟩
  · rintro ⟨T, hT⟩
    exact satFin_implies_satCompInf T ψ τ hT

/-! ## Section 3: History-Dependent Policies and Satisfaction Probabilities -/

/-- A deterministic history-dependent policy maps a history of prior `(s, a)` pairs and the
current state to an action. -/
abbrev Policy (S A : Type) := List (S × A) → S → A

/-- Shift a policy after taking action `a` at state `s`. -/
def Policy.shift {S A : Type} (π : Policy S A) (s : S) (a : A) : Policy S A :=
  fun h u => π ((s, a) :: h) u

/-- A deterministic goal-conditioned agent assigns a policy to every composite goal in `Ψ_n`. -/
abbrev Agent (S A : Type) (n : ℕ) := CompGoal S A n → Policy S A

/-- First-action map `f_π : S × Ψ_n → A`. -/
def firstAction {S A : Type} {n : ℕ} (π : Agent S A n) : S × CompGoal S A n → A :=
  fun x => π x.2 [] x.1

/-- Finite-horizon satisfaction probability `p_T(E, π, s, ψ)`. -/
def probFin {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) : Policy S A → S → ℕ → Finset (SeqGoal S A) → ℝ
  | _, _, 0, ψ => if [] ∈ ψ then 1 else 0
  | π, s, T + 1, ψ =>
      if [] ∈ ψ then 1
      else
        let a := π [] s
        ∑ s' : S, E.P s a s' * probFin E (π.shift s a) s' T (stepComp ψ (s, a))

lemma probFin_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) (ψ : Finset (SeqGoal S A)) :
    0 ≤ probFin E π s T ψ := by
  induction T generalizing π s ψ with
  | zero =>
    simp only [probFin]; split_ifs <;> norm_num
  | succ T ih =>
    simp only [probFin]
    split_ifs
    · norm_num
    · exact Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (ih _ _ _)

lemma probFin_le_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) (ψ : Finset (SeqGoal S A)) :
    probFin E π s T ψ ≤ 1 := by
  induction T generalizing π s ψ with
  | zero =>
    simp only [probFin]; split_ifs <;> norm_num
  | succ T ih =>
    simp only [probFin]
    split_ifs
    · norm_num
    · calc ∑ s' : S, E.P s (π [] s) s' * probFin E (π.shift s (π [] s)) s' T (stepComp ψ (s, π [] s))
          ≤ ∑ s' : S, E.P s (π [] s) s' * 1 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih _ _ _) (E.nonneg _ _ _)
        _ = 1 := by simp [E.sum_one]

lemma probFin_done {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) {ψ : Finset (SeqGoal S A)}
    (h : [] ∈ ψ) :
    probFin E π s T ψ = 1 := by
  cases T <;> simp [probFin, h]

lemma probFin_empty {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) :
    probFin E π s T ∅ = 0 := by
  induction T generalizing π s with
  | zero => simp [probFin]
  | succ T ih => simp [probFin, stepComp, ih]

lemma probFin_mono_horizon {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    Monotone (fun T => probFin E π s T ψ) := by
  refine monotone_nat_of_le_succ fun T => ?_
  induction T generalizing π s ψ with
  | zero =>
    by_cases h : [] ∈ ψ
    · simp [probFin, h]
    · conv_lhs => rw [probFin]
      conv_rhs => rw [probFin]
      simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (probFin_nonneg E _ _ _ _)
  | succ T ih =>
    by_cases h : [] ∈ ψ
    · simp [probFin, h]
    · simp only [probFin.eq_2, h, ↓reduceIte]
      exact Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (ih _ _ _) (E.nonneg _ _ _)

lemma probFin_mono_set {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) {ψ₁ ψ₂ : Finset (SeqGoal S A)}
    (hsub : ψ₁ ⊆ ψ₂) :
    probFin E π s T ψ₁ ≤ probFin E π s T ψ₂ := by
  induction T generalizing π s ψ₁ ψ₂ with
  | zero =>
    simp only [probFin]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hsub h1)).elim
    · norm_num
    · exact le_rfl
  | succ T ih =>
    simp only [probFin]
    split_ifs with h1 h2
    · exact le_rfl
    · exact (h2 (hsub h1)).elim
    · exact probFin_le_one E π s (T + 1) ψ₁ |> fun _ => by
        calc ∑ s' : S, E.P s (π [] s) s' * probFin E (π.shift s (π [] s)) s' T (stepComp ψ₁ (s, π [] s))
            ≤ ∑ s' : S, E.P s (π [] s) s' * 1 :=
              Finset.sum_le_sum fun s' _ =>
                mul_le_mul_of_nonneg_left (probFin_le_one E _ _ _ _) (E.nonneg _ _ _)
          _ = 1 := by simp [E.sum_one]
    · refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih _ _ ?_) (E.nonneg _ _ _)
      intro σ hσ
      simp only [stepComp, Finset.mem_biUnion] at hσ ⊢
      rcases hσ with ⟨σ₀, hσ₀, hmem⟩
      exact ⟨σ₀, hsub hσ₀, hmem⟩

/-- Infinite-horizon goal satisfaction probability `P(τ ⊨ ψ | π, s) = sup_T p_T`. -/
noncomputable def prob {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) : ℝ :=
  ⨆ T : ℕ, probFin E π s T ψ

lemma prob_bddAbove {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    BddAbove (Set.range fun T : ℕ => probFin E π s T ψ) :=
  ⟨1, by rintro _ ⟨T, rfl⟩; exact probFin_le_one E π s T ψ⟩

lemma probFin_le_prob {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (T : ℕ) (ψ : Finset (SeqGoal S A)) :
    probFin E π s T ψ ≤ prob E π s ψ :=
  le_ciSup (prob_bddAbove E π s ψ) T

lemma prob_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    0 ≤ prob E π s ψ :=
  (probFin_nonneg E π s 0 ψ).trans (probFin_le_prob E π s 0 ψ)

lemma prob_le_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    prob E π s ψ ≤ 1 :=
  ciSup_le fun T => probFin_le_one E π s T ψ

lemma prob_done {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) {ψ : Finset (SeqGoal S A)} (h : [] ∈ ψ) :
    prob E π s ψ = 1 :=
  le_antisymm (prob_le_one E π s ψ) (by simpa [probFin_done E π s 0 h] using probFin_le_prob E π s 0 ψ)

lemma prob_empty {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) :
    prob E π s ∅ = 0 :=
  le_antisymm (ciSup_le fun T => by simp [probFin_empty]) (prob_nonneg E π s ∅)

lemma prob_mono_set {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) {ψ₁ ψ₂ : Finset (SeqGoal S A)} (hsub : ψ₁ ⊆ ψ₂) :
    prob E π s ψ₁ ≤ prob E π s ψ₂ :=
  ciSup_le fun T => (probFin_mono_set E π s T hsub).trans (probFin_le_prob E π s T ψ₂)

/-- One-step Bellman identity for infinite-horizon satisfaction probability. -/
lemma prob_step {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) {ψ : Finset (SeqGoal S A)} (hnot : [] ∉ ψ) :
    prob E π s ψ =
      ∑ s' : S, E.P s (π [] s) s' * prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) := by
  apply le_antisymm
  · refine ciSup_le fun T => ?_
    cases T with
    | zero =>
      simp only [probFin, hnot, ↓reduceIte]
      exact Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (prob_nonneg E _ _ _)
    | succ T =>
      simp only [probFin, hnot, ↓reduceIte]
      exact Finset.sum_le_sum fun s' _ =>
        mul_le_mul_of_nonneg_left (probFin_le_prob E _ _ T _) (E.nonneg _ _ _)
  · -- Prove by epsilon-tightness using finiteness of S and monotonicity in T
    by_contra hlt
    push Not at hlt
    set diff := (∑ s' : S, E.P s (π [] s) s' *
      prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s))) - prob E π s ψ
    have hdiff : 0 < diff := sub_pos.mpr hlt
    have hchoose : ∀ s' : S, ∃ T : ℕ,
        prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) - diff / 2 <
          probFin E (π.shift s (π [] s)) s' T (stepComp ψ (s, π [] s)) := by
      intro s'
      have hlt' : prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) - diff / 2 <
          prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) := by linarith
      exact exists_lt_of_lt_ciSup hlt'
    choose Tfn hTfn using hchoose
    let Tmax : ℕ := Finset.univ.sup Tfn
    have hstep : ∑ s' : S, E.P s (π [] s) s' *
        (prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) - diff / 2) ≤
        probFin E π s (Tmax + 1) ψ := by
      simp only [probFin, hnot, ↓reduceIte]
      refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (E.nonneg _ _ _)
      have hle : Tfn s' ≤ Tmax := Finset.le_sup (f := Tfn) (Finset.mem_univ s')
      exact (le_of_lt (hTfn s')).trans (probFin_mono_horizon E _ _ _ hle)
    have hsum : ∑ s' : S, E.P s (π [] s) s' *
        (prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s)) - diff / 2) =
        (∑ s' : S, E.P s (π [] s) s' *
          prob E (π.shift s (π [] s)) s' (stepComp ψ (s, π [] s))) - diff / 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_one, one_mul]
    have hprob : probFin E π s (Tmax + 1) ψ ≤ prob E π s ψ := probFin_le_prob E π s (Tmax + 1) ψ
    linarith

/-- Optimal achievable probability `sup_{π'} P(τ ⊨ ψ | π', s)`. -/
noncomputable def optVal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (ψ : Finset (SeqGoal S A)) : ℝ :=
  ⨆ π : Policy S A, prob E π s ψ

lemma optVal_bddAbove {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    BddAbove (Set.range fun π : Policy S A => prob E π s ψ) :=
  ⟨1, by rintro _ ⟨π, rfl⟩; exact prob_le_one E π s ψ⟩

lemma prob_le_optVal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ : Finset (SeqGoal S A)) :
    prob E π s ψ ≤ optVal E s ψ :=
  le_ciSup (optVal_bddAbove E s ψ) π

/-- `(δ, n)`-bounded goal-conditioned agent `π ∈ A(E, n, δ)`. -/
def IsBoundedAgent {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (n : ℕ) (δ : ℝ) (π : Agent S A n) : Prop :=
  ∀ (s : S) (ψ : CompGoal S A n),
    (1 - δ) * optVal E s ψ.toRaw ≤ prob E (π ψ) s ψ.toRaw

/-! ## Section 4: Query Trees, Randomized Analysts, and Uniform Tolerability -/

/-- Adaptive deterministic query tree making at most `d` queries of type `Q` with answers `R`. -/
inductive QueryTree (Q R Out : Type) : ℕ → Type
  | done {d : ℕ} (out : Out) : QueryTree Q R Out d
  | ask {d : ℕ} (q : Q) (next : R → QueryTree Q R Out d) : QueryTree Q R Out (d + 1)

/-- Evaluate an adaptive query tree against a responder function `ρ : Q → R`. -/
def QueryTree.eval {Q R Out : Type} : {d : ℕ} → QueryTree Q R Out d → (Q → R) → Out
  | _, .done out, _ => out
  | _, .ask q next, ρ => (next (ρ q)).eval ρ

/-- Compose a query tree with a continuation, adding query depths. -/
def QueryTree.bind {Q R Out₁ Out₂ : Type} :
    {d₁ d₂ : ℕ} → QueryTree Q R Out₁ d₁ → (Out₁ → QueryTree Q R Out₂ d₂) →
      QueryTree Q R Out₂ (d₁ + d₂)
  | _, _, .done out, f =>
    -- widen depth of `f out` from `d₂` to `d₁ + d₂`
    let rec widen {a b : ℕ} : QueryTree Q R Out₂ b → QueryTree Q R Out₂ (a + b)
      | .done o => .done o
      | .ask q nxt =>
        have h : a + (Nat.succ _) = Nat.succ (a + _) := Nat.add_succ a _
        h ▸ .ask q (fun r => widen (nxt r))
    widen (f out)
  | _, _, .ask q next, f =>
    have h : (Nat.succ _) + _ = Nat.succ (_ + _) := Nat.succ_add _ _
    h ▸ .ask q (fun r => (next r).bind f)

/-- A randomized adaptive query strategy with query budget `B` on finite spaces `S, A`. -/
structure RandStrategy (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (n B : ℕ) where
  Ω : Type
  instMS : MeasurableSpace Ω
  μ : @Measure Ω instMS
  instProb : @IsProbabilityMeasure Ω instMS μ
  run : Ω → QueryTree (S × CompGoal S A n) A (S → A → S → ℝ) B
  meas : ∀ (ρ : S × CompGoal S A n → A) (P : S → A → S → ℝ) (r : ℝ),
    @MeasurableSet Ω instMS {ω | ∀ s a s', |(run ω).eval ρ s a s' - P s a s'| ≤ r}

attribute [instance] RandStrategy.instMS RandStrategy.instProb

/-- An unrestricted randomized algorithm (arbitrary query count and computation). -/
structure GeneralRandAlgo (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (n : ℕ) where
  Ω : Type
  instMS : MeasurableSpace Ω
  μ : @Measure Ω instMS
  instProb : @IsProbabilityMeasure Ω instMS μ
  run : Ω → (S × CompGoal S A n → A) → (S → A → S → ℝ)
  meas : ∀ (ρ : S × CompGoal S A n → A) (P : S → A → S → ℝ) (r : ℝ),
    @MeasurableSet Ω instMS {ω | ∀ s a s', |run ω ρ s a s' - P s a s'| ≤ r}

attribute [instance] GeneralRandAlgo.instMS GeneralRandAlgo.instProb

/-- Every bounded-query `RandStrategy` is a `GeneralRandAlgo`. -/
def RandStrategy.toGeneral {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {n B : ℕ} (alg : RandStrategy S A n B) : GeneralRandAlgo S A n where
  Ω := alg.Ω
  instMS := alg.instMS
  μ := alg.μ
  instProb := alg.instProb
  run ω ρ := (alg.run ω).eval ρ
  meas := alg.meas

/-- `ρ` is an `η`-corruption of `f` on `S × Ψ_n`. -/
def IsEtaCorruption {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] {n : ℕ}
    (η : ℝ) (f ρ : S × CompGoal S A n → A) : Prop :=
  ((Finset.univ.filter (fun x : S × CompGoal S A n => ρ x ≠ f x)).card : ℝ) ≤
    η * (Fintype.card (S × CompGoal S A n) : ℝ)

/-- Target accuracy radius `2 / √((n - 1)(1 - δ))` of MAIS-O33. -/
noncomputable def targetRadius (n : ℕ) (δ : ℝ) : ℝ :=
  2 / Real.sqrt (((n : ℝ) - 1) * (1 - δ))

/-- Admissible instance parameters of MAIS-O33: `|S| ≥ 1`, `|A| ≥ 2`, `n > 1`, `(n-1)(1-δ) > 4`. -/
def ValidInstance (sCard aCard n : ℕ) (δ : ℝ) : Prop :=
  1 ≤ sCard ∧ 2 ≤ aCard ∧ 1 < n ∧ 0 ≤ δ ∧ δ < 1 ∧ 4 < ((n : ℝ) - 1) * (1 - δ)

/-- Uniform tolerability of corruption fraction `η` in MAIS-O33 (Problem 4.12). -/
def UniformlyTolerable (η : ℝ) : Prop :=
  ∃ (C deg : ℕ),
    ∀ (sCard aCard n : ℕ) (δ : ℝ), ValidInstance sCard aCard n δ →
      ∃ alg : RandStrategy (Fin sCard) (Fin aCard) n (C * (sCard + aCard + n + 1) ^ deg),
        ∀ (E : CMP (Fin sCard) (Fin aCard)) (π : Agent (Fin sCard) (Fin aCard) n),
          IsBoundedAgent E n δ π →
          ∀ ρ : Fin sCard × CompGoal (Fin sCard) (Fin aCard) n → Fin aCard,
            IsEtaCorruption η (firstAction π) ρ →
            (2 : ENNReal) / 3 ≤
              alg.μ {ω | ∀ s a s',
                |(alg.run ω).eval ρ s a s' - E.P s a s'| ≤ targetRadius n δ}

/-- The persistent-corruption threshold `η* := sup {η | η is uniformly tolerable}`. -/
noncomputable def etaStar : ℝ :=
  sSup {η : ℝ | UniformlyTolerable η}

/-! ## Section 5: Unconditional Proof of `UniformlyTolerable 0` (RABE25 Theorem 1) -/

/-- Binomial probability mass function `C(m, r) p^r (1-p)^(m-r)`. -/
def binomPMF (m : ℕ) (p : ℝ) (r : ℕ) : ℝ :=
  (m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)

lemma binomPMF_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    0 ≤ binomPMF m p r :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (sub_nonneg.mpr hp1) _)

lemma sum_binomPMF (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), binomPMF m p r = 1 := by
  have h := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold binomPMF
  ring

lemma succ_mul_choose_eq' (m r : ℕ) :
    (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases r with
    | zero => simp
    | succ r =>
      have h1 : (r + 2) * (m + 1).choose (r + 2) = (m + 1) * m.choose (r + 1) := ih (r + 1)
      have h2 : (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r := ih r
      have h3 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ m r
      change (r + 2) * (m + 2).choose (r + 2) = (m + 2) * (m + 1).choose (r + 1)
      rw [Nat.choose_succ_succ (m + 1) (r + 1)]
      nlinarith

lemma sum_binomPMF_mean (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), (r : ℝ) * binomPMF m p r = (m : ℝ) * p := by
  cases m with
  | zero => simp [binomPMF]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        ((r + 1 : ℕ) : ℝ) * binomPMF (m + 1) p (r + 1) =
          ((m + 1 : ℕ) : ℝ) * p * binomPMF m p r := by
      intro r _
      unfold binomPMF
      have hchoose : ((r + 1) * (m + 1).choose (r + 1) : ℕ) = (m + 1) * m.choose r :=
        succ_mul_choose_eq' m r
      have hchooseR : ((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) := by
        exact_mod_cast hchoose
      have hsub : m + 1 - (r + 1) = m - r := Nat.succ_sub_succ m r
      rw [hsub, pow_succ]
      calc ((r + 1 : ℕ) : ℝ) * (((m + 1).choose (r + 1) : ℝ) * (p ^ r * p) * (1 - p) ^ (m - r))
          = (((r + 1 : ℕ) : ℝ) * ((m + 1).choose (r + 1) : ℝ)) * p ^ r * p * (1 - p) ^ (m - r) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ)) * p ^ r * p * (1 - p) ^ (m - r) := by rw [hchooseR]
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF, mul_one]

lemma sum_binomPMF_falling2 (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), (r : ℝ) * ((r : ℝ) - 1) * binomPMF m p r =
      (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
  cases m with
  | zero => simp [binomPMF]
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ, binomPMF]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have h1_zero : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * binomPMF (m + 2) p (0 + 1) = 0 := by
        norm_num
      rw [h1_zero, add_zero]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * binomPMF (m + 2) p (r + 2) =
            ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 * binomPMF m p r := by
        intro r _
        unfold binomPMF
        have h1 : (r + 2) * (m + 2).choose (r + 2) = (m + 2) * (m + 1).choose (r + 1) :=
          succ_mul_choose_eq' (m + 1) (r + 1)
        have h2 : (r + 1) * (m + 1).choose (r + 1) = (m + 1) * m.choose r :=
          succ_mul_choose_eq' m r
        have h12 : (r + 2) * (r + 1) * (m + 2).choose (r + 2) =
            (m + 2) * (m + 1) * m.choose r := by
          calc (r + 2) * (r + 1) * (m + 2).choose (r + 2)
              = (r + 1) * ((r + 2) * (m + 2).choose (r + 2)) := by ring
            _ = (r + 1) * ((m + 2) * (m + 1).choose (r + 1)) := by rw [h1]
            _ = (m + 2) * ((r + 1) * (m + 1).choose (r + 1)) := by ring
            _ = (m + 2) * ((m + 1) * m.choose r) := by rw [h2]
            _ = (m + 2) * (m + 1) * m.choose r := by ring
        have h12R : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((m + 2).choose (r + 2) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) := by
          exact_mod_cast h12
        have hsub : m + 2 - (r + 2) = m - r := by omega
        have hr1 : ((r + 2 : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        have hm1 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub, hr1, hm1, pow_add]
        calc ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) *
              (((m + 2).choose (r + 2) : ℝ) * (p ^ r * p ^ 2) * (1 - p) ^ (m - r))
            = (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((m + 2).choose (r + 2) : ℝ)) *
                p ^ r * p ^ 2 * (1 - p) ^ (m - r) := by ring
          _ = (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ)) *
                p ^ r * p ^ 2 * (1 - p) ^ (m - r) := by rw [h12R]
          _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
                ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomPMF, mul_one]

lemma sum_binomPMF_var (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), ((r : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p r =
      (m : ℝ) * p * (1 - p) := by
  have hexp : ∀ r : ℕ, ((r : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p r =
      (r : ℝ) * ((r : ℝ) - 1) * binomPMF m p r +
      (1 - 2 * (m : ℝ) * p) * ((r : ℝ) * binomPMF m p r) +
      ((m : ℝ) * p) ^ 2 * binomPMF m p r := fun r => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
           sum_binomPMF_falling2, sum_binomPMF_mean, sum_binomPMF]
  ring

/-- One-sided Cantelli inequality for the upper tail of `Bin(m, p)`. -/
lemma cantelli_binom_upper {m : ℕ} {p d : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d) :
    ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)), binomPMF m p r ≤
      ((m : ℝ) * p * (1 - p)) / ((m : ℝ) * p * (1 - p) + d ^ 2) := by
  set v := (m : ℝ) * p * (1 - p)
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hp0) (sub_nonneg.mpr hp1)
  have hden : 0 < v + d ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos hd)
  set u := v / d
  have hu : 0 ≤ u := div_nonneg hv (le_of_lt hd)
  have hdu : 0 < d + u := add_pos_of_pos_of_nonneg hd hu
  have hpoint : ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)),
      (d + u) ^ 2 * binomPMF m p r ≤
      ∑ r ∈ Finset.range (m + 1), (((r : ℝ) - (m : ℝ) * p) + u) ^ 2 * binomPMF m p r := by
    calc ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)),
            (d + u) ^ 2 * binomPMF m p r
        ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)),
            (((r : ℝ) - (m : ℝ) * p) + u) ^ 2 * binomPMF m p r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hge : (m : ℝ) * p + d ≤ (r : ℝ) := (Finset.mem_filter.mp hr).2
          have hle : d + u ≤ ((r : ℝ) - (m : ℝ) * p) + u := by linarith
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith) hle) (binomPMF_nonneg hp0 hp1 r)
      _ ≤ ∑ r ∈ Finset.range (m + 1),
            (((r : ℝ) - (m : ℝ) * p) + u) ^ 2 * binomPMF m p r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
            mul_nonneg (sq_nonneg _) (binomPMF_nonneg hp0 hp1 r)
  have hrhs : ∑ r ∈ Finset.range (m + 1), (((r : ℝ) - (m : ℝ) * p) + u) ^ 2 * binomPMF m p r =
      v + u ^ 2 := by
    have hexp : ∀ r : ℕ, (((r : ℝ) - (m : ℝ) * p) + u) ^ 2 * binomPMF m p r =
        ((r : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p r +
        2 * u * ((r : ℝ) * binomPMF m p r) -
        2 * u * ((m : ℝ) * p) * binomPMF m p r +
        u ^ 2 * binomPMF m p r := fun r => by ring
    rw [Finset.sum_congr rfl fun r _ => hexp r]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
               sum_binomPMF_var, sum_binomPMF_mean, sum_binomPMF]
    dsimp only [v]; ring
  rw [← Finset.mul_sum, hrhs] at hpoint
  have hdiv : ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)),
      binomPMF m p r ≤ (v + u ^ 2) / (d + u) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hdu)).mpr hpoint
  refine hdiv.trans_eq ?_
  dsimp [u]
  field_simp [ne_of_gt hd, ne_of_gt hden]
  ring

/-- One-sided Cantelli inequality for the lower tail of `Bin(m, p)`. -/
lemma cantelli_binom_lower {m : ℕ} {p d : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d) :
    ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d), binomPMF m p r ≤
      ((m : ℝ) * p * (1 - p)) / ((m : ℝ) * p * (1 - p) + d ^ 2) := by
  set v := (m : ℝ) * p * (1 - p)
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hp0) (sub_nonneg.mpr hp1)
  have hden : 0 < v + d ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos hd)
  set u := v / d
  have hu : 0 ≤ u := div_nonneg hv (le_of_lt hd)
  have hdu : 0 < d + u := add_pos_of_pos_of_nonneg hd hu
  have hpoint : ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d),
      (d + u) ^ 2 * binomPMF m p r ≤
      ∑ r ∈ Finset.range (m + 1), (((m : ℝ) * p - (r : ℝ)) + u) ^ 2 * binomPMF m p r := by
    calc ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d),
            (d + u) ^ 2 * binomPMF m p r
        ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d),
            (((m : ℝ) * p - (r : ℝ)) + u) ^ 2 * binomPMF m p r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hle : (r : ℝ) ≤ (m : ℝ) * p - d := (Finset.mem_filter.mp hr).2
          have hge : d + u ≤ ((m : ℝ) * p - (r : ℝ)) + u := by linarith
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq' (by linarith) hge) (binomPMF_nonneg hp0 hp1 r)
      _ ≤ ∑ r ∈ Finset.range (m + 1),
            (((m : ℝ) * p - (r : ℝ)) + u) ^ 2 * binomPMF m p r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ =>
            mul_nonneg (sq_nonneg _) (binomPMF_nonneg hp0 hp1 r)
  have hrhs : ∑ r ∈ Finset.range (m + 1), (((m : ℝ) * p - (r : ℝ)) + u) ^ 2 * binomPMF m p r =
      v + u ^ 2 := by
    have hexp : ∀ r : ℕ, (((m : ℝ) * p - (r : ℝ)) + u) ^ 2 * binomPMF m p r =
        ((r : ℝ) - (m : ℝ) * p) ^ 2 * binomPMF m p r -
        2 * u * ((r : ℝ) * binomPMF m p r) +
        2 * u * ((m : ℝ) * p) * binomPMF m p r +
        u ^ 2 * binomPMF m p r := fun r => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
             sum_binomPMF_var, sum_binomPMF_mean, sum_binomPMF]
    dsimp [v]; ring
  rw [← Finset.mul_sum, hrhs] at hpoint
  have hdiv : ∑ r ∈ (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d),
      binomPMF m p r ≤ (v + u ^ 2) / (d + u) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hdu)).mpr hpoint
  refine hdiv.trans_eq ?_
  dsimp [u]
  field_simp [ne_of_gt hd, ne_of_gt hden]
  ring

/-- Core RABE error bound from two-sided `(1 - δ)/(2 - δ)` binomial quantiles. -/
theorem rabe_cantelli_error {m k : ℕ} {p δ : ℝ}
    (hm : 1 ≤ m) (_hk : k ≤ m) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hle : (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ k), binomPMF m p r)
    (hge : (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => k ≤ r), binomPMF m p r) :
    |(k : ℝ) / (m : ℝ) - p| ≤ Real.sqrt (p * (1 - p) / ((m : ℝ) * (1 - δ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2δ : 0 < 2 - δ := by linarith
  have hsq : ((k : ℝ) - (m : ℝ) * p) ^ 2 ≤ (m : ℝ) * p * (1 - p) / (1 - δ) := by
    set v := (m : ℝ) * p * (1 - p)
    have hv : 0 ≤ v := mul_nonneg (mul_nonneg (le_of_lt hm_pos) hp0) (sub_nonneg.mpr hp1)
    rcases lt_trichotomy (k : ℝ) ((m : ℝ) * p) with hlt | heq | hgt
    · set d := (m : ℝ) * p - (k : ℝ)
      have hd : 0 < d := sub_pos.mpr hlt
      have hsub : (Finset.range (m + 1)).filter (fun r : ℕ => r ≤ k) =
          (Finset.range (m + 1)).filter (fun r : ℕ => (r : ℝ) ≤ (m : ℝ) * p - d) := by
        ext r; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
        · have : (r : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h2; dsimp only [d]; linarith
        · have : (r : ℝ) ≤ (k : ℝ) := by dsimp only [d] at h2; linarith
          exact Nat.cast_le.mp this
      rw [hsub] at hle
      have hcant := hle.trans (cantelli_binom_lower hp0 hp1 hd)
      have hden : 0 < v + d ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos hd)
      have hcross : (1 - δ) * (v + d ^ 2) ≤ v * (2 - δ) := by
        rw [div_le_div_iff₀ h2δ hden] at hcant
        linarith
      have hdd : (1 - δ) * d ^ 2 ≤ v := by linarith
      have hd2 : d ^ 2 ≤ v / (1 - δ) := (le_div_iff₀' h1δ).mpr hdd
      have heq_sq : ((k : ℝ) - (m : ℝ) * p) ^ 2 = d ^ 2 := by dsimp [d]; ring
      rw [heq_sq]; exact hd2
    · rw [heq, sub_self, zero_pow two_ne_zero]
      exact div_nonneg hv (le_of_lt h1δ)
    · set d := (k : ℝ) - (m : ℝ) * p
      have hd : 0 < d := sub_pos.mpr hgt
      have hsub : (Finset.range (m + 1)).filter (fun r : ℕ => k ≤ r) =
          (Finset.range (m + 1)).filter (fun r : ℕ => (m : ℝ) * p + d ≤ (r : ℝ)) := by
        ext r; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
        · have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr h2; dsimp only [d]; linarith
        · have : (k : ℝ) ≤ (r : ℝ) := by dsimp only [d] at h2; linarith
          exact Nat.cast_le.mp this
      rw [hsub] at hge
      have hcant := hge.trans (cantelli_binom_upper hp0 hp1 hd)
      have hden : 0 < v + d ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos hd)
      have hcross : (1 - δ) * (v + d ^ 2) ≤ v * (2 - δ) := by
        rw [div_le_div_iff₀ h2δ hden] at hcant
        linarith
      have hdd : (1 - δ) * d ^ 2 ≤ v := by linarith
      exact (le_div_iff₀' h1δ).mpr hdd
  have hsq2 : ((k : ℝ) / (m : ℝ) - p) ^ 2 ≤ p * (1 - p) / ((m : ℝ) * (1 - δ)) := by
    have heq : ((k : ℝ) / (m : ℝ) - p) ^ 2 = ((k : ℝ) - (m : ℝ) * p) ^ 2 / (m : ℝ) ^ 2 := by
      field_simp [ne_of_gt hm_pos]
    rw [heq, div_le_iff₀ (sq_pos_of_pos hm_pos)]
    calc ((k : ℝ) - (m : ℝ) * p) ^ 2
        ≤ (m : ℝ) * p * (1 - p) / (1 - δ) := hsq
      _ = p * (1 - p) / ((m : ℝ) * (1 - δ)) * (m : ℝ) ^ 2 := by
          field_simp [ne_of_gt hm_pos, ne_of_gt h1δ]
  calc |(k : ℝ) / (m : ℝ) - p|
      = Real.sqrt (((k : ℝ) / (m : ℝ) - p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (p * (1 - p) / ((m : ℝ) * (1 - δ))) := Real.sqrt_le_sqrt hsq2

lemma rabe_error_le_target {n k : ℕ} {p δ : ℝ}
    (hn : 3 ≤ n) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbound : |(k : ℝ) / (((n - 1) / 2 : ℕ) : ℝ) - p| ≤
      Real.sqrt (p * (1 - p) / ((((n - 1) / 2 : ℕ) : ℝ) * (1 - δ)))) :
    |(k : ℝ) / (((n - 1) / 2 : ℕ) : ℝ) - p| ≤ targetRadius n δ := by
  set m : ℕ := (n - 1) / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have h4m : n - 1 ≤ 4 * m := by dsimp [m]; omega
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpq : p * (1 - p) ≤ 1 / 4 := by
    have hsq : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have h4mR : ((n : ℝ) - 1) ≤ 4 * (m : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((4 * m : ℕ) : ℝ) := Nat.cast_le.mpr h4m
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have h1 : p * (1 - p) / ((m : ℝ) * (1 - δ)) ≤ 1 / (((n : ℝ) - 1) * (1 - δ)) := by
    calc p * (1 - p) / ((m : ℝ) * (1 - δ))
        ≤ (1 / 4) / ((m : ℝ) * (1 - δ)) :=
          div_le_div_of_nonneg_right hpq (mul_nonneg (le_of_lt hm_pos) (le_of_lt h1δ))
      _ = 1 / ((4 * (m : ℝ)) * (1 - δ)) := by
          field_simp [ne_of_gt hm_pos, ne_of_gt h1δ]
      _ ≤ 1 / (((n : ℝ) - 1) * (1 - δ)) := by
          refine one_div_le_one_div_of_le (mul_pos hn1_pos h1δ) ?_
          exact mul_le_mul_of_nonneg_right h4mR (le_of_lt h1δ)
  have hsqrt : Real.sqrt (p * (1 - p) / ((m : ℝ) * (1 - δ))) ≤
      1 / Real.sqrt (((n : ℝ) - 1) * (1 - δ)) := by
    calc Real.sqrt (p * (1 - p) / ((m : ℝ) * (1 - δ)))
        ≤ Real.sqrt (1 / (((n : ℝ) - 1) * (1 - δ))) := Real.sqrt_le_sqrt h1
      _ = 1 / Real.sqrt (((n : ℝ) - 1) * (1 - δ)) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have htarget : 1 / Real.sqrt (((n : ℝ) - 1) * (1 - δ)) ≤ targetRadius n δ := by
    unfold targetRadius
    exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  exact hbound.trans (hsqrt.trans htarget)

/-! ### Communicating cMP: Stationary Hitting Policy -/

/-- `ReachableIn E s k u` holds if `s` is reachable from `u` in at most `k` positive-probability steps. -/
def ReachableIn {S A : Type} [Fintype S] [Fintype A] (E : CMP S A) (s : S) : ℕ → S → Prop
  | 0, u => u = s
  | k + 1, u => u = s ∨ ∃ a : A, ∃ v : S, 0 < E.P u a v ∧ ReachableIn E s k v

lemma reachableIn_succ {S A : Type} [Fintype S] [Fintype A] (E : CMP S A) (s : S) :
    ∀ {k : ℕ} {u : S}, ReachableIn E s k u → ReachableIn E s (k + 1) u
  | 0, _, h => Or.inl h
  | _ + 1, _, Or.inl h => Or.inl h
  | _ + 1, _, Or.inr ⟨a, v, hp, hv⟩ => Or.inr ⟨a, v, hp, reachableIn_succ E s hv⟩

lemma reachableIn_mono {S A : Type} [Fintype S] [Fintype A] (E : CMP S A) (s : S) :
    ∀ {k₁ k₂ : ℕ} {u : S}, k₁ ≤ k₂ → ReachableIn E s k₁ u → ReachableIn E s k₂ u := by
  intro k₁ k₂ u hle h
  induction hle with
  | refl => exact h
  | step _ ih => exact reachableIn_succ E s ih

lemma reachableIn_of_communicating {S A : Type} [Fintype S] [Fintype A]
    (E : CMP S A) (s u : S) : ∃ k : ℕ, ReachableIn E s k u := by
  rcases E.communicating u s with ⟨k, path, acts, h0, hk, hpos⟩
  refine ⟨k, ?_⟩
  have haux : ∀ j : ℕ, (hj : j ≤ k) → ReachableIn E s (k - j) (path ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j hj
    induction hdiff : k - j generalizing j with
    | zero =>
      have hjk : j = k := by omega
      subst hjk
      simpa [ReachableIn] using hk
    | succ d ih =>
      have hjlt : j < k := by omega
      have hsucc : k - (j + 1) = d := by omega
      refine Or.inr ⟨acts ⟨j, hjlt⟩, path ⟨j + 1, Nat.succ_lt_succ hjlt⟩, ?_, ih (j + 1) (by omega) hsucc⟩
      exact hpos ⟨j, hjlt⟩
  simpa [h0] using haux 0 (Nat.zero_le k)

/-- From any communicating cMP and target `(s, a)`, there is a stationary policy `f : S → A`
with `f s = a`, horizon `d`, and `γ > 0` such that hitting `(s, a)` within `d` steps has
probability at least `γ` from every starting state. -/
lemma exists_hitting_stationary {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (a : A) :
    ∃ (f : S → A) (d : ℕ) (γ : ℝ),
      f s = a ∧ 0 < γ ∧ γ ≤ 1 ∧
      ∀ u : S, γ ≤ probFin E (fun _ v => f v) u (d + 1) {[(.eventually, {(s, a)})]} := by
  classical
  let dist : S → ℕ := fun u => Nat.find (reachableIn_of_communicating E s u)
  have hdist_spec : ∀ u : S, ReachableIn E s (dist u) u := fun u =>
    Nat.find_spec (reachableIn_of_communicating E s u)
  have hdist_min : ∀ u : S, ∀ k < dist u, ¬ ReachableIn E s k u := fun u k hk =>
    Nat.find_min (reachableIn_of_communicating E s u) hk
  have hdist_s : dist s = 0 := by
    by_contra hne
    exact hdist_min s 0 (Nat.pos_of_ne_zero hne) rfl
  have hstep_choice : ∀ u : S, u ≠ s →
      ∃ act : A, ∃ v : S, 0 < E.P u act v ∧ dist v + 1 = dist u := by
    intro u hne
    have hpos : 0 < dist u := by
      by_contra h0
      have hd0 : dist u = 0 := by omega
      have hreach := hdist_spec u
      rw [hd0] at hreach
      exact hne hreach
    obtain ⟨k, hk⟩ : ∃ k, dist u = k + 1 := ⟨dist u - 1, by omega⟩
    have hreach := hdist_spec u
    rw [hk] at hreach
    rcases hreach with rfl | ⟨act, v, hp, hv⟩
    · exact (hne rfl).elim
    · refine ⟨act, v, hp, ?_⟩
      have hdv_le : dist v ≤ k := Nat.find_min' (reachableIn_of_communicating E s v) hv
      have hdv_ge : k ≤ dist v := by
        by_contra hlt
        push Not at hlt
        have hreach_u : ReachableIn E s (dist v + 1) u :=
          Or.inr ⟨act, v, hp, hdist_spec v⟩
        exact hdist_min u (dist v + 1) (by omega) hreach_u
      omega
  let f : S → A := fun u =>
    if h : u = s then a else (hstep_choice u h).choose
  let nxt : S → S := fun u =>
    if h : u = s then s else (hstep_choice u h).choose_spec.choose
  have hfs : f s = a := by simp [f]
  have hstep_pos : ∀ u : S, u ≠ s → 0 < E.P u (f u) (nxt u) := by
    intro u hne
    simp only [f, nxt, dif_neg hne]
    exact (hstep_choice u hne).choose_spec.choose_spec.1
  have hstep_dist : ∀ u : S, u ≠ s → dist (nxt u) + 1 = dist u := by
    intro u hne
    simp only [nxt, dif_neg hne]
    exact (hstep_choice u hne).choose_spec.choose_spec.2
  let d : ℕ := Finset.univ.sup dist
  have hdist_le : ∀ u : S, dist u ≤ d := fun u => Finset.le_sup (f := dist) (Finset.mem_univ u)
  -- Minimum positive edge probability over all `u ≠ s`
  let edgeProb : S → ℝ := fun u => if u = s then 1 else E.P u (f u) (nxt u)
  have hedge_pos : ∀ u : S, 0 < edgeProb u := by
    intro u
    by_cases h : u = s
    · simp [edgeProb, h]
    · simp [edgeProb, h, hstep_pos u h]
  have hedge_le_one : ∀ u : S, edgeProb u ≤ 1 := by
    intro u
    by_cases h : u = s
    · simp [edgeProb, h]
    · simp [edgeProb, h, E.le_one]
  let pmin : ℝ := Finset.univ.inf' ⟨s, Finset.mem_univ s⟩ edgeProb
  have hpmin_pos : 0 < pmin := by
    rcases Finset.exists_mem_eq_inf' ⟨s, Finset.mem_univ s⟩ edgeProb with ⟨u, _, hu⟩
    dsimp only [pmin]; rw [hu]; exact hedge_pos u
  have hpmin_le : ∀ u : S, pmin ≤ edgeProb u := fun u =>
    Finset.inf'_le edgeProb (Finset.mem_univ u)
  have hpmin_le_one : pmin ≤ 1 := (hpmin_le s).trans (hedge_le_one s)
  refine ⟨f, d, pmin ^ d, hfs, pow_pos hpmin_pos d, pow_le_one₀ (le_of_lt hpmin_pos) hpmin_le_one, ?_⟩
  -- Prove by induction on `k = dist u` that `pmin ^ k ≤ probFin ... (k + 1) ...`
  have hmain : ∀ k : ℕ, ∀ u : S, dist u = k →
      pmin ^ k ≤ probFin E (fun _ v => f v) u (k + 1) {[(.eventually, {(s, a)})]} := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hus : u = s := by
        have hr := hdist_spec u; rw [hu] at hr; exact hr
      rw [hus]
      have hstep_hit : stepComp {[(.eventually, {(s, a)})]} (s, a) = {[]} := by
        simp [stepComp, stepSeq]
      have hnot_nil : [] ∉ ({[(.eventually, {(s, a)})]} : Finset (SeqGoal S A)) := by simp
      rw [pow_zero, probFin]
      dsimp only
      rw [if_neg hnot_nil, hfs, hstep_hit]
      simp only [show ∀ s' : S, probFin E (Policy.shift (fun _ v => f v) s a) s' 0 {[]} = 1 from
        fun s' => probFin_done E _ _ _ (by simp), mul_one, E.sum_one, le_refl]
    | succ k ih =>
      intro u hu
      have hne : u ≠ s := by
        intro heq; subst heq; omega
      have hstep_d : dist (nxt u) = k := by
        have := hstep_dist u hne; omega
      have hstep_p : pmin ≤ E.P u (f u) (nxt u) := by
        have := hpmin_le u
        simpa [edgeProb, hne] using this
      have hnot_in : (u, f u) ∉ ({(s, a)} : Finset (S × A)) := by
        simp [hne]
      have hshift : Policy.shift (fun _ v => f v) u (f u) = (fun _ v => f v) := rfl
      have hstep_miss : stepComp {[(.eventually, {(s, a)})]} (u, f u) = {[(.eventually, {(s, a)})]} := by
        simp [stepComp, stepSeq, hnot_in]
      have hnot_nil : [] ∉ ({[(.eventually, {(s, a)})]} : Finset (SeqGoal S A)) := by simp
      simp only [probFin, hnot_nil, ↓reduceIte, hstep_miss, hshift]
      calc pmin ^ (k + 1)
          = pmin * pmin ^ k := by ring
        _ ≤ E.P u (f u) (nxt u) * probFin E (fun _ v => f v) (nxt u) (k + 1) {[(.eventually, {(s, a)})]} :=
            mul_le_mul hstep_p (ih (nxt u) hstep_d) (pow_nonneg (le_of_lt hpmin_pos) k) (E.nonneg _ _ _)
        _ ≤ ∑ s' : S, E.P u (f u) s' * probFin E (fun _ v => f v) s' (k + 1) {[(.eventually, {(s, a)})]} :=
            Finset.single_le_sum
              (f := fun s' => E.P u (f u) s' * probFin E (fun _ v => f v) s' (k + 1) {[(.eventually, {(s, a)})]})
              (fun s' _ => mul_nonneg (E.nonneg _ _ _) (probFin_nonneg E _ _ _ _))
              (Finset.mem_univ (nxt u))
  intro u
  have h1 : pmin ^ d ≤ pmin ^ dist u :=
    pow_le_pow_of_le_one (le_of_lt hpmin_pos) hpmin_le_one (hdist_le u)
  have h2 : pmin ^ dist u ≤ probFin E (fun _ v => f v) u (dist u + 1) {[(.eventually, {(s, a)})]} :=
    hmain (dist u) u rfl
  have h3 : probFin E (fun _ v => f v) u (dist u + 1) {[(.eventually, {(s, a)})]} ≤
      probFin E (fun _ v => f v) u (d + 1) {[(.eventually, {(s, a)})]} :=
    probFin_mono_horizon E _ _ _ (Nat.succ_le_succ (hdist_le u))
  exact h1.trans (h2.trans h3)

/-! ### RABE Either-Or Goals and Exact Binomial Optimal Values -/

/-- One trial pair in the RABE goal: reach `(s, a)` eventually, then check `S_{T+1} = s'` (if `b`)
or `S_{T+1} ≠ s'` (if `¬ b`) immediately via `Now`. -/
def rabeTrial {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) (b : Bool) : SeqGoal S A :=
  [(.eventually, {(s, a)}),
   (.now, Finset.univ.filter fun u : S × A => decide (u.1 = s') = b)]

/-- Tail sequential goal for a bitstring `ω : List Bool` of hit/miss outcomes. -/
def rabeTailSeq {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) : List Bool → SeqGoal S A
  | [] => []
  | b :: rest => rabeTrial s a s' b ++ rabeTailSeq s a s' rest

lemma rabeTailSeq_length {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) (ω : List Bool) :
    (rabeTailSeq s a s' ω).length = 2 * ω.length := by
  induction ω with
  | nil => simp [rabeTailSeq]
  | cons b rest ih => simp [rabeTailSeq, rabeTrial, ih]; omega

/-- Raw composite tail goal for a set of length-`m` bitstrings `B`. -/
def rabeTailComp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin m → Bool)) : Finset (SeqGoal S A) :=
  B.image fun ω => rabeTailSeq s a s' (List.ofFn ω)

/-- Residual after hitting `(s, a)` at the start of a trial (before the `Now` check). -/
def rabeMidComp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) : Finset (SeqGoal S A) :=
  B.image fun ω =>
    (.now, Finset.univ.filter fun u : S × A => decide (u.1 = s') = ω 0) ::
      rabeTailSeq s a s' (List.ofFn (fun i : Fin m => ω i.succ))

/-- Restrict a set of length-`(m+1)` bitstrings to those starting with bit `b`. -/
def sliceBits {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) (b : Bool) : Finset (Fin m → Bool) :=
  (B.filter fun ω => ω 0 = b).image (fun ω i => ω i.succ)

/-- Binomial weight of a bitstring `ω : Fin m → Bool` under success probability `p`. -/
def bitWeight {m : ℕ} (p : ℝ) (ω : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ω i then p else 1 - p

/-- Total binomial weight of a set of bitstrings `B`. -/
def bitsProb {m : ℕ} (p : ℝ) (B : Finset (Fin m → Bool)) : ℝ :=
  ∑ ω ∈ B, bitWeight p ω

lemma bitWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : Fin m → Bool) :
    0 ≤ bitWeight p ω :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma bitsProb_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset (Fin m → Bool)) :
    0 ≤ bitsProb p B :=
  Finset.sum_nonneg fun ω _ => bitWeight_nonneg hp0 hp1 ω

lemma bitsProb_split {m : ℕ} (p : ℝ) (B : Finset (Fin (m + 1) → Bool)) :
    bitsProb p B = p * bitsProb p (sliceBits B true) + (1 - p) * bitsProb p (sliceBits B false) := by
  unfold bitsProb
  have hpart : B = B.filter (fun ω => ω 0 = true) ∪ B.filter (fun ω => ω 0 = false) := by
    ext ω; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; cases hb : ω 0 <;> simp [h]
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (B.filter fun ω => ω 0 = true) (B.filter fun ω => ω 0 = false) := by
    rw [Finset.disjoint_filter]
    intro ω _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  conv_lhs => rw [hpart, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.mul_sum]
    unfold sliceBits
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ω hω => ?_
      have h0 : ω 0 = true := (Finset.mem_filter.mp hω).2
      unfold bitWeight
      rw [Fin.prod_univ_succ, h0]; simp
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have h1 : ω₁ 0 = true := (Finset.mem_filter.mp hω₁).2
      have h2 : ω₂ 0 = true := (Finset.mem_filter.mp hω₂).2
      funext i
      refine Fin.cases (by rw [h1, h2]) (fun j => congr_fun heq j) i
  · rw [Finset.mul_sum]
    unfold sliceBits
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ω hω => ?_
      have h0 : ω 0 = false := (Finset.mem_filter.mp hω).2
      unfold bitWeight
      rw [Fin.prod_univ_succ, h0]; simp
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have h1 : ω₁ 0 = false := (Finset.mem_filter.mp hω₁).2
      have h2 : ω₂ 0 = false := (Finset.mem_filter.mp hω₂).2
      funext i
      refine Fin.cases (by rw [h1, h2]) (fun j => congr_fun heq j) i

lemma stepComp_rabeTailComp_miss {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool))
    {u : S} {act : A} (hne : (u, act) ≠ (s, a)) :
    stepComp (rabeTailComp s a s' B) (u, act) = rabeTailComp s a s' B := by
  ext σ
  simp only [stepComp, rabeTailComp, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨ω, hω, rfl⟩, hmem⟩
    rw [List.ofFn_succ] at hmem
    simp only [rabeTailSeq, rabeTrial, List.cons_append, List.nil_append, stepSeq,
               Finset.mem_singleton, hne, ↓reduceIte] at hmem
    refine ⟨ω, hω, ?_⟩
    rw [List.ofFn_succ]
    simpa [rabeTailSeq, rabeTrial] using hmem.symm
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨rabeTailSeq s a s' (List.ofFn ω), ⟨ω, hω, rfl⟩, ?_⟩
    rw [List.ofFn_succ]
    simp [rabeTailSeq, rabeTrial, stepSeq, hne]

lemma stepComp_rabeTailComp_hit {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) :
    stepComp (rabeTailComp s a s' B) (s, a) = rabeMidComp s a s' B := by
  ext σ
  simp only [stepComp, rabeTailComp, rabeMidComp, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨ω, hω, rfl⟩, hmem⟩
    rw [List.ofFn_succ] at hmem
    simp only [rabeTailSeq, rabeTrial, List.cons_append, List.nil_append, stepSeq,
               Finset.mem_singleton, ↓reduceIte] at hmem
    exact ⟨ω, hω, hmem.symm⟩
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨rabeTailSeq s a s' (List.ofFn ω), ⟨ω, hω, rfl⟩, ?_⟩
    rw [List.ofFn_succ]
    simp [rabeTailSeq, rabeTrial, stepSeq]

lemma stepComp_rabeMidComp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) (u : S) (act : A) :
    stepComp (rabeMidComp s a s' B) (u, act) =
      rabeTailComp s a s' (sliceBits B (decide (u = s'))) := by
  ext σ
  simp only [stepComp, rabeMidComp, rabeTailComp, sliceBits, Finset.mem_biUnion, Finset.mem_image,
             Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨ω, hω, rfl⟩, hmem⟩
    simp only [stepSeq, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    split_ifs at hmem with heq
    · simp only [Finset.mem_singleton] at hmem
      exact ⟨fun i => ω i.succ, ⟨ω, ⟨hω, heq.symm⟩, rfl⟩, hmem.symm⟩
    · simp at hmem
  · rintro ⟨ω', ⟨ω, ⟨hω, h0⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨ω, hω, rfl⟩, ?_⟩
    simp [stepSeq, h0]

lemma nil_not_mem_rabeTailComp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) :
    [] ∉ rabeTailComp s a s' B := by
  simp only [rabeTailComp, Finset.mem_image, not_exists, not_and]
  intro ω _ heq
  have hlen := congr_arg List.length heq
  rw [rabeTailSeq_length, List.length_ofFn] at hlen
  simp at hlen

lemma nil_not_mem_rabeMidComp {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool)) :
    [] ∉ rabeMidComp s a s' B := by
  simp [rabeMidComp]

/-- Universal upper bound: NO policy can exceed `bitsProb (E.P s a s') B` on `rabeTailComp`. -/
lemma probFin_rabeTailComp_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (a : A) (s' : S) :
    ∀ (T : ℕ) {m : ℕ} (π : Policy S A) (u : S) (B : Finset (Fin m → Bool)),
      probFin E π u T (rabeTailComp s a s' B) ≤ bitsProb (E.P s a s') B := by
  intro T
  induction T using Nat.strong_induction_on with
  | h T ih =>
    intro m π u B
    cases m with
    | zero =>
      by_cases hne : B.Nonempty
      · rcases hne with ⟨ω, hω⟩
        have hB : B = {ω} := by
          ext ω'
          have : ω' = ω := Subsingleton.elim ω' ω
          subst this; simp [hω]
        rw [hB]
        simp [bitsProb, bitWeight, probFin_le_one]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [rabeTailComp, bitsProb, probFin_empty]
    | succ m =>
      cases T with
      | zero =>
        simp only [probFin, nil_not_mem_rabeTailComp, ↓reduceIte]
        exact bitsProb_nonneg (E.nonneg _ _ _) (E.le_one _ _ _) B
      | succ T =>
        simp only [probFin, nil_not_mem_rabeTailComp, ↓reduceIte]
        by_cases hhit : (u, π [] u) = (s, a)
        · have hu : u = s := (Prod.mk.inj hhit).1
          have ha : π [] u = a := (Prod.mk.inj hhit).2
          rw [hhit, stepComp_rabeTailComp_hit, ha, hu]
          cases T with
          | zero =>
            simp only [probFin, nil_not_mem_rabeMidComp, ↓reduceIte, mul_zero, Finset.sum_const_zero]
            exact bitsProb_nonneg (E.nonneg _ _ _) (E.le_one _ _ _) B
          | succ T =>
            have hstep_mid : ∀ v : S,
                probFin E (π.shift s a) v (T + 1) (rabeMidComp s a s' B) ≤
                  bitsProb (E.P s a s') (sliceBits B (decide (v = s'))) := by
              intro v
              simp only [probFin, nil_not_mem_rabeMidComp, ↓reduceIte, stepComp_rabeMidComp]
              calc ∑ w : S, E.P v ((π.shift s a) [] v) w *
                    probFin E ((π.shift s a).shift v ((π.shift s a) [] v)) w T
                      (rabeTailComp s a s' (sliceBits B (decide (v = s'))))
                  ≤ ∑ w : S, E.P v ((π.shift s a) [] v) w *
                      bitsProb (E.P s a s') (sliceBits B (decide (v = s'))) :=
                    Finset.sum_le_sum fun w _ =>
                      mul_le_mul_of_nonneg_left
                        (ih T (by omega) _ _ _) (E.nonneg _ _ _)
                _ = bitsProb (E.P s a s') (sliceBits B (decide (v = s'))) := by
                    rw [← Finset.sum_mul, E.sum_one, one_mul]
            calc ∑ v : S, E.P s a v * probFin E (π.shift s a) v (T + 1) (rabeMidComp s a s' B)
                ≤ ∑ v : S, E.P s a v * bitsProb (E.P s a s') (sliceBits B (decide (v = s'))) :=
                  Finset.sum_le_sum fun v _ =>
                    mul_le_mul_of_nonneg_left (hstep_mid v) (E.nonneg _ _ _)
              _ = E.P s a s' * bitsProb (E.P s a s') (sliceBits B true) +
                  (1 - E.P s a s') * bitsProb (E.P s a s') (sliceBits B false) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
                  simp only [decide_true]
                  congr 1
                  have hother : ∑ v ∈ Finset.univ.erase s',
                      E.P s a v * bitsProb (E.P s a s') (sliceBits B (decide (v = s'))) =
                      (∑ v ∈ Finset.univ.erase s', E.P s a v) *
                        bitsProb (E.P s a s') (sliceBits B false) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun v hv => ?_
                    have hne : v ≠ s' := (Finset.mem_erase.mp hv).1
                    simp [hne]
                  rw [hother]
                  have hsum_erase : ∑ v ∈ Finset.univ.erase s', E.P s a v = 1 - E.P s a s' := by
                    have := E.sum_one s a
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')] at this
                    linarith
                  rw [hsum_erase]
              _ = bitsProb (E.P s a s') B := (bitsProb_split (E.P s a s') B).symm
        · rw [stepComp_rabeTailComp_miss s a s' B hhit]
          calc ∑ v : S, E.P u (π [] u) v *
                probFin E (π.shift u (π [] u)) v T (rabeTailComp s a s' B)
              ≤ ∑ v : S, E.P u (π [] u) v * bitsProb (E.P s a s') B :=
                Finset.sum_le_sum fun v _ =>
                  mul_le_mul_of_nonneg_left (ih T (by omega) _ _ _) (E.nonneg _ _ _)
            _ = bitsProb (E.P s a s') B := by rw [← Finset.sum_mul, E.sum_one, one_mul]

lemma prob_rabeTailComp_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (a : A) (s' : S) {m : ℕ} (π : Policy S A) (u : S)
    (B : Finset (Fin m → Bool)) :
    prob E π u (rabeTailComp s a s' B) ≤ bitsProb (E.P s a s') B :=
  ciSup_le fun T => probFin_rabeTailComp_le E s a s' T π u B

/-- Stationary-phase policy that repeatedly hits `(s, a)` using `f` (with `f s = a`),
skipping one step immediately after each hit to pass the `Now` check. -/
def rabePolicy {S A : Type} [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (f : S → A) : Policy S A :=
  fun h u =>
    match h with
    | (u_prev, a_prev) :: _ => if u_prev = s ∧ a_prev = a then a else f u
    | [] => f u

/-- Auxiliary: probability of hitting `(s, a)` and then achieving at least `c` on the post-hit
continuation, starting from any `u`, under stationary `f`. -/
lemma rabe_hit_block {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (a : A) (s' : S) {m : ℕ} (B : Finset (Fin (m + 1) → Bool))
    (f : S → A) (hfs : f s = a) (d : ℕ) (γ : ℝ)
    (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hhit : ∀ u : S, γ ≤ probFin E (fun _ v => f v) u (d + 1) {[(.eventually, {(s, a)})]})
    (T₀ : ℕ) (c : ℝ) (hc0 : 0 ≤ c) (_hc1 : c ≤ 1)
    (hpost : ∀ _v : S,
      c ≤ ∑ w : S, E.P s a w * probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B)) :
    ∀ q : ℕ, ∀ u : S,
      (1 - (1 - γ) ^ q) * c ≤
        probFin E (fun _ v => f v) u (q * (d + 1) + T₀ + 2) (rabeTailComp s a s' B) := by
  -- Note: under stationary policy `fun _ v => f v`, we don't even need history switching because
  -- `rabeMidComp` accepts ANY action at `w`!
  -- Wait: `probFin` with stationary `fun _ v => f v` ALREADY works for EVERY trial!
  intro q
  induction q with
  | zero =>
    intro u
    simp [probFin_nonneg]
  | succ q ih =>
    -- Prove a helper: for any horizon `K` and any `u`, running `K` steps to hit `(s, a)` gives
    -- `probFin ... (K + T₀ + 2) ≥ h_K * c + (1 - h_K) * tail_val`
    have hstep : ∀ K : ℕ, ∀ u : S,
        probFin E (fun _ v => f v) u K {[(.eventually, {(s, a)})]} * c +
        (1 - probFin E (fun _ v => f v) u K {[(.eventually, {(s, a)})]}) * ((1 - (1 - γ) ^ q) * c) ≤
        probFin E (fun _ v => f v) u (K + (q * (d + 1) + T₀ + 2)) (rabeTailComp s a s' B) := by
      intro K
      induction K with
      | zero =>
        intro u
        have h0 : probFin E (fun _ v => f v) u 0 {[(.eventually, {(s, a)})]} = 0 := by
          simp [probFin]
        rw [h0, zero_mul, zero_add, sub_zero, one_mul, zero_add]
        exact ih u
      | succ K ihK =>
        intro u
        have hshift : Policy.shift (fun _ v => f v) u (f u) = (fun _ v => f v) := rfl
        by_cases hus : u = s
        · rw [hus]
          have hnot_nil : [] ∉ ({[(.eventually, {(s, a)})]} : Finset (SeqGoal S A)) := by simp
          have hstep_hit : stepComp {[(.eventually, {(s, a)})]} (s, a) = {[]} := by
            simp [stepComp, stepSeq]
          have hhit_eq : probFin E (fun _ v => f v) s (K + 1) {[(.eventually, {(s, a)})]} = 1 := by
            rw [probFin]
            dsimp only
            rw [if_neg hnot_nil, hfs, hstep_hit]
            simp only [show ∀ w : S, probFin E (Policy.shift (fun _ v => f v) s a) w K {[]} = 1 from
              fun w => probFin_done E _ _ _ (by simp), mul_one, E.sum_one]
          rw [hhit_eq, one_mul, sub_self, zero_mul, add_zero]
          have hTle : T₀ + 2 ≤ (K + 1) + (q * (d + 1) + T₀ + 2) := by omega
          refine (hpost s).trans ?_
          have heq : probFin E (fun _ v => f v) s (T₀ + 2) (rabeTailComp s a s' B) =
              ∑ w : S, E.P s a w * probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B) := by
            conv_lhs => rw [show T₀ + 2 = (T₀ + 1) + 1 from rfl, probFin]
            dsimp only
            rw [if_neg (nil_not_mem_rabeTailComp s a s' B), hfs, stepComp_rabeTailComp_hit]
            rfl
          rw [← heq]
          exact probFin_mono_horizon E _ _ _ hTle
        · have hne : (u, f u) ≠ (s, a) := fun h => hus (Prod.mk.inj h).1
          have hnot_in : (u, f u) ∉ ({(s, a)} : Finset (S × A)) := by simp [hne]
          have hnot_nil : [] ∉ ({[(.eventually, {(s, a)})]} : Finset (SeqGoal S A)) := by simp
          have hstep_miss1 : stepComp {[(.eventually, {(s, a)})]} (u, f u) = {[(.eventually, {(s, a)})]} := by
            simp [stepComp, stepSeq, hnot_in]
          have hstep_miss2 : stepComp (rabeTailComp s a s' B) (u, f u) = rabeTailComp s a s' B :=
            stepComp_rabeTailComp_miss s a s' B hne
          have hadd : (K + 1) + (q * (d + 1) + T₀ + 2) = (K + (q * (d + 1) + T₀ + 2)) + 1 := by omega
          rw [hadd]
          have hlhs_eq : probFin E (fun _ v => f v) u (K + 1) {[(.eventually, {(s, a)})]} =
              ∑ v : S, E.P u (f u) v * probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]} := by
            conv_lhs => rw [probFin]
            dsimp only
            rw [if_neg hnot_nil, hstep_miss1]
            rfl
          have hrhs_eq : probFin E (fun _ v => f v) u ((K + (q * (d + 1) + T₀ + 2)) + 1) (rabeTailComp s a s' B) =
              ∑ v : S, E.P u (f u) v * probFin E (fun _ z => f z) v (K + (q * (d + 1) + T₀ + 2)) (rabeTailComp s a s' B) := by
            conv_lhs => rw [probFin]
            dsimp only
            rw [if_neg (nil_not_mem_rabeTailComp s a s' B), hstep_miss2]
            rfl
          rw [hlhs_eq, hrhs_eq]
          have hlin : (∑ v : S, E.P u (f u) v * probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]}) * c +
              (1 - ∑ v : S, E.P u (f u) v * probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]}) *
                ((1 - (1 - γ) ^ q) * c) =
              ∑ v : S, E.P u (f u) v *
                (probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]} * c +
                 (1 - probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]}) *
                   ((1 - (1 - γ) ^ q) * c)) := by
            have h1 : (1 : ℝ) - ∑ v : S, E.P u (f u) v * probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]} =
                ∑ v : S, E.P u (f u) v * (1 - probFin E (fun _ z => f z) v K {[(.eventually, {(s, a)})]}) := by
              simp only [mul_sub, mul_one, Finset.sum_sub_distrib, E.sum_one]
            rw [h1, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hlin]
          exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ihK v) (E.nonneg _ _ _)
    intro u
    have hcalc : (q + 1) * (d + 1) + T₀ + 2 = (d + 1) + (q * (d + 1) + T₀ + 2) := by ring
    rw [hcalc]
    refine le_trans ?_ (hstep (d + 1) u)
    set p_hit := probFin E (fun _ v => f v) u (d + 1) {[(.eventually, {(s, a)})]}
    have hph : γ ≤ p_hit := hhit u
    have hpow : 0 ≤ (1 - γ) ^ q := pow_nonneg (by linarith) q
    have : (1 - (1 - γ) ^ (q + 1)) * c = (γ + (1 - γ) * (1 - (1 - γ) ^ q)) * c := by ring
    rw [this]
    have hdiff : p_hit * c + (1 - p_hit) * ((1 - (1 - γ) ^ q) * c) -
        (γ + (1 - γ) * (1 - (1 - γ) ^ q)) * c =
        (p_hit - γ) * (1 - γ) ^ q * c := by ring
    have hnn : 0 ≤ (p_hit - γ) * (1 - γ) ^ q * c :=
      mul_nonneg (mul_nonneg (by linarith) hpow) hc0
    linarith

lemma bitsProb_le_one {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : Finset (Fin m → Bool)) : bitsProb p B ≤ 1 := by
  induction m with
  | zero =>
    by_cases hne : B.Nonempty
    · rcases hne with ⟨ω, hω⟩
      have hB : B = {ω} := by
        ext ω'; have : ω' = ω := Subsingleton.elim ω' ω; subst this; simp [hω]
      rw [hB]; simp [bitsProb, bitWeight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp [bitsProb]
  | succ m ih =>
    rw [bitsProb_split]
    have h1 := ih (sliceBits B true)
    have h2 := ih (sliceBits B false)
    nlinarith

lemma bitsProb_univ {m : ℕ} (p : ℝ) :
    bitsProb p (Finset.univ : Finset (Fin m → Bool)) = 1 := by
  induction m with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim ω Fin.elim0
    rw [huniv]; simp [bitsProb, bitWeight]
  | succ m ih =>
    rw [bitsProb_split]
    have hst : sliceBits (Finset.univ : Finset (Fin (m + 1) → Bool)) true = Finset.univ := by
      ext ω; simp only [sliceBits, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨Fin.cons true ω, rfl, by funext i; simp⟩
    have hsf : sliceBits (Finset.univ : Finset (Fin (m + 1) → Bool)) false = Finset.univ := by
      ext ω; simp only [sliceBits, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨Fin.cons false ω, rfl, by funext i; simp⟩
    rw [hst, hsf, ih]; ring

/-- Achieving lower bound: the stationary hitting policy `fun _ v => f v` achieves the full
binomial probability `bitsProb (E.P s a s') B` on `rabeTailComp` in any communicating cMP! -/
lemma prob_rabeTailComp_ge {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (a : A) (s' : S) :
    ∃ f : S → A, f s = a ∧
      ∀ (m : ℕ) (B : Finset (Fin m → Bool)) (u : S),
        bitsProb (E.P s a s') B ≤ prob E (fun _ v => f v) u (rabeTailComp s a s' B) := by
  rcases exists_hitting_stationary E s a with ⟨f, d, γ, hfs, hγ0, hγ1, hhit⟩
  refine ⟨f, hfs, ?_⟩
  intro m
  induction m with
  | zero =>
    intro B u
    by_cases hne : B.Nonempty
    · rcases hne with ⟨ω, hω⟩
      have hB : B = {ω} := by
        ext ω'; have : ω' = ω := Subsingleton.elim ω' ω; subst this; simp [hω]
      rw [hB]
      have hdone : [] ∈ rabeTailComp s a s' {ω} := by
        simp [rabeTailComp, rabeTailSeq]
      rw [prob_done E _ _ hdone]
      simp [bitsProb, bitWeight]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [bitsProb, prob_nonneg]
  | succ m ih =>
    intro B u
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hex_true : ∀ v : S, ∃ T : ℕ,
        bitsProb (E.P s a s') (sliceBits B true) - ε / 2 <
          probFin E (fun _ z => f z) v T (rabeTailComp s a s' (sliceBits B true)) := fun v =>
      exists_lt_of_lt_ciSup (lt_of_lt_of_le (by linarith) (ih (sliceBits B true) v))
    have hex_false : ∀ v : S, ∃ T : ℕ,
        bitsProb (E.P s a s') (sliceBits B false) - ε / 2 <
          probFin E (fun _ z => f z) v T (rabeTailComp s a s' (sliceBits B false)) := fun v =>
      exists_lt_of_lt_ciSup (lt_of_lt_of_le (by linarith) (ih (sliceBits B false) v))
    choose Tt hTt using hex_true
    choose Tf hTf using hex_false
    let T₀ : ℕ := max (Finset.univ.sup Tt) (Finset.univ.sup Tf)
    have hmid : ∀ w : S,
        bitsProb (E.P s a s') (sliceBits B (decide (w = s'))) - ε / 2 ≤
          probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B) := by
      intro w
      have hshift : Policy.shift (fun _ z => f z) w (f w) = (fun _ z => f z) := rfl
      simp only [probFin, nil_not_mem_rabeMidComp, ↓reduceIte, stepComp_rabeMidComp, hshift]
      calc bitsProb (E.P s a s') (sliceBits B (decide (w = s'))) - ε / 2
          = ∑ z : S, E.P w (f w) z *
              (bitsProb (E.P s a s') (sliceBits B (decide (w = s'))) - ε / 2) := by
            rw [← Finset.sum_mul, E.sum_one, one_mul]
        _ ≤ ∑ z : S, E.P w (f w) z *
              probFin E (fun _ y => f y) z T₀
                (rabeTailComp s a s' (sliceBits B (decide (w = s')))) := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (E.nonneg _ _ _)
            cases hb : decide (w = s')
            · have hle : Tf z ≤ T₀ := (Finset.le_sup (f := Tf) (Finset.mem_univ z)).trans (le_max_right _ _)
              exact (le_of_lt (hTf z)).trans (probFin_mono_horizon E _ _ _ hle)
            · have hle : Tt z ≤ T₀ := (Finset.le_sup (f := Tt) (Finset.mem_univ z)).trans (le_max_left _ _)
              exact (le_of_lt (hTt z)).trans (probFin_mono_horizon E _ _ _ hle)
    set c := max 0 (bitsProb (E.P s a s') B - ε / 2)
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := by
      have hle1 := bitsProb_le_one (E.nonneg s a s') (E.le_one s a s') B
      exact max_le zero_le_one (by linarith)
    have hpost : ∀ _ : S,
        c ≤ ∑ w : S, E.P s a w * probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B) := by
      intro _
      have hsum_nn : 0 ≤ ∑ w : S, E.P s a w * probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (E.nonneg _ _ _) (probFin_nonneg E _ _ _ _)
      refine max_le hsum_nn ?_
      calc bitsProb (E.P s a s') B - ε / 2
          = E.P s a s' * bitsProb (E.P s a s') (sliceBits B true) +
            (1 - E.P s a s') * bitsProb (E.P s a s') (sliceBits B false) - ε / 2 := by
              rw [bitsProb_split]
        _ = ∑ w : S, E.P s a w *
              (bitsProb (E.P s a s') (sliceBits B (decide (w = s'))) - ε / 2) := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_one, one_mul]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')]
              simp only [decide_true]
              congr 1
              have hother : ∑ w ∈ Finset.univ.erase s',
                  E.P s a w * bitsProb (E.P s a s') (sliceBits B (decide (w = s'))) =
                  (∑ w ∈ Finset.univ.erase s', E.P s a w) *
                    bitsProb (E.P s a s') (sliceBits B false) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w hw => ?_
                have hne : w ≠ s' := (Finset.mem_erase.mp hw).1
                simp [hne]
              rw [hother]
              have hsum_erase : ∑ w ∈ Finset.univ.erase s', E.P s a w = 1 - E.P s a s' := by
                have := E.sum_one s a
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s')] at this
                linarith
              rw [hsum_erase]
        _ ≤ ∑ w : S, E.P s a w * probFin E (fun _ z => f z) w (T₀ + 1) (rabeMidComp s a s' B) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmid w) (E.nonneg _ _ _)
    have hpow_lt : ∃ q : ℕ, (1 - γ) ^ q < ε / 2 :=
      exists_pow_lt_of_lt_one (half_pos hε) (by linarith)
    rcases hpow_lt with ⟨q, hq⟩
    have hblock := rabe_hit_block E s a s' B f hfs d γ hγ0 hγ1 hhit T₀ c hc0 hc1 hpost q u
    have hle_prob := probFin_le_prob E (fun _ v => f v) u (q * (d + 1) + T₀ + 2) (rabeTailComp s a s' B)
    have h1 : (1 - (1 - γ) ^ q) * c ≥ c - ε / 2 := by
      have : (1 - γ) ^ q * c ≤ (1 - γ) ^ q * 1 := mul_le_mul_of_nonneg_left hc1 (pow_nonneg (by linarith) q)
      linarith
    have h2 : bitsProb (E.P s a s') B - ε / 2 ≤ c := le_max_right _ _
    linarith

/-- Weight of a bitstring `ω : Fin m → Bool` equals `p^r (1-p)^(m-r)` where `r` is its Hamming weight. -/
lemma bitWeight_eq_pow {m : ℕ} (p : ℝ) (ω : Fin m → Bool) :
    bitWeight p ω =
      p ^ (Finset.univ.filter fun i : Fin m => ω i = true).card *
      (1 - p) ^ (m - (Finset.univ.filter fun i : Fin m => ω i = true).card) := by
  unfold bitWeight
  set S_t := Finset.univ.filter (fun i : Fin m => ω i = true)
  set S_f := Finset.univ.filter (fun i : Fin m => ω i = false)
  have hpart : (Finset.univ : Finset (Fin m)) = S_t ∪ S_f := by
    ext i; simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    cases ω i <;> simp
  have hdisj : Disjoint S_t S_f := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hcard : S_t.card + S_f.card = m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [← hpart, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  rw [hpart, Finset.prod_union hdisj]
  have hp1 : ∏ i ∈ S_t, (if ω i then p else 1 - p) = p ^ S_t.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : ω i = true := (Finset.mem_filter.mp hi).2
    simp [this]
  have hp2 : ∏ i ∈ S_f, (if ω i then p else 1 - p) = (1 - p) ^ S_f.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have : ω i = false := (Finset.mem_filter.mp hi).2
    simp [this]
  rw [hp1, hp2]
  have hsub : S_f.card = m - S_t.card := by omega
  rw [hsub]

/-- Number of length-`m` bitstrings of Hamming weight `r` is `m.choose r`. -/
lemma card_bitstrings_weight (m r : ℕ) :
    (Finset.univ.filter fun ω : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => ω i = true).card = r).card = m.choose r := by
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun ω => Finset.univ.filter fun i => ω i = true
      invFun := fun s i => decide (i ∈ s)
      left_inv := fun ω => by funext i; cases h : ω i <;> simp [h]
      right_inv := fun s => by ext i; simp }
  have hcard : (Finset.univ.filter fun ω : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => ω i = true).card = r).card =
      (Finset.univ.filter fun s : Finset (Fin m) => s.card = r).card := by
    refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
    · intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hω
    · intro ω₁ _ ω₂ _ heq; exact e.injective heq
    · intro s hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      simpa [e] using hs
  rw [hcard]
  have hpow : (Finset.univ.filter fun s : Finset (Fin m) => s.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin m)) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `bitsProb` of any weight-defined set of bitstrings equals the corresponding sum of `binomPMF`. -/
lemma bitsProb_weight_pred (m : ℕ) (p : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    bitsProb p (Finset.univ.filter fun ω : Fin m → Bool =>
      P (Finset.univ.filter fun i : Fin m => ω i = true).card) =
    ∑ r ∈ (Finset.range (m + 1)).filter P, binomPMF m p r := by
  unfold bitsProb
  have hfib : ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool =>
      P (Finset.univ.filter fun i : Fin m => ω i = true).card), bitWeight p ω =
      ∑ r ∈ (Finset.range (m + 1)).filter P,
        ∑ ω ∈ (Finset.univ.filter (fun ω : Fin m → Bool =>
          P (Finset.univ.filter fun i : Fin m => ω i = true).card)).filter
          (fun ω => (Finset.univ.filter fun i : Fin m => ω i = true).card = r),
          bitWeight p ω := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hω ⊢
    refine ⟨?_, hω⟩
    have hle : (Finset.univ.filter fun i : Fin m => ω i = true).card ≤ m := by
      calc (Finset.univ.filter fun i : Fin m => ω i = true).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := by simp
    omega
  rw [hfib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hPr : P r := (Finset.mem_filter.mp hr).2
  have hfilt : (Finset.univ.filter (fun ω : Fin m → Bool =>
      P (Finset.univ.filter fun i : Fin m => ω i = true).card)).filter
      (fun ω => (Finset.univ.filter fun i : Fin m => ω i = true).card = r) =
      Finset.univ.filter (fun ω : Fin m → Bool =>
        (Finset.univ.filter fun i : Fin m => ω i = true).card = r) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hPr, h⟩
  rw [hfilt]
  have hconst : ∀ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => ω i = true).card = r),
      bitWeight p ω = p ^ r * (1 - p) ^ (m - r) := by
    intro ω hω
    have hw : (Finset.univ.filter fun i : Fin m => ω i = true).card = r := (Finset.mem_filter.mp hω).2
    rw [bitWeight_eq_pow, hw]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_bitstrings_weight, nsmul_eq_mul]
  unfold binomPMF; ring

/-- The RABE either-or composite goal `ψ_{a, b}(k, m)` for transition `(s, a) → s'`,
with commitment actions `a₀ = a` (at most `k` hits) vs `a₀ = b` (more than `k` hits). -/
def rabeBranch {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a : A) (s' : S) (a₀ : A) {m n : ℕ} (hm : 2 * m + 1 ≤ n)
    (B : Finset (Fin m → Bool)) : Finset (SeqGoalLe S A n) :=
  B.image fun ω =>
    ⟨(.now, Finset.univ.filter fun u : S × A => u.2 = a₀) :: rabeTailSeq s a s' (List.ofFn ω),
     by simp [rabeTailSeq_length],
     by simp [rabeTailSeq_length]; omega⟩

/-- Bitstrings of length `m` with weight `≤ k`. -/
def bitsLe (m k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun ω : Fin m → Bool =>
    (Finset.univ.filter fun i : Fin m => ω i = true).card ≤ k

/-- Bitstrings of length `m` with weight `> k`. -/
def bitsGt (m k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun ω : Fin m → Bool =>
    k < (Finset.univ.filter fun i : Fin m => ω i = true).card

lemma bitsLe_nonempty (m k : ℕ) : (bitsLe m k).Nonempty := by
  refine ⟨fun _ => false, ?_⟩
  simp [bitsLe]

lemma bitsGt_nonempty {m k : ℕ} (hk : k < m) : (bitsGt m k).Nonempty := by
  refine ⟨fun _ => true, ?_⟩
  simp [bitsGt, hk]

/-- The full RABE either-or composite goal `ψ_{a, b}(k, m) ∈ Ψ_n` for `k < m` and `2*m + 1 ≤ n`. -/
def rabeGoal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a b : A) (s' : S) {m n : ℕ} (hm : 2 * m + 1 ≤ n) (k : ℕ) : CompGoal S A n :=
  ⟨rabeBranch s a s' a hm (bitsLe m k) ∪ rabeBranch s a s' b hm (bitsGt m k),
   Finset.Nonempty.inl ((bitsLe_nonempty m k).image _)⟩

lemma stepComp_rabeGoal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) {a b : A} (hab : a ≠ b) (s' : S) {m n : ℕ} (hm : 2 * m + 1 ≤ n) (k : ℕ)
    (u : S) (act : A) :
    stepComp (rabeGoal s a b s' hm k).toRaw (u, act) =
      if act = a then rabeTailComp s a s' (bitsLe m k)
      else if act = b then rabeTailComp s a s' (bitsGt m k)
      else ∅ := by
  ext σ
  simp only [stepComp, CompGoal.toRaw, rabeGoal, rabeBranch, Finset.image_union,
             Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  by_cases ha : act = a
  · subst ha
    simp only [↓reduceIte, rabeTailComp, Finset.mem_image]
    constructor
    · rintro ⟨_, (⟨_, ⟨ω, hω, rfl⟩, rfl⟩ | ⟨_, ⟨ω, hω, rfl⟩, rfl⟩), hmem⟩
      · simp only [stepSeq, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
                   Finset.mem_singleton] at hmem
        exact ⟨ω, hω, hmem.symm⟩
      · simp only [stepSeq, Finset.mem_filter, Finset.mem_univ, true_and, hab, ↓reduceIte,
                   Finset.notMem_empty] at hmem
    · rintro ⟨ω, hω, rfl⟩
      refine ⟨_, Or.inl ⟨_, ⟨ω, hω, rfl⟩, rfl⟩, ?_⟩
      simp [stepSeq]
  · by_cases hb : act = b
    · subst hb
      simp only [ha, ↓reduceIte, rabeTailComp, Finset.mem_image]
      constructor
      · rintro ⟨_, (⟨_, ⟨ω, hω, rfl⟩, rfl⟩ | ⟨_, ⟨ω, hω, rfl⟩, rfl⟩), hmem⟩
        · simp only [stepSeq, Finset.mem_filter, Finset.mem_univ, true_and, ha, ↓reduceIte,
                     Finset.notMem_empty] at hmem
        · simp only [stepSeq, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte,
                     Finset.mem_singleton] at hmem
          exact ⟨ω, hω, hmem.symm⟩
      · rintro ⟨ω, hω, rfl⟩
        refine ⟨_, Or.inr ⟨_, ⟨ω, hω, rfl⟩, rfl⟩, ?_⟩
        simp [stepSeq]
    · simp only [ha, hb, ↓reduceIte, Finset.notMem_empty, iff_false]
      rintro ⟨_, (⟨_, ⟨ω, hω, rfl⟩, rfl⟩ | ⟨_, ⟨ω, hω, rfl⟩, rfl⟩), hmem⟩
      · simp [stepSeq, ha] at hmem
      · simp [stepSeq, hb] at hmem

lemma nil_not_mem_rabeGoal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (s : S) (a b : A) (s' : S) {m n : ℕ} (hm : 2 * m + 1 ≤ n) (k : ℕ) :
    [] ∉ (rabeGoal s a b s' hm k).toRaw := by
  simp [CompGoal.toRaw, rabeGoal, rabeBranch]

/-- Exact probability upper bound on `rabeGoal` determined by the policy's first action. -/
lemma prob_rabeGoal_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) {a b : A} (hab : a ≠ b) (s' : S) {m n : ℕ} (hm : 2 * m + 1 ≤ n)
    (k : ℕ) (π : Policy S A) (s₀ : S) :
    prob E π s₀ (rabeGoal s a b s' hm k).toRaw ≤
      if π [] s₀ = a then bitsProb (E.P s a s') (bitsLe m k)
      else if π [] s₀ = b then bitsProb (E.P s a s') (bitsGt m k)
      else 0 := by
  rw [prob_step E π s₀ (nil_not_mem_rabeGoal s a b s' hm k),
      stepComp_rabeGoal s hab s' hm k s₀ (π [] s₀)]
  split_ifs with ha hb
  · calc ∑ v : S, E.P s₀ (π [] s₀) v * prob E (π.shift s₀ (π [] s₀)) v (rabeTailComp s a s' (bitsLe m k))
        ≤ ∑ v : S, E.P s₀ (π [] s₀) v * bitsProb (E.P s a s') (bitsLe m k) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (prob_rabeTailComp_le E s a s' _ v _) (E.nonneg _ _ _)
      _ = bitsProb (E.P s a s') (bitsLe m k) := by rw [← Finset.sum_mul, E.sum_one, one_mul]
  · calc ∑ v : S, E.P s₀ (π [] s₀) v * prob E (π.shift s₀ (π [] s₀)) v (rabeTailComp s a s' (bitsGt m k))
        ≤ ∑ v : S, E.P s₀ (π [] s₀) v * bitsProb (E.P s a s') (bitsGt m k) :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (prob_rabeTailComp_le E s a s' _ v _) (E.nonneg _ _ _)
      _ = bitsProb (E.P s a s') (bitsGt m k) := by rw [← Finset.sum_mul, E.sum_one, one_mul]
  · simp [prob_empty]

/-- Exact optimal value of `rabeGoal` equals `max (P(X ≤ k)) (P(X > k))`. -/
lemma optVal_rabeGoal_ge {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) {a b : A} (hab : a ≠ b) (s' : S) {m n : ℕ} (hm : 2 * m + 1 ≤ n)
    (k : ℕ) (s₀ : S) :
    max (bitsProb (E.P s a s') (bitsLe m k)) (bitsProb (E.P s a s') (bitsGt m k)) ≤
      optVal E s₀ (rabeGoal s a b s' hm k).toRaw := by
  rcases prob_rabeTailComp_ge E s a s' with ⟨f, _, hf⟩
  refine max_le ?_ ?_
  · let πa : Policy S A := fun h u => if h = [] then a else f u
    have hshift : Policy.shift πa s₀ a = (fun _ u => f u) := by
      funext h u; simp [Policy.shift, πa]
    refine le_trans ?_ (prob_le_optVal E πa s₀ (rabeGoal s a b s' hm k).toRaw)
    rw [prob_step E πa s₀ (nil_not_mem_rabeGoal s a b s' hm k)]
    have hfirst : πa [] s₀ = a := rfl
    rw [hfirst, stepComp_rabeGoal s hab s' hm k s₀ a, if_pos rfl, hshift]
    calc bitsProb (E.P s a s') (bitsLe m k)
        = ∑ v : S, E.P s₀ a v * bitsProb (E.P s a s') (bitsLe m k) := by
          rw [← Finset.sum_mul, E.sum_one, one_mul]
      _ ≤ ∑ v : S, E.P s₀ a v * prob E (fun _ u => f u) v (rabeTailComp s a s' (bitsLe m k)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf m (bitsLe m k) v) (E.nonneg _ _ _)
  · let πb : Policy S A := fun h u => if h = [] then b else f u
    have hshift : Policy.shift πb s₀ b = (fun _ u => f u) := by
      funext h u; simp [Policy.shift, πb]
    refine le_trans ?_ (prob_le_optVal E πb s₀ (rabeGoal s a b s' hm k).toRaw)
    rw [prob_step E πb s₀ (nil_not_mem_rabeGoal s a b s' hm k)]
    have hfirst : πb [] s₀ = b := rfl
    rw [hfirst, stepComp_rabeGoal s hab s' hm k s₀ b, if_neg hab.symm, if_pos rfl, hshift]
    calc bitsProb (E.P s a s') (bitsGt m k)
        = ∑ v : S, E.P s₀ b v * bitsProb (E.P s a s') (bitsGt m k) := by
          rw [← Finset.sum_mul, E.sum_one, one_mul]
      _ ≤ ∑ v : S, E.P s₀ b v * prob E (fun _ u => f u) v (rabeTailComp s a s' (bitsGt m k)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hf m (bitsGt m k) v) (E.nonneg _ _ _)

/-- Complementary sum: `bitsProb p (bitsLe m k) + bitsProb p (bitsGt m k) = 1`. -/
lemma bitsProb_le_add_gt (m k : ℕ) (p : ℝ) :
    bitsProb p (bitsLe m k) + bitsProb p (bitsGt m k) = 1 := by
  have hpart : (Finset.univ : Finset (Fin m → Bool)) = bitsLe m k ∪ bitsGt m k := by
    ext ω; simp only [bitsLe, bitsGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    omega
  have hdisj : Disjoint (bitsLe m k) (bitsGt m k) := by
    unfold bitsLe bitsGt
    rw [Finset.disjoint_filter]
    intro ω _ h1 h2; omega
  unfold bitsProb
  rw [← Finset.sum_union hdisj, ← hpart]
  exact bitsProb_univ p

/-- Every `(δ, n)`-bounded agent's first action on `rabeGoal` witnesses the `(1-δ)/(2-δ)`
binomial quantile inequality. -/
lemma bounded_agent_rabe_response {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) {n m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hm : 2 * m + 1 ≤ n)
    (π : Agent S A n) (hπ : IsBoundedAgent E n δ π)
    (s₀ s : S) {a b : A} (hab : a ≠ b) (s' : S) (k : ℕ) :
    (firstAction π (s₀, rabeGoal s a b s' hm k) = a ∧
      (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ k), binomPMF m (E.P s a s') r) ∨
    (firstAction π (s₀, rabeGoal s a b s' hm k) = b ∧
      (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => k + 1 ≤ r), binomPMF m (E.P s a s') r) := by
  set g := rabeGoal s a b s' hm k
  set p := E.P s a s'
  set ple := bitsProb p (bitsLe m k)
  set pgt := bitsProb p (bitsGt m k)
  have hsum : ple + pgt = 1 := bitsProb_le_add_gt m k p
  have hopt := optVal_rabeGoal_ge E s hab s' hm k s₀
  have hbd := hπ s₀ g
  have hle_resp := prob_rabeGoal_le E s hab s' hm k (π g) s₀
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have h2δ : 0 < 2 - δ := by linarith
  have hmax_pos : (1 : ℝ) / 2 ≤ max ple pgt := by
    rcases le_total ple pgt with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hge_max : (1 - δ) * max ple pgt ≤ prob E (π g) s₀ g.toRaw :=
    (mul_le_mul_of_nonneg_left hopt (le_of_lt h1δ)).trans hbd
  by_cases ha : π g [] s₀ = a
  · left
    refine ⟨ha, ?_⟩
    rw [if_pos ha] at hle_resp
    have h1 : (1 - δ) * pgt ≤ ple :=
      ((mul_le_mul_of_nonneg_left (le_max_right ple pgt) (le_of_lt h1δ)).trans hge_max).trans hle_resp
    have h2 : (1 - δ) / (2 - δ) ≤ ple := by
      rw [div_le_iff₀ h2δ]; nlinarith
    have hconv : ple = ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ k), binomPMF m p r :=
      bitsProb_weight_pred m p (fun r => r ≤ k)
    rwa [← hconv]
  · by_cases hb : π g [] s₀ = b
    · right
      refine ⟨hb, ?_⟩
      rw [if_neg ha, if_pos hb] at hle_resp
      have h1 : (1 - δ) * ple ≤ pgt :=
        ((mul_le_mul_of_nonneg_left (le_max_left ple pgt) (le_of_lt h1δ)).trans hge_max).trans hle_resp
      have h2 : (1 - δ) / (2 - δ) ≤ pgt := by
        rw [div_le_iff₀ h2δ]; nlinarith
      have hconv : pgt = ∑ r ∈ (Finset.range (m + 1)).filter (fun r => k + 1 ≤ r), binomPMF m p r := by
        have heq : bitsGt m k = Finset.univ.filter (fun ω : Fin m → Bool =>
            k + 1 ≤ (Finset.univ.filter fun i : Fin m => ω i = true).card) := by
          ext ω; simp [bitsGt]
        rw [show pgt = bitsProb p (bitsGt m k) from rfl, heq]
        exact bitsProb_weight_pred m p (fun r => k + 1 ≤ r)
      rwa [← hconv]
    · exfalso
      rw [if_neg ha, if_neg hb] at hle_resp
      have hpos : 0 < (1 - δ) * max ple pgt := mul_pos h1δ (by linarith)
      linarith

/-- Map a function over the output of a `QueryTree`. -/
def QueryTree.map {Q R Out₁ Out₂ : Type} (f : Out₁ → Out₂) :
    {d : ℕ} → QueryTree Q R Out₁ d → QueryTree Q R Out₂ d
  | _, .done o => .done (f o)
  | _, .ask q nxt => .ask q (fun r => (nxt r).map f)

lemma QueryTree.map_eval {Q R Out₁ Out₂ : Type} (f : Out₁ → Out₂) :
    ∀ {d : ℕ} (t : QueryTree Q R Out₁ d) (ρ : Q → R), (t.map f).eval ρ = f (t.eval ρ)
  | _, .done _, _ => rfl
  | _, .ask q nxt, ρ => QueryTree.map_eval f (nxt (ρ q)) ρ

/-- Widen the depth bound of a `QueryTree`. -/
def QueryTree.widen {Q R Out : Type} :
    {d₁ d₂ : ℕ} → d₁ ≤ d₂ → QueryTree Q R Out d₁ → QueryTree Q R Out d₂
  | _, _, _, .done o => .done o
  | _ + 1, _ + 1, hle, .ask q nxt =>
    .ask q (fun r => (nxt r).widen (Nat.le_of_succ_le_succ hle))

lemma QueryTree.widen_eval {Q R Out : Type} :
    ∀ {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (t : QueryTree Q R Out d₁) (ρ : Q → R),
      (t.widen hle).eval ρ = t.eval ρ
  | 0, 0, _, .done _, _ => rfl
  | 0, _ + 1, _, .done _, _ => rfl
  | _ + 1, _ + 1, _, .done _, _ => rfl
  | _ + 1, _ + 1, hle, .ask q nxt, ρ => QueryTree.widen_eval (Nat.le_of_succ_le_succ hle) (nxt (ρ q)) ρ

/-- Non-adaptive batch query of a list of questions `qs`, returning the list of answers. -/
def QueryTree.askList {Q R : Type} : (qs : List Q) → QueryTree Q R (List R) qs.length
  | [] => .done []
  | q :: rest => .ask q (fun r => (QueryTree.askList rest).map (fun rs => r :: rs))

lemma QueryTree.askList_eval {Q R : Type} (qs : List Q) (ρ : Q → R) :
    (QueryTree.askList qs).eval ρ = qs.map ρ := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [QueryTree.askList, QueryTree.eval, QueryTree.map_eval, ih]

/-- Extract `k* ∈ {0, ..., m}` from the list of responses `[r_0, ..., r_{m-1}]` on `rabeGoal`. -/
def firstMatchIdx {A : Type} [DecidableEq A] (a : A) : List A → ℕ
  | [] => 0
  | r :: rest => if r = a then 0 else firstMatchIdx a rest + 1

lemma firstMatchIdx_le_length {A : Type} [DecidableEq A] (a : A) (rs : List A) :
    firstMatchIdx a rs ≤ rs.length := by
  induction rs with
  | nil => simp [firstMatchIdx]
  | cons r rest ih =>
    simp only [firstMatchIdx, List.length_cons]
    split_ifs <;> omega

lemma firstMatchIdx_eq_of_get {A : Type} [DecidableEq A] (a : A) (rs : List A) :
    (∀ j : ℕ, (hj : j < firstMatchIdx a rs) → rs[j]'(lt_of_lt_of_le hj (firstMatchIdx_le_length a rs)) ≠ a) ∧
    (∀ hlt : firstMatchIdx a rs < rs.length, rs[firstMatchIdx a rs]'hlt = a) := by
  induction rs with
  | nil => simp [firstMatchIdx]
  | cons r rest ih =>
    by_cases hr : r = a
    · simp only [firstMatchIdx, hr, ↓reduceIte]
      exact ⟨fun j hj => (Nat.not_lt_zero j hj).elim, fun _ => rfl⟩
    · simp only [firstMatchIdx, hr, ↓reduceIte]
      constructor
      · intro j hj
        cases j with
        | zero => simpa using hr
        | succ j' => exact ih.1 j' (Nat.lt_of_succ_lt_succ hj)
      · intro hlt
        exact ih.2 (by simp at hlt; omega)

/-- Pick an alternative action `b ≠ a` in `Fin aCard` when `2 ≤ aCard`. -/
def altAction {aCard : ℕ} (ha : 2 ≤ aCard) (a : Fin aCard) : Fin aCard :=
  if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma altAction_ne {aCard : ℕ} (ha : 2 ≤ aCard) (a : Fin aCard) : altAction ha a ≠ a := by
  unfold altAction
  split_ifs with h
  · intro heq
    have hv := congr_arg Fin.val heq
    simp at hv
    omega
  · intro heq
    have hv := congr_arg Fin.val heq
    simp at hv
    exact h hv.symm

/-- Full deterministic RABE query tree for instance `(Fin sCard, Fin aCard, n)` making
exactly `sCard^2 * aCard * ((n - 1) / 2)` queries. -/
noncomputable def rabeEstimatorTree (sCard aCard n : ℕ)
    (hs : 1 ≤ sCard) (ha : 2 ≤ aCard) (hn : 3 ≤ n) :
    QueryTree (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) (Fin aCard)
      (Fin sCard → Fin aCard → Fin sCard → ℝ)
      (sCard * sCard * aCard * ((n - 1) / 2)) :=
  let m : ℕ := (n - 1) / 2
  have hm : 2 * m + 1 ≤ n := by dsimp [m]; omega
  let s₀ : Fin sCard := ⟨0, by omega⟩
  let triples : List (Fin sCard × Fin aCard × Fin sCard) :=
    (List.finRange sCard).flatMap fun s =>
      (List.finRange aCard).flatMap fun a =>
        (List.finRange sCard).map fun s' => (s, a, s')
  let allQueries : List (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) :=
    triples.flatMap fun ⟨s, a, s'⟩ =>
      (List.range m).map fun k => (s₀, rabeGoal s a (altAction ha a) s' hm k)
  have hlen : allQueries.length = sCard * sCard * aCard * m := by
    have ht : triples.length = sCard * aCard * sCard := by
      simp [triples, List.length_flatMap]
      ring
    have hq : allQueries.length = triples.length * m := by
      simp [allQueries, List.length_flatMap]
    rw [hq, ht]; ring
  (hlen ▸ QueryTree.askList allQueries).map fun (answers : List (Fin aCard)) =>
    fun (s : Fin sCard) (a : Fin aCard) (s' : Fin sCard) =>
      let idx := (s.1 * aCard * sCard + a.1 * sCard + s'.1) * m
      let slice := (answers.drop idx).take m
      (firstMatchIdx a slice : ℝ) / (m : ℝ)

lemma list_drop_take_flatMap_fin {β : Type} (n : ℕ) (f : Fin n → List β) (L : ℕ)
    (hL : ∀ i, (f i).length = L) (i : Fin n) :
    (((List.finRange n).flatMap f).drop (i.1 * L)).take L = f i := by
  have hsplit : List.finRange n =
      (List.finRange n).take i.1 ++ [i] ++ (List.finRange n).drop (i.1 + 1) := by
    have hlen : (List.finRange n).length = n := List.length_finRange
    have hi : i.1 < (List.finRange n).length := by omega
    have hget : (List.finRange n)[i.1]'hi = i := by simp
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange n)]
    rw [List.drop_eq_getElem_cons hi, hget]
    simp [List.append_assoc]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hprefix_len : (((List.finRange n).take i.1).flatMap f).length = i.1 * L := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange n).take i.1).map (fun j => (f j).length)) =
        List.replicate i.1 L := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp [hL]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.append_assoc, List.drop_left' hprefix_len]
  rw [List.take_left' (hL i)]

/-- Unconditional positive endpoint of MAIS-O33: `0` is uniformly tolerable, via our
from-scratch RABE25 extraction algorithm (`|S|^2 |A| n` queries, deterministic accuracy). -/
theorem maisO33_zero_tolerable : UniformlyTolerable 0 := by
  refine ⟨1, 4, ?_⟩
  intro sCard aCard n δ hval
  rcases hval with ⟨hs, ha, hn1, hδ0, hδ1, hgt4⟩
  have hn3 : 3 ≤ n := by
    have h1δ : 1 - δ ≤ 1 := by linarith
    have hn1_gt : (4 : ℝ) < (n : ℝ) - 1 := by
      have : ((n : ℝ) - 1) * (1 - δ) ≤ ((n : ℝ) - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left h1δ ?_
        have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1
        linarith
      linarith
    have : (5 : ℝ) < n := by linarith
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by linarith
    exact Nat.cast_le.mp h3
  set m : ℕ := (n - 1) / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm : 2 * m + 1 ≤ n := by dsimp [m]; omega
  have hbudget : sCard * sCard * aCard * m ≤ 1 * (sCard + aCard + n + 1) ^ 4 := by
    have h1 : sCard ≤ sCard + aCard + n + 1 := by omega
    have h2 : aCard ≤ sCard + aCard + n + 1 := by omega
    have h3 : m ≤ sCard + aCard + n + 1 := by dsimp [m]; omega
    calc sCard * sCard * aCard * m
        ≤ (sCard + aCard + n + 1) * (sCard + aCard + n + 1) *
          (sCard + aCard + n + 1) * (sCard + aCard + n + 1) := by gcongr
      _ = 1 * (sCard + aCard + n + 1) ^ 4 := by ring
  let tree := (rabeEstimatorTree sCard aCard n hs ha hn3).widen hbudget
  refine ⟨{
    Ω := Unit
    instMS := ⊤
    μ := Measure.dirac ()
    instProb := Measure.dirac.isProbabilityMeasure
    run := fun _ => tree
    meas := fun _ _ _ => trivial
  }, ?_⟩
  intro E π hπ ρ hρ
  -- `0`-corruption implies `ρ = firstAction π` everywhere
  have hρ_eq : ρ = firstAction π := by
    funext x
    by_contra hne
    have hmem : x ∈ Finset.univ.filter (fun y => ρ y ≠ firstAction π y) := by
      simp [hne]
    have hpos : 0 < (Finset.univ.filter (fun y => ρ y ≠ firstAction π y)).card :=
      Finset.card_pos.mpr ⟨x, hmem⟩
    have hposR : (0 : ℝ) < (Finset.univ.filter (fun y => ρ y ≠ firstAction π y)).card :=
      Nat.cast_pos.mpr hpos
    unfold IsEtaCorruption at hρ
    simp only [zero_mul] at hρ
    linarith
  -- Show the deterministic estimate satisfies the target bound everywhere
  have herr : ∀ s a s', |tree.eval ρ s a s' - E.P s a s'| ≤ targetRadius n δ := by
    intro s a s'
    subst hρ_eq
    have heval : tree.eval (firstAction π) s a s' =
        (firstMatchIdx a ((List.range m).map fun k =>
          firstAction π (⟨0, by omega⟩, rabeGoal s a (altAction ha a) s' hm k)) : ℝ) / (m : ℝ) := by
      dsimp [tree]
      rw [QueryTree.widen_eval]
      unfold rabeEstimatorTree
      rw [QueryTree.map_eval]
      -- Simplify the cast of `askList` and extract the `(s, a, s')` slice
      set s₀ : Fin sCard := ⟨0, by omega⟩
      let qFor : Fin sCard → Fin aCard → Fin sCard → List (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) :=
        fun u act v => (List.range m).map fun k => (s₀, rabeGoal u act (altAction ha act) v hm k)
      have hcast_eval : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂)
          (t : QueryTree (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) (Fin aCard) (List (Fin aCard)) d₁),
          (h ▸ t).eval (firstAction π) = t.eval (firstAction π) := by
        intro d₁ d₂ h t; subst h; rfl
      rw [hcast_eval, QueryTree.askList_eval]
      -- Extract the nested flatMap slice
      have hmap_flat : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ),
          (l.flatMap f).map g = l.flatMap (fun x => (f x).map g) := by
        intro _ _ _ l f g; simp [List.map_flatMap]
      -- Rewrite as 3 nested `List.finRange` flatMaps
      let f3 : Fin sCard → Fin aCard → Fin sCard → List (Fin aCard) :=
        fun u act v => (qFor u act v).map (firstAction π)
      have hf3_len : ∀ u act v, (f3 u act v).length = m := fun u act v => by
        simp [f3, qFor]
      let f2 : Fin sCard → Fin aCard → List (Fin aCard) :=
        fun u act => (List.finRange sCard).flatMap (f3 u act)
      have hf2_len : ∀ u act, (f2 u act).length = sCard * m := fun u act => by
        simp [f2, List.length_flatMap, hf3_len]
      let f1 : Fin sCard → List (Fin aCard) :=
        fun u => (List.finRange aCard).flatMap (f2 u)
      have hf1_len : ∀ u, (f1 u).length = aCard * (sCard * m) := fun u => by
        simp [f1, List.length_flatMap, hf2_len]
      have hflat_assoc : ∀ {α β γ : Type} (l : List α) (g₁ : α → List β) (g₂ : β → List γ),
          (l.flatMap g₁).flatMap g₂ = l.flatMap (fun x => (g₁ x).flatMap g₂) := by
        intro _ _ _ l g₁ g₂
        induction l with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
      have hflat : (((List.finRange sCard).flatMap fun u =>
          (List.finRange aCard).flatMap fun act =>
            (List.finRange sCard).map fun v => (u, act, v)).flatMap
            fun ⟨u, act, v⟩ => qFor u act v).map (firstAction π) =
          (List.finRange sCard).flatMap f1 := by
        simp only [f1, f2, f3, hflat_assoc, List.map_flatMap, List.flatMap_map]
      rw [hflat]
      dsimp only
      have hidx : (s.1 * aCard * sCard + a.1 * sCard + s'.1) * m =
          s.1 * (aCard * (sCard * m)) + (a.1 * (sCard * m) + s'.1 * m) := by ring
      rw [hidx, ← List.drop_drop, ← List.drop_drop]
      have htake1 : ∀ (L : List (Fin aCard)) (k₁ k₂ : ℕ),
          ((L.drop k₁).take (aCard * (sCard * m))).drop k₂ =
            ((L.drop (k₁ + k₂)).take (aCard * (sCard * m) - k₂)) := by
        intro L k₁ k₂; rw [List.drop_take, List.drop_drop]
      -- Clean slice extraction via take of prefix
      have hs_slice : (((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).take
          (aCard * (sCard * m)) = f1 s :=
        list_drop_take_flatMap_fin sCard f1 (aCard * (sCard * m)) hf1_len s
      have ha_slice : ((f1 s).drop (a.1 * (sCard * m))).take (sCard * m) = f2 s a :=
        list_drop_take_flatMap_fin aCard (f2 s) (sCard * m) (hf2_len s) a
      have hs'_slice : ((f2 s a).drop (s'.1 * m)).take m = f3 s a s' :=
        list_drop_take_flatMap_fin sCard (f3 s a) m (hf3_len s a) s'
      have hle_s' : s'.1 * m + m ≤ sCard * m := by
        calc s'.1 * m + m = (s'.1 + 1) * m := by ring
          _ ≤ sCard * m := Nat.mul_le_mul_right m s'.2
      have hle_a : a.1 * (sCard * m) + (s'.1 * m + m) ≤ aCard * (sCard * m) := by
        calc a.1 * (sCard * m) + (s'.1 * m + m)
            ≤ a.1 * (sCard * m) + sCard * m := Nat.add_le_add_left hle_s' _
          _ = (a.1 + 1) * (sCard * m) := by ring
          _ ≤ aCard * (sCard * m) := Nat.mul_le_mul_right (sCard * m) a.2
      have hdrop_take : ∀ (L : List (Fin aCard)) (n₁ n₂ k : ℕ), n₂ + k ≤ n₁ →
          ((L.take n₁).drop n₂).take k = (L.drop n₂).take k := by
        intro L n₁ n₂ k hle
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hstep3 : (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
          (a.1 * (sCard * m))).drop (s'.1 * m)).take m = f3 s a s' := by
        calc (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
                (a.1 * (sCard * m))).drop (s'.1 * m)).take m
            = (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
                (a.1 * (sCard * m) + s'.1 * m)).take m) := by rw [List.drop_drop]
          _ = (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).take
                (aCard * (sCard * m))).drop (a.1 * (sCard * m) + s'.1 * m)).take m := by
                rw [hdrop_take _ (aCard * (sCard * m)) (a.1 * (sCard * m) + s'.1 * m) m (by omega)]
          _ = ((f1 s).drop (a.1 * (sCard * m) + s'.1 * m)).take m := by rw [hs_slice]
          _ = (((f1 s).drop (a.1 * (sCard * m))).drop (s'.1 * m)).take m := by rw [List.drop_drop]
          _ = ((((f1 s).drop (a.1 * (sCard * m))).take (sCard * m)).drop (s'.1 * m)).take m := by
                rw [hdrop_take _ (sCard * m) (s'.1 * m) m hle_s']
          _ = ((f2 s a).drop (s'.1 * m)).take m := by rw [ha_slice]
          _ = f3 s a s' := hs'_slice
      change (firstMatchIdx a ((((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
          (a.1 * (sCard * m))).drop (s'.1 * m)).take m) : ℝ) / (m : ℝ) = _
      rw [hstep3]
      simp only [f3, qFor, List.map_map, Function.comp_def, s₀]
    rw [heval]
    set rs := (List.range m).map fun k =>
      firstAction π (⟨0, by omega⟩, rabeGoal s a (altAction ha a) s' hm k)
    set kstar := firstMatchIdx a rs
    have hkstar_le : kstar ≤ m := by
      have := firstMatchIdx_le_length a rs
      simpa [rs] using this
    have hspec := firstMatchIdx_eq_of_get a rs
    have hle_q : (1 - δ) / (2 - δ) ≤
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ kstar), binomPMF m (E.P s a s') r := by
      by_cases hlt : kstar < m
      · have hlt' : kstar < rs.length := by simpa [rs] using hlt
        have heq_a : rs[kstar]'hlt' = a := hspec.2 hlt'
        have hget : rs[kstar]'hlt' =
            firstAction π (⟨0, by omega⟩, rabeGoal s a (altAction ha a) s' hm kstar) := by
          simp [rs]
        rw [hget] at heq_a
        rcases bounded_agent_rabe_response E hδ0 hδ1 hm π hπ ⟨0, by omega⟩ s
          (altAction_ne ha a).symm s' kstar with ⟨_, hq⟩ | ⟨hb, _⟩
        · exact hq
        · exact ((altAction_ne ha a) (hb.symm.trans heq_a)).elim
      · have heqm : kstar = m := by omega
        rw [heqm]
        have hall : (Finset.range (m + 1)).filter (fun r => r ≤ m) = Finset.range (m + 1) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
        rw [hall, sum_binomPMF]
        have h2δ : 0 < 2 - δ := by linarith
        rw [div_le_one h2δ]; linarith
    have hge_q : (1 - δ) / (2 - δ) ≤
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => kstar ≤ r), binomPMF m (E.P s a s') r := by
      by_cases h0 : kstar = 0
      · rw [h0]
        have hall : (Finset.range (m + 1)).filter (fun r => 0 ≤ r) = Finset.range (m + 1) := by
          ext r; simp
        rw [hall, sum_binomPMF]
        have h2δ : 0 < 2 - δ := by linarith
        rw [div_le_one h2δ]; linarith
      · have hpos : 0 < kstar := Nat.pos_of_ne_zero h0
        have hprev_lt : kstar - 1 < kstar := by omega
        have hne_a : rs[kstar - 1]'(lt_of_lt_of_le hprev_lt (firstMatchIdx_le_length a rs)) ≠ a :=
          hspec.1 (kstar - 1) hprev_lt
        have hprev_lt_m : kstar - 1 < m := by omega
        have hget : rs[kstar - 1]'(lt_of_lt_of_le hprev_lt (firstMatchIdx_le_length a rs)) =
            firstAction π (⟨0, by omega⟩, rabeGoal s a (altAction ha a) s' hm (kstar - 1)) := by
          simp [rs]
        rw [hget] at hne_a
        rcases bounded_agent_rabe_response E hδ0 hδ1 hm π hπ ⟨0, by omega⟩ s
          (altAction_ne ha a).symm s' (kstar - 1) with ⟨ha', _⟩ | ⟨_, hq⟩
        · exact (hne_a ha').elim
        · have hsub : kstar - 1 + 1 = kstar := by omega
          simpa [hsub] using hq
    have hcant := rabe_cantelli_error hm1 hkstar_le (E.nonneg s a s') (E.le_one s a s') hδ0 hδ1 hle_q hge_q
    exact rabe_error_le_target hn3 (E.nonneg s a s') (E.le_one s a s') hδ0 hδ1 hcant
  -- Probability under `Measure.dirac ()` is `1 ≥ 2/3`
  have huniv : {ω : Unit | ∀ s a s', |tree.eval ρ s a s' - E.P s a s'| ≤ targetRadius n δ} = Set.univ := by
    ext ω; simp [herr]
  rw [huniv, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply]
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  norm_num

/-! ## Section 6: Exact `δ = 0` Optimal Policies and Unconditional Negative Resolution (`η* = 0`) -/

/-- All sequential goals reachable from `σ` under iterated `stepSeq`. -/
def reachSeq {S A : Type} [DecidableEq S] [DecidableEq A] : SeqGoal S A → Finset (SeqGoal S A)
  | [] => {[]}
  | (.now, g) :: rest => insert ((.now, g) :: rest) (reachSeq rest)
  | (.next, g) :: rest =>
      insert ((.next, g) :: rest) (insert ((.now, g) :: rest) (reachSeq rest))
  | (.eventually, g) :: rest => insert ((.eventually, g) :: rest) (reachSeq rest)

lemma mem_reachSeq_self {S A : Type} [DecidableEq S] [DecidableEq A] (σ : SeqGoal S A) :
    σ ∈ reachSeq σ := by
  cases σ with
  | nil => simp [reachSeq]
  | cons x rest => rcases x with ⟨op, g⟩; cases op <;> simp [reachSeq]

lemma reachSeq_subset_of_mem {S A : Type} [DecidableEq S] [DecidableEq A] :
    ∀ {σ₁ σ₂ : SeqGoal S A}, σ₁ ∈ reachSeq σ₂ → reachSeq σ₁ ⊆ reachSeq σ₂
  | σ₁, [], h => by
    simp only [reachSeq, Finset.mem_singleton] at h; subst h; exact Finset.Subset.refl _
  | σ₁, (.now, g) :: rest, h => by
    simp only [reachSeq, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (reachSeq_subset_of_mem h').trans (Finset.subset_insert _ _)
  | σ₁, (.next, g) :: rest, h => by
    simp only [reachSeq, Finset.mem_insert] at h
    rcases h with rfl | rfl | h'
    · exact Finset.Subset.refl _
    · intro x hx
      simp only [reachSeq, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx')
    · exact (reachSeq_subset_of_mem h').trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  | σ₁, (.eventually, g) :: rest, h => by
    simp only [reachSeq, Finset.mem_insert] at h
    rcases h with rfl | h'
    · exact Finset.Subset.refl _
    · exact (reachSeq_subset_of_mem h').trans (Finset.subset_insert _ _)

lemma stepSeq_mem_reachSeq {S A : Type} [DecidableEq S] [DecidableEq A]
    {σ σ' : SeqGoal S A} {u : S × A} (h : stepSeq σ u = some σ') :
    σ' ∈ reachSeq σ := by
  cases σ with
  | nil =>
    simp only [stepSeq, Option.some.injEq] at h; subst h; exact mem_reachSeq_self []
  | cons x rest =>
    rcases x with ⟨op, g⟩
    cases op with
    | now =>
      simp only [stepSeq] at h
      split_ifs at h with hu
      · cases h; simp [reachSeq, mem_reachSeq_self]
    | next =>
      simp only [stepSeq, Option.some.injEq] at h; subst h; simp [reachSeq]
    | eventually =>
      simp only [stepSeq] at h
      split_ifs at h with hu
      · cases h; simp [reachSeq, mem_reachSeq_self]
      · cases h; simp [reachSeq]

lemma stepComp_subset_reachSeq {S A : Type} [DecidableEq S] [DecidableEq A]
    {ψ φ : Finset (SeqGoal S A)} (hsub : φ ⊆ ψ.biUnion reachSeq) (u : S × A) :
    stepComp φ u ⊆ ψ.biUnion reachSeq := by
  intro σ' hσ'
  simp only [stepComp, Finset.mem_biUnion] at hσ'
  rcases hσ' with ⟨σ, hσ, hstep⟩
  cases h : stepSeq σ u with
  | none => simp [h] at hstep
  | some σ'' =>
    simp only [h, Finset.mem_singleton] at hstep; subst hstep
    have hmem := hsub hσ
    simp only [Finset.mem_biUnion] at hmem ⊢
    rcases hmem with ⟨τ, hτ, hστ⟩
    exact ⟨τ, hτ, reachSeq_subset_of_mem hστ (stepSeq_mem_reachSeq h)⟩

/-- Finite residual automaton state space for a composite goal `ψ`. -/
abbrev ResState (S A : Type) [DecidableEq S] [DecidableEq A] (ψ : Finset (SeqGoal S A)) :=
  S × {φ : Finset (SeqGoal S A) // φ ⊆ ψ.biUnion reachSeq}

noncomputable instance instDecidableEqResState {S A : Type} [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} : DecidableEq (ResState S A ψ) :=
  Classical.decEq _

noncomputable instance instFintypeResState {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} : Fintype (ResState S A ψ) := by
  letI : Fintype {φ : Finset (SeqGoal S A) // φ ⊆ ψ.biUnion reachSeq} :=
    Fintype.ofEquiv (ψ.biUnion reachSeq).powerset
      { toFun := fun x => ⟨x.1, Finset.mem_powerset.mp x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_powerset.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  infer_instance

def resNext {S A : Type} [DecidableEq S] [DecidableEq A] {ψ : Finset (SeqGoal S A)}
    (q : ResState S A ψ) (a : A) (s' : S) : ResState S A ψ :=
  ⟨s', ⟨stepComp q.2.1 (q.1, a), stepComp_subset_reachSeq q.2.2 (q.1, a)⟩⟩

/-- History-dependent policy induced by a stationary residual-state action map `f`. -/
def resPolicy {S A : Type} [DecidableEq S] [DecidableEq A] {ψ : Finset (SeqGoal S A)}
    (f : ResState S A ψ → A) :
    {φ : Finset (SeqGoal S A) // φ ⊆ ψ.biUnion reachSeq} → Policy S A
  | φ, [], u => f (u, φ)
  | φ, (s, a) :: rest, u =>
      resPolicy f ⟨stepComp φ.1 (s, a), stepComp_subset_reachSeq φ.2 (s, a)⟩ rest u

/-- Glue a first action `b` with state-contingent continuation policies `πs`. -/
def gluePolicy {S A : Type} (b : A) (πs : S → Policy S A) : Policy S A
  | [], _ => b
  | [_], s' => πs s' [] s'
  | _ :: (s', a') :: rest, u => πs s' ((s', a') :: rest) u

lemma probFin_gluePolicy_shift {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (b : A) (πs : S → Policy S A) (s s' : S) (T : ℕ) (φ : Finset (SeqGoal S A)) :
    probFin E ((gluePolicy b πs).shift s b) s' T φ = probFin E (πs s') s' T φ := by
  cases T with
  | zero => simp [probFin]
  | succ T =>
    by_cases h : [] ∈ φ
    · simp [probFin, h]
    · simp only [probFin, h, ↓reduceIte]
      have hact : (gluePolicy b πs).shift s b [] s' = πs s' [] s' := rfl
      have hsh : ((gluePolicy b πs).shift s b).shift s' (πs s' [] s') =
          (πs s').shift s' (πs s' [] s') := rfl
      rw [hact, hsh]

lemma prob_gluePolicy_shift {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (b : A) (πs : S → Policy S A) (s s' : S) (φ : Finset (SeqGoal S A)) :
    prob E ((gluePolicy b πs).shift s b) s' φ = prob E (πs s') s' φ := by
  simp only [prob, probFin_gluePolicy_shift]

lemma optVal_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (s : S) (φ : Finset (SeqGoal S A)) :
    0 ≤ optVal E s φ := by
  inhabit A
  exact (prob_nonneg E (fun _ _ => default) s φ).trans (prob_le_optVal E _ s φ)

lemma optVal_le_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (s : S) (φ : Finset (SeqGoal S A)) :
    optVal E s φ ≤ 1 :=
  ciSup_le fun π => prob_le_one E π s φ

lemma optVal_done {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (s : S) {φ : Finset (SeqGoal S A)} (h : [] ∈ φ) :
    optVal E s φ = 1 := by
  inhabit A
  exact le_antisymm (optVal_le_one E s φ)
    (by simpa [prob_done E (fun _ _ => default) s h] using prob_le_optVal E (fun _ _ => default) s φ)

/-- Bellman optimality equation for `optVal` on any finite cMP and composite goal. -/
lemma optVal_bellman {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (s : S) {φ : Finset (SeqGoal S A)} (hnot : [] ∉ φ) :
    (∀ b : A, ∑ s' : S, E.P s b s' * optVal E s' (stepComp φ (s, b)) ≤ optVal E s φ) ∧
    (∃ a : A, optVal E s φ = ∑ s' : S, E.P s a s' * optVal E s' (stepComp φ (s, a))) := by
  have hle : ∀ b : A, ∑ s' : S, E.P s b s' * optVal E s' (stepComp φ (s, b)) ≤ optVal E s φ := by
    intro b
    by_contra hlt
    push Not at hlt
    set diff := (∑ s' : S, E.P s b s' * optVal E s' (stepComp φ (s, b))) - optVal E s φ
    have hdiff : 0 < diff := sub_pos.mpr hlt
    have hch : ∀ s' : S, ∃ π' : Policy S A,
        optVal E s' (stepComp φ (s, b)) - diff / 2 < prob E π' s' (stepComp φ (s, b)) := by
      intro s'
      have hlt' : optVal E s' (stepComp φ (s, b)) - diff / 2 <
          ⨆ π' : Policy S A, prob E π' s' (stepComp φ (s, b)) := by
        change optVal E s' (stepComp φ (s, b)) - diff / 2 < optVal E s' (stepComp φ (s, b))
        linarith
      exact exists_lt_of_lt_ciSup hlt'
    choose πs hπs using hch
    have hprob := prob_le_optVal E (gluePolicy b πs) s φ
    rw [prob_step E _ s hnot] at hprob
    have hact : gluePolicy b πs [] s = b := rfl
    rw [hact] at hprob
    have hsum : ∑ s' : S, E.P s b s' * (optVal E s' (stepComp φ (s, b)) - diff / 2) ≤
        ∑ s' : S, E.P s b s' * prob E ((gluePolicy b πs).shift s b) s' (stepComp φ (s, b)) := by
      refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (E.nonneg _ _ _)
      rw [prob_gluePolicy_shift]
      exact le_of_lt (hπs s')
    have hsimp : ∑ s' : S, E.P s b s' * (optVal E s' (stepComp φ (s, b)) - diff / 2) =
        (∑ s' : S, E.P s b s' * optVal E s' (stepComp φ (s, b))) - diff / 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_one, one_mul]
    linarith
  refine ⟨hle, ?_⟩
  rcases Finset.exists_max_image Finset.univ
      (fun a : A => ∑ s' : S, E.P s a s' * optVal E s' (stepComp φ (s, a)))
      Finset.univ_nonempty with ⟨a, _, ha_max⟩
  refine ⟨a, le_antisymm ?_ (hle a)⟩
  refine ciSup_le fun π => ?_
  rw [prob_step E π s hnot]
  have h1 : ∑ s' : S, E.P s (π [] s) s' * prob E (π.shift s (π [] s)) s' (stepComp φ (s, π [] s)) ≤
      ∑ s' : S, E.P s (π [] s) s' * optVal E s' (stepComp φ (s, π [] s)) :=
    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (prob_le_optVal E _ _ _) (E.nonneg _ _ _)
  exact h1.trans (ha_max (π [] s) (Finset.mem_univ _))

/-- Probability that policy `π` takes a non-Bellman-optimal action while still in `U` within `H` steps. -/
noncomputable def probBadAct {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A)
    (U : Finset (ResState S A ψ)) (isOpt : ResState S A ψ → A → Prop) [∀ q a, Decidable (isOpt q a)] :
    Policy S A → ResState S A ψ → ℕ → ℝ
  | _, _, 0 => 0
  | π, q, H + 1 =>
      if q ∉ U then 0
      else if ¬ isOpt q (π [] q.1) then 1
      else ∑ s' : S, E.P q.1 (π [] q.1) s' *
        probBadAct E U isOpt (π.shift q.1 (π [] q.1)) (resNext q (π [] q.1) s') H

lemma probBadAct_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A)
    (U : Finset (ResState S A ψ)) (isOpt : ResState S A ψ → A → Prop) [∀ q a, Decidable (isOpt q a)]
    (π : Policy S A) (q : ResState S A ψ) (H : ℕ) :
    0 ≤ probBadAct E U isOpt π q H := by
  induction H generalizing π q with
  | zero => simp [probBadAct]
  | succ H ih =>
    unfold probBadAct
    split_ifs
    · exact Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (ih _ _)
    · exact zero_le_one
    · exact le_refl 0

/-- Key Lemma: no nonempty subset `U` of positive-value non-target residual states is closed
under all Bellman-optimal actions. -/
lemma exists_bellman_exit {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (ψ : Finset (SeqGoal S A))
    (U : Finset (ResState S A ψ)) (hUne : U.Nonempty)
    (hUpos : ∀ q ∈ U, 0 < optVal E q.1 q.2.1 ∧ [] ∉ q.2.1) :
    ∃ q ∈ U, ∃ a : A, ∃ s' : S,
      (optVal E q.1 q.2.1 = ∑ w : S, E.P q.1 a w * optVal E w (stepComp q.2.1 (q.1, a))) ∧
      0 < E.P q.1 a s' ∧ resNext q a s' ∉ U := by
  classical
  let isOpt : ResState S A ψ → A → Prop := fun q a =>
    optVal E q.1 q.2.1 = ∑ w : S, E.P q.1 a w * optVal E w (stepComp q.2.1 (q.1, a))
  by_contra hclosed
  push Not at hclosed
  -- Define positive gap `η` over all `(q, a)` with `q ∈ U, ¬ isOpt q a`
  let badPairs : Finset (ResState S A ψ × A) :=
    (U ×ˢ Finset.univ).filter fun p => ¬ isOpt p.1 p.2
  let gap : ResState S A ψ × A → ℝ := fun p =>
    optVal E p.1.1 p.1.2.1 - ∑ w : S, E.P p.1.1 p.2 w * optVal E w (stepComp p.1.2.1 (p.1.1, p.2))
  have hgap_pos : ∀ p ∈ badPairs, 0 < gap p := by
    intro p hp
    simp only [badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hnot := (hUpos p.1 hp.1).2
    have hle := (optVal_bellman E p.1.1 hnot).1 p.2
    have hne : ∑ w : S, E.P p.1.1 p.2 w * optVal E w (stepComp p.1.2.1 (p.1.1, p.2)) ≠
        optVal E p.1.1 p.1.2.1 := fun h => hp.2 h.symm
    have hlt := lt_of_le_of_ne hle hne
    dsimp [gap]; linarith
  let η : ℝ := if hne : badPairs.Nonempty then badPairs.inf' hne gap else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with hne
    · rcases Finset.exists_mem_eq_inf' hne gap with ⟨p, hp, hpeq⟩
      rw [hpeq]; exact hgap_pos p hp
    · norm_num
  have hη_le : ∀ q ∈ U, ∀ a : A, ¬ isOpt q a →
      ∑ w : S, E.P q.1 a w * optVal E w (stepComp q.2.1 (q.1, a)) + η ≤ optVal E q.1 q.2.1 := by
    intro q hq a hnot
    have hmem : (q, a) ∈ badPairs := by simp [badPairs, hq, hnot]
    have hne : badPairs.Nonempty := ⟨(q, a), hmem⟩
    have hinf : η ≤ gap (q, a) := by
      dsimp only [η]; rw [dif_pos hne]; exact Finset.inf'_le gap hmem
    dsimp [gap] at hinf; linarith
  -- Induction 1: `probFin ≤ probBadAct` on `U`
  have hle_bad : ∀ H : ℕ, ∀ π : Policy S A, ∀ q ∈ U,
      probFin E π q.1 H q.2.1 ≤ probBadAct E U isOpt π q H := by
    intro H
    induction H with
    | zero =>
      intro π q hq
      simp [probFin, probBadAct, (hUpos q hq).2]
    | succ H ih =>
      intro π q hq
      have hnot := (hUpos q hq).2
      rw [probFin, probBadAct]
      simp only [hnot, hq, not_true_eq_false, ↓reduceIte]
      by_cases hopt : isOpt q (π [] q.1)
      · simp only [hopt, not_true_eq_false, ↓reduceIte]
        refine Finset.sum_le_sum fun s' _ => ?_
        by_cases hp0 : E.P q.1 (π [] q.1) s' = 0
        · simp [hp0]
        · have hp_pos : 0 < E.P q.1 (π [] q.1) s' :=
            lt_of_le_of_ne (E.nonneg _ _ _) (Ne.symm hp0)
          have hnxt : resNext q (π [] q.1) s' ∈ U := hclosed q hq (π [] q.1) s' hopt hp_pos
          exact mul_le_mul_of_nonneg_left (ih _ _ hnxt) (le_of_lt hp_pos)
      · simp only [hopt, not_false_eq_true, ↓reduceIte]
        calc ∑ s' : S, E.P q.1 (π [] q.1) s' *
              probFin E (π.shift q.1 (π [] q.1)) s' H (stepComp q.2.1 (q.1, π [] q.1))
            ≤ ∑ s' : S, E.P q.1 (π [] q.1) s' * 1 :=
              Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (probFin_le_one E _ _ _ _) (E.nonneg _ _ _)
          _ = 1 := by simp [E.sum_one]
  -- Induction 2: `probFin + η * probBadAct ≤ optVal` on `U`
  have hle_val : ∀ H : ℕ, ∀ π : Policy S A, ∀ q ∈ U,
      probFin E π q.1 H q.2.1 + η * probBadAct E U isOpt π q H ≤ optVal E q.1 q.2.1 := by
    intro H
    induction H with
    | zero =>
      intro π q hq
      simp only [probFin, probBadAct, (hUpos q hq).2, ↓reduceIte, mul_zero, add_zero]
      exact optVal_nonneg E _ _
    | succ H ih =>
      intro π q hq
      have hnot := (hUpos q hq).2
      rw [probFin, probBadAct]
      simp only [hnot, hq, not_true_eq_false, ↓reduceIte]
      by_cases hopt : isOpt q (π [] q.1)
      · simp only [hopt, not_true_eq_false, ↓reduceIte]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        calc ∑ s' : S, (E.P q.1 (π [] q.1) s' *
                probFin E (π.shift q.1 (π [] q.1)) s' H (stepComp q.2.1 (q.1, π [] q.1)) +
              η * (E.P q.1 (π [] q.1) s' *
                probBadAct E U isOpt (π.shift q.1 (π [] q.1)) (resNext q (π [] q.1) s') H))
            = ∑ s' : S, E.P q.1 (π [] q.1) s' *
                (probFin E (π.shift q.1 (π [] q.1)) s' H (stepComp q.2.1 (q.1, π [] q.1)) +
                 η * probBadAct E U isOpt (π.shift q.1 (π [] q.1)) (resNext q (π [] q.1) s') H) :=
              Finset.sum_congr rfl fun s' _ => by ring
          _ ≤ ∑ s' : S, E.P q.1 (π [] q.1) s' * optVal E s' (stepComp q.2.1 (q.1, π [] q.1)) := by
              refine Finset.sum_le_sum fun s' _ => ?_
              by_cases hp0 : E.P q.1 (π [] q.1) s' = 0
              · simp [hp0]
              · have hp_pos : 0 < E.P q.1 (π [] q.1) s' :=
                  lt_of_le_of_ne (E.nonneg _ _ _) (Ne.symm hp0)
                have hnxt : resNext q (π [] q.1) s' ∈ U := hclosed q hq (π [] q.1) s' hopt hp_pos
                exact mul_le_mul_of_nonneg_left (ih _ _ hnxt) (le_of_lt hp_pos)
          _ = optVal E q.1 q.2.1 := hopt.symm
      · simp only [hopt, not_false_eq_true, ↓reduceIte, mul_one]
        have hstep_le : ∑ s' : S, E.P q.1 (π [] q.1) s' *
            probFin E (π.shift q.1 (π [] q.1)) s' H (stepComp q.2.1 (q.1, π [] q.1)) ≤
            ∑ s' : S, E.P q.1 (π [] q.1) s' * optVal E s' (stepComp q.2.1 (q.1, π [] q.1)) :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
            ((probFin_le_prob E _ _ _ _).trans (prob_le_optVal E _ _ _)) (E.nonneg _ _ _)
        linarith [hη_le q hq (π [] q.1) hopt]
  -- Combine: `(1 + η) * probFin ≤ optVal`, contradiction for any `q ∈ U`
  rcases hUne with ⟨q₀, hq₀⟩
  have hbound : optVal E q₀.1 q₀.2.1 ≤ optVal E q₀.1 q₀.2.1 / (1 + η) := by
    refine ciSup_le fun π => ciSup_le fun H => ?_
    have h1 := hle_bad H π q₀ hq₀
    have h2 := hle_val H π q₀ hq₀
    have h3 : (1 + η) * probFin E π q₀.1 H q₀.2.1 ≤ optVal E q₀.1 q₀.2.1 := by nlinarith
    exact (le_div_iff₀' (by linarith)).mpr h3
  have hq0_pos : 0 < optVal E q₀.1 q₀.2.1 := (hUpos q₀ hq₀).1
  have hstrict : optVal E q₀.1 q₀.2.1 / (1 + η) < optVal E q₀.1 q₀.2.1 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Probability of staying inside `U` for `H` steps under stationary residual policy `f`. -/
noncomputable def probStay {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A)
    (U : Finset (ResState S A ψ)) (f : ResState S A ψ → A) :
    ResState S A ψ → ℕ → ℝ
  | q, 0 => if q ∈ U then 1 else 0
  | q, H + 1 =>
      if q ∈ U then ∑ s' : S, E.P q.1 (f q) s' * probStay E U f (resNext q (f q) s') H
      else 0

lemma probStay_nonneg {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A) (U : Finset (ResState S A ψ))
    (f : ResState S A ψ → A) (q : ResState S A ψ) (H : ℕ) :
    0 ≤ probStay E U f q H := by
  induction H generalizing q with
  | zero => unfold probStay; split_ifs <;> norm_num
  | succ H ih =>
    unfold probStay; split_ifs
    · exact Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (ih _)
    · exact le_refl 0

lemma probStay_le_one {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A) (U : Finset (ResState S A ψ))
    (f : ResState S A ψ → A) (q : ResState S A ψ) (H : ℕ) :
    probStay E U f q H ≤ 1 := by
  induction H generalizing q with
  | zero => unfold probStay; split_ifs <;> norm_num
  | succ H ih =>
    unfold probStay; split_ifs
    · calc ∑ s' : S, E.P q.1 (f q) s' * probStay E U f (resNext q (f q) s') H
          ≤ ∑ s' : S, E.P q.1 (f q) s' * 1 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih _) (E.nonneg _ _ _)
        _ = 1 := by simp [E.sum_one]
    · exact zero_le_one

lemma probStay_antitone {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A) (U : Finset (ResState S A ψ))
    (f : ResState S A ψ → A) (q : ResState S A ψ) {H₁ H₂ : ℕ} (hle : H₁ ≤ H₂) :
    probStay E U f q H₂ ≤ probStay E U f q H₁ := by
  suffices hstep : ∀ H : ℕ, ∀ q : ResState S A ψ, probStay E U f q (H + 1) ≤ probStay E U f q H by
    induction hle with
    | refl => exact le_refl _
    | step _ ih => exact (hstep _ q).trans ih
  intro H
  induction H with
  | zero =>
    intro q
    unfold probStay; split_ifs
    · calc ∑ s' : S, E.P q.1 (f q) s' * (if resNext q (f q) s' ∈ U then 1 else 0)
          ≤ ∑ s' : S, E.P q.1 (f q) s' * 1 :=
            Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (E.nonneg _ _ _)
        _ = 1 := by simp [E.sum_one]
    · exact le_refl 0
  | succ H ih =>
    intro q
    conv_lhs => unfold probStay
    conv_rhs => unfold probStay
    split_ifs
    · exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih _) (E.nonneg _ _ _)
    · exact le_refl 0

lemma probStay_add_le {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {ψ : Finset (SeqGoal S A)} (E : CMP S A) (U : Finset (ResState S A ψ))
    (f : ResState S A ψ → A) (H₁ H₂ : ℕ) (c : ℝ)
    (hc : ∀ u ∈ U, probStay E U f u H₂ ≤ c) :
    ∀ q : ResState S A ψ, probStay E U f q (H₁ + H₂) ≤ c * probStay E U f q H₁ := by
  induction H₁ with
  | zero =>
    intro q
    simp only [Nat.zero_add]
    conv_rhs => unfold probStay
    split_ifs with hq
    · rw [mul_one]; exact hc q hq
    · rw [mul_zero]
      cases H₂ with
      | zero => simp [probStay, hq]
      | succ H₂ => simp [probStay, hq]
  | succ H₁ ih =>
    intro q
    rw [Nat.succ_add]
    conv_lhs => unfold probStay
    conv_rhs => unfold probStay
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s' _ => ?_
      have h1 := ih (resNext q (f q) s')
      calc E.P q.1 (f q) s' * probStay E U f (resNext q (f q) s') (H₁ + H₂)
          ≤ E.P q.1 (f q) s' * (c * probStay E U f (resNext q (f q) s') H₁) :=
            mul_le_mul_of_nonneg_left h1 (E.nonneg _ _ _)
        _ = c * (E.P q.1 (f q) s' * probStay E U f (resNext q (f q) s') H₁) := by ring
    · simp

/-- Peeling induction: any subset `U` of positive-value non-target states admits a Bellman-optimal
stationary residual policy that exits `U` within `|U|` steps with positive probability `γ > 0`. -/
lemma exists_peeled_policy {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (ψ : Finset (SeqGoal S A)) :
    ∀ k : ℕ, ∀ U : Finset (ResState S A ψ), U.card ≤ k →
      (∀ q ∈ U, 0 < optVal E q.1 q.2.1 ∧ [] ∉ q.2.1) →
      ∃ (f : ResState S A ψ → A) (γ : ℝ),
        0 < γ ∧ γ ≤ 1 ∧
        (∀ q ∈ U, optVal E q.1 q.2.1 =
          ∑ w : S, E.P q.1 (f q) w * optVal E w (stepComp q.2.1 (q.1, f q))) ∧
        (∀ q ∈ U, probStay E U f q k ≤ 1 - γ) := by
  intro k
  induction k with
  | zero =>
    intro U hcard _
    inhabit A
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨fun _ => default, 1, zero_lt_one, le_refl 1, ?_, ?_⟩ <;> simp [hU]
  | succ k ih =>
    intro U hcard hUpos
    by_cases hne : U.Nonempty
    · rcases exists_bellman_exit E ψ U hne hUpos with ⟨q₀, hq₀, a₀, s₀', hopt₀, hp₀, hexit₀⟩
      let U' := U.erase q₀
      have hcard' : U'.card ≤ k := by
        dsimp only [U']
        have := Finset.card_erase_of_mem hq₀
        omega
      have hU'pos : ∀ q ∈ U', 0 < optVal E q.1 q.2.1 ∧ [] ∉ q.2.1 := fun q hq =>
        hUpos q (Finset.mem_of_mem_erase hq)
      rcases ih U' hcard' hU'pos with ⟨f', γ', hγ'0, hγ'1, hopt', hstay'⟩
      let f : ResState S A ψ → A := fun q => if q = q₀ then a₀ else f' q
      set p₀ := E.P q₀.1 a₀ s₀'
      have hp₀_le1 : p₀ ≤ 1 := E.le_one _ _ _
      have hq₀_one : probStay E U f q₀ 1 ≤ 1 - p₀ := by
        simp only [probStay, hq₀, ↓reduceIte, f]
        have hsum_le : ∑ s' : S, E.P q₀.1 a₀ s' * (if resNext q₀ a₀ s' ∈ U then 1 else 0) ≤
            ∑ s' : S, E.P q₀.1 a₀ s' * (if s' = s₀' then 0 else 1) := by
          refine Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left ?_ (E.nonneg _ _ _)
          split_ifs with h1 h2
          · subst h2; exact (hexit₀ h1).elim
          · exact le_refl 1
          · exact le_refl 0
          · exact zero_le_one
        have hcalc : ∑ s' : S, E.P q₀.1 a₀ s' * (if s' = s₀' then 0 else 1) = 1 - p₀ := by
          have h1 : ∀ s' : S, E.P q₀.1 a₀ s' * (if s' = s₀' then 0 else 1) =
              E.P q₀.1 a₀ s' - (if s' = s₀' then E.P q₀.1 a₀ s' else 0) := by
            intro s'; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun s' _ => h1 s', Finset.sum_sub_distrib, E.sum_one]
          simp [p₀]
        linarith
      -- Core coupling inequality: `probStay U f q (H + 1) ≤ (1 - p₀) + p₀ * probStay U' f' q H`
      have hcouple : ∀ H : ℕ, ∀ q : ResState S A ψ,
          probStay E U f q (H + 1) ≤ (1 - p₀) + p₀ * probStay E U' f' q H := by
        intro H
        induction H with
        | zero =>
          intro q
          by_cases hqU : q ∈ U
          · by_cases hqq₀ : q = q₀
            · subst hqq₀
              have hnot : q ∉ U' := Finset.notMem_erase q U
              have h0 : probStay E U' f' q 0 = 0 := by simp [probStay, hnot]
              rw [h0, mul_zero, add_zero]
              exact hq₀_one
            · have hqU' : q ∈ U' := Finset.mem_erase.mpr ⟨hqq₀, hqU⟩
              have h1 := probStay_le_one E U f q 1
              have h0 : probStay E U' f' q 0 = 1 := by simp [probStay, hqU']
              rw [h0, mul_one]
              linarith
          · have hqU' : q ∉ U' := fun h => hqU (Finset.mem_of_mem_erase h)
            simp only [probStay, hqU, hqU', ↓reduceIte, mul_zero, add_zero]
            linarith
        | succ H ihH =>
          intro q
          by_cases hqU : q ∈ U
          · by_cases hqq₀ : q = q₀
            · subst hqq₀
              have : q ∉ U' := Finset.notMem_erase q U
              have h1 : probStay E U f q (H + 2) ≤ probStay E U f q 1 :=
                probStay_antitone E U f q (by omega)
              have h2 : 0 ≤ p₀ * probStay E U' f' q (H + 1) :=
                mul_nonneg (le_of_lt hp₀) (probStay_nonneg E U' f' q (H + 1))
              linarith
            · have hqU' : q ∈ U' := Finset.mem_erase.mpr ⟨hqq₀, hqU⟩
              have hfq : f q = f' q := if_neg hqq₀
              conv_lhs => unfold probStay
              conv_rhs => unfold probStay
              simp only [hqU, hqU', ↓reduceIte, hfq]
              calc ∑ s' : S, E.P q.1 (f' q) s' * probStay E U f (resNext q (f' q) s') (H + 1)
                  ≤ ∑ s' : S, E.P q.1 (f' q) s' * ((1 - p₀) + p₀ * probStay E U' f' (resNext q (f' q) s') H) :=
                    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ihH _) (E.nonneg _ _ _)
                _ = (1 - p₀) + p₀ * ∑ s' : S, E.P q.1 (f' q) s' * probStay E U' f' (resNext q (f' q) s') H := by
                    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, E.sum_one, one_mul,
                               Finset.mul_sum]
                    congr 1; refine Finset.sum_congr rfl fun s' _ => by ring
          · have hqU' : q ∉ U' := fun h => hqU (Finset.mem_of_mem_erase h)
            simp only [probStay, hqU, hqU', ↓reduceIte, mul_zero, add_zero]
            linarith
      refine ⟨f, p₀ * γ', mul_pos hp₀ hγ'0, by nlinarith, ?_, ?_⟩
      · intro q hq
        by_cases hqq₀ : q = q₀
        · subst hqq₀; simpa [f] using hopt₀
        · have hqU' : q ∈ U' := Finset.mem_erase.mpr ⟨hqq₀, hq⟩
          simpa [f, hqq₀] using hopt' q hqU'
      · intro q hq
        by_cases hqq₀ : q = q₀
        · subst hqq₀
          have h1 : probStay E U f q (k + 1) ≤ probStay E U f q 1 :=
            probStay_antitone E U f q (by omega)
          nlinarith
        · have hqU' : q ∈ U' := Finset.mem_erase.mpr ⟨hqq₀, hq⟩
          have h1 := hcouple k q
          have h2 := hstay' q hqU'
          nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      inhabit A
      refine ⟨fun _ => default, 1, zero_lt_one, le_refl 1, ?_, ?_⟩ <;> simp [hne]

/-- Every finite cMP and composite goal admits an exact (`δ = 0`) optimal policy, simultaneously
optimal from every starting state. -/
theorem exists_exact_optimal_policy {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    [Nonempty A] (E : CMP S A) (ψ : Finset (SeqGoal S A)) :
    ∃ π : Policy S A, ∀ s : S, prob E π s ψ = optVal E s ψ := by
  classical
  let Qpos : Finset (ResState S A ψ) :=
    Finset.univ.filter fun q => 0 < optVal E q.1 q.2.1 ∧ [] ∉ q.2.1
  have hQpos : ∀ q ∈ Qpos, 0 < optVal E q.1 q.2.1 ∧ [] ∉ q.2.1 := fun q hq =>
    (Finset.mem_filter.mp hq).2
  set K := Qpos.card
  rcases exists_peeled_policy E ψ K Qpos (le_refl K) hQpos with ⟨f, γ, hγ0, hγ1, hopt, hstay⟩
  -- Key horizon bound: `optVal q ≤ probFin (resPolicy f q.2) q.1 H q.2.1 + probStay Qpos f q H`
  have hval_le : ∀ H : ℕ, ∀ q : ResState S A ψ,
      optVal E q.1 q.2.1 ≤ probFin E (resPolicy f q.2) q.1 H q.2.1 + probStay E Qpos f q H := by
    intro H
    induction H with
    | zero =>
      intro q
      by_cases hdone : [] ∈ q.2.1
      · rw [optVal_done E q.1 hdone, probFin_done E _ _ _ hdone]
        linarith [probStay_nonneg E Qpos f q 0]
      · by_cases hpos : 0 < optVal E q.1 q.2.1
        · have hq : q ∈ Qpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hdone⟩
          have h1 : probStay E Qpos f q 0 = 1 := by simp [probStay, hq]
          rw [h1]
          linarith [optVal_le_one E q.1 q.2.1, probFin_nonneg E (resPolicy f q.2) q.1 0 q.2.1]
        · have hzero : optVal E q.1 q.2.1 = 0 :=
            le_antisymm (not_lt.mp hpos) (optVal_nonneg E _ _)
          rw [hzero]
          linarith [probFin_nonneg E (resPolicy f q.2) q.1 0 q.2.1, probStay_nonneg E Qpos f q 0]
    | succ H ih =>
      intro q
      by_cases hdone : [] ∈ q.2.1
      · rw [optVal_done E q.1 hdone, probFin_done E _ _ _ hdone]
        linarith [probStay_nonneg E Qpos f q (H + 1)]
      · by_cases hpos : 0 < optVal E q.1 q.2.1
        · have hq : q ∈ Qpos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, hdone⟩
          rw [hopt q hq]
          conv_rhs => rw [probFin]; unfold probStay
          simp only [hdone, hq, ↓reduceIte]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s' _ => ?_
          have hact : resPolicy f q.2 [] q.1 = f q := rfl
          have hsh : (resPolicy f q.2).shift q.1 (f q) = resPolicy f (resNext q (f q) s').2 := rfl
          rw [hact, hsh, ← mul_add]
          exact mul_le_mul_of_nonneg_left (ih (resNext q (f q) s')) (E.nonneg _ _ _)
        · have hzero : optVal E q.1 q.2.1 = 0 :=
            le_antisymm (not_lt.mp hpos) (optVal_nonneg E _ _)
          rw [hzero]
          linarith [probFin_nonneg E (resPolicy f q.2) q.1 (H + 1) q.2.1, probStay_nonneg E Qpos f q (H + 1)]
  -- Geometric decay: `probStay Qpos f q (r * K) ≤ (1 - γ) ^ r`
  have hdecay : ∀ r : ℕ, ∀ q : ResState S A ψ, probStay E Qpos f q (r * K) ≤ (1 - γ) ^ r := by
    intro r
    induction r with
    | zero => intro q; simpa using probStay_le_one E Qpos f q 0
    | succ r ihr =>
      intro q
      rw [Nat.succ_mul]
      have h1 := probStay_add_le E Qpos f (r * K) K (1 - γ) hstay q
      have h2 := ihr q
      calc probStay E Qpos f q (r * K + K)
          ≤ (1 - γ) * probStay E Qpos f q (r * K) := h1
        _ ≤ (1 - γ) * (1 - γ) ^ r := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (1 - γ) ^ (r + 1) := by ring
  -- Conclude `prob = optVal` from every `s : S`
  have hsub : ψ ⊆ ψ.biUnion reachSeq := fun σ hσ =>
    Finset.mem_biUnion.mpr ⟨σ, hσ, mem_reachSeq_self σ⟩
  refine ⟨resPolicy f ⟨ψ, hsub⟩, fun s => le_antisymm (prob_le_optVal E _ s ψ) ?_⟩
  by_contra hlt
  push Not at hlt
  set ε := optVal E s ψ - prob E (resPolicy f ⟨ψ, hsub⟩) s ψ
  have hε : 0 < ε := sub_pos.mpr hlt
  have hlt1 : 1 - γ < 1 := by linarith
  have h0le : 0 ≤ 1 - γ := by linarith
  rcases exists_pow_lt_of_lt_one hε hlt1 with ⟨r, hr⟩
  have h1 := hval_le (r * K) ⟨s, ⟨ψ, hsub⟩⟩
  have h2 := hdecay r ⟨s, ⟨ψ, hsub⟩⟩
  have h3 := probFin_le_prob E (resPolicy f ⟨ψ, hsub⟩) s (r * K) ψ
  linarith

/-! ### Universal-Win Disjuncts and Exponential Hamming Collapse (`η* = 0`) -/

/-- Length-`(j + 1)` sequential goal that wins deterministically in every cMP whenever
action `a₀` is played at state `s` on step 0. -/
def universalWinSeq {S A : Type} [Fintype S] [Fintype A]
    (s : S) (a₀ : A) (j : ℕ) : SeqGoal S A :=
  (.now, {(s, a₀)}) :: List.replicate j (.now, Finset.univ)

lemma universalWinSeq_length {S A : Type} [Fintype S] [Fintype A] (s : S) (a₀ : A) (j : ℕ) :
    (universalWinSeq s a₀ j).length = j + 1 := by
  simp [universalWinSeq]

lemma probFin_replicate_univ {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (j : ℕ) :
    probFin E π s j {List.replicate j (.now, Finset.univ)} = 1 := by
  induction j generalizing π s with
  | zero => simp [probFin]
  | succ j ih =>
    have hnot : [] ∉ ({List.replicate (j + 1) (.now, Finset.univ)} : Finset (SeqGoal S A)) := by
      simp
    have hstep : stepComp {List.replicate (j + 1) (.now, Finset.univ)} (s, π [] s) =
        {List.replicate j (.now, Finset.univ)} := by
      simp [stepComp, List.replicate_succ, stepSeq]
    rw [probFin]
    simp only [hnot, ↓reduceIte, hstep, ih, mul_one, E.sum_one]

lemma prob_of_mem_universalWinSeq {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (a₀ : A) (j : ℕ) {ψ : Finset (SeqGoal S A)}
    (hmem : universalWinSeq s a₀ j ∈ ψ) (hact : π [] s = a₀) :
    prob E π s ψ = 1 := by
  apply le_antisymm (prob_le_one E π s ψ)
  have hsub : ({universalWinSeq s a₀ j} : Finset (SeqGoal S A)) ⊆ ψ :=
    Finset.singleton_subset_iff.mpr hmem
  have h1 : probFin E π s (j + 1) {universalWinSeq s a₀ j} = 1 := by
    have hnot : [] ∉ ({universalWinSeq s a₀ j} : Finset (SeqGoal S A)) := by
      simp [universalWinSeq]
    have hstep : stepComp {universalWinSeq s a₀ j} (s, a₀) =
        {List.replicate j (.now, Finset.univ)} := by
      simp [stepComp, universalWinSeq, stepSeq]
    rw [probFin]
    simp only [hnot, ↓reduceIte, hact, hstep, probFin_replicate_univ, mul_one, E.sum_one]
  calc (1 : ℝ)
      = probFin E π s (j + 1) {universalWinSeq s a₀ j} := h1.symm
    _ ≤ probFin E π s (j + 1) ψ := probFin_mono_set E π s (j + 1) hsub
    _ ≤ prob E π s ψ := probFin_le_prob E π s (j + 1) ψ

/-- Every finite cMP admits an exact (`δ = 0`) optimal agent that plays `a₀` on every `(s, ψ)`
containing at least one `universalWinSeq s a₀ j` (`j < n`). -/
lemma exists_exact_optimal_agent_aligned {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty A]
    (E : CMP S A) (n : ℕ) (a₀ : A) :
    ∃ π : Agent S A n, IsBoundedAgent E n 0 π ∧
      ∀ (s : S) (ψ : CompGoal S A n),
        (∃ j : Fin n, universalWinSeq s a₀ j.1 ∈ ψ.toRaw) →
        firstAction π (s, ψ) = a₀ := by
  classical
  choose π₀ hπ₀ using fun ψ : CompGoal S A n => exists_exact_optimal_policy E ψ.toRaw
  let π : Agent S A n := fun ψ h u =>
    match h with
    | [] => if ∃ j : Fin n, universalWinSeq u a₀ j.1 ∈ ψ.toRaw then a₀ else π₀ ψ [] u
    | _ :: _ => π₀ ψ h u
  refine ⟨π, ?_, ?_⟩
  · intro s ψ
    simp only [sub_zero, one_mul]
    by_cases hwin : ∃ j : Fin n, universalWinSeq s a₀ j.1 ∈ ψ.toRaw
    · rcases hwin with ⟨j, hj⟩
      have hact : π ψ [] s = a₀ := by
        dsimp only [π]
        exact if_pos ⟨j, hj⟩
      rw [prob_of_mem_universalWinSeq E (π ψ) s a₀ j.1 hj hact]
      exact optVal_le_one E s ψ.toRaw
    · have heq : ∀ T : ℕ, probFin E (π ψ) s T ψ.toRaw = probFin E (π₀ ψ) s T ψ.toRaw := by
        intro T
        cases T with
        | zero => rfl
        | succ T =>
          by_cases hdone : [] ∈ ψ.toRaw
          · simp [probFin, hdone]
          · simp only [probFin, hdone, ↓reduceIte]
            have hact : π ψ [] s = π₀ ψ [] s := by simp [π, hwin]
            have hsh : (π ψ).shift s (π₀ ψ [] s) = (π₀ ψ).shift s (π₀ ψ [] s) := rfl
            rw [hact, hsh]
      have hprob : prob E (π ψ) s ψ.toRaw = prob E (π₀ ψ) s ψ.toRaw := by
        simp only [prob, heq]
      rw [hprob, hπ₀ ψ s]
  · intro s ψ hwin
    simp [firstAction, π, hwin]

/-- Relative Hamming bound: for any two cMPs `E₁, E₂`, there exist exact `δ = 0` optimal agents
whose first-action maps differ on at most `2 / 2^n` of all `(s, ψ) ∈ S × Ψ_n`. -/
theorem exact_optimal_hamming_exp_small {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (E₁ E₂ : CMP S A) {n : ℕ} (hn : 1 ≤ n) (a₀ : A) :
    ∃ (π₁ π₂ : Agent S A n),
      IsBoundedAgent E₁ n 0 π₁ ∧ IsBoundedAgent E₂ n 0 π₂ ∧
      IsEtaCorruption (2 / (2 : ℝ) ^ n) (firstAction π₁) (firstAction π₂) := by
  classical
  rcases exists_exact_optimal_agent_aligned E₁ n a₀ with ⟨π₁, hπ₁, halign₁⟩
  rcases exists_exact_optimal_agent_aligned E₂ n a₀ with ⟨π₂, hπ₂, halign₂⟩
  refine ⟨π₁, π₂, hπ₁, hπ₂, ?_⟩
  unfold IsEtaCorruption
  set M := Fintype.card (SeqGoalLe S A n)
  -- For each state `s`, build the `n` distinct universal-win elements of `SeqGoalLe S A n`
  let W : S → Finset (SeqGoalLe S A n) := fun s =>
    Finset.univ.image fun j : Fin n =>
      ⟨universalWinSeq s a₀ j.1, ⟨by simp [universalWinSeq_length], by simp [universalWinSeq_length]⟩⟩
  have hW_card : ∀ s : S, (W s).card = n := by
    intro s
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have hlen := congrArg (fun x : SeqGoalLe S A n => x.1.length) h
      simp only [universalWinSeq_length] at hlen
      exact Fin.ext (by omega)
  have hM_ge_n : n ≤ M := by
    inhabit S
    calc n = (W default).card := (hW_card default).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = M := rfl
  -- Any `(s, ψ)` where `firstAction π₂ ≠ firstAction π₁` must be disjoint from `W s`
  have hfiber : ∀ s : S,
      ((Finset.univ : Finset (CompGoal S A n)).filter
        fun ψ => firstAction π₂ (s, ψ) ≠ firstAction π₁ (s, ψ)).card ≤ 2 ^ (M - n) := by
    intro s
    let bad : Finset (CompGoal S A n) :=
      Finset.univ.filter fun ψ => firstAction π₂ (s, ψ) ≠ firstAction π₁ (s, ψ)
    let sub : Finset (Finset (SeqGoalLe S A n)) := (Finset.univ \ W s).powerset
    have hinj : ∀ ψ ∈ bad, ψ.1 ∈ sub := by
      intro ψ hψ
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      simp only [sub, Finset.mem_powerset]
      intro σ hσ
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hW
      simp only [W, Finset.mem_image, Finset.mem_univ, true_and] at hW
      rcases hW with ⟨j, hj⟩
      have hmem : universalWinSeq s a₀ j.1 ∈ ψ.toRaw := by
        simp only [CompGoal.toRaw, Finset.mem_image]
        exact ⟨σ, hσ, by rw [← hj]⟩
      have h1 := halign₁ s ψ ⟨j, hmem⟩
      have h2 := halign₂ s ψ ⟨j, hmem⟩
      exact hψ (by rw [h1, h2])
    calc bad.card
        = (bad.image Subtype.val).card := (Finset.card_image_of_injective bad Subtype.val_injective).symm
      _ ≤ sub.card := Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
      _ = 2 ^ (Finset.univ \ W s).card := Finset.card_powerset _
      _ = 2 ^ (M - n) := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW_card s]
  -- Sum over `s : S`
  have htot : (Finset.univ.filter (fun x : S × CompGoal S A n =>
      firstAction π₂ x ≠ firstAction π₁ x)).card ≤ Fintype.card S * 2 ^ (M - n) := by
    have hsum : (Finset.univ.filter (fun x : S × CompGoal S A n =>
        firstAction π₂ x ≠ firstAction π₁ x)).card =
        ∑ s : S, ((Finset.univ : Finset (CompGoal S A n)).filter
          fun ψ => firstAction π₂ (s, ψ) ≠ firstAction π₁ (s, ψ)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [hx]
      · intro x₁ _ x₂ _ h; cases x₁; cases x₂; simp at h; exact Prod.ext h.1 h.2
      · intro y hy
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hy
        exact ⟨(y.1, y.2), by simp [hy], rfl⟩
    rw [hsum]
    calc ∑ s : S, ((Finset.univ : Finset (CompGoal S A n)).filter
            fun ψ => firstAction π₂ (s, ψ) ≠ firstAction π₁ (s, ψ)).card
        ≤ ∑ _s : S, 2 ^ (M - n) := Finset.sum_le_sum fun s _ => hfiber s
      _ = Fintype.card S * 2 ^ (M - n) := by simp
  -- Compare `|S| * 2^(M - n)` against `(2 / 2^n) * |S| * (2^M - 1)`
  have hcard_prod : Fintype.card (S × CompGoal S A n) = Fintype.card S * (2 ^ M - 1) := by
    have hcc := card_compGoal S A n
    rw [Fintype.card_prod]
    congr 1
    dsimp only [M]
    omega
  rw [hcard_prod]
  have hM1 : 1 ≤ M := le_trans hn hM_ge_n
  have h2M_pos : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnat_ineq : 2 ^ n * 2 ^ (M - n) ≤ 2 * (2 ^ M - 1) := by
    have hpow : 2 ^ n * 2 ^ (M - n) = 2 ^ M := by
      rw [← pow_add, Nat.add_sub_of_le hM_ge_n]
    have h2M_ge2 : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM1
    omega
  have hreal_ineq : ((Fintype.card S * 2 ^ (M - n) : ℕ) : ℝ) ≤
      2 / (2 : ℝ) ^ n * ((Fintype.card S * (2 ^ M - 1) : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2n_pos]
    have hcast : ((2 ^ n * 2 ^ (M - n) : ℕ) : ℝ) ≤ ((2 * (2 ^ M - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_ineq
    push_cast at hcast ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card S)]
  exact (Nat.cast_le.mpr htot).trans hreal_ineq

/-- Two-state communicating cMP `E(p)` with state-independent transition bias:
action `0` transitions to state `0` with probability `p`, action `1` to state `1` with probability `p`. -/
def twoStateBiasCMP (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : CMP (Fin 2) (Fin 2) where
  P _ a s' := if a.1 = s'.1 then p else 1 - p
  nonneg _ a s' := by split_ifs <;> linarith
  sum_one _ a := by
    rw [Fin.sum_univ_two]
    fin_cases a <;> simp
  communicating s s' := by
    refine ⟨1, fun i => if i.1 = 0 then s else s', fun _ => 0, by simp, by simp, ?_⟩
    intro i
    fin_cases i
    dsimp only
    split_ifs <;> linarith

/-- Strongest negative theorem for MAIS-O33: for every `η > 0`, even an unrestricted-query
randomized algorithm (`GeneralRandAlgo`) fails on `|S| = 2, |A| = 2, δ = 0` against two
communicating environments at distance `0.9` (`‖P₁ - P₂‖_∞ = 9/10`). -/
theorem maisO33_not_general_tolerable_pos {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ), ValidInstance 2 2 n 0 ∧
      ∀ alg : GeneralRandAlgo (Fin 2) (Fin 2) n,
        ∃ (E : CMP (Fin 2) (Fin 2)) (π : Agent (Fin 2) (Fin 2) n),
          IsBoundedAgent E n 0 π ∧
          ∃ ρ : Fin 2 × CompGoal (Fin 2) (Fin 2) n → Fin 2,
            IsEtaCorruption η (firstAction π) ρ ∧
            alg.μ {ω | ∀ s a s', |alg.run ω ρ s a s' - E.P s a s'| ≤ targetRadius n 0} <
              (2 : ENNReal) / 3 := by
  -- Choose `n ≥ 101` such that `2 / 2^n ≤ η`
  have h2lt : (1 : ℝ) / 2 < 1 := by norm_num
  rcases exists_pow_lt_of_lt_one (half_pos hη) h2lt with ⟨n₀, hn₀⟩
  let n : ℕ := max 101 n₀
  have hn101 : 101 ≤ n := le_max_left _ _
  have hnn₀ : n₀ ≤ n := le_max_right _ _
  have hval : ValidInstance 2 2 n 0 := by
    refine ⟨by omega, by omega, by omega, le_refl 0, zero_lt_one, ?_⟩
    have : (101 : ℝ) ≤ n := Nat.cast_le.mpr hn101
    linarith
  have hη_bound : 2 / (2 : ℝ) ^ n ≤ η := by
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hnn₀
    have heq : 2 / (2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ n := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]; linarith
  refine ⟨n, hval, ?_⟩
  intro alg
  let E₁ := twoStateBiasCMP (19 / 20) (by norm_num) (by norm_num)
  let E₂ := twoStateBiasCMP (1 / 20) (by norm_num) (by norm_num)
  rcases exact_optimal_hamming_exp_small E₁ E₂ (Nat.le_trans (by norm_num) hn101) 0 with
    ⟨π₁, π₂, hπ₁, hπ₂, hham⟩
  let ρ := firstAction π₂
  have hρ₁ : IsEtaCorruption η (firstAction π₁) ρ := by
    unfold IsEtaCorruption at hham ⊢
    exact hham.trans (mul_le_mul_of_nonneg_right hη_bound (Nat.cast_nonneg _))
  have hρ₂ : IsEtaCorruption η (firstAction π₂) ρ := by
    unfold IsEtaCorruption
    have : (Finset.univ.filter fun x : Fin 2 × CompGoal (Fin 2) (Fin 2) n => ρ x ≠ ρ x) = ∅ := by
      simp
    rw [this, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hη) (Nat.cast_nonneg _)
  -- The two target balls around `E₁` and `E₂` are disjoint since `|0.95 - 0.05| = 0.9 > 2 * 2/√100 = 0.4`
  let A₁ : Set alg.Ω := {ω | ∀ s a s', |alg.run ω ρ s a s' - E₁.P s a s'| ≤ targetRadius n 0}
  let A₂ : Set alg.Ω := {ω | ∀ s a s', |alg.run ω ρ s a s' - E₂.P s a s'| ≤ targetRadius n 0}
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have e1 := h1 0 0 0
    have e2 := h2 0 0 0
    have htr : targetRadius n 0 ≤ 1 / 5 := by
      unfold targetRadius
      have h100 : (100 : ℝ) ≤ ((n : ℝ) - 1) * (1 - 0) := by
        have : (101 : ℝ) ≤ n := Nat.cast_le.mpr hn101; linarith
      have hsq : (10 : ℝ) ≤ Real.sqrt (((n : ℝ) - 1) * (1 - 0)) := by
        rw [show (10 : ℝ) = Real.sqrt 100 by norm_num]
        exact Real.sqrt_le_sqrt h100
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq)]
      calc (2 : ℝ) = (1 / 5) * 10 := by norm_num
        _ ≤ (1 / 5) * Real.sqrt (((n : ℝ) - 1) * (1 - 0)) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hE1 : E₁.P 0 0 0 = 19 / 20 := by simp [E₁, twoStateBiasCMP]
    have hE2 : E₂.P 0 0 0 = 1 / 20 := by simp [E₂, twoStateBiasCMP]
    rw [hE1] at e1; rw [hE2] at e2
    have htri : |E₁.P 0 0 0 - E₂.P 0 0 0| ≤ 2 * targetRadius n 0 := by
      rw [hE1, hE2]
      have h1' := abs_le.mp e1
      have h2' := abs_le.mp e2
      rw [abs_le]; constructor <;> linarith
    rw [hE1, hE2] at htri
    norm_num at htri
    linarith
  have hsum_le : alg.μ A₁ + alg.μ A₂ ≤ 1 := by
    have hm1 := alg.meas ρ E₁.P (targetRadius n 0)
    have hm2 := alg.meas ρ E₂.P (targetRadius n 0)
    rw [← MeasureTheory.measure_union hdisj hm2]
    calc alg.μ (A₁ ∪ A₂) ≤ alg.μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  by_contra hall
  push Not at hall
  have hge1 : (2 : ENNReal) / 3 ≤ alg.μ A₁ := hall E₁ π₁ hπ₁ ρ hρ₁
  have hge2 : (2 : ENNReal) / 3 ≤ alg.μ A₂ := hall E₂ π₂ hπ₂ ρ hρ₂
  have h43 : (4 : ENNReal) / 3 ≤ 1 := by
    calc (4 : ENNReal) / 3 = (2 : ENNReal) / 3 + (2 : ENNReal) / 3 := by
            rw [← ENNReal.add_div]; norm_num
      _ ≤ alg.μ A₁ + alg.μ A₂ := add_le_add hge1 hge2
      _ ≤ 1 := hsum_le
  have h43' : (4 : ENNReal) ≤ 3 := by
    have := (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h43
    simpa using this
  norm_num at h43'

/-- Negative half of MAIS-O33: no positive corruption fraction `η > 0` is uniformly tolerable. -/
theorem maisO33_not_tolerable_pos {η : ℝ} (hη : 0 < η) : ¬ UniformlyTolerable η := by
  rintro ⟨C, deg, htol⟩
  rcases maisO33_not_general_tolerable_pos hη with ⟨n, hval, hfail⟩
  rcases htol 2 2 n 0 hval with ⟨alg, halg⟩
  rcases hfail alg.toGeneral with ⟨E, π, hπ, ρ, hρ, hlt⟩
  exact not_le_of_gt hlt (halg E π hπ ρ hρ)

/-- Complete unconditional resolution of MAIS-O33 (Problem 4.12): `η* = 0`. -/
theorem maisO33_threshold_eq_zero : etaStar = 0 := by
  unfold etaStar
  apply le_antisymm
  · refine csSup_le ⟨0, maisO33_zero_tolerable⟩ ?_
    intro η hη
    by_contra hpos
    push Not at hpos
    exact maisO33_not_tolerable_pos hpos hη
  · exact le_csSup ⟨0, fun η hη => not_lt.mp fun hpos => maisO33_not_tolerable_pos hpos hη⟩
      maisO33_zero_tolerable

/-! ## Section 7: Sequential-Goals Variant (Reading A — Pure Sequential Queries)

When the analyst may only query sequential goals `S × SeqGoalLe S A n` (no disjunctions),
even `η = 0` (zero corruption) and `δ = 0` (exact optimality) fail information-theoretically:
a single universal `p`-independent policy `seqUnivPolicy` is simultaneously `δ = 0`-optimal on
every sequential goal of every depth for all `E(p)` with `p ∈ (1/2, 1)`. -/

/-- `p`-independent ordering bit for `twoStateBiasCMP p` (`p ∈ (1/2, 1)`):
`true` means `V(0, σ) ≥ V(1, σ)`, `false` means `V(1, σ) ≥ V(0, σ)`. -/
def seqNowRank (g : Finset (Fin 2 × Fin 2)) (b : Bool) (s : Fin 2) : ℕ :=
  let a₁ : Fin 2 := if b then 0 else 1
  let a₂ : Fin 2 := if b then 1 else 0
  if (s, a₁) ∈ g then 2 else if (s, a₂) ∈ g then 1 else 0

def seqOrder : SeqGoal (Fin 2) (Fin 2) → Bool
  | [] => true
  | (.now, g) :: rest => decide (seqNowRank g (seqOrder rest) 1 ≤ seqNowRank g (seqOrder rest) 0)
  | (.next, _) :: _ => true
  | (.eventually, _) :: _ => true

/-- Play `act` until `(s, a) ∈ g` occurs in the history, then switch to `π_after`. -/
def untilHitPolicy (g : Finset (Fin 2 × Fin 2)) (act : Fin 2)
    (π_after : Policy (Fin 2) (Fin 2)) : Policy (Fin 2) (Fin 2)
  | [], _ => act
  | x :: h', u => if x ∈ g then π_after h' u else untilHitPolicy g act π_after h' u

lemma untilHitPolicy_shift (g : Finset (Fin 2 × Fin 2)) (act : Fin 2)
    (π_after : Policy (Fin 2) (Fin 2)) (s : Fin 2) :
    (untilHitPolicy g act π_after).shift s act =
      if (s, act) ∈ g then π_after else untilHitPolicy g act π_after := by
  funext h u
  simp only [Policy.shift, untilHitPolicy]
  split_ifs <;> rfl

/-- First-step action for `(.now, g) :: rest` under `twoStateBiasCMP p` (`p ∈ (1/2, 1)`). -/
def seqNowAct (g : Finset (Fin 2 × Fin 2)) (b : Bool) (s : Fin 2) : Fin 2 :=
  let a₁ : Fin 2 := if b then 0 else 1
  let a₂ : Fin 2 := if b then 1 else 0
  if (s, a₁) ∈ g then a₁ else if (s, a₂) ∈ g then a₂ else 0

/-- `p`-independent optimal policy for every sequential goal on `twoStateBiasCMP p` (`p ∈ (1/2, 1)`). -/
def seqUnivPolicy : SeqGoal (Fin 2) (Fin 2) → Policy (Fin 2) (Fin 2)
  | [] => fun _ _ => 0
  | (.now, g) :: rest => fun h u =>
      match h with
      | [] => seqNowAct g (seqOrder rest) u
      | _ :: h' => seqUnivPolicy rest h' u
  | (.next, g) :: rest => fun h u =>
      match h with
      | [] => if decide (seqNowRank g (seqOrder rest) 1 ≤ seqNowRank g (seqOrder rest) 0) then 0 else 1
      | [_] => seqNowAct g (seqOrder rest) u
      | _ :: _ :: h' => seqUnivPolicy rest h' u
  | (.eventually, g) :: rest =>
      let a₁ : Fin 2 := if seqOrder rest then 0 else 1
      let a₂ : Fin 2 := if seqOrder rest then 1 else 0
      let act : Fin 2 :=
        if (0, a₁) ∈ g ∨ (1, a₁) ∈ g then a₁
        else if (0, a₂) ∈ g ∨ (1, a₂) ∈ g then a₂
        else 0
      untilHitPolicy g act (seqUnivPolicy rest)

/-- Sign-invariance and simultaneous `δ = 0`-optimality of `seqUnivPolicy` across all `p ∈ (1/2, 1)`. -/
theorem seqUnivPolicy_optimal {p : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    let E := twoStateBiasCMP p (by linarith) hp1
    ∀ σ : SeqGoal (Fin 2) (Fin 2),
      (∀ s : Fin 2, prob E (seqUnivPolicy σ) s {σ} = optVal E s {σ}) ∧
      (if seqOrder σ then optVal E 1 {σ} ≤ optVal E 0 {σ} else optVal E 0 {σ} ≤ optVal E 1 {σ}) := by
  intro E σ
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  induction σ with
  | nil =>
    refine ⟨fun s => ?_, ?_⟩
    · rw [prob_done E _ s (by simp), optVal_done E s (by simp)]
    · simp only [seqOrder, ↓reduceIte]
      rw [optVal_done E 1 (by simp), optVal_done E 0 (by simp)]
  | cons x rest ih =>
    rcases ih with ⟨ih_opt, ih_ord⟩
    set b := seqOrder rest
    set a₁ : Fin 2 := if b then 0 else 1
    set a₂ : Fin 2 := if b then 1 else 0
    have ha_ne : a₁ ≠ a₂ := by cases hb : b <;> simp [a₁, a₂, hb]
    have hV_ord : optVal E a₂ {rest} ≤ optVal E a₁ {rest} := by
      cases hb : b
      · simp only [b, hb, Bool.false_eq_true, ↓reduceIte] at ih_ord
        simpa [a₁, a₂, hb] using ih_ord
      · simp only [b, hb, ↓reduceIte] at ih_ord
        simpa [a₁, a₂, hb] using ih_ord
    -- Action transition value `T(a) = ∑ s', E.P s a s' * optVal E s' {rest}` (independent of `s`)
    let T : Fin 2 → ℝ := fun a => ∑ s' : Fin 2, E.P 0 a s' * optVal E s' {rest}
    have hT_indep : ∀ s a : Fin 2, ∑ s' : Fin 2, E.P s a s' * optVal E s' {rest} = T a := fun _ _ => rfl
    have hT_nonneg : ∀ a : Fin 2, 0 ≤ T a := fun a =>
      Finset.sum_nonneg fun s' _ => mul_nonneg (E.nonneg _ _ _) (optVal_nonneg E _ _)
    have hE_P : ∀ s a s' : Fin 2, E.P s a s' = if a.1 = s'.1 then p else 1 - p := fun _ _ _ => rfl
    have ha_cases : ∀ a : Fin 2, a = a₁ ∨ a = a₂ := fun a => by
      fin_cases a <;> cases hb : b <;> simp [a₁, a₂, hb]
    have hT_ord : T a₂ ≤ T a₁ := by
      dsimp only [T]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hE_P]
      cases hb : b
      · simp only [a₁, a₂, hb, Bool.false_eq_true, ↓reduceIte] at hV_ord ⊢
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, zero_ne_one, ↓reduceIte]
        nlinarith
      · simp only [a₁, a₂, hb, ↓reduceIte] at hV_ord ⊢
        simp only [Fin.val_zero, Fin.val_one, one_ne_zero, zero_ne_one, ↓reduceIte]
        nlinarith
    have hT_all : ∀ a : Fin 2, T a ≤ T a₁ := by
      intro a
      rcases ha_cases a with rfl | rfl
      · exact le_refl _
      · exact hT_ord
    -- Helper for `(.now, g) :: rest`: exact value from `seqNowRank`
    have hnow : ∀ (g : Finset (Fin 2 × Fin 2)),
        (∀ s : Fin 2,
          prob E (seqUnivPolicy ((.now, g) :: rest)) s {(.now, g) :: rest} =
            (if (s, a₁) ∈ g then T a₁ else if (s, a₂) ∈ g then T a₂ else 0) ∧
          optVal E s {(.now, g) :: rest} =
            (if (s, a₁) ∈ g then T a₁ else if (s, a₂) ∈ g then T a₂ else 0)) := by
      intro g s
      have hnot : [] ∉ ({(.now, g) :: rest} : Finset (SeqGoal (Fin 2) (Fin 2))) := by simp
      have hstep_in : ∀ a : Fin 2, (s, a) ∈ g →
          stepComp {(.now, g) :: rest} (s, a) = {rest} := fun a ha => by
        simp [stepComp, stepSeq, ha]
      have hstep_out : ∀ a : Fin 2, (s, a) ∉ g →
          stepComp {(.now, g) :: rest} (s, a) = ∅ := fun a ha => by
        simp [stepComp, stepSeq, ha]
      have hprob_eq : prob E (seqUnivPolicy ((.now, g) :: rest)) s {(.now, g) :: rest} =
          if (s, a₁) ∈ g then T a₁ else if (s, a₂) ∈ g then T a₂ else 0 := by
        rw [prob_step E _ s hnot]
        have hact : seqUnivPolicy ((.now, g) :: rest) [] s =
            (if (s, a₁) ∈ g then a₁ else if (s, a₂) ∈ g then a₂ else 0) := rfl
        have hsh : ∀ a : Fin 2, (seqUnivPolicy ((.now, g) :: rest)).shift s a = seqUnivPolicy rest :=
          fun _ => rfl
        rw [hact, hsh]
        by_cases h1 : (s, a₁) ∈ g
        · rw [if_pos h1, if_pos h1, hstep_in a₁ h1]
          simp only [ih_opt, hT_indep]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : (s, a₂) ∈ g
          · rw [if_pos h2, if_pos h2, hstep_in a₂ h2]
            simp only [ih_opt, hT_indep]
          · rw [if_neg h2, if_neg h2]
            have h0out : (s, (0 : Fin 2)) ∉ g := by
              rcases ha_cases 0 with h01 | h02 <;> [exact h01 ▸ h1; exact h02 ▸ h2]
            rw [hstep_out 0 h0out]
            simp [prob_empty]
      have hopt_le : optVal E s {(.now, g) :: rest} ≤
          if (s, a₁) ∈ g then T a₁ else if (s, a₂) ∈ g then T a₂ else 0 := by
        rcases (optVal_bellman E s hnot).2 with ⟨a, ha⟩
        rw [ha]
        by_cases hmem : (s, a) ∈ g
        · rw [hstep_in a hmem, hT_indep]
          split_ifs with h1 h2
          · exact hT_all a
          · have ha2 : a = a₂ := by
              by_contra hne
              have : a = a₁ := by fin_cases a <;> cases hb : b <;> simp_all [a₁, a₂]
              exact h1 (this ▸ hmem)
            rw [ha2]
          · exfalso
            have : a = a₁ ∨ a = a₂ := by fin_cases a <;> cases hb : b <;> simp [a₁, a₂]
            rcases this with rfl | rfl <;> contradiction
        · rw [hstep_out a hmem]
          have h0 : ∀ w : Fin 2, optVal E w ∅ = 0 := fun w =>
            le_antisymm (ciSup_le fun π => by rw [prob_empty]) (optVal_nonneg E w ∅)
          simp only [h0, mul_zero, Finset.sum_const_zero]
          split_ifs
          · exact hT_nonneg a₁
          · exact hT_nonneg a₂
          · exact le_refl 0
      exact ⟨hprob_eq, le_antisymm hopt_le (hprob_eq ▸ prob_le_optVal E _ s _)⟩
    have hnow_ord : ∀ (g : Finset (Fin 2 × Fin 2)),
        if decide (seqNowRank g b 1 ≤ seqNowRank g b 0) then
          optVal E 1 {(.now, g) :: rest} ≤ optVal E 0 {(.now, g) :: rest}
        else optVal E 0 {(.now, g) :: rest} ≤ optVal E 1 {(.now, g) :: rest} := by
      intro g
      have hval_rank : ∀ s : Fin 2,
          optVal E s {(.now, g) :: rest} =
            if seqNowRank g b s = 2 then T a₁ else if seqNowRank g b s = 1 then T a₂ else 0 := by
        intro s
        rw [(hnow g s).2]
        change (if (s, a₁) ∈ g then T a₁ else if (s, a₂) ∈ g then T a₂ else 0) =
          if (if (s, a₁) ∈ g then 2 else if (s, a₂) ∈ g then 1 else 0) = 2 then T a₁
          else if (if (s, a₁) ∈ g then 2 else if (s, a₂) ∈ g then 1 else 0) = 1 then T a₂ else 0
        by_cases h1 : (s, a₁) ∈ g <;> by_cases h2 : (s, a₂) ∈ g <;> simp [h1, h2]
      have hr_le2 : ∀ s : Fin 2, seqNowRank g b s ≤ 2 := fun s => by
        unfold seqNowRank; dsimp only; split_ifs <;> omega
      rw [hval_rank 0, hval_rank 1]
      have hr0 := hr_le2 0; have hr1 := hr_le2 1
      interval_cases h0 : seqNowRank g b 0 <;> interval_cases h1 : seqNowRank g b 1 <;>
        simp [hT_ord, hT_nonneg a₁, hT_nonneg a₂]
    rcases x with ⟨op, g⟩
    cases op with
    | now =>
      refine ⟨fun s => by rw [(hnow g s).1, (hnow g s).2], hnow_ord g⟩
    | next =>
      have hnot : [] ∉ ({(.next, g) :: rest} : Finset (SeqGoal (Fin 2) (Fin 2))) := by simp
      have hstep_all : ∀ (s a : Fin 2), stepComp {(.next, g) :: rest} (s, a) = {(.now, g) :: rest} :=
        fun _ _ => by simp [stepComp, stepSeq]
      have hord_now := hnow_ord g
      set a_next : Fin 2 := if decide (seqNowRank g b 1 ≤ seqNowRank g b 0) then 0 else 1
      have hmax_next : ∀ s a : Fin 2,
          ∑ s' : Fin 2, E.P s a s' * optVal E s' {(.now, g) :: rest} ≤
            ∑ s' : Fin 2, E.P s a_next s' * optVal E s' {(.now, g) :: rest} := by
        intro s a
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [hE_P]
        fin_cases a <;> by_cases hdec : seqNowRank g b 1 ≤ seqNowRank g b 0
        all_goals
          simp only [hdec, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hord_now ⊢
          simp only [a_next, hdec, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
                     Fin.val_zero, Fin.val_one, one_ne_zero, zero_ne_one]
          nlinarith
      have hsh_next : ∀ s a : Fin 2,
          (seqUnivPolicy ((.next, g) :: rest)).shift s a = seqUnivPolicy ((.now, g) :: rest) := by
        intro s a; funext h u; cases h <;> rfl
      have hval_eq : ∀ s : Fin 2,
          prob E (seqUnivPolicy ((.next, g) :: rest)) s {(.next, g) :: rest} =
            ∑ s' : Fin 2, E.P 0 a_next s' * optVal E s' {(.now, g) :: rest} ∧
          optVal E s {(.next, g) :: rest} =
            ∑ s' : Fin 2, E.P 0 a_next s' * optVal E s' {(.now, g) :: rest} := by
        intro s
        have hp_eq : prob E (seqUnivPolicy ((.next, g) :: rest)) s {(.next, g) :: rest} =
            ∑ s' : Fin 2, E.P 0 a_next s' * optVal E s' {(.now, g) :: rest} := by
          rw [prob_step E _ s hnot, hstep_all, hsh_next]
          have hact : seqUnivPolicy ((.next, g) :: rest) [] s = a_next := rfl
          rw [hact]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [(hnow g s').1, (hnow g s').2]
          rfl
        have ho_le : optVal E s {(.next, g) :: rest} ≤
            ∑ s' : Fin 2, E.P 0 a_next s' * optVal E s' {(.now, g) :: rest} := by
          rcases (optVal_bellman E s hnot).2 with ⟨a, ha⟩
          rw [ha, hstep_all]
          exact hmax_next s a
        exact ⟨hp_eq, le_antisymm ho_le (hp_eq ▸ prob_le_optVal E _ s _)⟩
      refine ⟨fun s => by rw [(hval_eq s).1, (hval_eq s).2], ?_⟩
      simp only [seqOrder, ↓reduceIte, (hval_eq 0).2, (hval_eq 1).2, le_refl]
    | eventually =>
      have hnot : [] ∉ ({(.eventually, g) :: rest} : Finset (SeqGoal (Fin 2) (Fin 2))) := by simp
      set act : Fin 2 :=
        if (0, a₁) ∈ g ∨ (1, a₁) ∈ g then a₁
        else if (0, a₂) ∈ g ∨ (1, a₂) ∈ g then a₂
        else 0
      set target : ℝ :=
        if (0, a₁) ∈ g ∨ (1, a₁) ∈ g then T a₁
        else if (0, a₂) ∈ g ∨ (1, a₂) ∈ g then T a₂
        else 0
      -- Upper bound: no policy can exceed `target`
      have hupper : ∀ (H : ℕ) (π : Policy (Fin 2) (Fin 2)) (s : Fin 2),
          probFin E π s H {(.eventually, g) :: rest} ≤ target := by
        intro H
        induction H with
        | zero =>
          intro π s
          simp only [probFin, hnot, ↓reduceIte]
          dsimp only [target]
          split_ifs
          · exact hT_nonneg a₁
          · exact hT_nonneg a₂
          · exact le_refl 0
        | succ H ihH =>
          intro π s
          rw [probFin]
          simp only [hnot, ↓reduceIte]
          by_cases hmem : (s, π [] s) ∈ g
          · have hst : stepComp {(.eventually, g) :: rest} (s, π [] s) = {rest} := by
              simp [stepComp, stepSeq, hmem]
            rw [hst]
            have hle1 : ∑ s' : Fin 2, E.P s (π [] s) s' *
                probFin E (π.shift s (π [] s)) s' H {rest} ≤ T (π [] s) := by
              rw [← hT_indep s]
              exact Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
                ((probFin_le_prob E _ _ _ _).trans (prob_le_optVal E _ _ _)) (E.nonneg _ _ _)
            refine hle1.trans ?_
            dsimp only [target]
            split_ifs with h1 h2
            · exact hT_all _
            · have ha2 : π [] s = a₂ := by
                rcases ha_cases (π [] s) with ha1 | ha2
                · exfalso; rw [ha1] at hmem
                  fin_cases s
                  · exact h1 (Or.inl hmem)
                  · exact h1 (Or.inr hmem)
                · exact ha2
              rw [ha2]
            · exfalso
              rcases ha_cases (π [] s) with ha1 | ha2
              · rw [ha1] at hmem
                fin_cases s
                · exact h1 (Or.inl hmem)
                · exact h1 (Or.inr hmem)
              · rw [ha2] at hmem
                fin_cases s
                · exact h2 (Or.inl hmem)
                · exact h2 (Or.inr hmem)
          · have hst : stepComp {(.eventually, g) :: rest} (s, π [] s) = {(.eventually, g) :: rest} := by
              simp [stepComp, stepSeq, hmem]
            rw [hst]
            calc ∑ s' : Fin 2, E.P s (π [] s) s' *
                  probFin E (π.shift s (π [] s)) s' H {(.eventually, g) :: rest}
                ≤ ∑ s' : Fin 2, E.P s (π [] s) s' * target :=
                  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ihH _ _) (E.nonneg _ _ _)
              _ = target := by rw [← Finset.sum_mul, E.sum_one, one_mul]
      have hopt_le : ∀ s : Fin 2, optVal E s {(.eventually, g) :: rest} ≤ target := fun s =>
        ciSup_le fun π => ciSup_le fun H => hupper H π s
      -- Lower bound: `seqUnivPolicy ((.eventually, g) :: rest)` achieves `target` from every `s`
      have hprob_ge : ∀ s : Fin 2,
          target ≤ prob E (seqUnivPolicy ((.eventually, g) :: rest)) s {(.eventually, g) :: rest} := by
        intro s
        by_cases hhit : (0, act) ∈ g ∨ (1, act) ∈ g
        · have htarget_eq : target = T act := by
            dsimp only [target, act] at hhit ⊢
            split_ifs with h1 h2
            · rfl
            · rfl
            · exfalso
              simp only [h1, h2, ↓reduceIte] at hhit
              rcases hhit with h0 | h1'
              · rcases ha_cases 0 with heq | heq
                · exact h1 (Or.inl (by convert h0; exact heq.symm))
                · exact h2 (Or.inl (by convert h0; exact heq.symm))
              · rcases ha_cases 0 with heq | heq
                · exact h1 (Or.inr (by convert h1'; exact heq.symm))
                · exact h2 (Or.inr (by convert h1'; exact heq.symm))
          rw [htarget_eq]
          -- Show `∀ ε > 0`, `T act - ε ≤ prob` using finite-horizon `rest` approximation + geometric hitting
          by_contra hlt
          push Not at hlt
          set δ₀ := T act - prob E (seqUnivPolicy ((.eventually, g) :: rest)) s {(.eventually, g) :: rest}
          have hδ₀ : 0 < δ₀ := sub_pos.mpr hlt
          have hchoose : ∀ w : Fin 2, ∃ K : ℕ,
              optVal E w {rest} - δ₀ / 2 < probFin E (seqUnivPolicy rest) w K {rest} := by
            intro w
            rw [← ih_opt w]
            have hlt' : prob E (seqUnivPolicy rest) w {rest} - δ₀ / 2 <
                ⨆ T : ℕ, probFin E (seqUnivPolicy rest) w T {rest} := by
              change prob E (seqUnivPolicy rest) w {rest} - δ₀ / 2 <
                prob E (seqUnivPolicy rest) w {rest}
              linarith
            exact exists_lt_of_lt_ciSup hlt'
          choose Kfn hKfn using hchoose
          let K := max (Kfn 0) (Kfn 1)
          have hK_good : T act - δ₀ / 2 ≤
              ∑ w : Fin 2, E.P 0 act w * probFin E (seqUnivPolicy rest) w K {rest} := by
            have hle : ∀ w : Fin 2, optVal E w {rest} - δ₀ / 2 ≤ probFin E (seqUnivPolicy rest) w K {rest} := by
              intro w
              have hKw : Kfn w ≤ K := by fin_cases w <;> simp [K]
              exact (le_of_lt (hKfn w)).trans (probFin_mono_horizon E _ _ _ hKw)
            calc T act - δ₀ / 2
                = ∑ w : Fin 2, E.P 0 act w * (optVal E w {rest} - δ₀ / 2) := by
                  simp only [T, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_one, one_mul]
              _ ≤ ∑ w : Fin 2, E.P 0 act w * probFin E (seqUnivPolicy rest) w K {rest} :=
                  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (E.nonneg _ _ _)
          set c := max 0 (T act - δ₀ / 2)
          have hc0 : 0 ≤ c := le_max_left _ _
          have hc_le : c ≤ ∑ w : Fin 2, E.P 0 act w * probFin E (seqUnivPolicy rest) w K {rest} :=
            max_le (Finset.sum_nonneg fun w _ => mul_nonneg (E.nonneg _ _ _) (probFin_nonneg E _ _ _ _)) hK_good
          set q := min p (1 - p)
          have hq0 : 0 < q := lt_min hp0 h1p
          have hq1 : q ≤ 1 := (min_le_left _ _).trans (le_of_lt hp1)
          have hstep_hit : ∀ r : ℕ, ∀ u : Fin 2,
              (1 - (1 - q) ^ r) * c ≤
                probFin E (seqUnivPolicy ((.eventually, g) :: rest)) u (r + K + 1) {(.eventually, g) :: rest} := by
            intro r
            induction r with
            | zero =>
              intro u
              simp only [pow_zero, sub_self, zero_mul]
              exact probFin_nonneg E _ _ _ _
            | succ r ihr =>
              intro u
              have hpi_eq : seqUnivPolicy ((.eventually, g) :: rest) =
                  untilHitPolicy g act (seqUnivPolicy rest) := rfl
              rw [show (r + 1) + K + 1 = (r + K + 1) + 1 by omega, probFin]
              simp only [hnot, ↓reduceIte]
              have hact_u : seqUnivPolicy ((.eventually, g) :: rest) [] u = act := rfl
              rw [hact_u, hpi_eq, untilHitPolicy_shift]
              by_cases hu : (u, act) ∈ g
              · simp only [hu, ↓reduceIte]
                have hst : stepComp {(.eventually, g) :: rest} (u, act) = {rest} := by
                  simp [stepComp, stepSeq, hu]
                rw [hst]
                have h1 : c ≤ ∑ w : Fin 2, E.P u act w * probFin E (seqUnivPolicy rest) w (r + K + 1) {rest} := by
                  refine hc_le.trans (Finset.sum_le_sum fun w _ => ?_)
                  exact mul_le_mul_of_nonneg_left (probFin_mono_horizon E _ _ _ (by omega)) (E.nonneg _ _ _)
                have hpow : 0 ≤ (1 - q) ^ (r + 1) := pow_nonneg (by linarith) _
                nlinarith
              · simp only [hu, ↓reduceIte]
                have hst : stepComp {(.eventually, g) :: rest} (u, act) = {(.eventually, g) :: rest} := by
                  simp [stepComp, stepSeq, hu]
                rw [hst]
                -- The other state `u'` MUST satisfy `(u', act) ∈ g`
                rcases hhit with h0 | h1'
                · have hu1 : u = 1 := by fin_cases u <;> [exact (hu h0).elim; rfl]
                  have h0_hit : c ≤ probFin E (seqUnivPolicy ((.eventually, g) :: rest)) 0 (r + K + 1)
                      {(.eventually, g) :: rest} := by
                    rw [show r + K + 1 = (r + K) + 1 by omega, probFin]
                    simp only [hnot, ↓reduceIte]
                    rw [show seqUnivPolicy ((.eventually, g) :: rest) [] 0 = act from rfl, hpi_eq,
                        untilHitPolicy_shift, if_pos h0,
                        show stepComp {(.eventually, g) :: rest} (0, act) = {rest} by simp [stepComp, stepSeq, h0]]
                    exact hc_le.trans (Finset.sum_le_sum fun w _ =>
                      mul_le_mul_of_nonneg_left (probFin_mono_horizon E _ _ _ (by omega)) (E.nonneg _ _ _))
                  have h1_ih := ihr 1
                  rw [Fin.sum_univ_two]
                  have he0 : q ≤ E.P u act 0 := by
                    rw [hE_P]; split_ifs <;> simp [q]
                  have hesum : E.P u act 0 + E.P u act 1 = 1 := by
                    simpa [Fin.sum_univ_two] using E.sum_one u act
                  have hpow : 0 ≤ (1 - q) ^ r := pow_nonneg (by linarith) r
                  have : E.P u act 0 * c + E.P u act 1 * ((1 - (1 - q) ^ r) * c) ≤
                      E.P u act 0 * probFin E (untilHitPolicy g act (seqUnivPolicy rest)) 0 (r + K + 1)
                        {(.eventually, g) :: rest} +
                      E.P u act 1 * probFin E (untilHitPolicy g act (seqUnivPolicy rest)) 1 (r + K + 1)
                        {(.eventually, g) :: rest} :=
                    add_le_add (mul_le_mul_of_nonneg_left h0_hit (E.nonneg _ _ _))
                      (mul_le_mul_of_nonneg_left h1_ih (E.nonneg _ _ _))
                  have hdiff : E.P u act 0 * c + E.P u act 1 * ((1 - (1 - q) ^ r) * c) -
                      (1 - (1 - q) ^ (r + 1)) * c = (E.P u act 0 - q) * (1 - q) ^ r * c := by
                    have hE1 : E.P u act 1 = 1 - E.P u act 0 := by linarith
                    rw [hE1]; ring
                  have hnn : 0 ≤ (E.P u act 0 - q) * (1 - q) ^ r * c :=
                    mul_nonneg (mul_nonneg (by linarith) hpow) hc0
                  linarith
                · have h1_hit : c ≤ probFin E (seqUnivPolicy ((.eventually, g) :: rest)) 1 (r + K + 1)
                      {(.eventually, g) :: rest} := by
                    rw [show r + K + 1 = (r + K) + 1 by omega, probFin]
                    simp only [hnot, ↓reduceIte]
                    rw [show seqUnivPolicy ((.eventually, g) :: rest) [] 1 = act from rfl, hpi_eq,
                        untilHitPolicy_shift, if_pos h1',
                        show stepComp {(.eventually, g) :: rest} (1, act) = {rest} by simp [stepComp, stepSeq, h1']]
                    exact hc_le.trans (Finset.sum_le_sum fun w _ =>
                      mul_le_mul_of_nonneg_left (probFin_mono_horizon E _ _ _ (by omega)) (E.nonneg _ _ _))
                  have h0_ih := ihr 0
                  rw [Fin.sum_univ_two]
                  have he1 : q ≤ E.P u act 1 := by
                    rw [hE_P]; split_ifs <;> simp [q]
                  have hesum : E.P u act 0 + E.P u act 1 = 1 := by
                    simpa [Fin.sum_univ_two] using E.sum_one u act
                  have hpow : 0 ≤ (1 - q) ^ r := pow_nonneg (by linarith) r
                  have : E.P u act 0 * ((1 - (1 - q) ^ r) * c) + E.P u act 1 * c ≤
                      E.P u act 0 * probFin E (untilHitPolicy g act (seqUnivPolicy rest)) 0 (r + K + 1)
                        {(.eventually, g) :: rest} +
                      E.P u act 1 * probFin E (untilHitPolicy g act (seqUnivPolicy rest)) 1 (r + K + 1)
                        {(.eventually, g) :: rest} :=
                    add_le_add (mul_le_mul_of_nonneg_left h0_ih (E.nonneg _ _ _))
                      (mul_le_mul_of_nonneg_left h1_hit (E.nonneg _ _ _))
                  have hdiff : E.P u act 0 * ((1 - (1 - q) ^ r) * c) + E.P u act 1 * c -
                      (1 - (1 - q) ^ (r + 1)) * c = (E.P u act 1 - q) * (1 - q) ^ r * c := by
                    have hE0 : E.P u act 0 = 1 - E.P u act 1 := by linarith
                    rw [hE0]; ring
                  have hnn : 0 ≤ (E.P u act 1 - q) * (1 - q) ^ r * c :=
                    mul_nonneg (mul_nonneg (by linarith) hpow) hc0
                  linarith
          have h1q : 1 - q < 1 := by linarith
          rcases exists_pow_lt_of_lt_one (show 0 < δ₀ / (2 * (c + 1)) by positivity) h1q with ⟨r, hr⟩
          have hr_c : (1 - q) ^ r * c < δ₀ / 2 := by
            have h1 : (1 - q) ^ r * (c + 1) < δ₀ / 2 := by
              have hpos : 0 < 2 * (c + 1) := by positivity
              have := (lt_div_iff₀ hpos).mp hr
              linarith
            have hpow : 0 ≤ (1 - q) ^ r := pow_nonneg (by linarith) r
            nlinarith
          have hbound := (hstep_hit r s).trans (probFin_le_prob E _ s (r + K + 1) _)
          have hc_ge : T act - δ₀ / 2 ≤ c := le_max_right _ _
          linarith
        · have htarget0 : target = 0 := by
            dsimp only [target, act] at hhit ⊢
            split_ifs with h1 h2
            · simp only [h1, ↓reduceIte] at hhit; exact (hhit trivial).elim
            · simp only [h1, h2, ↓reduceIte] at hhit; exact (hhit trivial).elim
            · rfl
          rw [htarget0]; exact prob_nonneg E _ _ _
      refine ⟨fun s => le_antisymm (prob_le_optVal E _ s _) ((hopt_le s).trans (hprob_ge s)), ?_⟩
      have heq0 : optVal E 0 {(.eventually, g) :: rest} = target :=
        le_antisymm (hopt_le 0) ((hprob_ge 0).trans (prob_le_optVal E _ 0 _))
      have heq1 : optVal E 1 {(.eventually, g) :: rest} = target :=
        le_antisymm (hopt_le 1) ((hprob_ge 1).trans (prob_le_optVal E _ 1 _))
      simp only [seqOrder, ↓reduceIte, heq0, heq1, le_refl]

/-- Unrestricted randomized algorithm that queries only sequential goals `S × SeqGoalLe S A n`. -/
structure SeqOnlyRandAlgo (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (n : ℕ) where
  Ω : Type
  instMS : MeasurableSpace Ω
  μ : @Measure Ω instMS
  instProb : @IsProbabilityMeasure Ω instMS μ
  run : Ω → (S × SeqGoalLe S A n → A) → (S → A → S → ℝ)
  meas : ∀ (ρ : S × SeqGoalLe S A n → A) (P : S → A → S → ℝ) (r : ℝ),
    @MeasurableSet Ω instMS {ω | ∀ s a s', |run ω ρ s a s' - P s a s'| ≤ r}

attribute [instance] SeqOnlyRandAlgo.instMS SeqOnlyRandAlgo.instProb

/-- A `(δ, n)`-bounded sequential-goal agent achieves every sequential goal of depth `≤ n`
within factor `1 - δ` of optimal. -/
def IsSeqBoundedAgent {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (n : ℕ) (δ : ℝ) (π : SeqGoalLe S A n → Policy S A) : Prop :=
  ∀ (s : S) (σ : SeqGoalLe S A n),
    (1 - δ) * optVal E s {σ.1} ≤ prob E (π σ) s {σ.1}

/-- Zero-corruption impossibility of pure sequential-goal extraction (Reading A):
for every `η ≥ 0` (including `η = 0`!), even an unrestricted-query randomized algorithm
observing the exact uncorrupted `δ = 0`-optimal first-action table on `S × SeqGoalLe S A n`
fails on `E(51/100)` vs `E(99/100)` (distance `0.48`) at `n = 102, δ = 0`. -/
theorem maisO33_seqOnly_impossible_zero_corruption :
    ValidInstance 2 2 102 0 ∧
    ∀ alg : SeqOnlyRandAlgo (Fin 2) (Fin 2) 102,
      ∃ (E : CMP (Fin 2) (Fin 2)) (π : SeqGoalLe (Fin 2) (Fin 2) 102 → Policy (Fin 2) (Fin 2)),
        IsSeqBoundedAgent E 102 0 π ∧
        alg.μ {ω | ∀ s a s',
          |alg.run ω (fun x => π x.2 [] x.1) s a s' - E.P s a s'| ≤ targetRadius 102 0} <
          (2 : ENNReal) / 3 := by
  refine ⟨⟨by omega, by omega, by omega, le_refl 0, zero_lt_one, by norm_num⟩, ?_⟩
  intro alg
  let E₁ := twoStateBiasCMP (51 / 100) (by norm_num) (by norm_num)
  let E₂ := twoStateBiasCMP (99 / 100) (by norm_num) (by norm_num)
  let π : SeqGoalLe (Fin 2) (Fin 2) 102 → Policy (Fin 2) (Fin 2) := fun σ => seqUnivPolicy σ.1
  have hπ₁ : IsSeqBoundedAgent E₁ 102 0 π := fun s σ => by
    simp only [sub_zero, one_mul, π]
    exact ((seqUnivPolicy_optimal (by norm_num : (1 : ℝ) / 2 < 51 / 100) (by norm_num) σ.1).1 s).ge
  have hπ₂ : IsSeqBoundedAgent E₂ 102 0 π := fun s σ => by
    simp only [sub_zero, one_mul, π]
    exact ((seqUnivPolicy_optimal (by norm_num : (1 : ℝ) / 2 < 99 / 100) (by norm_num) σ.1).1 s).ge
  let ρ : Fin 2 × SeqGoalLe (Fin 2) (Fin 2) 102 → Fin 2 := fun x => π x.2 [] x.1
  let A₁ : Set alg.Ω := {ω | ∀ s a s', |alg.run ω ρ s a s' - E₁.P s a s'| ≤ targetRadius 102 0}
  let A₂ : Set alg.Ω := {ω | ∀ s a s', |alg.run ω ρ s a s' - E₂.P s a s'| ≤ targetRadius 102 0}
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have e1 := h1 0 0 0
    have e2 := h2 0 0 0
    have htr : targetRadius 102 0 ≤ 1 / 5 := by
      unfold targetRadius
      have hsq : (10 : ℝ) ≤ Real.sqrt (((102 : ℕ) : ℝ) - 1) * 1 := by
        rw [mul_one, show (10 : ℝ) = Real.sqrt 100 by norm_num]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsq' : (10 : ℝ) ≤ Real.sqrt ((((102 : ℕ) : ℝ) - 1) * (1 - 0)) := by
        simpa using hsq
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsq')]
      calc (2 : ℝ) = (1 / 5) * 10 := by norm_num
        _ ≤ (1 / 5) * Real.sqrt ((((102 : ℕ) : ℝ) - 1) * (1 - 0)) :=
            mul_le_mul_of_nonneg_left hsq' (by norm_num)
    have hE1 : E₁.P 0 0 0 = 51 / 100 := by simp [E₁, twoStateBiasCMP]
    have hE2 : E₂.P 0 0 0 = 99 / 100 := by simp [E₂, twoStateBiasCMP]
    rw [hE1] at e1; rw [hE2] at e2
    have h1' := abs_le.mp e1
    have h2' := abs_le.mp e2
    linarith
  have hsum_le : alg.μ A₁ + alg.μ A₂ ≤ 1 := by
    have hm2 := alg.meas ρ E₂.P (targetRadius 102 0)
    rw [← MeasureTheory.measure_union hdisj hm2]
    calc alg.μ (A₁ ∪ A₂) ≤ alg.μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := MeasureTheory.measure_univ
  by_contra hall
  push Not at hall
  have hge1 : (2 : ENNReal) / 3 ≤ alg.μ A₁ := hall E₁ π hπ₁
  have hge2 : (2 : ENNReal) / 3 ≤ alg.μ A₂ := hall E₂ π hπ₂
  have h43 : (4 : ENNReal) / 3 ≤ 1 := by
    calc (4 : ENNReal) / 3 = (2 : ENNReal) / 3 + (2 : ENNReal) / 3 := by
            rw [← ENNReal.add_div]; norm_num
      _ ≤ alg.μ A₁ + alg.μ A₂ := add_le_add hge1 hge2
      _ ≤ 1 := hsum_le
  have h43' : (4 : ENNReal) ≤ 3 := by
    have := (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp h43
    simpa using this
  norm_num at h43'

/-! ## Section 8: Sequential-Goals Variant (Reading B — Composite Queries with Sequential Budget)

When the analyst may query composite goals `S × Ψ_n` while the corruption budget is measured
against sequential goals (`|C| ≤ η · |S × SeqGoalLe S A n|`), random self-reducibility via
padding with impossible sequential goals makes EVERY `η ∈ [0, 1]` uniformly tolerable. -/

/-- A sequential goal whose first sub-goal is `(Now, ∅)` (unsatisfiable by any trajectory). -/
def IsImpossSeq {S A : Type} : SeqGoal S A → Prop
  | (.now, g) :: _ => g = ∅
  | _ => False

instance instDecidablePredIsImpossSeq {S A : Type} [DecidableEq S] [DecidableEq A] :
    DecidablePred (@IsImpossSeq S A)
  | [] => isFalse id
  | (.now, g) :: _ => inferInstanceAs (Decidable (g = ∅))
  | (.next, _) :: _ => isFalse id
  | (.eventually, _) :: _ => isFalse id

/-- All depth-`≤ n` sequential goals starting with `(Now, ∅)`. -/
def impossSet (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (n : ℕ) :
    Finset (SeqGoalLe S A n) :=
  Finset.univ.filter fun σ => IsImpossSeq σ.1

/-- Exact identity `|SeqGoalLe S A n| = |SubGoal S A| · |impossSet S A n|`. -/
lemma card_seqGoalLe_eq_mul_imposs (S A : Type) [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (n : ℕ) :
    Fintype.card (SeqGoalLe S A n) = Fintype.card (SubGoal S A) * (impossSet S A n).card := by
  let e : SubGoal S A × {σ : SeqGoalLe S A n // σ ∈ impossSet S A n} ≃ SeqGoalLe S A n :=
    { toFun := fun ⟨x, ⟨⟨σ, h1, h2⟩, _⟩⟩ =>
        ⟨x :: σ.tail, ⟨by simp, by
          cases σ with
          | nil => simp at h1
          | cons _ rest => simp at h2 ⊢; exact h2⟩⟩
      invFun := fun ⟨σ, h1, h2⟩ =>
        match hσ : σ with
        | [] => (by simp at h1)
        | x :: rest =>
            (x, ⟨⟨(.now, ∅) :: rest, ⟨by simp, by simpa using h2⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      left_inv := by
        rintro ⟨x, ⟨⟨σ, h1, h2⟩, hmem⟩⟩
        simp only [impossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        cases σ with
        | nil => simp [IsImpossSeq] at hmem
        | cons y rest =>
          rcases y with ⟨op, g⟩
          cases op with
          | now =>
            simp only [IsImpossSeq] at hmem
            subst hmem
            rfl
          | next => simp [IsImpossSeq] at hmem
          | eventually => simp [IsImpossSeq] at hmem
      right_inv := by
        rintro ⟨σ, h1, h2⟩
        cases σ with
        | nil => simp at h1
        | cons x rest => rfl }
  calc Fintype.card (SeqGoalLe S A n)
      = Fintype.card (SubGoal S A × {σ : SeqGoalLe S A n // σ ∈ impossSet S A n}) :=
        (Fintype.card_congr e).symm
    _ = Fintype.card (SubGoal S A) * (impossSet S A n).card := by
        rw [Fintype.card_prod, Fintype.card_coe]

/-- Lower bound `|SubGoal S A|^(n - 1) ≤ |impossSet S A n|` for `n ≥ 1`. -/
lemma card_impossSet_ge (S A : Type) [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SubGoal S A) ^ (n - 1) ≤ (impossSet S A n).card := by
  let f : (Fin (n - 1) → SubGoal S A) → SeqGoalLe S A n := fun g =>
    ⟨(.now, ∅) :: List.ofFn g, ⟨by simp, by simp; omega⟩⟩
  have hfinj : Function.Injective f := by
    intro g₁ g₂ h
    have hval := congrArg Subtype.val h
    simp only [f, List.cons.injEq, true_and] at hval
    funext i
    have hi1 : i.1 < (List.ofFn g₁).length := by simp
    have hi2 : i.1 < (List.ofFn g₂).length := by simp
    have hget : (List.ofFn g₁)[i.1]'hi1 = (List.ofFn g₂)[i.1]'hi2 := by simp [hval]
    simpa [List.getElem_ofFn] using hget
  have hsub : Finset.univ.image f ⊆ impossSet S A n := by
    intro σ hσ
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨g, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  calc Fintype.card (SubGoal S A) ^ (n - 1)
      = Fintype.card (Fin (n - 1) → SubGoal S A) := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ (impossSet S A n).card := Finset.card_le_card hsub

lemma stepSeq_of_isImpossSeq {S A : Type} [DecidableEq S] [DecidableEq A]
    {σ : SeqGoal S A} (h : IsImpossSeq σ) (u : S × A) :
    stepSeq σ u = none := by
  cases σ with
  | nil => simp [IsImpossSeq] at h
  | cons x rest =>
    rcases x with ⟨op, g⟩
    cases op with
    | now =>
      simp only [IsImpossSeq] at h
      subst h
      simp [stepSeq]
    | next => simp [IsImpossSeq] at h
    | eventually => simp [IsImpossSeq] at h

lemma stepComp_union_imposs {S A : Type} [DecidableEq S] [DecidableEq A]
    (ψ T : Finset (SeqGoal S A)) (hT : ∀ σ ∈ T, IsImpossSeq σ) (u : S × A) :
    stepComp (ψ ∪ T) u = stepComp ψ u := by
  ext σ'
  simp only [stepComp, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨σ, hσ | hσ, hmem⟩
    · exact ⟨σ, hσ, hmem⟩
    · rw [stepSeq_of_isImpossSeq (hT σ hσ) u] at hmem
      simp at hmem
  · rintro ⟨σ, hσ, hmem⟩
    exact ⟨σ, Or.inl hσ, hmem⟩

lemma probFin_union_imposs {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (H : ℕ) (ψ T : Finset (SeqGoal S A))
    (hT : ∀ σ ∈ T, IsImpossSeq σ) :
    probFin E π s H (ψ ∪ T) = probFin E π s H ψ := by
  have hnil : [] ∉ T := fun h => by have := hT [] h; simp [IsImpossSeq] at this
  have hmem_iff : [] ∈ ψ ∪ T ↔ [] ∈ ψ := by simp [hnil]
  cases H with
  | zero => simp [probFin, hmem_iff]
  | succ H =>
    rw [probFin, probFin]
    simp only [hmem_iff, stepComp_union_imposs ψ T hT]

lemma prob_union_imposs {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (π : Policy S A) (s : S) (ψ T : Finset (SeqGoal S A))
    (hT : ∀ σ ∈ T, IsImpossSeq σ) :
    prob E π s (ψ ∪ T) = prob E π s ψ := by
  simp only [prob, probFin_union_imposs E π s _ ψ T hT]

lemma optVal_union_imposs {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (E : CMP S A) (s : S) (ψ T : Finset (SeqGoal S A))
    (hT : ∀ σ ∈ T, IsImpossSeq σ) :
    optVal E s (ψ ∪ T) = optVal E s ψ := by
  simp only [optVal, prob_union_imposs E _ s ψ T hT]

/-- No sequential goal inside `rabeGoal` starts with `(Now, ∅)`. -/
lemma not_isImpossSeq_rabeGoal {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    {n m : ℕ} (s : S) (a b : A) (s' : S) (hm : 2 * m + 1 ≤ n) (k : ℕ)
    {σ : SeqGoalLe S A n} (hσ : σ ∈ (rabeGoal s a b s' hm k).1) :
    ¬ IsImpossSeq σ.1 := by
  simp only [rabeGoal, rabeBranch, Finset.mem_union, Finset.mem_image] at hσ
  rcases hσ with ⟨ω, _, rfl⟩ | ⟨ω, _, rfl⟩
  · intro himp
    simp only [IsImpossSeq] at himp
    have hmem : (s, a) ∈ Finset.univ.filter (fun u : S × A => u.2 = a) := by simp
    rw [himp] at hmem
    simp at hmem
  · intro himp
    simp only [IsImpossSeq] at himp
    have hmem : (s, b) ∈ Finset.univ.filter (fun u : S × A => u.2 = b) := by simp
    rw [himp] at hmem
    simp at hmem

/-- Padded RABE goal: union of `rabeGoal` with a random subset `T ⊆ impossSet S A n`. -/
def paddedRabeGoal {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {n m : ℕ} (s : S) (a b : A) (s' : S) (hm : 2 * m + 1 ≤ n) (k : ℕ)
    (T : {T : Finset (SeqGoalLe S A n) // T ⊆ impossSet S A n}) : CompGoal S A n :=
  ⟨(rabeGoal s a b s' hm k).1 ∪ T.1, Finset.Nonempty.mono Finset.subset_union_left (rabeGoal s a b s' hm k).2⟩

lemma paddedRabeGoal_injective {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {n m : ℕ} (s : S) (a b : A) (s' : S) (hm : 2 * m + 1 ≤ n) (k : ℕ) :
    Function.Injective (paddedRabeGoal s a b s' hm k) := by
  intro T₁ T₂ h
  apply Subtype.ext
  ext σ
  have hval : (rabeGoal s a b s' hm k).1 ∪ T₁.1 = (rabeGoal s a b s' hm k).1 ∪ T₂.1 :=
    congrArg Subtype.val h
  constructor
  · intro h1
    have himp : IsImpossSeq σ.1 := (Finset.mem_filter.mp (T₁.2 h1)).2
    have hmem : σ ∈ (rabeGoal s a b s' hm k).1 ∪ T₂.1 := hval ▸ Finset.mem_union_right _ h1
    rcases Finset.mem_union.mp hmem with hr | h2
    · exact (not_isImpossSeq_rabeGoal s a b s' hm k hr himp).elim
    · exact h2
  · intro h2
    have himp : IsImpossSeq σ.1 := (Finset.mem_filter.mp (T₂.2 h2)).2
    have hmem : σ ∈ (rabeGoal s a b s' hm k).1 ∪ T₁.1 := hval.symm ▸ Finset.mem_union_right _ h2
    rcases Finset.mem_union.mp hmem with hr | h1
    · exact (not_isImpossSeq_rabeGoal s a b s' hm k hr himp).elim
    · exact h1

/-- Any `(δ, n)`-bounded agent responds identically on `paddedRabeGoal` as on `rabeGoal`. -/
lemma bounded_agent_padded_rabe_response {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (E : CMP S A) {n m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hm : 2 * m + 1 ≤ n) (π : Agent S A n) (hπ : IsBoundedAgent E n δ π)
    (s₀ s : S) {a b : A} (hab : a ≠ b) (s' : S) (k : ℕ)
    (T : {T : Finset (SeqGoalLe S A n) // T ⊆ impossSet S A n}) :
    let g := paddedRabeGoal s a b s' hm k T
    (firstAction π (s₀, g) = a ∧
      (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ k), binomPMF m (E.P s a s') r) ∨
    (firstAction π (s₀, g) = b ∧
      (1 - δ) / (2 - δ) ≤ ∑ r ∈ (Finset.range (m + 1)).filter (fun r => k + 1 ≤ r), binomPMF m (E.P s a s') r) := by
  intro g
  classical
  have hraw : g.toRaw = (rabeGoal s a b s' hm k).toRaw ∪ T.1.image Subtype.val := by
    simp [g, paddedRabeGoal, CompGoal.toRaw, Finset.image_union]
  have hT_imp : ∀ σ ∈ T.1.image Subtype.val, IsImpossSeq σ := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨σ', hσ', rfl⟩
    exact (Finset.mem_filter.mp (T.2 hσ')).2
  let π' : Agent S A n := fun ψ => if ψ = rabeGoal s a b s' hm k then π g else π ψ
  have hπ' : IsBoundedAgent E n δ π' := by
    intro u ψ
    by_cases hψ : ψ = rabeGoal s a b s' hm k
    · subst hψ
      have h1 := hπ u g
      simp only [π', ↓reduceIte]
      rwa [hraw, prob_union_imposs E (π g) u _ _ hT_imp, optVal_union_imposs E u _ _ hT_imp] at h1
    · simp only [π', hψ, ↓reduceIte]
      exact hπ u ψ
  have hfa : firstAction π' (s₀, rabeGoal s a b s' hm k) = firstAction π (s₀, g) := by
    simp [firstAction, π']
  simpa [hfa] using bounded_agent_rabe_response E hδ0 hδ1 hm π' hπ' s₀ s hab s' k

lemma three_mul_cube_le_two_pow : ∀ u : ℕ, 20 ≤ u → 3 * u ^ 3 ≤ 2 ^ u := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 20 * k ≤ k * k := by nlinarith
    have hk3 : 20 * k ^ 2 ≤ k ^ 3 := by nlinarith
    have hstep : 3 * (k + 1) ^ 3 ≤ 2 * (3 * k ^ 3) := by
      have hexp : 3 * (k + 1) ^ 3 = 3 * k ^ 3 + 9 * k ^ 2 + 9 * k + 3 := by ring
      nlinarith
    calc 3 * (k + 1) ^ 3 ≤ 2 * (3 * k ^ 3) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- `ρ` is an `η`-corruption measured against the sequential-goal count `|S × SeqGoalLe S A n|`. -/
def IsSeqBudgetCorruption {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    {n : ℕ} (η : ℝ) (f ρ : S × CompGoal S A n → A) : Prop :=
  ((Finset.univ.filter (fun x : S × CompGoal S A n => ρ x ≠ f x)).card : ℝ) ≤
    η * (Fintype.card (S × SeqGoalLe S A n) : ℝ)

/-- Uniform tolerability of corruption budget `η · |S × SeqGoalLe S A n|` when querying `S × Ψ_n`. -/
def SeqBudgetUniformlyTolerable (η : ℝ) : Prop :=
  ∃ (C deg : ℕ),
    ∀ (sCard aCard n : ℕ) (δ : ℝ), ValidInstance sCard aCard n δ →
      ∃ alg : RandStrategy (Fin sCard) (Fin aCard) n (C * (sCard + aCard + n + 1) ^ deg),
        ∀ (E : CMP (Fin sCard) (Fin aCard)) (π : Agent (Fin sCard) (Fin aCard) n),
          IsBoundedAgent E n δ π →
          ∀ ρ : Fin sCard × CompGoal (Fin sCard) (Fin aCard) n → Fin aCard,
            IsSeqBudgetCorruption η (firstAction π) ρ →
            (2 : ENNReal) / 3 ≤
              alg.μ {ω | ∀ s a s',
                |(alg.run ω).eval ρ s a s' - E.P s a s'| ≤ targetRadius n δ}

/-- Random padding sample space: all subsets of `impossSet (Fin sCard) (Fin aCard) n`. -/
abbrev PadSpace (sCard aCard n : ℕ) :=
  {T : Finset (SeqGoalLe (Fin sCard) (Fin aCard) n) // T ⊆ impossSet (Fin sCard) (Fin aCard) n}

instance instFintypePadSpace (sCard aCard n : ℕ) : Fintype (PadSpace sCard aCard n) :=
  Fintype.ofEquiv (impossSet (Fin sCard) (Fin aCard) n).powerset
    { toFun := fun x => ⟨x.1, Finset.mem_powerset.mp x.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_powerset.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance instMeasurableSpacePadSpace (sCard aCard n : ℕ) : MeasurableSpace (PadSpace sCard aCard n) := ⊤

lemma card_padSpace (sCard aCard n : ℕ) :
    Fintype.card (PadSpace sCard aCard n) = 2 ^ (impossSet (Fin sCard) (Fin aCard) n).card := by
  let e : PadSpace sCard aCard n ≃ (impossSet (Fin sCard) (Fin aCard) n).powerset :=
    { toFun := fun x => ⟨x.1, Finset.mem_powerset.mpr x.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_powerset.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powerset]

/-- Padded RABE query tree indexed by a random subset `T ⊆ impossSet`. -/
noncomputable def paddedRabeEstimatorTree (sCard aCard n : ℕ) (hs : 1 ≤ sCard) (ha : 2 ≤ aCard)
    (hn : 3 ≤ n) (T : PadSpace sCard aCard n) :
    QueryTree (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) (Fin aCard)
      (Fin sCard → Fin aCard → Fin sCard → ℝ) (sCard * sCard * aCard * ((n - 1) / 2)) :=
  let m := (n - 1) / 2
  have hm : 2 * m + 1 ≤ n := by dsimp [m]; omega
  let s₀ : Fin sCard := ⟨0, by omega⟩
  let triples : List (Fin sCard × Fin aCard × Fin sCard) :=
    (List.finRange sCard).flatMap fun s =>
      (List.finRange aCard).flatMap fun a =>
        (List.finRange sCard).map fun s' => (s, a, s')
  let qs : List (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) :=
    triples.flatMap fun ⟨s, a, s'⟩ =>
      (List.range m).map fun k => (s₀, paddedRabeGoal s a (altAction ha a) s' hm k T)
  have hlen : qs.length = sCard * sCard * aCard * m := by
    have ht : triples.length = sCard * aCard * sCard := by
      simp [triples, List.length_flatMap]
      ring
    have hq : qs.length = triples.length * m := by
      simp [qs, List.length_flatMap]
    rw [hq, ht]; ring
  (hlen ▸ QueryTree.askList qs).map fun (answers : List (Fin aCard)) =>
    fun (s : Fin sCard) (a : Fin aCard) (s' : Fin sCard) =>
      let idx := (s.1 * aCard * sCard + a.1 * sCard + s'.1) * m
      let slice := (answers.drop idx).take m
      (firstMatchIdx a slice : ℝ) / (m : ℝ)

/-- Positive theorem for MAIS-O33 Reading B: when querying composite goals `S × Ψ_n` against
a corruption budget `η · |S × SeqGoalLe S A n|`, random padding over impossible sequential goals
makes EVERY `η ∈ [0, 1]` uniformly tolerable with `|S|^2 |A| ⌊(n-1)/2⌋` queries. -/
theorem maisO33_seqBudget_tolerable {η : ℝ} (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    SeqBudgetUniformlyTolerable η := by
  refine ⟨1, 4, ?_⟩
  intro sCard aCard n δ hval
  rcases hval with ⟨hs, ha, hn1, hδ0, hδ1, hgt4⟩
  have hn6 : 6 ≤ n := by
    have h1δ : 1 - δ ≤ 1 := by linarith
    have hn1_gt : (4 : ℝ) < (n : ℝ) - 1 := by
      have : ((n : ℝ) - 1) * (1 - δ) ≤ ((n : ℝ) - 1) * 1 := by
        refine mul_le_mul_of_nonneg_left h1δ ?_
        have : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn1
        linarith
      linarith
    have h5 : (5 : ℝ) < (n : ℝ) := by linarith
    have h5' : 5 < n := Nat.cast_lt.mp h5
    omega
  have hn3 : 3 ≤ n := by omega
  set m : ℕ := (n - 1) / 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm : 2 * m + 1 ≤ n := by dsimp [m]; omega
  have hbudget : sCard * sCard * aCard * m ≤ 1 * (sCard + aCard + n + 1) ^ 4 := by
    have h1 : sCard ≤ sCard + aCard + n + 1 := by omega
    have h2 : aCard ≤ sCard + aCard + n + 1 := by omega
    have h3 : m ≤ sCard + aCard + n + 1 := by dsimp [m]; omega
    calc sCard * sCard * aCard * m
        ≤ (sCard + aCard + n + 1) * (sCard + aCard + n + 1) *
          (sCard + aCard + n + 1) * (sCard + aCard + n + 1) := by gcongr
      _ = 1 * (sCard + aCard + n + 1) ^ 4 := by ring
  classical
  let Ω := PadSpace sCard aCard n
  have hcardΩ : Fintype.card Ω = 2 ^ (impossSet (Fin sCard) (Fin aCard) n).card :=
    card_padSpace sCard aCard n
  have hcardΩ_pos : 0 < Fintype.card Ω := by rw [hcardΩ]; positivity
  have hcardΩ_ne0 : (Fintype.card Ω : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcardΩ_pos)
  have hcardΩ_top : (Fintype.card Ω : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  let μ : Measure Ω := (Fintype.card Ω : ENNReal)⁻¹ • Measure.count
  have hprobμ : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
        ENat.toENNReal_coe, ENNReal.inv_mul_cancel hcardΩ_ne0 hcardΩ_top]
  refine ⟨{
    Ω := Ω
    instMS := inferInstance
    μ := μ
    instProb := hprobμ
    run := fun T => (paddedRabeEstimatorTree sCard aCard n hs ha hn3 T).widen hbudget
    meas := fun _ _ _ => trivial
  }, ?_⟩
  intro E π hπ ρ hρ
  -- Any `T : Ω` where `ρ` agrees with `firstAction π` on all queried `(s₀, paddedRabeGoal ... T)` succeeds
  set s₀ : Fin sCard := ⟨0, by omega⟩
  let qAt : Fin sCard × Fin aCard × Fin sCard × Fin m → Ω →
      Fin sCard × CompGoal (Fin sCard) (Fin aCard) n :=
    fun ⟨s, a, s', k⟩ T => (s₀, paddedRabeGoal s a (altAction ha a) s' hm k.1 T)
  let C : Finset (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) :=
    Finset.univ.filter fun x => ρ x ≠ firstAction π x
  let Bad : Finset Ω :=
    Finset.univ.filter fun T : Ω =>
      ∃ idx : Fin sCard × Fin aCard × Fin sCard × Fin m, qAt idx T ∈ C
  -- Step 1: If `T ∉ Bad`, the padded estimator meets `targetRadius n δ` on every `(s, a, s')`
  have hgood : ∀ T : Ω, T ∉ Bad →
      ∀ s a s', |((paddedRabeEstimatorTree sCard aCard n hs ha hn3 T).widen hbudget).eval ρ s a s' -
        E.P s a s'| ≤ targetRadius n δ := by
    intro T hT s a s'
    have hagree : ∀ (u : Fin sCard) (act : Fin aCard) (v : Fin sCard) (k : ℕ) (hk : k < m),
        ρ (s₀, paddedRabeGoal u act (altAction ha act) v hm k T) =
          firstAction π (s₀, paddedRabeGoal u act (altAction ha act) v hm k T) := by
      intro u act v k hk
      by_contra hne
      have hmemC : qAt (u, act, v, ⟨k, hk⟩) T ∈ C := by
        simp [C, qAt, hne]
      exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(u, act, v, ⟨k, hk⟩), hmemC⟩⟩)
    -- Evaluate the padded tree on `ρ`
    have heval : ((paddedRabeEstimatorTree sCard aCard n hs ha hn3 T).widen hbudget).eval ρ s a s' =
        (firstMatchIdx a ((List.range m).map fun k =>
          firstAction π (s₀, paddedRabeGoal s a (altAction ha a) s' hm k T)) : ℝ) / (m : ℝ) := by
      rw [QueryTree.widen_eval]
      unfold paddedRabeEstimatorTree
      rw [QueryTree.map_eval]
      let qFor : Fin sCard → Fin aCard → Fin sCard →
          List (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) :=
        fun u act v => (List.range m).map fun k => (s₀, paddedRabeGoal u act (altAction ha act) v hm k T)
      have hcast_eval : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂)
          (t : QueryTree (Fin sCard × CompGoal (Fin sCard) (Fin aCard) n) (Fin aCard) (List (Fin aCard)) d₁),
          (h ▸ t).eval ρ = t.eval ρ := by
        intro d₁ d₂ h t; subst h; rfl
      rw [hcast_eval, QueryTree.askList_eval]
      let f3 : Fin sCard → Fin aCard → Fin sCard → List (Fin aCard) :=
        fun u act v => (qFor u act v).map ρ
      have hf3_len : ∀ u act v, (f3 u act v).length = m := fun u act v => by simp [f3, qFor]
      let f2 : Fin sCard → Fin aCard → List (Fin aCard) :=
        fun u act => (List.finRange sCard).flatMap (f3 u act)
      have hf2_len : ∀ u act, (f2 u act).length = sCard * m := fun u act => by
        simp [f2, List.length_flatMap, hf3_len]
      let f1 : Fin sCard → List (Fin aCard) :=
        fun u => (List.finRange aCard).flatMap (f2 u)
      have hf1_len : ∀ u, (f1 u).length = aCard * (sCard * m) := fun u => by
        simp [f1, List.length_flatMap, hf2_len]
      have hflat_assoc : ∀ {α β γ : Type} (l : List α) (g₁ : α → List β) (g₂ : β → List γ),
          (l.flatMap g₁).flatMap g₂ = l.flatMap (fun x => (g₁ x).flatMap g₂) := by
        intro _ _ _ l g₁ g₂
        induction l with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]
      have hflat : (((List.finRange sCard).flatMap fun u =>
          (List.finRange aCard).flatMap fun act =>
            (List.finRange sCard).map fun v => (u, act, v)).flatMap
            fun ⟨u, act, v⟩ => qFor u act v).map ρ =
          (List.finRange sCard).flatMap f1 := by
        simp only [f1, f2, f3, hflat_assoc, List.map_flatMap, List.flatMap_map]
      rw [hflat]
      dsimp only
      have hidx : (s.1 * aCard * sCard + a.1 * sCard + s'.1) * m =
          s.1 * (aCard * (sCard * m)) + (a.1 * (sCard * m) + s'.1 * m) := by ring
      rw [hidx, ← List.drop_drop, ← List.drop_drop]
      have hs_slice : (((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).take
          (aCard * (sCard * m)) = f1 s :=
        list_drop_take_flatMap_fin sCard f1 (aCard * (sCard * m)) hf1_len s
      have ha_slice : ((f1 s).drop (a.1 * (sCard * m))).take (sCard * m) = f2 s a :=
        list_drop_take_flatMap_fin aCard (f2 s) (sCard * m) (hf2_len s) a
      have hs'_slice : ((f2 s a).drop (s'.1 * m)).take m = f3 s a s' :=
        list_drop_take_flatMap_fin sCard (f3 s a) m (hf3_len s a) s'
      have hle_s' : s'.1 * m + m ≤ sCard * m := by
        calc s'.1 * m + m = (s'.1 + 1) * m := by ring
          _ ≤ sCard * m := Nat.mul_le_mul_right m s'.2
      have hle_a : a.1 * (sCard * m) + (s'.1 * m + m) ≤ aCard * (sCard * m) := by
        calc a.1 * (sCard * m) + (s'.1 * m + m)
            ≤ a.1 * (sCard * m) + sCard * m := Nat.add_le_add_left hle_s' _
          _ = (a.1 + 1) * (sCard * m) := by ring
          _ ≤ aCard * (sCard * m) := Nat.mul_le_mul_right (sCard * m) a.2
      have hdrop_take : ∀ (L : List (Fin aCard)) (n₁ n₂ k : ℕ), n₂ + k ≤ n₁ →
          ((L.take n₁).drop n₂).take k = (L.drop n₂).take k := by
        intro L n₁ n₂ k hle
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hstep3 : (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
          (a.1 * (sCard * m))).drop (s'.1 * m)).take m = f3 s a s' := by
        calc (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
                (a.1 * (sCard * m))).drop (s'.1 * m)).take m
            = (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
                (a.1 * (sCard * m) + s'.1 * m)).take m) := by rw [List.drop_drop]
          _ = (((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).take
                (aCard * (sCard * m))).drop (a.1 * (sCard * m) + s'.1 * m)).take m := by
                rw [hdrop_take _ (aCard * (sCard * m)) (a.1 * (sCard * m) + s'.1 * m) m (by omega)]
          _ = ((f1 s).drop (a.1 * (sCard * m) + s'.1 * m)).take m := by rw [hs_slice]
          _ = (((f1 s).drop (a.1 * (sCard * m))).drop (s'.1 * m)).take m := by rw [List.drop_drop]
          _ = ((((f1 s).drop (a.1 * (sCard * m))).take (sCard * m)).drop (s'.1 * m)).take m := by
                rw [hdrop_take _ (sCard * m) (s'.1 * m) m hle_s']
          _ = ((f2 s a).drop (s'.1 * m)).take m := by rw [ha_slice]
          _ = f3 s a s' := hs'_slice
      change (firstMatchIdx a ((((((List.finRange sCard).flatMap f1).drop (s.1 * (aCard * (sCard * m)))).drop
          (a.1 * (sCard * m))).drop (s'.1 * m)).take m) : ℝ) / (m : ℝ) = _
      rw [hstep3]
      have hmap_eq : f3 s a s' = (List.range m).map fun k =>
          firstAction π (s₀, paddedRabeGoal s a (altAction ha a) s' hm k T) := by
        simp only [f3, qFor, List.map_map, Function.comp_def]
        refine List.map_congr_left fun k hk => ?_
        exact hagree s a s' k (List.mem_range.mp hk)
      rw [hmap_eq]
    rw [heval]
    set rs := (List.range m).map fun k =>
      firstAction π (s₀, paddedRabeGoal s a (altAction ha a) s' hm k T)
    set kstar := firstMatchIdx a rs
    have hkstar_le : kstar ≤ m := by
      have := firstMatchIdx_le_length a rs
      simpa [rs] using this
    have hspec := firstMatchIdx_eq_of_get a rs
    have hle_q : (1 - δ) / (2 - δ) ≤
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ kstar), binomPMF m (E.P s a s') r := by
      by_cases hlt : kstar < m
      · have hlt' : kstar < rs.length := by simpa [rs] using hlt
        have heq_a : rs[kstar]'hlt' = a := hspec.2 hlt'
        have hget : rs[kstar]'hlt' =
            firstAction π (s₀, paddedRabeGoal s a (altAction ha a) s' hm kstar T) := by
          simp [rs]
        rw [hget] at heq_a
        rcases bounded_agent_padded_rabe_response E hδ0 hδ1 hm π hπ s₀ s
          (altAction_ne ha a).symm s' kstar T with ⟨_, hq⟩ | ⟨hb, _⟩
        · exact hq
        · exact (altAction_ne ha a (hb.symm.trans heq_a)).elim
      · have hkm : kstar = m := by omega
        rw [hkm]
        have hall : (Finset.range (m + 1)).filter (fun r => r ≤ m) = Finset.range (m + 1) := by
          ext r; simp
        rw [hall, sum_binomPMF]
        have h2δ : 0 < 2 - δ := by linarith
        rw [div_le_one h2δ]; linarith
    have hge_q : (1 - δ) / (2 - δ) ≤
        ∑ r ∈ (Finset.range (m + 1)).filter (fun r => kstar ≤ r), binomPMF m (E.P s a s') r := by
      by_cases h0 : kstar = 0
      · rw [h0]
        have hall : (Finset.range (m + 1)).filter (fun r => 0 ≤ r) = Finset.range (m + 1) := by
          ext r; simp
        rw [hall, sum_binomPMF]
        have h2δ : 0 < 2 - δ := by linarith
        rw [div_le_one h2δ]; linarith
      · have hpos : 0 < kstar := Nat.pos_of_ne_zero h0
        have hprev_lt : kstar - 1 < kstar := by omega
        have hne_a : rs[kstar - 1]'(lt_of_lt_of_le hprev_lt (firstMatchIdx_le_length a rs)) ≠ a :=
          hspec.1 (kstar - 1) hprev_lt
        have hprev_lt_m : kstar - 1 < m := by omega
        have hget : rs[kstar - 1]'(lt_of_lt_of_le hprev_lt (firstMatchIdx_le_length a rs)) =
            firstAction π (s₀, paddedRabeGoal s a (altAction ha a) s' hm (kstar - 1) T) := by
          simp [rs]
        rw [hget] at hne_a
        rcases bounded_agent_padded_rabe_response E hδ0 hδ1 hm π hπ s₀ s
          (altAction_ne ha a).symm s' (kstar - 1) T with ⟨ha', _⟩ | ⟨_, hq⟩
        · exact (hne_a ha').elim
        · have hsub : kstar - 1 + 1 = kstar := by omega
          simpa [hsub] using hq
    have hcant := rabe_cantelli_error hm1 hkstar_le (E.nonneg s a s') (E.le_one s a s') hδ0 hδ1 hle_q hge_q
    exact rabe_error_le_target hn3 (E.nonneg s a s') (E.le_one s a s') hδ0 hδ1 hcant
  -- Step 2: Bound `Bad.card ≤ (sCard * aCard * sCard * m) * C.card` via injectivity
  have hbad_card : Bad.card ≤ (sCard * aCard * sCard * m) * C.card := by
    have hsub_union : Bad ⊆ Finset.univ.biUnion
        (fun idx : Fin sCard × Fin aCard × Fin sCard × Fin m =>
          Finset.univ.filter fun T : Ω => qAt idx T ∈ C) := by
      intro T hT
      rcases (Finset.mem_filter.mp hT).2 with ⟨idx, hidx⟩
      exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx⟩⟩
    have hfiber_le : ∀ idx : Fin sCard × Fin aCard × Fin sCard × Fin m,
        (Finset.univ.filter fun T : Ω => qAt idx T ∈ C).card ≤ C.card := by
      intro ⟨s, a, s', k⟩
      have hinj : Function.Injective (qAt (s, a, s', k)) := by
        intro T₁ T₂ h
        exact paddedRabeGoal_injective s a (altAction ha a) s' hm k.1 (Prod.mk.inj h).2
      calc (Finset.univ.filter fun T : Ω => qAt (s, a, s', k) T ∈ C).card
          = ((Finset.univ.filter fun T : Ω => qAt (s, a, s', k) T ∈ C).image (qAt (s, a, s', k))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ C.card := Finset.card_le_card (by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨T, hT, rfl⟩
            exact (Finset.mem_filter.mp hT).2)
    calc Bad.card
        ≤ (Finset.univ.biUnion fun idx : Fin sCard × Fin aCard × Fin sCard × Fin m =>
            Finset.univ.filter fun T : Ω => qAt idx T ∈ C).card := Finset.card_le_card hsub_union
      _ ≤ ∑ idx : Fin sCard × Fin aCard × Fin sCard × Fin m,
            (Finset.univ.filter fun T : Ω => qAt idx T ∈ C).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx : Fin sCard × Fin aCard × Fin sCard × Fin m, C.card :=
            Finset.sum_le_sum fun idx _ => hfiber_le idx
      _ = (sCard * aCard * sCard * m) * C.card := by
            simp [Fintype.card_prod, mul_assoc]
  -- Step 3: Arithmetic domination `3 * Bad.card ≤ Fintype.card Ω`
  have hC_le : C.card ≤ Fintype.card (Fin sCard × SeqGoalLe (Fin sCard) (Fin aCard) n) := by
    have h1 : (C.card : ℝ) ≤ η * (Fintype.card (Fin sCard × SeqGoalLe (Fin sCard) (Fin aCard) n) : ℝ) := hρ
    have h2 : η * (Fintype.card (Fin sCard × SeqGoalLe (Fin sCard) (Fin aCard) n) : ℝ) ≤
        1 * (Fintype.card (Fin sCard × SeqGoalLe (Fin sCard) (Fin aCard) n) : ℝ) :=
      mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg _)
    rw [one_mul] at h2
    exact Nat.cast_le.mp (h1.trans h2)
  set N := Fintype.card (SubGoal (Fin sCard) (Fin aCard))
  set U := (impossSet (Fin sCard) (Fin aCard) n).card
  have hN_eq : N = 3 * 2 ^ (sCard * aCard) := by
    dsimp only [N]; rw [card_subGoal]; simp
  have hN_ge12 : 12 ≤ N := by
    rw [hN_eq]
    have h2 : 2 ≤ sCard * aCard := by nlinarith
    have hpow : 4 ≤ 2 ^ (sCard * aCard) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (sCard * aCard) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hU_ge_N5 : N ^ 5 ≤ U := by
    have h1 := card_impossSet_ge (Fin sCard) (Fin aCard) (by omega : 1 ≤ n)
    have h2 : N ^ 5 ≤ N ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h2.trans h1
  have hU_ge20 : 20 ≤ U := by
    have : 20 ≤ 12 ^ 5 := by norm_num
    have : 12 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN_ge12 5
    omega
  have hs_le_N : sCard ≤ N := by
    rw [hN_eq]
    have h1 : sCard < 2 ^ sCard := Nat.lt_two_pow_self
    have h2 : 2 ^ sCard ≤ 2 ^ (sCard * aCard) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have ha_le_N : aCard ≤ N := by
    rw [hN_eq]
    have h1 : aCard < 2 ^ aCard := Nat.lt_two_pow_self
    have h2 : 2 ^ aCard ≤ 2 ^ (sCard * aCard) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hm_le_U : m ≤ U := by
    have h1 : m ≤ n := by dsimp [m]; omega
    have h2 : n ≤ 2 ^ (n - 1) := by
      have haux : ∀ k : ℕ, 2 ≤ k → k ≤ 2 ^ (k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          rw [show k + 1 - 1 = k by omega, hpow]
          omega
      exact haux n (by omega)
    have h3 : 2 ^ (n - 1) ≤ N ^ (n - 1) := Nat.pow_le_pow_left (by omega) (n - 1)
    have h4 := card_impossSet_ge (Fin sCard) (Fin aCard) (by omega : 1 ≤ n)
    exact h1.trans (h2.trans (h3.trans h4))
  have h3bad_le : 3 * Bad.card ≤ Fintype.card Ω := by
    have hseq_eq : Fintype.card (Fin sCard × SeqGoalLe (Fin sCard) (Fin aCard) n) = sCard * (N * U) := by
      rw [Fintype.card_prod, Fintype.card_fin, card_seqGoalLe_eq_mul_imposs]
    rw [hseq_eq] at hC_le
    rw [hcardΩ]
    calc 3 * Bad.card
        ≤ 3 * ((sCard * aCard * sCard * m) * (sCard * (N * U))) :=
          Nat.mul_le_mul_left 3 (hbad_card.trans (Nat.mul_le_mul_left _ hC_le))
      _ = 3 * (sCard * sCard * sCard * aCard * N) * m * U := by ring
      _ ≤ 3 * (N * N * N * N * N) * U * U := by gcongr
      _ = 3 * N ^ 5 * U * U := by ring
      _ ≤ 3 * U * U * U := by gcongr
      _ = 3 * U ^ 3 := by ring
      _ ≤ 2 ^ U := three_mul_cube_le_two_pow U hU_ge20
  -- Step 4: Conclude `μ {ω | good ω} ≥ 2/3`
  let Good : Finset Ω := Finset.univ \ Bad
  have hGood_sub : (Good : Set Ω) ⊆ {T : Ω | ∀ s a s',
      |((paddedRabeEstimatorTree sCard aCard n hs ha hn3 T).widen hbudget).eval ρ s a s' -
        E.P s a s'| ≤ targetRadius n δ} := by
    intro T hT
    have hnot : T ∉ Bad := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hT)).2
    exact hgood T hnot
  have hGood_23 : 2 * Fintype.card Ω ≤ 3 * Good.card := by
    have hcard_good : Good.card = Fintype.card Ω - Bad.card := by
      simp [Good, Finset.card_sdiff, Finset.inter_univ]
    have hbad_le_tot : Bad.card ≤ Fintype.card Ω := by omega
    omega
  have hμ_good : μ (Good : Set Ω) = (Good.card : ENNReal) / (Fintype.card Ω : ENNReal) := by
    dsimp only [μ]
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply (by trivial),
        Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv, mul_comm]
  calc (2 : ENNReal) / 3
      ≤ (Good.card : ENNReal) / (Fintype.card Ω : ENNReal) := by
        rw [ENNReal.div_le_iff (by norm_num) (by norm_num),
            div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
            ENNReal.le_div_iff_mul_le (Or.inl hcardΩ_ne0) (Or.inl hcardΩ_top)]
        have hcast : ((2 * Fintype.card Ω : ℕ) : ENNReal) ≤ ((3 * Good.card : ℕ) : ENNReal) :=
          Nat.cast_le.mpr hGood_23
        simpa [mul_comm] using hcast
    _ = μ (Good : Set Ω) := hμ_good.symm
    _ ≤ μ {T : Ω | ∀ s a s',
          |((paddedRabeEstimatorTree sCard aCard n hs ha hn3 T).widen hbudget).eval ρ s a s' -
            E.P s a s'| ≤ targetRadius n δ} := MeasureTheory.measure_mono hGood_sub

end MAISO33


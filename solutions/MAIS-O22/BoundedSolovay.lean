import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Bounded Provability Logic and Solovay Completeness (MAIS-O22)

This file verifies the Enderton skeleton transformation, the signed step
and its unique output, modal frame arguments, budget arithmetic and tournament
bounds. Arithmetic transfer and proof-cost interfaces are hypotheses of the
corresponding Lean theorems. In particular `BoundedArith.localRefl` is a field:
`refute_Q82_phi1` specializes it at bottom. Section 2 of the proof note derives
the concrete arithmetic instance by constructing PA proof files.
-/

namespace BoundedSolovay

/-! ## Pillar 1: Enderton `∀`-Block Skeleton Collapse (Lemma 1.1) -/

namespace SkeletonCollapse

/-- First-order arithmetic terms over `{0, S, +, ·, 2x, 2x+1}`. -/
inductive ArithTerm where
  | var (v : ℕ)
  | zero
  | succ (t : ArithTerm)
  | add (t₁ t₂ : ArithTerm)
  | mul (t₁ t₂ : ArithTerm)
  | dbl (t : ArithTerm)
  | dbl1 (t : ArithTerm)
  deriving DecidableEq

/-- First-order arithmetic formulas over `{=, ¬, →, ∀}`. -/
inductive FOForm where
  | eq (t₁ t₂ : ArithTerm)
  | neg (α : FOForm)
  | imp (α β : FOForm)
  | all (v : ℕ) (α : FOForm)
  deriving DecidableEq

/-- Canonical falsity `0 = S(0)`. -/
def botFO : FOForm := .eq .zero (.succ .zero)

/-- Quantifier-Boolean skeleton replacing every atomic equality by a single placeholder. -/
inductive Skel where
  | atom
  | neg (s : Skel)
  | imp (s₁ s₂ : Skel)
  | all (v : ℕ) (s : Skel)
  deriving DecidableEq

/-- Extract the quantifier-Boolean skeleton of a formula. -/
def sk : FOForm → Skel
  | .eq _ _ => .atom
  | .neg α => .neg (sk α)
  | .imp α β => .imp (sk α) (sk β)
  | .all v α => .all v (sk α)

/-- Parse-tree size of a skeleton. -/
def skSize : Skel → ℕ
  | .atom => 1
  | .neg s => skSize s + 1
  | .imp s₁ s₂ => skSize s₁ + skSize s₂ + 1
  | .all _ s => skSize s + 1

def isAll : FOForm → Bool
  | .all _ _ => true
  | _ => false

def isAllSkel : Skel → Bool
  | .all _ _ => true
  | _ => false

/-- Indicator for a `∀`-headed skeleton whose immediate body is NOT `∀`-headed. -/
def nonAllBody : Skel → Bool
  | .all _ s => !isAllSkel s
  | _ => false

/-- Maximal `∀`-block depth `bd(χ)`: consecutive `∀` quantifiers count as one block. -/
def bd : FOForm → ℕ
  | .eq _ _ => 0
  | .neg α => bd α
  | .imp α β => max (bd α) (bd β)
  | .all _ α => if isAll α then bd α else bd α + 1

/-- Variables occurring in a term. -/
def termVars : ArithTerm → Finset ℕ
  | .var v => {v}
  | .zero => ∅
  | .succ t => termVars t
  | .add t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .mul t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .dbl t => termVars t
  | .dbl1 t => termVars t

/-- Free variables of a formula. -/
def fv : FOForm → Finset ℕ
  | .eq t₁ t₂ => termVars t₁ ∪ termVars t₂
  | .neg α => fv α
  | .imp α β => fv α ∪ fv β
  | .all v α => (fv α).erase v

/-- Term substitution `t[u/x]`. -/
def substTerm : ArithTerm → ℕ → ArithTerm → ArithTerm
  | .var v, x, u => if v = x then u else .var v
  | .zero, _, _ => .zero
  | .succ t, x, u => .succ (substTerm t x u)
  | .add t₁ t₂, x, u => .add (substTerm t₁ x u) (substTerm t₂ x u)
  | .mul t₁ t₂, x, u => .mul (substTerm t₁ x u) (substTerm t₂ x u)
  | .dbl t, x, u => .dbl (substTerm t x u)
  | .dbl1 t, x, u => .dbl1 (substTerm t x u)

/-- Formula substitution `α[u/x]`. -/
def substForm : FOForm → ℕ → ArithTerm → FOForm
  | .eq t₁ t₂, x, u => .eq (substTerm t₁ x u) (substTerm t₂ x u)
  | .neg α, x, u => .neg (substForm α x u)
  | .imp α β, x, u => .imp (substForm α x u) (substForm β x u)
  | .all v α, x, u => if v = x then .all v α else .all v (substForm α x u)

/-- Standard Enderton substitutability: `u` is substitutable for `x` in `α`
    (no free occurrence of `x` in `α` lies within the scope of a quantifier binding
    a variable of `u`). -/
def substitutable : FOForm → ℕ → ArithTerm → Prop
  | .eq _ _, _, _ => True
  | .neg α, x, u => substitutable α x u
  | .imp α β, x, u => substitutable α x u ∧ substitutable β x u
  | .all v α, x, u => v = x ∨ x ∉ fv α ∨ (v ∉ termVars u ∧ substitutable α x u)

/-- Skeleton collapse `χ ↦ χ†` relative to a finite set `O` of kept `∀`-skeletons. -/
def collapse (O : Finset Skel) : FOForm → FOForm
  | .eq t₁ t₂ => .eq t₁ t₂
  | .neg α => .neg (collapse O α)
  | .imp α β => .imp (collapse O α) (collapse O β)
  | .all v α => if sk (.all v α) ∈ O then .all v (collapse O α) else botFO

theorem sk_substForm (α : FOForm) (x : ℕ) (u : ArithTerm) :
    sk (substForm α x u) = sk α := by
  induction α with
  | eq t₁ t₂ => rfl
  | neg α ih => simp [substForm, sk, ih]
  | imp α β ih₁ ih₂ => simp [substForm, sk, ih₁, ih₂]
  | all v α ih =>
    by_cases h : v = x
    · simp [substForm, h]
    · simp [substForm, h, sk, ih]

theorem substTerm_of_not_mem (t : ArithTerm) (x : ℕ) (u : ArithTerm) (h : x ∉ termVars t) :
    substTerm t x u = t := by
  induction t with
  | var v =>
    simp only [termVars, Finset.mem_singleton] at h
    have hne : v ≠ x := fun hv => h hv.symm
    simp [substTerm, hne]
  | zero => rfl
  | succ t ih => simp [substTerm, ih h]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [termVars, Finset.mem_union, not_or] at h
    simp [substTerm, ih₁ h.1, ih₂ h.2]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [termVars, Finset.mem_union, not_or] at h
    simp [substTerm, ih₁ h.1, ih₂ h.2]
  | dbl t ih => simp [substTerm, ih h]
  | dbl1 t ih => simp [substTerm, ih h]

theorem substForm_of_not_mem_fv (α : FOForm) (x : ℕ) (u : ArithTerm) (h : x ∉ fv α) :
    substForm α x u = α := by
  induction α with
  | eq t₁ t₂ =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [substForm, substTerm_of_not_mem _ _ _ h.1, substTerm_of_not_mem _ _ _ h.2]
  | neg α ih => simp [substForm, ih h]
  | imp α β ih₁ ih₂ =>
    simp only [fv, Finset.mem_union, not_or] at h
    simp [substForm, ih₁ h.1, ih₂ h.2]
  | all v α ih =>
    by_cases hv : v = x
    · simp [substForm, hv]
    · simp only [fv, Finset.mem_erase, not_and] at h
      have h' : x ∉ fv α := fun hx => h (Ne.symm hv) hx
      simp [substForm, hv, ih h']

/-- Claim A(1): Collapse never introduces new free variables. -/
theorem fv_collapse_subset (O : Finset Skel) (α : FOForm) :
    fv (collapse O α) ⊆ fv α := by
  induction α with
  | eq t₁ t₂ => exact Finset.Subset.refl _
  | neg α ih => exact ih
  | imp α β ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | all v α ih =>
    simp only [collapse]
    split_ifs
    · exact Finset.erase_subset_erase v ih
    · intro z hz
      simp [botFO, fv, termVars] at hz

/-- Claim A(2): Collapse preserves substitutability. -/
theorem substitutable_collapse (O : Finset Skel) (α : FOForm) (x : ℕ) (u : ArithTerm)
    (h : substitutable α x u) : substitutable (collapse O α) x u := by
  induction α with
  | eq t₁ t₂ => trivial
  | neg α ih => exact ih h
  | imp α β ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | all v α ih =>
    simp only [collapse]
    split_ifs
    · rcases h with rfl | hnfv | ⟨hv, hsub⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl fun hx => hnfv (fv_collapse_subset O α hx))
      · exact Or.inr (Or.inr ⟨hv, ih hsub⟩)
    · trivial

/-- Claim A(3): Collapse commutes with term substitution (unconditionally on `FOForm`). -/
theorem collapse_substForm (O : Finset Skel) (α : FOForm) (x : ℕ) (u : ArithTerm) :
    collapse O (substForm α x u) = substForm (collapse O α) x u := by
  induction α with
  | eq t₁ t₂ => rfl
  | neg α ih => simp [substForm, collapse, ih]
  | imp α β ih₁ ih₂ => simp [substForm, collapse, ih₁, ih₂]
  | all v α ih =>
    by_cases hv : v = x
    · simp only [substForm, hv, ↓reduceIte, collapse]
      split_ifs
      · simp [substForm]
      · rfl
    · have hsk : sk (FOForm.all v (substForm α x u)) = sk (FOForm.all v α) := by
        simp [sk, sk_substForm]
      simp only [substForm, hv, ↓reduceIte, collapse, hsk]
      split_ifs
      · simp [substForm, hv, ih]
      · rfl

/-- Boolean evaluation on prime (`eq` and `all`) formulas for Enderton Group 1 tautologies. -/
def boolEval (v : FOForm → Bool) : FOForm → Bool
  | .neg α => !boolEval v α
  | .imp α β => !boolEval v α || boolEval v β
  | α => v α

def IsTaut (φ : FOForm) : Prop :=
  ∀ v : FOForm → Bool, boolEval v φ = true

theorem boolEval_collapse (O : Finset Skel) (v : FOForm → Bool) (φ : FOForm) :
    boolEval v (collapse O φ) = boolEval (fun θ => boolEval v (collapse O θ)) φ := by
  induction φ with
  | eq t₁ t₂ => rfl
  | neg α ih => simp [collapse, boolEval, ih]
  | imp α β ih₁ ih₂ => simp [collapse, boolEval, ih₁, ih₂]
  | all u α _ => rfl

/-- Group 1 preservation: collapsing any tautology yields a tautology. -/
theorem collapse_preserves_taut (O : Finset Skel) (φ : FOForm) (h : IsTaut φ) :
    IsTaut (collapse O φ) := by
  intro v
  rw [boolEval_collapse]
  exact h _

/-- Universal closure `∀ v₁ … ∀ vₙ γ`. -/
def universalClosure (vs : List ℕ) (γ : FOForm) : FOForm :=
  vs.foldr FOForm.all γ

/-- All `∀`-headed subformula skeletons of `φ`. -/
def allSubSkels : FOForm → Finset Skel
  | .eq _ _ => ∅
  | .neg α => allSubSkels α
  | .imp α β => allSubSkels α ∪ allSubSkels β
  | .all v α => insert (sk (.all v α)) (allSubSkels α)

theorem collapse_eq_self_of_subset (O : Finset Skel) (φ : FOForm)
    (h : allSubSkels φ ⊆ O) : collapse O φ = φ := by
  induction φ with
  | eq t₁ t₂ => rfl
  | neg α ih => simp [collapse, ih h]
  | imp α β ih₁ ih₂ =>
    simp only [allSubSkels, Finset.union_subset_iff] at h
    simp [collapse, ih₁ h.1, ih₂ h.2]
  | all v α ih =>
    simp only [allSubSkels, Finset.insert_subset_iff] at h
    simp [collapse, h.1, ih h.2]

/-- Suffix skeletons of a universal closure `∀ w₁ … ∀ wₙ γ`. -/
def closureSkels : List ℕ → FOForm → Finset Skel
  | [], _ => ∅
  | v :: vs, γ => insert (sk (universalClosure (v :: vs) γ)) (closureSkels vs γ)

theorem collapse_universalClosure (O : Finset Skel) (vs : List ℕ) (γ : FOForm)
    (h : closureSkels vs γ ⊆ O) :
    collapse O (universalClosure vs γ) = universalClosure vs (collapse O γ) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [closureSkels, Finset.insert_subset_iff] at h
    have h1 : sk (FOForm.all v (universalClosure vs γ)) ∈ O := h.1
    change collapse O (.all v (universalClosure vs γ)) = .all v (universalClosure vs (collapse O γ))
    simp only [collapse, h1, ↓reduceIte]
    exact congrArg (FOForm.all v) (ih h.2)

/-- Count of non-`∀`-bodied skeletons in a universal closure prefix is at most `1`. -/
theorem nonAllBody_closureSkels_le_one (vs : List ℕ) (γ : FOForm) :
    ((closureSkels vs γ).filter (fun s => nonAllBody s = true)).card ≤ 1 := by
  induction vs with
  | nil => simp [closureSkels]
  | cons v vs ih =>
    cases vs with
    | nil =>
      change (({sk (universalClosure [v] γ)} : Finset Skel).filter
        (fun s => nonAllBody s = true)).card ≤ 1
      exact (Finset.card_filter_le _ _).trans (by simp)
    | cons w ws =>
      have hnb : nonAllBody (sk (universalClosure (v :: w :: ws) γ)) = false := by
        simp [universalClosure, sk, nonAllBody, isAllSkel]
      have hfilt : (closureSkels (v :: w :: ws) γ).filter (fun s => nonAllBody s = true) =
          (closureSkels (w :: ws) γ).filter (fun s => nonAllBody s = true) := by
        simp [closureSkels, Finset.filter_insert, hnb]
      rw [hfilt]
      exact ih

/-- Syntactic classes for the collapse map. `qAx` is a structural envelope
    for the fixed arithmetic axioms: collapse fixes *every* formula with this
    skeleton bound. Soundness uses membership in the actual arithmetic list,
    not membership in this envelope. -/
inductive BaseAxiom : FOForm → Type where
  | group1 (γ : FOForm) (h : IsTaut γ) : BaseAxiom γ
  | group2 (x : ℕ) (α : FOForm) (t : ArithTerm) (h : substitutable α x t) :
      BaseAxiom (.imp (.all x α) (substForm α x t))
  | group3 (x : ℕ) (α β : FOForm) :
      BaseAxiom (.imp (.all x (.imp α β)) (.imp (.all x α) (.all x β)))
  | group4 (x : ℕ) (α : FOForm) (h : x ∉ fv α) :
      BaseAxiom (.imp α (.all x α))
  | group5 (t : ArithTerm) : BaseAxiom (.eq t t)
  | group6 (x y : ℕ) (t₁ t₂ : ArithTerm) :
      BaseAxiom (.imp (.eq (.var x) (.var y))
        (.imp (.eq t₁ t₂) (.eq (substTerm t₁ x (.var y)) (substTerm t₂ x (.var y)))))
  | qAx (γ : FOForm) (h : (allSubSkels γ).card ≤ 3) : BaseAxiom γ
  | paInd (x : ℕ) (ψ : FOForm)
      (h0 : substitutable ψ x .zero) (hs : substitutable ψ x (.succ (.var x))) :
      BaseAxiom (.imp (substForm ψ x .zero)
        (.imp (.all x (.imp ψ (substForm ψ x (.succ (.var x))))) (.all x ψ)))

/-- Active `∀`-skeletons opened by a base axiom (at most 3). -/
def baseAxSkels : {γ : FOForm} → BaseAxiom γ → Finset Skel
  | _, .group1 _ _ => ∅
  | _, .group2 x α _ _ => {sk (.all x α)}
  | _, .group3 x α β => {sk (.all x (.imp α β)), sk (.all x α), sk (.all x β)}
  | _, .group4 x α _ => {sk (.all x α)}
  | _, .group5 _ => ∅
  | _, .group6 _ _ _ _ => ∅
  | _, .qAx γ _ => allSubSkels γ
  | _, .paInd x ψ _ _ =>
      {sk (.all x (.imp ψ (substForm ψ x (.succ (.var x))))), sk (.all x ψ)}

theorem baseAxSkels_card_le_three {γ : FOForm} (ax : BaseAxiom γ) :
    (baseAxSkels ax).card ≤ 3 := by
  cases ax with
  | group1 _ _ => simp [baseAxSkels]
  | group2 _ _ _ _ => simp [baseAxSkels]
  | group3 x α β =>
    simp only [baseAxSkels]
    have h1 := Finset.card_insert_le (sk (.all x (.imp α β)))
      ({sk (.all x α), sk (.all x β)} : Finset Skel)
    have h2 := Finset.card_insert_le (sk (.all x α)) ({sk (.all x β)} : Finset Skel)
    have h3 : ({sk (.all x β)} : Finset Skel).card = 1 := Finset.card_singleton _
    omega
  | group4 _ _ _ => simp [baseAxSkels]
  | group5 _ => simp [baseAxSkels]
  | group6 _ _ _ _ => simp [baseAxSkels]
  | qAx _ h => exact h
  | paInd _ _ _ _ =>
    simp only [baseAxSkels]
    exact (Finset.card_insert_le _ _).trans (by simp)

/-- Claim B(base): Collapse preserves every base axiom whenever its active skeletons are kept. -/
noncomputable def collapseBaseAx (O : Finset Skel) {γ : FOForm} (ax : BaseAxiom γ)
    (hO : baseAxSkels ax ⊆ O) : BaseAxiom (collapse O γ) := by
  cases ax with
  | group1 γ h =>
    exact .group1 (collapse O γ) (collapse_preserves_taut O γ h)
  | group2 x α t h =>
    simp only [baseAxSkels, Finset.singleton_subset_iff] at hO
    have hsub := substitutable_collapse O α x t h
    have heq : collapse O (.imp (.all x α) (substForm α x t)) =
        .imp (.all x (collapse O α)) (substForm (collapse O α) x t) := by
      simp [collapse, hO, collapse_substForm]
    rw [heq]
    exact .group2 x (collapse O α) t hsub
  | group3 x α β =>
    simp only [baseAxSkels, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hO
    have heq : collapse O (.imp (.all x (.imp α β)) (.imp (.all x α) (.all x β))) =
        .imp (.all x (.imp (collapse O α) (collapse O β)))
          (.imp (.all x (collapse O α)) (.all x (collapse O β))) := by
      simp [collapse, hO.1, hO.2.1, hO.2.2]
    rw [heq]
    exact .group3 x (collapse O α) (collapse O β)
  | group4 x α h =>
    simp only [baseAxSkels, Finset.singleton_subset_iff] at hO
    have hnfv : x ∉ fv (collapse O α) := fun hx => h (fv_collapse_subset O α hx)
    have heq : collapse O (.imp α (.all x α)) = .imp (collapse O α) (.all x (collapse O α)) := by
      simp [collapse, hO]
    rw [heq]
    exact .group4 x (collapse O α) hnfv
  | group5 t =>
    exact .group5 t
  | group6 x y t₁ t₂ =>
    exact .group6 x y t₁ t₂
  | qAx γ h =>
    have heq : collapse O γ = γ := collapse_eq_self_of_subset O γ hO
    rw [heq]
    exact .qAx γ h
  | paInd x ψ h0 hs =>
    simp only [baseAxSkels, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hO
    have h0' := substitutable_collapse O ψ x .zero h0
    have hs' := substitutable_collapse O ψ x (.succ (.var x)) hs
    have heq : collapse O (.imp (substForm ψ x .zero)
          (.imp (.all x (.imp ψ (substForm ψ x (.succ (.var x))))) (.all x ψ))) =
        .imp (substForm (collapse O ψ) x .zero)
          (.imp (.all x (.imp (collapse O ψ) (substForm (collapse O ψ) x (.succ (.var x)))))
            (.all x (collapse O ψ))) := by
      simp [collapse, hO.1, hO.2, collapse_substForm]
    rw [heq]
    exact .paInd x (collapse O ψ) h0' hs'

/-- An Enderton Hilbert proof: each line is a universally closed base axiom, MP, or Gen. -/
inductive ProofLine (prev : List FOForm) : FOForm → Type where
  | ax (vs : List ℕ) {γ : FOForm} (a : BaseAxiom γ) :
      ProofLine prev (universalClosure vs γ)
  | mp {α β : FOForm} (hImp : FOForm.imp α β ∈ prev) (hAnt : α ∈ prev) :
      ProofLine prev β
  | gen {α : FOForm} (v : ℕ) (h : α ∈ prev) :
      ProofLine prev (.all v α)

/-- Inductive Enderton proof derivation (snoc-ordered: `lines` lists proved formulas). -/
inductive EndertonProof : List FOForm → Type where
  | nil : EndertonProof []
  | snoc {prev : List FOForm} {φ : FOForm} (pf : EndertonProof prev)
      (step : ProofLine prev φ) : EndertonProof (φ :: prev)

/-- Active skeletons collected across a proof line. -/
def lineSkels {prev : List FOForm} {φ : FOForm} : ProofLine prev φ → Finset Skel
  | .ax vs (γ := γ) a => closureSkels vs γ ∪ baseAxSkels a
  | .mp _ _ => ∅
  | .gen (α := α) v _ => {sk (.all v α)}

/-- Active skeletons collected across an entire proof. -/
def proofSkels : {lines : List FOForm} → EndertonProof lines → Finset Skel
  | _, .nil => ∅
  | _, .snoc pf step => lineSkels step ∪ proofSkels pf

theorem nonAllBody_lineSkels_le_four {prev : List FOForm} {φ : FOForm}
    (step : ProofLine prev φ) :
    ((lineSkels step).filter (fun s => nonAllBody s = true)).card ≤ 4 := by
  cases step with
  | ax vs a =>
    rename_i γ
    simp only [lineSkels, Finset.filter_union]
    have h1 := nonAllBody_closureSkels_le_one vs γ
    have h2 := (Finset.card_filter_le (baseAxSkels a) (fun s => nonAllBody s = true)).trans
      (baseAxSkels_card_le_three a)
    exact (Finset.card_union_le _ _).trans (by omega)
  | mp _ _ => simp [lineSkels]
  | gen v _ =>
    simp only [lineSkels]
    exact (Finset.card_filter_le _ (fun s => nonAllBody s = true)).trans (by simp)

theorem nonAllBody_proofSkels_le {lines : List FOForm} (pf : EndertonProof lines) :
    ((proofSkels pf).filter (fun s => nonAllBody s = true)).card ≤ 4 * lines.length := by
  induction pf with
  | nil => simp [proofSkels]
  | snoc pf step ih =>
    simp only [proofSkels, Finset.filter_union, List.length_cons]
    have hstep := nonAllBody_lineSkels_le_four step
    exact (Finset.card_union_le _ _).trans (by omega)

/-- Claim B (full): Every valid Enderton proof collapses line-by-line to a valid Enderton proof. -/
noncomputable def collapseProof (O : Finset Skel) {lines : List FOForm}
    (pf : EndertonProof lines) (hO : proofSkels pf ⊆ O) :
    EndertonProof (lines.map (collapse O)) := by
  induction pf with
  | nil => exact .nil
  | snoc pf step ih =>
    simp only [proofSkels, Finset.union_subset_iff] at hO
    have pf' := ih hO.2
    cases step with
    | ax vs a =>
      rename_i γ
      simp only [lineSkels, Finset.union_subset_iff] at hO
      have heq := collapse_universalClosure O vs γ hO.1.1
      rw [List.map_cons, heq]
      exact .snoc pf' (.ax vs (collapseBaseAx O a hO.1.2))
    | mp hImp hAnt =>
      rw [List.map_cons]
      have hImp' : FOForm.imp (collapse O _) (collapse O _) ∈ List.map (collapse O) _ :=
        List.mem_map_of_mem (f := collapse O) hImp
      have hAnt' : collapse O _ ∈ List.map (collapse O) _ :=
        List.mem_map_of_mem (f := collapse O) hAnt
      exact .snoc pf' (.mp hImp' hAnt')
    | gen v h =>
      rename_i α
      simp only [lineSkels, Finset.singleton_subset_iff] at hO
      rw [List.map_cons]
      have heq : collapse O (.all v α) = .all v (collapse O α) := by
        simp [collapse, hO.1]
      rw [heq]
      exact .snoc pf' (.gen v (List.mem_map_of_mem (f := collapse O) h))

/-- Number of non-`∀`-bodied skeletons in `O` with parse-tree size at most `skSize s`. -/
def availLe (O : Finset Skel) (s : Skel) : ℕ :=
  (O.filter (fun u => nonAllBody u = true ∧ skSize u ≤ skSize s)).card

theorem availLe_mono (O : Finset Skel) {s₁ s₂ : Skel} (h : skSize s₁ ≤ skSize s₂) :
    availLe O s₁ ≤ availLe O s₂ := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1, hu.2.2.trans h⟩

theorem availLe_le_total (O : Finset Skel) (s : Skel) :
    availLe O s ≤ (O.filter (fun u => nonAllBody u = true)).card := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, hu.2.1⟩

/-- Claim C (core invariant): `bd (collapse O φ) ≤ availLe O (sk φ) + 1` for every formula `φ`. -/
theorem bd_collapse_le_availLe (O : Finset Skel) (φ : FOForm) :
    bd (collapse O φ) ≤ availLe O (sk φ) + 1 := by
  induction φ with
  | eq t₁ t₂ => simp [collapse, bd]
  | neg α ih =>
    have hm : availLe O (sk α) ≤ availLe O (sk (.neg α)) :=
      availLe_mono O (by simp [sk, skSize])
    simpa [collapse, bd] using ih.trans (Nat.add_le_add_right hm 1)
  | imp α β ih₁ ih₂ =>
    have hm₁ : availLe O (sk α) ≤ availLe O (sk (.imp α β)) :=
      availLe_mono O (by simp [sk, skSize]; omega)
    have hm₂ : availLe O (sk β) ≤ availLe O (sk (.imp α β)) :=
      availLe_mono O (by simp [sk, skSize]; omega)
    simp only [collapse, bd]
    exact max_le (ih₁.trans (Nat.add_le_add_right hm₁ 1))
                 (ih₂.trans (Nat.add_le_add_right hm₂ 1))
  | all v α ih =>
    simp only [collapse]
    split_ifs with hmem
    · simp only [bd]
      split_ifs with hAll
      · have hm : availLe O (sk α) ≤ availLe O (sk (.all v α)) :=
          availLe_mono O (by simp [sk, skSize])
        exact ih.trans (Nat.add_le_add_right hm 1)
      · by_cases hzero : bd (collapse O α) = 0
        · omega
        · -- Since `collapse O α` is not `∀`-headed and has `bd ≥ 1`, `α` cannot be `∀`-headed.
          have hα_not_all : isAll α = false := by
            cases α with
            | eq _ _ => rfl
            | neg _ => rfl
            | imp _ _ => rfl
            | all w β =>
              simp only [collapse] at hAll hzero
              split_ifs at hAll hzero
              · simp [isAll] at hAll
              · simp [botFO, bd] at hzero
          have hnb : nonAllBody (sk (.all v α)) = true := by
            cases α with
            | eq _ _ => rfl
            | neg _ => rfl
            | imp _ _ => rfl
            | all _ _ => simp [isAll] at hα_not_all
          have hlt : availLe O (sk α) < availLe O (sk (.all v α)) := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro u hu
              simp only [Finset.mem_filter] at hu ⊢
              exact ⟨hu.1, hu.2.1, hu.2.2.trans (by simp [sk, skSize])⟩
            · intro heq
              have hin : sk (.all v α) ∈ O.filter
                  (fun u => nonAllBody u = true ∧ skSize u ≤ skSize (sk (.all v α))) := by
                simp only [Finset.mem_filter]
                exact ⟨hmem, hnb, le_rfl⟩
              rw [← heq, Finset.mem_filter] at hin
              have : skSize (sk (.all v α)) = skSize (sk α) + 1 := rfl
              omega
          omega
    · simp [botFO, bd]

/-- **Lemma 1.1 (Enderton `∀`-Block Skeleton Collapse):**
    Every valid `L`-line Enderton `PA`-proof `pf` ending in `p_k` (an instance of `p` with
    `sk p_k = sk p`) collapses to a valid `L`-line Enderton `PA`-proof of the exact same
    conclusion `p_k` whose every line has `∀`-block depth at most
    `4 * L + (allSubSkels p).card + 1`. -/
theorem enderton_skeleton_collapse {prev : List FOForm} {p_k p : FOForm}
    (pf : EndertonProof (p_k :: prev)) (hsk : allSubSkels p_k = allSubSkels p) :
    let O := allSubSkels p ∪ proofSkels pf
    Nonempty (EndertonProof ((p_k :: prev).map (collapse O))) ∧
    collapse O p_k = p_k ∧
    ∀ φ ∈ (p_k :: prev).map (collapse O),
      bd φ ≤ 4 * (p_k :: prev).length + (allSubSkels p).card + 1 := by
  intro O
  have hO_pf : proofSkels pf ⊆ O := Finset.subset_union_right
  have hO_pk : allSubSkels p_k ⊆ O := by
    rw [hsk]; exact Finset.subset_union_left
  refine ⟨⟨collapseProof O pf hO_pf⟩, collapse_eq_self_of_subset O p_k hO_pk, ?_⟩
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨ψ, _, rfl⟩
  have h1 := (bd_collapse_le_availLe O ψ).trans
    (Nat.add_le_add_right (availLe_le_total O (sk ψ)) 1)
  have h2 : (O.filter (fun u => nonAllBody u = true)).card ≤
      (allSubSkels p).card + 4 * (p_k :: prev).length := by
    simp only [O, Finset.filter_union]
    have ha := Finset.card_filter_le (allSubSkels p) (fun u => nonAllBody u = true)
    have hb := nonAllBody_proofSkels_le pf
    exact (Finset.card_union_le _ _).trans (by omega)
  omega

end SkeletonCollapse

/-! ## The signed Boolean layer in Lemma 1.2

`Q` indexes distinct outer quantifier blocks of one formula. `A q` is the
space of tuples assigned to that block. In this semantic lemma a witness is
a function on `Q`. The arithmetic derivation in §2 constructs a finite list
of witnesses by PA induction, including for internally finite index sets.
-/
namespace SignedLayer

variable {Q : Type} {A : Q → Type}

/-- All required signed queries are in the scope of one body predicate. -/
def step (R : ∀ q, A q → Bool → Prop) (readout : (Q → Bool) → Bool) (p : Bool) : Prop :=
  ∃ (v : Q → Bool) (w : ∀ q, A q), readout v = p ∧
    ∀ q a, (v q = true ∨ a = w q) → R q a (v q)

/-- A false block needs one counterexample; a true block checks every tuple.
    The same bit is used for all occurrences of one prime. -/
theorem signed_step [∀ q, Nonempty (A q)] (R : ∀ q, A q → Bool → Prop)
    (h : ∀ q a, R q a false ↔ ¬ R q a true) (readout : (Q → Bool) → Bool) (p : Bool) :
    step R readout p ↔ ∃ v : Q → Bool, readout v = p ∧
      ∀ q, (v q = true ↔ ∀ a, R q a true) := by
  classical
  constructor
  · rintro ⟨v, w, hv, runs⟩
    refine ⟨v, hv, fun q => ⟨fun t a => ?_, fun all => ?_⟩⟩
    · simpa only [t] using runs q a (.inl t)
    · cases t : v q with
      | true => rfl
      | false =>
        have fail := runs q (w q) (.inr rfl)
        rw [t] at fail
        exact False.elim ((h q _).mp fail (all _))
  · rintro ⟨v, hv, correct⟩
    have existsW (q : Q) : ∃ w : A q, ∀ a : A q,
        (v q = true ∨ a = w) → R q a (v q) := by
      cases t : v q with
      | true => exact ⟨Classical.arbitrary _, fun a _ => (correct q).mp t a⟩
      | false =>
        have ne : ¬ ∀ a, R q a true := fun f => by simpa [t] using (correct q).mpr f
        obtain ⟨w, hw⟩ := not_forall.mp ne
        refine ⟨w, fun a ha => ?_⟩
        rcases ha with bad | rfl
        · contradiction
        · exact (h q _).mpr hw
    choose w hw using existsW
    exact ⟨v, w, hv, hw⟩

theorem signed_total [∀ q, Nonempty (A q)] (R : ∀ q, A q → Bool → Prop)
    (h : ∀ q a, R q a false ↔ ¬ R q a true) (readout : (Q → Bool) → Bool) :
    ∃! p, step R readout p := by
  classical
  let v : Q → Bool := fun q => decide (∀ a, R q a true)
  have hv (q : Q) : v q = true ↔ ∀ a, R q a true := by simp [v]
  refine ⟨readout v, (signed_step R h readout _).mpr ⟨v, rfl, hv⟩, ?_⟩
  intro p hp
  obtain ⟨v', rfl, hv'⟩ := (signed_step R h readout _).mp hp
  congr 1
  exact funext fun q => Bool.eq_iff_iff.mpr ((hv' q).trans (hv q).symm)

end SignedLayer

/-! ## Pillar 2: Modal Logic `GL`, Countermodels, Height-3 Lower Bound, and Two-Scale Semantics -/

namespace KripkeGL

/-- Propositional modal formulas over `{atom, ⊥, →, □}`. -/
inductive ModalForm where
  | atom (n : ℕ)
  | bot
  | imp (φ ψ : ModalForm)
  | box (φ : ModalForm)
  deriving DecidableEq

namespace ModalForm

def neg (φ : ModalForm) : ModalForm := .imp φ .bot
def top : ModalForm := neg .bot
def or (φ ψ : ModalForm) : ModalForm := .imp (neg φ) ψ
def and (φ ψ : ModalForm) : ModalForm := neg (.imp φ (neg ψ))
def dia (φ : ModalForm) : ModalForm := neg (.box (neg φ))

/-- Modal nesting depth of a formula. -/
def depth : ModalForm → ℕ
  | .atom _ | .bot => 0
  | .imp φ ψ => max (depth φ) (depth ψ)
  | .box φ => depth φ + 1

/-- Whether a formula has any nested negative box occurrence (`N_{≥2}(φ) ≠ ∅`). -/
def hasNestedNeg (inBox : Bool) (pos : Bool) : ModalForm → Bool
  | .atom _ | .bot => false
  | .imp φ ψ => hasNestedNeg inBox (!pos) φ || hasNestedNeg inBox pos ψ
  | .box φ => (inBox && !pos) || hasNestedNeg true pos φ

end ModalForm

open ModalForm

/-- Propositional tautology check (treating `atom` and `box` as Boolean atoms). -/
def modalBoolEval (v : ModalForm → Bool) : ModalForm → Bool
  | .bot => false
  | .imp φ ψ => !modalBoolEval v φ || modalBoolEval v ψ
  | φ => v φ

def IsModalTaut (φ : ModalForm) : Prop :=
  ∀ v : ModalForm → Bool, modalBoolEval v φ = true

/-- Hilbert calculus for Gödel–Löb provability logic `GL`. -/
inductive ProvGL : ModalForm → Prop where
  | taut {φ} : IsModalTaut φ → ProvGL φ
  | axK (φ ψ) : ProvGL (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | axL (φ) : ProvGL (.imp (.box (.imp (.box φ) φ)) (.box φ))
  | mp {φ ψ} : ProvGL (.imp φ ψ) → ProvGL φ → ProvGL ψ
  | nec {φ} : ProvGL φ → ProvGL (.box φ)

/-- Finite irreflexive transitive Kripke frame (`GL` frame). -/
structure KFrame where
  W : Type
  [fintype : Fintype W]
  [decEq : DecidableEq W]
  R : W → W → Prop
  [decR : DecidableRel R]
  irrefl : ∀ w, ¬ R w w
  trans : ∀ u v w, R u v → R v w → R u w

attribute [instance] KFrame.fintype KFrame.decEq KFrame.decR

/-- Standard Kripke forcing on a `GL` frame. -/
def forces (F : KFrame) (V : F.W → ℕ → Prop) : F.W → ModalForm → Prop
  | w, .atom n => V w n
  | _, .bot => False
  | w, .imp φ ψ => forces F V w φ → forces F V w ψ
  | w, .box φ => ∀ u, F.R w u → forces F V u φ

/-- Strict cardinality drop of successor sets along `F.R`, proving converse well-foundedness. -/
theorem succ_card_lt (F : KFrame) {u v : F.W} (h : F.R u v) :
    (Finset.univ.filter (fun w => F.R v w)).card <
      (Finset.univ.filter (fun w => F.R u w)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact F.trans u v w h hw
  · intro heq
    have hv : v ∈ Finset.univ.filter (fun w => F.R u w) := by simp [h]
    rw [← heq, Finset.mem_filter] at hv
    exact F.irrefl v hv.2

/-- Converse well-foundedness of every finite irreflexive transitive Kripke frame. -/
theorem kframe_converse_wf (F : KFrame) : WellFounded (fun v u => F.R u v) := by
  refine InvImage.wf (fun w : F.W => (Finset.univ.filter (fun x => F.R w x)).card)
    Nat.lt_wfRel.wf |> fun h => Subrelation.wf ?_ h
  intro v u huv
  exact succ_card_lt F huv

theorem forces_of_taut (F : KFrame) (V : F.W → ℕ → Prop) (w : F.W) {φ : ModalForm}
    (ht : IsModalTaut φ) : forces F V w φ := by
  classical
  let v : ModalForm → Bool := fun ψ => decide (forces F V w ψ)
  have hiff : ∀ ψ, modalBoolEval v ψ = true ↔ forces F V w ψ := by
    intro ψ
    induction ψ with
    | atom n => exact decide_eq_true_iff
    | bot => simp [modalBoolEval, forces]
    | imp α β ih₁ ih₂ =>
      simp only [modalBoolEval, Bool.or_eq_true, Bool.not_eq_true', forces]
      rw [← ih₁, ← ih₂]
      cases modalBoolEval v α <;> cases modalBoolEval v β <;> simp
    | box α => exact decide_eq_true_iff
  exact (hiff φ).mp (ht v)

/-- **Kripke Soundness of `GL`** on all finite irreflexive transitive frames. -/
theorem gl_sound {φ : ModalForm} (h : ProvGL φ) :
    ∀ (F : KFrame) (V : F.W → ℕ → Prop) (w : F.W), forces F V w φ := by
  induction h with
  | taut ht => exact fun F V w => forces_of_taut F V w ht
  | axK φ ψ =>
    intro F V w hImp hφ u hu
    exact hImp u hu (hφ u hu)
  | axL φ =>
    intro F V w hBox
    suffices ∀ u, F.R w u → forces F V u φ from this
    intro u
    induction u using (kframe_converse_wf F).induction with
    | h u ih =>
      intro hwu
      apply hBox u hwu
      intro v huv
      exact ih v huv (F.trans w u v hwu huv)
  | mp _ _ ih₁ ih₂ => exact fun F V w => ih₁ F V w (ih₂ F V w)
  | nec _ ih => exact fun F V w u _ => ih F V u

/-- Standard Axiom 4 (`□A → □□A`) is derivable in `GL`. -/
theorem gl_axiom4 (A : ModalForm) : ProvGL (.imp (.box A) (.box (.box A))) := by
  let B := ModalForm.and A (.box A)
  have h_imp1 : ProvGL (.imp A (.imp (.box B) B)) := by
    have hBA : ProvGL (.imp B A) := .taut (by
      intro v
      simp only [B, ModalForm.and, ModalForm.neg, modalBoolEval]
      cases modalBoolEval v A <;> cases v (.box A) <;> rfl)
    have hBoxBA : ProvGL (.imp (.box B) (.box A)) := .mp (.axK B A) (.nec hBA)
    have hProp : ProvGL (.imp (.imp (.box B) (.box A)) (.imp A (.imp (.box B) B))) := .taut (by
      intro v
      simp only [B, ModalForm.and, ModalForm.neg, modalBoolEval]
      cases modalBoolEval v A <;> cases v (.box A) <;>
        cases v (((A.imp (A.box.imp .bot)).imp .bot).box) <;> rfl)
    exact .mp hProp hBoxBA
  have h_box1 : ProvGL (.imp (.box A) (.box (.imp (.box B) B))) :=
    .mp (.axK _ _) (.nec h_imp1)
  have h_lob : ProvGL (.imp (.box (.imp (.box B) B)) (.box B)) := .axL B
  have h_b2 : ProvGL (.imp B (.box A)) := .taut (by
    intro v
    simp only [B, ModalForm.and, ModalForm.neg, modalBoolEval]
    cases modalBoolEval v A <;> cases v (.box A) <;> rfl)
  have h_box2 : ProvGL (.imp (.box B) (.box (.box A))) := .mp (.axK _ _) (.nec h_b2)
  have h_chain : ProvGL (.imp (.imp (.box A) (.box (.imp (.box B) B)))
      (.imp (.imp (.box (.imp (.box B) B)) (.box B))
        (.imp (.imp (.box B) (.box (.box A))) (.imp (.box A) (.box (.box A)))))) := .taut (by
    intro v
    simp only [modalBoolEval]
    cases v (.box A) <;> cases v (.box (.imp (.box B) B)) <;>
      cases v (.box B) <;> cases v (.box (.box A)) <;> rfl)
  exact .mp (.mp (.mp h_chain h_box1) h_lob) h_box2

/-- Canonical strict chain frame on `Fin n` with `i < j`. -/
def chainFrame (n : ℕ) : KFrame where
  W := Fin n
  R i j := i.val < j.val
  irrefl i := Nat.lt_irrefl i.val
  trans _ _ _ := Nat.lt_trans

/-- Canonical 3-world branching frame `{0, 1, 2}` with `0 R 1` and `0 R 2`. -/
def branchFrame : KFrame where
  W := Fin 3
  R i j := i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)
  irrefl i h := by omega
  trans u v w huv hvw := by omega

/-- The five refutation / linearity benchmark formulas and the depth-2 height-3 witness. -/
def phi1 : ModalForm := .box (neg (.box .bot))
def phi2 : ModalForm := .box (.imp (.box (.atom 0)) (.atom 0))
def phi3 : ModalForm := .imp (.box (.box (.atom 0))) (.box (.atom 0))
def phi4 : ModalForm := .box (.imp (.box (.atom 0)) (neg (.box (neg (.atom 0)))))
def phi5 : ModalForm :=
  or (.box (.imp (.box (.atom 0)) (.atom 1))) (.box (.imp (.box (.atom 1)) (.atom 0)))
def psi_h3 : ModalForm :=
  neg (and (.atom 1)
    (and (dia (.atom 2))
      (and (.box (.imp (.atom 2) (dia (.atom 3))))
           (.box (.imp (.atom 3) (dia top))))))

theorem not_GL_phi1 : ¬ ProvGL phi1 := by
  intro h
  have hf := gl_sound h (chainFrame 2) (fun _ _ => False) ⟨0, by omega⟩
  have h1 : forces (chainFrame 2) (fun _ _ => False) ⟨1, by omega⟩ (neg (.box .bot)) :=
    hf ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega)
  exact h1 (fun u hu => by change 1 < u.val at hu; omega)

theorem not_GL_phi2 : ¬ ProvGL phi2 := by
  intro h
  have hf := gl_sound h (chainFrame 2) (fun _ _ => False) ⟨0, by omega⟩
  have h1 := hf ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega)
  exact h1 (fun u hu => by change 1 < u.val at hu; omega)

theorem not_GL_phi3 : ¬ ProvGL phi3 := by
  intro h
  let V : Fin 3 → ℕ → Prop := fun w _ => w.val = 2
  have hf := gl_sound h (chainFrame 3) V ⟨0, by omega⟩
  have hbb : forces (chainFrame 3) V ⟨0, by omega⟩ (.box (.box (.atom 0))) := by
    intro u hu v hv
    change 0 < u.val at hu
    change u.val < v.val at hv
    show v.val = 2
    omega
  have hb := hf hbb ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega)
  simp [V, forces] at hb

theorem not_GL_phi4 : ¬ ProvGL phi4 := by
  intro h
  have hf := gl_sound h (chainFrame 2) (fun _ _ => False) ⟨0, by omega⟩
  have h1 := hf ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega)
  exact h1 (fun u hu => by change 1 < u.val at hu; omega)
    (fun u hu => by change 1 < u.val at hu; omega)

theorem not_GL_phi5 : ¬ ProvGL phi5 := by
  intro h
  let V : Fin 3 → ℕ → Prop := fun w n => (w.val = 1 ∧ n = 0) ∨ (w.val = 2 ∧ n = 1)
  have hf := gl_sound h branchFrame V ⟨0, by omega⟩
  have hNotA : ¬ forces branchFrame V ⟨0, by omega⟩ (.box (.imp (.box (.atom 0)) (.atom 1))) := by
    intro hA
    have h1 := hA ⟨1, by omega⟩ (show (0 : ℕ) = 0 ∧ (1 = 1 ∨ 1 = 2) by omega)
    have hbox : forces branchFrame V ⟨1, by omega⟩ (.box (.atom 0)) := fun u hu => by
      simp [branchFrame] at hu
    have hv := h1 hbox
    simp [V, forces] at hv
  have hB := hf hNotA
  have h2 := hB ⟨2, by omega⟩ (show (0 : ℕ) = 0 ∧ (2 = 1 ∨ 2 = 2) by omega)
  have hbox2 : forces branchFrame V ⟨2, by omega⟩ (.box (.atom 1)) := fun u hu => by
    simp [branchFrame] at hu
  have hv2 := h2 hbox2
  simp [V, forces] at hv2

/-- `psi_h3` has modal depth 2. -/
theorem depth_psi_h3 : psi_h3.depth = 2 := by
  decide

/-- `psi_h3` is unprovable in `GL` (falsified on the 4-world chain of height 3). -/
theorem not_GL_psi_h3 : ¬ ProvGL psi_h3 := by
  intro h
  let V : Fin 4 → ℕ → Prop := fun w n =>
    (w.val = 0 ∧ n = 1) ∨ (w.val = 1 ∧ n = 2) ∨ (w.val = 2 ∧ n = 3)
  have hf := gl_sound h (chainFrame 4) V ⟨0, by omega⟩
  apply hf
  intro hConj
  apply hConj (by simp [V, forces])
  intro h2
  apply h2 (by
    intro hBox; apply hBox ⟨1, by omega⟩ (show (0 : ℕ) < 1 by omega); simp [V, forces])
  intro h3
  apply h3 (by
    intro u hu hU2 hBox3
    have hu1 : u.val = 1 := by simp [V, forces] at hU2; exact hU2
    apply hBox3 ⟨2, by omega⟩ (show u.val < 2 by omega)
    simp [V, forces])
  intro u hu hU3 hBoxTop
  have hu2 : u.val = 2 := by simp [V, forces] at hU3; exact hU3
  exact hBoxTop ⟨3, by omega⟩ (show u.val < 3 by omega) (fun h => h)

/-- Yet `psi_h3` holds on EVERY finite irreflexive transitive frame of height ≤ 2
    (no 3-step chain `w R u R v R z`). -/
theorem psi_h3_valid_on_height_le_2 (F : KFrame)
    (hH2 : ∀ w u v z : F.W, F.R w u → F.R u v → ¬ F.R v z)
    (V : F.W → ℕ → Prop) (w : F.W) : forces F V w psi_h3 := by
  have extractAnd : ∀ {A B : ModalForm} {x : F.W},
      forces F V x (and A B) → forces F V x A ∧ forces F V x B := by
    intro A B x hAB
    constructor
    · by_contra hA; exact hAB (fun ha => (hA ha).elim)
    · by_contra hB; exact hAB (fun _ hb => hB hb)
  have extractDia : ∀ {A : ModalForm} {x : F.W},
      forces F V x (dia A) → ∃ y, F.R x y ∧ forces F V y A := by
    intro A x hD
    by_contra hNo
    push Not at hNo
    exact hD (fun y hxy hAy => hNo y hxy hAy)
  intro hAll
  rcases extractAnd hAll with ⟨_, hRest1⟩
  rcases extractAnd hRest1 with ⟨hDia2, hRest2⟩
  rcases extractAnd hRest2 with ⟨hBox23, hBox3T⟩
  rcases extractDia hDia2 with ⟨u, hwu, hu2⟩
  rcases extractDia (hBox23 u hwu hu2) with ⟨v, huv, hv3⟩
  rcases extractDia (hBox3T v (F.trans w u v hwu huv) hv3) with ⟨z, hvz, _⟩
  exact hH2 w u v z hwu huv hvz

/-! ### Two-Scale Reflection–Löb Kripke Semantics (`TwoScaleFrame`) -/

/-- A two-scale graded Kripke frame `(W, R₀, R₁)` modeling a small budget `□₀` and a large
    budget `□₁` simultaneously satisfying monotonicity (`R₁ ⊆ R₀`), local reflection
    (`ran(R₁) ⊆ Refl(R₀)`), inner necessitation (`R₁ ∘ R₀ ⊆ R₀`), and bounded Löb (`R₁` finite
    irreflexive transitive). -/
structure TwoScaleFrame extends KFrame where
  R₀ : W → W → Prop
  sub : ∀ u v, R u v → R₀ u v
  refl_ran : ∀ u v, R u v → R₀ v v
  comp_sub : ∀ u v w, R u v → R₀ v w → R₀ u w

/-- Canonical two-scale frame induced by any `GL` frame `F`:
    `R₁ = F.R`, while `R₀` adds self-loops on every world in `ran(F.R)`.
    At any root `r` of in-degree 0 (`∀ x, ¬ F.R x r`), `R₀ r v ↔ F.R r v`. -/
def canonicalTwoScale (F : KFrame) : TwoScaleFrame where
  toKFrame := F
  R₀ u v := F.R u v ∨ (u = v ∧ ∃ x, F.R x v)
  sub _ _ h := Or.inl h
  refl_ran u v huv := Or.inr ⟨rfl, u, huv⟩
  comp_sub u v w huv hvw := by
    rcases hvw with hvw | ⟨rfl, _⟩
    · exact Or.inl (F.trans u v w huv hvw)
    · exact Or.inl huv

/-- Polarized two-scale forcing `pol₂`: positive boxes read `R₁ = TF.R` (large budget),
    negative boxes read `R₀` (small budget). -/
def forcesPol (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) : Bool → TF.W → ModalForm → Prop
  | _, w, .atom n => V w n
  | _, _, .bot => False
  | pos, w, .imp φ ψ => forcesPol TF V (!pos) w φ → forcesPol TF V pos w ψ
  | true, w, .box φ => ∀ u, TF.R w u → forcesPol TF V true u φ
  | false, w, .box φ => ∀ u, TF.R₀ w u → forcesPol TF V false u φ

/-- Forcing in negative polarity implies forcing in positive polarity since `R ⊆ R₀`. -/
theorem forcesPol_mono (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) :
    ∀ φ w, forcesPol TF V false w φ → forcesPol TF V true w φ := by
  intro φ
  induction φ with
  | atom _ => intro _ h; exact h
  | bot => intro _ h; exact h
  | imp α β ih₁ ih₂ =>
    intro w h ha
    exact ih₂ w (h (ih₁ w ha))
  | box α ih =>
    intro w h u hu
    exact ih u (h u (TF.sub w u hu))

/-- All four Question 8.2 refutation formulas are valid under `pol₂` on EVERY `TwoScaleFrame`. -/
theorem twoScale_valid_phi1 (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (w : TF.W) :
    forcesPol TF V true w phi1 := by
  intro u hu hBoxBot
  exact hBoxBot u (TF.refl_ran w u hu)

theorem twoScale_valid_phi2 (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (w : TF.W) :
    forcesPol TF V true w phi2 := by
  intro u hu hBoxP
  exact hBoxP u (TF.refl_ran w u hu)

theorem twoScale_valid_phi3 (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (w : TF.W) :
    forcesPol TF V true w phi3 := by
  intro hBB u hu
  exact hBB u (TF.sub w u hu) u (TF.refl_ran w u hu)

theorem twoScale_valid_phi4 (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (w : TF.W) :
    forcesPol TF V true w phi4 := by
  intro u hu hBP hBNP
  exact hBNP u (TF.refl_ran w u hu) (hBP u (TF.refl_ran w u hu))

/-- Bounded Löb `□₀(□₁ A → A) → □₁ A` holds on EVERY `TwoScaleFrame` (even with `pol₂`
    inside `A`). -/
theorem twoScale_valid_bounded_lob (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop)
    (A : ModalForm) (w : TF.W) :
    forcesPol TF V true w (.imp (.box (.imp (.box A) A)) (.box A)) := by
  intro hHyp u
  induction u using (kframe_converse_wf TF.toKFrame).induction with
  | h u ih =>
    intro hwu
    have hu := hHyp u (TF.sub w u hwu)
    apply forcesPol_mono TF V A u
    apply hu
    intro v huv
    exact ih v huv (TF.trans w u v hwu huv)

/-- Ordinary forcing for `R` lies between negative and positive polarized forcing. -/
theorem twoScale_sandwich (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (φ : ModalForm) :
    ∀ w, (forcesPol TF V false w φ → forces TF.toKFrame V w φ) ∧
         (forces TF.toKFrame V w φ → forcesPol TF V true w φ) := by
  induction φ with
  | atom _ => intro _; exact ⟨id, id⟩
  | bot => intro _; exact ⟨id, id⟩
  | imp α β ih₁ ih₂ =>
    intro w
    refine ⟨fun h ha => (ih₂ w).1 (h ((ih₁ w).2 ha)),
            fun h ha => (ih₂ w).2 (h ((ih₁ w).1 ha))⟩
  | box α ih =>
    intro w
    refine ⟨fun h u hu => (ih u).1 (h u (TF.sub w u hu)),
            fun h u hu => (ih u).2 (h u hu)⟩

/-- **Two-Scale Soundness of `GL`:** Every `GL` theorem is valid under `pol₂` on every
    `TwoScaleFrame` (unifying `MAIS-O19` and `MAIS-O22` in 3 lines!). -/
theorem twoScale_sound_GL {φ : ModalForm} (h : ProvGL φ)
    (TF : TwoScaleFrame) (V : TF.W → ℕ → Prop) (w : TF.W) :
    forcesPol TF V true w φ :=
  (twoScale_sandwich TF V φ w).2 (gl_sound h TF.toKFrame V w)

/-- **Exact Semantic Boundary of `N_{≥2}(φ) = ∅`:**
    On `canonicalTwoScale F` at a root `r` of in-degree 0 (`∀ x, ¬ F.R x r`), whenever
    `φ` has no nested negative boxes (`hasNestedNeg false true φ = false`), polarized
    two-scale forcing coincides identically with standard `GL` forcing! -/
theorem no_nested_neg_iff (F : KFrame) (V : F.W → ℕ → Prop) (r : F.W)
    (hRoot : ∀ x, ¬ F.R x r) :
    ∀ (φ : ModalForm) (inBox pos : Bool) (w : F.W),
      (inBox = false → w = r) →
      hasNestedNeg inBox pos φ = false →
      (forcesPol (canonicalTwoScale F) V pos w φ ↔ forces F V w φ) := by
  intro φ
  induction φ with
  | atom _ => intro _ _ _ _ _; exact Iff.rfl
  | bot => intro _ _ _ _ _; exact Iff.rfl
  | imp α β ih₁ ih₂ =>
    intro inBox pos w hw hnn
    simp only [hasNestedNeg, Bool.or_eq_false_iff] at hnn
    have h₁ := ih₁ inBox (!pos) w hw hnn.1
    have h₂ := ih₂ inBox pos w hw hnn.2
    simp only [forcesPol, forces]
    exact ⟨fun h ha => h₂.mp (h (h₁.mpr ha)), fun h ha => h₂.mpr (h (h₁.mp ha))⟩
  | box α ih =>
    intro inBox pos w hw hnn
    simp only [hasNestedNeg, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnn
    cases pos with
    | true =>
      simp only [forcesPol, forces]
      constructor
      · intro h u hu
        exact (ih true true u (by simp) hnn.2).mp (h u hu)
      · intro h u hu
        exact (ih true true u (by simp) hnn.2).mpr (h u hu)
    | false =>
      have hin : inBox = false := by
        cases inBox
        · rfl
        · simp at hnn
      have hwr : w = r := hw hin
      subst hwr
      simp only [forcesPol, forces, canonicalTwoScale]
      constructor
      · intro h u hu
        exact (ih true false u (by simp) hnn.2).mp (h u (Or.inl hu))
      · intro h u hu
        rcases hu with hu | ⟨rfl, x, hxr⟩
        · exact (ih true false u (by simp) hnn.2).mpr (h u hu)
        · exact (hRoot x hxr).elim

end KripkeGL

/-! ## Pillar 3: Refutation of Question 8.2, Conditional MP Non-Closure, and Harmonization Disjointness -/

namespace RefutationAndDichotomy

open KripkeGL KripkeGL.ModalForm

/-- Interface for polynomial-budget deductions. The local reflection, notice and
    combination hypotheses are distinct. The PA construction in §2 establishes
    reflection; the letterless counterexample does not use polynomial notice. -/
structure BoundedArith where
  A : Type
  bot : A
  imp : A → A → A
  /-- `box f p` represents `□_{f(k)} p(k)`. -/
  box : (ℕ → ℕ) → A → A
  /-- Tail provability `S ⊢ ∀ k > k̂, φ(k)` for some standard `k̂`. -/
  TailThm : A → Prop
  /-- Polynomial expansion degree `d ≥ 1` (`E(m) ≤ m^d`). -/
  expDeg : ℕ
  expDeg_pos : 1 ≤ expDeg
  /-- Uniform reflection degree multiplier `refMul ≥ 1` (`1` for `PA_bin`, `2` for plain `PA`). -/
  refMul : ℕ
  refMul_pos : 1 ≤ refMul
  /-- Propositional tautologies / Modus Ponens in tail provability. -/
  mp : ∀ {p q}, TailThm (imp p q) → TailThm p → TailThm q
  taut_k : ∀ p q, TailThm (imp p (imp q p))
  taut_s : ∀ p q r, TailThm (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  taut_dne : ∀ p, TailThm (imp (imp (imp p bot) bot) p)
  /-- Enlarge a monomial budget using an exponent comparison. -/
  enlarge : ∀ {i j : ℕ} {p}, i ≤ j →
    TailThm (imp (box (fun k => k ^ i) p) (box (fun k => k ^ j) p))
  /-- Uniform implication distribution on power budgets. -/
  impDist : ∃ c : ℕ, ∀ (i j : ℕ) (p q : A),
    TailThm (imp (box (fun k => k ^ i) (imp p q)) (imp (box (fun k => k ^ j) p)
      (box (fun k => k ^ i + k ^ j + c) q)))
  /-- Enlarge a sum of powers and a constant using its eventual comparison. -/
  enlargeSum : ∀ {i j c m : ℕ} {p}, (∃ K, ∀ k : ℕ, k > K → k ^ i + k ^ j + c ≤ k ^ m) →
    TailThm (imp (box (fun k => k ^ i + k ^ j + c) p) (box (fun k => k ^ m) p))
  /-- Uniform bounded inner necessitation at polynomial scale: `□_{k^i} p → □_{k^{d·i}} □_{k^i} p`. -/
  noticePoly : ∀ (i : ℕ) (p : A), 1 ≤ i →
    TailThm (imp (box (fun k => k ^ i) p) (box (fun k => k ^ (expDeg * i)) (box (fun k => k ^ i) p)))
  /-- Uniform Combine rule (quantifier distribution + implication distribution):
      from `S ⊢* p → q` infer `S ⊢* □_{k^i} p → □_{k^{i+1}} q`. -/
  combine1 : ∀ {i : ℕ} {p q : A}, 1 ≤ i → TailThm (imp p q) →
    TailThm (imp (box (fun k => k ^ i) p) (box (fun k => k ^ (i + 1)) q))
  /-- Uniform Combine for 2 premises: `S ⊢* (p → q → r)` implies
      `S ⊢* □_{k^i} p → □_{k^i} q → □_{k^{i+1}} r`. -/
  combine2 : ∀ {i : ℕ} {p q r : A}, 1 ≤ i → TailThm (imp p (imp q r)) →
    TailThm (imp (box (fun k => k ^ i) p)
      (imp (box (fun k => k ^ i) q) (box (fun k => k ^ (i + 1)) r)))
  /-- Reflection hypothesis. The concrete arithmetic argument is in §2 of the note:
      for every `p` and `c₂ ≥ 1`, `c₁ ≥ refMul * c₂ + 1` gives `S ⊢* □_{k^{c₁}}(□_{k^{c₂}} p → p)`. -/
  localRefl : ∀ (p : A) (c₁ c₂ : ℕ), 1 ≤ c₂ → refMul * c₂ + 1 ≤ c₁ →
    TailThm (box (fun k => k ^ c₁) (imp (box (fun k => k ^ c₂) p) p))
  /-- Consistency at each power budget. -/
  consistent : ∀ i : ℕ, ¬ TailThm (box (fun k => k ^ i) bot)
  /-- Parametric Parikh fixed point for monomials. -/
  parikh : ∀ i : ℕ, ∃ Y : A,
    TailThm (imp Y (imp (box (fun k => k ^ i) Y) bot)) ∧
    TailThm (imp (imp (box (fun k => k ^ i) Y) bot) Y)

namespace BoundedArith

def negA (S : BoundedArith) (p : S.A) : S.A := S.imp p S.bot

/-- Helper: propositional transitivity in `S.TailThm`. -/
theorem transA (S : BoundedArith) {p q r : S.A}
    (h₁ : S.TailThm (S.imp p q)) (h₂ : S.TailThm (S.imp q r)) :
    S.TailThm (S.imp p r) := by
  have h3 : S.TailThm (S.imp p (S.imp q r)) := S.mp (S.taut_k _ _) h₂
  exact S.mp (S.mp (S.taut_s p q r) h3) h₁

/-- Helper: propositional contraposition `(p → q) → (¬q → ¬p)` in `S.TailThm`. -/
theorem contraposA (S : BoundedArith) {p q : S.A} (h : S.TailThm (S.imp p q)) :
    S.TailThm (S.imp (S.negA q) (S.negA p)) := by
  -- From `p → q`, deduce `(q → ⊥) → (p → ⊥)` via `S` and `K`.
  have h1 : S.TailThm (S.imp (S.imp q S.bot) (S.imp p (S.imp q S.bot))) :=
    S.taut_k (S.imp q S.bot) p
  have h2 : S.TailThm (S.imp (S.imp p (S.imp q S.bot)) (S.imp (S.imp p q) (S.imp p S.bot))) :=
    S.taut_s p q S.bot
  have h3 : S.TailThm (S.imp (S.imp q S.bot) (S.imp (S.imp p q) (S.imp p S.bot))) :=
    S.transA h1 h2
  have h4 : S.TailThm (S.imp (S.imp q S.bot) (S.imp p q)) := S.mp (S.taut_k _ _) h
  exact S.mp (S.mp (S.taut_s (S.imp q S.bot) (S.imp p q) (S.imp p S.bot)) h3) h4

/-- Helper: polynomial dominance `k^a + k^b + c ≤ k^m` for `m ≥ max a b + 1` and large `k`. -/
theorem poly_add_dom (a b c m : ℕ) (h1 : a + 1 ≤ m) (h2 : b + 1 ≤ m) :
    ∃ K : ℕ, ∀ k > K, k ^ a + k ^ b + c ≤ k ^ m := by
  refine ⟨max 2 (c + 2), fun k hk => ?_⟩
  have hk3 : 3 ≤ k := by omega
  by_cases hm1 : m = 1
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0 hm1
    simp only [pow_zero, pow_one]
    omega
  · have hm2 : 1 ≤ m - 1 := by omega
    have ha' : k ^ a ≤ k ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hb' : k ^ b ≤ k ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hc' : c ≤ k ^ (m - 1) := by
      have hk1 : k ≤ k ^ (m - 1) := le_self_pow₀ (by omega) (by omega)
      omega
    have hstep : k ^ (m - 1) * 3 ≤ k ^ (m - 1) * k := Nat.mul_le_mul_left _ hk3
    have hpow : k ^ (m - 1) * k = k ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega

/-- **Theorem 2A(1) (Refutation of Question 8.2 via `φ₁ = □¬□⊥`):**
    `S ⊢* □_{k^{c₁}} ¬□_{k^{c₂}} ⊥` for all `c₂ ≥ 1`, `c₁ ≥ refMul * c₂ + 1`. -/
theorem refute_Q82_phi1 (S : BoundedArith) (c₁ c₂ : ℕ)
    (hc₂ : 1 ≤ c₂) (hc₁ : S.refMul * c₂ + 1 ≤ c₁) :
    S.TailThm (S.box (fun k => k ^ c₁) (S.negA (S.box (fun k => k ^ c₂) S.bot))) :=
  S.localRefl S.bot c₁ c₂ hc₂ hc₁

/-- **Theorem 2A(2) (Refutation of Question 8.2 via `φ₂ = □(□p → p)`):** -/
theorem refute_Q82_phi2 (S : BoundedArith) (p : S.A) (c₁ c₂ : ℕ)
    (hc₂ : 1 ≤ c₂) (hc₁ : S.refMul * c₂ + 1 ≤ c₁) :
    S.TailThm (S.box (fun k => k ^ c₁) (S.imp (S.box (fun k => k ^ c₂) p) p)) :=
  S.localRefl p c₁ c₂ hc₂ hc₁

/-- **Theorem 2A(3) (Refutation of Question 8.2 via `φ₃ = □□p → □p`):**
    For every `p` and `c₁, c₂ ≥ 1`, `c₃ ≥ max c₁ (refMul * c₂ + 1) + 1` gives
    `S ⊢* □_{k^{c₁}} □_{k^{c₂}} p → □_{k^{c₃}} p`. -/
theorem refute_Q82_phi3 (S : BoundedArith) (p : S.A) (c₁ c₂ c₃ : ℕ)
    (hc₂ : 1 ≤ c₂) (h₃₁ : c₁ + 1 ≤ c₃) (h₃₂ : S.refMul * c₂ + 2 ≤ c₃) :
    S.TailThm (S.imp (S.box (fun k => k ^ c₁) (S.box (fun k => k ^ c₂) p))
                     (S.box (fun k => k ^ c₃) p)) := by
  let b₀ := S.refMul * c₂ + 1
  have hRefl := S.localRefl p b₀ c₂ hc₂ le_rfl
  rcases S.impDist with ⟨cDist, hDist⟩
  have h1 := S.mp (hDist b₀ c₁ (S.box (fun k => k ^ c₂) p) p) hRefl
  have hDom := poly_add_dom b₀ c₁ cDist c₃ (by omega) h₃₁
  exact S.transA h1 (S.enlargeSum hDom)

/-- **Theorem 2A(4) (Refutation of Question 8.2 via `φ₄ = □(□p → ¬□¬p)`):**
    For every `p`, `c₂, c₃ ≥ 1`, and `c₁ ≥ refMul * max c₂ c₃ + 2`,
    `S ⊢* □_{k^{c₁}}(□_{k^{c₂}} p → ¬□_{k^{c₃}} ¬p)`. -/
theorem refute_Q82_phi4 (S : BoundedArith) (p : S.A) (c₁ c₂ c₃ : ℕ)
    (hc₂ : 1 ≤ c₂) (_hc₃ : 1 ≤ c₃) (hc₁ : S.refMul * max c₂ c₃ + 2 ≤ c₁) :
    S.TailThm (S.box (fun k => k ^ c₁)
      (S.imp (S.box (fun k => k ^ c₂) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))) := by
  let m := max c₂ c₃
  have hm : 1 ≤ m := le_trans hc₂ (le_max_left c₂ c₃)
  let b := S.refMul * m + 1
  have hb : 1 ≤ b := by have := S.refMul_pos; omega
  have hRp := S.localRefl p b m hm le_rfl
  have hRnp := S.localRefl (S.negA p) b m hm le_rfl
  -- Propositional tautology: `(A → p) → (B → ¬p) → (A → ¬B)` where `A = □_m p`, `B = □_m ¬p`.
  have hProp : S.TailThm (S.imp (S.imp (S.box (fun k => k ^ m) p) p)
      (S.imp (S.imp (S.box (fun k => k ^ m) (S.negA p)) (S.negA p))
        (S.imp (S.box (fun k => k ^ m) p) (S.negA (S.box (fun k => k ^ m) (S.negA p)))))) := by
    -- Build `(A → p) → ((B → (p → ⊥)) → (A → (B → ⊥)))` from `S` and `K`:
    let A := S.box (fun k => k ^ m) p
    let B := S.box (fun k => k ^ m) (S.negA p)
    have hComp : ∀ (X Y Z W : S.A),
        S.TailThm (S.imp (S.imp X Y) (S.imp (S.imp Z (S.imp Y W)) (S.imp X (S.imp Z W)))) := by
      intro X Y Z W
      have combB : ∀ (P Q R : S.A),
          S.TailThm (S.imp (S.imp Q R) (S.imp (S.imp P Q) (S.imp P R))) := by
        intro P Q R
        exact S.transA (S.taut_k (S.imp Q R) P) (S.taut_s P Q R)
      -- First: `(Z → (Y → W)) → (Z → ((X → Y) → (X → W)))` via `combB`:
      have hA1 : S.TailThm (S.imp (S.imp Z (S.imp Y W))
          (S.imp Z (S.imp (S.imp X Y) (S.imp X W)))) :=
        S.mp (combB Z (S.imp Y W) (S.imp (S.imp X Y) (S.imp X W))) (combB X Y W)
      -- Combinator C (`flip`): `(P → Q → R) → (Q → P → R)` in 3 lines via `S` and `B`:
      have combC : ∀ (P Q R : S.A),
          S.TailThm (S.imp (S.imp P (S.imp Q R)) (S.imp Q (S.imp P R))) := by
        intro P Q R
        have hB := combB Q (S.imp P Q) (S.imp P R)
        have hStep := S.mp (S.mp (S.taut_s _ _ _) hB) (S.mp (S.taut_k _ _) (S.taut_k Q P))
        exact S.transA (S.taut_s P Q R) hStep
      -- Use `combC` on `hA1`:
      have hA2 : S.TailThm (S.imp (S.imp Z (S.imp Y W))
          (S.imp (S.imp X Y) (S.imp Z (S.imp X W)))) :=
        S.transA hA1 (combC Z (S.imp X Y) (S.imp X W))
      have hA3 : S.TailThm (S.imp (S.imp Z (S.imp Y W))
          (S.imp (S.imp X Y) (S.imp X (S.imp Z W)))) :=
        S.transA hA2 (S.mp (combB (S.imp X Y) (S.imp Z (S.imp X W)) (S.imp X (S.imp Z W)))
          (combC Z X W))
      exact S.mp (combC (S.imp Z (S.imp Y W)) (S.imp X Y) (S.imp X (S.imp Z W))) hA3
    exact hComp A p B S.bot
  -- Weaken both inner budgets before combining.
  have hMono : S.TailThm (S.imp
      (S.imp (S.box (fun k => k ^ m) p) (S.negA (S.box (fun k => k ^ m) (S.negA p))))
      (S.imp (S.box (fun k => k ^ c₂) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))) := by
    have hm₂ : S.TailThm (S.imp (S.box (fun k => k ^ c₂) p) (S.box (fun k => k ^ m) p)) :=
      S.enlarge (le_max_left c₂ c₃)
    have hm₃ : S.TailThm (S.imp (S.box (fun k => k ^ c₃) (S.negA p))
        (S.box (fun k => k ^ m) (S.negA p))) :=
      S.enlarge (le_max_right c₂ c₃)
    have hcm₃ := S.contraposA hm₃
    -- If `A' → A` (`hm₂`) and `¬B → ¬B'` (`hcm₃`), then `(A → ¬B) → (A' → ¬B')`!
    -- Build directly via `transA` and `taut_s`/`taut_k`:
    have combB : ∀ (P Q R : S.A),
        S.TailThm (S.imp (S.imp Q R) (S.imp (S.imp P Q) (S.imp P R))) :=
      fun P Q R => S.transA (S.taut_k (S.imp Q R) P) (S.taut_s P Q R)
    have h1 := S.mp (combB (S.box (fun k => k ^ m) p)
        (S.negA (S.box (fun k => k ^ m) (S.negA p)))
        (S.negA (S.box (fun k => k ^ c₃) (S.negA p)))) hcm₃
    have h2 : S.TailThm (S.imp (S.imp (S.box (fun k => k ^ m) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))
        (S.imp (S.box (fun k => k ^ c₂) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))) := by
      -- `(A → C) → (A' → C)` from `hm₂ : A' → A`:
      have hStep := S.transA (S.taut_k (S.imp (S.box (fun k => k ^ m) p)
          (S.negA (S.box (fun k => k ^ c₃) (S.negA p)))) (S.box (fun k => k ^ c₂) p))
        (S.taut_s (S.box (fun k => k ^ c₂) p) (S.box (fun k => k ^ m) p)
          (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))
      exact S.mp (S.mp (S.taut_s _ _ _) hStep) (S.mp (S.taut_k _ _) hm₂)
    exact S.transA h1 h2
  -- Fuse the implications to pay for a single use of `combine2`.
  have hFused : S.TailThm (S.imp (S.imp (S.box (fun k => k ^ m) p) p)
      (S.imp (S.imp (S.box (fun k => k ^ m) (S.negA p)) (S.negA p))
        (S.imp (S.box (fun k => k ^ c₂) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p)))))) := by
    have combB : ∀ (P Q R : S.A),
        S.TailThm (S.imp (S.imp Q R) (S.imp (S.imp P Q) (S.imp P R))) :=
      fun P Q R => S.transA (S.taut_k (S.imp Q R) P) (S.taut_s P Q R)
    have hLift := S.mp (combB (S.imp (S.box (fun k => k ^ m) (S.negA p)) (S.negA p))
        (S.imp (S.box (fun k => k ^ m) p) (S.negA (S.box (fun k => k ^ m) (S.negA p))))
        (S.imp (S.box (fun k => k ^ c₂) p) (S.negA (S.box (fun k => k ^ c₃) (S.negA p))))) hMono
    exact S.transA hProp hLift
  have hDone := S.mp (S.mp (S.combine2 hb hFused) hRp) hRnp
  exact S.mp (S.enlarge hc₁) hDone

/-- **Direct 5-Line Bounded Letterless Löb (`φ_L = □¬□⊥ → □⊥ ∈ L_poly(S)`):**
    Under any polynomial expansion degree `d ≥ 1`, taking `a = d*(d+2) + 1`,
    `S ⊢* □_{k^{d+1}} ¬□_{k^a} ⊥ → □_{k^a} ⊥`. -/
theorem letterless_bounded_lob (S : BoundedArith) :
    let d := S.expDeg
    let a := d * (d + 2) + 1
    S.TailThm (S.imp
      (S.box (fun k => k ^ (d + 1)) (S.negA (S.box (fun k => k ^ a) S.bot)))
      (S.box (fun k => k ^ a) S.bot)) := by
  intro d a
  let x := d + 2
  have hx : 1 ≤ x := by omega
  have hdx : 1 ≤ d * x := by have := S.expDeg_pos; nlinarith
  rcases S.parikh x with ⟨Y, hYfwd, hYrev⟩
  -- Step 1: `□_{k^x} Y → □_{k^{d*x}} □_{k^x} Y` (Notice) and `□_{k^x} Y → □_{k^{d*x}} Y` (Enlarge).
  have hNotice : S.TailThm (S.imp (S.box (fun k => k ^ x) Y)
      (S.box (fun k => k ^ (d * x)) (S.box (fun k => k ^ x) Y))) :=
    S.noticePoly x Y hx
  have hEnl : S.TailThm (S.imp (S.box (fun k => k ^ x) Y)
      (S.box (fun k => k ^ (d * x)) Y)) := by
    have hle : x ≤ d * x := by have := S.expDeg_pos; nlinarith
    exact S.enlarge hle
  -- Step 2: Combine `hYfwd : Y → (□_{k^x} Y → ⊥)` at exponent `d*x` to get
  -- `□_{k^{d*x}} Y → □_{k^{d*x}} □_{k^x} Y → □_{k^a} ⊥` (since `a = d*x + 1`).
  have hComb := S.combine2 hdx hYfwd
  -- Apply `hComb` to `hEnl` and `hNotice` via `S`:
  have hY_to_bot : S.TailThm (S.imp (S.box (fun k => k ^ x) Y) (S.box (fun k => k ^ a) S.bot)) :=
    S.mp (S.mp (S.taut_s _ _ _) (S.transA hEnl hComb)) hNotice
  -- Step 3: Contrapose: `¬□_{k^a} ⊥ → ¬□_{k^x} Y`, then compose with `hYrev : ¬□_{k^x} Y → Y`:
  have hCon_to_Y : S.TailThm (S.imp (S.negA (S.box (fun k => k ^ a) S.bot)) Y) :=
    S.transA (S.contraposA hY_to_bot) hYrev
  -- Step 4: Combine at exponent `d + 1` (so `d + 1 + 1 = x`):
  have hBox_to_BoxY : S.TailThm (S.imp
      (S.box (fun k => k ^ (d + 1)) (S.negA (S.box (fun k => k ^ a) S.bot)))
      (S.box (fun k => k ^ x) Y)) :=
    S.combine1 (i := d + 1) (by omega) hCon_to_Y
  -- Step 5: Chain with `hY_to_bot`:
  exact S.transA hBox_to_BoxY hY_to_bot

/-- **Corollary 2B (Conditional Modus Ponens Non-Closure of `L_poly(S)`):**
    Both `φ₁ = □¬□⊥` and `φ_L = φ₁ → □⊥` hold at explicit polynomial schedules in `S`,
    yet their Modus Ponens conclusion `□⊥` fails at EVERY polynomial schedule. -/
theorem mp_nonclosure_under_notice (S : BoundedArith) :
    (∃ c₁ c₂, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧
      S.TailThm (S.box (fun k => k ^ c₁) (S.negA (S.box (fun k => k ^ c₂) S.bot)))) ∧
    (∃ c₁ c₂ c₃, 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
      S.TailThm (S.imp
        (S.box (fun k => k ^ c₁) (S.negA (S.box (fun k => k ^ c₂) S.bot)))
        (S.box (fun k => k ^ c₃) S.bot))) ∧
    (∀ c : ℕ, ¬ S.TailThm (S.box (fun k => k ^ c) S.bot)) := by
  have hd := S.expDeg_pos
  have hr := S.refMul_pos
  refine ⟨⟨S.refMul + 1, 1, by omega, le_rfl, S.refute_Q82_phi1 (S.refMul + 1) 1 le_rfl (by omega)⟩,
    ⟨S.expDeg + 1, S.expDeg * (S.expDeg + 2) + 1, S.expDeg * (S.expDeg + 2) + 1,
      by omega, by omega, by omega, S.letterless_bounded_lob⟩,
    S.consistent⟩

/-- **Harmonization Disjointness Theorem:**
    No polarity-respecting monotone adjustment (`d₁ ≥ c₁`, `d₂ ≤ c₂` for `φ₁ = □⁺¬□⁻⊥`, and
    `d₁' ≤ c₁'`, `d₂' ≥ c₂'` for `φ_L = □⁻¬□⁺⊥ → □⁺⊥`) can reconcile `c₁ ≥ c₂ + 1` with `c₁' ≤ c₂'`. -/
theorem harmonization_disjoint {c₁ c₂ c₁' c₂' d₁ d₂ d₁' d₂' : ℕ}
    (hRefl : c₂ + 1 ≤ c₁) (hLob : c₁' ≤ c₂')
    (hm₁ : c₁ ≤ d₁) (hm₂ : d₂ ≤ c₂) (hm₁' : d₁' ≤ c₁') (hm₂' : c₂' ≤ d₂') :
    ¬ (d₁ = d₁' ∧ d₂ = d₂') := by
  omega

end BoundedArith

end RefutationAndDichotomy

/-! ## Pillar 4: Budget Algebra `BTerm`, Evaluation Bounds (Lemma 1.3), and Refutation of Four Quantifier Repairs (Theorem 2C) -/

namespace QuantifierRepairs

open KripkeGL KripkeGL.ModalForm

/-- The search-free budget algebra `B` of `MAIS-A1` §2.3. -/
inductive BTerm where
  | const (c : ℕ)
  | var
  | lam (u : BTerm)
  | add (u v : BTerm)
  | mul (u v : BTerm)
  | exp2 (u : BTerm)
  | comp (g u : BTerm)
  deriving DecidableEq

namespace BTerm

/-- Number of input-variable occurrences in a `BTerm`. -/
def varOccs : BTerm → ℕ
  | .const _ => 0
  | .var => 1
  | .lam u => varOccs u
  | .add u v => varOccs u + varOccs v
  | .mul u v => varOccs u + varOccs v
  | .exp2 u => varOccs u
  | .comp g u => varOccs g * varOccs u

/-- Standard evaluation of a `BTerm` given a numeral-length function `lamFn`. -/
def eval (lamFn : ℕ → ℕ) : BTerm → ℕ → ℕ
  | .const c, _ => c
  | .var, k => k
  | .lam u, k => lamFn (eval lamFn u k)
  | .add u v, k => eval lamFn u k + eval lamFn v k
  | .mul u v, k => eval lamFn u k * eval lamFn v k
  | .exp2 u, k => 2 ^ (eval lamFn u k)
  | .comp g u, k => eval lamFn g (eval lamFn u k)

/-- Square shorthand in `BTerm`. -/
def sq (u : BTerm) : BTerm := .mul u u

/-- Cube shorthand in `BTerm`. -/
def cube (u : BTerm) : BTerm := .mul u (.mul u u)

/-- A recursive cost expression. Its type records closure in `BTerm`.
    Lemma 1.3 includes costs for composing and splicing proof files. -/
def evalBound (C₀ : ℕ) : BTerm → BTerm
  | .const c => .mul (.const C₀) (.add (.lam (.const c)) (.const 1))
  | .var => .mul (.const C₀) (.lam .var)
  | .lam u => .add (.mul (.const 2) (evalBound C₀ u))
      (.mul (.const C₀) (sq (.add (.lam u) (.const 1))))
  | .add u v => .add (.add (.mul (.const 2) (evalBound C₀ u)) (.mul (.const 2) (evalBound C₀ v)))
      (.mul (.const C₀) (sq (.add (.add (.lam u) (.lam v)) (.const 1))))
  | .mul u v => .add (.add (.mul (.const 2) (evalBound C₀ u)) (.mul (.const 2) (evalBound C₀ v)))
      (.mul (.const C₀) (cube (.add (.add (.lam u) (.lam v)) (.const 1))))
  | .exp2 u => .add (.mul (.const 2) (evalBound C₀ u))
      (.mul (.const C₀) (cube (.add u (.const 2))))
  | .comp g u => .add (.add (.mul (.const (varOccs g + 2)) (evalBound C₀ u))
      (.mul (.const 2) (.comp (evalBound C₀ g) u)))
      (.mul (.const C₀) (sq (.add (.add (.lam u) (.lam (.comp g u))) (.const 1))))

/-- Repaired prover budget `f₃ ∈ B` for `φ₃ = □□p → □p` in Theorem 2C(1)–(2):
    `f₃ = f₁ + C_S · (f₂ + λ(k) + 2)² + Eval_{f₂} + c_S`. -/
def repairBudgetF3 (C₀ C_S c_S : ℕ) (f₁ f₂ : BTerm) : BTerm :=
  .add (.add (.add f₁ (.mul (.const C_S) (sq (.add (.add f₂ (.lam .var)) (.const 2)))))
    (evalBound C₀ f₂)) (.const c_S)

/-- Repaired adversary depth-3 budget `f₅ ∈ B` for `φ₄**` in Theorem 2C(3):
    `f₅ = (f₂ + λ(k) + 2)² + Eval_{f₂}`. -/
def repairBudgetF5 (C₀ : ℕ) (f₂ : BTerm) : BTerm :=
  .add (sq (.add (.add f₂ (.lam .var)) (.const 2))) (evalBound C₀ f₂)

/-- A multiple of the square dominates the linear-logarithmic cost even for constant `f₂`. -/
theorem repair_sq_dominates_nlogn (lamFn : ℕ → ℕ)
    (hUnb : ∀ M, ∃ K, ∀ k > K, M ≤ lamFn k)
    (f₂ : BTerm) (C pLen C_p : ℕ) :
    ∃ K, ∀ k > K,
      let X := eval lamFn f₂ k + lamFn k + 2
      C * (X + pLen) * (Nat.log 2 (X + pLen) + 1) + C_p ≤ (C + 1) * (X * X) := by
  have hlog_half : ∀ n ≥ 16, Nat.log 2 (2 * n) + 1 ≤ n / 2 := by
    intro n hn
    have hlt : 2 * n < 2 ^ (n / 2) := by
      -- Prove by induction on `m = n / 2 ≥ 8`: `4 * m + 2 < 2 ^ m`.
      have haux : ∀ m ≥ 8, 4 * m + 2 < 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          rw [pow_succ]
          omega
      have hm : n / 2 ≥ 8 := by omega
      have h := haux (n / 2) hm
      omega
    have hle : Nat.log 2 (2 * n) < n / 2 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
    omega
  rcases hUnb (max (pLen + 1) (max (C_p + 1) 16)) with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  dsimp only
  set X := eval lamFn f₂ k + lamFn k + 2
  have hlam := hK k hk
  have hXp : pLen ≤ X := by omega
  have hXcp : C_p ≤ X := by omega
  have hX16 : 16 ≤ X := by omega
  have h1 : X + pLen ≤ 2 * X := by omega
  have h2 : Nat.log 2 (X + pLen) + 1 ≤ X / 2 := by
    have hmono : Nat.log 2 (X + pLen) ≤ Nat.log 2 (2 * X) := Nat.log_mono_right h1
    have := hlog_half X hX16
    omega
  have h3 : (X + pLen) * (Nat.log 2 (X + pLen) + 1) ≤ (2 * X) * (X / 2) :=
    Nat.mul_le_mul h1 h2
  have h4 : (2 * X) * (X / 2) ≤ X * X := by
    have : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    calc (2 * X) * (X / 2) = X * (2 * (X / 2)) := by ring
      _ ≤ X * X := Nat.mul_le_mul_left X this
  have h5 : C * (X + pLen) * (Nat.log 2 (X + pLen) + 1) ≤ C * (X * X) := by
    calc C * (X + pLen) * (Nat.log 2 (X + pLen) + 1)
        = C * ((X + pLen) * (Nat.log 2 (X + pLen) + 1)) := by ring
      _ ≤ C * (X * X) := Nat.mul_le_mul_left C (h3.trans h4)
  have h6 : C_p ≤ X * X := by
    have : X ≤ X * X := Nat.le_mul_self X
    omega
  nlinarith

end BTerm

/-- The Axiom 4 instance `φ₄** = □(□p → q) → □□(□p → q)` used in Theorem 2C(3). -/
def phi4StarStar : ModalForm :=
  .imp (.box (.imp (.box (.atom 0)) (.atom 1)))
       (.box (.box (.imp (.box (.atom 0)) (.atom 1))))

/-- `φ₄**` is a theorem of `GL` (instance of Axiom 4 at `A = □p → q`). -/
theorem gl_phi4StarStar : ProvGL phi4StarStar :=
  gl_axiom4 (.imp (.box (.atom 0)) (.atom 1))

/-- Abstract model of standard-model truth / `Δ₁`-decidability for Theorem 2C(3)–(4),
    formalizing why depth-by-depth and height-stratified schedules break Axiom 4. -/
structure StandardBoundedModel where
  A : Type
  imp : A → A → A
  bot : A
  box : (ℕ → ℕ) → A → A
  /-- `ProvAt k p` means `S ⊢ p(k̄)`. -/
  ProvAt : ℕ → A → Prop
  /-- `ProvWithin k m p` means `S ⊢_{≤ m} p(k̄)`. -/
  ProvWithin : ℕ → ℕ → A → Prop
  /-- Consistency at each `k`: never both `S ⊢ p(k̄)` and `S ⊢ ¬p(k̄)`. -/
  consistent : ∀ k p, ¬ (ProvAt k p ∧ ProvAt k (imp p bot))
  /-- Soundness of bounded provability into unbounded provability. -/
  within_to_prov : ∀ k m p, ProvWithin k m p → ProvAt k p
  /-- `Δ₁`-decidability of bounded provability in `S`:
      if `S ⊢_{≤ m} p(k̄)` then `S ⊢ □_m p(k̄)`; otherwise `S ⊢ ¬□_m p(k̄)`. -/
  delta1_true : ∀ k f p, ProvWithin k (f k) p → ProvAt k (box f p)
  delta1_false : ∀ k f p, ¬ ProvWithin k (f k) p → ProvAt k (imp (box f p) bot)
  /-- Propositional modus ponens at `k`. -/
  mpAt : ∀ k {p q}, ProvAt k (imp p q) → ProvAt k p → ProvAt k q
  /-- Short proof of `A → A` fits in `f₁(k) = k` for all sufficiently large `k`. -/
  taut_self_short : ∀ p, ∃ K, ∀ k > K, ProvWithin k k (imp p p)

/-- **Theorem 2C(3).** Use the Parikh witness at the specific chosen budget `f₂`. -/
theorem refute_depth_by_depth_axiom4 (M : StandardBoundedModel)
    (f₂ f₃ f₄ : ℕ → ℕ)
    (diag : ∃ (P : M.A) (f₅ : ℕ → ℕ) (K : ℕ),
      (∀ k, M.ProvAt k (M.imp P (M.imp (M.box f₂ P) M.bot))) ∧
      (∀ k > K, ¬ M.ProvWithin k (f₂ k) P → M.ProvWithin k (f₅ k) P)) :
    ∃ (P q : M.A) (f₅ : ℕ → ℕ) (K : ℕ), ∀ k > K,
      M.ProvAt k (M.box id (M.imp (M.box f₂ P) q)) ∧
      M.ProvAt k (M.imp (M.box f₃ (M.box f₄ (M.imp (M.box f₅ P) q))) M.bot) := by
  rcases diag with ⟨P, f₅, K₁, hP, hWit⟩
  let q := M.box f₂ P
  rcases M.taut_self_short q with ⟨K₂, hTaut⟩
  refine ⟨P, q, f₅, max K₁ K₂, fun k hk => ?_⟩
  have hk₁ : k > K₁ := lt_of_le_of_lt (le_max_left _ _) hk
  have hk₂ : k > K₂ := lt_of_le_of_lt (le_max_right _ _) hk
  constructor
  · -- Antecedent `□_k(□_{f₂} P → □_{f₂} P)` is true because `q → q` is a tautology of length ≤ k.
    exact M.delta1_true k id (M.imp q q) (hTaut k hk₂)
  · -- First show `¬ ProvWithin k (f₂ k) P`:
    have hNotF2 : ¬ M.ProvWithin k (f₂ k) P := by
      intro hYes
      have hProvP := M.within_to_prov k (f₂ k) P hYes
      have hBox := M.delta1_true k f₂ P hYes
      exact M.consistent k (M.box f₂ P) ⟨hBox, M.mpAt k (hP k) hProvP⟩
    -- Next `ProvWithin k (f₅ k) P` by `hWit`:
    have hYesF5 : M.ProvWithin k (f₅ k) P := hWit k hk₁ hNotF2
    -- Therefore `M.imp (M.box f₅ P) q` is unprovable in `S`:
    have hNotImp : ¬ M.ProvAt k (M.imp (M.box f₅ P) q) := by
      intro hImp
      have hBox5 := M.delta1_true k f₅ P hYesF5
      have hq := M.mpAt k hImp hBox5
      have hNotQ := M.delta1_false k f₂ P hNotF2
      exact M.consistent k q ⟨hq, hNotQ⟩
    -- Hence `¬ ProvWithin k (f₄ k) (□_{f₅} P → q)`:
    have hNotBox4 : ¬ M.ProvWithin k (f₄ k) (M.imp (M.box f₅ P) q) :=
      fun h => hNotImp (M.within_to_prov k (f₄ k) _ h)
    -- Hence `S ⊢ ¬□_{f₄}(□_{f₅} P → q)`, so `¬ ProvWithin k (f₃ k) (□_{f₄} …)`:
    have hNotBox3 : ¬ M.ProvWithin k (f₃ k) (M.box f₄ (M.imp (M.box f₅ P) q)) := by
      intro h3
      have hProv4 := M.within_to_prov k (f₃ k) _ h3
      have hRef4 := M.delta1_false k f₄ _ hNotBox4
      exact M.consistent k _ ⟨hProv4, hRef4⟩
    exact M.delta1_false k f₃ _ hNotBox3

/-- **Theorem 2C(4).** The supplied `V` must pay for this specific diagonal witness. -/
theorem refute_height_stratified_axiom4 (M : StandardBoundedModel) (V : ℕ → ℕ)
    (diag : ∃ (Q : M.A) (K : ℕ),
      (∀ k, M.ProvAt k (M.imp Q (M.imp (M.box id (M.box V Q)) M.bot))) ∧
      (∀ k > K, ¬ M.ProvWithin k k (M.box V Q) → M.ProvWithin k (V k) Q)) :
    ∃ (Q : M.A) (K : ℕ), ∀ k > K,
      M.ProvAt k (M.box V Q) ∧ M.ProvAt k (M.imp (M.box id (M.box V Q)) M.bot) := by
  rcases diag with ⟨Q, K, hQ, hWit⟩
  refine ⟨Q, K, fun k hk => ?_⟩
  have hNotK : ¬ M.ProvWithin k k (M.box V Q) := by
    intro hYes
    have hProvBoxV : M.ProvAt k (M.box V Q) := M.within_to_prov k k _ hYes
    -- If `¬ ProvWithin k (V k) Q`, then `S ⊢ ¬□_V Q`, contradicting `hProvBoxV`!
    have hYesV : M.ProvWithin k (V k) Q := by
      by_contra hNoV
      exact M.consistent k (M.box V Q) ⟨hProvBoxV, M.delta1_false k V Q hNoV⟩
    have hProvQ : M.ProvAt k Q := M.within_to_prov k (V k) Q hYesV
    have hProvBoxK : M.ProvAt k (M.box id (M.box V Q)) := M.delta1_true k id (M.box V Q) hYes
    exact M.consistent k (M.box id (M.box V Q)) ⟨hProvBoxK, M.mpAt k (hQ k) hProvQ⟩
  have hYesV : M.ProvWithin k (V k) Q := hWit k hk hNotK
  exact ⟨M.delta1_true k V Q hYesV, M.delta1_false k id (M.box V Q) hNotK⟩

end QuantifierRepairs

/-! ## Pillar 5: Positive Bounded Solovay Completeness Theorems (Theorems 3–4, Corollaries 4A–4B) -/

namespace PositiveSolovay

open KripkeGL KripkeGL.ModalForm

/-! ### Theorem 3: Depth-1 Strong Bounded Solovay Completeness -/

/-- Abstract nonstandard model `M ⊨ S + (L = 1)` for a `Σ₁`-sound theory `S`, witnessing
    unbounded Solovay completeness at modal depth `≤ 1` simultaneously for ALL provably
    unbounded eventually-monotone budget schedules. -/
structure NonstandardSolovayModel (F : KFrame) (V : F.W → ℕ → Prop) (r : F.W) where
  M : Type
  [linOrd : LinearOrder M]
  /-- Every model of arithmetic has no greatest element (`x + 1 > x`). -/
  noTop : ∀ x : M, ∃ y : M, x < y
  /-- Embedding of standard thresholds `k̂ ∈ ℕ` into `M`. -/
  embed : ℕ → M
  /-- Nonstandard truth of a depth-0 (propositional) formula's `k`-independent realization. -/
  holdsProp : ModalForm → Prop
  holdsProp_atom : ∀ n, holdsProp (.atom n) ↔ V r n
  holdsProp_bot : ¬ holdsProp .bot
  holdsProp_imp : ∀ α β, holdsProp (.imp α β) ↔ (holdsProp α → holdsProp β)
  /-- Nonstandard bounded provability `M ⊨ □_b ψ^ρ` for a fixed depth-0 formula `ψ`. -/
  holdsBox : M → ModalForm → Prop
  /-- Solovay transfer for depth-0 interiors:
      - If `r ⊨ □ψ`, then `M ⊨ □ψ^ρ`, witnessed by some proof length `ℓ ∈ M` (above which `□_b ψ^ρ` holds).
      - If `r ⊭ □ψ`, then `M ⊨ ¬□ψ^ρ`, so `□_b ψ^ρ` fails for EVERY `b ∈ M`. -/
  box_true : ∀ ψ, ψ.depth = 0 → forces F V r (.box ψ) →
    ∃ ℓ : M, ∀ b : M, ℓ ≤ b → holdsBox b ψ
  box_false : ∀ ψ, ψ.depth = 0 → ¬ forces F V r (.box ψ) →
    ∀ b : M, ¬ holdsBox b ψ

attribute [instance] NonstandardSolovayModel.linOrd

/-- Schedule-indexed evaluation in `M` at nonstandard element `k* ∈ M`. -/
def evalDepth1 {F : KFrame} {V : F.W → ℕ → Prop} {r : F.W}
    (N : NonstandardSolovayModel F V r) (sched : ModalForm → N.M → N.M) (k : N.M) :
    ModalForm → Prop
  | .atom n => N.holdsProp (.atom n)
  | .bot => N.holdsProp .bot
  | .imp α β => evalDepth1 N sched k α → evalDepth1 N sched k β
  | .box ψ => N.holdsBox (sched (.box ψ) k) ψ

/-- Extract all box subformulas of a modal formula. -/
def boxSubforms : ModalForm → Finset ModalForm
  | .atom _ | .bot => ∅
  | .imp α β => boxSubforms α ∪ boxSubforms β
  | .box ψ => insert (.box ψ) (boxSubforms ψ)

/-- **Theorem 3 (Depth-1 Strong Bounded Solovay Completeness):**
    For EVERY modal formula `φ` of depth `≤ 1` with `r ⊭ φ`, EVERY tuple of provably unbounded
    budgets (`∀ L, ∃ k₀, ∀ k > k₀, L ≤ sched b k`), and EVERY standard threshold `k̂`, there
    exists `k* > embed k̂` in `M` falsifying `φ^{ρ, B}(k*)`! -/
theorem depth1_strong_completeness {F : KFrame} {V : F.W → ℕ → Prop} {r : F.W}
    (N : NonstandardSolovayModel F V r) (φ : ModalForm)
    (hDepth : φ.depth ≤ 1) (hNot : ¬ forces F V r φ)
    (sched : ModalForm → N.M → N.M)
    (hUnb : ∀ b ∈ boxSubforms φ, ∀ L : N.M, ∃ k₀ : N.M, ∀ k : N.M, k₀ < k → L ≤ sched b k)
    (kHat : ℕ) :
    ∃ kStar : N.M, N.embed kHat < kStar ∧ ¬ evalDepth1 N sched kStar φ := by
  classical
  -- Step 1: Collect a single upper bound `L*` above all proof lengths of true depth-1 boxes.
  have hExistL : ∀ (S : Finset ModalForm),
      (∀ b ∈ S, ∃ ψ, b = .box ψ ∧ ψ.depth = 0) →
      ∃ L : N.M, ∀ b ∈ S, ∀ ψ, b = .box ψ → forces F V r (.box ψ) →
        ∀ m : N.M, L ≤ m → N.holdsBox m ψ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      exact ⟨N.embed 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s ha ih =>
      intro hS
      rcases ih (fun b hb => hS b (Finset.mem_insert_of_mem hb)) with ⟨Ls, hLs⟩
      rcases hS a (Finset.mem_insert_self a s) with ⟨ψ₀, rfl, hψ₀⟩
      by_cases hTr : forces F V r (.box ψ₀)
      · rcases N.box_true ψ₀ hψ₀ hTr with ⟨ℓ, hℓ⟩
        refine ⟨max Ls ℓ, fun b hb ψ hbeq hF m hm => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · cases hbeq
          exact hℓ m (le_trans (le_max_right _ _) hm)
        · exact hLs b hbs ψ hbeq hF m (le_trans (le_max_left _ _) hm)
      · refine ⟨Ls, fun b hb ψ hbeq hF m hm => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · cases hbeq; exact (hTr hF).elim
        · exact hLs b hbs ψ hbeq hF m hm
  have hDepth0Empty : ∀ γ : ModalForm, γ.depth = 0 → boxSubforms γ = ∅ := by
    intro γ
    induction γ with
    | atom _ | bot => intro _; rfl
    | imp u v iu iv =>
      intro h0
      simp only [depth] at h0
      have hu0 : u.depth = 0 := by omega
      have hv0 : v.depth = 0 := by omega
      simp [boxSubforms, iu hu0, iv hv0]
    | box _ _ => intro h0; simp [depth] at h0
  have hBoxD0 : ∀ α, α.depth ≤ 1 → ∀ b ∈ boxSubforms α, ∃ ψ, b = .box ψ ∧ ψ.depth = 0 := by
    intro α
    induction α with
    | atom _ | bot => intro _ _ h; simp [boxSubforms] at h
    | imp α β ih₁ ih₂ =>
      intro hd b hb
      simp only [depth, max_le_iff] at hd
      rcases Finset.mem_union.mp hb with h | h
      · exact ih₁ hd.1 b h
      · exact ih₂ hd.2 b h
    | box ψ _ =>
      intro hd b hb
      simp only [depth] at hd
      have hψ0 : ψ.depth = 0 := by omega
      have hEmpty := hDepth0Empty ψ hψ0
      have hEq : b = .box ψ := Finset.mem_singleton.mp (by simpa [boxSubforms, hEmpty] using hb)
      exact ⟨ψ, hEq, hψ0⟩
  rcases hExistL (boxSubforms φ) (hBoxD0 φ hDepth) with ⟨LStar, hLStar⟩
  -- Step 2: Find a single `k₀` above `embed kHat` and above the thresholds for all `b ∈ boxSubforms φ`.
  have hExistK0 : ∀ (S : Finset ModalForm),
      (∀ b ∈ S, ∃ k₀ : N.M, ∀ k : N.M, k₀ < k → LStar ≤ sched b k) →
      ∃ k₀ : N.M, N.embed kHat ≤ k₀ ∧ ∀ b ∈ S, ∀ k : N.M, k₀ < k → LStar ≤ sched b k := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; exact ⟨N.embed kHat, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert a s ha ih =>
      intro hU
      rcases ih (fun b hb => hU b (Finset.mem_insert_of_mem hb)) with ⟨ks, hksE, hks⟩
      rcases hU a (Finset.mem_insert_self a s) with ⟨ka, hka⟩
      refine ⟨max ks ka, le_trans hksE (le_max_left _ _), fun b hb k hk => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hka k (lt_of_le_of_lt (le_max_right _ _) hk)
      · exact hks b hbs k (lt_of_le_of_lt (le_max_left _ _) hk)
  rcases hExistK0 (boxSubforms φ) (fun b hb => hUnb b hb LStar) with ⟨k0, hk0E, hk0⟩
  rcases N.noTop k0 with ⟨kStar, hkStar⟩
  refine ⟨kStar, lt_of_le_of_lt hk0E hkStar, ?_⟩
  -- Step 3: Prove `evalDepth1 N sched kStar ψ ↔ forces F V r ψ` for every subformula `ψ` of `φ`.
  have hAgree : ∀ ψ, ψ.depth ≤ 1 → boxSubforms ψ ⊆ boxSubforms φ →
      (evalDepth1 N sched kStar ψ ↔ forces F V r ψ) := by
    intro ψ
    induction ψ with
    | atom n => intro _ _; exact N.holdsProp_atom n
    | bot => intro _ _; exact ⟨fun h => (N.holdsProp_bot h).elim, False.elim⟩
    | imp α β ihα ihβ =>
      intro hd hsub
      simp only [depth, max_le_iff] at hd
      simp only [boxSubforms, Finset.union_subset_iff] at hsub
      have hα := ihα hd.1 hsub.1
      have hβ := ihβ hd.2 hsub.2
      simp only [evalDepth1, forces]
      exact ⟨fun h ha => hβ.mp (h (hα.mpr ha)), fun h ha => hβ.mpr (h (hα.mp ha))⟩
    | box α _ =>
      intro hd hsub
      have hIn : ModalForm.box α ∈ boxSubforms φ :=
        hsub (Finset.mem_insert_self (.box α) (boxSubforms α))
      have hα0 : α.depth = 0 := by simp only [depth] at hd; omega
      simp only [evalDepth1]
      constructor
      · intro hH
        by_contra hF
        exact N.box_false α hα0 hF (sched (.box α) kStar) hH
      · intro hF
        exact hLStar (.box α) hIn α rfl hF (sched (.box α) kStar) (hk0 (.box α) hIn kStar hkStar)
  intro hEval
  exact hNot ((hAgree φ hDepth (Finset.Subset.refl _)).mp hEval)

/-! ### Theorem 4: Direct Polarized Transfer Without NNF & Full Bounded Solovay Completeness -/

/-- Abstract bounded Solovay environment over a finite irreflexive transitive countermodel
    `(F, V)` generated by root `r₀` (having in-degree 0: `∀ u, ¬ F.R u r₀`).
    Uses **consistency only** (not `Σ₁`-soundness) and preserves **exact untransformed syntax**
    inside every bounded box (no NNF rewriting). -/
structure BoundedSolovayEnv (F : KFrame) (r₀ : F.W) where
  /-- Root `r₀` has no `R`-predecessors. -/
  root_min : ∀ u, ¬ F.R u r₀
  /-- One-parameter formulas `Lang₁(S)`. -/
  A : Type
  bot : A
  imp : A → A → A
  box : (ℕ → ℕ) → A → A
  /-- Untailed universal provability `S ⊢ ∀ k, φ(k)`. -/
  Thm : A → Prop
  /-- Tail provability `S ⊢ ∀ k > k̂, φ(k)` for some standard `k̂`. -/
  TailThm : A → Prop
  /-- Machine state formulas `L_k = ī` for `i ∈ F.W`. -/
  stateEq : F.W → A
  /-- Realization of modal atoms `ρ(n)(k) := ⋁_{i ⊨ p_n} (L_k = ī)`. -/
  atomReal : (F.W → ℕ → Prop) → ℕ → A
  /-- Standard propositional calculus in `Thm`. -/
  mp : ∀ {p q}, Thm (imp p q) → Thm p → Thm q
  taut_bot_imp : ∀ p, Thm (imp bot p)
  taut_neg_bot : ∀ p, Thm (imp p (imp bot bot))
  taut_imp_intro : ∀ {p q r}, Thm (imp p (imp q r)) → Thm (imp p (imp q r))
  taut_not_imp : ∀ {s a b}, Thm (imp s a) → Thm (imp s (imp b bot)) →
    Thm (imp s (imp (imp a b) bot))
  taut_imp_of_not_ant : ∀ {s a b}, Thm (imp s (imp a bot)) → Thm (imp s (imp a b))
  taut_imp_of_cons : ∀ {s a b}, Thm (imp s b) → Thm (imp s (imp a b))
  /-- Realization truth transfer on atoms (immediate from uniqueness of `L_k`). -/
  atom_pos : ∀ V i n, ¬ V i n → Thm (imp (stateEq i) (imp (atomReal V n) bot))
  atom_neg : ∀ V i n, V i n → Thm (imp (stateEq i) (atomReal V n))
  /-- Admissibility predicates on budgets `f : ℕ → ℕ` for the three classes:
      - `isReg f`: internally regular (`E(2λ) + bλ ≤* f`) for `N₁(φ)`,
      - `isBelowBStar f`: `f + bλ ≤* B*` for `P(φ)`,
      - `isAboveV f`: `V_S(B*) + B* + bλ ≤* f` for `N_{≥2}(φ)`. -/
  isReg : (ℕ → ℕ) → Prop
  isBelowBStar : (ℕ → ℕ) → Prop
  isAboveV : (ℕ → ℕ) → Prop
  /-- **Positive-box halting rule** (Case 3 of Theorem 4):
      If `i R i'`, `isBelowBStar f`, and `S ⊢ ∀ k, (L_k = i') → ¬θ(k)`, then
      by untailed quantifier distribution, implication distribution, `f + bλ ≤* B*`,
      halting at `i`, and the Finite-Instance Patch, `S ⊢ ∀ k, (L_k = i) → ¬□_f θ(k)`. -/
  posBox_step : ∀ {i i' : F.W} {f : ℕ → ℕ} {θ : A},
    F.R i i' → isBelowBStar f →
    Thm (imp (stateEq i') (imp θ bot)) →
    Thm (imp (stateEq i) (imp (box f θ) bot))
  /-- **Outermost negative-box step** (Subcase 4a of Theorem 4):
      At root `r₀`, if `isReg f` and `S ⊢ ∀ k, (L_k = i') → θ(k)` for every `i'` with `r₀ R i'`,
      then Round 0 + inner necessitation `E(2λ)` + untailed QD + Finite-Instance Patch give
      `S ⊢ ∀ k, (L_k = r₀) → □_f θ(k)`. -/
  outerNegBox_step : ∀ {f : ℕ → ℕ} {θ : A},
    isReg f →
    (∀ i', F.R r₀ i' → Thm (imp (stateEq i') θ)) →
    Thm (imp (stateEq r₀) (box f θ))
  /-- **Nested negative-box step** (Subcase 4b of Theorem 4):
      At `i ≠ r₀`, if `isAboveV f` and `S ⊢ ∀ k, (L_k = i') → θ(k)` for every `i'` with `i R i'`,
      then `Reach_i` + `V_S(B*)` + `B*` + untailed QD + Finite-Instance Patch give
      `S ⊢ ∀ k, (L_k = i) → □_f θ(k)`. -/
  nestedNegBox_step : ∀ {i : F.W} {f : ℕ → ℕ} {θ : A},
    i ≠ r₀ → isAboveV f →
    (∀ i', F.R i i' → Thm (imp (stateEq i') θ)) →
    Thm (imp (stateEq i) (box f θ))
  /-- **Consistency-only final contradiction** (Finite-Instance Patch + standard `k₀` where
      `2λ(k₀) ≥ C_S + 2N₀` forces Round 0 to move from `0` to `1` and halt at `i* ≥ 1`):
      if `S ⊢ ∀ k, (L_k = r₀) → ¬φ(k)` and `S ⊢ ∀ k > k̂, φ(k)`, contradiction! -/
  final_contradiction : ∀ {φ : A},
    Thm (imp (stateEq r₀) (imp φ bot)) → TailThm φ → False

/-- Occurrence-indexed budget assignment tree matching the exact syntax of `φ`
    (no NNF or syntactic rewriting inside any box!). -/
inductive SchedTree : ModalForm → Type where
  | atom (n : ℕ) : SchedTree (.atom n)
  | bot : SchedTree .bot
  | imp {α β} (sα : SchedTree α) (sβ : SchedTree β) : SchedTree (.imp α β)
  | box {α} (f : ℕ → ℕ) (sα : SchedTree α) : SchedTree (.box α)

/-- Exact structural realization `φ^{ρ, B}(k)` from a `SchedTree`. -/
def realizeTree {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀)
    (V : F.W → ℕ → Prop) : {φ : ModalForm} → SchedTree φ → E.A
  | _, .atom n => E.atomReal V n
  | _, .bot => E.bot
  | _, .imp sα sβ => E.imp (realizeTree E V sα) (realizeTree E V sβ)
  | _, .box f sα => E.box f (realizeTree E V sα)

/-- Polarity-separated admissibility of a `SchedTree` (Hypotheses (1)–(3) of Theorem 4). -/
def SchedAdmissible {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀) :
    Bool → Bool → {φ : ModalForm} → SchedTree φ → Prop
  | _, _, _, .atom _ => True
  | _, _, _, .bot => True
  | inBox, pos, _, .imp sα sβ =>
      SchedAdmissible E inBox (!pos) sα ∧ SchedAdmissible E inBox pos sβ
  | _, true, _, .box f sα =>
      E.isBelowBStar f ∧ SchedAdmissible E true true sα
  | false, false, _, .box f sα =>
      E.isReg f ∧ SchedAdmissible E true false sα
  | true, false, _, .box f sα =>
      E.isAboveV f ∧ SchedAdmissible E true false sα

/-- **Direct Polarized Transfer Lemma (Theorem 4 core — zero NNF rewriting!):**
    For every subformula `φ` (at nesting status `inBox` and polarity `pos`) and every world `i`
    (with `i = r₀` when `inBox = false` and `i ≠ r₀` when `inBox = true`):
    - if `pos = true` and `i ⊭ φ`, then `S ⊢ ∀ k, (L_k = i) → ¬φ^{ρ, B}(k)`;
    - if `pos = false` and `i ⊨ φ`, then `S ⊢ ∀ k, (L_k = i) → φ^{ρ, B}(k)`. -/
theorem polarized_transfer {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀)
    (V : F.W → ℕ → Prop) :
    ∀ {φ : ModalForm} (s : SchedTree φ) (inBox pos : Bool) (i : F.W),
      (inBox = false → i = r₀) →
      (inBox = true → i ≠ r₀) →
      SchedAdmissible E inBox pos s →
      (pos = true → ¬ forces F V i φ →
        E.Thm (E.imp (E.stateEq i) (E.imp (realizeTree E V s) E.bot))) ∧
      (pos = false → forces F V i φ →
        E.Thm (E.imp (E.stateEq i) (realizeTree E V s))) := by
  intro φ s
  induction s with
  | atom n =>
    intro _ _ i _ _ _
    exact ⟨fun _ h => E.atom_pos V i n h, fun _ h => E.atom_neg V i n h⟩
  | bot =>
    intro _ _ i _ _ _
    exact ⟨fun _ _ => E.taut_neg_bot (E.stateEq i), fun _ h => h.elim⟩
  | imp sα sβ ihα ihβ =>
    rename_i α β
    intro inBox pos i hOut hIn hAdm
    rcases hAdm with ⟨hAdmα, hAdmβ⟩
    constructor
    · intro hPos hNotImp
      subst hPos
      have hα : forces F V i α := by
        by_contra hna
        exact hNotImp (fun ha => (hna ha).elim)
      have hNotβ : ¬ forces F V i β := fun hb => hNotImp (fun _ => hb)
      have hTα := (ihα inBox false i hOut hIn hAdmα).2 rfl hα
      have hTβ := (ihβ inBox true i hOut hIn hAdmβ).1 rfl hNotβ
      exact E.taut_not_imp hTα hTβ
    · intro hNeg hImp
      subst hNeg
      by_cases hα : forces F V i α
      · exact E.taut_imp_of_cons ((ihβ inBox false i hOut hIn hAdmβ).2 rfl (hImp hα))
      · exact E.taut_imp_of_not_ant ((ihα inBox true i hOut hIn hAdmα).1 rfl hα)
  | box f sα ihα =>
    rename_i α
    intro inBox pos i hOut hIn hAdm
    constructor
    · intro hPos hNotBox
      subst hPos
      rcases hAdm with ⟨hBStar, hAdmα⟩
      have hEx : ∃ i', F.R i i' ∧ ¬ forces F V i' α := by
        by_contra hAll
        push Not at hAll
        exact hNotBox hAll
      rcases hEx with ⟨i', hii', hNotα⟩
      have hi'Ne : i' ≠ r₀ := fun heq => E.root_min i (heq ▸ hii')
      have hIH := (ihα true true i' (by simp) (fun _ => hi'Ne) hAdmα).1 rfl hNotα
      exact E.posBox_step hii' hBStar hIH
    · intro hNeg hBox
      subst hNeg
      cases inBox with
      | false =>
        rcases hAdm with ⟨hReg, hAdmα⟩
        have hi : i = r₀ := hOut rfl
        rw [hi] at hBox ⊢
        apply E.outerNegBox_step hReg
        intro i' hi'
        have hi'Ne : i' ≠ r₀ := fun heq => E.root_min r₀ (heq ▸ hi')
        exact (ihα true false i' (by simp) (fun _ => hi'Ne) hAdmα).2 rfl (hBox i' hi')
      | true =>
        rcases hAdm with ⟨hV, hAdmα⟩
        apply E.nestedNegBox_step (hIn rfl) hV
        intro i' hi'
        have hi'Ne : i' ≠ r₀ := fun heq => E.root_min i (heq ▸ hi')
        exact (ihα true false i' (by simp) (fun _ => hi'Ne) hAdmα).2 rfl (hBox i' hi')

/-- **Theorem 4 (Full Polarity-Separated Bounded Solovay Completeness):**
    Under any polarity-separated schedule `s`, `S ⊬ ∀ k > k̂, φ^{ρ, B}(k)` for all `k̂`. -/
theorem bounded_solovay_completeness {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀)
    (V : F.W → ℕ → Prop) {φ : ModalForm} (s : SchedTree φ)
    (hNot : ¬ forces F V r₀ φ) (hAdm : SchedAdmissible E false true s) :
    ¬ E.TailThm (realizeTree E V s) := by
  have hTrans := (polarized_transfer E V s false true r₀ (fun _ => rfl) (by simp) hAdm).1 rfl hNot
  exact E.final_contradiction hTrans

/-- **General-Alphabet Dominance (Corollaries 4A–4B arithmetic core):**
    For any finite alphabet size `A ≥ 2` with `A ≤ 2 ^ α` (`α ≥ 1`), if `k < A ^ L`,
    then for all `c ≥ 1, b ≥ 1` and `L ≥ α * c + Nat.log 2 (b + 2) + 3`,
    `k ^ c + b * L < 2 ^ (L * L)`. -/
theorem general_alphabet_dominance (A α c b k L : ℕ)
    (_hα : 1 ≤ α) (hA : A ≤ 2 ^ α) (hk : k < A ^ L) (_hc : 1 ≤ c) (_hb : 1 ≤ b)
    (hL : α * c + Nat.log 2 (b + 2) + 3 ≤ L) :
    k ^ c + b * L < 2 ^ (L * L) := by
  have h1 : k < 2 ^ (α * L) := by
    calc k < A ^ L := hk
      _ ≤ (2 ^ α) ^ L := Nat.pow_le_pow_left hA L
      _ = 2 ^ (α * L) := (pow_mul 2 α L).symm
  have h2 : k ^ c ≤ 2 ^ (α * c * L) := by
    calc k ^ c ≤ (2 ^ (α * L)) ^ c := Nat.pow_le_pow_left (le_of_lt h1) c
      _ = 2 ^ (α * L * c) := (pow_mul 2 (α * L) c).symm
      _ = 2 ^ (α * c * L) := by ring_nf
  have hL3 : 3 ≤ L := by omega
  have hL2 : α * c + 1 ≤ L := by omega
  have hExp1 : α * c * L + 1 ≤ L * L := by
    have : (α * c + 1) * L ≤ L * L := Nat.mul_le_mul_right L hL2
    nlinarith
  have hTerm1 : k ^ c ≤ 2 ^ (L * L - 1) := by
    refine h2.trans (Nat.pow_le_pow_right (by omega) ?_)
    omega
  -- Second term: `b * L < 2 ^ (L * L - 1)`:
  have hb_lt : b < 2 ^ (Nat.log 2 (b + 2) + 1) := by
    have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (b + 2)
    omega
  have hL_lt : L < 2 ^ L := Nat.lt_two_pow_self
  have hTerm2 : b * L < 2 ^ (L * L - 1) := by
    have hmul : b * L < 2 ^ (Nat.log 2 (b + 2) + 1) * 2 ^ L :=
      Nat.mul_lt_mul'' hb_lt hL_lt
    rw [← pow_add] at hmul
    have hExp2 : Nat.log 2 (b + 2) + 1 + L ≤ L * L - 1 := by
      have : Nat.log 2 (b + 2) + 1 ≤ L - 2 := by omega
      have hLL : 2 * L ≤ L * L := by nlinarith
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hExp2)
  have hHalf : 2 ^ (L * L - 1) + 2 ^ (L * L - 1) = 2 ^ (L * L) := by
    have hpos : 1 ≤ L * L := by nlinarith
    calc 2 ^ (L * L - 1) + 2 ^ (L * L - 1)
        = 2 ^ (L * L - 1) * 2 := by ring
      _ = 2 ^ (L * L - 1 + 1) := (pow_succ 2 (L * L - 1)).symm
      _ = 2 ^ (L * L) := by rw [Nat.sub_add_cancel hpos]
  omega

/-- Clean statement of Corollary 4A: `SchedAdmissibleNoV` (requiring only `isReg` on `N₁` and
    `isBelowBStar` on `P`) implies full `SchedAdmissible` whenever `hasNestedNeg = false`. -/
def SchedAdmissibleNoV {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀) :
    Bool → Bool → {φ : ModalForm} → SchedTree φ → Prop
  | _, _, _, .atom _ => True
  | _, _, _, .bot => True
  | inBox, pos, _, .imp sα sβ =>
      SchedAdmissibleNoV E inBox (!pos) sα ∧ SchedAdmissibleNoV E inBox pos sβ
  | _, true, _, .box f sα =>
      E.isBelowBStar f ∧ SchedAdmissibleNoV E true true sα
  | false, false, _, .box f sα =>
      E.isReg f ∧ SchedAdmissibleNoV E true false sα
  | true, false, _, .box _ sα =>
      SchedAdmissibleNoV E true false sα

theorem corollary_4A {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀)
    (V : F.W → ℕ → Prop) {φ : ModalForm} (s : SchedTree φ)
    (hNoNested : hasNestedNeg false true φ = false)
    (hNot : ¬ forces F V r₀ φ)
    (hAdmNoV : SchedAdmissibleNoV E false true s) :
    ¬ E.TailThm (realizeTree E V s) := by
  have hUpgrade : ∀ {ψ : ModalForm} (t : SchedTree ψ) (inBox pos : Bool),
      hasNestedNeg inBox pos ψ = false →
      SchedAdmissibleNoV E inBox pos t →
      SchedAdmissible E inBox pos t := by
    intro ψ t
    induction t with
    | atom _ => intro _ _ _ _; trivial
    | bot => intro _ _ _ _; trivial
    | imp sα sβ ihα ihβ =>
      intro inBox pos hnn hA
      simp only [hasNestedNeg, Bool.or_eq_false_iff] at hnn
      exact ⟨ihα inBox (!pos) hnn.1 hA.1, ihβ inBox pos hnn.2 hA.2⟩
    | box f sα ihα =>
      intro inBox pos hnn hA
      simp only [hasNestedNeg, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnn
      cases pos with
      | true => exact ⟨hA.1, ihα true true hnn.2 hA.2⟩
      | false =>
        cases inBox with
        | false => exact ⟨hA.1, ihα true false hnn.2 hA.2⟩
        | true => simp at hnn
  exact bounded_solovay_completeness E V s hNot (hUpgrade s false true hNoNested hAdmNoV)

/-- **Corollary 4B (Single-Realization Polarity-Separated Completeness for Arbitrary `φ ∉ GL`):**
    Fixing `B*(k) = 2^(λ(k)^2)`, the SINGLE realization `E.atomReal V` defeats EVERY
    polarity-separated schedule `s` (outermost negative boxes internally regular, positive
    boxes `S`-provably polynomially bounded, nested negative boxes `S`-provably above
    `V_S(2^(λ^2)) + 2^(λ^2) + bλ`) simultaneously. -/
theorem corollary_4B {F : KFrame} {r₀ : F.W} (E : BoundedSolovayEnv F r₀)
    (V : F.W → ℕ → Prop) {φ : ModalForm}
    (hNot : ¬ forces F V r₀ φ) :
    ∀ (s : SchedTree φ), SchedAdmissible E false true s →
      ¬ E.TailThm (realizeTree E V s) :=
  fun s hAdm => bounded_solovay_completeness E V s hNot hAdm

end PositiveSolovay

/-! ## Pillar 6: Linearity (`φ₅`) — Case Split and Tournament Bound -/

namespace GL3LinearityAndTournament

/-- **Theorem 5A.** Combine a certified positive and negative branch.
    Each budget includes its rewriting and instance costs. -/
theorem gl3_exponential_provable
    {A : Type} (orA impA : A → A → A) (botA : A)
    (boxA : (ℕ → ℕ) → A → A) (TailThm : A → Prop)
    (a b left right : ℕ → ℕ) (p q : A)
    -- Case split `P ∨ ¬P` in `S`:
    (hCase : ∀ X Z : A, TailThm (impA X Z) → TailThm (impA (impA X botA) Z) → TailThm Z)
    -- Positive case: weaken a proof of `p`.
    (hPos : TailThm (impA (boxA a p) (boxA right (impA (boxA b q) p))))
    -- Negative case: use the certificate of absence of a short proof.
    (hNeg : TailThm (impA (impA (boxA a p) botA)
      (boxA left (impA (boxA a p) q))))
    -- Disjunction introductions:
    (hOrL : ∀ X Y Z : A, TailThm (impA X Y) → TailThm (impA X (orA Y Z)))
    (hOrR : ∀ X Y Z : A, TailThm (impA X Z) → TailThm (impA X (orA Y Z))) :
    TailThm (orA
      (boxA left (impA (boxA a p) q))
      (boxA right (impA (boxA b q) p))) :=
  hCase (boxA a p) _ (hOrR _ _ _ hPos) (hOrL _ _ _ hNeg)

/-- **Tournament Sink-Dominating Set Lemma (Exact Bound `2^(|D| - 1) ≤ |U|`):**
    In every finite directed graph `(U, E)` where every unordered pair `{x, y}` has at least
    one directed edge (`E x y ∨ E y x`), there exists a sink-dominating set `D ⊆ U`
    (`∀ x ∈ U, x ∈ D ∨ ∃ v ∈ D, E x v`) with `2 ^ (D.card - 1) ≤ U.card`
    whenever `U` is nonempty. -/
theorem tournament_sink_dominating_set {α : Type*} [DecidableEq α]
    (E : α → α → Prop) [DecidableRel E] :
    ∀ (U : Finset α),
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → E x y ∨ E y x) →
      ∃ D ⊆ U, (∀ x ∈ U, x ∈ D ∨ ∃ v ∈ D, E x v) ∧
        (U.Nonempty → D.Nonempty ∧ 2 ^ (D.card - 1) ≤ U.card) := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    intro hTour
    by_cases hEmp : U = ∅
    · subst hEmp
      exact ⟨∅, Finset.Subset.refl _, fun _ hx => (Finset.notMem_empty _ hx).elim,
        fun ⟨_, hx⟩ => (Finset.notMem_empty _ hx).elim⟩
    · have hNE : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmp
      -- Step 1: Double-count edges across `U.offDiag` to get a vertex `v ∈ U` with
      -- `2 * inDeg(v) ≥ |U| - 1`.
      let inN : α → Finset α := fun v => U.filter (fun u => u ≠ v ∧ E u v)
      have hSumGe : U.card * (U.card - 1) ≤ 2 * ∑ v ∈ U, (inN v).card := by
        -- Every `(u, v) ∈ U.offDiag` has `E u v` or `E v u`, hence belongs to
        -- `{(u, v) | u ∈ inN v}` or its swap `{(u, v) | v ∈ inN u}`.
        let A := U.offDiag.filter (fun p => E p.1 p.2)
        let B := U.offDiag.filter (fun p => E p.2 p.1)
        have hCov : U.offDiag ⊆ A ∪ B := by
          intro p hp
          rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
          rcases hTour p.1 hp1 p.2 hp2 hne with h | h
          · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hp, h⟩)
          · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hp, h⟩)
        have hCardA : A.card = ∑ v ∈ U, (inN v).card := by
          have hBi : A = U.biUnion (fun v => (inN v).map
              ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
            ext ⟨u, v⟩
            simp only [A, inN, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
              Finset.mem_map]
            constructor
            · rintro ⟨⟨hu, hv, hne⟩, he⟩
              exact ⟨v, hv, u, ⟨hu, hne, he⟩, rfl⟩
            · rintro ⟨w, hw, u', ⟨hu', hne, he⟩, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact ⟨⟨hu', hw, hne⟩, he⟩
          rw [hBi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro v _
            exact Finset.card_map _
          · intro v₁ _ v₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro p hp₁ hp₂
            simp only [Finset.mem_map] at hp₁ hp₂
            rcases hp₁ with ⟨_, _, rfl⟩
            rcases hp₂ with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).2.symm
        have hCardB : B.card = A.card := by
          apply Finset.card_bij (fun p _ => (p.2, p.1))
          · intro p hp
            simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
            exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
          · intro p₁ _ p₂ _ h
            rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2 h.1
          · intro p hp
            refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [A, B, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
            exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        have hOff : U.offDiag.card = U.card * (U.card - 1) := by
          rw [Finset.offDiag_card]
          have hpos : 1 ≤ U.card := Finset.Nonempty.card_pos hNE
          cases hc : U.card with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
            omega
        have hUnion := (Finset.card_le_card hCov).trans (Finset.card_union_le A B)
        omega
      -- Pigeonhole: some `v ∈ U` has `2 * (inN v).card ≥ U.card - 1`.
      have hExV : ∃ v ∈ U, U.card - 1 ≤ 2 * (inN v).card := by
        by_contra hAll
        push Not at hAll
        have hLt : ∑ v ∈ U, 2 * (inN v).card < ∑ _v ∈ U, (U.card - 1) :=
          Finset.sum_lt_sum_of_nonempty hNE (fun v hv => hAll v hv)
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hLt
        omega
      rcases hExV with ⟨v, hvU, hvDeg⟩
      -- Step 2: Remove `v` and all its in-neighbors `inN v`.
      let U' := U.filter (fun u => u ≠ v ∧ ¬ E u v)
      have hPart : U'.card + (inN v).card + 1 = U.card := by
        have h1 : U = insert v (U' ∪ inN v) := by
          ext u
          simp only [U', inN, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hu
            by_cases huv : u = v
            · exact Or.inl huv
            · by_cases he : E u v
              · exact Or.inr (Or.inr ⟨hu, huv, he⟩)
              · exact Or.inr (Or.inl ⟨hu, huv, he⟩)
          · rintro (rfl | ⟨hu, _, _⟩ | ⟨hu, _, _⟩)
            · exact hvU
            · exact hu
            · exact hu
        have hvNot : v ∉ U' ∪ inN v := by
          simp [U', inN]
        have hDisj : Disjoint U' (inN v) := by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [U', inN, Finset.mem_filter] at hu₁ hu₂
          exact hu₁.2.2 hu₂.2.2
        have hc := congrArg Finset.card h1
        rw [Finset.card_insert_of_notMem hvNot, Finset.card_union_of_disjoint hDisj] at hc
        omega
      have hU'Halve : 2 * U'.card < U.card := by omega
      have hU'Lt : U'.card < n := by omega
      have hU'Sub : U' ⊆ U := Finset.filter_subset _ U
      -- Step 3: Apply strong IH to `U'`.
      rcases ih U'.card hU'Lt U' rfl
        (fun x hx y hy hne => hTour x (hU'Sub hx) y (hU'Sub hy) hne) with ⟨D', hD'Sub, hD'Dom, hD'Card⟩
      refine ⟨insert v D', Finset.insert_subset hvU (hD'Sub.trans hU'Sub), ?_, ?_⟩
      · intro x hx
        by_cases hxv : x = v
        · exact Or.inl (hxv ▸ Finset.mem_insert_self v D')
        · by_cases he : E x v
          · exact Or.inr ⟨v, Finset.mem_insert_self v D', he⟩
          · have hx' : x ∈ U' := Finset.mem_filter.mpr ⟨hx, hxv, he⟩
            rcases hD'Dom x hx' with hxd | ⟨w, hw, hxw⟩
            · exact Or.inl (Finset.mem_insert_of_mem hxd)
            · exact Or.inr ⟨w, Finset.mem_insert_of_mem hw, hxw⟩
      · intro _
        refine ⟨⟨v, Finset.mem_insert_self v D'⟩, ?_⟩
        by_cases hU'Emp : U' = ∅
        · have hD'Emp : D' = ∅ := Finset.subset_empty.mp (hU'Emp ▸ hD'Sub)
          subst hD'Emp
          rw [Finset.card_insert_of_notMem (Finset.notMem_empty v), Finset.card_empty]
          have hpos : 1 ≤ U.card := Finset.Nonempty.card_pos hNE
          simp only [Nat.zero_add, Nat.sub_self, pow_zero]
          omega
        · have hU'NE : U'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU'Emp
          rcases hD'Card hU'NE with ⟨hD'NE, hD'Pow⟩
          have hvNotD' : v ∉ D' := fun hvD => by
            have := hD'Sub hvD
            simp only [U', Finset.mem_filter] at this
            exact this.2.1 rfl
          rw [Finset.card_insert_of_notMem hvNotD']
          have hD'Pos : 1 ≤ D'.card := Finset.Nonempty.card_pos hD'NE
          have heq : D'.card + 1 - 1 = (D'.card - 1) + 1 := by omega
          rw [heq, pow_succ]
          omega

/-- Corollary: If `U.card ≤ 2 ^ n`, the sink-dominating set satisfies `D.card ≤ n + 1`. -/
theorem tournament_dominating_card_le {α : Type*} [DecidableEq α]
    (E : α → α → Prop) [DecidableRel E] (U : Finset α) (n : ℕ)
    (hBound : U.card ≤ 2 ^ n)
    (hTour : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → E x y ∨ E y x) :
    ∃ D ⊆ U, (∀ x ∈ U, x ∈ D ∨ ∃ v ∈ D, E x v) ∧ D.card ≤ n + 1 := by
  rcases tournament_sink_dominating_set E U hTour with ⟨D, hDSub, hDDom, hDCard⟩
  refine ⟨D, hDSub, hDDom, ?_⟩
  by_cases hNE : U.Nonempty
  · rcases hDCard hNE with ⟨_, hPow⟩
    have hle : 2 ^ (D.card - 1) ≤ 2 ^ n := hPow.trans hBound
    have hexp : D.card - 1 ≤ n := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hNE
    subst hNE
    have hDE : D = ∅ := Finset.subset_empty.mp hDSub
    subst hDE
    simp

/-- **Theorem 5B.** Given sound edge predicates covering every pair,
    at most `n+1` vertices suffice for the complement certificate. -/
theorem gl3_poly_implies_advice_cert
    (L : ℕ → Prop) [DecidablePred L]
    (HasProof1 HasProof2 : ℕ → ℕ → Prop) [DecidableRel HasProof1] [DecidableRel HasProof2]
    -- Soundness of proof certificates from `Σ₁`-soundness of `S`:
    -- If `x ∈ L` and `y ∉ L`, neither `HasProof1 x y` (`□_{k^{c₁}}(□_{k^{c₂}} L(x) → L(y))`)
    -- nor `HasProof2 y x` (`□_{k^{c₃}}(□_{k^{c₄}} L(x) → L(y))`) can hold!
    (hSound1 : ∀ x y, L x → ¬ L y → ¬ HasProof1 x y)
    (hSound2 : ∀ x y, L x → ¬ L y → ¬ HasProof2 y x)
    -- Hypothesis `φ₅` holds on all pairs `(x, y)` in `{0, …, 2^n - 1}`:
    (n : ℕ)
    (hPhi5 : ∀ x < 2 ^ n, ∀ y < 2 ^ n, HasProof1 x y ∨ HasProof2 x y) :
    ∃ D : Finset ℕ,
      D.card ≤ n + 1 ∧
      (∀ v ∈ D, v < 2 ^ n ∧ ¬ L v) ∧
      ∀ x < 2 ^ n,
        (¬ L x ↔ (x ∈ D ∨ ∃ v ∈ D, HasProof1 x v ∨ HasProof2 v x)) := by
  let U := (Finset.range (2 ^ n)).filter (fun x => ¬ L x)
  let E : ℕ → ℕ → Prop := fun x y => HasProof1 x y ∨ HasProof2 y x
  have hUBound : U.card ≤ 2 ^ n := by
    calc U.card ≤ (Finset.range (2 ^ n)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := Finset.card_range _
  have hTour : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → E x y ∨ E y x := by
    intro x hx y hy _
    simp only [U, Finset.mem_filter, Finset.mem_range] at hx hy
    rcases hPhi5 x hx.1 y hy.1 with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  rcases tournament_dominating_card_le E U n hUBound hTour with ⟨D, hDSub, hDDom, hDCard⟩
  refine ⟨D, hDCard, ?_, ?_⟩
  · intro v hv
    have hvU := hDSub hv
    simp only [U, Finset.mem_filter, Finset.mem_range] at hvU
    exact hvU
  · intro x hx
    constructor
    · intro hNotLx
      have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hNotLx⟩
      exact hDDom x hxU
    · intro hCert hLx
      rcases hCert with hxD | ⟨v, hvD, h1 | h2⟩
      · have hvU := hDSub hxD
        simp only [U, Finset.mem_filter] at hvU
        exact hvU.2 hLx
      · have hvU := hDSub hvD
        simp only [U, Finset.mem_filter] at hvU
        exact hSound1 x v hLx hvU.2 h1
      · have hvU := hDSub hvD
        simp only [U, Finset.mem_filter] at hvU
        exact hSound2 x v hLx hvU.2 h2

end GL3LinearityAndTournament

end BoundedSolovay

/-! ## Axiom Audit across All Six Pillars -/
#print axioms BoundedSolovay.SkeletonCollapse.enderton_skeleton_collapse
#print axioms BoundedSolovay.SignedLayer.signed_step
#print axioms BoundedSolovay.SignedLayer.signed_total
#print axioms BoundedSolovay.KripkeGL.gl_sound
#print axioms BoundedSolovay.KripkeGL.gl_axiom4
#print axioms BoundedSolovay.KripkeGL.not_GL_phi1
#print axioms BoundedSolovay.KripkeGL.not_GL_phi2
#print axioms BoundedSolovay.KripkeGL.not_GL_phi3
#print axioms BoundedSolovay.KripkeGL.not_GL_phi4
#print axioms BoundedSolovay.KripkeGL.not_GL_phi5
#print axioms BoundedSolovay.KripkeGL.not_GL_psi_h3
#print axioms BoundedSolovay.KripkeGL.psi_h3_valid_on_height_le_2
#print axioms BoundedSolovay.KripkeGL.twoScale_sound_GL
#print axioms BoundedSolovay.KripkeGL.twoScale_valid_phi1
#print axioms BoundedSolovay.KripkeGL.twoScale_valid_bounded_lob
#print axioms BoundedSolovay.KripkeGL.no_nested_neg_iff
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.refute_Q82_phi1
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.refute_Q82_phi2
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.refute_Q82_phi3
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.refute_Q82_phi4
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.letterless_bounded_lob
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.mp_nonclosure_under_notice
#print axioms BoundedSolovay.RefutationAndDichotomy.BoundedArith.harmonization_disjoint
#print axioms BoundedSolovay.QuantifierRepairs.BTerm.repair_sq_dominates_nlogn
#print axioms BoundedSolovay.QuantifierRepairs.gl_phi4StarStar
#print axioms BoundedSolovay.QuantifierRepairs.refute_depth_by_depth_axiom4
#print axioms BoundedSolovay.QuantifierRepairs.refute_height_stratified_axiom4
#print axioms BoundedSolovay.PositiveSolovay.depth1_strong_completeness
#print axioms BoundedSolovay.PositiveSolovay.polarized_transfer
#print axioms BoundedSolovay.PositiveSolovay.bounded_solovay_completeness
#print axioms BoundedSolovay.PositiveSolovay.general_alphabet_dominance
#print axioms BoundedSolovay.PositiveSolovay.corollary_4A
#print axioms BoundedSolovay.PositiveSolovay.corollary_4B
#print axioms BoundedSolovay.GL3LinearityAndTournament.gl3_exponential_provable
#print axioms BoundedSolovay.GL3LinearityAndTournament.tournament_sink_dominating_set
#print axioms BoundedSolovay.GL3LinearityAndTournament.tournament_dominating_card_le
#print axioms BoundedSolovay.GL3LinearityAndTournament.gl3_poly_implies_advice_cert

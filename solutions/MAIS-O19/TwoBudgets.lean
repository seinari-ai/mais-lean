import Mathlib.Data.Finset.Card

/-!
# Two budgets for Gödel–Löb logic

The interface `Calculus` describes the arithmetic bookkeeping, with formulas of
one parameter as `A` and complete consistent tail theories as `W`.  Box indices
are exponents. Theorems `internalLob` and `twoBudgets` derive the bounded axiom
and the translation for arbitrary Hilbert proofs. No cut elimination is used.
-/
namespace TwoBudgets

inductive Form where
  | atom (n : ℕ)
  | ff
  | arr (p q : Form)
  | box (p : Form)
  deriving DecidableEq

open Form

/-- Evaluate the Boolean shell. `T P` stands for the truth of `box P`. -/
def flat (v : ℕ → Prop) (T : Form → Prop) : Form → Prop
  | atom n => v n
  | ff => False
  | arr p q => flat v T p → flat v T q
  | box p => T p

inductive GL : Form → Prop where
  | taut (p) (h : ∀ v T, flat v T p) : GL p
  | K (p q) : GL (arr (box (arr p q)) (arr (box p) (box q)))
  | L (p) : GL (arr (box (arr (box p) p)) (box p))
  | mp {p q} : GL (arr p q) → GL p → GL q
  | nec {p} : GL p → GL (box p)

/-- The three closure conditions concern a set of box *contents*. -/
structure Safe (T : Form → Prop) : Prop where
  lift : ∀ p, GL p → T p
  mp : ∀ p q, T (arr p q) → T p → T q
  lob : ∀ p, T (arr (box p) p) → T p

theorem Safe.sound {T : Form → Prop} (ht : Safe T) (v) {p} (h : GL p) : flat v T p := by
  induction h with
  | taut _ h => exact h v T
  | K p q => exact ht.mp p q
  | L p => exact ht.lob p
  | mp _ _ hi hp => exact hi hp
  | nec h _ => exact ht.lift _ h

theorem Safe.step {T : Form → Prop} (ht : Safe T) (v) : Safe (fun p => T p ∧ flat v T p) := by
  refine ⟨fun p hp => ⟨ht.lift p hp, ht.sound v hp⟩, ?_, ?_⟩
  · intro p q h hp
    exact ⟨ht.mp p q h.1 hp.1, h.2 hp.2⟩
  · intro p h
    exact ⟨ht.lob p h.1, h.2 (ht.lob p h.1)⟩

def forced (G : Finset Form) (p : Form) : Prop :=
  ∀ T : Form → Prop, Safe T → (∀ q ∈ G, T q) → T p

theorem forcedSafe (G) : Safe (forced G) := by
  constructor
  · exact fun p hp _ ht _ => ht.lift p hp
  · exact fun p q h hp T ht hg => ht.mp p q (h T ht hg) (hp T ht hg)
  · exact fun p h T ht hg => ht.lob p (h T ht hg)

theorem forcedOfMem {G p} (hp : p ∈ G) : forced G p := fun _ _ h => h p hp

theorem forceStep {G H : Finset Form} (sub : G ⊆ H) (v)
    (h : ∀ q ∈ G, flat v (forced H) q) {p} (hp : forced G p) : flat v (forced H) p :=
  (hp _ ((forcedSafe H).step v) (fun q hq => ⟨forcedOfMem (sub hq), h q hq⟩)).2

/-- Syntactic operations, not extensional functions on truth sets. `glue` is
finite implication distribution with a one-degree allowance. `notice` keeps the
original budget on the inside. `fixed` is the parametric diagonal lemma. -/
structure Calculus (A W : Type) (d : ℕ) where
  pos : 0 < d
  sat : W → A → Prop
  zero : A
  imp : A → A → A
  b : ℕ → A → A
  meet : Finset Form → (Form → A) → A
  satZero : ∀ w, ¬ sat w zero
  satImp : ∀ w p q, sat w (imp p q) ↔ (sat w p → sat w q)
  satMeet : ∀ w G f, sat w (meet G f) ↔ ∀ p ∈ G, sat w (f p)
  mono : ∀ {i j}, i ≤ j → ∀ w p, sat w (b i p) → sat w (b j p)
  glue : ∀ {i}, 0 < i → ∀ (G : Finset Form) (P Q : Form → A) (z : A),
    (∀ w, (∀ p ∈ G, sat w (P p) ∧ sat w (Q p)) → sat w z) →
    ∀ w, (∀ p ∈ G, sat w (b i (P p)) ∧ sat w (b i (Q p))) → sat w (b (i+1) z)
  notice : ∀ {i}, 0 < i → ∀ w p, sat w (b i p) → sat w (b (d*i) (b i p))
  fixed : ∀ i z, ∃ y, ∀ w, sat w y ↔ (sat w (b i y) → sat w z)

def inner (d : ℕ) := d * (d + 2) + 1
def large (d : ℕ) := inner d + 1

namespace Calculus
variable {A W : Type} {d : ℕ} (C : Calculus A W d)

theorem combine {i} (hi : 0 < i) (p q z : A)
    (h : ∀ w, C.sat w p → C.sat w q → C.sat w z) (w)
    (hp : C.sat w (C.b i p)) (hq : C.sat w (C.b i q)) : C.sat w (C.b (i+1) z) :=
  C.glue hi {ff} (fun _ => p) (fun _ => q) z
    (fun u g => h u (g ff (by simp)).1 (g ff (by simp)).2) w (fun _ _ => ⟨hp,hq⟩)

theorem liftImp {i} (hi : 0 < i) (p z : A) (h : ∀ w, C.sat w p → C.sat w z) (w)
    (hp : C.sat w (C.b i p)) : C.sat w (C.b (i+1) z) :=
  C.combine hi p p z (fun u a _ => h u a) w hp hp

/-- The arithmetic implication needed for the closure induction. -/
theorem internalLob (z : A) (w)
    (h : C.sat w (C.b (d+1) (C.imp (C.b (inner d) z) z))) :
    C.sat w (C.b (inner d) z) := by
  obtain ⟨y, hy⟩ := C.fixed (d+2) z
  have hl : d+2 ≤ d*(d+2) := Nat.le_mul_of_pos_left _ C.pos
  have step (u : W) (hby : C.sat u (C.b (d+2) y)) : C.sat u (C.b (inner d) z) :=
    C.combine (i := d*(d+2)) (by omega) y (C.b (d+2) y) z
      (fun r a t => (hy r).mp a t) u (C.mono hl u y hby) (C.notice (by omega) u y hby)
  apply step w
  exact C.liftImp (i := d+1) (by omega) _ y
    (fun u hu => (hy u).mpr (fun t => (C.satImp _ _ _).mp hu (step u t))) w h

/-- `true` selects the positive (weak) translation, `false` the negative one. -/
def tr (ρ : ℕ → A) (sign : Bool) : Form → A
  | atom n => ρ n
  | ff => C.zero
  | arr p q => C.imp (tr ρ (!sign) p) (tr ρ sign q)
  | box p => C.b (if sign then large d else 1) (tr ρ sign p)

def contents : Form → Finset Form
  | atom _ | ff => ∅
  | arr p q => contents p ∪ contents q
  | box p => insert p (contents p)

variable (ρ : ℕ → A)

def strong (w : W) (p : Form) := C.sat w (C.b 1 (C.tr ρ false p))
def weak (w : W) (p : Form) := C.sat w (C.b (large d) (C.tr ρ true p))
def val (w : W) (n : ℕ) := C.sat w (ρ n)

theorem sandwich (w) (T : Form → Prop) (p : Form)
    (h : ∀ q ∈ contents p, (C.strong ρ w q → T q) ∧ (T q → C.weak ρ w q)) :
    (C.sat w (C.tr ρ false p) → flat (C.val ρ w) T p) ∧
    (flat (C.val ρ w) T p → C.sat w (C.tr ρ true p)) := by
  induction p with
  | ff => exact ⟨fun a => (C.satZero w a).elim, fun a => False.elim a⟩
  | atom n => exact ⟨id,id⟩
  | box p => exact h p (Finset.mem_insert_self _ _)
  | arr p q ip iq =>
    obtain ⟨p₁,p₂⟩ := ip (fun r hr => h r (Finset.mem_union_left _ hr))
    obtain ⟨q₁,q₂⟩ := iq (fun r hr => h r (Finset.mem_union_right _ hr))
    constructor
    · intro a b
      exact q₁ ((C.satImp _ _ _).mp a (p₂ b))
    · intro a
      exact (C.satImp _ _ _).mpr (fun b => q₂ (a (p₁ b)))

noncomputable def facts (U : Finset Form) (w : W) : Finset Form := by
  classical
  exact U.filter (C.strong ρ w)

theorem memFacts {w p U} : p ∈ C.facts ρ U w ↔ p ∈ U ∧ C.strong ρ w p := by
  classical
  exact Finset.mem_filter

/-- Simultaneous closure for all relevant box contents. -/
theorem closeFacts (U : Finset Form) (closed : ∀ p ∈ U, contents p ⊆ U)
    (G : Finset Form) (sub : G ⊆ U) (w : W) (given : ∀ p ∈ G, C.strong ρ w p) :
    ∀ p ∈ U, forced G p → C.weak ρ w p := by
  classical
  suffices aux : ∀ n (J : Finset Form), J ⊆ U → U.card - J.card ≤ n →
      ∀ u, (∀ p ∈ J, C.strong ρ u p) → ∀ p ∈ U, forced J p → C.weak ρ u p from
    aux _ G sub le_rfl w given
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hj hjn u hg
    let F := U.filter (forced J)
    let D := C.meet F (C.tr ρ true)
    have project (r : W) (hD : C.sat r (C.b (inner d) D)) : ∀ p ∈ U, forced J p → C.weak ρ r p := by
      intro p hp hf
      exact C.liftImp (i := inner d) (by unfold inner; omega) D (C.tr ρ true p)
        (fun a ha => (C.satMeet a _ _).mp ha p (Finset.mem_filter.mpr ⟨hp,hf⟩)) r hD
    apply project u
    apply C.internalLob D u
    apply C.glue C.pos J (C.tr ρ false) (fun p => C.b 1 (C.tr ρ false p))
    · intro r hr
      apply (C.satImp _ _ _).mpr
      intro hD
      let H := C.facts ρ U r
      have jh : J ⊆ H := fun p hp => (C.memFacts ρ).mpr ⟨hj hp,(hr p hp).2⟩
      have hu : H ⊆ U := fun _ hp => ((C.memFacts ρ).mp hp).1
      have avail : ∀ p ∈ U, forced H p → C.weak ρ r p := by
        by_cases eq : J = H
        · rw [← eq]; exact project r hD
        · have lt : J.card < H.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨jh,eq⟩)
          have le := Finset.card_le_card hu
          exact ih (U.card - H.card) (by omega) H hu le_rfl r
            (fun _ hp => ((C.memFacts ρ).mp hp).2)
      have sand (p) (hp : p ∈ U) := C.sandwich ρ r (forced H) p
        (fun q hq => ⟨fun hs => forcedOfMem ((C.memFacts ρ).mpr ⟨closed p hp hq,hs⟩),
          avail q (closed p hp hq)⟩)
      apply (C.satMeet _ _ _).mpr
      intro p hp
      obtain ⟨pu,pf⟩ := Finset.mem_filter.mp hp
      exact (sand p pu).2 (forceStep jh (C.val ρ r)
        (fun q hq => (sand q (hj hq)).1 (hr q hq).1) pf)
    · intro p hp
      refine ⟨C.mono C.pos u _ (hg p hp), ?_⟩
      simpa using C.notice (i := 1) (by decide) u (C.tr ρ false p) (hg p hp)

theorem contentsClosed (p : Form) : ∀ q ∈ contents p, contents q ⊆ contents p := by
  induction p with
  | ff | atom _ => simp [contents]
  | box p ih =>
    intro q h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact Finset.subset_insert _ _
    · exact (ih q h).trans (Finset.subset_insert _ _)
  | arr p q ip iq =>
    intro r h
    rcases Finset.mem_union.mp h with h | h
    · exact (ip r h).trans Finset.subset_union_left
    · exact (iq r h).trans Finset.subset_union_right

/-- All positive occurrences get exponent `d*(d+2)+2`, all negative ones `1`. -/
theorem twoBudgets (p : Form) (h : GL p) (w : W) : C.sat w (C.tr ρ true p) := by
  let U := contents p
  let G := C.facts ρ U w
  have available := C.closeFacts ρ U (contentsClosed p) G
    (fun _ hp => ((C.memFacts ρ).mp hp).1) w (fun _ hp => ((C.memFacts ρ).mp hp).2)
  exact (C.sandwich ρ w (forced G) p (fun q hq =>
    ⟨fun hs => forcedOfMem ((C.memFacts ρ).mpr ⟨hq,hs⟩), available q hq⟩)).2
    ((forcedSafe G).sound (C.val ρ w) h)

end Calculus
end TwoBudgets

#print axioms TwoBudgets.Calculus.internalLob
#print axioms TwoBudgets.Calculus.closeFacts
#print axioms TwoBudgets.Calculus.twoBudgets

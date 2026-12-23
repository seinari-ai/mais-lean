import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-!
# A proof-length gap for reflection in a recursively axiomatized extension of PA

The interface is a calculus whose extra axioms are a filtered list `H`. Soundness
is conditional on truth of the extra axioms. The two semantic equations in
`Coding` are supplied by simultaneous substitution in the accompanying proof.
-/
namespace GatedReflection

structure Files (F D : Type) where
  valid : (ℕ → Prop) → D → Prop
  out : D → F
  cost : D → ℕ
  size : F → ℕ
  trueInN : F → Prop
  P : ℕ → F
  H : ℕ → F
  mono : ∀ a b, (∀ i, a i → b i) → ∀ f, valid a f → valid b f
  sound : ∀ a, (∀ i, a i → trueInN (H i)) → ∀ f, valid a f → trueInN (out f)

namespace Files
variable {F D : Type} (S : Files F D)

def proves (a : ℕ → Prop) (p : F) := ∃ f, S.valid a f ∧ S.out f = p
def allOn (_ : ℕ) : Prop := True

def enabled (L : ℕ → ℕ) (i : ℕ) :=
  ¬∃ f, S.valid allOn f ∧ S.out f = S.P i ∧ S.cost f ≤ L i

structure Coding (L : ℕ → ℕ) : Prop where
  guards : ∀ i, S.trueInN (S.P i) ↔ S.enabled L i
  reflects : ∀ i, S.trueInN (S.H i) ↔ (S.proves (S.enabled L) (S.P i) → S.trueInN (S.P i))

variable {S} {L : ℕ → ℕ}

/-- Soundness of the active calculus is established first. -/
theorem Coding.active (c : S.Coding L) (f) (hf : S.valid (S.enabled L) f) : S.trueInN (S.out f) :=
  S.sound _ (fun i hi => (c.reflects i).mpr (fun _ => (c.guards i).mpr hi)) f hf

/-- Reflection in each extra axiom refers to the active calculus. -/
theorem Coding.shadow (c : S.Coding L) (f) (hf : S.valid allOn f) : S.trueInN (S.out f) := by
  apply S.sound allOn _ f hf
  intro i _
  apply (c.reflects i).mpr
  rintro ⟨g, hg, eg⟩
  rw [← eg]
  exact c.active g hg

theorem Coding.opens (c : S.Coding L) (i) : S.enabled L i := by
  rintro ⟨f,hf,ef,hshort⟩
  have h := c.shadow f hf
  rw [ef] at h
  exact (c.guards i).mp h ⟨f,hf,ef,hshort⟩

theorem Coding.lower (c : S.Coding L) {i f} (hf : S.valid (S.enabled L) f)
    (ef : S.out f = S.P i) : L i < S.cost f := by
  by_contra! h
  exact c.opens i ⟨f,S.mono _ allOn (fun _ _ => trivial) f hf,ef,h⟩

/-- The remaining inputs are elementary properties of the file grammar and PA:
small axiom records, finite output alphabet, and numeralwise verification of
the true finite checks. -/
structure Layout (S : Files F D) (L : ℕ → ℕ) (C : ℕ) : Prop where
  ax : ∀ i, S.enabled L i → ∃ f, S.valid (S.enabled L) f ∧
    S.out f = S.H i ∧ S.cost f ≤ C * (i+1)
  size : ∀ i, S.size (S.P i) + 1 ≤ C * (i+1)
  finite : ∀ N, ∃ M, ∀ i f, S.out f = S.H i → S.cost f ≤ N → i < M
  check : ∀ i, S.enabled L i → S.proves (S.enabled L) (S.P i)

/-- A file of least possible cost. -/
noncomputable def shortest (S : Files F D) (a : ℕ → Prop) (p : F) (h : S.proves a p) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ f, S.valid a f ∧ S.out f = p ∧ S.cost f = n by
    obtain ⟨f,hf,ef⟩ := h
    exact ⟨_, f,hf,ef,rfl⟩)

theorem achieved {a p} (h : S.proves a p) :
    ∃ f, S.valid a f ∧ S.out f = p ∧ S.cost f = S.shortest a p h := by
  classical
  unfold shortest
  exact Nat.find_spec (p := fun n => ∃ f, S.valid a f ∧ S.out f = p ∧ S.cost f = n) _

theorem minimal {a p} (h : S.proves a p) {f} (hf : S.valid a f) (ef : S.out f = p) :
    S.shortest a p h ≤ S.cost f := by
  classical
  unfold shortest
  exact Nat.find_min' _ ⟨f,hf,ef,rfl⟩

variable {C : ℕ}

theorem Layout.hproof (l : S.Layout L C) (c : S.Coding L) (i) : S.proves (S.enabled L) (S.H i) := by
  obtain ⟨f,hf,ef,_⟩ := l.ax i (c.opens i)
  exact ⟨f,hf,ef⟩

theorem divergence (l : S.Layout L C) (c : S.Coding L) (N : ℕ) :
    ∃ M, ∀ i ≥ M, N < S.shortest (S.enabled L) (S.H i) (l.hproof c i) := by
  obtain ⟨M,hM⟩ := l.finite N
  refine ⟨M,fun i hi => ?_⟩
  obtain ⟨f,hf,ef,eq⟩ := achieved (l.hproof c i)
  by_contra! hn
  exact Nat.not_lt.mpr hi (hM i f ef (eq.le.trans hn))

def quadratic (i : ℕ) := (i+1)*(i+1)

/-- Delta = 1 for every fixed toll. The first `(2+B)*C` indices can be dropped. -/
theorem gap (l : S.Layout quadratic C) (c : S.Coding quadratic)
    (B i : ℕ) (hi : (2+B)*C ≤ i) :
    2 * S.shortest (S.enabled quadratic) (S.H i) (l.hproof c i) + B * (S.size (S.P i)+1) <
      S.shortest (S.enabled quadratic) (S.P i) (l.check i (c.opens i)) := by
  obtain ⟨f,hf,ef,le⟩ := l.ax i (c.opens i)
  obtain ⟨g,hg,eg,eq⟩ := achieved (l.check i (c.opens i))
  have lo : quadratic i < S.shortest _ _ _ := eq ▸ c.lower hg eg
  refine lt_of_le_of_lt ?_ lo
  calc
    _ ≤ 2 * (C*(i+1)) + B * (C*(i+1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ((minimal (l.hproof c i) hf ef).trans le))
        (Nat.mul_le_mul_left _ (l.size i))
    _ = ((2+B)*C)*(i+1) := by ring
    _ ≤ quadratic i := Nat.mul_le_mul_right _ (hi.trans (Nat.le_succ _))

end Files
end GatedReflection

#print axioms GatedReflection.Files.Coding.opens
#print axioms GatedReflection.Files.Coding.lower
#print axioms GatedReflection.Files.divergence
#print axioms GatedReflection.Files.gap

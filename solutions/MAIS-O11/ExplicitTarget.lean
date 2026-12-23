import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

/-!
# Polynomial reflection transfer at an explicit target

Three parts of the argument: the truth-value computation on a compressed
Boolean spine, the uniform Löb calculation on sentence codes, and the proof
length estimate from an explicit-target certificate. See the companion paper
for the algorithms producing the certificate and the arithmetic interpretation.
-/
namespace ExplicitTarget

namespace Spine

inductive Op where
  | neg
  | unknownLeft (right : Bool)
  | unknownRight (left : Bool)
  deriving DecidableEq

open Op

def act : Op → Bool → Bool
  | neg, b => !b
  | unknownLeft c, b => (!b) || c
  | unknownRight c, b => (!c) || b

def kills : Op → Bool
  | neg => false
  | unknownLeft c => c
  | unknownRight c => !c

def flips : Op → Bool
  | neg | unknownLeft _ => true
  | unknownRight _ => false

/-- The rank selection in the reversed suffix supplies the bits on the left
steps. A killing step forces true before the preceding inversions. -/
theorem firstStop (ops : List Op) (b : Bool) :
    ops.foldr act b =
      ((ops.takeWhile (fun s => !kills s)).foldr (fun s x => (flips s) ^^ x)
        (if ops.any kills then true else b)) := by
  induction ops with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | neg => simp [kills, act, flips, ih]
    | unknownLeft c => cases c <;> simp [kills, act, flips, ih]
    | unknownRight c => cases c <;> simp [kills, act, flips, ih]

end Spine

/-- Codes of sentences, with `pr` the assertion of derivability. The instances
are the internal arithmetic operations on codes, not extensional operations on
truth values. -/
structure Codes (A : Type) where
  imp : A → A → A
  box : A → A
  pr : A → Prop
  mp : ∀ {p q}, pr (imp p q) → pr p → pr q
  comp : ∀ {p q r}, pr (imp p q) → pr (imp q r) → pr (imp p r)
  share : ∀ {p q r}, pr (imp p (imp q r)) → pr (imp p q) → pr (imp p r)
  nec : ∀ {p}, pr p → pr (box p)
  K : ∀ p q, pr (imp (box (imp p q)) (imp (box p) (box q)))
  four : ∀ p, pr (imp (box p) (box (box p)))
  diagonal : ∀ p, ∃ y, pr (imp y (imp (box y) p)) ∧ pr (imp (imp (box y) p) y)

/-- The proof is uniform in the supplied sentence code. -/
theorem uniformLob {A} (C : Codes A) (p : A) (h : C.pr (C.imp (C.box p) p)) : C.pr p := by
  obtain ⟨y,fwd,back⟩ := C.diagonal p
  have h₁ := C.mp (C.K _ _) (C.nec fwd)
  have h₂ := C.comp h₁ (C.K _ _)
  have h₃ := C.share h₂ (C.four y)
  have h₄ := C.comp h₃ h
  exact C.mp h₄ (C.nec (C.mp back h₄))

/-- This cost inequality does not bound the work of quoting an arbitrary
expanded line: the variable `h` accounts for the explicit target. -/
theorem jointBound (C d k n h notice specialize total : ℕ) (hd : 0 < d)
    (hsize : h ≤ C*(n+1))
    (hn : notice ≤ C*(k+h+1)^d)
    (hs : specialize ≤ C*(n+1)^d)
    (hc : total ≤ k + notice + specialize) :
    total ≤ (1 + C*(C+1)^d + C) * (k+n+1)^d := by
  have he : k+h+1 ≤ (C+1)*(k+n+1) := by
    rw [add_mul, one_mul]
    have hp := Nat.mul_le_mul_left C (show n+1 ≤ k+n+1 by omega)
    omega
  have h₁ : k ≤ (k+n+1)^d := by
    have hp := Nat.pow_le_pow_right (show 0 < k+n+1 by omega) hd
    rw [pow_one] at hp
    omega
  have h₂ := hn.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left he d))
  rw [mul_pow] at h₂
  have h₃ := hs.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (show n+1 ≤ k+n+1 by omega) d))
  calc
    total ≤ k + notice + specialize := hc
    _ ≤ (k+n+1)^d + C*((C+1)^d*(k+n+1)^d) + C*(k+n+1)^d :=
      Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
    _ = _ := by ring

end ExplicitTarget

#print axioms ExplicitTarget.Spine.firstStop
#print axioms ExplicitTarget.uniformLob
#print axioms ExplicitTarget.jointBound

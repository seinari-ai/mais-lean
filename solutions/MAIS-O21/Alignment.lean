import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial simulations and exact agreement of bounded proof predicates.
`B a k` means there is a proof of `a` of written length at most `k`.
The proof uses finite counting, not assumptions about shortest-proof computation. -/

namespace BudgetAlignment

variable {A D : Type} {R : ℕ}

def Padded (R : ℕ) (B : A → ℕ → Prop) (a : A) (k : ℕ) : Prop :=
  ∃ j : ℕ, R ^ (2 ^ j) ≤ k ∧ B a (R ^ (2 ^ j))

/-- A file can be extended to the next permitted length at quadratic cost. -/
theorem next_length (hr : 1 < R) (k : ℕ) :
    ∃ j : ℕ, k ≤ R ^ (2 ^ j) ∧ R ^ (2 ^ j) ≤ R + k ^ 2 := by
  have h : ∃ j : ℕ, k ≤ R ^ (2 ^ j) := by
    refine ⟨k, le_trans (Nat.lt_two_pow_self (n := k)).le ?_⟩
    exact le_trans (Nat.pow_le_pow_left hr k)
      (Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self.le)
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases e : Nat.find h with
  | zero => simp
  | succ j =>
    have hj : R ^ (2 ^ j) < k := Nat.lt_of_not_le (Nat.find_min h (m := j) (by omega))
    rw [Nat.pow_succ, Nat.pow_mul]
    exact (Nat.pow_le_pow_left hj.le 2).trans (Nat.le_add_left _ _)

theorem simulate (B : A → ℕ → Prop) (hm : ∀ a, Monotone (B a))
    (hr : 1 < R) (a : A) (k : ℕ) :
    (B a k → Padded R B a (R + k ^ 2)) ∧ (Padded R B a k → B a k) := by
  constructor
  · intro h
    obtain ⟨j, hj, hj'⟩ := next_length hr k
    exact ⟨j, hj', hm a hj h⟩
  · rintro ⟨j, hj, h⟩
    exact hm a hj h

/-- At each scale there are more distinct easy conclusions than there are short files. -/
def Abundance (R : ℕ) (B : A → ℕ → Prop) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ b : ℕ, ∃ f : Fin (b + 1) → A, Function.Injective f ∧
    (∀ i, B (f i) (k * R)) ∧ ∃ g : {a // B a k} → Fin b, Function.Injective g

theorem fresh (B : A → ℕ → Prop) (hr : 1 < R) (h : Abundance R B) (i : ℕ) :
    ∃ a, B a (R ^ (i + 1)) ∧ ¬ B a (R ^ i) := by
  obtain ⟨b, f, hf, good, g, hg⟩ := h (R ^ i) (Nat.one_le_pow _ _ (by omega))
  rw [Nat.pow_succ]
  by_contra! e
  let t : Fin (b + 1) → {a // B a (R ^ i)} := fun j => ⟨f j, e _ (good j)⟩
  have ht : Function.Injective t := fun _ _ eq => hf (congrArg Subtype.val eq)
  have hh := Fintype.card_le_of_injective (g ∘ t) (hg.comp ht)
  simp at hh

/-- Each new affirmative test forces a new target length, even for a
nonmonotone budget map and a noninjective translation of sentences. -/
theorem forced_growth (B : A → ℕ → Prop) (C : D → ℕ → Prop) (hr : 1 < R)
    (h : Abundance R B) (f : A → D) (q : ℕ → ℕ)
    (agree : ∀ a k, B a k ↔ Padded R C (f a) (q k)) (i : ℕ) :
    R ^ (2 ^ i) ≤ q (R ^ (i + 1)) := by
  induction i with
  | zero =>
    obtain ⟨a, yes, _⟩ := fresh B hr h 0
    obtain ⟨j, hj, _⟩ := (agree _ _).mp yes
    exact (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by decide) (Nat.zero_le j))).trans hj
  | succ i ih =>
    obtain ⟨a, yes, no⟩ := fresh B hr h (i + 1)
    obtain ⟨j, hj, hc⟩ := (agree _ _).mp yes
    have lt : i < j := by
      by_contra! le
      exact no ((agree _ _).mpr ⟨j, le_trans (Nat.pow_le_pow_right (by omega)
        (Nat.pow_le_pow_right (by decide) le)) ih, hc⟩)
    exact (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) lt)).trans hj

private theorem exponential (m : ℕ) : (m + 1) * (2 * m + 3) < 2 ^ (2 * m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, Nat.pow_add]
    nlinarith

/-- A polynomial upper bound on positive inputs can always be written as `c * k^d`. -/
theorem no_alignment (B : A → ℕ → Prop) (C : D → ℕ → Prop) (hr : 1 < R)
    (h : Abundance R B) (f : A → D) (q : ℕ → ℕ) (c d : ℕ)
    (bound : ∀ k : ℕ, 1 ≤ k → q k ≤ c * k ^ d) :
    ¬ ∀ a k, B a k ↔ Padded R C (f a) (q k) := by
  intro agree
  let m := c + d
  let i := 2 * m + 2
  have hc : c ≤ R ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr c)
  have e := (forced_growth B C hr h f q agree i).trans
    ((bound _ (Nat.one_le_pow _ _ (by omega))).trans (Nat.mul_le_mul_right _ hc))
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.pow_le_pow_iff_right hr] at e
  have he : (m + 1) * (i + 1) < 2 ^ i := exponential m
  have hm : c + (i + 1) * d ≤ (m + 1) * (i + 1) := by unfold m; nlinarith
  exact (Nat.not_lt_of_le (e.trans hm)) he

/-- Even arbitrary budgets fail when the sentence map is accompanied by a
polynomial simulation. Clipping the budget preserves every answer. -/
theorem no_alignment_with_simulation (B : A → ℕ → Prop) (C : D → ℕ → Prop)
    (hr : 1 < R) (h : Abundance R B) (f : A → D) (q p : ℕ → ℕ) (c d : ℕ)
    (bound : ∀ k : ℕ, 1 ≤ k → p k ≤ c * k ^ d)
    (sim : ∀ a k, B a k → Padded R C (f a) (p k)) :
    ¬ ∀ a k, B a k ↔ Padded R C (f a) (q k) := by
  intro agree
  apply no_alignment B C hr h f (fun k => min (q k) (p k)) c d
    (fun k hk => (min_le_right _ _).trans (bound k hk))
  intro a k
  constructor
  · intro yes
    rcases le_total (q k) (p k) with hq | hp
    · rw [min_eq_left hq]; exact (agree a k).mp yes
    · rw [min_eq_right hp]; exact sim a k yes
  · rintro ⟨j, hj, hproof⟩
    exact (agree a k).mpr ⟨j, hj.trans (min_le_left _ _), hproof⟩

#print axioms no_alignment_with_simulation
#print axioms next_length
#print axioms simulate
#print axioms fresh
#print axioms forced_growth
#print axioms no_alignment

end BudgetAlignment

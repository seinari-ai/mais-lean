/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MAIS issue #18: a five-state law with zero stochastic cost and positive deterministic cost

Notation follows the issue statement, with `n = 3`, `m = 1` and natural logarithms.
`X = (X₁, X₂, X₃)` has law `768, 128, 128, 128, 384` (in units of `1/1536`) on the words
`000, 011, 101, 110, 111`, and probability zero elsewhere. We index the support by `Fin 5`;
`word w` is the bit string of support point `w`.

A finite auxiliary variable `W` jointly distributed with `X` is a table
`q : Fin k → Fin 5 → ℝ` with `q z w = P(W = z, X = word w)`, nonnegative, with `X`-marginal
`law` (`IsCoupling`). Every finite alphabet for `W` can be relabelled as some `Fin k`, so the
infima below range over all finite couplings and all finite output alphabets.

* `sep q = TC(X | W) = ∑ᵢ H(Xᵢ | W) − H(X | W)`;
* `soft q = r¹_sto(W) = maxᵢ I(W; Xᵢ | X₋ᵢ)`;
* `hard q = r¹_det(W) = maxᵢ H(W | X₋ᵢ)`;
* `rate r ε = inf { r q : q a finite coupling, sep q ≤ ε }`, so `rate soft = R¹_sto` and
  `rate hard = R¹_det`.

All entropies are computed from the tables (`HW`, `HX`), with `0 log 0 = 0` (`Real.negMulLog`).

Main results:

* `five_state`: with `ε = sep witness`, `0 ≤ ε`, `R¹_sto(ε) = 0` and `R¹_det(ε) > 0`.
* `refute`: for every real `C`, the inequality
  `R¹_det(ε + C · R¹_sto(ε)) ≤ C · R¹_sto(ε)` fails for some `ε ≥ 0`.

Proof outline. Split `W` into columns (the conditional mass of each label). `TC` and the
three conditional entropies `H(W | X₋ᵢ)` are sums of per-column terms. Every column has
nonnegative total correlation, so a feasible column has total correlation at most `ε`. A column
with little mass `e` on `111` pays at least `e / 4` in `H(W | X₋₁)`. Columns with `e ≥ 1/8` and
total correlation at most `ε` form a compact set on which the total charge is continuous and
vanishes only at two points whose total correlation exceeds `ε` (exact integer comparisons), so
it is bounded below by some `u > 0`. Hence the charge is at least `c · e` for every feasible
column, and summing gives `∑ᵢ H(W | X₋ᵢ) ≥ c / 4`.
-/

open Real Finset

namespace LatentWitness

/-! ## The law and the information quantities -/

/-- The support words of `X`: `000, 011, 101, 110, 111`. -/
def word : Fin 5 → Fin 3 → Fin 2 :=
  ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

/-- `P(X = word w)`, i.e. `768, 128, 128, 128, 384` over `1536`. -/
noncomputable def law : Fin 5 → ℝ := ![1/2, 1/12, 1/12, 1/12, 1/4]

lemma law_vals : law 0 = 1/2 ∧ law 1 = 1/12 ∧ law 2 = 1/12 ∧ law 3 = 1/12 ∧ law 4 = 1/4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A finite coupling of `X` with a label `W ∈ Fin k`: `q z w = P(W = z, X = word w)`. -/
def IsCoupling {k : ℕ} (q : Fin k → Fin 5 → ℝ) : Prop :=
  (∀ z w, 0 ≤ q z w) ∧ ∀ w, ∑ z, q z w = law w

/-- Joint entropy `H(W, f(X))` of the table `q`, in nats. -/
noncomputable def HW {k : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (q : Fin k → Fin 5 → ℝ) (f : Fin 5 → β) : ℝ :=
  ∑ z, ∑ b, negMulLog (∑ w ∈ univ.filter (fun w => f w = b), q z w)

/-- Entropy `H(f(X))`, in nats. -/
noncomputable def HX {β : Type} [Fintype β] [DecidableEq β] (f : Fin 5 → β) : ℝ :=
  ∑ b, negMulLog (∑ w ∈ univ.filter (fun w => f w = b), law w)

/-- The coordinate `Xᵢ`. -/
def coord (i : Fin 3) (w : Fin 5) : Fin 2 := word w i

/-- The two surviving coordinates `X₋ᵢ`, in increasing order. -/
def drop (i : Fin 3) (w : Fin 5) : Fin 2 × Fin 2 :=
  (word w (i.succAbove 0), word w (i.succAbove 1))

/-- The constant view (so `HW q constView = H(W)`). -/
def constView (_ : Fin 5) : Unit := ()

/-- Separation error `TC(X | W) = ∑ᵢ H(Xᵢ | W) − H(X | W)`. (`word` is injective, so the
support index `id` carries the same information as `X`.) -/
noncomputable def sep {k : ℕ} (q : Fin k → Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 3, (HW q (coord i) - HW q constView) - (HW q id - HW q constView)

/-- `H(W | X₋ᵢ)`. -/
noncomputable def condDrop {k : ℕ} (q : Fin k → Fin 5 → ℝ) (i : Fin 3) : ℝ :=
  HW q (drop i) - HX (drop i)

/-- `H(W | X)`. -/
noncomputable def condX {k : ℕ} (q : Fin k → Fin 5 → ℝ) : ℝ :=
  HW q id - HX id

/-- `I(W; Xᵢ | X₋ᵢ) = H(W | X₋ᵢ) − H(W | X)`. -/
noncomputable def cmi {k : ℕ} (q : Fin k → Fin 5 → ℝ) (i : Fin 3) : ℝ :=
  condDrop q i - condX q

/-- Stochastic redundancy `r¹_sto(W) = maxᵢ I(W; Xᵢ | X₋ᵢ)`. -/
noncomputable def soft {k : ℕ} (q : Fin k → Fin 5 → ℝ) : ℝ :=
  max (cmi q 0) (max (cmi q 1) (cmi q 2))

/-- Deterministic redundancy `r¹_det(W) = maxᵢ H(W | X₋ᵢ)`. -/
noncomputable def hard {k : ℕ} (q : Fin k → Fin 5 → ℝ) : ℝ :=
  max (condDrop q 0) (max (condDrop q 1) (condDrop q 2))

/-- `R(ε) = inf { r(W) : W a finite coupling with TC(X | W) ≤ ε }`. -/
noncomputable def rate (r : ∀ {k : ℕ}, (Fin k → Fin 5 → ℝ) → ℝ) (ε : ℝ) : ℝ :=
  sInf {s | ∃ (k : ℕ) (q : Fin k → Fin 5 → ℝ), IsCoupling q ∧ sep q ≤ ε ∧ r q = s}

/-- The stochastic latent: label `0` carries `765/1536` of `000`; label `1` carries the rest. -/
noncomputable def witness : Fin 2 → Fin 5 → ℝ :=
  ![![765/1536, 0, 0, 0, 0], ![3/1536, 1/12, 1/12, 1/12, 1/4]]

/-! ## Elementary inequalities -/

/-- `fib s x = x log (s / x)`: the conditional-entropy contribution of mass `x` of one label
inside a fibre of mass `s`. -/
noncomputable def fib (s x : ℝ) : ℝ := negMulLog x + x * log s

lemma fib_zero (s : ℝ) : fib s 0 = 0 := by simp [fib]

lemma fib_self (s : ℝ) : fib s s = 0 := by simp [fib, negMulLog]

lemma fib_nonneg {s x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) : 0 ≤ fib s x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [fib]
  have : log x ≤ log s := log_le_log h hs
  simp only [fib, negMulLog]
  nlinarith

lemma fib_eq_zero {s x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) (h0 : fib s x = 0) : x = 0 ∨ x = s := by
  rcases hx.eq_or_lt with rfl | h
  · exact Or.inl rfl
  rcases hs.eq_or_lt with rfl | h'
  · exact Or.inr rfl
  have : log x < log s := log_lt_log h h'
  simp only [fib, negMulLog] at h0
  nlinarith

/-- `log y ≤ y − 1` in the form `v − x ≤ v log v − v log x`. -/
lemma gibbs {v x : ℝ} (hv : 0 ≤ v) (hx : 0 < x) : v - x ≤ v * log v - v * log x := by
  rcases hv.eq_or_lt with rfl | h
  · simp; linarith
  have h1 := log_le_sub_one_of_pos (div_pos hx h)
  rw [log_div hx.ne' h.ne'] at h1
  have h2 : v * (log x - log v) ≤ v * (x / v - 1) := mul_le_mul_of_nonneg_left h1 h.le
  have h3 : v * (x / v - 1) = x - v := by field_simp
  nlinarith

lemma fib_ge {s x : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : x - x ^ 2 / s ≤ fib s x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [fib]
  have h1 := log_le_sub_one_of_pos (div_pos h hs)
  rw [log_div h.ne' hs.ne'] at h1
  have h2 : x * (log x - log s) ≤ x * (x / s - 1) := mul_le_mul_of_nonneg_left h1 h.le
  have h3 : x * (x / s - 1) = x ^ 2 / s - x := by field_simp
  simp only [fib, negMulLog]
  nlinarith

/-- Summing a fibre over labels: `∑ z, -xz log xz = -s log s + ∑ z, fib s xz` when `∑ xz = s`. -/
lemma sum_negMulLog {k : ℕ} (x : Fin k → ℝ) {s : ℝ} (hs : ∑ z, x z = s) :
    ∑ z, negMulLog (x z) = negMulLog s + ∑ z, fib s (x z) := by
  simp only [fib, Finset.sum_add_distrib, ← Finset.sum_mul, hs, negMulLog]
  ring

/-! ## Column decompositions -/

/-- Per-column `H(X₁ | ·) + H(X₂ | ·) + H(X₃ | ·)` numerators. -/
noncomputable def colCoord (v : Fin 5 → ℝ) : ℝ :=
  (negMulLog (v 0 + v 1) + negMulLog (v 2 + v 3 + v 4)) +
  (negMulLog (v 0 + v 2) + negMulLog (v 1 + v 3 + v 4)) +
  (negMulLog (v 0 + v 3) + negMulLog (v 1 + v 2 + v 4))

/-- Per-column total correlation (unnormalised: `t · TC` of the column law, `t` its mass). -/
noncomputable def tc (v : Fin 5 → ℝ) : ℝ :=
  colCoord v - (negMulLog (v 0) + negMulLog (v 1) + negMulLog (v 2) + negMulLog (v 3) +
    negMulLog (v 4)) - 2 * negMulLog (v 0 + v 1 + v 2 + v 3 + v 4)

/-- Per-column contribution to `H(W | X₋₁) + H(W | X₋₂) + H(W | X₋₃)`. -/
noncomputable def charge (v : Fin 5 → ℝ) : ℝ :=
  (fib (1/2) (v 0) + fib (1/3) (v 1 + v 4) + fib (1/12) (v 2) + fib (1/12) (v 3)) +
  (fib (1/2) (v 0) + fib (1/3) (v 2 + v 4) + fib (1/12) (v 1) + fib (1/12) (v 3)) +
  (fib (1/2) (v 0) + fib (1/3) (v 3 + v 4) + fib (1/12) (v 1) + fib (1/12) (v 2))

section decomposition
variable {k : ℕ} (q : Fin k → Fin 5 → ℝ)

lemma HW_coord0 : HW q (coord 0) = ∑ z, (negMulLog (q z 0 + q z 1) +
    negMulLog (q z 2 + q z 3 + q z 4)) := by
  simp [HW, coord, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two]

lemma HW_coord1 : HW q (coord 1) = ∑ z, (negMulLog (q z 0 + q z 2) +
    negMulLog (q z 1 + q z 3 + q z 4)) := by
  simp [HW, coord, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two]

lemma HW_coord2 : HW q (coord 2) = ∑ z, (negMulLog (q z 0 + q z 3) +
    negMulLog (q z 1 + q z 2 + q z 4)) := by
  simp [HW, coord, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two]

lemma HW_id : HW q id = ∑ z, (negMulLog (q z 0) + negMulLog (q z 1) + negMulLog (q z 2) +
    negMulLog (q z 3) + negMulLog (q z 4)) := by
  simp [HW, Finset.sum_filter, Fin.sum_univ_five]

lemma HW_const : HW q constView = ∑ z, negMulLog (q z 0 + q z 1 + q z 2 + q z 3 + q z 4) := by
  simp [HW, constView, Fin.sum_univ_five]

lemma sep_eq : sep q = ∑ z, tc (q z) := by
  simp only [sep, Fin.sum_univ_three, HW_coord0, HW_coord1, HW_coord2, HW_id, HW_const, tc,
    colCoord, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

lemma HW_drop0 : HW q (drop 0) = ∑ z, (negMulLog (q z 0) + negMulLog (q z 1 + q z 4) +
    negMulLog (q z 2) + negMulLog (q z 3)) := by
  simp [HW, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
    Fintype.sum_prod_type, Fin.succAbove]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

lemma HW_drop1 : HW q (drop 1) = ∑ z, (negMulLog (q z 0) + negMulLog (q z 2 + q z 4) +
    negMulLog (q z 1) + negMulLog (q z 3)) := by
  simp [HW, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
    Fintype.sum_prod_type, Fin.succAbove]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

lemma HW_drop2 : HW q (drop 2) = ∑ z, (negMulLog (q z 0) + negMulLog (q z 3 + q z 4) +
    negMulLog (q z 1) + negMulLog (q z 2)) := by
  simp [HW, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
    Fintype.sum_prod_type, Fin.succAbove]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

variable {q}

lemma marg (hq : IsCoupling q) (w : Fin 5) : ∑ z, q z w = law w := hq.2 w

lemma marg2 (hq : IsCoupling q) (w w' : Fin 5) : ∑ z, (q z w + q z w') = law w + law w' := by
  rw [Finset.sum_add_distrib, hq.2, hq.2]

lemma condDrop0 (hq : IsCoupling q) : condDrop q 0 = ∑ z, (fib (1/2) (q z 0) +
    fib (1/3) (q z 1 + q z 4) + fib (1/12) (q z 2) + fib (1/12) (q z 3)) := by
  have hX : HX (drop 0) = negMulLog (law 0) + negMulLog (law 1 + law 4) +
      negMulLog (law 2) + negMulLog (law 3) := by
    simp [HX, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
      Fintype.sum_prod_type, Fin.succAbove]
    ring
  rw [condDrop, HW_drop0, hX]
  simp only [Finset.sum_add_distrib]
  rw [sum_negMulLog (fun z => q z 0) (marg hq 0), sum_negMulLog (fun z => q z 2) (marg hq 2),
    sum_negMulLog (fun z => q z 3) (marg hq 3),
    sum_negMulLog (fun z => q z 1 + q z 4) (marg2 hq 1 4)]
  obtain ⟨h0, h1, h2, h3, h4⟩ := law_vals
  rw [h0, h1, h2, h3, h4]
  norm_num
  ring

lemma condDrop1 (hq : IsCoupling q) : condDrop q 1 = ∑ z, (fib (1/2) (q z 0) +
    fib (1/3) (q z 2 + q z 4) + fib (1/12) (q z 1) + fib (1/12) (q z 3)) := by
  have hX : HX (drop 1) = negMulLog (law 0) + negMulLog (law 2 + law 4) +
      negMulLog (law 1) + negMulLog (law 3) := by
    simp [HX, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
      Fintype.sum_prod_type, Fin.succAbove]
    ring
  rw [condDrop, HW_drop1, hX]
  simp only [Finset.sum_add_distrib]
  rw [sum_negMulLog (fun z => q z 0) (marg hq 0), sum_negMulLog (fun z => q z 1) (marg hq 1),
    sum_negMulLog (fun z => q z 3) (marg hq 3),
    sum_negMulLog (fun z => q z 2 + q z 4) (marg2 hq 2 4)]
  obtain ⟨h0, h1, h2, h3, h4⟩ := law_vals
  rw [h0, h1, h2, h3, h4]
  norm_num
  ring

lemma condDrop2 (hq : IsCoupling q) : condDrop q 2 = ∑ z, (fib (1/2) (q z 0) +
    fib (1/3) (q z 3 + q z 4) + fib (1/12) (q z 1) + fib (1/12) (q z 2)) := by
  have hX : HX (drop 2) = negMulLog (law 0) + negMulLog (law 3 + law 4) +
      negMulLog (law 1) + negMulLog (law 2) := by
    simp [HX, drop, word, Finset.sum_filter, Fin.sum_univ_five, Fin.sum_univ_two,
      Fintype.sum_prod_type, Fin.succAbove]
    ring
  rw [condDrop, HW_drop2, hX]
  simp only [Finset.sum_add_distrib]
  rw [sum_negMulLog (fun z => q z 0) (marg hq 0), sum_negMulLog (fun z => q z 1) (marg hq 1),
    sum_negMulLog (fun z => q z 2) (marg hq 2),
    sum_negMulLog (fun z => q z 3 + q z 4) (marg2 hq 3 4)]
  obtain ⟨h0, h1, h2, h3, h4⟩ := law_vals
  rw [h0, h1, h2, h3, h4]
  norm_num
  ring

lemma condX_eq (hq : IsCoupling q) : condX q = ∑ z, (fib (1/2) (q z 0) +
    fib (1/12) (q z 1) + fib (1/12) (q z 2) + fib (1/12) (q z 3) + fib (1/4) (q z 4)) := by
  have hX : HX id = negMulLog (law 0) + negMulLog (law 1) + negMulLog (law 2) +
      negMulLog (law 3) + negMulLog (law 4) := by
    simp [HX, Finset.sum_filter, Fin.sum_univ_five]
  rw [condX, HW_id, hX]
  simp only [Finset.sum_add_distrib]
  rw [sum_negMulLog (fun z => q z 0) (marg hq 0), sum_negMulLog (fun z => q z 1) (marg hq 1),
    sum_negMulLog (fun z => q z 2) (marg hq 2), sum_negMulLog (fun z => q z 3) (marg hq 3),
    sum_negMulLog (fun z => q z 4) (marg hq 4)]
  obtain ⟨h0, h1, h2, h3, h4⟩ := law_vals
  rw [h0, h1, h2, h3, h4]
  norm_num
  ring

lemma sum_condDrop (hq : IsCoupling q) :
    condDrop q 0 + condDrop q 1 + condDrop q 2 = ∑ z, charge (q z) := by
  rw [condDrop0 hq, condDrop1 hq, condDrop2 hq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rfl

/-- The two-point divergence behind `I(W; Xᵢ | X₋ᵢ)`: mass `b` of the word with `Xᵢ` flipped
and mass `e` of `111`, inside their common fibre of mass `1/3`. -/
noncomputable def pairDiv (b e : ℝ) : ℝ := fib (1/3) (b + e) - fib (1/12) b - fib (1/4) e

lemma cmi0 (hq : IsCoupling q) : cmi q 0 = ∑ z, pairDiv (q z 1) (q z 4) := by
  rw [cmi, condDrop0 hq, condX_eq hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [pairDiv]; ring

lemma cmi1 (hq : IsCoupling q) : cmi q 1 = ∑ z, pairDiv (q z 2) (q z 4) := by
  rw [cmi, condDrop1 hq, condX_eq hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [pairDiv]; ring

lemma cmi2 (hq : IsCoupling q) : cmi q 2 = ∑ z, pairDiv (q z 3) (q z 4) := by
  rw [cmi, condDrop2 hq, condX_eq hq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [pairDiv]; ring

end decomposition

/-! ## Total correlation of a column -/

lemma word_bound {v m0 m1 m2 t : ℝ} (hv : 0 ≤ v) (h0 : v ≤ m0) (h1 : v ≤ m1) (h2 : v ≤ m2)
    (ht : v ≤ t) (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    v - m0 * m1 * m2 / t ^ 2 ≤ v * (log v + 2 * log t - log m0 - log m1 - log m2) := by
  rcases hv.eq_or_lt with rfl | hpos
  · have : 0 ≤ m0 * m1 * m2 / t ^ 2 := by positivity
    simp only [zero_mul]; linarith
  have p0 : 0 < m0 := hpos.trans_le h0
  have p1 : 0 < m1 := hpos.trans_le h1
  have p2 : 0 < m2 := hpos.trans_le h2
  have pt : 0 < t := hpos.trans_le ht
  have hP : log (m0 * m1 * m2 / t ^ 2) = log m0 + log m1 + log m2 - 2 * log t := by
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  have g := gibbs hpos.le (show 0 < m0 * m1 * m2 / t ^ 2 by positivity)
  rw [hP] at g
  nlinarith

/-- Every column has nonnegative total correlation (Gibbs' inequality). -/
lemma tc_nonneg {v : Fin 5 → ℝ} (hv : ∀ w, 0 ≤ v w) : 0 ≤ tc v := by
  have a := hv 0; have b := hv 1; have c := hv 2; have d := hv 3; have e := hv 4
  set t := v 0 + v 1 + v 2 + v 3 + v 4 with ht
  have w0 := word_bound (m0 := v 0 + v 1) (m1 := v 0 + v 2) (m2 := v 0 + v 3) (t := t) a
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have w1 := word_bound (m0 := v 0 + v 1) (m1 := v 1 + v 3 + v 4) (m2 := v 1 + v 2 + v 4)
    (t := t) b (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have w2 := word_bound (m0 := v 2 + v 3 + v 4) (m1 := v 0 + v 2) (m2 := v 1 + v 2 + v 4)
    (t := t) c (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have w3 := word_bound (m0 := v 2 + v 3 + v 4) (m1 := v 1 + v 3 + v 4) (m2 := v 0 + v 3)
    (t := t) d (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have w4 := word_bound (m0 := v 2 + v 3 + v 4) (m1 := v 1 + v 3 + v 4) (m2 := v 1 + v 2 + v 4)
    (t := t) e (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  -- the five product weights sum to at most `t`
  have hS : (v 0 + v 1) * (v 0 + v 2) * (v 0 + v 3) / t ^ 2 +
      (v 0 + v 1) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4) / t ^ 2 +
      (v 2 + v 3 + v 4) * (v 0 + v 2) * (v 1 + v 2 + v 4) / t ^ 2 +
      (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 0 + v 3) / t ^ 2 +
      (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4) / t ^ 2 ≤ t := by
    have hle : (v 0 + v 1) * (v 0 + v 2) * (v 0 + v 3) +
        (v 0 + v 1) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4) +
        (v 2 + v 3 + v 4) * (v 0 + v 2) * (v 1 + v 2 + v 4) +
        (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 0 + v 3) +
        (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4) ≤ t ^ 3 := by
      have hdiff : t ^ 3 - ((v 0 + v 1) * (v 0 + v 2) * (v 0 + v 3) +
          (v 0 + v 1) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4) +
          (v 2 + v 3 + v 4) * (v 0 + v 2) * (v 1 + v 2 + v 4) +
          (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 0 + v 3) +
          (v 2 + v 3 + v 4) * (v 1 + v 3 + v 4) * (v 1 + v 2 + v 4)) =
          (v 0 + v 1) * (v 0 + v 2) * (v 1 + v 2 + v 4) +
          (v 0 + v 1) * (v 1 + v 3 + v 4) * (v 0 + v 3) +
          (v 2 + v 3 + v 4) * (v 0 + v 2) * (v 0 + v 3) := by
        rw [ht]; ring
      have : 0 ≤ (v 0 + v 1) * (v 0 + v 2) * (v 1 + v 2 + v 4) +
          (v 0 + v 1) * (v 1 + v 3 + v 4) * (v 0 + v 3) +
          (v 2 + v 3 + v 4) * (v 0 + v 2) * (v 0 + v 3) := by positivity
      linarith
    rcases (show 0 ≤ t by positivity).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    rw [← add_div, ← add_div, ← add_div, ← add_div, div_le_iff₀ (by positivity)]
    nlinarith
  have key : tc v = v 0 * (log (v 0) + 2 * log t - log (v 0 + v 1) - log (v 0 + v 2) -
        log (v 0 + v 3)) +
      v 1 * (log (v 1) + 2 * log t - log (v 0 + v 1) - log (v 1 + v 3 + v 4) -
        log (v 1 + v 2 + v 4)) +
      v 2 * (log (v 2) + 2 * log t - log (v 2 + v 3 + v 4) - log (v 0 + v 2) -
        log (v 1 + v 2 + v 4)) +
      v 3 * (log (v 3) + 2 * log t - log (v 2 + v 3 + v 4) - log (v 1 + v 3 + v 4) -
        log (v 0 + v 3)) +
      v 4 * (log (v 4) + 2 * log t - log (v 2 + v 3 + v 4) - log (v 1 + v 3 + v 4) -
        log (v 1 + v 2 + v 4)) := by
    simp only [tc, colCoord, negMulLog, ← ht]
    ring
  rw [key]
  linarith

/-- Total correlation is homogeneous of degree one. -/
lemma tc_smul (c : ℝ) (v : Fin 5 → ℝ) : tc (fun w => c * v w) = c * tc v := by
  simp only [tc, colCoord, ← mul_add, negMulLog_mul]
  ring

/-- The stochastic latent's second column, in units of `1/1536`. -/
noncomputable def vA : Fin 5 → ℝ := ![3, 128, 128, 128, 384]
/-- The heavy zero-charge column with no mass on `000`. -/
noncomputable def vB : Fin 5 → ℝ := ![0, 128, 128, 128, 384]
/-- The heavy zero-charge column with all of `000`. -/
noncomputable def vC : Fin 5 → ℝ := ![768, 128, 128, 128, 384]

set_option exponentiation.threshold 4000 in
lemma tcA_lt_tcB : tc vA < tc vB := by
  have h : ((3 : ℝ) ^ 3 * 128 ^ 384 * 771 ^ 1542) < 768 ^ 1536 * 131 ^ 393 := by
    exact_mod_cast (show (3 ^ 3 * 128 ^ 384 * 771 ^ 1542 : ℕ) < 768 ^ 1536 * 131 ^ 393 by decide)
  have hl := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow, log_pow] at hl
  push_cast at hl
  simp [tc, colCoord, vA, vB, negMulLog]
  norm_num
  linarith

set_option exponentiation.threshold 4000 in
lemma tcA_lt_tcC : tc vA < tc vC := by
  have h : ((896 : ℝ) ^ 2688 * 3 ^ 3 * 771 ^ 1542) < 768 ^ 768 * 1536 ^ 3072 * 131 ^ 393 := by
    exact_mod_cast (show (896 ^ 2688 * 3 ^ 3 * 771 ^ 1542 : ℕ) < 768 ^ 768 * 1536 ^ 3072 * 131 ^ 393
      by decide)
  have hl := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, log_pow, log_pow] at hl
  push_cast at hl
  simp [tc, colCoord, vA, vC, negMulLog]
  norm_num
  linarith

/-! ## The stochastic side -/

lemma pairDiv_nonneg {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) : 0 ≤ pairDiv b e := by
  rcases (add_nonneg hb he).eq_or_lt with h | h
  · have hb0 : b = 0 := by linarith
    have he0 : e = 0 := by linarith
    subst hb0 he0
    simp [pairDiv, fib]
  set s := b + e with hs
  have g1 := gibbs hb (show 0 < s / 4 by positivity)
  have g2 := gibbs he (show 0 < 3 * s / 4 by positivity)
  have l1 : log (s / 4) = log s - log 4 := log_div h.ne' (by norm_num)
  have l2 : log (3 * s / 4) = log 3 + log s - log 4 := by
    rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) h.ne']
  have l3 : log (1 / 3 : ℝ) = - log 3 := by simp
  have l4 : log (1 / 4 : ℝ) = - log 4 := by simp
  have l5 : log (1 / 12 : ℝ) = - (log 3 + log 4) := by
    rw [one_div, log_inv, show (12 : ℝ) = 3 * 4 by norm_num, log_mul (by norm_num) (by norm_num)]
  have key : pairDiv b e = (b * log b - b * log (s / 4)) + (e * log e - e * log (3 * s / 4)) := by
    simp only [pairDiv, fib, negMulLog, l1, l2, l3, l4, l5, ← hs]
    ring
  rw [key]
  linarith

lemma pairDiv_self : pairDiv (1/12) (1/4) = 0 := by
  simp only [pairDiv, show (1/12 : ℝ) + 1/4 = 1/3 by norm_num, fib_self]
  ring

lemma pairDiv_self' : pairDiv 12⁻¹ 4⁻¹ = 0 := by simpa only [one_div] using pairDiv_self

lemma pairDiv_zero : pairDiv 0 0 = 0 := by simp [pairDiv, fib]

lemma cmi_nonneg {k : ℕ} {q : Fin k → Fin 5 → ℝ} (hq : IsCoupling q) (i : Fin 3) :
    0 ≤ cmi q i := by
  have h0 : 0 ≤ cmi q 0 := by
    rw [cmi0 hq]; exact Finset.sum_nonneg fun z _ => pairDiv_nonneg (hq.1 z 1) (hq.1 z 4)
  have h1 : 0 ≤ cmi q 1 := by
    rw [cmi1 hq]; exact Finset.sum_nonneg fun z _ => pairDiv_nonneg (hq.1 z 2) (hq.1 z 4)
  have h2 : 0 ≤ cmi q 2 := by
    rw [cmi2 hq]; exact Finset.sum_nonneg fun z _ => pairDiv_nonneg (hq.1 z 3) (hq.1 z 4)
  fin_cases i
  exacts [h0, h1, h2]

lemma soft_nonneg {k : ℕ} {q : Fin k → Fin 5 → ℝ} (hq : IsCoupling q) : 0 ≤ soft q :=
  (cmi_nonneg hq 0).trans (le_max_left _ _)

lemma witness_coupling : IsCoupling witness := by
  refine ⟨fun z w => ?_, fun w => ?_⟩
  · fin_cases z <;> fin_cases w <;> simp [witness] <;> norm_num
  · fin_cases w <;> norm_num [witness, law, Fin.sum_univ_two]

lemma soft_witness : soft witness = 0 := by
  have h0 : cmi witness 0 = 0 := by
    rw [cmi0 witness_coupling, Fin.sum_univ_two]; simp [witness, pairDiv_self', pairDiv_zero]
  have h1 : cmi witness 1 = 0 := by
    rw [cmi1 witness_coupling, Fin.sum_univ_two]; simp [witness, pairDiv_self', pairDiv_zero]
  have h2 : cmi witness 2 = 0 := by
    rw [cmi2 witness_coupling, Fin.sum_univ_two]; simp [witness, pairDiv_self', pairDiv_zero]
  simp [soft, h0, h1, h2]

/-- The separation budget of the stochastic latent, `ε = TC(X | Y)`. -/
lemma sep_witness : sep witness = tc vA / 1536 := by
  have h0 : tc (witness 0) = 0 := by
    simp [tc, colCoord, witness]; ring
  have h1 : witness 1 = fun w => (1 / 1536) * vA w := by
    funext w; fin_cases w <;> simp [witness, vA] <;> norm_num
  rw [sep_eq, Fin.sum_univ_two, h0, h1, tc_smul]
  ring

lemma sep_witness_nonneg : 0 ≤ sep witness := by
  rw [sep_eq]
  exact Finset.sum_nonneg fun z _ => tc_nonneg fun w => witness_coupling.1 z w

/-! ## The deterministic side -/

lemma box {k : ℕ} {q : Fin k → Fin 5 → ℝ} (hq : IsCoupling q) (z : Fin k) (w : Fin 5) :
    q z w ≤ law w := by
  rw [← hq.2 w]
  exact Finset.single_le_sum (fun z _ => hq.1 z w) (Finset.mem_univ z)

lemma col_tc_le {k : ℕ} {q : Fin k → Fin 5 → ℝ} (hq : IsCoupling q) (z : Fin k) :
    tc (q z) ≤ sep q := by
  rw [sep_eq]
  exact Finset.single_le_sum (fun z _ => tc_nonneg fun w => hq.1 z w) (Finset.mem_univ z)

lemma charge_nonneg {v : Fin 5 → ℝ} (h0 : ∀ w, 0 ≤ v w) (h1 : ∀ w, v w ≤ law w) :
    0 ≤ charge v := by
  obtain ⟨l0, l1, l2, l3, l4⟩ := law_vals
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3; have a4 := h0 4
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3; have b4 := h1 4
  rw [l0] at b0; rw [l1] at b1; rw [l2] at b2; rw [l3] at b3; rw [l4] at b4
  have f0 := fib_nonneg a0 b0
  have f1 := fib_nonneg a1 b1
  have f2 := fib_nonneg a2 b2
  have f3 := fib_nonneg a3 b3
  have g1 := fib_nonneg (add_nonneg a1 a4) (show v 1 + v 4 ≤ 1/3 by linarith)
  have g2 := fib_nonneg (add_nonneg a2 a4) (show v 2 + v 4 ≤ 1/3 by linarith)
  have g3 := fib_nonneg (add_nonneg a3 a4) (show v 3 + v 4 ≤ 1/3 by linarith)
  simp only [charge]
  linarith

/-- Heavy columns within budget: `e ≥ 1/8` and `tc ≤ ε`. -/
def heavy : Set (Fin 5 → ℝ) :=
  Set.Icc 0 law ∩ {v | 1/8 ≤ v 4} ∩ {v | tc v ≤ sep witness}

lemma heavy_compact : IsCompact heavy := by
  have c1 : IsClosed {v : Fin 5 → ℝ | 1/8 ≤ v 4} :=
    isClosed_le continuous_const (continuous_apply 4)
  have c2 : IsClosed {v : Fin 5 → ℝ | tc v ≤ sep witness} :=
    isClosed_le (by unfold tc colCoord; fun_prop) continuous_const
  exact (isCompact_Icc.inter_right c1).inter_right c2

/-- On heavy columns within budget, the charge vanishes nowhere. -/
lemma charge_pos_heavy {v : Fin 5 → ℝ} (hv : v ∈ heavy) : 0 < charge v := by
  obtain ⟨⟨⟨h0, h1⟩, he⟩, htc⟩ := hv
  replace he : 1/8 ≤ v 4 := he
  replace htc : tc v ≤ sep witness := htc
  have h0' : ∀ w, 0 ≤ v w := fun w => h0 w
  have h1' : ∀ w, v w ≤ law w := fun w => h1 w
  rcases (charge_nonneg h0' h1').eq_or_lt with hz | hpos
  swap; · exact hpos
  exfalso
  obtain ⟨l0, l1, l2, l3, l4⟩ := law_vals
  have a0 := h0' 0; have a1 := h0' 1; have a2 := h0' 2; have a3 := h0' 3; have a4 := h0' 4
  have b0 := h1' 0; have b1 := h1' 1; have b2 := h1' 2; have b3 := h1' 3; have b4 := h1' 4
  rw [l0] at b0; rw [l1] at b1; rw [l2] at b2; rw [l3] at b3; rw [l4] at b4
  have f0 := fib_nonneg a0 b0
  have f1 := fib_nonneg a1 b1
  have f2 := fib_nonneg a2 b2
  have f3 := fib_nonneg a3 b3
  have g1 := fib_nonneg (add_nonneg a1 a4) (show v 1 + v 4 ≤ 1/3 by linarith)
  have g2 := fib_nonneg (add_nonneg a2 a4) (show v 2 + v 4 ≤ 1/3 by linarith)
  have g3 := fib_nonneg (add_nonneg a3 a4) (show v 3 + v 4 ≤ 1/3 by linarith)
  simp only [charge] at hz
  have z0 : fib (1/2) (v 0) = 0 := by linarith
  have z1 : fib (1/3) (v 1 + v 4) = 0 := by linarith
  have z2 : fib (1/3) (v 2 + v 4) = 0 := by linarith
  have z3 : fib (1/3) (v 3 + v 4) = 0 := by linarith
  have e1 := fib_eq_zero (add_nonneg a1 a4) (show v 1 + v 4 ≤ 1/3 by linarith) z1
  have e2 := fib_eq_zero (add_nonneg a2 a4) (show v 2 + v 4 ≤ 1/3 by linarith) z2
  have e3 := fib_eq_zero (add_nonneg a3 a4) (show v 3 + v 4 ≤ 1/3 by linarith) z3
  have v4 : v 4 = 1/4 := by
    rcases e1 with e1 | e1 <;> linarith
  have v1 : v 1 = 1/12 := by rcases e1 with e1 | e1 <;> linarith
  have v2 : v 2 = 1/12 := by rcases e2 with e2 | e2 <;> linarith
  have v3 : v 3 = 1/12 := by rcases e3 with e3 | e3 <;> linarith
  rw [sep_witness] at htc
  rcases fib_eq_zero a0 b0 z0 with v0 | v0
  · have : v = fun w => (1 / 1536) * vB w := by
      funext w; fin_cases w <;> simp [vB, v0, v1, v2, v3, v4] <;> norm_num
    rw [this, tc_smul] at htc
    linarith [tcA_lt_tcB]
  · have : v = fun w => (1 / 1536) * vC w := by
      funext w; fin_cases w <;> simp [vC, v0, v1, v2, v3, v4] <;> norm_num
    rw [this, tc_smul] at htc
    linarith [tcA_lt_tcC]

lemma heavy_bound : ∃ u : ℝ, 0 < u ∧ ∀ v ∈ heavy, u ≤ charge v := by
  rcases heavy.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by simp [he]⟩
  obtain ⟨v0, hv0, hmin⟩ := heavy_compact.exists_isMinOn hne
    (by unfold charge fib; fun_prop : Continuous charge).continuousOn
  exact ⟨charge v0, charge_pos_heavy hv0, fun v hv => hmin hv⟩

/-- Every feasible column pays at least `c` times its mass on `111`. -/
lemma column_bound : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 5 → ℝ, (∀ w, 0 ≤ v w) → (∀ w, v w ≤ law w) →
    tc v ≤ sep witness → c * v 4 ≤ charge v := by
  obtain ⟨u, hu, hub⟩ := heavy_bound
  refine ⟨min (4 * u) (1/4), lt_min (by linarith) (by norm_num), fun v h0 h1 htc => ?_⟩
  obtain ⟨l0, l1, l2, l3, l4⟩ := law_vals
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3; have a4 := h0 4
  have b0 := h1 0; have b1 := h1 1; have b2 := h1 2; have b3 := h1 3; have b4 := h1 4
  rw [l0] at b0; rw [l1] at b1; rw [l2] at b2; rw [l3] at b3; rw [l4] at b4
  have hc1 : min (4 * u) (1/4) ≤ 4 * u := min_le_left _ _
  have hc2 : min (4 * u) (1/4) ≤ 1/4 := min_le_right _ _
  have hc0 : 0 ≤ min (4 * u) (1/4) := le_of_lt (lt_min (by linarith) (by norm_num))
  rcases le_or_gt (v 4) (1/8) with hl | hh
  · -- light column: the fibre `{011, 111}` alone pays `e / 4`
    have f0 := fib_nonneg a0 b0
    have f1 := fib_nonneg a1 b1
    have f2 := fib_nonneg a2 b2
    have f3 := fib_nonneg a3 b3
    have g2 := fib_nonneg (add_nonneg a2 a4) (show v 2 + v 4 ≤ 1/3 by linarith)
    have g3 := fib_nonneg (add_nonneg a3 a4) (show v 3 + v 4 ≤ 1/3 by linarith)
    have g1 := fib_ge (add_nonneg a1 a4) (show (0 : ℝ) < 1/3 by norm_num)
    have hx : (v 1 + v 4) - (v 1 + v 4) ^ 2 / (1/3) ≥ 3/8 * (v 1 + v 4) := by
      have : (v 1 + v 4) ^ 2 / (1/3) = 3 * (v 1 + v 4) ^ 2 := by field_simp
      rw [this]; nlinarith
    have : min (4 * u) (1/4) * v 4 ≤ 1/4 * v 4 := mul_le_mul_of_nonneg_right hc2 a4
    simp only [charge]
    nlinarith
  · -- heavy column
    have hv : v ∈ heavy := ⟨⟨⟨fun w => h0 w, fun w => h1 w⟩, hh.le⟩, htc⟩
    have := hub v hv
    have : min (4 * u) (1/4) * v 4 ≤ 4 * u * (1/4) := by
      have := mul_le_mul hc1 b4 a4 (by linarith)
      linarith
    linarith

/-- Every finite coupling within the budget has `r¹_det ≥ c / 12`. -/
lemma hard_bound : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (q : Fin k → Fin 5 → ℝ), IsCoupling q →
    sep q ≤ sep witness → c / 12 ≤ hard q := by
  obtain ⟨c, hc, hcol⟩ := column_bound
  refine ⟨c, hc, fun k q hq hsep => ?_⟩
  have hsum : c / 4 ≤ condDrop q 0 + condDrop q 1 + condDrop q 2 := by
    rw [sum_condDrop hq]
    calc c / 4 = ∑ z, c * q z 4 := by
          rw [← Finset.mul_sum, hq.2 4, law_vals.2.2.2.2]; ring
      _ ≤ ∑ z, charge (q z) := Finset.sum_le_sum fun z _ =>
          hcol (q z) (fun w => hq.1 z w) (fun w => box hq z w) ((col_tc_le hq z).trans hsep)
  have m0 : condDrop q 0 ≤ hard q := le_max_left _ _
  have m1 : condDrop q 1 ≤ hard q := (le_max_left _ _).trans (le_max_right _ _)
  have m2 : condDrop q 2 ≤ hard q := (le_max_right _ _).trans (le_max_right _ _)
  linarith

/-! ## Main results -/

/-- At the budget `ε = TC(X | Y)` of the stochastic latent, `R¹_sto(ε) = 0 < R¹_det(ε)`. -/
theorem five_state :
    0 ≤ sep witness ∧ rate soft (sep witness) = 0 ∧ 0 < rate hard (sep witness) := by
  refine ⟨sep_witness_nonneg, ?_, ?_⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨2, witness, witness_coupling, le_rfl, soft_witness⟩, ?_⟩
    rintro s ⟨k, q, hq, -, rfl⟩
    exact soft_nonneg hq
  · obtain ⟨c, hc, hb⟩ := hard_bound
    have : c / 12 ≤ rate hard (sep witness) := by
      refine le_csInf ⟨hard witness, 2, witness, witness_coupling, le_rfl, rfl⟩ ?_
      rintro s ⟨k, q, hq, hs, rfl⟩
      exact hb k q hq hs
    linarith

/-- No real constant `C` makes `R¹_det(ε + C R¹_sto(ε)) ≤ C R¹_sto(ε)` hold for all `ε ≥ 0`. -/
theorem refute :
    ∀ C : ℝ, ¬ ∀ ε : ℝ, 0 ≤ ε → rate hard (ε + C * rate soft ε) ≤ C * rate soft ε := by
  intro C h
  obtain ⟨h0, hs, hd⟩ := five_state
  have := h _ h0
  rw [hs, mul_zero, add_zero] at this
  linarith

end LatentWitness

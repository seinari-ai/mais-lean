import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebraic and finite-tree certificates for MAIS-O29. Entropy here is in nats. -/

namespace EntropyBudget

/-- Secant identity for the calibrated threshold experiment. -/
theorem secant (x y z a b c : ℝ) (hx : a + b*x ≠ 0) (hy : a + b*y ≠ 0) :
    c*(x-z)/(a+b*x) - c*(y-z)/(a+b*y) =
      c*(a+b*z)*(x-y)/((a+b*x)*(a+b*y)) := by
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

/-- Derivative bound for a conditional gap, including small positive slice masses. -/
theorem ratio_bound (a d da dd l : ℝ) (hd : 0 < d)
    (ha : |a| ≤ d) (h₁ : |da| ≤ d/l) (h₂ : |dd| ≤ d/l) :
    |(da*d - a*dd)/d^2| ≤ 2/l := by
  rw [abs_div, abs_of_pos (sq_pos_of_pos hd), div_le_iff₀ (sq_pos_of_pos hd)]
  calc
    _ ≤ |da*d| + |a*dd| := abs_sub _ _
    _ = |da| * d + |a| * |dd| := by rw [abs_mul, abs_mul, abs_of_pos hd]
    _ ≤ d/l * d + d * (d/l) := add_le_add (mul_le_mul_of_nonneg_right h₁ hd.le)
      (mul_le_mul ha h₂ (abs_nonneg _) hd.le)
    _ = _ := by ring

/-- The two score increments are `(1-p)*a` and `-p*a`. -/
theorem branch_square (p a t : ℝ) :
    p*(t+(1-p)*a)^2 + (1-p)*(t-p*a)^2 = t^2 + a^2*p*(1-p) := by ring

noncomputable def entropy (p : ℝ) := -p*Real.log p - (1-p)*Real.log (1-p)

theorem entropy_cost (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    2 * p * (1-p) ≤ entropy p := by
  have h := sub_pos.mpr hq
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le
  have v := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
  unfold entropy
  linarith

/-- A finite adaptive experiment, evaluated at any one true parameter. Each
node stores a response probability and the derivative of its log odds. -/
inductive Experiment (B : ℝ) where
  | done
  | ask (p a : ℝ) (hp : 0 < p) (hq : p < 1) (ha : a^2 ≤ B)
      (yes no : Experiment B)

namespace Experiment
variable {B : ℝ}

/-- Expected square of the full path score when the incoming score is `t`. -/
def second : Experiment B → ℝ → ℝ
  | .done, t => t^2
  | .ask p a _ _ _ y n, t => p * y.second (t+(1-p)*a) + (1-p)*n.second (t-p*a)

/-- Expected information content of the path when `l` nats have already been read. -/
noncomputable def surprise : Experiment B → ℝ → ℝ
  | .done, l => l
  | .ask p _ _ _ _ y n, l => p*y.surprise (l-Real.log p) + (1-p)*n.surprise (l-Real.log (1-p))

/-- The score second moment is controlled by path entropy, even for a different
query at each history and variable stopping depth. -/
theorem charge (E : Experiment B) (t l : ℝ) :
    2*(E.second t - t^2) ≤ B*(E.surprise l - l) := by
  induction E generalizing t l with
  | done => simp [second, surprise]
  | ask p a hp hq ha y n iy ino =>
    have h := sub_pos.mpr hq
    have hB := le_trans (sq_nonneg a) ha
    have cy := mul_le_mul_of_nonneg_left
      (iy (t+(1-p)*a) (l-Real.log p)) hp.le
    have cn := mul_le_mul_of_nonneg_left
      (ino (t-p*a) (l-Real.log (1-p))) h.le
    have cp := mul_le_mul_of_nonneg_right ha (mul_nonneg hp.le h.le)
    have ce := mul_le_mul_of_nonneg_left (entropy_cost p hp hq) hB
    unfold entropy at ce
    rw [second, surprise]
    linarith only [cy, cn, cp, ce, branch_square p a t]

theorem fisher_le_entropy (E : Experiment B) :
    2 * E.second 0 ≤ B * E.surprise 0 := by simpa using E.charge 0 0
end Experiment

/-- For a fixed design a monotone bit's Fisher information is bounded
by its total variation density times a logit slope bound. -/
theorem fixed_charge (p a b : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (ha : |a| ≤ b) :
    a^2 * p * (1-p) ≤ b * |a * p * (1-p)| := by
  have hv := sub_nonneg.mpr hq
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hv]
  have h := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg (abs_nonneg a) hp) hv)
  calc
    _ = |a| * (|a| * p * (1-p)) := by rw [← sq_abs]; ring
    _ ≤ _ := h

/-- The noise side of the crossover for a fixed design. -/
theorem two_scales (a b h : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 ≤ h) :
    min (b*a^2*h^2) (a*h) ≤ 2*(a*h)^2 / (1/b + a*h) := by
  have hpos : 0 < 1/b + a*h := by positivity
  rw [le_div_iff₀ hpos]
  set m := min (b*a^2*h^2) (a*h)
  have h₁ : m ≤ b*a^2*h^2 := min_le_left _ _
  have h₂ : m ≤ a*h := min_le_right _ _
  have u := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 1/b by positivity)
  have v := mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha.le hh)
  have e : b*a^2*h^2*(1/b) = (a*h)^2 := by field_simp
  rw [e] at u
  linarith

/-- A tournament winner is at most the sum of comparison tolerances below
any contender. This also handles a variable number of rows per vertex. -/
inductive Wins (h : ℝ) : ℕ → ℝ → ℝ → Prop where
  | same (x : ℝ) : Wins h 0 x x
  | next {n : ℕ} {x y z : ℝ} (w : Wins h n x y) (cmp : y ≤ z + h) : Wins h (n+1) x z

theorem tournament {h : ℝ} {n : ℕ} {x y : ℝ} (w : Wins h n x y) :
    x ≤ y + n*h := by
  induction w with
  | same => simp
  | next _ c ih => push_cast; linarith

/-- Any nonzero omitted row competed against a selected true endpoint. -/
theorem omitted {h : ℝ} {n : ℕ} {x y : ℝ} (w : Wins h n x y) (hy : y ≤ 2*h) :
    x ≤ (n+2)*h := by linarith [tournament w]

/-- Risk below the inverse-temperature scale forces an entropy debit. -/
theorem debit (r b d N H C : ℝ) (hr : 0 < r) (hb : 0 < b) (hd : 0 ≤ d)
    (fine : r ≤ 1/b) (capacity : H + d*Real.log (1/r) ≤ N+C) :
    H ≤ N - d*Real.log b + C := by
  have h : b ≤ 1/r := (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact (le_div_iff₀ hb).mp fine)
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hb h) hd
  linarith

#print axioms secant
#print axioms ratio_bound
#print axioms branch_square
#print axioms entropy_cost
#print axioms Experiment.charge
#print axioms Experiment.fisher_le_entropy
#print axioms fixed_charge
#print axioms two_scales
#print axioms tournament
#print axioms omitted
#print axioms debit

end EntropyBudget

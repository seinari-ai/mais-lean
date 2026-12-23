import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer certificates for the ordered address search in MAIS-O26. -/

namespace Address

/-- A block `[a,a+w]` in `[0,n]` contains a dyadic interval of length
`n / 2^l` with `2^l * w < 4*n`. All tests are in integer arithmetic. -/
theorem block (a w n : ℕ) (hw : 0 < w) (h : a+w ≤ n) :
    ∃ l k : ℕ, 2^l*w < 4*n ∧ a*2^l ≤ k*n ∧ (k+1)*n ≤ (a+w)*2^l ∧ k < 2^l := by
  have hn : 0 < n := by omega
  have ex : ∃ i : ℕ, 2*n ≤ 2^i*w := by
    refine ⟨2*n, Nat.lt_two_pow_self.le.trans ?_⟩
    exact Nat.le_mul_of_pos_right _ hw
  let l := Nat.find ex
  have hlo : 2*n ≤ 2^l*w := Nat.find_spec ex
  have hhi : 2^l*w < 4*n := by
    cases e : l with
    | zero => simp; omega
    | succ i =>
      have e' : i < Nat.find ex := by change i < l; omega
      have hi : 2^i*w < 2*n := Nat.lt_of_not_le (Nat.find_min ex e')
      rw [Nat.pow_succ]; nlinarith
  let k := a*2^l/n + 1
  have hp : a*2^l ≤ k*n := by
    rw [Nat.mul_comm k]; exact (Nat.lt_mul_div_succ _ hn).le
  have hq : (k+1)*n ≤ (a+w)*2^l := by
    have hd := Nat.div_mul_le_self (a*2^l) n
    unfold k; nlinarith
  refine ⟨l, k, hhi, hp, hq, ?_⟩
  have he : (k+1)*n ≤ 2^l*n := hq.trans (by rw [Nat.mul_comm (2^l)]; exact Nat.mul_le_mul_right _ h)
  by_contra! hh
  exact (Nat.not_lt_of_le he) (Nat.mul_lt_mul_of_pos_right (by omega) hn)

/-- Disjoint ordered blocks give disjoint ordered dyadic intervals. -/
theorem ordered (a b k j l t n : ℕ) (hn : 0 < n) (hab : a ≤ b)
    (h : (k+1)*n ≤ a*2^l) (h' : b*2^t ≤ j*n) :
    (k+1)*2^t ≤ j*2^l := by
  have p := calc
    (k+1)*2^t*n = (k+1)*n*2^t := by ring
    _ ≤ a*2^l*2^t := Nat.mul_le_mul_right _ h
    _ ≤ b*2^l*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hab)
    _ = b*2^t*2^l := by ring
    _ ≤ j*n*2^l := Nat.mul_le_mul_right _ h'
    _ = j*2^l*n := by ring
  by_contra! hgt
  exact (Nat.not_lt_of_le p) (Nat.mul_lt_mul_of_pos_right hgt hn)

/-- A path records the number of unsearched coordinates, the number of
possible addresses and the accumulated worst-case lengths of the chosen codes. -/
inductive Path : ℕ → ℕ → ℕ → Prop
  | leaf : Path 0 1 0
  | step {d n w q l : ℕ} (cost : 2^l*w ≤ 4*n) (tail : Path d w q) :
      Path (d+1) n (l+q)

theorem telescope {d n q : ℕ} (p : Path d n q) : 2^q ≤ 4^d*n := by
  induction p with
  | leaf => simp
  | @step d n w q l cost _ ih =>
    calc
      2^(l+q) = 2^l * 2^q := Nat.pow_add ..
      _ ≤ 2^l * (4^d*w) := Nat.mul_le_mul_left _ ih
      _ = 4^d * (2^l*w) := by ring
      _ ≤ 4^d * (4*n) := Nat.mul_le_mul_left _ cost
      _ = 4^(d+1)*n := by ring

theorem query_bound {d n q : ℕ} (p : Path d n q) : q ≤ Nat.log 2 n + 2*d := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have e := lt_of_le_of_lt (telescope p) (Nat.mul_lt_mul_of_pos_left h (by exact Nat.pow_pos (by decide)))
  have eq : 4^d * 2^(Nat.log 2 n).succ = 2^(2*d + (Nat.log 2 n).succ) := by
    rw [Nat.pow_add, Nat.pow_mul]
  rw [eq, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at e
  omega

/-- The two degree-one margin tests at μ=1/4 pin a probability exactly. -/
theorem pinned (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1/4 ≤ |x/2| ∧ 1/4 ≤ |(1-x)/2|) ↔ x = 1/2 := by
  rw [abs_of_nonneg (by linarith : 0 ≤ x/2), abs_of_nonneg (by linarith : 0 ≤ (1-x)/2)]
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

/-- No fixed multiplier compares the edgeless dimension with the largest DAG dimension. -/
theorem dimension_gap (c : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ c*m < 2^m-1 := by
  have grow (j : ℕ) : (j+1)*(2*j+3) < 2^(2*j+2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, Nat.pow_add]
      nlinarith
  refine ⟨2*c+2, by omega, ?_⟩
  have e : c*(2*c+2) + 1 < 2^(2*c+2) := by nlinarith [grow c]
  omega

#print axioms block
#print axioms ordered
#print axioms telescope
#print axioms query_bound
#print axioms pinned
#print axioms dimension_gap

end Address

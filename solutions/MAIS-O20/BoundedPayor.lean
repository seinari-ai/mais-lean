import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Payor and a literal proof-search comparison
*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The first argument is parametric in arithmetic derivations. The second calculates
with the syntax and file sizes of a particular PA proof language. See PROOF_NOTE.
-/
namespace BoundedPayor
abbrev Budget := ℕ → ℕ

/- A budget label includes its presentation. In particular extensional equality of
   its standard values does not identify the graph used under a box. -/
structure Arithmetic (F B : Type) where
  imp : F → F → F
  box : B → F → F
  all : ℕ → F → Prop
  tail : ℕ → ℕ → F → Prop
  atNum : ℕ → F → Prop
  leOn : ℕ → B → B → Prop
  C : ℕ
  c : ℕ
  qd : ℕ → B
  combine : B → B → B
  value : B → Budget
  qdCost : ∀ n k, value (qd n) k = C + 2*n + Nat.log 2 k
  mpCost : ∀ a b k, value (combine a b) k = value a k + value b k + c
  weaken : ∀ p u, ∃ n, all n (imp p (imp u p))
  spec : ∀ {n p}, all n p → ∃ m, all m (box (qd n) p)
  dist : ∀ a b p q, ∃ m, all m (imp (box a (imp p q)) (imp (box b p) (box (combine a b) q)))
  mono : ∀ {t a b}, leOn t a b → ∀ q, ∃ m, tail t m (imp (box a q) (box b q))
  restrict : ∀ t {n p}, all n p → ∃ m, tail t m p
  mp : ∀ {t n m p q}, tail t n (imp p q) → tail t m p → ∃ j, tail t j q
  chain : ∀ {t n m p q r}, tail t n (imp p q) → tail t m (imp q r) → ∃ j, tail t j (imp p r)
  -- Closed file search: the positive branch supplies an actual proof; the
  -- negative branch supplies a proof of nonexistence by a finite computation.
  inspect : ∀ f p k, atNum k p ∨ ∀ q, atNum k (imp (box f p) q)
  intro : ∀ {k p}, atNum k p → ∀ u, atNum k (imp u p)
  fill : ∀ {t n p}, tail t n p → (∀ k ≤ t, atNum k p) → ∃ m, all m p

namespace Arithmetic
variable {F B : Type} (S : Arithmetic F B)
def Q (f : B) (p : F) := S.imp (S.box f p) p

theorem front (f : B) (p : F) (k : ℕ) : S.atNum k (S.Q f p) := by
  rcases S.inspect f p k with h|h
  · exact S.intro h _
  · exact h p

/-- `K` is the threshold of the second certificate. `N` includes every finite-prefix
    proof, the guard introductions, and the actual first comparison. -/
theorem payor {f g : B} {p : F} {n₀ : ℕ}
    (prem : S.all n₀ (S.imp (S.box g (S.Q f p)) p))
    (T K : ℕ → ℕ)
    (first : ∀ n, S.leOn (T n) (S.combine (S.qd n) f) g)
    (second : ∀ n, S.leOn (K n) (S.qd n) g) :
    ∃ t N m, S.all t (S.imp p (S.Q f p)) ∧ S.all N (S.Q f p) ∧ S.tail (K N) m p := by
  obtain ⟨t, ht⟩ := S.weaken p (S.box f p)
  obtain ⟨_, hq⟩ := S.spec ht
  obtain ⟨_, hd⟩ := S.dist (S.qd t) f p (S.Q f p)
  obtain ⟨_, h₁⟩ := S.restrict (T t) hd
  obtain ⟨_, h₂⟩ := S.restrict (T t) hq
  obtain ⟨_, h₃⟩ := S.mp h₁ h₂
  obtain ⟨_, h₄⟩ := S.mono (first t) (S.Q f p)
  obtain ⟨_, h₅⟩ := S.chain h₃ h₄
  obtain ⟨_, hp⟩ := S.restrict (T t) prem
  obtain ⟨_, h₆⟩ := S.chain h₅ hp
  obtain ⟨N, hn⟩ := S.fill h₆ (fun k _ => S.front f p k)
  obtain ⟨_, h₇⟩ := S.spec hn
  obtain ⟨_, h₈⟩ := S.restrict (K N) h₇
  obtain ⟨_, h₉⟩ := S.mono (second N) (S.Q f p)
  obtain ⟨_, h₁₀⟩ := S.mp h₉ h₈
  obtain ⟨_, h₁₁⟩ := S.restrict (K N) prem
  obtain ⟨m, hm⟩ := S.mp h₁₁ h₁₀
  exact ⟨t,N,m,ht,hn,hm⟩

/-- Certificate manipulations occur in the theory and keep their graph labels. -/
structure Numerals where
  factor : ℕ
  scale : ℕ → B
  add : B → B → B
  bump : ℕ → ℕ
  start : ∀ n f, S.leOn (bump n) (S.combine (S.qd n) f) (add f (scale factor))
  finish : ∀ n f, S.leOn (bump n) (S.qd n) (add f (scale factor))
  trans : ∀ {a b c t u}, S.leOn t a b → S.leOn u b c → S.leOn (max t u) a c

theorem test_pair (D : S.Numerals) {f g : B} {p : F} {n₀ : ℕ}
    (prem : S.all n₀ (S.imp (S.box g (S.Q f p)) p))
    (U : ℕ → ℕ) (family : ∀ b, S.leOn (U b) (D.add f (D.scale b)) g) :
    ∃ t N m, S.all t (S.imp p (S.Q f p)) ∧ S.all N (S.Q f p) ∧
      S.tail (max (D.bump N) (U D.factor)) m p :=
  S.payor prem (fun n => max (D.bump n) (U D.factor)) (fun n => max (D.bump n) (U D.factor))
    (fun n => D.trans (D.start n f) (family D.factor)) (fun n => D.trans (D.finish n f) (family D.factor))
end Arithmetic

namespace File
/-- Digits before the terminator, with one digit for zero. -/
def d (k : ℕ) := Nat.log 2 k / 8 + 1
inductive Op | pb | fb | machine (i : ℕ) deriving DecidableEq
inductive F where
 | run (s : Op) (n : ℕ) (t : Op) (j : ℕ)
 | both (a b : F)
 | imp (a b : F)
 | box (n : ℕ) (a : F)
 | kernel (code size width : ℕ) -- other syntax, including universals
open F

def Op.cost : Op → ℕ | .machine i => 2 + d i | _ => 1
def Op.width : Op → ℕ | .machine i => d i | _ => 0
def size : F → ℕ
 | run s n t j => 1 + s.cost + (d n+1) + t.cost + (d j+1)
 | both a b | imp a b => 1 + size a + size b
 | box n a => 1 + (d n + 1) + size a
 | kernel _ s _ => s
def width : F → ℕ
 | run s n t j => max (max s.width (d n)) (max t.width (d j))
 | both a b | imp a b => max (width a) (width b)
 | box n a => max (d n) (width a)
 | kernel _ _ w => w
def fee : F → ℕ
 | run .. => 0
 | both a b => 14 + 5 * width (both a b)
 | imp a b => fee b - fee a
 | box _ a => fee a
 | kernel _ _ w => 14 + 5*w

def action (k : ℕ) := run .pb k .pb k
def joint (k : ℕ) := both (action k) (action k)
def target (k : ℕ) := imp (box k (joint k)) (joint k)

def search : Op → ℕ → Op → ℕ → Option F
 | .pb, k, t, j => let c := both (run .pb k t j) (run t j .pb k); some (imp (box k c) c)
 | .fb, k, t, j => some (run t j .fb k)
 | .machine _, _, _, _ => none

/-- Elaboration of the consequent of an existential elimination. -/
inductive Reads (n : ℕ) (z : F) : F → Prop
 | direct : Reads n z (box n z)
 | call {s t j} : search s n t j = some z → Reads n z (run s n t j)
 | pair {a b} : Reads n z a → Reads n z b → Reads n z (both a b)

/-- Typing of an open proof transformer, indexed by input, output, signed
    upper bound on raw length increase, and actual length of the script. -/
inductive Script (x : F) : F → ℤ → ℕ → Prop
 | var : Script x x 0 1
 | left {a b i u} : Script x (both a b) i u → Script x a (i+1) (u+1)
 | weaken {a i u} (b : F) : Script x a i u →
    Script x (imp b a) (i + 1 + ↑(size b)) (1 + size b + u)

/-- `H` checks the base derivation, `T` checks syntax-directed instantiation.
    `r` in `base` counts the part beyond the initial block. -/
inductive Checked (H : F → ℕ → Prop) (T : ℕ → ℕ → F → Prop) : F → ℕ → Prop
 | base {a r} : H a r → Checked H T a (80+r)
 | inst {c s w r a k} : Checked H T (kernel c s w) r → T c k a → Checked H T a (r+d k+2)
 | quote {a r} (k : ℕ) : Checked H T a r → r + fee a ≤ k → Checked H T (box k a) (r+d k+2)
 | left {a b r} : Checked H T (both a b) r → Checked H T a (r+1)
 | weak {a r} (b : F) : Checked H T a r → Checked H T (imp b a) (1+size b+r)
 | mp {a b r s} : Checked H T (imp a b) r → Checked H T a s → Checked H T b (1+r+s)
 | intro {x z y i u} (n : ℕ) : Script x z i u → Reads n z y →
      i + ↑(fee z) ≤ ↑(fee x) → Checked H T (imp (box n x) y) (1 + (d n+1) + size x + size y + u)

variable {H : F → ℕ → Prop} {T : ℕ → ℕ → F → Prop}

/-- The signed budget test implies a genuine map on arbitrary raw files. -/
theorem realize {x z i u} (h : Script x z i u) {r} (p : Checked H T x r) :
    ∃ s, Checked H T z s ∧ (s : ℤ) = r + i := by
  induction h with
  | var => exact ⟨_, p, by omega⟩
  | left _ ih => obtain ⟨_, q, hq⟩ := ih; exact ⟨_, q.left, by omega⟩
  | weaken b _ ih =>
    obtain ⟨_, q, hq⟩ := ih
    exact ⟨_, Checked.weak b q, by omega⟩

theorem distribute {a b r s} (p : Checked H T (imp a b) r) (q : Checked H T a s) :
    ∃ t, Checked H T b t ∧ t + fee b ≤ (r + fee (imp a b)) + (s + fee a) + 1 := by
  exact ⟨_, .mp p q, by simp only [fee]; omega⟩

theorem qd_price {r old newW k : ℕ} (h : newW ≤ max old (d k)) :
    r + d k + 2 + (14 + 5*newW) ≤ 10 + 2*(r + (14 + 5*old)) + Nat.log 2 k := by
  unfold d at *; omega

theorem fee_bound (a : F) : fee a ≤ 14 + 5 * width a := by
  induction a with
  | run => simp only [fee]; omega
  | both => exact le_rfl
  | kernel => exact le_rfl
  | imp _ _ _ h => simp only [fee, width]; omega
  | box _ _ h => simp only [fee, width]; omega

theorem specialize {c s w k r a} (p : Checked H T (kernel c s w) r)
    (t : T c k a) (hw : width a ≤ max w (d k)) :
    ∃ j, Checked H T a j ∧ j + fee a ≤ 10 + 2 * (r + fee (kernel c s w)) + Nat.log 2 k := by
  exact ⟨_, .inst p t, le_trans (Nat.add_le_add_left (fee_bound a) _) (qd_price hw)⟩

theorem quote_cost {m a r} (p : Checked H T a r) (h : r + fee a ≤ m) :
    ∃ j, Checked H T (box m a) j ∧ j + fee (box m a) ≤ 2*m+3 := by
  refine ⟨_, .quote m p h, ?_⟩
  have := Nat.log_le_self 2 m
  simp only [fee, d]; omega

theorem joint_fee (k : ℕ) : fee (joint k) = 14 + 5*d k := by
  simp [joint, action, fee, width, Op.width]

theorem literal_file (H T) (k : ℕ) : Checked H T (target k) (39+14*d k) := by
  have hr : Reads k (target k) (action k) := .call rfl
  have hs := Script.weaken (box k (joint k)) (Script.var (x := joint k))
  have hp : Checked H T (target k) (1 + (d k+1) + size (joint k) + size (joint k) +
      (1 + size (box k (joint k)) + 1)) := by
    apply Checked.intro k hs (Reads.pair hr hr)
    change _ + (fee (target k) : ℤ) ≤ _
    have hz : fee (target k) = 0 := by simp [target, fee]
    rw [hz, joint_fee]; simp only [joint, action, size, Op.cost]; omega
  convert hp using 1
  simp only [joint, action, size, Op.cost]; omega

theorem fits (k : ℕ) (h : 53 ≤ k) : 39 + 14*d k ≤ k := by
  have hp := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have hbig : ∀ j : ℕ, 8 ≤ j → 53 + 2*j ≤ 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  by_cases hh : 8 ≤ Nat.log 2 k
  · have := hbig _ hh; unfold d; omega
  · unfold d; omega

/-- A Boolean test on short proof trees, not an arithmetic truth predicate. -/
def ok : F → Prop
 | run s n t j => ¬ (s = .fb ∧ t = .fb ∧ n = j)
 | both a b => ok a ∧ ok b
 | imp a b => ok a → ok b
 | box _ a => ok a
 | kernel .. => False

theorem reads_ok {n z y} (h : Reads n z y) (hz : ok z) : ok y := by
  induction h with
  | direct => exact hz
  | pair _ _ h₁ h₂ => exact ⟨h₁,h₂⟩
  | @call s t j he =>
    simp only [ok]; rintro ⟨rfl,rfl,rfl⟩
    simp [search] at he; subst z; simp [ok] at hz

theorem script_ok {x z i u} (h : Script x z i u) (hx : ok x) : ok z := by
  induction h with
  | var => exact hx
  | left _ ih => exact ih.1
  | weaken _ _ ih => exact fun _ => ih

theorem short_ok {a r} (p : Checked H T a r) (h : r < 80) : ok a := by
  induction p with
  | base _ => omega
  | inst _ _ ih => exact False.elim (ih (by omega))
  | quote _ _ _ ih => exact ih (by omega)
  | left _ ih => exact (ih (by omega)).1
  | weak _ _ ih => exact fun _ => ih (by omega)
  | mp _ _ ih hj => exact ih (by omega) (hj (by omega))
  | intro _ hs hy _ => exact fun hx => reads_ok hy (script_ok hs hx)

variable (H : F → ℕ → Prop) (T : ℕ → ℕ → F → Prop)

def wins (s : Op) (k : ℕ) :=
  ∃ y r, search s k s k = some y ∧ Checked H T y r ∧ r + fee y ≤ k

theorem pb (k : ℕ) (h : 53 ≤ k) : wins H T .pb k := by
  refine ⟨target k, _, rfl, literal_file H T k, ?_⟩
  have hz : fee (target k) = 0 := by simp [target, fee]
  rw [hz, Nat.add_zero]; exact fits k h

theorem fb (k : ℕ) (h : k < 80) : ¬ wins H T .fb k := by
  rintro ⟨y,r,he,hv,hr⟩
  simp only [search, Option.some.injEq] at he; subst y
  have hn := short_ok hv (by omega)
  simp [ok] at hn

def Tail (s : Op) (K : ℕ) := ∀ k ≥ K, wins H T s k

theorem comparison_all : (∃ K ≤ 53, Tail H T .pb K ∧ ∀ j, Tail H T .pb j → K ≤ j) ∧
    ∀ K, Tail H T .fb K → 80 ≤ K := by
  classical
  have ha : ∃ K, Tail H T .pb K := ⟨53,pb H T⟩
  exact ⟨⟨Nat.find ha, Nat.find_min' ha (pb H T), Nat.find_spec ha, fun _ hj => Nat.find_min' ha hj⟩,
    fun K hk => le_of_not_gt (fun h => fb H T K h (hk K le_rfl))⟩

theorem certified_map {x z i u n r} (s : Script x z i u) (h : Checked H T x r)
    (cap : r + fee x ≤ n) (test : i + ↑(fee z) ≤ ↑(fee x)) :
    ∃ j, Checked H T z j ∧ j + fee z ≤ n := by
  obtain ⟨j,q,hq⟩ := realize s h
  exact ⟨j,q,by omega⟩
end File

/-! ## Independent arithmetic estimates for the comparison route -/
namespace Comparison
def lobDomLHS (C_S c_S d1 M extra extraLog : ℕ) (Exp : ℕ → ℕ) (k : ℕ) : ℕ :=
  C_S + 2 * d1 + 2 * c_S + M + extra + (2 + extraLog) * Nat.log 2 k + Exp (M + Nat.log 2 k)

def ValidLobTail (C_S c_S d1 M extra extraLog : ℕ) (Exp : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ k > K, lobDomLHS C_S c_S d1 M extra extraLog Exp k ≤ k
/-- Elementary pure-`ℕ` bound: for `c ≥ 1` and `k ≥ max 16 (4 * c^2)`, `2 * c * log₂ k ≤ k`. -/
theorem two_mul_const_log2_le (c k : ℕ) (h16 : 16 ≤ k) (hsq : 4 * c ^ 2 ≤ k) :
    2 * c * Nat.log 2 k ≤ k := by
  have hpow : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlog4 : 4 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) h16
  have hm2 : (Nat.log 2 k) ^ 2 ≤ 2 ^ Nat.log 2 k := by
    have : ∀ m, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => decide
      | succ n hn ih =>
        have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := this
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    exact this _ hlog4
  have hlog_sq : (Nat.log 2 k) ^ 2 ≤ k := le_trans hm2 hpow
  have hprod : (2 * c * Nat.log 2 k) ^ 2 ≤ k ^ 2 := by
    calc (2 * c * Nat.log 2 k) ^ 2
        = (4 * c ^ 2) * (Nat.log 2 k) ^ 2 := by ring
      _ ≤ k * k := Nat.mul_le_mul hsq hlog_sq
      _ = k ^ 2 := by ring
  nlinarith

/-- **Full-tail validity for LINEAR expansion `Exp(m) = e * m + e0`** (evaluating
`Exp` at `g(k) = M + log₂ k` for EVERY `k > K_lin`). -/
def linearLobCutoff (C_S c_S d1 M extra extraLog e e0 : ℕ) : ℕ :=
  let cLog := 2 + extraLog + e
  max 16 (max (4 * cLog ^ 2) (2 * (C_S + 2 * d1 + 2 * c_S + e0 + (1 + e) * M + extra)))

theorem valid_lob_tail_linear (C_S c_S d1 M extra extraLog e e0 : ℕ) :
    ValidLobTail C_S c_S d1 M extra extraLog (fun m => e * m + e0)
      (linearLobCutoff C_S c_S d1 M extra extraLog e e0) := by
  intro k hk
  unfold linearLobCutoff at hk
  dsimp only at hk
  have h16 : 16 ≤ k := by omega
  have hsq : 4 * (2 + extraLog + e) ^ 2 ≤ k := by omega
  have hlin : 2 * (C_S + 2 * d1 + 2 * c_S + e0 + (1 + e) * M + extra) ≤ k := by omega
  have hlog := two_mul_const_log2_le (2 + extraLog + e) k h16 hsq
  unfold lobDomLHS
  nlinarith

/-- Elementary pure-`ℕ` growth lemma: whenever `1 ≤ r` and `2 * r ≤ x`, `(x + 1)^r ≤ 2 * x^r`. -/
theorem pow_succ_le_two_mul_pow {r x : ℕ} (hr : 1 ≤ r) (hx : 2 * r ≤ x) :
    (x + 1) ^ r ≤ 2 * x ^ r := by
  have hkey : ∀ j, j ≤ r → (x + 1) ^ j * (2 * r - j) ≤ 2 * r * x ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ r := by omega
      have hih := ih hj'
      have hstep : (x + 1) * (2 * r - (j + 1)) ≤ x * (2 * r - j) := by
        have h1 : 2 * r - j = (2 * r - (j + 1)) + 1 := by omega
        have h2 : 2 * r - (j + 1) ≤ x := by omega
        rw [h1]
        nlinarith
      calc (x + 1) ^ (j + 1) * (2 * r - (j + 1))
          = (x + 1) ^ j * ((x + 1) * (2 * r - (j + 1))) := by rw [pow_succ]; ring
        _ ≤ (x + 1) ^ j * (x * (2 * r - j)) := Nat.mul_le_mul_left _ hstep
        _ = x * ((x + 1) ^ j * (2 * r - j)) := by ring
        _ ≤ x * (2 * r * x ^ j) := Nat.mul_le_mul_left _ hih
        _ = 2 * r * x ^ (j + 1) := by rw [pow_succ]; ring
  have hfin := hkey r le_rfl
  have hsub : 2 * r - r = r := by omega
  rw [hsub] at hfin
  nlinarith

/-- **Full-tail validity for POLYNOMIAL expansion `Exp(m) = e * m^r`** (`1 ≤ r`,
`2 * r ≤ M`), evaluating `Exp` at `g(k) = M + log₂ k` for EVERY `k > K_poly`. -/
theorem valid_lob_tail_poly (C_S c_S d1 M extra extraLog e r L0 : ℕ)
    (hr : 1 ≤ r) (hM : 2 * r ≤ M)
    (hL0_exp : 2 * e * (M + L0) ^ r ≤ 2 ^ L0)
    (hL0_lin : 2 * (C_S + 2 * d1 + 2 * c_S + M + extra + (2 + extraLog) * L0) ≤ 2 ^ L0)
    (hL0_step : 2 * (2 + extraLog) ≤ 2 ^ L0) :
    ValidLobTail C_S c_S d1 M extra extraLog (fun m => e * m ^ r)
      (max 1 (2 * (C_S + 2 * d1 + 2 * c_S + M + extra + (2 + extraLog) * L0 + e * (M + L0) ^ r))) := by
  intro k hk
  set B := C_S + 2 * d1 + 2 * c_S + M + extra
  set cLog := 2 + extraLog
  have hk_pos : 0 < k := by omega
  have hk_big : 2 * (B + cLog * L0 + e * (M + L0) ^ r) < k := by omega
  by_cases hL : Nat.log 2 k ≤ L0
  · unfold lobDomLHS
    have hpow_le : (M + Nat.log 2 k) ^ r ≤ (M + L0) ^ r := Nat.pow_le_pow_left (by omega) r
    have hmul_le : e * (M + Nat.log 2 k) ^ r ≤ e * (M + L0) ^ r := Nat.mul_le_mul_left e hpow_le
    have hlin_le : cLog * Nat.log 2 k ≤ cLog * L0 := Nat.mul_le_mul_left cLog hL
    dsimp only [B, cLog] at hk_big hlin_le ⊢
    omega
  · have hLge : L0 ≤ Nat.log 2 k := by omega
    have hpow_k : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hexp_all : ∀ L, L0 ≤ L → 2 * e * (M + L) ^ r ≤ 2 ^ L := by
      intro L hLe
      induction L, hLe using Nat.le_induction with
      | base => exact hL0_exp
      | succ n hn ih =>
        have hsucc : (M + (n + 1)) ^ r ≤ 2 * (M + n) ^ r := by
          have := pow_succ_le_two_mul_pow hr (x := M + n) (by omega)
          simpa [Nat.add_assoc] using this
        calc 2 * e * (M + (n + 1)) ^ r
            ≤ 2 * e * (2 * (M + n) ^ r) := Nat.mul_le_mul_left (2 * e) hsucc
          _ = 2 * (2 * e * (M + n) ^ r) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    have hlin_all : ∀ L, L0 ≤ L → 2 * (B + cLog * L) ≤ 2 ^ L := by
      intro L hLe
      induction L, hLe using Nat.le_induction with
      | base => exact hL0_lin
      | succ n hn ih =>
        have h2n : 2 ^ L0 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
        have hstep : 2 * cLog ≤ 2 ^ n := le_trans hL0_step h2n
        rw [pow_succ]
        nlinarith
    have h1 := hexp_all (Nat.log 2 k) hLge
    have h2 := hlin_all (Nat.log 2 k) hLge
    have h1' : 2 * (e * (M + Nat.log 2 k) ^ r) ≤ 2 ^ Nat.log 2 k := by
      have : 2 * (e * (M + Nat.log 2 k) ^ r) = 2 * e * (M + Nat.log 2 k) ^ r := by ring
      omega
    unfold lobDomLHS
    dsimp only [B, cLog] at h2 ⊢
    omega

/-- **Full-tail validity for SUBEXPONENTIAL expansion `Exp(m) ≈ 2^(m / log₂ m)`**
(evaluating `Exp` at `g(k) = M + log₂ k` for EVERY `k > 2 ^ L0`!).
For any rational lower bound `p / q ≤ log₂(M + L0)` (`1 ≤ q < p`, i.e., `2^p ≤ (M + L0)^q`),
every `m ≥ M + L0` satisfies `m / log₂ m ≤ q * m / p`, so `⌈2^(m / log₂ m)⌉ ≤ 2^((q*m + p - 1) / p)`.
Whenever `q * M + p ≤ (p - q) * L0`, this proves `ValidLobTail ... Exp (2 ^ L0)` across
the ENTIRE tail `k > 2 ^ L0`! -/
theorem valid_lob_tail_subexp (C_S c_S d1 M extra extraLog p q L0 : ℕ) (Exp : ℕ → ℕ)
    (hq : 1 ≤ q) (hpq : q < p) (hL0 : 1 ≤ L0)
    (hExpUb : ∀ m, M + L0 ≤ m → Exp m ≤ 2 ^ ((q * m + p - 1) / p))
    (hFix : q * M + p ≤ (p - q) * L0)
    (hL0_lin : 2 * (C_S + 2 * d1 + 2 * c_S + M + extra + (2 + extraLog) * L0) ≤ 2 ^ L0)
    (hL0_step : 2 * (2 + extraLog) ≤ 2 ^ L0) :
    ValidLobTail C_S c_S d1 M extra extraLog Exp (2 ^ L0) := by
  intro k hk
  set B := C_S + 2 * d1 + 2 * c_S + M + extra
  set cLog := 2 + extraLog
  have hLge : L0 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (le_of_lt hk)
  have hpow_k : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ L0 := Nat.one_le_pow _ _ (by decide); omega)
  have hdiv : (q * (M + Nat.log 2 k) + p - 1) / p ≤ Nat.log 2 k - 1 := by
    have hmul : q * (M + Nat.log 2 k) + p - 1 < p * Nat.log 2 k := by
      have h1 : (p - q) * L0 ≤ (p - q) * Nat.log 2 k := Nat.mul_le_mul_left (p - q) hLge
      have h2 : q * M + p ≤ (p - q) * Nat.log 2 k := le_trans hFix h1
      have h3 : (p - q) * Nat.log 2 k + q * Nat.log 2 k = p * Nat.log 2 k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hpq)]
      have h4 : q * (M + Nat.log 2 k) = q * M + q * Nat.log 2 k := by ring
      omega
    have hdiv_lt : (q * (M + Nat.log 2 k) + p - 1) / p < Nat.log 2 k :=
      Nat.div_lt_of_lt_mul hmul
    omega
  have hexp_half : 2 * Exp (M + Nat.log 2 k) ≤ 2 ^ Nat.log 2 k := by
    have h1 := hExpUb (M + Nat.log 2 k) (by omega)
    have h2 : 2 ^ ((q * (M + Nat.log 2 k) + p - 1) / p) ≤ 2 ^ (Nat.log 2 k - 1) :=
      Nat.pow_le_pow_right (by decide) hdiv
    have h3 : 2 * 2 ^ (Nat.log 2 k - 1) = 2 ^ Nat.log 2 k := by
      have hpos : 1 ≤ Nat.log 2 k := le_trans hL0 hLge
      conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega
  have hlin_all : ∀ L, L0 ≤ L → 2 * (B + cLog * L) ≤ 2 ^ L := by
    intro L hLe
    induction L, hLe using Nat.le_induction with
    | base => exact hL0_lin
    | succ n hn ih =>
      have h2n : 2 ^ L0 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
      have hstep : 2 * cLog ≤ 2 ^ n := le_trans hL0_step h2n
      rw [pow_succ]
      nlinarith
  have hlin_half := hlin_all (Nat.log 2 k) hLge
  unfold lobDomLHS
  dsimp only [B, cLog] at hlin_half ⊢
  omega

/-- **Explicit disproof of naive `E(M)` evaluation at `k = 2^553388`:**
For `M = 13,082,668` and `k = 2^553388`, `g(k) = M + 553388 = 13,636,056 < 2^24`,
so `log₂(g(k)) < 24`, hence `g(k) / log₂(g(k)) > 13,636,056 / 24 = 568,169 > 553,388`,
proving `2^(g(k) / 24) > k` by a factor exceeding `2^14,781` (and with sharp `log₂(g(k)) ≈ 23.7009`,
by `> 2^21,950`). Thus `E(M)` CANNOT certify `E(g(k)) ≤ k`; full-tail `valid_lob_tail_subexp`
is required (yielding `L_cert = 576,254` for `p/q = 23703/1000`). -/
theorem subexp_EM_counterexample :
    let M : ℕ := 13082668
    let L : ℕ := 553388
    M + L < 2 ^ 24 ∧ L + 14781 ≤ (M + L) / 24 ∧
    (1000 * M + 23703 ≤ (23703 - 1000) * 576254) := by
  decide

end Comparison

/-! ## Independent numeral identities -/
namespace BinaryGuard

/-- Canonical binary numerals built from `0` via `s0(x) = 2x` and `s1(x) = 2x+1`. -/
inductive BinNum where
  | zero : BinNum
  | s0 : BinNum → BinNum
  | s1 : BinNum → BinNum
  deriving DecidableEq, Repr

namespace BinNum

def eval : BinNum → ℕ
  | zero => 0
  | s0 n => 2 * n.eval
  | s1 n => 2 * n.eval + 1

/-- Symbol length of a binary numeral with `cBit` symbols per constructor. -/
def symLen (cBit : ℕ) : BinNum → ℕ
  | zero => 1
  | s0 n => n.symLen cBit + cBit
  | s1 n => n.symLen cBit + cBit

/-- Canonical binary numeral encoding of `k : ℕ` (no leading zeros). -/
def encode (k : ℕ) : BinNum :=
  if h : k = 0 then .zero
  else if k % 2 = 0 then .s0 (encode (k / 2))
  else .s1 (encode (k / 2))
termination_by k
decreasing_by all_goals omega

theorem encode_zero : encode 0 = .zero := by simp [encode]

theorem encode_even {m : ℕ} (hm : 0 < m) : encode (2 * m) = .s0 (encode m) := by
  rw [encode]
  have hne : 2 * m ≠ 0 := by omega
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  simp [hne, hmod, hdiv]

theorem encode_odd (m : ℕ) : encode (2 * m + 1) = .s1 (encode m) := by
  rw [encode]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hdiv]

theorem eval_encode (k : ℕ) : (encode k).eval = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst hk; simp [encode_zero, eval]
    · by_cases hmod : k % 2 = 0
      · have h2 : k = 2 * (k / 2) := by omega
        have hp : 0 < k / 2 := by omega
        conv_lhs => rw [h2, encode_even hp]
        rw [eval, ih (k / 2) (by omega), ← h2]
      · have h2 : k = 2 * (k / 2) + 1 := by omega
        conv_lhs => rw [h2, encode_odd (k / 2)]
        rw [eval, ih (k / 2) (by omega), ← h2]

/-- Apply `s0` `j` times. -/
def iterS0 : ℕ → BinNum → BinNum
  | 0, x => x
  | j + 1, x => .s0 (iterS0 j x)

theorem symLen_iterS0 (cBit j : ℕ) (x : BinNum) :
    (iterS0 j x).symLen cBit = x.symLen cBit + j * cBit := by
  induction j with
  | zero => simp [iterS0]
  | succ j ih => simp [iterS0, symLen, ih]; ring

/-- Wrap a nonzero numeral with the `b` lowest bits of `r`. -/
def wrapBits : ℕ → ℕ → BinNum → BinNum
  | 0, _, x => x
  | b + 1, r, x =>
    if r % 2 = 0 then .s0 (wrapBits b (r / 2) x)
    else .s1 (wrapBits b (r / 2) x)

theorem symLen_wrapBits (cBit b r : ℕ) (x : BinNum) :
    (wrapBits b r x).symLen cBit = x.symLen cBit + b * cBit := by
  induction b generalizing r with
  | zero => simp [wrapBits]
  | succ b ih =>
    simp only [wrapBits]
    split_ifs <;> simp [symLen, ih] <;> ring

theorem encode_pow2_mul_add (b m r : ℕ) (hm : 0 < m) (hr : r < 2 ^ b) :
    encode (2 ^ b * m + r) = wrapBits b r (encode m) := by
  induction b generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0; simp [wrapBits]
  | succ b ih =>
    have hr' : r / 2 < 2 ^ b := by
      rw [pow_succ] at hr; omega
    simp only [wrapBits]
    split_ifs with hmod
    · have heq : 2 ^ (b + 1) * m + r = 2 * (2 ^ b * m + r / 2) := by
        have hr2 : r = 2 * (r / 2) := by omega
        rw [pow_succ]; linarith
      have hpos : 0 < 2 ^ b * m + r / 2 := by
        have h2 : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
        have : 1 ≤ 2 ^ b * m := Nat.mul_pos h2 hm
        omega
      rw [heq, encode_even hpos, ih (r / 2) hr']
    · have heq : 2 ^ (b + 1) * m + r = 2 * (2 ^ b * m + r / 2) + 1 := by
        have hr2 : r = 2 * (r / 2) + 1 := by omega
        rw [pow_succ]; linarith
      rw [heq, encode_odd, ih (r / 2) hr']

theorem encode_iterS0_odd (j u : ℕ) :
    encode (2 ^ j * (2 * u + 1)) = iterS0 j (.s1 (encode u)) := by
  induction j with
  | zero => simp [iterS0, encode_odd]
  | succ j ih =>
    have heq : 2 ^ (j + 1) * (2 * u + 1) = 2 * (2 ^ j * (2 * u + 1)) := by
      rw [pow_succ]; ring
    have hpos : 0 < 2 ^ j * (2 * u + 1) := by positivity
    rw [heq, encode_even hpos, ih, iterS0]

/-- Factor a positive integer `m` as `2^j * (2*u + 1)`. -/
def factorTwo (m : ℕ) : ℕ × ℕ :=
  if h : m = 0 then (0, 0)
  else if m % 2 = 0 then
    let p := factorTwo (m / 2)
    (p.1 + 1, p.2)
  else (0, m / 2)
termination_by m
decreasing_by omega

theorem factorTwo_spec {m : ℕ} (hm : 0 < m) :
    2 ^ (factorTwo m).1 * (2 * (factorTwo m).2 + 1) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [factorTwo]
    have hne : m ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split_ifs with hmod
    · have hp : 0 < m / 2 := by omega
      have hrec := ih (m / 2) (by omega) hp
      simp only
      rw [pow_succ]
      calc 2 ^ (factorTwo (m / 2)).1 * 2 * (2 * (factorTwo (m / 2)).2 + 1)
          = 2 * (2 ^ (factorTwo (m / 2)).1 * (2 * (factorTwo (m / 2)).2 + 1)) := by ring
        _ = 2 * (m / 2) := by rw [hrec]
        _ = m := by omega
    · simp; omega

/-- **Exact Syntactic Decomposition Theorem.**
For every `b` and `k ≥ 2^b`, the binary numeral `encode k` is syntactically
identical to `wrapBits b r (iterS0 j (s1 (encode u)))`, and its length exceeds
`(encode u).symLen cBit` by `(b + j + 1) * cBit`. -/
theorem decompose_exact (cBit b k : ℕ) (hk : 2 ^ b ≤ k) :
    ∃ (j u r : ℕ), r < 2 ^ b ∧
      k = 2 ^ b * (2 ^ j * (2 * u + 1)) + r ∧
      encode k = wrapBits b r (iterS0 j (.s1 (encode u))) ∧
      (encode k).symLen cBit = (encode u).symLen cBit + (b + j + 1) * cBit := by
  let m := k / 2 ^ b
  let r := k % 2 ^ b
  have h2pos : 0 < 2 ^ b := by positivity
  have hm : 0 < m := Nat.div_pos hk h2pos
  have hr : r < 2 ^ b := Nat.mod_lt k h2pos
  let j := (factorTwo m).1
  let u := (factorTwo m).2
  have hfac : 2 ^ j * (2 * u + 1) = m := factorTwo_spec hm
  have hkEq : k = 2 ^ b * m + r := by
    dsimp only [m, r]; exact (Nat.div_add_mod k (2 ^ b)).symm
  refine ⟨j, u, r, hr, by rw [hfac]; exact hkEq, ?_, ?_⟩
  · conv_lhs => rw [hkEq]
    rw [encode_pow2_mul_add b m r hm hr, ← hfac, encode_iterS0_odd]
  · conv_lhs => rw [hkEq]
    rw [encode_pow2_mul_add b m r hm hr, ← hfac, encode_iterS0_odd]
    rw [symLen_wrapBits, symLen_iterS0, symLen]
    ring

/-- Elementary dominance: for every `L ≥ 10`, `L^3 ≤ 2^L`. -/
theorem cube_le_two_pow : ∀ L : ℕ, 10 ≤ L → L ^ 3 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
      have hsq : 10 * n ≤ n ^ 2 := by nlinarith
      nlinarith
    calc (n + 1) ^ 3 ≤ 2 * n ^ 3 := hstep
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Elementary absorption: for any `cStep` and `cBit ≥ 1`, the repeated-squaring
overhead `cStep * (log₂(j+1) + 1)^2` is bounded by `cBit * j + M_sq` for a
constant `M_sq` independent of `j`. -/
theorem sq_overhead_absorbed (cStep cBit : ℕ) (hc : 1 ≤ cBit) :
    ∃ Msq : ℕ, ∀ j : ℕ,
      cStep * (Nat.log 2 (j + 1) + 2) ^ 2 ≤ cBit * j + Msq := by
  let L0 := max (4 * cStep) 10
  refine ⟨cStep * (L0 + 2) ^ 2 + 1, ?_⟩
  intro j
  let L := Nat.log 2 (j + 1)
  change cStep * (L + 2) ^ 2 ≤ cBit * j + (cStep * (L0 + 2) ^ 2 + 1)
  by_cases hL : L ≤ L0
  · have h1 : (L + 2) ^ 2 ≤ (L0 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : cStep * (L + 2) ^ 2 ≤ cStep * (L0 + 2) ^ 2 := Nat.mul_le_mul_left cStep h1
    omega
  · have h10 : 10 ≤ L := by omega
    have h4c : 4 * cStep ≤ L := by omega
    have hcube : L ^ 3 ≤ 2 ^ L := cube_le_two_pow L h10
    have hpow : 2 ^ L ≤ j + 1 := Nat.pow_log_le_self 2 (by omega : j + 1 ≠ 0)
    have hsq : cStep * (L + 2) ^ 2 ≤ L ^ 3 := by
      have h1 : (L + 2) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have h2 : cStep * (L + 2) ^ 2 ≤ cStep * (4 * L ^ 2) := Nat.mul_le_mul_left cStep h1
      have h3 : (4 * cStep) * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right (L ^ 2) h4c
      have h4 : L * L ^ 2 = L ^ 3 := by ring
      linarith
    have hbj : j ≤ cBit * j := Nat.le_mul_of_pos_left j hc
    omega

/-- Absorption of a numerical step-cost expression. The constants are parameters;
    connecting a particular proof generator to the expression is a further task. -/
theorem repeated_squaring_guard_bound (cBit cStep c0 : ℕ) (hc : 1 ≤ cBit) :
    ∃ Msq : ℕ, ∀ (b k : ℕ), 2 ^ b ≤ k →
      ∃ (j u r : ℕ), r < 2 ^ b ∧
        k = 2 ^ b * (2 ^ j * (2 * u + 1)) + r ∧
        encode k = wrapBits b r (iterS0 j (.s1 (encode u))) ∧
        (encode u).symLen cBit +
            cStep * (Nat.log 2 (j + 1) + 1) * (Nat.log 2 (Nat.log 2 (j + 1) + 2) + 1) +
            cStep * b * (Nat.log 2 (b + 2) + 1) + c0 ≤
          (encode k).symLen cBit + cStep * b * (Nat.log 2 (b + 2) + 1) + c0 + Msq := by
  obtain ⟨Msq, hMsq⟩ := sq_overhead_absorbed cStep cBit hc
  refine ⟨Msq, fun b k hk => ?_⟩
  obtain ⟨j, u, r, hr, hkEq, hEnc, hLen⟩ := decompose_exact cBit b k hk
  refine ⟨j, u, r, hr, hkEq, hEnc, ?_⟩
  have hlog_le : Nat.log 2 (Nat.log 2 (j + 1) + 2) + 1 ≤ Nat.log 2 (j + 1) + 2 := by
    have hlt : Nat.log 2 (j + 1) + 2 < 2 ^ (Nat.log 2 (j + 1) + 2) := by
      have : ∀ x, x + 2 < 2 ^ (x + 2) := by
        intro x
        induction x with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      exact this _
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have hprod :
      cStep * (Nat.log 2 (j + 1) + 1) * (Nat.log 2 (Nat.log 2 (j + 1) + 2) + 1) ≤
        cStep * (Nat.log 2 (j + 1) + 2) ^ 2 := by
    have h1 : Nat.log 2 (j + 1) + 1 ≤ Nat.log 2 (j + 1) + 2 := by omega
    have hmul : (Nat.log 2 (j + 1) + 1) * (Nat.log 2 (Nat.log 2 (j + 1) + 2) + 1) ≤
        (Nat.log 2 (j + 1) + 2) * (Nat.log 2 (j + 1) + 2) := Nat.mul_le_mul h1 hlog_le
    have h2 := Nat.mul_le_mul_left cStep hmul
    simpa [pow_two, mul_assoc] using h2
  have habs := hMsq j
  have hExpand : (encode k).symLen cBit = (encode u).symLen cBit + b * cBit + j * cBit + cBit := by
    rw [hLen]; ring
  have hjc : cBit * j = j * cBit := Nat.mul_comm cBit j
  omega

end BinNum
end BinaryGuard
end BoundedPayor
#print axioms BoundedPayor.Arithmetic.payor
#print axioms BoundedPayor.Arithmetic.test_pair
#print axioms BoundedPayor.File.realize
#print axioms BoundedPayor.File.distribute
#print axioms BoundedPayor.File.specialize
#print axioms BoundedPayor.File.quote_cost
#print axioms BoundedPayor.File.literal_file
#print axioms BoundedPayor.File.comparison_all
#print axioms BoundedPayor.File.certified_map
#print axioms BoundedPayor.Comparison.valid_lob_tail_linear
#print axioms BoundedPayor.Comparison.valid_lob_tail_poly
#print axioms BoundedPayor.Comparison.valid_lob_tail_subexp
#print axioms BoundedPayor.BinaryGuard.BinNum.repeated_squaring_guard_bound

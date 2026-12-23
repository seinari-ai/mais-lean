import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Priced proof terms for PA with primitive recursive definitions

`check` folds a finite proof tree. `openCheck` is its first-order symbolic
fragment, with one proof variable and one numeral parameter. Open certificates
carry their guards, syntax, evidence trees and targets. The base checker is a
parameter: the bounds hold even for an arbitrary extension at the base tag.
The concrete PA interpretation and elaboration into PA are in PROOF_NOTE.md.
-/

namespace ExpansionAndPBL
def bitlen (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.log 2 k + 1

theorem bitlen_zero : bitlen 0 = 0 := by simp [bitlen]

theorem bitlen_pos {k : ℕ} (hk : 0 < k) : bitlen k = Nat.log 2 k + 1 := by
  simp [bitlen, Nat.ne_of_gt hk]

theorem bitlen_div_two {k : ℕ} (hk : 0 < k) : bitlen k = bitlen (k / 2) + 1 := by
  rw [bitlen_pos hk]
  by_cases h1 : k / 2 = 0
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [bitlen]
  · have hpos : 0 < k / 2 := Nat.pos_of_ne_zero h1
    rw [bitlen_pos hpos]
    have h2 : 2 ≤ k := by omega
    have hlog := Nat.log_div_base (b := 2) (n := k)
    have h1le : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by omega) (by simpa using h2)
    omega

theorem bitlen_mono : Monotone bitlen := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; simp [bitlen]
  · have hb : 0 < b := by omega
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    rw [bitlen_pos ha', bitlen_pos hb]
    have := Nat.log_mono_right (b := 2) hab
    omega

theorem bitlen_le_self (k : ℕ) : bitlen k ≤ k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [bitlen]
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      rw [bitlen_div_two hpos]
      have hlt : n / 2 < n := Nat.div_lt_self hpos (by omega)
      have := ih (n / 2) hlt
      omega

theorem pow_two_bitlen_sub_one_le {k : ℕ} (hk : 0 < k) : 2 ^ (bitlen k - 1) ≤ k := by
  rw [bitlen_pos hk]
  simpa using Nat.pow_log_le_self 2 (Nat.ne_of_gt hk)

theorem lt_pow_two_bitlen (k : ℕ) : k < 2 ^ bitlen k := by
  by_cases h0 : k = 0
  · subst h0; simp [bitlen]
  · have hpos : 0 < k := Nat.pos_of_ne_zero h0
    rw [bitlen_pos hpos]
    exact Nat.lt_pow_succ_log_self (by omega) k

/-- Binary digits, terminated by a single end symbol. -/
def num (k : ℕ) := bitlen k + 1

/-- `self` and `arg` are the two registers supplied at entry. -/
inductive Reg where
  | self | arg
  deriving DecidableEq

inductive Op where
  | universal (index : ℕ)
  | search (subject input : Reg)
  deriving DecidableEq

def opLen : Op → ℕ
  | .universal i => 1 + num i
  | .search _ _ => 3

def readReg {α : Type} (p q : α) : Reg → α
  | .self => p
  | .arg => q

/-- The three coefficients multiply file length, numeral length, and one. -/
structure Price where
  files : ℕ
  digits : ℕ
  fixed : ℕ
  deriving DecidableEq

def Price.eval (p : Price) (l k : ℕ) := p.files * l + p.digits * num k + p.fixed

def Price.cost (p : Price) := num p.files + num p.digits + num p.fixed

/-- Linear functions with canonical arithmetic graphs. -/
structure Bound where
  scale : ℕ
  extra : ℕ
  deriving DecidableEq

def Bound.eval (b : Bound) (k : ℕ) := b.scale * k + b.extra

def Bound.cost (b : Bound) := num b.scale + num b.extra

/-- Open sentence expressions, `var` standing for the inferred conclusion. -/
inductive Expr where
  | var
  | run (p q : Op)
  | box (b : Bound) (y : Expr)
  deriving DecidableEq

def Expr.cost : Expr → ℕ
  | .var => 1
  | .run p q => 1 + opLen p + opLen q
  | .box b y => 1 + b.cost + y.cost

structure Schema where
  guard : Price
  body : Expr
  deriving DecidableEq

def Schema.cost (s : Schema) := s.guard.cost + s.body.cost

/-- `diag t` refers to the syntactically formed sentence `law (diag t) t`.
The quotation operator is a primitive recursive function on codes. -/
inductive Ref where
  | any
  | diag (t : Schema)
  deriving DecidableEq

def Ref.cost : Ref → ℕ
  | .any => 1
  | .diag t => 1 + t.cost

inductive Sentence where
  | raw (bits : List Bool)
  | law (r : Ref) (s : Schema)
  | run (p : Op) (kp : ℕ) (q : Op) (kq : ℕ)
  | box (m : ℕ) (y : Sentence)
  | imp (a b : Sentence)
  deriving DecidableEq

def Sentence.cost : Sentence → ℕ
  | .raw bs => 2 + bs.length
  | .law r s => 1 + r.cost + s.cost
  | .run p k q j => 1 + opLen p + num k + opLen q + num j
  | .box m y => 1 + num m + y.cost
  | .imp a b => 1 + a.cost + b.cost

def Ref.fits : Ref → Sentence → Bool
  | .any, _ => true
  | .diag t, y => decide (y = .law (.diag t) t)

def Expr.inst (x : Sentence) (k : ℕ) : Expr → Sentence
  | .var => x
  | .run p q => .run p k q k
  | .box b e => .box (b.eval k) (inst x k e)

/-- The open proof grammar: the given proof, computation of a bounded
proof assertion, and application with the current numeral. -/
inductive Witness where
  | var
  | quote (w : Witness)
  | apply (u v : Witness)
  deriving DecidableEq

def Witness.cost : Witness → ℕ
  | .var => 1
  | .quote w => 1 + w.cost
  | .apply u v => 1 + u.cost + v.cost

/-- A kernel file begins with an axiom record. Its root connective is one
of four tags. The last record ends in `)` and LF. We split these literal
bytes off the bit payload so the minimum charge follows from the grammar. -/
inductive Root where
  | eq | neg | imp | all

def Root.tag : Root → Char
  | .eq => '='
  | .neg => '~'
  | .imp => '>'
  | .all => '@'

structure Kernel where
  root : Root
  payload : List Bool

def octet (c : Char) : List Bool :=
  (List.range 8).reverse.map fun i => c.toNat.testBit i

def Kernel.bits (b : Kernel) : List Bool :=
  ['a','x','i','o','m',' ','(',b.root.tag,' '].flatMap octet ++ b.payload ++
    [')','\n'].flatMap octet

theorem Kernel.size (b : Kernel) : b.bits.length = 88 + b.payload.length := by
  simp [Kernel.bits, octet]; omega

/-- No inference rule overrides the structural charge. -/
inductive File where
  | base (kernel : Kernel) (y : Sentence)
  | spec (u : File) (k : ℕ)
  | intro (r : Ref) (s : Schema) (w : Witness)
  | quote (x : File) (m : ℕ)
  | apply (u v : File) (k : ℕ)
  | mp (u v : File)

def File.cost : File → ℕ
  | .base b y => 2 + b.bits.length + y.cost
  | .spec u k => 1 + u.cost + num k
  | .intro r s w => 1 + r.cost + s.cost + w.cost
  | .quote x m => 1 + x.cost + num m
  | .apply u v k => 1 + u.cost + v.cost + num k
  | .mp u v => 1 + u.cost + v.cost

def Witness.fill (x : File) (k : ℕ) : Witness → File
  | .var => x
  | .quote w => .quote (fill x k w) k
  | .apply u v => .apply (fill x k u) (fill x k v) k

/-- Exact symbolic price: at each closed node the numeral contributes
`num k` symbols and the constructor contributes one. -/
def Price.next (a b : Price) : Price :=
  ⟨a.files + b.files, a.digits + b.digits + 1, a.fixed + b.fixed + 1⟩

def Witness.price : Witness → Price
  | .var => ⟨1,0,0⟩
  | .quote w => w.price.next ⟨0,0,0⟩
  | .apply u v => u.price.next v.price

theorem price_fill (x : File) (k : ℕ) (w : Witness) :
    (w.fill x k).cost = w.price.eval x.cost k := by
  induction w with
  | var => simp [Witness.fill, Witness.price, Price.eval]
  | quote w ih =>
    simp [Witness.fill, File.cost, ih, Witness.price, Price.next, Price.eval, Nat.add_mul]; omega
  | apply u v hu hv =>
    simp [Witness.fill, File.cost, hu, hv, Witness.price, Price.next, Price.eval, Nat.add_mul]
    omega

def Price.fits (p q : Price) : Bool :=
  decide (p.files ≤ q.files ∧ p.digits ≤ q.digits ∧ p.fixed ≤ q.fixed)

theorem Price.le_of_fits {p q : Price} (h : p.fits q = true) (l k : ℕ) :
    p.eval l k ≤ q.eval l k := by
  simp only [Price.fits, decide_eq_true_eq] at h
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
    (Nat.mul_le_mul_right _ h.2.1)) h.2.2

def Price.comp (p q : Price) : Price :=
  ⟨p.files * q.files, p.files * q.digits + p.digits, p.files * q.fixed + p.fixed⟩

theorem Price.comp_eval (p q : Price) (l k : ℕ) :
    (p.comp q).eval l k = p.eval (q.eval l k) k := by
  simp only [Price.eval, Price.comp, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega

def Bound.comp (b : Bound) (p : Price) : Price :=
  ⟨b.scale * p.files, b.scale * p.digits, b.scale * p.fixed + b.extra⟩

theorem Bound.comp_eval (b : Bound) (p : Price) (l k : ℕ) :
    (b.comp p).eval l k = b.eval (p.eval l k) := by
  simp only [Price.eval, Bound.eval, Bound.comp, Nat.mul_add, Nat.mul_assoc]; omega

theorem Bound.mono (b : Bound) : Monotone b.eval := by
  intro i j h
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

def ident : Bound := ⟨1,0⟩

/-- A symbolic application must synthesize both premises of the required
shape and establish the inner guard from the current one. This procedure is
intentionally incomplete. Acceptance, rather than rejection, transports. -/
def infer (r : Ref) (p : Price) : Witness → Option Expr
  | .var => some .var
  | .quote w => do
      let e ← infer r p w
      if w.price.fits p then some (.box ident e) else none
  | .apply u v => do
      let a ← infer r p u
      let b ← infer r p v
      match r, a, b with
      | .diag t, .var, .var =>
        if (t.guard.comp v.price).fits p then some t.body else none
      | _, _, _ => none

/-- Unfold an existential search goal to the body the witness must prove,
and the budget available to it. -/
def query : Expr → Option (Bound × Expr)
  | .box b e => some (b, e)
  | .run (.search sub inp) q =>
      let p := Op.search sub inp
      some (ident, .run (readReg p q sub) (readReg p q inp))
  | _ => none

/-- The second comparison pays for one numeral by `num k ≤ k+1`.
It needs a unit both of slope and two of constant. -/
def budgetCheck (p : Price) (b : Bound) (q : Price) : Bool :=
  p.fits (b.comp q) ||
    (decide (1 ≤ b.scale ∧ 2 ≤ b.extra) &&
      p.fits (((Bound.mk (b.scale - 1) (b.extra - 2)).comp q).next ⟨0,0,0⟩))

theorem budget_valid {p q : Price} {b : Bound} {l k : ℕ}
    (h : budgetCheck p b q = true) (hg : q.eval l k ≤ k) : p.eval l k ≤ b.eval k := by
  simp only [budgetCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hs,he⟩,h⟩
  · apply (Price.le_of_fits h l k).trans
    rw [Bound.comp_eval]; exact b.mono hg
  · let c := Bound.mk (b.scale - 1) (b.extra - 2)
    apply (Price.le_of_fits h l k).trans
    have ha : ((c.comp q).next ⟨0,0,0⟩).eval l k =
        (c.comp q).eval l k + num k + 1 := by
      simp [Price.next, Price.eval, Nat.add_mul]; omega
    rw [ha, Bound.comp_eval]
    have hc := c.mono hg
    have hb : b.eval k = c.eval k + k + 2 := by
      have hn : b.scale = (b.scale - 1) + 1 := by omega
      have hm : b.scale * k = (b.scale - 1) * k + k := by
        conv => lhs; rw [hn, Nat.add_mul, Nat.one_mul]
      simp only [Bound.eval, c]; omega
    have hd : num k ≤ k + 1 := Nat.add_le_add_right (bitlen_le_self k) _
    rw [hb]; omega


def openCheck (r : Ref) (s : Schema) (w : Witness) : Bool :=
  match query s.body with
  | none => false
  | some (b, e) => decide (infer r s.guard w = some e) && budgetCheck w.price b s.guard

/-- The two kernel operations: validate a complete derivation against a target,
and perform syntactic substitution in a universal formula. -/
structure Base where
  leaf : List Bool → Sentence → Bool
  inst : List Bool → ℕ → Option Sentence

/-- The verifier returns the inferred conclusion of a checked file.
Neither searching for proofs nor interpreting the truth of sentences occurs
in the verifier. Each recursive invocation uses a proper subtree. -/
def check (base : Base) : File → Option Sentence
  | .base b y => if base.leaf b.bits y then some y else none
  | .spec u k => do
      let .raw bits ← check base u | none
      base.inst bits k
  | .intro r s w => if openCheck r s w then some (.law r s) else none
  | .quote x m => do
      let y ← check base x
      if x.cost ≤ m then some (.box m y) else none
  | .apply u v k => do
      let .law r s ← check base u | none
      let y ← check base v
      if r.fits y && decide (s.guard.eval v.cost k ≤ k) then
        some (s.body.inst y k)
      else none
  | .mp u v => do
      let .imp a b ← check base u | none
      let y ← check base v
      if a = y then some b else none

def Box (base : Base) (m : ℕ) (y : Sentence) := ∃ x, check base x = some y ∧ x.cost ≤ m

/-- Uniform specialization consumes the actual proof of the universal.
The syntax function `base.inst` is applied to its actual output field. -/
theorem specialize_valid {base : Base} {u : File} {bits : List Bool} {k : ℕ}
    {y : Sentence} (hu : check base u = some (.raw bits)) (hi : base.inst bits k = some y) :
    check base (.spec u k) = some y ∧ (File.spec u k).cost = u.cost + num k + 1 := by
  simp [check, hu, hi, File.cost]; omega

theorem specialize_bound {base : Base} {n k : ℕ} {bits : List Bool} {y : Sentence}
    (hu : Box base n (.raw bits)) (hi : base.inst bits k = some y) :
    Box base (n + num k + 1) y := by
  obtain ⟨u,hu,hc⟩ := hu
  obtain ⟨h,hsize⟩ := specialize_valid hu hi
  exact ⟨_, h, by omega⟩

theorem quote_valid {base : Base} {x : File} {m : ℕ} {y : Sentence}
    (hx : check base x = some y) (h : x.cost ≤ m) :
    check base (.quote x m) = some (.box m y) := by
  simp [check, hx, h]

theorem apply_valid {base : Base} {u v : File} {k : ℕ} {y : Sentence} {r : Ref} {s : Schema}
    (hu : check base u = some (.law r s)) (hv : check base v = some y)
    (hr : r.fits y = true) (hg : s.guard.eval v.cost k ≤ k) :
    check base (.apply u v k) = some (s.body.inst y k) := by
  simp [check, hu, hv, hr, hg]

theorem mp_valid {base : Base} {u v : File} {a b : Sentence}
    (hu : check base u = some (.imp a b)) (hv : check base v = some a) :
    check base (.mp u v) = some b := by
  simp [check, hu, hv]

theorem mp_bound {base : Base} {m n : ℕ} {a b : Sentence}
    (hu : Box base m (.imp a b)) (hv : Box base n a) : Box base (m + n + 1) b := by
  obtain ⟨u,hu,hpu⟩ := hu
  obtain ⟨v,hv,hpv⟩ := hv
  exact ⟨.mp u v, mp_valid hu hv, by simp [File.cost]; omega⟩

/-- With the hypotheses of the law, symbolic execution yields a *particular*
file accepted by the same verifier. No assumption of soundness is needed. -/
theorem infer_valid {base : Base} {r : Ref} {p : Price} {k : ℕ}
    {x : File} {y : Sentence} (hx : check base x = some y) (hr : r.fits y = true)
    (hg : p.eval x.cost k ≤ k) (w : Witness) {e : Expr} (h : infer r p w = some e) :
    check base (w.fill x k) = some (e.inst y k) := by
  induction w generalizing e with
  | var =>
    simp only [infer, Option.some.injEq] at h
    subst e; exact hx
  | quote w ih =>
    cases hw : infer r p w with
    | none => simp [infer, hw] at h
    | some z =>
      by_cases hpr : w.price.fits p = true
      · simp [infer, hw, hpr] at h
        subst e
        have hcost : (w.fill x k).cost ≤ k := by
          rw [price_fill]; exact (Price.le_of_fits hpr _ _).trans hg
        simpa [Witness.fill, Expr.inst, ident, Bound.eval] using quote_valid (ih hw) hcost
      · simp [infer, hw, hpr] at h
  | apply u v iu iv =>
    cases hu : infer r p u with
    | none => simp [infer, hu] at h
    | some a =>
      cases hv : infer r p v with
      | none => simp [infer, hu, hv] at h
      | some b =>
        cases r with
        | any => simp [infer, hu, hv] at h
        | diag t =>
          cases a <;> cases b <;> simp [infer, hu, hv] at h
          obtain ⟨hprice, rfl⟩ := h
          simp [Ref.fits] at hr
          subst y
          have hguard : t.guard.eval (v.fill x k).cost k ≤ k := by
            rw [price_fill, ← Price.comp_eval]
            exact (Price.le_of_fits hprice _ _).trans hg
          exact apply_valid (r := .diag t) (s := t) (y := .law (.diag t) t)
            (iu hu) (iv hv) (by simp [Ref.fits]) hguard

/-- Validity here means exactly a checked witness for the existential in
the goal's defining equation, under the *written* hypotheses of the law. -/
theorem openCheck_valid {base : Base} {r : Ref} {s : Schema} {w : Witness}
    (ok : openCheck r s w = true) {k : ℕ} {x : File} {y : Sentence}
    (hx : check base x = some y) (hr : r.fits y = true) (hg : s.guard.eval x.cost k ≤ k) :
    ∃ b e, query s.body = some (b,e) ∧
      check base (w.fill x k) = some (e.inst y k) ∧ (w.fill x k).cost ≤ b.eval k := by
  cases hq : query s.body with
  | none => simp [openCheck, hq] at ok
  | some z =>
    obtain ⟨b,e⟩ := z
    simp [openCheck, hq] at ok
    refine ⟨b,e,rfl,infer_valid hx hr hg w ok.1,?_⟩
    rw [price_fill]; exact budget_valid ok.2 hg

/-- Concrete uniform expansion certificate. -/
def expansion : Bound := ⟨2,2⟩

def notice : Schema := ⟨⟨1,0,0⟩, .box expansion (.box ident .var)⟩

def noticeFile : File := .intro .any notice (.quote .var)

theorem notice_checked (base : Base) :
    check base noticeFile = some (.law .any notice) := by rfl

theorem notice_size : noticeFile.cost = 20 := by decide

theorem standing_expansion (base : Base) (m : ℕ) (y : Sentence) :
    Box base m y → Box base (expansion.eval m) (.box m y) := by
  rintro ⟨x,hx,hc⟩
  have hg : notice.guard.eval x.cost m ≤ m := by simpa [notice, Price.eval] using hc
  obtain ⟨b,e,hq,hv,hp⟩ := openCheck_valid (r := .any) (s := notice) (w := .quote .var)
    (by rfl) hx (by rfl) hg
  change some (expansion, Expr.box ident .var) = some (b,e) at hq
  cases hq
  refine ⟨_, ?_, hp⟩
  simpa [Expr.inst, ident, Bound.eval] using hv

/-- Search evaluates the queried instruction in the two entry registers. -/
def searchResult (base : Base) (p : Op) (k : ℕ) (q : Op) (j : ℕ) : Prop :=
  match p with
  | .universal _ => False -- unused by the search instruction
  | .search sub inp =>
    let subject := readReg (p,k) (q,j) sub
    let input := readReg (p,k) (q,j) inp
    Box base k (.run subject.1 subject.2 input.1 input.2)

def fb : Op := .search .arg .self

def Cooperate (base : Base) (k : ℕ) := searchResult base fb k fb k

theorem inspection (base : Base) (k : ℕ) (q : Op) (j : ℕ) :
    searchResult base fb k q j ↔ Box base k (.run q j fb k) := by rfl

/-- The proof below is a specialization of the verifier, not a hypothesis
that it can derive every valid law. -/
def guard : Price := ⟨2,1,1⟩
def loopSchema : Schema := ⟨guard, .run fb fb⟩
def loopRef : Ref := .diag loopSchema
def loopFile : File := .intro loopRef loopSchema (.apply .var .var)

theorem loop_checked (base : Base) :
    check base loopFile = some (.law loopRef loopSchema) := by rfl

theorem loop_size : loopFile.cost = 33 := by decide

def playFile (k : ℕ) : File := .apply loopFile loopFile k

theorem play_size (k : ℕ) : (playFile k).cost = guard.eval loopFile.cost k := by
  simp [playFile, File.cost, guard, Price.eval]; omega

theorem play_checked (base : Base) (k : ℕ) (h : guard.eval loopFile.cost k ≤ k) :
    check base (playFile k) = some (.run fb k fb k) :=
  apply_valid (loop_checked base) (loop_checked base) (by rfl) h

theorem crossover (k : ℕ) (h : 75 ≤ k) : guard.eval loopFile.cost k ≤ k := by
  rw [loop_size]
  have hz : 0 < k := by omega
  have hx : bitlen k ≤ k - 68 := by
    induction k using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < 150
      · by_cases ha : n < 128
        · have hlog : Nat.log 2 n < 7 := Nat.log_lt_of_lt_pow (by omega) (by simpa using ha)
          rw [bitlen_pos hz]; omega
        · have hlog : Nat.log 2 n < 8 := Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega)
          rw [bitlen_pos hz]; omega
      · rw [bitlen_div_two hz]
        have hd := ih (n / 2) (by omega) (by omega) (by omega)
        omega
  simp [guard, Price.eval, num]; omega

theorem cooperation_tail (base : Base) (k : ℕ) (hk : 75 ≤ k) : Cooperate base k := by
  have h := crossover k hk
  exact ⟨playFile k, play_checked base k h, by rw [play_size]; exact h⟩

/-- A law with self-play consequent must construct a proof of the run.
That witness uses an application with two file operands and a numeral. -/
theorem price_positive (w : Witness) : 1 ≤ w.price.files := by
  induction w with
  | var => decide
  | quote w ih => simp only [Witness.price, Price.next]; omega
  | apply u v hu hv => simp only [Witness.price, Price.next]; omega

theorem wit_pos (w : Witness) : 1 ≤ w.cost := by cases w <;> simp only [Witness.cost] <;> omega

theorem run_open {r : Ref} {s : Schema} {w : Witness}
    (hs : s.body = .run fb fb) (hok : openCheck r s w = true) :
    14 ≤ s.cost ∧ 3 ≤ w.cost ∧ ∃ t, r = .diag t ∧ t.body = .run fb fb := by
  have hq : query s.body = some (ident, .run fb fb) := by rw [hs]; rfl
  simp only [openCheck, hq, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hi,hb⟩ := hok
  have hfit : w.price.fits s.guard = true := by
    simpa [budgetCheck, ident, Bound.comp, Price.fits] using hb
  cases w with
  | var => simp [infer] at hi
  | quote w =>
    cases h : infer r s.guard w <;> simp [infer, h] at hi
  | apply u v =>
    have h : ∃ t, r = .diag t ∧ t.body = .run fb fb := by
      cases hu : infer r s.guard u with
      | none => simp [infer,hu] at hi
      | some a =>
        cases hv : infer r s.guard v with
        | none => simp [infer,hu,hv] at hi
        | some b =>
          cases r with
          | any => simp [infer,hu,hv] at hi
          | diag t =>
            cases a <;> cases b <;> simp [infer,hu,hv] at hi
            exact ⟨t, rfl, hi.2⟩
    refine ⟨?_, ?_, h⟩
    · have hfu := price_positive u
      have hfv := price_positive v
      rw [Price.fits] at hfit
      have hn := of_decide_eq_true hfit
      simp only [Witness.price, Price.next] at hn
      have h1 := bitlen_mono (show 2 ≤ s.guard.files by omega)
      have h2 := bitlen_mono (show 1 ≤ s.guard.digits by omega)
      have h3 := bitlen_mono (show 1 ≤ s.guard.fixed by omega)
      have h4 : bitlen 2 = 2 := by decide
      have h5 : bitlen 1 = 1 := by decide
      simp only [Schema.cost, hs, Price.cost, num, Expr.cost, fb, opLen]; omega
    · have := wit_pos u
      have := wit_pos v
      simp only [Witness.cost]; omega

/-- The short-file fragment contains no kernel leaf. It cannot produce a
raw universal or implication. Every law in it comes from a checked intro.
The run case excludes the last budget before the crossover. -/
def Small (x : File) : Sentence → Prop
  | .raw _ | .imp _ _ => False
  | .law r s => ∃ w, openCheck r s w = true ∧ 1 + r.cost + s.cost + w.cost ≤ x.cost
  | .run p k q j => ¬(p = fb ∧ k = 74 ∧ q = fb ∧ j = 74)
  | .box _ _ => True

theorem small_apply {u v : File} {k : ℕ} {r : Ref} {s : Schema} {y : Sentence}
    (hu : Small u (.law r s)) (hv : Small v y) (hr : r.fits y = true)
    (hc : (File.apply u v k).cost < 75) : Small (.apply u v k) (s.body.inst y k) := by
  obtain ⟨w,hw,hcu⟩ := hu
  cases hs : s.body with
  | var => simp [openCheck, hs, query] at hw
  | box b e => trivial
  | run p q =>
    simp only [Expr.inst, Small]
    rintro ⟨rfl,rfl,rfl,_⟩
    obtain ⟨h1,h2,t,rfl,ht⟩ := run_open hs hw
    simp [Ref.fits] at hr
    subst y
    obtain ⟨z,hz,hcv⟩ := hv
    obtain ⟨h3,h4,_⟩ := run_open ht hz
    have hn : num 74 = 8 := by decide
    simp only [Ref.cost, File.cost] at hcu hcv hc
    omega

theorem small_checked {base : Base} (x : File) {y : Sentence}
    (hx : check base x = some y) (hc : x.cost < 75) : Small x y := by
  induction x generalizing y with
  | base b a => simp only [File.cost, Kernel.size] at hc; omega
  | intro r s w =>
    simp [check] at hx
    obtain ⟨hw, rfl⟩ := hx
    exact ⟨w, hw, le_rfl⟩
  | quote x k ih =>
    cases hv : check base x with
    | none => simp [check,hv] at hx
    | some a =>
      simp [check,hv] at hx
      obtain ⟨_,rfl⟩ := hx
      trivial
  | spec u k iu =>
    simp only [File.cost] at hc
    cases hu : check base u with
    | none => simp [check,hu] at hx
    | some a =>
      cases a <;> simp [check,hu] at hx
      exact False.elim (iu hu (by omega))
  | mp u v iu iv =>
    simp only [File.cost] at hc
    cases hu : check base u with
    | none => simp [check,hu] at hx
    | some a =>
      cases a <;> simp [check,hu] at hx
      exact False.elim (iu hu (by omega))
  | apply u v k iu iv =>
    have hc' := hc
    simp only [File.cost] at hc'
    cases hu : check base u with
    | none => simp [check,hu] at hx
    | some a =>
      cases a <;> simp [check,hu] at hx
      cases hv : check base v with
      | none => simp [hv] at hx
      | some b =>
        simp [hv] at hx
        obtain ⟨⟨hr,_⟩,rfl⟩ := hx
        exact small_apply (iu hu (by omega)) (iv hv (by omega)) hr hc

theorem defect_74 (base : Base) : ¬Cooperate base 74 := by
  rintro ⟨x, hx, hc⟩
  change check base x = some (.run fb 74 fb 74) at hx
  exact small_checked x hx (by omega) ⟨rfl,rfl,rfl,rfl⟩

def Tail (base : Base) (n : ℕ) : Prop := ∀ k, n ≤ k → Cooperate base k

theorem finite_threshold (base : Base) : ∃ n, Tail base n := ⟨75, cooperation_tail base⟩

noncomputable def threshold (base : Base) : ℕ := by
  classical
  exact Nat.find (finite_threshold base)

theorem fairbot_threshold_finite_and_certified (base : Base) :
    Tail base (threshold base) ∧ threshold base = 75 := by
  classical
  have ht : Tail base (threshold base) := Nat.find_spec (finite_threshold base)
  have h75 : threshold base ≤ 75 := Nat.find_min' (finite_threshold base) (cooperation_tail base)
  refine ⟨ht, ?_⟩
  by_contra hn
  exact defect_74 base (ht 74 (by omega))

/-! ## Physical symbol counts -/

abbrev Text := List Char

def digit (b : Bool) : Char := if b then '1' else '0'

def binary (k : ℕ) : Text :=
  if _h : k = 0 then [] else binary (k / 2) ++ [digit (decide (k % 2 = 1))]
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by omega)

theorem binary_length (k : ℕ) : (binary k).length = bitlen k := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; rw [binary]; simp [bitlen]
    have hp := Nat.pos_of_ne_zero h
    rw [binary, dif_neg h, bitlen_div_two hp, List.length_append,
      ih (n / 2) (Nat.div_lt_self hp (by omega))]; rfl

def numeral (k : ℕ) : Text := binary k ++ ['.']
def bitsText (bits : List Bool) : Text := bits.map digit ++ ['.']

theorem numeral_length (k : ℕ) : (numeral k).length = num k := by
  simp [numeral, num, binary_length]

def Reg.tag : Reg → Char
  | .self => 's'
  | .arg => 'i'

def Op.text : Op → Text
  | .universal n => 'U' :: numeral n
  | .search a b => ['S',a.tag,b.tag]

def Price.text (p : Price) : Text := numeral p.files ++ numeral p.digits ++ numeral p.fixed
def Bound.text (b : Bound) : Text := numeral b.scale ++ numeral b.extra

def Expr.text : Expr → Text
  | .var => ['y']
  | .run p q => 'R' :: (p.text ++ q.text)
  | .box b e => 'B' :: (b.text ++ e.text)

def Schema.text (s : Schema) : Text := s.guard.text ++ s.body.text

def Ref.text : Ref → Text
  | .any => ['*']
  | .diag t => 'D' :: t.text

def Sentence.text : Sentence → Text
  | .raw bits => 'F' :: bitsText bits
  | .law r s => 'L' :: (r.text ++ s.text)
  | .run p k q j => 'R' :: (p.text ++ numeral k ++ q.text ++ numeral j)
  | .box m y => 'B' :: (numeral m ++ y.text)
  | .imp a b => '>' :: (a.text ++ b.text)

def Witness.text : Witness → Text
  | .var => ['x']
  | .quote w => 'Q' :: w.text
  | .apply u v => 'A' :: (u.text ++ v.text)

def File.text : File → Text
  | .base b y => 'H' :: (bitsText b.bits ++ y.text)
  | .spec u k => 'T' :: (u.text ++ numeral k)
  | .intro r s w => 'I' :: (r.text ++ s.text ++ w.text)
  | .quote x m => 'Q' :: (x.text ++ numeral m)
  | .apply u v k => 'A' :: (u.text ++ v.text ++ numeral k)
  | .mp u v => 'M' :: (u.text ++ v.text)

theorem Op.text_length (p : Op) : p.text.length = opLen p := by
  cases p <;> simp [Op.text, opLen, numeral_length, Nat.add_comm]

theorem Expr.text_length (e : Expr) : e.text.length = e.cost := by
  induction e <;> simp_all [Expr.text, Expr.cost, Bound.text, Bound.cost, numeral_length,
    Op.text_length] <;> omega

theorem Schema.text_length (s : Schema) : s.text.length = s.cost := by
  simp [Schema.text, Schema.cost, Price.text, Price.cost, numeral_length, Expr.text_length, Nat.add_assoc]

theorem Ref.text_length (r : Ref) : r.text.length = r.cost := by
  cases r <;> simp [Ref.text, Ref.cost, Schema.text_length, Nat.add_comm]

theorem Sentence.text_length (y : Sentence) : y.text.length = y.cost := by
  induction y <;> simp_all [Sentence.text, Sentence.cost, bitsText, Schema.text_length,
    Ref.text_length, Op.text_length, numeral_length] <;> omega

theorem Witness.text_length (w : Witness) : w.text.length = w.cost := by
  induction w <;> simp_all [Witness.text, Witness.cost] <;> omega

theorem File.text_length (x : File) : x.text.length = x.cost := by
  induction x <;> simp_all [File.text, File.cost, bitsText, Sentence.text_length,
    Schema.text_length, Ref.text_length, Witness.text_length, numeral_length] <;> omega

theorem notice_text : noticeFile.text = ['I', '*', '1', '.', '.', '.', 'B', '1', '0', '.', '1', '0', '.', 'B', '1', '.', '.', 'y', 'Q', 'x'] := by
  simp [File.text, noticeFile, Ref.text, notice, Schema.text, Price.text,
    Expr.text, Witness.text, numeral, binary, digit,
    expansion, Bound.text, ident]

theorem loop_text : loopFile.text = ['I', 'D', '1', '0', '.', '1', '.', '1', '.', 'R', 'S', 'i', 's', 'S', 'i', 's', '1', '0', '.', '1', '.', '1', '.', 'R', 'S', 'i', 's', 'S', 'i', 's', 'A', 'x', 'x'] := by
  simp [File.text, loopFile, Ref.text, loopRef, Schema.text, Price.text,
    Expr.text, loopSchema, guard, fb, Op.text, Reg.tag, Witness.text, numeral, binary, digit]

theorem physical_play (base : Base) (k : ℕ) (hk : 75 ≤ k) :
    check base (playFile k) = some (.run fb k fb k) ∧
    (playFile k).text.length = 68 + bitlen k ∧ (playFile k).text.length ≤ k := by
  have h := crossover k hk
  rw [File.text_length, play_size]
  refine ⟨play_checked base k h, ?_, h⟩
  rw [loop_size]; simp only [guard, Price.eval, num]; omega

end ExpansionAndPBL

#print axioms ExpansionAndPBL.price_fill
#print axioms ExpansionAndPBL.budget_valid
#print axioms ExpansionAndPBL.mp_bound
#print axioms ExpansionAndPBL.apply_valid
#print axioms ExpansionAndPBL.infer_valid
#print axioms ExpansionAndPBL.openCheck_valid
#print axioms ExpansionAndPBL.notice_checked
#print axioms ExpansionAndPBL.notice_size
#print axioms ExpansionAndPBL.standing_expansion
#print axioms ExpansionAndPBL.inspection
#print axioms ExpansionAndPBL.loop_checked
#print axioms ExpansionAndPBL.loop_size
#print axioms ExpansionAndPBL.play_size
#print axioms ExpansionAndPBL.play_checked
#print axioms ExpansionAndPBL.crossover
#print axioms ExpansionAndPBL.cooperation_tail
#print axioms ExpansionAndPBL.defect_74
#print axioms ExpansionAndPBL.fairbot_threshold_finite_and_certified
#print axioms ExpansionAndPBL.specialize_valid
#print axioms ExpansionAndPBL.specialize_bound
#print axioms ExpansionAndPBL.run_open
#print axioms ExpansionAndPBL.small_apply
#print axioms ExpansionAndPBL.small_checked
#print axioms ExpansionAndPBL.binary_length
#print axioms ExpansionAndPBL.Sentence.text_length
#print axioms ExpansionAndPBL.File.text_length
#print axioms ExpansionAndPBL.notice_text
#print axioms ExpansionAndPBL.loop_text
#print axioms ExpansionAndPBL.physical_play

#print axioms ExpansionAndPBL.Kernel.size

/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/

import Mathlib

noncomputable section


/-! Adaptive binary experiments with one choice of world per transcript. -/
open Set Filter Topology
namespace CausalSearch

def UnitP (p : ℝ) := 0 ≤ p ∧ p ≤ 1

def mix (p x y : ℝ) := (1-p)*x + p*y

lemma mix_le {p x y a : ℝ} (hp : UnitP p) (hx : x ≤ a) (hy : y ≤ a) : mix p x y ≤ a := by
  unfold mix
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hx),
             mul_nonneg hp.1 (sub_nonneg.mpr hy)]

lemma mix_unit {p x y : ℝ} (hp : UnitP p) (hx : UnitP x) (hy : UnitP y) : UnitP (mix p x y) :=
  ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hx.1) (mul_nonneg hp.1 hy.1),
    mix_le hp hx.2 hy.2⟩

lemma mix_coupling {p r x y u v e h : ℝ} (hp : UnitP p) (hu : UnitP u) (hv : UnitP v)
    (hr : |p-r| ≤ h) (hx : x-u ≤ e) (hy : y-v ≤ e) : mix p x y - mix r u v ≤ e+h := by
  have a : (p-r)*(v-u) ≤ h := calc
    _ ≤ |(p-r)*(v-u)| := le_abs_self _
    _ ≤ |p-r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hv.1,hu.2],by linarith [hu.1,hv.2]⟩)
    _ ≤ h := hr
  have b := mix_le hp hx hy
  unfold mix at *
  linarith

structure Experiment (Q A W : Type) where
  bit : W → Q → ℝ
  loss : W → A → ℝ
  prob : ∀ w q, UnitP (bit w q)
  bounded : ∀ w a, UnitP (loss w a)

/-- Fixed budget; a stopped strategy can pad with arbitrary questions. -/
inductive Tree (Q A : Type) : ℕ → Type where
  | report : A → Tree Q A 0
  | ask {n} : Q → Tree Q A n → Tree Q A n → Tree Q A (n+1)

/-- Finite private lotteries, allowing arbitrary real mixing weights. -/
inductive Plan (Q A : Type) (n : ℕ) where
  | pure : Tree Q A n → Plan Q A n
  | lottery (p : ℝ) : UnitP p → Plan Q A n → Plan Q A n → Plan Q A n

variable {Q A W Q' A' W' : Type} {n : ℕ}

def Tree.score (E : Experiment Q A W) (w : W) : {n : ℕ} → Tree Q A n → ℝ
  | _, .report a => E.loss w a
  | _, .ask q l r => mix (E.bit w q) (score E w l) (score E w r)

def Plan.score (E : Experiment Q A W) (w : W) : Plan Q A n → ℝ
  | .pure t => t.score E w
  | .lottery p _ l r => mix p (score E w l) (score E w r)

lemma Tree.unit (E : Experiment Q A W) (w : W) (t : Tree Q A n) : UnitP (t.score E w) := by
  induction t with
  | report a => exact E.bounded w a
  | ask q _ _ hl hr => exact mix_unit (E.prob w q) hl hr

lemma Plan.unit (E : Experiment Q A W) (w : W) (P : Plan Q A n) : UnitP (P.score E w) := by
  induction P with
  | pure t => exact t.unit E w
  | lottery p h _ _ hl hr => exact mix_unit h hl hr

def Tree.translate (q : Q → Q') (a : A → A') : {n : ℕ} → Tree Q A n → Tree Q' A' n
  | _, .report x => .report (a x)
  | _, .ask x l r => .ask (q x) (translate q a l) (translate q a r)

def Plan.translate (q : Q → Q') (a : A → A') : Plan Q A n → Plan Q' A' n
  | .pure t => .pure (t.translate q a)
  | .lottery p h l r => .lottery p h (translate q a l) (translate q a r)

/-- All queries, including repetitions and unrealized branches, use the same witness. -/
structure Translation (E : Experiment Q A W) (F : Experiment Q' A' W') (h e : ℝ) where
  query : Q → Q'
  answer : A → A'
  matched : ∀ w' : W', ∃ w : W, (∀ q, |F.bit w' (query q) - E.bit w q| ≤ h) ∧
    (∀ a, F.loss w' (answer a) - E.loss w a ≤ e)

variable {E : Experiment Q A W} {F : Experiment Q' A' W'} {h e : ℝ}

lemma Tree.transfer (T : Translation E F h e) (w : W) (w' : W')
    (hq : ∀ q, |F.bit w' (T.query q) - E.bit w q| ≤ h)
    (ha : ∀ a, F.loss w' (T.answer a) - E.loss w a ≤ e) (t : Tree Q A n) :
    (t.translate T.query T.answer).score F w' - t.score E w ≤ e + n*h := by
  induction t with
  | report a => simpa [translate,score] using ha a
  | @ask n q l r hl hr =>
    have k := mix_coupling (F.prob w' (T.query q)) (l.unit E w) (r.unit E w) (hq q) hl hr
    simpa only [translate,score,Nat.cast_succ,add_mul,one_mul,add_assoc] using k

lemma Plan.transfer (T : Translation E F h e) (w : W) (w' : W')
    (hq : ∀ q, |F.bit w' (T.query q) - E.bit w q| ≤ h)
    (ha : ∀ a, F.loss w' (T.answer a) - E.loss w a ≤ e) (P : Plan Q A n) :
    (P.translate T.query T.answer).score F w' - P.score E w ≤ e + n*h := by
  induction P with
  | pure t => exact t.transfer T w w' hq ha
  | lottery p hp l r hl hr =>
    have k := mix_le hp hl hr
    simp only [translate,score,mix] at k ⊢
    linarith

def Wins (E : Experiment Q A W) (n : ℕ) (b : ℝ) := 0 ≤ b ∧ ∃ P : Plan Q A n,
  ∀ w, P.score E w ≤ b

def risk (E : Experiment Q A W) (n : ℕ) := sInf {b | Wins E n b}

lemma risk_lower (E : Experiment Q A W) (n : ℕ) : BddBelow {b | Wins E n b} :=
  ⟨0, fun _ h => h.1⟩

lemma risk_le {b : ℝ} (hb : Wins E n b) : risk E n ≤ b := csInf_le (risk_lower E n) hb

def idle (q : Q) (a : A) : (n : ℕ) → Tree Q A n
  | 0 => .report a
  | n+1 => .ask q (idle q a n) (idle q a n)

lemma attainable (E : Experiment Q A W) (n : ℕ) [Nonempty Q] [Nonempty A] :
    {b | Wins E n b}.Nonempty := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨1,zero_le_one,.pure (idle q a n),fun w => ((idle q a n).unit E w).2⟩

theorem transfer_risk (T : Translation E F h e) (hh : 0 ≤ h) (he : 0 ≤ e)
    [Nonempty Q] [Nonempty A] (n : ℕ) : risk F n ≤ risk E n + (e + n*h) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (attainable E n)
  rintro b ⟨hb,P,hP⟩
  rw [sub_le_iff_le_add]
  refine risk_le ⟨by positivity, P.translate T.query T.answer, fun w' => ?_⟩
  obtain ⟨w,hq,ha⟩ := T.matched w'
  linarith [P.transfer T w w' hq ha,hP w]

/-- If a grid has uniform bidirectional simulation error η per query and per
    report, the finite-game value supplies matching risk bounds. -/
theorem value_sandwich [Nonempty Q] [Nonempty A] [Nonempty Q'] [Nonempty A']
    {η : ℝ} (hη : 0 ≤ η) (down : Translation E F η η) (up : Translation F E η η) (n : ℕ) :
    |risk F n - risk E n| ≤ (n+1:ℝ)*η := by
  rw [abs_sub_le_iff]
  constructor <;> linarith [transfer_risk down hη hη n,transfer_risk up hη hη n]

/-- Exact budget test even at a risk plateau. The finite values may be supplied
    by any succession of alphabets; nestedness is unnecessary. -/
theorem all_precisions [Nonempty Q] [Nonempty A] {ε : ℝ} : risk E n ≤ ε ↔
    ∀ η : ℝ, 0 < η → ∃ b, Wins E n b ∧ b < ε + η := by
  constructor
  · intro he η hη
    exact exists_lt_of_csInf_lt (attainable E n) (lt_add_of_le_of_pos he hη)
  · intro hr
    exact le_of_forall_pos_le_add fun η hη => by
      obtain ⟨_,hb,hb'⟩ := hr η hη
      exact (risk_le hb).trans hb'.le

end CausalSearch

open Set Metric
namespace CausalSearch
variable {Q A W : Type} {n : ℕ}

def restrict (E : Experiment Q A W) (q : Finset Q) (a : Finset A) : Experiment q a W where
  bit w i := E.bit w i
  loss w j := E.loss w j
  prob w i := E.prob w i
  bounded w j := E.bounded w j

def cols (E : Experiment Q A W) (s : Finset W) : Experiment Q A s where
  bit w i := E.bit w i
  loss w j := E.loss w j
  prob w i := E.prob w i
  bounded w j := E.bounded w j

/-- A bounded vector of any finite dimension has an internal finite net,
    including for a nonclosed range. -/
lemma vector_net {I : Type} [Fintype I] (f : W → I → ℝ) (hb : ∀ w i, UnitP (f w i))
    {η : ℝ} (hη : 0 < η) : ∃ s : Finset W, ∀ w : W, ∃ w' : s, ∀ i, |f w i - f w' i| ≤ η := by
  classical
  by_cases hw : Nonempty W
  · have hs : range f ⊆ Icc (0 : I → ℝ) 1 := by
      rintro _ ⟨w,rfl⟩
      exact ⟨fun i => (hb w i).1,fun i => (hb w i).2⟩
    obtain ⟨t,ht,hfin,hcover⟩ := finite_approx_of_totallyBounded
      (isCompact_Icc.totallyBounded.subset hs) η hη
    let s := (hfin.image (Function.invFun f)).toFinset
    refine ⟨s, fun w => ?_⟩
    obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp (hcover (mem_range_self w))
    have hin : Function.invFun f y ∈ s := by
      simp only [s, Set.Finite.mem_toFinset]; exact ⟨y,hy,rfl⟩
    refine ⟨⟨_,hin⟩, fun i => ?_⟩
    have h := ((dist_pi_lt_iff hη).mp (mem_ball.mp hz) i).le
    rw [Real.dist_eq] at h
    change |f w i - f (Function.invFun f y) i| ≤ η
    rwa [Function.invFun_eq (ht hy)]
  · exact ⟨∅, fun w => (hw ⟨w⟩).elim⟩

lemma restrict_up (E : Experiment Q A W) (q : Finset Q) (a : Finset A)
    [Nonempty q] [Nonempty a] (n : ℕ) : risk E n ≤ risk (restrict E q a) n := by
  let T : Translation (restrict E q a) E 0 0 :=
    ⟨Subtype.val,Subtype.val,fun w => ⟨w,fun _ => by simp [restrict],fun _ => by simp [restrict]⟩⟩
  simpa using transfer_risk T le_rfl le_rfl n

lemma cols_down (E : Experiment Q A W) [Nonempty Q] [Nonempty A] (s : Finset W)
    (n : ℕ) : risk (cols E s) n ≤ risk E n := by
  let T : Translation E (cols E s) 0 0 :=
    ⟨id,id,fun w => ⟨w,fun _ => by simp [cols],fun _ => by simp [cols]⟩⟩
  simpa using transfer_risk T le_rfl le_rfl n

/-- For fixed finite alphabets, a finite set of complete, precommitted
    columns gives a two-sided enclosure for the minimax risk. -/
theorem finite_columns (E : Experiment Q A W) [Fintype Q] [Fintype A] [Nonempty Q] [Nonempty A]
    (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ s : Finset W, risk (cols E s) n ≤ risk E n ∧
       risk E n ≤ risk (cols E s) n + (n+1:ℝ)*η := by
  let f : W → Q ⊕ A → ℝ := fun w => Sum.elim (E.bit w) (E.loss w)
  have hb : ∀ w i, UnitP (f w i) := by
    intro w i
    cases i with
    | inl q => exact E.prob w q
    | inr a => exact E.bounded w a
  obtain ⟨s,h⟩ := vector_net f hb hη
  let T : Translation (cols E s) E η η := ⟨id,id,by
    intro w
    obtain ⟨w',hw'⟩ := h w
    exact ⟨w',fun q => hw' (.inl q),fun a => (le_abs_self _).trans (hw' (.inr a))⟩⟩
  exact ⟨s,cols_down E s n,by linarith [transfer_risk T hη.le hη.le n]⟩

open Classical in
lemma Tree.support (E : Experiment Q A W) (t : Tree Q A n) :
    ∃ (q : Finset Q) (a : Finset A), ∀ (q' : Finset Q) (a' : Finset A), q ⊆ q' → a ⊆ a' →
      ∃ t' : Tree q' a' n, ∀ w, t'.score (restrict E q' a') w = t.score E w := by
  induction t with
  | report z =>
    exact ⟨∅,{z},fun _ _ _ h => ⟨.report ⟨z,h (by simp)⟩,fun _ => rfl⟩⟩
  | ask i _ _ hl hr =>
    obtain ⟨ql,al,hl⟩ := hl
    obtain ⟨qr,ar,hr⟩ := hr
    refine ⟨insert i (ql ∪ qr),al ∪ ar, fun q' a' hq ha => ?_⟩
    obtain ⟨l,hl⟩ := hl q' a' (fun _ h => hq (by simp [h])) (fun _ h => ha (by simp [h]))
    obtain ⟨r,hr⟩ := hr q' a' (fun _ h => hq (by simp [h])) (fun _ h => ha (by simp [h]))
    refine ⟨.ask ⟨i,hq (by simp)⟩ l r, fun w => ?_⟩
    rw [score,score,hl,hr]; rfl

open Classical in
lemma Plan.support (E : Experiment Q A W) (t : Plan Q A n) :
    ∃ (q : Finset Q) (a : Finset A), ∀ (q' : Finset Q) (a' : Finset A), q ⊆ q' → a ⊆ a' →
      ∃ t' : Plan q' a' n, ∀ w, t'.score (restrict E q' a') w = t.score E w := by
  induction t with
  | pure z =>
    obtain ⟨q,a,h⟩ := z.support E
    refine ⟨q,a,fun q' a' hq ha => ?_⟩
    obtain ⟨t',ht'⟩ := h q' a' hq ha
    exact ⟨.pure t',ht'⟩
  | lottery p hp _ _ hl hr =>
    obtain ⟨ql,al,hl⟩ := hl
    obtain ⟨qr,ar,hr⟩ := hr
    refine ⟨ql ∪ qr,al ∪ ar, fun q' a' hq ha => ?_⟩
    obtain ⟨l,hl⟩ := hl q' a' (fun _ h => hq (by simp [h])) (fun _ h => ha (by simp [h]))
    obtain ⟨r,hr⟩ := hr q' a' (fun _ h => hq (by simp [h])) (fun _ h => ha (by simp [h]))
    exact ⟨.lottery p hp l r,fun w => by simp only [score,hl,hr]⟩

/-- Matching finite matrix tests, including arbitrary tie laws, arbitrary
    noise, any compact locus, and equality at an infimum. -/
theorem finite_game_iff (E : Experiment Q A W) [Nonempty Q] [Nonempty A] (n : ℕ) (ε : ℝ) :
    risk E n ≤ ε ↔ ∀ η : ℝ, 0 < η → ∃ (q : Finset Q) (a : Finset A), q.Nonempty ∧ a.Nonempty ∧
      ∀ s : Finset W, risk (cols (restrict E q a) s) n ≤ ε + η := by
  classical
  constructor
  · intro h η hη
    obtain ⟨b,⟨hb,P,hP⟩,hlt⟩ := all_precisions.mp h η hη
    obtain ⟨q,a,hs⟩ := P.support E
    obtain ⟨i⟩ := ‹Nonempty Q›
    obtain ⟨z⟩ := ‹Nonempty A›
    obtain ⟨P',hP'⟩ := hs (insert i q) (insert z a) (by simp) (by simp)
    refine ⟨_,_,Finset.insert_nonempty i q, Finset.insert_nonempty z a, fun s => ?_⟩
    have h' : Wins (restrict E (insert i q) (insert z a)) n b :=
      ⟨hb,P',fun w => by rw [hP']; exact hP w⟩
    let _ : Nonempty ↥(insert i q) := ⟨⟨i,by simp⟩⟩
    let _ : Nonempty ↥(insert z a) := ⟨⟨z,by simp⟩⟩
    exact (cols_down _ s n).trans ((risk_le h').trans hlt.le)
  · intro h
    apply le_of_forall_pos_le_add
    intro η hη
    obtain ⟨q,a,hq,ha,hs⟩ := h (η/2) (by positivity)
    let _ : Nonempty q := hq.to_subtype
    let _ : Nonempty a := ha.to_subtype
    have hn : (0:ℝ) < n+1 := by positivity
    obtain ⟨s,_,hr⟩ := finite_columns (restrict E q a) n
      (show 0 < η/2 / (n+1:ℝ) by positivity)
    rw [mul_div_cancel₀ _ hn.ne'] at hr
    linarith [restrict_up E q a n, hs s]

#print axioms finite_game_iff
end CausalSearch

open Set
namespace CausalSearch

variable {M Q A : Type} {δ z r x y p t : ℝ}

/-- The two inequalities compare the action lottery with each pure optimum. -/
def Allowed (δ x p : ℝ) := UnitP p ∧ (1-p)*x ≤ δ ∧ -p*x ≤ δ

def flipBit (z p : ℝ) := z+(1-2*z)*p

lemma flipped_unit (hz : 0 ≤ z ∧ z ≤ 1/2) (hp : UnitP p) : UnitP (flipBit z p) := by
  have hb : 0 ≤ 1-2*z := by linarith [hz.2]
  unfold flipBit
  constructor <;> nlinarith [hz.1,hp.1,hp.2]

lemma flip_contract (hz : 0 ≤ z ∧ z ≤ 1/2) (h : |p-r| ≤ t) :
    |flipBit z p - flipBit z r| ≤ (1-2*z)*t := by
  have hb : 0 ≤ 1-2*z := by linarith [hz.2]
  rw [show flipBit z p - flipBit z r = (1-2*z)*(p-r) by unfold flipBit; ring,
    abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left h hb

lemma optimal (hd : 0 ≤ δ) (x : ℝ) : ∃ p, Allowed δ x p := by
  by_cases h : 0 ≤ x
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by linarith,by linarith⟩
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩

/-- Transfer a policy once, at each new question; no continuity hypothesis on it. -/
lemma repair (hd : 0 < δ) (ha : Allowed δ x p) (h : |x-y| ≤ r) :
    ∃ p', Allowed δ y p' ∧ |p-p'| ≤ r/(δ+r) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h
  have hh : 0 < δ+r := by positivity
  obtain ⟨a,ha₀,ha₁,ha₂⟩ := optimal le_rfl y
  obtain ⟨hp,hp₁,hp₂⟩ := ha
  let u := r/(δ+r)
  have hu : UnitP u := ⟨by unfold u; positivity, (div_le_one hh).mpr (by linarith)⟩
  have h1 : (1-p)*y ≤ δ+r := by nlinarith [hp.1,hp.2,(abs_le.mp h).1]
  have h2 : -p*y ≤ δ+r := by nlinarith [hp.1,hp.2,(abs_le.mp h).2]
  have h3 : (1-u)*(δ+r) = δ := by unfold u; field_simp; ring
  refine ⟨mix u p a,⟨mix_unit hu hp ha₀,?_,?_⟩,?_⟩
  · unfold mix
    linarith only [h3,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu.2),
                  mul_le_mul_of_nonneg_left ha₁ hu.1]
  · unfold mix
    linarith only [h3,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu.2),
                  mul_le_mul_of_nonneg_left ha₂ hu.1]
  · rw [show p - mix u p a = u*(p-a) by unfold mix; ring,abs_mul,abs_of_nonneg hu.1]
    exact mul_le_of_le_one_right hu.1 (abs_le.mpr ⟨by linarith [hp.1,ha₀.2],by linarith [hp.2,ha₀.1]⟩)

lemma share_iff (hx : 0 < x) (hy : 0 < y) :
    (∃ p, Allowed δ x p ∧ Allowed δ (-y) p) ↔ x*y/(x+y) ≤ δ := by
  rw [div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨p,⟨_,h,_⟩,_,_,h'⟩
    linarith only [mul_le_mul_of_nonneg_right h hy.le,mul_le_mul_of_nonneg_right h' hx.le]
  · intro h
    let a := x/(x+y)
    have hu : UnitP a := ⟨by unfold a; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
    have hp : a*(x+y) = x := div_mul_cancel₀ _ (by positivity)
    have u : (1-a)*x ≤ δ := by
      apply le_of_mul_le_mul_right _ (show 0 < x+y by positivity)
      linarith only [h,congrArg (· * x) hp]
    have v : -a*(-y) ≤ δ := by
      apply le_of_mul_le_mul_right _ (show 0 < x+y by positivity)
      linarith only [h,congrArg (· * y) hp]
    exact ⟨a,⟨hu,u,by nlinarith [hu.1]⟩,hu,by nlinarith [hu.2],v⟩

structure Task (M Q A : Type) where
  gap : M → Q → ℝ
  dist : M → A → ℝ
  bound : ∀ m a, UnitP (dist m a)

structure World (T : Task M Q A) (δ : ℝ) where
  model : M
  mean : Q → ℝ
  legal : ∀ q, Allowed δ (T.gap model q) (mean q)

variable (T : Task M Q A)

def game (δ : ℝ) (hz : 0 ≤ z ∧ z ≤ 1/2) : Experiment Q A (World T δ) where
  bit w q := flipBit z (w.mean q)
  loss w a := T.dist w.model a
  prob w q := flipped_unit hz (w.legal q).1
  bounded w := T.bound w.model

/-- Uniform positive-regret enclosure: its left side uses transfer of a
    precommitted policy to every rational question at once. The right side
    uses finite joint columns on the chosen query set. -/
theorem mesh_law [Nonempty Q] [Nonempty A] (n : ℕ) (hd : 0 < δ) (hz : 0 ≤ z ∧ z ≤ 1/2)
    (q : Finset Q) (a : Finset A) [Nonempty q] [Nonempty a]
    (hq : ∀ x : Q, ∃ y : q, ∀ m, |T.gap m y - T.gap m x| ≤ r)
    (ha : ∀ x : A, ∃ y : a, ∀ m, T.dist m y - T.dist m x ≤ t)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {η : ℝ} (hη : 0 < η) :
    ∃ s : Finset (World T δ),
      let V := risk (cols (restrict (game T δ hz) q a) s) n
      V - t - n*((1-2*z)*(r/(δ+r))) ≤ risk (game T δ hz) n ∧
      risk (game T δ hz) n ≤ V + (n+1:ℝ)*η := by
  choose Qf hQ using hq
  choose Af hA using ha
  let G := game T δ hz
  let F := restrict G q a
  let sim : Translation G F ((1-2*z)*(r/(δ+r))) t := ⟨Qf,Af,by
    intro w
    choose f hf using fun i => repair hd (w.legal (Qf i)) (hQ i w.model)
    exact ⟨⟨w.model,f,fun i => (hf i).1⟩,fun i => flip_contract hz (hf i).2,fun i => hA i w.model⟩⟩
  have hb : 0 ≤ 1-2*z := by linarith [hz.2]
  have h := transfer_risk sim (by positivity) ht n
  obtain ⟨s,hs,hs'⟩ := finite_columns F n hη
  refine ⟨s,?_⟩
  change risk (cols F s) n - t - n*((1-2*z)*(r/(δ+r))) ≤ risk G n ∧
      risk G n ≤ risk (cols F s) n + (n+1:ℝ)*η
  exact ⟨by linarith,(restrict_up G q a n).trans hs'⟩

#print axioms mesh_law
#print axioms share_iff
end CausalSearch

open Set Real
namespace CausalSearch

variable {Q A W : Type} {n : ℕ} {p q h : ℝ}

def affinity (p q : ℝ) := √p * √q + √(1-p)*√(1-q)

lemma UnitP.flip (hp : UnitP p) : UnitP (1-p) := ⟨by linarith [hp.2],by linarith [hp.1]⟩

lemma affinity_sq (hp : UnitP p) (hq : UnitP q) :
    (√p-√q)^2 + (√(1-p)-√(1-q))^2 = 2*(1-affinity p q) := by
  unfold affinity
  linarith only [sq_sqrt hp.1,sq_sqrt hq.1,sq_sqrt hp.flip.1,sq_sqrt hq.flip.1]

lemma affinity_le (hp : UnitP p) (hq : UnitP q) : affinity p q ≤ 1 := by
  linarith [affinity_sq hp hq, sq_nonneg (√p-√q),sq_nonneg (√(1-p)-√(1-q))]

lemma cauchy_pair {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √x * √u + √y * √v ≤ √(x+y) * √(u+v) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  rw [mul_pow, sq_sqrt (by positivity),sq_sqrt (by positivity)]
  apply le_of_sub_nonneg
  have eq : (x+y)*(u+v) - (√x * √u + √y * √v)^2 = (√x * √v - √y * √u)^2 := by
    rw [add_sq, sub_sq, mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hu,sq_sqrt hy,sq_sqrt hv]
    ring
  exact eq.symm ▸ sq_nonneg _

lemma affinity_mix {x y u v e : ℝ} (hp : UnitP p) (hq : UnitP q)
    (hx : UnitP x) (hy : UnitP y) (hu : UnitP u) (hv : UnitP v)
    (h1 : 1-affinity x u ≤ e) (h2 : 1-affinity y v ≤ e) (he : 0 ≤ e) :
    1-affinity (mix p x y) (mix q u v) ≤ e + (1-affinity p q) := by
  have pair : ∀ {a b c d : ℝ}, UnitP a → UnitP b → UnitP c → UnitP d →
      √(1-p)*√(1-q)*(√a*√c) + √p*√q*(√b*√d) ≤ √(mix p a b)*√(mix q c d) := by
    intro a b c d ha hb hc hd
    have m := cauchy_pair (mul_nonneg hp.flip.1 ha.1) (mul_nonneg hp.1 hb.1)
      (mul_nonneg hq.flip.1 hc.1) (mul_nonneg hq.1 hd.1)
    rw [sqrt_mul hp.flip.1,sqrt_mul hp.1,sqrt_mul hq.flip.1,sqrt_mul hq.1] at m
    unfold mix
    linarith only [m]
  have t1 := pair hx hy hu hv
  have t2 := pair hx.flip hy.flip hu.flip hv.flip
  have eq (a b c : ℝ) : mix a (1-b) (1-c) = 1-mix a b c := by unfold mix; ring
  rw [eq,eq] at t2
  have l := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √(1-p)*√(1-q) by positivity)
  have r := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √p*√q by positivity)
  have s := mul_le_of_le_one_left he (affinity_le hp hq)
  unfold affinity at *
  linarith only [l,r,s,t1,t2]

lemma affinity_test (hp : UnitP p) (hq : UnitP q) (h : 1-affinity p q ≤ e) :
    |p-q| ≤ √(2*e) := by
  have H : p-q = (√p*√(1-q)-√q*√(1-p))*(√p*√(1-q)+√q*√(1-p)) := by
    rw [mul_comm (_-_) (_+_), ← sq_sub_sq, mul_pow,mul_pow,sq_sqrt hp.1,sq_sqrt hq.1,sq_sqrt hp.flip.1,sq_sqrt hq.flip.1]; ring
  have b : √p*√(1-q)+√q*√(1-p) ≤ 1 := by
    have := affinity_le hp hq.flip
    unfold affinity at this
    rw [sub_sub_cancel] at this
    linarith
  have l : (√p*√(1-q)-√q*√(1-p))^2 + affinity p q ^2 = 1 := by
    unfold affinity
    rw [add_sq,sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,sq_sqrt hp.1,sq_sqrt hq.1,
        sq_sqrt hp.flip.1,sq_sqrt hq.flip.1]
    ring
  rw [H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √p*√(1-q)+√q*√(1-p))]
  exact (mul_le_of_le_one_right (abs_nonneg _) b).trans
    (Real.abs_le_sqrt (by linarith only [l,h,sq_nonneg (1-affinity p q)]))

/-- Terminal randomized test; its bit laws still use one fixed world for the entire tree. -/
def probe (E : Experiment Q A W) (f : A → ℝ) (hf : ∀ a, UnitP (f a)) : Experiment Q A W :=
  ⟨E.bit,fun _ => f,E.prob,fun _ => hf⟩

lemma Tree.aff_bound (E : Experiment Q A W) (u v : W) (f : A → ℝ) (hf : ∀ a, UnitP (f a))
    (hh : 0 ≤ h) (hb : ∀ i, 1-affinity (E.bit u i) (E.bit v i) ≤ h) (t : Tree Q A n) :
    1-affinity (t.score (probe E f hf) u) (t.score (probe E f hf) v) ≤ n*h := by
  induction t with
  | report a =>
    simp only [score,probe,affinity,mul_self_sqrt (hf a).1,mul_self_sqrt (hf a).flip.1,Nat.cast_zero]
    linarith
  | @ask m i l r hl hr =>
    have z := affinity_mix (E.prob u i) (E.prob v i) (l.unit (probe E f hf) u)
      (r.unit (probe E f hf) u) (l.unit (probe E f hf) v) (r.unit (probe E f hf) v) hl hr (by positivity)
    exact z.trans (by push_cast; linarith [hb i])

theorem Plan.test_bound (E : Experiment Q A W) (u v : W) (f : A → ℝ) (hf : ∀ a, UnitP (f a))
    (hh : 0 ≤ h) (hb : ∀ i, 1-affinity (E.bit u i) (E.bit v i) ≤ h) (P : Plan Q A n) :
    |P.score (probe E f hf) u - P.score (probe E f hf) v| ≤ √(2*(n*h)) := by
  apply affinity_test (P.unit _ _) (P.unit _ _)
  induction P with
  | pure t => exact Tree.aff_bound E u v f hf hh hb t
  | lottery p hp l r hl hr =>
    have z := affinity_mix hp hp (l.unit (probe E f hf) u)
      (r.unit (probe E f hf) u) (l.unit (probe E f hf) v) (r.unit (probe E f hf) v) hl hr (by positivity)
    rw [show affinity p p = 1 by
      simp only [affinity,mul_self_sqrt hp.1,mul_self_sqrt hp.flip.1]; ring, sub_self, add_zero] at z
    exact z

#print axioms Plan.test_bound
end CausalSearch

open Real Set
namespace CausalSearch
variable {Q A W : Type} {n : ℕ} {p q t C S h B : ℝ}

/-- A common action law for each pair hides the radial sign on the entire
    transcript. This is the leaf-to-root step, including private coins. -/
lemma Plan.hide (E : Experiment Q A W) (u v : W) (hb : ∀ i, E.bit v i = E.bit u i)
    (f : A → ℝ) (hf : ∀ a, UnitP (f a)) {c d : ℝ}
    (h : ∀ a, c+d*f a ≤ (E.loss u a + E.loss v a)/2) (P : Plan Q A n) :
    c+d*P.score (probe E f hf) u ≤ (P.score E u + P.score E v)/2 := by
  have step (a x y z x' y' z' : ℝ) (ha : UnitP a)
      (hx : c+d*x ≤ (y+z)/2) (hy : c+d*x' ≤ (y'+z')/2) :
      c+d*mix a x x' ≤ (mix a y y' + mix a z z')/2 := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hx ha.flip.1,mul_le_mul_of_nonneg_left hy ha.1]
  induction P with
  | pure tree =>
    simp only [score]
    induction tree with
    | report a => exact h a
    | ask i l r hl hr =>
      simp only [Tree.score,hb]
      exact step _ _ _ _ _ _ _ (E.prob u i) hl hr
  | lottery p hp l r hl hr => exact step _ _ _ _ _ _ _ hp hl hr

def pairLoss (u v q t : ℝ) := max |u-(q+t)| |v-(q-t)|

lemma diag_loss (u v q t : ℝ) :
    pairLoss u v q t = |(u+v)/2-q| + |(u-v)/2-t| := by
  unfold pairLoss
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  grind

lemma hidden (u v q t C S : ℝ) :
    q*S + |(u-v)/2-t*C| ≤
    (pairLoss u v (q*(C+S)) (t*(C+S)) + pairLoss u v (q*(C-S)) (t*(C-S)))/2 := by
  rw [diag_loss,diag_loss]
  have j : ∀ a b : ℝ, a-b ≤ |a|+|b| := fun a b => by linarith [le_abs_self a, neg_le_abs b]
  have k := j ((u+v)/2-q*(C-S)) ((u+v)/2-q*(C+S))
  have l := abs_add_le ((u-v)/2-t*(C+S)) ((u-v)/2-t*(C-S))
  rw [show (u-v)/2-t*(C+S)+((u-v)/2-t*(C-S)) = 2*((u-v)/2-t*C) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at l
  linarith only [k,l]

/-- The randomized test maps a reported half-difference into [0,1]. -/
def classify (v a : ℝ) := min 1 (max 0 ((v+a)/(2*a)))

lemma classify_unit (v a : ℝ) : UnitP (classify v a) :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma classify_le {a : ℝ} (ha : 0 < a) (v : ℝ) :
    2*a*classify v a ≤ |v+a| ∧ 2*a-2*a*classify v a ≤ |v-a| := by
  have h : 2*a*((v+a)/(2*a)) = v+a := mul_div_cancel₀ _ (by positivity)
  unfold classify at *
  rcases le_total ((v+a)/(2*a)) 0 with le|ge
  · rw [max_eq_left le,min_eq_right zero_le_one]
    constructor <;> linarith [abs_nonneg (v+a),neg_le_abs (v-a),mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*a) le]
  · rw [max_eq_right ge]
    rcases le_total ((v+a)/(2*a)) 1 with sub|sup
    · rw [min_eq_right sub]
      constructor <;> linarith [le_abs_self (v+a),neg_le_abs (v-a)]
    · rw [min_eq_left sup]
      constructor <;> linarith [abs_nonneg (v-a),le_abs_self (v+a),mul_le_mul_of_nonneg_left sup (by positivity : 0 ≤ 2*a)]

structure Four (E : Experiment Q A W) (q t C S h : ℝ) where
  pos : W
  pos' : W
  neg : W
  neg' : W
  samePos : ∀ i, E.bit pos' i = E.bit pos i
  sameNeg : ∀ i, E.bit neg' i = E.bit neg i
  close : ∀ i, 1-affinity (E.bit pos i) (E.bit neg i) ≤ h
  u : A → ℝ
  v : A → ℝ
  lossP : ∀ a, pairLoss (u a) (v a) (q*(C+S)) (t*(C+S)) ≤ E.loss pos a
  lossP' : ∀ a, pairLoss (u a) (v a) (q*(C-S)) (t*(C-S)) ≤ E.loss pos' a
  lossN : ∀ a, pairLoss (u a) (v a) (q*(C+S)) (-t*(C+S)) ≤ E.loss neg a
  lossN' : ∀ a, pairLoss (u a) (v a) (q*(C-S)) (-t*(C-S)) ≤ E.loss neg' a

/-- Nonasymptotic transverse cost, with the exact radial floor retained. -/
theorem four_bound [Nonempty Q] [Nonempty A] (E : Experiment Q A W) (n : ℕ)
    (F : Four E (B-t) t C S h) (ht : 0 < t) (hC : 0 < C) (hh : 0 ≤ h) :
    B*S+t*(C*(1-√(2*(n*h)))-S) ≤ risk E n := by
  apply le_csInf (attainable E n)
  rintro b ⟨_,P,hP⟩
  let f := fun a => classify ((F.u a-F.v a)/2) (t*C)
  have hf : ∀ a, UnitP (f a) := fun _ => classify_unit _ _
  have p := P.hide E F.pos F.pos' F.samePos f hf (c := (B-t)*S+2*(t*C)) (d := -(2*(t*C))) (by
    intro a
    dsimp only [f]
    linarith only [F.lossP a,F.lossP' a,hidden (F.u a) (F.v a) (B-t) t C S,
      (classify_le (mul_pos ht hC) ((F.u a-F.v a)/2)).2])
  have m := P.hide E F.neg F.neg' F.sameNeg f hf (c := (B-t)*S) (d := 2*(t*C)) (by
    intro a
    dsimp only [f]
    have j := hidden (F.u a) (F.v a) (B-t) (-t) C S
    rw [neg_mul, sub_neg_eq_add] at j
    linarith only [F.lossN a,F.lossN' a,j,(classify_le (mul_pos ht hC) ((F.u a-F.v a)/2)).1])
  have k := (le_abs_self _).trans (P.test_bound E F.pos F.neg f hf hh F.close)
  linarith only [mul_le_mul_of_nonneg_left k (mul_pos ht hC).le,p,m,hP F.pos,hP F.neg,hP F.pos',hP F.neg']

#print axioms four_bound
end CausalSearch

open Set Real
namespace CausalSearch
variable {u v x y δ p q r z : ℝ}

/-- A pair of models has a common law p exactly when p covers its two
    extreme pressures, one for each possible mistake. -/
def Band (δ x y p : ℝ) := UnitP p ∧ (1-p)*x ≤ δ ∧ p*y ≤ δ

lemma band_iff : Band δ (max x y) (max (-x) (-y)) p ↔ Allowed δ x p ∧ Allowed δ y p := by
  constructor
  · rintro ⟨hp,h,k⟩
    rw [mul_max_of_nonneg _ _ hp.flip.1, max_le_iff] at h
    rw [mul_max_of_nonneg _ _ hp.1, max_le_iff] at k
    exact ⟨⟨hp,h.1,by linarith [k.1]⟩,hp,h.2,by linarith [k.2]⟩
  · rintro ⟨⟨hp,h,k⟩,_,h',k'⟩
    unfold Band
    rw [mul_max_of_nonneg _ _ hp.flip.1, max_le_iff,mul_max_of_nonneg _ _ hp.1,max_le_iff]
    exact ⟨hp,⟨h,h'⟩,by linarith,by linarith⟩

lemma Band.flip (a : Band δ x y p) : Band δ y x (1-p) := by
  exact ⟨a.1.flip,by rw [sub_sub_cancel]; exact a.2.2,a.2.1⟩

lemma lower_end (hd : 0 < δ) (a : Band δ x y p) :
    ∃ t, Band δ x y t ∧ t ≤ p ∧ (t = 0 ∨ δ < x ∧ (1-t)*x = δ) := by
  by_cases h : x ≤ δ
  · exact ⟨0,⟨⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩,a.1.1,.inl rfl⟩
  · have hx : δ < x := lt_of_not_ge h
    have hxp := hd.trans hx
    let t := 1-δ/x
    have hh : (1-t)*x = δ := by unfold t; rw [sub_sub_cancel,div_mul_cancel₀ _ hxp.ne']
    have ht : 0 ≤ t := sub_nonneg.mpr ((div_le_one hxp).mpr hx.le)
    have hl : t ≤ p := by nlinarith [a.2.1]
    refine ⟨t,⟨⟨ht,hl.trans a.1.2⟩,hh.le,?_⟩,hl,.inr ⟨hx,hh⟩⟩
    rcases le_total y 0 with hy|hy
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hy).trans hd.le
    · exact (mul_le_mul_of_nonneg_right hl hy).trans a.2.2

lemma upper_end (hd : 0 < δ) (a : Band δ x y p) :
    ∃ t, Band δ x y t ∧ p ≤ t ∧ (t = 1 ∨ δ < y ∧ t*y = δ) := by
  obtain ⟨t,ht,h,he⟩ := lower_end hd a.flip
  exact ⟨1-t,ht.flip,by linarith,he.imp (by intro he; linarith) id⟩

lemma root_gap {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ x) (hu : 0 ≤ u)
    (h1 : x-y ≤ u*x) : (√x-√y)^2 ≤ u^2*x := by
  have h2 := Real.sqrt_le_sqrt h
  have h3 : √x-√y ≤ u*√x := by
    by_cases hz : x = 0
    · rw [hz]; simp [Real.sqrt_nonneg]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm hz)))
    nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg y),
      congrArg (u * ·) (Real.sq_sqrt hx)]
  have h4 := (sq_le_sq₀ (sub_nonneg.mpr h2) (by positivity)).mpr h3
  rwa [mul_pow,Real.sq_sqrt hx] at h4

lemma affinity_near (hp : UnitP p) (hq : UnitP q) (hqp : q ≤ p)
    (hz : 0 ≤ z ∧ z ≤ 1/2) (hu : 0 ≤ u)
    (h : p-q ≤ u*p) (k : p-q ≤ u*(1-q)) :
    1-affinity (flipBit z p) (flipBit z q) ≤ (2*(1-2*z)*u)^2 := by
  have hb : 0 ≤ 1-2*z := by linarith [hz.2]
  have hc := flipped_unit hz hp
  have hd := flipped_unit hz hq
  have hle : flipBit z q ≤ flipBit z p := by unfold flipBit; nlinarith
  have h2 : p ≤ 2 * flipBit z p := by
    unfold flipBit
    nlinarith [mul_nonneg hb hp.1,mul_nonneg hz.1 hp.flip.1]
  have k2 : 1-q ≤ 2 * (1-flipBit z q) := by
    unfold flipBit
    nlinarith [mul_nonneg hb hq.flip.1,mul_nonneg hz.1 hq.1]
  let a := 2*(1-2*z)*u
  have ha : 0 ≤ a := by unfold a; positivity
  have a1 : flipBit z p - flipBit z q ≤ a * flipBit z p := by
    unfold a
    have e := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h2 hu)) hb
    unfold flipBit at *; linarith only [e]
  have a2 : (1-flipBit z q) - (1-flipBit z p) ≤ a * (1-flipBit z q) := by
    unfold a
    have e := mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_left k2 hu)) hb
    unfold flipBit at *; linarith only [e]
  have e1 := (root_gap hc.1 hd.1 hle ha a1).trans (mul_le_of_le_one_right (sq_nonneg _) hc.2)
  have e2 := (root_gap hd.flip.1 hc.flip.1 (by linarith) ha a2).trans
    (mul_le_of_le_one_right (sq_nonneg _) hd.flip.2)
  change _ ≤ a^2
  linarith only [e1,e2,affinity_sq hc hd]

lemma band_move (hd : 0 < δ) (hx : x-u ≤ r) (hy : v-y ≤ r)
    (ha : Band δ x y p) (hb : Band δ u v q) (hq : q ≤ p) (hr : 0 ≤ r)
    (hz : 0 ≤ z ∧ z ≤ 1/2) :
    ∃ a b, Band δ x y a ∧ Band δ u v b ∧
      1-affinity (flipBit z a) (flipBit z b) ≤ (2*(1-2*z)*(r/δ))^2 := by
  obtain ⟨a,aa,hap,ae⟩ := lower_end hd ha
  obtain ⟨b,bb,hqb,be⟩ := upper_end hd hb
  rcases le_total a q with h|h
  · refine ⟨q,q,⟨hb.1,?_,?_⟩,hb,?_⟩
    · rcases le_total x 0 with e|e
      · exact (mul_nonpos_of_nonneg_of_nonpos hb.1.flip.1 e).trans hd.le
      · nlinarith [aa.2.1]
    · rcases le_total y 0 with e|e
      · exact (mul_nonpos_of_nonneg_of_nonpos hb.1.1 e).trans hd.le
      · nlinarith [ha.2.2]
    · have j := flipped_unit hz hb.1
      simp only [affinity,mul_self_sqrt j.1,mul_self_sqrt j.flip.1]
      linarith [sq_nonneg (2*(1-2*z)*(r/δ))]
  rcases le_total a b with h'|h'
  · refine ⟨a,a,aa,⟨aa.1,?_,?_⟩,?_⟩
    · rcases le_total u 0 with e|e
      · exact (mul_nonpos_of_nonneg_of_nonpos aa.1.flip.1 e).trans hd.le
      · nlinarith [hb.2.1]
    · rcases le_total v 0 with e|e
      · exact (mul_nonpos_of_nonneg_of_nonpos aa.1.1 e).trans hd.le
      · nlinarith [bb.2.2]
    · have j := flipped_unit hz aa.1
      simp only [affinity,mul_self_sqrt j.1,mul_self_sqrt j.flip.1]
      linarith [sq_nonneg (2*(1-2*z)*(r/δ))]
  refine ⟨a,b,aa,bb,affinity_near aa.1 bb.1 h' hz (div_nonneg hr hd.le) ?_ ?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    rcases be with he|⟨he,hv⟩
    · nlinarith [aa.1.2,aa.1.1]
    · linarith only [hv,aa.2.2,mul_le_mul_of_nonneg_right hy aa.1.1,
        mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr h')]
  · rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    rcases ae with he|⟨he,hv⟩
    · nlinarith [bb.1.1,bb.1.2]
    · linarith only [hv,bb.2.1,mul_le_mul_of_nonneg_right hx bb.1.flip.1,
        mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr h')]

theorem band_pair (hd : 0 < δ) (hx : |x-u| ≤ r) (hy : |v-y| ≤ r)
    (ha : Band δ x y p) (hb : Band δ u v q) (hz : 0 ≤ z ∧ z ≤ 1/2) :
    ∃ a b, Band δ x y a ∧ Band δ u v b ∧
      1-affinity (flipBit z a) (flipBit z b) ≤ (2*(1-2*z)*(r/δ))^2 := by
  have hr := (abs_nonneg _).trans hx
  rcases le_total q p with h|h
  · exact band_move hd (abs_le.mp hx).2 (abs_le.mp hy).2 ha hb h hr hz
  · obtain ⟨a,b,aa,bb,hc⟩ := band_move hd (by linarith [(abs_le.mp hx).1] : u-x ≤ r)
      (by linarith [(abs_le.mp hy).1]) hb ha h hr hz
    exact ⟨b,a,bb,aa,by unfold affinity at *; linarith only [hc]⟩

#print axioms band_pair
end CausalSearch

open Set Real
namespace CausalSearch
namespace Radial
variable {s b x y δ : ℝ}

/-- At probabilities b*s² and b any affine gap bounded at probability zero
obeys this overlap inequality. Orient the gap to have values -x and y. -/
theorem affine_bound (hs : 0 < s) (hs' : s < 1) (hx : 0 < x) (hy : 0 < y)
    {a c : ℝ} (h0 : -1 ≤ c) (hl : a*(b*s^2)+c = -x) (hr : a*b+c = y) :
    x*y/(x+y) ≤ (1-s)/(1+s) := by
  have he : x+s^2*y ≤ 1-s^2 := by
    linarith only [hl, congrArg (s^2 * ·) hr,
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-s^2 by nlinarith)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 1+s by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (add_pos hx hy).le, sq_nonneg (x-s*y)]

/-- Mix the coordinate 2p-1 at weight 1/(2bs) with the anchor -1. -/
theorem attain (hs : 0 < s) (hs' : s < 1) (hb : 0 < b) (ht : 1 ≤ 2*b*s) :
    let w := 1/(2*b*s)
    let g := fun p : ℝ => w*(2*p-1)-(1-w)
    0 < w ∧ w ≤ 1 ∧ g (b*s^2) = -(1-s) ∧ g b = (1-s)/s ∧
    (1-s)*((1-s)/s)/((1-s)+(1-s)/s) = (1-s)/(1+s) := by
  have hp : 0 < 1-s := by linarith
  have hn : 0 < (1-s)+(1-s)/s := by positivity
  dsimp
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ht, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [div_eq_div_iff hn.ne' (by positivity)]
    field_simp; ring

/-- Invert the overlap at the endpoint and divide the probability width by two. -/
theorem inverse (hd : 0 ≤ δ) (hl : 0 < s) (hu : δ < 1) (hb : 0 < b) :
    (1-s)/(1+s) ≤ δ ↔ (b-b*s^2)/2 ≤ 2*b*δ/(1+δ)^2 := by
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  have hp : 0 < b * (1-δ+s*(1+δ)) := mul_pos hb (add_pos (sub_pos.mpr hu) (by positivity))
  constructor
  · intro h
    linarith only [mul_le_mul_of_nonneg_left h hp.le]
  · intro h
    apply le_of_mul_le_mul_left _ hp
    linarith only [h]

variable {p q t a c : ℝ}

lemma overlap (hs : 0 < s) (hs' : s < 1) (h0 : |c| ≤ 1)
    (hδ : (1-s)/(1+s) = δ) (hd : 0 ≤ δ) (a : ℝ) :
    ∃ p, Allowed δ (a+c) p ∧ Allowed δ (a*s^2+c) p := by
  by_cases h : 0 ≤ a+c
  · by_cases h' : 0 ≤ a*s^2+c
    · exact ⟨1,⟨⟨zero_le_one,le_rfl⟩,by linarith,by linarith⟩,
          ⟨zero_le_one,le_rfl⟩,by linarith,by linarith⟩
    by_cases he : 0 = a+c
    · exact ⟨0,⟨⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩,
          ⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩
    have h₁ : 0 < a+c := lt_of_le_of_ne h he
    have h₂ : 0 < -(a*s^2+c) := by linarith
    have bnd := affine_bound (b := 1) (a := a) hs hs' h₂ h₁
      (abs_le.mp h0).1 (by ring) (by ring)
    rw [mul_comm (-(a*s^2+c)),add_comm (-(a*s^2+c)),hδ] at bnd
    simpa only [neg_neg] using (share_iff h₁ h₂).mpr bnd
  · by_cases h' : a*s^2+c ≤ 0
    · exact ⟨0,⟨⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩,
          ⟨le_rfl,zero_le_one⟩,by linarith,by linarith⟩
    have h₁ : 0 < -(a+c) := by linarith
    have h₂ : 0 < a*s^2+c := by linarith
    have bnd := affine_bound (b := 1) (a := -a) (c := -c) hs hs' h₂ h₁
      (by linarith [(abs_le.mp h0).2]) (by ring) (by ring)
    rw [hδ] at bnd
    obtain ⟨p,hp,hq⟩ := (share_iff h₂ h₁).mpr bnd
    exact ⟨p,by simpa only [neg_neg] using hq,hp⟩

/-- The analyst reports two child probabilities, after complementing the first. -/
structure Model where
  root : ℝ
  u : ℝ
  v : ℝ
  hroot : root ∈ Icc (1/4 : ℝ) (3/4)
  hu : u ∈ Icc (5/8 : ℝ) (7/8)
  hv : v ∈ Icc (5/8 : ℝ) (7/8)

structure Box (Q A : Type) extends Task Model Q A where
  readU : A → ℝ
  readV : A → ℝ
  valid : ∀ m a, max |readU a-m.u| |readV a-m.v| ≤ dist m a
  /-- On the root = 1/2 slice any mixture is affine in the two children,
      with coefficients bounded by evaluating on the full probability square. -/
  affine : ∀ i, ∃ a b c : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 ∧ |c| ≤ 1 ∧
    ∀ m : Model, m.root = 1/2 → gap m i = a*m.u + b*m.v + c

lemma ends {x y x' y' r : ℝ} (hx : |x-y| ≤ r) (hy : |x'-y'| ≤ r) :
    |max x x'-max y y'| ≤ r := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  rw [abs_le]
  grind

lemma scale_ends {r d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : |d| ≤ 8*t) :
    |d*r| ≤ 8*t := by
  rw [abs_mul,abs_of_nonneg hr]
  exact (mul_le_of_le_one_right (abs_nonneg _) hr').trans hd

lemma pair_bits (hs : 0 < s) (hs' : s < 1) (hδ : (1-s)/(1+s) = δ) (hd : 0 < δ)
    {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1/2) (h0 : |c| ≤ 1) (hxy : |x-y| ≤ 8*t) :
    ∃ p q, (Allowed δ (x+c) p ∧ Allowed δ (x*s^2+c) p) ∧
      (Allowed δ (y+c) q ∧ Allowed δ (y*s^2+c) q) ∧
      1-affinity (flipBit z p) (flipBit z q) ≤ (2*(1-2*z)*(8*t/δ))^2 := by
  obtain ⟨p,hp⟩ := overlap hs hs' h0 hδ hd.le x
  obtain ⟨q,hq⟩ := overlap hs hs' h0 hδ hd.le y
  have h₁ : |(x+c)-(y+c)| ≤ 8*t := by simpa using hxy
  have h₂ : |(x*s^2+c)-(y*s^2+c)| ≤ 8*t := by
    rw [add_sub_add_right_eq_sub,← sub_mul]
    exact scale_ends (sq_nonneg _) (by nlinarith) hxy
  have hn {u v : ℝ} (h : |u-v| ≤ 8*t) : |-v - -u| ≤ 8*t := by rwa [neg_sub_neg]
  obtain ⟨a,b,ha,hb,h⟩ := band_pair hd (ends h₁ h₂) (ends (hn h₁) (hn h₂))
    (band_iff.mpr hp) (band_iff.mpr hq) hz
  exact ⟨a,b,band_iff.mp ha,band_iff.mp hb,h⟩

lemma inside (hd : δ ≤ 1/16) (ht : 0 < t) (ht' : t ≤ δ/10)
    (hr : (15:ℝ)/17 ≤ s) (hr' : s ≤ 1) (hv : |v| ≤ t) :
    ((7:ℝ)/8 - t+v)*s^2 ∈ Icc (5/8 : ℝ) (7/8) := by
  obtain ⟨a,b⟩ := abs_le.mp hv
  have c : (69:ℝ)/80 ≤ 7/8-t+v := by linarith
  have d : (7:ℝ)/8-t+v ≤ 7/8 := by linarith
  have f : ((15:ℝ)/17)^2 ≤ s^2 := by nlinarith
  have g : s^2 ≤ 1 := by nlinarith
  constructor
  · linarith only [mul_le_mul c f (by positivity) (by linarith : 0 ≤ 7/8-t+v)]
  · exact (mul_le_of_le_one_right (by linarith) g).trans d

variable {Q A : Type}

theorem box_lower [Nonempty Q] [Nonempty A] (E : Box Q A) (n : ℕ)
    {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1/2) (hd : 0 < δ) (hd' : δ ≤ 1/16) (ht : 0 < t) (ht' : t ≤ δ/10) :
    let s := (1-δ)/(1+δ)
    let C := (1+s^2)/2
    let S := (1-s^2)/2
    7/8*S+t*(C*(1-√(2*(n*(2*(1-2*z)*(8*t/δ))^2)))-S) ≤ risk (game E.toTask δ hz) n := by
  intro s C S
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hs' : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hδ : (1-s)/(1+s) = δ := by
    rw [div_eq_iff (show 1+s ≠ 0 by positivity)]
    unfold s; field_simp; ring
  have h15 : (15:ℝ)/17 ≤ s := (le_div_iff₀ (by positivity)).mpr (by linarith)
  let q : ℝ := 7/8-t
  let model := fun (d r : ℝ) (hv : |d| ≤ t) (hr : 15/17 ≤ r) (hr' : r ≤ 1) =>
    Model.mk (1/2) ((q+d)*r^2) ((q+ -d)*r^2) (by constructor <;> norm_num)
      (inside hd' ht ht' hr hr' hv) (inside hd' ht ht' hr hr' (by rwa [abs_neg]))
  let P := model t 1 (by rw [abs_of_pos ht]) (by norm_num) le_rfl
  let P' := model t s (by rw [abs_of_pos ht]) h15 hs'.le
  let N := model (-t) 1 (by rw [abs_neg,abs_of_pos ht]) (by norm_num) le_rfl
  let N' := model (-t) s (by rw [abs_neg,abs_of_pos ht]) h15 hs'.le
  let h := (2*(1-2*z)*(8*t/δ))^2
  have aux : ∀ i, ∃ p r, (Allowed δ (E.gap P i) p ∧ Allowed δ (E.gap P' i) p) ∧
      (Allowed δ (E.gap N i) r ∧ Allowed δ (E.gap N' i) r) ∧
      1-affinity (flipBit z p) (flipBit z r) ≤ h := by
    intro i
    obtain ⟨a,b,c,ha,hb,hc,hg⟩ := E.affine i
    rw [hg P rfl,hg P' rfl,hg N rfl,hg N' rfl]
    let x := a*(q+t)+b*(q-t)
    let y := a*(q-t)+b*(q+t)
    have hxy : |x-y| ≤ 8*t := by
      obtain ⟨a1,a2⟩ := abs_le.mp ha
      obtain ⟨b1,b2⟩ := abs_le.mp hb
      unfold x y; rw [abs_le]; constructor <;> nlinarith
    convert pair_bits hs hs' hδ hd hz hc hxy using 6 <;> simp [x,y,P,P',N,N',model] <;> ring_nf
  choose pp nn hh using aux
  let F : Four (game E.toTask δ hz) q t C S h := {
    pos := ⟨P,pp,fun i => (hh i).1.1⟩
    pos' := ⟨P',pp,fun i => (hh i).1.2⟩
    neg := ⟨N,nn,fun i => (hh i).2.1.1⟩
    neg' := ⟨N',nn,fun i => (hh i).2.1.2⟩
    samePos := fun _ => rfl
    sameNeg := fun _ => rfl
    close := fun i => (hh i).2.2
    u := E.readU
    v := E.readV
    lossP := fun a => by
      convert E.valid P a using 3 <;> simp [pairLoss,game,P,model,C,S]; ring_nf
    lossP' := fun a => by
      convert E.valid P' a using 3 <;> simp [pairLoss,game,P',model,C,S]; ring_nf
    lossN := fun a => by
      convert E.valid N a using 3 <;> simp [pairLoss,game,N,model,C,S]; ring_nf
    lossN' := fun a => by
      convert E.valid N' a using 3 <;> simp [pairLoss,game,N',model,C,S]; ring_nf }
  exact four_bound _ n F ht (by unfold C; positivity) (by positivity)

#print axioms box_lower
end Radial
end CausalSearch

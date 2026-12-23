/- Prepared by Seinari's AI-assisted research group (Talya and Sara). -/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Computing a law from finite decisions

A compact solution set, two closed choices per test and converging finite
feasibility answers give stable finite prefixes. Tests on the path track a
cemetery state and detect ties and zero rows. The integral theorem takes
three limits in order, allowing failures of convergence on positive mass.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace PathLaw

section Decisions
variable {X : Type*} [TopologicalSpace X]

/-- Bits are stored in reverse order. -/
def front (ask : List Bool → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => ask (front ask n) :: front ask n

theorem prefix_stable (a : List Bool → Bool) (b : ℕ → List Bool → Bool)
    (h : ∀ l, ∀ᶠ n in atTop, b n l = a l) (p : ℕ) :
    ∀ᶠ n in atTop, front (b n) p = front a p := by
  induction p with
  | zero => simp [front]
  | succ p ih =>
    filter_upwards [ih, h (front a p)] with n hn hq
    rw [front, front, hn, hq]

def decideBit (viable : List Bool → Bool) (prefer : List Bool → Bool) (l : List Bool) : Bool :=
  if viable (prefer l :: l) then prefer l else !(prefer l)

theorem decision_stable (v p : List Bool → Bool) (V P : ℕ → List Bool → Bool)
    (hv : ∀ l, ∀ᶠ n in atTop, V n l = v l) (hp : ∀ l, ∀ᶠ n in atTop, P n l = p l)
    (r : ℕ) : ∀ᶠ n in atTop, front (decideBit (V n) (P n)) r = front (decideBit v p) r := by
  apply prefix_stable
  intro l
  filter_upwards [hv (p l :: l), hp l] with n hn hm
  simp [decideBit, hn, hm]

theorem path_exists (K : List Bool → Set X) (v p : List Bool → Bool)
    (hc : IsCompact (K [])) (hn : (K []).Nonempty)
    (hcl : ∀ l, IsClosed (K l))
    (hsub : ∀ l b, K (b :: l) ⊆ K l)
    (hcov : ∀ l b, K l ⊆ K (b :: l) ∪ K ((!b) :: l))
    (hv : ∀ l, v l = true ↔ (K l).Nonempty) :
    (⋂ i, K (front (decideBit v p) i)).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
  · intro i; rw [front]; apply hsub
  · intro i
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [front, decideBit]
      split
      · exact (hv _).mp (by assumption)
      · rename_i h
        obtain ⟨x,hx⟩ := ih
        rcases hcov _ (p _) hx with h₁ | h₂
        · exact False.elim (h ((hv _).mpr ⟨x,h₁⟩))
        · exact ⟨x,h₂⟩
  · exact hc
  · intro i; apply hcl

omit [TopologicalSpace X] in
theorem path_unique (K : ℕ → Set X) (x y : X)
    (sep : x ≠ y → ∃ i, ¬(x ∈ K i ∧ y ∈ K i))
    (hx : x ∈ ⋂ i, K i) (hy : y ∈ ⋂ i, K i) : x = y := by
  by_contra h
  obtain ⟨i,hi⟩ := sep h
  exact hi ⟨Set.mem_iInter.mp hx i, Set.mem_iInter.mp hy i⟩
end Decisions

/-- At finite resolution all tests are continuous. -/
def ramp (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (n * x))

theorem ramp_bounds (n : ℕ) (x : ℝ) : 0 ≤ ramp n x ∧ ramp n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_cont (n : ℕ) : Continuous (ramp n) := by unfold ramp; fun_prop

theorem ramp_stable (x : ℝ) : ∀ᶠ n in atTop, ramp n x = if 0 < x then 1 else 0 := by
  by_cases h : 0 < x
  · obtain ⟨k,hk⟩ := exists_nat_ge (1 / x)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hl := (div_le_iff₀ h).mp (hk.trans (Nat.cast_le.mpr hn))
    simp [ramp, h, min_eq_left hl]
  · have hn : x ≤ 0 := le_of_not_gt h
    filter_upwards with n
    have hl : min (1:ℝ) (n * x) ≤ 0 := (min_le_right _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hn)
    simp [ramp, h, max_eq_left hl]

/-- Scores for D₂, A₂ and storage with opposite signs. -/
def tri (n : ℕ) (x y : ℝ) : ℝ × ℝ × ℝ :=
  (ramp n (x^2) * (1 - ramp n (y^2)), ramp n (y^2) * (1 - ramp n (x^2)), ramp n (-x*y))

theorem tri_stable (x y : ℝ) : ∀ᶠ n in atTop, tri n x y =
    ((if y = 0 ∧ x ≠ 0 then 1 else 0), (if x = 0 ∧ y ≠ 0 then 1 else 0),
      (if x*y < 0 then 1 else 0)) := by
  filter_upwards [ramp_stable (x^2), ramp_stable (y^2), ramp_stable (-x*y)] with n hx hy hz
  rw [tri, hx, hy, hz]
  simp only [neg_mul, neg_pos, sq_pos_iff]
  by_cases h : x = 0 <;> by_cases g : y = 0 <;> simp [h,g]

/-- For c < 1, r is the squared row norm and d is the maximum square minus c*r. -/
def rowScore {k : ℕ} (n : ℕ) (r d : Fin k → ℝ) : ℝ :=
  1 - ∏ j, (1 - ramp n (r j) * (1 - ramp n (d j)))

theorem row_bounds {k : ℕ} (n : ℕ) (r d : Fin k → ℝ) :
    0 ≤ rowScore n r d ∧ rowScore n r d ≤ 1 := by
  have hb (j : Fin k) : 0 ≤ 1 - ramp n (r j) * (1 - ramp n (d j)) ∧
      1 - ramp n (r j) * (1 - ramp n (d j)) ≤ 1 := by
    obtain ⟨ha,hb⟩ := ramp_bounds n (r j)
    obtain ⟨hc,hd⟩ := ramp_bounds n (d j)
    constructor <;> nlinarith
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one (fun j _ => (hb j).1) (fun j _ => (hb j).2)),
    sub_le_self _ (Finset.prod_nonneg fun j _ => (hb j).1)⟩

theorem row_stable {k : ℕ} (r d : Fin k → ℝ) : ∀ᶠ n in atTop,
    rowScore n r d = if ∃ j, 0 < r j ∧ d j ≤ 0 then 1 else 0 := by
  have hr := eventually_all.mpr (fun j => ramp_stable (r j))
  have hd := eventually_all.mpr (fun j => ramp_stable (d j))
  filter_upwards [hr,hd] with n hn hm
  unfold rowScore
  split
  · rename_i h
    obtain ⟨j,hj,gj⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hn,hm,hj,not_lt.mpr gj])]
    norm_num
  · rename_i h
    push Not at h
    rw [Finset.prod_eq_one]
    · norm_num
    · intro j _
      by_cases hj : 0 < r j
      · simp [hm,h j hj]
      · simp [hn,hj]

theorem row_event {a r c : ℝ} (hr : 0 < r) : a / r ≤ c ↔ a - c*r ≤ 0 := by
  rw [div_le_iff₀ hr, sub_nonpos]

section Law
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

def collar (n : ℕ) (r : ℝ) := max 0 (min 1 (n + 1 - r))

theorem collar_bounds (n : ℕ) (r : ℝ) : 0 ≤ collar n r ∧ collar n r ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem collar_exhaust (r : ℝ) : ∀ᶠ n in atTop, collar n r = 1 := by
  obtain ⟨k,hk⟩ := exists_nat_ge r
  filter_upwards [eventually_ge_atTop k] with n h
  have h' := hk.trans (Nat.cast_le.mpr h)
  have hc : 1 ≤ (n:ℝ) + 1 - r := by linarith
  simp [collar, min_eq_left hc]

def running (y : ℕ → E) (t : ℕ) : ℝ :=
  (Finset.range (t+1)).sup' (by simp) (fun i => ‖y i‖)

theorem running_mono (y : ℕ → E) : Monotone (running y) := by
  intro i j hij
  unfold running
  apply Finset.sup'_le
  intro a ha
  exact Finset.le_sup' (fun i => ‖y i‖) ((Finset.range_mono (Nat.succ_le_succ hij)) ha)

theorem running_bdd_iff (y : ℕ → E) : BddAbove (Set.range (running y)) ↔
    BddAbove (Set.range (fun i => ‖y i‖)) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B,?_⟩
    rintro _ ⟨i,rfl⟩
    exact le_trans (Finset.le_sup' (fun j => ‖y j‖) (show i ∈ Finset.range (i+1) by simp))
      (h (Set.mem_range_self i))
  · rintro ⟨B,h⟩
    refine ⟨B,?_⟩
    rintro _ ⟨t,rfl⟩
    exact Finset.sup'_le _ _ (fun j _ => h (Set.mem_range_self j))

/-- A finite-time probe, a bounded-path mass and the final law. -/
def stage (n : ℕ) (f : ℕ → E → ℝ) (y : ℕ → E) (t : ℕ) :=
  collar n (running y t) * f n (y t)
def terminal (n : ℕ) (f : ℕ → E → ℝ) (y : ℕ → E) : Option E → ℝ
  | none => 0
  | some z => collar n (⨆ t, running y t) * f n z

def resolves (y : ℕ → E) : Option E → Prop
  | none => ¬BddAbove (Set.range (fun i => ‖y i‖))
  | some z => Tendsto y atTop (𝓝 z)

theorem stage_limit {n : ℕ} {f : ℕ → E → ℝ} {y : ℕ → E} {z : Option E}
    (hf : Continuous (f n)) (hz : resolves y z) :
    Tendsto (stage n f y) atTop (𝓝 (terminal n f y z)) := by
  cases z with
  | none =>
    have hn := mt (running_bdd_iff y).mp hz
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := not_bddAbove_iff.mp hn (n + (1:ℝ))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with t ht
    have hh : min (1:ℝ) (n + 1 - running y t) ≤ 0 := by
      apply (min_le_right _ _).trans
      linarith [(running_mono y ht)]
    simp [stage, collar, terminal, max_eq_left hh]
  | some z =>
    change Tendsto y atTop (𝓝 z) at hz
    have hb := (running_bdd_iff y).mpr hz.norm.bddAbove_range
    have hr := tendsto_atTop_ciSup (running_mono y) hb
    have hc : Continuous (collar n) := by unfold collar; fun_prop
    exact ((hc.tendsto _).comp hr).mul ((hf.tendsto _).comp hz)

theorem terminal_limit {f : ℕ → E → ℝ} {g : E → ℝ} {y : ℕ → E} (z : Option E)
    (hf : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (g a))) :
    Tendsto (fun n => terminal n f y z) atTop (𝓝 (z.elim 0 g)) := by
  cases z with
  | none => exact tendsto_const_nhds
  | some z =>
    apply (hf z).congr'
    filter_upwards [collar_exhaust (⨆ t, running y t)] with n hn
    simp [terminal,hn]

theorem bounded_dct {μ : Measure X} [IsFiniteMeasure μ] {F : ℕ → X → ℝ} {f : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ)
    (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ 1)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) hm (integrable_const _) _ ht
  intro n
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_of_nonneg (hb n x).1] using (hb n x).2

def orderedLimit (b : ℕ → ℕ → ℕ → ℝ) (a : ℝ) :=
  ∃ u : ℕ → ℕ → ℝ, ∃ v : ℕ → ℝ,
    (∀ n t, Tendsto (b n t) atTop (𝓝 (u n t))) ∧
    (∀ n, Tendsto (u n) atTop (𝓝 (v n))) ∧ Tendsto v atTop (𝓝 a)

/-- The innermost discretization may fail on a null set, depending on the tests. -/
theorem selection_law {μ : Measure X} [IsFiniteMeasure μ] (y : X → ℕ → E)
    (z : X → Option E) (hz : ∀ x, resolves (y x) (z x))
    (f : ℕ → E → ℝ) (g : E → ℝ) (hf : ∀ n, Continuous (f n))
    (hb : ∀ n a, 0 ≤ f n a ∧ f n a ≤ 1)
    (hg : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (a : ℕ → ℕ → ℕ → X → ℝ) (hm : ∀ n t r, AEStronglyMeasurable (a n t r) μ)
    (ha : ∀ n t r x, 0 ≤ a n t r x ∧ a n t r x ≤ 1)
    (ht : ∀ n t, ∀ᵐ x ∂μ, Tendsto (fun r => a n t r x) atTop (𝓝 (stage n f (y x) t))) :
    orderedLimit (fun n t r => ∫ x, a n t r x ∂μ) (∫ x, (z x).elim 0 g ∂μ) := by
  have h1 (n t : ℕ) := aestronglyMeasurable_of_tendsto_ae atTop (hm n t) (ht n t)
  have h2 (n : ℕ) : ∀ᵐ x ∂μ, Tendsto (fun t => stage n f (y x) t) atTop
      (𝓝 (terminal n f (y x) (z x))) :=
    ae_of_all _ fun x => stage_limit (hf n) (hz x)
  have h3 (n : ℕ) := aestronglyMeasurable_of_tendsto_ae atTop (h1 n) (h2 n)
  have h4 (n : ℕ) (r : ℝ) (v : E) : 0 ≤ collar n r * f n v ∧ collar n r * f n v ≤ 1 :=
    ⟨mul_nonneg (collar_bounds n r).1 (hb n v).1,
      mul_le_one₀ (collar_bounds n r).2 (hb n v).1 (hb n v).2⟩
  refine ⟨fun n t => ∫ x, stage n f (y x) t ∂μ, fun n => ∫ x, terminal n f (y x) (z x) ∂μ,
    fun n t => bounded_dct (hm n t) (ha n t) (ht n t),
    fun n => bounded_dct (h1 n) (fun _ _ => h4 n _ _) (h2 n), ?_⟩
  apply bounded_dct h3 _ (ae_of_all _ fun x => terminal_limit (z x) hg)
  intro n x
  cases z x with
  | none => exact ⟨le_rfl,zero_le_one⟩
  | some w => exact h4 n _ w

end Law
end PathLaw
#print axioms PathLaw.prefix_stable
#print axioms PathLaw.decision_stable
#print axioms PathLaw.path_exists
#print axioms PathLaw.path_unique
#print axioms PathLaw.ramp_bounds
#print axioms PathLaw.ramp_cont
#print axioms PathLaw.ramp_stable
#print axioms PathLaw.tri_stable
#print axioms PathLaw.row_bounds
#print axioms PathLaw.row_stable
#print axioms PathLaw.row_event
#print axioms PathLaw.collar_bounds
#print axioms PathLaw.collar_exhaust
#print axioms PathLaw.running_mono
#print axioms PathLaw.running_bdd_iff
#print axioms PathLaw.stage_limit
#print axioms PathLaw.terminal_limit
#print axioms PathLaw.bounded_dct
#print axioms PathLaw.selection_law

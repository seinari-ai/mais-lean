import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pair counts, Gaussian moment arithmetic, and the analytic transfer step in MAIS-O58.
The population calculation and ODE giving the hypotheses of `analytic_transfer`
are proved in PROOF_NOTE.md. -/
namespace PairGap
open MeasureTheory Filter Topology Set

/-- List of sums of ordered k-tuples, with multiplicities. -/
def sums (a : ℤ) : ℕ → List ℤ
  | 0 => [0]
  | k+1 => [1,-1,a,-a].flatMap fun x => (sums a k).map (x + ·)

def count (p a : ℤ) (k : ℕ) := (sums a k).countP (fun x => decide (p ∣ x))

private theorem noWrap (p : ℤ) (hp : 11 ≤ p) (hp' : p ≠ 12)
    (l : List ℤ) (hl : l.all (fun x => decide (x.natAbs ≤ 12 ∧ x.natAbs ≠ 11)) = true) :
    l.countP (fun x => decide (p ∣ x)) = l.countP (fun x => decide (x = 0)) := by
  apply List.countP_congr
  intro x hx
  have h := List.all_eq_true.mp hl x hx
  simp only [decide_eq_true_eq] at h ⊢
  constructor
  · intro hd
    by_cases ht : x.natAbs < p.natAbs
    · exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ht
    · have : p = 11 := by omega
      subst p
      rw [Int.dvd_iff_emod_eq_zero] at hd
      omega
  · rintro rfl
    exact dvd_zero p

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tuple_counts (p : ℤ) (hp : 11 ≤ p) (hp' : p ≠ 12) :
    count p 2 3 = 6 ∧ count p 2 4 = 36 ∧ count p 3 3 = 0 ∧ count p 3 4 = 44 := by
  unfold count
  rw [noWrap p hp hp' (sums 2 3) (by decide), noWrap p hp hp' (sums 2 4) (by decide),
      noWrap p hp hp' (sums 3 3) (by decide), noWrap p hp hp' (sums 3 4) (by decide)]
  decide

/-- Inclusion-exclusion on the complement of the four removed residues. -/
def triples (p t : ℝ) := p^2 - 12*p + 48 - t
def quadruples (p q : ℝ) := p^3 - 16*p^2 + 96*p - 256 + q

/-- Fourth-by-fourth Gaussian moment after summing the covariance over both lags. -/
def score (p t q : ℝ) : ℝ :=
  let r := p - 4
  9 * (2*r)^4 + 72 * (2*r)^2 * (2*r + 2) +
    24 * (2*quadruples p q + 8*triples p t + 6*r^2)

def moment (p a : ℤ) : ℝ := score p (count p a 3) (count p a 4)

theorem moment_gap (p : ℤ) (hp : 11 ≤ p) (hp' : p ≠ 12) :
    moment p 3 - moment p 2 = 1536 := by
  obtain ⟨h₂, h₂', h₃, h₃'⟩ := tuple_counts p hp hp'
  unfold moment
  rw [h₂, h₂', h₃, h₃']
  simp [score, triples, quadruples]
  ring

noncomputable def coefficient (p a : ℤ) : ℝ := moment p a * ((p:ℝ)-5) * ((p:ℝ)-3) / 256

theorem coefficient_gap (p : ℤ) (hp : 11 ≤ p) (hp' : p ≠ 12) :
    coefficient p 3 - coefficient p 2 = 6 * ((p:ℝ)-5) * ((p:ℝ)-3) := by
  have h := moment_gap p hp hp'
  unfold coefficient
  rw [show moment p 3 = 1536 + moment p 2 by linarith]
  ring

/-- If `d ε τ` is the trained probability difference for two pair misses,
`g ε` its small-initialization limit, and `scale ε` the common normalization,
then the asymptotic and analyticity in the note force a nonzero difference
for almost every scale and almost every sufficiently small threshold. -/
theorem analytic_transfer (p : ℤ) (hp : 11 ≤ p) (hp' : p ≠ 12)
    (d : ℝ → ℝ → ℝ) (g scale : ℝ → ℝ)
    (hm : Measurable (fun x : ℝ × ℝ => d x.1 x.2))
    (ha : ∀ ε : ℝ, ε > 0 → AnalyticOnNhd ℝ (d ε) (Ioi 0))
    (ht : ∀ ε : ℝ, ε > 0 → Tendsto (d ε) (𝓝[>] 0) (𝓝 (g ε)))
    (hg : Tendsto (fun ε => g ε / scale ε) (𝓝[>] 0)
      (𝓝 (coefficient p 3 - coefficient p 2))) :
    ∃ e : ℝ, 0 < e ∧ ∀ᵐ τ ∂(volume.restrict (Ioi (0:ℝ))),
      ∀ᵐ ε ∂(volume.restrict (Ioo 0 e)), d ε τ ≠ 0 := by
  rw [coefficient_gap p hp hp'] at hg
  have hpr : (11:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < (p:ℝ)-5 := by linarith
  have h₂ : 0 < (p:ℝ)-3 := by linarith
  have hpos := hg.eventually_const_lt (show 0 < 6 * ((p:ℝ)-5) * ((p:ℝ)-3) by positivity)
  obtain ⟨e, he, hei⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpos
  refine ⟨e, he, ?_⟩
  have hset : MeasurableSet {x : ℝ × ℝ | d x.1 x.2 ≠ 0} :=
    (measurableSet_eq_fun hm measurable_const).compl
  apply (Measure.ae_ae_comm (p := fun ε τ => d ε τ ≠ 0) hset).mp
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ε hε
  have hge : g ε ≠ 0 := by
    intro hz
    have hdiv : 0 < g ε / scale ε := hei hε
    simp [hz] at hdiv
  rcases (ha ε hε.1).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioi with h | h
  · have hconst : (d ε) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ using h hτ
    exact (hge (tendsto_nhds_unique (ht ε hε.1) (tendsto_const_nhds.congr' hconst.symm))).elim
  · exact h.filter_mono (ae_restrict_le_codiscreteWithin measurableSet_Ioi)

#print axioms tuple_counts
#print axioms moment_gap
#print axioms coefficient_gap
#print axioms analytic_transfer
end PairGap

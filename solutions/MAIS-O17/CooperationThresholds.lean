import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cooperation Thresholds over Families of Bounded Agents (MAIS-O17)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

The abstract budget arguments track explicit internal comparison certificates.
`pure_budget_step` combines two fairness implications at G(k); `pure_polynomial_tail`
removes the numeral-length term. `tagged_search_lower` counts distinct conclusions.
The proof note supplies the coding, uniform arithmetic proofs, growth induction
and program construction. Other sections address the additive model, the
external comparison theorem and auxiliary numerical length bounds.
-/

namespace CooperationThresholds

/-! ## Section 1: Generalized Inverse and Three-Line Monotonicity Split -/

/-- Largest natural number `x ≤ n` satisfying the decidable predicate `P`, or `0` if none. -/
def maxLe (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if P (n + 1) then n + 1 else maxLe P n

theorem maxLe_le (P : ℕ → Bool) : ∀ n, maxLe P n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    unfold maxLe
    split
    · exact le_rfl
    · exact Nat.le_succ_of_le (maxLe_le P n)

theorem maxLe_spec (P : ℕ → Bool) (h0 : P 0 = true) : ∀ n, P (maxLe P n) = true
  | 0 => h0
  | n + 1 => by
    unfold maxLe
    split
    · assumption
    · exact maxLe_spec P h0 n

theorem le_maxLe (P : ℕ → Bool) {y n : ℕ} (hyn : y ≤ n) (hy : P y = true) :
    y ≤ maxLe P n := by
  induction n with
  | zero =>
    have hy0 : y = 0 := Nat.eq_zero_of_le_zero hyn
    subst hy0
    exact Nat.zero_le _
  | succ n ih =>
    unfold maxLe
    by_cases htop : P (n + 1) = true
    · simp only [htop]
      exact hyn
    · simp only [htop]
      have hne : y ≠ n + 1 := by
        intro heq
        subst heq
        exact htop hy
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hyn hne))

/-- Generalized-inverse intermediate budget:
    largest `x ≤ f k` with `2 * (x + E x) ≤ f k`. -/
def genInv (E f : ℕ → ℕ) (k : ℕ) : ℕ :=
  maxLe (fun x => decide (2 * (x + E x) ≤ f k)) (f k)

theorem genInv_le (E f : ℕ → ℕ) (k : ℕ) : genInv E f k ≤ f k :=
  maxLe_le _ _

theorem genInv_add_le (E f : ℕ → ℕ) (k : ℕ) (h0 : 2 * E 0 ≤ f k) :
    2 * (genInv E f k + E (genInv E f k)) ≤ f k := by
  have h0' : decide (2 * (0 + E 0) ≤ f k) = true := by
    simp [h0]
  have hspec := maxLe_spec (fun x => decide (2 * (x + E x) ≤ f k)) h0' (f k)
  exact of_decide_eq_true hspec

theorem le_genInv (E f : ℕ → ℕ) (k y : ℕ) (hy : 2 * (y + E y) ≤ f k) :
    y ≤ genInv E f k := by
  have hy_le : y ≤ f k := by omega
  have hy_dec : decide (2 * (y + E y) ≤ f k) = true := decide_eq_true hy
  exact le_maxLe _ hy_le hy_dec

/-- Three-line monotonicity split: `A + lam ≤ genInv E f k` separates completely
    into a system-only term in `2 * lam` and a proof-length term in `2 * A`. -/
theorem genInv_split {E f : ℕ → ℕ} (hE : Monotone E) {k A lam : ℕ}
    (hlam : 2 * (2 * lam + E (2 * lam)) ≤ f k)
    (hA : 2 * (2 * A + E (2 * A)) ≤ f k) :
    A + lam ≤ genInv E f k := by
  apply le_genInv
  by_cases h : A ≤ lam
  · have h1 : A + lam ≤ 2 * lam := by omega
    have h2 : E (A + lam) ≤ E (2 * lam) := hE h1
    omega
  · have h1 : A + lam ≤ 2 * A := by omega
    have h2 : E (A + lam) ≤ E (2 * A) := hE h1
    omega

/-- Explicit threshold from a single lower-bound witness `f K_inv ≥ 2 * (2 * A + E (2 * A))`. -/
theorem genInv_tail_bound {E f lam : ℕ → ℕ} (hE : Monotone E) (hf : Monotone f)
    {A K_Ef K_inv : ℕ}
    (h_sys : ∀ k > K_Ef, 2 * (2 * lam k + E (2 * lam k)) ≤ f k)
    (h_inv : 2 * (2 * A + E (2 * A)) ≤ f K_inv) :
    ∀ k > max K_Ef K_inv, A + lam k ≤ genInv E f k := by
  intro k hk
  have hk1 : k > K_Ef := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : K_inv ≤ k := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hk)
  exact genInv_split hE (h_sys k hk1) (le_trans h_inv (hf hk2))

/-! ## Section 2: Effective Repaired Parametric Bounded Löb -/

/-- An abstract length-tracked proof system with internal comparison certificates.
    Every enlargement of a bounded box requires an explicit internal certificate `CertLe`,
    matching the repaired formulation of MAIS-P2. -/
structure BoundedSystem where
  /-- Formulas of one free parameter `k`. -/
  Form1 : Type
  imp : Form1 → Form1 → Form1
  /-- Bounded provability at a represented budget `b : ℕ → ℕ`. -/
  box : (ℕ → ℕ) → Form1 → Form1
  /-- `ProvTail K n φ` means `S ⊢_{≤ n} ∀ k > K, φ(k)`. -/
  ProvTail : ℕ → ℕ → Form1 → Prop
  /-- `CertLe K m u v` means `S ⊢_{≤ m} ∀ k > K, u(k) ≤ v(k)`. -/
  CertLe : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  /-- Numeral-length function `λ(k) = |k̄| + 1`. -/
  lam : ℕ → ℕ
  /-- Standing expansion bound `E^♯` (certified in `S`). -/
  E : ℕ → ℕ
  /-- System overhead constants. -/
  C_S : ℕ
  c_S : ℕ
  c_mp : ℕ
  c_id : ℕ
  c_in : ℕ
  c_bm : ℕ
  c_fwd : ℕ
  c_qd : ℕ
  c_syll : ℕ
  /-- Structural monotonicity of tail provability. -/
  weaken_tail : ∀ {K₁ K₂ n φ}, K₁ ≤ K₂ → ProvTail K₁ n φ → ProvTail K₂ n φ
  weaken_len : ∀ {K n₁ n₂ φ}, n₁ ≤ n₂ → ProvTail K n₁ φ → ProvTail K n₂ φ
  /-- Modus ponens on a common tail. -/
  mp_tail : ∀ {K n₁ n₂ φ ψ},
    ProvTail K n₁ (imp φ ψ) → ProvTail K n₂ φ → ProvTail K (n₁ + n₂ + c_mp) ψ
  /-- Propositional syllogism: from `A → B` and `B → C` infer `A → C`. -/
  imp_trans : ∀ {K n₁ n₂ φ ψ χ},
    ProvTail K n₁ (imp φ ψ) → ProvTail K n₂ (imp ψ χ) →
    ProvTail K (n₁ + n₂ + c_syll) (imp φ χ)
  /-- Propositional composition in the consequent:
      from `A → (B → C)` and `C → D` infer `A → (B → D)`. -/
  imp_comp₂ : ∀ {K n₁ n₂ φ ψ χ θ},
    ProvTail K n₁ (imp φ (imp ψ χ)) → ProvTail K n₂ (imp χ θ) →
    ProvTail K (n₁ + n₂ + c_syll) (imp φ (imp ψ θ))
  /-- Propositional absorption: from `A → (B → C)` and `A → B` infer `A → C`. -/
  imp_absorb : ∀ {K n₁ n₂ φ ψ χ},
    ProvTail K n₁ (imp φ (imp ψ χ)) → ProvTail K n₂ (imp φ ψ) →
    ProvTail K (n₁ + n₂ + c_syll) (imp φ χ)
  /-- Provable box monotonicity requires an explicit internal certificate `CertLe`. -/
  box_mono : ∀ {K m b₁ b₂ φ},
    CertLe K m b₁ b₂ → ProvTail K (m + c_bm) (imp (box b₁ φ) (box b₂ φ))
  /-- Two-step implication distribution in a box:
      from `□_a (φ → (ψ → χ))` infer `□_b φ → (□_c ψ → □_{a+b+c+2c_S} χ)`. -/
  imp_dist₂ : ∀ {K n a b c φ ψ χ},
    ProvTail K n (box a (imp φ (imp ψ χ))) →
    ProvTail K (n + c_id)
      (imp (box b φ) (imp (box c ψ) (box (fun k => a k + b k + c k + 2 * c_S) χ)))
  /-- Bounded inner necessitation using the standing expansion certificate `E`. -/
  inner_nec : ∀ (g : ℕ → ℕ) (φ : Form1),
    ProvTail 0 c_in (imp (box g φ) (box (fun k => E (g k)) (box g φ)))
  /-- Parametric diagonal lemma for `Φ(x, k) := □_{g(k)} x → p(k)` with fixed-point proof length `n_ψ`. -/
  diag_fixed : ∀ (g : ℕ → ℕ) (p : Form1),
    ∃ (ψ : Form1) (n_ψ : ℕ),
      ProvTail 0 n_ψ (imp (imp (box g ψ) p) ψ) ∧
      ProvTail 0 (E n_ψ + c_qd)
        (box (fun k => C_S + 2 * n_ψ + c_fwd + lam k) (imp ψ (imp (box g ψ) p)))
  /-- Final bounded necessitation + quantifier distribution step (length outside `N`). -/
  nec_quant : ∀ {K N φ},
    ProvTail K N φ → ∃ m, ProvTail K m (box (fun k => C_S + 2 * N + lam k) φ)

namespace BoundedSystem

/-- Tail provability without tracking the final proof length. -/
def ValidTail (S : BoundedSystem) (K : ℕ) (φ : S.Form1) : Prop :=
  ∃ n, S.ProvTail K n φ

/-- Explicit assembled proof length `N` of `∀ k > max K₀ K₁, ψ(k)` in Repaired PBL. -/
def pblInnerLen (S : BoundedSystem) (L₀ n_ψ m₁ : ℕ) : ℕ :=
  n_ψ +
    ((((S.E n_ψ + S.c_qd + S.c_id) + (m₁ + S.c_bm) + S.c_syll) + L₀ + S.c_syll)
      + S.c_in + S.c_syll) + S.c_mp

/-- **Effective Repaired Parametric Bounded Löb (generalized-inverse form).**
    Given an `L₀`-symbol proof of `∀ k > K₀, □_{f(k)} p(k) → p(k)`,
    using `g = genInv E f` and `h = E ∘ g`, the inner proof of `∀ k > K₂, ψ(k)`
    has explicit length `N = pblInnerLen S L₀ n_ψ m₁`, and any threshold `K_hat`
    at which `S` certifies `C_S + 2N + λ(k) ≤ g(k)` yields `S ⊢ ∀ k > K_hat, p(k)`. -/
theorem effective_repaired_pbl (S : BoundedSystem)
    {p : S.Form1} {f : ℕ → ℕ} {K₀ L₀ : ℕ}
    (h_refl : S.ProvTail K₀ L₀ (S.imp (S.box f p) p))
    (g : ℕ → ℕ)
    (h_certs : ∀ (n_ψ : ℕ),
      ∃ (K₁ m₁ : ℕ),
        S.CertLe K₁ m₁ (fun k => (S.C_S + 2 * n_ψ + S.c_fwd + S.lam k) + g k + S.E (g k) + 2 * S.c_S) f ∧
        ∃ (K_hat m₂ : ℕ),
          max K₀ K₁ ≤ K_hat ∧
          S.CertLe K_hat m₂ (fun k => S.C_S + 2 * S.pblInnerLen L₀ n_ψ m₁ + S.lam k) g) :
    ∃ (n_ψ K₁ m₁ K_hat : ℕ),
      S.ValidTail K_hat p ∧
      ∃ m₂, max K₀ K₁ ≤ K_hat ∧
        S.CertLe K_hat m₂ (fun k => S.C_S + 2 * S.pblInnerLen L₀ n_ψ m₁ + S.lam k) g := by
  obtain ⟨ψ, n_ψ, h_bwd, h_fwd_box⟩ := S.diag_fixed g p
  obtain ⟨K₁, m₁, h_cert2, K_hat, m₂, hK_le, h_cert4⟩ := h_certs n_ψ
  let K₂ := max K₀ K₁
  have hK₀_le : K₀ ≤ K₂ := le_max_left K₀ K₁
  have hK₁_le : K₁ ≤ K₂ := le_max_right K₀ K₁
  -- Step 1: Apply two-step implication distribution to the boxed forward fixed-point implication.
  have h_pre44 := S.imp_dist₂ (b := g) (c := fun k => S.E (g k)) h_fwd_box
  have h_pre44_K₂ := S.weaken_tail (Nat.zero_le K₂) h_pre44
  -- Step 2: Enlarge the outer box to `f` using `h_cert2` (Condition 2).
  have h_mono2 := S.weaken_tail hK₁_le (S.box_mono (φ := p) h_cert2)
  have h_step2 := S.imp_comp₂ h_pre44_K₂ h_mono2
  -- Step 3: Chain with the reflection premise `□_f p → p`.
  have h_refl_K₂ := S.weaken_tail hK₀_le h_refl
  have h_repair44 := S.imp_comp₂ h_step2 h_refl_K₂
  -- Step 4: Combine with bounded inner necessitation `□_g ψ → □_{E∘g} □_g ψ`.
  have h_in_K₂ := S.weaken_tail (Nat.zero_le K₂) (S.inner_nec g ψ)
  have h_repair46 := S.imp_absorb h_repair44 h_in_K₂
  -- Step 5: Derive `ψ` on the tail `K₂` using the backward fixed-point implication.
  have h_bwd_K₂ := S.weaken_tail (Nat.zero_le K₂) h_bwd
  have h_psi : S.ProvTail K₂ (S.pblInnerLen L₀ n_ψ m₁) ψ :=
    S.mp_tail h_bwd_K₂ h_repair46
  -- Step 6: Bounded necessitation + quantifier distribution gives `□_{C_S + 2N + λ} ψ`.
  obtain ⟨m_nq, h_box_psi⟩ := S.nec_quant h_psi
  have h_box_psi_hat := S.weaken_tail hK_le h_box_psi
  -- Step 7: Enlarge to `□_g ψ` using `h_cert4` (Condition 4), then apply `h_repair46`.
  have h_mono4 := S.box_mono (φ := ψ) h_cert4
  have h_box_g_psi := S.mp_tail h_mono4 h_box_psi_hat
  have h_repair46_hat := S.weaken_tail hK_le h_repair46
  have h_p := S.mp_tail h_repair46_hat h_box_g_psi
  exact ⟨n_ψ, K₁, m₁, K_hat, ⟨_, h_p⟩, m₂, hK_le, h_cert4⟩

/-- Two forward fixed-point implications can be sent directly to the *pure* budget
`G`. The two fairness proofs are charged individually. The result gives the short
inner proof and both consequences of noticing that proof. -/
theorem pure_budget_step (S : BoundedSystem) {A B ψ : S.Form1}
    {G g forward : ℕ → ℕ} {K L₁ L₂ n₁ n₂ n₃ m : ℕ}
    (hA : S.ProvTail K L₁ (S.imp (S.box G B) A))
    (hB : S.ProvTail K L₂ (S.imp (S.box G A) B))
    (ha : S.ProvTail K n₁ (S.box forward (S.imp ψ (S.imp (S.box g ψ) A))))
    (hb : S.ProvTail K n₂ (S.box forward (S.imp ψ (S.imp (S.box g ψ) B))))
    (hback : S.ProvTail K n₃ (S.imp (S.imp (S.box g ψ) A) (S.imp (S.imp (S.box g ψ) B) ψ)))
    (hcert : S.CertLe K m (fun k => forward k + g k + S.E (g k) + 2 * S.c_S) G) :
    let cost := fun n L => n + S.c_id + S.c_in + S.c_syll + (m + S.c_bm) + S.c_syll + L + S.c_syll
    S.ProvTail K (n₃ + cost n₂ L₁ + S.c_mp + cost n₁ L₂ + S.c_mp) ψ ∧
    S.ProvTail K (cost n₂ L₁) (S.imp (S.box g ψ) A) ∧
    S.ProvTail K (cost n₁ L₂) (S.imp (S.box g ψ) B) := by
  have hi := S.weaken_tail (Nat.zero_le K) (S.inner_nec g ψ)
  have hqa := S.imp_absorb (S.imp_dist₂ (b := g) (c := fun k => S.E (g k)) ha) hi
  have hqb := S.imp_absorb (S.imp_dist₂ (b := g) (c := fun k => S.E (g k)) hb) hi
  have ha' := S.imp_trans (S.imp_trans hqb (S.box_mono hcert)) hA
  have hb' := S.imp_trans (S.imp_trans hqa (S.box_mono hcert)) hB
  exact ⟨S.mp_tail (S.mp_tail hback ha') hb', ha', hb'⟩

end BoundedSystem

/-! ## Section 3: Improved Off-Diagonal Split and Polynomiality in the Additive Model -/

/-- Exact quantifier-distribution + projection budget in Critch's robust cooperation proof.
    In MAIS-P2 eq. (eq:Delta): `C₀ = 3*C + c_∧`, `κ_f = 4`, `κ_m = 2`, `κ_n = 1`. -/
def deltaBudget (C₀ κ_f κ_m κ_n : ℕ) (f lam : ℕ → ℕ) (k m n : ℕ) : ℕ :=
  C₀ + κ_f * f k + κ_m * lam m + κ_n * lam n

/-- **Improved off-diagonal split**: choosing `f(k) = k / (2 * κ_f)` lets `n > k` absorb
    `κ_f * f(k) + C₀ + κ_n * λ(n)` and `m > k` absorb `κ_f * f(k) + C₀ + κ_m * λ(m)`.
    Thus `G(Len(A_m))` only needs to absorb `κ_m * λ(m)`, and `G(Len(B_n))` only `κ_n * λ(n)`. -/
theorem improved_offdiag_split {C₀ κ_f κ_m κ_n : ℕ}
    {lam G lenA lenB : ℕ → ℕ} {K_log K_G : ℕ}
    (h_log_n : ∀ n > K_log, C₀ + κ_n * lam n ≤ n / 2)
    (h_log_m : ∀ m > K_log, C₀ + κ_m * lam m ≤ m / 2)
    (h_GA : ∀ m > K_G, κ_m * lam m ≤ G (lenA m))
    (h_GB : ∀ n > K_G, κ_n * lam n ≤ G (lenB n)) :
    let f := fun k => k / (2 * κ_f)
    ∀ k > max K_log K_G, ∀ m > k, ∀ n > k,
      deltaBudget C₀ κ_f κ_m κ_n f lam k m n ≤ n + G (lenA m) ∧
      deltaBudget C₀ κ_f κ_m κ_n f lam k m n ≤ m + G (lenB n) := by
  intro f k hk m hm n hn
  have hkf_k : κ_f * f k ≤ k / 2 := by
    have hmul : 2 * κ_f * (k / (2 * κ_f)) ≤ k := Nat.mul_div_le k (2 * κ_f)
    have : 2 * (κ_f * f k) ≤ k := by
      dsimp [f]
      linarith
    omega
  have hk_log : K_log < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_G : K_G < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hm_log : K_log < m := lt_trans hk_log hm
  have hn_log : K_log < n := lt_trans hk_log hn
  have hm_G : K_G < m := lt_trans hk_G hm
  have hn_G : K_G < n := lt_trans hk_G hn
  have h1 : C₀ + κ_n * lam n ≤ n / 2 := h_log_n n hn_log
  have h2 : C₀ + κ_m * lam m ≤ m / 2 := h_log_m m hm_log
  have h3 : κ_m * lam m ≤ G (lenA m) := h_GA m hm_G
  have h4 : κ_n * lam n ≤ G (lenB n) := h_GB n hn_G
  have hkf_n : κ_f * f k ≤ n / 2 := le_trans hkf_k (Nat.div_le_div_right (le_of_lt hn))
  have hkf_m : κ_f * f k ≤ m / 2 := le_trans hkf_k (Nat.div_le_div_right (le_of_lt hm))
  unfold deltaBudget
  constructor <;> omega

/-- Under canonical generator length `lam m ≤ lenA m + 1`, a purely linear growth
    bound `max κ_m κ_n * (x + 1) ≤ G x` suffices for the off-diagonal fit. -/
theorem linear_G_suffices {κ_m κ_n X_G : ℕ} {lam G lenA lenB : ℕ → ℕ}
    (h_G : ∀ x ≥ X_G, max κ_m κ_n * (x + 1) ≤ G x)
    (h_lenA : ∀ m, lam m ≤ lenA m + 1)
    (h_lenB : ∀ n, lam n ≤ lenB n + 1)
    {K_X : ℕ}
    (h_KX_A : ∀ m > K_X, X_G ≤ lenA m)
    (h_KX_B : ∀ n > K_X, X_G ≤ lenB n) :
    (∀ m > K_X, κ_m * lam m ≤ G (lenA m)) ∧
    (∀ n > K_X, κ_n * lam n ≤ G (lenB n)) := by
  constructor
  · intro m hm
    calc κ_m * lam m
        ≤ max κ_m κ_n * lam m := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ max κ_m κ_n * (lenA m + 1) := Nat.mul_le_mul_left _ (h_lenA m)
      _ ≤ G (lenA m) := h_G (lenA m) (h_KX_A m hm)
  · intro n hn
    calc κ_n * lam n
        ≤ max κ_m κ_n * lam n := Nat.mul_le_mul_right _ (le_max_right _ _)
      _ ≤ max κ_m κ_n * (lenB n + 1) := Nat.mul_le_mul_left _ (h_lenB n)
      _ ≤ G (lenB n) := h_G (lenB n) (h_KX_B n hn)

/-- Explicit polynomial inverse witness when `f k ≥ k / D` and `E m ≤ C_E * (m + 1)^e`. -/
theorem poly_budget_inv_witness {E f : ℕ → ℕ} {C_E e D A : ℕ} (hD : 0 < D)
    (hE : ∀ m, E m ≤ C_E * (m + 1) ^ e)
    (hf : ∀ k, k / D ≤ f k) :
    2 * (2 * A + E (2 * A)) ≤
      f (D * (2 * (2 * A + C_E * (2 * A + 1) ^ e))) := by
  have h1 : 2 * (2 * A + E (2 * A)) ≤ 2 * (2 * A + C_E * (2 * A + 1) ^ e) := by
    have := hE (2 * A)
    omega
  have h2 : D * (2 * (2 * A + C_E * (2 * A + 1) ^ e)) / D =
      2 * (2 * A + C_E * (2 * A + 1) ^ e) := Nat.mul_div_right _ hD
  calc 2 * (2 * A + E (2 * A))
      ≤ 2 * (2 * A + C_E * (2 * A + 1) ^ e) := h1
    _ = D * (2 * (2 * A + C_E * (2 * A + 1) ^ e)) / D := h2.symm
    _ ≤ f (D * (2 * (2 * A + C_E * (2 * A + 1) ^ e))) := hf _

/-- Explicit polynomial inverse witness for fractional-power budgets `k ≤ D * (f k)^q`. -/
theorem power_budget_inv_witness {E f : ℕ → ℕ} {C_E e D q A : ℕ}
    (hE : ∀ m, E m ≤ C_E * (m + 1) ^ e)
    (hf : ∀ k, k ≤ D * (f k) ^ q) :
    let Y := 2 * (2 * A + C_E * (2 * A + 1) ^ e)
    let K_inv := D * Y ^ q + 1
    2 * (2 * A + E (2 * A)) ≤ f K_inv := by
  intro Y K_inv
  have hEY : 2 * (2 * A + E (2 * A)) ≤ Y := by
    have := hE (2 * A)
    dsimp [Y]
    omega
  suffices hYf : Y ≤ f K_inv from le_trans hEY hYf
  by_contra hlt
  push Not at hlt
  have hpow : (f K_inv) ^ q ≤ Y ^ q := Nat.pow_le_pow_left (le_of_lt hlt) q
  have hmul : D * (f K_inv) ^ q ≤ D * Y ^ q := Nat.mul_le_mul_left D hpow
  have hfk : D * Y ^ q + 1 ≤ D * (f K_inv) ^ q := hf K_inv
  omega

/-! ## Section 4: Counting and Growth Estimates -/

/-- Elementary quadratic-vs-exponential bound: `s^2 ≤ 2^s` for all `s ≥ 4`. -/
theorem sq_le_two_pow : ∀ s ≥ 4, s * s ≤ 2 ^ s := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 4
    · have ih' := ih hk
      have h2k : 2 * k + 1 ≤ k * k := by nlinarith
      have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      calc (k + 1) * (k + 1)
          ≤ 2 * (k * k) := hstep
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
        _ = 2 ^ (k + 1) := by ring
    · have hk3 : k = 3 := by omega
      subst hk3
      decide

/-- For every exponent `a`, `(t + 1)^a ≤ 2^t` for all sufficiently large `t`. -/
theorem pow_eventually_le_two_pow (a : ℕ) :
    ∃ t₀, ∀ t ≥ t₀, (t + 1) ^ a ≤ 2 ^ t := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨0, fun t _ => Nat.one_le_pow t 2 (by decide)⟩
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    let s₀ := max 4 (a + 1)
    refine ⟨a * s₀, fun t ht => ?_⟩
    set s := t / a
    have hs : s₀ ≤ s := by
      have := Nat.div_le_div_right (c := a) ht
      rwa [Nat.mul_div_right s₀ ha_pos] at this
    have hs4 : 4 ≤ s := le_trans (le_max_left _ _) hs
    have hsa : a + 1 ≤ s := le_trans (le_max_right _ _) hs
    have ht_lt : t < a * (s + 1) := by
      have hmod : a * s + t % a = t := Nat.div_add_mod t a
      have hlt := Nat.mod_lt t ha_pos
      nlinarith
    have ht1 : t + 1 ≤ a * (s + 1) := ht_lt
    have hmul : a * (s + 1) ≤ s * s := by nlinarith
    have hbase : t + 1 ≤ 2 ^ s := le_trans ht1 (le_trans hmul (sq_le_two_pow s hs4))
    have hpow : (t + 1) ^ a ≤ (2 ^ s) ^ a := Nat.pow_le_pow_left hbase a
    have hsa_le : s * a ≤ t := Nat.div_mul_le_self t a
    calc (t + 1) ^ a
        ≤ (2 ^ s) ^ a := hpow
      _ = 2 ^ (s * a) := (Nat.pow_mul 2 s a).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hsa_le

/-- For every `q`, `(Nat.log2 M + 1)^q ≤ M` for all sufficiently large `M`. -/
theorem log_pow_eventually_le (q : ℕ) :
    ∃ M₀, ∀ M ≥ M₀, (Nat.log2 M + 1) ^ q ≤ M := by
  obtain ⟨t₀, ht₀⟩ := pow_eventually_le_two_pow q
  refine ⟨2 ^ t₀, fun M hM => ?_⟩
  have hlog : t₀ ≤ Nat.log2 M := by
    have hpos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hM
    exact (Nat.le_log2 (ne_of_gt hpos)).mpr hM
  have h1 : (Nat.log2 M + 1) ^ q ≤ 2 ^ Nat.log2 M := ht₀ (Nat.log2 M) hlog
  have hpos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hM
  have h2 : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le (ne_of_gt hpos)
  exact le_trans h1 h2

/-- There are fewer proof files than tags. A file has at most one tagged
conclusion after expansion. If a program cooperates at the test horizon exactly
when its own sentence is found, some tag defects there and cooperates thereafter.
The program construction and the bounds on file and tag counts are in the note. -/
theorem tagged_search_lower {files tags M : ℕ} (hcount : files < tags)
    (proves : Fin files → Fin tags → Prop) (cooperates : Fin tags → ℕ → Prop)
    (hunique : ∀ f i j, proves f i → proves f j → i = j)
    (hsearch : ∀ i, cooperates i M ↔ ∃ f, proves f i)
    (hlate : ∀ i k, M < k → cooperates i k) :
    ∃ i, ¬ cooperates i M ∧ ∀ k, M < k → cooperates i k := by
  have hmiss : ∃ i, ¬ cooperates i M := by
    by_contra h
    have hall : ∀ i, ∃ f, proves f i := fun i =>
      (hsearch i).mp (by_contra fun hi => h ⟨i, hi⟩)
    choose f hf using hall
    have hinj : Function.Injective f := by
      intro i j hij
      exact hunique (f j) i j (hij ▸ hf i) (hf j)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    exact (Nat.not_le.mpr hcount) hle
  obtain ⟨i, hi⟩ := hmiss
  exact ⟨i, hi, hlate i⟩

/-- Passing from the pointwise bound `C (size + bitlength k)^d ≤ k`
to a threshold polynomial in `size`, with an effective logarithmic tail. -/
theorem pure_polynomial_tail (C d : ℕ) :
    ∃ K, ∀ size k : ℕ, max K (C * (2 * size) ^ d) ≤ k →
      C * (size + (Nat.log2 k + 1)) ^ d ≤ k := by
  obtain ⟨K, hK⟩ := log_pow_eventually_le (d+1)
  refine ⟨max K (2 ^ (C * 2 ^ d)), ?_⟩
  intro size k hk
  have hKk : K ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hbig : 2 ^ (C * 2 ^ d) ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hpos : 0 < k := lt_of_lt_of_le (by positivity) hbig
  have hlog := (Nat.le_log2 (ne_of_gt hpos)).mpr hbig
  by_cases h : Nat.log2 k + 1 ≤ size
  · exact le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d))
      (le_trans (le_max_right _ _) hk)
  calc
    C * (size + (Nat.log2 k + 1)) ^ d ≤ C * (2 * (Nat.log2 k + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = C * 2 ^ d * (Nat.log2 k + 1) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ (Nat.log2 k + 1) * (Nat.log2 k + 1) ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = (Nat.log2 k + 1) ^ (d + 1) := by rw [pow_succ, mul_comm]
    _ ≤ k := hK k hKk

/-- A budget `B : ℕ → ℕ` is subpolynomial (`B(M) = M^{o(1)}`) if every fixed power
    of `B(M) + 1` is eventually bounded by `M`. -/
def Subpolynomial (B : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, ∃ M₀, ∀ M ≥ M₀, (B M + 1) ^ q ≤ M

/-- Every polylogarithmic budget `B(k) ≤ C_B * (Nat.log2 k + 2)^p` is subpolynomial. -/
theorem polylog_is_subpolynomial {B : ℕ → ℕ} {C_B p : ℕ}
    (hB : ∀ k, B k ≤ C_B * (Nat.log2 k + 2) ^ p) : Subpolynomial B := by
  intro q
  obtain ⟨M₁, hM₁⟩ := log_pow_eventually_le (q * (2 * p + 1))
  let K := max M₁ (max (2 ^ (C_B + 2)) 16)
  refine ⟨K, fun M hM => ?_⟩
  have hM_M1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM_C : 2 ^ (C_B + 2) ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM_16 : 16 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hlog_C : C_B + 2 ≤ Nat.log2 M := (Nat.le_log2 (by omega)).mpr hM_C
  have hlog_pos : 1 ≤ Nat.log2 M := by
    have : 2 ^ 1 ≤ M := by omega
    exact (Nat.le_log2 (by omega)).mpr this
  set L := Nat.log2 M + 1
  have hL2 : Nat.log2 M + 2 ≤ L ^ 2 := by
    dsimp [L]
    nlinarith
  have hCB_L : C_B + 1 ≤ L := by dsimp [L]; omega
  have hBM : B M + 1 ≤ L ^ (2 * p + 1) := by
    have h1 : B M + 1 ≤ (C_B + 1) * (Nat.log2 M + 2) ^ p := by
      have h2 := hB M
      have hpos : 1 ≤ (Nat.log2 M + 2) ^ p := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 : (Nat.log2 M + 2) ^ p ≤ (L ^ 2) ^ p := Nat.pow_le_pow_left hL2 p
    have h4 : (C_B + 1) * (Nat.log2 M + 2) ^ p ≤ L * (L ^ 2) ^ p :=
      Nat.mul_le_mul hCB_L h3
    have h5 : L * (L ^ 2) ^ p = L ^ (2 * p + 1) := by
      rw [← pow_mul, ← pow_succ']
    exact le_trans h1 (h5 ▸ h4)
  calc (B M + 1) ^ q
      ≤ (L ^ (2 * p + 1)) ^ q := Nat.pow_le_pow_left hBM q
    _ = L ^ (q * (2 * p + 1)) := by rw [← pow_mul]; ring_nf
    _ ≤ M := hM₁ M hM_M1

/-- Numerical size envelopes. They do not construct a proof of finite consistency. -/
def delayedGenLen (C_gen : ℕ) (M : ℕ) : ℕ :=
  C_gen * (Nat.log2 M + 1)

def delayedProofLen (C_con c_con C_b C_e e : ℕ) (B : ℕ → ℕ) (M : ℕ) : ℕ :=
  C_con * (B M + C_b * (Nat.log2 M + 1) + 1) ^ c_con + C_e * (Nat.log2 M + 1) ^ e

/-- The numerical envelope of a subpolynomial budget beats every proposed
polynomial threshold. The note instantiates it with the combined size of a
tagged generator and its fairness proofs. -/
theorem delayed_cooperator_superpoly_pure
    {B : ℕ → ℕ} (hB : Subpolynomial B)
    (C_gen C_con c_con C_b C_e e : ℕ) :
    ∀ C D : ℕ, ∃ M : ℕ,
      C * (delayedGenLen C_gen M + delayedProofLen C_con c_con C_b C_e e B M + 1) ^ D < M := by
  intro C D
  let p := max c_con (max e 1)
  let q := (D + 1) * (p + 2) + 2
  obtain ⟨M₁, hM₁⟩ := hB (2 * q)
  obtain ⟨M₂, hM₂⟩ := log_pow_eventually_le (2 * q)
  let Kconst := C + C_gen + C_con + C_b + C_e + 4
  let M := max (max M₁ M₂) (max (Kconst ^ (2 * q) + 1) (2 ^ (Kconst + 2)))
  refine ⟨M, ?_⟩
  have hM_M1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_M2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_K : Kconst ^ (2 * q) + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBM : (B M + 1) ^ (2 * q) ≤ M := hM₁ M hM_M1
  have hLM : (Nat.log2 M + 1) ^ (2 * q) ≤ M := hM₂ M hM_M2
  -- Bound `S := delayedGenLen + delayedProofLen + 1` in terms of `U := max (B M + 1) (Nat.log2 M + 1)`
  set U := max (B M + 1) (Nat.log2 M + 1)
  have hU_pos : 1 ≤ U := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
  have hU_pow : U ^ (2 * q) ≤ M := by
    by_cases h : B M + 1 ≤ Nat.log2 M + 1
    · have : U = Nat.log2 M + 1 := max_eq_right h
      rw [this]; exact hLM
    · have : U = B M + 1 := max_eq_left (le_of_not_ge h)
      rw [this]; exact hBM
  have h_gen : delayedGenLen C_gen M ≤ Kconst * U := by
    unfold delayedGenLen
    exact Nat.mul_le_mul (by omega) (le_max_right _ _)
  have h_inner : B M + C_b * (Nat.log2 M + 1) + 1 ≤ Kconst * U := by
    have h1 : B M + 1 ≤ U := le_max_left _ _
    have h2 : Nat.log2 M + 1 ≤ U := le_max_right _ _
    have h3 : C_b * (Nat.log2 M + 1) ≤ C_b * U := Nat.mul_le_mul_left _ h2
    have h4 : (C_b + 1) * U ≤ Kconst * U := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h_term1 : C_con * (B M + C_b * (Nat.log2 M + 1) + 1) ^ c_con ≤
      Kconst * (Kconst * U) ^ p := by
    have hpow1 : (B M + C_b * (Nat.log2 M + 1) + 1) ^ c_con ≤ (Kconst * U) ^ c_con :=
      Nat.pow_le_pow_left h_inner c_con
    have hKU_pos : 1 ≤ Kconst * U := Nat.mul_pos (by omega) hU_pos
    have hpow2 : (Kconst * U) ^ c_con ≤ (Kconst * U) ^ p :=
      Nat.pow_le_pow_right hKU_pos (le_max_left _ _)
    exact Nat.mul_le_mul (by omega) (le_trans hpow1 hpow2)
  have h_term2 : C_e * (Nat.log2 M + 1) ^ e ≤ Kconst * (Kconst * U) ^ p := by
    have hle : Nat.log2 M + 1 ≤ Kconst * U :=
      le_trans (le_max_right _ _) (Nat.le_mul_of_pos_left U (by omega))
    have hpow1 : (Nat.log2 M + 1) ^ e ≤ (Kconst * U) ^ e := Nat.pow_le_pow_left hle e
    have hKU_pos : 1 ≤ Kconst * U := Nat.mul_pos (by omega) hU_pos
    have hpow2 : (Kconst * U) ^ e ≤ (Kconst * U) ^ p :=
      Nat.pow_le_pow_right hKU_pos (le_trans (le_max_left _ _) (le_max_right _ _))
    exact Nat.mul_le_mul (by omega) (le_trans hpow1 hpow2)
  have h_one : 1 ≤ Kconst * (Kconst * U) ^ p := by
    have hKU_pos : 1 ≤ Kconst * U := Nat.mul_pos (by omega) hU_pos
    have hp_pos : 1 ≤ (Kconst * U) ^ p := Nat.one_le_pow _ _ hKU_pos
    nlinarith
  have h_gen' : delayedGenLen C_gen M ≤ Kconst * (Kconst * U) ^ p := by
    have hKU_pos : 1 ≤ Kconst * U := Nat.mul_pos (by omega) hU_pos
    have hp1 : 1 ≤ p := le_trans (le_max_right _ _) (le_max_right _ _)
    have hU_le : U ≤ (Kconst * U) ^ p := by
      calc U ≤ Kconst * U := Nat.le_mul_of_pos_left U (by omega)
        _ = (Kconst * U) ^ 1 := (pow_one _).symm
        _ ≤ (Kconst * U) ^ p := Nat.pow_le_pow_right hKU_pos hp1
    exact le_trans h_gen (Nat.mul_le_mul_left _ hU_le)
  have h_sum : delayedGenLen C_gen M + delayedProofLen C_con c_con C_b C_e e B M + 1 ≤
      (Kconst * U) ^ (p + 2) := by
    unfold delayedProofLen
    have h4 : 4 * (Kconst * (Kconst * U) ^ p) ≤ Kconst ^ 2 * (Kconst * U) ^ p := by
      have : 4 ≤ Kconst := by omega
      nlinarith
    have h5 : Kconst ^ 2 * (Kconst * U) ^ p ≤ (Kconst * U) ^ 2 * (Kconst * U) ^ p := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      exact Nat.le_mul_of_pos_right Kconst hU_pos
    have h6 : (Kconst * U) ^ 2 * (Kconst * U) ^ p = (Kconst * U) ^ (p + 2) := by
      rw [← pow_add]; congr 1; omega
    linarith
  have h_lhs : C * (delayedGenLen C_gen M + delayedProofLen C_con c_con C_b C_e e B M + 1) ^ D ≤
      Kconst ^ q * U ^ q := by
    have hpowD := Nat.pow_le_pow_left h_sum D
    rw [← pow_mul] at hpowD
    have hC : C ≤ Kconst := by omega
    have h1 : C * (delayedGenLen C_gen M + delayedProofLen C_con c_con C_b C_e e B M + 1) ^ D ≤
        Kconst * (Kconst * U) ^ ((p + 2) * D) := Nat.mul_le_mul hC hpowD
    rw [mul_pow] at h1
    have hK_exp : Kconst * (Kconst ^ ((p + 2) * D) * U ^ ((p + 2) * D)) =
        Kconst ^ ((p + 2) * D + 1) * U ^ ((p + 2) * D) := by ring
    rw [hK_exp] at h1
    have hexp1 : (p + 2) * D + 1 ≤ q := by dsimp [q]; nlinarith
    have hexp2 : (p + 2) * D ≤ q := by dsimp [q]; nlinarith
    have hK_le : Kconst ^ ((p + 2) * D + 1) ≤ Kconst ^ q :=
      Nat.pow_le_pow_right (by omega) hexp1
    have hU_le : U ^ ((p + 2) * D) ≤ U ^ q :=
      Nat.pow_le_pow_right hU_pos hexp2
    exact le_trans h1 (Nat.mul_le_mul hK_le hU_le)
  -- Finally `Kconst^q * U^q < M` because `(Kconst^q)^2 = Kconst^(2q) < M` and `(U^q)^2 = U^(2q) ≤ M`!
  have hsq : (Kconst ^ q * U ^ q) ^ 2 < M ^ 2 := by
    have hKq : (Kconst ^ q) ^ 2 < M := by
      rw [← pow_mul]
      have : q * 2 = 2 * q := by omega
      rw [this]
      omega
    have hUq : (U ^ q) ^ 2 ≤ M := by
      rw [← pow_mul]
      have : q * 2 = 2 * q := by omega
      rw [this]
      exact hU_pow
    rw [mul_pow]
    have hM2 : M ^ 2 = M * M := by ring
    rw [hM2]
    exact Nat.mul_lt_mul_of_lt_of_le' hKq hUq (by positivity)
  by_contra hge
  push Not at hge
  have hge2 : M ^ 2 ≤ (Kconst ^ q * U ^ q) ^ 2 := Nat.pow_le_pow_left (le_trans hge h_lhs) 2
  omega

/-- A function `G : ℕ → ℕ` is sub-exponential (`G(x) = 2^{o(x)}`) if every fixed power
    of `G(x) + 1` is eventually bounded by `2^x`. -/
def Subexponential (G : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, ∃ x₀, ∀ x ≥ x₀, (G x + 1) ^ q ≤ 2 ^ x

/-- If `G` is sub-exponential, then `k ↦ G (C_len * (Nat.log2 k + 1))`
    is subpolynomial. -/
theorem subexp_comp_log_is_subpolynomial {G : ℕ → ℕ}
    (hG : Subexponential G) (C_len : ℕ) :
    Subpolynomial (fun k => G (C_len * (Nat.log2 k + 1))) := by
  intro q
  by_cases hC : C_len = 0
  · subst hC
    refine ⟨(G 0 + 1) ^ q, fun M hM => ?_⟩
    simpa using hM
  · have hC_pos : 0 < C_len := Nat.pos_of_ne_zero hC
    obtain ⟨x₀, hx₀⟩ := hG (q * (2 * C_len))
    refine ⟨2 ^ (max x₀ 2), fun M hM => ?_⟩
    have hMpos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hM
    have hlog_ge : max x₀ 2 ≤ Nat.log2 M := (Nat.le_log2 (ne_of_gt hMpos)).mpr hM
    have hlog2 : 2 ≤ Nat.log2 M := le_trans (le_max_right _ _) hlog_ge
    have hx : x₀ ≤ C_len * (Nat.log2 M + 1) := by
      have h1 : x₀ ≤ Nat.log2 M := le_trans (le_max_left _ _) hlog_ge
      nlinarith
    have h1 := hx₀ (C_len * (Nat.log2 M + 1)) hx
    -- `((G x + 1)^q)^(2*C_len) = (G x + 1)^(q * (2*C_len)) ≤ 2^(C_len * (log2 M + 1)) ≤ 2^(2 * C_len * log2 M) = (2^(log2 M))^(2*C_len)`
    have h2 : C_len * (Nat.log2 M + 1) ≤ 2 * C_len * Nat.log2 M := by nlinarith
    have h3 : (G (C_len * (Nat.log2 M + 1)) + 1) ^ (q * (2 * C_len)) ≤
        (2 ^ Nat.log2 M) ^ (2 * C_len) := by
      calc (G (C_len * (Nat.log2 M + 1)) + 1) ^ (q * (2 * C_len))
          ≤ 2 ^ (C_len * (Nat.log2 M + 1)) := h1
        _ ≤ 2 ^ (2 * C_len * Nat.log2 M) := Nat.pow_le_pow_right (by decide) h2
        _ = 2 ^ (Nat.log2 M * (2 * C_len)) := by ring_nf
        _ = (2 ^ Nat.log2 M) ^ (2 * C_len) := Nat.pow_mul 2 _ _
    rw [pow_mul] at h3
    have h4 : (G (C_len * (Nat.log2 M + 1)) + 1) ^ q ≤ 2 ^ Nat.log2 M := by
      by_contra hlt
      push Not at hlt
      have : (2 ^ Nat.log2 M) ^ (2 * C_len) <
          ((G (C_len * (Nat.log2 M + 1)) + 1) ^ q) ^ (2 * C_len) :=
        Nat.pow_lt_pow_left hlt (by omega)
      omega
    exact le_trans h4 (Nat.log2_self_le (ne_of_gt hMpos))

/-- Every polynomial `G(x) ≤ C_G * (x + 1)^p` is sub-exponential. -/
theorem poly_is_subexponential {G : ℕ → ℕ} {C_G p : ℕ}
    (hG : ∀ x, G x ≤ C_G * (x + 1) ^ p) : Subexponential G := by
  intro q
  obtain ⟨x₁, hx₁⟩ := pow_eventually_le_two_pow (q * (p + 1))
  refine ⟨max x₁ (C_G + 1), fun x hx => ?_⟩
  have hx_x1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx_C : C_G + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hGx : G x + 1 ≤ (x + 1) ^ (p + 1) := by
    have h1 := hG x
    have hpos : 1 ≤ (x + 1) ^ p := Nat.one_le_pow _ _ (by omega)
    have h2 : G x + 1 ≤ (C_G + 1) * (x + 1) ^ p := by nlinarith
    have h3 : (C_G + 1) * (x + 1) ^ p ≤ (x + 1) * (x + 1) ^ p :=
      Nat.mul_le_mul_right _ (by omega)
    calc G x + 1 ≤ (x + 1) * (x + 1) ^ p := le_trans h2 h3
      _ = (x + 1) ^ (p + 1) := by rw [pow_succ']
  calc (G x + 1) ^ q
      ≤ ((x + 1) ^ (p + 1)) ^ q := Nat.pow_le_pow_left hGx q
    _ = (x + 1) ^ (q * (p + 1)) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ x := hx₁ x hx_x1

/-- Numerical size estimate for subexponential budgets composed with a logarithmic
source-length bound. The application requires that bound as a hypothesis. -/
theorem len_budget_superpoly_subexp {G : ℕ → ℕ}
    (hG : Subexponential G) (C_len C_gen C_con c_con C_b C_e e : ℕ) :
    ∀ C D : ℕ, ∃ M : ℕ,
      C * (delayedGenLen C_gen M +
        delayedProofLen C_con c_con C_b C_e e (fun k => G (C_len * (Nat.log2 k + 1))) M + 1) ^ D < M :=
  delayed_cooperator_superpoly_pure (subexp_comp_log_is_subpolynomial hG C_len)
    C_gen C_con c_con C_b C_e e

/-- Conversely, an exponential `G(x) ≥ 2^(x / q)` makes `G(Nat.log2 k)` a fractional power
    of `k`: `k ≤ 4 * (G (Nat.log2 k))^q`, yielding a polynomial upper bound via `power_budget_inv_witness`. -/
theorem exp_G_comp_log_power {G : ℕ → ℕ} {q : ℕ} (hq : 0 < q)
    (hG : ∀ x, 2 ^ (x / q) ≤ G x) :
    ∀ k ≥ 1, k ≤ 2 ^ q * (G (Nat.log2 k)) ^ q := by
  intro k hk
  have h1 : 2 ^ (Nat.log2 k / q) ≤ G (Nat.log2 k) := hG (Nat.log2 k)
  have h2 : (2 ^ (Nat.log2 k / q)) ^ q ≤ (G (Nat.log2 k)) ^ q := Nat.pow_le_pow_left h1 q
  rw [← pow_mul] at h2
  have h3 : Nat.log2 k < (Nat.log2 k / q) * q + q := by
    have hmod := Nat.div_add_mod (Nat.log2 k) q
    have hlt := Nat.mod_lt (Nat.log2 k) hq
    nlinarith
  have hk_lt : k < 2 ^ (Nat.log2 k + 1) := Nat.lt_log2_self
  have h4 : Nat.log2 k + 1 ≤ (Nat.log2 k / q) * q + q := h3
  calc k ≤ 2 ^ (Nat.log2 k + 1) := le_of_lt hk_lt
    _ ≤ 2 ^ ((Nat.log2 k / q) * q + q) := Nat.pow_le_pow_right (by decide) h4
    _ = 2 ^ q * 2 ^ ((Nat.log2 k / q) * q) := by rw [pow_add]; ring
    _ ≤ 2 ^ q * (G (Nat.log2 k)) ^ q := Nat.mul_le_mul_left _ h2

/-! ## Section 5: Published JSL Condition vs Earlier arXiv Condition -/

/-- Asymptotic domination `g ≺ f` (equivalently `f ≻ g`). -/
def Dominates (f g : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M * g k ≤ f k

/-- Critch's published JSL condition `G(x) ≻ E(O(x))`. -/
def DomLinArg (G E : ℕ → ℕ) : Prop :=
  ∀ c M : ℕ, ∃ N : ℕ, ∀ x ≥ N, M * E (c * x) ≤ G x

/-- Critch's first hypothesis `E(O(lg k)) ≺ k`. -/
def DomLogArg (f E : ℕ → ℕ) : Prop :=
  ∀ c M : ℕ, ∃ N : ℕ, ∀ k ≥ N, M * E (c * Nat.log2 k) ≤ f k

/-- Key lemma: `E(O(lg k)) ≺ k` implies `E(c * lg k) ≤ Nat.sqrt k` eventually! -/
theorem domLogArg_id_le_sqrt {E : ℕ → ℕ} (hE_mono : Monotone E)
    (hE : DomLogArg id E) (c : ℕ) :
    ∃ N : ℕ, ∀ k ≥ N, E (c * Nat.log2 k) ≤ Nat.sqrt k := by
  obtain ⟨N₀, hN₀⟩ := hE (3 * c) 1
  refine ⟨max ((N₀ + 1) ^ 2) 16, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk
  have hkN : (N₀ + 1) ^ 2 ≤ k := le_trans (le_max_left _ _) hk
  set s := Nat.sqrt k
  have hsN : N₀ ≤ s := by
    have : N₀ + 1 ≤ s := Nat.le_sqrt.mpr (by nlinarith)
    omega
  have hs4 : 4 ≤ s := Nat.le_sqrt.mpr (by omega)
  -- `k < (s + 1)^2 ≤ 4 * s^2`, so `log2 k ≤ 2 * log2 s + 2 ≤ 3 * log2 s` (since `s ≥ 4 ⇒ log2 s ≥ 2`).
  have hlog_s : 2 ≤ Nat.log2 s := (Nat.le_log2 (by omega)).mpr hs4
  have hlt_sq : k < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt k
    nlinarith
  have hs_lt : s < 2 ^ (Nat.log2 s + 1) := Nat.lt_log2_self
  have hs1_le : s + 1 ≤ 2 ^ (Nat.log2 s + 1) := hs_lt
  have hk_lt_pow : k < 2 ^ (2 * Nat.log2 s + 2) := by
    calc k < (s + 1) ^ 2 := hlt_sq
      _ ≤ (2 ^ (Nat.log2 s + 1)) ^ 2 := Nat.pow_le_pow_left hs1_le 2
      _ = 2 ^ (2 * Nat.log2 s + 2) := by rw [← pow_mul]; ring_nf
  have hlog_k : Nat.log2 k ≤ 2 * Nat.log2 s + 2 := by
    have hle : 2 ^ Nat.log2 k ≤ k := Nat.log2_self_le (by omega)
    have hlt : 2 ^ Nat.log2 k < 2 ^ (2 * Nat.log2 s + 2) := lt_of_le_of_lt hle hk_lt_pow
    have : Nat.log2 k < 2 * Nat.log2 s + 2 :=
      (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp hlt
    omega
  have harg : c * Nat.log2 k ≤ 3 * c * Nat.log2 s := by nlinarith
  have hEs := hN₀ s hsN
  simp only [id, one_mul] at hEs
  exact le_trans (hE_mono harg) hEs

/-- **Extensional equivalence of the published JSL condition and the earlier arXiv condition.**
    Assuming `E, G` monotone and `E(O(lg k)) ≺ k`, `G(x) ≻ E(O(x))` holds iff there exists `f`
    with `E(O(lg k)) ≺ f`, `f ≺ id`, and `6 * f(2^x) < G(x)` eventually. -/
theorem jsl_iff_arxiv_extensional {E G : ℕ → ℕ}
    (hE_mono : Monotone E) (hE_pos : ∀ x, 1 ≤ E x)
    (hE : DomLogArg id E) :
    DomLinArg G E ↔
      ∃ f : ℕ → ℕ,
        DomLogArg f E ∧ Dominates id f ∧ ∃ X, ∀ x ≥ X, 6 * f (2 ^ x) < G x := by
  constructor
  · -- (→) Construct `f k := min (G (Nat.log2 k) / 7) (k / (Nat.log2 k + 1))`.
    intro hG
    let f : ℕ → ℕ := fun k => min (G (Nat.log2 k) / 7) (k / (Nat.log2 k + 1))
    refine ⟨f, ?_, ?_, ?_⟩
    · -- `E(O(lg k)) ≺ f`
      intro c M
      obtain ⟨X₁, hX₁⟩ := hG c (7 * M + 7)
      obtain ⟨K₂, hK₂⟩ := domLogArg_id_le_sqrt hE_mono hE c
      obtain ⟨K₃, hK₃⟩ := log_pow_eventually_le 4
      let K := max (max (2 ^ X₁) K₂) (max K₃ ((M + 2) ^ 4 + 16))
      refine ⟨K, fun k hk => ?_⟩
      have hk1 : 2 ^ X₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
      have hk2 : K₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      have hk3 : K₃ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
      have hk4 : (M + 2) ^ 4 + 16 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      have hpos : 0 < k := by omega
      have hlog_X : X₁ ≤ Nat.log2 k := (Nat.le_log2 (ne_of_gt hpos)).mpr hk1
      have hpart1 : M * E (c * Nat.log2 k) ≤ G (Nat.log2 k) / 7 := by
        have hGx := hX₁ (Nat.log2 k) hlog_X
        have h7 : 7 * (M * E (c * Nat.log2 k)) ≤ G (Nat.log2 k) := by nlinarith
        exact (Nat.le_div_iff_mul_le (by decide)).mpr (by linarith)
      have hpart2 : M * E (c * Nat.log2 k) ≤ k / (Nat.log2 k + 1) := by
        have hsq := hK₂ k hk2
        have hlog4 := hK₃ k hk3
        -- Need `M * (log2 k + 1) * Nat.sqrt k ≤ k`.
        -- Square both sides: `M^2 * (log2 k + 1)^2 * k ≤ k^2`, i.e., `M^2 * (log2 k + 1)^2 ≤ k`.
        -- Since `(M + 2)^4 ≤ k` and `(log2 k + 1)^4 ≤ k`, `(M * (log2 k + 1))^4 ≤ k^2`, so `(M * (log2 k + 1))^2 ≤ k`!
        have hM4 : M ^ 4 ≤ k :=
          le_trans (Nat.pow_le_pow_left (by omega : M ≤ M + 2) 4) (by omega)
        have hprod4 : (M * (Nat.log2 k + 1)) ^ 4 ≤ k ^ 2 := by
          rw [mul_pow]
          have : k ^ 2 = k * k := by ring
          rw [this]
          exact Nat.mul_le_mul hM4 hlog4
        have hprod2 : (M * (Nat.log2 k + 1)) ^ 2 ≤ k := by
          by_contra hlt
          push Not at hlt
          have hlt2 : k ^ 2 < ((M * (Nat.log2 k + 1)) ^ 2) ^ 2 :=
            Nat.pow_lt_pow_left hlt (by decide)
          rw [← pow_mul] at hlt2
          have h22 : 2 * 2 = 4 := rfl
          rw [h22] at hlt2
          omega
        have hsqrt_le : Nat.sqrt k ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
        have hmul_le : M * Nat.sqrt k * (Nat.log2 k + 1) ≤ k := by
          by_contra hlt
          push Not at hlt
          have hsq_lt : k ^ 2 < (M * Nat.sqrt k * (Nat.log2 k + 1)) ^ 2 :=
            Nat.pow_lt_pow_left hlt (by decide)
          have hrew : (M * Nat.sqrt k * (Nat.log2 k + 1)) ^ 2 =
              (M * (Nat.log2 k + 1)) ^ 2 * Nat.sqrt k ^ 2 := by ring
          rw [hrew] at hsq_lt
          have hle2 : (M * (Nat.log2 k + 1)) ^ 2 * Nat.sqrt k ^ 2 ≤ k * k :=
            Nat.mul_le_mul hprod2 hsqrt_le
          have : k ^ 2 = k * k := by ring
          omega
        have hmul_E : M * E (c * Nat.log2 k) * (Nat.log2 k + 1) ≤ k := by
          calc M * E (c * Nat.log2 k) * (Nat.log2 k + 1)
              ≤ M * Nat.sqrt k * (Nat.log2 k + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
            _ ≤ k := hmul_le
        exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hmul_E
      exact le_min hpart1 hpart2
    · -- `f ≺ id`
      intro M
      refine ⟨2 ^ M, fun k hk => ?_⟩
      have hpos : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hk
      have hlog : M ≤ Nat.log2 k := (Nat.le_log2 (ne_of_gt hpos)).mpr hk
      have h1 : f k ≤ k / (Nat.log2 k + 1) := min_le_right _ _
      have h2 : M * (k / (Nat.log2 k + 1)) ≤ (Nat.log2 k + 1) * (k / (Nat.log2 k + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : (Nat.log2 k + 1) * (k / (Nat.log2 k + 1)) ≤ k := Nat.mul_div_le k _
      exact le_trans (Nat.mul_le_mul_left M h1) (le_trans h2 h3)
    · -- `6 * f (2^x) < G x` eventually
      obtain ⟨X₀, hX₀⟩ := hG 1 1
      refine ⟨X₀, fun x hx => ?_⟩
      have hGx_pos : 1 ≤ G x := by
        have h1 := hX₀ x hx
        have h2 := hE_pos (1 * x)
        omega
      have hlog2x : Nat.log2 (2 ^ x) = x := Nat.log2_two_pow
      have hf2x : f (2 ^ x) ≤ G x / 7 := by
        calc f (2 ^ x) ≤ G (Nat.log2 (2 ^ x)) / 7 := min_le_left _ _
          _ = G x / 7 := by rw [hlog2x]
      have h6 : 6 * (G x / 7) < G x := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 hf2x) h6
  · -- (←) From `E(O(lg k)) ≺ f` and `6 * f(2^x) < G x`, deduce `G(x) ≻ E(O(x))`.
    rintro ⟨f, hf_dom, _, X₀, hX₀⟩ c M
    obtain ⟨N₁, hN₁⟩ := hf_dom c M
    refine ⟨max X₀ N₁, fun x hx => ?_⟩
    have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : N₁ ≤ x := le_trans (le_max_right _ _) hx
    have h2x : N₁ ≤ 2 ^ x := le_trans hx1 (le_of_lt Nat.lt_two_pow_self)
    have h1 := hN₁ (2 ^ x) h2x
    rw [Nat.log2_two_pow] at h1
    have h2 := hX₀ x hx0
    omega

/-- **Critch-grouping superpolynomial blowup for polynomial `G`:**
    Under Critch's arXiv grouping `6 * f(2^x) ≤ G(x)` with polynomial `G(x) ≤ C_G * (x + 1)^p`,
    any monotone `f` is bounded polylogarithmically (`f k ≤ C_G * (Nat.log2 k + 2)^p / 6`),
    forcing any threshold `k_hat` with `f k_hat ≥ Y` to grow superpolynomially in `Y`. -/
theorem critch_grouping_poly_G_ceiling {f G : ℕ → ℕ} (hf_mono : Monotone f)
    {C_G p X₀ : ℕ}
    (hG_poly : ∀ x, G x ≤ C_G * (x + 1) ^ p)
    (h_arxiv : ∀ x ≥ X₀, 6 * f (2 ^ x) ≤ G x) :
    ∀ k ≥ 2 ^ X₀, 6 * f k ≤ C_G * (Nat.log2 k + 2) ^ p := by
  intro k hk
  have hpos : 0 < k := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hk
  have hlog : X₀ ≤ Nat.log2 k := (Nat.le_log2 (ne_of_gt hpos)).mpr hk
  have hx : X₀ ≤ Nat.log2 k + 1 := by omega
  have hk_le : k ≤ 2 ^ (Nat.log2 k + 1) := le_of_lt Nat.lt_log2_self
  have h1 : f k ≤ f (2 ^ (Nat.log2 k + 1)) := hf_mono hk_le
  have h2 := h_arxiv (Nat.log2 k + 1) hx
  have h3 := hG_poly (Nat.log2 k + 1)
  have h4 : 6 * f k ≤ 6 * f (2 ^ (Nat.log2 k + 1)) := Nat.mul_le_mul_left 6 h1
  exact le_trans h4 (le_trans h2 h3)

/-- Corollary: under Critch's grouping with polynomial `G`, any threshold function `k_hat(Y)`
    meeting `Y ≤ f (k_hat Y)` grows superpolynomially in `Y`. -/
theorem critch_grouping_superpoly_threshold {f G : ℕ → ℕ} (hf_mono : Monotone f)
    {C_G p X₀ : ℕ}
    (hG_poly : ∀ x, G x ≤ C_G * (x + 1) ^ p)
    (h_arxiv : ∀ x ≥ X₀, 6 * f (2 ^ x) ≤ G x) :
    ∀ C D : ℕ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ k ≥ 2 ^ X₀,
      Y ≤ f k → C * (Y + 1) ^ D < k := by
  intro C D
  have hsub : Subpolynomial (fun k => C_G * (Nat.log2 k + 2) ^ p) :=
    polylog_is_subpolynomial (fun _ => le_rfl)
  obtain ⟨K₁, hK₁⟩ := hsub (2 * (D + 1))
  let K₂ := max (max K₁ (2 ^ X₀)) ((C + 1) ^ 2 + 2)
  refine ⟨C_G * (Nat.log2 K₂ + 2) ^ p + 1, fun Y hY k hk hYf => ?_⟩
  have hceil : 6 * f k ≤ C_G * (Nat.log2 k + 2) ^ p :=
    critch_grouping_poly_G_ceiling hf_mono hG_poly h_arxiv k hk
  have hk_ge_K2 : K₂ ≤ k := by
    by_contra hlt
    push Not at hlt
    have hlog_le : Nat.log2 k ≤ Nat.log2 K₂ := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact (Nat.le_log2 (by omega)).mpr (le_trans (Nat.log2_self_le hk0) (le_of_lt hlt))
    have hpow_le : C_G * (Nat.log2 k + 2) ^ p ≤ C_G * (Nat.log2 K₂ + 2) ^ p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) p)
    omega
  have hk_K1 : K₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge_K2
  have hk_C : (C + 1) ^ 2 + 2 ≤ k := le_trans (le_max_right _ _) hk_ge_K2
  have hBpow : (C_G * (Nat.log2 k + 2) ^ p + 1) ^ (2 * (D + 1)) ≤ k := hK₁ k hk_K1
  have hY_le : Y + 1 ≤ C_G * (Nat.log2 k + 2) ^ p + 1 := by omega
  have hYpow : (Y + 1) ^ (2 * D) ≤ k := by
    have h1 : (Y + 1) ^ (2 * D) ≤ (C_G * (Nat.log2 k + 2) ^ p + 1) ^ (2 * D) :=
      Nat.pow_le_pow_left hY_le (2 * D)
    have h2 : (C_G * (Nat.log2 k + 2) ^ p + 1) ^ (2 * D) ≤
        (C_G * (Nat.log2 k + 2) ^ p + 1) ^ (2 * (D + 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (le_trans h1 h2) hBpow
  have hsq : (C * (Y + 1) ^ D) ^ 2 < k ^ 2 := by
    have hC2 : C ^ 2 < k := by
      have : C ^ 2 ≤ (C + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hY2 : ((Y + 1) ^ D) ^ 2 ≤ k := by
      rw [← pow_mul]
      have : D * 2 = 2 * D := by omega
      rw [this]; exact hYpow
    rw [mul_pow]
    have hk2 : k ^ 2 = k * k := by ring
    rw [hk2]
    exact Nat.mul_lt_mul_of_lt_of_le' hC2 hY2 (by positivity)
  by_contra hge
  push Not at hge
  have hge2 : k ^ 2 ≤ (C * (Y + 1) ^ D) ^ 2 := Nat.pow_le_pow_left hge 2
  omega

/-! ## Section 6: End-to-End Wiring for Additive Cooperation Thresholds -/

/-- Explicit polynomial upper bound on the PBL inner proof length `N` and threshold `K_hat`
    when `E m ≤ C_E * (m + 1)^e`, `n_ψ ≤ C_d * (ℓ + 1)^d`, `m₁ ≤ C_m * (ℓ + 1)^d`,
    and `f k ≥ k / D` (covering both diagonal `f(k) = k/2` and off-diagonal `f(k) = k/(2κ_f)`). -/
theorem additive_poly_threshold
    (S : BoundedSystem) {C_E e C_d d C_m D K₀ K_Ef : ℕ} (hD : 0 < D)
    {p : S.Form1} {f : ℕ → ℕ} {ℓ L₀ : ℕ}
    (hE_mono : Monotone S.E) (hf_mono : Monotone f)
    (hE_poly : ∀ m, S.E m ≤ C_E * (m + 1) ^ e)
    (hf_lin : ∀ k, k / D ≤ f k)
    (h_sys : ∀ k > K_Ef, 2 * (2 * S.lam k + S.E (2 * S.lam k)) ≤ f k)
    (h_refl : S.ProvTail K₀ L₀ (S.imp (S.box f p) p))
    -- Diagonal fixed-point bound `n_ψ ≤ C_d * (ℓ + 1)^d` and internal certificate witnesses:
    (h_diag_and_certs :
      ∃ (ψ : S.Form1) (n_ψ K₁ m₁ : ℕ),
        n_ψ ≤ C_d * (ℓ + 1) ^ d ∧
        m₁ ≤ C_m * (ℓ + 1) ^ d ∧
        K₁ ≤ D * (4 * (S.C_S + 2 * n_ψ + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1) + K_Ef ∧
        S.ProvTail 0 n_ψ (S.imp (S.imp (S.box (genInv S.E f) ψ) p) ψ) ∧
        S.ProvTail 0 (S.E n_ψ + S.c_qd)
          (S.box (fun k => S.C_S + 2 * n_ψ + S.c_fwd + S.lam k)
            (S.imp ψ (S.imp (S.box (genInv S.E f) ψ) p))) ∧
        S.CertLe K₁ m₁
          (fun k => (S.C_S + 2 * n_ψ + S.c_fwd + S.lam k) +
            genInv S.E f k + S.E (genInv S.E f k) + 2 * S.c_S) f ∧
        (∀ K_hat,
          (∀ k > K_hat, S.C_S + 2 * S.pblInnerLen L₀ n_ψ m₁ + S.lam k ≤ genInv S.E f k) →
          ∃ m₂, S.CertLe K_hat m₂
            (fun k => S.C_S + 2 * S.pblInnerLen L₀ n_ψ m₁ + S.lam k) (genInv S.E f))) :
    let n_max := C_d * (ℓ + 1) ^ d
    let m_max := C_m * (ℓ + 1) ^ d
    let N_max := n_max +
      ((((C_E * (n_max + 1) ^ e + S.c_qd + S.c_id) + (m_max + S.c_bm) + S.c_syll) +
        L₀ + S.c_syll) + S.c_in + S.c_syll) + S.c_mp
    let A_max := S.C_S + 2 * N_max
    let K₁_max := D * (4 * (S.C_S + 2 * n_max + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1) + K_Ef
    let K_hat_max := max (max K₀ K₁_max)
      (max K_Ef (D * (2 * (2 * A_max + C_E * (2 * A_max + 1) ^ e))))
    S.ValidTail K_hat_max p := by
  intro n_max m_max N_max A_max K₁_max K_hat_max
  obtain ⟨ψ, n_ψ, K₁, m₁, hn_le, hm_le, hK₁_le, h_bwd, h_fwd_box, h_cert2, h_cert4_of⟩ :=
    h_diag_and_certs
  let g := genInv S.E f
  let K₂ := max K₀ K₁
  have hK₀_le : K₀ ≤ K₂ := le_max_left _ _
  have hK₁_le' : K₁ ≤ K₂ := le_max_right _ _
  -- Assemble the inner proof of `∀ k > K₂, ψ(k)` of length `N := pblInnerLen L₀ n_ψ m₁`.
  have h_pre44 := S.imp_dist₂ (b := g) (c := fun k => S.E (g k)) h_fwd_box
  have h_pre44_K₂ := S.weaken_tail (Nat.zero_le K₂) h_pre44
  have h_mono2 := S.weaken_tail hK₁_le' (S.box_mono (φ := p) h_cert2)
  have h_step2 := S.imp_comp₂ h_pre44_K₂ h_mono2
  have h_refl_K₂ := S.weaken_tail hK₀_le h_refl
  have h_repair44 := S.imp_comp₂ h_step2 h_refl_K₂
  have h_in_K₂ := S.weaken_tail (Nat.zero_le K₂) (S.inner_nec g ψ)
  have h_repair46 := S.imp_absorb h_repair44 h_in_K₂
  have h_bwd_K₂ := S.weaken_tail (Nat.zero_le K₂) h_bwd
  have h_psi : S.ProvTail K₂ (S.pblInnerLen L₀ n_ψ m₁) ψ :=
    S.mp_tail h_bwd_K₂ h_repair46
  -- Bound `N ≤ N_max` and `A ≤ A_max`, hence `K_hat ≤ K_hat_max`.
  have hEn : S.E n_ψ ≤ C_E * (n_max + 1) ^ e := by
    calc S.E n_ψ ≤ C_E * (n_ψ + 1) ^ e := hE_poly n_ψ
      _ ≤ C_E * (n_max + 1) ^ e :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
  have hN_le : S.pblInnerLen L₀ n_ψ m₁ ≤ N_max := by
    unfold BoundedSystem.pblInnerLen
    dsimp [N_max]
    omega
  set A := S.C_S + 2 * S.pblInnerLen L₀ n_ψ m₁
  have hA_le : A ≤ A_max := by dsimp [A, A_max]; omega
  -- Apply `genInv_tail_bound` + `poly_budget_inv_witness` at `A_max`.
  have h_inv_Amax := poly_budget_inv_witness hD hE_poly hf_lin (A := A_max)
  have h_tail_Amax := genInv_tail_bound hE_mono hf_mono h_sys h_inv_Amax
  have hK₁_le_max : K₁ ≤ K₁_max := by
    dsimp [K₁_max]
    have h1 : 4 * (S.C_S + 2 * n_ψ + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1 ≤
        4 * (S.C_S + 2 * n_max + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1 := by omega
    have h2 : D * (4 * (S.C_S + 2 * n_ψ + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1) ≤
        D * (4 * (S.C_S + 2 * n_max + S.c_fwd + 2 * S.c_S) + 2 * S.E 0 + 1) :=
      Nat.mul_le_mul_left D h1
    omega
  have hK₂_le_hat : K₂ ≤ K_hat_max := by
    dsimp [K₂, K_hat_max]
    exact le_trans (max_le_max_left K₀ hK₁_le_max) (le_max_left _ _)
  have h_dom : ∀ k > K_hat_max, A + S.lam k ≤ g k := by
    intro k hk
    have hk' : k > max K_Ef (D * (2 * (2 * A_max + C_E * (2 * A_max + 1) ^ e))) :=
      lt_of_le_of_lt (le_max_right _ _) hk
    have hle := h_tail_Amax k hk'
    exact le_trans (by omega) hle
  obtain ⟨m₂, h_cert4⟩ := h_cert4_of K_hat_max h_dom
  obtain ⟨m_nq, h_box_psi⟩ := S.nec_quant h_psi
  have h_box_psi_hat := S.weaken_tail hK₂_le_hat h_box_psi
  have h_mono4 := S.box_mono (φ := ψ) h_cert4
  have h_box_g_psi := S.mp_tail h_mono4 h_box_psi_hat
  have h_repair46_hat := S.weaken_tail hK₂_le_hat h_repair46
  exact ⟨_, S.mp_tail h_repair46_hat h_box_g_psi⟩

end CooperationThresholds

#print axioms CooperationThresholds.BoundedSystem.pure_budget_step
#print axioms CooperationThresholds.tagged_search_lower
#print axioms CooperationThresholds.pure_polynomial_tail
#print axioms CooperationThresholds.genInv_tail_bound
#print axioms CooperationThresholds.BoundedSystem.effective_repaired_pbl
#print axioms CooperationThresholds.improved_offdiag_split
#print axioms CooperationThresholds.linear_G_suffices
#print axioms CooperationThresholds.poly_budget_inv_witness
#print axioms CooperationThresholds.power_budget_inv_witness
#print axioms CooperationThresholds.delayed_cooperator_superpoly_pure
#print axioms CooperationThresholds.len_budget_superpoly_subexp
#print axioms CooperationThresholds.exp_G_comp_log_power
#print axioms CooperationThresholds.jsl_iff_arxiv_extensional
#print axioms CooperationThresholds.critch_grouping_poly_G_ceiling
#print axioms CooperationThresholds.critch_grouping_superpoly_threshold
#print axioms CooperationThresholds.additive_poly_threshold


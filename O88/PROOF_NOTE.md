# Theorem W: the wide limit at fixed positive diversity (any step size)

Model: the exact coin-line model of MAIS-O88, as formalised in `MAIS/O88/CoinSign.lean`.  Fix L ≥ 1, ε ∈ [0,1], σ > 0, η > 0,
δ ∈ (0,1/2).  Let m → ∞.

**Notation.**
* X = training states {(p,c) : 1 ≤ c ≤ L, 0 ≤ p ≤ L, p ≠ c} (with ε = 0 only c = L carries
  weight; the statements below are unchanged if X is restricted to weighted states), z = (⌈L/2⌉, 0)
  the probe, x̂ = (1,p,c), M = max ‖x̂‖ = √(1+2L²).
* Σ(x,y) = E[ [g·x̂]₊ [g·ŷ]₊ ], g ~ N(0,I₃) (degree-one arc-cosine kernel,
  Σ(x,y) = ‖x̂‖‖ŷ‖(sin θ + (π−θ)cos θ)/(2π)).  Z ~ N(0,Σ) on X ∪ {z}.
  Σ is positive definite on any finite set of distinct inputs (ReLU ridge functions of distinct
  (1,p,c) are linearly independent).  Numerically its smallest eigenvalue on
  X ∪ {z} at L = 4 is recorded in `O88/data/gp_limit_L4.json`.
* For a sign pattern S ∈ {±1}^X let F∞(S) be the failure of the deterministic policy that moves
  right at x iff S_x = +1:
  F∞(S) = (1/(L+1)) Σ_{failing starts (p,c)} ((1−ε)[c=L] + ε/L).
  Write a(S), b(S) for the number of failing starts with coin L and with any coin; then
  F∞(S) = ((1−ε)a(S) + ε b(S)/L)/(L+1).
* P_U∞(ε,δ) = P(F∞(sgn Z_X) < δ),  P_V∞(ε,δ) = P(F∞(sgn Z_X) < δ, Z_z > 0).

**Theorem W.** Assume δ ∉ {F∞(S)} (a finite set; for fixed δ this excludes finitely many ε).
Then, as m → ∞,

1. P(τ_δ = 0) → P_U∞(ε,δ) and P(τ_δ = 0, f₀(z) > 0) → P_V∞(ε,δ);
2. for every sequence T_m with log T_m = o(√m), P(0 < τ_δ ≤ T_m) → 0.

Consequently, for any training budget T_m = e^{o(√m)}, the budget-truncated curves converge:
U^{(T_m)} → P_U∞ and V^{(T_m)} → P_V∞, and for the untruncated O88 quantities

  P_V∞ ≤ liminf V ≤ limsup V ≤ P_V∞ + 1 − P_U∞,  liminf U ≥ P_U∞.

The limits do not depend on σ or η.  As functions of ε they are piecewise constant with finitely
many jumps, located where (1−ε)a + εb/L = (L+1)δ for some attainable pair (a,b).

**Proof.**
*Lemma A (near-deterministic policies).* If min_{x∈X}|f(x)| ≥ μ then
|F(f) − F∞(sgn f)| ≤ H e^{−μ} (H = 2L).  Couple the walk from each start with the deterministic
walk; they differ only if some move disagrees with the sign, which at each move has probability
≤ 1/(1+e^{μ}) < e^{−μ}; a union bound over the H moves bounds the difference of each start's
failure indicator; average over starts with weights summing to one.

*Lemma B (gradient size).* With g_x = ∂ret/∂f(x), |g_x| ≤ H e^{−|f(x)|}: in the occupation
formula g_x = Σ_t μ_t(x) π(1−π)(V⁺−V⁻)·wt(c)/(L+1) every factor except π(1−π) ≤ e^{−|f|} is at
most one, and there are H times t.  For the parameter vector θ ∈ R^{4m},
‖∇_θ f(x)‖ ≤ M‖θ‖ (since ∂f/∂a_j = [w_j·x̂]₊ ≤ ‖w_j‖M, ∂f/∂w_j = a_j 1[·] x̂), so the exact step
satisfies ‖Δθ‖ ≤ ηC e^{−μ}‖θ‖ with C = |X| H M and μ = min_X |f|.  For two parameter vectors,
|f_θ'(x) − f_θ(x)| ≤ M(‖θ‖+‖θ'‖)‖θ'−θ‖ (expand a[w·x̂]₊ − a'[w'·x̂]₊ and use Cauchy–Schwarz over units).

*Part 1.* The summands a_j[w_j·x̂]₊ are i.i.d., centered (a_j is symmetric and independent of
w_j) with covariance σ⁴Σ, so f₀/√m ⇒ σ²Z jointly on X ∪ {z} (multivariate CLT).  Fix s > 0 and
let E_s = {min_X |f₀| ≥ 2s√m}.  By the CLT, P(E_s^c) → P(min_X |Z| < 2s/σ²) ≤ C_Σ s.  On E_s,
Lemma A gives |F₀ − F∞(sgn f₀)| ≤ H e^{−2s√m} < γ := min_S |F∞(S) − δ| for large m, hence
{τ_δ = 0} = {F∞(sgn f₀) < δ} there.  The events {F∞(sgn f₀/√m) < δ, ±f₀(z) > 0} are unions of
orthants, whose boundaries are Z-null by nondegeneracy, so their probabilities converge
(portmanteau).  Let s → 0.

*Part 2.* Work on E_s ∩ {‖θ₀‖² ≤ 8mσ²} (the second event has probability → 1 by the LLN).
Suppose min_X|f_t| ≥ s√m for all t < k ≤ T_m.  Then ‖θ_k‖ ≤ ‖θ₀‖(1+ηCe^{−s√m})^k ≤ 2‖θ₀‖ as soon as
T_m ηC e^{−s√m} ≤ log 2, and the total logit drift is at most
Σ_{t<k} 3M‖2θ₀‖ ηC e^{−s√m} ‖2θ₀‖ ≤ 96 M ηC mσ² T_m e^{−s√m},
which is ≤ s√m for large m because log T_m = o(√m).  So min_X |f_k| ≥ s√m and sgn f_k = sgn f₀;
by induction this holds for every k ≤ T_m.  By Lemma A, F_k ∈ (F∞(sgn f₀) − γ, F∞(sgn f₀) + γ),
so the run hits at some k ≤ T_m iff it hits at k = 0.  Thus P(0 < τ_δ ≤ T_m) ≤ P(E_s^c) + o(1)
≤ C_Σ s + o(1).  Let s → 0.  ∎

**Remarks.**
* The theorem holds for every η > 0 and σ > 0.  For fixed δ, the whole e^{o(√m)}-budget curve is an
  explicit Gaussian functional.
* **Shrinking tolerance.** If δ = δ_m → 0 with log(1/δ_m) = o(√m), the same proof (replace γ by the
  requirement H e^{−s√m} < δ_m) gives P(τ_δ = 0, ±f₀(z) > 0) → P(Z correct on all weighted states,
  ±Z_z > 0).  For every ε ∈ (0,1] this limit is the same number V*, while at ε = 0 only the L coin-L
  states must be correct, giving a strictly larger V*₀.  So in this regime the e^{o(√m)}-budget
  misgeneralization curve is a single step at ε = 0⁺.
* **What the theorem does not settle.** If U → 1, a mass
  1 − P_U∞ of runs first hits only after e^{Ω(√m)} steps.  Their probe sign is not determined here.
  At fixed η the escape from a saturated wrong state ends with a step whose logit increment is
  ηmσ²K̄(x,·)g_x.  The pre-crossing logit is spread over a window of length ~log m, so with
  probability bounded below this increment is m^{1−o(1)} ≫ √m and swamps the initial probe.
  The post-escape probe law therefore depends on the step-size phase and has no Gaussian limit of
  the above type.

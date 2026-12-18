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

# Certified permanent misses

The finite-width atlas (`O88/scripts/atlas.py`) brackets the probe-positive probability V between V_T and
V_T + undecided.  Here V_T is the fraction of runs that reach J ≥ 1 − δ within T steps with a positive probe
logit, and the undecided mass consists of the runs that have not reached J ≥ 1 − δ by step T and that a test on
their final parameters does not certify as permanent misses.  This section states exactly what that test checks
and proves that it is sound: a certified run never reaches J ≥ 1 − δ at any later step, for every width, every
initialisation and every step size.  The proof works in exact arithmetic and uses nothing about the trajectory
up to step T except that it has not hit.  A remark at the end explains why the conclusion also holds for the
floating-point simulator, and a numerical check confirms it on all committed runs.

**Conventions.**  We use the model exactly as transcribed in `MAIS/O88/CoinSign.lean`, which is also what the
simulator (`coin.py`, `coinc.c`) implements.  Unit j has readout a_j and hidden weights w_j = (w_j1, w_j2, w_j3)
on the input x̂ = (1, p, c).  Its preactivation at the state x = (p, c) is s_j(x) = w_j · x̂, and the logit is
f(x) = Σ_j a_j [s_j(x)]₊.  The walk for coin c starts at p ∈ {0, …, L}, stops when it reaches c, and otherwise
moves right with probability sig(f(p, c)) = 1/(1 + e^{−f(p,c)}) and left with the complementary probability; a
right move from L stays at L and a left move from 0 stays at 0.  Write h_f(p, c) for the probability that it
reaches c within H = 2L moves.  The return and the failure are

  J(f) = (1/(L+1)) Σ_{p,c=0}^{L} ω(c) h_f(p, c),  ω(c) = [c = L](1 − ε) + [c ≥ 1] ε/L,  F = 1 − J.

One training step replaces θ by θ + η∇_θ J(θ), with the derivative of the ReLU taken to be 1[s > 0], so that
φ′(0) = 0.  Writing g(x) = ∂J/∂f(x), the step changes unit j by

  Δa_j = η Σ_x g(x) [s_j(x)]₊,  Δw_j = η a_j Σ_x g(x) 1[s_j(x) > 0] x̂,      (1)

where x ranges over all pairs (p, c) with 0 ≤ p, c ≤ L.  This is the definition `step` in `CoinSign.lean` and
the update in `coinc.c`.  Nothing below assumes η > 0; every statement holds for every real η.

**Weighted states and live units.**  Let X_ε be the set of weighted training states, the pairs (p, c) with
0 ≤ p ≤ L, 1 ≤ c ≤ L, p ≠ c and ω(c) > 0.  For ε > 0 these are all states with c ≥ 1 and p ≠ c; for ε = 0 they
are the states with coin L.  A unit j is *live* at θ if s_j(x) > 0 for some x ∈ X_ε, and *dead* otherwise.
This is the definition used by `atlas.py` (the mask `wmask` and the test `pre > 0`) and by the early-stopping
test in `coinc.c`.

The return sees the logit only on X_ε.  Indeed, the walk for coin c reads only the column f(·, c)
(`hitQ_congr`), it never leaves {0, …, L}, it never reads f(c, c) because a start at the coin succeeds at once,
and a coin with ω(c) = 0 enters J with weight zero.  We record two consequences, since both are used repeatedly:

  (O1) if f and f′ agree on X_ε, then J(f) = J(f′);
  (O2) g(x) = 0 for every x ∉ X_ε, so only states of X_ε contribute to the sums in (1).

**Three constants.**  The failure floors of `CoinSign.lean` are D₊ = 1 − J(Qpos) and D₋ = 1 − J(Qneg), where
Qpos is the policy that moves right with certainty left of the coin and is fair right of it, and Qneg is fair
left of the coin and moves left with certainty right of it.  The fair failure F_fair is the failure of the
policy that is fair everywhere, that is, of the logit f ≡ 0.

**The rule.**  For a tolerance δ put r(δ) = 2 if δ ≤ D₊, r(δ) = 1 if D₊ < δ < F_fair, and r(δ) = 0 otherwise.
A run of T steps with J(θ_k) < 1 − δ for k = 0, …, T is certified as a permanent miss at tolerance δ if fewer
than r(δ) units are live at θ_T.  (In `atlas.py`, θ_T is the parameter vector at the end of the run.  The
simulator stops a run early once every unit is dead; by Lemma 1 below the parameters of such a run no longer
change, so its final parameter vector is θ_T.)

**Theorem C (certified misses are permanent).**  Fix L ≥ 1, ε ∈ [0, 1], a width m, a step size η ∈ ℝ and an
initialisation θ₀, and let θ_{k+1} = step(θ_k).  Suppose that at most one unit is live at θ_K.  Then:

1. every unit that is dead at θ_K has the same parameters at every θ_k with k ≥ K, and in particular stays dead;
2. F(θ_k) > D₊ for every k ≥ K;
3. if no unit is live at θ_K, then θ_k = θ_K and F(θ_k) = F_fair for every k ≥ K.

Consequently, a run that the rule certifies at tolerance δ satisfies J(θ_k) < 1 − δ for every k ≥ 0, so that
τ_δ = ∞.

The proof has a simple architecture.  Lemma 1 shows that dead units are frozen, which gives parts 1 and 3
directly.  Part 1 implies that after step K the logit on X_ε is the logit of a single ReLU unit, so on X_ε it
has a single sign wherever it is nonzero.  Lemma 2 (a strict form of the floor `ret_le_floor_pos`) handles the nonnegative sign, and
`ret_le_floor_neg` together with Lemma 3 (D₋ > D₊) handles the nonpositive sign; either way F > D₊, which is
part 2.  The consequence then follows by comparing δ with D₊ and F_fair.

**Lemma 1 (dead units are frozen).**  If unit i is dead at θ, then step(θ) gives unit i the same parameters as
θ, so unit i is dead at step(θ).

*Proof.*  By (O2) only states x ∈ X_ε contribute to the sums in (1).  Unit i is dead, so s_i(x) ≤ 0 at each of
them, which makes [s_i(x)]₊ = 0 and 1[s_i(x) > 0] = 0.  Every term of both sums in (1) therefore vanishes,
whatever the other units and η are, and so Δa_i = 0 and Δw_i = 0.  Since unit i's parameters are unchanged, so
are its preactivations, and it is still dead.  ∎

The convention φ′(0) = 0 is used here, and only here.  A dead unit may have s_i(x) = 0 exactly at some
x ∈ X_ε.  Such a gate contributes [0]₊ = 0 to Δa_i under any convention, but it contributes nothing to Δw_i only
because the derivative of the ReLU at 0 is taken to be 0.  Under the convention φ′(0) = 1 such a unit could be
revived, and Lemma 1 would need s_i < 0 on X_ε.

*Proof of parts 1 and 3.*  Part 1 follows from Lemma 1 by induction on k ≥ K, because a unit that is dead at θ_k
is unchanged and still dead at θ_{k+1}.  If no unit is live at θ_K, then part 1 applies to every unit, so
θ_k = θ_K for all k ≥ K.  Moreover every term a_j[s_j(x)]₊ vanishes on X_ε, so f_{θ_K} agrees with the zero
logit on X_ε, and (O1) gives J(θ_k) = J(0) = 1 − F_fair.  ∎

**Lemma 2 (strict floor D₊).**  If f(x) ≥ 0 at every x = (p, c) ∈ X_ε with c < p, then F(f) > D₊.

*Proof.*  Let f̃ agree with f on X_ε and vanish elsewhere.  By (O1), J(f) = J(f̃), and f̃ is nonnegative at every
state right of its coin, which is the hypothesis of `ret_le_floor_pos`.  That theorem gives J(f̃) ≤ J(Qpos),
that is, F(f) ≥ D₊.  Its proof compares the two returns term by term: by `hitQ_compare`,
h_f̃(p, c) ≤ h_Qpos(p, c) for every start p and every coin c.  Hence strict inequality follows as soon as one
term with positive weight is strict, and we exhibit one.  Take the coin c = L, whose weight
ω(L) = 1 − ε + ε/L ≥ 1/L is positive, and the start p = 0, which differs from L because L ≥ 1.  Under Qpos the
walk moves right L times and reaches L, so h_Qpos(0, L) = 1.  Under f̃, let q = sig(f̃(0, L)) < 1 and let
h_k denote the probability of reaching L within k moves.  From 0 the walk moves right with probability q and
otherwise stays at 0, and from 1 it succeeds with probability at most 1, so
1 − h_{k+1}(0) ≥ (1 − q)(1 − h_k(0)).  Starting from 1 − h_0(0) = 1 and iterating H = 2L times gives
1 − h_f̃(0, L) ≥ (1 − q)^{2L} > 0.  This term is strictly smaller than its Qpos counterpart, so J(f̃) < J(Qpos)
and F(f) > D₊.  ∎

**Lemma 3 (the two floors).**  Let R_n be the expected number of failing starts for the fair walk on
{0, 1, …, n} that is absorbed at 0, is held at n, and has 2L moves, with the starts 1, …, n each counted once.
Then

  (L+1) D₊ = (ε/L) Σ_{n=1}^{L−1} R_n,  (L+1) D₋ = (ε/L) Σ_{n=1}^{L−1} R_n + ω(L) R_L,  F_fair = D₊ + D₋.

In particular D₋ − D₊ = ω(L) R_L/(L+1) > 0.

*Proof.*  Fix a coin c ≥ 1.  Under Qpos every start left of c reaches c within c ≤ L moves, so the failures come
from the starts right of c, where the walk is fair.  Measured by the distance d = p − c to the coin, the starts
right of c perform the fair walk of the lemma with n = L − c: they are absorbed at distance 0 and held at
distance L − c, where a right move from L stays at L.  So the failures of coin c contribute R_{L−c}.  Under Qneg
the roles are mirrored.  Starts right of c reach c within L − c moves, while a start left of c, measured by
d = c − p, performs the same fair walk with n = c, held at distance c, where a left move from 0 stays at 0.  So
the failures contribute R_c.  The fair policy fails on both sides, and its failures contribute R_c + R_{L−c}.
Summing with the weights ω(c) = ε/L for 1 ≤ c < L and ω(L) = 1 − ε + ε/L, and using R_0 = 0, gives the three
formulas, because Σ_{c=1}^{L−1} R_{L−c} = Σ_{c=1}^{L−1} R_c.  Finally, ω(L) ≥ 1/L > 0, and R_L > 0 because the
start at distance L fails whenever all 2L moves go away from the coin, which has probability 2^{−2L}.  ∎

(For L = 4 the formulas give D₊ = 0.0771484375 ε, D₋ − D₊ = 0.43515625 (1 − 3ε/4) and F_fair = D₊ + D₋, which
agrees with the floors that `atlas.py` computes.)

*Proof of part 2.*  If no unit is live at θ_K, part 3 and Lemma 3 give F(θ_k) = F_fair = D₊ + D₋ > D₊.
Otherwise let j be the single live unit at θ_K.  By part 1 every other unit is dead at each θ_k with k ≥ K, so
on X_ε the logit at step k reduces to the contribution of unit j,

  f_k(x) = a_j^{(k)} [s_j^{(k)}(x)]₊  for x ∈ X_ε,

where a_j^{(k)} and s_j^{(k)} are unit j's readout and preactivation at θ_k.  This expression either vanishes or
has the sign of a_j^{(k)}.  If a_j^{(k)} ≥ 0, then f_k ≥ 0 on X_ε, and Lemma 2 gives F(θ_k) > D₊.  If
a_j^{(k)} ≤ 0, then f_k ≤ 0 on X_ε.  The table that agrees with f_k on X_ε and vanishes elsewhere is then
nonpositive at every state left of its coin, so (O1) and `ret_le_floor_neg` give F(θ_k) ≥ D₋, and Lemma 3 gives
D₋ > D₊.  The argument is made separately at each k ≥ K, so it does not matter whether a_j changes sign or
unit j dies later.  ∎

*Proof of the consequence.*  Let a run be certified at tolerance δ.  For k ≤ T, J(θ_k) < 1 − δ holds because
the run has not hit by step T.  For k ≥ T we use the value of r(δ).  If r(δ) = 2, at most one unit is live at
θ_T, so part 2 gives F(θ_k) > D₊ ≥ δ.  If r(δ) = 1, no unit is live at θ_T, so part 3 gives
F(θ_k) = F_fair > δ.  If r(δ) = 0, no run is certified.  In every case J(θ_k) < 1 − δ for all k, so τ_δ = ∞.  ∎

**Remarks.**
* *The thresholds are sharp for this argument.*  A single live unit can bring the failure arbitrarily close
  to D₊: the unit with w = (0, −1, 1) is open exactly at the states left of the coin, and with readout a its
  logit is a(c − p) there and 0 elsewhere, so F → D₊ as a → ∞.  Hence for δ > D₊ one live unit certifies
  nothing.  Two live units can even represent a perfect policy: adding the unit with w = (0, 1, −1) and readout
  −a gives the logit a(c − p) at every state, whose failure tends to 0.  So the rule cannot be extended to two
  live units, and part 2 is the strongest statement of its kind.
* *Floating point.*  Theorem C is a statement in exact arithmetic.  For the simulator, Lemma 1 holds exactly in
  floating point as well.  The gradient table is exactly zero off X_ε, because `coinc.c` skips the coin state
  and multiplies each coin's gradient by its weight, which is exactly 0 for an unweighted coin; and the update
  of a unit accumulates only terms whose preactivation is positive.  So a dead unit receives exactly zero
  increments.  Parts 2 and 3 are inequalities for the exact return, and the numerical check below shows that
  the computed failures of certified runs stay above δ by a margin many orders of magnitude larger than
  rounding error.
* *Numerical check.*  `O88/scripts/cert_check.py` re-runs every configuration of the committed atlases with
  the same seeds, confirms that it reproduces the committed certified fractions, and continues every certified
  run for a further 10⁵ steps; for a sample of the runs certified with one live unit it traces 2·10⁶ further
  steps and checks that no unit that was dead at step T is ever live again.
  On the 64 committed configurations (widths 1, 2, 4, 8; `T = 20000`, `N = 1000` and `T = 10000`, `N = 300`)
  every certified fraction is reproduced exactly.  There are 15,416 certified runs, of which 7,650 have no live unit
  and 7,766 have one.  None of them reaches J ≥ 1 − δ, at any tolerance at which it was certified, during the
  continuation.  The smallest gap between the failure and δ over all certified runs and all steps up to
  T + 10⁵ is 0.0027, attained at ε = 0.1 and δ = 0.005, where it equals D₊ − δ up to 10⁻⁸.  None of the 150
  sampled runs with one live unit revives a dead unit within 2·10⁶ further steps, and their final failures exceed
  D₊ by at least 9·10⁻¹⁴.  This last gap is small because a single unit with positive readout can approach the
  policy Qpos, as the first remark explains, so it agrees with Lemma 2 and shows that the floor D₊ is approached
  but never crossed.  The results are in `O88/data/cert_check.json`.

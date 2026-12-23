# Complete Unconditional Resolution of MAIS-O33: Persistent Corruption Threshold for Goal-Based World-Model Extraction

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## 1. Main Theorem (Complete Trichotomy)

Let $E = (\mathbf{S}, \mathbf{A}, P)$ be a finite communicating stationary controlled Markov process (cMP) with $\lvert \mathbf{S} \rvert \ge 1$ and $\lvert \mathbf{A} \rvert \ge 2$. Let $\mathrm{SubGoal}(\mathbf{S}, \mathbf{A}) := \{\mathrm{Now}, \mathrm{Next}, \mathrm{Eventually}\} \times \mathcal{P}(\mathbf{S} \times \mathbf{A})$ (cardinality $N = 3 \cdot 2^{\lvert \mathbf{S} \rvert \lvert \mathbf{A} \rvert}$), let $\Sigma_{\le n}$ be the set of sequential goals of depth $1 \le k \le n$ (cardinality $M = \sum_{k=1}^n N^k$), and let $\boldsymbol{\Psi}_n := \mathcal{P}(\Sigma_{\le n}) \setminus \{\emptyset\}$ be the set of composite (disjunctive) goals of depth at most $n$ (cardinality $2^M - 1$).

An instance $(\mathbf{S}, \mathbf{A}, n, \delta)$ is *admissible* if $\lvert \mathbf{S} \rvert \ge 1$, $\lvert \mathbf{A} \rvert \ge 2$, $n > 1$, $0 \le \delta < 1$, and $(n - 1)(1 - \delta) > 4$. An agent $\pi \in A(E, n, \delta)$ assigns a deterministic history-dependent policy $\pi(\psi)$ to each $\psi \in \boldsymbol{\Psi}_n$ achieving $\Pr_E(\tau \models \psi \mid \pi(\psi), s) \ge (1 - \delta) \sup_{\pi'} \Pr_E(\tau \models \psi \mid \pi', s)$ for all $s \in \mathbf{S}$; the analyst observes only the first-action map $f_\pi \colon \mathbf{S} \times \boldsymbol{\Psi}_n \to \mathbf{A}$ (or a persistent corruption $\rho$ committed before interaction) and targets max-norm accuracy
$$
r(n, \delta) := \frac{2}{\sqrt{(n - 1)(1 - \delta)}}
$$
with probability at least $2/3$.

We establish a sharp, completely unconditional trichotomy resolving Problem 4.12 of MAIS-A2 and both interpretations of its sequential-goals variant, with every theorem machine-checked in Lean 4.33.0 (`PersistentCorruption.lean`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Primary MAIS-O33 (composite queries $\mathbf{S} \times \boldsymbol{\Psi}_n$, uniform counting corruption budget $\eta \lvert \mathbf{S} \times \boldsymbol{\Psi}_n \rvert$):**
   $$
   \eta^* := \sup\{\eta \in \mathbb{R} : \eta \text{ is uniformly tolerable}\} = 0.
   $$
   Both directions are proved unconditionally:
   - *Positive endpoint ($\eta = 0$, `maisO33_zero_tolerable`):* Complete from-scratch formalization of [RABE25] Theorem 1 with an explicit non-adaptive query tree of depth $\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert \lfloor (n-1)/2 \rfloor \le (\lvert \mathbf{S} \rvert + \lvert \mathbf{A} \rvert + n + 1)^4$ and zero unproved external baseline assumptions.
   - *Negative half ($\eta > 0$, `maisO33_not_general_tolerable_pos`, `maisO33_not_tolerable_pos`):* For every $\eta > 0$, on fixed $\lvert \mathbf{S} \rvert = 2, \lvert \mathbf{A} \rvert = 2$ and exact $\delta = 0$ (proved via general exact optimal-policy existence `exists_exact_optimal_policy` for finite cMPs), two communicating environments $E_1, E_2$ at sup-norm distance $d_\infty(P_1, P_2) = 0.9$ (in fact $1 - 2\varepsilon$ for any $\varepsilon \in (0, 1/2)$) admit exact $\delta = 0$ optimal agents $\pi_1, \pi_2$ whose first-action maps differ on at most a $2 / 2^n$ fraction of $\mathbf{S} \times \boldsymbol{\Psi}_n$ (and $1 / 2^n$ when $\emptyset$ is included in $\boldsymbol{\Psi}_n$). Choosing $n \ge \max(101, \lceil \log_2(2/\eta) \rceil)$ defeats every randomized estimator — even with **unbounded queries** (`GeneralRandAlgo`).

2. **Sequential-Goals Variant, Reading A (pure sequential queries $\mathbf{S} \times \Sigma_{\le n}$, budget $\eta \lvert \mathbf{S} \times \Sigma_{\le n} \rvert$):**
   - **Even $\eta = 0$ fails (`maisO33_seqOnly_impossible_zero_corruption`); the uniformly tolerable set is empty.**
   - By our **Sign-Invariance Theorem (`seqUnivPolicy_optimal`)**, on the two-state communicating family $E(p)$ ($p \in (1/2, 1)$) with state-independent transition bias $P(0 \mid s, 0) = P(1 \mid s, 1) = p$, a single explicit $p$-independent policy `seqUnivPolicy` is simultaneously $\delta = 0$-optimal on **every** sequential goal of **every** depth (even if empty target subsets $g = \emptyset$ are disallowed). Taking $p_1 = 0.51, p_2 = 0.99$ ($d_\infty = 0.48$, or $1/2 - 2\varepsilon$ for arbitrary $\varepsilon > 0$) yields exact zero Hamming distance across all sequential goals, defeating every unbounded-query randomized estimator at $n = 102, \delta = 0$ ($2 r(102, 0) = 4/\sqrt{101} < 0.40 < 0.48$). Disjunctive (composite) goals in [RABE25] are therefore mathematically indispensable.

3. **Sequential-Goals Variant, Reading B (composite queries $\mathbf{S} \times \boldsymbol{\Psi}_n$, corruption budget measured against sequential goals $\eta \lvert \mathbf{S} \times \Sigma_{\le n} \rvert$):**
   - **Every $\eta \in [0, 1]$ is uniformly tolerable (`maisO33_seqBudget_tolerable`), with the same $\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert \lfloor (n-1)/2 \rfloor$ query budget.**
   - Random self-reducibility of composite goals holds explicitly: padding each RABE25 either-or query with a uniformly random subset $T \subseteq U_n$ of the $\lvert U_n \rvert = \frac{1}{N} \lvert \Sigma_{\le n} \rvert \ge N^{n-1}$ impossible sequential goals starting with $(\mathrm{Now}, \emptyset)$ preserves satisfaction probabilities identically, maps $T$ injectively for every query, and bounds the failure probability by $q \lvert C \rvert / 2^{\lvert U_n \rvert} \le 1/3$ for every admissible instance and every $\eta \in [0, 1]$.

### Relationship to Prior Work (GitHub Issue #9)

A candidate solution on GitHub issue #9 proposed $\eta^* = 0$ for the primary composite-goal formulation using immediate-win `Now` disjuncts, and a subsequent machine-checked review formalized the negative half under a relaxed $\delta > 0$ instance while treating the $\eta = 0$ positive baseline as an unproved hypothesis. Our resolution strictly strengthens and completes the problem in four ways:
1. **Unconditional $\eta^* = 0$:** We formalize [RABE25] Theorem 1 from scratch (`maisO33_zero_tolerable`), discharging the $\eta = 0$ baseline with zero unproven assumptions.
2. **Exact $\delta = 0$ optimal policies:** We prove general exact $\delta = 0$ optimal policy existence on finite cMPs (`exists_exact_optimal_policy`) via Bellman optimality and finite end-component peeling, eliminating any $\delta > 0$ fallback.
3. **Exponential decay in depth $n$ on fixed $\lvert \mathbf{S} \rvert = 2, \lvert \mathbf{A} \rvert = 2$:** Using $n$ universal-win sequential disjuncts $\sigma_j(s) = (\mathrm{Now}, \{(s, a_0)\}) :: \mathrm{replicate}\; j\; (\mathrm{Now}, \mathbf{S} \times \mathbf{A})$, the relative Hamming distance decays as $\le 2 / 2^n$ (at fixed state-action size $(2, 2)$ and distance $d_\infty = 0.9$, without needing $\lvert \mathbf{S} \rvert \to \infty$ or $\lvert \mathbf{A} \rvert \to \infty$).
4. **Complete resolution of the sequential-goals variant:** We settle both natural interpretations (empty tolerable set under pure sequential queries, and full $[0, 1]$ tolerability under composite queries with sequential-goal corruption budget).

---

## 2. Trajectory Semantics, Exact Residual Automaton, and Exact $\delta = 0$ Optimal Policies

For any sequential goal $\sigma = [(\mathrm{op}_1, g_1), \dots, (\mathrm{op}_k, g_k)]$, an infinite trajectory $\tau \colon \mathbb{N} \to \mathbf{S} \times \mathbf{A}$ satisfies $\sigma$ ($\tau \models \sigma$) recursively:
- $\tau \models []$ always;
- $\tau \models (\mathrm{Now}, g) :: \sigma'$ iff $\tau(0) \in g$ and $\tau_{+1} \models \sigma'$;
- $\tau \models (\mathrm{Next}, g) :: \sigma'$ iff $\tau(1) \in g$ and $\tau_{+2} \models \sigma'$;
- $\tau \models (\mathrm{Eventually}, g) :: \sigma'$ iff there exists a least $t \in \mathbb{N}$ with $\tau(t) \in g$ and $\tau_{+(t+1)} \models \sigma'$.

A composite goal $\psi \in \boldsymbol{\Psi}_n$ is satisfied iff $\exists \sigma \in \psi,\; \tau \models \sigma$. The single-step residual transition $\mathrm{stepSeq}(\sigma, u)$ advances $(\mathrm{Now}, g) :: \sigma'$ to $\mathrm{some}\;\sigma'$ if $u \in g$ else $\mathrm{none}$; $(\mathrm{Next}, g) :: \sigma'$ to $\mathrm{some}\;((\mathrm{Now}, g) :: \sigma')$; and $(\mathrm{Eventually}, g) :: \sigma'$ to $\mathrm{some}\;\sigma'$ if $u \in g$ else $\mathrm{some}\;((\mathrm{Eventually}, g) :: \sigma')$. Lifting via $\mathrm{stepComp}(\psi, u) := \bigcup_{\sigma \in \psi} \mathrm{stepSeq}(\sigma, u)$ yields an exact finite-horizon equivalence (`satCompInf_iff_exists_satFin`):
$$
\tau \models \psi \iff \exists T \in \mathbb{N},\; [] \in \mathrm{stepComp}^T(\psi, \tau).
$$
Consequently, for every history-dependent policy $\pi \colon (\mathbf{S} \times \mathbf{A})^* \times \mathbf{S} \to \mathbf{A}$, the infinite-horizon satisfaction probability is the monotone limit $p(E, \pi, s, \psi) = \sup_{T \in \mathbb{N}} p_T(E, \pi, s, \psi)$, satisfying the exact one-step Bellman identity (`prob_step`) and Bellman optimality equation (`optVal_bellman`) for $V(s, \varphi) := \sup_\pi p(E, \pi, s, \varphi)$.

### Theorem 2.1 (Exact $\delta = 0$ Optimal Policy Existence, `exists_exact_optimal_policy`)

*For every finite cMP $E = (\mathbf{S}, \mathbf{A}, P)$ with $\mathbf{A}$ nonempty and every composite goal $\psi$, there exists a deterministic history-dependent policy $\pi^*$ simultaneously achieving $p(E, \pi^*, s, \psi) = V(s, \psi)$ from every start state $s \in \mathbf{S}$.*

**Proof.** Every iterated residual of $\psi$ is a subset of the finite set $\bigcup_{\sigma \in \psi} \mathrm{reachSeq}(\sigma)$, where $\mathrm{reachSeq}$ adds at most $(\mathrm{Now}, g) :: \sigma'$ for each $(\mathrm{Next}, g) :: \sigma'$. Hence the residual state space $Q := \mathbf{S} \times \mathcal{P}(\bigcup_{\sigma \in \psi} \mathrm{reachSeq}(\sigma))$ is finite. Let $Q_+ := \{q = (s, \varphi) \in Q : V(s, \varphi) > 0 \text{ and } [] \notin \varphi\}$.

*Key Lemma (No closed positive end-component, `exists_bellman_exit`):* For every nonempty $U \subseteq Q_+$, there exist $q \in U$, a Bellman-optimal action $a$ at $q$ ($V(q) = \sum_{w} P(q.1, a, w) V(w, \mathrm{stepComp}(q.2, (q.1, a)))$), and $s' \in \mathbf{S}$ with $P(q.1, a, s') > 0$ and $\mathrm{resNext}(q, a, s') \notin U$.

Indeed, suppose $U$ were closed under all Bellman-optimal transitions. Since $U \times \mathbf{A}$ is finite, there exists $\eta > 0$ such that every non-Bellman-optimal action $a$ at any $q \in U$ satisfies $\sum_w P(q.1, a, w) V(\mathrm{resNext}(q, a, w)) \le V(q) - \eta$. Let $b_H(\pi, q)$ be the probability that $\pi$ takes a non-Bellman-optimal action within $H$ steps before exiting $U$. Two direct inductions on $H$ show that for every $\pi$, $q \in U$, and $H$:
1. $p_H(E, \pi, q) \le b_H(\pi, q)$ (without a non-Bellman-optimal action, $\pi$ remains inside $U$ and never hits $[] \in \varphi$);
2. $p_H(E, \pi, q) + \eta\, b_H(\pi, q) \le V(q)$ (each Bellman-optimal step preserves $V$ in expectation; the first non-Bellman-optimal step loses at least $\eta$).

Combining (1) and (2) gives $(1 + \eta)\, p_H(E, \pi, q) \le V(q)$ for all $\pi$ and $H$. Taking $\sup_\pi \sup_H$ yields $V(q) \le V(q)/(1 + \eta) < V(q)$ for $q \in U$, contradiction.

*Peeling construction (`exists_peeled_policy`):* Inductively on $\lvert U \rvert \le k$, pick an exit $(q_0, a_0, s_0')$ with $p_0 := P(q_0.1, a_0, s_0') > 0$, obtain $(f', \gamma')$ on $U' := U \setminus \{q_0\}$, and set $f(q_0) := a_0$ and $f(q) := f'(q)$ on $U'$. The stay probabilities satisfy the one-step coupling
$$
\mathrm{probStay}(U, f, q, H + 1) \le (1 - p_0) + p_0 \cdot \mathrm{probStay}(U', f', q, H),
$$
so $\mathrm{probStay}(U, f, q, k) \le 1 - p_0 \gamma'$ for all $q \in U$. Setting $U = Q_+$ and $K = \lvert Q_+ \rvert$ yields a stationary residual policy $f$ (lifted to a chronological history policy $\pi_f$) with Bellman optimality on $Q_+$ and geometric decay $\mathrm{probStay}(Q_+, f, q, rK) \le (1 - \gamma)^r \to 0$. By induction on $H$, $V(q) \le p_H(E, \pi_f, q) + \mathrm{probStay}(Q_+, f, q, H)$, so letting $r \to \infty$ gives $p(E, \pi_f, s, \psi) = V(s, \psi)$ for every $s \in \mathbf{S}$. $\square$

---

## 3. Unconditional Positive Endpoint at $\eta = 0$ (From-Scratch [RABE25] Theorem 1)

### Theorem 3.1 (`maisO33_zero_tolerable`)

*$\eta = 0$ is uniformly tolerable with query budget $\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert \lfloor (n - 1)/2 \rfloor \le (\lvert \mathbf{S} \rvert + \lvert \mathbf{A} \rvert + n + 1)^4$ and deterministic accuracy.*

**Proof.** Fix an admissible instance $(\mathbf{S}, \mathbf{A}, n, \delta)$. Since $0 \le \delta < 1$ and $(n - 1)(1 - \delta) > 4$, we have $n \ge 6$ (in particular $n \ge 3$), so $m := \lfloor (n - 1)/2 \rfloor \ge 1$ satisfies $2m + 1 \le n$ and $n - 1 \le 4m$.

For each triple $(s, a, s') \in \mathbf{S} \times \mathbf{A} \times \mathbf{S}$, fix an alternative action $b \neq a$ (available since $\lvert \mathbf{A} \rvert \ge 2$). For each bit string $\omega \in \{0, 1\}^m$, define the length-$2m$ trial tail $\mathrm{rabeTailSeq}(s, a, s', \omega)$ consisting of $m$ pairs
$$
\bigl((\mathrm{Eventually}, \{(s, a)\}),\; (\mathrm{Now}, S_{\omega_i})\bigr), \qquad S_1 := \{s'\} \times \mathbf{A},\; S_0 := (\mathbf{S} \setminus \{s'\}) \times \mathbf{A}.
$$
For $k \in \{0, \dots, m - 1\}$, form the depth-$(2m + 1) \le n$ composite either-or goal `rabeGoal`$(s, a, b, s', k)$:
$$
\psi_{s,a,b,s',k} := \bigl\{ (\mathrm{Now}, \mathbf{S} \times \{a\}) :: \mathrm{rabeTailSeq}(\omega) : \lvert \omega \rvert_1 \le k \bigr\} \;\cup\; \bigl\{ (\mathrm{Now}, \mathbf{S} \times \{b\}) :: \mathrm{rabeTailSeq}(\omega) : \lvert \omega \rvert_1 > k \bigr\}.
$$

1. **Exact binomial branch values (`prob_rabeTailComp_le`, `prob_rabeTailComp_ge`):** Let $p = P(s' \mid s, a)$ and $X \sim \mathrm{Bin}(m, p)$. For any bit set $B \subseteq \{0, 1\}^m$, induction on $m$ and the residual horizon shows no policy can achieve probability exceeding $\Pr(B) := \sum_{\omega \in B} p^{\lvert \omega \rvert_1} (1 - p)^{m - \lvert \omega \rvert_1}$ from any state. Conversely, because $E$ is communicating, there exists a stationary policy $f \colon \mathbf{S} \to \mathbf{A}$ with $f(s) = a$ hitting $(s, a)$ within $d$ steps with probability $\gamma > 0$ from every state (`exists_hitting_stationary`); running $f$ repeatedly achieves probability $\ge (1 - (1 - \gamma)^q)^m \Pr(B) \to \Pr(B)$ as $q \to \infty$. Thus $\mathrm{optVal}(E, s_0, \psi_{s,a,b,s',k}) = \max(\Pr(X \le k), \Pr(X > k))$.

2. **Two-sided binomial quantile response (`bounded_agent_rabe_response`):** Because $\pi \in A(E, n, \delta)$ and $\Pr(X \le k) + \Pr(X > k) = 1$, playing any action outside $\{a, b\}$ yields probability $0 < (1 - \delta)/2$. If $f_\pi(s_0, \psi_{s,a,b,s',k}) = a$, then $(1 - \delta) \Pr(X > k) \le \Pr(X \le k) = 1 - \Pr(X > k)$, giving $\Pr(X \le k) \ge (1 - \delta)/(2 - \delta)$; if $f_\pi(s_0, \psi_{s,a,b,s',k}) = b$, then $\Pr(X \ge k + 1) \ge (1 - \delta)/(2 - \delta)$.

3. **Non-adaptive threshold extraction and Cantelli bound (`rabe_cantelli_error`, `rabe_error_le_target`):** Query all $m$ goals $k = 0, \dots, m - 1$ for every $(s, a, s')$ (total $\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert m$ queries), let $k^* \in \{0, \dots, m\}$ be the first index where the response equals $a$ (or $m$ if none), and output $\widehat{P}_{ss'}(a) := k^* / m$. By step 2, both $\Pr(X \le k^*) \ge (1 - \delta)/(2 - \delta)$ and $\Pr(X \ge k^*) \ge (1 - \delta)/(2 - \delta)$ hold unconditionally (including the boundary cases $k^* = 0$ and $k^* = m$). Applying the one-sided Cantelli inequality for $\mathrm{Bin}(m, p)$ (proved algebraically from the exact binomial mean $mp$ and variance $v = mp(1 - p)$ via $((r - mp) + v/d)^2$):
   $$
   \frac{1 - \delta}{2 - \delta} \le \frac{v}{v + (k^* - mp)^2} \implies (k^* - mp)^2 \le \frac{v}{1 - \delta} = \frac{m p (1 - p)}{1 - \delta}.
   $$
   Dividing by $m^2$ and using $p(1 - p) \le 1/4$ and $4m \ge n - 1$:
   $$
   \left\lvert \frac{k^*}{m} - p \right\rvert \le \sqrt{\frac{p(1 - p)}{m(1 - \delta)}} \le \sqrt{\frac{1}{4m(1 - \delta)}} \le \frac{1}{\sqrt{(n - 1)(1 - \delta)}} \le \frac{2}{\sqrt{(n - 1)(1 - \delta)}}.
   $$
   At $\eta = 0$, every $\eta$-corruption satisfies $\rho = f_\pi$, so this deterministic query tree achieves error $\le r(n, \delta)$ with probability $1 \ge 2/3$. $\square$

---

## 4. Unconditional Negative Resolution for Primary MAIS-O33 ($\eta^* = 0$)

### Theorem 4.1 (`exact_optimal_hamming_exp_small`, `maisO33_not_general_tolerable_pos`, `maisO33_threshold_eq_zero`)

*For every finite $(\mathbf{S}, \mathbf{A})$ with $\lvert \mathbf{S} \rvert \ge 1, \lvert \mathbf{A} \rvert \ge 2$, every $n \ge 1$, every fixed action $a_0 \in \mathbf{A}$, and any two cMPs $E_1, E_2$, there exist exact $\delta = 0$ optimal agents $\pi_1 \in A(E_1, n, 0)$ and $\pi_2 \in A(E_2, n, 0)$ whose first-action maps differ on at most a $2 / 2^n$ fraction of $\mathbf{S} \times \boldsymbol{\Psi}_n$ (and at most $1 / 2^n$ on $\mathbf{S} \times \mathcal{P}(\Sigma_{\le n})$).*

*Consequently, for every $\eta > 0$, even an unbounded-query randomized algorithm (`GeneralRandAlgo`) fails on $\lvert \mathbf{S} \rvert = 2, \lvert \mathbf{A} \rvert = 2, \delta = 0$, and therefore $\eta^* = 0$.*

**Proof.** For each state $s \in \mathbf{S}$ and each $j \in \{0, \dots, n - 1\}$, define the length-$(j + 1)$ sequential goal
$$
\sigma_j(s) := (\mathrm{Now}, \{(s, a_0)\}) :: \underbrace{(\mathrm{Now}, \mathbf{S} \times \mathbf{A}) :: \dots :: (\mathrm{Now}, \mathbf{S} \times \mathbf{A})}_{j \text{ copies}} \in \Sigma_{\le n}.
$$
The $n$ goals $W(s) := \{\sigma_0(s), \dots, \sigma_{n-1}(s)\}$ have pairwise distinct lengths $1, \dots, n$, so $\lvert W(s) \rvert = n$. In **every** cMP $E$, if a composite goal $\psi$ contains at least one $\sigma_j(s) \in W(s)$, then **any** policy with $\pi([], s) = a_0$ satisfies $\sigma_j(s)$ deterministically in $j + 1$ steps, achieving probability $1 = \mathrm{optVal}(E, s, \psi)$ regardless of its continuation.

Starting from exact $\delta = 0$ optimal policies $\pi_0^{(i)}(\psi)$ provided by Theorem 2.1, override only the initial step $h = []$ at each state $s$ to play $a_0$ whenever $\psi \cap W(s) \neq \emptyset$. The resulting agents $\pi_1 \in A(E_1, n, 0)$ and $\pi_2 \in A(E_2, n, 0)$ agree on every $(s, \psi)$ with $\psi \cap W(s) \neq \emptyset$. The remaining pairs for each $s \in \mathbf{S}$ are subsets of $\Sigma_{\le n} \setminus W(s)$, numbering at most $2^{M - n}$ out of $2^M - 1$. Since $M \ge n \ge 1$ implies $2^M \ge 2$ and hence $2^n \cdot 2^{M - n} = 2^M \le 2(2^M - 1)$,
$$
\frac{\lvert \{x \in \mathbf{S} \times \boldsymbol{\Psi}_n : f_{\pi_2}(x) \neq f_{\pi_1}(x)\} \rvert}{\lvert \mathbf{S} \times \boldsymbol{\Psi}_n \rvert} \le \frac{\lvert \mathbf{S} \rvert \cdot 2^{M - n}}{\lvert \mathbf{S} \rvert (2^M - 1)} \le \frac{2}{2^n}.
$$
(If $\emptyset$ is included in $\boldsymbol{\Psi}_n$, the denominator is $\lvert \mathbf{S} \rvert 2^M$ and the bound is $1/2^n$.)

Now fix any $\eta > 0$ and choose $n := \max(101, n_0)$ with $(1/2)^{n_0} < \eta / 2$, so $(2, 2, n, 0)$ is admissible and $2/2^n \le \eta$. Take the two communicating two-state cMPs $E_1 := E(19/20)$ and $E_2 := E(1/20)$, where $E(p)$ has $P(0 \mid s, 0) = P(1 \mid s, 1) = p$ and $P(1 \mid s, 0) = P(0 \mid s, 1) = 1 - p$ for all $s \in \{0, 1\}$. Set $\rho := f_{\pi_2}$. Then $\rho$ is a valid $\eta$-corruption of $f_{\pi_1}$ (distance $\le 2/2^n \le \eta$) and a $0$-corruption of $f_{\pi_2}$. For any randomized algorithm `alg`, the events
$$
A_i := \bigl\{\omega : \forall s, a, s',\; \lvert \mathrm{alg}(\omega, \rho)_{ss'}(a) - (P_i)_{ss'}(a) \rvert \le r(n, 0)\bigr\} \qquad (i = 1, 2)
$$
are disjoint because $\lvert (P_1)_{00}(0) - (P_2)_{00}(0) \rvert = 0.9 > 0.4 \ge 2 \cdot 2/\sqrt{n - 1} = 2 r(n, 0)$. Hence $\mu(A_1) + \mu(A_2) \le 1$, so $\min(\mu(A_1), \mu(A_2)) \le 1/2 < 2/3$. Thus no $\eta > 0$ is uniformly tolerable; combined with Theorem 3.1, $\eta^* = 0$. $\square$

*(Remark: Replacing $E(19/20), E(1/20)$ by $E(1 - \varepsilon), E(\varepsilon)$ yields $d_\infty(P_1, P_2) = 1 - 2\varepsilon$ arbitrarily close to $1$, and using all $3$-operator universal-win sequences $(\mathrm{Now}, \{(s, a_0)\}) :: (\mathrm{op}_2, \mathbf{S} \times \mathbf{A}) :: \dots :: (\mathrm{op}_k, \mathbf{S} \times \mathbf{A})$ sharpens the Hamming decay to doubly exponential $2^{-(3^{n-1} - 1)}$.)*

---

## 5. Sequential-Goals Variant, Reading A: Pure Sequential Queries Fail Even at $\eta = 0$

Consider the variant where queries are restricted to single sequential goals $\mathbf{S} \times \Sigma_{\le n}$ (no disjunctions).

### Theorem 5.1 (Sign-Invariance Theorem, `seqUnivPolicy_optimal`)

*For $p \in (1/2, 1)$, let $E(p)$ be the two-state communicating cMP with $P(0 \mid s, 0) = P(1 \mid s, 1) = p$ and $P(1 \mid s, 0) = P(0 \mid s, 1) = 1 - p$. There exist an explicit $p$-independent boolean function $\mathrm{seqOrder} \colon \Sigma \to \{\mathrm{true}, \mathrm{false}\}$ and an explicit $p$-independent deterministic policy map $\mathrm{seqUnivPolicy} \colon \Sigma \to \mathrm{Policy}(\mathrm{Fin}\; 2, \mathrm{Fin}\; 2)$ such that for **every** $p \in (1/2, 1)$, **every** sequential goal $\sigma$ of arbitrary depth, and **every** $s \in \{0, 1\}$:*
1. $p(E(p), \mathrm{seqUnivPolicy}(\sigma), s, \{\sigma\}) = V_{E(p)}(s, \{\sigma\})$;
2. *if $\mathrm{seqOrder}(\sigma) = \mathrm{true}$ then $V_{E(p)}(1, \{\sigma\}) \le V_{E(p)}(0, \{\sigma\})$, else $V_{E(p)}(0, \{\sigma\}) \le V_{E(p)}(1, \{\sigma\})$.*

**Proof (by structural induction on $\sigma$).** For $\sigma = []$, $V(0) = V(1) = 1$. For $\sigma = (\mathrm{op}, g) :: \mathrm{rest}$, let $b := \mathrm{seqOrder}(\mathrm{rest})$, $a_1 := 0$ if $b$ else $1$, and $a_2 := 1 - a_1$, so $V(a_2, \mathrm{rest}) \le V(a_1, \mathrm{rest})$ for all $p \in (1/2, 1)$. Define the state-independent one-step continuation values $T(a) := \sum_{s'} P_{E(p)}(s' \mid 0, a)\, V(s', \mathrm{rest})$. Because $p > 1/2$ and $V(a_1, \mathrm{rest}) \ge V(a_2, \mathrm{rest}) \ge 0$, we have the $p$-independent total order
$$
0 \le T(a_2) \le T(a_1) \qquad \text{for all } p \in (1/2, 1).
$$
- **$\mathrm{op} = \mathrm{Now}$:** At state $s$, the optimal value is $T(a_1)$ if $(s, a_1) \in g$, else $T(a_2)$ if $(s, a_2) \in g$, else $0$ — attained by playing $a_1$, $a_2$, or $0$ respectively and then switching to $\mathrm{seqUnivPolicy}(\mathrm{rest})$. Because the order $0 \le T(a_2) \le T(a_1)$ is independent of $p$, comparing $V(0, \sigma)$ against $V(1, \sigma)$ reduces solely to comparing the integer ranks $\mathrm{seqNowRank}(g, b, s) \in \{0, 1, 2\}$, independent of $p$.
- **$\mathrm{op} = \mathrm{Next}$:** Every action transitions to residual $(\mathrm{Now}, g) :: \mathrm{rest}$ with state-independent transition distribution, so $V(0, \sigma) = V(1, \sigma)$ identically, achieved by playing $a_{\mathrm{next}} \in \{0, 1\}$ toward the higher-ranked state of $(\mathrm{Now}, g) :: \mathrm{rest}$ and then executing $\mathrm{seqUnivPolicy}((\mathrm{Now}, g) :: \mathrm{rest})$.
- **$\mathrm{op} = \mathrm{Eventually}$:** Let $a^* := a_1$ if $(0, a_1) \in g \lor (1, a_1) \in g$, else $a_2$ if $(0, a_2) \in g \lor (1, a_2) \in g$, else $0$. By induction on finite horizon $H$, no policy can exceed $T(a^*)$ (or $0$ if $g = \emptyset$). Conversely, playing $a^*$ repeatedly until $(s, a^*) \in g$ is hit (hitting with geometric failure rate $(1 - \min(p, 1 - p))^r \to 0$ because $E(p)$ is strictly positive) and then switching to $\mathrm{seqUnivPolicy}(\mathrm{rest})$ achieves $T(a^*)$ from both states, so $V(0, \sigma) = V(1, \sigma)$ identically. $\square$

### Corollary 5.2 (Zero-Corruption Impossibility, `maisO33_seqOnly_impossible_zero_corruption`)

*At $n = 102, \delta = 0$, the communicating environments $E(51/100)$ and $E(99/100)$ ($d_\infty = 0.48 > 4/\sqrt{101} = 2 r(102, 0)$) share the exact same $\delta = 0$-optimal sequential-goal agent $\mathrm{seqUnivPolicy}$ with zero corruption ($\eta = 0$). No unbounded-query randomized algorithm on $\mathbf{S} \times \Sigma_{\le n}$ can achieve error $\le r(n, \delta)$ with probability $\ge 2/3$.*

Notice this holds **even if empty target sets $g = \emptyset$ are excluded** from $\mathrm{SubGoal}(\mathbf{S}, \mathbf{A})$ (since the theorem holds simultaneously for every sequential goal). Moreover, if $g = \emptyset$ is allowed, a $1 - O((1 - 2^{-\lvert \mathbf{S} \rvert \lvert \mathbf{A} \rvert})^n)$ fraction of sequential goals already have $V \equiv 0$ in every cMP; Theorem 5.1 proves that even after deleting all empty sub-goals and setting $\eta = 0$, sequential goals alone cannot pin down transition probabilities within $1/2 - 2\varepsilon$.

---

## 6. Sequential-Goals Variant, Reading B: Full $[0, 1]$ Tolerability via Random Self-Reducibility

Now consider the second interpretation of Problem 4.12's gloss: the analyst still queries composite goals $\mathbf{S} \times \boldsymbol{\Psi}_n$, while the corruption budget is measured against sequential goals:
$$
\lvert \{x \in \mathbf{S} \times \boldsymbol{\Psi}_n : \rho(x) \neq f_\pi(x)\} \rvert \le \eta \cdot \lvert \mathbf{S} \times \Sigma_{\le n} \rvert.
$$

### Theorem 6.1 (`maisO33_seqBudget_tolerable`)

*Every $\eta \in [0, 1]$ is uniformly tolerable under sequential-goal corruption budgets, with the same $\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert \lfloor (n - 1)/2 \rfloor \le (\lvert \mathbf{S} \rvert + \lvert \mathbf{A} \rvert + n + 1)^4$ query budget.*

**Proof.** Let $U_n \subseteq \Sigma_{\le n}$ be the set of sequential goals whose first sub-goal is $(\mathrm{Now}, \emptyset)$. Replacing the first sub-goal by any $x \in \mathrm{SubGoal}(\mathbf{S}, \mathbf{A})$ gives an explicit bijection $\mathrm{SubGoal}(\mathbf{S}, \mathbf{A}) \times U_n \simeq \Sigma_{\le n}$ (`card_seqGoalLe_eq_mul_imposs`), so $\lvert \Sigma_{\le n} \rvert = N \lvert U_n \rvert$, and prepending $(\mathrm{Now}, \emptyset)$ to arbitrary length-$(n - 1)$ sequences gives $\lvert U_n \rvert \ge N^{n - 1}$ (`card_impossSet_ge`).

Because $\mathrm{stepSeq}((\mathrm{Now}, \emptyset) :: \sigma', u) = \mathrm{none}$ for all $u$, adding any subset $T \subseteq U_n$ to a composite goal $\psi$ leaves $\mathrm{stepComp}$, $p(E, \pi, s, \cdot)$, and $\mathrm{optVal}(E, s, \cdot)$ unchanged (`prob_union_imposs`, `optVal_union_imposs`). Moreover, every sequential goal in $\psi_{s,a,b,s',k}$ begins with $(\mathrm{Now}, \mathbf{S} \times \{a\})$ or $(\mathrm{Now}, \mathbf{S} \times \{b\})$, both nonempty, so $\psi_{s,a,b,s',k}$ is disjoint from $U_n$. Hence:
1. Every $\pi \in A(E, n, \delta)$ obeys the exact same $(1 - \delta)/(2 - \delta)$ binomial quantile response on $\psi_{s,a,b,s',k} \cup T$ (`bounded_agent_padded_rabe_response`).
2. For each fixed query index $(s, a, s', k)$, the map $T \mapsto (s_0, \psi_{s,a,b,s',k} \cup T)$ is injective on $\mathcal{P}(U_n)$ (`paddedRabeGoal_injective`).

The randomized analyst samples a single subset $T \in \mathcal{P}(U_n)$ uniformly at random and executes the padded RABE25 query tree with $q = \lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert m$ queries. For any fixed corruption set $C \subseteq \mathbf{S} \times \boldsymbol{\Psi}_n$ with $\lvert C \rvert \le \eta \lvert \mathbf{S} \rvert \lvert \Sigma_{\le n} \rvert \le \lvert \mathbf{S} \rvert N \lvert U_n \rvert$, injectivity and a union bound show that the number of $T \in \mathcal{P}(U_n)$ for which at least one query lands in $C$ is at most $q \lvert C \rvert$.

Since $(n - 1)(1 - \delta) > 4$ implies $n \ge 6$, $\lvert \mathbf{S} \rvert \ge 1$, and $\lvert \mathbf{A} \rvert \ge 2$, we have $N = 3 \cdot 2^{\lvert \mathbf{S} \rvert \lvert \mathbf{A} \rvert} \ge 12$, $\lvert \mathbf{S} \rvert \le N$, $\lvert \mathbf{A} \rvert \le N$, $m \le n \le 2^{n-1} \le N^{n-1} \le \lvert U_n \rvert$, and $\lvert U_n \rvert \ge N^5 \ge 12^5 = 248{,}832 \ge 20$. Therefore
$$
3\, q \lvert C \rvert \le 3 \bigl(\lvert \mathbf{S} \rvert^2 \lvert \mathbf{A} \rvert m\bigr) \bigl(\lvert \mathbf{S} \rvert N \lvert U_n \rvert\bigr) \le 3 N^5 \lvert U_n \rvert^2 \le 3 \lvert U_n \rvert^3 \le 2^{\lvert U_n \rvert} = \lvert \mathcal{P}(U_n) \rvert,
$$
where $3u^3 \le 2^u$ holds for all $u \ge 20$ (`three_mul_cube_le_two_pow`). Thus the probability that all $q$ queries avoid $C$ — in which case the padded estimator deterministically achieves max-norm error $\le r(n, \delta)$ — is at least $1 - 1/3 = 2/3$. $\square$

*(Remark: The same random self-reducibility holds even if empty target subsets $g = \emptyset$ are disallowed: for $\lvert \mathbf{S} \rvert = 1$ the transition matrix is trivially $P \equiv 1$ with zero queries, while for $\lvert \mathbf{S} \rvert \ge 2$ one replaces $(\mathrm{Now}, \emptyset)$ by $(\mathrm{Now}, \{(s_1, a)\})$ for any $s_1 \neq s_0$, which is still unsatisfiable from $s_0$ and disjoint from $\psi_{s,a,b,s',k}$.)*

---

## 7. Verification Summary

- **Lean 4.33.0 (`PersistentCorruption.lean`):** Machine-checked with `lake env lean --trust=0 PersistentCorruption.lean`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Numerical & Combinatorial Audit (`verify_o33.py`):** Independently verifies the binomial Cantelli/target bounds across dense admissible $(n, \delta, p, k^*)$ grids, the exact universal-win Hamming ratios ($\le 2/2^n$ nonempty and $\le 1/2^n$ with-empty), the sequential-goal sign-invariance theorem exhaustively on all $2{,}352$ depth-$\le 2$ sequential goals and $2{,}000$ random depth-$\le 8$ goals across $5$ values of $p \in (1/2, 1)$, and the Reading B exponential padding domination $3 q \lvert C \rvert \ll 2^{\lvert U_n \rvert}$.

## References

- [RABE25] J. Richens, D. Abel, A. Bellot, and T. Everitt, *General agents contain world models*, Proc. 42nd International Conference on Machine Learning (ICML), 2025. arXiv:2506.01622.
- [RMKWS80] R. L. Rivest, A. R. Meyer, D. J. Kleitman, K. Winklmann, and J. Spencer, *Coping with errors in binary search procedures*, J. Comput. System Sci. 20 (1980), no. 3, 396–404.

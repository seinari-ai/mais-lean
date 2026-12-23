# MAIS-O31: Complete Characterization of Single-Intervention Identifiability in a Binary Causal Chain

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Consider a binary causal chain $C_m \to C_{m-1} \to \dots \to C_1$ ($m \ge 1$) with empty observation set $\mathbf{O} = \emptyset$, utility parent $\mathbf{Z} = \{C_1\}$, and utility $u : \{0,1\}^2 \to [0,1]$ satisfying margin conditions (M2)–(M3) with $\lambda \in (0, 1/2)$ in the framework of MAIS-A2. An analyst applies mixtures $\sigma \in \Sigma_W$ of local interventions (identity, $\mathrm{do}(C_j=0)$, $\mathrm{do}(C_j=1)$, and negation $C_j \mapsto 1 - C_j$) at a single variable $W = \{C_j\}$ ($1 \le j \le m$) and observes optimal policies.

We give the complete, unconditional resolution of **MAIS-O31** (MAIS-A2, Question 4.10) for every chain length $m \ge 1$, every intervention site $1 \le j \le m$, every non-degenerate margin $\lambda \in (0, 1/3)$ (with exact analyses of $\lambda = 1/3$ and boundary strata), and every valid utility $u$. Every theorem is machine-checked from the full $2^m$-state causal Bayesian network semantics in Lean 4.33.0 (`ChainIdentifiabilityO31.lean`, `--trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).

## Summary of Main Results

Write $d := j - 1 \in \{0, \dots, m - 1\}$ for the number of edges downstream of $C_j$, $r := P_M(C_j = 1)$ for the natural marginal at $C_j$, $T(x) = A + B x$ for the composite affine transfer from $C_j$ to $C_1$ (with $A = 0, B = 1$ when $j = 1$), $t := \frac{-g(0)}{g(1) - g(0)} \in \left[\frac{\lambda}{1+\lambda}, \frac{1}{1+\lambda}\right] \subset (0, 1)$ for the decision threshold (where $g(z) = u(1,z) - u(0,z)$), and
$$\alpha := A - t = T(0) - t, \qquad \beta := A + B - t = T(1) - t.$$

1. **Exact behavioral equivalence partition everywhere (Theorems 2.1–2.3).** The comparison class $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ splits into three pairwise disjoint chambers:
   - the **straddling chamber** $\mathcal{S} = \{\alpha \beta < 0\}$,
   - the **upper closed half-chamber** $\overline{\mathcal{C}}_+ = \{\alpha \ge 0,\; \beta \ge 0\}$,
   - the **lower closed half-chamber** $\overline{\mathcal{C}}_- = \{\alpha \le 0,\; \beta \le 0\}$.

   Sharing an optimal-policy family over $\Sigma_W$ is an **exact equivalence relation** on all of $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ (including all chamber boundaries), and agrees identically with sharing an optimal-policy family over **rational mixtures of the three profiles $\{\sigma_{\mathrm{id}}, \sigma_0, \sigma_1\}$ alone** (the negation profile $\sigma_{\mathrm{flip}}$ adds zero identifying power). Its equivalence classes are:
   - on $\overline{\mathcal{C}}_+$: one single equivalence class $\overline{\mathcal{C}}_+$;
   - on $\overline{\mathcal{C}}_-$: one single equivalence class $\overline{\mathcal{C}}_-$;
   - on $\mathcal{S}$: the level sets of the **complete invariant**
     $$\Phi(M) = \Bigl(r,\; x_*,\; \operatorname{sgn}(B)\Bigr) = \left(P_M(C_j = 1),\; \frac{t - A}{B},\; \operatorname{sgn}\!\left(\prod_{k=1}^{j-1}(b_k - a_k)\right)\right).$$

2. **Exact classification of all $2(m-1)+1$ literal table coordinates (Theorems 3.1–3.3).** For $m = 1$ ($j = 1$), $\mathcal{S}$ is the entire class and the unique table parameter $p_1 = P(C_1 = 1)$ is identified everywhere. For $m \ge 2$ and $\lambda \in (0, 1/3)$, off a $(2m-1)$-dimensional Lebesgue-null locus $E$ (consisting of the (M1)/(M4) boundaries and the two hypersurfaces $A = t$ and $A + B = t$), the set of $\Sigma_W$-identifiable literal table coordinates at $\theta$ is
   $$\mathcal{I}(\theta) = \begin{cases} \{p_m\} & \text{if } j = m \text{ and } (A - t)(A + B - t) < 0, \\ \emptyset & \text{otherwise.} \end{cases}$$
   In particular:
   - when $j < m$, **zero** literal table coordinates are identified for Lebesgue-almost-every $\theta$ (regardless of chamber);
   - when $j = m$, **exactly one** coordinate ($p_m = P(C_m = 1)$) is identified throughout $\mathcal{S}$, and **zero** coordinates are identified throughout $\mathcal{C}_+ \cup \mathcal{C}_-$.

3. **Full-measure refutation of the printed heuristic (Theorem 3.4).** Question 4.10 records a heuristic suggesting that mixtures at $C_j$ should reveal the composite transfer map $(A, B)$ and the observational marginal $P_M(C_1 = 1)$, but not individual factors nor anything upstream of $C_j$. For every $m \ge 2$, every $2 \le j \le m$, every $\lambda \in (0, 1/3)$, and every valid utility $u$:
   - **Both positive claims fail for Lebesgue-almost-every $\theta$ (100% full measure, in both chambers):** neither $(A, B)$ nor $P_M(C_1 = 1)$ is $\Sigma_W$-identifiable at any interior point off $\{A = t\} \cup \{A + B = t\} \cup \{P_M(C_1 = 1) = t\}$. Even inside $\mathcal{S}$, a 1-parameter projective rescaling $(A - t, B) \mapsto c(A - t, B)$ moves $A$, $B$, and $P_M(C_1 = 1) = t + c(P_M(C_1 = 1) - t)$ while preserving every optimal policy.
   - **The upstream negative claim fails throughout $\mathcal{S}$:** $r = P_M(C_j = 1)$ is a purely upstream functional of $(p_m, a_{m-1}, b_{m-1}, \dots, a_j, b_j)$ and is $\Sigma_W$-identifiable at every $M \in \mathcal{S}$.
   - Only at the degenerate endpoint $j = 1$ does the transfer map reduce to the known identity and $r = P_M(C_1 = 1)$ become identified everywhere.

4. **Exact chamber feasibility phase diagram and Lebesgue measure (Theorems 4.1–4.3).** For $d = j - 1 \ge 1$ and $\lambda \in (0, 1/3)$, define the four sharp thresholds
   $$L_d(\lambda) := \frac{\lambda(1 - \lambda^d)}{1 - \lambda}, \qquad U_d(\lambda) := 1 - L_d(\lambda), \qquad M_d^-(\lambda) := L_d(\lambda) + \lambda^d, \qquad M_d^+(\lambda) := 1 - M_d^-(\lambda).$$
   Then in $(2m-1)$-dimensional parameter space:
   - $\mathcal{S}$ is nonempty (and has strictly positive Lebesgue measure) **if and only if** $L_d(\lambda) < t < U_d(\lambda)$;
   - $\mathcal{C}_-$ is nonempty (and has strictly positive Lebesgue measure) **if and only if** $t > M_d^-(\lambda)$;
   - $\mathcal{C}_+$ is nonempty (and has strictly positive Lebesgue measure) **if and only if** $t < M_d^+(\lambda)$.
   - The entire exceptional locus $\partial \mathcal{M}_{\mathrm{chain}} \cup \{A = t\} \cup \{A + B = t\} \cup \{P_M(C_1 = 1) = t\}$ has $(2m-1)$-dimensional **Lebesgue measure zero**.

   Because every valid utility $u$ realizes thresholds throughout $\left[\frac{\lambda}{1+\lambda}, \frac{1}{1+\lambda}\right]$ and $\frac{\lambda}{1+\lambda} < L_d(\lambda)$, **all three global regimes occur for valid skeletons**: always same-side ($t \le L_d(\lambda)$ or $t \ge U_d(\lambda)$), always straddling ($\lambda > \lambda_d^*$ and $M_d^+(\lambda) \le t \le M_d^-(\lambda)$, e.g., $m = 2, j = 2, \lambda \in (1/4, 1/3), t = 1/2$), and genuinely split into positive-measure chambers.

5. **Sharpness of genericity and margin range (Theorems 5.1–5.2).** The almost-everywhere / interior qualifier and the condition $\lambda < 1/3$ are sharp: at $m = 2, j = 2$, on the boundary corner $(a_1, b_1) = (\lambda, 2\lambda)$ with $t \in (\lambda, 2\lambda)$ — and everywhere at the degenerate margin $\lambda = 1/3$ with $t \in (1/3, 2/3)$ — all three table coordinates $(p_2, a_1, b_1)$ are uniquely pinned.

### Relation to Prior Upstream Contributions

GitHub issue [#8](https://github.com/Math-for-AI-Safety/MAIS/issues/8) on `Math-for-AI-Safety/MAIS` proposed the generic chamber classification for $j \ge 2$ informally without formal proof, left chamber feasibility conditional ("A named chamber may be empty for some fixed margin constraints"), and did not address $j = 1$, exact boundary equivalence, the full-measure refutation of $(A, B)$ and $P_M(C_1 = 1)$ inside $\mathcal{S}$, or the sharp feasibility thresholds $L_d, U_d, M_d^-, M_d^+$. A subsequent partial Lean formalization reported in the issue comments verified only that the heuristic's marginal half fails on a box of measure $1/500$ at $m = 2$ and that the root coordinate is unidentifiable in the same-side chamber at $m = 2$, explicitly noting that straddling positive identification, node-mass identification, transition coordinates, non-root intervention sites, and general chains $m \ge 3$ remained open. The present work settles and machine-checks the entire theory for all $m \ge 1$ and $1 \le j \le m$.

---

## 1. Formal Setup and CBN Marginalization

Write $m = n + 1 \ge 1$ and index edges $k \in \{1, \dots, n\}$ for $C_{k+1} \to C_k$ (in Lean, 0-based `k : Fin n` with $d = j - 1 \le n$). A chain model $M \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ is specified by $2n + 1 = 2(m - 1) + 1$ real coordinates:
- root probability $p_m = P(C_m = 1) \in [\lambda, 1 - \lambda]$,
- edge tables $a_k = P(C_k = 1 \mid C_{k+1} = 0) \in [\lambda, 1 - \lambda]$ and $b_k = P(C_k = 1 \mid C_{k+1} = 1) \in [\lambda, 1 - \lambda]$ satisfying the edge-strength margin (M4): $|b_k - a_k| \ge \lambda$.

For $m \ge 2$, the comparison class $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ is nonempty iff $\lambda \le 1/3$, and has positive $(2m-1)$-dimensional Lebesgue measure iff $\lambda \in (0, 1/3)$. Define the single-edge affine map $T_k(x) := (1 - x) a_k + x b_k = a_k + (b_k - a_k) x$.

Let $q_k := P_M(C_k = 1)$ be the natural marginal at $C_k$, so $q_m = p_m$ and $q_k = T_k(q_{k+1})$, with $r := q_j = P_M(C_j = 1)$. Define the downstream composite transfer map
$$T := T_1 \circ T_2 \circ \dots \circ T_{j-1} : [0, 1] \to [0, 1], \qquad T(x) = A + B x,$$
where $A = T(0)$, $B = T(1) - T(0) = \prod_{k=1}^{j-1}(b_k - a_k)$ (for $j = 1$, $T = \mathrm{id}$, $A = 0$, $B = 1$). By (M4), $|B| \ge \lambda^{j-1} > 0$, so $B \neq 0$ for every $M \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$.

For any local intervention $i \in \{\mathrm{id}, \mathrm{do}_0, \mathrm{do}_1, \mathrm{flip}\}$ at $C_j$, let $r_i \in \{r, 0, 1, 1 - r\}$ be the resulting probability of $C_j = 1$. Marginalizing the full $2^m$-state CBN joint distribution $P_M(c; \sigma_i)$ (proved by induction in `cbn_marginal_eq_downstreamTransfer`) yields
$$\sum_{c \in \{0,1\}^m} P_M(c; \sigma_i) = 1, \qquad P_M(C_1 = 1; \sigma_i) = T(r_i).$$
Hence for any mixture $\sigma = \sum_i w_i \sigma_i \in \Sigma_W$ and any policy $\pi \in [0, 1]$,
$$V_M(\pi; \sigma) = \bigl(1 - P_M(C_1 = 1; \sigma)\bigr) u(0, 0) + P_M(C_1 = 1; \sigma) u(0, 1) + \pi \cdot \Delta_M(\sigma),$$
where $\Delta_M(\sigma) = (g(1) - g(0))\bigl(P_M(C_1 = 1; \sigma) - t\bigr)$. By (M2)–(M3), $g(0) g(1) < 0$ and $|g(0)|, |g(1)| \in [\lambda, 1]$, so $g(1) - g(0) \neq 0$ and $t \in \left[\frac{\lambda}{1+\lambda}, \frac{1}{1+\lambda}\right] \subset (0, 1)$.

**Lemma 1.1 (Sign Criterion and Redundancy of Negation).**
1. Two models $M, M'$ share an optimal policy at $\sigma$ if and only if
   $$\bigl(P_M(C_1 = 1; \sigma) - t\bigr)\bigl(P_{M'}(C_1 = 1; \sigma) - t\bigr) \ge 0.$$
2. Writing $\alpha = A - t$ and $\beta = A + B - t$, the four shifted profile scores are:
   - $T(0) - t = \alpha$,
   - $T(1) - t = \beta$,
   - $T(r) - t = (1 - r)\alpha + r \beta$,
   - $T(1 - r) - t = r \alpha + (1 - r)\beta = \alpha + \beta - \bigl((1 - r)\alpha + r \beta\bigr)$.

Because the negation score is an exact affine combination of the other three scores (`flip_redundant`), mixtures including $\sigma_{\mathrm{flip}}$ carry no additional identifying power over $\{\sigma_{\mathrm{id}}, \sigma_0, \sigma_1\}$.

---

## 2. Exact Behavioral Equivalence Partition and Complete Invariant

Since $\beta - \alpha = B \neq 0$, at most one of $\alpha, \beta$ can vanish. Therefore $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda) = \mathcal{S} \sqcup \overline{\mathcal{C}}_+ \sqcup \overline{\mathcal{C}}_-$ is an exact disjoint partition (`chamber_partition`). When $j = 1$, $\alpha = -t < 0 < 1 - t = \beta$, so every valid model lies in $\mathcal{S}$ (`endpoint_d0_straddling`).

**Lemma 2.1 (Rational Segment Test).**
1. If $a > 0 > b$ and $((1 - q)a + q b)((1 - q)c + q d) \ge 0$ for every rational $q \in [0, 1] \cap \mathbb{Q}$, then $c \ge 0 \ge d$ and $a d = b c$ (`rat_segment_det`).
2. If $b > 0$ (resp. $b < 0$) and $(q b)((1 - q)c + q d) \ge 0$ for every rational $q \in [0, 1] \cap \mathbb{Q}$, then $c \ge 0$ (resp. $c \le 0$) (`rat_zero_endpoint`).

*Proof.* Setting $q = 0, 1$ gives $c \ge 0 \ge d$. Put $q_* = a / (a - b) \in (0, 1)$. If $a d < b c$, then $(1 - q_*)c + q_* d = (a d - b c)/(a - b) < 0$; picking a rational $q < q_*$ sufficiently close to $q_*$ makes $(1-q)a + q b > 0$ while $(1-q)c + q d < 0$, contradiction. The opposite inequality $a d > b c$ is refuted identically by choosing rational $q > q_*$. Part (2) follows by choosing sufficiently small rational $q > 0$ whenever $c$ has the forbidden strict sign. $\square$

**Theorem 2.2 (Straddling Chamber Complete Invariant — `straddling_equivalence`).**
Let $M, M' \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ with $M \in \mathcal{S}$. The following are equivalent:
1. $M$ and $M'$ share an optimal-policy family over all mixtures $\sigma \in \Sigma_W$;
2. $M$ and $M'$ share an optimal-policy family over rational mixtures of $\{\sigma_{\mathrm{id}}, \sigma_0, \sigma_1\}$;
3. $r' = r$ and there exists $c > 0$ such that $(\alpha', \beta') = c(\alpha, \beta)$;
4. $r' = r$, $B \cdot B' > 0$ (same downstream sign), and $x'_* = x_*$, where $x_* = (t - A)/B \in (0, 1)$.

*Proof.* $(1) \Rightarrow (2)$ is trivial. For $(2) \Rightarrow (3)$: since $\alpha \beta < 0$, Lemma 2.1(1) applied to the rational segment between $\sigma_0$ and $\sigma_1$ yields $(\alpha', \beta') = c(\alpha, \beta)$ with $c \ge 0$; since $\beta' - \alpha' = B' \neq 0$, we must have $c > 0$. Let $v = (1 - r)\alpha + r \beta$ and $v' = (1 - r')\alpha' + r' \beta'$. If $v \neq 0$, applying Lemma 2.1(1) to the rational segment between $\sigma_{\mathrm{id}}$ and whichever of $\sigma_0, \sigma_1$ has opposite sign to $v$ yields $v' = c v$. If $v = 0$, applying Lemma 2.1(2) to both $(\sigma_{\mathrm{id}}, \sigma_0)$ and $(\sigma_{\mathrm{id}}, \sigma_1)$ forces $v' \le 0$ and $v' \ge 0$, hence $v' = 0 = c v$. Substituting $\alpha' = c\alpha$ and $\beta' = c\beta$ into $v' = c v$ gives $c(r' - r)(\beta - \alpha) = 0$; since $c > 0$ and $\beta - \alpha = B \neq 0$, we obtain $r' = r$. For $(3) \Rightarrow (1)$, every mixture $\sigma \in \Sigma_W$ satisfies $P_{M'}(C_1 = 1; \sigma) - t = c(P_M(C_1 = 1; \sigma) - t)$, so the product is $c(P_M(C_1 = 1; \sigma) - t)^2 \ge 0$. Equivalence $(3) \Leftrightarrow (4)$ follows from $B = \beta - \alpha$, $B' = \beta' - \alpha'$, and $x_* = -\alpha / (\beta - \alpha)$ via $c = B'/B$. $\square$

**Constructive 2-switch extraction on $\mathcal{S}$.** Comparing $\sigma_0$ and $\sigma_1$ identifies $\operatorname{sgn}(B)$. Bisecting $(1 - q)\sigma_0 + q \sigma_1$ locates the unique switch point $q_{\mathrm{hard}} = x_* \in (0, 1)$. Then bisecting $(1 - q)\sigma_{\mathrm{id}} + q \sigma_1$ (if $r < x_*$, switch $q_1$) or $(1 - q)\sigma_{\mathrm{id}} + q \sigma_0$ (if $r > x_*$, switch $q_0$) recovers $r = (x_* - q_1)/(1 - q_1)$ or $r = x_*/(1 - q_0)$, and $r = x_*$ if $\sigma_{\mathrm{id}}$ lies at the tie.

**Theorem 2.3 (Same-Side Chambers and Exact Equivalence Relation — `upperClosed_equivalence`, `lowerClosed_equivalence`, `sharesOptimalPolicy_equiv_on_valid`).**
1. If $M \in \overline{\mathcal{C}}_+$ (resp. $\overline{\mathcal{C}}_-$), then $M$ shares an optimal-policy family over $\Sigma_W$ — equivalently, over rational mixtures of $\{\sigma_0, \sigma_1\}$ — with $M' \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ **if and only if** $M' \in \overline{\mathcal{C}}_+$ (resp. $\overline{\mathcal{C}}_-$).
2. Consequently, sharing an optimal-policy family over $\Sigma_W$ is an **exact equivalence relation** on the entire margin class $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$, including all chamber boundaries $\alpha = 0$ and $\beta = 0$.

*Proof.* On $\overline{\mathcal{C}}_+$, $\alpha, \beta \ge 0$ forces $P_M(C_1 = 1; \sigma) - t \ge 0$ for all $\sigma$, so all models in $\overline{\mathcal{C}}_+$ share a constant optimal policy. Conversely, if $M \in \overline{\mathcal{C}}_+$ shares rational-segment optimal policies on $(\sigma_0, \sigma_1)$ with $M'$, then at any endpoint with $\alpha > 0$ (resp. $\beta > 0$) we get $\alpha' \ge 0$ (resp. $\beta' \ge 0$); if $\alpha = 0$, then $\beta = B > 0$ and Lemma 2.1(2) forces $\alpha' \ge 0$ (and analogously if $\beta = 0$). The $\overline{\mathcal{C}}_-$ case is identical with reversed signs. Transitivity follows immediately from the disjoint partition $\mathcal{S} \sqcup \overline{\mathcal{C}}_+ \sqcup \overline{\mathcal{C}}_-$ and closure of positive scaling under multiplication. $\square$

**Corollary 2.4 (Positive Identifiability — `marginal_j_identified_in_straddling`, `root_identified_in_straddling`, `endpoint_d0_marginal_identified`).**
- For every $1 \le j \le m$ and every $M \in \mathcal{S}$, the natural marginal $r = P_M(C_j = 1)$ is $\Sigma_W$-identifiable.
- In particular, when $j = m$, the literal root coordinate $p_m = P(C_m = 1)$ is $\Sigma_W$-identifiable at every $M \in \mathcal{S}$.
- When $j = 1$, $P_M(C_1 = 1)$ is $\Sigma_W$-identifiable everywhere; when $m = 1$, the unique parameter $p_1$ is $\Sigma_W$-identifiable everywhere.

---

## 3. Complete Non-Identifiability Constructions and Refutation of the Heuristic

Note from Theorem 2.2 that inside $\mathcal{S}$, the equivalence condition $r' = r \land T'(x_*) = t \land B \cdot B' > 0$ **completely decouples** into an upstream constraint $P_{M'}(C_j = 1) = r$ (on $p_m$ and edges $j, \dots, m - 1$) and a downstream constraint $T'(x_*) = t,\; B \cdot B' > 0$ (on edges $1, \dots, j - 1$).

Let $\mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda)$ denote the strict interior where all inequalities in (M1) and (M4) are strict.

**Theorem 3.1 (Straddling Downstream Pivot Non-Identifiability — `straddling_downstream_pivot_not_identified`).**
Let $m \ge 2$, $2 \le j \le m$, $\lambda \in (0, 1/3)$, and $M \in \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda) \cap \mathcal{S}$. Let $x_* = (t - A)/B \in (0, 1)$ and define the threshold trajectory $x_j := x_*$, $x_\ell := (T_\ell \circ \dots \circ T_{j-1})(x_*) \in (0, 1)$ for $1 \le \ell \le j - 1$. For every downstream edge $k \in \{1, \dots, j - 1\}$, replacing only edge $k$ by the **pivot deformation**
$$a'_k := a_k + \varepsilon x_{k+1}, \qquad b'_k := b_k - \varepsilon(1 - x_{k+1})$$
for sufficiently small $\varepsilon > 0$ yields $M' \in \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda)$ sharing an optimal-policy family with $M$ over all $\sigma \in \Sigma_W$ such that:
1. $a'_k \neq a_k$ and $b'_k \neq b_k$;
2. $A' \neq A$ and $B' \neq B$ (specifically, $B' = (1 - \varepsilon / (b_k - a_k)) B$);
3. whenever $P_M(C_1 = 1) \neq t$, we also have $P_{M'}(C_1 = 1) \neq P_M(C_1 = 1)$.

*Proof.* Leaving all edges other than $k$ unchanged keeps $r' = r$. At edge $k$, $T'_k(x_{k+1}) = (1 - x_{k+1})(a_k + \varepsilon x_{k+1}) + x_{k+1}(b_k - \varepsilon(1 - x_{k+1})) = T_k(x_{k+1}) = x_k$, so $T'(x_*) = T(x_*) = t$. The slope shifts to $b'_k - a'_k = (b_k - a_k) - \varepsilon$, preserving sign and strict interiority for $0 < \varepsilon < \frac{1}{2}\min(a_k - \lambda, 1 - \lambda - a_k, b_k - \lambda, 1 - \lambda - b_k, |b_k - a_k| - \lambda)$. Hence $B' \cdot B > 0$, $x'_* = x_*$, and $M'$ shares all optimal policies with $M$ by Theorem 2.2. Since $x_{k+1} \in (0, 1)$ and $\varepsilon > 0$, $a'_k \neq a_k$, $b'_k \neq b_k$, $B' \neq B$, and $A' - A = -(B' - B) x_* \neq 0$. Finally, $P_{M'}(C_1 = 1) - P_M(C_1 = 1) = (B' - B)(r - x_*)$, which is nonzero whenever $P_M(C_1 = 1) = A + B r \neq t$. $\square$

**Theorem 3.2 (Upstream Non-Identifiability for $j < m$ — `upstream_not_identified_when_d_lt_n`).**
Let $m \ge 2$, $1 \le j < m$, $\lambda \in (0, 1/3)$, and $M \in \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda)$ (in any chamber). Then there exist interior models $M' \in \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda)$ preserving $P_{M'}(C_j = 1) = r$ and all downstream edges — hence preserving $P_M(C_1 = 1; \sigma)$ identically for every $\sigma \in \Sigma_W$ — that move:
1. $a_j$ and $b_j$ simultaneously, via the pivot $a'_j = a_j + \varepsilon q_{j+1}$, $b'_j = b_j - \varepsilon(1 - q_{j+1})$ around $q_{j+1} = P_M(C_{j+1} = 1) \in (0, 1)$;
2. $p_m$ (or both coordinates $(a_k, b_k)$ of any edge $k \in \{j + 1, \dots, m - 1\}$), by perturbing $p_m \mapsto p_m + \varepsilon$ (resp. $(a_k, b_k) \mapsto (a_k + \varepsilon, b_k + \varepsilon)$), which moves $q_{j+1}$ by $\delta$ with $|\delta| \le \varepsilon$, and compensating at edge $j$ via $(a'_j, b'_j) = (a_j - \delta(b_j - a_j),\; b_j - \delta(b_j - a_j))$ (which leaves $|b'_j - a'_j| = |b_j - a_j|$ invariant and restores $T'_j(q'_{j+1}) = r$). $\square$

**Theorem 3.3 (Same-Side Total Non-Identifiability — `sameSide_no_coord_identified`).**
Let $\lambda \in (0, 1/3)$ and $M \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ lie in $\mathcal{C}_+ \cup \mathcal{C}_-$ (even on the boundaries of (M1) and (M4)). Then:
1. Changing only $p_m$ inside $[\lambda, 1 - \lambda]$ preserves $A, B$ identically while changing $p_m$, $r = P_M(C_j = 1)$, and $P_M(C_1 = 1)$.
2. For each edge $k$, the valid triangle $T_\lambda^\pm = \{(a, b) \in [\lambda, 1 - \lambda]^2 : \pm(b - a) \ge \lambda\}$ is convex with nonempty interior (since $\lambda < 1/3$), so there is an interior target $c_k \in T_\lambda^\pm$ differing from $(a_k, b_k)$ in both coordinates and slope. Moving edge $k$ slightly along the segment $(1 - s)(a_k, b_k) + s c_k$ keeps $(A', A' + B')$ in the same open half-chamber (by $1$-Lipschitzness of $T$ in each edge), hence preserves all optimal policies while moving $a_k$, $b_k$, and (when $k < j$) the composite slope $B$. $\square$

**Theorem 3.4 (Full-Measure Refutation of the Printed Heuristic — `heuristic_refuted_everywhere_interior`).**
Combining Theorems 3.1 and 3.3, for every $m \ge 2$, every $2 \le j \le m$, every $\lambda \in (0, 1/3)$, and every valid utility $u$, at **every** interior model $M \in \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda)$ with $A \neq t$, $A + B \neq t$, and $P_M(C_1 = 1) \neq t$ (a set of full $(2m-1)$-dimensional Lebesgue measure by Theorem 4.3), neither the composite transfer map $(A, B)$ nor the observational marginal $P_M(C_1 = 1)$ is $\Sigma_W$-identifiable.

Note also the exact fiber dimensions inside the $(2m - 1)$-dimensional parameter space for interior points:
- $\dim I_0^{\Sigma_W}(M) = 2m - 1$ on $\mathcal{C}_+ \cup \mathcal{C}_-$;
- $\dim I_0^{\Sigma_W}(M) = 2m - 2$ on $\mathcal{S}$ when $j = 1$;
- $\dim I_0^{\Sigma_W}(M) = 2m - 3$ on $\mathcal{S}$ when $j \ge 2$ (upstream fiber dimension $2(m - j)$, downstream fiber dimension $2j - 3$).

---

## 4. Exact Chamber Feasibility Phase Diagram and Lebesgue Measure

Fix $d = j - 1 \ge 1$ and $\lambda \in (0, 1/3)$. Define
$$L_d(\lambda) := \frac{\lambda(1 - \lambda^d)}{1 - \lambda}, \qquad U_d(\lambda) := 1 - L_d(\lambda), \qquad M_d^-(\lambda) := L_d(\lambda) + \lambda^d, \qquad M_d^+(\lambda) := 1 - M_d^-(\lambda).$$

**Theorem 4.1 (Sharp Transfer Range Bounds — `downstreamTransfer_range_bounds`, `downstreamTransfer_extremal_bounds`).**
For every $M \in \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$ and every $x \in [0, 1]$:
$$L_d(\lambda) \le T(x) \le U_d(\lambda), \qquad \max(A, A + B) \ge M_d^-(\lambda), \qquad \min(A, A + B) \le M_d^+(\lambda).$$

*Proof.* By induction on $d$: $L_0(\lambda) = 0$ and $U_0(\lambda) = 1$. Writing $T = T_1 \circ T_{\mathrm{tail}}$ with $y = T_{\mathrm{tail}}(x) \in [L_{d-1}, 1 - L_{d-1}]$, if $b_1 - a_1 \ge \lambda$ then $a_1 \ge \lambda$ and $b_1 \ge 2\lambda$, giving $(1-y)a_1 + y b_1 \ge \lambda(1 + y) \ge \lambda + \lambda L_{d-1} = L_d(\lambda)$, and similarly $a_1 \le 1 - 2\lambda, b_1 \le 1 - \lambda$ gives $T(x) \le U_d(\lambda)$. When $a_1 - b_1 \ge \lambda$, replace $y$ by $1 - y \in [L_{d-1}, 1 - L_{d-1}]$. The extremal bounds follow from $\max(A, A+B) = \min(A, A+B) + |B| \ge L_d(\lambda) + \lambda^d = M_d^-(\lambda)$ and $\min(A, A+B) = \max(A, A+B) - |B| \le U_d(\lambda) - \lambda^d = M_d^+(\lambda)$. $\square$

**Theorem 4.2 (Exact Chamber Feasibility — `straddling_feasible_iff`, `lower_feasible_iff`, `upper_feasible_iff`).**
For all $m \ge 2$, $2 \le j \le m$ ($d = j - 1 \ge 1$), $\lambda \in (0, 1/3)$, and utility threshold $t$:
1. $\mathcal{S} \cap \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda) \neq \emptyset \iff L_d(\lambda) < t < U_d(\lambda)$.
2. $\mathcal{C}_- \cap \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda) \neq \emptyset \iff M_d^-(\lambda) < t$.
3. $\mathcal{C}_+ \cap \mathcal{M}_{\mathrm{chain}}^\circ(\mathsf{s}, \lambda) \neq \emptyset \iff t < M_d^+(\lambda)$.

*Proof.* Necessity follows directly from Theorem 4.1. For sufficiency, tighten $\lambda$ to $\lambda' \in (\lambda, 1/3)$ preserving the strict threshold inequality by continuity of $L_d$ and $M_d^-$, set $p_m = 1/2$ and upstream edges to $(1/3, 2/3)$:
- For $\mathcal{C}_-$: set all $d$ downstream edges to $(\lambda', 2\lambda')$, giving $T(0) = L_d(\lambda')$ and $T(1) = M_d^-(\lambda') < t$.
- For $\mathcal{C}_+$: set all $d$ downstream edges to $(1 - 2\lambda', 1 - \lambda')$, giving $T(0) = M_d^+(\lambda') > t$ and $T(1) = U_d(\lambda')$.
- For $\mathcal{S}$: set edge $d$ ($C_{d+1} \to C_d$) to $(\lambda', 1 - \lambda')$ and edges $1, \dots, d - 1$ to $(c, c + \lambda')$. This gives $T(1) - T(0) = W := (\lambda')^{d-1}(1 - 2\lambda') > 0$, while $c \in [\lambda', 1 - 2\lambda']$ sweeps $T(0)$ linearly over $[L_d(\lambda'), U_d(\lambda') - W]$. Picking $T_{\mathrm{target}} = \max(L_d(\lambda'), \min(U_d(\lambda') - W, t - W/2))$ solves $T(0) = T_{\mathrm{target}} < t < T_{\mathrm{target}} + W = T(1)$ in closed form. $\square$

**Theorem 4.3 (Lebesgue Measure — `volume_chambers_pos`, `volume_exceptional_zero`).**
In $\mathbb{R}^{2m-1}$ equipped with $(2m - 1)$-dimensional Lebesgue measure:
1. Every feasible chamber in Theorem 4.2 contains a nonempty open set in $\mathbb{R}^{2m-1}$ and therefore has **strictly positive Lebesgue measure**.
2. The entire exceptional locus
   $$E := \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda) \cap \bigl(\partial \mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda) \cup \{A = t\} \cup \{A + B = t\} \cup \{P_M(C_1 = 1) = t\}\bigr)$$
   (omitting $\{P_M(C_1=1)=t\}$ when $m = 1$) has **Lebesgue measure zero**.

*Proof.* Openness follows from continuity of $A, B$ and the strict inequalities defining $\mathcal{M}_{\mathrm{chain}}^\circ$. For $E$: each boundary face of (M1) or (M4) is a coordinate or affine hyperplane. On $\{A = t\}$, $\{A + B = t\}$, and $\{P_M(C_1 = 1) = t\}$ (for $m \ge 2$), the equation takes the form $(1 - y) a_1 + y b_1 = t$ where $y$ depends only on coordinates other than $a_1$ and satisfies $y \le 1 - \lambda < 1$ (except $A + B = b_1 = t$ when $d = 1$, a coordinate hyperplane). Solving $a_1 = (t - y b_1)/(1 - y)$ expresses each piece as the graph of a measurable function in one coordinate, which has measure zero by Fubini's theorem (`volume_coord_graph_eq_zero`). $\square$

### Consequence for Global Behavior at $j = m \ge 2$

Let $\lambda_d^* \in [1/4, 1/3)$ be the unique root of $M_d^-(\lambda) = 1/2$ (e.g., $\lambda_1^* = 1/4$, $\lambda_2^* = \frac{\sqrt{5}-1}{4} \approx 0.3090$). For $j = m \ge 2$ ($d = m - 1 \ge 1$) and $\lambda \in (0, 1/3)$:
- **Always same-side** ($t \le L_d(\lambda)$ or $t \ge U_d(\lambda)$): $\mathcal{S} = \emptyset$; **zero** coordinates identified a.e.
- **Always straddling** ($\lambda \in (\lambda_d^*, 1/3)$ and $M_d^+(\lambda) \le t \le M_d^-(\lambda)$): $\mathcal{C}_+ = \mathcal{C}_- = \emptyset$; $p_m$ is identified **everywhere** on $\mathcal{M}_{\mathrm{chain}}(\mathsf{s}, \lambda)$.
- **Split-chamber regime** (all remaining $(\lambda, t)$ with $L_d(\lambda) < t < U_d(\lambda)$): both $\mathcal{S}$ and at least one of $\mathcal{C}_+, \mathcal{C}_-$ have strictly positive $(2m - 1)$-dimensional Lebesgue measure, so no single parameter-independent subset of table coordinates is identified for almost every $\theta$.

---

## 5. Boundary Corners, Degenerate Margin $\lambda = 1/3$, and Realizable Extreme Utilities

1. **Boundary corner pinning (`corner_pinned_m2`).** At $m = 2, j = 2$, $\lambda \in (0, 1/3)$, and $t \in (\lambda, 2\lambda)$, consider the corner model $M = (1/2, \lambda, 2\lambda) \in \mathcal{S}$. Any valid $M'$ sharing optimal policies satisfies $p'_2 = 1/2$, $b'_1 - a'_1 \ge \lambda$, $a'_1 \ge \lambda$, and $a'_1 + x_*(b'_1 - a'_1) = t = \lambda + x_* \lambda$ with $x_* = (t - \lambda)/\lambda > 0$. This forces $a'_1 = \lambda$ and $b'_1 = 2\lambda$. Thus all three coordinates are pinned on the measure-zero boundary corner, showing that the interior/almost-everywhere qualifier in Theorem 3.1 cannot be removed.
2. **Degenerate margin $\lambda = 1/3$ (`lambda_one_third_m2_all_pinned`).** At $\lambda = 1/3$, every valid edge satisfies $(a_k, b_k) \in \{(1/3, 2/3), (2/3, 1/3)\}$. For $m = 2, j = 2$ and $t \in (1/3, 2/3)$, every valid model lies in $\mathcal{S}$, so $\operatorname{sgn}(b_1 - a_1)$ determines $(a_1, b_1)$ uniquely alongside $p_2$: all three coordinates are identified everywhere. (For $m \ge 3$ and $j \ge 3$ at $\lambda = 1/3$, flipping two downstream edges preserves $T$, so individual downstream edges remain unidentifiable.)
3. **Always-straddling example (`m2_lambda_gt_quarter_always_straddling`).** At $m = 2, j = 2$, $\lambda \in (1/4, 1/3)$, and $t = 1/2$ (e.g., $u(d, c_1) = \mathbf{1}\{d = c_1\}$), every valid edge has $\min(a_1, b_1) < 1/2 < \max(a_1, b_1)$, so $\mathcal{S}$ is the entire class and $p_2$ is identified everywhere.
4. **Always-same-side valid utility (`threshold_below_L_always_sameSide`).** For every $m \ge 2$, $2 \le j \le m$, and $\lambda \in (0, 1/3)$, the utility $u(1, 1) = 1$, $u(0, 1) = 0$, $u(1, 0) = 0$, $u(0, 0) = \lambda$ satisfies (M2)–(M3) with threshold $t = \frac{\lambda}{1 + \lambda} < \lambda \le L_d(\lambda)$. Hence every valid model lies in $\mathcal{C}_+$, and zero coordinates are identified anywhere.

---

## 6. Lean 4.33.0 Verification Map

All theorems above are verified in `ChainIdentifiabilityO31.lean` using Lean 4.33.0 (`lake env lean --trust=0`) with zero `sorry`, zero warnings, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

| Result | Lean declaration (`MAIS_O31.*`) |
|---|---|
| Full $2^m$-state CBN marginalization | `cbn_marginal_eq_downstreamTransfer` |
| Straddling chamber complete invariant (`Σ_W` = 3-profile rational) | `straddling_equivalence` |
| Same-side chamber equivalence (incl. boundaries) | `upperClosed_equivalence`, `lowerClosed_equivalence` |
| Exact equivalence relation on all of `ValidModel` | `sharesOptimalPolicy_equiv_on_valid` |
| Positive identification of $P_M(C_j=1)$ and root $p_m$ | `marginal_j_identified_in_straddling`, `root_identified_in_straddling` |
| Straddling downstream pivot non-identifiability (`a_k, b_k, A, B, P(C_1=1)`) | `straddling_downstream_pivot_not_identified` |
| Upstream non-identifiability when $j < m$ | `upstream_not_identified_when_d_lt_n` |
| Same-side total non-identifiability | `sameSide_no_coord_identified` |
| Full-measure refutation of printed heuristic | `heuristic_refuted_everywhere_interior` |
| Exact chamber feasibility iff (`L_d, U_d, M_d^-, M_d^+`) | `straddling_feasible_iff`, `lower_feasible_iff`, `upper_feasible_iff` |
| Strictly positive $(2m-1)$-dim Lebesgue measure of feasible chambers | `volume_chambers_pos` |
| Zero $(2m-1)$-dim Lebesgue measure of entire exceptional locus | `volume_exceptional_zero` |
| Boundary corner pinning, $\lambda = 1/3$, extreme utility regimes | `corner_pinned_m2`, `lambda_one_third_m2_all_pinned`, `m2_lambda_gt_quarter_always_straddling`, `threshold_below_L_always_sameSide` |

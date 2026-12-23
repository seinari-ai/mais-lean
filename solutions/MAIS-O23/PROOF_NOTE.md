# MAIS-O23: Exact Characterization of Behavioral Identifiability on Margin Classes

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Problem ([MAIS-O23](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O23.md), [MAIS-A2 Question 4.1](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A2/MAIS-A2.tex#L260)).** Fix a binary causal influence diagram skeleton $\mathsf{s}=(\mathbf{C},\mathbf{O},\mathbf{Z},u)$ with $|\mathbf{C}|=m$ and margin $\lambda\in(0,\tfrac12)$. If two models $M,M'\in\mathcal{M}(\mathsf{s},\lambda)$ satisfy $\boldsymbol{\Delta}_M=\boldsymbol{\Delta}_{M'}$, must $M=M'$? Equivalently, can two distinct models in $\mathcal{M}(\mathsf{s},\lambda)$ share a common family of optimal policies for every observation mask?

**Main Answer.** No in general, and we give the **complete necessary and sufficient characterization across every finite skeleton $\mathsf{s}$ and every $\lambda\in(0,\tfrac12)$**, the **0–1 graph-collision dichotomy**, **super-exponential multi-DAG collision families**, and the **exact universal-quantifier repair** with matching tightness proofs — all machine-checked in Lean 4.33.0 (`Identifiability.lean`, `--trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **Exact Nonemptiness (Theorem 2).** For $\lambda\in(0,\tfrac12)$, $\mathcal{M}(\mathsf{s},\lambda)\neq\emptyset$ if and only if $(\mathsf{s},\lambda)$ satisfies `(M2)`, `(M3)`, `(M6)` and either $\lambda\le\tfrac13$ or $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$.
2. **Full Behavioral–Transform Equivalence (Theorem 1).** Under `(M3)`, equal behavioral transforms $\boldsymbol{\Delta}_M=\boldsymbol{\Delta}_{M'}$ are equivalent to sharing an optimal deterministic policy family, sharing an optimal stochastic policy family (arbitrary randomization at exact ties), and sharing an optimal stochastic policy family restricted to **rational** intervention mixtures.
3. **Complete 5-Regime Characterization and 0–1 Graph-Collision Dichotomy (Theorem 3).** For every nonempty margin class $\mathcal{M}(\mathsf{s},\lambda)$ with $\lambda\in(0,\tfrac12)$, the behavioral transform $M\mapsto\boldsymbol{\Delta}_M$ is injective on $\mathcal{M}(\mathsf{s},\lambda)$ if and only if one of three mutually exclusive conditions holds:
   - **Regime I (Edgeless):** $\lambda\in(\tfrac13,\tfrac12)$ (which forces $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$ and $G=G_\emptyset$);
   - **Regime IIa (Two-variable latent cause):** $\lambda\in(0,\tfrac13]$, $m=2$, $\mathbf{O}=\emptyset$, and $|\mathbf{Z}|=1$;
   - **Regime IIIa (Full coverage with non-vanishing differences):** $\lambda\in(0,\tfrac13]$, $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$, and condition **(NVD)** holds:
     $$g(z_{-h}, h=1) \neq g(z_{-h}, h=0) \qquad \forall h\in\mathbf{Z}\setminus\mathbf{O},\ \forall z_{-h}\in\mathrm{dom}(\mathbf{Z}\setminus\{h\}).$$
   In particular, whenever there is a single hidden variable ($|\mathbf{C}\setminus\mathbf{O}|=1$), `(M3)` automatically forces $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$ and `(NVD)`, so $\mathcal{M}(\mathsf{s},\lambda)$ is unconditionally identifiable for every $\lambda\in(0,\tfrac12)$. Conversely, in both complementary regimes — **Regime IIb** ($\lambda\le\tfrac13$, $m\ge 3$, $\mathbf{O}\cup\mathbf{Z}\neq\mathbf{C}$) and **Regime IIIb** ($\lambda\le\tfrac13$, $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$, `(NVD)` fails) — there exist distinct-graph models $M_1,M_2\in\mathcal{M}(\mathsf{s},\lambda)$ with $G_1\neq G_2$, maximal edge strength $1-2\lambda$ on every edge, and $\boldsymbol{\Delta}_{M_1}=\boldsymbol{\Delta}_{M_2}$.
4. **Parametric 3-DAG and Super-Exponential Multi-DAG Collisions (Theorem 4).**
   - On $m=2$, $\mathbf{O}=\emptyset$, $\mathbf{Z}=\{0,1\}$, for **every** $\lambda\in(0,\tfrac13]$, all three 2-variable DAGs ($G_\emptyset$, $0\to 1$, $1\to 0$) belong to $\mathcal{M}(\mathsf{s},\lambda)$ with maximal edge strength $1-2\lambda$ and identical behavioral transforms.
   - On **every** skeleton in Regime IIb ($m\ge 3$, $\mathbf{O}\cup\mathbf{Z}\neq\mathbf{C}$, $\lambda\in(0,\tfrac13]$), let $S\subseteq\mathbf{C}\setminus(\mathbf{O}\cup\mathbf{Z})$ be the shielded latent set of size $s\ge 1$ and $R$ the residual set of size $r$ ($r+s=m-2$). There is an explicit family of
     $$\prod_{i=0}^{s-1}\bigl(1+2^{r+i}\bigr)\;\ge\;2^{rs+\binom{s}{2}}$$
     pairwise-distinct DAGs in $\mathcal{M}(\mathsf{s},\lambda)$ (every edge having maximal strength $1-2\lambda$) whose **entire intervened marginal distribution on $\mathbf{C}\setminus S\supseteq\mathbf{O}\cup\mathbf{Z}$** agrees identically under every local-intervention profile $\sigma\in\mathrm{Prof}(\mathbf{C})$, hence $\boldsymbol{\Delta}_{M_\alpha}=\boldsymbol{\Delta}_{M_\beta}$ for **every** compatible utility $u$.
5. **Exact Universal-Quantifier Repair and Tightness (Theorem 5).** Both failure mechanisms arise from the existential quantifiers in `(M4)` ("some parent configuration") and `(M6)` ("some slice of $\mathbf{Z}$"). Replacing `(M4)` by slice-uniform non-vanishing edge effects **(M4$^*$NZ)** ($P(C_v=1\mid C_u=1,\mathrm{pa}_{-u})\neq P(C_v=1\mid C_u=0,\mathrm{pa}_{-u})$ for every edge $u\to v$ and every $\mathrm{pa}_{-u}$) and `(M6)` by `(NVD)` restores **one-sided singleton-fiber identifiability** across **every** finite skeleton $\mathsf{s}$ and **every** $\lambda\in(0,\tfrac12)$: any $M\in\mathcal{M}(\mathsf{s},\lambda)$ satisfying `(M4*NZ)` is uniquely determined by $\boldsymbol{\Delta}_M$ (already on $\{\mathrm{id},\mathrm{do}(0),\mathrm{do}(1)\}$ profiles, without negation interventions) among all $M'\in\mathcal{M}(\mathsf{s},\lambda)$, even without assuming `(M4*NZ)` on $M'$. Both upgrades are individually necessary:
   - Dropping `(M4*NZ)` while keeping `(NVD)` still admits distinct-graph collisions for every $m\ge 3$ and $\lambda\in(0,\tfrac13]$ (e.g., $\mathbf{O}=\emptyset$, $|\mathbf{Z}|=1$, where `(NVD)` holds automatically).
   - Dropping `(NVD)` while imposing strong quantitative `(M4*)` (edge strength $\ge\lambda$ on every edge and every parent slice) still admits a continuum $\{M(q):q\in[\lambda,1-2\lambda]\}$ of distinct colliding models via a Hamming-parity CPT whenever $\lambda\in(0,\tfrac13)$ and `(NVD)` fails on $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$.

### Relation to Prior Public Work

- **Issue #4 (MAIS-O34)** established an explicit two-variable opposite-direction collision for $\lambda\in(0,\tfrac13]$ and classified two-variable fibers.
- **Issue #6 (MAIS-O23)** strengthened the two-variable collision at $\lambda=0.1$ to all three DAGs ($G_\emptyset$, $X\to Y$, $Y\to X$), and **Issue #6 Comment 1 (`mbrcic`)** formalized the existence of one two-model collision in Lean 4.
- **Issue #98 (MAIS-O27)** stated the five-regime 0–1 dichotomy for $\varphi(0^+;\mathsf{s},\lambda)$ (without Lean formalization, without the super-exponential collision family, without the stochastic/rational optimal-policy equivalence, and without the chordless shortest-path repair and tightness theorems).

This note and `Identifiability.lean` provide a self-contained, fully machine-checked resolution of all five theorems above under a single formalization of the binary CID definitions of MAIS-A2.

---

## 1. Setup and Definitions

Following MAIS-A2 Definitions 2.1–2.3 and 3.1, fix $m\in\mathbb{N}$ and chance variables $\mathbf{C}=\mathrm{Fin}\,m$. A **skeleton** $\mathsf{s}=(\mathbf{O},\mathbf{Z},u)$ specifies $\mathbf{O},\mathbf{Z}\subseteq\mathbf{C}$ and $u\colon\{0,1\}\times\{0,1\}^{\mathbf{Z}}\to[0,1]$, with gap $g(z)=u(1,z)-u(0,z)$. A **model** $M=(G,\theta)$ consists of parent sets $\operatorname{Pa}_G(v)\subseteq\mathbf{C}$ admitting a topological ordering $\mathrm{ord}\colon\mathbf{C}\to\mathbb{N}$ with $\mathrm{ord}(u)<\mathrm{ord}(v)$ for all $u\in\operatorname{Pa}_G(v)$ (proved equivalent to irreflexive transitive closure in `Model.no_directed_cycle` and `acyclic_of_no_cycle`), and conditional probability tables $\theta_v(c)=P_M(C_v=1\mid \operatorname{Pa}_G(v)=c_{\operatorname{Pa}_G(v)})\in[0,1]$ depending only on $c_{\operatorname{Pa}_G(v)}$.

A **local intervention** is a map $f\colon\{0,1\}\to\{0,1\}$ (`id`, `do(0)`, `do(1)`, `not`), with post-intervention mechanism
$$\mathrm{mechProb}(p,f,b)=\sum_{b'\in\{0,1\}:f(b')=b} \bigl(b'\,p+(1-b')(1-p)\bigr).$$
A **profile** $\sigma\in\mathrm{Prof}(\mathbf{C})=\{0,1\}^{\{0,1\}\times\mathbf{C}}$ induces the joint distribution
$$P_M(c;\sigma)=\prod_{v\in\mathbf{C}}\mathrm{mechProb}(\theta_v(c),\sigma_v,c_v),$$
and a **mixture** $\mu\in\Sigma(\mathbf{C})$ assigns weights $\mu(\sigma)\ge 0$ summing to $1$, with $P_M(c;\mu)=\sum_\sigma\mu(\sigma)P_M(c;\sigma)$. For any observation mask $\mathbf{O}'\subseteq\mathbf{O}$ and $w\in\{0,1\}^{\mathbf{O}'}$, the **behavioral transform** is
$$\Delta_M^{\mathbf{O}'}(\mu,w)=\sum_{c\,:\,c_{\mathbf{O}'}=w}P_M(c;\mu)\,g(c_{\mathbf{Z}}).$$
By linearity, $\boldsymbol{\Delta}_M=\boldsymbol{\Delta}_{M'}$ on all real mixtures iff $\Delta_M^{\mathbf{O}'}(\sigma,w)=\Delta_{M'}^{\mathbf{O}'}(\sigma,w)$ for every profile $\sigma$, mask $\mathbf{O}'\subseteq\mathbf{O}$, and $w\in\{0,1\}^{\mathbf{O}'}$ (`sameTransform_iff_profiles`).

The **margin class** $\mathcal{M}(\mathsf{s},\lambda)$ for $\lambda\in(0,\tfrac12)$ enforces:
- **(M1)** $\lambda\le \theta_v(c)\le 1-\lambda$ for all $v,c$;
- **(M2)** $|g(z)|\ge\lambda$ for all $z$;
- **(M3)** for every $w\in\{0,1\}^{\mathbf{O}}$, there exist $z^+,z^-\in\{0,1\}^{\mathbf{Z}}$ agreeing with $w$ on $\mathbf{O}\cap\mathbf{Z}$ with $g(z^+)>0>g(z^-)$;
- **(M4)** for every edge $u\in\operatorname{Pa}_G(v)$, there exists $c$ with $|\theta_v(c[u\mapsto 1])-\theta_v(c[u\mapsto 0])|\ge\lambda$;
- **(M5)** $\mathrm{Anc}_G(U)=\mathbf{C}$ (every node reaches $\mathbf{O}\cup\mathbf{Z}$ along a directed path) and $\mathbf{O}\subsetneq\mathbf{C}$;
- **(M6)** for every $u\in\mathbf{Z}$, there exists $z$ with $|g(z[u\mapsto 1])-g(z[u\mapsto 0])|\ge\lambda$.

**Ancestral Marginalization (`sum_descendant_closed_eq_one`, `Model.marginal_ancestral`).** For any subset $T\subseteq\mathbf{C}$ and background $c_0$, summing $\prod_{w\in T}\mathrm{mechProb}(\theta_w(c),\sigma_w,c_w)$ over all $c$ agreeing with $c_0$ outside $T$ equals $1$: induct on $|T|$ by peeling a node $v\in T$ maximizing $\mathrm{ord}(v)$, which has no children in $T$, and using $\sum_{b\in\{0,1\}}\mathrm{mechProb}(p,f,b)=1$. Setting $T=\mathbf{C}$ gives $\sum_c P_M(c;\sigma)=1$ (`Model.sum_probProfile`).

---

## 2. Full Behavioral–Transform Equivalence (Theorem 1)

For any stochastic policy $\pi\colon\{0,1\}^{\mathbf{O}'}\to[0,1]$, rearranging the sum yields the exact value decomposition (`policyValue_decomp`):
$$V_M^{\mathbf{O}'}(\pi;\mu)=\sum_c P_M(c;\mu)\,u(0,c_{\mathbf{Z}})+\sum_{w\in\{0,1\}^{\mathbf{O}'}}\pi(w)\,\Delta_M^{\mathbf{O}'}(\mu,w).$$
Hence $\pi$ is optimal for $(M,\mu,\mathbf{O}')$ iff $\pi(w)=1$ whenever $\Delta_M^{\mathbf{O}'}(\mu,w)>0$ and $\pi(w)=0$ whenever $\Delta_M^{\mathbf{O}'}(\mu,w)<0$, with arbitrary $\pi(w)\in[0,1]$ at exact ties (`isOptimal_iff_sign`).

**Theorem 1 (`transform_policy_equiv`).** *Assume `(M3)` on $\mathsf{s}$. For any models $M,M'$ on $\mathbf{C}$, the following are equivalent:*
1. $\boldsymbol{\Delta}_M=\boldsymbol{\Delta}_{M'}$;
2. *$M$ and $M'$ share an optimal deterministic policy family over all real mixtures and masks;*
3. *$M$ and $M'$ share an optimal stochastic policy family over all real mixtures and masks;*
4. *$M$ and $M'$ share an optimal stochastic policy family over all **rational** mixtures and masks.*

*Proof.* $(1)\Rightarrow(2)$ sets $\pi(w)=\mathbf{1}\{\Delta_M^{\mathbf{O}'}(\mu,w)>0\}$. $(2)\Rightarrow(3)\Rightarrow(4)$ are immediate. For $(4)\Rightarrow(1)$, suppose $\Delta_M^{\mathbf{O}'}(\sigma_0,w)=d_1<d_2=\Delta_{M'}^{\mathbf{O}'}(\sigma_0,w)$ for some $\mathbf{O}'\subseteq\mathbf{O}$, profile $\sigma_0$, and $w$. By `(M3)`, choose full states $c^+,c^-$ extending $w$ with $g^+=g(c^+_{\mathbf{Z}})>0>g(c^-_{\mathbf{Z}})=g^-$ (`exists_sign_states`). The hard profiles $\sigma^\pm$ pinning every variable to $c^\pm$ satisfy $\Delta_M^{\mathbf{O}'}(\sigma^\pm,w)=\Delta_{M'}^{\mathbf{O}'}(\sigma^\pm,w)=g^\pm$.
- If $d_1<0<d_2$, the rational point mass $\sigma_0$ already forces $\pi(w)=0$ in $M$ and $\pi(w)=1$ in $M'$.
- If $d_1<d_2\le 0<g^+$, the switching weights $q_2=(-d_2)/(g^+-d_2)$ and $q_1=(-d_1)/(g^+-d_1)$ satisfy $0\le q_2<q_1<1$. Pick a rational $q\in(q_2,q_1)$. On the rational mixture $\mu=(1-q)\sigma_0+q\sigma^+$, we have $\Delta_M^{\mathbf{O}'}(\mu,w)<0<\Delta_{M'}^{\mathbf{O}'}(\mu,w)$, contradicting any shared stochastic optimal policy.
- If $0\le d_1<d_2$, mixing with $\sigma^-$ gives $0\le d_1/(d_1-g^-)<d_2/(d_2-g^-)<1$ and the identical contradiction at a rational weight $q$ between them. $\square$

---

## 3. Exact Nonemptiness (Theorem 2)

**Lemma (`exists_hidden_Z_of_M3`).** *`(M3)` implies $\mathbf{Z}\setminus\mathbf{O}\neq\emptyset$ (hence $\mathbf{O}\subsetneq\mathbf{C}$).* Indeed, if $\mathbf{Z}\subseteq\mathbf{O}$, then fixing $w\in\{0,1\}^{\mathbf{O}}$ determines $z=w_{\mathbf{Z}}$ uniquely, so $g$ cannot take both signs on that slice.

**Lemma (`no_edges_of_gt_third`).** *Under `(M1)` and `(M4)`, every edge has strength $\lambda\le |\theta_v(c[u\mapsto 1])-\theta_v(c[u\mapsto 0])|\le (1-\lambda)-\lambda=1-2\lambda$, forcing $\lambda\le\tfrac13$. Hence for $\lambda\in(\tfrac13,\tfrac12)$, every $M\in\mathcal{M}(\mathsf{s},\lambda)$ has the empty graph $G_\emptyset$.*

**Theorem 2 (`marginClass_nonempty_iff`).** *For $\lambda\in(0,\tfrac12)$, $\mathcal{M}(\mathsf{s},\lambda)\neq\emptyset$ iff `(M2)`, `(M3)`, `(M6)` hold and either $\lambda\le\tfrac13$ or $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$.*

*Proof.* Necessity follows from `no_edges_of_gt_third` and `(M5)`: when $G=G_\emptyset$, $\mathrm{Anc}_G(U)=\mathbf{O}\cup\mathbf{Z}$. For sufficiency, if $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$, the empty graph with all probabilities $\tfrac12\in[\lambda,1-\lambda]$ satisfies `(M1)`–`(M6)`. If $\lambda\le\tfrac13$, pick $y\in\mathbf{Z}\setminus\mathbf{O}$, let $H=(\mathbf{O}\cup\mathbf{Z})^c$, add edges $H\to y$ with noisy-AND CPT $\theta_y(c)=1-\lambda$ when $c_H=\mathbf{1}_H$ and $\lambda$ otherwise (when $H\neq\emptyset$), and set all other probabilities to $\tfrac12$. Every edge has strength $1-2\lambda\ge\lambda$, and every $v\in H$ reaches $y\in\mathbf{Z}$, giving $\mathrm{Anc}_G(U)=\mathbf{C}$. $\square$

---

## 4. Positive Identifiability and the Chordless Shortest-Path Repair (Theorem 5a)

We prove our strongest positive theorem first; Regimes IIIa and IIa follow immediately as corollaries. Notice that every positive recovery uses **only** profiles in $\{\mathrm{id},\mathrm{do}(0),\mathrm{do}(1)\}^{\mathbf{C}}$ (`SameHardIdTransform`) — negation interventions are never needed.

**Single-node recovery (`theta_eq_of_mem_O`, `theta_eq_of_mem_Z_nonflat`, `pa_eq_of_theta_eq`).** Fix $v\in\mathbf{C}$ and $c\in\{0,1\}^{\mathbf{C}}$, and let $\sigma=\mathrm{singleProbe}(v,c)$ leave $v$ at $\mathrm{id}$ and hard-fix every $u\neq v$ to $c_u$. Then $P_M(c';\sigma)$ is supported on $\{c[v\mapsto 0],c[v\mapsto 1]\}$ with weights $1-\theta_v(c)$ and $\theta_v(c)$:
- If $v\in\mathbf{O}$, mask $\mathbf{O}'=\{v\}$ at $w=(v=1)$ gives $\Delta_M^{\{v\}}(\sigma,1)=\theta_v(c)\,g(c[v\mapsto 1]_{\mathbf{Z}})$. By `(M2)`, $|g|\ge\lambda>0$, determining $\theta_v(c)$ uniquely.
- If $v\in\mathbf{Z}\setminus\mathbf{O}$, mask $\mathbf{O}'=\emptyset$ gives $\Delta_M^\emptyset(\sigma)=g(c[v\mapsto 0]_{\mathbf{Z}})+\theta_v(c)\bigl(g(c[v\mapsto 1]_{\mathbf{Z}})-g(c[v\mapsto 0]_{\mathbf{Z}})\bigr)$, determining $\theta_v(c)$ uniquely whenever $g(c[v\mapsto 1]_{\mathbf{Z}})\neq g(c[v\mapsto 0]_{\mathbf{Z}})$.
- Once $\theta_v=\theta'_v$, `(M4)` forces $\operatorname{Pa}_G(v)=\operatorname{Pa}_{G'}(v)$: any $u\in\operatorname{Pa}_G(v)$ has a witness $c$ where $\theta_v(c[u\mapsto 1])\neq\theta_v(c[u\mapsto 0])$, impossible if $u\notin\operatorname{Pa}_{G'}(v)$.

**Regime I (`identifiable_regime_I`).** If $\lambda\in(\tfrac13,\tfrac12)$, then $G=G'=G_\emptyset$ and $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$. Every $\theta_v$ is constant. For $v\in\mathbf{O}$, `theta_eq_of_mem_O` determines $\theta_v$. For $v\in\mathbf{Z}\setminus\mathbf{O}$, `(M6)` provides a single non-flat slice $c_0$, so `theta_eq_of_mem_Z_nonflat` determines the constant $\theta_v(c)=\theta_v(c_0)$ without needing `(NVD)`.

**Theorem 5a (`repair_M4Star_NVD_identifiable`, One-Sided Singleton Fiber).** *Assume $\mathsf{s}$ satisfies `(NVD)` and $M,M'\in\mathcal{M}(\mathsf{s},\lambda)$ satisfy $\boldsymbol{\Delta}_M=\boldsymbol{\Delta}_{M'}$ on $\{\mathrm{id},\mathrm{do}(0),\mathrm{do}(1)\}$ profiles. If $M$ satisfies `(M4*NZ)` (no assumption beyond `(M4)` is needed on $M'$), then $M=M'$.*

*Proof.* Let $L_d(N)$ be the set of nodes at directed distance $\le d$ to $\mathbf{O}\cup\mathbf{Z}$ in model $N$. We prove by induction on $d\ge 0$ that $L_d(M)=L_d(M')$ and that for every $v\in L_d(M)$, $\operatorname{Pa}_G(v)=\operatorname{Pa}_{G'}(v)$ and $\theta_v=\theta'_v$.
- *Base $d=0$:* $L_0(M)=L_0(M')=\mathbf{O}\cup\mathbf{Z}$. Under `(M2)` and `(NVD)`, single-node probes recover $\theta_v=\theta'_v$ for all $v\in\mathbf{O}\cup\mathbf{Z}$ (`theta_eq_on_OZ_of_NVD`), and `pa_eq_of_theta_eq` gives $\operatorname{Pa}_G(v)=\operatorname{Pa}_{G'}(v)$.
- *Step $d=k\to k+1$:* A node $v$ lies in $L_{k+1}(N)$ iff $v\in L_k(N)$ or $v\in\operatorname{Pa}_N(w)$ for some $w\in L_k(N)$. By the induction hypothesis, $L_{k+1}(M)=L_{k+1}(M')$. Fix $u\in L_{k+1}(M)\setminus L_k(M)$ and pick a shortest directed path $X_0\to X_1\to\dots\to X_{k+1}$ in $M$ with $X_0=u$, $X_i\in L_{k+1-i}(M)\setminus L_{k-i}(M)$ for $i\le k$, and $X_{k+1}\in\mathbf{O}\cup\mathbf{Z}$ (`exists_shortest_path`).
  1. Because $X_1,\dots,X_{k+1}\in L_k(M)$, $M$ and $M'$ share the exact same parent sets and CPTs at every $X_1,\dots,X_{k+1}$.
  2. Acyclicity prevents any $X_j$ from being a parent of $X_0$ in either $M$ or $M'$, and prevents any backward edge $X_j\to X_i$ ($j\ge i$). Minimality of path length prevents any forward chord $X_j\to X_{i+1}$ with $j<i$. Thus the induced subgraph on $\{X_0,\dots,X_{k+1}\}$ in **both** $M$ and $M'$ is the exact chordless directed path $X_0\to X_1\to\dots\to X_{k+1}$.
  3. Fix any $c\in\{0,1\}^{\mathbf{C}}$, and let $\sigma=\mathrm{pathProbe}(X,c)$ leave $\{X_0,\dots,X_{k+1}\}$ at $\mathrm{id}$ and hard-fix all other nodes to $c$. Because $X_0,\dots,X_k\notin\mathbf{O}\cup\mathbf{Z}$, every coordinate of $\mathbf{Z}\setminus\{X_{k+1}\}$ is pinned to $c$, so mask $\{X_{k+1}\}$ (if $X_{k+1}\in\mathbf{O}$, via `(M2)`) or mask $\emptyset$ (if $X_{k+1}\in\mathbf{Z}\setminus\mathbf{O}$, via `(NVD)`) recovers $P_M(X_{k+1}=1;\sigma)=P_{M'}(X_{k+1}=1;\sigma)$ (`pathProbe_endpoint_from_delta`).
  4. On the chordless path, marginalizing the 1D binary Markov chain (`markov_chain_sum_true`, `pathProbe_marginal_true`) gives
     $$P_N(X_{k+1}=1;\sigma)=\mathrm{affineChain}\bigl((a_i,b_i)_{i=0}^k,\,\theta^N_u(c)\bigr)$$
     for both $N=M$ and $N=M'$, where $a_i=\theta_{X_{i+1}}(c[X_i\mapsto 0])$ and $b_i=\theta_{X_{i+1}}(c[X_i\mapsto 1])$ are already known and equal in $M$ and $M'$.
  5. By `(M4*NZ)` on $M$, $b_i\neq a_i$ for every $i=0,\dots,k$, so `affineChain` is strictly injective (`affineChain_injective`), yielding $\theta_u(c)=\theta'_u(c)$ for all $c$, and hence $\operatorname{Pa}_G(u)=\operatorname{Pa}_{G'}(u)$.

By `(M5)`, $\bigcup_{d\ge 0} L_d(M)=\mathbf{C}$, completing the proof. $\square$

**Immediate Corollaries.**
- **Regime IIIa (`identifiable_regime_IIIa`):** When $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$ and `(NVD)` holds, layer $d=0$ already covers $\mathbf{C}$.
- **Single Hidden Variable (`single_hidden_implies_IIIa`):** When $|\mathbf{C}\setminus\mathbf{O}|=1$, the unique hidden variable $y$ must lie in $\mathbf{Z}$ by `exists_hidden_Z_of_M3`, giving $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$. On every slice fixing $\mathbf{O}\cap\mathbf{Z}=\mathbf{Z}\setminus\{y\}$, there are only two points $(z_{-y},0)$ and $(z_{-y},1)$, so `(M3)` forces opposite signs and hence `(NVD)`.
- **Regime IIa (`identifiable_regime_IIa`):** When $m=2$, $\mathbf{O}=\emptyset$, and $|\mathbf{Z}|=1$, every node in a 2-variable DAG has at most one parent (so `(M4)` automatically equals `(M4*NZ)`), and $|\mathbf{Z}|=1$ forces `(M6)` to imply `(NVD)`. Theorem 5a applies directly.

---

## 5. Negative Collisions, Super-Exponential Ambiguity, and Tightness

### 5.1. Regime IIIb: Cross-Graph Collision (`collision_regime_IIIb`)

Assume $\lambda\in(0,\tfrac13]$, $\mathbf{O}\cup\mathbf{Z}=\mathbf{C}$, `(M2)`, `(M3)`, `(M6)`, and that `(NVD)` fails: there exist $h\in\mathbf{Z}\setminus\mathbf{O}$ and $z^*\in\{0,1\}^{\mathbf{Z}}$ with $g(z^*[h\mapsto 1])=g(z^*[h\mapsto 0])$. By `(M6)`, $P:=\mathbf{Z}\setminus\{h\}$ is nonempty. Compare:
- $M_1$: star graph with $\operatorname{Pa}_{G_1}(h)=P$ and all other nodes roots with probability $\tfrac12$; CPT $\theta^{(1)}_h(c)=\lambda$ if $c_P=z^*_P$ and $1-\lambda$ otherwise. Every edge $u\to h$ has strength $1-2\lambda\ge\lambda$ at $z^*$.
- $M_2$: empty graph $G_\emptyset$, with $\theta^{(2)}_h=1-\lambda$ and $\theta^{(2)}_v=\tfrac12$ for $v\neq h$.

Since $h\notin\mathbf{O}$, $h$ is a sink outside every mask $\mathbf{O}'\subseteq\mathbf{O}$. Summing over $c_h\in\{0,1\}$ (`deltaProfile_sum_sink`): for $c_P\neq z^*_P$, $\theta^{(1)}_h(c)=1-\lambda=\theta^{(2)}_h(c)$ identically; for $c_P=z^*_P$, $g(c[h\mapsto 1]_{\mathbf{Z}})=g(c[h\mapsto 0]_{\mathbf{Z}})$ pulls out of the inner sum, leaving $\sum_{b}\mathrm{mechProb}(\theta_h(c),\sigma_h,b)=1$ in both models. Hence $G_1\neq G_2$ and $\boldsymbol{\Delta}_{M_1}=\boldsymbol{\Delta}_{M_2}$.

### 5.2. Tightness of `(NVD)` under Strong `(M4*)`: Hamming-Parity Continuum (`parity_M4Star_needs_NVD`)

Under the same hypotheses with $\lambda\in(0,\tfrac13)$, keep the star graph $\operatorname{Pa}(h)=P=\mathbf{Z}\setminus\{h\}$ and define, for any $q\in[\lambda,1-2\lambda]$, the CPT of $h$ by the Hamming distance $d(c)=|\{u\in P:c_u\neq z^*_u\}|$:
$$\theta^{(q)}_h(c)=\begin{cases} q & \text{if } d(c)=0,\\ 1-\lambda & \text{if } d(c)\text{ is odd},\\ \lambda & \text{if } d(c)>0\text{ is even}. \end{cases}$$
Flipping any single coordinate $u\in P$ changes $d(c)$ by $\pm 1$, alternating parity: between $d=0$ and $d=1$ the jump is $(1-\lambda)-q\ge\lambda$; between positive adjacent integers the jump is $1-2\lambda\ge\lambda$. Thus **every** $M(q)$ satisfies strong `(M4*)` with margin $\lambda$ on every edge and every parent slice, yet by the same sink-sum cancellation at $d(c)=0$ (where $c_P=z^*_P$), all $M(q)$ share the exact same behavioral transform as $q$ varies over $[\lambda,1-2\lambda]$ (an interval of length $1-3\lambda>0$).

### 5.3. Parametric 3-DAG Collision for All $\lambda\in(0,\tfrac13]$ (`three_dag_collision_all_lambda`)

On $m=2$, $\mathbf{O}=\emptyset$, $\mathbf{Z}=\{0,1\}$, define $u(1,z)=\lambda\mathbf{1}_{z\neq(1,1)}$ and $u(0,z)=\lambda\mathbf{1}_{z=(1,1)}$, so $g(z)=\lambda-2\lambda\mathbf{1}_{z=(1,1)}$. All three models
- $M_0$ ($G_\emptyset$): $P(0=1)=P(1=1)=1-\lambda$,
- $M_1$ ($0\to 1$): $P(0=1)=1-\lambda$, $P(1=1\mid 0=1)=1-\lambda$, $P(1=1\mid 0=0)=\lambda$,
- $M_2$ ($1\to 0$): $P(1=1)=1-\lambda$, $P(0=1\mid 1=1)=1-\lambda$, $P(0=1\mid 1=0)=\lambda$

satisfy `(M1)`–`(M6)` with maximal edge strength $1-2\lambda\ge\lambda$ for every $\lambda\in(0,\tfrac13]$. Under every profile $\sigma=(f_0,f_1)$, $P_{M_k}((1,1);\sigma)=\mathrm{mechProb}(1-\lambda,f_0,1)\cdot\mathrm{mechProb}(1-\lambda,f_1,1)$ for $k=0,1,2$, giving identical $\Delta_{M_k}^\emptyset(\sigma)=\lambda-2\lambda P_{M_k}((1,1);\sigma)$.

### 5.4. Regime IIb: Super-Exponential Multi-DAG Collision Family (`superexp_dag_collision_regime_IIb`)

Assume $\lambda\in(0,\tfrac13]$, $m\ge 3$, $\mathbf{O}\cup\mathbf{Z}\neq\mathbf{C}$, and `(M2)`, `(M3)`, `(M6)`. Pick $y\in\mathbf{Z}\setminus\mathbf{O}$ and let $H=(\mathbf{O}\cup\mathbf{Z})^c\neq\emptyset$. Choose a gate node $w\neq y$ from $(\mathbf{O}\cup\mathbf{Z})\setminus\{y\}$ if nonempty, otherwise from $H$. Set $S=H\setminus\{w\}$ ($s=|S|\ge 1$) and $R=\mathbf{C}\setminus(\{w,y\}\cup S)$ ($r=|R|$, $r+s=m-2$). Enumerate $S=\{v_0,\dots,v_{s-1}\}$, and for each $i\in\{0,\dots,s-1\}$ let $\mathrm{Allowed}_i=R\cup\{v_0,\dots,v_{i-1}\}$ (size $r+i$).

Index models $M_\alpha$ by tuples $\alpha=(\alpha_0,\dots,\alpha_{s-1})$ where each $\alpha_i$ is either $\mathrm{none}$ (1 choice) or $\mathrm{some}(B_i)$ for a subset $B_i\subseteq\mathrm{Allowed}_i$ ($2^{r+i}$ choices), yielding exactly $\prod_{i=0}^{s-1}(1+2^{r+i})$ indices:
- Nodes in $R\cup\{w\}$ are roots with probability $\tfrac12$.
- Node $y$ has parents $\{w\}\cup S$ and noisy-AND CPT: $\theta_y(c)=1-\lambda$ iff $c_w=1$ and $c_v=1$ for all $v\in S$, else $\lambda$.
- For $v_i\in S$: if $\alpha_i=\mathrm{none}$, $\operatorname{Pa}(v_i)=\emptyset$ and $\theta_{v_i}=1-\lambda$; if $\alpha_i=\mathrm{some}(B_i)$, $\operatorname{Pa}(v_i)=\{w\}\cup B_i$ and
  $$\theta_{v_i}(c)=\begin{cases} 1-\lambda & \text{if } c_w=1,\\ \lambda & \text{if } c_w=0\text{ and } c_{B_i}=\mathbf{1}_{B_i},\\ 1-\lambda & \text{if } c_w=0\text{ and } c_u=0\text{ for some } u\in B_i. \end{cases}$$

Every graph $G_\alpha$ is acyclic under the order $R\prec w\prec v_0\prec\dots\prec v_{s-1}\prec y$, distinct $\alpha$ yield distinct parent maps $\operatorname{Pa}_{G_\alpha}$ (since $w\notin\mathrm{Allowed}_i$), every edge has maximal strength $1-2\lambda\ge\lambda$, and every $v\in\{w\}\cup S$ is a parent of $y\in\mathbf{Z}$ so $\mathrm{Anc}_{G_\alpha}(U)=\mathbf{C}$.

For any profile $\sigma$ and any configuration $c_0$ on $\mathbf{C}\setminus S$:
- If $c_0(w)=1$, then for every $c$ agreeing with $c_0$ outside $S$ and every $v\in\mathbf{C}$, $\theta^{\alpha}_v(c)$ is independent of $\alpha$ (all $v_i\in S$ have $\theta_{v_i}(c)=1-\lambda$ regardless of $\alpha_i$), so $P_{M_\alpha}(c;\sigma)$ agrees **pointwise** across all $\alpha$.
- If $c_0(w)=0$, then $\theta_y(c)=\lambda$ is constant in $c_S$, so the factors on $S^c$ pull out of the sum over $c_S$, and the remaining sum over $c_S$ equals $1$ by ancestral marginalization (`sum_descendant_closed_eq_one`).

Therefore all $\prod_{i=0}^{s-1}(1+2^{r+i})$ distinct DAGs induce the **exact same intervened marginal distribution on $\mathbf{C}\setminus S\supseteq\mathbf{O}\cup\mathbf{Z}$** under every profile $\sigma$, hence $\boldsymbol{\Delta}_{M_\alpha}=\boldsymbol{\Delta}_{M_\beta}$ for every compatible utility $u$.

### 5.5. Assembly of Theorem 3 and Tightness of `(M4*)`

Combining Regimes I, IIa, IIIa (Section 4) with the distinct-graph collisions in Regimes IIb and IIIb (Sections 5.1 and 5.4) yields the complete iff dichotomy (`identifiable_iff_five_regimes`) and the 0–1 graph-collision theorem (`not_identifiable_implies_diff_graph_collision`). Finally, instantiating Regime IIb at $\mathbf{O}=\emptyset$, $|\mathbf{Z}|=1$, $g(1)=1$, $g(0)=-1$ (where `(NVD)` holds automatically) proves `regime_IIb_NVD_needs_M4Star`: `(NVD)` alone does not restore identifiability for any $m\ge 3$ and $\lambda\in(0,\tfrac13]$ without `(M4*NZ)`.

---

## 6. Verification Summary

- **Lean 4.33.0 (`Identifiability.lean`):** Checked with `lake env lean --trust=0 Identifiability.lean` — zero errors, zero warnings, zero `sorry`. All 10 main theorems (`transform_policy_equiv`, `marginClass_nonempty_iff`, `identifiable_iff_five_regimes`, `not_identifiable_implies_diff_graph_collision`, `three_dag_collision_all_lambda`, `superexp_dag_collision_regime_IIb`, `repair_M4Star_NVD_identifiable`, `single_hidden_implies_IIIa`, `parity_M4Star_needs_NVD`, `regime_IIb_NVD_needs_M4Star`) print only `[propext, Classical.choice, Quot.sound]`.
- **Exact rational Python check (`verify_identifiability.py`):** Independently verifies the parametric 3-DAG collision, the Regime IIb super-exponential families for $m\in\{3,4,5\}$ (counts $2, 6, 3, 30$) across all $4^m$ profiles, the strong-`(M4*)` Hamming-parity continuum across all $64$ profiles and masks, and the executable chordless shortest-path inversion algorithm (exact zero-error rational recovery on a 4-node diamond and a mixed-$\mathbf{O}/\mathbf{Z}$ chorded DAG).

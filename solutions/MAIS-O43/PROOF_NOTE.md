# The Sparse-Autoencoder Recovery–Merging Phase Diagram (MAIS-O43)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

**Answer to [Problem 5.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A3/MAIS-A3.tex#L343).** Across the 165 prescribed cells, **0 of 3,300** fitted dictionaries recovered all 256 features, **0** had a merge and **104** had at least one split. These are endpoint frequencies for Adam on one dictionary and one data pair per nesting level. We certify the event labels using the population Lasso definition of liveness. Global minimization at positive penalty is open; for this particular true dictionary the reconstruction error can actually be zero on the whole population support.

## 1. The measured surface

Every cell contains 20 fits. Each event fraction counts **runs**, so a run with three split features contributes one event. A split feature is counted once per run even if three atoms match it. “Best coverage” is the largest matching in any run; the residual column uses the encoder mask and the coefficient and dot constraints in Definition 4.2.

| Width | Runs | Full recovery | Any merge | Any split | Split features | Best coverage | Min residual |
|---:|---:|---:|---:|---:|---:|---:|---:|
|128|1,100|0|0|0|0|0/256|0.405223|
|256|1,100|0|0|17|17|11/256|0.221964|
|512|1,100|0|0|87|93|17/256|0.188975|

**Split counts out of 20.** Each entry lists the five numerators in increasing penalty order: 0.0001, 0.0003, 0.001, 0.003, 0.01. Full recovery and merging are zero throughout. Both peaks, at width 512, penalty 0.0003 and nesting 0.8 or 1.0, are 7/20 = 0.35 with bootstrap interval [0.15, 0.55].

| Nesting γ | M = 128 | M = 256 | M = 512 |
|---:|---:|---:|---:|
| 0.0 | 0, 0, 0, 0, 0 | 0, 0, 1, 0, 0 | 0, 1, 1, 0, 0 |
| 0.1 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 0, 3, 5, 0, 0 |
| 0.2 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 0, 1, 4, 0, 0 |
| 0.3 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 0, 3, 1, 0, 0 |
| 0.4 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 0, 3, 1, 0, 0 |
| 0.5 | 0, 0, 0, 0, 0 | 0, 0, 0, 1, 0 | 0, 3, 5, 0, 0 |
| 0.6 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 0, 3, 2, 2, 0 |
| 0.7 | 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0 | 1, 4, 1, 1, 0 |
| 0.8 | 0, 0, 0, 0, 0 | 0, 2, 3, 0, 0 | 4, 7, 2, 5, 0 |
| 0.9 | 0, 0, 0, 0, 0 | 0, 2, 3, 0, 0 | 1, 3, 0, 0, 0 |
| 1.0 | 0, 0, 0, 0, 0 | 0, 3, 2, 0, 0 | 4, 7, 3, 6, 0 |

[All 165 cells with intervals](data/canonical_165cells_fullbatch.tsv) · [Per-initialization records](data/canonical_fullbatch_cells.json) · [Arrays, seeds, checkpoints and verification](README.md)

**Uncertainty.** Within each cell, resample the 20 seed records with replacement 10,000 times and take the 2.5th and 97.5th percentiles of the means using linear interpolation. Constant vectors return their constant endpoints without consuming random draws. `rec`, `merge_enc`, `split_enc` are our primary columns: §3 independently certifies their indicators. The additional FISTA columns have identical event vectors. The driver uses successive resamples for the two split columns; three cells have different endpoints, at width 512 and $(\gamma,\lambda)$ equal to $(0.1,0.001)$, $(0.5,0.0003)$ and $(0.8,0.003)$. `cert.py` reproduces all 825 event triples in draw order. The [0,0] endpoints for zero counts describe the bootstrap distribution.

For each zero-count event considered individually, let $p_i$ be its probability for fit $i$ under independent initialization conditional on the fixed data and protocol. With $\bar p=\sum_i p_i/3300$, AM–GM gives $\Pr(0)=\prod_i(1-p_i)\le (1-\bar p)^{3300}$. Thus a one-sided 95% upper bound after zero events is $1-0.05^{1/3300}\approx0.000907386$ for the equal-weight average rate. Equality holds for a common rate. Individual cell rates, simultaneous coverage and new dictionary draws require different inference.

## 2. Protocol and definitions

Draw a $64\times256$ Gaussian array and normalize each column to obtain $\Phi=[v_i]$. Pair consecutive entries in a single permutation. For $g=0,\ldots,10$ put $\gamma=g/10$ and $q=\lfloor128\gamma\rfloor$. Draw the full independent Bernoulli mask at probability $1/32$; replace each of the first $q$ child entries by its product with its parent. Multiply by independently drawn uniform $[1,2]$ amplitudes, then form $y=\Phi x$. The parent and child groups are empty at $g=0$ and the ordinary group is empty at $g=10$; their means are undefined.

The [manifest](data/seed_and_dataset_manifest.json) gives the `SeedSequence(20260805)` tree. NumPy spawn keys `(0,)`, `(1,)`, `(2,g)` and `(3,g)` specify dictionary, permutation, 262,144 training and 65,536 fresh evaluation rows, respectively. All cells at a given $g$ share those samples. With zero-based penalty and width indices $l,d$ in the orders above and initialization $k=0,\ldots,19$, the first two uint32 words $a,b$ of `(4,g,l,d,k)` give the CPU PyTorch seed `(a << 31) ^ b`; all 3,300 seeds are distinct. Bootstrap keys are `(5,g,l,d)`.

Let $U_{n,M} = \{\Psi \in \mathbb{R}^{n\times M} : \|u_j\|_2 = 1\ \forall j \in [M]\}$. Using one-based column indices except in the signed-basis construction, for a datum $y \in \mathbb{R}^n$, dictionary $\Psi$ with columns $u_1,\dots,u_M$, encoder rows $w_1,\dots,w_M \in \mathbb{R}^n$, bias $b \in \mathbb{R}^M$, and penalty $\lambda \ge 0$, write $c_j(y) = \max(0, \langle w_j, y\rangle + b_j)$ and
$$\ell^{\mathrm{SAE}}_\lambda(\Psi, W, b; y) = \frac{1}{2}\Bigl\|y - \sum_{j=1}^M c_j(y) u_j\Bigr\|_2^2 + \lambda \sum_{j=1}^M c_j(y).$$

The centered objective $G_\lambda$ averages this loss, with the original $y$ and no output bias. Initialize decoder directions by normalizing Gaussian columns, start the encoder at their transpose with zero bias and train the two matrices untied. At every update accumulate the full training gradient, apply bias-corrected Adam with learning rate 0.001, coefficients 0.9 and 0.999 and stabilizer $10^{-8}$, and project decoder columns to unit norm. All 165 canonical checkpoints store step 200,000. `sae_fast.cu` uses FP16 inputs, FP32 accumulation, backward scaling by 64 with unscaling, FP32 master weights, moments and projection. Atomic reductions can affect bitwise trajectories. The largest measured decoder norm error was below $1.62\times10^{-7}$. Geometry uses renormalized columns. `eval_mse` denotes the mean **half** squared residual. The fresh-set replay of all 3,300 stored encoders agreed in loss to maximum absolute difference $1.505\times10^{-8}$ or less.

- **Recovery:** an injection from all features to decoder columns with dot product at least 0.95, including columns the encoder never uses.
- **Merge:** a live column $u$ with $\|u-\alpha v_i-\beta v_j\|_2\le0.05$ for distinct features, $\alpha,\beta\ge0.1$, and both individual dots at most 0.9.
- **Split:** at least two live atoms have dot at least 0.95 with the same feature.
- **Liveness:** under the generative law for that $g$, with positive probability **some** minimizer over $z\ge0$ of $\frac12\|y-\Psi z\|_2^2+\lambda\mathbf1^\top z$ has positive mass on the atom. Different atoms may have different witnessing sample sets.

The encoder diagnostic checks for activation above $10^{-8}$ anywhere on 65,536 rows. The numerical Lasso diagnostic checks for a coefficient above $10^{-6}$ on the first 8,192 evaluation rows after 200 FISTA iterations on the canonical grid and 60 in the extension, with a power-iteration estimate of the step scale. Neither finite mask decides population liveness. **Live counts differ in 1,562/3,300 canonical runs**; for example, `M256_g0_l0_step200000.npz`, index 0, gives 237 versus 256. Agreement concerns merge and split counts in all 3,300 runs. The next argument certifies those events without assuming mask equality or classifying every atom.

## 3. Certificates for the fitted dictionaries

### Geometry before either mask

We interpret a sampled direction as the real normalization of its binary coordinates: the original Gaussian draw for a feature and the saved FP32 row for a decoder atom. The checker uses integer square roots to truncate unit coordinates toward zero at scale $Q=10^{32}$, with error below $1/Q$. The published float64 $\Phi$ agrees within $10^{-14}$ per entry. For the bulk screen it floors those truncated features to multiples of $2^{-26}$ and rounds raw decoder coordinates to the nearest such multiple. Feature vector error is below $1.2\times10^{-7}$ and raw decoder error below $6\times10^{-8}$ in Euclidean norm. Every rounded decoder squared norm differs from one by less than $6\times10^{-7}$. By the reverse triangle inequality its distance to the **normalized** true row is at most twice the rounding error plus $6\times10^{-7}$. Thus dot errors are below $10^{-6}$. These binary64 dot products are exact: after scaling by $2^{52}$ the sum of absolute products is below $2^{53}$ by Cauchy–Schwarz and the norm bounds. The norm sums themselves are nonnegative and below that limit.

The closest screened dot to 0.95 is more than $4.40\times10^{-6}$ away. Each atom hits at most one feature: the maximum absolute inter-feature dot $\mu$ is below 0.55, whereas two such hits require a dot at least $2(0.95)^2-1=0.805$. Counting distinct covered features therefore gives the maximum matching size. Scanning **all** atoms gives 109 double hits and one triple hit across 110 run–feature pairs. The candidate set of 221 indexed atoms must equal the witness index set exactly.

For a possible merge, write the direction of $w=\alpha v_i+\beta v_j$ as $a v_i+b v_j$ with $a,b>0$. Its squared norm is at least $(1-\mu)(a+b)^2/2$, hence $a+b\le\sqrt{2/(1-\mu)}$. By Theorem 5 below, one of $p=u\cdot v_i$, $r=u\cdot v_j$ must be at least $\sqrt{(1-0.05^2)(1-\mu)/2}>0.47$. The checker keeps every pair with one screened dot at least 0.4 and both at most 0.90001, relaxing the cone to the entire plane. For $c=v_i\cdot v_j$ the squared distance to that plane is

$$\frac{1-p^2-r^2-c^2+2prc}{1-c^2}.$$

A merge requires numerator at most 0.0025. Rounding the screened dots to multiples of $2^{-16}$ gives total error below $10^{-5}$ per dot; the polynomial is evaluated exactly on this dyadic grid in binary64. Each partial derivative has magnitude below 5 on the intervening box, so numerator error is below 0.00015. The smallest rounded numerator was 0.028199, well above the checker's 0.01 cutoff. This excludes merges even among dead atoms. An independent float64 plane-distance scan found minimum distance 0.178618 for its candidates with both dots at most 0.9.

### Strict Lasso witnesses

For each entry of [witness.json](witness.json), regenerate the indexed evaluation support and interior amplitudes. Its support has positive probability: every declared child present has its parent present, and the underlying Bernoulli pattern has positive probability. For the listed active set $S$ containing the atom, put $U=\Psi_S$, $G=U^\top U$, and set all other coefficients to zero. Solve

$$Gz_S=U^\top y-\lambda\mathbf1,\qquad z_S>0,\qquad u_j^\top(y-Uz_S)<\lambda\ \ (j\notin S).$$

These are sufficient KKT conditions by convexity. The active solution is affine in the amplitudes when $G$ is invertible. Strict inequalities persist on a relative open box of interior amplitudes with the same support. That box has positive conditional probability, proving liveness of the indexed atom. This proves all 110 splits; every further split would already appear in the unrestricted scan.

**Arithmetic verification.** `cert.py` uses floating point to propose an inverse and coefficients, then integer products to check them. Write tildes for data truncated at scale $Q$, including amplitudes, and $H$ for the proposed inverse quantized at $10^{12}$. Norms below are maximum absolute row sum for matrices and maximum absolute coordinate for vectors. Across 221/221 witnesses the maxima of $\|H\|_\infty$ and $\|I-H\widetilde G\|_\infty$ were below $1.10\times10^6$ and $2\times10^{-9}$. Minimum approximate active coefficient exceeded $4.76\times10^{-5}$, inactive slack exceeded $1.40\times10^{-8}$, and the largest active residual was below $3.65\times10^{-32}$.

Here are bounds using the weaker integer acceptance thresholds. Each entry of a Gram product changes by at most $128/Q$ since both factors have coordinates bounded by one. With at most 64 active columns the Gram row error is below $10^{-27}$. A coordinate of $y$ changes by at most $256(2+1)/Q$, and the unperturbed residual vector has coordinates bounded by $512+40$ since the code mass is below 40. Thus each score changes by at most $64(552+768+40)/Q<10^{-26}$. The penalty is an exact multiple of $1/Q$. The checks $\|H\|_\infty<10^8$ and $\|I-H\widetilde G\|_\infty<1/4$ imply $\|I-HG\|_\infty<1/2$; the geometric series gives invertibility and $\|G^{-1}\|_\infty<2\times10^8$. Correcting the active residual moves each coefficient by less than $2\times10^8(10^{-22}+10^{-26})<3\times10^{-14}$. Each inactive score moves by less than $2\times10^{-12}$ including truncation, since unit-column dots have magnitude at most one. This preserves the required positive signs from the checker's coefficient and slack thresholds $10^{-5}$ and $10^{-8}$.

## 4. Real-arithmetic results and their limits

[Lean source](MAIS_O43.lean) checks 14 theorems and six lemmas. The scale $Q=10^{32}$ from §3 is unrelated to the orthonormal basis denoted by $Q$ below. The finite computations in §3, the following numerical construction and the probabilistic interpretation are justified here in prose and by the accompanying checker.

### Theorem 1 — Undercomplete Pigeonhole Impossibility (`MAISO43.pigeonhole_no_recovery`)
If $M < m$, then no $\Psi \in U_{n,M}$ can $\varepsilon$-recover $\Phi \in U_{n,m}$ for any $\varepsilon \in \mathbb{R}$: no injection $\tau : [m] \hookrightarrow [M]$ exists. In particular, across all $55$ canonical cells (and all $165$ extended cells) with $M=128 < 256=m$, the recovery fraction is identically $0$.

### Theorem 2 — Exact Signed-ONB Huber Identity, Upper Bound, and Two-Hit Exclusion on the First $2n$ Columns (`MAISO43.signed_onb_*`)
Let $M \ge 2n$, let $Q = (q_0,\dots,q_{n-1})$ be any orthonormal basis of $\mathbb{R}^n$, and let $\lambda \ge 0$. Define the antipodal dictionary $\Psi_Q \in U_{n,M}$ with $u_{2r} = q_r$, $u_{2r+1} = -q_r$ for $r \in \{0,\dots,n-1\}$ (and any fixed unit vector $u_*$ for $j \ge 2n$), encoder $w_{2r} = q_r$, $w_{2r+1} = -q_r$, $w_j = 0$ ($j \ge 2n$), and bias $b_j = -\lambda$ for $j < 2n$, $b_j = 0$ for $j \ge 2n$. Define the Huber / soft-thresholding function $h_\lambda(t) = \frac{1}{2}t^2$ for $t \le \lambda$ and $\lambda t - \frac{1}{2}\lambda^2$ for $t > \lambda$. Then for every $y \in \mathbb{R}^n$:
1. **Exact Huber identity (`signed_onb_huber_identity`):**
   $$\ell^{\mathrm{SAE}}_\lambda(\Psi_Q, W_Q, b_\lambda; y) = \sum_{r=0}^{n-1} h_\lambda(|\langle q_r, y\rangle|).$$
2. **Exact zero-error reconstruction at $b=0$ (`signed_onb_exact_reconstruction`):**
   $$\sum_{j=0}^{M-1} \max(0, \langle w_j, y\rangle)\, u_j = y.$$
3. **Universal Cauchy–Schwarz upper bound (`signed_onb_pointwise_upper_bound`):**
   $$\ell^{\mathrm{SAE}}_\lambda(\Psi_Q, W_Q, b_\lambda; y) \le \lambda \sum_{r=0}^{n-1} |\langle q_r, y\rangle| \le \lambda \sqrt{n}\,\|y\|_2.$$
4. **First $2n$ columns (`signed_onb_no_splits`):** For every unit vector $v \in \mathbb{R}^n$ and every $\delta \le 1$ satisfying $2(1-\delta)^2 > 1$ (equivalently $\delta < 1 - 1/\sqrt{2} \approx 0.2929$, which includes MAIS-O43's $\delta = 0.05$), at most one column indexed by $j < 2n$ of $\Psi_Q$ satisfies $\langle u_j, v\rangle \ge 1-\delta$.

*Proof sketch.* Parseval's identity in $Q$ decouples the residual norm squared coordinatewise into $\sum_r (y_r - (\operatorname{ReLU}(y_r-\lambda) - \operatorname{ReLU}(-y_r-\lambda)))^2$, and each scalar coordinate satisfies $\frac{1}{2}(x - (z_+ - z_-))^2 + \lambda(z_+ + z_-) = h_\lambda(|x|)$ (`scalar_antipodal_huber`). Setting $\lambda=0$ forces the residual norm to $0$. Cauchy–Schwarz gives $\sum_r |y_r| \le \sqrt{n}\|y\|_2$. For the two-hit exclusion, two distinct basis atoms of $\Psi_Q$ are either antipodal (inner products sum to $0 < 2(1-\delta)$) or orthogonal (squares of inner products sum to $\le \|v\|^2 = 1 < 2(1-\delta)^2$). $\square$

The padding has zero output under this particular encoder. A duplicate padding column can still be live in the Lasso problem. The geometric exclusion is restricted to the first $2n$ columns.

### Theorem 3 — Conditional bounds and cancellation
1. **Right-inverse trace floor (`affine_right_inverse_norm_sum`):** For any unit-column dictionary $\Psi \in U_{n,M}$ and encoder $W$, if $\sum_{j=1}^M \langle w_j, y\rangle u_j = y$ for all $y \in \mathbb{R}^n$, then
   $$\sum_{j=1}^M \|w_j\|_2 \ge n.$$
   *Proof:* $n = \sum_{r=0}^{n-1} \langle q_r, \sum_j \langle w_j, q_r\rangle u_j\rangle = \sum_{j=1}^M \langle w_j, u_j\rangle \le \sum_{j=1}^M \|w_j\|_2 \|u_j\|_2 = \sum_{j=1}^M \|w_j\|_2$. $\square$
2. **Non-clipping affine $\ell^1$ floor (`affine_nonclipping_l1_floor`):** If in addition $\langle w_j, y\rangle + b_j \ge 0$ for all $j$ and all $y$ in a closed ball $B(\mu, R)$ ($R \ge 0$), then for nonzero rows evaluating at $y = \mu - (R/\|w_j\|_2) w_j$ yields $\langle w_j, \mu\rangle + b_j \ge R\|w_j\|_2$, so the code norm at the center satisfies
   $$\sum_{j=1}^M (\langle w_j, \mu\rangle + b_j) \ge R \sum_{j=1}^M \|w_j\|_2 \ge R\cdot n.$$
   For a zero row use nonnegativity at the center. A finite cloud supplies neither a right inverse nor nonnegativity on a ball. The scalar $\sqrt{\mathbb E\|y\|^2/n}$ is a pooled coordinate RMS; individual variances depend on the fixed dictionary.
3. **Piecewise-linear ReLU hyperplane cancellation (`relu_hyperplane_cancellation`, `pairwise_cancellation_forces_antipodal`):** Suppose $f(y) = \sum_{j=1}^M \max(0, \langle w_j, y\rangle + b_j) u_j$ satisfies $f(y) = y$ at $y_0$ and $y_0 \pm t a$ for some $t > 0$, where $y_0$ lies on a hyperplane $H = \{y : \langle a, y\rangle + \beta = 0\}$ ($a \neq 0$). Let $S \subseteq [M]$ index the atoms with $(w_j, b_j) = \pm c_j(a, \beta)$ ($c_j > 0$), and assume every $j \notin S$ satisfies $t|\langle w_j, a\rangle| < |\langle w_j, y_0\rangle + b_j|$ (strictly off $H$ on the segment). Taking the centered second difference $f(y_0 + ta) + f(y_0 - ta) - 2f(y_0) = 0$ cancels every $j \notin S$ identically and leaves
   $$t\|a\|_2^2 \sum_{j \in S} c_j u_j = 0 \implies \sum_{j \in S} c_j u_j = 0.$$
   Under these hypotheses, for unit decoder columns: (i) a single hinge cannot cancel ($|S| \neq 1$), and (ii) whenever two unit atoms cancel pairwise ($S = \{j_1, j_2\}$), we have $c_{j_1} = c_{j_2}$ and **$u_{j_2} = -u_{j_1}$** (exact antipodal pairing).
4. **Conditional loss comparison (`strict_suboptimality_below_lambda_crit`).** Fix $M\ge2n$, a nonempty finite dataset, and a dictionary $\Psi$. Suppose the mean half squared reconstruction residual is at least $\Delta$ **for every** encoder and bias. For $\lambda\ge0$ satisfying $\lambda\,\mathrm{mean}_s\|Q^\top y_s\|_1<\Delta$, the signed-basis loss beats every such fit by Theorem 2 and nonnegativity of the penalty. The hypothesis must be established independently. A fitted loss bounds its corresponding infimum from above.

### Zero reconstruction floor for the actual Φ

`cert.py` constructs $T$ from the pseudoinverse and starts $b$ at ones. Repeat $v=\max(1,b)$, $b=v-T\Phi v$ twenty times, then round $T,b$ to six decimals. Integer products with the $Q$-truncated dictionary give $\|I-\widetilde\Phi T\|_\infty,\|\widetilde\Phi b\|_\infty<10^{-4}$, $\|T\|_\infty<2.4$, and $0.8<b_j<6$. Replacing the truncated matrix by the exact one adds at most $256\cdot6/Q$ to either bound. Therefore $R=T(\Phi T)^{-1}$ satisfies $\Phi R=I$ and $\|R\|_\infty<2.41$. Then $h=b-R\Phi b$ has $\Phi h=0$ and $\min h>0.799$. Since $\|y\|_\infty\le512$ on the support, $Ry+1600h$ is positive throughout. Consequently

$$\Phi\,\operatorname{ReLU}(Ry+1600h)=y.$$

Thus the positive-floor premise fails for this recovering dictionary even on the population. At positive penalty the cost of the code also matters. This construction and the fitted comparisons below leave the optimum of the penalized objective unresolved.

### Theorem 4 — Exact 3-Candidate KKT Equivalence for Definition 4.2 Merging (`MAISO43.merge_qp_three_candidates_exact`, `merge_qp_unit_vectors_exact`)
For any three unit vectors $u, v_1, v_2 \in \mathbb{R}^n$ with $p_1 = \langle u, v_1\rangle$, $p_2 = \langle u, v_2\rangle$, $c = \langle v_1, v_2\rangle$, and any $\delta \in \mathbb{R}$, the constrained quadratic residual $\min_{\alpha \ge \delta, \beta \ge \delta} \|u - \alpha v_1 - \beta v_2\|_2^2$ is attained on the exact three-candidate set:
1. the feasible stationary point $(\alpha_0, \beta_0) = \bigl(\frac{p_1 - c p_2}{1-c^2}, \frac{p_2 - c p_1}{1-c^2}\bigr)$ when $1-c^2 > 0$ and $\alpha_0, \beta_0 \ge \delta$;
2. the clamped edge $\alpha = \delta,\ \beta = \max(p_2 - \delta c, \delta)$;
3. the clamped edge $\beta = \delta,\ \alpha = \max(p_1 - \delta c, \delta)$.

In the degenerate cases $c = \pm 1$, unit norms force $v_2 = \pm v_1$, hence $p_2 = \pm p_1$, so level lines preserve the objective onto one of the two edges. This is a theorem over the reals. The floating-point implementation evaluates the three candidates on eligible pairs; §3 handles numerical margins independently.

### Theorem 5 — Necessary directional bound (`merge_angular_disparity`)

For a unit $u$, nonzero $w$ and $0\le\varepsilon\le1$, $\|u-w\|\le\varepsilon$ implies $\langle u,w/\|w\|\rangle\ge\sqrt{1-\varepsilon^2}$. At 0.05 this is $\sqrt{399}/20$, or approximately 2.87° compared with 18.19° for a recovery hit, an angle ratio of about 6.3. The directional condition alone is insufficient for a merge.

### Theorem 6 — Sampling moments (`o43_moment_formulas`)

By linearity, the expected support size is $(256-q)/32+q/1024=8-31q/1024$ because a child needs two independent successes. Independent amplitudes have first and second moments $3/2$ and $7/3$, so multiply by those factors to obtain the expected code mass and squared Euclidean norm. Their endpoint values at $q=0,128$ are respectively $12,99/16$ and $56/3,77/8$. Lean checks the algebra and endpoints from the moment definitions.

## 5. Supplementary measurements

### Fitted comparisons

[Curve data](data/theory_crossovers_11gammas.json) compare Theorem 2 for the coordinate basis with **one fitted encoder** per penalty, holding the decoder at $\Phi$. Start $W=\Phi^\top$, $b=0$, use 8,000 Adam steps at learning rate 0.003 on cyclic batches of 8,192 training rows in FP32 with TF32 disabled, then evaluate both on the 65,536 held-out rows. Define the fitted crossing as the first tested penalty where that encoder's loss is at most the coordinate-basis loss. On the 55 canonical penalty–nesting pairs the fitted-to-basis ratio ranged from 1.5241 to 4.0069. This crossing compares two feasible solutions and has a different meaning from the conditional inequality in Theorem 3.

[Extended table](data/phase_diagram_495cells.tsv) summarizes a TF32 **minibatch** experiment with 4,096 rows per update, 20,000–50,000 updates and 20 fits per cell. It adds penalties 0.02, 0.03, 0.05, 0.08, 0.10, 0.15, 0.20, 0.30, 0.50 and 1.00 to the original five. `anti95` is the fraction of encoder-live atoms having another encoder-live atom with dot at most −0.95. The last three columns below give the first **tested** penalty at or above 0.02 with cell mean `anti95` below 0.5.

| γ | Fitted crossing | M = 512 | M = 256 | M = 128 |
|---:|---:|---:|---:|---:|
| 0.0 | 0.08 | 0.08 | 0.2 | 0.5 |
| 0.1 | 0.08 | 0.08 | 0.15 | 0.3 |
| 0.2 | 0.08 | 0.08 | 0.15 | 0.3 |
| 0.3 | 0.08 | 0.08 | 0.15 | 0.3 |
| 0.4 | 0.08 | 0.08 | 0.1 | 0.3 |
| 0.5 | 0.05 | 0.08 | 0.1 | 0.2 |
| 0.6 | 0.05 | 0.08 | 0.08 | 0.2 |
| 0.7 | 0.05 | 0.08 | 0.08 | 0.15 |
| 0.8 | 0.05 | 0.05 | 0.05 | 0.15 |
| 0.9 | 0.05 | 0.05 | 0.05 | 0.1 |
| 1.0 | 0.03 | 0.05 | 0.05 | 0.08 |

These are descriptive cutoffs on two grids. Even at canonical $(M,\gamma,\lambda)=(512,1,0.0003)$, `anti95` is 0.467. At $(128,0.5,0.01)$ seed index 0 has 126/128 atoms meeting the cutoff. At $(128,0,0.0001)$ a bias reaches −0.2075, giving clipping at the positive-probability input zero. Endpoint observations establish neither exact pairing nor non-clipping, discontinuities, monotone dynamics or limit cycles. Width 128 precludes full recovery at every penalty.

### Extended fractions

The 495 aggregate rows give equal encoder and FISTA event fractions in each cell. The table supplies marginals for 9,900 fits; paired agreement and population Lasso classifications for this extension are unknown. Both diagnostics report zero merge events, with minimum reported encoder residual 0.1331. Full recovery is zero. Mean feature coverage peaks at 0.6842 at $(256,0.4,0.2)$. At width 512 the **split-run fractions** are:

| γ | λ = 0.10 | 0.15 | 0.20 | 0.30 |
|---:|---:|---:|---:|---:|
|0.9|0|0.65|0.75|0.25|
|1.0|0.75|1|1|0.60|

At $M=256,\lambda=0.5$, mean nested-pair bisector hits fall from 0.35 to 0.25 between $\gamma=0.6$ and $0.7$. A bisector hit requires an encoder-live column with dot at least 0.95 against the normalized pair sum; this differs from Definition 4.2's distance and individual-dot constraints.

### Reference checkpoints and precision

The [full-batch diagnostics](data/extended_and_reference_fullbatch_cells.json) contain eight 20-seed cells. Each available file's `step` and seed array supply its provenance. Three further summaries at penalty 0.01 have `checkpoint: null`. The five saved files give the following mean evaluation losses, with both `final` files labeled from their stored counters:

| File | Updates | Mean loss |
|---|---:|---:|
| `M128_g10_l9_bf16_step200000.npz` | 200,000 | 1.037792954 |
| `M128_g5_l2_tf32_step200000.npz` | 200,000 | 0.054971191 |
| `M256_g10_l11_bf16_final.npz` | 220,000 | 1.532193695 |
| `M256_g10_l13_bf16_final.npz` | 220,000 | 2.931528966 |
| `M256_g5_l3_tf32_step200000.npz` | 200,000 | 0.061230551 |

Replaying the last-step BF16 weights at penalties 0.20 and 0.50 gave 1.532193695 and 2.931528956, respectively. Their 220,000-update counts apply to those two diagnostics. Every canonical checkpoint is at 200,000 updates.

[Four-way comparison](data/val_precision_4way.json): mean losses for four matched seeds per case, width 256, 20,000 updates, batch size 4,096. FP32 uses PyTorch with TF32 disabled. The final column is the absolute difference of the FP16 and FP32 means divided by the FP32 mean.

| γ | λ | FP32 | TF32 | FP16 scale 64 | BF16 | Relative difference |
|---:|---:|---:|---:|---:|---:|---:|
| 0.5 | 0.0001 | 0.002285711 | 0.002278233 | 0.002274076 | 0.002494834 | 0.5091% |
| 0.5 | 0.003 | 0.062279986 | 0.062272505 | 0.062279528 | 0.063183348 | 0.0007% |
| 0.5 | 0.01 | 0.208503981 | 0.208422304 | 0.208340522 | 0.206301723 | 0.0784% |
| 1.0 | 0.2 | 1.498811944 | 1.498989641 | 1.498329201 | 1.498216166 | 0.0322% |

The largest relative difference is about 0.509% at the smallest penalty. These short matched runs quantify precision sensitivity under their own batch schedule.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#34](https://github.com/Math-for-AI-Safety/MAIS/issues/34) (`@alexisdpc`, 2026-09-11): MAIS-O43: partial measurements, a dominant diffuse phase (no recovery, no merging) (progress).

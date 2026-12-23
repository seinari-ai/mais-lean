# MAIS-O6: Geometric Simplicity vs. Legible Mechanisms in Modular Addition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## 1. Executive Summary

We analyze **MAIS-O6** (**Conjecture 4.9** of `MAIS-A6`): whether, for every odd $p \ge 3$ and width $H \ge 2p - 1$, every exact fit $w \in W_0(p, H)$ inside the ball $\|w\| \le R_p := 1 + \|w^F_{2p-1}\|$ attaining the minimum local learning coefficient $\lambda_{\min}(p, H; R_p)$ has all of its active hidden units single-frequency.

**Answer to the universal conjecture: false, by prior work.** [Theorem 1 of the large-width paper, v2](https://doi.org/10.5281/zenodo.25295524), [reported in issue 21](https://github.com/Math-for-AI-Safety/MAIS/issues/21#issuecomment-7766969355), applies to odd $p\ge5$ and $H\ge p^3$. It gives a mixed-frequency exact fit inside $R_p$ with all units active, coefficient $p^3/2$, and the matching lower bound $\lambda(w)\ge p^3/2$ at **every** exact fit, including singular fits. Thus the exhibited fit minimizes in the prescribed ball and violates the conclusion. The instance $(p,H)=(5,125)$ suffices. The [authors' Lean package](https://github.com/nuodeng33/open-math-lean-studies/tree/cce3b3ba842638f9897d23d9a833f3f9f29fc775/NeuralNetworkResearch/release/lean-2026-12-16/mais-o6) gives the endpoints `theorem_one`, `all_fits_lower` and `not_fourierForced`.

**Which width buys which conclusion?** The same paper constructs a submersive mixed fit already for $H\ge p^2$. The padding argument in [A6, Remark `rem:ceiling`](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A6/MAIS-A6.tex) gives a submersion for $H\ge 2p-1+p^2$. At a submersion the $p^3$ residual coordinates are regular, so its coefficient is $p^3/2$; existence gives the **upper bound** $\lambda_{\min}\le p^3/2$. At $p=5$ these construction thresholds are $25$ and $34$; the cited all-fit comparison starts at $125$.

**Our small-width results.** The rest of this note concerns $H=2p-1$ and related padding bounds. The new certificates at $(5,9)$ concern individual fits and the rank test from the [original numerical post](https://github.com/Math-for-AI-Safety/MAIS/issues/21). The minimizers at $(5,9)$ are unclassified.

We study three features of the minimal-width regime. We check component identities in **Lean 4.33.0** (`MAIS_O06.lean`, `lake env lean --trust=0`, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only) and in a Python verifier with exact certificates and numerical tests (`verify_o6.py`):

1. **Unconditional resolution of Condition (C1) at $p = 5,\; H = 9$ (strict sub-Fourier interior non-single-frequency fit):**
   We construct an explicit gauge-balanced width-$8$ exact fit $W^*_{\mathrm{bal}} \in W_0(5, 8)$ over $\mathbb{Q}(\sqrt{5})$ (with integer denominators $40$ on $X, Y$ and $160$ on $V$), prove all $125$ modular-addition equations identically, prove strict interiority
   $$\|W^*_{\mathrm{bal}}\|^2 = \frac{819277}{320} - \frac{179793}{160}\sqrt{5} \approx 47.557063 < 59.531307 \approx R_5^2,$$
   certify that active unit $j = 2$ (as well as $j = 3, 7$) is strictly non-single-frequency, prove $\operatorname{rank}(df_{W^*_{\mathrm{bal}}}) = 98$ over $\mathbb{Q}(\sqrt{5})$, and exhibit a closed-form $22$-dimensional smooth immersion $\Psi_{22} : U \subset \mathbb{R}^{22} \to W_0(5, 8)$ through $W^*_{\mathrm{bal}}$. Hence $\lambda(W^*_{\mathrm{bal}}) = (120 - 22)/2 = 49$. Padding with $k = H - 8 \ge 1$ zero units yields an interior non-single-frequency exact fit $(W^*_{\mathrm{bal}}, 0^k) \in W_0(5, H)$ with
   $$\lambda((W^*_{\mathrm{bal}}, 0)) \le 49 + \frac{9}{4} = \frac{205}{4} = 51.25 < \frac{105}{2} = 52.5 = \lambda(w^F_9)$$
   at $H = 9$, and $\lambda((W^*_{\mathrm{bal}}, 0^k)) \le 49 + \frac{9}{4}k < 52.5 + \frac{9}{4}(k-1)$ at every width $H \ge 9$.

2. **Unconditional refutation of Condition (C2) (the first-order Jacobian rank gate on $W_0^{\mathrm{sf}}(p, 2p-1)$) at $(5,9)$ and exact higher-order RLCT analysis there:**
   Upstream Issue #21 proposed reducing the $p = 5, H = 9$ case to (C1) together with (C2): a uniform Jacobian rank bound $\operatorname{rank}(df_w) \ge 105$ (even $103$ would suffice) on $W_0^{\mathrm{sf}}(5, 9)$. We **disprove (C2) at $(5,9)$** via an explicit single-frequency family $w^{\mathrm{sing}}_{2p-1}(\alpha) \in W_0^{\mathrm{sf}}(p, 2p-1)$ having the **exact same Euclidean norm** as the standard Fourier fit:
   $$\|w^{\mathrm{sing}}_{2p-1}(\alpha)\|^2 = \|w^F_{2p-1}\|^2 = 2p^2 - \frac{3}{2}p + 3 - \frac{2}{p} < R_p^2.$$
   An alternating identity yields extra Jacobian kernel directions. At phases $\alpha_1=0,\alpha_2=3\pi/4$ for $p=5$, we obtain
   $$\operatorname{rank}(df_{w^{\mathrm{sing}}_9}) = 101 < 103 < 105,$$
   Lean checks $34$ independent sparse kernel vectors, giving rank at most $101$; exact row reduction gives equality. Thus the first-order bound $101/2=50.5$ lies below $51.25$. Section 4.3 uses four projected second derivatives and lower semicontinuity of complex singularity exponents to prove $\lambda(w^{\mathrm{sing}}_9)=52.5$. A uniform rank test alone cannot give the desired strict comparison.

3. **Exact 3-unit harmonic obstruction & general odd-$p$ width-deficit separation:**
   We show that three pairwise non-collinear phases with nontrivial real weights cancelling the first harmonic cannot also cancel the third. We also prove that for odd $p\ge5$ an exact fit in the ball with width deficit $k\ge2$, padded by $k$ zero units, strictly beats $\lambda(w^F_{2p-1})$.

4. **Exact remaining open analytical step for the minimal-width $(p=5, H=9)$ slice:**
   To upgrade $(W^*_{\mathrm{bal}}, 0)$ from a refutation of $\lambda_{\min}(5, 9; R_5) = \lambda(w^F_9)$ to an unconditional disproof of the minimal-width $(p=5, H=9)$ slice of Conjecture 4.9, a sufficient further step is a global lower bound on the full single-frequency variety:
   $$\inf\bigl\{\lambda(w) : w \in W_0^{\mathrm{sf}}(5, 9),\; \|w\| \le R_5\bigr\} > \frac{205}{4} = 51.25$$
   (accounting for higher-order singular strata such as $w^{\mathrm{sing}}_9$ and any non-standard frequency partitions).

---

## 2. Setup and Notation

Fix an odd integer $p \ge 3$ and hidden width $H \ge 1$. A parameter vector $w = (X, Y, V) \in \mathbb{R}^{3pH}$ consists of $X, Y \in \mathbb{R}^{H \times p}$ and $V \in \mathbb{R}^{p \times H}$, computing
$$f_w(a, b)_c = \sum_{j=0}^{H-1} V_{c, j}\,(X_{j, a} + Y_{j, b})^2, \qquad (a, b, c) \in (\mathbb{Z}/p\mathbb{Z})^3.$$
The exact-fit variety is $W_0(p, H) = \{w \in \mathbb{R}^{3pH} : f_w(a, b)_c = \delta_{a+b, c}\ \forall a, b, c\}$, the zero locus of the population MSE loss $K(w) = \frac{1}{2p^2} \|f_w - \delta\|_F^2$. The local learning coefficient (real log canonical threshold) $\lambda(w)$ at $w \in W_0(p, H)$ is the unique exponent such that
$$\operatorname{vol}\bigl(\{w' \in B_\eta(w) : K(w') \le \varepsilon\}\bigr) = \Theta\!\left(\varepsilon^{\lambda(w)} (\log(1/\varepsilon))^{m(w) - 1}\right) \qquad (\varepsilon \to 0^+)$$
for sufficiently small $\eta > 0$.

For each $0 \le k \le (p-1)/2$, let $\mathcal{F}_k \subset \mathbb{R}^p$ be the frequency-$k$ subspace spanned by $(\cos(2\pi k a / p))_a$ and $(\sin(2\pi k a / p))_a$. A unit $j$ is **single-frequency** if $X_j, Y_j \in \mathcal{F}_0 + \mathcal{F}_k$ for a single $k$; let $W_0^{\mathrm{sf}}(p, H) \subset W_0(p, H)$ denote the locus of exact fits whose active units are all single-frequency. The canonical width-$(2p-1)$ Fourier fit $w^F_{2p-1} \in W_0^{\mathrm{sf}}(p, 2p-1)$ satisfies
$$\|w^F_{2p-1}\|^2 = 2p^2 - \frac{3}{2}p + 3 - \frac{2}{p}, \qquad R_p = 1 + \|w^F_{2p-1}\|,$$
and at $p = 5$, $\|w^F_9\|^2 = 451/10 = 45.1$, $R_5^2 = (1 + \sqrt{451/10})^2 \approx 59.531307$, and $\lambda(w^F_9) = 105/2 = 52.5$.

Two elementary properties of $\lambda(w)$ are used throughout:
- **Smooth-stratum upper bound:** If $w \in W_0(p, H)$ lies on a smooth $d$-dimensional submanifold $M \subset W_0(p, H)$, then $\lambda(w) \le (3pH - d)/2$ (with equality if $d = \dim \ker df_w$).
- **Zero-unit padding bound:** For any $w \in W_0(p, H_0)$ and $k \ge 1$, padding $w$ with $k$ identically zero units gives $(w, 0^k) \in W_0(p, H_0 + k)$ with $\|(w, 0^k)\| = \|w\|$ and
  $$\lambda((w, 0^k)) \le \lambda(w) + k\,\frac{2p - 1}{4}.$$
  Indeed the linear map $(x,y)\mapsto(x_a+y_b)_{a,b}$ has kernel $(c\mathbf1,-c\mathbf1)$, hence rank $2p-1$. Keep the kernel coordinate and $v$ in fixed small boxes and the $2p-1$ transverse coordinates in boxes of radius $c'\varepsilon^{1/4}$. This contributes volume of order $\varepsilon^{(2p-1)/4}$ per unit while the added residual is $O(\sqrt\varepsilon)$. Multiply by the original sublevel volume and absorb a fixed rescaling of $\varepsilon$.

---

## 3. Resolution of Condition (C1) at $p = 5,\; H = 9$

### 3.1 Exact $\mathbb{Z}[\sqrt{5}]$ Interior Witness $W^*_{\mathrm{bal}} \in W_0(5, 8)$

Starting from the width-$8$ exact fit over $\mathbb{Q}(\sqrt{5})$ discovered for `MAIS-O62` ($H_{\min}(5) = 8$) and applying exact per-unit rational rescalings $(X_j, Y_j, V_j) \mapsto (t_j (X_j + c_j \mathbf{1}), t_j (Y_j - c_j \mathbf{1}), t_j^{-2} V_j)$ with simple dyadic/rational $(t_j, c_j)$, we obtain an explicit exact fit $W^*_{\mathrm{bal}} = (X^*, Y^*, V^*) \in W_0(5, 8)$ whose scaled entries $40 X^*, 40 Y^*, 160 V^*$ all lie in $\mathbb{Z}[\sqrt{5}]$ (tabulated verbatim in `MAIS_O06.lean` and `verify_o6.py`).

**Theorem 3.1 (Lean point certificates and exact rank computation).**
1. *(Exact fit, `Wstar_bal_exact_fit`)* For all $a, b, c \in \mathbb{Z}/5\mathbb{Z}$, $\sum_{j=0}^7 V^*_{c,j}(X^*_{j,a} + Y^*_{j,b})^2 = \delta_{a+b, c}$.
2. *(Strict interiority, `Wstar_bal_norm_sq_eq`, `Wstar_bal_in_R5_ball`)*
   $$\|W^*_{\mathrm{bal}}\|^2 = \frac{819277}{320} - \frac{179793}{160}\sqrt{5} \approx 47.557063 < \left(1 + \sqrt{\frac{451}{10}}\right)^2 = R_5^2 \approx 59.531307.$$
3. *(Non-single-frequency witness, `Wstar_bal_unit2_not_single_freq`)* On $\mathbb{Z}/5\mathbb{Z}$, every $v \in \mathcal{F}_0 + \mathcal{F}_1$ is annihilated by $\ell_1(v) = 2(v_1 + v_4 - 2v_0) - (3 - \sqrt{5})(v_2 + v_3 - 2v_0)$, and every $v \in \mathcal{F}_0 + \mathcal{F}_2$ is annihilated by $\ell_2(v) = 2(v_1 + v_4 - 2v_0) - (3 + \sqrt{5})(v_2 + v_3 - 2v_0)$. On active unit $j = 2$ of $W^*_{\mathrm{bal}}$,
   $$40\,\ell_1(X^*_2) = 2800 - 1200\sqrt{5} > 0, \qquad 40\,\ell_2(X^*_2) = 400 - 400\sqrt{5} < 0,$$
   so unit $2$ carries both frequencies $k = 1$ and $k = 2$ simultaneously.
4. *(Exact Jacobian rank)* Exact RREF of $df_{W^*_{\mathrm{bal}}} \in \mathbb{Q}(\sqrt{5})^{125 \times 120}$ (`verify_o6.py`) yields $\operatorname{rank}(df_{W^*_{\mathrm{bal}}}) = 98$ and $\dim \ker(df_{W^*_{\mathrm{bal}}}) = 22$.

### 3.2 Closed-Form 22-Dimensional Smooth Family $\Psi_{22} : U \subset \mathbb{R}^{22} \to W_0(5, 8)$

To prove that $W^*_{\mathrm{bal}}$ is a smooth point of a $22$-dimensional component of $W_0(5, 8)$ (so $\lambda(W^*_{\mathrm{bal}}) = 49$ unconditionally, without relying on any unproved integrability of infinitesimal kernel vectors), we solve the $125$ Fourier equations in closed form around $W^*_{\mathrm{bal}}$.

The $8$ units decompose structurally as:
- **Unit $5$ (DC absorber):** $X_5 = Y_5 = \frac{1}{2}\mathbf{1}_5$, with $V_{c, 5}$ absorbing the exact DC average on every output channel $c$.
- **Pure $k = 1$ pair ($j \in \{4, 6\}$) and pure $k = 2$ pair ($j \in \{0, 1\}$):** quadrature-locked phases $\theta_6 = \theta_4 + \frac{\pi}{2}$ and $\theta_1 = \theta_0 - \frac{\pi}{2}$ with opposite $Y$-signs on each pair.
- **Mixed-frequency triple ($j \in \{2, 3, 7\}$):** sharing common phases $(\varphi_{X1}, \varphi_{X2}, \varphi_{Y1}, \varphi_{Y2}, \varphi_{V1}, \varphi_{V2})$ and differing by three distinct real frequency-mixing ratios $(t_1, t_2, t_3)$ and DC offsets $(s_1, s_2, s_3)$.

Given the $6$ reduced parameters $(\varphi_{X1}, \varphi_{X2}, \varphi_{Y1}, \varphi_{Y2}, t_1, t_2)$ on the open non-degeneracy domain $U_0 \subset \mathbb{R}^6$, set $S_m = \varphi_{Xm} + \varphi_{Ym}$ ($m = 1, 2$) and lock
$$\varphi_{V1} = -S_1 + S_2 - \frac{\pi}{2}, \qquad \varphi_{V2} = -S_1 - S_2 + \frac{\pi}{2},$$
$$\theta_4 = -S_1 + \frac{S_2}{2} + \frac{\pi}{2}, \qquad \theta_0 = -\frac{S_1}{2} - S_2 + \frac{\pi}{2},$$
$$u_1 = 2\varphi_{X1} - \varphi_{X2},\quad v_1 = 2\varphi_{Y1} - \varphi_{Y2},\quad u_2 = 2\varphi_{X2} + \varphi_{X1},\quad v_2 = 2\varphi_{Y2} + \varphi_{Y1}.$$
Define the unique amplitude ratios coupling the $c = 1$ and $c = 2$ axis equations:
$$\sigma_1 = \left(\frac{\sin u_2 / \sin v_2}{\sin u_1 / \sin v_1}\right)^{1/3}, \qquad \sigma_2 = \sigma_1^{-1}, \qquad \rho_1 = \sigma_1 \frac{\sin u_1}{\sin v_1}, \qquad \rho_2 = \sigma_1 \rho_1 = \sigma_2 \frac{\sin u_2}{\sin v_2}.$$
Set
$$C_a \rho_1 = -\frac{1}{20\sin(2\theta_4)}, \qquad A_4 = -\frac{C_a \rho_1}{\sigma_1}\cos\theta_4, \qquad A_6 = -\frac{C_a \rho_1}{\sigma_1}\sin\theta_4,$$
$$C_b \rho_2 = \frac{1}{20\sin(2\theta_0)}, \qquad A_0 = -\frac{C_b \rho_2}{\sigma_2}\cos\theta_0, \qquad A_1 = \frac{C_b \rho_2}{\sigma_2}\sin\theta_0,$$
$$2 C_s P = -\frac{\sin(2\theta_4)}{\sin v_1}, \qquad 2 C_s = -\frac{\sin(2\theta_0)}{\sin v_2}, \qquad t_3 = \frac{P}{t_1 t_2}, \qquad e_1 = t_1 + t_2 + t_3.$$
On the mixed triple $(i = 1, 2, 3)$, set the Euler–Jacobi / Lagrange weights
$$q_i = \prod_{l \neq i}(t_i - t_l), \qquad a_i = \frac{C_a P}{t_i q_i}, \qquad b_i = \frac{C_b}{q_i}, \qquad s_i = C_s t_i (t_i - e_1).$$
Here are the actual Fourier coefficients, using $h(a)=\sum_k\widehat h(k)e^{-2\pi i ka/5}$. Supply negative frequencies by conjugation and set unlisted entries to zero. Write $x_m=e^{i\varphi_{Xm}}$, $y_m=e^{i\varphi_{Ym}}$, $d_m=e^{i\varphi_{Vm}}$.

* At the three mixed units $j=2,3,7$ in order, the two positive coefficients of $X,Y,V$ are respectively $(x_1,t_i x_2)$, $(\rho_1 y_1,\rho_2 t_i y_2)$, $(a_i d_1,b_i d_2)$. Set $\widehat X_j(0)=s_i$.
* At the pure pair of frequency $m$ use $(\theta,\theta')=(\theta_4,\theta_4+\pi/2)$ for $(4,6)$, and $(\theta_0,\theta_0-\pi/2)$ for $(0,1)$. At either angle $q$ the coefficients at $m$ are $(x_m e^{iq},\,\eta\sigma_m y_m e^{iq},\,A_j d_m e^{-iq})$ with $\eta=1,-1$ respectively.
* Use $X_5=Y_5=1/2$ constant, and $V_{c,5}=1/5-\sum_{j\ne5}V_{c,j}\operatorname{mean}_{a,b}(X_{j,a}+Y_{j,b})^2$.
* Apply each of the eight gauges $(X,Y,V)\mapsto(\ell(X+c),\ell(Y-c),\ell^{-2}V)$ with $\ell\ne0$. Work locally where all denominators and both $\rho_m$ are nonzero, with distinct $t_i$.

**Theorem 3.2.** These formulas give a local $22$-dimensional smooth exact-fit family through $W^*_{\rm bal}$.

**Fit equations.** The identities of `lagrange_mixed_triple_moments` follow by extracting the leading coefficient of the degree-two Lagrange interpolant (or reducing modulo $\prod_i(t-t_i)$ first). In order of powers $0,1,2$, the moments of $a_i$ are $(C_a,0,0)$, those of $b_i$ are $(0,0,C_b)$; the moments with one additional factor $s_i$ are $(0,C_a C_s P,0)$ and, through power one, $(C_b C_s,0)$. Thus in output channel $+m$, with $C=C_a,C_b$ respectively, mixed-frequency quadratic terms cancel, leaving the same-frequency square with coefficient $C d_m$ and a linear offset term at $\pm 2m$ modulo five. Its coefficient after removing $C d_m$ is $D=2C_s P,2C_s$ respectively, times the corresponding unit phase for $X$, or that for $Y$ times $\rho_{3-m}$. Here $2\cdot1=2$ and $2\cdot2\equiv-1$, which explains the signs in $u_m,v_m$.

Write $\sigma=\sigma_m,\rho=\rho_m$, $\theta'=\theta+\tau\pi/2$, $\tau=1,-1$ respectively. The two amplitudes are $-(C\rho/\sigma)(\cos\theta,\tau\sin\theta)$. Hence
$$\sum_{j\text{ in pair}}\eta_j\sigma A_j e^{ihq_j}=-C\rho\begin{cases}1&h=1,-1,\\ e^{-4i\theta}&h=-3.\end{cases}$$
The bilinear input modes $(+m,+m),(+m,-m),(-m,+m)$ cancel the mixed triple. The $(-m,-m)$ coefficient is
$$2 C\rho (1-e^{-4i\theta})e^{i(\varphi_{Vm}-S_m)}=1/5,$$
since $\varphi_{Vm}-S_m-2\theta=-3\pi/2,-\pi/2$ respectively. For the $X$-axis mode $+2m$, removing $Cd_m$ and the phase at $2m$ gives
$$[1-(\rho/\sigma)e^{2i\theta}]e^{iu_m}+D=0.$$
Indeed $2\theta=\pi-u_m-v_m$, $\rho/\sigma=\sin u_m/\sin v_m$ and $D=-\sin(2\theta)/\sin v_m$. For the $Y$-axis divide also by $\rho^2$; one obtains the same identity with $u_m,v_m$ interchanged, since $\rho_{3-m}=\sigma\rho$. Opposite axis modes conjugate these equations after removing $Cd_m$; the negative output channels follow by conjugation. Unit 5 supplies the constant input modes. This gives precisely the Fourier tensor of $\delta_{a+b,c}$. Lean's `psi22_c1_channel_exact` supplies five scalar identities in the first channel; this argument assembles both channels.

**Base point.** Take $(\varphi_{X1},\varphi_{X2},\varphi_{Y1},\varphi_{Y2})=(9,-9,-3,7)\pi/10$ and $(t_1,t_2)=(r,-r)$ for $r=(\sqrt5-1)/2$. Then $\sigma_m=\rho_m=1$, $C_s=\sin(2\pi/5)$, $P=r$, $t_3=-1/r$, $(\theta_4,\theta_0)=(-2,4)\pi/10$. Here is a reproducible exact check of the gauges against the algebraic table in `verify_o6.py`. In $\mathbb Q[T]/(T^8-T^6+T^4-T^2+1)$ take $T=e^{i\pi/10}$, $\sqrt5=2(T^2+T^{-2})-1$. Form the table coefficients $\widehat X^*(k)=\sum_a X^*(a)T^{4ka}/5$ and similarly for $Y^*$. On every non-DC unit set $\ell=\widehat X^*(h)/\widehat X(h)$, where $h=1$ on the triple and $h=m$ on a pure pair. The reductions in `verify_base` give $\ell=\bar\ell\ne0$, both nonconstant coefficient pairs equal to $\ell$ times their displayed values, and $\widehat X^*(0)+\widehat Y^*(0)=\ell\widehat X(0)$. Thus $c=-\widehat Y^*(0)/\ell$ supplies the means. Unit 5 already agrees. The $25\times8$ matrix of squared input features has exact rank eight by the same routine, so the output columns agree by uniqueness for each target channel.

**Immersion.** The phases of the four nonconstant coefficients of mixed unit 2 recover the four phase parameters locally, with the fixed signs of the real factors. The signed ratios of the two $X$ magnitudes on units 2 and 3 then recover $t_1,t_2$. Every scale follows from a nonzero $X$ coefficient, or from the sum of means on unit 5. The $Y$ means recover the shifts. This smooth local left inverse proves immersion and local embedding. With rank $98$ the coefficient is therefore $(120-22)/2=49$. Padding gives $49+9/4=205/4<105/2$ as an upper bound at width nine. The canonical comparison uses the unpadded rank and exact-fit manifold from MAIS-O63, Theorem 1; the Lean lemma `Wstar_padded_beats_fourier` checks the final rational arithmetic.

---

## 4. Refutation of Condition (C2) via $w^{\mathrm{sing}}_{2p-1}(\alpha)$ and Exact Higher-Order RLCT

### 4.1 The Singular Single-Frequency Family $w^{\mathrm{sing}}_{2p-1}(\alpha)$ for All Odd $p \ge 3$

For any odd $p \ge 3$, let $m = (p-1)/2$, $\omega = 2\pi / p$, and fix arbitrary phase offsets $\alpha = (\alpha_1, \dots, \alpha_m) \in \mathbb{R}^m$. Define $w^{\mathrm{sing}}_{2p-1}(\alpha) \in \mathbb{R}^{3p(2p-1)}$ by:
- **Unit $0$ (DC):** $X_{0, a} = Y_{0, b} = \frac{1}{2}$.
- **For each frequency $k \in \{1, \dots, m\}$, four single-frequency units $j \in \{4k-3, 4k-2, 4k-1, 4k\}$:**
  $$X_{4k-3, a} = \cos(k\omega a - \alpha_k),\quad Y_{4k-3, b} = \sin(k\omega b - \alpha_k), \quad V_{c, 4k-3} = \frac{1}{p}\sin(k\omega c - 2\alpha_k),$$
  $$X_{4k-2, a} = \sin(k\omega a - \alpha_k),\quad Y_{4k-2, b} = \cos(k\omega b - \alpha_k), \quad V_{c, 4k-2} = \frac{1}{p}\sin(k\omega c - 2\alpha_k),$$
  $$X_{4k-1, a} = \cos\!\left(k\omega a - \alpha_k - \tfrac{\pi}{4}\right),\quad Y_{4k-1, b} = \sin\!\left(k\omega b - \alpha_k - \tfrac{\pi}{4}\right), \quad V_{c, 4k-1} = -\frac{1}{p}\cos(k\omega c - 2\alpha_k),$$
  $$X_{4k, a} = \sin\!\left(k\omega a - \alpha_k - \tfrac{\pi}{4}\right),\quad Y_{4k, b} = \cos\!\left(k\omega b - \alpha_k - \tfrac{\pi}{4}\right), \quad V_{c, 4k} = -\frac{1}{p}\cos(k\omega c - 2\alpha_k),$$
- **DC output column:**
  $$V_{c, 0} = \frac{1}{p} - \frac{2}{p} \sum_{k=1}^m \bigl(\sin(k\omega c - 2\alpha_k) - \cos(k\omega c - 2\alpha_k)\bigr).$$

**Theorem 4.1 (pair and alternating identities in Lean).**
1. For every odd $p \ge 3$ and every $\alpha \in \mathbb{R}^{(p-1)/2}$, $w^{\mathrm{sing}}_{2p-1}(\alpha) \in W_0^{\mathrm{sf}}(p, 2p-1)$ is an exact single-frequency fit with all $2p - 1$ units active and exact Euclidean norm
   $$\|w^{\mathrm{sing}}_{2p-1}(\alpha)\|^2 = \|w^F_{2p-1}\|^2 = 2p^2 - \frac{3}{2}p + 3 - \frac{2}{p} < R_p^2.$$
2. For every frequency $k$, letting $n_{k, r}(a, b) = (X_{k, r, a} + Y_{k, r, b})^2$ ($r = 1, 2, 3, 4$), the alternating combination is **identically bilinear-free**:
   $$n_{k, 1} - n_{k, 2} - n_{k, 3} + n_{k, 4} = \bigl(\cos(2k\omega a - 2\alpha_k) - \sin(2k\omega a - 2\alpha_k)\bigr) - \bigl(\cos(2k\omega b - 2\alpha_k) - \sin(2k\omega b - 2\alpha_k)\bigr).$$
   In fact the two pairs sum to $2+2\sin(k\omega(a+b)-2\alpha_k)$ and $2-2\cos(k\omega(a+b)-2\alpha_k)$. This proves the fit by Fourier inversion after subtracting constants via unit 0. The input squared norm is $p/2+4mp$; the output columns contribute $2m/p$ off unit 0 and $(1+4m)/p$ on it by orthogonality. For the kernel direction, add the alternating signs times $V_0$ to the four output columns infinitesimally, and subtract half the displayed univariate difference from $X_0+Y_0$. These perturbations cancel and are independent across blocks by their output supports.

### 4.2 Exact $\mathbb{Z}[\sqrt{2}]$ Refutation of Condition (C2) at $p = 5,\; H = 9$

Specializing to $p = 5,\; H = 9$ with $\alpha_1 = 0,\; \alpha_2 = 3\pi/4$, every Fourier-basis coordinate of $w^{\mathrm{sing}}_9$ (in the real basis $[1, \cos(\omega a), \sin(\omega a), \cos(2\omega a), \sin(2\omega a)]$) and every entry of the $125 \times 135$ Jacobian $df_{w^{\mathrm{sing}}_9}$ lies in $\mathbb{Q}(\sqrt{2})$.

**Theorem 4.2 (point, kernel and arithmetic certificates in `MAIS_O06.lean`, `wSing_p5_exact_fit`, `wSing_p5_norm_sq_scaled`, `wSing_p5_ker34_annihilates`, `wSing_p5_ker34_indep_diag`, `wSing_p5_rank_refutes_C2`).**
At $w^{\mathrm{sing}}_9 = w^{\mathrm{sing}}_9(0, 3\pi/4) \in W_0^{\mathrm{sf}}(5, 9)$:
1. All $125$ Fourier-basis fit equations hold identically in $\mathbb{Z}[\sqrt{2}]$, and $\|w^{\mathrm{sing}}_9\|^2 = 9020/200 = 451/10 = \|w^F_9\|^2 < R_5^2$.
2. There exist $34$ explicit sparse vectors $k_1, \dots, k_{34} \in (\mathbb{Z}[\sqrt{2}])^{135}$ ($244$ total nonzero entries across all $34$ columns) such that $df_{w^{\mathrm{sing}}_9} \cdot k_i = 0$ on all $125$ modes and the $34 \times 34$ submatrix on the distinguished free coordinates is strictly positive diagonal.
3. Hence $\dim \ker(df_{w^{\mathrm{sing}}_9}) \ge 34$ (and exact $\mathbb{Q}(\sqrt{2})$ RREF confirms $= 34$) and
   $$\operatorname{rank}(df_{w^{\mathrm{sing}}_9}) = 101 < 103 < 105 = \operatorname{rank}(df_{w^F_9}),$$
   **disproving Condition (C2)** of Issue #21. The following odd-$p$ samples in `verify_o6.py` are numerical SVD checks, apart from the exact $(5,9)$ rank above. The two phase vectors are $\alpha_{i+1}=0.17(i+1)+0.05i^2$ and $\alpha=(0,3\pi/4,\ldots,3\pi/4)$; the Fourier column uses the MAIS-O63 rank formula.

| $p$ | $H = 2p - 1$ | $\operatorname{rank}(df_{w^F})$ | $\operatorname{rank}(df_{w^{\mathrm{sing}}})$ (first vector) | $\operatorname{rank}(df_{w^{\mathrm{sing}}})$ (second vector) |
| :-: | :-: | :-: | :-: | :-: |
| $3$ | $5$ | $27$ | $26$ (drop $1$) | $25$ (drop $2$) |
| $5$ | $9$ | $105$ | $103$ (drop $2$) | $101$ (drop $4$) |
| $7$ | $13$ | $229$ | $226$ (drop $3$) | $223$ (drop $6$) |
| $9$ | $17$ | $399$ | $395$ (drop $4$) | $393$ (drop $6$) |

### 4.3 The full singular fit has coefficient $105/2$

Write $F=f-\delta$ at the displayed singular point and $J=dF$. Use analytic coordinates $(y,z)$, where $y$ consists of 101 independent residual components and $z$ consists of the 34 free parameter coordinates from row reduction, translated to the point. This is an invertible chart by the inverse function theorem. Let $K_i$ be the kernel vector with free coordinates the unit vector at index $i$; define $L_i$ analogously for $J^\top$. Use zero-based indices, column order $15j+(X_0,\ldots,X_4,Y_0,\ldots,Y_4,V_0,\ldots,V_4)$ within each unit (real Fourier modes), and row order $25c+5a+b$ for the three mode indices. Take pivots from left to right. Set
$$P=(L_{112},\ L_{24},\ L_{71}-2L_{12},\ L_{122}-L_{121})^\top,$$
where the four rows are the indicated left-kernel functionals. The derivative of $PF$ vanishes. Its tangent Hessian equals $P D^2F$ on the $K_i$, since $PJ=0$ kills the second derivative of the chart.

**Finite certificate.** Use directions
$$U=(K_{37},K_{98},K_{36},K_{66}),\qquad B=(K_{74},K_{131}-K_{132},K_{132},K_{120}).$$
These eight vectors together with the other 26 free columns form a basis. With $H=P D^2F$ one gets
$$H(U_i,U_j)=0,\qquad H(U_i,B_j)=\mathbf1_{i=j} d_i e_i,\qquad d=(-8,2\sqrt2,8,-8\sqrt2/5).$$
Here $e_i$ denotes a coordinate vector in the four projected outputs. For reproducibility, put $s_j=X_j+Y_j$, and for an increment $u$ write $s_j(u)=u_{X,j}+u_{Y,j}$. Compute
$$D^2F[u,v]=2\sum_j\left[V_j s_j(u)s_j(v)+s_j\{u_{V,j}s_j(v)+v_{V,j}s_j(u)\}\right].$$
The final part of `verify_wsing` in `verify_o6.py` implements this formula, with real product-to-sum identities reduced modulo five. It checks all $4(10+16)=104$ entries of these two arrays over $\mathbb Q(\sqrt2)$.

**Why this controls higher orders.** Complexify the chart. In the tangent basis above write $z=(u,b,r)$ with dimensions $4,4,26$. Give $(y,u,b,r)$ weights $(5,2,3,4)$ and consider the holomorphic vector
$$t^{-5}(y', PF(y',u',b',r')),\qquad (y',u',b',r')=(t^5y,t^2u,t^3b,t^4r).$$
In $PF$ linear terms vanish, the unique type of quadratic terms of weight below five vanishes by the certificate, and all terms of degree at least three have weight at least six. Thus this family extends holomorphically to $t=0$ with value $(y,(d_i u_i b_i)_{i=1}^4)$. The complex singularity exponent of this limit at the origin is $101+4=105$ in the convention $\|G\|^{-2c}$ locally integrable for $c$ below the exponent. Indeed each product of two independent complex coordinates has disk sublevel volume of order $a^2(1+\log(1/a))$ for $|u_ib_i|\le a$, by radial integration. Intersecting these four constraints and the 101 disks for $y$ gives the exponent by layer cake, with the free coordinates contributing a constant.

By [Demailly–Kollár, Main Theorem 0.2(1)](https://arxiv.org/abs/math/9910118) applied to the logarithms of the vector norms, the complex exponent of $(y,PF)$ is at least $105$. Indeed the logarithms converge in local $L^1$: they are locally bounded above, converge off the limit zero set, and are bounded below by $\log|y_1|$. For every nonzero $t$ the dilations and common scalar leave the exponent unchanged. Including the other residuals can only increase this exponent because $\|(y,PF)\|\le C\|F\|$.

To pass back to real volume, take a log resolution of the residual ideal over $\mathbb R$, with simple normal crossings after complexification. At a real point where the pullback ideal is generated by $\prod q_i^{a_i}$ and the Jacobian has orders $k_i$, real integrability of $\|F\|^{-s}$ requires $s a_i<k_i+1$ along each divisor. These inequalities hold for every $s<105$ by complex integrability of $\|F\|^{-2s}$ on the complexified resolution, including each divisor meeting the real fiber. Real change of variables and properness then give local integrability for those $s$. Equivalently the squared loss has $\lambda\ge105/2$.

**Matching upper bound.** Each of the four pairs is of the form $(\cos A+\sin B,\sin A+\cos B)$ before squaring. Vary its two angles by independent constant offsets, and multiply its $X,Y$ parts by $e^h,e^{-h}$. Its squared sum becomes $e^{2h}+e^{-2h}+2\sin(A+B)$. The two shifted sine functions per frequency span the same two-dimensional harmonic space near the point, since their initial phases differ by $\pi/2$. Solve the invertible two-by-two system for their output columns and compensate the constants by $V_0$. This supplies $4\cdot3=12$ parameters, plus the $18$ per-unit gauges. The phases recover both offsets of each pair locally, the log ratio of the first unit's two nonconstant amplitudes recovers $2h$, and then the gauges are recovered as in §3.2. This smooth 30-dimensional family gives $\lambda\le(135-30)/2=105/2$. The exponent calculation uses the full analytic residual, without identifying it with a quadratic truncation.

---

## 5. Exact 3-Unit Harmonic Obstruction & General Odd-$p$ Width-Deficit Separation

Two further general results clarify the architecture of both $W_0^{\mathrm{sf}}(p, 2p-1)$ and sub-Fourier fits for all odd $p \ge 5$:

**Theorem 5.1 (3-unit harmonic obstruction, `MAIS_O06.lean`: `three_unit_harmonic_identity`, `three_unit_harmonic_ne_zero`).**
For any real angles $a_1, a_2, a_3 \in \mathbb{R}$,
$$\sin(a_3 - a_2)\,e^{3 i a_1} + \sin(a_1 - a_3)\,e^{3 i a_2} + \sin(a_2 - a_1)\,e^{3 i a_3} = -4\,e^{i(a_1 + a_2 + a_3)}\,\sin(a_1 - a_2)\sin(a_2 - a_3)\sin(a_3 - a_1).$$
In particular, whenever $a_1, a_2, a_3$ are pairwise non-collinear ($\sin(a_i - a_j) \neq 0$), this cyclic triple-harmonic sum is strictly nonzero. The real weights cancelling the first harmonic form a one-dimensional kernel, spanned by the displayed cyclic sines by the two-row determinant formula. Thus no nonzero such weights cancel the third harmonic for these phases. This obstruction concerns blocks with the stated phase and weight constraints.

**Theorem 5.2 (General odd-$p$ width-deficit separation, `MAIS_O06.lean`: `width_deficit_beats_fourier`).**
For every odd $p \ge 5$ and width deficit $k \ge 2$, suppose $W \in W_0(p, 2p - 1 - k)$ is an exact fit with $\|W\| \le R_p$. Then padding $W$ with $k$ zero units produces $(W, 0^k) \in W_0(p, 2p - 1)$ inside the ball $B(0, R_p)$ with
$$\lambda((W, 0^k)) \le \frac{(3p - 2)(2p - 1 - k)}{2} + \frac{k(2p - 1)}{4} < \frac{6p^2 - 10p + 3}{2} \le \lambda(w^F_{2p-1}),$$
where the right-hand inequality holds for both $3 \mid p$ and $3 \nmid p$ (using the exact `MAIS-O63` rank formula $\operatorname{rank}(df_{w^F_{2p-1}}) = 6p^2 - 10p + 3$ when $3 \mid p$ and $6p^2 - 10p + 5$ when $3 \nmid p$). Thus any width-deficit-$(\ge 2)$ interior exact fit automatically beats the canonical Fourier fit $w^F_{2p-1}$ without even requiring extra stratum dimension beyond the trivial $2H_0$ gauge group for nonzero features. More precisely, for a unit with nonzero input sum the two gauges have independent derivatives. At an identically zero input sum one can instead vary the entire output vector freely and translate the two inputs oppositely. Hence every unit supplies at least two independent smooth parameters preserving its contribution.

---

## 6. Lean 4.33.0 Machine-Checked Verification Inventory

The inventory records the component conclusions checked in `MAIS_O06.lean`. The rank equalities, exact base-point recovery and projected Hessian calculation use `verify_o6.py`. The geometric and analytic deductions are in the proof above.

| Theorem | What it certifies |
| :--- | :--- |
| `Wstar_bal_exact_fit` | All $125$ modular-addition equations hold identically for $W^*_{\mathrm{bal}} \in W_0(5, 8)$ over $\mathbb{R}$ via $\mathbb{Z}[\sqrt{5}]$. |
| `Wstar_bal_norm_sq_eq` | Exact norm squared $\|W^*_{\mathrm{bal}}\|^2 = 819277/320 - (179793/160)\sqrt{5}$. |
| `Wstar_bal_in_R5_ball` | Strict interiority $\|W^*_{\mathrm{bal}}\|^2 < (1 + \sqrt{451/10})^2 = R_5^2$. |
| `Wstar_bal_unit2_not_single_freq` | Active unit $j = 2$ has strictly nonzero projections outside $\mathcal{F}_0 + \mathcal{F}_1$ and $\mathcal{F}_0 + \mathcal{F}_2$. |
| `lagrange_mixed_triple_moments` | All $11$ Euler–Jacobi / Lagrange moment identities for the mixed triple of $\Psi_{22}$. |
| `psi22_c1_channel_exact` | Five first-channel scalar identities. |
| `Wstar_padded_beats_fourier` | Arithmetic $(120-22)/2+9/4=205/4<105/2$. |
| `wSing_pair12_id`, `wSing_pair34_id` | Exact pair identities proving $w^{\mathrm{sing}}_{2p-1}(\alpha) \in W_0^{\mathrm{sf}}(p, 2p-1)$ for all odd $p \ge 3$ and all $\alpha$. |
| `wSing_alternating_relation` | Exact alternating bilinear-free identity creating $(p-1)/2$ universal extra kernel vectors for all odd $p \ge 3$. |
| `wSing_shift_branch_exact` | Expansion of an oppositely shifted pair, including the nonconstant term. |
| `wSing_p5_exact_fit`, `wSing_p5_norm_sq_scaled` | Exact $\mathbb{Z}[\sqrt{2}]$ verification of $w^{\mathrm{sing}}_9 \in W_0^{\mathrm{sf}}(5, 9)$ and $\|w^{\mathrm{sing}}_9\|^2 = 451/10 = \|w^F_9\|^2$. |
| `wSing_p5_ker34_annihilates`, `wSing_p5_ker34_indep_diag` | Exact $\mathbb{Z}[\sqrt{2}]$ proof that $34$ linearly independent sparse vectors lie in $\ker(df_{w^{\mathrm{sing}}_9})$. |
| `wSing_p5_rank_refutes_C2` | Arithmetic $135-34=101$ and $101/2<205/4$. |
| `integral_min_sq_le`, `integral_min_eq` | One-variable split integrals of $\min(1,\delta/x)^2$ and $\min(1,\delta/x)$. |
| `three_unit_harmonic_identity`, `three_unit_harmonic_ne_zero` | Exact $3$-unit harmonic obstruction identity and nonvanishing. |
| `width_deficit_beats_fourier` | Scalar width-deficit inequality for $p \ge 5$, $k \ge 2$. |

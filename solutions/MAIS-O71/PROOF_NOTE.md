# Free Energy Asymptotics for Continuous-Input ReLU Networks: A Three-Unit Counterexample to MAIS-O71

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

## Executive Summary

**Problem (MAIS-O71 / MAIS-A6, Question 9.2).** Fix input dimension $r \ge 1$ and width $H \ge 1$, and consider the single-hidden-layer ReLU regression model
$$f_w(x) = c + \sum_{j=1}^H v_j \max(a_j \cdot x + b_j, 0), \qquad x \in [-1, 1]^r,$$
with parameter $w = (c, (a_j, b_j, v_j)_{j=1}^H) \in \mathbb{R}^{1 + H(r+2)}$, uniform inputs $X_i \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}([-1, 1]^r)$, Gaussian outputs $Y_i \mid X_i \sim \mathcal{N}(f_w(X_i), 1)$, and true parameter $w^0$. Given a compact semialgebraic domain $W \ni w^0$, a smooth strictly positive prior density $\varphi$ on $W$, and population Kullback–Leibler divergence
$$K(w) = \frac{1}{2} \mathbb{E}_X\bigl[(f_w(X) - f_{w^0}(X))^2\bigr] = \frac{1}{2^{r+1}} \int_{[-1,1]^r} \bigl(f_w(x) - f_{w^0}(x)\bigr)^2\,dx \not\equiv 0,$$
MAIS-O71 asks whether there exist $\lambda > 0$, an **integer** $m \ge 1$, and $c_0 > 0$ such that both the sublevel-volume expansion (**Display 1**)
$$\int_{\{w \in W : K(w) \le \varepsilon\}} \varphi(w)\,dw = c_0\,\varepsilon^{\lambda}\bigl(\log(1/\varepsilon)\bigr)^{m-1}(1 + o(1)) \qquad (\varepsilon \downarrow 0) \tag{1}$$
and the Bayesian free-energy expansion (**Display 2**)
$$F_n = n S_n + \lambda \log n - (m - 1)\log\log n + O_p(1) \qquad (n \to \infty) \tag{2}$$
hold with the **same** pair $(\lambda, m)$, where $F_n = -\log \int_W \prod_{i=1}^n p(Y_i \mid X_i, w)\,\varphi(w)\,dw$ and $S_n = -\frac{1}{n}\sum_{i=1}^n \log p(Y_i \mid X_i, w^0)$.

**Answer: no.** We construct a full-dimensional domain, with the truth in its interior, at $r=1,H=3$. Its volume pair is $(11/6,1)$, while
$$F_n-nS_n=\tfrac{11}{6}\log n-\tfrac13\log\log n+O_p(1).$$
The upper bound on $F_n$ alone suffices for the contradiction. Both bounds are proved here for this example. The support distinction matters even for (1): if the truth is an isolated point of $W$ and the rest is a closed ball on which $K$ is bounded below by a positive constant, small sublevels have zero Lebesgue volume. Our example avoids that issue.

## 1. The domain and its volume law

Use $t_j=-b_j/a_j$ and $\alpha_j=v_ja_j$. Let $W$ be the image of the product
$$1\le a_j\le2,\quad |t_j|\le1/2,\quad |\alpha_j|\le1,\quad |c|\le1$$
under $b_j=-a_jt_j$, $v_j=\alpha_j/a_j$. This is compact and semialgebraic with absolute Jacobian one. Use the constant probability density on $W$, and the interior truth $a_j=3/2$, $b_j=v_j=c=0$. Hence $f_0=0$, $K=\tfrac14\int_{-1}^1 f_w^2$, nonzero for example at $c=1$ with all jumps zero. The three scale coordinates integrate to one.

Order the knots, multiplying integrals by $3!$ (ties have measure zero). Set
$$(t_1,t_2,t_3)=(t,t+u d,t+d),\quad 0<u<1,\quad 0<d\le1,\qquad q=\alpha_2,\quad s=\sum_j\alpha_j,\quad z=d(uq+\alpha_3).$$
The inverse jumps are $\alpha_1=s-z/d-(1-u)q$, $\alpha_3=z/d-uq$. The absolute knot Jacobian $d$ cancels the inverse jump Jacobian $1/d$, so the measure is a constant times $dc\,ds\,dz\,dt\,du\,dd\,dq$. With $h_y(x)=(x-y)_+$ write
$$f=g+b,\quad g=c+s h_t-(z/d)(h_t-h_{t+d}),\qquad b=q[h_{t+ud}-(1-u)h_t-u h_{t+d}].$$
Here $b$ is a triangular tent supported on $[t,t+d]$, with height in absolute value $|q|u(1-u)d$ and
$$\int b^2=\tfrac13 q^2u^2(1-u)^2d^3.$$
Writing $D^2=c^2+s^2+z^2$, we have $\|g\|_\infty+\operatorname{Var}_{[-1,1]}g\le C D$, where Var is total variation. On $[-1,-1/2]$ the function $f$ equals $c$ and on $[1/2,1]$ it equals $c+s(x-t)-z$. The Gram matrix of $(1,x)$ on that fixed right interval is positive definite. Since $|t|\le1/2$, the two intervals therefore control $D^2$ by $C K$. Applying the triangle inequality to $b=f-g$ and conversely gives uniform constants in
$$K\asymp D^2+q^2u^2(1-u)^2 d^3.\tag{3}$$

Make the substitution $(c,s,z)=\sqrt\varepsilon(C_0,S,Z)$, $d=\varepsilon^{1/3}y$. Its Jacobian is $\varepsilon^{11/6}$. By (3) the transformed sublevel indicator is supported on a fixed box in $(C_0,S,Z,t,u,q)$ and
$$0<y\le C |q u(1-u)|^{-2/3}.$$
This majorant has finite integral, including at all three vanishing factors. For fixed $y>0$ and almost every $(t,u,q)$ in the interior, the domain constraints eventually hold since $z/d\to0$. In $L^2[-1,1]$, $g/\sqrt\varepsilon$ converges to $G=C_0+S h_t-Z\mathbf1_{x>t}$. The scaled tent has fixed squared norm and shrinking support, while $g/\sqrt\varepsilon$ is uniformly bounded for fixed scaled data. Hence
$$K/\varepsilon\longrightarrow \tfrac14\int G^2+\tfrac1{12}q^2u^2(1-u)^2 y^3.$$
The level one has measure zero by conditioning on all variables except $C_0$ (a nonconstant quadratic). The limiting sublevel has positive measure by taking small $C_0,S,Z,y$ and interior $t,u,q$. Dominated convergence proves (1) with some $c_0\in(0,\infty)$ and the unique pair $(11/6,1)$.

## 2. Moving tents raise the integrated likelihood

Let $Y_i=\xi_i$ be the independent standard Gaussian errors. Write $\ell_n(h)=\sum_i(\xi_i h(X_i)-h(X_i)^2/2)$ and $Z_n=\int_W e^{\ell_n(f)}\varphi\,dw$, so $F_n-nS_n=-\log Z_n$. Conditional on the inputs, the errors in increasing input order are independent standard normals. Their largest absolute partial sum is $O_p(\sqrt n)$ by the maximal inequality. Summation by parts thus gives, simultaneously for all functions of bounded variation,
$$\left|\sum_i\xi_i h(X_i)\right|\le O_p(\sqrt n)(\|h\|_\infty+\operatorname{Var} h).\tag{4}$$

Set $d_n=\kappa(\log n/n)^{1/3}$ for a fixed $\kappa>0$ with $4\kappa^3\le1/6$. Restrict to the product region
$$|c|,|s|,|z|\le n^{-1/2},\quad |t|\le1/4,\quad 1/3\le u\le2/3,\quad 1/4\le q\le1/2,\quad d_n/2\le d\le d_n.$$
It lies in $W$ for large $n$ since $|z|/d=o(1)$ uniformly. Its prior mass is a positive constant times $n^{-3/2}d_n$. With probability tending to one every interval of length $d_n$ contains at most $4nd_n$ samples: cover by two adjacent grid cells of length $d_n$ and use a binomial Chernoff bound and a union bound over $O(1/d_n)$ cells. On this event,
$$\sup\Big|\sum_i g(X_i)b(X_i)\Big|\le C\sqrt n\,d_n^2=o(1),$$
while (4) gives $\inf\ell_n(g)\ge-O_p(1)$ on the region.

Let $A_n$ be the normalized product average of $e^{\ell_n(b)}$ on this region. Given $X$, each integrand has mean one and the cross moment for $b,b'$ equals $\exp(\sum_i b(X_i)b'(X_i))$ by the Gaussian moment generating function. This equals one for disjoint supports. The fraction with $|t-t'|<d_n$ is at most $4d_n$. Since $\|b\|_\infty\le d_n$, on the input count event
$$\operatorname{Var}(A_n\mid X)\le 4d_n\exp(4nd_n^3)\le4d_n n^{1/6}=o(1).$$
Thus $A_n\to1$ in probability. Integrating $\ell_n(f)=\ell_n(g)+\ell_n(b)-\sum_i g(X_i)b(X_i)$ in exponential form now gives
$$Z_n\ge n^{-3/2}d_n\exp(-O_p(1)),\qquad F_n-nS_n\le\tfrac{11}{6}\log n-\tfrac13\log\log n+O_p(1).$$
In particular $F_n-nS_n-\tfrac{11}{6}\log n\to-\infty$ in probability. This contradicts (2) with the pair forced by (1).

## 3. Matching bound for this domain

For a large fixed $A$, let $E_n=\{K\le A\log n/n\}$. The contribution of its complement to $Z_n$ is $O_p(n^{-3})$. Here are the details. On the fixed box the functions are uniformly bounded, Lipschitz in the ten parameters in sup norm, and admit a mesh $n^{-3}$ with $O(n^{30})$ centers. For a center with $K\ge A\log n/(2n)$, Bernstein's inequality for $f(X_i)^2$ (variance $\le C K$) gives $\sum_i f(X_i)^2\ge nK$ except with probability $\le e^{-c_1 nK}$. Given the inputs the linear noise term is Gaussian of variance $\sum_i f(X_i)^2$, so except with further probability $\le e^{-nK/32}$, $\ell_n(f)\le-nK/4$. Take $A$ large enough for the union bound and $A/8>4$. The sup error in $K$ is $O(n^{-3})$ and in $\ell_n$ is $O(n^{-3})(n+\sum_i|\xi_i|)=O_p(n^{-2})$, which proves the assertion.

Split the sum in $\ell_n(f)$ at the interval $[t,t+d]$. Outside it $f=g$. The truncated function $g\mathbf1_{x\notin[t,t+d]}$ has sup norm plus variation $O(D)$, and its empirical squared norm is at least $c_2 nD^2$ with probability tending to one, uniformly by the fixed two outer intervals used for (3) and the law of large numbers for their empirical Gram matrices. Completing the square after (4) gives
$$\ell_{\rm out}\le O_p(1)-c_3 nD^2.$$
The inside likelihood $e^{\ell_{\rm in}}$ has conditional mean one for each fixed parameter. On pulling the common $e^{O_p(1)}$ bound outside the integral, Tonelli and (3) give
$$\mathbb E\int_{E_n}e^{-c_3 nD^2}e^{\ell_{\rm in}}\varphi\,dw\le C n^{-3/2}(A\log n/n)^{1/3}.$$
Indeed the Gaussian integral over $(c,s,z)$ gives $O(n^{-3/2})$ and the allowed $d$-length is at most $C(A\log n/n)^{1/3}|qu(1-u)|^{-2/3}$. Markov's inequality completes the matching bound. This proof uses neither an independence assumption on the two integrated likelihoods nor a rank count for higher-dimensional ridge collisions.

## 4. Verification scope

`ReLUFreeEnergyO71.lean` checks the tent geometry (`tent_bump_jump_identities`, `tent_bump_zero_outside`, `tent_bump_l2_sq`), Gaussian integrals, the scalar overlap estimate and uniqueness of the volume pair. `mais_o71_refuted_for_all_H_ge_3` is an implication for abstract volume and tail functions. Sections 1–2 supply its hypotheses for $H=3$ by direct integration and probability bounds. The further cluster-weight inequalities in the file are arithmetic statements; this note makes no general collision-volume assumption. `verify_o71.py` checks component identities and numerical bounds.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#49](https://github.com/Math-for-AI-Safety/MAIS/issues/49) (`@jwcodes12`, 2026-11-23): MAIS-O71: a Lean-checked three-unit ReLU counterexample and a fractional log log n correction (candidate-solution).

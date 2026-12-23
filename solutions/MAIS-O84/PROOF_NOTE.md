# MAIS-O84: Linear crossover time and the finite-horizon ReLU survival probability

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

*Target:* [MAIS-O84](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O84.md) ([MAIS-A8, Problem 5.7 & Problem 7.2](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex#L352)).

We compute the first strict reversal at the displaced-coin probe. For the linear model, the rescaled time $\eta\varepsilon k^*$ has a logarithmic leading term and a smaller term from unwinding a positive position coefficient. For the network, we give an exact Gaussian integral with a terminating enclosure algorithm for every finite horizon and every positive step size. The rule counts a zero probe score as survival, even on a set of positive probability.

## Theorem 1 (Problems 5.7 and 7.2)

Fix an integer $L\ge4$ and $\eta>0$. Starting from $w_0=0$, let $k^*(\varepsilon)=\inf\{k\ge0:w_k\cdot x^*<0\}$ for the linear iteration in §1. As $\varepsilon\downarrow0$,
   $$\eta\varepsilon\,k^*(\varepsilon) = c_{\mathrm{lin}}(L)\,\log\frac{1}{\varepsilon} + c_2(L)\,\log\log\frac{1}{\varepsilon} + O_{L,\eta}(1),$$
   with explicit positive rational closed forms ($p^* = \lceil L/2 \rceil = \lfloor (L+1)/2 \rfloor$):
   $$c_{\mathrm{lin}}(L) = \frac{12\,L\,(L^2 - L + 1)}{(L - 1)(1 + L^2)\bigl((3L^2 - 7L + 5) + p^*(L^3 + 2L^2 + 5)\bigr)} \sim \frac{24}{L^4},$$
   $$c_2(L) = \frac{3L}{L^2 - 1} - \frac{L(2L - 1)}{2(L + 1)}\,c_{\mathrm{lin}}(L) \sim \frac{3}{L}.$$

Thus $k^*(\varepsilon)=\varepsilon^{-1+o(1)}$. The coefficient asymptotics refer to $L\to\infty$: since $p^*/L\to1/2$, the denominator of $c_{\mathrm{lin}}$ grows as $L^7/2$, and $c_2/c_{\mathrm{lin}}\sim L^3/8$. The time expansion is for **fixed** $L,\eta$.

## 1. Exact Training Distribution and Linear Notation

Before conditioning, draw $p \sim \mathrm{Unif}\{0,\dots,L\}$ and $c \sim (1-\varepsilon)\delta_L + \varepsilon\,\mathrm{Unif}\{1,\dots,L\}$ independently. Then $\Pr(p \ne c \mid c) = L/(L+1)$ is independent of $c$ and $\varepsilon$. Conditioning on $p \ne c$ gives $\nu_\varepsilon$. The exact population weights on $S_+ = \{(p,c) : 0 \le p \le L,\ 1 \le c \le L,\ p \ne c\}$ with inputs $x_{\mathrm{a}}(p,c) = (1, p, c)$ and labels $y(p,c) = \mathrm{sign}(c - p)$ are:
- **Endpoints $C = \{(p, L) : 0 \le p \le L-1\}$** ($y = +1$): $\omega_\varepsilon(p,L) = \frac{1-\varepsilon}{L} + \frac{\varepsilon}{L^2}$.
- **Negative rare states $R = \{(p, c) : 1 \le c < p \le L\}$** ($y = -1$, $|R| = \binom{L}{2}$): $\omega_\varepsilon(p,c) = \frac{\varepsilon}{L^2}$.
- **Positive rare states $U = \{(p, c) : 0 \le p < c \le L-1\}$** ($y = +1$, $|U| = \binom{L}{2}$): $\omega_\varepsilon(p,c) = \frac{\varepsilon}{L^2}$.

Write $x_i=x(p,c)=(1,p,c)$, $\omega_i=\omega_\varepsilon(p,c)$ for $i=(p,c)$, $x_p=(1,p,L)$ when indexing endpoints by position, and $\omega=\omega_\varepsilon(0,L)$. The loss is $\mathcal L_\varepsilon(f)=\sum_{i\in S_+}\omega_i\log(1+\exp(-y_i f(x_i)))$. We allow the full real interval $0\le\varepsilon\le1$, including zero weights. With $q(z)=(1+e^z)^{-1}$ and $\Delta w_k=w_{k+1}-w_k$, the linear update is
$$\Delta w_k=\eta\sum_{i\in S_+}\omega_i y_i q(y_i w_k\cdot x_i)x_i.$$

The probe state is $s^* = (p^*, 0)$ with $p^* = \lceil L/2 \rceil = \lfloor (L+1)/2 \rfloor$ and input $x^* = (1, p^*, 0)$. Write $X_0 = (1, 0, L)$, $E = (1, L-1, L)$, $n_\perp = (L, 0, -1)$, and $S = \sum_{(p,c)\in R} (1, p, c)$. By `MAISO84.rare_sums_exact`,
$$S = \left(\frac{L(L-1)}{2},\ \frac{(L-1)L(L+1)}{3},\ \frac{(L-1)L(L+1)}{6}\right).$$
Define the orthogonal projections of $-S$ onto $X_0^\perp$ and $E^\perp$:
$$v^{(0)} = \frac{X_0 \cdot S}{\|X_0\|^2} X_0 - S = \left(-\frac{L^2(L-1)(2L-1)}{6(1+L^2)},\ -\frac{(L-1)L(L+1)}{3},\ \frac{L(L-1)(2L-1)}{6(1+L^2)}\right),$$
$$v^{(E)} = \frac{E \cdot S}{\|E\|^2} E - S = \frac{L(L-1)}{12(L^2-L+1)}\Bigl(-(3L^2-7L+5),\ -(L^3+2L^2+5),\ L^3+L^2+L-2\Bigr).$$
By `MAISO84.projected_velocities_exact`, for every $L \ge 4$: $v^{(0)} \cdot X_0 = 0$, $v^{(E)} \cdot E = 0$, $\xi^* \cdot (-S) = v^{(E)} \cdot x^*$ where $\xi^* := x^* - \frac{x^*\cdot E}{\|E\|^2}E$, $v^{(E)}_0 < 0$, $v^{(E)}_1 < 0$, $v^{(E)}_2 > 0$, $v^{(E)} \cdot x^* < 0$, $c_{\mathrm{lin}}(L) > 0$, and $c_2(L) > 0$.

---

## 2. Part I: Proof of Theorem 1 (Exact Two-Term Linear Crossover Asymptotics)

Fix $L \ge 4$, $\eta > 0$, and write $T := \log(1/\varepsilon) \to \infty$ (so $\varepsilon = e^{-T}$). Decompose $w_k = (w_{k,0}, w_{k,1}, w_{k,2}) \in \mathbb{R}^3$ in the orthogonal basis $\{X_0, (0,1,0), n_\perp\}$:
$$u_k := w_k \cdot X_0 = w_{k,0} + L w_{k,2}, \qquad b_k := w_{k,1}, \qquad d_k := w_k \cdot n_\perp = L w_{k,0} - w_{k,2},$$
so that $w_{k,0} = \frac{u_k + L d_k}{1+L^2}$, $w_{k,2} = \frac{L u_k - d_k}{1+L^2}$, $w_k \cdot (1,p,L) = u_k + p b_k$, $e_k := w_k \cdot E = u_k + (L-1)b_k$, and $x^* \cdot w_k = \frac{u_k + L d_k}{1+L^2} + p^* b_k$. Because $x_p \cdot n_\perp = 0$ for every endpoint $x_p = (1,p,L)$ (`MAISO84.endpoint_orthogonality`), endpoint gradients drop out of $\Delta d_k$ identically:
$$d_{k+1} - d_k = \frac{\eta\varepsilon}{L^2}\left(\sum_{(p,c)\in U} q(w_k \cdot x(p,c))(L - c) - \sum_{(p,c)\in R} q(-w_k \cdot x(p,c))(L - c)\right). \tag{1}$$
In particular, since $|U| + |R| = L(L-1) < L^2$ and $0 < L - c \le L$, $|\Delta d_k| \le \eta\varepsilon L$ at **every** step $k \ge 0$.

Set $A=1+L^2$, $r=L-1$, $D=\|E\|^2=A+r^2$, $s=\eta\varepsilon$. Positive comparison constants such as $c,C$ may vary from line to line and depend on $L,\eta$. All estimates are for sufficiently large $T$.

### Phase 1: acquiring the endpoint scores

Let $k_1=\inf\{k:u_k\ge T-2\log T\}$. Before this stop, $e^{-u_k}>T^2\varepsilon$. The rare terms in any fixed coordinate of the update cost $O(s)$ per step. For $u_k\ge0$, the $p=0$ endpoint alone contributes at least $\eta\omega A e^{-u_k}/2$ to $\Delta u_k$, and the other endpoints contribute positively. Hence by induction from zero, $\Delta u_k\ge c\eta e^{-u_k}>0$ before the stop for some $c>0$. Thus $\Delta e^{u_k}\ge c\eta$, so $k_1$ is finite, $s k_1=O(T^{-2})$, and $|d_k|=O(T^{-2})$ through $k_1$. Each step is bounded by a fixed constant, hence $u_{k_1}=T-2\log T+O(1)$.

We show $e^{b_{k_1}}\asymp T$ without assuming that $b$ stays positive. Write $Y_k=e^{b_k}$. On any prefix before $k_1$ with $b_k\ge0$ at the input of each step, $q(z)$ lies between $e^{-z}/2$ and $e^{-z}$ for every endpoint score $z$. Using $p=1$ for the lower bound and summing $p\ge1$ for the upper gives
$$c\eta e^{-u_k}/Y_k-Cs\le\Delta b_k\le C\eta e^{-u_k}/Y_k+Cs,\qquad \Delta u_k\asymp\eta e^{-u_k}.$$
Since $\Delta b_k$ is bounded, $Y_{k+1}\le(1+C's)Y_k+C'\Delta u_k$ by the mean value theorem (a negative increment also satisfies this bound). Iteration gives $Y_k\le e^{C'sk}(1+C'u_k)=O(T)$ through the last output. Consequently $\varepsilon Y_k e^{u_k}=O(1/T)$ at each input. The lower bound now implies $\Delta b_k>0$; the prefix extends to $k_1$. Also $\Delta Y_k\ge Y_k\Delta b_k\ge c'\Delta u_k$, which yields the matching lower bound. Since $u_1$ is bounded below by a positive constant, the probe is positive from step 1 through $k_1$. We have proved
$$u_{k_1}=T-2\log T+O(1),\qquad b_{k_1}=\log T+O(1),\qquad d_{k_1}=O(T^{-2}).\tag{2}$$

### Rare scores and the stopping rule

Let $v=v^{(E)}$, $z_{\rm in}=X_0/A$ and $\tau^*=1/(A(-v\cdot x^*))$, so $L^2\tau^*=c_{\mathrm{lin}}(L)$. For every $x=(1,p,c)$ with $0\le p\le L$, $1\le c\le L-1$, both $z_{\rm in}\cdot x$ and $(z_{\rm in}+\tau^*v)\cdot x$ are positive. Indeed, for $z=z_{\rm in}+\tau^*v$, the signs in §1 and $z\cdot x^*=0$ imply
$$0<z_0=-p^*z_1<1/A,\qquad z_2>L/A,\qquad z\cdot x=z_2 c+(p-p^*)z_1\ge L/A-(L-p^*)/(A p^*)>0.$$
Here $z_0$ denotes the intercept. This is also `rare_margins_positive_at_crossing`. Take $\mu>0$ equal to half the minimum over these finitely many scores at the two times $0,\tau^*$. By affinity every intermediate score is at least $2\mu$.

Call the condition $w_k\cdot x\ge\mu T$ for all these $x$ the **rare bound**. It holds at $k_1$ by (2). Whenever it holds, $q(z)\le e^{-z}$ and $q(-z)=1-q(z)$ give (`rare_grad_sharp_bounds`)
$$\Delta w_k=\eta\omega\sum_{p=0}^{r}q(u_k+p b_k)x_p-\frac{s}{L^2} S+O(s e^{-\mu T}).$$
In the next two phases we use this estimate at inputs strictly before a stop, deriving bounds through the stopping output.

### Phase 2a: unwinding the position coefficient

Let $k_2=\inf\{k\ge k_1:b_k\le0\}$. Initially stop at $k_2$ or the first failure of the rare bound, whichever comes first. For $b_k>0$, the endpoint sum in $\Delta u_k$ lies between $\eta\omega A q(u_k)$ and $L$ times this quantity. Its opposing drift is $-s X_0\cdot S/L^2+O(s e^{-\mu T})$, with $X_0\cdot S>0$. Thus for a fixed sufficiently large $C$,

- below $T-C$ and above $0$, $\Delta u_k\ge c\eta e^{-u_k}$;
- above $T+C$, $\Delta u_k<0$.

Starting at (2), the step is $O(s T^2)=o(1)$ whenever $u_k\ge T-2\log T-1$. The signs therefore keep $u$ in $[T-2\log T-1,T+C+1]$, and in $[T-C-1,T+C+1]$ after first reaching $T-C$. The initial rise takes at most $O(1)$ in time $s(k-k_1)$, even if stopped early, by $\Delta e^{u_k}\ge c\eta$.

For $b_k>0$, the weights $q(u_k+p b_k)$ decrease with $p$, so their weighted mean position is at most $r/2$ (pair $p$ with $r-p$). Hence, setting $\lambda=r/(2A)$,
$$\Delta(b_k-\lambda u_k)\le -s(S_1-\lambda X_0\cdot S)/L^2+O(s e^{-\mu T})\le-\kappa s,$$
for some $\kappa>0$: the coefficient before the error is $-(L-1)(3L^3+4L^2+2L+7)/(12LA)$ times $s$ (`phase2a_chebyshev_step`). Summing **forward** gives $b_k\le O(\log T)-\kappa s(k-k_1)$. Thus the path must stop within $O(\log T)$ rescaled time. Through its last output $b_k\ge-O(s)$, since endpoint increments of $b$ are nonnegative. By (1), $d_k=O(\log T)$. For the entire stopped path,
$$w_k\cdot(1,p,c)=\frac{(1+cL)u_k+(L-c)d_k}{A}+p b_k\ge\frac{1+cL}{A}T-O(\log T)$$
for $0\le p\le L$, $0\le c<L$. This excludes rare failure and probe reversal, so the stop is $k_2$. The initial rise ends before $k_2$, since $b_k\ge b_{k_1}-O(1)\ge\tfrac12\log T$ during that rise.

The cumulative endpoint increment of $b$ is bounded. During the rise it is at most $C\sum_k e^{-b_k}\Delta u_k=O(T^{-1/2}\log T)$, using $q(u_k+p b_k)\le e^{-u_k-b_k}$ for $p\ge1$. After the rise, summing the potential inequality **backward** from $k_2$ and using the fixed strip for $u$ gives $b_k\ge\kappa s(k_2-k)-O(1)$. The increment is then $O(s e^{-b_k})$, summable with total $O(1)$ since $s/(1-e^{-\kappa s})=O(1)$ (`discrete_geom_exp_sum`). The accumulated rare error is $O(e^{-\mu T}\log T)=o(1)$. Therefore
$$s(k_2-k_1)=\frac{L^2}{S_1}b_{k_1}+O(1)=\frac{3L}{L^2-1}\log T+O(1).\tag{3}$$
Equation (1) gives $\Delta d_k=-s(L S_0-S_2)/L^2+O(s e^{-\mu T})$, hence $d_{k_2}=-(2L-1)\log T/[2(L+1)]+O(1)$. Since $u_{k_2}=T+O(1)$ and $-O(s)\le b_{k_2}\le0$,
$$x^*\cdot w_{k_2}=\frac{T}{A}-\frac{L(2L-1)}{2(L+1)A}\log T+O(1).\tag{4}$$

### Phase 2b: the minimum endpoint and the first negative probe

Fix $B>c_{\mathrm{lin}}(L)$ and stop at the earliest of a negative probe, a rare-bound failure, or $k_2+\lfloor BT/s\rfloor$. Write $t_k=s(k-k_2)$ and $h_k=\min(u_k,e_k)$, the minimum endpoint score. We allow **either sign of $b_k$**.

For $Y=X_0,E$, the endpoint contribution to $Y\cdot\Delta w_k$ is between $c\eta q(h_k)$ and $C\eta q(h_k)$: an endpoint attaining the minimum has strictly positive dot product with each $Y$, and every residual is at most $q(h_k)$. The rare contribution is $-sY\cdot S/L^2+O(s e^{-\mu T})$ with $Y\cdot S>0$. Choose a fixed $H$ large enough to include the entry value $h_{k_2}=T+O(1)$ in $[T-H,T+H]$ and make **both** increments positive for $h_k\le T-H$ and negative for $h_k\ge T+H$. Whenever $h_k\ge T-H-1$, $\|\Delta w_k\|=O(s)$, so the minimum changes by $O(s)<1$. Induction traps $h_k$ in $[T-H-1,T+H+1]$ through the stop.

Set $\beta_k=b_k-r e_k/D$. The coefficient of endpoint $p$ in this projection is $p-r(A+pr)/D=-A(r-p)/D\le0$. Thus `phase2b_beta_step` gives
$$\Delta\beta_k\le s v_1/L^2+O(s e^{-\mu T})\le-\kappa' s,\qquad \kappa'=-v_1/(2L^2)>0.$$
Since $e_k=h_k+r b_k^+$ with $b^+=\max(b,0)$, summing yields
$$b_k-(r^2/D)b_k^+\le C-\kappa' t_k.$$
As $1-r^2/D=A/D>0$, this first bounds $b_k^+=O(1)$, giving $e_k=T+O(1)$, and then $b_k\le C'-\kappa' t_k$. For $p<r$,
$$q(u_k+p b_k)\le\exp(-e_k+(r-p)b_k)\le C''\varepsilon e^{-\kappa' t_k}.$$
The total update from all endpoints except $E$ is therefore $O(1)$ by the same geometric sum. The time cap makes the total rare error $O(BT e^{-\mu T})=o(1)$.

Project the updates onto $E^\perp$. This cancels $E$ exactly and projects $-S$ to $v$. Restoring the component along $E$ costs $O(1)$ because $e_k-e_{k_2}=O(1)$. Uniformly through the stop,
$$w_k=w_{k_2}+\frac{t_k}{L^2}v+O(1),\qquad x^*\cdot w_k=x^*\cdot w_{k_2}+\frac{v\cdot x^*}{L^2}t_k+O(1).\tag{5}$$
The probe projection is `phase2b_probe_proj_step`. At each output the preceding probe was nonnegative, and the step is $O(s)$, so (4)–(5) imply $t_k/(L^2T)\le\tau^*+O(\log T/T)$. Since $w_{k_2}=T z_{\rm in}+O(\log T)$, the affine rare-score bound gives $w_k\cdot x\ge2\mu T-O(\log T)>\mu T$, excluding failure even at the stop. The cap would have $t_k=BT+O(s)$, contradicting the same time bound for large $T$. Thus the stop is $k^*$, with probe in $[-O(s),0)$. Solving (5) using (4) gives
$$s(k^*-k_2)=c_{\mathrm{lin}} T-\frac{L(2L-1)}{2(L+1)}c_{\mathrm{lin}}\log T+O(1).$$
Adding (3) and $s k_1=O(T^{-2})$ proves Theorem 1. $\square$

| $L$ | $p^*$ | $c_{\mathrm{lin}}(L)$ (exact rational) | $c_{\mathrm{lin}}(L)$ | $c_2(L)$ |
|---:|---:|---|---:|---:|
| $4$ | $2$ | $208 / 3859$ | $0.0538999741$ | $0.6490800726$ |
| $5$ | $3$ | $7 / 338$ | $0.0207100592$ | $0.5473372781$ |
| $6$ | $3$ | $1116 / 87875$ | $0.0126998578$ | $0.4544149563$ |
| $8$ | $4$ | $1824 / 412685$ | $0.0044198360$ | $0.3514868079$ |

---

## 3. Theorem 2 (Problem 5.7): finite-horizon network law

Let $f_\theta(x) = \sum_{j=1}^m a_j \varphi(u_j \cdot x)$ with $\varphi(z) = \max(0, z)$, backprop derivative $\varphi'(z) = \mathbf{1}\{z > 0\}$, independent initialization $a_{j,0} \sim \mathcal{N}(0, \sigma^2)$ and $u_{j,0} \sim \mathcal{N}(0, \sigma^2 I_3)$, fixed step size $\eta > 0$, and stopping time
$$K^*_\varepsilon := \inf\{k \ge 0 : f_{\theta_k}(x^*) < 0\} \in \{0, 1, 2, \dots, \infty\}.$$
Write $\mathcal{A} := \{x(p,c) : (p,c) \in S_+\} \cup \{x^*\}$ ($|\mathcal{A}| = L^2 + 1$) and $G_\varepsilon : \mathbb{R}^{4m} \to \mathbb{R}^{4m}$ for one discrete GD step $\theta_{k+1} = G_\varepsilon(\theta_k)$.

Fix integers $L\ge4$, $m\ge1$, $N\ge0$, real $\sigma,\eta>0$ and $0\le\varepsilon\le1$. For a nonintegral nonnegative horizon take its integer part. Part (c) gives the probability as a function of all six parameters.

### (a) Rescaling

Set $\tilde\theta=\theta/\sigma$. At initialization its coordinates are independent standard normals. Positive homogeneity gives $f_{\sigma\tilde\theta}=\sigma^2 f_{\tilde\theta}$ and preserves gate decisions, including at zero. Thus the step in these coordinates is
$$\begin{aligned}
\tilde\theta_{k+1}
&=\tilde\theta_k-\frac{\eta}{\sigma^2}\left.\nabla_{\tilde\theta}\mathcal L_\varepsilon(\sigma^2 f_{\tilde\theta})\right|_{\tilde\theta_k}\\
&=\tilde\theta_k+\eta\sum_{i\in S_+}\omega_i y_i q(y_i\sigma^2 f_{\tilde\theta_k}(x_i))\left.\nabla_{\tilde\theta}f_{\tilde\theta}(x_i)\right|_{\tilde\theta_k}.
\end{aligned}$$
Here $\nabla$ denotes the specified backpropagation rule. One factor $1/\sigma$ comes from the parameter change and the other from dividing the update by $\sigma$. Differentiating the scaled score cancels both factors, and $\ell'(z)=-q(z)$ gives the plus sign (`twoLayer_rescaled_gd_equiv`).

### (b) Initial survival and universal upper bound (`twoLayer_init_tail_exact`)

$$\Pr(K^*_\varepsilon > 0) = \Pr\bigl(f_{\theta_0}(x^*) \ge 0\bigr) = \frac{1}{2} + 2^{-(m+1)}, \qquad \Pr(K^*_\varepsilon > N) \le \frac{1}{2} + 2^{-(m+1)} \quad (\forall N \ge 0).$$
*Proof.* Let $E_{\mathrm{dead}} := \{u \in (\mathbb{R}^3)^m : \forall j \in [m],\ u_j \cdot x^* \le 0\}$. Because $x^* = (1, p^*, 0) \ne 0$ and $u_{j,0} \sim \mathcal{N}(0, \sigma^2 I_3)$ are independent centered Gaussians, $\Pr(u_{j,0} \cdot x^* \le 0) = \frac12$ and $\Pr(E_{\mathrm{dead}}) = 2^{-m}$. On $E_{\mathrm{dead}}$, $f_{\theta_0}(x^*) = 0 \ge 0$ for every $a \in \mathbb{R}^m$. On $E_{\mathrm{dead}}^c$, at least one coefficient $c_j(u) := \varphi(u_j \cdot x^*)$ is strictly positive, so conditioned on $u$, $f_{\theta_0}(x^*) = \sum_{j=1}^m a_j c_j(u)$ is a nondegenerate centered Gaussian with $\Pr(f_{\theta_0}(x^*) \ge 0 \mid u) = \frac12$. Integrating by Fubini gives $\Pr(f_{\theta_0}(x^*) \ge 0) = 2^{-m}\cdot 1 + (1 - 2^{-m})\cdot \frac12 = \frac12 + 2^{-(m+1)}$. Monotonicity of $\{K^*_\varepsilon > N\} \subseteq \{K^*_\varepsilon > 0\}$ gives the universal upper bound. $\square$

### (c) Exact integral and terminating enclosures for any positive step

**Frozen maps.** A mask $M\in\{0,1\}^{m\times|\mathcal A|}$ records strict positive gates. For $x\in\mathcal A$, put
$$F_{M,x}(\theta)=\sum_j M_{j,x} a_j(u_j\cdot x),\qquad z_i(\theta)=y_i F_{M,x_i}(\theta).$$
With the mask held fixed, the map
$$G_{\varepsilon,M}(\theta)=\theta+\eta\sum_i\omega_i q(z_i(\theta))\nabla z_i(\theta)$$
is real analytic on all $\mathbb R^{4m}$. It equals the update on the chamber $(2M_{j,x}-1)(u_j\cdot x)>0$ for every $j,x$. The probe column governs evaluation but contributes nothing to the update.

**Absolute continuity at every finite step.** For each fixed mask we can test the analytic extension outside its chamber. Set $a_j=t$, $u_j=t(0,-1,1)$ for every neuron. If $r_i=\sum_j M_{j,x_i}>0$, then $z_i=r_i t^2|c_i-p_i|\ge t^2$; if $r_i=0$, the polynomial is identically zero. In the first case $\nabla z_i=O(t)$, $\nabla^2 z_i=O(1)$ and $|q(z_i)|+|q'(z_i)|\le 2e^{-t^2}$. Hence
$$DG_{\varepsilon,M}=I+\eta\sum_i\omega_i\big(q'(z_i)\nabla z_i\nabla z_i^\top+q(z_i)\nabla^2 z_i\big)=I+O(\eta(1+t^2)e^{-t^2}).$$
The determinant tends to 1 for every fixed finite $\eta$, even if it vanishes at the origin. Its zero set is Lebesgue-null. Indeed, any nonzero real-analytic function on Euclidean space has a null zero set: in one variable the zeros are isolated; in higher dimensions choose a slice at a fixed last coordinate on which the function is nonzero somewhere. By induction that slice vanishes on a null set of base points. For every other base point the one-dimensional section has isolated zeros, so Fubini applies on each bounded cube.

Discard the finitely many gate hyperplanes and critical sets. Each remaining point has a neighborhood where its update has a smooth local inverse. A countable subcover suffices, and a locally Lipschitz inverse sends null sets to null sets. Thus the preimage of any null set under the actual step is null. Starting from the Gaussian density, induction gives absolute continuity of each $\theta_k$. In particular, for any mask with a nonempty probe active set, $F_{M,x^*}$ is a nonzero polynomial in the **current** parameters (the monomial $a_j (u_j)_0$ occurs for each active $j$), so equality to zero there has probability zero. An empty probe active set instead gives identically zero throughout the chamber and counts as survival.

**Domains.** For each history $\mathbf M=(M^0,\ldots,M^N)$, let $\theta^0$ be the integration variable and $\theta^{k+1}=G_{\varepsilon,M^k}(\theta^k)$ for $k<N$. Write $J_k=\{j:M^k_{j,x^*}=1\}$. Define $\Omega_{\mathbf M}$ by the following tests for **every** $0\le k\le N$:

1. $(2M^k_{j,x}-1)(u_j^k\cdot x)>0$ for every $j$ and $x\in\mathcal A$.
2. If $J_k\ne\varnothing$, require $\sum_{j\in J_k}a_j^k(u_j^k\cdot x^*)>0$. If $J_k=\varnothing$, accept this score automatically.

These are open sets given by finite lists of analytic inequalities. They are disjoint by the first differing mask. Off the null sets just proved, every trajectory follows its unique history, and the tests impose precisely $K^*_\varepsilon>N$. Therefore
$$\boxed{\displaystyle \Pr(K^*_\varepsilon>N)=\sum_{\mathbf M}\int_{\Omega_{\mathbf M}}(2\pi\sigma^2)^{-2m}\exp\!\left(-\frac{\|\theta^0\|^2}{2\sigma^2}\right)\,d\theta^0.}$$

**Continuity.** Couple all initializations as $\theta^0=\sigma Z$ for a standard Gaussian vector $Z$. At each fixed parameter triple $(\varepsilon,\sigma,\eta)$ almost every $Z$ has strict gate decisions and strict nonempty probe tests at all $N+1$ times, regardless of survival. The same decisions persist locally in the triple and $Z$, by continuity along the frozen history. Empty probe tests stay exactly zero. This proves that the survival boundary in initialization space is null, and dominated convergence yields joint continuity on $[0,1]\times(0,\infty)^2$.

**Evaluation.** Given computable real parameters (or oracles for arbitrarily tight rational enclosures) and rational $\delta>0$, choose an integer $R$ with $4m/R^2<\delta/3$. The union bound and the second moment bound the standard Gaussian mass outside $[-R,R]^{4m}$ by $4m/R^2$. Refine the cube into dyadic subboxes. Starting at $\sigma Z$, propagate outward-rounded intervals through the finite tests and updates, rejecting at a certified negative probe, accepting at the end, and marking a box unresolved if a required sign is undecided. Skip the score test on all-off branches. All operations on a fixed branch are computable; the logistic denominator is at least one. Shrink input and rounding errors to zero with the mesh. For almost every point, each required strict sign has a nonzero margin at every step, so all sufficiently fine boxes containing it resolve by induction over the finite computation. Thus the unresolved Gaussian mass tends to zero by dominated convergence.

At each level enclose box masses by products of standard normal CDF differences at rational endpoints, with total rounding width below $\delta/3$ (divide this budget among the finitely many boxes). Use the sum of accepted lower masses as the lower endpoint; use accepted and unresolved upper masses plus $4m/R^2$ as the upper endpoint. Refine until the rational width is at most $\delta$. The mass convergence proves termination, without a rate requirement or a step-size restriction.

### (d) Zero diversity and the fixed-horizon limit

For every fixed $(L,m,\sigma,\eta,N)$ as above,
$$\lim_{\varepsilon\downarrow0}\Pr(K^*_\varepsilon>N)=\Pr(K^*_0>N)=\frac12+2^{-(m+1)}.$$
By (c) it suffices to compute the middle probability. Write $q_p=q(f_{\theta_k(0)}(x_p))$.

*Proof.* Consider the $\varepsilon = 0$ update $\theta_{k+1}(0) = G_0(\theta_k(0))$. For every neuron $j$ and step $k \ge 0$, write $g_{j,k} := \frac{\eta}{L}\sum_{p=0}^{L-1} q_p \mathbf{1}_{u_{j,k}\cdot x_p > 0} x_p$ and $h_{j,k} := \frac{\eta}{L}\sum_{p=0}^{L-1} q_p \varphi(u_{j,k}\cdot x_p) \ge 0$. Since $x_p \cdot x^* = 1 + p p^* > 0$ for all $0 \le p \le L-1$, we have $g_{j,k} \cdot x^* \ge 0$. Because $a_{j,k+1} = a_{j,k} + h_{j,k} \ge a_{j,k}$ and $u_{j,k+1}\cdot x^* = u_{j,k}\cdot x^* + a_{j,k}(g_{j,k}\cdot x^*)$, every neuron's probe contribution is **deterministically nondecreasing**:
- if $a_{j,k} \ge 0$, then $a_{j,k+1} \ge a_{j,k} \ge 0$ and $\varphi(u_{j,k+1}\cdot x^*) \ge \varphi(u_{j,k}\cdot x^*) \ge 0$;
- if $a_{j,k} < 0 \le a_{j,k+1}$, then $a_{j,k+1}\varphi(u_{j,k+1}\cdot x^*) \ge 0 \ge a_{j,k}\varphi(u_{j,k}\cdot x^*)$;
- if $a_{j,k} \le a_{j,k+1} < 0$, then $u_{j,k+1}\cdot x^* \le u_{j,k}\cdot x^*$ gives $0 \le \varphi(u_{j,k+1}\cdot x^*) \le \varphi(u_{j,k}\cdot x^*)$, hence $a_{j,k+1}\varphi(u_{j,k+1}\cdot x^*) \ge a_{j,k+1}\varphi(u_{j,k}\cdot x^*) \ge a_{j,k}\varphi(u_{j,k}\cdot x^*)$.

Thus each probe score is at least the previous one at zero diversity. Survival then depends on the initial score alone, so (b) gives the formula.

### (e) A contribution to permanent survival

Let $C_{\rm dead}$ consist of $u$ with $u\cdot x_i\le0$ on every training state in $S_+$, and $C_{\rm dead,0}=C_{\rm dead}\cap\{u:u\cdot x^*\le0\}$. Write $\Omega_{\rm dead}$ and $\Omega_{\rm dead,0}$ for their standard Gaussian masses, equivalently their solid angles divided by $4\pi$. Their masses are unchanged by positive rescaling. The training hull in $(p,c)$ is the rectangle $[0,L]\times[1,L]$ cut by $p+c\le2L-1$: all samples satisfy these inequalities, and all **five** vertices
$$(0,1),\quad(L,1),\quad(L,L-1),\quad(L-1,L),\quad(0,L)$$
are samples. It suffices to test their five planes; the probe adds a sixth plane. The angles can be evaluated by taking cross products of consecutive lifted vertices $(1,p,c)$ in the displayed order, choosing each sign to satisfy all constraints. These are the polar edge rays because each hull edge gives a supporting plane through the origin in lifted space. Clip this spherical polygon by the probe plane for the second angle. Triangulate from one vertex and sum the solid angles of the triangles: for unit vectors $a,b,c$, use $2\operatorname{atan2}(|a\cdot(b\times c)|,1+a\cdot b+b\cdot c+c\cdot a)$.

If every hidden weight lies in $C_{\rm dead}$, all training gates are off, so the parameters freeze. If all also lie in $C_{\rm dead,0}$, the probe is identically zero; otherwise the initial probe is a nondegenerate centered Gaussian conditional on those weights. Hence
$$\Pr(K^*_\varepsilon=\infty)\ \ge\ \Pr(K^*_\varepsilon=\infty,\ \forall j:\ u_j^0\in C_{\rm dead})=\tfrac12\Omega_{\rm dead}^m+\tfrac12\Omega_{\rm dead,0}^m>(3/16)^m.$$

To prove the strict bound for **all** $L\ge4$, let $U_0,U_1,U_2$ be independent standard normals, $p=p^*$, and $\phi,\Phi$ the standard normal density and CDF. The event
$$U_1<0,\qquad U_2<0,\qquad U_0<-U_2$$
lies in $C_{\rm dead}$ and has probability $3/16$ (a $3\pi/4$ wedge in the $(U_0,U_2)$ plane and an independent half). For the probe to be active there, $U_0=x>0$, $U_2<-x$ and $-x/p<U_1<0$. Since $\phi\le1/\sqrt{2\pi}$, the lost mass is bounded by
$$\frac{1}{p\sqrt{2\pi}}\int_0^\infty x\phi(x)\Phi(-x)\,dx=\frac{1-1/\sqrt2}{4\pi p},$$
by integration by parts using $x\phi=-\phi'$ and $\int_0^\infty\phi^2=1/(4\sqrt\pi)$. Add the disjoint event $U_2<0$, $U_1>0$, $U_0<-L U_1$. It lies in $C_{\rm dead,0}$ and has mass $\arctan(1/L)/(4\pi)$ by the wedge angle in $(U_0,U_1)$. This exceeds the loss since
$$p\arctan(1/L)\ge\frac{p L}{L^2+1}\ge\frac{L^2}{2(L^2+1)}\ge\frac8{17}>1-1/\sqrt2,$$
where the first inequality follows by integrating $1/(1+t^2)$ on $[0,1/L]$. Thus $\Omega_{\rm dead}\ge\Omega_{\rm dead,0}>3/16$.

The positive-probe box in `dead_gate_box_frozen_and_positive` is $a>0$, $\sigma/2<u_0<\sigma$, $-\sigma/(2p^*)<u_1<0$, $u_2<-\sigma$. It gives strict negative training preactivations and a positive probe contribution per neuron. `dead_gate_gaussian_pos` proves positive product mass. This box is a subset of the training-dead event already counted above. $\square$

Numerical values from `verify_o84.py`:

| $L$ | $\Omega_{\mathrm{dead}}(L)$ | $\Omega_{\mathrm{dead},0}(L)$ | $m = 1$ training-dead contribution $\frac12(\Omega_{\mathrm{dead}} + \Omega_{\mathrm{dead},0})$ |
|---:|---:|---:|---:|
| $4$ | $0.2557199040$ | $0.2286765420$ | $0.2421982230$ |
| $5$ | $0.2422849255$ | $0.2200147992$ | $0.2311498624$ |
| $6$ | $0.2332170645$ | $0.2147966811$ | $0.2240068728$ |
| $8$ | $0.2217974166$ | $0.2078738223$ | $0.2148356195$ |

## 4. Scope of the checks

`MAIS_O84.lean` checks algebraic and probabilistic steps, including the discrete potential and projection bounds, rescaling, the initial tail and the positive-mass box. Its origin-block determinant lemmas give an additional small-step check. The limit and stopping arguments of Theorem 1 and the general history integral of Theorem 2 are proved in this note. The 17 bundled axiom queries report `propext`, `Classical.choice` and `Quot.sound`.

`verify_o84.py` evaluates rational coefficients, compares sample discrete trajectories and a rescaled flow, and computes solid angles with ball arithmetic. Its other numerical examples are auxiliary calculations; neither theorem uses a width limit or an approximation to the network dynamics.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#16](https://github.com/Math-for-AI-Safety/MAIS/issues/16) (`@26david26`, 2026-08-07): MAIS-O84 / Problem 7.2: candidate solution of the linear crossover exponent (candidate-solution).

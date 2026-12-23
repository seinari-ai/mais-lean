# MAIS-O75 — Entropic selection between two flat strata on the torus

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Problem](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O75.md) · [Lean formalization](MaisO75.lean) · [Numerical verification](verify.py)

## Summary of results

On the flat two-torus $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$ with loss $L(x, y) = \sin^2 x\,\sin^4 y$, the zero-loss set $W_0 = L^{-1}(0)$ is the union of the vertical circles $V = \{x \in \{0, \pi\}\}$ (local learning coefficient $\lambda = 1/2$ off crossings) and the horizontal circles $H = \{y \in \{0, \pi\}\}$ ($\lambda = 1/4$ off crossings), meeting at the four crossings $C = \{0, \pi\}^2$ ($\lambda = 1/4$, multiplicity $m = 1$). Let $\mathcal{L}_\varepsilon = \varepsilon \Delta - \nabla L \cdot \nabla$ be the generator of isotropic Langevin dynamics $dX_t = -\nabla L(X_t)\,dt + \sqrt{2\varepsilon}\,dB_t$, with Gibbs measure $\mu_\varepsilon(dx\,dy) = Z_\varepsilon^{-1} e^{-L(x,y)/\varepsilon}\,dx\,dy$.

- **(a) Sharp exit time ($b = 1$) and limiting exit law.** For every fixed $\rho \in (0, \pi/2)$ and $y_0 \in (\rho, \pi - \rho)$, let $\tau_H = \inf\{t \ge 0 : \mathrm{dist}(X_t, H) \le \rho\}$. Then
  $$\mathbb{E}_{(0, y_0)}[\tau_H] = \frac{\sin^2 y_0 - \sin^2 \rho}{2\varepsilon}\bigl(1 + O_\rho(\varepsilon)\bigr), \qquad \mathbb{E}_{(0, \pi/2)}[\tau_H] = \frac{\cos^2 \rho}{2\varepsilon}\bigl(1 + O_\rho(\varepsilon)\bigr),$$
  with no logarithmic loss in the relative remainder. Moreover, $\varepsilon \tau_H \xrightarrow{d} \tau_0$, the exit time from $(\rho, \pi - \rho)$ of the 1D entropic diffusion $dY_s = -2\cot(Y_s)\,ds + \sqrt{2}\,dW_s$, with $O_{\rho,\lambda}(\varepsilon)$ Laplace-transform accuracy, and the exit-side law satisfies $\mathbb{P}_{(0, y_0)}(X_{\tau_H}^{(2)} = \pi - \rho) = \frac{y_0 - \rho - \frac{1}{2}(\sin 2y_0 - \sin 2\rho)}{\pi - 2\rho + \sin 2\rho} + O_\rho(\varepsilon)$.

- **(b) Exact sharp spectral gap ($a = 5/4$), partition function, and spectral separation.** The partition function admits the two-term Mellin–Barnes expansion
  $$Z_\varepsilon = \frac{\sqrt{2}\,\Gamma(1/4)^3}{\sqrt{\pi}}\,\varepsilon^{1/4}\!\left(1 - \frac{4\sqrt{2}\,\pi^3}{\Gamma(1/4)^6}\,\varepsilon^{1/2} + O(\varepsilon)\right).$$
  The first nonzero eigenvalue of $-\mathcal{L}_\varepsilon$ and the relaxation time $t_{\mathrm{rel}}(\varepsilon) = \lambda_1(-\mathcal{L}_\varepsilon)^{-1}$ satisfy the **exact leading asymptotics**
  $$\lambda_1(-\mathcal{L}_\varepsilon) = \frac{16\sqrt{2}}{\Gamma(1/4)^3}\,\varepsilon^{5/4}\bigl(1 + O(\varepsilon^{1/8})\bigr), \qquad t_{\mathrm{rel}}(\varepsilon) = \frac{\Gamma(1/4)^3}{16\sqrt{2}}\,\varepsilon^{-5/4}\bigl(1 + O(\varepsilon^{1/8})\bigr).$$
  Furthermore, $\lambda_1$ is the unique $O(\varepsilon^{5/4})$ metastable eigenvalue: there is an explicit constant $c_2 > 0$ independent of $\varepsilon$ such that
  $$c_2\,\varepsilon \le \lambda_2(-\mathcal{L}_\varepsilon) \le \left(\frac{1}{2} + o(1)\right)\varepsilon.$$

- **(c) Degenerate noise $\sqrt{2\varepsilon L}$: universal a.s. convergence and complete uniform hitting law.** For **every** $\varepsilon > 0$ and every $X_0 \in \mathbb{T}^2 \setminus W_0$, the solution of $dX_t = -\nabla L(X_t)\,dt + \sqrt{2\varepsilon L(X_t)}\,dB_t$ stays inside its initial open cell for all finite $t$ and converges almost surely as $t \to \infty$ to a random point $X_\infty \in W_0$. Under the random clock $ds = 2L(X_t)\,dt$, the coordinates $(u_s, v_s) = (\cos x_{t(s)}, \cos y_{t(s)})$ decouple into two independent 1D diffusions. A single **Uniform Gaussian Coupling Theorem** produces an explicit Gaussian surrogate $\widehat{X}_\infty^\varepsilon$ such that, for every compact $K \subset \mathbb{T}^2 \setminus W_0$,
  $$\sup_{(x_0, y_0) \in K} \mathbb{P}_{(x_0, y_0)}\!\bigl(\mathbf{1}_{\{X_\infty \in V\}} \neq \mathbf{1}_{\{\widehat{X}_\infty^\varepsilon \in V\}}\bigr) \le C(K)\,\varepsilon^{1/6}\log\!\left(\frac{1}{\varepsilon}\right),$$
  $$\sup_{(x_0, y_0) \in K} W_1\!\bigl(\mathrm{Law}_{(x_0,y_0)}(X_\infty),\, \mathrm{Law}_{(x_0,y_0)}(\widehat{X}_\infty^\varepsilon)\bigr) \le C(K)\,\varepsilon^{1/24}\log\!\left(\frac{1}{\varepsilon}\right).$$
  Specializing this single coupling yields exact closed-form laws in every regime: the named start $(\pi/4, \pi/2)$ ($\mathcal{N}(0, 3/4)$ on $\{x = 0\}$), both open basins separated by $\cos^2 x_0 = |\cos y_0|$, the macroscopic separatrix $O(\sqrt{\varepsilon})$ Gaussian crossover and joint $O(\varepsilon^{1/4})$ crossing-distance law $(\sqrt{2(-\Delta)_+}, 2\sqrt{\Delta_+})$, the parabolic corner window $u_0 = \alpha\varepsilon^{1/4}, v_0 = \beta\varepsilon^{1/2}$ with $\mathbb{P}(X_\infty \in V) \to \Phi(2(\alpha^2 - \beta)) - \Phi(-2(\alpha^2 + \beta))$, and the unstable cell center $(\pi/2, \pi/2)$, where horizontal ($\lambda = 1/4$) selection prevails with probability $1 - \sqrt{2/\pi}\,\varepsilon^{1/2}(1+o(1))$ and $(X_\infty^{(1)} - \pi/2)/\varepsilon^{1/4} \xrightarrow{d} Z_1/\sqrt{|Z_2|}$ ($Z_1, Z_2 \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0,1)$).

---

## 1. Part (a): Sharp exit time ($b = 1$), $O(\varepsilon)$ remainder, and limiting exit law

Fix $\rho \in (0, \pi/2)$ and set $S_\rho = \mathbb{T}^1 \times (\rho, \pi - \rho)$. For $X_0 = (0, y_0) \in S_\rho$, $\tau_H = \inf\{t \ge 0 : X_t \notin S_\rho\}$ is the first exit time from $S_\rho$, and the generator is
$$\mathcal{L}_\varepsilon = -2\sin x \cos x \sin^4 y\,\partial_x - 4\sin^2 x \sin^3 y \cos y\,\partial_y + \varepsilon(\partial_x^2 + \partial_y^2).$$

### 1.1. A priori uniform first moment and stretched-exponential collar confinement

**Lemma 1.1 (Uniform first-moment bound).** *For all $\varepsilon > 0$ and all $(x, y) \in S_\rho$,*
$$\mathbb{E}_{(x,y)}[\tau_H] \le \frac{(y - \rho)(\pi - \rho - y)}{2\varepsilon} \le \frac{(\pi - 2\rho)^2}{8\varepsilon}.$$

*Proof.* Set $g(y) = \frac{(y - \rho)(\pi - \rho - y)}{2\varepsilon}$ on $\overline{S_\rho}$. Then $g \ge 0$, $g(\rho) = g(\pi - \rho) = 0$, $g'(y) = (\pi/2 - y)/\varepsilon$, and $g''(y) = -1/\varepsilon$. On $[0, \pi]$, $\cos y$ and $(\pi/2 - y)$ have the same sign, so $\cos y\,(\pi/2 - y) \ge 0$ (verified in Lean: `partA_quadratic_barrier`). Hence
$$\mathcal{L}_\varepsilon g(x, y) = -\frac{4\sin^2 x \sin^3 y \cos y\,(\pi/2 - y)}{\varepsilon} - 1 \le -1$$
everywhere on $S_\rho$. By Dynkin's formula on $t \wedge \tau_H$ and monotone convergence as $t \to \infty$, $\mathbb{E}_{(x,y)}[\tau_H] \le g(y) \le (\pi - 2\rho)^2 / (8\varepsilon)$. $\square$

**Lemma 1.2 (Collar confinement).** *Set $\alpha = \frac{1}{2}\sin^4 \rho > 0$ and, for $\varepsilon$ small enough that $\delta_\varepsilon := \frac{1}{2}\varepsilon^{1/4}\sin\rho \le \pi/6$, let $\tau_{\delta_\varepsilon} = \inf\{t \ge 0 : |X_t^{(1)}| = \delta_\varepsilon\}$ and $\tau = \tau_H \wedge \tau_{\delta_\varepsilon}$. Then for every $y_0 \in (\rho, \pi - \rho)$,*
$$\mathbb{P}_{(0, y_0)}(\tau_{\delta_\varepsilon} < \tau_H) \le \left(1 + \frac{\alpha e^{2/3}(\pi - 2\rho)^2}{4\varepsilon}\right)\exp\!\left(-\frac{\alpha \sin^2\delta_\varepsilon}{\varepsilon}\right) = O_\rho\!\left(\varepsilon^{-1}\exp\!\bigl(-c_\rho \varepsilon^{-1/2}\bigr)\right),$$
*where $c_\rho = \frac{1}{16}\sin^6 \rho > 0$, and consequently $\mathbb{E}_{(0,y_0)}[\tau_H - \tau] = O_\rho(\varepsilon^{-2} e^{-c_\rho \varepsilon^{-1/2}})$.*

*Proof.* Consider $W(x) = \exp(\alpha \sin^2 x / \varepsilon)$ on $D_\varepsilon := \{|x| \le \delta_\varepsilon\} \times [\rho, \pi - \rho]$. Direct differentiation gives
$$\frac{\mathcal{L}_\varepsilon W(x, y)}{W(x)} = \frac{4\alpha \sin^2 x \cos^2 x}{\varepsilon}\bigl(\alpha - \sin^4 y\bigr) + 2\alpha \cos(2x).$$
On $D_\varepsilon$, $\cos^2 x \ge 3/4$ and $\sin^4 y \ge \sin^4 \rho = 2\alpha$, so $\alpha - \sin^4 y \le -\alpha$. If $\sin^2 x \ge \frac{2\varepsilon}{3\alpha}$, the bracket is nonpositive; if $\sin^2 x < \frac{2\varepsilon}{3\alpha}$, then $W(x) \le e^{2/3}$ and the bracket is at most $2\alpha$. In both cases (verified in Lean: `partA_exponential_barrier`),
$$\mathcal{L}_\varepsilon W(x, y) \le 2\alpha e^{2/3} \qquad \text{on } D_\varepsilon.$$
Applying Dynkin's formula up to the integrable stopping time $\tau$ with $W(0) = 1$ gives
$$\mathbb{E}_{(0,y_0)}[W(X_\tau)] \le 1 + 2\alpha e^{2/3}\,\mathbb{E}_{(0,y_0)}[\tau] \le 1 + \frac{\alpha e^{2/3}(\pi - 2\rho)^2}{4\varepsilon}.$$
Markov's inequality on $\{\tau_{\delta_\varepsilon} < \tau_H\}$, where $W(X_\tau) = \exp(\alpha \sin^2 \delta_\varepsilon / \varepsilon)$, gives the stated probability bound (since $\delta_\varepsilon \le \pi/6$, concavity gives $\sin \delta_\varepsilon \ge \frac{3}{\pi}\delta_\varepsilon$, so $\alpha\sin^2\delta_\varepsilon/\varepsilon \ge \frac{9\sin^6\rho}{8\pi^2\sqrt{\varepsilon}} > c_\rho \varepsilon^{-1/2}$ for $c_\rho = \frac{1}{16}\sin^6\rho$). Finally, by the strong Markov property at $\tau_{\delta_\varepsilon}$ and Lemma 1.1,
$$\mathbb{E}_{(0,y_0)}[\tau_H - \tau] = \mathbb{E}_{(0,y_0)}\!\left[\mathbf{1}_{\{\tau_{\delta_\varepsilon} < \tau_H\}} \mathbb{E}_{X_{\tau_{\delta_\varepsilon}}}[\tau_H]\right] \le \frac{(\pi - 2\rho)^2}{8\varepsilon}\,\mathbb{P}_{(0,y_0)}(\tau_{\delta_\varepsilon} < \tau_H). \quad \square$$

### 1.2. Boundary-layer superharmonic bound and transverse moment bounds

To eliminate the $\log(1/\varepsilon)$ factor that arises from bounding $\mathbb{E}[\sin^2 X_\tau^{(1)}]$ via $\log \mathbb{E}[W(X_\tau)]$, we introduce an explicit boundary-layer barrier of thickness $\sqrt{\varepsilon}$ along $\{y \in \{\rho, \pi - \rho\}\}$.

**Lemma 1.3 (Exact $O(\varepsilon)$ exit-boundary second moment and integrated moments).** *With $\tau = \tau_H \wedge \tau_{\delta_\varepsilon}$ as in Lemma 1.2, for all sufficiently small $\varepsilon > 0$ and every $y_0 \in (\rho, \pi - \rho)$:*
1. $\mathbb{E}_{(0,y_0)}\!\bigl[\sin^2 X_\tau^{(1)}\,\mathbf{1}_{\{\tau = \tau_H\}}\bigr] \le \dfrac{2\varepsilon}{\sin^4\rho}$;
2. $\mathbb{E}_{(0,y_0)}\!\left[\int_0^\tau \sin^2 X_t^{(1)}\,dt\right] \le \dfrac{(\pi - 2\rho)^2}{12\sin^4\rho}$;
3. $\mathbb{E}_{(0,y_0)}\!\left[\int_0^\tau \dfrac{\sin^4 X_t^{(1)}}{\varepsilon}\,dt\right] \le \dfrac{(\pi - 2\rho)^2}{6\sin^8\rho}$.

*Proof.* For (1), set $\kappa = \sin^2 \rho > 0$ and define on $D_\varepsilon = \{|x| \le \delta_\varepsilon\} \times [\rho, \pi - \rho]$:
$$E(y) := \frac{\cosh\!\bigl(\frac{\kappa}{\sqrt{\varepsilon}}(\frac{\pi}{2} - y)\bigr)}{\cosh\!\bigl(\frac{\kappa}{\sqrt{\varepsilon}}(\frac{\pi}{2} - \rho)\bigr)} \in (0, 1], \qquad B(x, y) := \left(\sin^2 x - \frac{2\varepsilon}{\kappa^2}\right)E(y) + \frac{2\varepsilon}{\kappa^2}.$$
Observe that $E(\rho) = E(\pi - \rho) = 1$, $E''(y) = (\kappa^2/\varepsilon)E(y)$, and
$$E'(y) = -\frac{\kappa}{\sqrt{\varepsilon}}\frac{\sinh\!\bigl(\frac{\kappa}{\sqrt{\varepsilon}}(\frac{\pi}{2} - y)\bigr)}{\cosh\!\bigl(\frac{\kappa}{\sqrt{\varepsilon}}(\frac{\pi}{2} - \rho)\bigr)},$$
so $-\cos y \cdot E'(y) \ge 0$ and $-\cos y \cdot E'(y) \le (\kappa/\sqrt{\varepsilon})E(y)$ on all of $[\rho, \pi - \rho]$. Moreover, on $D_\varepsilon$, $\cos^2 x \ge 3/4$, $\sin^4 y \ge \kappa^2$, and $\sin^2 x \le \delta_\varepsilon^2 = \frac{1}{4}\sqrt{\varepsilon}\kappa$. Computing $\mathcal{L}_\varepsilon B$ yields (verified in Lean: `partA_boundary_layer_superharmonic`):
$$\mathcal{L}_\varepsilon B(x,y) = \bigl(-4\sin^2 x \cos^2 x \sin^4 y + 2\varepsilon\cos(2x) + \kappa^2\sin^2 x - 2\varepsilon\bigr)E(y) - 4\sin^2 x\sin^3 y\cos y\left(\sin^2 x - \frac{2\varepsilon}{\kappa^2}\right)E'(y) \le 0.$$
On the horizontal exits $y \in \{\rho, \pi - \rho\}$, $B(x, y) = \sin^2 x$; on the vertical sides $|x| = \delta_\varepsilon$, for $\varepsilon$ small enough that $\sin^2 \delta_\varepsilon \ge 2\varepsilon/\kappa^2$, $B(\pm\delta_\varepsilon, y) \ge 0$. Applying Dynkin's formula to $B(X_{t\wedge \tau})$ gives
$$\mathbb{E}_{(0,y_0)}\!\bigl[\sin^2 X_\tau^{(1)}\,\mathbf{1}_{\{\tau = \tau_H\}}\bigr] \le \mathbb{E}_{(0,y_0)}[B(X_\tau)] \le B(0, y_0) = \frac{2\varepsilon}{\kappa^2}\bigl(1 - E(y_0)\bigr) \le \frac{2\varepsilon}{\sin^4\rho}.$$

For (2), on $D_\varepsilon$ we have $\mathcal{L}_\varepsilon(\sin^2 x) = -4\sin^2 x\cos^2 x\sin^4 y + 2\varepsilon\cos(2x) \le -3\sin^4\rho\,\sin^2 x + 2\varepsilon$. Integrating from $0$ to $\tau$ with $\sin^2 0 = 0$ and using $\sin^2 X_\tau^{(1)} \ge 0$ plus Lemma 1.1 yields
$$3\sin^4\rho\,\mathbb{E}_{(0,y_0)}\!\left[\int_0^\tau \sin^2 X_t^{(1)}\,dt\right] \le 2\varepsilon\,\mathbb{E}_{(0,y_0)}[\tau] \le \frac{(\pi - 2\rho)^2}{4}.$$

For (3), on $D_\varepsilon$ we have
$$\mathcal{L}_\varepsilon(\sin^4 x) = -8\sin^4 x\cos^2 x\sin^4 y + \varepsilon(12\sin^2 x\cos^2 x - 4\sin^4 x) \le -6\sin^4\rho\,\sin^4 x + 12\varepsilon\sin^2 x.$$
Integrating from $0$ to $\tau$ with $\sin^4 0 = 0$, dividing by $6\varepsilon\sin^4\rho$, and substituting (2) gives (3). $\square$

### 1.3. Exact 2D Poisson corrector and proof of Theorem 1 (Part (a))

**Theorem 1 (Part (a)).** *Fix $\rho \in (0, \pi/2)$ and $y_0 \in (\rho, \pi - \rho)$. As $\varepsilon \to 0$:*
1. $\mathbb{E}_{(0, y_0)}[\tau_H] = \dfrac{\sin^2 y_0 - \sin^2 \rho}{2\varepsilon} + O_\rho(1) = \dfrac{\sin^2 y_0 - \sin^2 \rho}{2\varepsilon}\bigl(1 + O_\rho(\varepsilon)\bigr)$ *(in particular $b = 1$ with leading coefficient $\frac{1}{2}\cos^2\rho$ at $y_0 = \pi/2$).*
2. *For every $\lambda > 0$, $\mathbb{E}_{(0, y_0)}[e^{-\lambda \varepsilon \tau_H}] = \mathbb{E}_{y_0}[e^{-\lambda \tau_0}] + O_{\rho, \lambda}(\varepsilon)$, where $\tau_0 = \inf\{s \ge 0 : Y_s \notin (\rho, \pi - \rho)\}$ for $dY_s = -2\cot(Y_s)\,ds + \sqrt{2}\,dW_s$, $Y_0 = y_0$. In particular, $\varepsilon \tau_H \xrightarrow{d} \tau_0$.*
3. *The exit-side probability satisfies $\mathbb{P}_{(0, y_0)}(X_{\tau_H}^{(2)} = \pi - \rho) = \dfrac{y_0 - \rho - \frac{1}{2}(\sin 2y_0 - \sin 2\rho)}{\pi - 2\rho + \sin 2\rho} + O_\rho(\varepsilon)$.*

*Proof.*
**(1)** Define on $D_\varepsilon$ the smooth Poisson corrector
$$\Phi_\varepsilon(x, y) := \frac{\sin^2 y - \sin^2 \rho}{2\varepsilon} + \frac{2\cos^2 y \log(\cos x)}{\varepsilon}.$$
Direct calculation (verified in Lean: `partA_poisson_cancellation`) shows that all $O(\varepsilon^{-1})$ gradient terms cancel identically:
$$\mathcal{L}_\varepsilon \Phi_\varepsilon(x, y) = -1 - 2\cos^2 y \tan^2 x + \frac{16\sin^2 x \sin^4 y \cos^2 y \log(\cos x)}{\varepsilon} - 4\cos(2y)\log(\cos x).$$
On $D_\varepsilon \subset \{|x| \le \pi/6\}$, $\cos^2 x \ge 3/4$ gives $\tan^2 x \le \frac{4}{3}\sin^2 x$ and $0 \le -\log(\cos x) \le \sin^2 x$ (verified in Lean: `neg_log_cos_le_sin_sq`). Hence the remainder $R_\varepsilon := \mathcal{L}_\varepsilon \Phi_\varepsilon + 1$ satisfies
$$|R_\varepsilon(x, y)| \le 7\sin^2 x + \frac{16}{\varepsilon}\sin^4 x \qquad \text{on } D_\varepsilon.$$
By Dynkin's formula applied to $\Phi_\varepsilon(X_{t \wedge \tau})$ starting at $(0, y_0)$ (where $\Phi_\varepsilon(0, y_0) = \frac{\sin^2 y_0 - \sin^2 \rho}{2\varepsilon}$):
$$\mathbb{E}_{(0, y_0)}[\tau] - \frac{\sin^2 y_0 - \sin^2 \rho}{2\varepsilon} = -\mathbb{E}_{(0, y_0)}[\Phi_\varepsilon(X_\tau)] + \mathbb{E}_{(0, y_0)}\!\left[\int_0^\tau R_\varepsilon(X_t)\,dt\right].$$
On $\{\tau = \tau_H\}$, $|\Phi_\varepsilon(X_\tau)| = \frac{2\cos^2\rho\,|\log(\cos X_\tau^{(1)})|}{\varepsilon} \le \frac{2\cos^2\rho}{\varepsilon}\sin^2 X_\tau^{(1)}$, whose expectation is $O_\rho(1)$ by Lemma 1.3(1). On $\{\tau_{\delta_\varepsilon} < \tau_H\}$, $|\Phi_\varepsilon(X_\tau)| \le C_\rho \varepsilon^{-1}$, so its contribution is $O_\rho(\varepsilon^{-2} e^{-c_\rho \varepsilon^{-1/2}})$ by Lemma 1.2. Finally, by Lemma 1.3(2)–(3),
$$\mathbb{E}_{(0, y_0)}\!\left[\int_0^\tau |R_\varepsilon(X_t)|\,dt\right] \le 7\,\mathbb{E}\!\left[\int_0^\tau \sin^2 X_t^{(1)}\,dt\right] + 16\,\mathbb{E}\!\left[\int_0^\tau \frac{\sin^4 X_t^{(1)}}{\varepsilon}\,dt\right] = O_\rho(1).$$
Adding $\mathbb{E}_{(0,y_0)}[\tau_H - \tau] = O_\rho(\varepsilon^{-2}e^{-c_\rho\varepsilon^{-1/2}})$ from Lemma 1.2 gives (1).

**(2) and (3)** For any $\lambda \ge 0$, let $\phi_\lambda \in C^\infty([\rho, \pi - \rho])$ solve the nonsingular 1D ODE $\phi_\lambda''(y) - 2\cot(y)\phi_\lambda'(y) = \lambda \phi_\lambda(y)$ with boundary data $\phi_\lambda(\rho) = \phi_\lambda(\pi - \rho) = 1$ (for $\lambda > 0$, so $\phi_\lambda(y_0) = \mathbb{E}_{y_0}[e^{-\lambda \tau_0}]$) or $\phi_0(\rho) = 0, \phi_0(\pi - \rho) = 1$ (for $\lambda = 0$, giving $\phi_0(y) = \frac{\int_\rho^y \sin^2 t\,dt}{\int_\rho^{\pi-\rho} \sin^2 t\,dt} = \frac{y - \rho - \frac{1}{2}(\sin 2y - \sin 2\rho)}{\pi - 2\rho + \sin 2\rho}$). Lift $\phi_\lambda$ to $D_\varepsilon$ by
$$\Psi_{\varepsilon, \lambda}(x, y) := \phi_\lambda(y) + A(y)\log(\cos x), \qquad A(y) := 2\cot(y)\phi_\lambda'(y).$$
By `partA_laplace_corrector_cancellation` (Lean), the $O(1)$ drift $-4\sin^2 x\sin^3 y\cos y\,\phi_\lambda'(y)$ cancels identically, giving on $D_\varepsilon$:
$$\mathcal{L}_\varepsilon \Psi_{\varepsilon, \lambda}(x, y) - \lambda\varepsilon \Psi_{\varepsilon,\lambda}(x, y) = -\varepsilon A(y)\tan^2 x - \bigl(4\sin^2 x\sin^3 y\cos y\,A'(y) - \varepsilon A''(y) + \lambda\varepsilon A(y)\bigr)\log(\cos x) = O_{\rho,\lambda}(\varepsilon\sin^2 x + \sin^4 x).$$
Applying Itô's formula to $e^{-\lambda\varepsilon t}\Psi_{\varepsilon,\lambda}(X_t)$ on $[0, \tau]$ yields
$$\mathbb{E}_{(0,y_0)}\!\left[e^{-\lambda\varepsilon \tau}\Psi_{\varepsilon,\lambda}(X_\tau)\right] - \phi_\lambda(y_0) = O_{\rho,\lambda}\!\left(\mathbb{E}\!\left[\int_0^\tau (\varepsilon\sin^2 X_t^{(1)} + \sin^4 X_t^{(1)})\,dt\right]\right) = O_{\rho,\lambda}(\varepsilon)$$
by Lemma 1.3(2)–(3). On $\{\tau = \tau_H\}$, $|\Psi_{\varepsilon,\lambda}(X_\tau) - \phi_\lambda(X_\tau^{(2)})| \le C_{\rho,\lambda}\sin^2 X_\tau^{(1)}$, whose expectation is $O_{\rho,\lambda}(\varepsilon)$ by Lemma 1.3(1); on $\{\tau_{\delta_\varepsilon} < \tau_H\}$, the expected contribution is bounded by $O(\varepsilon^{-1}e^{-c_\rho\varepsilon^{-1/2}})$ by Lemma 1.2. This proves both (2) and (3). $\square$

---

## 2. Part (b): Exact sharp spectral gap ($a = 5/4$), partition function, and spectral separation

The generator $-\mathcal{L}_\varepsilon$ is self-adjoint and nonnegative on $L^2(\mathbb{T}^2, \mu_\varepsilon)$ with Dirichlet form
$$\mathcal{E}_\varepsilon(f, f) := \frac{\varepsilon}{Z_\varepsilon}\int_{\mathbb{T}^2} |\nabla f(x, y)|^2 e^{-L(x,y)/\varepsilon}\,dx\,dy, \qquad Z_\varepsilon := \int_{\mathbb{T}^2} e^{-L(x,y)/\varepsilon}\,dx\,dy.$$
For any measurable $A \subset \mathbb{T}^2$, write $\mathcal{E}_{\varepsilon, A}(f, f) := \frac{\varepsilon}{Z_\varepsilon}\int_A |\nabla f|^2 e^{-L/\varepsilon}\,dx\,dy$.

### 2.1. Exact two-term Mellin–Barnes expansion of $Z_\varepsilon$

**Proposition 2.1 (Partition function).** *As $\varepsilon \to 0$,*
$$Z_\varepsilon = \frac{\sqrt{2}\,\Gamma(1/4)^3}{\sqrt{\pi}}\,\varepsilon^{1/4} - \frac{4\sqrt{\pi}\,\Gamma(3/4)^2}{\Gamma(1/4)}\,\varepsilon^{3/4} + O(\varepsilon^{5/4}) = \frac{\sqrt{2}\,\Gamma(1/4)^3}{\sqrt{\pi}}\,\varepsilon^{1/4}\!\left(1 - \frac{4\sqrt{2}\,\pi^3}{\Gamma(1/4)^6}\,\varepsilon^{1/2} + O(\varepsilon)\right).$$

*Proof.* By the Cahen–Mellin integral $e^{-u} = \frac{1}{2\pi i}\int_{c - i\infty}^{c + i\infty} \Gamma(s) u^{-s}\,ds$ valid for $u > 0$ and any $c \in (0, 1/4)$, Fubini's theorem applies because $L(x,y)^{-c} = (\sin x)^{-2c}(\sin y)^{-4c} \in L^1(\mathbb{T}^2)$ for $c < 1/4$. Using the Beta integral $\int_0^{2\pi} |\sin t|^{-2\alpha}\,dt = 2 B(\frac{1}{2} - \alpha, \frac{1}{2}) = 2\sqrt{\pi}\frac{\Gamma(1/2 - \alpha)}{\Gamma(1 - \alpha)}$ for $\operatorname{Re}(\alpha) < 1/2$:
$$Z_\varepsilon = \frac{1}{2\pi i}\int_{c - i\infty}^{c + i\infty} \varepsilon^s \Gamma(s) \left(2\sqrt{\pi}\frac{\Gamma(\frac{1}{2} - s)}{\Gamma(1 - s)}\right)\left(2\sqrt{\pi}\frac{\Gamma(\frac{1}{2} - 2s)}{\Gamma(1 - 2s)}\right)ds = \frac{4\pi}{2\pi i}\int_{c - i\infty}^{c + i\infty} \varepsilon^s \Gamma(s)\frac{\Gamma(\frac{1}{2} - s)\Gamma(\frac{1}{2} - 2s)}{\Gamma(1 - s)\Gamma(1 - 2s)}\,ds.$$
By Stirling's formula, along $\operatorname{Re}(s) = \sigma$ as $|t| \to \infty$,
$$\left|\Gamma(\sigma + it)\frac{\Gamma(\frac{1}{2} - \sigma - it)}{\Gamma(1 - \sigma - it)}\frac{\Gamma(\frac{1}{2} - 2\sigma - 2it)}{\Gamma(1 - 2\sigma - 2it)}\right| \asymp |t|^{\sigma - 3/2} e^{-\frac{\pi}{2}|t|},$$
which decays exponentially, justifying contour shifting to the right. Inspecting the singularities of the integrand in $\operatorname{Re}(s) \in (0, 5/4)$:
- At $s = 1/4$: simple pole of $\Gamma(\frac{1}{2} - 2s)$ with residue $-1/2$ (contributing $+1/2$ upon shifting right past the pole). Using $\Gamma(1/2) = \sqrt{\pi}$ and Euler's reflection formula $\Gamma(1/4)\Gamma(3/4) = \pi\sqrt{2}$:
  $$C_0 = 4\pi \cdot \frac{1}{2}\cdot \frac{\Gamma(1/4)^2}{\Gamma(3/4)\sqrt{\pi}} = \frac{2\sqrt{\pi}\,\Gamma(1/4)^3}{\pi\sqrt{2}} = \frac{\sqrt{2}\,\Gamma(1/4)^3}{\sqrt{\pi}}.$$
- At $s = 1/2$: **removable singularity** — the simple pole of $\Gamma(\frac{1}{2} - s)$ cancels identically against the simple zero of $1/\Gamma(1 - 2s)$! Hence there is **zero** $\varepsilon^{1/2}$ term.
- At $s = 3/4$: simple pole of $\Gamma(\frac{1}{2} - 2s)$ at argument $-1$ with residue $+1/2$ (contributing $-1/2$ on shifting right). Using $\Gamma(-1/4) = -4\Gamma(3/4)$ and $\Gamma(-1/2) = -2\sqrt{\pi}$:
  $$C_1 = -4\pi \cdot \frac{1}{2}\cdot \frac{\Gamma(3/4)\Gamma(-1/4)}{\Gamma(1/4)\Gamma(-1/2)} = -2\pi \cdot \frac{-4\Gamma(3/4)^2}{-2\sqrt{\pi}\,\Gamma(1/4)} = -\frac{4\sqrt{\pi}\,\Gamma(3/4)^2}{\Gamma(1/4)}.$$
  Dividing by $C_0$ and substituting $\Gamma(3/4) = \pi\sqrt{2}/\Gamma(1/4)$ gives $C_1/C_0 = -4\sqrt{2}\,\pi^3/\Gamma(1/4)^6 \approx -0.07722149$.
- At $s = 1$, $1/\Gamma(1-s)$ and $1/\Gamma(1-2s)$ both vanish while $\Gamma(1/2-s)$ and $\Gamma(1/2-2s)$ are finite, so $s = 1$ is regular; the next pole is at $s = 5/4$. Shifting the contour to $\operatorname{Re}(s) = 11/8$ therefore leaves a remainder of order $O(\varepsilon^{5/4})$ (controlled by the pole at $s = 5/4$ plus the shifted contour integral). $\square$

### 2.2. Upper bound on $\lambda_1(-\mathcal{L}_\varepsilon)$ and $\lambda_2(-\mathcal{L}_\varepsilon)$

**Proposition 2.2 (Sharp upper bounds).** *As $\varepsilon \to 0$,*
$$\lambda_1(-\mathcal{L}_\varepsilon) \le \frac{16\sqrt{2}}{\Gamma(1/4)^3}\,\varepsilon^{5/4}\bigl(1 + O(\varepsilon^{1/4})\bigr), \qquad \lambda_2(-\mathcal{L}_\varepsilon) \le \left(\frac{1}{2} + o(1)\right)\varepsilon.$$

*Proof.* For $\lambda_1$, define the $2\pi$-periodic $C^2$ function $h(y)$ on $\mathbb{T}^1$ by
$$h(y) := 1 - \frac{4}{\pi}\int_0^{|y|} \sin^2 t\,dt = 1 - \frac{2}{\pi}\left(|y| - \frac{1}{2}\sin(2|y|)\right), \qquad y \in [-\pi, \pi].$$
Then $h(y + \pi) = -h(y)$, so $\int_{\mathbb{T}^2} h\,d\mu_\varepsilon = 0$, and $h'(y)^2 = \frac{16}{\pi^2}\sin^4 y$. For the Dirichlet numerator, using the four equal quadrant integrals in $x$ and substituting $u = \sin x$, $t = u\sin^2 y / \sqrt{\varepsilon}$:
$$\int_{\mathbb{T}^2} h'(y)^2 e^{-L/\varepsilon}\,dx\,dy = \frac{64}{\pi^2}\int_0^{2\pi}\sin^4 y \left(\int_0^1 e^{-u^2\sin^4 y/\varepsilon}\frac{du}{\sqrt{1-u^2}}\right)dy = \frac{64\sqrt{\varepsilon}}{\pi^2}\int_0^{2\pi}\sin^2 y\left(\int_0^{\sin^2 y/\sqrt{\varepsilon}} \frac{e^{-t^2}\,dt}{\sqrt{1 - \varepsilon t^2/\sin^4 y}}\right)dy.$$
Write $A=\sin^2 y/\sqrt{\varepsilon}$ and denote the inner integral by $J(A)$. For $0<A\le 1$, $J(A)\le \pi A/2$ by dropping the exponential. For $A>1$, split at $A/2$. On $[0,A/2]$ the Taylor bound $(1-t^2/A^2)^{-1/2}-1=O(t^2/A^2)$ gives an integrated error $O(A^{-2})$ against $e^{-t^2}$. On $[A/2,A]$ the integral is bounded by
$$e^{-A^2/4}\int_0^A \frac{dt}{\sqrt{1-t^2/A^2}}=\frac{\pi A}{2}e^{-A^2/4}=O(A^{-2}).$$
The Gaussian tail beyond $A/2$ is also $O(A^{-2})$. Thus $J(A)=\sqrt{\pi}/2+O(A^{-2})$ for $A>1$. Replacing $J(A)$ by $\sqrt{\pi}/2$ in the $\sin^2 y$-weighted integral costs $O(\varepsilon^{3/4})$ on $A\le 1$ by the width $O(\varepsilon^{1/4})$ of that region, and at most $C\varepsilon\int_{|\sin y|>\varepsilon^{1/4}}\csc^2 y\,dy=O(\varepsilon^{3/4})$ on $A>1$. Hence
$$\varepsilon \int_{\mathbb{T}^2} h'(y)^2 e^{-L/\varepsilon}\,dx\,dy = \frac{64\varepsilon^{3/2}}{\pi^2}\cdot \frac{\sqrt{\pi}}{2}\cdot \pi\bigl(1 + O(\varepsilon^{3/4})\bigr) = \frac{32}{\sqrt{\pi}}\,\varepsilon^{3/2}\bigl(1 + O(\varepsilon^{3/4})\bigr).$$
For the variance denominator, $0\le 1-h(y)^2\le C|\sin y|^3$ by the defining integral near $0$, the shift by $\pi$, and compactness elsewhere. For $\sin y\ne 0$ the same substitution gives $\int_0^{2\pi}e^{-L/\varepsilon}\,dx=4J(A)/A\le C\sqrt{\varepsilon}/\sin^2 y$. Thus the unnormalized deficit is at most $C\sqrt{\varepsilon}\int_0^{2\pi}|\sin y|\,dy$. For a matching lower bound, take a fixed band about $\pi/2$ on which $1-h^2\ge 1/2$, and $|x|\le\sqrt{\varepsilon}$, where $e^{-L/\varepsilon}\ge e^{-1}$. Dividing by $Z_\varepsilon\asymp\varepsilon^{1/4}$ from Proposition 2.1 yields
$$1-\int_{\mathbb T^2}h^2\,d\mu_\varepsilon=\Theta(\varepsilon^{1/4}).$$
Normalizing the numerator by $Z_\varepsilon$ and using this variance estimate gives (constant arithmetic: `partB_sharp_constant_assembly`)
$$\lambda_1(-\mathcal{L}_\varepsilon) \le \frac{\mathcal{E}_\varepsilon(h, h)}{\mathrm{Var}_{\mu_\varepsilon}(h)} = \frac{32/\sqrt{\pi}}{\sqrt{2}\,\Gamma(1/4)^3/\sqrt{\pi}}\,\varepsilon^{5/4}\bigl(1 + O(\varepsilon^{1/4})\bigr) = \frac{16\sqrt{2}}{\Gamma(1/4)^3}\,\varepsilon^{5/4}\bigl(1 + O(\varepsilon^{1/4})\bigr).$$

For $\lambda_2$, consider the 2-dimensional subspace $\mathrm{span}\{h(y), \cos x\} \subset L^2_0(\mu_\varepsilon)$. By invariance of $L$ under $y \mapsto y + \pi$ (under which $h$ is odd and $\cos x$ is even), $h$ and $\cos x$ are orthogonal in both $L^2(\mu_\varepsilon)$ and the Dirichlet inner product $\mathcal{E}_\varepsilon$. For $g(x,y) = \cos x$, Laplace asymptotics in $y$ around $y \in \{0, \pi\}$ yield
$$\frac{\mathcal{E}_\varepsilon(\cos x, \cos x)}{\mathrm{Var}_{\mu_\varepsilon}(\cos x)} = \varepsilon\frac{\int_0^{\pi/2} \sin^{3/2} x\,dx}{\int_0^{\pi/2} \cos^2 x\,(\sin x)^{-1/2}\,dx}\bigl(1 + o(1)\bigr) = \varepsilon\frac{B(5/4, 1/2)}{B(1/4, 3/2)}\bigl(1 + o(1)\bigr) = \frac{1}{2}\varepsilon\bigl(1 + o(1)\bigr).$$
Since $\mathcal{E}_\varepsilon(h, h)/\mathrm{Var}(h) = O(\varepsilon^{5/4}) < \frac{1}{2}\varepsilon$, the Courant–Fischer min-max theorem on $\mathrm{span}\{h, \cos x\}$ gives $\lambda_2(-\mathcal{L}_\varepsilon) \le (\frac{1}{2} + o(1))\varepsilon$. $\square$

### 2.3. Intra-basin Poincaré inequality and spectral separation

Partition $\mathbb{T}^2$ into the two congruent horizontal basins
$$B_0 := \mathbb{T}^1 \times (-\pi/2, \pi/2), \qquad B_\pi := \mathbb{T}^1 \times (\pi/2, 3\pi/2),$$
each carrying half the Gibbs mass: $\mu_\varepsilon(B_0) = \mu_\varepsilon(B_\pi) = 1/2$. Denote the conditional measure on $B_0$ by $\mu_0 := 2\mu_\varepsilon|_{B_0}$ (and $\mu_\pi := 2\mu_\varepsilon|_{B_\pi}$).

**Lemma 2.3 (Monotone 1D Muckenhoupt inequality).** *Let $w \in C([0, L])$ be positive and non-increasing on $[0, L]$. Then for every $u \in C^1([0, L])$ with $u(0) = 0$,*
$$\int_0^L u(y)^2 w(y)\,dy \le L^2 \int_0^L u'(y)^2 w(y)\,dy.$$

*Proof.* Set $\psi(y) := \int_0^y w(t)^{-1}\,dt$ and $W(y) := \int_y^L w(t)\,dt$. Because $w$ is non-increasing, $W(y) \le (L - y)w(y)$ and $\psi(y) \le y/w(y)$, so their product satisfies $\psi(y)W(y) \le y(L - y) \le L^2/4 =: B$ (verified in Lean: `partB_monotone_muckenhoupt_bound`). By Cauchy–Schwarz,
$$u(y)^2 = \left(\int_0^y u'(t)\,dt\right)^2 \le \left(\int_0^y u'(t)^2 w(t)\sqrt{\psi(t)}\,dt\right)\left(\int_0^y \frac{dt}{w(t)\sqrt{\psi(t)}}\right) = 2\sqrt{\psi(y)}\int_0^y u'(t)^2 w(t)\sqrt{\psi(t)}\,dt.$$
Integrating against $w(y)\,dy$, applying Fubini's theorem, and substituting $\sqrt{\psi(y)} \le \sqrt{B}\,W(y)^{-1/2}$:
$$\int_0^L u(y)^2 w(y)\,dy \le 2\int_0^L u'(t)^2 w(t)\sqrt{\psi(t)}\left(\int_t^L \sqrt{B}\,W(y)^{-1/2}(-W'(y))\,dy\right)dt \le 4\sqrt{B}\int_0^L u'(t)^2 w(t)\sqrt{\psi(t)W(t)}\,dt \le 4B\int_0^L u'(t)^2 w(t)\,dt,$$
and $4B = L^2$. $\square$

**Lemma 2.4 (Uniform $O(\varepsilon^{-1})$ intra-basin Poincaré inequality).** *Define the unweighted strip mean*
$$a_0 := \frac{1}{2\pi}\int_{\mathbb{T}^1} \tilde{f}(x)\,dx, \qquad \tilde{f}(x) := \frac{1}{2\varepsilon^{1/4}}\int_{-\varepsilon^{1/4}}^{\varepsilon^{1/4}} f(x, y')\,dy'.$$
*Then for every $\varepsilon \in (0, 1]$ and every $f \in C^1(\overline{B_0})$,*
$$\mathrm{Var}_{\mu_0}(f) \le \frac{2}{Z_\varepsilon}\int_{B_0} (f - a_0)^2 e^{-L/\varepsilon}\,dx\,dy \le \frac{C_{\mathrm{bas}}}{\varepsilon}\,\mathcal{E}_{\varepsilon, B_0}(f, f),$$
*where $C_{\mathrm{bas}} := \frac{3\pi^2}{2} + \frac{3\pi e}{2} + \frac{3\pi e}{2}\sup_{\varepsilon \in (0,1]} (Z_\varepsilon/\varepsilon^{1/4}) < \infty$ is independent of $\varepsilon$. The identical bound holds on $B_\pi$ with its strip mean $a_\pi$.*

*Proof.* Set $S_0 := \mathbb{T}^1 \times [-\varepsilon^{1/4}, \varepsilon^{1/4}] \subset B_0$. On $S_0$, `partB_strip_weight_bounds` (Lean) gives $e^{-1} \le e^{-L(x,y)/\varepsilon} \le 1$ uniformly. Decompose $f(x,y) - a_0 = (f(x,y) - f(x,0)) + (f(x,0) - \tilde{f}(x)) + (\tilde{f}(x) - a_0)$ and bound the three weighted $L^2(B_0)$ norms separately:

1. *Vertical slice to $y = 0$:* For each fixed $x \in \mathbb{T}^1$, $y \mapsto e^{-\sin^2 x \sin^4 y/\varepsilon}$ is even and non-increasing on $[0, \pi/2]$. Applying Lemma 2.3 on $[0, \pi/2]$ and $[-\pi/2, 0]$ with $L = \pi/2$ and integrating over $x \in \mathbb{T}^1$:
   $$\int_{B_0} (f(x,y) - f(x,0))^2 e^{-L/\varepsilon}\,dx\,dy \le \frac{\pi^2}{4}\int_{B_0} (\partial_y f)^2 e^{-L/\varepsilon}\,dx\,dy.$$
2. *Point $y = 0$ to strip average $\tilde{f}(x)$:* For each $x$, by Cauchy–Schwarz and $|y'| \le \varepsilon^{1/4}$,
   $$(f(x,0) - \tilde{f}(x))^2 \le \frac{1}{2\varepsilon^{1/4}}\int_{-\varepsilon^{1/4}}^{\varepsilon^{1/4}} (f(x,0) - f(x,y'))^2\,dy' \le \frac{\varepsilon^{1/4}}{4}\int_{-\varepsilon^{1/4}}^{\varepsilon^{1/4}} (\partial_y f(x,s))^2\,ds \le \frac{e\varepsilon^{1/4}}{4}\int_{-\varepsilon^{1/4}}^{\varepsilon^{1/4}} (\partial_y f)^2 e^{-L/\varepsilon}\,ds.$$
   Since $H_\varepsilon(x) := \int_{-\pi/2}^{\pi/2} e^{-L(x,y)/\varepsilon}\,dy \le \pi$, integrating over $x \in \mathbb{T}^1$ gives
   $$\int_{B_0} (f(x,0) - \tilde{f}(x))^2 e^{-L/\varepsilon}\,dx\,dy \le \frac{\pi e\varepsilon^{1/4}}{4}\int_{S_0} (\partial_y f)^2 e^{-L/\varepsilon}\,dx\,dy.$$
3. *Strip average $\tilde{f}(x)$ to global mean $a_0$ (via $H^1(\mathbb{T}^1) \hookrightarrow L^\infty(\mathbb{T}^1)$):* Since $\tilde{f}$ is unweighted, differentiating under the integral sign introduces **no covariance term**: $\tilde{f}'(x) = \frac{1}{2\varepsilon^{1/4}}\int_{-\varepsilon^{1/4}}^{\varepsilon^{1/4}} \partial_x f(x, y')\,dy'$. Choose $x_* \in \mathbb{T}^1$ with $\tilde{f}(x_*) = a_0$. Every $x \in \mathbb{T}^1$ lies at arc distance at most $\pi$ from $x_*$, so by Cauchy–Schwarz,
   $$\sup_{x \in \mathbb{T}^1} (\tilde{f}(x) - a_0)^2 \le \pi\int_{\mathbb{T}^1} \tilde{f}'(t)^2\,dt \le \frac{\pi}{2\varepsilon^{1/4}}\int_{S_0} (\partial_x f)^2\,dx\,dy \le \frac{\pi e}{2\varepsilon^{1/4}}\int_{S_0} (\partial_x f)^2 e^{-L/\varepsilon}\,dx\,dy.$$
   Integrating against $e^{-L/\varepsilon}\,dx\,dy$ over $B_0$ (which has total weight $Z_\varepsilon/2$) yields
   $$\int_{B_0} (\tilde{f}(x) - a_0)^2 e^{-L/\varepsilon}\,dx\,dy \le \frac{\pi e Z_\varepsilon}{4\varepsilon^{1/4}}\int_{S_0} (\partial_x f)^2 e^{-L/\varepsilon}\,dx\,dy.$$
Applying $(u + v + w)^2 \le 3(u^2 + v^2 + w^2)$ and multiplying by $2/Z_\varepsilon$ proves the lemma. $\square$

**Corollary 2.5 (Metastable spectral separation).** *For all $\varepsilon \in (0, 1]$, $\lambda_2(-\mathcal{L}_\varepsilon) \ge \frac{2}{C_{\mathrm{bas}}}\,\varepsilon$.*

*Proof.* Every $f \in H^1(\mathbb{T}^2)$ orthogonal in $L^2(\mu_\varepsilon)$ to the 2-dimensional subspace $\mathrm{span}\{\mathbf{1}_{B_0}, \mathbf{1}_{B_\pi}\}$ has zero mean on both $B_0$ and $B_\pi$. By Lemma 2.4,
$$\|f\|_{L^2(\mu_\varepsilon)}^2 = \frac{1}{2}\mathrm{Var}_{\mu_0}(f) + \frac{1}{2}\mathrm{Var}_{\mu_\pi}(f) \le \frac{C_{\mathrm{bas}}}{2\varepsilon}\bigl(\mathcal{E}_{\varepsilon, B_0}(f, f) + \mathcal{E}_{\varepsilon, B_\pi}(f, f)\bigr) = \frac{C_{\mathrm{bas}}}{2\varepsilon}\,\mathcal{E}_\varepsilon(f, f).$$
The Courant–Fischer min-max theorem yields $\lambda_2(-\mathcal{L}_\varepsilon) \ge 2\varepsilon / C_{\mathrm{bas}}$. $\square$

### 2.4. Exact sharp lower bound for $\lambda_1(-\mathcal{L}_\varepsilon)$

**Theorem 2 (Part (b) — Exact sharp spectral gap and relaxation time).** *As $\varepsilon \to 0$,*
$$\lambda_1(-\mathcal{L}_\varepsilon) = \frac{16\sqrt{2}}{\Gamma(1/4)^3}\,\varepsilon^{5/4}\bigl(1 + O(\varepsilon^{1/8})\bigr), \qquad t_{\mathrm{rel}}(\varepsilon) = \frac{\Gamma(1/4)^3}{16\sqrt{2}}\,\varepsilon^{-5/4}\bigl(1 + O(\varepsilon^{1/8})\bigr), \qquad a = \frac{5}{4}.$$

*Proof.* The upper bound is Proposition 2.2. For the matching sharp lower bound, let $f \in C^\infty(\mathbb{T}^2)$ satisfy $\int f\,d\mu_\varepsilon = 0$, $\int f^2\,d\mu_\varepsilon = 1$, and $\mathcal{E}_\varepsilon(f, f) \le C_1 \varepsilon^{5/4}$ (where $C_1 := \frac{32\sqrt{2}}{\Gamma(1/4)^3}$; if $\mathcal{E}_\varepsilon(f, f) > C_1 \varepsilon^{5/4}$, the bound is already satisfied).

**Step 1 (Basin means saturate the variance).** Let $m_0 := \int_{B_0} f\,d\mu_0$ and $m_\pi := \int_{B_\pi} f\,d\mu_\pi$. Since $\int f\,d\mu_\varepsilon = 0$, $m_\pi = -m_0 =: -m$. By the exact variance decomposition (`partB_variance_decomposition` in Lean) and Lemma 2.4,
$$1 = m^2 + \frac{1}{2}\mathrm{Var}_{\mu_0}(f) + \frac{1}{2}\mathrm{Var}_{\mu_\pi}(f) \le m^2 + \frac{C_{\mathrm{bas}}}{2\varepsilon}\mathcal{E}_\varepsilon(f, f) \le m^2 + \frac{C_{\mathrm{bas}} C_1}{2}\,\varepsilon^{1/4},$$
so $|m| \ge 1 - O(\varepsilon^{1/4})$. By Jensen's inequality and Lemma 2.4, the unweighted strip means $a_0, a_\pi$ also satisfy
$$(m_0 - a_0)^2 \le \frac{2}{Z_\varepsilon}\int_{B_0} (f - a_0)^2 e^{-L/\varepsilon}\,dx\,dy \le \frac{C_{\mathrm{bas}}}{\varepsilon}\mathcal{E}_{\varepsilon, B_0}(f, f) = O(\varepsilon^{1/4}),$$
and identically $(m_\pi - a_\pi)^2 = O(\varepsilon^{1/4})$. Therefore $|a_0 - a_\pi| = 2 - O(\varepsilon^{1/8})$.

**Step 2 (Transverse slice-average lower bound on each vertical bridge).** Fix $\delta := \varepsilon^{1/9}$ (so $\delta \to 0$ and $\varepsilon^{1/2}\delta^{-3} = \varepsilon^{1/6} \to 0$) and $\eta := \pi/6$. Consider the four pairwise-disjoint bridge corridors
$$R_{j, s} := \bigl\{(x, y) \in \mathbb{T}^2 : |x - j\pi| \le \eta,\ s y \in [\delta, \pi - \delta]\bigr\}, \qquad j \in \{0, 1\},\ s \in \{+, -\}.$$
Focus on $R_{0, +} = [-\eta, \eta] \times [\delta, \pi - \delta]$ (the other three are congruent). For each $y \in [\delta, \pi - \delta]$, define the transverse probability density and slice average
$$W_\varepsilon(y) := \int_{-\eta}^{\eta} e^{-L(x,y)/\varepsilon}\,dx, \qquad p(x, y) := \frac{e^{-L(x,y)/\varepsilon}}{W_\varepsilon(y)}, \qquad \bar{f}(y) := \int_{-\eta}^{\eta} f(x, y)\,p(x, y)\,dx.$$
Differentiating $\bar{f}(y)$ yields the exact identity
$$\bar{f}'(y) = \int_{-\eta}^{\eta} \partial_y f(x, y)\,p(x, y)\,dx - \frac{1}{\varepsilon}\mathrm{Cov}_{p(\cdot, y)}\!\bigl(f(\cdot, y),\, \partial_y L(\cdot, y)\bigr).$$
On $[-\eta, \eta]$, the potential $V_y(x) = \sin^2 x\sin^4 y/\varepsilon$ satisfies $V_y''(x) = 2\cos(2x)\sin^4 y/\varepsilon \ge \sin^4 y/\varepsilon$ (verified in Lean: `partB_bridge_log_concavity`). By the elementary 1D Bakry–Émery theorem on $[-\eta, \eta]$ (differentiating the Neumann eigenfunction equation $-u'' + V_y' u' = \lambda u$, multiplying by $u' e^{-V_y}$, and integrating by parts with zero boundary terms since $u'(\pm\eta) = 0$),
$$\mathrm{Var}_{p(\cdot, y)}\!\bigl(f(\cdot, y)\bigr) \le \frac{\varepsilon}{\sin^4 y}\int_{-\eta}^{\eta} (\partial_x f(x, y))^2\,p(x, y)\,dx.$$
Meanwhile, $\partial_y L(x, y) = 4\sin^2 x\sin^3 y\cos y$, and changing variable $u = \sin x$ on $[-\pi/6, \pi/6]$ gives $\mathbb{E}_{p(\cdot, y)}[\sin^4 x] \le C\varepsilon^2 / \sin^8 y$, so
$$\frac{1}{\varepsilon^2}\mathrm{Var}_{p(\cdot, y)}(\partial_y L) \cdot \frac{\varepsilon}{\sin^4 y} \le C\frac{\varepsilon\cos^2 y}{\sin^6 y} \le C\varepsilon\delta^{-6}.$$
Applying Cauchy–Schwarz and Young's inequality (`partB_young_sq` in Lean) with $\gamma := \varepsilon^{1/2}\delta^{-3} = \varepsilon^{1/6}$ gives
$$\bar{f}'(y)^2 \le (1 + \gamma)\int_{-\eta}^{\eta} (\partial_y f)^2 p\,dx + (1 + \gamma^{-1})C\varepsilon\delta^{-6}\int_{-\eta}^{\eta} (\partial_x f)^2 p\,dx \le \bigl(1 + C'\varepsilon^{1/6}\bigr)\int_{-\eta}^{\eta} |\nabla f|^2 p\,dx.$$
Multiplying by $W_\varepsilon(y)$, integrating over $y \in [\delta, \pi - \delta]$, and applying 1D Cauchy–Schwarz:
$$\int_{R_{0,+}} |\nabla f|^2 e^{-L/\varepsilon}\,dx\,dy \ge \frac{1}{1 + C'\varepsilon^{1/6}}\int_\delta^{\pi-\delta} W_\varepsilon(y)\bar{f}'(y)^2\,dy \ge \frac{1}{1 + C'\varepsilon^{1/6}}\,\frac{\bigl(\bar{f}(\pi - \delta) - \bar{f}(\delta)\bigr)^2}{\int_\delta^{\pi-\delta} W_\varepsilon(y)^{-1}\,dy}.$$

**Step 3 (Anchor matching $|\bar{f}(\delta) - a_0| = O(\varepsilon^{1/8})$).** Decompose
$$\bar{f}(\delta) - a_0 = \underbrace{\int_{-\eta}^{\eta} (f(x,\delta) - f(x,0))p(x,\delta)\,dx}_{I_1} + \underbrace{\int_{-\eta}^{\eta} (f(x,0) - \tilde{f}(x))p(x,\delta)\,dx}_{I_2} + \underbrace{\int_{-\eta}^{\eta} (\tilde{f}(x) - a_0)p(x,\delta)\,dx}_{I_3}.$$
- For $I_3$: by Step 3 of Lemma 2.4, $I_3^2 \le \sup_{x} (\tilde{f}(x) - a_0)^2 \le \frac{\pi e Z_\varepsilon}{2\varepsilon^{5/4}}\mathcal{E}_{\varepsilon, S_0}(f, f) = O(\varepsilon^{1/4})$.
- For $I_2$: by Step 2 of Lemma 2.4 and $p(x, \delta) \le W_\varepsilon(\delta)^{-1} \le C\sin^2\delta\,\varepsilon^{-1/2}$,
  $$I_2^2 \le \int_{-\eta}^{\eta} (f(x,0) - \tilde{f}(x))^2 p(x,\delta)\,dx \le C\sin^2\delta\,\frac{\varepsilon^{1/4}}{\varepsilon^{1/2}}\frac{Z_\varepsilon}{\varepsilon}\mathcal{E}_{\varepsilon, S_0}(f, f) = O(\delta^2\varepsilon^{1/4}).$$
- For $I_1$: write $f(x, \delta) - f(x, 0) = \int_0^\delta \partial_y f(x, y)\,dy$ and apply Cauchy–Schwarz with weight $e^{-L(x,y)/\varepsilon}$. Since $L(x, y) \le L(x, \delta)$ for $y \in [0, \delta]$, we have $p(x, \delta)^2 e^{L(x,y)/\varepsilon} \le p(x, \delta)/W_\varepsilon(\delta)$, so
  $$I_1^2 \le \left(\int_{-\eta}^{\eta}\int_0^\delta (\partial_y f)^2 e^{-L/\varepsilon}\,dy\,dx\right)\left(\int_{-\eta}^{\eta}\int_0^\delta \frac{p(x,\delta)}{W_\varepsilon(\delta)}\,dy\,dx\right) \le \frac{\delta}{W_\varepsilon(\delta)}\cdot \frac{Z_\varepsilon}{\varepsilon}\mathcal{E}_\varepsilon(f, f) \le C\delta\sin^2\delta\,\varepsilon^{-5/4}\mathcal{E}_\varepsilon(f, f) = O(\delta^3) = O(\varepsilon^{1/3}).$$
Combining $I_1, I_2, I_3$ gives $|\bar{f}(\delta) - a_0| = O(\varepsilon^{1/8})$, and identically $|\bar{f}(\pi - \delta) - a_\pi| = O(\varepsilon^{1/8})$ on all four corridors. Thus $|\bar{f}_{j,s}(\pi - \delta) - \bar{f}_{j,s}(\delta)| \ge 2 - O(\varepsilon^{1/8})$.

**Step 4 (Summing the four disjoint corridors).** On $y \in [\delta, \pi - \delta]$, Laplace asymptotics give $W_\varepsilon(y) = \frac{\sqrt{\pi\varepsilon}}{\sin^2 y}(1 + O(\varepsilon\delta^{-4})) = \frac{\sqrt{\pi\varepsilon}}{\sin^2 y}(1 + O(\varepsilon^{5/9}))$, whence
$$\int_\delta^{\pi-\delta} \frac{dy}{W_\varepsilon(y)} = \frac{1}{\sqrt{\pi\varepsilon}}\left(\frac{\pi}{2} + O(\delta^3)\right)\bigl(1 + O(\varepsilon^{5/9})\bigr) = \frac{\sqrt{\pi}}{2\sqrt{\varepsilon}}\bigl(1 + O(\varepsilon^{1/3})\bigr).$$
Summing Step 2 over the four disjoint corridors $R_{j,s}$ and substituting Proposition 2.1 (`partB_sharp_constant_assembly` in Lean):
$$\mathcal{E}_\varepsilon(f, f) \ge \sum_{j, s} \mathcal{E}_{\varepsilon, R_{j, s}}(f, f) \ge \frac{4\varepsilon}{Z_\varepsilon(1 + C'\varepsilon^{1/6})}\cdot \frac{2\sqrt{\varepsilon}}{\sqrt{\pi}(1 + O(\varepsilon^{1/3}))}\bigl(2 - O(\varepsilon^{1/8})\bigr)^2 = \frac{16\sqrt{2}}{\Gamma(1/4)^3}\,\varepsilon^{5/4}\bigl(1 - O(\varepsilon^{1/8})\bigr). \quad \square$$

---

## 3. Part (c): Degenerate noise $\sqrt{2\varepsilon L}$ and complete uniform hitting laws

Consider now the degenerate-noise SDE on $\mathbb{T}^2$:
$$dX_t = -\nabla L(X_t)\,dt + \sqrt{2\varepsilon L(X_t)}\,dB_t, \qquad X_0 = (x_0, y_0) \in \mathbb{T}^2 \setminus W_0.$$
Because $L$ is invariant under reflections and $\pi$-translations in each coordinate, $\mathbb{T}^2 \setminus W_0$ is the disjoint union of four congruent open cells $(k\pi, (k+1)\pi) \times (\ell\pi, (\ell+1)\pi)$, $k, \ell \in \{0, 1\}$. Without loss of generality take $X_0 \in (0, \pi)^2$; all statements carry over to the other three cells by coordinate reflection/translation.

### 3.1. Non-hitting in finite time, exact decoupling, and a.s. convergence for all $\varepsilon > 0$

**Theorem 3.1 (Universal almost-sure convergence for every $\varepsilon > 0$).** *For every $\varepsilon > 0$ and every $X_0 = (x_0, y_0) \in (0, \pi)^2$:*
1. *$\tau_{W_0} := \inf\{t \ge 0 : X_t \in W_0\} = +\infty$ a.s., so $X_t \in (0, \pi)^2$ for all $t \ge 0$ a.s.*
2. *Under the random clock $s(t) := \int_0^t 2L(X_r)\,dr$ with inverse $t(s)$, the time-changed process $(\theta_s, \phi_s) := X_{t(s)}$ and its cosine coordinates $(u_s, v_s) := (\cos\theta_s, \cos\phi_s)$ satisfy the completely decoupled independent 1D SDEs*
   $$d\theta_s = -\cot\theta_s\,ds + \sqrt{\varepsilon}\,dW_s^{(1)}, \qquad d\phi_s = -2\cot\phi_s\,ds + \sqrt{\varepsilon}\,dW_s^{(2)},$$
   $$du_s = \left(1 - \frac{\varepsilon}{2}\right)u_s\,ds - \sqrt{\varepsilon(1 - u_s^2)}\,dW_s^{(1)}, \qquad dv_s = \left(2 - \frac{\varepsilon}{2}\right)v_s\,ds - \sqrt{\varepsilon(1 - v_s^2)}\,dW_s^{(2)},$$
   *for $s < s_\infty := \int_0^\infty 2L(X_r)\,dr$, where $(W^{(1)}, W^{(2)})$ are independent standard Brownian motions.*
3. *Let $\sigma_u := \inf\{s \ge 0 : |u_s| = 1\}$ and $\sigma_v := \inf\{s \ge 0 : |v_s| = 1\}$. Then $\mathbb{E}[\sigma_u] \le \frac{x_0(\pi - x_0)}{\varepsilon} < \infty$, $\mathbb{E}[\sigma_v] \le \frac{y_0(\pi - y_0)}{\varepsilon} < \infty$, $s_\infty = \sigma := \sigma_u \wedge \sigma_v < \infty$ a.s., and*
   $$\lim_{t \to \infty} X_t = X_\infty := (\theta_\sigma, \phi_\sigma) \in \partial(0, \pi)^2 \subset W_0 \qquad \text{a.s.}$$

*Proof.*
**(1)** On $(0, \pi)^2$, put $U(x, y) := \log L(x, y) = 2\log\sin x + 4\log\sin y$. Applying Itô's formula up to $\tau_n := \inf\{t : L(X_t) \le 1/n\}$ gives $dU(X_t) = b_U(X_t)\,dt + dM_t$ where
$$b_U(x, y) = -4\cos^2 x\sin^4 y - 16\sin^2 x\sin^2 y\cos^2 y - 2\varepsilon\sin^4 y - 4\varepsilon\sin^2 x\sin^2 y,$$
$$d\langle M \rangle_t = 2\varepsilon\bigl(4\cos^2 x_t\sin^4 y_t + 16\sin^2 x_t\sin^2 y_t\cos^2 y_t\bigr)\,dt =: \sigma_U^2(X_t)\,dt.$$
By `partC_logL_bounded` (Lean), $-20 - 6\varepsilon \le b_U \le 0$ and $0 \le \sigma_U^2 \le 40\varepsilon$ globally on $(0, \pi)^2$. Hence on every bounded interval $[0, T]$, $U(X_{t \wedge \tau_n}) \ge U(X_0) - (20 + 6\varepsilon)T + M_{t \wedge \tau_n}$, where $\sup_{t \le T} |M_{t \wedge \tau_n}| < \infty$ a.s. Sending $n \to \infty$ gives $\mathbb{P}(\tau_{W_0} \le T) = 0$ for all $T > 0$, so $\tau_{W_0} = \infty$ a.s.

**(2)** Since $L(X_t) > 0$ for all $t \ge 0$, $s(t) = \int_0^t 2L(X_r)\,dr$ is strictly increasing and continuous. Applying Itô's formula to $u_t = \cos x_t$ and $v_t = \cos y_t$ and dividing by $2L(X_t)$ (`partC_decoupling_drift` in Lean), Knight's multivariate time-change theorem yields independent Brownian motions $(W^{(1)}, W^{(2)})$ (extended independently past $s_\infty$) satisfying the displayed SDEs in both $(\theta_s, \phi_s)$ and $(u_s, v_s)$.

**(3)** For the 1D generator $\mathcal{G}_\gamma = -\gamma\cot\theta\,\partial_\theta + \frac{\varepsilon}{2}\partial_\theta^2$ on $(0, \pi)$ ($\gamma \in \{1, 2\}$), test $g(\theta) = \theta(\pi - \theta)$. Then $\mathcal{G}_\gamma g(\theta) = -\gamma\cot\theta\,(\pi - 2\theta) - \varepsilon \le -\varepsilon$ for **all** $\varepsilon > 0$, $\gamma \ge 0$, and $\theta \in (0, \pi)$ (verified in Lean: `partC_universal_exit_barrier`). Applying Dynkin's formula on $[\delta, \pi - \delta]$ and letting $\delta \to 0^+$ yields $\mathbb{E}[\sigma_u] \le x_0(\pi - x_0)/\varepsilon < \infty$ and $\mathbb{E}[\sigma_v] \le y_0(\pi - y_0)/\varepsilon < \infty$, so $\sigma = \sigma_u \wedge \sigma_v < \infty$ a.s. By continuity, $s_\infty \le \sigma$. Conversely, on the event $\{s_\infty < \sigma\}$, the path $(\theta_s, \phi_s)_{s \in [0, s_\infty]}$ stays in a compact subset of $(0, \pi)^2$, so $\inf_{t \ge 0} L(X_t) = c > 0$, forcing $s_\infty = \int_0^\infty 2L(X_r)\,dr = \infty$, a contradiction. Therefore $s_\infty = \sigma < \infty$ a.s., and $X_t = (\theta_{s(t)}, \phi_{s(t)}) \to (\theta_\sigma, \phi_\sigma) \in \partial(0, \pi)^2 \subset W_0$ a.s. $\square$

### 3.2. Exact integrating-factor representation and the Uniform Gaussian Coupling Theorem

Fix $\varepsilon \in (0, 1/2]$. For $\gamma \in \{1, 2\}$ and $z_0 \in (-1, 1)$, let $\gamma_\varepsilon := \gamma - \varepsilon/2 \ge 3\gamma/4$, and let $z_s$ solve
$$dz_s = \gamma_\varepsilon z_s\,ds - \sqrt{\varepsilon(1 - z_s^2)}\,dW_s, \qquad \sigma_z := \inf\{s \ge 0 : |z_s| = 1\}.$$
Multiplying by $e^{-\gamma_\varepsilon s}$ gives the **exact** integrating-factor identity for all $s \le \sigma_z$:
$$z_s = e^{\gamma_\varepsilon s}\bigl(z_0 + \sqrt{\varepsilon}\,M_s^{(\gamma)}\bigr), \qquad M_s^{(\gamma)} := -\int_0^s e^{-\gamma_\varepsilon r}\sqrt{1 - z_r^2}\,dW_r, \qquad \sigma_z = \frac{1}{\gamma_\varepsilon}\log\frac{1}{|z_0 + \sqrt{\varepsilon}\,M_{\sigma_z}^{(\gamma)}|}. \tag{3.1}$$
Define the deterministic hitting time $T_\gamma(z_0) := \frac{1}{\gamma}\log\frac{1}{|z_0|}$ (with $T_\gamma(0) := +\infty$) and the **Gaussian surrogate martingale** on the same Brownian motion $W$:
$$\widehat{M}_s^{(\gamma)}(z_0) := -\int_0^{s \wedge T_\gamma(z_0)} e^{-\gamma r}\sqrt{1 - z_0^2 e^{2\gamma r}}\,dW_r, \qquad s \ge 0. \tag{3.2}$$
Its exact variance at $s \le T_\gamma(z_0)$ is
$$V_\gamma(z_0; s) := \int_0^s e^{-2\gamma r}(1 - z_0^2 e^{2\gamma r})\,dr = \frac{1 - e^{-2\gamma s}}{2\gamma} - z_0^2 s, \qquad V_\gamma(z_0; T_\gamma(z_0)) = \frac{1 - z_0^2 + 2z_0^2\log|z_0|}{2\gamma} > 0,$$
where strict positivity for all $|z_0| < 1$ is verified in Lean (`partC_martingale_variance_pos`), and $V_\gamma(z_0; T_\gamma(z_0))$ decreases strictly in $|z_0|$ from $\frac{1}{2\gamma}$ at $z_0 = 0$ to $0$ as $|z_0| \uparrow 1$.

**Theorem 3.2 (Uniform Gaussian Coupling Lemma).** *There exists a universal constant $C_\gamma > 0$ such that for all $\varepsilon \in (0, 1/2]$,*
$$\sup_{z_0 \in (-1, 1)} \mathbb{E}_{z_0}\!\left[\sup_{s \ge 0}\bigl(M_{s \wedge \sigma_z}^{(\gamma)} - \widehat{M}_{s \wedge T_\gamma(z_0)}^{(\gamma)}(z_0)\bigr)^2\right] \le C_\gamma\,\sqrt{\varepsilon}\log\!\left(\frac{1}{\varepsilon}\right).$$

*Proof.* Set $D_s := M_{s \wedge \sigma_z}^{(\gamma)} - \widehat{M}_{s \wedge T_\gamma(z_0)}^{(\gamma)}(z_0)$. By Doob's $L^2$ maximal inequality and Itô isometry,
$$\mathbb{E}\!\left[\sup_{s \ge 0} D_s^2\right] \le 4\mathbb{E}[\langle D \rangle_\infty] = 4\mathbb{E}\!\left[\int_0^\infty \bigl(a(r) - b(r)\bigr)^2 dr\right],$$
where $a(r) := e^{-\gamma_\varepsilon r}\sqrt{1 - z_r^2}\,\mathbf{1}_{r \le \sigma_z}$ and $b(r) := e^{-\gamma r}\sqrt{1 - z_0^2 e^{2\gamma r}}\,\mathbf{1}_{r \le T_\gamma}$. Split the integral at $R := \frac{1}{\gamma}\log\frac{1}{\varepsilon}$:
- For $r \ge R$: $0 \le a(r), b(r) \le e^{-\gamma_\varepsilon r}$, so $\int_R^\infty (a(r) - b(r))^2 dr \le \frac{1}{2\gamma_\varepsilon}e^{-2\gamma_\varepsilon R} \le \frac{2}{3\gamma}\varepsilon^{3/2}$.
- For $r \in [0, R]$: write $(a(r) - b(r))^2 \le 2 e^{-2\gamma_\varepsilon r}(1 - e^{-\varepsilon r/2})^2 + 2 e^{-2\gamma r}(\sqrt{P(r)} - \sqrt{Q(r)})^2$, where $P(r) := (1 - z_r^2)\mathbf{1}_{r \le \sigma_z} \in [0, 1]$ and $Q(r) := (1 - z_0^2 e^{2\gamma r})\mathbf{1}_{r \le T_\gamma} \in [0, 1]$. The first term integrates to $O(\varepsilon^2)$. For the second, `partC_sqrt_sq_le_abs_sub` (Lean) gives $(\sqrt{P(r)} - \sqrt{Q(r)})^2 \le |P(r) - Q(r)|$. Put $M^* := \sup_{s \ge 0} |M_{s \wedge \sigma_z}^{(\gamma)}|$. Checking all four cases of $(r \le \sigma_z, r \le T_\gamma)$:
  - $r > \sigma_z, r > T_\gamma$: $|P(r) - Q(r)| = 0$.
  - $r \le \sigma_z, r \le T_\gamma$: by (3.1) and `partC_coupling_integrand_bound` (Lean),
    $$e^{-2\gamma r}|P(r) - Q(r)| = \bigl|e^{-\varepsilon r}(z_0 + \sqrt{\varepsilon} M_r)^2 - z_0^2\bigr| \le (1 - e^{-\varepsilon r})z_0^2 + 2\sqrt{\varepsilon}|z_0|M^* + \varepsilon (M^*)^2.$$
  - $r \le \sigma_z, r > T_\gamma$: $Q(r) = 0$ and $z_0^2 e^{2\gamma r} > 1 \ge z_r^2$, so $e^{-2\gamma r}(1 - z_r^2) < z_0^2 - e^{-\varepsilon r}(z_0 + \sqrt{\varepsilon} M_r)^2 \le (1 - e^{-\varepsilon r})z_0^2 + 2\sqrt{\varepsilon}|z_0|M^*$.
  - $r > \sigma_z, r \le T_\gamma$: $P(r) = 0$ and $e^{-2\gamma r} - z_0^2 < e^{-2\gamma\sigma_z} - z_0^2 = e^{-\varepsilon\sigma_z}(z_0 + \sqrt{\varepsilon} M_{\sigma_z})^2 - z_0^2 \le 2\sqrt{\varepsilon}|z_0|M^* + \varepsilon(M^*)^2$.
Since $\mathbb{E}[(M^*)^2] \le 4\mathbb{E}[\langle M^{(\gamma)} \rangle_\infty] \le \frac{2}{\gamma_\varepsilon} \le \frac{8}{3\gamma}$ and $\mathbb{E}[M^*] \le \sqrt{8/(3\gamma)}$ uniformly over all $z_0 \in (-1, 1)$, integrating over $r \in [0, R]$ yields $\mathbb{E}[\langle D \rangle_\infty] \le C_\gamma'\sqrt{\varepsilon}\log(1/\varepsilon)$. $\square$

Now define the explicit **Gaussian surrogate hitting point** $\widehat{X}_\infty^\varepsilon(x_0, y_0) \in \partial(0, \pi)^2 \subset W_0$ from the independent Gaussian processes $(\widehat{M}^{(1)}, \widehat{M}^{(2)})$ of (3.2):
$$\hat{U}_* := u_0 + \sqrt{\varepsilon}\,\widehat{M}_{T_1(u_0)}^{(1)}(u_0), \qquad \hat{V}_* := v_0 + \sqrt{\varepsilon}\,\widehat{M}_{T_2(v_0)}^{(2)}(v_0),$$
$$\hat{\sigma}_u := \log_+\!\left(\frac{1}{|\hat{U}_*|}\right), \qquad \hat{\sigma}_v := \frac{1}{2}\log_+\!\left(\frac{1}{|\hat{V}_*|}\right),$$
and put $C_\varepsilon(z)=\mathrm{clip}_{[-1+\varepsilon,1-\varepsilon]}(z)$. Clipping the **nonwinning** coordinate this way makes the branch readable from the point even on an overshoot; compared with clipping to $[-1,1]$, it changes the angle by at most $\pi\sqrt\varepsilon$. Set
$$\widehat{X}_\infty^\varepsilon := \begin{cases}
\Bigl(\arccos(\mathrm{sgn}\,\hat{U}_*),\; \arccos\bigl(C_\varepsilon(e^{2\hat{\sigma}_u}(v_0 + \sqrt{\varepsilon}\,\widehat{M}_{\hat{\sigma}_u}^{(2)}))\bigr)\Bigr) \in V, & \text{if } \hat{\sigma}_u \le \hat{\sigma}_v,\\[4pt]
\Bigl(\arccos\bigl(C_\varepsilon(e^{\hat{\sigma}_v}(u_0 + \sqrt{\varepsilon}\,\widehat{M}_{\hat{\sigma}_v}^{(1)}))\bigr),\; \arccos(\mathrm{sgn}\,\hat{V}_*)\Bigr) \in H, & \text{if } \hat{\sigma}_v < \hat{\sigma}_u.
\end{cases} \tag{3.3}$$

**Theorem 3.3 (Uniform hitting-law approximation over arbitrary compact $K \subset \mathbb{T}^2 \setminus W_0$).** *For every compact $K \subset (0, \pi)^2$, there exists $C(K) > 0$ such that for all $\varepsilon \in (0, 1/2]$,*
$$\sup_{(x_0, y_0) \in K} \mathbb{P}_{(x_0, y_0)}\!\bigl(\mathbf{1}_{\{X_\infty \in V\}} \neq \mathbf{1}_{\{\widehat{X}_\infty^\varepsilon \in V\}}\bigr) \le C(K)\,\varepsilon^{1/6}\log\!\left(\frac{1}{\varepsilon}\right),$$
$$\sup_{(x_0, y_0) \in K} W_1\!\bigl(\mathrm{Law}_{(x_0,y_0)}(X_\infty),\, \mathrm{Law}_{(x_0,y_0)}(\widehat{X}_\infty^\varepsilon)\bigr) \le C(K)\,\varepsilon^{1/24}\log\!\left(\frac{1}{\varepsilon}\right).$$

*Proof.* Since $K \subset (0, \pi)^2$ is compact, $\max(|u_0|, |v_0|) \le 1 - \eta$ on $K$ for some $\eta = \eta(K) > 0$, so $V_\gamma(z_0; T_\gamma(z_0)) \ge c(\eta) > 0$ uniformly on $K$. Consequently, both $\hat{U}_*$ and $\hat{V}_*$ have Gaussian densities bounded uniformly above by $C_0(\eta)\varepsilon^{-1/2}$.

Set $U_* := u_0 + \sqrt{\varepsilon}M_{\sigma_u}^{(1)}$ and $V_* := v_0 + \sqrt{\varepsilon}M_{\sigma_v}^{(2)}$. By Theorem 3.2 and Markov's inequality, for $\rho := \varepsilon^{2/3}$, the bad coupling event $\mathcal{B}_1 := \{|U_* - \hat{U}_*| > \rho \text{ or } |V_* - \hat{V}_*| > \rho \text{ or } \max(|\hat{U}_*|, |\hat{V}_*|)\ge 1\}$ has probability $\le C(K)\varepsilon^{1/6}\log(1/\varepsilon)$; the last exclusion costs $O(e^{-c(K)/\varepsilon})$ by Gaussian tails. Each true exit time has a continuous distribution: first cross an intermediate pair of interior levels bracketing the start, whose hitting-time law on each exit side has no atoms by the bounded-drift change of measure in angle coordinates on that interval. Apply the strong Markov property at that hit. Independence now excludes true ties. Off $\mathcal B_1$, (3.1) gives
$$\sigma_u < \sigma_v \iff |U_*|^{\frac{2 - \varepsilon/2}{1 - \varepsilon/2}} > |V_*|, \qquad \hat{\sigma}_u < \hat{\sigma}_v \iff \hat{U}_*^2 > |\hat{V}_*|.$$
Off $\mathcal{B}_1$, $\bigl||U_*|^{\frac{2-\varepsilon/2}{1-\varepsilon/2}} - \hat{U}_*^2\bigr| \le 4\rho + C\varepsilon\log(1/\varepsilon) \le 5\rho$ (using $|t^{2+\delta} - t^2| \le C\delta$ on $[0, 2]$), so selection can disagree only if $||\hat{V}_*| - \hat{U}_*^2| \le 6\rho$. Conditioning on $\hat{U}_*$ (independent of $\hat{V}_*$) and using the uniform density bound $C_0(\eta)\varepsilon^{-1/2}$ for $\hat{V}_*$ gives
$$\mathbb{P}\!\left(\bigl||\hat{V}_*| - \hat{U}_*^2\bigr| \le 6\rho\right) \le 24 C_0(\eta)\rho\,\varepsilon^{-1/2} = 24 C_0(\eta)\varepsilon^{1/6}.$$
This proves the stratum-selection bound.

For the Wasserstein-1 position bound, restrict to the good event $\mathcal{G}$ where selection agrees, $\mathcal{B}_1^c$ holds, $\min(|\hat{U}_*|, |\hat{V}_*|) \ge \varepsilon^{7/12}$, $\sup_{s \ge 0}|M_{s\wedge\sigma_z}^{(\gamma)} - \widehat{M}_{s\wedge T_\gamma}^{(\gamma)}| \le \varepsilon^{1/6}$, and $\mathrm{sgn}(U_*) = \mathrm{sgn}(\hat{U}_*)$, $\mathrm{sgn}(V_*) = \mathrm{sgn}(\hat{V}_*)$. By the uniform density bound $C_0(\eta)\varepsilon^{-1/2}$ and Markov's inequality on Theorem 3.2, $\mathbb{P}(\mathcal{G}^c) \le C(K)\varepsilon^{1/12}\log(1/\varepsilon)$. For either winning coordinate let $s,\hat s$ be its true and surrogate times, and let $z$ be the other coordinate with drift index $\gamma$. On $\mathcal G$ the relative error of each terminal amplitude is $O(\varepsilon^{2/3-7/12})$, and $\hat s=O(\log(1/\varepsilon))$. Taking logs in (3.1) gives
$$|s-\hat s|\le D\varepsilon^{1/12},\qquad |e^{\gamma\hat s-\gamma_\varepsilon s}-1|\le D'\varepsilon^{1/12}.$$
For the vertical branch $s=\sigma_u,\hat s=\hat\sigma_u,\gamma=2$ and $e^{2\hat s}=|\hat U_*|^{-2}\le |\hat V_*|^{-1}\le\varepsilon^{-7/12}$. For the horizontal branch $s=\sigma_v,\hat s=\hat\sigma_v,\gamma=1$ and $e^{\hat s}=|\hat V_*|^{-1/2}\le\varepsilon^{-7/24}$. Since $|z_s|\le1$, (3.1), the uniform coupling on $\mathcal G$, and nonexpansiveness of clipping give, on each branch,
$$\left|z_s-C_\varepsilon\!\left(e^{\gamma\hat s}(z_0+\sqrt\varepsilon\,\widehat M^{(\gamma)}_{\hat s})\right)\right|
\le \varepsilon+D'\varepsilon^{1/12}+\sqrt\varepsilon e^{\gamma\hat s}\varepsilon^{1/6}
+\sqrt\varepsilon e^{\gamma\hat s}|\widehat M^{(\gamma)}_s-\widehat M^{(\gamma)}_{\hat s}|.$$
The third term is at most $\varepsilon^{1/12}$ in both cases. For the last term squared, enlarge the event of integration to $A=\{|s-\hat s|\le D\varepsilon^{1/12}\}$ **before conditioning**. In the vertical case condition on the entire first Brownian path, in the horizontal case on the entire second. The two times and $A$ are then fixed, and the other Brownian path is independent. Formula (3.2) gives the conditional second moment on $A$ bounded by
$$\varepsilon e^{2\gamma\hat s}\int_{s\wedge\hat s}^{s\vee\hat s} e^{-2\gamma r}\,dr
\le \varepsilon e^{2\gamma D\varepsilon^{1/12}}|s-\hat s|\le C\varepsilon^{13/12}.$$
Thus the last term restricted to the good branch has $L^2$ norm $O(\varepsilon^{13/24})$. This uses deterministic-time Gaussian increments under conditioning; the surrogate time need not be a stopping time. The mean cosine error on the good event is $O(\varepsilon^{1/12})$, and the complement costs at most the torus diameter times its probability. Since $\arccos$ is $1/2$-Hölder on $[-1, 1]$ ($|\arccos a - \arccos b| \le \pi\sqrt{|a - b|}$), Jensen's inequality gives
$$\mathbb{E}\bigl[d_{\mathbb{T}^2}(X_\infty, \widehat{X}_\infty^\varepsilon)\bigr] \le C(K)\varepsilon^{1/24}\log\!\left(\frac{1}{\varepsilon}\right). \quad \square$$

### 3.3. Complete regime classification (Corollaries of Theorems 3.2–3.3)

Evaluating the explicit Gaussian surrogate (3.3) immediately yields sharp closed-form asymptotics in every regime of $\mathbb{T}^2 \setminus W_0$. Write
$$\tau_1^2(u) := \frac{1 - u^2}{2u^2} + \log|u| > 0, \qquad \tau_2^2(v) := \frac{1 - v^2}{16v^2} + \frac{1}{8}\log|v| > 0 \qquad (u, v \in (-1, 1) \setminus \{0\}),$$
whose strict positivity is verified in Lean (`partC_timing_variance_pos`), and note that deterministic arrival times satisfy $s_u(u_0) = -\log|u_0| < -\frac{1}{2}\log|v_0| = s_v(v_0) \iff u_0^2 > |v_0|$ (`partC_separatrix_iff` in Lean).

1. **Interior vertical basin ($u_0^2 > |v_0|$, $\lambda = 1/2$ selected):** Uniformly on compact subsets of $\{u_0^2 > |v_0|\} \cap (0,\pi)^2$, $X_\infty$ hits the nearest vertical circle $x_\infty = \arccos(\mathrm{sgn}\,u_0) \in \{0, \pi\}$ with probability $1 - O(e^{-c/\varepsilon})$, at deterministic cosine $v_* = v_0 / u_0^2 \in (-1, 1)$, with exact Gaussian fluctuation
   $$\frac{v_{\sigma_u} - v_*}{\sqrt{\varepsilon}} \xrightarrow{d} \mathcal{N}\!\bigl(0,\, \Sigma_V^2(u_0, v_0)\bigr), \qquad \frac{X_\infty^{(2)} - \arccos v_*}{\sqrt{\varepsilon}} \xrightarrow{d} \mathcal{N}\!\left(0,\, \frac{\Sigma_V^2(u_0, v_0)}{1 - v_*^2}\right),$$
   $$\Sigma_V^2(u_0, v_0) = \frac{1}{u_0^4}V_2(v_0; s_u) + 4v_*^2 \tau_1^2(u_0) = \frac{1 - u_0^4}{4u_0^4} + 2v_*^2\frac{1 - u_0^2}{u_0^2} + 5v_*^2\log|u_0|.$$
   *Named start $X_0 = (\pi/4, \pi/2)$:* here $u_0 = 1/\sqrt{2}$, $v_0 = v_* = 0$, giving $\Sigma_V^2(1/\sqrt{2}, 0) = 3/4$ (`partC_named_start_variance` in Lean) and $(X_\infty^{(2)} - \pi/2)/\sqrt{\varepsilon} \xrightarrow{d} \mathcal{N}(0, 3/4)$ on $\{x = 0\}$.

2. **Interior horizontal basin ($|v_0| > u_0^2$, $\lambda = 1/4$ selected):** Uniformly on compact subsets of $\{|v_0| > u_0^2\} \cap (0,\pi)^2$, $X_\infty$ hits the nearest horizontal circle $y_\infty = \arccos(\mathrm{sgn}\,v_0) \in \{0, \pi\}$ with probability $1 - O(e^{-c/\varepsilon})$, at deterministic cosine $u_* = u_0/\sqrt{|v_0|} \in (-1, 1)$, with exact Gaussian fluctuation
   $$\frac{u_{\sigma_v} - u_*}{\sqrt{\varepsilon}} \xrightarrow{d} \mathcal{N}\!\bigl(0,\, \Sigma_H^2(u_0, v_0)\bigr), \qquad \frac{X_\infty^{(1)} - \arccos u_*}{\sqrt{\varepsilon}} \xrightarrow{d} \mathcal{N}\!\left(0,\, \frac{\Sigma_H^2(u_0, v_0)}{1 - u_*^2}\right),$$
   $$\Sigma_H^2(u_0, v_0) = \frac{1}{|v_0|}V_1(u_0; s_v) + u_*^2\tau_2^2(v_0) = \frac{1 - |v_0|}{2|v_0|} + u_*^2\frac{1 - v_0^2}{16v_0^2} + \frac{5}{8}u_*^2\log|v_0|.$$

3. **Macroscopic separatrix crossover ($u_0^2 - |v_0| = c\sqrt{\varepsilon} + o(\sqrt{\varepsilon})$, bounded away from $(0,0)$):** Take $u_0 \to u_* > 0, v_0 \to v_* = u_*^2 \in (0, 1)$ (the other three quadrants are congruent). Then $\hat{\sigma}_v - \hat{\sigma}_u = \sqrt{\varepsilon}(\Delta + o_p(1))$, where $\Delta \sim \mathcal{N}(\frac{c}{2v_*},\, \tau_1^2(u_*) + \tau_2^2(v_*))$. By `partC_separatrix_variance_identity` (Lean),
   $$4v_*^2\bigl(\tau_1^2(u_*) + \tau_2^2(v_*)\bigr) = \frac{1 + 8v_* - 9v_*^2}{4} + \frac{5}{2}v_*^2\log v_*.$$
   Hence the vertical-selection probability follows the exact Gaussian crossover
   $$\mathbb{P}(X_\infty \in V) \to \Phi\!\left(\frac{c}{2v_*\sqrt{\tau_1^2(u_*) + \tau_2^2(v_*)}}\right),$$
   and the rescaled landing position near the crossing $(0, 0)$ obeys the joint $O(\varepsilon^{1/4})$ law
   $$\left(\frac{X_\infty^{(1)}}{\varepsilon^{1/4}},\, \frac{X_\infty^{(2)}}{\varepsilon^{1/4}}\right) \xrightarrow{d} \left(\sqrt{2(-\Delta)_+},\; 2\sqrt{\Delta_+}\right),$$
   exhibiting an exact $\sqrt{2}$ scale ratio between the vertical ($\gamma = 1$) and horizontal ($\gamma = 2$) landing arms at the crossing.

4. **Parabolic corner window ($u_0 = \alpha\varepsilon^{1/4}$, $v_0 = \beta\varepsilon^{1/2}$):** Here $\hat{U}_* = \varepsilon^{1/4}(\alpha + O_p(\varepsilon^{1/4}))$ and $\hat{V}_* = \varepsilon^{1/2}(\beta + G^{(2)} + o_p(1))$ with $G^{(2)} \sim \mathcal{N}(0, 1/4)$. Writing $G^{(2)} = \frac{1}{2}Z$ ($Z \sim \mathcal{N}(0, 1)$), `partC_parabolic_corner_iff` (Lean) gives
   $$\mathbb{P}(X_\infty \in V) = \mathbb{P}\bigl(|\beta + \tfrac{1}{2}Z| < \alpha^2\bigr) + o(1) \to \Phi\bigl(2(\alpha^2 - \beta)\bigr) - \Phi\bigl(-2(\alpha^2 + \beta)\bigr).$$
   As $v_* \to 0^+$, the macroscopic separatrix denominator $2v_*\sqrt{\tau_1^2 + \tau_2^2} \to 1/2$, so $\Phi(c / (2v_*\sqrt{\tau_1^2 + \tau_2^2})) \to \Phi(2c)$, matching the parabolic corner law continuously along $c = \alpha^2 - \beta$ as $\alpha^2 + \beta \to \infty$.

5. **Unstable cell center $X_0 = (\pi/2, \pi/2)$ ($\alpha = \beta = 0$):** Although $(\pi/2, \pi/2)$ lies on the algebraic separatrix $\cos^2 x_0 = |\cos y_0|$, the unstable linearization rates $\gamma_v = 2 > 1 = \gamma_u$ produce $\sigma_v = \frac{1}{4}\log(1/\varepsilon) - \frac{1}{2}\log|G^{(2)}| + o_p(1) < \frac{1}{2}\log(1/\varepsilon) - \log|G^{(1)}| + o_p(1) = \sigma_u$. Thus **the flatter horizontal stratum $H$ ($\lambda = 1/4$) is selected with probability tending to $1$**, with exact vertical-escape rate
   $$\mathbb{P}_{(\pi/2, \pi/2)}(X_\infty \in V) = \mathbb{P}\!\bigl(|G^{(2)}| < \varepsilon^{1/2}(G^{(1)})^2\bigr) + o(\varepsilon^{1/2}) = \sqrt{\frac{2}{\pi}}\,\varepsilon^{1/2}\bigl(1 + o(1)\bigr),$$
   and because $G^{(1)} = Z_1/\sqrt{2}$ and $G^{(2)} = Z_2/2$ for independent $Z_1, Z_2 \sim \mathcal{N}(0, 1)$, the landing coordinate on $H$ satisfies
   $$\frac{X_\infty^{(1)} - \pi/2}{\varepsilon^{1/4}} \xrightarrow{d} \frac{Z_1}{\sqrt{|Z_2|}}, \qquad X_\infty^{(2)} \sim \mathrm{Unif}\{0, \pi\} \text{ independent of } \frac{X_\infty^{(1)} - \pi/2}{\varepsilon^{1/4}}.$$

**Justification of the rare vertical exit in case 5.** The uniform error of Theorem 3.3 is larger than this probability, so we give a direct survival estimate. For a cosine diffusion with index $\gamma$ started at zero, write $q=\gamma/\varepsilon+1/2$, $\nu=q+1/2$, $h(z)=(1-z^2)^q$, $A=\int_{-1}^1h(z)\,dz$. Its killed generator satisfies $Lh=-\varepsilon q h$. The transform $h^{-1}L(h\cdot)+\varepsilon q$ equals
$$\frac{\varepsilon}{2}\left[(1-z^2)\partial_{zz}-(2\nu+1)z\partial_z\right].$$
Indeed $e^{\varepsilon q(t\wedge\sigma_z)}h(z_{t\wedge\sigma_z})$ is a bounded martingale on finite intervals, so the change of measure gives a transition law of total mass one whose invariant probability is $h\,dz/A$. In the Gegenbauer basis $C_j^\nu$ its generator eigenvalues are $-\varepsilon j(j+2\nu)/2$. By the Gegenbauer norm formula, $\int(C_j^\nu)^2 h\,dz/A=\nu C_j^\nu(1)/(j+\nu)$; also $|C_j^\nu(z)|\le C_j^\nu(1)$ on $[-1,1]$, $C_{2i+1}^\nu(0)=0$ and $|C_{2i}^\nu(0)|=(\nu)_i/i!$ with the rising factorial. Thus the time-$s$ density relative to $h\,dz/A$, from zero, differs from $1$ uniformly by at most
$$\sum_{i\ge1}(1+2i/\nu)(\nu)_i x^i/i!=(1-x)^{-\nu}-1+2x(1-x)^{-\nu-1},\qquad x=e^{-2\gamma s}.$$
This absolutely convergent expansion follows by applying the generator to each polynomial and matching all polynomial moments, which determine a measure on the compact interval. Undoing the transform cancels $h$. For $\gamma=2$ and $s\ge \tfrac13\log(1/\varepsilon)$ one has $\nu x=O(\varepsilon^{1/3})$, hence uniformly
$$\Pr(\sigma_v>s)=\frac{2}{A}e^{-(2+\varepsilon/2)s}(1+o(1)),\qquad A=B(1/2,q+1)\sim\sqrt{\pi\varepsilon/2}.$$
The event $\sigma_u<\tfrac13\log(1/\varepsilon)$ requires $|M^{(1)}_{\sigma_u}|\ge\varepsilon^{-1/6}$ by (3.1) and has exponentially small probability by bounded quadratic variation. For $a=(2+\varepsilon/2)/(1-\varepsilon/2)$, Theorem 3.2 and the same sub-Gaussian tail bound give
$$\mathbb E e^{-(2+\varepsilon/2)\sigma_u}=\varepsilon^{a/2}\mathbb E|M^{(1)}_{\sigma_u}|^a\sim\varepsilon/2.$$
Averaging the survival estimate at the independent $\sigma_u$ proves $\Pr(\sigma_u<\sigma_v)\sim\sqrt{2/\pi}\,\sqrt\varepsilon$, agreeing with the Gaussian expression in case 5. The landing fluctuation there uses (3.1)–(3.2) at $\sigma_v\to\infty$ in probability; the centered normal sign is independent of its magnitude.

### 3.4. Synthesis: how noise structure governs flatness selection

Comparing Parts (a)–(b) and Part (c) yields a complete quantitative answer to the selection split between $\lambda$ and the basin of first arrival:
- Under **isotropic noise** $\sqrt{2\varepsilon}$, the process escapes the less-flat vertical stratum ($\lambda = 1/2$) on polynomial timescale $\frac{\cos^2\rho}{2\varepsilon}(1 + O(\varepsilon))$, relaxes globally on $\frac{\Gamma(1/4)^3}{16\sqrt{2}}\varepsilon^{-5/4}(1 + O(\varepsilon^{1/8}))$, and concentrates asymptotically with mass $1 - O(\varepsilon^{1/4})$ on the flatter horizontal stratum ($\lambda = 1/4$).
- Under **vanishing noise** $\sqrt{2\varepsilon L}$, the dynamics freezes upon reaching $W_0$: the basin of first arrival ($\cos^2 x_0 > |\cos y_0|$ vs $|\cos y_0| > \cos^2 x_0$) governs selection across almost all of $\mathbb{T}^2 \setminus W_0$, giving the less-flat vertical stratum $V$ ($\lambda = 1/2$) an exact basin area fraction of $\frac{1}{\pi^2}\int_0^\pi \bigl(\pi - 2\arccos(\cos^2 x)\bigr)\,dx \approx 0.3871$ (and the flatter horizontal stratum $H$ an area fraction of $\approx 0.6129$). Only inside the $O(\varepsilon^{1/4}) \times O(\varepsilon^{1/2})$ parabolic corner around the unstable cell centers $(\pm\pi/2, \pm\pi/2)$ does the higher transversal order of $H$ ($\gamma_v = 2 > 1 = \gamma_u$) break the algebraic tie in favor of the flatter stratum $\lambda = 1/4$.

---

## 4. Formal and numerical verification summary

- **Lean 4.33.0 + Mathlib ([MaisO75.lean](MaisO75.lean)):** 22 machine-checked theorems covering all core algebraic cancellations, barrier inequalities, log-concavity bounds, spectral constant assembly, global $\log L$ bounds, decoupling algebra, universal exit barrier, variance positivity/identities, and uniform coupling bounds across Parts (a), (b), and (c). Zero proof gaps, zero warnings; `#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.
- **Independent numerical suite ([verify.py](verify.py)):**
  - *Part (a) 2D Q1-FEM ($\rho = 0.6$):* $\mathbb{E}_{(0,\pi/2)}[\tau_H] - \frac{\cos^2\rho}{2\varepsilon}$ stabilizes at $+2.16$ down to $\varepsilon = 10^{-5}$ (relative error $+6.35 \times 10^{-5}$), confirming $b = 1$ and $O(\varepsilon)$ relative remainder.
  - *Part (b) 2D Q1-FEM & quadrature:* $\lambda_1(-\mathcal{L}_\varepsilon) / (C_*\varepsilon^{5/4})$ approaches $1$ smoothly ($1.0272 \to 1.0162 \to 1.0096 \to 1.0056$ for $\varepsilon = 10^{-3} \to 10^{-6}$); odd-$x$ eigenvalue $\lambda_2/\varepsilon \to 0.4964 \to 0.5000$; $(Z_\varepsilon/(C_0\varepsilon^{1/4}) - 1)/\sqrt{\varepsilon} = -0.07691$ at $\varepsilon = 10^{-4}$ vs exact $C_1/C_0 = -0.07722$.
  - *Part (c) Milstein Monte Carlo ($40{,}000$ paths, $\varepsilon = 10^{-4}$):* named start variance $0.7508$ (pred $0.7500$); interior $V$ $(0.5, 0.2)$ variance $5.312$ (pred $5.372$); interior $H$ $(0.4, 0.5)$ variance $0.4250$ (pred $0.4214$); separatrix crossover $P(V) = 0.0461, 0.5075, 0.8072, 0.9557$ (pred $0.0449, 0.5000, 0.8019, 0.9551$) with $c=0$ corner-scale ratio $1.4307$ (pred $\sqrt{2} = 1.4142$); parabolic corner $P(V) = 0.0077, 0.3830, 0.7192, 0.8324, 0.3600$ (pred $0.0080$ at finite $\varepsilon$, $0.3829, 0.7217, 0.8400, 0.3558$); cell center quantiles $[0.388, 0.850, 1.592, 2.709]$ vs $|Z_1|/\sqrt{|Z_2|}$ quantiles $[0.392, 0.857, 1.608, 2.772]$.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#73](https://github.com/Math-for-AI-Safety/MAIS/issues/73) (`@xiaohuang-6`, 2026-12-13): MAIS-O75: Candidate complete solution — exact exit time (b = 1), sharp spectral gap (a = 5/4), and degenerate-noise hitting law (progress/recorded).

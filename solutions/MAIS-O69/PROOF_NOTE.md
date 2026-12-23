# MAIS-O69: Sharp Gaussian-Localization Window and Exact Transitional Limit

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

## Summary of Result

We determine the exact phase diagram and transitional limit for **Problem 6.1** of MAIS-A6 (**MAIS-O69**):

Let $d = 2$, $W = \{w \in \mathbb{R}^2 : \|w\|_2 \le 3\}$, $y \sim \mathcal{N}(\mu(w), 1)$ with $\mu(w) = (w_1 - 1)(w_1^2 + w_2^2)^2$, truth $y \sim \mathcal{N}(0, 1)$, reference point $w^* = (1, 0)$, tempering $\beta^* = 1 / \log n$, and localized posterior density proportional to $\exp(-n\beta^* L_n(w) - \frac{\gamma_n}{2}\|w - w^*\|_2^2)$ on $W$, with estimator $\hat\lambda_n(w^*; \gamma_n) = (\mathbb{E}^{\beta^*, \gamma_n}[n L_n(w)] - n L_n(w^*)) / \log n$.

Set
$$t_n := \frac{n}{\log n}, \qquad D_n := \gamma_n - \frac{1}{2}\log t_n - \log\log t_n.$$

**Theorem (Sharp Localization Window and Transitional Limit — Resolution of MAIS-O69).** For every sequence $\gamma_n \to \infty$, convergence holds in probability:

1. **Exact characterization of localization to $\lambda(w^*) = \frac{1}{2}$.**
   $$\hat\lambda_n(w^*; \gamma_n) \;\xrightarrow{\;\mathbb{P}\;}\; \frac{1}{2} \quad \Longleftrightarrow \quad D_n \to +\infty \;\text{ and }\; \frac{\gamma_n}{t_n} \to 0.$$
2. **Transitional scaling.** For every fixed $s \in \mathbb{R}$, along $\gamma_n = \frac{1}{2}\log t_n + \log\log t_n + s + o(1)$,
   $$\hat\lambda_n(w^*; \gamma_n) \;\xrightarrow{\;\mathbb{P}\;}\; \frac{2 + R_s}{4(1 + R_s)}, \qquad R_s := 2^{-13/4}\,\Gamma\!\left(\frac{1}{4}\right)\,e^{-s/2},$$
   which maps $s \in (-\infty, +\infty)$ strictly and monotonically onto $(\frac{1}{4}, \frac{1}{2})$.
3. **Sub-critical regime (leakage to the origin).** If $D_n \to -\infty$, then $\hat\lambda_n(w^*; \gamma_n) \xrightarrow{\mathbb{P}} \frac{1}{4} = \lambda((0,0))$.
4. **Over-pinned regime.** If $\gamma_n / t_n \to c \in (0, \infty)$, then $\hat\lambda_n(w^*; \gamma_n) \xrightarrow{\mathbb{P}} \frac{1}{2(1 + c)}$; if $\gamma_n / t_n \to \infty$, then $\hat\lambda_n(w^*; \gamma_n) \xrightarrow{\mathbb{P}} 0$.

All exact algebraic, Gamma-function, Gaussian-integral, outer-suppression, and transitional-ratio identities are machine-checked in Lean 4.33.0 (`GaussianLocalization.lean`, `--trust=0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Proof

### Step 1: Exact Likelihood Difference and Stochastic Perturbation
Because $Y_1, \dots, Y_n \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ and $\mu(w^*) = 0$, setting $Z_n := n^{-1/2}\sum_{i=1}^n Y_i \sim \mathcal{N}(0, 1)$ and $a_n := Z_n / \sqrt{n} = Z_n / \sqrt{t_n \log n}$ gives
$$n\beta^*\bigl(L_n(w) - L_n(w^*)\bigr) \;=\; \frac{t_n}{2}\mu(w)^2 - \sqrt{\frac{t_n}{\log n}}\,Z_n\,\mu(w) \;=\; \frac{t_n}{2}\bigl(\mu(w) - a_n\bigr)^2 - \frac{Z_n^2}{2\log n}$$
(`loss_diff_completed_square`). The constant $-Z_n^2 / (2\log n)$ cancels from the normalized posterior, so the posterior density on $W$ is proportional to
$$p_n(w) := \exp\!\left(-\frac{t_n}{2}\bigl(\mu(w) - a_n\bigr)^2 - \frac{\gamma_n}{2}\|w - w^*\|_2^2\right),$$
and the estimator is
$$\hat\lambda_n(w^*; \gamma_n) \;=\; \frac{t_n}{2}\mathbb{E}_{p_n}[\mu(w)^2] - \sqrt{\frac{t_n}{\log n}}\,Z_n\,\mathbb{E}_{p_n}[\mu(w)].$$
Fix any $M > 0$ and work on the event $\{|Z_n| \le M\}$, whose probability $1 - 2\Phi(-M)$ tends to $1$ as $M \to \infty$. On this event, $|a_n| \le M (t_n \log n)^{-1/2}$.

### Step 2: Regular Line Chart Near $w^* = (1, 0)$
Let $U_{\mathrm{line}} := \{w \in W : |w_1 - 1| \le \delta,\; |w_2| \le \delta\}$ with $\delta = \frac{1}{4}$. Write $w_1 = 1 + u$, $w_2 = v$, so $\mu(1 + u, v) = u(1 + 2u + u^2 + v^2)^2 = u(1 + O(|u| + v^2))$. Rescaling $u = (t_n + \gamma_n)^{-1/2} \tilde u$ and $v = \gamma_n^{-1/2} \tilde v$:
- Since $t_n \to \infty$ and $\gamma_n \to \infty$, the error terms $O(|u| + v^2) = O((t_n + \gamma_n)^{-1/2} + \gamma_n^{-1})$ vanish uniformly on bounded $(\tilde u, \tilde v)$ sets.
- The stochastic linear shift satisfies $\sqrt{\frac{t_n}{\log n}} |Z_n \mu| \le M (\log n)^{-1/2} \sqrt{\frac{t_n}{t_n + \gamma_n}} |\tilde u|(1 + o(1)) \to 0$ uniformly on compacta and is dominated by $\frac{t_n}{4}\mu^2 + \frac{Z_n^2}{\log n}$.

By dominated convergence and the exact Gaussian integral (`line_gaussian_moment_ratio`, `line_limit_normalized`):
$$Z_{\mathrm{line}} := \int_{U_{\mathrm{line}}} p_n(w)\,dw \;=\; \frac{2\pi}{\sqrt{(t_n + \gamma_n)\,\gamma_n}}\bigl(1 + o(1)\bigr),$$
$$\frac{1}{Z_{\mathrm{line}}} \int_{U_{\mathrm{line}}} \frac{t_n}{2}\mu(w)^2\,p_n(w)\,dw \;=\; \frac{t_n}{2(t_n + \gamma_n)} + o(1) \;=\; \frac{1}{2(1 + \gamma_n / t_n)} + o(1),$$
and the linear stochastic term satisfies $\sqrt{\frac{t_n}{\log n}}|Z_n|\cdot \frac{1}{Z_{\mathrm{line}}}\int_{U_{\mathrm{line}}} |\mu(w)| p_n(w)\,dw = O(M / \sqrt{\log n}) \to 0$.

### Step 3: Uniform Suppression for $\gamma_n > 128 \log t_n$
On $W \setminus U_{\mathrm{line}}$, every point has $\|w - w^*\|_2 \ge \delta = \frac{1}{4}$, so by `outer_energy_lower_bound`, $p_n(w) \le \exp(-\frac{\gamma_n}{32})$, and by `mu_abs_le_on_disk`, $|\mu(w)| \le 324$. Since $\mathrm{Area}(W) = 9\pi$:
$$\int_{W \setminus U_{\mathrm{line}}} p_n(w)\,dw \;\le\; 9\pi\,e^{-\gamma_n / 32}, \qquad \int_{W \setminus U_{\mathrm{line}}} \frac{t_n}{2}\mu(w)^2\,p_n(w)\,dw \;\le\; \frac{324^2 \cdot 9\pi}{2}\, t_n\, e^{-\gamma_n / 32}.$$
Whenever $\gamma_n > 128 \log t_n$, we have $e^{-\gamma_n / 32} \le t_n^{-2} e^{-\gamma_n / 64}$, which satisfies both $9\pi e^{-\gamma_n/32} / Z_{\mathrm{line}} \to 0$ and $\frac{324^2 \cdot 9\pi}{2} t_n e^{-\gamma_n/32} / Z_{\mathrm{line}} \to 0$ across all growth rates of $\gamma_n$ (both $\gamma_n \le t_n$ and $\gamma_n > t_n$). Thus the posterior concentrates entirely on $U_{\mathrm{line}}$ whenever $\gamma_n > 128 \log t_n$, proving $\hat\lambda_n(w^*; \gamma_n) = \frac{1}{2(1 + \gamma_n / t_n)} + o_p(1)$. This immediately establishes Part (4) and the $\gamma_n > 128\log t_n$ half of Part (1).

### Step 4: Origin Chart and Complement Bounds for $\gamma_n \le 128 \log t_n$
Assume now $\gamma_n \le 128 \log t_n$ (in particular $\gamma_n / t_n \to 0$, so $Z_{\mathrm{line}} = 2\pi t_n^{-1/2} \gamma_n^{-1/2}(1 + o(1))$).
- **Origin chart** $U_{\mathrm{orig}} := \{w \in W : \|w\|_2 \le \delta\}$: in polar coordinates $w = (r\cos\theta, r\sin\theta)$, $\mu(w) = -r^4(1 - r\cos\theta)$ and $\|w - w^*\|_2^2 = 1 - 2r\cos\theta + r^2$. Substituting $u = \frac{t_n}{2} r^8$ (so $r = (2 u / t_n)^{1/8}$ and $r\,dr = \frac{1}{8}(2/t_n)^{1/4} u^{-3/4}\,du$):
  - Because $\gamma_n \le 128\log t_n$, on bounded $u$ we have $|\gamma_n r| \lesssim t_n^{-1/8} \log t_n \to 0$, so $\exp(-\frac{\gamma_n}{2}\|w - w^*\|_2^2) = e^{-\gamma_n/2}(1 + o(1))$ uniformly.
  - The stochastic shift satisfies $\sqrt{\frac{t_n}{\log n}} |Z_n \mu| \lesssim M (\log n)^{-1/2} u^{1/2} \to 0$.
  By dominated convergence and `origin_gamma_moment_ratio` ($\Gamma(5/4)/\Gamma(1/4) = 1/4$):
  $$Z_{\mathrm{orig}} := \int_{U_{\mathrm{orig}}} p_n(w)\,dw \;=\; \frac{\pi}{4}\,2^{1/4}\,\Gamma\!\left(\frac{1}{4}\right)\, t_n^{-1/4}\,e^{-\gamma_n/2}\bigl(1 + o(1)\bigr),$$
  $$\frac{1}{Z_{\mathrm{orig}}} \int_{U_{\mathrm{orig}}} \frac{t_n}{2}\mu(w)^2\,p_n(w)\,dw \;=\; \frac{\Gamma(5/4)}{\Gamma(1/4)} + o(1) \;=\; \frac{1}{4} + o(1),$$
  and $\sqrt{\frac{t_n}{\log n}}|Z_n|\cdot \frac{1}{Z_{\mathrm{orig}}}\int_{U_{\mathrm{orig}}} |\mu| p_n\,dw = O(M/\sqrt{\log n}) \to 0$.
- **Remaining complement** $W \setminus (U_{\mathrm{line}} \cup U_{\mathrm{orig}})$ splits into:
  1. The line-strip tail $\{|w_1 - 1| \le \delta,\; |w_2| > \delta\}$: here $w_1^2 + w_2^2 \ge \frac{9}{16}$, so integrating $u = w_1 - 1$ gives $O(t_n^{-1/2})$ while $\int_{|v| > \delta} e^{-\frac{\gamma_n}{2} v^2} dv = O(\gamma_n^{-1/2} e^{-\frac{\gamma_n}{2}\delta^2}) = o(\gamma_n^{-1/2})$, so its mass and moment contributions divided by $Z_{\mathrm{line}}$ both vanish as $O(e^{-\gamma_n / 32}) \to 0$.
  2. The outer region $\{|w_1 - 1| > \delta,\; \|w\|_2 > \delta\}$: here $|\mu(w)| \ge \delta^5 = 4^{-5}$, so for all large $n$ with $|a_n| \le \frac{1}{2}\cdot 4^{-5}$ we have $p_n(w) \le e^{-c t_n}$ with $c = 4^{-10}/8 > 0$, hence both $9\pi e^{-c t_n} / Z_{\mathrm{line}} \to 0$ and $\frac{324^2 \cdot 9\pi}{2} t_n e^{-c t_n} / Z_{\mathrm{line}} \to 0$.

### Step 5: Exact Chart-Mass Ratio and Completion of Parts (1)–(3)
For $\gamma_n \le 128\log t_n$, the chart-mass ratio is
$$R_n \;:=\; \frac{Z_{\mathrm{orig}}}{Z_{\mathrm{line}}} \;=\; 2^{-11/4}\,\Gamma\!\left(\frac{1}{4}\right)\, t_n^{1/4}\,\gamma_n^{1/2}\,e^{-\gamma_n / 2}\,\bigl(1 + o(1)\bigr).$$
Writing $\gamma_n = \frac{1}{2}\log t_n + \log\log t_n + D_n$:
- When $D_n = s + o(1)$, the exact algebraic identity `transition_ratio_exact` gives
  $$R_n \;=\; 2^{-13/4}\,\Gamma\!\left(\frac{1}{4}\right)\,e^{-s/2}\,\sqrt{1 + \frac{2\log\log t_n + 2 s + o(1)}{\log t_n}}\,\bigl(1 + o(1)\bigr) \;\longrightarrow\; R_s,$$
  and therefore by `mixture_formula_properties`,
  $$\hat\lambda_n(w^*; \gamma_n) \;=\; \frac{\frac{1}{2} + \frac{1}{4} R_n}{1 + R_n} + o_p(1) \;\xrightarrow{\;\mathbb{P}\;}\; \frac{2 + R_s}{4(1 + R_s)},$$
  strictly increasing in $s \in \mathbb{R}$ (`transitional_limit_strictMono`).
- Since $x \mapsto x - \log x$ is strictly increasing on $(1, \infty)$: $D_n \to +\infty$ (with $\gamma_n \le 128\log t_n$) forces $R_n \to 0$ and $\hat\lambda_n \xrightarrow{\mathbb{P}} \frac{1}{2}$; while $D_n \to -\infty$ forces $R_n \to +\infty$ and $\hat\lambda_n \xrightarrow{\mathbb{P}} \frac{1}{4}$.
- Finally, if $\hat\lambda_n(w^*; \gamma_n) \xrightarrow{\mathbb{P}} \frac{1}{2}$, then every subsequence must have $D_{n_k} \to +\infty$ and $\gamma_{n_k}/t_{n_k} \to 0$ (otherwise extracting a convergent subsequence in $[-\infty, +\infty]$ would yield a limit strictly below $\frac{1}{2}$), proving the necessity direction of Part (1). $\square$

---

## Verification

- Lean 4.33.0 file: `GaussianLocalization.lean` (compiled with `lake env lean --trust=0`, zero warnings, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- Independent 2D quadrature check across $t_n \in \{10^8, 10^{12}, 10^{16}\}$ and $s \in \{-2, 0, +2\}$ confirms the exact constant $R_s = 2^{-13/4}\Gamma(1/4) e^{-s/2}$ and transitional limit $(2 + R_s) / (4(1 + R_s))$.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#10](https://github.com/Math-for-AI-Safety/MAIS/issues/10) (`@kumino`, 2026-08-04): MAIS-O69: candidate complete solution — sharp Gaussian-localization window for the idealized estimator (candidate-solution).

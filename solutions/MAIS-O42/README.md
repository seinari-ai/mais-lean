# MAIS-O42: Pentagon Optimality for the One-Active-Feature ReLU Packing Energy

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md). Complete end-to-end resolution of **MAIS-O42** (`MAIS-A3`, Problem 5.2), fully machine-checked in Lean 4.33.0 from the literal integral definition of $L_1(W, b)$ with zero `sorry`, zero warnings, and standard axioms only:

- **Attainment:** $L_1$ attains its global infimum $L_1^\star = 0.015825627074494\ldots$ (`5 L_1^\star = 0.079128135372471\ldots`).
- **Global pentagon optimality (Conjecture 4.10 sense):** Every global minimizer $(W, b)$ has nonzero columns of equal norm $r^\star = 1.170459639097829\ldots$, constant negative bias $b^\star = -0.282297283086141\ldots$, and Gram matrix $\langle w_{\tau(i)}, w_{\tau(j)}\rangle = (r^\star)^2 \cos(2\pi(i - j)/5)$ for some permutation $\tau \in S_5$, with optimal threshold $\tau^\star = -b^\star / (r^\star)^2$ solving the $\mathbb{Q}$-irreducible degree-8 equation $11\tau^8 + 94\tau^7 + 90\tau^6 + 205\tau^5 + 70\tau^4 + 89\tau^3 - 44\tau^2 - 20\tau + 5 = 0$.
- **Single orbit & compactness:** $\operatorname{argmin} L_1$ is exactly one compact $\mathrm{O}(2) \times S_5$ orbit.
- **General-$m$ phase boundaries in $\mathbb{R}^2$:** Exact zero-loss classification at $m = 3$ (non-unique orbits) and $m = 4$ (unique unit regular square orbit with $b = 0$), and proof that regular $m$-gon optimality fails at $m = 8$ (explicit regular heptagon plus one zero column at $b_8 = 1/16$ strictly beats every regular octagon).

## Reproduce the checks

Run in a Lean 4.33.0 project with Mathlib v4.33.0:

```sh
lake env lean --trust=0 PentagonPacking.lean
```

Run the independent symbolic and numerical verification suite (`sympy`, `mpmath`, `numpy`, `scipy`):

```sh
python3 verify_o42.py
```

All eight top-level theorems printed at the bottom of `PentagonPacking.lean` depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero warnings.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#17](https://github.com/Math-for-AI-Safety/MAIS/issues/17) (`@26david26`, 2026-08-09): MAIS-O42: tentative candidate solution — pentagon optimality for the one-active-feature packing energy (candidate-solution).

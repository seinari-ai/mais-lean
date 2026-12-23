# MAIS-O75 — Entropic selection between two flat strata on the torus

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md) resolves all three parts of MAIS-O75 (`L(x, y) = sin^2 x sin^4 y` on `T^2`) at full strength:

- **Part (a):** Sharp exit time `E_{(0,pi/2)}[tau_H] = (cos^2 rho)/(2 eps) (1 + O(eps))` (`b = 1`, eliminating all logarithmic error factors via a boundary-layer superharmonic barrier) and full distributional convergence `eps tau_H -> tau_0` to the 1D entropic diffusion exit time.
- **Part (b):** Exact sharp spectral gap constant `lambda_1(-L_eps) = (16 sqrt(2) / Gamma(1/4)^3) eps^(5/4) (1 + O(eps^(1/8)))` (`a = 5/4`, upgrading two-sided order bounds to the exact leading prefactor), two-term Mellin–Barnes partition function expansion, and metastable spectral separation `c_2 eps <= lambda_2(-L_eps) <= (1/2 + o(1)) eps`.
- **Part (c):** Almost-sure convergence `X_t -> X_inf in W_0` for all `eps > 0` via a two-line global exit barrier in angle coordinates, and a single Uniform Gaussian Coupling Theorem covering arbitrary compact subsets `K subset T^2 \ W_0` (interior basins, macroscopic separatrix Gaussian crossover and `eps^(1/4)` crossing-distance law, parabolic corner window, and cell-center `(pi/2, pi/2)` horizontal selection).

Core algebraic identities, Lyapunov/barrier inequalities, log-concavity bounds, spectral constant assembly, and uniform coupling inequalities are machine-checked in Lean 4.33.0 + Mathlib ([MaisO75.lean](MaisO75.lean), 22 theorems, zero proof gaps, standard axioms only). Independent FEM, quadrature, and Milstein Monte Carlo checks are in [verify.py](verify.py).

## Reproduction

```sh
# Lean 4.33.0 + Mathlib verification (run from a Lean 4.33.0 Mathlib project root)
lake env lean /path/to/MaisO75.lean

# Numerical verification (requires numpy, scipy)
python3 verify.py
```

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#73](https://github.com/Math-for-AI-Safety/MAIS/issues/73) (`@xiaohuang-6`, 2026-12-13): MAIS-O75: Candidate complete solution — exact exit time (b = 1), sharp spectral gap (a = 5/4), and degenerate-noise hitting law (progress/recorded).

# MAIS-O77: Full-Strength $\lambda$-Stratification of the Matrix Factorization Fiber and All Non-Minimal Critical Points

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

This bundle provides a full-strength resolution of [MAIS-O77](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O77.md) (Problem 3.9 of [MAIS-A7](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A7/MAIS-A7.tex#L359)), together with a zero-`sorry`, zero-warning Lean 4.33.0 formalization (`--trust=0`) of 32 supporting results, with the analytic coordinate changes, volume integration and application to poles in the proof note and a standalone numerical verification script.

## Main Results

1. **Part (a) — Complete exact-fit fiber table & minimal-$\lambda$ stratification (Theorem A):**
   - For every $(A, B) \in F_\Phi = \{BA = \Phi\}$ with $\operatorname{rank} A = a$, $\operatorname{rank} B = b$ (feasible iff $r \le a \le \min(M, H)$, $r \le b \le \min(N, H)$, $a + b \le H + r$), both the local band-volume pair and the local zeta-pole pair equal
     $$\lambda(A, B) = \frac12 \min_{x \in I(a, b)} \psi(x) = \frac{s}{2} + \Lambda_0(p, q, h), \qquad m(A, B) = \#\arg\min_{x \in I(a, b)} \psi(x) = m_0(p, q, h),$$
     where $p = N - b$, $q = M - a$, $h = H + r - a - b$, $s = NM - pq$, $I(a, b) = [a, \min(H + r - b, M)] \cap \mathbb{Z}$, and $\psi(x) = Nx + (H + r - x)(M - x)$ is independent of $(a, b)$.
   - Derived from first principles by an elementary pivot blow-up induction (without invoking Aoyagi–Watanabe as a black box), yielding the unified $S_3$-permutation-invariant four-case closed form, the depth-2 codimension identity $\lambda(A, B) = \frac12 \operatorname{codim}_{(A, B)}(F_\Phi)$, global minimum attainment at $(r, r)$, and exact characterization of the minimal-$\lambda$ locus ($I(a, b) \cap X_{\min} \ne \emptyset$) and extremal stratum ($X_{\min} \subseteq I(a, b)$). In particular, $m$ is strictly non-constant on the minimal-$\lambda$ locus whenever $m^{\mathrm{AW}} = 2$.
2. **Part (b) — Universal saddle invariant for all non-minimal critical points (Theorem B):**
   - Without assuming distinct singular values of $\Phi$ or restricting to $C_k$, every non-minimal critical point $w^* = (A^*, B^*)$ satisfies $\operatorname{rank}(B^*A^*) \le r - 1$, $n_+(H_L(w^*)) \ge H$, and $n_-(H_L(w^*)) \ge H - r + 1$ (via $\ker(B^*A^*A^{*T})$).
   - Consequently $(\lambda(w^*), m(w^*)) = (1, 1)$ for all $H > r \ge 1$ and all $H = r \ge 2$, with direct complex meromorphic continuation of $Z_\varphi(z)$ across $z = -1$ to $\{\operatorname{Re}(z) > -2\}$ (no resolution of singularities required) when $H > r \ge 1$.
   - Complete $H = r = 1$ boundary classification: $(1, 2)$ iff $\min(M, N) = 1$, and $(1, 1)$ whenever $M, N \ge 2$ (including the origin $(0, 0)$).
   - For MAIS-O7 ("opposing staircases"), strict monotonicity $\lambda_0 < \lambda_1 < \dots < \lambda_r$ fails for all $r \ge 2$, and for $r = 1$ holds iff $MN \ge 3$.
3. **Unconditional zeta–volume pole bridge (Theorem C):**
   - Establishes exact two-sided real-axis bounds $C_1 \eta^{-m} \le Z(-\lambda + \eta) \le C_2 \eta^{-m}$ and unique pole-order identification from two-sided band-volume bounds, unconditionally discharging the zeta–volume bridge assumption linking band-volume exponents to MAIS-A7 Definition 2.1.

## Upstream Attribution

We acknowledge prior public progress on [Math-for-AI-Safety/MAIS](https://github.com/Math-for-AI-Safety/MAIS) (including issues `#3` and `#12`, and Niels Feld's `nfeld/mais-o77-lean`, which proves the band-volume forms of Parts (a) and (b) unconditionally). This bundle strictly extends the state of the art by: (i) proving the zero-target fiber pair from scratch via elementary pivot blow-up rather than assuming Aoyagi–Watanabe (2005); (ii) removing the simple-spectrum and $C_k$-only restrictions in Part (b) via the spectrum-free $\ker(B^*A^*A^{*T})$ construction; (iii) completing the $H = r$ boundary classification; (iv) unconditionally discharging the zeta–volume pole bridge to MAIS-A7 Definition 2.1; and (v) giving a meromorphic continuation using a Lean-verified scalar integral decomposition across $z = -1$ for $H > r \ge 1$.

## Files

| File | Description |
| :--- | :--- |
| [`PROOF_NOTE.md`](PROOF_NOTE.md) | Complete mathematical proof of Theorems A, B, and C, formalization map, and explicit separation of Lean-verified vs. manuscript steps |
| [`MAIS_O77.lean`](MAIS_O77.lean) | Lean 4.33.0 formalization of all 32 core theorems across 4 pillars (`--trust=0`, zero warnings, zero `sorry`, standard axioms only) |
| [`verify_o77.py`](verify_o77.py) | Standalone numerical verification script (2,197 zero-target triples, 1,127 fiber strata configs, 24 Hessian/quartic trials, normal-form check) |

## Verification

### Lean 4.33.0
Inside any Lean 4.33.0 + Mathlib workspace:
```bash
lake env lean --trust=0 MAIS_O77.lean
```
All 32 theorems compile with exit code 0, zero warnings, zero `sorry`, and depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Numerical Cross-Check
```bash
python3 verify_o77.py
```

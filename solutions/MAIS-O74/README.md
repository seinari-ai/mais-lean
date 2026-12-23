# MAIS-O74 — Eyring–Kramers Prefactor for a Singular Well and Morse Gate(s)

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[PROOF_NOTE.md](PROOF_NOTE.md) resolves MAIS-O74 (`MAIS-A7`, Conjecture 3.5) in full generality:
- **Theorem 1:** Unconditional real-analytic sublevel-volume and Gibbs-mass asymptotics from Hironaka resolution and the Igusa local zeta residue (removing the standing volume hypothesis), plus the exact two-term digamma logarithmic refinement.
- **Theorem 2:** Full resolution of MAIS-O74 with sharp $O(\varepsilon)$ Morse-saddle capacity remainder (via Schur-complement reduction, odd-parity cancellation, and conical-ray anchoring), quantitative transition-time remainder, and uniformity over compact subsets of $U_A$.
- **Theorem 3:** Generalization to arbitrary finite networks of competing Morse saddles (parallel, series, and general multigraphs) via Kirchhoff effective conductance $C_{\mathrm{eff}}(\mathcal{G}; 1, M)$.
- **Theorem 4:** Exact hypoexponential closed form for monomial wells $\gamma \prod_i |x_i|^{2k_i}$ and algebraic global real-analytic torus benchmarks $L_{\mathrm{mon}}$ (unique Morse saddle, $C = 2\sqrt{3\pi}/7$) and $L_0$ (4 parallel Morse saddles, $C_0 = \sqrt{\pi}/8$).

## Verification

1. **Lean 4.33.0 + Mathlib** checks 26 named theorems on algebra, integrals, network inequalities and benchmark identities. The 21 selected `#print axioms` queries report standard axioms from `[propext, Classical.choice, Quot.sound]`. The proof note gives the topology, diffusion estimates and asymptotic arguments.
   ```sh
   lake env lean --trust=0 MAIS_O74.lean
   ```
2. **Numerical verification** (1D quadrature, 3-saddle series–parallel network, 2-term digamma monomial check, 2D elliptic PDE capacity & global Gibbs mass on $L_{\mathrm{mon}}$ and $L_0$; runs in ~1.1 s):
   ```sh
   python3 verify_o74.py
   ```

# MAIS-O81 — Saddle windows on moving domains of integration

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Proof note](PROOF_NOTE.md): a fixed compact semialgebraic domain forces a centered cost of at least $(15/4-o_p(1))\log n$ at an optimum with learning coefficient $2$, ruling out every schedule. Equation (3) gives the radius-dependent correction. The note also proves a uniform expansion for domains containing an open ball about zero, with the reversed staircase, and evaluates the Morse rim term.

`SaddleFreeEnergyO81.lean` verifies the arithmetic, scalar limits, cusp inequalities and rim bounds. The geometric and stochastic arguments appear in the proof note. Run `lake env lean --trust=0 SaddleFreeEnergyO81.lean` in a Lean 4.33.0 project with Mathlib 4.33.0.

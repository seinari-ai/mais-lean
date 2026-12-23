# MAIS-O62 · Exact width for quadratic modular addition

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

[Question](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) · [Proof and certificate references](PROOF_NOTE.md)

For every odd modulus $p\ge3$, formulas (1) and (7) give the minimum width by finite integer arithmetic. Formula (1) takes $\exp(O(p^2))$ bit operations. It uses two trace forms per width to distinguish exact fits from limits of fits. Formula (7) trades size for a proof using a finite rational grid. Neither formula requires a search over real weights.

Section 5 gives a direct lower bound of $2p-1-\lfloor(p-1+2[3\mid p])/4\rfloor$ and an upper bound of $2p-1-[3\mid p]-[5\mid p]-[7\mid p]$. They agree for $3,5,7$. At $9$ the interval is $[15,16]$, settled as $H_{\min}(9)=16$ in Lean in [#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102). At $15$ the upper bound is $27$, below $2p-2$. The §5 lower bound matches Theorem A posted earlier on [#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94#issuecomment-7956759021) and formalized in Lean as [`O62Width.width_lower`](https://github.com/ae-hackathons/mais-o62-width/blob/a268271/lean/O62Width/Main.lean#L18-L20) in [`ae-hackathons/mais-o62-width`](https://github.com/ae-hackathons/mais-o62-width).

`Width.lean` contains 65 named lemmas and theorems. Run in a Lean 4.33.0 project with Mathlib 4.33.0:

```sh
lake env lean --trust=0 Width.lean
```

`Width.Hmin_eq` proves (7). `Width.exact_width` states that a fit exists at any proposed width if and only if it reaches the integer given by that formula. The file prints the axioms for both theorems. The determinant variant, complexity estimate and stronger structural bounds are proved in the note.

## Related prior MAIS threads

Per `MAINTAINING.md`, reviewers should read earlier overlapping threads alongside this bundle (priority follows posting date):

- [Math-for-AI-Safety/MAIS#2](https://github.com/Math-for-AI-Safety/MAIS/issues/2): Iris Shi and Opus ($H_{\min}(3)=4$ and first general lower bound) and Mitchell Owen (`@magfrump`) with Claude Opus 5.5 ([follow-up comment](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666), proving $H_{\min}(5)=8$ and $H_{\min}(7)=12$ in Lean).
- [Math-for-AI-Safety/MAIS#94](https://github.com/Math-for-AI-Safety/MAIS/issues/94#issuecomment-7956759021) (`@vellaae` — Lorenzo Vella, with GPT-6.3 Astra and Claude Opus 5.5, 2026-12-22): proves the §5 lower bound $2p-1-\lfloor(n+e_3)/2\rfloor = 1+4m-\lfloor(m+f)/2\rfloor$ (with $m=n=(p-1)/2$, $f=e_3=[3\mid p]$; Theorem A in [`ae-hackathons/mais-o62-width`](https://github.com/ae-hackathons/mais-o62-width), [paper §3](https://github.com/ae-hackathons/mais-o62-width/blob/faaa019/PAPER.md#3-proof-of-theorem-a-in-outline)) and formalizes it in Lean 4 with standard axioms only as [`O62Width.width_lower`](https://github.com/ae-hackathons/mais-o62-width/blob/a268271/lean/O62Width/Main.lean#L18-L20) (stated on `IsExactFitP` from `mais-lean@a06426c`), alongside a Lean check of the $2p-1-e_3-e_5-e_7$ upper bound (`O62Width.width_upper`). Priority for the $7p/4$-scale lower bound and its Lean proof belongs to `#94` / `ae-hackathons/mais-o62-width`.
- [Math-for-AI-Safety/MAIS#102](https://github.com/Math-for-AI-Safety/MAIS/issues/102) (`@saiarung27` — Sai Arun Gunuganti, with GPT-6.3 Astra and Claude Opus 5.6, 2026-12-22): proves $H_{\min}(9)=16$ (ruling out width $15$, where (8) leaves $15\le H_{\min}(9)\le 16$) in Lean 4 with standard axioms only as `MaisO62.min_width_explicit` in [`saiarung27/modular-addition-width-9`](https://github.com/saiarung27/modular-addition-width-9/blob/f4f74d96b32ea29aecd8694ee325533a0cdc74da/formal/MaisO62/Final.lean).

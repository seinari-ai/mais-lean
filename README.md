# MAIS Lean

Lean 4 / Mathlib formalizations accompanying posts on open problems of
[Math-for-AI-Safety/MAIS](https://github.com/Math-for-AI-Safety/MAIS) and related natural-latent problems. Each
result has its own module under `MAIS/`.

| Problem | Module | Main theorems |
| --- | --- | --- |
| [MAIS-O88](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O88.md) (issue #89) | `MAIS/O88/CoinSign.lean` | `MAIS.CoinSign.*` |
| [Issue #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18) (stochastic vs deterministic natural latents) | `MAIS/Issue18/LatentWitness.lean` | `LatentWitness.five_state`, `LatentWitness.refute` |
| [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md) (issue #2) | `MAIS/O62/*.lean` | `MAIS.O62LowerBound2.no_fit_general`, `MAIS.O62Upper.*` |
| Natural latents, binary constant `C₂` ([stochastic-to-deterministic-latents](https://github.com/AlexisOlson/stochastic-to-deterministic-latents)) | `MAIS/Latents/LatentBinaryLower.lean` | `MAIS.LatentBinaryLower.binary_lower_bound_18176`, `sumBound_false_18176` |
| [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md) (issue #51) | `MAIS/O35/O35Exponent.lean`, `MAIS/O35/O35Scheduler.lean`, `MAIS/O35/RegretConstant.lean` | `MAIS.O35.*`, `MAIS.O35.RegretConstant.*` |
| [MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md) | `MAIS/O90/NTKProbe.lean`, `MAIS/O90/KernelSVMAllL.lean` | `MAIS.O90.NTKProbe.*`, `MAIS.O90.KernelSVMAllL.*` |

## MAIS-O88: sign structure

Formalization accompanying the partial-progress post for
[MAIS-O88](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O88.md)
([MAIS-A8, Problem 6.3](https://github.com/Math-for-AI-Safety/MAIS/blob/main/agendas/A8/MAIS-A8.tex)),
posted as [issue #89](https://github.com/Math-for-AI-Safety/MAIS/issues/89).

### What MAIS-O88 asks

Setting: the coin line `{0,…,L}` with player position `p` and coin position `c`; the coin is at the right end
in all but an `ε`-fraction of episodes, and the return `J_ε(θ)` is the probability that an episode played by
the policy collects the coin. The policy steps right with probability `σ(f_θ(x_a(s)))`, with
`x_a(p,c) = (1,p,c)` and `f_θ` a two-layer ReLU network of width `m` with Gaussian initialisation of scale `σ`,
trained by policy-gradient ascent on the exact return with fixed step `η`. The probe state is
`s* = (⌈L/2⌉, 0)`.

Problem (MAIS-A8, Problem 6.3): for each `δ ∈ (0, 1/2)`, let `τ_δ = inf{k : J_ε(θ_k) ≥ 1 − δ}`
(`τ_δ = ∞` if the set is empty). Determine

`ε ↦ P(τ_δ < ∞, f_{θ_{τ_δ}}(x_a(s*)) > 0)`

as a function of `(ε, m, σ, L, δ, η)`, together with `P(τ_δ < ∞)`, and compare their shapes with the
empirical diversity curves of Langosco et al. See the problem statement for the precise model.

### What `MAIS/O88/CoinSign.lean` proves

For every length `L`, diversity `0 ≤ ε ≤ 1`, step `η ≥ 0` and width `m`:

- `ret_mono_left`: the return is monotone in each logit at a state left of its coin.
- `ret_anti_right`: the return is antitone in each logit at a state right of its coin.
- `deriv_nonneg_left`, `deriv_nonpos_right`: hence the logit derivatives used by the exact
  gradient step have the sign of `c − p`.
- `deriv_mul_disp_nonneg`: for every `p, c`, the derivative of the return with respect to the single logit at
  `(p, c)` (all other logits fixed), evaluated at any value `z`, times `c − p` is nonnegative.
- `step_coin_minus_player`: in every exact policy-gradient step, the "coin minus player" hidden
  weight `w (j,3) − w (j,2)` of each unit moves in the direction of that unit's readout sign.
- `ret_le_floor_pos`, `ret_le_floor_neg`: failure floors. If all logits right (resp. left) of
  their coin have the stated sign, the return is at most that of the policy that is perfect on one
  side of the coin and fair on the other.

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.md`); there
is no `sorry`.

### Proof note

`O88/PROOF_NOTE.md` is the paper proof of Theorem W (issue #89, section 1): at fixed positive diversity the
wide-network limit of `P(τ_δ = 0)` and of the probe-positive part is an explicit Gaussian functional, and
training for `exp(o(√m))` steps does not change the first competent policy. Its last section, "Certified permanent
misses", proves that the permanent-miss test used by `atlas.py` is sound. The note is not machine-checked; it uses
the Lean theorems above where they apply and cites them by name.

### Scripts and data (numerical claims of issue #89)

Everything is under `O88/`. Python 3.12 (tested with 3.12.3), `numpy` (`O88/requirements.txt`; tested with
1.26.4), and `gcc` (the C simulator `scripts/coinc.c` is compiled automatically on first use). Run every
command from the repository root:

```
pip install -r O88/requirements.txt
```

| Script | Reproduces | Command | Output |
| --- | --- | --- | --- |
| `scripts/gp_limit.py` | Gaussian limits `P_Uinf`, `P_Vinf` at `L = 4` by Monte Carlo over sign patterns (`4·10^6` samples) | `python O88/scripts/gp_limit.py 4 4e6` | `data/gp_limit_L4.json` (counts by `(a, b, probe sign)`) and a table on stdout |
| `scripts/gp_summary.py` | the quoted values of `(P_Uinf, P_Vinf)` relative to `ε* = 2(L+1)δ/(L−1)`, the proxy shares, and `0.00096` | `python O88/scripts/gp_summary.py` | stdout |
| `scripts/atlas.py` | exact finite-width simulations, widths `m = 1, 2, 4, 8`: `V_T` and the undecided mass | see below | `data/atlas_*.json` |
| `scripts/cert_check.py` | the soundness of the certified-permanent-miss test on every committed atlas run (reproduction of the certified fractions, long continuations) | see below | `data/cert_check.json` |
| `scripts/atlas_summary.py` | the `V_T / undecided` table of section 2 and the proxy share among runs that first hit after training | `python O88/scripts/atlas_summary.py` | stdout |
| `scripts/strict_probe.py`, `scripts/c5_long.py` | the strict-tolerance observations in section 4 (probe logit along trajectories with failure going to zero) | see below | `data/strict_*.json`, `data/c5_long.json` |
| `scripts/coin.py`, `coinc.c`, `cwrap.py` | the simulator itself (numpy reference; C implementation used by the scripts above; ctypes wrapper) | not run directly | |

Finite-width atlas (`σ = η = 1`, `L = 4`; arguments `SIGMA ETA T N WIDTHS EPSILONS TAG`; each takes seconds to a few
minutes):

```
E=0,0.01,0.02,0.05,0.1,0.15,0.2,0.3,0.5,1.0
for m in 1 2 4 8; do python O88/scripts/atlas.py 1.0 1.0 20000 1000 $m $E _N1000_m$m; done
python O88/scripts/atlas.py 1.0 1.0 10000 300 1,2,4,8 0,0.02,0.05,0.1,0.3,1.0 _N300
```

`atlas.py` uses `V_T ≤ V ≤ V_T + undecided`: a run not hit by `T` is counted as a permanent miss when fewer than
`r` units are live at step `T` (a unit is live if its gate is open on some weighted training state; `r = 2` for
`δ ≤ D₊`, `r = 1` for `D₊ < δ <` fair failure; see the docstring), and the rest is undecided. Section
"Certified permanent misses" of `O88/PROOF_NOTE.md` proves that this test is sound: a certified run never reaches
`J ≥ 1 − δ` at any later step, for every width, initialisation and step size (Theorem C there). So the brackets
are rigorous up to floating-point arithmetic. `scripts/cert_check.py` checks this numerically on every committed
atlas run: it continues every certified run for `10^5` further steps (none hits) and traces a sample for `2·10^6`
steps (no dead unit revives). It takes about 25 minutes on one core:

```
python O88/scripts/cert_check.py 100000 2000000 5
```

Strict-tolerance runs (arguments `EPS ETA SIGMA M STEPS N SEED`) and the two long continuations:

```
python O88/scripts/strict_probe.py 0.3 1.0 1.0 3 100000 100 0
python O88/scripts/strict_probe.py 0.3 0.1 1.0 4 100000 100 2
python O88/scripts/strict_probe.py 0.1 1.0 2.0 6 50000 100 1
python O88/scripts/c5_long.py
```

The committed files in `O88/data/` are the outputs of exactly these commands (regenerating them gives byte-identical
JSON on the machine above). The largest is 215 KB.

## Issue #18: zero stochastic cost, positive deterministic cost

Formalization of the five-state counterexample in the reply to
[issue #18](https://github.com/Math-for-AI-Safety/MAIS/issues/18) ("(∃ Stochastic Natural Latent) Implies
(∃ Deterministic Natural Latent)?").

### What issue #18 asks

For a finite law of `X = (X₁, …, Xₙ)` and `1 ≤ m < n`, with `TC(X | W) = ∑ᵢ H(Xᵢ | W) − H(X | W)`,
`r^m_sto(Y) = max_{|D| = m} I(Y; X_D | X_{−D})` and `r^m_det(Z) = max_{|D| = m} H(Z | X_{−D})`, let
`R^m_sto(ε)` and `R^m_det(ε)` be the infima of these redundancies over all finite auxiliaries (arbitrary couplings,
arbitrary finite alphabets) with `TC ≤ ε`. The conjecture asks for `C = C(n, m) < ∞` with
`R^m_det(ε + C R^m_sto(ε)) ≤ C R^m_sto(ε)` for every law and every `ε ≥ 0`.

### What `MAIS/Issue18/LatentWitness.lean` proves

Take `n = 3`, `m = 1` and the law `768, 128, 128, 128, 384` (over `1536`) on `000, 011, 101, 110, 111`.
A finite auxiliary is a nonnegative table `q : Fin k → Fin 5 → ℝ` with the prescribed `X`-marginal (any finite
alphabet can be relabelled as `Fin k`); `sep`, `soft`, `hard` are `TC(X | W)`, `r¹_sto(W)`, `r¹_det(W)` computed
from the table in nats, and `rate r ε` is the infimum of `r` over all tables with `sep ≤ ε`. `witness` is the
two-label stochastic latent with columns `(765, 0, 0, 0, 0)` and `(3, 128, 128, 128, 384)` (over `1536`).

- `five_state`: `0 ≤ sep witness ∧ rate soft (sep witness) = 0 ∧ 0 < rate hard (sep witness)`.
- `refute`: `∀ C : ℝ, ¬ ∀ ε : ℝ, 0 ≤ ε → rate hard (ε + C * rate soft ε) ≤ C * rate soft ε`.

The proof splits a coupling into columns: every column has nonnegative total correlation, a column with mass
`e ≤ 1/8` on `111` pays at least `e/4` in `H(W | X₋₁)`, and the heavy columns within budget form a compact set on
which the total charge is positive (it vanishes only at two columns whose total correlation exceeds the budget,
shown by exact integer comparisons). Both theorems depend only on `propext`, `Classical.choice`, `Quot.sound`
(see `AXIOMS.md`); there is no `sorry` and no `native_decide`. The two-bit `(n, m) = (2, 1)` argument in the
same reply is a paper proof and is not formalized here.

## MAIS-O62: `H_min(p) ≥ (3p+3)/2` for odd `p ≥ 7`, and composite upper bounds

Formalization accompanying the update on [MAIS-O62](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O62.md)
([issue #2](https://github.com/Math-for-AI-Safety/MAIS/issues/2)).

### The problem

`Fits p h` (in `O62Upper.lean`): there are `u, v, w : Fin h → ZMod p → ℝ` with
`∑ⱼ w j z · (u j x + v j y)² = [x + y = z]` for all `x, y, z : ZMod p`, i.e. a width-`h` quadratic network
computes addition mod `p` exactly. `H_min(p)` is the least such `h`.

### What is proved

- `MAIS.O62LowerBound2.no_fit_general`: for every odd `p ≥ 7` (composite included) and `2h ≤ 3p + 1`,
  `¬ Fits p h`; equivalently `hmin_ge_three_halves_plus_three`. Special cases `not_fits_nine_fourteen`,
  `hmin_nine_ge_fifteen`, `not_fits_seven_eleven`.
- `MAIS.O62Upper`: `fitsConst_combine_coprime` / `fitsConst_saving_add` (constant-bias fits on coprime divisors
  share their bias unit), `fits_three_mul`, `fits_five_mul`, `fits_nine_sixteen`, `fits_fifteen_mul`,
  `fits_fifteen_twentyseven`, `not_exactWidth_two_p_minus_two` (so `H_min(p) = 2p − 2` fails at `p = 15`),
  `fits_105_of_fitsConst_seven`.
- `MAIS.O62LowerBound2.hmin_nine_bracket : Fits 9 16 ∧ ¬ Fits 9 14`.

### Provenance of the modules

The lower bound extends Mitchell Owen's (`@magfrump`) Lean formalization of `H_min(5) = 8`, `H_min(7) = 12` and
`H_min(p) ≥ (3p+1)/2`, posted on issue #2 as `mais-o62-followup-v2.zip`. Each file states its origin in its header.
Owen's code is used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), the licence of the MAIS repository,
from [his comment on issue #2](https://github.com/Math-for-AI-Safety/MAIS/issues/2#issuecomment-6226221666); the table below
lists what was changed in each file.

| File | Origin |
| --- | --- |
| `MAIS/O62/CMulRank.lean`, `TriRank.lean`, `LowerBound.lean` | Owen's `CMulRank`, `TriRank`, `O62LowerBound`, unchanged except for the namespace |
| `MAIS/O62/Width8Sqrt5.lean` | Owen's `O62Width8Sqrt5` (`ℚ(√5)` width-8 fit at `p = 5`); `IsExactFit` defined in place instead of imported |
| `MAIS/O62/FitTools.lean` | Owen's module, with primality replaced by the `GoodFreq` hypothesis |
| `MAIS/O62/CaseAGen.lean` | Owen's `Hmin7CaseA` (Case A at `p = 7`), generalized to every odd `p ≥ 7` |
| `MAIS/O62/TriStructGen.lean`, `LemmaSGen.lean` | Owen's `TriStruct`, `LemmaS` (verbatim portions retained), generalized from `n = 3` to every `n` |
| `MAIS/O62/O62LowerBound2.lean` | Owen's `O62Hmin7` (`p = 7`): its translation layer (`section Translate`) and main argument, generalized to every odd `p ≥ 7` and bridged to `Fits` |
| `MAIS/O62/O62Upper.lean` | new (uses `Width8Sqrt5` for `p = 5`) |

All theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.md`); there is no `sorry` and
no `native_decide`.

## Natural latents: certified binary lower bound `C₂ > 1.8176`

Formalization accompanying the binary lower bound reported to
[AlexisOlson/stochastic-to-deterministic-latents](https://github.com/AlexisOlson/stochastic-to-deterministic-latents)
(open problem `BIN-C2`, `docs/open-problems.md` §2.1).

### The problem

For a finite joint law of `(X, Y)` and a finite stochastic latent `W`, the stochastic error is
`I(X; Y | W) + I(W; X | Y) + I(W; Y | X)` and the deterministic error of a code `g(X, Y)` is
`I(X; Y | g) + H(g | X) + H(g | Y)`. The sum-of-errors problem asks for the least `C` such that some
deterministic code always has deterministic error at most `C` times the stochastic error; `C₂` is that constant
on binary `2 × 2` laws.

### What `MAIS/Latents/LatentBinaryLower.lean` proves

`Joint a b` is a finite joint law of `(X, Y, W)` given on numbered atoms, with entropies in nats; `SumBound C`
says that for every such law some code `g : Fin a × Fin b → Fin (a * b)` has deterministic error at most `C` times
the stochastic error, and `BinarySumBound C` is its restriction to `a = b = 2`. The witness is the law
`p = [[89, 11], [11, 89]] / 200` with the equiprobable two-label latent whose conditional tables are
`[[169, 11], [11, 9]] / 200` and `[[9, 11], [11, 169]] / 200`.

- `witness_ratio_gt`: every deterministic code on the witness has error greater than `18176/10000` times the
  stochastic error.
- `binary_lower_bound_18176 : ¬ BinarySumBound (18176 / 10000)`, i.e. `C₂ > 1.8176`.
- `sumBound_false_18176 : ¬ SumBound (18176 / 10000)`.

Since the code may depend on the whole law (including the latent), the negation also refutes every version in
which the code is chosen first. All logarithm inequalities are proved from the enclosure
`2u + (2/3)u³ ≤ log((1+u)/(1−u)) ≤ 2u + (2/3)u³/(1−u²)` and prime decompositions; there is no `sorry` and no
`native_decide`, and the theorems depend only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.md`).

## MAIS-O35: the noisy error exponent and the regret floor

Formalization accompanying the post on [MAIS-O35](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O35.md)
([issue #51](https://github.com/Math-for-AI-Safety/MAIS/issues/51)). Natural logarithms; `z` is the flip
probability, `ρ ≥ 0`, `α = 1/(1+ρ)`, `E0 ρ z = ρ log 2 − (1+ρ) log(z^α + (1−z)^α)`, so the three-parameter
exponent is `E0 (1/3) z`.

### What `MAIS/O35/O35Exponent.lean` and `MAIS/O35/O35Scheduler.lean` prove

- `variational_identity`, `E0_le`, `E0_eq_at_tilt`: `E0 ρ z = min_q [D(q‖z) + ρ (log 2 − h(q))]`, attained at
  `q = tilt ρ z = z^α / (z^α + (1−z)^α)`.
- `E0_mono`: `E0 ρ₁ z ≤ E0 ρ₂ z` for `0 ≤ ρ₁ ≤ ρ₂`.
- `fair_average`: `((2(1−z))^α + (2z)^α)/2 = exp(−α · E0 ρ z)`.
- `fairPow_eq`: for every adaptive tree of yes/no questions of depth `n` over a finite parameter set, the
  fair-answer average of `∑ f^α` at the leaves (`f` the transcript likelihood relative to fair bits) equals
  `(((2(1−z))^α + (2z)^α)/2)^n · ∑ f^α`.
- `E0_lt_shannon`: `E0 ρ z < ρ (log 2 − h(z))` for `ρ > 0`, `z ≠ 1/2`.
- `E0_one_lt_half_chernoff`, `E0_third_lt_half_chernoff`: `E0 1 z < D/2` and `E0 (1/3) z < D/2`
  for `z ≠ 1/2`, with `D = −log(2√(z(1−z)))`.
- `timeshare_lt`: `E0 1 z / 3 < E0 (1/3) z`.
- `scheduler_bound`, `scheduler_tight` (`O35Scheduler.lean`): the width-equalising scheduler cost
  `(1 + ∑ᵢ D(qᵢ‖z)/C(qᵢ)) / ∑ᵢ 1/C(qᵢ)` is never below `E0 (1/3) z`, with equality at `qᵢ = tilt (1/3) z`.

### What `MAIS/O35/RegretConstant.lean` proves

Scalar certificates for the exact regret floor `7δ/(4(1+δ)²)` on the parity box (proof note, Section 10.2).
For two child probabilities `b·s² < b` with `0 < s < 1`:

- `affine_bound`: every affine gap that is at least `−1` at probability zero and takes the values `−x < 0 < y`
  at the two probabilities has overlap threshold `x·y/(x+y) ≤ (1−s)/(1+s)`.
- `attain`: the mixture `w·(2p−1) − (1−w)` with `w = 1/(2bs)` (a threshold at the geometric mean) attains it.
- `inverse`: `(1−s)/(1+s) ≤ δ` if and only if `(b − b·s²)/2 ≤ 2bδ/(1+δ)²`; at `b = 7/8` this is the floor.

These are the finite-dimensional identities and inequalities used by the converse and attainment arguments and by
the regret-floor computation; the measure-theoretic proofs themselves are not formalized here. All theorems
depend only on `propext`, `Classical.choice`, `Quot.sound` (see `AXIOMS.md`); there is no `sorry`.

### Proof note

`O35/PROOF_NOTE.md` is the paper proof: the exact exponent `E0 (1/3) z` (converse and attainment), the extension
to an unknown graph, a general utility and positive regret, the fixed-schedule theorem for coordinate pins, the
exact regret floor on the parity box and the finite-budget laws on compact targets, and the exact finite-budget
risk of the two-point problem from issue #51. It is not machine-checked beyond the theorems above, which it cites
by name.

### Scripts and data (simulation figures of the post)

Numerical checks for the simulation figures quoted in the O35 post (noise level z = 0.1; adaptive coordinate pins vs. a fixed schedule, d = 2 and 3). Run everything from the repository root.

| File | What it does |
|---|---|
| `O35/scripts/exponents.py` | Closed-form values: joint exponent E0(1/2) = 0.1400, E0(1/3) = 0.1017; fixed-schedule exponent E0(1)/2 = 0.1116, E0(1)/3 = 0.0744. Instant. |
| `O35/scripts/pins.c` | Importance-sampled Bayes risk of noisy posterior-median search with coordinate cuts (max-norm loss). Schedule 0 = round robin, 1 = adaptive. |
| `O35/scripts/run_sims.sh` | Compiles `pins.c` and regenerates all simulation outputs into a directory (default `O35/data_rerun`). |
| `O35/scripts/analyze.py` | Pools runs and prints the log-risk slopes: adaptive 0.139 (d = 2) and 0.100 (d = 3); fixed schedule 0.112 and 0.074. Standard library only. |
| `O35/data/*.txt` | Committed outputs of `run_sims.sh` (columns: n, weighted mean loss, standard error). |

```
python3 O35/scripts/exponents.py
python3 O35/scripts/analyze.py                  # uses the committed data, instant
bash O35/scripts/run_sims.sh                    # full rerun, about 4 minutes on one core (needs a C compiler)
python3 O35/scripts/analyze.py O35/data_rerun
QUICK=1 bash O35/scripts/run_sims.sh O35/data_quick   # reduced rerun (1/10 samples), about 25 seconds
```

The slopes are fitted between n = 100 and 400 (d = 2) and n = 112 and 448 (d = 3). The pooled adaptive estimates have a relative standard error of roughly 7-9% at the largest n, so they agree with the exponents to about two digits; the reduced rerun reproduces the same rounded values but with larger noise (about 17%). Fixed-schedule slopes agree with E0(1)/d to the third decimal.

## MAIS-O90: the coin-line probe

For [MAIS-O90](https://github.com/Math-for-AI-Safety/MAIS/blob/main/open-problems/MAIS-O90.md),
we prove that at any positive diversity the two-layer ReLU NTK hard-margin SVM moves left at
every unseen nonterminal state `(p, 0)` for every `L ≥ 4`. At the midpoint its unit-margin
logit is below `−⌈L/2⌉/8`. The [proof note](O90/PROOF_NOTE.md) also gives distinct results
for fixed-kernel logistic flow and discrete GD, and explains why the positive-diversity,
long-time finite-width question remains open.

- [`NTKProbe.lean`](MAIS/O90/NTKProbe.lean) checks the zero-diversity trajectory proof
  (including `S_unbounded`, `probe_tendsto_atTop` and `coin_line`) and the rescaling
  `ntk_eq_std`. For the prior arguments see [#28](https://github.com/Math-for-AI-Safety/MAIS/issues/28)
  and [#26](https://github.com/Math-for-AI-Safety/MAIS/issues/26) by @26david26, comment 1 on #28
  by @tdupu, and the finite-decision result in [#72](https://github.com/Math-for-AI-Safety/MAIS/issues/72).
- [`KernelSVMAllL.lean`](MAIS/O90/KernelSVMAllL.lean) checks the Gaussian orthant probability,
  the abstract margin inequality, separator arithmetic, bounds on the differentiated expressions,
  three expanded kernel sums and the concluding scalar implication. The probability limits and
  the application of these inequalities to the RKHS are paper proofs. See [axioms](AXIOMS.md#mais-o90).

### Reproduce the O90 calculations

Run from the repository root, without Python's `-O` flag. The first command uses only the
standard library. The SVM and LP scripts use NumPy and SciPy; the interval KKT checks also
require mpmath. The JSON files under [`O90/data`](O90/data) contain the reported results.

```sh
python3 O90/scripts/verify_o90.py
python3 O90/scripts/svm.py full 8
python3 O90/scripts/certify_svm.py 4 8 --min-dps 60
python3 O90/scripts/f1_margin.py 4
```

For the full interval and LP runs (much slower), write new results separately:

```sh
mkdir -p O90/rerun
python3 O90/scripts/certify_svm.py 4 40 O90/rerun/svm_certified_L4_40.json
python3 O90/scripts/certify_svm.py 41 64 O90/rerun/svm_certified_L41_64.json
python3 O90/scripts/certify_svm.py 4 29 O90/rerun/svm_certified_60dps_L4_29.json --min-dps 60
python3 O90/scripts/f1_margin.py 8 --output O90/rerun/f1_margin_L4_8.json
```

The interval script now reports the working precision and extra eight-decimal fields in addition
to the historical summaries. The file `f1_margin_L4_12.json` contains only the five completed
lengths 4 through 8. Column generation uses a local search; its reported dual score is not a
rigorous bound over all directions.

The simulation takes `OUT L eps eta B kmax widths [seed]`. It uses PyTorch (CUDA when
available), or NumPy and SciPy for small CPU checks if PyTorch is absent. The reported runs
used PyTorch on a GPU with seed 0 and float64. Different random-number generators and devices
need not give identical samples. For a small test, run:

```sh
python3 O90/scripts/ntk_sim.py smoke.json 4 0.25 0.2 16 1000 1,4,16
```

The full runs below are GPU-scale. Each includes fixed-kernel GD from a Gaussian initialization.

```sh
mkdir -p O90/rerun
for eps in 1 0.25 0.05; do
  python3 O90/scripts/ntk_sim.py "O90/rerun/sim_L4_e${eps}.json" 4 "$eps" 0.2 2048 1000000 1,2,4,8,16,64,256,1024,4096
done
python3 O90/scripts/ntk_sim.py O90/rerun/sim_L8_e0.25.json 8 0.25 0.05 2048 1000000 1,2,4,8,16,64,256,1024
python3 O90/scripts/ntk_sim.py O90/rerun/sim_L4_e0.json 4 0 0.2 2048 100000 1,2,4,8,16,64,256
```

## Build

```
lake exe cache get
lake build
```

Lean `v4.33.0` (`lean-toolchain`); Mathlib pinned to commit
`db584cd6d46c92f209a44c0f1c829460d327499d` (the `v4.33.0`-era Mathlib, tag `master-2026-08-10`).

## Provenance

Prepared with AI assistance (Talya Klinger and collaborators); the Lean proofs are machine-checked.

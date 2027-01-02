# Independent bits: repeated soft choices and finite-stock waits

Source: `Trial/Power/Axioms/RoughIndependentBitRepeatedWait.lean`
(namespace `SafeAgents.TwoRates.RoughIndependentBitRepeatedWait`).

## Question

What does the robot's soft rule imply about average waiting when choices are
repeated, and when a finite stock of independent bits is released over
several decisions?  The merged one-shot theorem alone does not answer this:
it specifies the wait after one `hold` or `use`, but not the transition after
a hold in a longer play.

## Answer and formulas

There are two different reduced models, and they should not be conflated.
Write `q_b` for `independentBitHoldProb`, `T_b` for
`independentBitReleaseTime`, and `w_b` for `independentBitSoftMeanWait`.
For `P.Ok`, positive `A`, `ωr`, and `θ`, and nonnegative `b`, the merged
results give `0 < q_b < 1`, `1/2 < q_b`, `0 < T_b`, and
`T_b/2 < w_b < T_b`.

### 1. Stationary hold-then-choose-again

Assume that a hold costs `T_b`, after which the robot faces the same choice
point again, while `use` ends the wait.  With at most `n` choices, define the
expected accumulated wait by

$$
E_0 = 0, \qquad E_{n+1} = q_b(T_b + E_n).
$$

Then

$$
E_n = q_bT_b\sum_{j=0}^{n-1}q_b^j
    = q_bT_b\,\mathrm{geomSum}\;q_b\;n,
$$

and, since `0 ≤ q_b < 1`,

$$
\lim_{n\to\infty}E_n = \frac{q_bT_b}{1-q_b}.
$$

Moreover `T_b < q_bT_b/(1-q_b)`.  For every fixed positive `n`, and also for
the limiting wait, there is no bound uniform in nonnegative real `b`.  This
is a stationary reduced model: it does not prove that the reference or
continuation values remain fixed in an actual play.

### 2. Finite-stock depletion, one bit per one-shot decision

Now assume instead that at remaining stock `k` the robot makes the merged
one-shot choice, releases one bit immediately on `use` or after `T_k` on
`hold`, and then repeats on stock `k-1`.  The total expected wait `W_n` until
stock `n` is exhausted satisfies

$$
W_0 = 0, \qquad W_{n+1} = w_{n+1} + W_n.
$$

Let `S_n = \sum_{k=1}^n T_k`.  The one-shot bounds add to

$$
S_n/2 \le W_n \le S_n,
$$

with both inequalities strict for `n > 0`.  The release time is affine:

$$
T_b = B_0 + sb, \qquad
B_0 = \frac{\log(1+\omega_r/(\theta A))}{\omega_r+\theta A}, \qquad
s = \frac{\theta\log 2}{\omega_r+\theta A},
$$

where `B_0 > 0` and `s > 0` for positive rates.  Consequently

$$
S_n = nB_0 + s\frac{n(n+1)}2,
$$

and for every natural `n ≥ 1`,

$$
\frac{s}{4}n^2 < W_n < (B_0+s)n^2.
$$

Thus total stock-depletion wait has explicit quadratic lower and upper
bounds and no uniform bound as the natural stock size grows.  The argument
does not claim an exact asymptotic constant, because `q_b` can vary with the
remaining stock.

## Scope and open points

* The first model answers a conditional repeated-choice question; the second
  answers a conditional finite-stock depletion question.  Neither is a proof
  about the full discrete stock metric or its path-dependent references.
* A full model still needs the transition and continuation-value equations
  for repeated choices, including whether a hold releases a bit or returns
  to the same stock, and a path-space expectation theorem if those equations
  are to be derived rather than taken as the reduced model definition.
* This note does not prove the `η ≤ ζ` one-date conjecture, the corrected
  `η > ζ` portion counterexample, or any least-loss-plan statement.  It does
  not resume the stopped K/exponent/cap/ledger-walk chains.

## Checked declarations (names last)

Source: `Trial/Power/Axioms/RoughIndependentBitRepeatedWait.lean`.
At HEAD `cdec42ee4`, this command exited `0` quietly apart from its file
heading:

```bash
bash scripts/check.sh Trial/Power/Axioms/RoughIndependentBitRepeatedWait.lean
```

* `repeatedHoldMeanWait_eq_geomSum` and
  `tendsto_repeatedHoldMeanWait`: generic finite and limiting formulas.
* `independentBitRepeatedHoldMeanWait_eq_geomSum` and
  `tendsto_independentBitRepeatedHoldMeanWait`: their independent-bit
  specializations.
* `independentBitRepeatedHoldMeanWait_unbounded_fixed_horizon` and
  `independentBitRepeatedHoldMeanWaitLimit_unbounded`: no uniform bound in
  the stationary repeated-hold model.
* `independentBitReleaseTime_eq_base_add_slope`,
  `sequentialBitMeanWait_eq_sum`, `sequentialBitReleaseTimeSum_eq`,
  `sequentialBitMeanWait_strict_bounds`,
  `sequentialBitMeanWait_quadratic_bounds`, and
  `sequentialBitMeanWait_unbounded`: the finite-stock depletion formulas and
  bounds.

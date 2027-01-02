# Repeated soft-rule wait on independent bits: checked recurrence and the bounded case

## Question

What does the repeated soft rule in `tools/rates/soft_wait.py` imply about the
mean wait when a resource opens `b` independent bits?  This is the backward
repeated-choice calculation, not the one-shot calculation in
`RoughIndependentBitSoftWait.lean` and not the stationary reduced model in
`RoughIndependentBitRepeatedWait.lean`.

## Answer

For `0 < s < 1` (the case `s = β/η`, hence `β < η`), the exact finite-horizon
backward recurrence has a mean-wait bound independent of both the bit multiplier
`X = 2^b` and the horizon.  The bound also applies to the supremum of the
finite-horizon expectations; no convergence of that sequence is assumed.

The Lean file is `Trial/Power/Axioms/RoughSoftWaitRecurrence.lean`.

## Exact model

A state is `(W,M,V,L,E)`, with initial state `(1,1,1,1,0)`.  One backward step
first computes

```
v_r = 1 + a*X*W       v_h = 1 + a*V
l_r = v_r^(-θ) + g*M  l_h = v_h^(-θ) + g*L
R = l_h/l_r
hold = 1/(1+R^s)      release = R^s/(1+R^s).
```

It then updates, in this order,

```
W' = 1 + a*W
M' = W'^(-θ) + g*M
V' = release^ζ*v_r + hold^ζ*v_h
L' = release*l_r + hold*l_h
E' = hold*(1+E).
```

Thus `meanWait P n` is the `E` field after `n` steps.  These equations are the
real-arithmetic version of the update in `soft_wait.py` (without its floating
point cutoffs).  In particular, the next ratio uses the previous mean loss `L`;
the proof does not replace the recurrence by a stationary equation.

The parameter predicate `Params.Valid` assumes `0 < a < 1`, `0 < g < 1`, and
positive `θ`, `ζ`, `s`, and `X`.  The main bound additionally assumes `s < 1`
and `1 ≤ X`.

## Proof and formulas

The release-loss comparison proved from the state invariants is

```
releaseLoss P (step P σ) ≤ (2+g) * releaseLoss P σ.
```

Together with `L' = release*l_r + hold*l_h`, this gives the indexed ratio
recurrence

```
R' ≥ (g/(2+g)) * (R+R^s)/(1+R^s).
```

At the initial state, `X ≥ 1` implies `R₀ ≥ 1`.  Put

```
κ = g/(2*(2+g))
L = κ^(1/(1-s))
q = 1/(1+L^s).
```

The scalar identity `κ*L^s = L` and induction give `R_n ≥ L` for every `n`.
Consequently `hold_n ≤ q < 1`, and the wait recurrence yields

```
meanWait P n ≤ q/(1-q) = 1/L^s.
```

The right-hand side contains only `g` and `s`, not `X`, `b`, or `n`.
`meanWaitSup P`, defined as `sSup (Set.range (meanWait P))`, satisfies the same
bound.

The formal proof uses the explicit constant `2+g` above.  It does not rely on,
or claim to verify, the different constant displayed in the informal six-line
note in `notes/two-rates.md` Section 8.

### Rate notation

`rateParams β η ζ ωH ωr d b` specializes to

```
a = exp (-(ζ*ωH*d))   g = exp (-(ωr*d))
θ = η/ζ               s = β/η           X = 2^b.
```

For positive `β`, `η`, `ζ`, `ωH`, `ωr`, and `d`, with `β < η`,
`meanWait_rate_independentBits_bounded` gives one explicit `B` such that every
nonnegative real `b` and every natural `n` satisfy
`meanWait (rateParams ... b) n ≤ B`.

## Scope and remaining work

* This proves the bounded case for the exact finite-horizon backward recurrence
  and for the supremum of those finite-horizon expectations.  It does not prove
  that the expectations converge, and it is not a path-space expectation
  theorem for the full path-dependent stock metric.
* The `β > η` long-stay exponential-growth claim is not proved here.
* The rule within limits, release in portions, and the requested comparison of
  rule changes are not formalized here.
* The check run from the repository root was

  ```bash
  bash scripts/check.sh Trial/Power/Axioms/RoughSoftWaitRecurrence.lean
  ```

  It exited `0` with no diagnostics at HEAD `cd66d6b0e`.

## Checked declarations (names last)

* `step`, `state`, `meanWait`, and `meanWait_succ` describe the exact recurrence.
* `releaseLoss_step_le`, `initial_lossRatio_ge_one`, and `lossRatio_step_ge`
  are the model-specific comparisons.
* `softFixedLower_le_lossRatio_state`,
  `holdProb_state_le_softHoldBound`, `meanWait_le_softHoldBound_div`,
  `meanWait_le_inv_softFixedLower_rpow`, and
  `meanWaitSup_le_softHoldBound_div` are the uniform bounds.
* `meanWait_independentBits_bounded`,
  `meanWaitSup_independentBits_bounded`, and
  `meanWait_rate_independentBits_bounded` are the independent-bit and
  rate-notation corollaries.

# Stationary continuation equations for the repeated soft rule

**Source:** `Trial/Power/Axioms/RoughSoftWaitStationary.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitStationary`).

## Question

What are the horizon-first fixed-point equations of the exact five-field recurrence, and what
two-sided bounds does the scalar stationary balance give for the mean wait?

## Answer and formulas

A state is stationary when one backward update of the continuation fields `V`, `L` and `E` returns
the same state while the baseline fields `W` and `M` are held fixed (`continuationStep`,
`IsStationary`). At such a fixed point the three continuation equations are

- `V = releaseProb^ζ * releaseCount + holdProb^ζ * holdCount` (`stationary_V`),
- `L = releaseProb * releaseLoss + holdProb * holdLoss` (`stationary_L`),
- `E = holdProb * (1 + E)` (`stationary_E`).

For a valid parameter set and an invariant state, the denominator `1 - a * holdProb^ζ` is positive
(`stationary_denominator_pos`), the hold count has the explicit formula
`holdCount = (1 + a * releaseProb^ζ * releaseCount) / (1 - a * holdProb^ζ)`
(`stationary_holdCount_eq`), and the loss ratio obeys the scalar equation
`lossRatio = g * φ_s(lossRatio) + holdCount^(-θ) / releaseLoss` (`stationary_lossRatio_eq`). The
mean wait is exactly the inverse loss weight, `E = 1 / lossRatio^s` (`stationary_meanWait_eq`).

For the scalar stationary equation `IsScalarStationary`, with `0 < a < 1`, `g,W,M,θ,ζ > 0`,
`s > 1`, `X ≥ 1`, `0 < R ≤ 1`, `1 ≤ softRelease(s,R)^ζ * X` and a contraction
`g * φ_s(Y) ≤ ρ * Y` for `0 < ρ < 1`, there are positive constants `c, C` independent of `X` and
`R` such that

```
c * waitScale X s ζ θ ≤ 1 / R^s ≤ C * waitScale X s ζ θ,
waitScale X s ζ θ = X^(s θ / (1 + s ζ θ)).
```

This is `exists_waitScale_bounds_of_scalarStationary`; the intermediate normalized ratio and its
two-sided bounds are `normalizedRatio`, `normalizedRatio_le_of_stationary`,
`normalizedRatio_ge_of_stationary` and `wait_bounds_of_normalizedRatio`.

## Scope

These are stationary continuation equations and scalar balance bounds. They do **not** identify
the fixed point with the bits-first `limitE` sequence and do **not** assert convergence of the
finite-horizon recurrence. The matching long-horizon exponential bounds in `b`, the boundary
`s = 1`, path-space convergence, and concrete account/metric integration of the rule variants
remain open.

## Verification

`bash scripts/check.sh Trial/Power/Axioms/RoughSoftWaitStationary.lean` exits 0; the file contains
no `sorry`, `admit` or new `axiom`.

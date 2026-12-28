# Errors of discretised and of truncated models (plan tasks 6.3 and 7.4)

Status: 26 December 2026. Everything below that names a Lean theorem is proved in
`Levels/Discrete*.lean` or `Measurable/Truncate*.lean` in `SafeAgents/` and `Trial/`, or in
`Trial/Levels/VersionsRounding*.lean` or `Trial/Measurable/VersionsCut*.lean`; [by hand] marks what
is not. Decimal numbers are rounded values of the exact expressions beside them.

Notation: `Λ` is the rate of a clock or a bound of the rates, `ω` the discount rate, `δ` the length
of a step, `T` a horizon, `n` a number of events, `V` the exact value of a metric, and `V_δ` its
value in the discretised model. `R` is the range of the metric, its highest minus its lowest value.

How far off the metric and the robot's behaviour are if the chances themselves are only roughly
right is in `notes/weighted-metric.md`, Section 7.4, and for metrics without goals in
`notes/goal-free.md`, Section 13. That the metric on ever finer grids of places tends to one with
integrals is in `notes/weighted-metric.md`, Section 7.5.

## 1. The bounds at a glance

| approximation | bound of the error | theorem |
|---|---|---|
| one event per step, its time rounded up | `n ω δ V` | `waitValue_roundUp_mem` |
| the same, its time rounded to the nearest multiple | `n (ω δ / 2) max(V, V_δ)` | `waitValue_roundNear_mem` |
| the same, probability `Λ δ` per step (Euler) | `n (ω δ / 2) V` | `waitValue_euler_mem` |
| the same, with the discount `1/(1 + ω δ)` | 0 | `waitValue_euler_implicit` |
| several clocks, all drawn at once in a step | `R T Λ² δ / 2` | `value_sync_le` |
| the same, probabilities `λ_i δ` (Euler) | `R T Λ² δ` | `value_euler_le` |
| cut after `n` events, hazard `h` of the end | `R (Λ/(Λ + h))^(n+1)` | `cut_error_hazard` |
| cut after `n` events, horizon `T` | `R P(Poisson(Λ T) > n)` | `cut_error_horizon` |
| cut after `n` events, at most `m` events in the mean | `R m/(n+1)` | `cut_error_mean` |
| power count, with empty steps as waypoints | none of the form `A δ` | `not_countStepError` |

The conditions are in the sections below.

## 2. One event per step

An event that comes after the wait `T` is moved to the next point of the grid, `⌈T/δ⌉ δ`
(`roundUp`).

* *Any wait.* Whatever the law of the wait, the discounted probability `E e^(-ω T)` of the event
  gets a factor between `e^(-ω δ)` and 1 (`laplace_roundUp_mem`).
* *A clock of the rate `Λ`.* With `p = 1 - e^(-Λ δ)` and `g = e^(-ω δ)` the discounted probability
  is `p g / (1 - (1 - p) g)` (`gridWeight`, `laplace_roundUp_exp`). It lies between
  `e^(-ω δ) Λ/(Λ + ω)` and the exact value `Λ/(Λ + ω)` (`gridWeight_clock_mem`). For `Λ = ω = 1` and
  `δ = 1/10` it is 0.475 in place of 1/2. The factor tends to `e^(-ω δ)` for `Λ → ∞`, so no larger
  one holds for all rates (`tendsto_gridWeight_ratio`).
* *Euler variant.* The event comes in each step with the probability `Λ δ ≤ 1`. With the discount
  `e^(-ω δ)` per step the factor lies between `1 - ω δ/2` and 1 (`gridWeight_euler_half`). With the
  discount `1/(1 + ω δ)` per step there is no error at all (`gridWeight_euler_implicit`).

## 3. Whole models

`waitValue` is the expected discounted sum of the payments on entering the states, in an acyclic
model in which every move has its own wait. Let the payments not be negative, and let at most `n`
events come.

* *Time rounded up*, for any waits: `e^(-n ω δ) V ≤ V_δ ≤ V`, so `0 ≤ V - V_δ ≤ n ω δ V`
  (`waitValue_roundUp_mem`; for clocks `waitValue_clock_mem`). For a chain of `n` clocks `V_δ / V`
  tends to `e^(-n ω δ)` for `Λ → ∞`, so the lower bound cannot be improved (`chain_ratio_tendsto`).
  The errors add up because the next clock starts only at the grid point. If instead only the time
  of each payment is rounded up, and several events may fall into one step, the factor is at least
  `e^(-ω δ)` for the whole model [by hand].
* *Time rounded to the nearest multiple of `δ`* (`roundNear`), for any waits: `e^(-n ω δ/2) V ≤ V_δ
  ≤ e^(n ω δ/2) V` (`waitValue_roundNear_mem`). So the value can be too low or too high
  (`value_too_high`), and the exponent is half of the one above. Neither factor can be improved: a
  chain of waits `δ/2` reaches the lower one (`lower_reached`), and waits just below `δ/2` come as
  near to the upper one as one likes (`upper_near`).
* *Euler variant*, for clocks with `Λ δ ≤ 1`, and `ω δ ≤ 2`: `(1 - ω δ/2)^n V ≤ V_δ ≤ V`, so the
  error is at most `n (ω δ/2) V` (`waitValue_euler_mem`); with the discount `1/(1 + ω δ)` it is 0
  (`waitValue_euler_implicit`).
* *Payments while waiting.* Rounding up makes the waits longer, so the value can also grow:
  `e^(-n ω δ) V ≤ V_δ ≤ V + δ U`, where `U` is the expected discounted sum of the rates of payment
  at the states visited (`waitValue_flow_mem`). For one clock and a flow of the rate 1 until it
  rings, `V_δ > V` (`flow_larger`). With several states a pure flow can also lose value: if the
  rate of payment is higher in a later state, rounding up delays its start [by hand].

## 4. Several clocks in one step

A world has finitely many parts, each with its own clock; the rates may depend on the state of the
whole world (`PartRates`). In continuous time (*asynchronous*) two parts never change at the same
time, and the law of the state at the time `t` is a row of `exp (t Q)`, with the matrix `Q` of the
rates (`gen`). In the *synchronous* model all parts draw at once in every step, with the rates at
its beginning. A part changes at most once in a step, but several parts can change together. Part
`i` changes with the probability `1 - e^(-λ_i δ)` (`syncStep`), in the Euler variant with `λ_i δ`
(`eulerStep`). Let the total rate of all parts be at most `Λ`.

* *Bound.* After `k` steps the total variation distance of the two laws of the state is at most
  `k P(Poisson(Λ δ) ≥ 2) ≤ k (Λ δ)² / 2` (`rowTV_sync_le`). So the expected value of a function of
  the state at the horizon `T = k δ` errs by at most `R T Λ² δ / 2` (`value_sync_le`). The reason:
  in one step both laws contain the part `e^(-Λ δ) (1 + Λ δ + δ Q)`, "at most one event of a clock
  of the rate `Λ`" (`exp_generator_ge`, `common_le_sync`). The rest has the mass
  `P(Poisson(Λ δ) ≥ 2)`.
* *Euler variant*, if `Λ δ ≤ 1`: the bounds are `k (Λ δ)²` and `R T Λ² δ` (`rowTV_euler_le`,
  `value_euler_le`). The constant 1/2 is false here (`EulerHalfBound`, `not_eulerHalfBound`): a
  switch between two states with `Λ = 1` and `δ = 1/2` has the distance `1/(2 e) > 1/8` after one
  step.
* *The order `δ` is attained* (`seat_order`). Two people reach for the last seat, each at the rate 1
  while it is free. In the asynchronous model they never both have it (`seat_async`). In the
  synchronous model both have it at the time `T` with the probability
  `(1 - e^(-δ))/(1 + e^(-δ)) (1 - e^(-2 T))` (`seat_sync`), at least `δ/4 (1 - e^(-2 T))` for
  `δ ≤ 1`. For `δ = 1/10` and `T = 1` it is 0.043, and the bound is 0.2.

## 5. A cut after `n` events in continuous time

`reach K n z` is the probability that at least `n` more events come. If a metric is cut after `n`
events, and any values within its range are put at the cut, it errs by at most `R reach K (n+1) z`
(`cut_error`).

*Rate at most `Λ`* is read as follows (`RateLE`): at every age `t` of the wait the probability that
the event has come is at most that of a clock of the rate `Λ`. It is enough that the intensity
cumulated until the age `t` is at most `Λ t` (`rateLE_of_hazard`). The states may contain the
history, so the intensity may depend on it. An event that is forced by a fixed time violates the
condition (`not_rateLE_of_forced`). A mean wait of at least `1/Λ` is not enough (`MeanWaitBound`,
`not_meanWaitBound`).

* *Hazard `h` of the end.* The next event comes before the end with a probability of at most
  `Λ/(Λ + h)` (`prob_before_end`, `laplace_le_of_rateLE`), so the error is at most
  `R (Λ/(Λ + h))^(n+1)` (`cut_error_hazard`; for general states `cut_error_hazardStep`). A discount
  rate can be added to `h`. If instead every wait is at least `d`, the factor for one event is at
  most `e^(-h d)` (`laplace_le_of_min`), also for forced events. If events come at once, without any
  wait, there is no such bound (`reach_hazard_instant`).
* *Horizon `T`.* At least `n` events come by `T` with a probability of at most
  `P(Poisson(Λ T) ≥ n)` (`reach_horizon_le`, by induction on `n` with the stochastic order of the
  waits), with equality if every wait is a clock of the rate `Λ` (`reach_horizon_clock`). So the
  error is at most `R P(Poisson(Λ T) > n) ≤ R (Λ T)^(n+1) / (n+1)!` (`cut_error_horizon`). For
  `Λ T = 2` and `n = 5` the probability is 0.017, and the simpler bound is 4/45, about 0.089.
* *At most `m` events in the mean* (`meanEvents`), from the present state on, with or without a
  horizon. Then at least `n + 1` events come with a probability of at most `m/(n+1)`, so the error
  is at most `R m/(n+1)` (`cut_error_mean`, `cut_error_mean_horizon`). Nothing is asked of the
  waits, and forced events are allowed. For each `n` a model reaches the bound
  (`MeanCut.cut_error_mean_reached`). It has to depend on `n`: in one model with a finite mean, `n`
  times the probability of at least `n` events tends to 0 (`tendsto_mul_reach`).

## 6. Counts

A step in which nothing happens adds a state to the discretised model. No expected discounted
payment changes (`emptyValue_eq`), but if this state counts as a waypoint, the power count does.
Take a person who cannot act, and one event with the discounted probability `W`. Let `k` steps be
looked at one by one, each empty with the discounted probability `r`. The counts are
`C_0 = 1 + W^ζ` and `C_(k+1) = 1 + ((1 - r) W)^ζ + r^ζ C_k` (`emptyCount_zero`, `emptyCount_succ`).

* With `W = 1/2` and `r = 1/4` one empty step raises the count from 3/2 to 7/4 for `ζ = 1`
  (`emptyCount_ex_one`), and lowers it from 5/4 to 39/32 for `ζ = 2` (`emptyCount_ex_two`).
* Over a fixed horizon the count grows at least like `1/δ` (`emptyCount_horizon`). So it does not
  converge for `δ → 0`, and no bound of the form `A δ` holds (`CountStepError`,
  `not_countStepError`).
* If only the event is a waypoint, the count is `1 + W^ζ` for every `k` (`count_without_empty`).

The example (P2) in `design-examples.md` shows the same effect for uniformisation; there the count
rises from 5/4 to 11/8.

## 7. Scope

* The bounds are for a fixed policy. Their factors do not depend on it, so they carry over to a
  maximum over policies, if both models allow the same ones and nobody decides in an empty step
  [by hand].
* Section 4 is for finitely many states and a function of the state at the horizon. Payments that
  run over time are not covered. If the rates of each part depend on its own state only, and its
  step has the exact law of continuous time, there is no error [by hand]. In Lean the matrix
  `exp (t Q)` is the asynchronous model; that its rows are the laws of the process with these
  clocks is standard and not proved.
* In the Sections 3 and 5 the metric and its cuts are given by their one-step equations. For the
  general states of Section 5 their integrability is a hypothesis; it holds if they are bounded and
  measurable [by hand]. That `reach` is the probability under the path law of the library is not
  proved.
* Not treated: the effect of a hazard of the end on a power count.

# Checkpoint 7: the measurable layer

25 December 2026. *Status: the three mathematical criteria are met in the trial, with the limits
named in Section 7, and the claims audit is done (Section 8).*

## 1. The criteria, one by one

The criteria are those of `plan.md`, paragraph "*Checkpoint 7*". "Met (trial)" means: proved in
Lean, without `sorry`, with the standard axioms only, in `Trial/`.

| Criterion | State | Files in `Trial/Measurable/` |
|---|---|---|
| the agreement theorem (7.2) | met (trial) | `Embed`, `ProofsPath`, `Agree` |
| one continuous example (7.3) | met (trial); long-term power by hand | `WalkForm`, `WalkPower` |
| the truncation bound (7.4) | met (trial) | `Truncate*` |
| a claims audit; this note | met | Section 8 |

## 2. Agreement

The measurable layer has models with any state space and any laws of the waits (`KernelForm`). A
well-formed model of the finite layer, over ℝ and with countably many states, has an image there.
For given behaviours that are legal where a choice is made, both have the same terminal states, laws
of one move and of paths, linear values, capabilities, counts, individual, present and long-term
power (`agreement`).

If the waits are laws of the core's finite family, the image carries probability measures on
`[0, ∞)`, and the discounts are the integrals `∫ e^(−ω t) dμ(t)` (`agreement_laws`; discount rates
that are not negative; a clock that is cut after the time `d` must carry its exact probability
`e^(−Λ d)`).

## 3. Motion between events

What happens between two events is given by two kernels (`Motion`): the law of the next event, with
its type, the state before it and the wait; and the expected time spent in each region before it.
Four named properties are propositions on them: measurability, agreement of the two kernels, time
consistency, and no accumulation of events.

* `FlowModel.WF.properties` proves all four for a measurable flow with an intensity of at most
  `Λ > 0`, if an event comes almost surely, none is forced, and the play ends at events only.
* `clocks_properties` proves them for finitely many states with constant positive rates.
* Two counterexamples: a fixed wait whose age is not in the state has no time consistency
  (`fixedWait_not_consistent`); events that come at once accumulate (`atOnce_accumulates`).

## 4. The example

A robot chooses one of two vehicles. A person rides on a line until a bell rings, at the rate `Λ`,
and then gets off or is taken back to 0. Positions are real numbers, and the ride lasts an
exponential time. If the person gets off, the capability of ending in `[a, b)` from `p ≤ a` with the
speed `v` is

`Λ/(Λ + ω) (e^(−(Λ + ω)(a − p)/v) − e^(−(Λ + ω)(b − p)/v))` (`cap_ride`, `cap_choice`).

For this one behaviour and finitely many such intervals, count, individual and present power are
closed expressions in these numbers (`powers_choice`). The robot's choice enters them through `v`
only. A higher speed raises the capability of far intervals and lowers that of near ones [by hand].

## 5. Truncation

A model is cut after `n` further events, and a value is put in there that is off by at most `R`; the
range of a bounded metric will do. The metric and its cuts are given by their one-step equations.
The waits satisfy `RateLE Λ`: by the time `t` an event has come with a probability of at most
`1 − e^(−Λ t)`. An intensity of at most `Λ` at every age gives this (`rateLE_of_hazard`).

* *Hazard `h` of the end*: the error is at most `R (Λ/(Λ + h))^(n+1)` (`cut_error_hazard`;
  `cut_error_hazardStep` for general states). A discount rate adds to `h`.
* *Horizon `T`*: at most `R P(Poisson(Λ T) > n)` (`cut_error_horizon`).

For general states the integrability of the values is a hypothesis. A mean wait of at least `1/Λ` is
not enough (`not_meanWaitBound`). Counts are not bounded, so these bounds are not about them.

## 6. What freezes, and definitions to review

The plan lets two decisions freeze here. No result of the stage asked for a change of either.

* *Decision 2, long-term power in continuous time.* Along one path with finitely many events, with
  constant power between them and `ω > 0`, the integral of `e^(−ω t) 2^(−η P(t))` is the sum over
  the stays of `2^(−η P) (1 − e^(−ω d))/ω`, each with the discount so far (`integral_path`). This
  is the sum of the weighted metric with the unit `κ = 1/ω`. Axioms that force it are open.
* *Decision 11, horizons.* The bounds of Section 5 are those that the decision names. By its
  amendment of Checkpoint 0 the event that ends a model is no waypoint (question C25). That a hazard
  then acts on counts like an additional discount is proved for one piece of a law of the waits
  (`hazard_piece`, `SafeAgents/Models/Discount.lean`), not for whole laws and moves.

*Definitions to review* (`notes/definitions-settled.md`, Sections 20 and 21), in plain words:
`Motion.Agrees`: the time spent near `s` is the probability that no event has come by `s`.
`Motion.TimeConsistent`: after a time `s` without an event the rest is the same motion from the
state reached, for some family of laws of this state, which is no part of the model.
`Motion.NoAccumulation`: the probability of `n` events in a given time tends to 0. `FlowModel`: the
state follows a flow between events. `PowerSpec`: all that the power quantities read besides the
model.

## 7. What is left

* 7.1: a motion that is posited and not constructed (diffusions) has the definitions, no example.
* 7.2: optimal behaviour on this layer; the behaviours are given in all statements.
* 7.3: forced events (guards), by hand only; vector fields; players in flow models; the proposition
  on flows from the trajectory-power note; long-term power of the example [by hand].
* 7.4: that the number `reach` in the proofs is the probability under the library's path law; the
  count under a hazard of the end, for whole models.
* 7.5: which axioms on a rule for paths over `[0, ∞)` force the integral; the mean over paths.
* The review of the definitions, and the move to the library.

## 8. Claims audit (rule 34)

One audit covers the Checkpoints 6, 7 and 8 (`CHECKPOINT-6.md`, Section 8). The corrections are
applied with this note. The gravest here: Section 11 of `measurable-layer.md` called statements open
that are proved, and the closed expressions for power in the example were given without the fixed
behaviour that they belong to. No error was found in a Lean statement. Not audited: proofs,
docstrings, the older parts of the note.

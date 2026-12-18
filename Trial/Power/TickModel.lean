import SafeAgents.Models.Domains.TickModel
import SafeAgents.Models.Domains.TickModelImage
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Axioms.TickOps
import Trial.Parallel.Relations

/-!
# Trial: the Tick domain as a type, and the operations that change states (plan task 2.20)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/TickModel.lean`. Phase A (plan task 3.8 (b)) proved
the theorems that were open here and moved them, unchanged: `toWorld_isTick` to
`SafeAgents/Models/Domains/TickModelImage.lean`, the statements on the operations to
`SafeAgents/Power/Axioms/TickOps.lean`.  Nothing stays here but this description, kept for the
files that import this one.

The specification is `notes/tick-domain.md`, Sections 1.2, 2.6 and 3.5.  The general layer has no
operation that adds a human, a state or a copy of a state, so these operations are written on a
type, as for the Round domain (`Trial/Power/Operations.lean`): `TickModel` extends `RoundModel` by
the duration of the round that starts at each state (0 or 1 units of time) and the time at each
state.  Its interpretation is the image of `RoundForm.toGame` in which the landing of chance has the
fixed duration of its round.

## What is here

* `TickModel`, `TickModel.durZ`, `TickModel.time`, `TickModel.eventTime`; the interpretation
  `TickModel.toGame`, `toWorld`, `toHumanModel`; the laws `TickModel.WF` (those of `RoundModel.WF`
  without coverage, and the law of the clock); `TickModel.ofRound` (a model of the Round domain
  with a horizon: every duration 1, the time minus the horizon).
* The operations: `addHuman` (a bystander, as `RoundModel.addHuman`); `delay` (a new state in no
  goal before a given state, with an event of duration 0 or 1; on the Round domain it leads out,
  `RoundModel.delay_not_wf`); `insertCopy` (the time refinement (R0): before each start state with
  `A`, an event of duration 0 with one outcome, to a copy of the state that has its round, its
  time and its goal membership), with the transported robot policies `delayPolicy`,
  `insertPolicy`.

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame` (on a model of the Round
  domain the interpretation is that of `RoundForm.toGame`), `ofRound_wf`, `delay_wf`,
  `insertCopy_wf` (the laws are kept); `insertCopy_target` (the copy rule).
* Proved in Phase A (plan task 3.8 (b)) and moved to
  `SafeAgents/Models/Domains/TickModelImage.lean`: `toWorld_isTick` (the image satisfies the
  clauses of the Tick domain; it rests on `RoundForm.toGame_wf` and
  `RoundForm.probAtDraws_of_isJoint`, in `SafeAgents/Models/RoundImage.lean`).
* Proved in Phase A (plan task 3.8 (b)) and moved to `SafeAgents/Power/Axioms/TickOps.lean`:
  `addHuman_weak`, `delay_weak`, `insertCopy_weak` (weak coverage is kept); `delay_cap` and
  `insertCopy_cap` (the capabilities under formula (1) in time: the delay multiplies them by the
  factor of its duration, the insertion leaves them unchanged).  The proofs compare the images
  round by round (`SafeAgents/Power/Axioms/RoundSim.lean`).
* *14 December 2026, ruling 58*: `IsTick` has the clause `unitWeights`, which the image meets
  (`RoundModel.toHumanModel_unitWeights`); `toWorld_isTick` keeps its form.

## Choices to revisit

* `dur : St → Bool` (true: one unit of time), not a law; the duration is a function of the state
  at which the round starts.
* `insertCopy` takes the actions of the inserted round as arguments, as `RoundModel.delay` does;
  the original of a state is `(s, false)`, its copy `(s, true)`; the copy of a state that is not
  refined is a state that no play reaches.
* The new state of a delay and the copies get no weight of their own: the weight of a delay is
  that of `RoundModel.delay` (the new state with the weight 1), that of a refinement the old weight
  on the originals.
-/

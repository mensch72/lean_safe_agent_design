import SafeAgents.Models.Domains.SemiMarkovModel
import SafeAgents.Models.Domains.SemiMarkovModelImage
import SafeAgents.Power.Axioms.SemiMarkovOps
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Objects
import Trial.Power.TickModel

/-!
# Trial: the SemiMarkov domain as a type, and the operations that change states

Plan tasks 2.20 and 2.1 (b).  Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and
the proved theorems of this file, unchanged, to `SafeAgents/Models/Domains/SemiMarkovModel.lean`.
Phase A (plan task 3.8 (b)) proved the theorems that were open here and moved them, unchanged:
`toWorld_isSemiMarkov` and `toWorld_timed` to `SafeAgents/Models/Domains/SemiMarkovModelImage.lean`,
the statements on the operations to `SafeAgents/Power/Axioms/SemiMarkovOps.lean`.  Nothing stays
here but this description, kept for the files that import this one.

The specification is `notes/semi-markov-domain.md`, Sections 8.2 and 11.5.  As for the Tick
domain (`Trial/Power/TickModel.lean`), the operations that add a human or a state are written on
a type: `SemiMarkovModel` extends `RoundModel` by the law of the wait of every round, read at the
state before the landing of chance (which records the state at which the round began, the robot's
action and the humans' actions) and the landing.  Its interpretation is the image of
`RoundForm.toGame` in which the landing of chance has that law.

## What is here

* `SemiMarkovModel`, its interpretation `toGame`, `toWorld`, `toHumanModel`; the laws
  `SemiMarkovModel.WF` (those of `RoundModel.WF` without coverage, and well-formed laws of the
  waits); `HasClock` (fixed durations and a clock that counts them: the timed variant).
* `ofRound` (every wait of duration 1) and `ofTick` (the wait of the duration of the round of a
  model of the Tick domain), whose interpretations are those of `RoundForm.toGame` and
  `TickModel.toGame`.
* The operations: `addHuman` (a bystander); `delay` (a new state in no goal before a given state,
  whose round waits with a given law); `insertCopy` (the time refinement (R0): an event of
  duration 0 before each start state with `A`, to a copy of the state).

## Statements

* Proved: `toGame_hold_waypoint`, `toGame_hold_sub`, `ofRound_toGame`, `ofRound_wf`,
  `ofTick_toGame`, `ofTick_wf`, `ofTick_hasClock`, `delay_wf`, `insertCopy_wf` (the laws are
  kept; the laws of the round structure are those of `TickModel.delay_wf` and
  `TickModel.insertCopy_wf`, read through a model of the Tick domain with no time,
  `toTick0`), `insertCopy_target` (the copy rule).
* Proved in Phase A (plan task 3.8 (b)) and moved to
  `SafeAgents/Models/Domains/SemiMarkovModelImage.lean`: `toWorld_isSemiMarkov` (the image is in
  the SemiMarkov domain; it rests on the statements of the Round domain in
  `SafeAgents/Models/RoundImage.lean`) and `toWorld_timed` (with a clock the image is timed).
* Proved in Phase A (plan task 3.8 (b)) and moved to `SafeAgents/Power/Axioms/SemiMarkovOps.lean`,
  as their counterparts on the Tick domain: `addHuman_weak`, `delay_weak`, `insertCopy_weak`,
  `delay_cap` (the delay multiplies the capabilities by the weight of its law) and
  `insertCopy_cap`.

## Choices to revisit

* `wait` reads the state before the landing of chance and the landing (the specification's
  `St → Ar → List Ah → St → WaitLaw K` read through that state), so that `ofRound` and `ofTick`
  have the interpretations of `RoundForm.toGame` and `TickModel.toGame` as they stand.
* The split of a wait (`splitWait` of the specification, Section 8.2) is not written: its states
  must record the actions of the round whose wait is split (`St × Option (Ar × List Ah)`); an
  open item of phase 2.
-/

# Trial definitions

Definitions and theorem statements written only to test whether the core can express an intended
use (plan Section 7.4, Stage 2). Unfinished proofs (`sorry`) are allowed here and nowhere else.

- The main library never imports anything from this folder.
- The default `lake build` does not build this folder; use `lake build Trial`.
- Check one file with `scripts/check.sh Trial/<file>.lean`.
- The axiom audit `Audit/Sketch.lean` (`lake build Audit`) covers the trial files without `sorry`;
  a new file without `sorry` is added to its imports, unless it imports a file with `sorry`
  (`Power/Objects.lean` imports `Power/Sync.lean` and is therefore not covered). The proved
  statements of a file with `sorry` (`Power/Sync.lean`, `Power/Operations.lean`) are not covered
  either.

| File | Content | Plan task |
|---|---|---|
| `CoreSketch/Views.lean` | the tree view, against a structural copy of the responsibility library's tree type; the set-valued staged operator | 2.3, 2.8 (to come) |
| `GameTheoryBridge.lean` | a real event game form compiled into GameTheory's `FOSG.Game`; it imports GameTheory, so `lake build Trial` compiles the modules of GameTheory that it needs (23 modules, about 30 s) | 2.14 |
| `Models/Discount.lean` | the metric's weights (specification `notes/model-design.md`, Sections 2.3, 2.4 and 2.7 to 2.9, without time units, ruling 38): closure of the well-formed laws of waiting times; the mean duration; the laws of the standard weight `WaitLaw.discount ω χ` with a factor function `χ`; `expFactor` and the exact fit over the real numbers; `SameDiscount`; the terminal hazard piece by piece; all proved | batch step 4 (specification Section 10.4) |
| `Models/World.lean` | the world model (specification Section 4): the importance measure Ψ on the states, the consistency of two weights (`MergedAlong`), the record `WorldModel` beside the event game form with its laws, the mean duration of a move; no time unit (ruling 38) | batch step 5 |
| `Models/Goals.lean` | goals (specification Section 5): goal families of every kind (`GoalFamily`), goal sets with volume (`GoalSet`), listed and of trajectories, the integral over a goal family, the merge of two goal sets, capability at most volume | batch step 5 |
| `Models/Humans.lean` | the modeller's record of the other players (specification Sections 6.1 to 6.4): `HumanModel`, its laws, the policies of a model closed with it, the named properties of the believed behaviour (`OthersIgnoreAim`, `PaperSetting` and others), the capability of a goal read from the record | batch step 6 |
| `Models/Inputs.lean` | what an evaluation takes (specification Section 7): the numbers at blind spots in the replacement candidate (`StepInputs`, `linValueRepl` with its defining equation, `gacRepl`, `seqCapRepl`, `capabilityRepl`), the named hypotheses on them, the mean over a belief about the present state | batch step 6 |
| `Power/Data.lean` | the data that the power metrics read beside the game form (`PowerData`), its laws, the flat case, Assumption A of the trajectory-power note (`LandingBound`); the data for the toy model; no metric | 2.1 (a) |
| `Power/Waypoints.lean` | the kernel of the waypoint chain of an event game form (`nextWaypointAt`), a linear metric with values in measures | 2.1 (b) |
| `Power/Sync.lean` | the first domain twice (specification `notes/model-design.md`, Sections 8.2, 8.3 and 3.3): as a type, the EMPO paper's stochastic game form (`SyncForm`) and a model with the humans' believed joint laws and a weight on the states (`SyncModel`), with its interpretation in the general layer (`toGame`, `toWorld`, `toHumanModel`; a round has the duration 1, no time unit, ruling 38); and as a predicate on a world model and a record (`IsSync`, `InSyncDomain`); proved: the laws of the record given `ProbAtDraws`, the sub-moves of the image take no time; `sorry`: the image is well-formed and lies in the domain, `IsJoint` gives `ProbAtDraws`, the waypoint chains correspond; tests by evaluation, one with a correlated joint law | batch step 7 (before: 2.1 (b)) |
| `Power/Objects.lean` | the abstract objects: GAC, IP, the trajectory count, PP, TP and LP as functions on the models of the first domain as a type (`SyncGACObject` and five more) and on event game forms with data (`GACObject` and five more); types only, no formula, no statement | 2.1 (c) |
| `Power/Operations.lean` | the operations on models that the axioms speak about (specification Section 8.4), each with the statement that it does not lead out of the first domain: adding a goal, adding a human, a delay (proved to lead out of the domain), the synchronous product, which is a partial operation (components with the same time horizon; `SyncForm.HasHorizon`, `EventGameForm.HasHorizon`); on `SyncModel`s with joint laws of the humans, and (the product of forms, the horizon) on the general layer; proved: `addGoal_wf`, `addHuman_stepLaw`, the two statements on the delay and the statements on the horizon in both representations; four closure and independence statements are `sorry`; the operations on the record and their closure statements (`IsSync.addGoal`, `IsSync.prod`) return in batch step 8 | 2.1 (d), amended by the user's rulings of 3 December 2026; batch step 7 |

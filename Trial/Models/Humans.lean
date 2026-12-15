import SafeAgents.Power.Axioms.Capability

/-!
# Trial: the modeller's record of the other players (step 6 of the batch)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Humans.lean` and `SafeAgents/Power/Axioms/Capability.lean`.
What stays here: the examples.

The specification is `notes/model-design.md`, Sections 6.1 to 6.4: the record, its laws, the
policies under which a metric evaluates a model closed with it, the named properties of the
believed behaviour (including the paper's setting), and the capability of a goal read from the
record.  Section 6.5 has no Lean; the candidate metrics of Sections 6.6 and 6.7 enter Lean only
as the abstract objects of Section 8.1 (step 8).

* Readings, to be corrected if wrong: one record belongs to one modeller, and there is one record
  for each model of that modeller (Section 9.3); in a modeller's model only the policy of the
  modeller's own movers is open, and every other player, human or robot, is believed (Section 0,
  ruling 17); one label type serves all humans of a record, so that two humans may give one label
  different meanings (Section 5.1).
* `HumanModel` is a working name (Section 11.1, item 15): after ruling 17 the record is about all
  believed players, robots included.  The specification's tables give no other name.
* Choices of Section 11.1 that this file follows, as recommended there: the record is generic in
  the type of its goal families (item 5); "uncorrelated" for a record is asked at the draws of the
  form (item 19); the "others" properties are stated event by event (item 20).
* No law relates `cond` to `joint`, nor the policies of two aims (ruling 26): `OthersIgnoreAim`,
  `OthersAsJoint`, `Uncorrelated`, `UncorrelatedAtDraws`, `Unweighted`, `TrajectoryGoals` and
  `PaperSetting` are named properties, hypotheses of the statements that need them.
* *14 December 2026, ruling 58* (Section 6.8): the field `weight`, how many humans a counted
  player stands for, with the properties `UnitWeights` (the default 1) and `PosWeights`
  (positivity, a hypothesis of the weighted readings, not a law of `WF`); the laws are
  unchanged.
* *14 December 2026, ruling 85 (a)*: the functions of the record take forms of every type `D` of
  laws of waiting times (`EventGameForm S X K D`; none of them reads `hold` but through the
  weight `w` of a capability); at the default `WaitLaw K` every statement means what it meant.
* Nothing here reads how a simultaneous selection of a round is written: no information map of the
  Round domain is read, and question 3 of Section 11.3 (the trace) stays open.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ A C F M : Type}

/-! ### The record serves goal families with and without volume (Section 5.1) -/

/-- a record over goal families without volume: nothing of a volume is needed (goals of the
utility kind, whose kind of meaning `M` is designed in task 2.4).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Γ`, `A`, `M`: the goal labels, the aims and the kind of meaning of the goal families
* `H`: the record, whose goal families are of type `GoalFamily Γ A M`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order in which being a policy is stated
* `G`: the event game form at which the laws of the record are asked

The result is the proposition `H.WF G id`: the goal families are read as they are. -/
example (H : HumanModel S (GoalFamily Γ A M) A X K) [Semiring K] [PartialOrder K]
    (G : EventGameForm S X K D) : Prop := H.WF G id

/-- a record over goal sets with volume: its laws read the goal sets through the base type.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Γ`, `A`: the goal labels and the aims of the goal sets
* `H`: the record, whose goal families are goal sets `GoalSet Γ A X K` (with volume)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order in which being a policy is stated
* `G`: the event game form at which the laws of the record are asked

The result is the proposition `H.WF G GoalSet.toGoalFamily`: each goal set is read through its
goal family, without its volume. -/
example (H : HumanModel S (GoalSet Γ A X K) A X K) [Semiring K] [PartialOrder K]
    (G : EventGameForm S X K D) : Prop := H.WF G GoalSet.toGoalFamily

end SafeAgents

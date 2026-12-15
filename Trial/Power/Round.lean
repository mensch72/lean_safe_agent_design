import SafeAgents.Models.Round
import SafeAgents.Models.Waypoints
import SafeAgents.Power.Axioms.Capability

/-!
# Trial: the Round domain (step 7 of the batch)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Round.lean`. What stays here: the theorems whose proofs are
left as `sorry` and the examples.

The specification is `notes/model-design.md`, Sections 8.2 and 8.3, with Section 3.3 (a
simultaneous selection written move by move) and Section 2.11 (the durations of the image).  The
Round domain of the power strand is the EMPO paper's setting under its coverage condition (G1):
discrete time with rounds of equal length, a state that everyone observes at each round, many
humans and one robot, finite and acyclic, goal sets that cover the states (plan decision 16).  It
is written twice: as a type (`RoundModel`) and as a predicate on the general layer (`IsRound`).  No
metric is defined.

## What is here

* **As a type.**  `RoundForm`, the paper's stochastic game form on the core's weighted lists, with
  its laws `RoundForm.WF`.  `RoundModel`, the form with the goal sets, the two kinds of believed
  behaviour of the humans (rulings 4 and 22) and the weight on the states (ruling 25): `cond h g`
  is the joint law of the humans' joint action while `h` has the goal `g`, and `joint` is the
  joint law when no goal is conditioned on, each one law per state.  Its laws are
  `RoundModel.WF`, among them coverage (G1).
* **Joint laws.**  `RoundForm.IsJoint`, `RoundForm.stepLaw` (the paper's law of the next state under
  a robot policy and a joint law of the humans), `prodJoint` (the product of individual
  policies), `RoundForm.prodJoint_isJoint`.
* **The conditional laws of the sub-moves** (Section 3.3): `FinDist.prefixMass`,
  `FinDist.coordMass`, `FinDist.condNext`.
* **The interpretation.**  `RoundForm.sig`, `RoundForm.toGame`, `RoundForm.toProfile`,
  `RoundForm.toInfoPolicy`; `RoundModel.toWorld` and `RoundModel.toHumanModel`, whose pair is the
  image of a model in the general layer.  A round is the robot's move, each human's move in turn
  and the landing of chance; only the landing is a waypoint.  Within a round a human's
  information state records that human's own sub-move and nobody else's (`RoundState.info`), so
  that a joint law, which reads the tuple of the humans' information states, can be written move
  by move.
* **Time** (ruling 38: no model has a time unit).  The landing, which ends a round, has the fixed
  duration 1 (`WaitLaw.fixed 1`) and every sub-move before it takes no time (`WaitLaw.none`):
  the paper counts time in rounds, so every round has the duration 1.  A discount factor is a
  parameter of a metric, not of a model and not of the domain (ruling of 3 December 2026).
* **As a predicate.**  `IsRound W H r humans stage` on a world model and a record of listed
  state-set goals, for a robot `r`, the list `humans` of the players of a round and a stage map;
  `InRoundDomain W H`.
* **The two "others" properties of the Round domain**: `RoundModel.OthersIgnoreGoal`,
  `RoundModel.OthersAsJoint`, stated on the joint laws through `dropHuman`.

## Statements

* Proved: `RoundForm.okPrefix_iff`; `RoundForm.prodJoint_isJoint`; `RoundState.info_hidden`,
  `info_no_robot_action`, `info_tuple_determines`; `RoundForm.toGame_hold_waypoint`,
  `toGame_hold_sub`, `toGame_hold_wf`, `toGame_instantSubmoves` (the sub-moves of the image take
  no time, with no hypothesis); `RoundForm.toProfile_isPolicy`; `RoundForm.recorded_infoTuple`;
  `RoundForm.toInfoPolicy_onMenu`, `toInfoPolicy_isPolicyOn`; `RoundModel.toHumanModel_unweighted`;
  `RoundModel.toHumanModel_unitWeights`; `RoundModel.toHumanModel_wf` (the laws of the record, given
  `RoundForm.ProbAtDraws` for the joint laws); `RoundModel.OthersAsJoint.ignoreGoal`.
* *14 December 2026, ruling 58* (`notes/model-design.md`, Section 6.8): the Round domain stays
  unweighted.  The record `toHumanModel` gives every mover the weight 1, and `IsRound` has the new
  clause `unitWeights` (the counted players have the weight 1), a change of its scope: a record
  with other weights is not a member.  `RoundModel.toGame_isRound` keeps its form.
* Without proof (`sorry`; Stage 3, plan task 3.1): `RoundForm.toGame_wf`,
  `RoundForm.toGame_waypointBeforeEnd`, `RoundForm.probAtDraws_of_isJoint` (the one open
  obligation between `IsJoint` and the laws of the record), `RoundForm.toGame_nextWaypointAt` (the
  correspondence at the level of the waypoint chain), `RoundModel.toGame_isRound`.
  `RoundModel.toGame_inRoundDomain` follows from the last.
* Tests by evaluation (`RoundExample`): with one human and with two humans whose actions the
  transition kernel treats differently, the path law of the image under the interpreted joint
  law, read at the state in which play ends, is the image of the step law; so it is for the
  correlated law of Section 3.1 ("both choose alike"), which no product gives; and the rank of
  the image passes the check of the table evaluator.

## Readings and choices

* *Reading* (Section 11.3, question 3, not answered; Section 11.1, item 16, recommended there):
  within a round a human's information state records its own sub-move.  Only the interpretation
  reads it.  `IsRound` asks `hidden` of the movers other than the owner of the sub-move, which
  forms without the record satisfy too.  `RoundModel`, its laws, `IsJoint`, `stepLaw`,
  `prodJoint`, `dropHuman` and the "others" properties do not read it.
* *Choices of Section 11.1 followed as recommended there*: the conditional law at a prefix of mass 0
  is the law of that entry alone (item 4); being a policy at the draws (item 3); equality of laws is
  literal in `IsRound` (item 11); the "others" properties are stated on the joint laws (item 20).
* *Names.*  The specification prints `sig2 F`, `info'` and `subs`; here they are `F.sig`,
  `RoundState.info` and `RoundState.subs`.  The functions of a form that the specification prints
  with the form as first argument (`toGame F`, `IsJoint F ν`, `stepLaw F πr ν`,
  `toInfoPolicy F ν`, `recorded F t`, `ProbAtDraws F ν`) stand in the namespace `RoundForm`.
  `prefixMass`, `coordMass` and `condNext` stand in the namespace `FinDist`.

## Awkward spots

* **States inside a round that no play reaches.**  `EventGameForm.WF` speaks of every state that
  has a charged draw, and the paper's laws speak of the actions of the menus only.  A state
  inside a round therefore has a draw only if it is valid (`RoundForm.validMid`): the recorded
  actions are actions of the menus.  The check costs decidable equality on states and actions.
* **The states of the image cannot be enumerated**, because a state inside a round holds a list
  of actions.  The Boolean checker of well-formedness (`EventGameForm.wfB`) needs an enumeration,
  so the well-formedness of an image comes from `toGame_wf` and not from evaluation.
* **The signature depends on the model**, since the menus are part of the signature.
* **The predicate needs witnesses.**  The start of a round, the robot and the order of the
  sub-moves are not determined by a world model in a way a statement can name, so `IsRound` takes
  the robot, the list of the players of a round and the stage map as arguments.
* **One action type** (plan L3): the actions of the image are a sum type, and the landing kernel
  is zero at the combinations that mix the summands.
* **An interpreted joint law is not a probability at every tuple of information states**, only at
  the draws of the form (Section 3.4).  That it is one there is `ProbAtDraws`.
* **The kernel of the waypoint chain is not computable** as defined (`nextWaypointAt` is a value
  of the reference solver), so the correspondence is tested through the path law, without
  discounting.
-/

namespace SafeAgents

/-! ### The model: the form with the data that the metrics read -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the world model of a model of the Round domain**: its form is the image of the round form,
`M.toRoundForm.toGame`, and its importance Ψ is the model's weight on the states that start a
round.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`: the scalars form a semiring
* `M`: the model of the Round domain

The result is the conjunction of the two equations, both by definition. -/
example [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    M.toWorld.toEventGameForm = M.toRoundForm.toGame ∧
      M.toWorld.importance = M.weight.map RoundState.round :=
  ⟨rfl, rfl⟩

end RoundModel

/-! ### Statements without proof: the map into the domain, and the correspondence -/

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 1.**  The image of a well-formed form is a well-formed event game form.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)

The result is `F.toGame.WF`. -/
theorem toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WF := by
  sorry

/-- **Statement 1, continued.**  Every play ends with a waypoint move.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)

The result is `F.toGame.WaypointBeforeEnd`. -/
theorem toGame_waypointBeforeEnd [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WaypointBeforeEnd := by
  sorry

/-- **The open obligation between `IsJoint` and the laws of the record**
(`notes/model-design.md`, Sections 8.2 and 11.2): at every draw of a human's sub-move the
conditional law of a joint law is a probability.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)
* `ν`: the joint law of the humans' joint action at each state
* `hν`: `ν` is a joint law of the form (`IsJoint`: a probability on joint actions at every state
  that is not terminal)

The result is `F.ProbAtDraws ν`. -/
theorem probAtDraws_of_isJoint [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) {ν : St → FinDist K (List Ah)}
    (hν : F.IsJoint ν) : F.ProbAtDraws ν := by
  sorry

/-- **Statement 4: the correspondence at the level of the waypoint chain** (plan task 3.1, point
(f)).  The robot follows its policy and the humans a joint law.  From the start of a round at a
state that is not terminal, the kernel of the waypoint chain of the image, with the weight of
every move given by a weight function `δ` on laws of waiting times that gives no wait the weight
1, is the weight of the duration 1 times the image of the paper's law of the next state.  The
humans' part `πh` of the profile is not read: the humans are believed players.
In a formula: `N((round s), ·) = 0` if `s` is terminal, else `δ(fixed 1) · (round)_* T(s, πr, ν)`,
with `N` the kernel of the waypoint chain (`nextWaypointAt`) of the image under the weight
`F.toGame.weight δ` and the policy that closes the image with the robot as the own mover
(`closeWith`), and `T` the paper's law of the next state (`stepLaw`).

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)
* `δ`: the weight of a law of waiting time; a move weighs `δ` of the law of its wait
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the policy of each human (not read)
* `ν`: the joint law of the humans' joint action at each state
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `s`: the paper's state at which the round starts

The result is that equation of finite measures on the states of the image. -/
theorem toGame_nextWaypointAt [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist K Ar} (hr : IsPolicy F.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    {ν : St → FinDist K (List Ah)} (hν : F.IsJoint ν) (s : St) :
    F.toGame.nextWaypointAt (F.toGame.weight δ)
        (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
          (F.toInfoPolicy ν)) (RoundState.round s)
      = if F.terminal s then 0
        else δ (WaitLaw.fixed 1) • ((F.stepLaw πr ν s).map RoundState.round).toFinsupp := by
  sorry

end RoundForm

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 3, continued: the image lies in the domain.**  The witnesses are the robot, the
humans in their order and the number of sub-moves made.  Its clause on the laws of the record
needs `RoundForm.probAtDraws_of_isJoint`.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the Round domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `IsRound` of the image (`M.toWorld`, `M.toHumanModel`) with the robot, the humans
in their order and the stage `RoundState.stage`. -/
theorem toGame_isRound [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) :
    IsRound M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      RoundState.stage := by
  sorry

/-- the image of a well-formed model is a member of the Round domain.


* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the Round domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `InRoundDomain M.toWorld M.toHumanModel`. -/
theorem toGame_inRoundDomain [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) : InRoundDomain M.toWorld M.toHumanModel :=
  ⟨_, _, _, M.toGame_isRound hM⟩

end RoundModel

/-! ### Examples -/

namespace RoundExample

/-- two humans who both choose `true` with probability 1/2 and both `false` with probability
1/2 (the example of Section 3.1 of the specification; `true` stands for L).

It has no parameters; the result is a weighted list of the joint actions of the two humans. -/
def bothSame : FinDist ℚ (List Bool) := ⟨[([true, true], 1/2), ([false, false], 1/2)]⟩

/-- two humans who choose unlike: (L, R) or (R, L) with probability 1/2 each.

It has no parameters; the result is a weighted list of the joint actions of the two humans. -/
def bothUnlike : FinDist ℚ (List Bool) := ⟨[([true, false], 1/2), ([false, true], 1/2)]⟩

example : (FinDist.condNext bothSame [] [true, false]).entries = [(true, 1/2), (false, 1/2)] := by
  decide +kernel
example : (FinDist.condNext bothSame [true] [true, false]).entries = [(true, 1), (false, 0)] := by
  decide +kernel
example :
    (FinDist.condNext bothSame [false] [true, false]).entries = [(true, 0), (false, 1)] := by
  decide +kernel

/-- the two laws give the other human the same law: 1/2, 1/2 -/
example : (dropHuman (0 : Fin 2) bothSame).toFinsupp
    = (dropHuman (0 : Fin 2) bothUnlike).toFinsupp := by
  ext l
  simp [dropHuman, bothSame, bothUnlike, FinDist.toFinsupp, FinDist.map, FinDist.expect,
    add_comm]

example (s t : Fin 3) : (countingWeight (K := ℚ) [s, t]).entries = [(s, 1), (t, 1)] := rfl

/-- one robot and one human; from state 0 each chooses a side; state 1 is reached with
probability 2/3 if the sides agree and 1/3 otherwise, state 2 with the rest; 1 and 2 are
terminal.

It has no parameters; the result is a form of the Round domain with one human, the states
`Fin 3`, the actions `Bool` and the scalars ℚ. -/
def form : RoundForm 1 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [ar] then ⟨[(1, 2 / 3), (2, 1 / 3)]⟩ else ⟨[(1, 1 / 3), (2, 2 / 3)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form`.

It has no parameters; the result is the event game form `form.toGame`. -/
def game : EventGameForm form.sig (RoundState (Fin 3) Bool Bool) ℚ :=
  form.toGame

/-- the robot mixes evenly: `false` and `true` with probability 1/2 each at every state.  It has
no parameters; the result is a policy of the robot, `Fin 3 → FinDist ℚ Bool`. -/
def robotPol : Fin 3 → FinDist ℚ Bool := fun _ => ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the human chooses the first side with probability 2/3.  It has no parameters; the result is a
policy for each human, `Fin 1 → Fin 3 → FinDist ℚ Bool`. -/
def humanPol : Fin 1 → Fin 3 → FinDist ℚ Bool := fun _ _ => ⟨[(false, 2 / 3), (true, 1 / 3)]⟩

/-- the paper's law of the next state from state 0: states 1 and 2 with probability 1/2 each.

It has no parameters; the result is that equation of the denotations. -/
theorem stepLaw_zero : (form.stepLaw robotPol (prodJoint humanPol) 0).toFinsupp
    = (⟨[(1, 1 / 2), (2, 1 / 2)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **the map does what statement 4 says, in this example**: the path law of the image from the
start of the round, under the closed policy (the robot follows its policy, the human the
interpreted joint law), read at the state in which play ends, is the image of the paper's law of
the next state (the example has one round, so the play ends at the next waypoint).

It has no parameters; the result is that equation of the denotations. -/
theorem pathLaw_eq_stepLaw :
    ((game.pathLawFrom
        (game.closeWith (fun i => decide (i = RoundMover.robot))
          (form.toProfile robotPol humanPol) (form.toInfoPolicy (prodJoint humanPol)))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form.stepLaw robotPol (prodJoint humanPol) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- every move from the listed states lands later in the list and lowers the rank (the check of
the table evaluator, here a test of the rank of the image).

It has no parameters; the result is that the Boolean check `closedB` returns `true`. -/
theorem game_closed :
    game.closedB
      [.round 0, .mid 0 false [], .mid 0 true [], .mid 0 false [false], .mid 0 false [true],
        .mid 0 true [false], .mid 0 true [true], .round 1, .round 2] = true := by
  decide +kernel

/-- two humans, to test the order of their sub-moves: the transition kernel is not symmetric in
the two humans' actions.

It has no parameters; the result is a form of the Round domain with two humans. -/
def form2 : RoundForm 2 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [true, false] then ⟨[(1, 3 / 4), (2, 1 / 4)]⟩
    else if as = [ar, ar] then ⟨[(1, 1 / 2), (2, 1 / 2)]⟩
    else ⟨[(1, 1 / 5), (2, 4 / 5)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form2`.

It has no parameters; the result is the event game form `form2.toGame`. -/
def game2 : EventGameForm form2.sig (RoundState (Fin 3) Bool Bool) ℚ :=
  form2.toGame

/-- the two humans play differently: human 0 chooses `false` with probability 2/3, human 1 with
probability 1/4.  It has no parameters; the result is a policy for each human. -/
def humanPol2 : Fin 2 → Fin 3 → FinDist ℚ Bool := fun h _ =>
  if h = 0 then ⟨[(false, 2 / 3), (true, 1 / 3)]⟩ else ⟨[(false, 1 / 4), (true, 3 / 4)]⟩

/-- the same comparison with two humans.

It has no parameters; the result is that equation of the denotations. -/
theorem pathLaw_eq_stepLaw2 :
    ((game2.pathLawFrom
        (game2.closeWith (fun i => decide (i = RoundMover.robot))
          (form2.toProfile robotPol humanPol2) (form2.toInfoPolicy (prodJoint humanPol2)))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form2.stepLaw robotPol (prodJoint humanPol2) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- the law of the next state with two humans, as a number: state 1 has probability 37/120.

It has no parameters; the result is that equation of the denotations. -/
theorem stepLaw2_zero : (form2.stepLaw robotPol (prodJoint humanPol2) 0).toFinsupp
    = (⟨[(1, 37 / 120), (2, 83 / 120)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **a correlated joint law**: the two humans choose alike, (L, L) or (R, R) with probability
1/2 each, which no product gives; the path law of the image under the interpreted joint law is
again the image of the step law (the chain rule, in this example).

It has no parameters; the result is that equation of the denotations. -/
theorem pathLaw_eq_stepLaw_bothSame :
    ((game2.pathLawFrom
        (game2.closeWith (fun i => decide (i = RoundMover.robot))
          (form2.toProfile robotPol humanPol2) (form2.toInfoPolicy fun _ => bothSame))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form2.stepLaw robotPol (fun _ => bothSame) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

end RoundExample

end SafeAgents

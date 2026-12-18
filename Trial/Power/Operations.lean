import SafeAgents.Models.Domains.Operations
import Trial.Power.OperationsProdCounter
import Trial.Power.Round

/-!
# Trial: the operations on models that the axioms speak about (plan task 2.1 (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Operations.lean`. What stays here: the examples,
and a statement that is false as stated, with its disproof (Stage 3, plan task 3.8 (b)).

The specification is `notes/model-design.md`, Section 8.4, and Section 6.4 of
`notes/power-axiomatics.md`.  An axiom that applies an operation to a model presupposes that the
operation does not lead out of the domain (plan decision 16 (b)); that it does not is stated here
with each operation, and where it does, that is stated.  No metric and no axiom is here.

Four operations of the printed axioms act on models: adding a goal (I4), adding a human (P4),
adding a final state (T4), and the product (I7), (P8), (T8), (L5).  The others (transfers,
discounting all capabilities alike, prepending, swapping) act on value profiles or value
sequences; whether the realised values are closed under them is a matter of part (e).

## State after step 8 of the batch, and after ruling 39

* **On a `RoundModel`**, in the form of Section 8.4: a believed behaviour is a joint law of the
  humans' joint action, so `addGoal` takes the joint law while the human has the new goal,
  `addHuman` takes the joint laws of the `n + 1` humans, `delay` puts the point mass on one joint
  action at the new state, and the laws of `prod` are products (`prodJointLaw`).
* **On the general layer**: the product of signatures, profiles and event game forms, and the
  statements about the time horizon, are stated with the `IsRound` of step 7.  Step 8 added the
  operations on the record of the other players (`HumanModel`), which replace those on
  `PowerData`: adding a goal, proved not to lead out of the Round domain (`IsRound.addGoal`),
  and the product of two records with the product of two world models.  Since ruling 39 the
  product is formed along a matching of the movers.
* *14 December 2026, ruling 58* (`notes/model-design.md`, Section 6.8): the record has a weight
  for each counted player.  Adding a goal keeps the weights; the product of two records takes
  the weights of the first component (a matched pair stands for one group of humans), and has
  unit weights if the first component has (`HumanModel.prod_unitWeights`, proved).
  `IsRound.addGoal` and `IsRound.prod` prove the new clause `IsRound.unitWeights`; no statement
  changed its form.

## The product along a matching of the movers (ruling 39)

Step 8 defined the product of two signatures with pairs of movers.  Among them were pairs that
own no move, such as the pair of a human of one component and the robot of the other.  The
clause `hidden` of `IsRound` speaks of every mover other than the owner of a sub-move, so also of
these pairs; and where a human's information state records its own sub-move, as it does in the
image `RoundForm.toGame` (`notes/model-design.md`, Section 3.3), the information of such a pair
changed with the sub-move of that human.  So the product of two members was not always a member
(proved for the product of the example with itself in this file as it stood at commit
`51a084c`).  The user decided for the product along a matching (ruling 39, 10 December 2026;
Sections 8.3, 8.4 and 11.1, item 21, of the specification):

* the movers of the product, and their kinds, are those of the first component (`GameSig.prod`);
* a matching is a map `μ` from the movers of the first signature to those of the second, with a
  map `κ` back; the two maps are data, and their relations are the named property
  `GameSig.IsMatching`;
* the information of a mover `i` of the product is the pair of the information of `i` in the
  first component and of `μ i` in the second (`EventGameForm.syncProd`);
* the menu of a move of the product reads the information of the owner of the first event type
  and of its match, so it is the product of the two menus where the owners of the two event
  types are matched; that they are at all simultaneous draws is the named property
  `EventGameForm.OwnersMatch`, which holds in the Round domain if the robot is matched with the
  robot, the humans with the humans in their listed order, and the owners of simultaneous
  chance draws with each other (`IsRound.ownersMatch`).

`IsRound.prod_hidden` proves the clause `hidden` for this product, for an injective `μ` under
which the owners of simultaneous draws are matched, with no hypothesis on what an information
state records; `RoundExample.syncProd_not_hidden_of_not_injective` shows that the clause can fail
where two movers are matched with one.  **`IsRound.prod` is proved**: the product of two members
of the Round domain along a matching that sends the robot to the robot and the humans to the
humans in their listed order, and under which the owners of simultaneous draws are matched, is
a member.  It no longer has the hypothesis that nobody's information state records its own
sub-move, and the images of `toGame` satisfy its hypothesis on the owners
(`RoundForm.toGame_ownersMatch`, with the identity as the matching).  The product of two
`RoundModel`s was never affected: there the humans of both components have the same indices.

## What is here

* **On a `RoundModel`** (the Round domain as a type): `RoundModel.addGoal`, `RoundModel.addHuman` (a
  bystander: the transition kernel does not read its action), `RoundModel.delay` (a state before a
  given state, in no goal: the example in the footnote of (I6)) with `RoundModel.delayPolicy`,
  `RoundModel.prod` with `RoundModel.prodPolicy` and `RoundModel.prodJointLaw`, and
  `RoundForm.HasHorizon` (a time horizon: the number of steps that remain).
* **On the general layer** (the Round domain as a predicate): `GameSig.prod`, `Profile.prod`,
  `EventGameForm.syncProd`, `syncProdStage`, and `EventGameForm.HasHorizon`; for the matching,
  the properties `GameSig.IsMatching` and `EventGameForm.OwnersMatch`; on the record,
  `GoalSet.addGoal` and `HumanModel.addGoal`, and for the product `Meaning.prod`,
  `GoalSet.prod`, `InfoPolicy.prod`, `HumanModel.prod` and `WorldModel.syncProd`.  Adding a
  human and the delay are not written for the predicate: each needs new states for a whole
  round and the event types of the movers as witnesses.
* **Helpers**: `FinDist.prod`, the law of a pair of independent draws, with
  `FinDist.Charges.of_prod`, `FinDist.NonNeg.map`, `FinDist.NonNeg.prod` and
  `FinDist.IsProb.prod` (proved); `RoundMover.atStage`, the mover of the sub-move of a stage in
  an image `toGame`.
* **Statements, proved**: `RoundModel.addGoal_wf` (adding a goal does not lead out of the domain, if
  the new law is a joint law); `RoundModel.addHuman_stepLaw` (the step law reads the actions of the
  old humans only); `RoundModel.addHuman_wf` (adding a human does not lead out of the domain, if
  the new laws are joint laws; step X3 of `notes/phase-a-ptl-findings.md`, moved from this file);
  `RoundModel.delay_form_wf` (a delay keeps the laws of the form);
  `RoundModel.delay_not_wf`: **a delay leads out of the Round domain**, because the new state lies
  in no goal, against coverage (G1); and, on the time horizon, `RoundModel.prod_hasHorizon` (the
  product of two models with horizons has the smaller horizon), `RoundModel.prod_horizon_eq` (equal
  horizons are kept along a play), `RoundModel.prod_terminal_eq` (with equal horizons both
  components stop together), with the helper `RoundModel.prod_jointAction`; and the same for the
  predicate, `IsRound.prod_hasHorizon` and `IsRound.prod_horizon_eq`, with the helpers
  `EventGameForm.syncProd_isMove` (a move of the product is a pair of moves of the components, if
  the owners of simultaneous draws are matched) and `EventGameForm.syncProd_isTerminal`.  On the
  matching: `GameSig.IsMatching.injective`, `GameSig.IsMatching.id`, `IsRound.ownersMatch`,
  `RoundForm.toGame_ownersMatch` (with `RoundForm.toGame_pre_fst`), **`IsRound.prod_hidden`** (the
  clause `hidden` holds for the product along a matching), and **`IsRound.prod`** (the product does
  not lead out of the Round domain), with `IsRound.prod_gameWF` (the laws of the form),
  `IsRound.prod_isPolicyOn` and `IsRound.prod_dataWF` (the laws of the record), and the helpers
  `EventGameForm.syncProd_pre_charges`, `EventGameForm.syncProd_menuAt`, `syncProdStage_of_eq` and
  `syncProdStage_eq_zero`.  On the record: `GoalSet.addGoal_wf` and `HumanModel.addGoal_wf` (the
  laws are kept), `GoalSet.listed_addGoal` and `GoalSet.listed_prod` (listed goal sets stay listed),
  **`IsRound.addGoal`** (adding a reach goal of volume 1 with a believed joint policy that is a
  policy does not lead out of the Round domain), `EventGameForm.liftInfo_syncProd` (the lift of a
  product of joint policies is the product of the lifts), and
  `RoundExample.syncProd_not_hidden_of_not_injective` (see above).
* **A statement that is false as stated** (Stage 3, plan task 3.8 (b)): the statement formerly named
  `IsRound.prod_nextWaypointAt` (independence at the level of the waypoint chain, without
  discounting, over any semiring with a partial order) is the proposition
  `IsRound.ProdNextWaypointAt`, and **`IsRound.not_prodNextWaypointAt` disproves it**: the weight of
  a path of the product multiplies the factors of both components in the order of play, the product
  of the two kernels all factors of the first component before those of the second, and over a
  semiring that is not commutative the two differ. The counter-model is `domRFCounter`
  (`Trial/Power/OperationsProdCounter.lean`), over the 2 × 2 matrices over `ZMod 2`, whose order is
  not compatible with the addition. The repair beside it (ruling 112), the same statement over a
  commutative semiring, is proved: `IsRound.prod_nextWaypointAt_comm`
  (`SafeAgents/Models/Domains/OperationsProd.lean`). `RoundModel.prod_wf` and
  `RoundModel.prod_stepLaw` (independence, for two joint laws) are proved, in
  `SafeAgents/Models/Domains/Operations.lean` (Phase A, step U1), and so is `RoundModel.addHuman_wf`
  (step X3 of `notes/phase-a-ptl-findings.md`).

## The product is a partial operation (question E2)

The user's ruling of 3 December 2026: products are considered only for components with the same
time horizon.  Defined: the synchronous product as printed, in which a pair of goals is attained
where both are attained at the same time.  The definitions are total; the hypothesis that the
horizons agree is carried by the statements that need it and by the axioms (I7), (P8), (T8) and
(L5) of part (e), in the last two of which "one-shot" is horizon 1.  At a pair of states with the
same horizon both components stop together, and a play from such a pair stays among such pairs;
at other pairs the product stops as soon as one component stops, which is immaterial.  Named in
the specification and not defined: the conjunction "each goal attained while it is relevant",
which is not a reach goal; the sequential composition.  No operation is defined for (T4).

## Choices made here that the specification does not fix

* **The weight on the states under the operations** (ruling 25 gives every model a weight):
  adding a goal or a human keeps it; the product has the product of the weights (Section 8.4);
  the new state of a delay gets the weight 1, as under the counting measure.
* **The step law under an added human** is stated for an arbitrary joint law of the `n + 1`
  humans, with the law of the actions of the first `n` humans (`List.take n`) as hypothesis.
  The hypotheses of Section 8.4 on `cond'` and `joint'` ("under each of them the law of the
  actions of the first `n` humans is the old law") are instances of it; they are stated with the
  axiom that needs them (part (e)).
* **Independence under the product** is stated at pairs of states of which neither is terminal:
  `IsJoint` says nothing about a law at a terminal state.
* **The new goal of a record has one new aim label** (`GoalSet.addGoal`): a reach goal aims at
  it once, a sequence goal once for each of its cells, so one believed joint policy serves all
  legs of a new sequence goal.
* **The pair of two sequence goals** (`Meaning.prod`) is the sequence of the pairs of cells, cut
  to the shorter of the two; a pair of goals of different kinds is never attained.  Section 8.4
  speaks of the trajectory goal set of the product, whose goals are sequences of pairs of cells;
  a pair of sequences is one of them only if the two have the same length.
* **The product of two joint policies** (`InfoPolicy.prod`) is empty at the pairs of event types
  whose owners are not matched or are not both believed players.  No draw of a product has such
  a pair where the owners of simultaneous draws are matched, and a law that charged actions
  there could not be a policy on the believed players: the menu of the product is the product of
  the two menus only where the owners are matched.
* **The matching is a pair of maps with a named property**, and not a bijection of the two types
  of movers: a mover of the second component may be matched with nobody, if it is no player.
* **Movers of the kind chance are matched like all others.**  `IsRound` admits several of them in
  one form, so that the owners of simultaneous chance draws are matched is a hypothesis
  (`EventGameForm.OwnersMatch`, or the last hypothesis of `IsRound.ownersMatch`).
* **The own movers and the humans who count, in a product**: a mover is own if it is own in the
  first component and its match is own in the second; a human counts at a pair of states if it
  counts at the first state and its match counts at the second.  In the Round domain, with the
  robots matched and the humans matched in their listed order, these are the robot and the
  listed humans of the first component.

## Awkward spots

* **Every operation changes a type**: the labels become `Option Γ`, `Γ ⊕ Γ'` or pairs, the states
  `Option St` or pairs.  An axiom that compares a model with its image therefore speaks about two
  types, which the abstract objects of part (c) allow.
* **The stage maps are arguments of the product on event game forms.**  A state in which the
  components are at different stages must have no draw, or the laws of the domain would fail
  there; and the stage map of the product needs a value for such states that no round reaches.
* **A pair of event types whose owners are not matched** is an event type of the product all the
  same, owned by the owner of the first.  Its menu reads the wrong information in the second
  component.  Where the owners of simultaneous draws are matched no draw has such a pair.
* **The matching is needed in both directions.**  A joint policy of the second component reads
  the information of its believed players, and the product stores it at the movers of the first
  component; `κ` finds them (`InfoPolicy.prod`, `EventGameForm.liftInfo_syncProd`).
* **The law of the waiting time of a move of the product** is that of the move of the first
  component (`notes/model-design.md`, Section 2.11).  A move of the product is a pair of moves at
  a common stage, and in the Round domain the two laws agree (the duration 1 on the move that ends
  a round, no wait before); outside it the choice is arbitrary.  The type representation has no
  such field.
* **The time horizon in each representation.**  The predicate needs the clause that no play ends
  inside a round (`WaypointBeforeEnd`), which the type has by construction, and its proofs first
  take a move of the product apart into moves of the components.
-/

namespace SafeAgents

/-! ### Moves of the product, and the matching of the owners in the Round domain -/

namespace RoundExample

/-- the map on the movers of the example that sends chance to the human, and every other mover
to itself: the human and chance are matched with one mover.

It has no parameters.  The result is a map `RoundMover 1 → RoundMover 1`, the matching `μ`. -/
def chanceToHuman : RoundMover 1 → RoundMover 1
  | .chance => .human 0
  | i => i

/-- **The clause `hidden` can fail where two movers are matched with one.**  In the product of
the example with itself along `chanceToHuman`, take the pair of the humans' sub-moves.  Chance
is a mover of the product that does not own this move, and its information changes with it: in
the second component it has the information of the human, which records the human's own
sub-move.  So `IsRound.prod_hidden` needs its hypothesis that `μ` is injective.

It has no parameters.  The result: there are a mover `i` and a move `m` of the synchronous
product of `game` with itself along `chanceToHuman` such that `m` is a move, not a waypoint move,
`i` does not own it, and the information of `i` at `m.dst` differs from that at `m.src`. -/
theorem syncProd_not_hidden_of_not_injective :
    ∃ (i : (form.sig.prod form.sig).M)
      (m : Move (form.sig.prod form.sig)
        (RoundState (Fin 3) Bool Bool × RoundState (Fin 3) Bool Bool)),
      (game.syncProd game chanceToHuman RoundState.stage RoundState.stage).IsMove m ∧
        (game.syncProd game chanceToHuman RoundState.stage RoundState.stage).wp m.e m.y = false ∧
        i ≠ (form.sig.prod form.sig).owner m.e ∧
        (game.syncProd game chanceToHuman RoundState.stage RoundState.stage).info i m.dst
          ≠ (game.syncProd game chanceToHuman RoundState.stage RoundState.stage).info i m.src :=
  ⟨RoundMover.chance,
    ⟨(.mid 0 false [], .mid 0 false []), (RoundMover.human 0, RoundMover.human 0),
      (.mid 0 false [], .mid 0 false []), (RoundAct.h false, RoundAct.h false),
      (.mid 0 false [false], .mid 0 false [false])⟩,
    by decide +kernel, by decide +kernel,
    by
      show (RoundMover.chance : RoundMover 1) ≠ RoundMover.human 0
      decide,
    by decide +kernel⟩

end RoundExample

/-- **Independence, for the predicate, over any semiring with an order** (disproved:
`IsRound.not_prodNextWaypointAt`; the statement formerly named `IsRound.prod_nextWaypointAt`,
unchanged): at a pair of states at which rounds start, and under a product of profiles that are
policies, the kernel of the waypoint chain of the product is the product of the two kernels.
With a weight on the moves the kernel of a round of the product is the weight of a duration of 1
times this product (`notes/model-design.md`, Section 2.11).  In a formula:
`N_{1×2}((x₁, x₂), ·) = N₁(x₁, ·) ⊗ N₂(x₂, ·)` with `N` the kernel of the waypoint chain
(`nextWaypointAt`) under the weight 1, the product side under the lift of `π₁.prod π₂`.  The
repair over a commutative semiring is `IsRound.prod_nextWaypointAt_comm` (library).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`: the signatures of the two world models
* `Γ₁`, `Γ₂`: their goal labels, which are also the aims
* `X₁`, `X₂`: their states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W₁`, `W₂`: the two world models
* `H₁`, `H₂`: their records, with goal sets of state-set goals
* `r₁`, `r₂`: the robots
* `humans₁`, `humans₂`: the players of a round of each, in the order of their sub-moves
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state
* `μ`: the matching of the movers of the first with those of the second
* the hypotheses `IsRound W₁ H₁ r₁ humans₁ stage₁` and `IsRound W₂ H₂ r₂ humans₂ stage₂`: both
  are in the Round domain with these witnesses
* the hypothesis `humans₁.length = humans₂.length`: the same number of players in a round
* the hypothesis `OwnersMatch`: the owners of simultaneous draws are matched by `μ`
* `π₁`, `π₂`: the profiles of the two, with the hypotheses that both are policies
* `x₁`, `x₂`: the two states, with the hypotheses that rounds start at both (stage 0)

and says the equation of finite measures on `X₁ × X₂` above. -/
def IsRound.ProdNextWaypointAt : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K] [PartialOrder K]
    {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M},
    IsRound W₁ H₁ r₁ humans₁ stage₁ → IsRound W₂ H₂ r₂ humans₂ stage₂ →
    humans₁.length = humans₂.length →
    W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂ →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy → π₂.IsPolicy →
    ∀ {x₁ : X₁} {x₂ : X₂}, stage₁ x₁ = 0 → stage₂ x₂ = 0 →
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt (fun _ => 1)
        ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift (π₁.prod π₂))
        (x₁, x₂)
      = Meas.bind (W₁.nextWaypointAt (fun _ => 1) (W₁.lift π₁) x₁) fun z₁ =>
          Meas.map (fun z₂ => (z₁, z₂)) (W₂.nextWaypointAt (fun _ => 1) (W₂.lift π₂) x₂)

/-- **Independence of the waypoint chain under the product fails over a semiring that is not
commutative** (ruling 112; plan task 3.8 (b)).  The weight of a path of the product multiplies
the factors of both components in the order of play, stage by stage; the product of the two
kernels multiplies all factors of the first component before those of the second.  The
counter-model (`domRFCounter`, over the 2 × 2 matrices over `ZMod 2`, all of them non-negative):
one round of a robot's move and a chance draw, the product of the model with itself at its start
pair, the first component under a sure action, the second under a mixed one of weights `P` and
`1 + P`, the draw after the action `a` of weights `C` and `1 + C`.  At the pair `(za, zc)` the
left side has the weight `(1 + P) * C`, the right side `C * (1 + P)`, and these differ
(`domRFCounter.noncomm`).  Over a commutative semiring the statement holds:
`IsRound.prod_nextWaypointAt_comm` (`SafeAgents/Models/Domains/OperationsProd.lean`).

It has no parameters; the result is the negation of `IsRound.ProdNextWaypointAt`. -/
theorem IsRound.not_prodNextWaypointAt : ¬ IsRound.ProdNextWaypointAt := by
  intro hall
  have h := congrArg (fun d => d (domRFCounter.St.za, domRFCounter.St.zc))
    (hall (x₁ := domRFCounter.St.x) (x₂ := domRFCounter.St.x) domRFCounter.isRound
      domRFCounter.isRound rfl domRFCounter.ownersMatch domRFCounter.prof_pure_isPolicy
      domRFCounter.prof_mix_isPolicy rfl rfl)
  simp only at h
  rw [domRFCounter.nextWaypointAt_prod_at, domRFCounter.nextWaypointAt_pair_at] at h
  exact domRFCounter.noncomm h

end SafeAgents

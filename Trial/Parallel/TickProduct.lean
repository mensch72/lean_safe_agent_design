import SafeAgents.Models.Domains.Parallel.TickProductProof
import SafeAgents.Models.Domains.Parallel.SyncProductProof
import SafeAgents.Power.Axioms.Domains
import Trial.Parallel.Relations

/-!
# Trial: the parallel products on the Tick domain (plan task 2.20)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/TickProduct.lean`; wave 11 moved the proved
`parA_eventPersistent` to `SafeAgents/Models/Domains/Parallel/TickProductProof.lean`. What stays
here: the theorems whose proofs are left as `sorry`, and the false statements `ParAIsTick`,
`ParAWeakOfPersistent`, `ParADecidedCap` and `ParAPairGe` with their disproofs;
`syncProd_isTick` was moved in wave 11 to
`SafeAgents/Models/Domains/Parallel/SyncProductProof.lean`.

The specification is `notes/tick-domain.md`, Sections 1.3 and 2.6.  The race product `parA`
(`Trial/Parallel/Product.lean`) of two members of the Tick domain, along a matching that sends the
robot to the robot and the counted humans to the counted humans, satisfies the clauses of the
domain with the time `parTime` (the later of the two component times) and the event time of the
winner (`parEventTime`); its start states are the phases `fresh`, `pend₁`, `pend₂`.  Weak coverage
is not kept in general (ruling 59; the example is in `Trial/Power/TickExamples.lean`); under goal
persistence it is kept at the start states where no draw is pending and both components are at
start states, and not at the others.  The synchronous product `syncProd` keeps the clauses with
the first component's clock.

## What is here

* `ParPhase.isStart`, `ParPhase.isFresh`, `parStart`, `parFreshStart`: the start states of the
  product, and those with no pending draw at pairs of component start states.
* `parEventTime`: the event time of the product (the winner's, against the other component's
  time; at a joint event the later of the two).
* `WorldModel.parZ`: the product of two world models with the integer times cast into the scalars.

## Statements

* Proved: `parTime_cast`, `parEventTime_cast` (the times commute with the cast);
  `FinDist.not_charges_zero`, `FinDist.race_charges` (a point of a race is a win or a tie);
  `parPre_charges` (the draws of the product are inside events) and `parA_startStates` (the
  start states of the product are those of `parStart`); `parA_eventPersistent` (persistent goals
  give pair goals that are kept by the events of the product from its start states; proved, in
  `TickProductProof.lean`).
* Proved in wave 11 and moved, with the statement unchanged, to
  `SafeAgents/Models/Domains/Parallel/SyncProductProof.lean`: `syncProd_isTick` (the synchronous
  product, with the first component's clock).
* **False as stated** (ruling 112): the statement formerly named `parA_isTick` (the clauses) is
  the proposition `ParAIsTick`, disproved by `not_parAIsTick` (counter-model in
  `parSGTickCounter`); the repair is `parA_isTick_reach` (proved, in
  `SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean`).
* **False as stated** (ruling 112), wave 11: the statements formerly named
  `parA_weak_of_persistent` (weak coverage at the start states with no pending draw),
  `parA_decided_cap` ((PE2) on the Tick domain) and `parA_pair_ge` ((PE1) on the Tick domain) are
  the propositions `ParAWeakOfPersistent`, `ParADecidedCap` and `ParAPairGe`, disproved by
  `not_parAWeakOfPersistent`, `not_parADecidedCap` and `not_parAPairGe`: a component whose
  sub-move ends at a terminal state stops the product in the middle of its event, and the other
  component can then reach nothing (counter-model in `parSGStuckCounter`, in
  `Trial/Parallel/StuckEvent.lean`).  The repairs, with `WaypointBeforeEnd` for both components,
  are stated without proof: `parA_weak_of_persistent_of_waypointEnd`,
  `parA_decided_cap_of_waypointEnd`, `parA_pair_ge_of_waypointEnd`.
* Stated, without proof: `parA_static_cap` (a component without events).
* *14 December 2026, ruling 58*: `IsTick` has the clause `unitWeights`; the products' records take
  the weights of the first component (`HumanModel.par_unitWeights`, `HumanModel.prod_unitWeights`),
  so `parA_isTick` (now `ParAIsTick`) and `syncProd_isTick` keep their form.

## Findings

* A pair of persistent goals is not persistent in `parA`: inside a joint event the end of the
  first component's part shows that component at its state before the instant, so a move from a
  state in the pair goal can land outside it.  What holds is the weaker `EventPersistent`
  (`parA_eventPersistent`); the counterexample is `TickExample.PersistExample` in
  `Trial/Power/TickExamples.lean`.
* Under goal persistence weak coverage of the components does not give weak coverage at every
  start state of the product: a start state with a pending draw holds a draw of a component, at
  which weak coverage of the component is not asked (`TickExample.PendingExample`); and the start
  states of the product include pairs at which a component is not at a start state.  The
  statement is therefore made at `parFreshStart`.  *14 December 2026*: the readings of products
  on the Tick domain now ask weak coverage there (`TickSit.ParAdm` in
  `Trial/Power/TickReadings.lean`, whose header names the axioms whose scope changed).
* *Wave 11*: the clause `unit` of `IsTick` asks for waits of 0 or 1 units at every move, also at
  states that no start state reaches; at a state of phase `joint₂` whose stored landing of
  component 1 is far ahead of the time of component 1 the move that ends the event lasts longer
  (`not_parAIsTick`).  Along the histories from the start states the stored landing is at most one
  unit ahead, and the clause holds (`parA_unit_of_history`).  The record of the product also
  needs the map back to be a right inverse of the matching, `μ (κ j) = j`: otherwise a mover of
  `S₂` that is not a player can be sent back to a believed human, whose joint policy then has to
  choose for that mover's events (`not_parAIsSemiMarkov` in the trial of the SemiMarkov domain).
* `syncProd_isTick` needs no hypothesis on the horizons: the first component's clock gives the
  clauses at every pair.  Equal horizons are what makes the product keep the second component's
  time.

## Choices to revisit

* The event time of a product pre-event state outside a joint event is the winner's event time
  against the other component's time (`max`), so that a component that is behind in time moves
  in no time of the product.
* `parFreshStart` asks the components to be at start states; a reading at the states reachable
  from the weight's support would avoid the unreachable pairs.
* The record of the synchronous product has the start states of both components and the first
  component's time and event times.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

/-! ### The race product of two members -/

section Race

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **The race product does not lead out of the clauses of the Tick domain** (disproved:
`not_parAIsTick`; the statement formerly named `parA_isTick`, unchanged; the repair, with the map
back a right inverse of the matching and the waits of 0 or 1 units along the histories from the
start states, is `parA_isTick_reach`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* the hypotheses `IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁`, `IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂`:
  the components are members of the Tick domain with these times
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched`: every owner of a draw of `W₂` is matched back to itself
* the hypothesis `μ r₁ = r₂`: the robot is sent to the robot
* the hypothesis `humans₁.map μ = humans₂`: the counted humans are sent to the counted humans in
  their order

and says `IsTick` of the product world model `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂` and record
`HumanModel.par μ κ H₁ H₂`, with robot `r₁`, counted humans `humans₁`, start states `parStart`, time
`parTime t₁ t₂` and event time `parEventTime t₁ τ₁ t₂ τ₂`. -/
def ParAIsTick : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    IsTick (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart
      (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂)

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states.  At a start state with a pending draw it can fail
(`TickExample.PendingExample`). Disproved: `not_parAWeakOfPersistent`, with a component that ends a
play in the middle of an event: the product is then terminal there and the other component never
moves again (counter-model in `Trial/Parallel/StuckEvent.lean`); the statement formerly named
`parA_weak_of_persistent`, unchanged; the repair, with every play of both components ending with a
waypoint move, is `parA_weak_of_persistent_of_waypointEnd`, open.

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

and says the original's result: `WeakCoverage` of the product `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂`, the
record `HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the
start states `parFreshStart start₁ start₂`. -/
def ParAWeakOfPersistent : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → GoalsPersistent W₁ H₁ humans₁ → GoalsPersistent W₂ H₂ humans₂ →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy → π₂.IsPolicy →
    WeakCoverage W₁ H₁ π₁ humans₁ start₁ → WeakCoverage W₂ H₂ π₂ humans₂ start₂ →
    WeakCoverage (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂)

/-- **weak coverage of the product under goal persistence**, at the start states with no pending
draw and both components at start states.  At a start state with a pending draw it can fail
(`TickExample.PendingExample`). Repaired: every play of both components ends with a waypoint move
(the repair of `ParAWeakOfPersistent`).

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `hp₁`, `hp₂`: the goals of the counted humans are persistent in each component
  (`GoalsPersistent`)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `hw₁`, `hw₂`: weak coverage of each component at its start states under its profile
  (`WeakCoverage`)

The result is `WeakCoverage` of the product `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (open, `sorry`). -/
theorem parA_weak_of_persistent_of_waypointEnd (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) := by
  sorry

/-- **a component without events**: if component 2 is at a terminal state, not later than
component 1, the capability of a pair goal is component 1's capability times the indicator of
component 2's state in its part, for every weight of the laws of waiting times (disproved:
`not_parAStaticCap`, with a goal of component 1 outside the human's goal set, whose believed policy
leaves the menu; counter-model in `Trial/Parallel/OffMenu.lean`; the statement formerly named
`parA_static_cap`, unchanged; the repair, with the goal in the goal set, is
`parA_static_cap_of_carrier`, proved in `SafeAgents/Power/Axioms/ParStaticCap.lean`).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times (any)
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `x₂`: the state of component 2
* `hx₂`: `x₂` is terminal in `W₂`
* `ht`: component 2 is not later than component 1, `t₂ x₂ ≤ t₁ x₁`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`,
with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and the
continuation value 0. -/
def ParAStaticCap : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K) {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ (x₁ : X₁) {x₂ : X₂}, W₂.isTerminal x₂ = true → t₂ x₂ ≤ t₁ x₁ →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0)

/-- **(PE2) on the Tick domain**: if component 2 is decided at once at `r` (its draws there have
duration 0) and the next event of component 1 has duration 1, at the same time, the capabilities
multiply, for every weight that gives the duration 0 the factor 1 (disproved: `not_parADecidedCap`,
with a component that ends a play in the middle of an event: the product is then terminal there and
the other component never moves again (counter-model in `Trial/Parallel/StuckEvent.lean`); the
statement formerly named `parA_decided_cap`, unchanged; the repair, with every play of both
components ending with a waypoint move, is `ParADecidedCapOfWaypointEnd` (formerly
`parA_decided_cap_of_waypointEnd`), itself false; it is repaired further by
`parA_decided_cap_of_carrier`, open).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + 1`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ
h)^g₂(r)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and
the continuation value 0. -/
def ParADecidedCap : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ (WaitLaw.fixed 0) = 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ {x₁ : X₁} {r : X₂}, W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r →
    (∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + 1) →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r

/-- **(PE2) on the Tick domain**: if component 2 is decided at once at `r` (its draws there have
duration 0) and the next event of component 1 has duration 1, at the same time, the capabilities
multiply, for every weight that gives the duration 0 the factor 1, repaired: every play of both
components ends with a waypoint move (the repair of `ParADecidedCap`; disproved:
`not_parADecidedCapOfWaypointEnd`, with a goal of component 1 outside the human's goal set, whose
believed policy leaves the menu: the component weighs that move by its own wait, the product by the
difference of the times; counter-model in `Trial/Parallel/OffMenu.lean`; the statement formerly
named `parA_decided_cap_of_waypointEnd`, unchanged; the repair, with both goals in the goal sets, is
`parA_decided_cap_of_carrier`, open)

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + 1`

and says the original's result: the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ
h)^g₂(r)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and
the continuation value 0. -/
def ParADecidedCapOfWaypointEnd : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    W₁.toEventGameForm.WaypointBeforeEnd → W₂.toEventGameForm.WaypointBeforeEnd →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ (WaitLaw.fixed 0) = 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}, (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    ∀ {x₁ : X₁} {r : X₂}, W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r →
    (∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + 1) →
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r

/-- **(PE2) on the Tick domain**: if component 2 is decided at once at `r` (its draws there have
duration 0) and the next event of component 1 has duration 1, at the same time, the capabilities
multiply, for every weight that gives the duration 0 the factor 1, repaired twice: every play of
both components ends with a waypoint move, and both goals are in the goal sets (the repair of
`ParADecidedCapOfWaypointEnd`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδ0`: `δ` gives the duration 0 the factor 1, `δ (WaitLaw.fixed 0) = 1`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₂`: the target states of `g₂`
* `htg`: the goal `g₂` of `μ h` means reaching `tg₂` (`Meaning.reach`)
* `x₁`: the state of component 1
* `r`: the state of component 2 at which it is decided
* `hr₂`: `W₂` is decided at once at `r` for `tg₂`, with `r` as the only instant state
  (`DecidedAtOnce`)
* `hr0`: every pre-event draw `(e, y)` charged by `W₂.pre r` has the event time `τ₂ y = t₂ r`
  (duration 0)
* `hx`: the two components are at the same time, `t₁ x₁ = t₂ r`
* `hx₁`: every pre-event draw `(e, y)` charged by `W₁.pre x₁` has the event time
  `τ₁ y = t₁ x₁ + 1`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ h)^g₂(r)`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_decided_cap_of_carrier (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδ0 : δ (WaitLaw.fixed 0) = 1) {h : S₁.M} (hmem : h ∈ humans₁)
    (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) {x₁ : X₁} {r : X₂}
    (hr₂ : W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r)
    (hr0 : ∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + 1)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r := by
  sorry

/-- **(PE1) on the Tick domain**: for persistent goals, from a pair of states at the same time, the
capability of the pair goal is at least the product of the capabilities, for every weight that gives
no wait and the duration 0 the factor 1 and the duration 1 a factor in `[0, 1]` (the weight γ^d of
formula (1) in time) (disproved: `not_parAPairGe`, with a component that ends a play in the middle
of an event: the product is then terminal there and the other component never moves again
(counter-model in `Trial/Parallel/StuckEvent.lean`); the statement formerly named `parA_pair_ge`,
unchanged; the repair, with every play of both components ending with a waypoint move, is
`ParAPairGeOfWaypointEnd` (formerly `parA_pair_ge_of_waypointEnd`), itself false; it is repaired
further by `parA_pair_ge_of_carrier`, open).

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδn`: `δ` gives no wait the factor 1, `δ WaitLaw.none = 1`
* `hδ0`: `δ` gives the duration 0 the factor 1
* `hγ0`, `hγ1`: the factor of the duration 1 is in `[0, 1]`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`

and says the original's result: the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂,
fresh)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and the
continuation value 0. -/
def ParAPairGe : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ WaitLaw.none = 1 → δ (WaitLaw.fixed 0) = 1 →
    0 ≤ δ (WaitLaw.fixed 1) → δ (WaitLaw.fixed 1) ≤ 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool},
    (H₁.goals h).meaning g₁ = Meaning.reach tg₁ →
    (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    W₁.toEventGameForm.Persistent tg₁ → W₂.toEventGameForm.Persistent tg₂ →
    ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ →
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)

/-- **(PE1) on the Tick domain**: for persistent goals, from a pair of states at the same time, the
capability of the pair goal is at least the product of the capabilities, for every weight that gives
no wait and the duration 0 the factor 1 and the duration 1 a factor in `[0, 1]` (the weight γ^d of
formula (1) in time), repaired: every play of both components ends with a waypoint move (the repair
of `ParAPairGe`; disproved: `not_parAPairGeOfWaypointEnd`, with a goal of component 1 outside the
human's goal set, whose believed policy leaves the menu: the component weighs that move by its own
wait, the product by the difference of the times; counter-model in `Trial/Parallel/OffMenu.lean`;
the statement formerly named `parA_pair_ge_of_waypointEnd`, unchanged; the repair, with both goals
in the goal sets, is `parA_pair_ge_of_carrier`, open)

It has no parameters.  The result is the proposition that quantifies over the original's arguments,
in its order, with these roles (named as in the original):

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδn`: `δ` gives no wait the factor 1, `δ WaitLaw.none = 1`
* `hδ0`: `δ` gives the duration 0 the factor 1
* `hγ0`, `hγ1`: the factor of the duration 1 is in `[0, 1]`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`

and says the original's result: the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂,
fresh)`, with `C` the capability `HumanModel.cap` under the weights `weight δ` of the moves and the
continuation value 0. -/
def ParAPairGeOfWaypointEnd : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {start₁ : X₁ → Bool} {start₂ : X₂ → Bool}
    {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M},
    IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁ → IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂ →
    GameSig.IsMatching S₁ S₂ μ κ → W₂.toEventGameForm.ParMatched μ κ → μ r₁ = r₂ →
    humans₁.map μ = humans₂ →
    W₁.toEventGameForm.WaypointBeforeEnd → W₂.toEventGameForm.WaypointBeforeEnd →
    ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ (δ : WaitLaw K → K), δ WaitLaw.none = 1 → δ (WaitLaw.fixed 0) = 1 →
    0 ≤ δ (WaitLaw.fixed 1) → δ (WaitLaw.fixed 1) ≤ 1 → ∀ {h : S₁.M}, h ∈ humans₁ →
    ∀ (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool},
    (H₁.goals h).meaning g₁ = Meaning.reach tg₁ →
    (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂ →
    W₁.toEventGameForm.Persistent tg₁ → W₂.toEventGameForm.Persistent tg₂ →
    ∀ {x₁ : X₁} {x₂ : X₂}, t₁ x₁ = t₂ x₂ →
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)

/-- **(PE1) on the Tick domain**: for persistent goals, from a pair of states at the same time, the
capability of the pair goal is at least the product of the capabilities, for every weight that gives
no wait and the duration 0 the factor 1 and the duration 1 a factor in `[0, 1]` (the weight γ^d of
formula (1) in time), repaired twice: every play of both components ends with a waypoint move, and
both goals are in the goal sets (the repair of `ParAPairGeOfWaypointEnd`)

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, integers (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the times and event times of component 2, integers (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hwe₁`, `hwe₂`: every play of each component ends with a waypoint move
  (`WaypointBeforeEnd` of its form)
* `π₁`, `π₂`: the own profiles of the two components
* `hπ₁`, `hπ₂`: they are policies (`Profile.IsPolicy`)
* `δ`: the weight of each law of waiting times
* `hδn`: `δ` gives no wait the factor 1, `δ WaitLaw.none = 1`
* `hδ0`: `δ` gives the duration 0 the factor 1
* `hγ0`, `hγ1`: the factor of the duration 1 is in `[0, 1]`
* `h`: the human
* `hmem`: `h` is counted, `h ∈ humans₁`
* `g₁`, `g₂`: the goal labels of `h` in component 1 and of `μ h` in component 2; the pair goal is
  `(g₁, g₂)`
* `tg₁`, `tg₂`: the target states of `g₁` and of `g₂`
* `htg₁`, `htg₂`: `g₁` of `h` means reaching `tg₁`, `g₂` of `μ h` means reaching `tg₂`
* `hp₁`, `hp₂`: `tg₁` is persistent in `W₁`, `tg₂` in `W₂` (`Persistent`)
* `x₁`, `x₂`: the states of the two components
* `hx`: they are at the same time, `t₁ x₁ = t₂ x₂`
* `hg₁`: the goal `g₁` is in the goal set of `h` in component 1 (`carrier`)
* `hg₂`: the goal `g₂` is in the goal set of `μ h` in component 2 (`carrier`)

The result is the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂, fresh)`, with `C`
the capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value
0 (open, `sorry`). -/
theorem parA_pair_ge_of_carrier (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hwe₁ : W₁.toEventGameForm.WaypointBeforeEnd) (hwe₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδn : δ WaitLaw.none = 1) (hδ0 : δ (WaitLaw.fixed 0) = 1)
    (hγ0 : 0 ≤ δ (WaitLaw.fixed 1)) (hγ1 : δ (WaitLaw.fixed 1) ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂)
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh) := by
  sorry

end Race

/-! ### The counter-model to `ParAIsTick` -/

namespace parSGTickCounter

/-- **The movers of the counter-model**: the robot and chance.

The result is the type of the two movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot, the modeller's own mover -/
  | robot
  /-- chance, which owns the event -/
  | chance
  deriving DecidableEq

/-- **The states of the counter-model**: `o` and `n`, two terminal states two units of time
apart; `a`, where the one event starts; `b`, where it lands.

The result is the type of the four states; its constructors are below. -/
inductive St : Type
  /-- a terminal state at time 0 -/
  | o
  /-- a terminal state at time 2 -/
  | n
  /-- the state where the event starts, at time 0 -/
  | a
  /-- the landing state of the event, at time 0 -/
  | b
  deriving DecidableEq

/-- **The signature of the counter-model**: the movers `Mv`, one event type, one belief and one
action; the event is owned by chance; the menu is `[()]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | .robot => Kind.player
  owner := fun _ => Mv.chance
  menu := fun _ _ => [()]

/-- **The world model of the counter-model**: at `a` the event starts surely and lands at `b`
with the fixed wait 0; every other state is terminal; every move is a waypoint; the rank is 1 at
`a` and 0 elsewhere.

It has no parameters; the result is the world model over ℚ. -/
def world : WorldModel sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .a => FinDist.pure ((), St.a)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .a => FinDist.pure St.b
    | _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun
    | .a => 1
    | _ => 0
  importance := FinDist.zero

/-- **The record of the counter-model**: the robot is the own mover, nobody counts, the goal
sets are empty, no believed behaviour is charged, every weight is 1.

It has no parameters; the result is the record over ℚ. -/
def record : HumanModel sig (GoalSet Unit Unit St ℚ) Unit St ℚ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The integer times of the counter-model**: 2 at `n`, 0 elsewhere.

* `s`: the state

The result is the time at `s`. -/
def time (s : St) : ℤ :=
  match s with
  | .n => 2
  | _ => 0

/-- The moves of the counter-model: the one move from `a` to `b`.

* `m`: the move

The result is that `m` is a move of `world` exactly when it is that move. -/
private theorem isMove_iff (m : Move sig St) :
    world.IsMove m ↔ m = ⟨St.a, (), St.a, (), St.b⟩ := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases act
  cases src <;> cases y <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig]

/-- The draws of the counter-model: the one draw `((), a)` at `a`.

* `s`: the state
* `p`: the draw

The result is that the law of the draws at `s` charges `p` exactly when `s = a` and
`p = ((), a)`. -/
private theorem pre_charges_iff (s : St) (p : Unit × St) :
    (world.pre s).Charges p ↔ s = St.a ∧ p = ((), St.a) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [world, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- The event game form of the counter-model is well formed.

It has no parameters; the result is `world.toEventGameForm.WF`. -/
private theorem gameWF : world.toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero, FinDist.pure] at hp
    subst hp
    norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff s p).1 hp
    exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rw [(isMove_iff m).1 hm]
    simp [world]
  hold_wf := by
    intro m _
    simp [world, WaitWF.WF, WaitLaw.WF, WaitLaw.fixed, FinDist.IsProb, FinDist.NonNeg,
      FinDist.mass, FinDist.pure, FinDist.Charges, WaitPiece.WF]

/-- The record of the counter-model is well formed.

It has no parameters; the result is `record.WF world.toEventGameForm GoalSet.toGoalFamily`. -/
private theorem recordWF : record.WF world.toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by intro _ i hi; simp [record] at hi
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by intro _ _ hh; simp [record] at hh

/-- The counter-model is a member of the Tick domain, with every state a start state, the times
`time` and the event times 0.

It has no parameters; the result is `IsTick world record Mv.robot [] (fun _ => true) time 0`. -/
private theorem isTick : IsTick world record Mv.robot [] (fun _ => true) time fun _ => 0 where
  gameWF := gameWF
  dataWF := ⟨recordWF, fun _ hh => absurd hh List.not_mem_nil⟩
  flat := by intro _ h hh; simp [record] at hh
  unitWeights := by intro _ _ _; rfl
  robot := by intro i; cases i <;> simp [record]
  relevant_eq := by intro _; rfl
  listed := by intro _ hh; exact absurd hh List.not_mem_nil
  reach := by intro _ hh; exact absurd hh List.not_mem_nil
  starts := ⟨fun _ _ _ => rfl, fun m _ hw => by simp [world] at hw⟩
  time := by
    intro m hm
    rw [(isMove_iff m).1 hm]
    refine ⟨fun _ => ?_, fun hw => by simp [world] at hw⟩
    simp [world, time]
  unit := by
    intro m hm _
    rw [(isMove_iff m).1 hm]
    left
    rfl
  sub := by intro m _ hw; simp [world] at hw
  events := by
    refine ⟨fun m hm _ => ?_, fun m _ hw => by simp [world] at hw, fun s p hp => ?_⟩
    · rw [(isMove_iff m).1 hm]
      rfl
    · obtain ⟨rfl, rfl⟩ := (pre_charges_iff s p).1 hp
      simp [time]

/-- **The move of the product that breaks the clause on the waits**: from the state
`(o, a, joint₂ n)`, in component 2's part of a joint event whose stored landing of component 1
is `n`, two units of time after `o`, component 2's event ends and the product lands at
`(n, b, fresh)`.

It has no parameters; the result is that this is a move of the product of `world` with itself. -/
private theorem badMove :
    (world.parZ world id id time (fun _ => 0) time fun _ => 0).IsMove
      ⟨(St.o, St.a, .joint₂ St.n), Sum.inr (), (St.o, St.a, .joint₂ St.n), Sum.inr (),
        (St.n, St.b, .fresh)⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · show (EventGameForm.parPre world.toEventGameForm world.toEventGameForm _ _ _
      (St.o, St.a, .joint₂ St.n)).Charges _
    simp only [EventGameForm.parPre, world, time, FinDist.Charges, FinDist.map, FinDist.pure]
    exact ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
  · exact List.mem_singleton.2 rfl
  · show (EventGameForm.parLand world.toEventGameForm world.toEventGameForm (Sum.inr ())
      (St.o, St.a, .joint₂ St.n) (Sum.inr ())).Charges _
    simp [EventGameForm.parLand, world, FinDist.Charges, FinDist.map, FinDist.pure]

end parSGTickCounter

open parSGTickCounter in
/-- **`ParAIsTick` is false**: the product of the counter-model `parSGTickCounter.world` with
itself (a member of the Tick domain with one event, of duration 0) has a move that ends an event
and lasts two units of time, from a state of phase `joint₂` that no start state reaches, whose
stored landing `n` of component 1 is two units after the state `o` shown.  The clause `unit` of
`IsTick` fails there (ruling 112).  A second gap is closed by the hypothesis `μ (κ j) = j`: see
`not_parAIsSemiMarkov` in the trial of the products on the SemiMarkov domain.  The repair is
`parA_isTick_reach` (`SafeAgents/Models/Domains/Parallel/SemiMarkovProductProof.lean`): the
clauses of `IsTick` except `unit`, which holds along the histories from the start states.

It has no parameters; the result is `¬ ParAIsTick`. -/
theorem not_parAIsTick : ¬ ParAIsTick := by
  intro h
  have hP := h (K := ℚ) (W₁ := world) (W₂ := world) (H₁ := record) (H₂ := record) (μ := id)
    (κ := id) isTick isTick ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ (fun _ _ _ => rfl) rfl
    rfl
  have hu := hP.unit _ badMove rfl
  simp [parTime, time] at hu

/-! ### The disproofs: a component that stops in the middle of an event -/

open parSGStuckCounter in
/-- **`ParAWeakOfPersistent` is false**: the counter-model `parSGStuckCounter` of
`Trial/Parallel/StuckEvent.lean`, with integer times: component 1 (`world true 1`, start states
all states, the goal `s₁`) and component 2 (`world false 0`, start state `s₀`, the goal of all
states) are members of the Tick domain with persistent goals and weak coverage under `π₀`; in their
product component 2 wins the race at `(s₀, s₀, fresh)` and stops in the middle of its event, where
the product is terminal, so the pair goal has the capability 0 there (ruling 112).  The repair is
`parA_weak_of_persistent_of_waypointEnd` (open).

It has no parameters; the result is `¬ ParAWeakOfPersistent`. -/
theorem not_parAWeakOfPersistent : ¬ ParAWeakOfPersistent := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal)
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true) isMatching
    (fun _ _ _ => rfl) rfl rfl goalsPersistent goalsPersistent_true π₀_isPolicy π₀_isPolicy
    weakCoverage weakCoverage_true
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, -, hpos⟩ := h' Mv.human (List.mem_singleton.2 rfl) (St.s₀, St.s₀, .fresh) rfl
  have hL := prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) (fun _ => 1)
    (fun x => goal x.1 && true) rfl
  exact lt_irrefl _ (hpos.trans_eq hL)

open parSGStuckCounter in
/-- **`ParADecidedCap` is false**: in the counter-model of `not_parAWeakOfPersistent`, component 2
is decided at once at `s₀` with a draw of duration 0, and the next event of component 1 has the
duration 1; with the weight 1 of every move the pair's capability at `(s₀, s₀, fresh)` is 0, the
product of the components' is 1 (ruling 112).  The repair is `ParADecidedCapOfWaypointEnd` (formerly
`parA_decided_cap_of_waypointEnd`), itself false; it is repaired further by
`parA_decided_cap_of_carrier` (open).

It has no parameters; the result is `¬ ParADecidedCap`. -/
theorem not_parADecidedCap : ¬ ParADecidedCap := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal)
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true) isMatching
    (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy (fun _ => 1) rfl
    (List.mem_singleton.2 rfl) () () rfl (x₁ := St.s₀) decided (fun _ _ => rfl) rfl
    (fun _ _ => rfl)
  have hL := prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) (fun _ => 1)
    (fun x => goal x.1 && true) rfl
  have hR : (record goal).cap (world true 1).toEventGameForm ((world true 1).weight fun _ => 1)
      π₀ Mv.human (fun _ _ => 0) () St.s₀ * (record fun _ => true).cap
        (world false 0).toEventGameForm ((world false 0).weight fun _ => 1) π₀ (id Mv.human)
        (fun _ _ => 0) () St.s₀ = 1 := by
    rw [world_cap, world_cap_true]
    simp [EventGameForm.weight]
  exact zero_ne_one (hL.symm.trans (h'.trans hR))

open parSGStuckCounter in
/-- **`ParAPairGe` is false**: in the counter-model of `not_parAWeakOfPersistent`, with the weight
1 of every move and the persistent targets `s₁` and all states, the components' capabilities at
`s₀` are 1 and 1, the pair's at `(s₀, s₀, fresh)` is 0 (ruling 112).  The repair is
`ParAPairGeOfWaypointEnd` (formerly `parA_pair_ge_of_waypointEnd`), itself false; it is repaired
further by `parA_pair_ge_of_carrier` (open).

It has no parameters; the result is `¬ ParAPairGe`. -/
theorem not_parAPairGe : ¬ ParAPairGe := by
  intro h
  have hτ : (fun _ => ((0 : ℤ) : ℝ)) St.s₀ < (fun _ => ((1 : ℤ) : ℝ)) St.s₀ := by norm_num
  have h' := h (isTick true 1 (by norm_num) le_rfl (by simp) goal)
    (isTick false 0 le_rfl (by norm_num) (fun _ => rfl) fun _ => true) isMatching
    (fun _ _ _ => rfl) rfl rfl π₀_isPolicy π₀_isPolicy (fun _ => 1) rfl rfl zero_le_one le_rfl
    (List.mem_singleton.2 rfl) () () rfl rfl (goal_persistent true 1) (true_persistent false 0)
    (x₁ := St.s₀) (x₂ := St.s₀) rfl
  have hL := prod_gac_zero (eventTimes true 1 (by norm_num)) (eventTimes false 0 le_rfl) hτ
    (prod_aimed_onMenu _ _ _ _ goal (fun _ => true) Mv.human ((), ())) (fun _ => 1)
    (fun x => goal x.1 && true) rfl
  have hR : (record goal).cap (world true 1).toEventGameForm ((world true 1).weight fun _ => 1)
      π₀ Mv.human (fun _ _ => 0) () St.s₀ * (record fun _ => true).cap
        (world false 0).toEventGameForm ((world false 0).weight fun _ => 1) π₀ (id Mv.human)
        (fun _ _ => 0) () St.s₀ = 1 := by
    rw [world_cap, world_cap_true]
    simp [EventGameForm.weight]
  have := (hR.symm.trans_le h').trans_eq hL
  norm_num at this

end SafeAgents

import SafeAgents.Models.Domains.Parallel.TickProduct
import SafeAgents.Power.Axioms.Domains
import Trial.Parallel.Relations

/-!
# Trial: the parallel products on the Tick domain (plan task 2.20)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/TickProduct.lean`. What stays here: the
theorems whose proofs are left as `sorry`.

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
  start states of the product are those of `parStart`).
* Stated, without proof: `parA_isTick` (the clauses), `parA_eventPersistent` (persistent goals give
  pair goals that are kept by the events of the product from its start states),
  `parA_weak_of_persistent` (weak coverage at the start states with no pending draw),
  `parA_static_cap` (a component without events), `parA_decided_cap` ((PE2) on the Tick domain),
  `parA_pair_ge` ((PE1) on the Tick domain), `syncProd_isTick`.
* *14 December 2026, ruling 58*: `IsTick` has the clause `unitWeights`; the products' records take
  the weights of the first component (`HumanModel.par_unitWeights`, `HumanModel.prod_unitWeights`),
  so `parA_isTick` and `syncProd_isTick` keep their form.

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

/-! ### Goal persistence in the race product -/

namespace EventGameForm

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {fixed : K → D} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

/-- **pair goals of persistent goals are kept by the events of the product** from its start
states.  They are not persistent in the strong sense (`TickExample.PersistExample`): inside a
joint event the first component is shown at its state before the instant.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared (the race)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the forms of the two components
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `g₁`, `g₂`: the goals of the two components, sets of states as indicators
* `hp₁`, `hp₂`: `g₁` is persistent in `G₁`, `g₂` in `G₂` (`Persistent`)

The result is `EventPersistent parStart (fun x => g₁ x.1 && g₂ x.2.1)` for the form
`G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂` (open, `sorry`). -/
theorem parA_eventPersistent (hm : ParMatched G₂ μ κ) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).EventPersistent parStart
      (fun x => g₁ x.1 && g₂ x.2.1) := by
  sorry

end EventGameForm

/-! ### The race product of two members -/

section Race

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **the race product does not lead out of the clauses of the Tick domain**, along a matching
that sends the robot to the robot and the counted humans to the counted humans in their order,
with the time `parTime`, the event time `parEventTime` and the start states `parStart`.  No
hypothesis on the horizons.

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

The result is `IsTick` of the product world model `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂` and record
`HumanModel.par μ κ H₁ H₂`, with robot `r₁`, counted humans `humans₁`, start states `parStart`, time
`parTime t₁ t₂` and event time `parEventTime t₁ τ₁ t₂ τ₂` (open, `sorry`). -/
theorem parA_isTick (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂) :
    IsTick (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart
      (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂) := by
  sorry

/-- **weak coverage of the product under goal persistence**, at the start states with no
pending draw and both components at start states.  At a start state with a pending draw it can
fail (`TickExample.PendingExample`).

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

The result is `WeakCoverage` of the product `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂`, the record
`HumanModel.par μ κ H₁ H₂` and the profile `Profile.par S₁ S₂ κ π₁ π₂` for `humans₁` at the start
states `parFreshStart start₁ start₂` (open, `sorry`). -/
theorem parA_weak_of_persistent (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hp₁ : GoalsPersistent W₁ H₁ humans₁) (hp₂ : GoalsPersistent W₂ H₂ humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (hw₁ : WeakCoverage W₁ H₁ π₁ humans₁ start₁) (hw₂ : WeakCoverage W₂ H₂ π₂ humans₂ start₂) :
    WeakCoverage (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) humans₁ (parFreshStart start₁ start₂) := by
  sorry

/-- **a component without events**: if component 2 is at a terminal state, not later than
component 1, the capability of a pair goal is component 1's capability times the indicator of
component 2's state in its part, for every weight of the laws of waiting times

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

The result is the equation `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · [tg₂ x₂]`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_static_cap (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) {h : S₁.M} (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) (x₁ : X₁) {x₂ : X₂}
    (hx₂ : W₂.isTerminal x₂ = true) (ht : t₂ x₂ ≤ t₁ x₁) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        (if tg₂ x₂ then 1 else 0) := by
  sorry

/-- **(PE2) on the Tick domain**: if component 2 is decided at once at `r` (its draws there have
duration 0) and the next event of component 1 has duration 1, at the same time, the capabilities
multiply, for every weight that gives the duration 0 the factor 1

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

The result is the equation `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_(μ h)^g₂(r)`, with `C` the
capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value 0
(open, `sorry`). -/
theorem parA_decided_cap (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδ0 : δ (WaitLaw.fixed 0) = 1) {h : S₁.M} (hmem : h ∈ humans₁)
    (g₁ : Γ₁) (g₂ : Γ₂) {tg₂ : X₂ → Bool}
    (htg : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂) {x₁ : X₁} {r : X₂}
    (hr₂ : W₂.toEventGameForm.DecidedAtOnce (fun x => decide (x = r)) tg₂ r)
    (hr0 : ∀ p, (W₂.pre r).Charges p → τ₂ p.2 = t₂ r) (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (W₁.pre x₁).Charges p → τ₁ p.2 = t₁ x₁ + 1) :
    (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, r, .fresh)
      = H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ r := by
  sorry

/-- **(PE1) on the Tick domain**: for persistent goals, from a pair of states at the same time,
the capability of the pair goal is at least the product of the capabilities, for every weight
that gives no wait and the duration 0 the factor 1 and the duration 1 a factor in `[0, 1]` (the
weight γ^d of formula (1) in time)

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

The result is the inequality `C_h^g₁(x₁) · C_(μ h)^g₂(x₂) ≤ C_h^(g₁, g₂)(x₁, x₂, fresh)`, with `C`
the capability `HumanModel.cap` under the weights `weight δ` of the moves and the continuation value
0 (open, `sorry`). -/
theorem parA_pair_ge (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    (δ : WaitLaw K → K) (hδn : δ WaitLaw.none = 1) (hδ0 : δ (WaitLaw.fixed 0) = 1)
    (hγ0 : 0 ≤ δ (WaitLaw.fixed 1)) (hγ1 : δ (WaitLaw.fixed 1) ≤ 1) {h : S₁.M}
    (hmem : h ∈ humans₁) (g₁ : Γ₁) (g₂ : Γ₂) {tg₁ : X₁ → Bool} {tg₂ : X₂ → Bool}
    (htg₁ : (H₁.goals h).meaning g₁ = Meaning.reach tg₁)
    (htg₂ : (H₂.goals (μ h)).meaning g₂ = Meaning.reach tg₂)
    (hp₁ : W₁.toEventGameForm.Persistent tg₁) (hp₂ : W₂.toEventGameForm.Persistent tg₂)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) :
    H₁.cap W₁.toEventGameForm (W₁.weight δ) π₁ h (fun _ _ => 0) g₁ x₁ *
        H₂.cap W₂.toEventGameForm (W₂.weight δ) π₂ (μ h) (fun _ _ => 0) g₂ x₂
      ≤ (HumanModel.par μ κ H₁ H₂).cap (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
        ((W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).weight δ) (Profile.par S₁ S₂ κ π₁ π₂) h (fun _ _ => 0)
        (g₁, g₂) (x₁, x₂, .fresh) := by
  sorry

end Race

/-! ### The synchronous product of two members -/

section Round

variable [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **the synchronous product does not lead out of the clauses of the Tick domain**, with the
first component's clock: two members with synchronous rounds, along a matching that sends the
robot to the robot and the counted humans to the counted humans, under which the owners of
simultaneous draws are matched.  The start states are the pairs of start states.  No hypothesis on
the horizons is needed; where the two rounds of a pair have different durations the product runs
the second component at the first one's pace.

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  ring
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the integer times and event times of component 1
* `t₂`, `τ₂`: the integer times and event times of component 2
* `stage₁`, `stage₂`: the number of sub-moves made in the round of each state, in each component
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back, from the movers of `S₂` to those of `S₁`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hs₁`, `hs₂`: the components have rounds with these stages (`RoundClauses`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hown`: the owners of simultaneous draws are matched (`OwnersMatch`)

The result is `IsTick` of `W₁.syncProd W₂ μ stage₁ stage₂` and `HumanModel.prod μ κ H₁ H₂`, with
robot `r₁`, counted humans `humans₁`, the pairs of start states and the times `t₁`, `τ₁` of
component 1 (open, `sorry`). -/
theorem syncProd_isTick (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hs₁ : RoundClauses W₁ r₁ humans₁ stage₁)
    (hs₂ : RoundClauses W₂ r₂ humans₂ stage₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hown : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    IsTick (W₁.syncProd W₂ μ stage₁ stage₂) (HumanModel.prod μ κ H₁ H₂) r₁ humans₁
      (fun x => start₁ x.1 && start₂ x.2) (fun x => t₁ x.1) (fun x => τ₁ x.1) := by
  sorry

end Round

end SafeAgents

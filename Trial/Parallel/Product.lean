import SafeAgents.Models.Domains.Parallel.Product
import Trial.Power.Operations

/-!
# The independent parallel evolution: the race product (plan task 2.19 (b))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Product.lean`. What stays here: the theorems
whose proofs are left as `sorry`.

Specification: `notes/parallel-evolution.md`, Sections 1.1 and 2; the rule at ties is ruling 55:
simultaneous events of the two components form **one joint event**, in which neither component
sees the other's result of that instant, and goals are evaluated after both.

Two forms with the world time in their states (`TimeInState`, ruling 48 (b)) run side by side.
The product state holds the two component states and a phase.  The phase stores the draw of the
component that lost the last race (its *pending* draw), so that a tie is known when the first of
its events is drawn; the component that moved last draws afresh.  The earlier event wins; at equal
event times the two events form one joint event: component 1's part first, then component 2's,
with component 1 shown at its state before the instant while component 2 moves; only the last move
of the joint event is a waypoint.  The product reads of `D` only `fixed` and `NoWait.noWait`.

## Definitions

* `GameSig.par`: the signature of the product along a matching of the movers.
* `FinDist.race`: the race of two laws of draws with event times, with a third outcome at a tie.
* `ParPhase`, `ParState`: the phase of a product state, and the product states.
* `parTime`: the time of a product state.
* `EventGameForm.EventTimes`, `EventGameForm.ParMatched`: named predicates on the components.
* `EventGameForm.parA`: the product (with its parts `parLaw₁`, `parLaw₂`, `parPre`, `parLand`,
  `parWp`, `parRank`).
* `Profile.par`, `InfoPolicy.par`, `Meaning.par`, `GoalSet.par`, `HumanModel.par`,
  `WorldModel.par`: product policies and the record of the product.

## Statements

* Proved: `FinDist.race_isProb`; `parA_wp_joint₁`, `parA_info_joint₂`, `parA_info_jointMid`
  (inside a joint event nothing is a waypoint before the last move, and component 1 is shown at
  its state before the instant); `HumanModel.par_unitWeights` (14 December 2026, ruling 58: the
  record of the product takes the weights of the first component, so it has unit weights if
  that component has).
* Stated, without proof: `parA_rankLaw`, `parA_timeInState`, `parA_waypointBeforeEnd`,
  `parA_wf`.

## Choices to revisit

* A joint event pairs the first pending event of each component at the instant; a second event of
  the same component at the same instant (an event of duration 0 after it) comes after the joint
  event and sees its result, or forms the next joint event with the other's second event.
* Inside a joint event component 1's part comes first; with the information shown as above the
  order of the two parts is not observable by the movers.
* The product state stores the pending draw (the proposal of `notes/model-design.md`, Section
  2.14); state policies, the staged choices and ambiguity movers can read it.
* Stored data that is not consistent with the component states (a pending draw that is not a draw
  of the component state, a joint event whose stored times are out of order) makes the state
  terminal (`parPre`): no play from a start state reaches such a state.
* Movers of the first component; the second component's owners are matched by `κ`.
-/

namespace SafeAgents

/-! ### The phase and the states of the product -/

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

namespace EventGameForm

section ParA

variable [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]

variable [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- **the rank law of the product**, from those of the components; the matching of the second
component's owners makes the product's menus the components' menus

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared (the race)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (pending draws)
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product, whose information it reads there
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself (`ParMatched`)
* `h₁`, `h₂`: the rank laws of `G₁` and `G₂`

The result is the rank law of `parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂` (open, `sorry`). -/
theorem parA_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).RankLaw := by
  sorry

/-- **the time is in the state of the product**, from the sub-move clauses of the components

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `h₁`, `h₂`: the time is in the states of `G₁` and of `G₂` (`TimeInState`)

The result is `TimeInState fixed (parTime t₁ t₂)` for the product (open, `sorry`). -/
theorem parA_timeInState (hm : ParMatched G₂ μ κ) (h₁ : G₁.TimeInState fixed t₁)
    (h₂ : G₂.TimeInState fixed t₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).TimeInState fixed (parTime t₁ t₂) := by
  sorry

/-- **no play of the product ends inside an event**, from the same property of the components and
the event times of component 1 (which keep a joint event's stored times in order)

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `h₁`, `h₂`: every play of `G₁`, of `G₂`, ends with a waypoint move (`WaypointBeforeEnd`)
* `he₁`: `t₁`, `τ₁` are event times of `G₁` (`EventTimes`)

The result is `WaypointBeforeEnd` for the product (open, `sorry`). -/
theorem parA_waypointBeforeEnd (hm : ParMatched G₂ μ κ) (h₁ : G₁.WaypointBeforeEnd)
    (h₂ : G₂.WaypointBeforeEnd) (he₁ : EventTimes G₁ t₁ τ₁) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WaypointBeforeEnd := by
  sorry

/-- **the laws of the product**, from those of the components, the matching, the event times and
the well-formedness of fixed durations that are not negative and of no wait

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`: the times are subtracted and compared
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two forms
* `fixed`: the law in `D` of a fixed duration
* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2
* `[IsOrderedRing K]`: the order is compatible with the arithmetic
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `G₂` is matched back to itself
* `hfix`: the law of every fixed duration `d ≥ 0` is well formed
* `hnone`: the law of no wait is well formed
* `hG₁`, `hG₂`: the two forms are well formed
* `he₁`, `he₂`: `t₁`, `τ₁` and `t₂`, `τ₂` are event times of `G₁` and `G₂`

The result is `(parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WF` (open, `sorry`). -/
theorem parA_wf [IsOrderedRing K] [WaitWF D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hfix : ∀ d, 0 ≤ d → WaitWF.WF (fixed d)) (hnone : WaitWF.WF (NoWait.noWait : D))
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (he₁ : EventTimes G₁ t₁ τ₁) (he₂ : EventTimes G₂ t₂ τ₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WF := by
  sorry

end ParA

end EventGameForm

end SafeAgents

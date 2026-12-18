import SafeAgents.Models.Domains.Parallel.ProductProof
import Trial.Power.Operations

/-!
# The independent parallel evolution: the race product (plan task 2.19 (b))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Product.lean`. What stays here: the theorems
whose proofs were left as `sorry` until wave 11 (now proved in the library), and a statement that
is false as stated, with its disproof.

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
* Proved in Stage 3 (wave 11), in `SafeAgents/Models/Domains/Parallel/ProductProof.lean`, with
  the statements unchanged: `parA_rankLaw`, `parA_timeInState`, `parA_wf`; their copies here, with
  `sorry`, were removed at the merge.
* **False as stated**: the statement formerly named `parA_waypointBeforeEnd` is the proposition
  `ParAWaypointBeforeEnd`, and `not_parAWaypointBeforeEnd` disproves it (counter-model
  `parSGCounter`: a sub-move of component 1 that goes back in time inside a joint event lands at
  a terminal state). The repair beside it, with `TimeInState` of component 1, is proved:
  `parA_waypointBeforeEnd_of_timeInState` (library).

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

/-- **No play of the product ends inside an event**, from the same property of the components and
the event times of component 1 (disproved: `not_parAWaypointBeforeEnd`; the statement formerly
named `parA_waypointBeforeEnd`, unchanged).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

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
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.WaypointBeforeEnd`, `G₂.WaypointBeforeEnd`: every play of `G₁`, of `G₂`,
  ends with a waypoint move
* the hypothesis `EventTimes G₁ t₁ τ₁`: `t₁`, `τ₁` are event times of `G₁`

and says `WaypointBeforeEnd` for the product. -/
def ParAWaypointBeforeEnd : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁]
    [DecidableEq X₂] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K),
    ParMatched G₂ μ κ → G₁.WaypointBeforeEnd → G₂.WaypointBeforeEnd → EventTimes G₁ t₁ τ₁ →
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WaypointBeforeEnd

end EventGameForm

namespace parSGCounter

/-- **The signature of the counter-model**: one mover, chance, with one event type and one
action; the information states are trivial.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- **The states of component 1**.

The result is the type of the three states; its constructors are below. -/
inductive St₁ : Type
  /-- the start state, at the time 0 -/
  | a
  /-- the state after the first sub-move, at the time -1 -/
  | b
  /-- the landing state of the event, at the time 1 -/
  | c
  deriving DecidableEq

/-- **The states of component 2**.

The result is the type of the two states; its constructors are below. -/
inductive St₂ : Type
  /-- the start state, at the time 0 -/
  | a
  /-- the landing state of the event, at the time 1 -/
  | c
  deriving DecidableEq

/-- **Component 1**: one event of two moves, from `a` by a sub-move to `b` and from `b` by the
move that ends the event to `c`, which is terminal; every draw keeps its source as the pre-event
state.

It has no parameters; the result is an event game form over `sig` with states `St₁`. -/
def G₁ : EventGameForm sig St₁ ℤ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .a => FinDist.pure ((), .a)
    | .b => FinDist.pure ((), .b)
    | .c => FinDist.zero
  land := fun _ y _ => match y with
    | .a => FinDist.pure .b
    | _ => FinDist.pure .c
  hold := fun _ => NoWait.noWait
  wp := fun _ y => match y with
    | .b => true
    | _ => false
  rank := fun x => match x with
    | .a => 2
    | .b => 1
    | .c => 0

/-- **Component 2**: one event of one move, from `a` to the terminal state `c`.

It has no parameters; the result is an event game form over `sig` with states `St₂`. -/
def G₂ : EventGameForm sig St₂ ℤ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .a => FinDist.pure ((), .a)
    | .c => FinDist.zero
  land := fun _ _ _ => FinDist.pure .c
  hold := fun _ => NoWait.noWait
  wp := fun _ _ => true
  rank := fun x => match x with
    | .a => 1
    | .c => 0

/-- **The times of component 1**: 0 at `a`, -1 at `b`, 1 at `c`; the sub-move from `a` to `b`
goes back in time, which `EventTimes` allows.

* `x`: the state

The result is an integer. -/
def t₁ (x : St₁) : ℤ := match x with
  | .a => 0
  | .b => -1
  | .c => 1

/-- **The event times of component 1**: 1 at every pre-event state.

* `x`: the pre-event state

The result is the integer 1. -/
def τ₁ (_ : St₁) : ℤ := 1

/-- **The times of component 2**: 0 at `a`, 1 at `c`.

* `x`: the state

The result is an integer. -/
def t₂ (x : St₂) : ℤ := match x with
  | .a => 0
  | .c => 1

/-- **The event times of component 2**: 1 at every pre-event state.

* `x`: the pre-event state

The result is the integer 1. -/
def τ₂ (_ : St₂) : ℤ := 1

/-- The draws of component 1 are its sources: `a` draws `((), a)`, `b` draws `((), b)`.

* `x`: the state
* `p`: the draw
* `h`: `G₁.pre x` charges `p`

The result is `p = ((), x)` and `x ≠ c`. -/
theorem G₁_charges {x : St₁} {p : Unit × St₁} (h : (G₁.pre x).Charges p) :
    p = ((), x) ∧ x ≠ .c := by
  cases x
  · exact ⟨FinDist.Charges.of_pure h, by decide⟩
  · exact ⟨FinDist.Charges.of_pure h, by decide⟩
  · obtain ⟨w, hw, -⟩ := h
    simp [G₁, FinDist.zero] at hw

/-- The draws of component 2 are its sources: `a` draws `((), a)`.

* `x`: the state
* `p`: the draw
* `h`: `G₂.pre x` charges `p`

The result is `p = ((), x)` and `x = a`. -/
theorem G₂_charges {x : St₂} {p : Unit × St₂} (h : (G₂.pre x).Charges p) :
    p = ((), x) ∧ x = .a := by
  cases x
  · exact ⟨FinDist.Charges.of_pure h, rfl⟩
  · obtain ⟨w, hw, -⟩ := h
    simp [G₂, FinDist.zero] at hw

/-- `t₁`, `τ₁` are event times of component 1.

It has no parameters; the result is `EventTimes G₁ t₁ τ₁`. -/
theorem eventTimes₁ : EventGameForm.EventTimes G₁ t₁ τ₁ where
  land_time := by
    rintro ⟨src, e, y, a, dst⟩ ⟨hpre, -, hland⟩ hw
    obtain ⟨hp, -⟩ := G₁_charges hpre
    cases hp
    cases src
    · simp [G₁] at hw
    · rw [FinDist.Charges.of_pure hland]; rfl
    · simp [G₁] at hw
  keep := by
    intro m _ _ p _
    rfl
  not_past := by
    intro x p hp
    obtain ⟨rfl, hx⟩ := G₁_charges hp
    cases x <;> simp_all [t₁, τ₁]

/-- Every play of component 1 ends with a waypoint move.

It has no parameters; the result is `G₁.WaypointBeforeEnd`. -/
theorem wbe₁ : G₁.WaypointBeforeEnd := by
  rintro ⟨src, e, y, a, dst⟩ ⟨hpre, -, hland⟩ hterm
  obtain ⟨hp, -⟩ := G₁_charges hpre
  cases hp
  cases src
  · rw [FinDist.Charges.of_pure hland] at hterm
    simp [EventGameForm.isTerminal, G₁, FinDist.pure] at hterm
  · rfl
  · obtain ⟨w, hw, -⟩ := hpre
    cases hw

/-- Every play of component 2 ends with a waypoint move (every move is one).

It has no parameters; the result is `G₂.WaypointBeforeEnd`. -/
theorem wbe₂ : G₂.WaypointBeforeEnd := fun _ _ _ => rfl

/-- The matching of the counter-model: every owner is matched back to itself (one mover).

It has no parameters; the result is `ParMatched G₂ id id`. -/
theorem matched : EventGameForm.ParMatched G₂ (id : sig.M → sig.M) id := fun _ _ _ => rfl

/-- **The move of the product that falsifies `WaypointBeforeEnd`**: from the start state
`(a, a, fresh)` the race ties at the time 1 and component 1's first sub-move, to `b` at the time
-1, is the first move of the joint event; it is no waypoint, and its landing state is terminal,
since the guard `t₁ old ≤ t₁ b` of the joint event fails.

It has no parameters; the result is a move of the product. -/
def badMove : Move (GameSig.par sig sig id) (ParState sig sig St₁ St₂) :=
  ⟨(.a, .a, .fresh), .inl (), (.a, .a, .joint₁ .a ((), .a)), .inl (),
    (.b, .a, .joint₁ .a ((), .a))⟩

end parSGCounter

namespace EventGameForm

open parSGCounter in
/-- **`ParAWaypointBeforeEnd` is false** (ruling 112): `EventTimes` bounds the time of a component
only at the end of its events, so a sub-move of component 1 may go back in time; inside a joint
event that sub-move lands at a state whose guard `t₁ old ≤ t₁ x₁` fails, a terminal state, and the
move is no waypoint.  The counter-model (`parSGCounter`): component 1 has the event `a → b → c`
with the times `0, -1, 1` and the event time 1, component 2 the event `a → c` with the times
`0, 1` and the event time 1; from `(a, a, fresh)` the race ties, and `badMove` is the move of the
product into the terminal state `(b, a, joint₁ a ((), a))`.  The repair beside it, with the time in
the state of component 1, is `parA_waypointBeforeEnd_of_timeInState`
(`SafeAgents/Models/Domains/Parallel/ProductProof.lean`).

It has no parameters; the result is the negation of `ParAWaypointBeforeEnd`. -/
theorem not_parAWaypointBeforeEnd : ¬ ParAWaypointBeforeEnd := by
  intro h
  have := h G₁ G₂ id id (fun _ => NoWait.noWait) t₁ τ₁ t₂ τ₂ matched wbe₁ wbe₂ eventTimes₁
    badMove (by decide) (by decide)
  exact absurd this (by decide)

end EventGameForm

end SafeAgents

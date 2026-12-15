import SafeAgents.Core.Eval
import SafeAgents.Core.Wait

/-!
# The finite event game form (choices L2, L3, L4, L7)

Layout, in the style of `GTree S O K` of the responsibility library:

* `GameSig` : the static signature, fixed before the states: movers with their kinds, event (move)
  types with their owners, information states, one global action type, and the **menu**
  `menu : E → B → List A`, a function of the event type and the mover's information state (C1).
* `EventGameForm S X K D` : the dynamics on an opaque state type `X` (F5).  Its fields are
  **data**: weighted lists with explicit finite supports (C35), and a law of the waiting time
  for every move (`hold`), of a type `D` of laws (ruling 48; by default the finite family
  `WaitLaw K` of `SafeAgents/Core/Wait.lean`).  `X` needs no `Fintype` and no
  enumeration.
* `EventGameForm.WF` : the well-formedness predicate (laws of the data, stated with the '≠ 0'
  proposition `FinDist.Charges`), with the Boolean checker `wfB`.
* named predicates that are deliberately *not* part of `WF` (C3, C4, C7): `NoAbsentMindedness`,
  `PerfectRecall`, `TreeShaped`, `InstantSubmoves`, `DrawOnly`, `TimeInState`,
  `WaypointBeforeEnd`.
* `Profile S K` : behavioural policies on labels `(e, b)` (F4, C2), for own policies and for
  individuals; `Profile.update` varies one mover's policy.
* `StatePolicy S X K` : what the machinery reads, a weighted list of actions for every pair of an
  event type and a pre-event state.  A profile lifts to one (`EventGameForm.lift`); a joint
  policy of a group, which reads the tuple of the members' information states (`InfoPolicy`),
  lifts by `EventGameForm.liftInfo`; `EventGameForm.closeWith` closes a model with believed
  behaviour and an own profile.  Being a policy is relative to a form (`StatePolicy.IsPolicy`), and
  the laws that need a probability ask it at the draws of the form only
  (`StatePolicy.IsPolicyAtDraws`).
* `moveLaw`, `step`, `pathLaw` close the model under a state policy.  They are built from
  `bind`, `map` and `reweight` only, so their denotations are given by the agreement lemmas of
  `Dist.lean`.
* discounting: a metric brings a weight for every move (`w : Move S X → K`, usually
  `G.weight δ` for a weight function `δ` on laws of waiting times); `moveLawAt w σ` and
  `stepAt w σ` reweight the law of one move, and the linear values (`linValue w`) scale the
  contribution and the factor of every move by its weight.
* `Staged G β γ δ` : the staged structure of one move for the generic recursion on the rank
  (C28), with three value types; `Staged.table_eq` is the agreement lemma of its table evaluator.

Words (C24, C25): a *move* is one mover acting, of type `e : S.E`; an *event* is a maximal run of
moves ending with a waypoint move; `K` is the field; the kernel of `V = c + K V` is written `k`.
-/

namespace SafeAgents

/-- the three kinds of movers (C5)

The result is the type of the kinds. -/
inductive Kind : Type
  /-- a player: an agent that chooses by a policy (AI or not) -/
  | player
  /-- chance: the mover of the random draws of the world, with a single action at each move -/
  | chance
  /-- the ambiguity agent: the adversary that resolves what the model leaves unspecified (C7) -/
  | ambiguity
  deriving DecidableEq, Repr

/-- The static signature of a finite event game form: the movers with their kinds, the event
types with their owners, the information states, the actions and the menus, fixed before the
states.  A structure without parameters; its fields are listed below.

The result is the type of signatures. -/
structure GameSig where
  /-- movers: players (AI and non-AI), chance, the ambiguity agent -/
  M : Type
  /-- event types (types of moves) -/
  E : Type
  /-- information states (labels of information sets), one type for all movers -/
  B : Type
  /-- actions, one type for all movers (L3; C6) -/
  A : Type
  /-- equality of movers is decidable

  * `self`: the signature -/
  [decM : DecidableEq M]
  /-- equality of event types is decidable

  * `self`: the signature -/
  [decE : DecidableEq E]
  /-- equality of information states is decidable

  * `self`: the signature -/
  [decB : DecidableEq B]
  /-- equality of actions is decidable

  * `self`: the signature -/
  [decA : DecidableEq A]
  /-- the kind of each mover -/
  kind : M → Kind
  /-- the owner of each event type: the one mover of a move of that type (F2) -/
  owner : E → M
  /-- the actions available in a move of type `e` to its owner in information state `b`, in a
  fixed order (C1: availability is a function of the mover's information) -/
  menu : E → B → List A

attribute [instance] GameSig.decM GameSig.decE GameSig.decB GameSig.decA

/-- a label: what a policy reads at a move, the event type and the owner's information state.
The label determines the mover and the menu (C1, C2).

* `S`: the signature

The result is the type `S.E × S.B`. -/
abbrev GameSig.Label (S : GameSig) : Type := S.E × S.B

/-- the mover of a label: the owner of its event type.

* `S`: the signature
* `l`: the label

The result is a mover of `S`. -/
abbrev GameSig.mover (S : GameSig) (l : S.Label) : S.M := S.owner l.1

/-- the signature whose actions carry a memory to be written (C33): a constructor for a change
that a plain structure update does not allow because of the instance fields.  Each action `a`
of a menu becomes the pairs `(a, μ)` for every memory `μ` of `mems`.

* `S`: the signature
* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared (for the actions' decidable equality)
* `mems`: the memories that can be written, in order

The result is the signature with actions `S.A × Mem`. -/
def GameSig.withMemory (S : GameSig) (Mem : Type) [DecidableEq Mem] (mems : List Mem) : GameSig :=
  { S with
    A := S.A × Mem
    decA := inferInstance
    menu := fun e b => (S.menu e b).product mems }

/-- the signature whose actions carry a memory for the movers in `who` only: their actions are
paired with the memories of `mems`, the actions of the other movers carry `μ₀` (ruling 76).
`withMemory` makes a chance menu `mems.length` times as long, so a form over it with a charged
chance draw is well formed only for one memory; this variant keeps the other movers' menus.

* `S`: the signature
* `who`: the movers that write a memory
* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `mems`: the memories that the movers in `who` can write
* `μ₀`: the memory carried by the actions of the other movers

The result is the signature with actions `S.A × Mem`. -/
@[reducible] def GameSig.withMemoryFor (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) : GameSig :=
  { S with
    A := S.A × Mem
    decA := inferInstance
    menu := fun e b =>
      if who (S.owner e) then (S.menu e b).product mems else (S.menu e b).map fun a => (a, μ₀) }

/-- in `withMemoryFor` the menus of the other movers keep their length, so chance stays forced

* `S`: the signature
* `who`: the movers that write a memory
* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `mems`: the memories
* `μ₀`: the memory of the other movers
* `e`: the event type
* `b`: the information state
* `h`: the owner of `e` is not in `who`

The result is `((S.withMemoryFor who Mem mems μ₀).menu e b).length = (S.menu e b).length`. -/
theorem GameSig.withMemoryFor_menu_length (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) (e : S.E) (b : S.B)
    (h : who (S.owner e) = false) :
    ((S.withMemoryFor who Mem mems μ₀).menu e b).length = (S.menu e b).length := by
  simp [h]

/-- One move with everything that happened in it: source state, event type, pre-event state,
action and landing state.  Histories are lists of moves, so goals and contributions can refer to
actions (C30, C31).  Mathematically a move is the tuple `(x, e, y, a, x′)`: from `x` the
pre-event kernel draws `(e, y)`, the owner of `e` acts `a`, and the landing kernel gives `x′`.

* `S`: the signature (event types and actions)
* `X`: the states

The result is the type of moves; `Move.mk` makes one from its five fields. -/
structure Move (S : GameSig) (X : Type) where
  /-- the state before the move -/
  src : X
  /-- the event type -/
  e : S.E
  /-- the pre-event state -/
  y : X
  /-- the action of the owner -/
  a : S.A
  /-- the landing state -/
  dst : X
  deriving DecidableEq

/-- the move of the underlying signature and states, of a move over `GameSig.withMemoryFor` on
states with a memory component: the memories are dropped

* `S`: the underlying signature
* `X`: the underlying states
* `who`: the movers that write a memory
* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `mems`: the memories
* `μ₀`: the memory of the other movers
* `m`: the move with memories

The result is the move `(x, e, y, a, x′)` of `S` on `X`. -/
def Move.forgetMem {S : GameSig} {X : Type} {who : S.M → Bool} {Mem : Type} [DecidableEq Mem]
    {mems : List Mem} {μ₀ : Mem} (m : Move (S.withMemoryFor who Mem mems μ₀) (X × Mem)) :
    Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a.1, m.dst.1⟩

/-- The finite event game form over the signature `S`, states `X`, scalars `K` and the type `D`
of the laws of waiting times (ruling 48; by default the finite family `WaitLaw K`).  The fields
are data (weighted lists, laws of waiting times); no law is part of the type (F8).
Mathematically a step from `x` draws an event type and a pre-event state `(e, y) ∼ R(x; ·)`,
the owner of `e` chooses an action `a` from its menu at `y`, the landing state is drawn
`x′ ∼ L_e(y, a; ·)`, and the move takes a time of law `hold (x, e, y, a, x′)`.

* `S`: the signature
* `X`: the states (any type; no enumeration)
* `K`: the scalars, the type of the weights
* `D`: the laws of waiting times (default `WaitLaw K`)

The result is the type of such forms; `EventGameForm.mk` makes one from its six fields. -/
structure EventGameForm (S : GameSig) (X : Type) (K : Type) (D : Type := WaitLaw K) where
  /-- information maps `b_i : X → B`, for every mover and every state (F7) -/
  info : S.M → X → S.B
  /-- the pre-event kernel `R(x; e, y)` (C8); no listed draw means terminal -/
  pre : X → FinDist K (S.E × X)
  /-- the landing kernel `L_e(y, a; x′)` (post-event transition kernel) -/
  land : S.E → X → S.A → FinDist K X
  /-- the law of the waiting time of a move: the time that the step takes, given where it
  starts, which event comes, what is done and where it ends -/
  hold : Move S X → D
  /-- the waypoint flag of a move of type `e` from pre-event state `y` -/
  wp : S.E → X → Bool
  /-- the rank; the only law is that every move lowers it from source to landing state (F3) -/
  rank : X → ℕ

namespace EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

/-! ### Derived data -/

/-- the owner's information state at a move of type `e` in pre-event state `y`

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `G`: the game form
* `e`: the event type
* `y`: the pre-event state

The result is an information state, `G.info (S.owner e) y`. -/
def infoAt (e : S.E) (y : X) : S.B := G.info (S.owner e) y

/-- the label of a move of type `e` in pre-event state `y`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `e`: the event type
* `y`: the pre-event state

The result is the label `(e, G.infoAt e y)`. -/
def label (e : S.E) (y : X) : S.Label := (e, G.infoAt e y)

/-- the menu at a move of type `e` in pre-event state `y`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `e`: the event type
* `y`: the pre-event state

The result is the list of actions `S.menu e (G.infoAt e y)`. -/
def menuAt (e : S.E) (y : X) : List S.A := S.menu e (G.infoAt e y)

/-- the label of a recorded move

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `m`: the move

The result is the label of `m`'s event type and pre-event state. -/
def labelOf (m : Move S X) : S.Label := G.label m.e m.y

/-- the weight of a move under a weight function `δ` on laws of waiting times: the one place
where the machinery reads `hold`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `δ`: the weight function on laws (for example `WaitLaw.discount ω χ`)

The result is the function `m ↦ δ (G.hold m)` on moves. -/
def weight (δ : D → K) : Move S X → K := fun m => δ (G.hold m)

/-- terminal states: no pre-event draw is listed (C10).  For a well-formed game form this is the
same as "no outgoing pre-event mass" (`WF.pre_mass`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `x`: the state

The result is `true` iff the pre-event list of `x` is empty. -/
def isTerminal (x : X) : Bool := (G.pre x).entries.isEmpty

section Moves

variable [Zero K]

/-- `m` is a move of the game form: all three stages have non-zero weight (C9).  A proposition
without decidability assumptions; `moves` lists the moves from a state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `m`: the candidate move

The result is: `(e, y)` is charged by `pre src`, `a` is on the menu, and `dst` is charged by
`land e y a`. -/
def IsMove (m : Move S X) : Prop :=
  (G.pre m.src).Charges (m.e, m.y) ∧ m.a ∈ G.menuAt m.e m.y ∧
    (G.land m.e m.y m.a).Charges m.dst

/-- `IsMove` is decidable with decidable equality of weights and states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `[DecidableEq K]`, `[DecidableEq X]`: weights and states are compared
* `m`: the candidate move -/
instance [DecidableEq K] [DecidableEq X] (m : Move S X) : Decidable (G.IsMove m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- all moves from `x`, in the listed order

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `x`: the source state

The result is the list of the moves of `G` from `x` (`mem_moves'`). -/
def moves [DecidableEq K] (x : X) : List (Move S X) :=
  (G.pre x).support.flatMap fun p =>
    (G.menuAt p.1 p.2).flatMap fun a =>
      (G.land p.1 p.2 a).support.map fun x' => ⟨x, p.1, p.2, a, x'⟩

/-- The listed moves from `x` are the moves of the game form with source `x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `x`: the source state
* `m`: the move

The result is `m ∈ G.moves x ↔ m.src = x ∧ G.IsMove m`. -/
theorem mem_moves' [DecidableEq K] (x : X) (m : Move S X) :
    m ∈ G.moves x ↔ m.src = x ∧ G.IsMove m := by
  obtain ⟨x₁, e, y, a, x'⟩ := m
  simp only [moves, IsMove, List.mem_flatMap, List.mem_map, Move.mk.injEq, Prod.exists,
    FinDist.mem_support_iff]
  constructor
  · rintro ⟨e', y', hp, a', ha, x'', hx, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, hp, ha, hx⟩
  · rintro ⟨rfl, hp, ha, hx⟩
    refine ⟨e, y, hp, a, ha, x', hx, ?_⟩
    simp

/-- A move is listed from its source iff it is a move of the game form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `m`: the move

The result is `m ∈ G.moves m.src ↔ G.IsMove m`. -/
theorem mem_moves [DecidableEq K] (m : Move S X) : m ∈ G.moves m.src ↔ G.IsMove m := by
  rw [mem_moves']; simp

/-- the rank law (F3): every move lowers the rank from its source to its landing state

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0

The result is the proposition `∀ m, G.IsMove m → G.rank m.dst < G.rank m.src`. -/
def RankLaw : Prop := ∀ m, G.IsMove m → G.rank m.dst < G.rank m.src

/-- a history from `x₀`: a chain of moves (rooted, C4), each a move of `G` from the landing
state of the one before, the first from `x₀`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0

The result is a predicate of a start state and a list of moves. -/
def IsHistory : X → List (Move S X) → Prop
  | _, [] => True
  | x, m :: h => m.src = x ∧ G.IsMove m ∧ IsHistory m.dst h

/-- all histories from `x` with at most `n` moves, in a fixed order

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0

The result is a function of the bound `n` and the start state `x`, giving a list of histories. -/
def histories [DecidableEq K] : ℕ → X → List (List (Move S X))
  | 0, _ => [[]]
  | n + 1, x => [] :: (G.moves x).flatMap fun m => (histories n m.dst).map (m :: ·)

/-- **agreement of the list of histories with the proposition**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `n`: the bound on the number of moves
* `x`: the start state
* `h`: the list of moves

The result is `h ∈ G.histories n x ↔ G.IsHistory x h ∧ h.length ≤ n` for all `n`, `x`, `h`. -/
theorem mem_histories [DecidableEq K] :
    ∀ (n : ℕ) (x : X) (h : List (Move S X)),
      h ∈ G.histories n x ↔ G.IsHistory x h ∧ h.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro x h
    cases h with
    | nil => simp [histories, IsHistory]
    | cons m t => simp [histories]
  | succ n ih =>
    intro x h
    cases h with
    | nil => simp [histories, IsHistory]
    | cons m t =>
      simp only [histories, List.mem_cons, List.mem_flatMap, List.mem_map, IsHistory,
        List.length_cons, reduceCtorEq, false_or]
      constructor
      · rintro ⟨m', hm', t', ht', heq⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        obtain ⟨hs, hmv⟩ := (G.mem_moves' x m').1 hm'
        obtain ⟨hh, hl⟩ := (ih m'.dst t').1 ht'
        exact ⟨⟨hs, hmv, hh⟩, by omega⟩
      · rintro ⟨⟨hs, hmv, hh⟩, hl⟩
        exact ⟨m, (G.mem_moves' x m).2 ⟨hs, hmv⟩, t, (ih m.dst t).2 ⟨hh, by omega⟩, rfl⟩

/-- under the rank law a history from `x` has at most `rank x` moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `hG`: `G` obeys the rank law
* `h`: the history
* `x`: its start state

The result is `h.length ≤ G.rank x` for every history `h` from every state `x`. -/
theorem isHistory_length_le (hG : G.RankLaw) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h → h.length ≤ G.rank x := by
  intro h
  induction h with
  | nil => intro x _; exact Nat.zero_le _
  | cons m t ih =>
    intro x hh
    obtain ⟨hs, hm, ht⟩ := hh
    have h1 := ih m.dst ht
    have h2 := hG m hm
    rw [List.length_cons, ← hs]
    omega

end Moves

/-- the state at the end of a history from `x₀`: the landing state of its last move, or `x₀` for
the empty history.

* `S`: the signature
* `X`: the states
* `x₀`: the start state
* `h`: the history

The result is a state. -/
def endState (x₀ : X) (h : List (Move S X)) : X := (h.getLast?.map Move.dst).getD x₀

/-- a move at which a player in `who` has a real choice: at least two actions on the menu.
These are the moves that become decision nodes of the tree view.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `who`: the movers considered
* `e`: the event type
* `y`: the pre-event state

The result is `true` iff the owner of `e` is in `who`, is a player, and its menu at `y` has at
least two actions. -/
def isDecision (who : S.M → Bool) (e : S.E) (y : X) : Bool :=
  who (S.owner e) && decide (S.kind (S.owner e) = Kind.player) &&
    decide (2 ≤ (G.menuAt e y).length)

/-- the labels of the decision moves of the players in `who` along a history

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `who`: the movers considered
* `h`: the history

The result is the list of those labels, in order. -/
def decisionLabels (who : S.M → Bool) (h : List (Move S X)) : List S.Label :=
  (h.filter fun m => G.isDecision who m.e m.y).map G.labelOf

/-- mover `i`'s own record along a history: its labels and actions, in order

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `i`: the mover
* `h`: the history

The result is the list of the pairs (label, action) of the moves of `i` in `h`. -/
def ownRecord (i : S.M) (h : List (Move S X)) : List (S.Label × S.A) :=
  (h.filter fun m => S.owner m.e = i).map fun m => (G.labelOf m, m.a)

/-! ### Well-formedness (L7) -/

section WF

variable [Semiring K]

/-- **Well-formedness of a finite event game form.**  Exactly these clauses; every clause about a
transition is restricted to draws listed with a non-zero weight (C9).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times

The result is a proposition, the conjunction of the fields below. -/
structure WF [PartialOrder K] [WaitWF D] : Prop where
  /-- pre-event weights are non-negative

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `x`: the state -/
  pre_nonneg : ∀ x, (G.pre x).NonNeg
  /-- a state is terminal or its pre-event kernel has total mass one

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `x`: the state -/
  pre_mass : ∀ x, G.isTerminal x = true ∨ (G.pre x).mass = 1
  /-- the menu of a charged draw is non-empty and has no repetitions

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `x`: the state
  * `p`: the draw `(e, y)` -/
  menu_ok : ∀ x p, (G.pre x).Charges p →
    G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup
  /-- chance has a single action

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `x`: the state
  * `p`: the draw `(e, y)` -/
  chance_forced : ∀ x p, (G.pre x).Charges p →
    S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1
  /-- the landing kernel of a charged draw and an available action is a probability

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `x`: the state
  * `p`: the draw `(e, y)` -/
  land_prob : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, (G.land p.1 p.2 a).IsProb
  /-- the rank law (F3)

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness -/
  rank_lt : G.RankLaw
  /-- the law of the waiting time of every move is well-formed

  * `S`, `X`, `K`, `D`, `G`, `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: as in `WF`
  * `self`: the proof of well-formedness
  * `m`: the move -/
  hold_wf : ∀ m, G.IsMove m → WaitWF.WF (G.hold m)

/-- Boolean checker for `WF` on enumerated states: one conjunct per clause

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[LinearOrder K]`: the scalars, with a decidable order
* `[Enum X]`: the enumeration of the states
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[DecidablePred WaitWF.WF]`: it is decidable (the predicate `WaitWF.WF : D → Prop`)

The result is `true` iff `G` is well formed (`wfB_iff`). -/
def wfB [LinearOrder K] [Enum X] [WaitWF D] [DecidablePred (WaitWF.WF : D → Prop)] : Bool :=
  ((Enum.elems (α := X)).all fun x => (G.pre x).nonNegB) &&
  ((Enum.elems (α := X)).all fun x => G.isTerminal x || decide ((G.pre x).mass = 1)) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    decide (G.menuAt p.1 p.2 ≠ []) && decide (G.menuAt p.1 p.2).Nodup) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    decide (S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1)) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun p =>
    (G.menuAt p.1 p.2).all fun a => (G.land p.1 p.2 a).isProbB) &&
  ((Enum.elems (α := X)).all fun x => (G.moves x).all fun m =>
    decide (G.rank m.dst < G.rank m.src)) &&
  ((Enum.elems (α := X)).all fun x => (G.moves x).all fun m => decide (WaitWF.WF (G.hold m)))

/-- agreement of the checker with the proposition

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[LinearOrder K]`: the scalars, with a decidable order
* `[Enum X]`: the enumeration of the states
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[DecidablePred WaitWF.WF]`: it is decidable (the predicate `WaitWF.WF : D → Prop`)

The result is `G.wfB = true ↔ G.WF`. -/
theorem wfB_iff [LinearOrder K] [Enum X] [WaitWF D] [DecidablePred (WaitWF.WF : D → Prop)] :
    G.wfB = true ↔ G.WF := by
  simp only [wfB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    FinDist.nonNegB_iff, FinDist.isProbB_iff, Enum.forall_mem, FinDist.mem_support_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, fun m hm => h6 m.src m ((G.mem_moves m).2 hm),
      fun m hm => h7 m.src m ((G.mem_moves m).2 hm)⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.pre_nonneg, h.pre_mass⟩, h.menu_ok⟩, h.chance_forced⟩, h.land_prob⟩,
      fun x m hm => by
        obtain ⟨hs, hm'⟩ := (G.mem_moves' x m).1 hm
        exact hs ▸ h.rank_lt m hm'⟩,
      fun x m hm => h.hold_wf m ((G.mem_moves' x m).1 hm).2⟩

/-- `WF` is decided by its checker `wfB`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[LinearOrder K]`: the scalars, with a decidable order
* `[Enum X]`: the enumeration of the states
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[DecidablePred WaitWF.WF]`: it is decidable (the predicate `WaitWF.WF : D → Prop`) -/
instance [LinearOrder K] [Enum X] [WaitWF D] [DecidablePred (WaitWF.WF : D → Prop)] :
    Decidable G.WF :=
  decidable_of_iff _ G.wfB_iff

end WF

/-! ### Named predicates outside well-formedness (C3, C4, C7)

They are properties of the histories from a start state and are hypotheses of views and bridges,
not laws of the core. -/

section Named

variable [Zero K]

/-- **No absent-mindedness** from `x₀` for the players in `who`: on no history does a label recur
among the decision moves of these players (moves with a real choice).  This is what
`Responsibility.GTree.WF` needs of the players the tree view opens; it is weaker than perfect
recall.  Nothing is asked of chance, of the ambiguity agent, of forced moves, or of players
outside `who` (the view closes them by their policy).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the players considered
* `x₀`: the start state

The result is the proposition: on every history from `x₀` the decision labels are distinct. -/
def NoAbsentMindedness (who : S.M → Bool) (x₀ : X) : Prop :=
  ∀ h, G.IsHistory x₀ h → (G.decisionLabels who h).Nodup

/-- Boolean checker for `NoAbsentMindedness` (walks the histories from `x₀`)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `who`: the players considered
* `x₀`: the start state

The result is a Boolean (`noAbsentMindednessB_iff`). -/
def noAbsentMindednessB [DecidableEq K] (who : S.M → Bool) (x₀ : X) : Bool :=
  (G.histories (G.rank x₀) x₀).all fun h => decide (G.decisionLabels who h).Nodup

/-- agreement of the checker with the proposition, under the rank law

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `hG`: `G` obeys the rank law
* `who`: the players considered
* `x₀`: the start state

The result is `G.noAbsentMindednessB who x₀ = true ↔ G.NoAbsentMindedness who x₀`. -/
theorem noAbsentMindednessB_iff [DecidableEq K] (hG : G.RankLaw) (who : S.M → Bool) (x₀ : X) :
    G.noAbsentMindednessB who x₀ = true ↔ G.NoAbsentMindedness who x₀ := by
  simp only [noAbsentMindednessB, NoAbsentMindedness, List.all_eq_true, decide_eq_true_eq,
    mem_histories]
  exact ⟨fun h hist hh => h hist ⟨hh, G.isHistory_length_le hG hist x₀ hh⟩,
    fun h hist hh => h hist hh.1⟩

/-- **Perfect recall** of mover `i` from `x₀`: equal labels at two of `i`'s decision points imply
equal own records (labels and actions) before them.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state
* `i`: the mover

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` with moves
`m`, `m'` of `i` of equal labels, `G.ownRecord i h = G.ownRecord i h'`. -/
def PerfectRecall (x₀ : X) (i : S.M) : Prop :=
  ∀ h h' m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    S.owner m.e = i → S.owner m'.e = i → G.labelOf m = G.labelOf m' →
    G.ownRecord i h = G.ownRecord i h'

/-- **Ambiguity is resolved per true state**: the information map of every ambiguity mover
distinguishes all states, so a resolution (the ambiguity agent's part of a profile, read at the
label `(e, b)`) may depend on the true pre-event state.  Ambiguity is a feature of the world, not
of anyone's knowledge; resolutions that read a coarser information state are a different, weaker
adversary (C7).  A named predicate, outside `WF`; the views and metrics of ambiguity assume it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form

The result is the proposition: `G.info i` is injective for every ambiguity mover `i`. -/
def AmbiguityObservesState : Prop :=
  ∀ i, S.kind i = Kind.ambiguity → Function.Injective (G.info i)

/-- **Tree-shaped** from `x₀`: every state is reached by at most one history.  Under it and
`AmbiguityObservesState` a resolution of ambiguity per state and one per history are the same
thing (C7).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state

The result is the proposition: two histories from `x₀` with the same end state are equal. -/
def TreeShaped (x₀ : X) : Prop :=
  ∀ h h', G.IsHistory x₀ h → G.IsHistory x₀ h' → endState x₀ h = endState x₀ h' → h = h'

/-- **Sub-moves are instantaneous**: a move that does not end an event takes no time, and every
draw from the state that it reaches has that state as its pre-event state, so that nothing happens
between the sub-moves of one event.  The duration of an event sits on the move that ends it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `[NoWait D]`: the law of no wait

The result is the proposition: every move `m` with `wp = false` has `G.hold m = NoWait.noWait`,
and every charged draw from `m.dst` has pre-event state `m.dst`. -/
def InstantSubmoves [NoWait D] : Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = false →
    G.hold m = NoWait.noWait ∧ ∀ p, (G.pre m.dst).Charges p → p.2 = m.dst

/-- **The law of the waiting time depends on the state and the draw only**: the named special
case of the finest model, for forms in which every event is one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0

The result is the proposition: two moves with the same source, event type and pre-event state
have the same law of the waiting time. -/
def DrawOnly : Prop :=
  ∀ m m', G.IsMove m → G.IsMove m' → m.src = m'.src → m.e = m'.e → m.y = m'.y →
    G.hold m = G.hold m'

/-- **The world time is in the state** (ruling 48 (b)): `t x` is the time at the state `x`; the law
of the waiting time of every move that ends an event is the fixed duration, `fixed d`, from the time
at its source to the time at its landing state, and a sub-move leaves the time unchanged (its law is
the law of no wait under `InstantSubmoves`).  A model is brought into this form by splitting its
states by the times at which they are reached (the models are acyclic, the rank law); the age of a
pending wait is then read from the state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `[Sub K]`: times are subtracted
* `fixed`: the law of a fixed duration (for the finite family, `WaitLaw.fixed`)
* `t`: the time at each state

The result is the proposition: a waypoint move has law `fixed (t dst - t src)`, a sub-move has
`t dst = t src`. -/
def TimeInState [Sub K] (fixed : K → D) (t : X → K) : Prop :=
  ∀ m, G.IsMove m →
    (G.wp m.e m.y = true → G.hold m = fixed (t m.dst - t m.src)) ∧
    (G.wp m.e m.y = false → t m.dst = t m.src)

/-- every play ends with a waypoint move (no event is cut in the middle)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0

The result is the proposition: a move into a terminal state is a waypoint move. -/
def WaypointBeforeEnd : Prop :=
  ∀ m, G.IsMove m → G.isTerminal m.dst = true → G.wp m.e m.y = true

end Named

end EventGameForm

/-! ### Policies and profiles (F4) -/

/-- A behavioural policy profile: for every label `(e, b)` a weighted list of actions.  The part
of mover `i` is the restriction to the event types owned by `i`; a resolution of ambiguity is the
part of the ambiguity agent (F6); chance has the trivial policy on its single action.
Mathematically `π(e, b) ∈ Δ(A)`, the law of the action of the owner of `e` in information
state `b`.

* `S`: the signature
* `K`: the scalars, the type of the probabilities

The result is the type `S.E → S.B → FinDist K S.A`. -/
abbrev Profile (S : GameSig) (K : Type) : Type := S.E → S.B → FinDist K S.A

namespace Profile

variable {S : GameSig} {K : Type}

/-- the deterministic profile of a pure strategy profile: `δ_{f e b}` at every label.

* `S`: the signature
* `K`: the scalars
* `[One K]`: the probability 1
* `f`: the pure strategy profile, an action for every label

The result is a profile. -/
def pure [One K] (f : S.E → S.B → S.A) : Profile S K := fun e b => FinDist.pure (f e b)

/-- a profile is pure: it is `pure f` for some pure strategy profile `f`.

* `S`: the signature
* `K`: the scalars
* `[One K]`: the probability 1
* `π`: the profile

The result is a proposition. -/
def IsPure [One K] (π : Profile S K) : Prop := ∃ f, π = pure f

/-- replace the policy of mover `i` by that of `σ`; all other movers keep theirs.  No casts.

* `S`: the signature
* `K`: the scalars
* `π`: the profile that is changed
* `i`: the mover whose policy is replaced
* `σ`: the profile whose part for `i` is taken

The result is the profile equal to `σ` on the event types owned by `i` and to `π` elsewhere. -/
def update (π : Profile S K) (i : S.M) (σ : Profile S K) : Profile S K :=
  fun e => if S.owner e = i then σ e else π e

/-- replace the policies of a group of movers

* `S`: the signature
* `K`: the scalars
* `π`: the profile that is changed
* `g`: the group, as a Boolean function on movers
* `σ`: the profile whose part for the group is taken

The result is the profile equal to `σ` on the event types owned by `g` and to `π` elsewhere. -/
def updateGroup (π : Profile S K) (g : S.M → Bool) (σ : Profile S K) : Profile S K :=
  fun e => if g (S.owner e) then σ e else π e

/-- After `update` the owner of `e` plays `σ` at `e`.

* `S`: the signature
* `K`: the scalars
* `π`, `σ`: the old profile and the profile taken
* `e`: the event type

The result is `π.update (S.owner e) σ e = σ e`. -/
@[simp] theorem update_owner (π σ : Profile S K) (e : S.E) :
    π.update (S.owner e) σ e = σ e := by simp [update]

/-- Replacing one mover is replacing the group of that mover alone.

* `S`: the signature
* `K`: the scalars
* `π`, `σ`: the old profile and the profile taken
* `i`: the mover

The result is `π.update i σ = π.updateGroup (fun j => decide (j = i)) σ`. -/
theorem update_eq_updateGroup (π σ : Profile S K) (i : S.M) :
    π.update i σ = π.updateGroup (fun j => decide (j = i)) σ := by
  funext e
  simp [update, updateGroup]

/-- After `update` the event types of the other movers keep their policy.

* `S`: the signature
* `K`: the scalars
* `π`, `σ`: the old profile and the profile taken
* `i`: the mover replaced
* `e`: the event type
* `h`: the owner of `e` is not `i`

The result is `π.update i σ e = π e`. -/
theorem update_other (π σ : Profile S K) (i : S.M) (e : S.E) (h : S.owner e ≠ i) :
    π.update i σ e = π e := by simp [update, h]

/-- change of scalars: `φ` applied to every weight of every policy.

* `S`: the signature
* `K`: the old scalars
* `L`: the new scalars
* `φ`: the function applied to the weights
* `π`: the profile over `K`

The result is a profile over `L`. -/
def mapK {L : Type} (φ : K → L) (π : Profile S K) : Profile S L := fun e b => (π e b).mapK φ

/-- at every label, only actions of the menu are charged

* `S`: the signature
* `K`: the scalars
* `[Zero K]`: the weight 0
* `π`: the profile

The result is the proposition `∀ e b a, (π e b).Charges a → a ∈ S.menu e b`. -/
def OnMenu [Zero K] (π : Profile S K) : Prop := ∀ e b a, (π e b).Charges a → a ∈ S.menu e b

/-- **A profile that is a policy**: at every label only actions of the menu are charged, and where
the menu is not empty the policy is a probability.

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `π`: the profile

The result is a proposition, the conjunction of the two fields. -/
structure IsPolicy [Semiring K] [PartialOrder K] (π : Profile S K) : Prop where
  /-- only actions of the menu are charged, at every label

  * `S`, `K`, `[Semiring K]`, `[PartialOrder K]`, `π`: as in `IsPolicy`
  * `self`: the proof that `π` is a policy -/
  onMenu : π.OnMenu
  /-- a probability where the menu is not empty

  * `S`, `K`, `[Semiring K]`, `[PartialOrder K]`, `π`: as in `IsPolicy`
  * `self`: the proof that `π` is a policy
  * `e`: the event type
  * `b`: the information state -/
  prob : ∀ e b, S.menu e b ≠ [] → (π e b).IsProb

/-- Boolean checker for `IsPolicy` on enumerated event types and information states

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, with a decidable order
* `[Enum S.E]`, `[Enum S.B]`: the enumerations of the event types and information states
* `π`: the profile

The result is `true` iff `π` is a policy (`isPolicyB_iff`). -/
def isPolicyB [Semiring K] [LinearOrder K] [Enum S.E] [Enum S.B] (π : Profile S K) : Bool :=
  (Enum.elems (α := S.E)).all fun e => (Enum.elems (α := S.B)).all fun b =>
    ((π e b).support.all fun a => decide (a ∈ S.menu e b)) &&
      ((S.menu e b).isEmpty || (π e b).isProbB)

/-- The checker `isPolicyB` decides `IsPolicy`.

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, with a decidable order
* `[Enum S.E]`, `[Enum S.B]`: the enumerations of the event types and information states
* `π`: the profile

The result is `π.isPolicyB = true ↔ π.IsPolicy`. -/
theorem isPolicyB_iff [Semiring K] [LinearOrder K] [Enum S.E] [Enum S.B] (π : Profile S K) :
    π.isPolicyB = true ↔ π.IsPolicy := by
  simp only [isPolicyB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, FinDist.isProbB_iff,
    decide_eq_true_eq, List.isEmpty_iff, FinDist.mem_support_iff, Enum.forall_mem]
  constructor
  · intro h
    exact ⟨fun e b a ha => (h e b).1 a ha, fun e b hne => ((h e b).2).resolve_left hne⟩
  · intro h e b
    exact ⟨fun a ha => h.onMenu e b a ha, or_iff_not_imp_left.2 (h.prob e b)⟩

/-- the profile that plays the first action of every menu (the zero list on an empty menu)

* `S`: the signature
* `K`: the scalars
* `[Zero K]`, `[One K]`: the weights 0 and 1

The result is a pure profile. -/
def first [Zero K] [One K] : Profile S K := fun e b =>
  match S.menu e b with
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-- **every signature has a profile that is a policy**, so theorems with the hypothesis `IsPolicy`
are not vacuous for any game form

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring

The result is `first.IsPolicy`. -/
theorem first_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (first : Profile S K).IsPolicy := by
  constructor
  · intro e b a ha
    obtain ⟨w, hw, -⟩ := ha
    unfold first at hw
    split at hw
    · simp [FinDist.zero] at hw
    · next a' l h =>
      simp only [FinDist.pure, List.mem_singleton, Prod.mk.injEq] at hw
      rw [h, hw.1]
      exact List.mem_cons_self
  · intro e b hne
    unfold first
    split
    · next h => exact absurd h hne
    · exact FinDist.isProb_pure _

/-- Some profile is a policy.

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring

The result is `∃ π : Profile S K, π.IsPolicy`. -/
theorem exists_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    ∃ π : Profile S K, π.IsPolicy := ⟨first, first_isPolicy⟩

end Profile

/-! ### State policies and joint policies

The machinery of the core reads a **state policy**: a weighted list of actions for every pair of
an event type and a pre-event state.  A profile lifts to one (`EventGameForm.lift`): the owner of
the event reads its information state.  A **joint policy** of a group of movers reads the tuple
of the members' information states and nothing else of the state (`InfoPolicy`, ruling 12); it
lifts by `EventGameForm.liftInfo`, and the state policies that read nothing else are exactly the
lifts (`StatePolicy.readsInfo_iff`). -/

/-- a state policy: for every event type and pre-event state a weighted list of actions; what the
machinery reads, `σ(e, y) ∈ Δ(A)`.

* `S`: the signature
* `X`: the states
* `K`: the scalars

The result is the type `S.E → X → FinDist K S.A`. -/
abbrev StatePolicy (S : GameSig) (X K : Type) : Type := S.E → X → FinDist K S.A

/-- a joint policy of a group of movers: for every event type a weighted list of actions, given
the tuple of the members' information states (`none` for the movers outside the group)

* `S`: the signature
* `K`: the scalars

The result is the type `S.E → (S.M → Option S.B) → FinDist K S.A`. -/
abbrev InfoPolicy (S : GameSig) (K : Type) : Type := S.E → (S.M → Option S.B) → FinDist K S.A

namespace EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

/-- the state policy of a profile: the owner of the event reads its information state

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form (its information maps)
* `π`: the profile

The result is the state policy `(e, y) ↦ π e (G.infoAt e y)`. -/
def lift (π : Profile S K) : StatePolicy S X K := fun e y => π e (G.infoAt e y)

/-- the tuple of the information states of the members of a group

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `grp`: the group, as a Boolean function on movers
* `y`: the state

The result is `i ↦ some (G.info i y)` for the members and `none` for the others. -/
def infoTuple (grp : S.M → Bool) (y : X) : S.M → Option S.B :=
  fun i => if grp i = true then some (G.info i y) else none

/-- the state policy of a joint policy of a group

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `grp`: the group
* `τ`: the joint policy

The result is the state policy `(e, y) ↦ τ e (G.infoTuple grp y)`. -/
def liftInfo (grp : S.M → Bool) (τ : InfoPolicy S K) : StatePolicy S X K :=
  fun e y => τ e (G.infoTuple grp y)

end EventGameForm

namespace StatePolicy

variable {S : GameSig} {X K D : Type}

/-- at every pair of an event type and a pre-event state, only actions of the menu are
charged

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the weight 0
* `σ`: the state policy
* `G`: the game form whose menus are read

The result is the proposition `∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y`. -/
def OnMenu [Zero K] (σ : StatePolicy S X K) (G : EventGameForm S X K D) : Prop :=
  ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y

/-- **A state policy that is a policy** of a form: on the menu, and a probability at every pair of
an event type and a pre-event state whose menu is not empty

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `σ`: the state policy
* `G`: the game form

The result is a proposition, the conjunction of the two fields. -/
structure IsPolicy [Semiring K] [PartialOrder K] (σ : StatePolicy S X K)
    (G : EventGameForm S X K D) : Prop where
  /-- only actions of the menu are charged, at every pair

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `σ`, `G`: as in `IsPolicy`
  * `self`: the proof that `σ` is a policy of `G` -/
  onMenu : σ.OnMenu G
  /-- a probability where the menu is not empty

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `σ`, `G`: as in `IsPolicy`
  * `self`: the proof that `σ` is a policy of `G`
  * `e`: the event type
  * `y`: the pre-event state -/
  prob : ∀ e y, G.menuAt e y ≠ [] → (σ e y).IsProb

/-- **A policy at the draws** of a form: on the menu at every pair, and a probability at every draw
that the form makes from some state, where the menu is not empty.  The laws of the closed
kernels ask this.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `σ`: the state policy
* `G`: the game form

The result is a proposition, the conjunction of the two fields. -/
structure IsPolicyAtDraws [Semiring K] [PartialOrder K] (σ : StatePolicy S X K)
    (G : EventGameForm S X K D) : Prop where
  /-- only actions of the menu are charged, at every pair

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `σ`, `G`: as in `IsPolicyAtDraws`
  * `self`: the proof that `σ` is a policy at the draws of `G` -/
  onMenu : σ.OnMenu G
  /-- a probability at every draw of the form whose menu is not empty

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `σ`, `G`: as in `IsPolicyAtDraws`
  * `self`: the proof that `σ` is a policy at the draws of `G`
  * `x`: the state
  * `p`: the draw `(e, y)` -/
  prob : ∀ x p, (G.pre x).Charges p → G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb

/-- a state policy that is a policy of the form is a policy at its draws

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `σ`: the state policy
* `G`: the game form
* `h`: `σ` is a policy of `G`

The result is `σ.IsPolicyAtDraws G`. -/
theorem IsPolicy.atDraws [Semiring K] [PartialOrder K] {σ : StatePolicy S X K}
    {G : EventGameForm S X K D} (h : σ.IsPolicy G) : σ.IsPolicyAtDraws G :=
  ⟨h.onMenu, fun _ p _ hne => h.prob p.1 p.2 hne⟩

/-- replace the policies of a group of movers

* `S`, `X`, `K`: the signature, states and scalars
* `σ`: the state policy that is changed
* `g`: the group, as a Boolean function on movers
* `σ'`: the state policy whose part for the group is taken

The result is the state policy equal to `σ'` on the event types owned by `g`, to `σ` elsewhere.
-/
def updateGroup (σ : StatePolicy S X K) (g : S.M → Bool) (σ' : StatePolicy S X K) :
    StatePolicy S X K :=
  fun e => if g (S.owner e) then σ' e else σ e

/-- replace the policy of mover `i` by that of `σ'`; all other movers keep theirs

* `S`, `X`, `K`: the signature, states and scalars
* `σ`: the state policy that is changed
* `i`: the mover whose policy is replaced
* `σ'`: the state policy whose part for `i` is taken

The result is the state policy equal to `σ'` on the event types owned by `i`, to `σ` elsewhere.
-/
def update (σ : StatePolicy S X K) (i : S.M) (σ' : StatePolicy S X K) : StatePolicy S X K :=
  fun e => if S.owner e = i then σ' e else σ e

/-- Replacing one mover is replacing the group of that mover alone.

* `S`, `X`, `K`: the signature, states and scalars
* `σ`, `σ'`: the old state policy and the one taken
* `i`: the mover

The result is `σ.update i σ' = σ.updateGroup (fun j => decide (j = i)) σ'`. -/
private theorem update_eq_updateGroup (σ σ' : StatePolicy S X K) (i : S.M) :
    σ.update i σ' = σ.updateGroup (fun j => decide (j = i)) σ' := by
  funext e
  simp [update, updateGroup]

/-- change of scalars: `φ` applied to every weight.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `φ`: the function applied to the weights
* `σ`: the state policy over `K`

The result is a state policy over `L`. -/
def mapK {L : Type} (φ : K → L) (σ : StatePolicy S X K) : StatePolicy S X L :=
  fun e y => (σ e y).mapK φ

/-- **reads the information states of a group** (ruling 12): on the event types of the group,
the state policy reads the pre-event state only through the tuple of the members' information
states

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form (its information maps)
* `grp`: the group
* `σ`: the state policy

The result is the proposition: at an event type of the group, two pre-event states with the
same information states of all members get the same law. -/
def ReadsInfo (G : EventGameForm S X K D) (grp : S.M → Bool) (σ : StatePolicy S X K) : Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y',
    (∀ i, grp i = true → G.info i y = G.info i y') → σ e y = σ e y'

end StatePolicy

/-- the lift of a joint policy reads the information states of its group, by construction

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `grp`: the group
* `τ`: the joint policy

The result is `(G.liftInfo grp τ).ReadsInfo G grp`. -/
theorem EventGameForm.liftInfo_readsInfo {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)
    (grp : S.M → Bool) (τ : InfoPolicy S K) : (G.liftInfo grp τ).ReadsInfo G grp := by
  intro e _ y y' h
  have ht : G.infoTuple grp y = G.infoTuple grp y' := by
    funext i
    unfold EventGameForm.infoTuple
    split_ifs with hi
    · rw [h i hi]
    · rfl
  simp only [EventGameForm.liftInfo, ht]

/-- **the state policies that read the information states of a group are the lifts of joint
policies of the group**, on the group's event types (classical choice of a state for every
tuple)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `grp`: the group
* `σ`: the state policy

The result is `σ.ReadsInfo G grp ↔ ∃ τ, ∀ e, grp (S.owner e) = true → σ e = G.liftInfo grp τ e`.
-/
theorem StatePolicy.readsInfo_iff {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)
    (grp : S.M → Bool) (σ : StatePolicy S X K) :
    σ.ReadsInfo G grp ↔
      ∃ τ : InfoPolicy S K, ∀ e, grp (S.owner e) = true → σ e = G.liftInfo grp τ e := by
  classical
  constructor
  · intro hσ
    refine ⟨fun e t => if h : ∃ y, G.infoTuple grp y = t then σ e h.choose else FinDist.zero,
      fun e he => ?_⟩
    funext y
    have hex : ∃ y', G.infoTuple grp y' = G.infoTuple grp y := ⟨y, rfl⟩
    rw [EventGameForm.liftInfo, dite_eq_left_of_eq_true (eq_true hex)]
    refine hσ e he _ _ fun i hi => ?_
    have h := congrFun hex.choose_spec i
    simp only [EventGameForm.infoTuple, hi, ↓reduceIte, Option.some.injEq] at h
    exact h.symm
  · rintro ⟨τ, hτ⟩ e he y y' h
    rw [hτ e he]
    exact G.liftInfo_readsInfo grp τ e he y y' h

/-! #### Closing a model with believed behaviour and an own profile -/

/-- the believed players, for the modeller's own movers `own` (ruling 17): the players that are
not its own

* `S`: the signature
* `own`: the modeller's own movers
* `i`: the mover

The result is `true` iff `i` is a player and not in `own`. -/
def believed (S : GameSig) (own : S.M → Bool) (i : S.M) : Bool :=
  decide (S.kind i = Kind.player) && !own i

/-- **the state policy of a closed model**: the believed players follow the joint policy `τ`,
which reads the tuple of their information states; the other movers (the modeller's own movers,
chance, the ambiguity agent) follow the profile `π`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `own`: the modeller's own movers
* `π`: the profile of the movers that are not believed
* `τ`: the joint policy of the believed players

The result is a state policy. -/
def EventGameForm.closeWith {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)
    (own : S.M → Bool) (π : Profile S K) (τ : InfoPolicy S K) : StatePolicy S X K := fun e y =>
  if believed S own (S.owner e) = true then G.liftInfo (believed S own) τ e y
  else π e (G.infoAt e y)

namespace InfoPolicy

variable {S : GameSig} {X K D : Type}

/-- **a joint policy that is a policy on a group**: its lift is on the menu at every pair of an
event type of the group and a pre-event state, and a probability at the draws of the form that
belong to the group, where the menu is not empty

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `τ`: the joint policy
* `G`: the game form
* `grp`: the group

The result is a proposition, the conjunction of the two fields. -/
structure IsPolicyOn [Semiring K] [PartialOrder K] (τ : InfoPolicy S K) (G : EventGameForm S X K D)
    (grp : S.M → Bool) : Prop where
  /-- only actions of the menu are charged, at the group's event types

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `τ`, `G`, `grp`: as in `IsPolicyOn`
  * `self`: the proof that `τ` is a policy on `grp`
  * `e`: the event type -/
  onMenu : ∀ e, grp (S.owner e) = true → ∀ y a,
    (G.liftInfo grp τ e y).Charges a → a ∈ G.menuAt e y
  /-- a probability at the group's draws whose menu is not empty

  * `S`, `X`, `K`, `D`, `[Semiring K]`, `[PartialOrder K]`, `τ`, `G`, `grp`: as in `IsPolicyOn`
  * `self`: the proof that `τ` is a policy on `grp`
  * `x`: the state
  * `p`: the draw `(e, y)` -/
  prob : ∀ x p, (G.pre x).Charges p → grp (S.owner p.1) = true → G.menuAt p.1 p.2 ≠ [] →
    (G.liftInfo grp τ p.1 p.2).IsProb

/-- **uncorrelated on a group**, up to denotation: every member's law is a function of its own
information state

* `S`: the signature
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring (for the denotations)
* `τ`: the joint policy
* `grp`: the group

The result is the proposition: some profile `π` has `τ e t` denote `π e b` whenever the owner
of `e` is in the group and its entry in the tuple `t` is `some b`. -/
def Uncorrelated [Semiring K] (τ : InfoPolicy S K) (grp : S.M → Bool) : Prop :=
  ∃ π : Profile S K, ∀ e, grp (S.owner e) = true → ∀ t b, t (S.owner e) = some b →
    (τ e t).toFinsupp = (π e b).toFinsupp

/-- **uncorrelated at the draws of a form**: at every draw that the form makes for a member of
the group, the law of the action is a function of that member's own information state

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `τ`: the joint policy
* `G`: the game form
* `grp`: the group

The result is the proposition: some profile `π` matches the lift of `τ`, up to denotation, at
every charged draw of a member of the group. -/
def UncorrelatedAtDraws [Semiring K] (τ : InfoPolicy S K) (G : EventGameForm S X K D)
    (grp : S.M → Bool) : Prop :=
  ∃ π : Profile S K, ∀ x p, (G.pre x).Charges p → grp (S.owner p.1) = true →
    (G.liftInfo grp τ p.1 p.2).toFinsupp = (π p.1 (G.infoAt p.1 p.2)).toFinsupp

/-- uncorrelated on a group implies uncorrelated at the draws of every form

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `τ`: the joint policy
* `grp`: the group
* `h`: `τ` is uncorrelated on `grp`
* `G`: the game form

The result is `τ.UncorrelatedAtDraws G grp`. -/
theorem Uncorrelated.atDraws [Semiring K] {τ : InfoPolicy S K} {grp : S.M → Bool}
    (h : τ.Uncorrelated grp) (G : EventGameForm S X K D) : τ.UncorrelatedAtDraws G grp := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π, fun x p _ hg => hπ p.1 hg _ _ ?_⟩
  simp [EventGameForm.infoTuple, EventGameForm.infoAt, hg]

end InfoPolicy

/-- **the state policy of a closed model is a policy at the draws**, for an own profile that is a
policy and a joint policy that is a policy on the believed players

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `G`: the game form
* `own`: the modeller's own movers
* `π`: the profile of the movers that are not believed
* `hπ`: `π` is a policy
* `τ`: the joint policy of the believed players
* `hτ`: `τ` is a policy on the believed players

The result is `(G.closeWith own π τ).IsPolicyAtDraws G`. -/
theorem EventGameForm.closeWith_isPolicy {S : GameSig} {X K D : Type} [Semiring K] [PartialOrder K]
    (G : EventGameForm S X K D) (own : S.M → Bool) {π : Profile S K} (hπ : π.IsPolicy)
    {τ : InfoPolicy S K} (hτ : τ.IsPolicyOn G (believed S own)) :
    (G.closeWith own π τ).IsPolicyAtDraws G := by
  refine ⟨fun e y a ha => ?_, fun x p hp hne => ?_⟩
  · unfold EventGameForm.closeWith at ha
    split_ifs at ha with h
    · exact hτ.onMenu e h y a ha
    · exact hπ.onMenu e _ a ha
  · unfold EventGameForm.closeWith
    split_ifs with h
    · exact hτ.prob x p hp h hne
    · exact hπ.prob p.1 _ hne

namespace EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

/-! ### Closing a model

The closed kernels are built from `bind`, `map` and `reweight` only. -/

section Closed

variable [Semiring K]

/-- the undiscounted law of one move from `x` under the state policy `σ`:
`R(x; e, y) · σ(a | e, y) · L_e(y, a; x′)`, as a weighted list of moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `σ`: the state policy
* `x`: the source state

The result is a weighted list of moves from `x`. -/
def moveLaw (σ : StatePolicy S X K) (x : X) : FinDist K (Move S X) :=
  (G.pre x).bind fun p =>
    (σ p.1 p.2).bind fun a =>
      (G.land p.1 p.2 a).map fun x' => ⟨x, p.1, p.2, a, x'⟩

/-- the law of one move from `x` under `σ`, every move weighted by `w`: the weight of a move is
known only once the landing state is drawn, so the finished move is reweighted

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `w`: the weight of each move (for example `G.weight δ`)
* `σ`: the state policy
* `x`: the source state

The result is a weighted list of moves from `x`. -/
def moveLawAt (w : Move S X → K) (σ : StatePolicy S X K) (x : X) : FinDist K (Move S X) :=
  (G.moveLaw σ x).reweight w

/-- the closed one-step kernel with the weight `w` of every move: the landing states of
`moveLawAt w σ x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `w`: the weight of each move
* `σ`: the state policy

The result is a kernel given by data on the states. -/
def stepAt (w : Move S X → K) (σ : StatePolicy S X K) : FinKernel K X X := fun x =>
  (G.moveLawAt w σ x).map Move.dst

/-- the closed undiscounted one-step kernel

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `σ`: the state policy

The result is a kernel given by data on the states. -/
def step (σ : StatePolicy S X K) : FinKernel K X X := fun x => (G.moveLaw σ x).map Move.dst

/-- the denotation of the closed kernel, as a composition of the denotations of the data

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`: the state policy
* `x`: the source state

The result is that `(G.step σ x).toFinsupp` is the image under `Move.dst` of the composition
of `pre`, `σ` and `land`. -/
theorem step_toFinsupp (σ : StatePolicy S X K) (x : X) :
    (G.step σ x).toFinsupp
      = Meas.map Move.dst (Meas.bind (G.pre x).toFinsupp fun p =>
          Meas.bind (σ p.1 p.2).toFinsupp fun a =>
            Meas.map (fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X))
              (G.land p.1 p.2 a).toFinsupp) := by
  simp only [step, moveLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_bind]

/-- a move charged by the law of one move is a move of the game form from `x`, and its action is
charged by the state policy

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `x`: the source state
* `m`: the move
* `h`: `G.moveLaw σ x` charges `m`

The result is `m.src = x ∧ G.IsMove m ∧ (σ m.e m.y).Charges m.a`. -/
theorem moveLaw_charges {σ : StatePolicy S X K} (hσ : σ.OnMenu G) {x : X} {m : Move S X}
    (h : (G.moveLaw σ x).Charges m) :
    m.src = x ∧ G.IsMove m ∧ (σ m.e m.y).Charges m.a := by
  obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind h
  obtain ⟨a, ha, h2⟩ := FinDist.Charges.of_bind h1
  obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h2
  exact ⟨rfl, ⟨hp, hσ _ _ a ha, hx'⟩, ha⟩

/-- the same with weights

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each move
* `x`: the source state
* `m`: the move
* `h`: `G.moveLawAt w σ x` charges `m`

The result is `m.src = x ∧ G.IsMove m ∧ (σ m.e m.y).Charges m.a`. -/
theorem moveLawAt_charges {σ : StatePolicy S X K} (hσ : σ.OnMenu G) {w : Move S X → K} {x : X}
    {m : Move S X} (h : (G.moveLawAt w σ x).Charges m) :
    m.src = x ∧ G.IsMove m ∧ (σ m.e m.y).Charges m.a :=
  G.moveLaw_charges hσ (FinDist.charges_reweight h)

/-! #### Laws of the closed kernels -/

/-- the weight of every move lies in `[0, 1]`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `w`: the weight of each move

The result is the proposition `∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1`. -/
def UnitWeight [PartialOrder K] (w : Move S X → K) : Prop :=
  ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ 1

section Laws

variable [PartialOrder K] [IsOrderedRing K]

/-- the pre-event kernel of a well-formed game form is a sub-probability (mass zero at terminal
states)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `x`: the state

The result is `(G.pre x).IsSubProb`. -/
theorem pre_isSubProb [WaitWF D] (hG : G.WF) (x : X) : (G.pre x).IsSubProb := by
  rcases hG.pre_mass x with ht | hm
  · refine ⟨hG.pre_nonneg x, ?_⟩
    have he : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
    simp [FinDist.mass, he]
  · exact ⟨hG.pre_nonneg x, hm.le⟩

/-- the inner stage of a move (the owner's action, then the landing) is a probability at every
charged draw

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the source state
* `p`: the draw `(e, y)`
* `hch`: `G.pre x` charges `p`

The result is that the law of the move after the draw `p` is a probability. -/
theorem moveInner_isProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {x : X}
    {p : S.E × X} (hch : (G.pre x).Charges p) :
    ((σ p.1 p.2).bind fun a =>
      (G.land p.1 p.2 a).map fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X)).IsProb :=
  FinDist.IsProb.bind (hσ.prob x p hch (hG.menu_ok x p hch).1)
    fun q hq hqw => (hG.land_prob x p hch q.1 (hσ.onMenu _ _ q.1 ⟨q.2, hq, hqw⟩)).map _

/-- at a non-terminal state the undiscounted law of one move is a probability

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the source state
* `ht`: `x` is not terminal

The result is `(G.moveLaw σ x).IsProb`. -/
theorem moveLaw_isProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {x : X}
    (ht : G.isTerminal x = false) : (G.moveLaw σ x).IsProb :=
  FinDist.IsProb.bind ⟨hG.pre_nonneg x, (hG.pre_mass x).resolve_left (by simp [ht])⟩
    fun p hp hw => G.moveInner_isProb hG hσ ⟨p.2, hp, hw⟩

/-- the closed undiscounted kernel is a probability at every non-terminal state

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the source state
* `ht`: `x` is not terminal

The result is `(G.step σ x).IsProb`. -/
theorem step_isProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {x : X} (ht : G.isTerminal x = false) : (G.step σ x).IsProb :=
  (G.moveLaw_isProb hG hσ ht).map _

/-- the undiscounted law of one move is a sub-probability (mass zero at terminal states)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the source state

The result is `(G.moveLaw σ x).IsSubProb`. -/
theorem moveLaw_isSubProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    (x : X) :
    (G.moveLaw σ x).IsSubProb :=
  FinDist.IsSubProb.bind (G.pre_isSubProb hG x)
    fun p hp hw => (G.moveInner_isProb hG hσ ⟨p.2, hp, hw⟩).isSubProb

/-- the weighted law of one move is a sub-probability, for weights in `[0, 1]`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `hw`: every weight lies in `[0, 1]`
* `x`: the source state

The result is `(G.moveLawAt w σ x).IsSubProb`. -/
theorem moveLawAt_isSubProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w) (x : X) :
    (G.moveLawAt w σ x).IsSubProb :=
  FinDist.IsSubProb.reweight (G.moveLaw_isSubProb hG hσ x) fun p hp hne =>
    hw p.1 (G.moveLaw_charges hσ.onMenu ⟨p.2, hp, hne⟩).2.1

/-- **the weighted closed kernel is a sub-probability**, on the data and on the reference
layer

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `hw`: every weight lies in `[0, 1]`
* `x`: the source state

The result is `(G.stepAt w σ x).IsSubProb` (for the denotation: `stepAt_toFinsupp_isSubProb`).
-/
theorem stepAt_isSubProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G)
    {w : Move S X → K} (hw : G.UnitWeight w) (x : X) : (G.stepAt w σ x).IsSubProb :=
  (G.moveLawAt_isSubProb hG hσ hw x).map _

/-- The weighted closed kernel is a sub-probability on the reference layer.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move
* `hw`: every weight lies in `[0, 1]`
* `x`: the source state

The result is `Meas.IsSubProb (G.stepAt w σ x).toFinsupp`. -/
theorem stepAt_toFinsupp_isSubProb [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G)
    {w : Move S X → K} (hw : G.UnitWeight w) (x : X) :
    Meas.IsSubProb (G.stepAt w σ x).toFinsupp :=
  (G.stepAt_isSubProb hG hσ hw x).toFinsupp

end Laws

/-! #### Deviations

A group of movers that owns no charged draw at `x` cannot change the closed kernels at `x`. The
statements are on the reference layer: the lists may differ in entries of weight zero. -/

section Deviation

variable (σ σ' : StatePolicy S X K) (g : S.M → Bool) {x : X}
  (h : ∀ p, (G.pre x).Charges p → g (S.owner p.1) = false)
include h

/-- If the group owns no draw from `x`, changing its policies does not change the law of one
move from `x` (up to denotation).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for the group is taken
* `g`: the group
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `g`

The result is `(G.moveLaw (σ.updateGroup g σ') x).toFinsupp = (G.moveLaw σ x).toFinsupp`. -/
theorem moveLaw_updateGroup :
    (G.moveLaw (σ.updateGroup g σ') x).toFinsupp = (G.moveLaw σ x).toFinsupp :=
  FinDist.toFinsupp_bind_congr _ fun p hp => by
    simp only [StatePolicy.updateGroup, h p hp, Bool.false_eq_true, ↓reduceIte]

/-- The same with weights.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for the group is taken
* `g`: the group
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `g`
* `w`: the weight of each move

The result is the equality of the denotations of `G.moveLawAt w` under the two policies. -/
theorem moveLawAt_updateGroup (w : Move S X → K) :
    (G.moveLawAt w (σ.updateGroup g σ') x).toFinsupp = (G.moveLawAt w σ x).toFinsupp := by
  simp only [moveLawAt, FinDist.toFinsupp_reweight, G.moveLaw_updateGroup σ σ' g h]

/-- **the deviation lemma**, with weights

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for the group is taken
* `g`: the group
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `g`
* `w`: the weight of each move

The result is `(G.stepAt w (σ.updateGroup g σ') x).toFinsupp = (G.stepAt w σ x).toFinsupp`. -/
theorem stepAt_updateGroup (w : Move S X → K) :
    (G.stepAt w (σ.updateGroup g σ') x).toFinsupp = (G.stepAt w σ x).toFinsupp := by
  simp only [stepAt, FinDist.toFinsupp_map, G.moveLawAt_updateGroup σ σ' g h w]

/-- **the deviation lemma**, undiscounted

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for the group is taken
* `g`: the group
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `g`

The result is `(G.step (σ.updateGroup g σ') x).toFinsupp = (G.step σ x).toFinsupp`. -/
theorem step_updateGroup :
    (G.step (σ.updateGroup g σ') x).toFinsupp = (G.step σ x).toFinsupp := by
  simp only [step, FinDist.toFinsupp_map, G.moveLaw_updateGroup σ σ' g h]

end Deviation

/-- the deviation lemma for one mover, with weights

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for `i` is taken
* `i`: the mover
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `i`
* `w`: the weight of each move

The result is `(G.stepAt w (σ.update i σ') x).toFinsupp = (G.stepAt w σ x).toFinsupp`. -/
theorem stepAt_update (σ σ' : StatePolicy S X K) (i : S.M) {x : X}
    (h : ∀ p, (G.pre x).Charges p → S.owner p.1 ≠ i) (w : Move S X → K) :
    (G.stepAt w (σ.update i σ') x).toFinsupp = (G.stepAt w σ x).toFinsupp := by
  rw [StatePolicy.update_eq_updateGroup]
  exact G.stepAt_updateGroup σ σ' _ (fun p hp => by simpa using h p hp) w

/-- the deviation lemma for one mover, undiscounted

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`, `σ'`: the state policy and the one whose part for `i` is taken
* `i`: the mover
* `x`: the source state
* `h`: no charged draw from `x` belongs to an event type owned by `i`

The result is `(G.step (σ.update i σ') x).toFinsupp = (G.step σ x).toFinsupp`. -/
theorem step_update (σ σ' : StatePolicy S X K) (i : S.M) {x : X}
    (h : ∀ p, (G.pre x).Charges p → S.owner p.1 ≠ i) :
    (G.step (σ.update i σ') x).toFinsupp = (G.step σ x).toFinsupp := by
  rw [StatePolicy.update_eq_updateGroup]
  exact G.step_updateGroup σ σ' _ fun p hp => by simpa using h p hp

/-- **The path law** with fuel `n`: the weighted list of histories from `x`, a finite composition
of `moveLaw`; it stops at terminal states (an `n`-step state law would lose its mass there).
Structural in the fuel.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `σ`: the state policy

The result is a function of the fuel `n` and the start state `x`, giving a weighted list of
histories. -/
def pathLaw (σ : StatePolicy S X K) : ℕ → X → FinDist K (List (Move S X))
  | 0, _ => FinDist.pure []
  | n + 1, x =>
      if G.isTerminal x then FinDist.pure []
      else (G.moveLaw σ x).bind fun m => (pathLaw σ n m.dst).map (m :: ·)

/-- the path law from `x`: the rank bounds the number of moves, so the fuel is `G.rank x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: weights are multiplied
* `σ`: the state policy
* `x`: the start state

The result is a weighted list of histories from `x`. -/
def pathLawFrom (σ : StatePolicy S X K) (x : X) : FinDist K (List (Move S X)) :=
  G.pathLaw σ (G.rank x) x

/-- the path law of a well-formed game form under a state policy that is a policy at the draws is
a probability, for every fuel

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `n`: the fuel
* `x`: the start state

The result is `(G.pathLaw σ n x).IsProb` for every `n` and `x`. -/
theorem pathLaw_isProb [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) : ∀ n x, (G.pathLaw σ n x).IsProb := by
  intro n
  induction n with
  | zero => intro x; exact FinDist.isProb_pure _
  | succ n ih =>
    intro x
    unfold pathLaw
    split_ifs with ht
    · exact FinDist.isProb_pure _
    · apply FinDist.IsProb.bind
      · unfold moveLaw
        apply FinDist.IsProb.bind
        · exact ⟨hG.pre_nonneg x, (hG.pre_mass x).resolve_left ht⟩
        · intro p hp hw
          have hch : (G.pre x).Charges p.1 := ⟨p.2, hp, hw⟩
          have hmenu := (hG.menu_ok x p.1 hch).1
          apply FinDist.IsProb.bind (hσ.prob x p.1 hch hmenu)
          intro q hq hqw
          exact (hG.land_prob x p.1 hch q.1 (hσ.onMenu _ _ q.1 ⟨q.2, hq, hqw⟩)).map _
      · intro p _ _
        exact (ih p.1.dst).map _

/-- the denoted path law from a state is a probability measure on histories

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the start state

The result is `Meas.IsProb (G.pathLawFrom σ x).toFinsupp`. -/
theorem pathLawFrom_isProb [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (x : X) : Meas.IsProb (G.pathLawFrom σ x).toFinsupp :=
  (G.pathLaw_isProb hG σ hσ _ x).toFinsupp

/-! #### The path law lists exactly the complete histories -/

/-- The end state of `m :: h` from `x` is the end state of `h` from the landing state of `m`.

* `S`, `X`: the signature and the states
* `x`: the start state
* `m`: the first move
* `h`: the rest of the history

The result is `endState x (m :: h) = endState m.dst h`. -/
theorem endState_cons (x : X) (m : Move S X) (h : List (Move S X)) :
    endState x (m :: h) = endState m.dst h := by
  cases h with
  | nil => simp [endState]
  | cons m' t => simp [endState, List.getLast?_cons]

/-- along a history the rank drops by at least the number of moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: `G` obeys the rank law
* `h`: the history
* `x`: its start state

The result is `G.rank (endState x h) + h.length ≤ G.rank x` for every history `h` from `x`. -/
theorem rank_endState_add_length (hG : G.RankLaw) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h → G.rank (endState x h) + h.length ≤ G.rank x
  | [], x, _ => by simp [endState]
  | m :: t, x, ⟨hs, hm, ht⟩ => by
    have h1 := rank_endState_add_length hG t m.dst ht
    have h2 := hG m hm
    rw [endState_cons, List.length_cons, ← hs]
    omega

/-- A move of the game form whose action the state policy charges is charged by the law of one
move (no zero divisors, so products of non-zero weights are non-zero).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[NoZeroDivisors K]`: a semiring without zero divisors
* `σ`: the state policy
* `m`: the move
* `hm`: `m` is a move of `G`
* `ha`: `σ m.e m.y` charges `m.a`

The result is `(G.moveLaw σ m.src).Charges m`. -/
theorem moveLaw_charges_of [NoZeroDivisors K] {σ : StatePolicy S X K} {m : Move S X}
    (hm : G.IsMove m) (ha : (σ m.e m.y).Charges m.a) : (G.moveLaw σ m.src).Charges m := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  exact FinDist.charges_bind hpre
    (FinDist.charges_bind ha (FinDist.charges_map_iff.2 ⟨dst, hland, rfl⟩))

/-- soundness with fuel: a charged entry of the path law is a history, which ends at a terminal
state or uses all the fuel, and whose actions the state policy charges

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `n`: the fuel
* `x`: the start state
* `h`: the charged list of moves

The result is: for all `n`, `x`, `h` charged by `G.pathLaw σ n x`, `h` is a history from `x`
that ends terminal or has length `n`, and `σ` charges each of its actions. -/
theorem pathLaw_sound {σ : StatePolicy S X K} (hσ : σ.OnMenu G) :
    ∀ n x h, (G.pathLaw σ n x).Charges h →
      G.IsHistory x h ∧ (G.isTerminal (endState x h) = true ∨ h.length = n) ∧
        ∀ m ∈ h, (σ m.e m.y).Charges m.a := by
  intro n
  induction n with
  | zero =>
    intro x h hc
    obtain rfl := FinDist.Charges.of_pure hc
    simp [IsHistory]
  | succ n ih =>
    intro x h hc
    unfold pathLaw at hc
    split_ifs at hc with ht
    · obtain rfl := FinDist.Charges.of_pure hc
      simp [IsHistory, endState, ht]
    · obtain ⟨m, hm, h1⟩ := FinDist.Charges.of_bind hc
      obtain ⟨t, ht', rfl⟩ := FinDist.charges_map_iff.1 h1
      obtain ⟨hs, hmv, ha⟩ := G.moveLaw_charges hσ hm
      obtain ⟨hh, hend, hact⟩ := ih m.dst t ht'
      refine ⟨⟨hs, hmv, hh⟩, ?_, ?_⟩
      · rw [endState_cons, List.length_cons]
        exact hend.imp id (by omega)
      · intro m' hm'
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact ha
        · exact hact m' hm'

/-- completeness with fuel: a history that ends at a terminal state, fits the fuel and whose
actions the state policy charges is charged by the path law

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[NoZeroDivisors K]`, `[Nontrivial K]`: a semiring without zero divisors,
  with `0 ≠ 1`
* `σ`: the state policy
* `n`: the fuel
* `x`: the start state
* `h`: the history

The result is: for all `n`, `x`, `h` that is a history from `x` ending at a terminal state, with
`h.length ≤ n` and charged actions, `(G.pathLaw σ n x).Charges h`. -/
theorem pathLaw_charges_of [NoZeroDivisors K] [Nontrivial K] (σ : StatePolicy S X K) :
    ∀ n x h, G.IsHistory x h → G.isTerminal (endState x h) = true → h.length ≤ n →
      (∀ m ∈ h, (σ m.e m.y).Charges m.a) → (G.pathLaw σ n x).Charges h := by
  intro n
  induction n with
  | zero =>
    intro x h _ _ hl _
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact FinDist.charges_pure _
  | succ n ih =>
    intro x h hh hend hl hact
    cases h with
    | nil =>
      have ht : G.isTerminal x = true := by simpa [endState] using hend
      unfold pathLaw
      simp only [ht, ↓reduceIte]
      exact FinDist.charges_pure _
    | cons m t =>
      obtain ⟨hs, hmv, ht⟩ := hh
      have hnt : G.isTerminal x = false := by
        obtain ⟨w, hw, -⟩ := hmv.1
        rw [← hs]
        unfold isTerminal
        exact List.isEmpty_eq_false_iff_exists_mem.2 ⟨_, hw⟩
      unfold pathLaw
      simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      refine FinDist.charges_bind (a := m)
        (hs ▸ G.moveLaw_charges_of hmv (hact m List.mem_cons_self))
        (FinDist.charges_map_iff.2 ⟨t, ih m.dst t ht ?_ ?_ ?_, rfl⟩)
      · rwa [endState_cons] at hend
      · simp only [List.length_cons] at hl; omega
      · exact fun m' hm' => hact m' (List.mem_cons_of_mem _ hm')

/-- a non-terminal state of a well-formed game form has a move, under a state policy that is a
policy at the draws

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1`
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the state
* `ht`: `x` is not terminal

The result is `∃ m, G.IsMove m ∧ m.src = x`. -/
theorem exists_move [PartialOrder K] [IsOrderedRing K] [Nontrivial K] [WaitWF D] (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {x : X} (ht : G.isTerminal x = false) :
    ∃ m, G.IsMove m ∧ m.src = x := by
  have : ∃ q ∈ (G.moveLaw σ x).entries, q.2 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, ne_eq, not_not] at hc
    have h0 : (G.moveLaw σ x).mass = 0 := List.sum_eq_zero fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
      exact hc q hq
    rw [(G.moveLaw_isProb hG hσ ht).2] at h0
    exact one_ne_zero h0
  obtain ⟨q, hq, hw⟩ := this
  obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ.onMenu ⟨q.2, hq, hw⟩
  exact ⟨q.1, hm, hs⟩

/-- **The path law lists exactly the complete histories**: those that end at a terminal state
and whose actions the state policy charges.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[NoZeroDivisors K]`, `[Nontrivial K]`: no zero divisors, and `0 ≠ 1`
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the start state
* `h`: the list of moves

The result is `(G.pathLawFrom σ x).Charges h ↔ G.IsHistory x h ∧ G.isTerminal (endState x h) =
true ∧ ∀ m ∈ h, (σ m.e m.y).Charges m.a`. -/
theorem charges_pathLawFrom_iff [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K]
    [Nontrivial K] [WaitWF D] (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (x : X)
    (h : List (Move S X)) :
    (G.pathLawFrom σ x).Charges h ↔ G.IsHistory x h ∧ G.isTerminal (endState x h) = true ∧
      ∀ m ∈ h, (σ m.e m.y).Charges m.a := by
  constructor
  · intro hc
    obtain ⟨hh, hend, hact⟩ := G.pathLaw_sound hσ.onMenu _ x h hc
    refine ⟨hh, hend.elim id fun hl => ?_, hact⟩
    have hr := G.rank_endState_add_length hG.rank_lt h x hh
    cases hte : G.isTerminal (endState x h) with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ hte
      have := hG.rank_lt m hm
      rw [hs] at this
      omega
  · rintro ⟨hh, hend, hact⟩
    exact G.pathLaw_charges_of σ _ x h hh hend (G.isHistory_length_le hG.rank_lt h x hh) hact

/-- the mass of the histories that extend `h`: the probability of reaching the node `h` of the
unfolding from `x₀` (C27)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: states are compared (for the prefix test)
* `σ`: the state policy
* `x₀`: the start state
* `h`: the history prefix

The result is the mass of the entries of `G.pathLawFrom σ x₀` that have `h` as a prefix. -/
def prefixMass [DecidableEq X] (σ : StatePolicy S X K) (x₀ : X) (h : List (Move S X)) : K :=
  ((G.pathLawFrom σ x₀).filter fun h' => h.isPrefixOf h').mass

/-- the weight of one move under `σ`: the product of the weights of its three stages

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: states are compared (for the computed weights)
* `σ`: the state policy
* `m`: the move

The result is `R(x; e, y) · σ(a | e, y) · L_e(y, a; x′)`, an element of `K`. -/
def moveWeight [DecidableEq X] (σ : StatePolicy S X K) (m : Move S X) : K :=
  (G.pre m.src).weight (m.e, m.y) * (σ m.e m.y).weight m.a
    * (G.land m.e m.y m.a).weight m.dst

/-- the weight of a history prefix: the product of the weights of its moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: states are compared
* `σ`: the state policy
* `h`: the history prefix

The result is an element of `K`. -/
def pathWeight [DecidableEq X] (σ : StatePolicy S X K) (h : List (Move S X)) : K :=
  (h.map (G.moveWeight σ)).prod

/-- statement (not proved; Stage 1): the mass of the histories that extend a history is the
product of the weights of its moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[DecidableEq X]`: states are compared
* `σ`: the state policy
* `x₀`: the start state

The result is the proposition: if `G` is well formed and `σ` a policy at its draws, then
`G.prefixMass σ x₀ h = G.pathWeight σ h` for every history `h` from `x₀`. -/
def PrefixWeightAgrees [PartialOrder K] [WaitWF D] [DecidableEq X] (σ : StatePolicy S X K)
    (x₀ : X) : Prop :=
  G.WF → σ.IsPolicyAtDraws G → ∀ h, G.IsHistory x₀ h → G.prefixMass σ x₀ h = G.pathWeight σ h

end Closed

/-! ### The staged structure of one move (C28)

One move from `x` has three stages: the draw of `(e, y)`, the owner's action `a`, the landing
`x′`.  A `Staged G β γ δ` gives one combinator per stage; the recursion on the rank composes
them.  `β` is the type of values of states, `γ` of state–action pairs (after the action), `δ` of
pending moves (after the draw).  Linear metrics, minima and maxima over a mover's actions, and
set-valued operators differ only in the combinators. -/

/-- combinators for the three stages of a move.  The one-step operator of the recursion is
`v ↦ (x ↦ draw x (e, y ↦ act x e y (a ↦ land x e y a v)))` (`Staged.step`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form whose moves are staged
* `β`: the values of states
* `γ`: the values of state–action pairs (after the action)
* `δ`: the values of pending moves (after the draw)

The result is the type of such triples of combinators. -/
structure Staged (G : EventGameForm S X K D) (β γ δ : Type) where
  /-- combine the values `q e y` of the pending moves after the draw from `x` (at a terminal
  state: the continuation value) -/
  draw : (x : X) → (S.E → X → δ) → β
  /-- combine the values `q a` of the owner's actions at the move `(x; e, y)` -/
  act : (x : X) → (e : S.E) → (y : X) → (S.A → γ) → δ
  /-- combine the values `v x′` of the landing states of the move `(x; e, y, a)` -/
  land : (x : X) → (e : S.E) → (y : X) → (a : S.A) → (X → β) → γ

namespace Staged

variable {G} {β γ δ : Type}

/-- the one-step operator of a staged recursion: `draw x (e, y ↦ act x e y (a ↦ land x e y a v))`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `x`: the state
* `v`: the values of the landing states

The result is the new value at `x`, an element of `β`. -/
def step (T : Staged G β γ δ) (x : X) (v : X → β) : β :=
  T.draw x fun e y => T.act x e y fun a => T.land x e y a v

/-- the value of a staged recursion, by backward induction on the rank

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form (its rank)
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `bot`: the starting values (irrelevant under the rank law and `Local`)

The result is the value function `rankFix G.rank T.step bot`. -/
def value (T : Staged G β γ δ) (bot : X → β) : X → β := rankFix G.rank T.step bot

/-- each stage reads its argument only where the game form has non-zero weight

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `[Zero K]`: the weight 0
* `T`: the combinators

The result is a proposition, the conjunction of the three fields. -/
structure Local [Zero K] (T : Staged G β γ δ) : Prop where
  /-- the draw stage reads `q` only at the charged draws `(e, y)` of `G.pre x`

  * `S`, `X`, `K`, `D`, `G`, `β`, `γ`, `δ`, `[Zero K]`, `T`: as in `Local`
  * `self`: the proof that `T` is local
  * `x`: the state
  * `q`, `q'`: two arguments of the draw stage -/
  draw : ∀ x q q', (∀ p, (G.pre x).Charges p → q p.1 p.2 = q' p.1 p.2) →
    T.draw x q = T.draw x q'
  /-- the action stage reads `q` only at the actions of the menu at `(e, y)`

  * `S`, `X`, `K`, `D`, `G`, `β`, `γ`, `δ`, `[Zero K]`, `T`: as in `Local`
  * `self`: the proof that `T` is local
  * `x`: the state
  * `e`: the event type
  * `y`: the pre-event state
  * `q`, `q'`: two arguments of the action stage -/
  act : ∀ x e y q q', (∀ a ∈ G.menuAt e y, q a = q' a) → T.act x e y q = T.act x e y q'
  /-- the landing stage reads `v` only at the charged landing states of `G.land e y a`

  * `S`, `X`, `K`, `D`, `G`, `β`, `γ`, `δ`, `[Zero K]`, `T`: as in `Local`
  * `self`: the proof that `T` is local
  * `x`: the state
  * `e`: the event type
  * `y`: the pre-event state
  * `a`: the action
  * `v`, `v'`: two arguments of the landing stage -/
  land : ∀ x e y a v v', (∀ x', (G.land e y a).Charges x' → v x' = v' x') →
    T.land x e y a v = T.land x e y a v'

/-- The one-step operator of a local staged recursion is local for the rank, under the rank law.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `[Zero K]`: the weight 0
* `T`: the combinators
* `hG`: `G` obeys the rank law
* `hT`: `T` is local

The result is `RankLocal G.rank T.step`. -/
theorem step_local [Zero K] {T : Staged G β γ δ} (hG : G.RankLaw) (hT : T.Local) :
    RankLocal G.rank T.step := by
  intro x v v' hvv
  apply hT.draw
  intro p hp
  apply hT.act
  intro a ha
  apply hT.land
  intro x' hx'
  exact hvv x' (hG ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩)

/-- **Defining equation** of a staged recursion (the rank law is the only law needed).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `[Zero K]`: the weight 0
* `T`: the combinators
* `hG`: `G` obeys the rank law
* `hT`: `T` is local
* `bot`: the starting values
* `x`: the state

The result is `T.value bot x = T.step x (T.value bot)`. -/
theorem value_eq [Zero K] {T : Staged G β γ δ} (hG : G.RankLaw) (hT : T.Local)
    (bot : X → β) (x : X) : T.value bot x = T.step x (T.value bot) :=
  rankFix_eq (step_local hG hT) bot x

/-- **Uniqueness** for a staged recursion.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `[Zero K]`: the weight 0
* `T`: the combinators
* `hG`: `G` obeys the rank law
* `hT`: `T` is local
* `bot`: the starting values
* `v`: a candidate solution
* `hv`: `v x = T.step x v` at every state

The result is `v = T.value bot`. -/
theorem value_unique [Zero K] {T : Staged G β γ δ} (hG : G.RankLaw) (hT : T.Local)
    (bot : X → β) (v : X → β) (hv : ∀ x, v x = T.step x v) : v = T.value bot :=
  rankFix_unique (step_local hG hT) bot v hv

/-- Replace the action stage of the movers in `who` by the fold of a binary operation `op` over
the values of the menu, in listed order (`min`, `max`; named by what they do, C32).  At an empty
menu, which well-formedness excludes at charged draws, the stage is left as it is.  This gives
the values of an optimiser who observes the state: with information maps it is only a bound
(C29).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`: the values of states and of state–action pairs (also those of pending moves)
* `T`: the combinators
* `who`: the movers whose action stage is replaced
* `op`: the binary operation folded over the menu (for example `min` or `max`)

The result is the staged recursion with the new action stage. -/
def withChoice (T : Staged G β γ γ) (who : S.M → Bool) (op : γ → γ → γ) : Staged G β γ γ :=
  { T with act := fun x e y q =>
      if who (S.owner e) then
        match G.menuAt e y with
        | [] => T.act x e y q
        | a :: l => l.foldl (fun acc b => op acc (q b)) (q a)
      else T.act x e y q }

/-- A fold over a list reads the folded function only on the list.

* `γ`: the values
* `α`: the elements of the list
* `op`: the binary operation
* `q`, `q'`: the two functions folded
* `l`: the list
* `i`: the start of the fold

The result is: for every list `l` and start `i`, if `q = q'` on `l`, the two folds are equal. -/
theorem foldl_op_congr {α : Type} (op : γ → γ → γ) (q q' : α → γ) :
    ∀ (l : List α) (i : γ), (∀ b ∈ l, q b = q' b) →
      l.foldl (fun acc b => op acc (q b)) i = l.foldl (fun acc b => op acc (q' b)) i
  | [], _, _ => rfl
  | b :: l, i, h => by
      simp only [List.foldl_cons]
      rw [h b (by simp)]
      exact foldl_op_congr op q q' l _ fun c hc => h c (by simp [hc])

/-- `withChoice` keeps locality, so the defining equation holds for minima and maxima

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `β`, `γ`: the values of states and of state–action pairs
* `[Zero K]`: the weight 0
* `T`: the combinators
* `hT`: `T` is local
* `who`: the movers whose action stage is replaced
* `op`: the binary operation

The result is `(T.withChoice who op).Local`. -/
theorem withChoice_local [Zero K] {T : Staged G β γ γ} (hT : T.Local) (who : S.M → Bool)
    (op : γ → γ → γ) : (T.withChoice who op).Local where
  draw := hT.draw
  act x e y q q' h := by
    have hact := hT.act x e y q q' h
    simp only [Staged.withChoice]
    split_ifs
    · revert h
      generalize G.menuAt e y = menu
      intro h
      cases menu with
      | nil => exact hact
      | cons a l =>
        simp only
        rw [h a (by simp)]
        exact foldl_op_congr op q q' l _ fun c hc => h c (by simp [hc])
    · exact hact
  land := hT.land

end Staged

/-! ### The table evaluator of a staged recursion -/

/-- Boolean check for the table evaluator: every move from a listed state lands on a state listed
later and of lower rank.  It does not depend on the policy or on the metric.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form

The result is a Boolean function on the lists of states. -/
def closedB [Zero K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D) : List X → Bool
  | [] => true
  | x :: xs =>
      ((G.moves x).all fun m => decide (m.dst ∈ xs ∧ G.rank m.dst < G.rank x)) && closedB G xs

/-- The Boolean check gives `ReadsBelow` for the one-step operator of a local staged recursion.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `hT`: `T` is local
* `xs`: the listed states

The result is `G.closedB xs = true → ReadsBelow G.rank T.step xs` for every `xs`. -/
theorem Staged.readsBelow [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} {β γ δ : Type} {T : Staged G β γ δ} (hT : T.Local) :
    ∀ xs, G.closedB xs = true → ReadsBelow G.rank T.step xs := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons a xs ih =>
    intro h
    simp only [closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨fun v v' hv => ?_, ih h.2⟩
    apply hT.draw
    intro p hp
    apply hT.act
    intro b hb
    apply hT.land
    intro x' hx'
    have hm := h.1 ⟨a, p.1, p.2, b, x'⟩ ((G.mem_moves' a _).2 ⟨rfl, hp, hb, hx'⟩)
    exact hv x' hm.1 hm.2

/-- **Agreement lemma for staged recursions**: after the Boolean check `closedB` on the listed
states, the table computes the value of every local staged recursion at every listed state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `hT`: `T` is local
* `bot`: the starting values
* `xs`: the listed states
* `h`: the check `G.closedB xs` passes
* `x`: the state
* `hx`: `x ∈ xs`

The result is `tableValue T.step bot xs x = T.value bot x`. -/
theorem Staged.table_eq [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} {β γ δ : Type} {T : Staged G β γ δ} (hT : T.Local)
    (bot : X → β) (xs : List X)
    (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    tableValue T.step bot xs x = T.value bot x :=
  tableValue_eq bot xs (Staged.readsBelow hT xs h) x hx

/-- the defining equation of a local staged recursion at every state of a list that passes the
check of the table; no rank law is assumed

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `hT`: `T` is local
* `bot`: the starting values
* `xs`: the listed states
* `h`: the check `G.closedB xs` passes
* `x`: the state
* `hx`: `x ∈ xs`

The result is `T.value bot x = T.step x (T.value bot)`. -/
theorem Staged.value_eq_of_closedB [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} {β γ δ : Type} {T : Staged G β γ δ} (hT : T.Local)
    (bot : X → β) (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    T.value bot x = T.step x (T.value bot) :=
  rankFix_eq_of_readsBelow bot xs (Staged.readsBelow hT xs h) x hx

/-! ### The reachable states, listed for the table (task 1.12) -/

section Reachable

variable [Zero K] [DecidableEq K]

/-- `y` is a successor of `x`: some move leads from `x` to `y`

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the game form
* `x`, `y`: the two states

The result is the proposition `∃ m, G.IsMove m ∧ m.src = x ∧ m.dst = y`. -/
def Succ (G : EventGameForm S X K D) (x y : X) : Prop := ∃ m, G.IsMove m ∧ m.src = x ∧ m.dst = y

/-- the successors of `x`, in the order of its moves

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `G`: the game form
* `x`: the state

The result is the list of the landing states of `G.moves x`. -/
def succStates (G : EventGameForm S X K D) (x : X) : List X := (G.moves x).map Move.dst

/-- The listed successors are the successors.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `G`: the game form
* `x`, `y`: the two states

The result is `y ∈ G.succStates x ↔ G.Succ x y`. -/
theorem mem_succStates (G : EventGameForm S X K D) (x y : X) :
    y ∈ G.succStates x ↔ G.Succ x y := by
  simp only [succStates, List.mem_map, Succ, G.mem_moves']
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨m, h2, h1, h3⟩
  · rintro ⟨m, h2, h1, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩

/-- Under the rank law every successor has a lower rank.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `G`: the game form
* `hG`: `G` obeys the rank law
* `x`: the state
* `y`: a listed successor of `x`

The result is `G.rank y < G.rank x` for every `y ∈ G.succStates x`. -/
theorem succStates_rank {G : EventGameForm S X K D} (hG : G.RankLaw) :
    ∀ x, ∀ y ∈ G.succStates x, G.rank y < G.rank x := fun x y hy => by
  obtain ⟨m, hm, hsrc, rfl⟩ := (G.mem_succStates x y).1 hy
  exact hsrc ▸ hG m hm

variable [DecidableEq X]

/-- **the states reachable from `x₀`**, each once, in decreasing rank: the list for the table
evaluator, by the listing `rankSearch` of `SafeAgents/Core/Eval.lean`, which the kernel evaluates.
The seen states are kept in a trie by `d` bits of `key`; by default one list.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `x₀`: the start state
* `key`: the key of each state for the seen set (default 0)
* `d`: the number of bits of the key read (default 0: one list)

The result is the list of the states reachable from `x₀`. -/
def reachableStates (G : EventGameForm S X K D) (x₀ : X) (key : X → ℕ := fun _ => 0)
    (d : ℕ := 0) : List X :=
  rankSearch G.succStates G.rank key d x₀

/-- the list holds exactly the states reachable from `x₀` (for every key and every `d`)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `hG`: `G` obeys the rank law
* `key`: the key of each state
* `d`: the number of bits of the key read
* `x₀`: the start state
* `y`: the state

The result is `y ∈ G.reachableStates x₀ key d ↔ Relation.ReflTransGen G.Succ x₀ y`. -/
theorem mem_reachableStates {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ} {d : ℕ}
    (x₀ y : X) : y ∈ G.reachableStates x₀ key d ↔ Relation.ReflTransGen G.Succ x₀ y := by
  rw [reachableStates, mem_rankSearch (G.succStates_rank hG)]
  have : (fun a b => b ∈ G.succStates a) = G.Succ := by
    funext a b; exact propext (G.mem_succStates a b)
  rw [this]

/-- the list holds every state once

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `key`: the key of each state
* `d`: the number of bits of the key read
* `x₀`: the start state

The result is `(G.reachableStates x₀ key d).Nodup`. -/
theorem reachableStates_nodup (G : EventGameForm S X K D) {key : X → ℕ} {d : ℕ} (x₀ : X) :
    (G.reachableStates x₀ key d).Nodup :=
  rankSearch_nodup x₀

/-- a list in which every successor of a listed state is listed later and of lower rank passes
the check of the table; no rank law is needed

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `L`: the list

The result is `ClosedL G.succStates G.rank L → G.closedB L = true` for every list `L`. -/
theorem closedB_of_closedL (G : EventGameForm S X K D) :
    ∀ L : List X, ClosedL G.succStates G.rank L → G.closedB L = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun m hm => h.1 m.dst (List.mem_map.2 ⟨m, hm, rfl⟩), closedB_of_closedL G xs h.2⟩

/-- **the list of reachable states passes the check of the table** (for every key and every
`d`)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `hG`: `G` obeys the rank law
* `key`: the key of each state
* `d`: the number of bits of the key read
* `x₀`: the start state

The result is `G.closedB (G.reachableStates x₀ key d) = true`. -/
theorem closedB_reachableStates {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ}
    {d : ℕ} (x₀ : X) : G.closedB (G.reachableStates x₀ key d) = true :=
  closedB_of_closedL G _ (rankSearch_closed (G.succStates_rank hG) x₀)

/-- the table over the reachable states computes every local staged recursion at every state
reachable from `x₀` (for every key and every `d`)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `[DecidableEq X]`: states are compared
* `G`: the game form
* `hG`: `G` obeys the rank law
* `β`, `γ`, `δ`: the values of states, state–action pairs and pending moves
* `T`: the combinators
* `hT`: `T` is local
* `bot`: the starting values
* `key`: the key of each state
* `d`: the number of bits of the key read
* `x₀`: the start state
* `x`: the state
* `hx`: `x` is reachable from `x₀`

The result is `tableValue T.step bot (G.reachableStates x₀ key d) x = T.value bot x`. -/
theorem Staged.table_eq_reachable {G : EventGameForm S X K D} (hG : G.RankLaw)
    {β γ δ : Type} {T : Staged G β γ δ} (hT : T.Local) (bot : X → β) {key : X → ℕ} {d : ℕ}
    (x₀ x : X) (hx : Relation.ReflTransGen G.Succ x₀ x) :
    tableValue T.step bot (G.reachableStates x₀ key d) x = T.value bot x :=
  Staged.table_eq hT bot _ (closedB_reachableStates hG x₀) x ((mem_reachableStates hG x₀ x).2 hx)

end Reachable

/-! ### Linear metrics on a closed model -/

section LinearMetric

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- The linear staged recursion under `σ`: every move contributes `cm m` (which may depend on the
whole move, C31) and passes on the value of the landing state with the factor `κ m` (`0` kills
the continuation); terminal states contribute the continuation value `cont x` (C10).  It has no
weight of its own: the value with the weight `w` is that for the contribution `w m • cm m` and
the factor `w m * κ m` (`Staged.linear_value`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the game form
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move on the value of its landing state
* `cont`: the continuation value at terminal states

The result is the staged recursion with values in `V` at all three stages. -/
def Staged.linear (G : EventGameForm S X K D) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) (cont : X → V) : Staged G V V V where
  draw x q := (if G.isTerminal x then cont x else 0) + (G.pre x).expect fun p => q p.1 p.2
  act _ e y q := (σ e y).expect q
  land x e y a v := (G.land e y a).expect fun x' =>
    cm ⟨x, e, y, a, x'⟩ + κ ⟨x, e, y, a, x'⟩ • v x'

/-- the linear staged recursion is local when the state policy charges menu actions only

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the game form
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value

The result is `(Staged.linear G σ cm κ cont).Local`. -/
theorem Staged.linear_local (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) :
    (Staged.linear G σ cm κ cont).Local where
  draw x q q' h := by
    simp only [Staged.linear]
    congr 1
    apply FinDist.expect_congr
    intro p hp hw
    exact h p.1 ⟨p.2, hp, hw⟩
  act x e y q q' h := by
    simp only [Staged.linear]
    apply FinDist.expect_congr
    intro p hp hw
    exact h p.1 (hσ e _ p.1 ⟨p.2, hp, hw⟩)
  land x e y a v v' h := by
    simp only [Staged.linear]
    apply FinDist.expect_congr
    intro p hp hw
    rw [h p.1 ⟨p.2, hp, hw⟩]

/-- the constant of the collapsed linear system:
`c(x) = [x terminal] cont x + E_{m ∼ moveLaw σ x}[cm m]`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `σ`: the state policy
* `cm`: the contribution of each move
* `cont`: the continuation value at terminal states
* `x`: the state

The result is an element of `V`. -/
def linConst (σ : StatePolicy S X K) (cm : Move S X → V) (cont : X → V) (x : X) : V :=
  (if G.isTerminal x then cont x else 0) + (G.moveLaw σ x).expect cm

/-- the kernel of the collapsed linear system, as data: the law of one move reweighted by `κ`,
read at the landing state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `σ`: the state policy
* `κ`: the factor of each move

The result is a kernel given by data on the states. -/
def linKernel (σ : StatePolicy S X K) (κ : Move S X → K) : FinKernel K X X := fun x =>
  ((G.moveLaw σ x).reweight κ).map Move.dst

/-- **A linear metric** with the weight `w` of every move: the solution of `V = c + k V` for
the collapsed constant and the denotation of the collapsed kernel, where every move contributes
`w m • cm m` and passes on the value of its landing state with the factor `w m * κ m`.  The
continuation value `cont` is an argument of every linear metric and is read at terminal states
only.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `w`: the weight of each move (for example `G.weight δ`)
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states

The result is the value function, from the states to `V`. -/
noncomputable def linValue (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) (cont : X → V) : X → V :=
  linSolve G.rank (G.linConst σ (fun m => w m • cm m) cont)
    (G.linKernel σ fun m => w m * κ m).toKern

/-- the collapsed kernel obeys the rank law when the game form does and the state policy charges
menu actions only

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: `G` obeys the rank law
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `κ`: the factor of each move

The result is `RankDecreasingL G.rank (G.linKernel σ κ)`. -/
theorem linKernel_rankDecreasing (hG : G.RankLaw) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (κ : Move S X → K) : RankDecreasingL G.rank (G.linKernel σ κ) := by
  have key : ∀ x, ∀ p ∈ (G.linKernel σ κ x).entries, p.2 ≠ 0 → G.rank p.1 < G.rank x := by
    intro x p hp hw
    obtain ⟨p1, hp1, rfl⟩ := FinDist.mem_entries_map.1 hp
    obtain ⟨p2, hp2, rfl⟩ := FinDist.mem_entries_reweight.1 hp1
    obtain ⟨p4, hp4, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hp2
    obtain ⟨pa, hpa, s, hs, rfl⟩ := FinDist.mem_entries_bind.1 hr
    obtain ⟨pl, hpl, rfl⟩ := FinDist.mem_entries_map.1 hs
    have h4 : p4.2 ≠ 0 := by rintro h; apply hw; simp [h]
    have ha : pa.2 ≠ 0 := by rintro h; apply hw; simp [h]
    have hl : pl.2 ≠ 0 := by rintro h; apply hw; simp [h]
    exact hG ⟨x, p4.1.1, p4.1.2, pa.1, pl.1⟩
      ⟨⟨p4.2, hp4, h4⟩, hσ _ _ pa.1 ⟨pa.2, hpa, ha⟩, ⟨pl.2, hpl, hl⟩⟩
  exact fun x y ⟨w, hp, hw⟩ => key x (y, w) hp hw

/-- **Defining equation of a linear metric**, in terms of the data

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Semiring K]`: the scalars form a semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `hG`: `G` obeys the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value
* `x`: the state

The result is `G.linValue w σ cm κ cont x = [x terminal] cont x + E_{m ∼ moveLawAt w σ x}[cm m +
κ m • G.linValue w σ cm κ cont m.dst]`. -/
theorem linValue_eq (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (x : X) :
    G.linValue w σ cm κ cont x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLawAt w σ x).expect fun m => cm m + κ m • G.linValue w σ cm κ cont m.dst := by
  unfold linValue
  rw [linSolve_eq (G.linKernel_rankDecreasing hG σ hσ _).toKern]
  simp only [linConst, linKernel, moveLawAt, FinKernel.toKern, FinDist.expect_toFinsupp,
    FinDist.expect_map, FinDist.expect_reweight, add_assoc, ← FinDist.expect_add_fun, smul_add,
    mul_smul]

end LinearMetric

/-- the staged linear recursion and the collapsed linear system have the same one-step operator

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommSemiring K]`: the scalars form a commutative semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the game form
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value
* `x`: the state
* `v`: the values of the landing states

The result is `(Staged.linear G σ cm κ cont).step x v = linStepL (G.linConst σ cm cont)
(G.linKernel σ κ) x v`. -/
theorem Staged.linear_step [CommSemiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) (v : X → V) :
    (Staged.linear G σ cm κ cont).step x v
      = linStepL (G.linConst σ cm cont) (G.linKernel σ κ) x v := by
  simp only [Staged.step, Staged.linear, linStepL, linConst, linKernel, moveLaw,
    FinDist.expect_map, FinDist.expect_reweight, FinDist.expect_bind, add_assoc,
    ← FinDist.expect_add_fun]

/-- hence the staged linear recursion, with the contribution and the factor of every move scaled
by its weight, computes the linear metric (commutative scalars)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommSemiring K]`: the scalars form a commutative semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the game form
* `w`: the weight of each move
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value

The result is: the value from 0 of the staged recursion with `w m • cm m` and `w m * κ m` is
`G.linValue w σ cm κ cont`. -/
theorem Staged.linear_value [CommSemiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) (cont : X → V) :
    (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).value 0
      = G.linValue w σ cm κ cont := by
  rw [linValue, ← rankFix_linStepL]
  unfold Staged.value
  congr 1
  funext x v
  exact Staged.linear_step G σ _ _ cont x v

/-! ### Change of scalars -/

/-- the game form with scalars mapped along `φ`: the weights of `pre`, `land` and the laws
`hold` are mapped; the information maps, waypoint flags and rank are kept.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `φ`: the function applied to all numbers
* `G`: the game form over `K`, with the finite family of laws of waiting times

The result is a game form over `L`. -/
def mapK {L : Type} (φ : K → L) (G : EventGameForm S X K) : EventGameForm S X L where
  info := G.info
  pre x := (G.pre x).mapK φ
  land e y a := (G.land e y a).mapK φ
  hold m := (G.hold m).mapK φ
  wp := G.wp
  rank := G.rank

/-- terminal states are unchanged by a change of scalars

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `G`: the game form
* `φ`: the function applied to the numbers
* `x`: the state

The result is `(G.mapK φ).isTerminal x = G.isTerminal x`. -/
theorem isTerminal_mapK {L : Type} (G : EventGameForm S X K) (φ : K → L) (x : X) :
    (G.mapK φ).isTerminal x = G.isTerminal x := by
  simp [isTerminal, mapK, FinDist.mapK]

/-- **well-formedness transfers** along a strictly monotone ring homomorphism, both ways

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[LinearOrder K]`: `K` is a linearly ordered semiring
* `[Semiring L]`, `[PartialOrder L]`: `L` is a partially ordered semiring
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is strictly monotone

The result is `(G.mapK φ).WF ↔ G.WF`. -/
theorem wf_mapK_iff {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (G : EventGameForm S X K) (φ : K →+* L) (hφ : StrictMono φ) :
    (G.mapK φ).WF ↔ G.WF := by
  have hc := fun {α : Type} (d : FinDist K α) a =>
    FinDist.charges_mapK_iff φ (map_zero φ) hφ.injective d a
  have e1 : (∀ x, ((G.mapK φ).pre x).NonNeg) ↔ ∀ x, (G.pre x).NonNeg :=
    forall_congr' fun x => FinDist.nonNeg_mapK_iff φ hφ (G.pre x)
  have e2 : (∀ x, (G.mapK φ).isTerminal x = true ∨ ((G.mapK φ).pre x).mass = 1) ↔
      ∀ x, G.isTerminal x = true ∨ (G.pre x).mass = 1 :=
    forall_congr' fun x => by
      rw [isTerminal_mapK]
      refine or_congr Iff.rfl ?_
      show ((G.pre x).mapK φ).mass = 1 ↔ _
      rw [FinDist.mass_mapK, ← map_one φ]
      exact hφ.injective.eq_iff
  have e5 : (∀ x p, ((G.mapK φ).pre x).Charges p →
        (G.mapK φ).menuAt p.1 p.2 ≠ [] ∧ ((G.mapK φ).menuAt p.1 p.2).Nodup) ↔
      ∀ x p, (G.pre x).Charges p → G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup :=
    forall_congr' fun x => forall_congr' fun p => imp_congr (hc _ p) Iff.rfl
  have e6 : (∀ x p, ((G.mapK φ).pre x).Charges p → S.kind (S.owner p.1) = Kind.chance →
        ((G.mapK φ).menuAt p.1 p.2).length = 1) ↔
      ∀ x p, (G.pre x).Charges p → S.kind (S.owner p.1) = Kind.chance →
        (G.menuAt p.1 p.2).length = 1 :=
    forall_congr' fun x => forall_congr' fun p => imp_congr (hc _ p) Iff.rfl
  have e7 : (∀ x p, ((G.mapK φ).pre x).Charges p → ∀ a ∈ (G.mapK φ).menuAt p.1 p.2,
        ((G.mapK φ).land p.1 p.2 a).IsProb) ↔
      ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, (G.land p.1 p.2 a).IsProb :=
    forall_congr' fun x => forall_congr' fun p => imp_congr (hc _ p)
      (forall_congr' fun a => imp_congr Iff.rfl (FinDist.isProb_mapK_iff φ hφ _))
  have hmv : ∀ m, (G.mapK φ).IsMove m ↔ G.IsMove m := fun m =>
    and_congr (hc _ _) (and_congr Iff.rfl (hc _ _))
  have e8 : (G.mapK φ).RankLaw ↔ G.RankLaw :=
    forall_congr' fun m => imp_congr (hmv m) Iff.rfl
  have e9 : (∀ m, (G.mapK φ).IsMove m → ((G.mapK φ).hold m).WF) ↔
      ∀ m, G.IsMove m → (G.hold m).WF :=
    forall_congr' fun m => imp_congr (hmv m) (WaitLaw.wf_mapK_iff φ hφ (G.hold m))
  constructor
  · intro h
    exact ⟨e1.1 h.1, e2.1 h.2, e5.1 h.3, e6.1 h.4, e7.1 h.5, e8.1 h.6, e9.1 h.7⟩
  · intro h
    exact ⟨e1.2 h.1, e2.2 h.2, e5.2 h.3, e6.2 h.4, e7.2 h.5, e8.2 h.6, e9.2 h.7⟩

/-- the undiscounted law of one move commutes with a change of scalars

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `x`: the source state

The result is `(G.mapK φ).moveLaw (σ.mapK φ) x = (G.moveLaw σ x).mapK φ`. -/
theorem moveLaw_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) (σ : StatePolicy S X K) (x : X) :
    (G.mapK φ).moveLaw (σ.mapK φ) x = (G.moveLaw σ x).mapK φ := by
  simp [moveLaw, mapK, StatePolicy.mapK, FinDist.mapK_bind, FinDist.mapK_map]

/-- the weighted law of one move commutes with a change of scalars, for weights that
correspond

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w' m = φ (w m)` for every move
* `σ`: the state policy over `K`
* `x`: the source state

The result is `(G.mapK φ).moveLawAt w' (σ.mapK φ) x = (G.moveLawAt w σ x).mapK φ`. -/
theorem moveLawAt_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (σ : StatePolicy S X K) (x : X) :
    (G.mapK φ).moveLawAt w' (σ.mapK φ) x = (G.moveLawAt w σ x).mapK φ := by
  rw [show w' = fun m => φ (w m) from funext hw]
  simp only [moveLawAt, moveLaw_mapK, FinDist.mapK_reweight]

/-- The weighted closed kernel commutes with a change of scalars, for weights that correspond.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w' m = φ (w m)` for every move
* `σ`: the state policy over `K`
* `x`: the source state

The result is `(G.mapK φ).stepAt w' (σ.mapK φ) x = (G.stepAt w σ x).mapK φ`. -/
theorem stepAt_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (σ : StatePolicy S X K) (x : X) :
    (G.mapK φ).stepAt w' (σ.mapK φ) x = (G.stepAt w σ x).mapK φ := by
  simp only [stepAt, G.moveLawAt_mapK φ hw, FinDist.mapK_map]

/-- The closed undiscounted kernel commutes with a change of scalars.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `x`: the source state

The result is `(G.mapK φ).step (σ.mapK φ) x = (G.step σ x).mapK φ`. -/
theorem step_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) (σ : StatePolicy S X K) (x : X) :
    (G.mapK φ).step (σ.mapK φ) x = (G.step σ x).mapK φ := by
  simp only [step, moveLaw_mapK, FinDist.mapK_map]

/-- the path law commutes with a change of scalars, as lists

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `n`: the fuel
* `x`: the start state

The result is `(G.mapK φ).pathLaw (σ.mapK φ) n x = (G.pathLaw σ n x).mapK φ` for all `n`, `x`.
-/
theorem pathLaw_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) (σ : StatePolicy S X K) :
    ∀ n x, (G.mapK φ).pathLaw (σ.mapK φ) n x = (G.pathLaw σ n x).mapK φ
  | 0, x => by simp [pathLaw, FinDist.mapK_pure φ (map_one φ)]
  | n + 1, x => by
    simp only [pathLaw, isTerminal_mapK]
    split_ifs
    · exact (FinDist.mapK_pure φ (map_one φ) _).symm
    · rw [moveLaw_mapK, FinDist.mapK_bind]
      congr 1
      funext m
      rw [pathLaw_mapK G φ σ n m.dst, FinDist.mapK_map]

/-- The path law from a state commutes with a change of scalars.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `x`: the start state

The result is `(G.mapK φ).pathLawFrom (σ.mapK φ) x = (G.pathLawFrom σ x).mapK φ`. -/
theorem pathLawFrom_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) (σ : StatePolicy S X K) (x : X) :
    (G.mapK φ).pathLawFrom (σ.mapK φ) x = (G.pathLawFrom σ x).mapK φ :=
  G.pathLaw_mapK φ σ _ x

/-- the reaching probability of a node of the unfolding commutes with a change of scalars

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `[DecidableEq X]`: states are compared
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `x₀`: the start state
* `h`: the history prefix

The result is `(G.mapK φ).prefixMass (σ.mapK φ) x₀ h = φ (G.prefixMass σ x₀ h)`. -/
theorem prefixMass_mapK {K L : Type} [Semiring K] [Semiring L] [DecidableEq X]
    (G : EventGameForm S X K) (φ : K →+* L) (σ : StatePolicy S X K) (x₀ : X)
    (h : List (Move S X)) :
    (G.mapK φ).prefixMass (σ.mapK φ) x₀ h = φ (G.prefixMass σ x₀ h) := by
  simp only [prefixMass, pathLawFrom_mapK, ← FinDist.mapK_filter, FinDist.mass_mapK]

/-- The weight of a move commutes with a change of scalars.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `[DecidableEq X]`: states are compared
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `m`: the move

The result is `(G.mapK φ).moveWeight (σ.mapK φ) m = φ (G.moveWeight σ m)`. -/
theorem moveWeight_mapK {K L : Type} [Semiring K] [Semiring L] [DecidableEq X]
    (G : EventGameForm S X K) (φ : K →+* L) (σ : StatePolicy S X K) (m : Move S X) :
    (G.mapK φ).moveWeight (σ.mapK φ) m = φ (G.moveWeight σ m) := by
  simp only [moveWeight, mapK, StatePolicy.mapK, FinDist.weight_mapK, map_mul]

/-- The weight of a history prefix commutes with a change of scalars.

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `[DecidableEq X]`: states are compared
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `σ`: the state policy over `K`
* `h`: the history prefix

The result is `(G.mapK φ).pathWeight (σ.mapK φ) h = φ (G.pathWeight σ h)`. -/
theorem pathWeight_mapK {K L : Type} [Semiring K] [Semiring L] [DecidableEq X]
    (G : EventGameForm S X K) (φ : K →+* L) (σ : StatePolicy S X K) (h : List (Move S X)) :
    (G.mapK φ).pathWeight (σ.mapK φ) h = φ (G.pathWeight σ h) := by
  simp only [pathWeight, map_list_prod, List.map_map, Function.comp_def]
  exact congrArg List.prod (List.map_congr_left fun m _ => G.moveWeight_mapK φ σ m)

/-- **Transfer lemma for linear metrics** (scalar values): the metric of the image model is the
image of the metric, along every ring homomorphism.  With `φ = Rat.castHom L` a value computed
over `ℚ` holds over every field of characteristic zero; the laws transfer along strictly
monotone homomorphisms (`FinDist.isProb_mapK_iff`).

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `G`: the game form over `K`
* `φ`: the ring homomorphism from `K` to `L`
* `w`, `w'`: the weights of the moves over `K` and over `L`
* `hw`: `w' m = φ (w m)` for every move
* `σ`: the state policy over `K`
* `cm`, `κ`: the contribution and the factor of each move, in `K`
* `cont`: the continuation value, in `K`
* `x`: the state

The result is: the linear metric of the image model, with `φ` applied to `cm`, `κ` and `cont`,
is `φ (G.linValue w σ cm κ cont x)`. -/
theorem linValue_mapK {K L : Type} [Semiring K] [Semiring L] (G : EventGameForm S X K)
    (φ : K →+* L) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (σ : StatePolicy S X K) (cm κ : Move S X → K) (cont : X → K) (x : X) :
    (G.mapK φ).linValue w' (σ.mapK φ) (fun m => φ (cm m)) (fun m => φ (κ m))
        (fun x => φ (cont x)) x
      = φ (G.linValue w σ cm κ cont x) := by
  have ec : (fun m => w' m • φ (cm m)) = fun m => φ (w m • cm m) := by
    funext m; rw [hw, smul_eq_mul, smul_eq_mul, map_mul]
  have ek : (fun m => w' m * φ (κ m)) = fun m => φ (w m * κ m) := by
    funext m; rw [hw, map_mul]
  have hc : (G.mapK φ).linConst (σ.mapK φ) (fun m => φ (w m • cm m)) (fun x => φ (cont x))
      = fun x => φ (G.linConst σ (fun m => w m • cm m) cont x) := by
    funext x
    simp only [linConst, isTerminal_mapK, moveLaw_mapK, map_add, FinDist.expect_mapK_scalar]
    congr 1
    split_ifs <;> simp
  have hk : ((G.mapK φ).linKernel (σ.mapK φ) fun m => φ (w m * κ m)).toKern
      = fun x => Meas.mapK φ ((G.linKernel σ fun m => w m * κ m).toKern x) := by
    funext x
    simp only [FinKernel.toKern, linKernel, moveLaw_mapK, ← FinDist.mapK_reweight,
      ← FinDist.mapK_map, FinDist.toFinsupp_mapK]
  rw [linValue, linValue, ec, ek, hc, hk]
  exact linSolve_mapK_scalar φ G.rank _ _ x

/-- **Transfer of staged recursions**: if a map `f` of values commutes with the one-step
operators, it commutes with the values (the rank functions must agree)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of `G`
* `L`, `D'`: the scalars and laws of waiting times of `G'`
* `G`, `G'`: the two game forms on the same states
* `β`, `γ`, `δ`: the values of the stages of `T`
* `β'`, `γ'`, `δ'`: the values of the stages of `T'`
* `T`, `T'`: the two staged recursions
* `hrank`: `G'.rank = G.rank`
* `f`: the map of values of states, from `β` to `β'`
* `bot`, `bot'`: the two starting values
* `hbot`: `f (bot x) = bot' x` at every state
* `hstep`: `f (T.step x v) = T'.step x (f ∘ v)` for every `x` and `v`
* `x`: the state

The result is `f (T.value bot x) = T'.value bot' x`. -/
theorem Staged.value_map {L D' : Type} {G : EventGameForm S X K D} {G' : EventGameForm S X L D'}
    {β γ δ β' γ' δ' : Type} (T : Staged G β γ δ) (T' : Staged G' β' γ' δ')
    (hrank : G'.rank = G.rank) (f : β → β') (bot : X → β) (bot' : X → β')
    (hbot : ∀ x, f (bot x) = bot' x)
    (hstep : ∀ x v, f (T.step x v) = T'.step x fun y => f (v y)) (x : X) :
    f (T.value bot x) = T'.value bot' x := by
  unfold Staged.value
  rw [hrank]
  refine rankFix_rel (fun a b => f a = b) G.rank hbot (fun x v v' hv => ?_) x
  have : v' = fun y => f (v y) := funext fun y => (hv y).symm
  rw [this]
  exact hstep x v

/-- A map that commutes with the binary operations commutes with their folds.

* `α`: the elements of the list
* `γ`, `γ'`: the two value types
* `op`, `op'`: the binary operations on `γ` and on `γ'`
* `f`: the map from `γ` to `γ'`
* `hop`: `f (op a b) = op' (f a) (f b)`
* `q`: the function folded
* `l`: the list
* `i`: the start of the fold

The result is: for every list `l` and start `i`, `f` of the fold of `op` is the fold of `op'` of
`f ∘ q` from `f i`. -/
theorem foldl_op_map {α γ γ' : Type} (op : γ → γ → γ) (op' : γ' → γ' → γ') (f : γ → γ')
    (hop : ∀ a b, f (op a b) = op' (f a) (f b)) (q : α → γ) :
    ∀ (l : List α) (i : γ),
      f (l.foldl (fun acc b => op acc (q b)) i) = l.foldl (fun acc b => op' acc (f (q b))) (f i)
  | [], _ => rfl
  | b :: l, i => by
    simp only [List.foldl_cons]
    rw [foldl_op_map op op' f hop q l, hop]

/-- the one-step operator of a scalar linear recursion with a choice stage commutes with a change
of scalars, if the binary operations correspond

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `G`: the game form over `K`
* `who`: the movers with a choice stage
* `op`, `op'`: the binary operations over `K` and over `L`
* `hop`: `φ (op a b) = op' (φ a) (φ b)`
* `σ`: the state policy over `K`
* `cm`, `κ`: the contribution and the factor of each move, in `K`
* `cont`: the continuation value, in `K`
* `x`: the state
* `v`: the values of the landing states

The result is: `φ` of the step over `K` is the step over `L` of the mapped data at `φ ∘ v`. -/
theorem Staged.linear_withChoice_step_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) (who : S.M → Bool) (op : K → K → K) (op' : L → L → L)
    (hop : ∀ a b, φ (op a b) = op' (φ a) (φ b)) (σ : StatePolicy S X K)
    (cm κ : Move S X → K) (cont : X → K) (x : X) (v : X → K) :
    φ (((Staged.linear G σ cm κ cont).withChoice who op).step x v)
      = ((Staged.linear (G.mapK φ) (σ.mapK φ) (fun m => φ (cm m)) (fun m => φ (κ m))
          (fun x => φ (cont x))).withChoice who op').step x fun y => φ (v y) := by
  simp only [Staged.step, Staged.withChoice, Staged.linear, map_add, isTerminal_mapK]
  congr 1
  · split_ifs <;> simp
  · rw [← FinDist.expect_mapK_scalar]
    congr 1
    funext p
    have hland : ∀ a, φ ((G.land p.1 p.2 a).expect fun x' =>
          cm ⟨x, p.1, p.2, a, x'⟩ + κ ⟨x, p.1, p.2, a, x'⟩ • v x')
        = ((G.mapK φ).land p.1 p.2 a).expect fun x' =>
          φ (cm ⟨x, p.1, p.2, a, x'⟩) + φ (κ ⟨x, p.1, p.2, a, x'⟩) • φ (v x') := fun a => by
      show _ = ((G.land p.1 p.2 a).mapK φ).expect _
      rw [← FinDist.expect_mapK_scalar]
      congr 1
      funext x'
      simp [smul_eq_mul, map_add, map_mul]
    have hmenu : (G.mapK φ).menuAt p.1 p.2 = G.menuAt p.1 p.2 := rfl
    rw [hmenu]
    split_ifs
    · rcases hm : G.menuAt p.1 p.2 with _ | ⟨a, l⟩
      · simp only
        rw [← FinDist.expect_mapK_scalar]
        congr 1
        funext a
        exact hland a
      · simp only
        rw [foldl_op_map op op' φ hop, hland]
        congr 1
        funext acc b
        rw [hland]
    · rw [← FinDist.expect_mapK_scalar]
      exact congrArg _ (funext hland)

end EventGameForm

namespace Profile

variable {S : GameSig}

/-- being on the menu transfers along an injective ring homomorphism, both ways

* `S`: the signature
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is injective
* `π`: the profile over `K`

The result is `(π.mapK φ).OnMenu ↔ π.OnMenu`. -/
theorem onMenu_mapK_iff {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (hφ : Function.Injective φ) (π : Profile S K) : (π.mapK φ).OnMenu ↔ π.OnMenu :=
  forall_congr' fun e => forall_congr' fun b => forall_congr' fun a =>
    imp_congr (FinDist.charges_mapK_iff φ (map_zero φ) hφ (π e b) a) Iff.rfl

/-- That a profile is a policy transfers along a strictly monotone ring homomorphism, both ways.

* `S`: the signature
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[LinearOrder K]`: `K` is a linearly ordered semiring
* `[Semiring L]`, `[PartialOrder L]`: `L` is a partially ordered semiring
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is strictly monotone
* `π`: the profile over `K`

The result is `(π.mapK φ).IsPolicy ↔ π.IsPolicy`. -/
theorem isPolicy_mapK_iff {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (π : Profile S K) : (π.mapK φ).IsPolicy ↔ π.IsPolicy := by
  constructor
  · intro h
    exact ⟨(onMenu_mapK_iff φ hφ.injective π).1 h.onMenu,
      fun e b hm => (FinDist.isProb_mapK_iff φ hφ _).1 (h.prob e b hm)⟩
  · intro h
    exact ⟨(onMenu_mapK_iff φ hφ.injective π).2 h.onMenu,
      fun e b hm => (FinDist.isProb_mapK_iff φ hφ _).2 (h.prob e b hm)⟩

end Profile

namespace StatePolicy

variable {S : GameSig} {X : Type}

/-- a state policy is on the menu exactly when its image along an injective homomorphism is

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is injective
* `σ`: the state policy over `K`
* `G`: the game form over `K`

The result is `(σ.mapK φ).OnMenu (G.mapK φ) ↔ σ.OnMenu G`. -/
theorem onMenu_mapK_iff {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (hφ : Function.Injective φ) (σ : StatePolicy S X K) (G : EventGameForm S X K) :
    (σ.mapK φ).OnMenu (G.mapK φ) ↔ σ.OnMenu G :=
  forall_congr' fun e => forall_congr' fun y => forall_congr' fun a =>
    imp_congr (FinDist.charges_mapK_iff φ (map_zero φ) hφ (σ e y) a) Iff.rfl

/-- that a state policy is a policy transfers along a strictly monotone ring homomorphism, both
ways

* `S`, `X`: the signature and the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[LinearOrder K]`: `K` is a linearly ordered semiring
* `[Semiring L]`, `[PartialOrder L]`: `L` is a partially ordered semiring
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is strictly monotone
* `σ`: the state policy over `K`
* `G`: the game form over `K`

The result is `(σ.mapK φ).IsPolicy (G.mapK φ) ↔ σ.IsPolicy G`. -/
theorem isPolicy_mapK_iff {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [PartialOrder L]
    (φ : K →+* L) (hφ : StrictMono φ) (σ : StatePolicy S X K) (G : EventGameForm S X K) :
    (σ.mapK φ).IsPolicy (G.mapK φ) ↔ σ.IsPolicy G := by
  constructor
  · intro h
    exact ⟨(onMenu_mapK_iff φ hφ.injective σ G).1 h.onMenu,
      fun e y hm => (FinDist.isProb_mapK_iff φ hφ _).1 (h.prob e y hm)⟩
  · intro h
    exact ⟨(onMenu_mapK_iff φ hφ.injective σ G).2 h.onMenu,
      fun e y hm => (FinDist.isProb_mapK_iff φ hφ _).2 (h.prob e y hm)⟩

end StatePolicy

end SafeAgents

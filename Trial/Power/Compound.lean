import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SafeAgents.Core.Linear
import Trial.Power.TrajCount

/-!
# Trial: the candidate metric on a hierarchy of models: the compound model and its count

Definitions for review (plan rule 37), after the public note "A candidate power metric for a
hierarchy of models" (21 December 2026); specification: `notes/hierarchy-metric.md`. Nothing here
is adopted (ruling 109): the count below is a candidate, and the axioms (H1) to (H4) and (GR)
are to be stated as predicates beside it.

* **What the metric reads from one model** (`WayModel`): the terminal states, the weights `Ψ` of
  the states and `Ψ_h` of the actions, the waypoints `(a, x′)` of each human with the law of the
  duration of a move that ends at the waypoint aimed at, the law of the next move under the
  behaviour that aims at nothing, and a rank. No discount is part of a model: the discounting of
  a duration is a parameter `disc` of the metric (the ruling of 3 December 2026).
* **The count of one model** (`WayModel.count`): the solution of
  `V_h(x) = 1 + ∑_y term(Ψ_h(y)/p₀, q_h(y | x)) V_h(x′)`, `V_h = V̄_h` at the terminal states, by
  the core's `linSolve`. The term of a waypoint is a parameter: `termReal ζ` is
  `w^(1−ζ) q^ζ` over ℝ, `goalContribution n` (`Trial/Power/IPPointwiseGen.lean`) is `w (q/w)^n` over
  a field (the exact layer). It must be split in proportion by a hand-over (`TermSplits`).
* **A hierarchy** (`Hierarchy`): a family of models indexed by the nodes of a tree (`root`,
  `parent`, `depth`), with the entry law of a child at each state that starts a refined stretch
  (`enter`), the exit law of each model (`exit`), the number of humans of each player (`humans`)
  and a rank on the situations.
* **The compound model**: its states are the situations (`Sit`, the chain of the current states,
  finest first); a hand-over (`Hierarchy.hand`) shortens the chain at an exit and extends it at
  the start of a refined stretch, and takes no time; `Hierarchy.settle` is the law `R` of the
  settled situation; `Hierarchy.count` is the count `V_h` on the situations.
* **A hierarchy of one model** (`Hierarchy.single`).

**Scope.** (1) Only acyclic models: the ranks are not only witnesses, they exclude every model in
which a state can recur, while the note also sums over the infinitely many itineraries of such a
model. (2) Every law has finite support (`Meas`), so a duration with an exponential law is not a
model here. (3) A waypoint of the compound model is the triple `(a, x′, s′)` of the action, the
landing in the finest model and the settled situation after the hand-overs, as in the note's
written-out equation; the note's text says `(a, s′)`. The two readings stand side by side in
`Trial/Power/CompoundMerge.lean`; none is chosen.

**Status**: definitions only; the theorems are in `CompoundRec.lean`, `CompoundSingle.lean` and
`CompoundSplit.lean`.
-/

namespace SafeAgents

/-- **What the candidate metric reads from one model** of a hierarchy: a game in continuous
time, with its weights and the believed behaviours, as far as the levels C to L use it. A move
from a state `x` ends, after a random duration, at a waypoint `y = (a, x′)` of each human `h`:
the action `a` of `h` in the move (`none` if `h` does not act) and the landing `x′`.

* `K`: the scalars
* `D`: the durations of moves
* `H`: the labels of the human players
* `A`: the humans' actions
* `Ar`: the robot's actions
* `X`: the states
* `[Zero K]`: the weight 0 of a law

Every law has finite support. The result is the type of such readings. -/
structure WayModel (K D H A Ar X : Type) [Zero K] where
  /-- the states at which the model ends: its exits, and for the root of a hierarchy its edge -/
  terminal : X → Bool
  /-- the weight `Ψ(x)` of each state -/
  stateW : X → K
  /-- the weight `Ψ_h(a)` of each action of each human; not acting (`none`) has the weight 1 -/
  actW : H → A → K
  /-- the waypoints `(a, x′)` of the human `h` at which a move from `x` can end -/
  ways : H → X → Finset (Option A × X)
  /-- under the believed behaviour `π_H(y)` while `h` aims at the waypoint `y`, and `π_r`: the
  law of the duration of the move from `x` on the event that it ends at `y` (its mass is the
  probability of that event) -/
  aimLaw : H → X → Option A × X → Meas K D
  /-- under `π⁰_H` (nobody aims at anything) and `π_r`: the joint law of the duration and the
  landing of the move from `x` -/
  moveLaw : X → Meas K (D × X)
  /-- the actions that the robot can take at each state -/
  robotMenu : X → Finset Ar
  /-- under `π⁰_H`, given the robot's action: the joint law of the duration and the landing (read
  at the actions of the menu only) -/
  moveLawOf : X → Ar → Meas K (D × X)
  /-- a rank that every move lowers: it witnesses that the model is acyclic -/
  rank : X → ℕ

/-- **The term of a waypoint, real exponent**: `w^(1−ζ) q^ζ`, the contribution
`μ^(1−ζ) C^ζ` of a goal of volume `w` and capability `q`.

* `ζ`: the exponent of the level I
* `w`: the volume `Ψ_h(y)/p₀` of the waypoint
* `q`: the discounted probability of reaching it when aiming at it

The result is a real. -/
noncomputable def termReal (ζ w q : ℝ) : ℝ := w ^ (1 - ζ) * q ^ ζ

/-- **A term that a split in proportion leaves alone**: `term (w r) (q r) = term(w, q) r` for
arguments that are not negative. Why it is asked: a hand-over splits the volume and the
capability of a waypoint in proportion to its law `R`, so the count of the compound model is the
count of one model exactly for such terms; `termReal ζ` and `goalContribution n` are two
(`termReal_splits`, `goalContribution_splits`, `CompoundSplit.lean`), `q ^ 2` alone is none.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[LE K]`: their arithmetic and order
* `term`: the term of a waypoint from its volume and its discounted probability

The result is a proposition. -/
def TermSplits {K : Type} [Semiring K] [LE K] (term : K → K → K) : Prop :=
  ∀ w q r : K, 0 ≤ w → 0 ≤ q → 0 ≤ r → term (w * r) (q * r) = term w q * r

namespace WayModel

variable {K D H A Ar X : Type}

/-- **The weight of a waypoint**: `Ψ_h(y) = Ψ_h(a) Ψ(x′)` for `y = (a, x′)`, with the weight 1
for not acting.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[MulZeroOneClass K]`: the product and the weight 1
* `M`: the model
* `h`: the human
* `y`: the waypoint

The result is a scalar. -/
def wayW [MulZeroOneClass K] (M : WayModel K D H A Ar X) (h : H) (y : Option A × X) : K :=
  y.1.elim 1 (M.actW h) * M.stateW y.2

/-- **The discounted probability of the next waypoint**: `q_h(y | x)`, the expectation of the
discount `disc` of the duration on the event that the move from `x` ends at `y`, while `h` aims
at `y`.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `disc`: the discount of a duration, `e^(−ω_H d)` in the note
* `h`: the human
* `x`: the state
* `y`: the waypoint

The result is a scalar. -/
noncomputable def aimQ [Semiring K] (M : WayModel K D H A Ar X) (disc : D → K) (h : H) (x : X)
    (y : Option A × X) : K :=
  Meas.expect (M.aimLaw h x y) disc

/-- **The term of a waypoint in the count**: `term (Ψ_h(y)/p₀) (q_h(y | x))`.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`: the term of a waypoint from its volume and its discounted probability
* `p₀`: the yardstick, the weight of volume 1
* `disc`: the discount of a duration
* `h`: the human
* `x`: the state
* `y`: the waypoint

The result is a scalar. -/
noncomputable def wayTerm [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) (x : X) (y : Option A × X) : K :=
  term (M.wayW h y / p₀) (M.aimQ disc h x y)

/-- **The kernel of the count of one model**: no weight leaves a terminal state; from another
state `x` the landing of each waypoint `y` of `h` gets the term of `y`.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `wayTerm`
* `h`: the human

The result is a kernel on the states. -/
noncomputable def countKern [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) : Kern K X X := fun x =>
  if M.terminal x then 0
  else ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y • Meas.pure y.2

/-- **The constant of the count of one model**: the continuation count at a terminal state, and
1 elsewhere, for the empty goal.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `M`: the model
* `Vbar`: the continuation count `V̄_h` at the terminal states
* `x`: the state

The result is a scalar. -/
def countConst [Zero K] [One K] (M : WayModel K D H A Ar X) (Vbar : X → K) (x : X) : K :=
  if M.terminal x then Vbar x else 1

/-- **The count of one model** (the level I before the logarithm): the solution of
`V_h(x) = 1 + ∑_y term(Ψ_h(y)/p₀, q_h(y | x)) V_h(x′)` over the waypoints `y = (a, x′)` of `h`
at `x`, with `V_h = V̄_h` at the terminal states, by the core's `linSolve`.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `wayTerm`
* `Vbar`: the continuation counts at the terminal states
* `h`: the human

The result is a function from the states to the scalars. -/
noncomputable def count [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → X → K) (h : H) : X → K :=
  linSolve M.rank (M.countConst (Vbar h)) (M.countKern term p₀ disc h)

/-- **The rank law of a model**: from a state that is not terminal, every waypoint lands at a
state of lower rank.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model

The result is a proposition. -/
def RankLaw [Zero K] (M : WayModel K D H A Ar X) : Prop :=
  ∀ x, M.terminal x = false → ∀ h, ∀ y ∈ M.ways h x, M.rank y.2 < M.rank x

open Classical in
/-- **A player who does not appear in the model**: it does not act in the moves of the model, all
landings of a move are its waypoints, and its aim changes nothing: the move ends at `x′` as under
`π⁰_H`. (The note: "a player who does not appear in the finest model does not act in its moves",
and "the aim does not change the behaviour".)

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `h`: the player

The result is a proposition, the conjunction of the fields. -/
structure Absent [Semiring K] (M : WayModel K D H A Ar X) (h : H) : Prop where
  /-- the waypoints of the player record no action -/
  no_action : ∀ x, ∀ y ∈ M.ways h x, y.1 = none
  /-- every landing of a move is a waypoint of the player -/
  all_landings : ∀ x, M.terminal x = false → ∀ m ∈ (M.moveLaw x).support,
    ((none : Option A), m.2) ∈ M.ways h x
  /-- the law of the duration on the event that the move ends at `x′` is that under `π⁰_H` -/
  aim_eq : ∀ x, M.terminal x = false → ∀ x', M.aimLaw h x (none, x') =
    Meas.map Prod.fst ((M.moveLaw x).filter fun m => m.2 = x')

end WayModel

/-- **A situation**: the list of the current states of the models on a chain of the tree, the
finest first and the root last. Every list is a situation as a type; the chains from the root
are `Hierarchy.IsSit`.

* `ι`: the nodes of the tree, one per model
* `St`: the states of each model

The result is the type of such lists. -/
abbrev Sit (ι : Type) (St : ι → Type) : Type := List (Σ i, St i)

/-- **A hierarchy of models**: a model at each node of a tree, with the laws that link a model
to its parent. A model other than the root describes one stretch of its parent in more detail:
the stretch starts at the states of the parent where `enter` names the model, and ends at the
terminal states of the model, its exits.

* `K`: the scalars
* `D`: the durations of moves
* `H`: the labels of the human players, common to all models
* `A`, `Ar`: the humans' and the robot's actions
* `ι`: the nodes of the tree
* `St`: the states of each model
* `[Zero K]`: the weight 0 of a law

The result is the type of such hierarchies. -/
structure Hierarchy (K D H A Ar ι : Type) (St : ι → Type) [Zero K] where
  /-- the model at each node -/
  model : (i : ι) → WayModel K D H A Ar (St i)
  /-- the number `ω_h` of humans that the player `h` stands for -/
  humans : H → K
  /-- the root, the coarsest model -/
  root : ι
  /-- the parent of each model; the root is its own parent -/
  parent : ι → ι
  /-- the depth of each model in the tree -/
  depth : ι → ℕ
  /-- at a state that starts a stretch refined by a child: the child and its entry law there -/
  enter : (i : ι) → St i → Option (Σ c : ι, Meas K (St c))
  /-- the exit law `ε_c(· | e)` of each model: the law of the state of the parent after the
  exit `e` -/
  exit : (c : ι) → St c → Meas K (St (parent c))
  /-- a rank on the situations that every move and every hand-over lowers: it witnesses that
  the compound model is acyclic -/
  rank : Sit ι St → ℕ

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type}

section Semiring

variable [Semiring K] (Hy : Hierarchy K D H A Ar ι St)

/-- **The hand-over at an exit**: the chain is shortened. The exit and the old state of the
parent are dropped, and the new state of the parent is drawn from the exit law.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `i`: the finest model of the situation
* `x`: its state, an exit
* the last argument: the chain above `i`, the state of the parent first

The result is the law of the next situation, or `none` if there is no parent on the chain. -/
noncomputable def exitStep (i : ι) (x : St i) : Sit ι St → Option (Meas K (Sit ι St))
  | [] => none
  | _ :: up => some (Meas.map (fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i) :: up) (Hy.exit i x))

/-- **The hand-over at the start of a refined stretch**: the chain is extended by the state of
the child, drawn from its entry law.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `i`: the finest model of the situation
* `x`: its state
* `up`: the chain above `i`

The result is the law of the next situation, or `none` if no child refines a stretch that
starts at `x`. -/
noncomputable def enterStep (i : ι) (x : St i) (up : Sit ι St) : Option (Meas K (Sit ι St)) :=
  (Hy.enter i x).map fun cμ =>
    Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) cμ.2

/-- **One hand-over of the compound model**: at an exit of the finest model the chain is
shortened (`exitStep`), at the start of a refined stretch it is extended (`enterStep`). A
hand-over takes no time and ends no move.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* the last argument: the situation

The result is the law of the next situation, or `none` if the situation is settled. -/
noncomputable def hand : Sit ι St → Option (Meas K (Sit ι St))
  | [] => none
  | ix :: up =>
    if (Hy.model ix.1).terminal ix.2 then Hy.exitStep ix.1 ix.2 up
    else Hy.enterStep ix.1 ix.2 up

/-- **The edge of the compound model**, read on the settled situations: the state of the finest
model is terminal (in a settled situation that model is the root).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* the last argument: the situation

The result is a Boolean (`true` for the empty list, which is no situation). -/
def atEdge : Sit ι St → Bool
  | [] => true
  | ix :: _ => (Hy.model ix.1).terminal ix.2

/-- one step of the recursion of `settle`: a settled situation stays; otherwise one hand-over,
then the law `v` of the settled situation from there.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* `s`: the situation
* `v`: the laws of the settled situation from the next situations

The result is a law on the situations. -/
noncomputable def settleStep (s : Sit ι St) (v : Sit ι St → Meas K (Sit ι St)) :
    Meas K (Sit ι St) :=
  match Hy.hand s with
  | none => Meas.pure s
  | some μ => Meas.bind μ v

/-- **The law of the settled situation** `R`: hand-overs are repeated until the situation is
settled, by the recursion on the rank. For a move from `s = ⟨i, x⟩ :: up` that lands at `x′`,
the note's `R(· | s, x′)` is `Hy.settle (⟨i, x′⟩ :: up)`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy

The result is a kernel on the situations. -/
noncomputable def settle : Sit ι St → Meas K (Sit ι St) :=
  rankFix Hy.rank Hy.settleStep Meas.pure

/-- **Hand-overs lower the rank.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy

The result is a proposition. -/
def HandLaw : Prop :=
  ∀ s μ, Hy.hand s = some μ → ∀ s' ∈ μ.support, Hy.rank s' < Hy.rank s

/-- **Moves lower the rank**: at every settled chain, a waypoint of the finest model lands at a
situation of lower rank. Nothing is asked at a state whose stretch a child refines, because the
compound model never makes the coarse move there.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy

The result is a proposition. -/
def WayLaw : Prop :=
  ∀ (i : ι) (x : St i) (up : Sit ι St), Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = none →
    (Hy.model i).terminal x = false → ∀ h, ∀ y ∈ (Hy.model i).ways h x,
      Hy.rank ((⟨i, y.2⟩ : Σ i, St i) :: up) < Hy.rank ((⟨i, x⟩ : Σ i, St i) :: up)

/-- **The laws of the tree**: the root is its own parent, every other model lies deeper than
its parent, and a stretch is refined by a child of the model it belongs to.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy

The result is a proposition, the conjunction of the fields. -/
structure IsTree : Prop where
  /-- the root is its own parent -/
  parent_root : Hy.parent Hy.root = Hy.root
  /-- a model other than the root lies deeper than its parent -/
  depth_lt : ∀ c, c ≠ Hy.root → Hy.depth (Hy.parent c) < Hy.depth c
  /-- the model entered at a state of `i` is a child of `i` -/
  enter_child : ∀ i x cμ, Hy.enter i x = some cμ → Hy.parent cμ.1 = i ∧ cμ.1 ≠ Hy.root

/-- **The situations of the hierarchy**: the chains from the root down, in which each state
starts the stretch that the next finer model of the chain refines. (The note says that the state
lies in the stretch; here a coarse state stays at the start of its stretch until the exit, so the
two differ only for a situation that is observed in the middle of a coarse move.)

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `Hy`: the hierarchy
* the last argument: the list of states, finest first

The result is a proposition. -/
def IsSit : Sit ι St → Prop
  | [] => False
  | [ix] => ix.1 = Hy.root
  | ix :: jy :: up =>
    (∃ μ, Hy.enter jy.1 jy.2 = some ⟨ix.1, μ⟩) ∧ IsSit (jy :: up)

end Semiring

section Field

variable [Field K] (Hy : Hierarchy K D H A Ar ι St)

/-- the kernel of the moves of the compound model: from a situation whose finest state `x` is
not terminal, each waypoint `(a, x′)` of `h` in the finest model sends its term to the chain
with `x′` in place of `x`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* the last argument: the situation

The result is a weighted law on the situations. -/
noncomputable def moveKern (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) :
    Sit ι St → Meas K (Sit ι St)
  | [] => 0
  | ix :: up =>
    if (Hy.model ix.1).terminal ix.2 then 0
    else ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y •
        Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The kernel of the count of the compound model**: at a situation that is not settled the
hand-over, with its probabilities; at a settled situation the moves of the finest model
(`moveKern`).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human

The result is a kernel on the situations. -/
noncomputable def countKern (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) :
    Kern K (Sit ι St) (Sit ι St) := fun s =>
  (Hy.hand s).getD (Hy.moveKern term p₀ disc h s)

/-- **The constant of the count of the compound model**: 0 at a situation that is not settled
(a hand-over ends no move, so it adds no goal), the continuation count at the edge, and 1 at
every other settled situation, for the empty goal.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `Vbar`: the continuation count `V̄_h` at the edge
* `s`: the situation

The result is a scalar. -/
noncomputable def countConst (Vbar : Sit ι St → K) (s : Sit ι St) : K :=
  if (Hy.hand s).isSome then 0 else if Hy.atEdge s then Vbar s else 1

/-- **The count on the situations** (`V_h` of the note, on the compound model): the solution of
the linear system with `countConst` and `countKern`, by the core's `linSolve`. At a settled
situation `s = ⟨i, x⟩ :: up` off the edge it is
`V_h(s) = 1 + ∑_y term(Ψ_h(y)/p₀, q_h(y | x)) ∑_s′ R(s′ | s, x′) V_h(s′)` over the waypoints
`y = (a, x′)` of `h` in the finest model (`count_handover`, `CompoundRec.lean`). It is the count
of one model, applied to the compound model with the waypoints `(a, x′, s′)`, for a term that a
split in proportion leaves alone (`TermSplits`; `termReal ζ` and `goalContribution n` are such). The
reading with the waypoints `(a, s′)` of the note's text is `Hierarchy.mergedCount`
(`CompoundMerge.lean`): it differs when two landings lead to the same `s′`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `Vbar`: the continuation counts at the edge
* `h`: the human

The result is a function from the situations to the scalars. -/
noncomputable def count (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K)
    (h : H) : Sit ι St → K :=
  linSolve Hy.rank (Hy.countConst (Vbar h)) (Hy.countKern term p₀ disc h)

end Field

/-- **A hierarchy of one model**: the tree has one node, no stretch is refined, and nothing is
handed over in a situation of one state. The other chains do not occur; the exit law (stay at the
state where the model ends) and the rank (the ranks of all states of the chain, each plus 1) are
such that the laws of a hierarchy hold for them too.

* `K`, `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `X`: the states of the model (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `ω`: the number of humans of each player

The result is a hierarchy on the tree `Unit`. -/
noncomputable def single {X : Type} [Semiring K] (M : WayModel K D H A Ar X) (ω : H → K) :
    Hierarchy K D H A Ar Unit (fun _ => X) where
  model _ := M
  humans := ω
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank s := (s.map fun ix => M.rank ix.2 + 1).sum

/-- the edge data of a hierarchy of one model: the continuation count of the model at the
situation of one state, and 1 elsewhere.

* `K`, `H`: as in `Hierarchy` (implicit)
* `X`: the states of the model (implicit)
* `[One K]`: the weight 1
* `Vbar`: the continuation counts of the model
* `h`: the human
* the last argument: the situation

The result is a scalar. -/
def singleBar {X : Type} [One K] (Vbar : H → X → K) (h : H) : Sit Unit (fun _ => X) → K
  | [ix] => Vbar h ix.2
  | _ => 1

end Hierarchy

end SafeAgents

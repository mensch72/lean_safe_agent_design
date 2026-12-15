import SafeAgents.Core.Fin

/-!
# Goal labels, meaning maps and the humans' policy models

Goal labels are a type `Γ` fixed before the state type; meanings are separate maps (F9, L6).
The core does not mention goals: a metric receives the meaning as an argument.

Both goal types have semantics, given by the metrics of `SafeAgents/Power/Metrics.lean`:

* a **reach goal** `g : X → Bool` (a set of states, first-hit semantics): attained by the first
  *waypoint* move that lands in `g` (F2), or at once if the start state is in `g`;
* a **waypoint-sequence goal** `cells : List (X → Bool)`: the successive waypoints must lie in
  the successive cells.

Part of the library `Models/` (plan Section 7.3, decision 17); moved here from
`SafeAgents/Metrics/Goals.lean` by task 2.18, with the statements and names unchanged.
-/

namespace SafeAgents

/-! ### Labels and meaning maps -/

/-- **The meaning of a goal label**: which histories attain the goal.  Mathematically either a set
`G ⊆ X` of states (a reach goal) or a finite sequence `C₁, …, Cₙ` of sets of states (a
waypoint-sequence goal); sets are given by their indicators `X → Bool`.

* `X`: the states

The result is the type of meanings over `X`. -/
inductive Meaning (X : Type) : Type
  /-- A reach goal: a set of states, attained at the first waypoint in it (EMPO paper).

  * `target`: the set `G` of states to reach, as its indicator -/
  | reach (target : X → Bool)
  /-- A waypoint-sequence goal: cells to be visited in this order at successive waypoints
  (a plain waypoint sequence is the case of one-point cells).

  * `cells`: the cells `C₁, …, Cₙ` in the order of the visits, each as its indicator -/
  | waypoints (cells : List (X → Bool))

/-- **Goal labels** `Γ` (fixed before `X`) with their meanings and weights (F9).  Mathematically a
labelled family of goals `(g_γ)_{γ ∈ Γ}` with a weight `w(γ)` for each label.

* `Γ`: the goal labels
* `X`: the states, which the meanings refer to
* `K`: the scalars, the type of the weights

The result is the type of such specifications. -/
structure GoalSpec (Γ : Type) (X : Type) (K : Type) where
  /-- the meaning map: the goal `g_γ` that each label `γ` stands for -/
  meaning : Γ → Meaning X
  /-- the weight `w(γ)` of a goal label: a general function into `K` -/
  weight : Γ → K

/-- **A goal-conditioned policy model**: one profile per goal label; only the part of the human in
question is read (decision 6).  Mathematically a map `γ ↦ π_γ` from goal labels to behavioural
policy profiles.

* `S`: the signature of the game (event types, information states, actions)
* `Γ`: the goal labels
* `K`: the scalars, the type of the weights of the actions

The result is the type of maps from goal labels to profiles, `Γ → Profile S K`. -/
abbrev GoalPolicy (S : GameSig) (Γ : Type) (K : Type) : Type := Γ → Profile S K

/-- **An aiming map**: a profile per next target cell (C22); a goal-conditioned policy that aims at
the next target only is `fun γ => aim (next target of γ)`.  Mathematically a map `C ↦ π_C` from
sets of states (the next cell to reach) to behavioural policy profiles.

* `S`: the signature of the game
* `X`: the states, of which the target cells are sets
* `K`: the scalars, the type of the weights of the actions

The result is the type of maps from cells (indicators `X → Bool`) to profiles. -/
abbrev AimPolicy (S : GameSig) (X : Type) (K : Type) : Type := (X → Bool) → Profile S K

end SafeAgents

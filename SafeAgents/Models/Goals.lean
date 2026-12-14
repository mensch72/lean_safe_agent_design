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

/-- the meaning of a goal label -/
inductive Meaning (X : Type) : Type
  /-- a reach goal: a set of states, attained at the first waypoint in it (EMPO paper) -/
  | reach (target : X → Bool)
  /-- a waypoint-sequence goal: cells to be visited in this order at successive waypoints
  (a plain waypoint sequence is the case of one-point cells) -/
  | waypoints (cells : List (X → Bool))

/-- goal labels `Γ` (fixed before `X`) with their meanings and weights (F9) -/
structure GoalSpec (Γ : Type) (X : Type) (K : Type) where
  /-- the meaning map -/
  meaning : Γ → Meaning X
  /-- the weight of a goal label: a general function into `K` -/
  weight : Γ → K

/-- a goal-conditioned policy model: one profile per goal label; only the part of the human in
question is read (decision 6) -/
abbrev GoalPolicy (S : GameSig) (Γ : Type) (K : Type) : Type := Γ → Profile S K

/-- an aiming map: a profile per next target cell (C22); a goal-conditioned policy that aims at
the next target only is `fun γ => aim (next target of γ)` -/
abbrev AimPolicy (S : GameSig) (X : Type) (K : Type) : Type := (X → Bool) → Profile S K

end SafeAgents

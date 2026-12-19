import SafeAgents.Core.Fin

/-!
# Goal labels and meaning maps

Goal labels are a type `Γ` fixed before the state type; meanings are separate maps (F9, L6).
The core does not mention goals: a metric receives the meaning as an argument.

Moved here from `SafeAgents/Metrics/Goals.lean` by the batch move of plan task 2.18 (decision
17: what is model-like above the core goes into `Models`), with no change of a statement. By
ruling 40 these declarations stay in the main library; nothing new is built on them.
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

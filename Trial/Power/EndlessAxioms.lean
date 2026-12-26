import Trial.Power.EndlessMetric

/-!
# Trial: axioms for the complete metric where plays may never end

The axioms `TimeMetricAxioms` speak of hierarchies whose plays end, since some rank falls at every
move. In a model in which a situation can recur there is no such rank, and the note's recursion for
the count may have several solutions, or none that is finite. This file states what is asked of a
metric that has values there as well (`EndlessAxioms`):

* **where every play ends it meets the axioms for plays that end** (`EndlessMetric.Extends`);
* **elsewhere its values are the limits of its values for plays that are cut after more and more
  steps** (`EndlessMetric.LimitOfCuts`). At the cut stands the count 1, as for a player that can
  only stay where it is. For long-term power any number `b` may stand at the cut, and the same limit
  is asked for each `b`, wherever time runs on (`Hierarchy.RunsOn`).

The metric of the note is read in the same way (`endlessMetric`): the count is the supremum over the
cut plays (`Hierarchy.endCount`), possibly `∞`; so the power of a player, and that of all, may be
`∞`; long-term power is read from `Hierarchy.endLow`.

**Time runs on** (`Hierarchy.RunsOn`) if for every positive discount rate the discounted weight of
what is left after `n` steps goes to 0. It is a condition on the hierarchy alone, and it holds
exactly if the value at the cut does not matter in the end (`Hierarchy.runsOn_iff`,
`EndlessLow.lean`). In a loop that takes no time it fails (`Rounds.still`, `EndlessExample.lean`).

The behaviour of the players and of the robot is part of a hierarchy, by the laws of its moves. So a
rule of the robot that itself reads the long-term power of later situations is not covered here:
there the laws of the moves and long-term power would have to be found together.

The theorems: `endless_iff` (`EndlessIff.lean`), `endless_iff_unique` (`EndlessRec.lean`).

**Status**: every definition is for review; the theorem of this file is proved in Lean, with the
standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow WholeMetric Endless
open scoped ENNReal

variable {A Ar : Type}

/-! ### The metric -/

/-- **A power metric on hierarchies whose plays may never end** (for review); the counterpart of
`TimeMetric` with values that may be infinite: four values at every situation, for every finite type
`H` of players, every hierarchy of models and every choice of values at its edge.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure EndlessMetric (A Ar : Type) where
  /-- `V`: what each player can bring about, a count, possibly `∞`, from the counts at the edge -/
  V : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → H → Sit ι St → ℝ≥0∞
  /-- `I`: the power of each player now, in bits, from the counts at the edge -/
  I : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → H → Sit ι St → EReal
  /-- `P`: the power of all players now, from the counts at the edge -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → Sit ι St → EReal
  /-- `L`: long-term power, from the counts and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → (Sit ι St → ℝ) → Sit ι St → EReal

namespace Hierarchy

variable {H ι : Type} {St : ι → Type} (Hy : Hierarchy ℝ RandTime H A Ar ι St)

/-- **The count of a play that may never end** (for review): the supremum, over the number of steps,
of the counts of the cut plays.

* `A`, `Ar`, `H`, `ι`, `St`: the players' actions, the robot's actions, the players, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `ζ`: the exponent
* `p₀`: the yardstick of volumes
* `ω`: the discount rate of the players
* `Vbar`: the counts at the edge
* `h`: the player
* `s`: the situation

The result is an extended nonnegative real. If the counts at the edge are at least 1 it is the limit
of the counts of the cut plays (`tendsto_cutCount`) and the least solution of the note's recursion
that is at least 1 (`Hierarchy.Sound.endCount_le`). -/
noncomputable def endCount (ζ p₀ ω : ℝ) (Vbar : Sit ι St → ℝ) (h : H) (s : Sit ι St) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n s)

/-- **The count of powerlessness of a play that may never end** (for review): the supremum, over the
number of steps, of its values for the cut plays with 0 at the cut; long-term power is `-(1/η) log₂`
of it.

* `A`, `Ar`, `H`, `ι`, `St`: the players' actions, the robot's actions, the players, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `η`, `κ`, `ω`: the exponent, the unit and the discount rate of long-term power
* `P`: the power of all now, possibly `∞`
* `Lbar`: long-term power at the edge
* `s`: the situation

The result is an extended nonnegative real. -/
noncomputable def endLow (η κ ω : ℝ) (P : Sit ι St → EReal) (Lbar : Sit ι St → ℝ) (s : Sit ι St) :
    ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (Hy.cutLow (fun _ s => (lack η (P s)).toReal)
    (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω) (fun s => lowOf η (Lbar s)) 0 n s)

/-- **Every play ends** (for review): hand-overs, moves aimed at a waypoint and moves at which
nobody aims all lower the rank.

* `A`, `Ar`, `H`, `ι`, `St`: the players' actions, the robot's actions, the players, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy

The result is a proposition. -/
def Ends : Prop := Hy.Lawful ∧ Hy.FlowLaw

/-- **Time runs on** (for review): for every positive discount rate `ω` and every situation, the
mean of `e^(-ω D)` over the total time `D` of the next `n` steps, counted where the play has not
ended, goes to 0 as `n` grows.

* `A`, `Ar`, `H`, `ι`, `St`: the players' actions, the robot's actions, the players, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy

The result is a proposition about the hierarchy, in which no number of a metric occurs. It holds
where every play ends (`Hierarchy.Ends.runsOn`) and wherever the next `N` steps take some time on
average, by a common bound (`Hierarchy.Sound.runsOn_of_steps`). -/
def RunsOn : Prop := ∀ ω, 0 < ω → ∀ s,
  Tendsto (fun n => kPow (Hy.lowKern (RandTime.disc ω)) n (fun _ => (1 : ℝ)) s) atTop (𝓝 0)

end Hierarchy

/-- **The complete metric of the published note, for plays that may never end** (for review): the
same formulas as `timeMetric`, with the count and the count of powerlessness read as limits.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `n`: the six numbers `ζ`, `ω_H`, `ξ`, `η`, `ω_r`, `κ`
* `p₀`: the yardstick of volumes

The result is a power metric whose values may be infinite. -/
noncomputable def endlessMetric (n : Numbers) (p₀ : ℝ) : EndlessMetric A Ar where
  V _ _ _ _ Hy Vbar h := Hy.endCount n.ζ p₀ n.ωH (Vbar h) h
  I _ _ _ _ Hy Vbar h s := bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)
  P _ _ _ _ Hy Vbar s := powerAll n.ξ Hy.humans fun h =>
    bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)
  L _ _ _ _ Hy Vbar Lbar s := bits (-(1 / n.η)) (Hy.endLow n.η n.κ n.ωr (fun s =>
    powerAll n.ξ Hy.humans fun h => bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) Lbar s)

/-! ### The axioms -/

/-- **Where every play ends the metric has the values of `M₀`** (for review).

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric with values that may be infinite
* `M₀`: a metric for plays that end

The result is a proposition: on every hierarchy of `TimeClass` the four values agree. -/
def EndlessMetric.Extends (M : EndlessMetric A Ar) (M₀ : TimeMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), TimeClass ι St Hy Vbar →
      ∀ s, (∀ h, M.V H ι St Hy Vbar h s = ENNReal.ofReal (M₀.V H ι St Hy Vbar h s)) ∧
        (∀ h, M.I H ι St Hy Vbar h s = (M₀.I H ι St Hy Vbar h s : EReal)) ∧
        M.P H ι St Hy Vbar s = (M₀.P H ι St Hy Vbar s : EReal) ∧
        ∀ Lbar, M.L H ι St Hy Vbar Lbar s = (M₀.L H ι St Hy Vbar Lbar s : EReal)

/-- **The values are the limits of those for the cut plays** (for review): for every hierarchy with
sound data and with a state in each model, and counts of at least 1 at the edge, the values of `M`
at the situation with `k` steps to go, on the cut hierarchy, converge to its values at the
situation. At the cut stands the count 1. For long-term power this is asked where time runs on and
the values at the edge are bounded below, with every number `b` at the cut.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric

The result is a proposition. The limits are taken in `[0, ∞]` for the count and in `[-∞, ∞]` for the
three powers. -/
def EndlessMetric.LimitOfCuts (M : EndlessMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type) [∀ i, Nonempty (St i)]
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), Hy.Sound →
      (∀ h s, 1 ≤ Vbar h s) → ∀ s,
        (∀ h, Tendsto (fun k => M.V H ι (fun i => St i × ℕ) Hy.cut
          (fun h => cutEdge 1 (Vbar h)) h (cutStart k s)) atTop (𝓝 (M.V H ι St Hy Vbar h s))) ∧
        (∀ h, Tendsto (fun k => M.I H ι (fun i => St i × ℕ) Hy.cut
          (fun h => cutEdge 1 (Vbar h)) h (cutStart k s)) atTop (𝓝 (M.I H ι St Hy Vbar h s))) ∧
        Tendsto (fun k => M.P H ι (fun i => St i × ℕ) Hy.cut
          (fun h => cutEdge 1 (Vbar h)) (cutStart k s)) atTop (𝓝 (M.P H ι St Hy Vbar s)) ∧
        ∀ (Lbar : Sit ι St → ℝ) (B : ℝ), Hy.RunsOn → (∀ s, B ≤ Lbar s) → ∀ b : ℝ,
          Tendsto (fun k => M.L H ι (fun i => St i × ℕ) Hy.cut
            (fun h => cutEdge 1 (Vbar h)) (cutEdge b Lbar) (cutStart k s)) atTop
            (𝓝 (M.L H ι St Hy Vbar Lbar s))

/-- **The axioms for plays that may never end** (for review): where every play ends the metric has
the values of a metric `M₀` that meets the axioms for plays that end, and its values are the limits
of those for the cut plays.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `p₀`: the yardstick of volumes

The result is a proposition. -/
def EndlessAxioms (M : EndlessMetric A Ar) (p₀ : ℝ) : Prop :=
  (∃ M₀ : TimeMetric A Ar, TimeMetricAxioms M₀ p₀ ∧ M.Extends M₀) ∧ M.LimitOfCuts

/-- **Two metrics have the same values** (for review), on every hierarchy with sound data and counts
of at least 1 at the edge, in which each model has a state or every play ends; long-term power is
compared where every play ends, and where time runs on and the values at the edge are bounded below.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`, `M'`: the two metrics

The result is a proposition. -/
def EndlessMetric.Same (M M' : EndlessMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), Hy.Sound →
      (∀ h s, 1 ≤ Vbar h s) → ((∀ i, Nonempty (St i)) ∨ Hy.Ends) → ∀ s,
        (∀ h, M.V H ι St Hy Vbar h s = M'.V H ι St Hy Vbar h s) ∧
        (∀ h, M.I H ι St Hy Vbar h s = M'.I H ι St Hy Vbar h s) ∧
        M.P H ι St Hy Vbar s = M'.P H ι St Hy Vbar s ∧
        ∀ Lbar, (Hy.Ends ∨ Hy.RunsOn ∧ ∃ B, ∀ s, B ≤ Lbar s) →
          M.L H ι St Hy Vbar Lbar s = M'.L H ι St Hy Vbar Lbar s

/-! ### Where every play ends -/

namespace Endless

/-- The supremum of a growing sequence that stays at `l` from some step on is `l`.

* `hu`, `h`: `Monotone u`; `∀ (n : ℕ), N ≤ n → u n = l`
* `u`: the sequence (implicit), with `hu`: it grows
* `N`, `l`: the step and the value (implicit), with `h`: from this step on the sequence has this
  value

The result is the equation. -/
theorem iSup_ofReal_of_ge {u : ℕ → ℝ} (hu : Monotone u) {N : ℕ} {l : ℝ} (h : ∀ n, N ≤ n → u n = l) :
    (⨆ n, ENNReal.ofReal (u n)) = ENNReal.ofReal l := by
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_)
    (le_iSup_of_le N (ENNReal.ofReal_le_ofReal (h N le_rfl).ge))
  exact (hu (le_max_left n N)).trans (h _ (le_max_right n N)).le

end Endless

end SafeAgents

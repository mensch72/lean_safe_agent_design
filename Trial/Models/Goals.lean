import SafeAgents.Models.GoalSets
import SafeAgents.Power.Metrics

/-!
# Trial: goals (step 5 of the batch)

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/GoalSets.lean`. What stays here: the examples.

The specification is `notes/model-design.md`, Section 5, and `GoalSet.trajectory_scale` of
Section 4.1: goal families of every kind; goal sets with volume, listed and of trajectories; the
integral over a goal family; the merge of two goal sets; capability at most volume.

* Section 5.3 (legs, `seqKernel`, `seqConst`, `seqCap`) is the main library's
  (`SafeAgents/Power/Metrics.lean`).  The capability of a sequence is defined leg by leg, under
  Assumption T ("one target at a time", ruling 19): an assumption of the modeller's belief, cited
  by every statement that rests on it; it is not a hypothesis in Lean, since the record has no
  belief for a whole sequence (Section 5.3).
* Choice of Section 11.1 that this file follows, as recommended there: the carrier of a goal
  family is a predicate (item 13), so `GoalSet.WF` has no Boolean checker in general.
* Properties defined in words only and not stated here (Section 11.2, item 18): "the cells are a
  partition" (Section 5.2).  Checked by the mathematics reviews and not stated in Lean: the
  existence of the integral over a trajectory goal set (Section 5.4), items 1 and 3 of Section
  5.5, and the landing bound (Section 5.6).
* Not printed in the specification and needed to compile: `WorldModel.scale` and
  `mass_filter_scale` (to state and prove `GoalSet.trajectory_scale`).  The specification gives
  no names for `GoalSet.listed_hasIntegral` (Section 5.4) and for item 2 of Section 5.5
  (`GoalSet.trajectory_volume_of_mergedAlong`, `GoalSet.trajectory_carrier_of_mergedAlong`).
* `GoalSet` and `GoalFamily` live beside `GoalSpec` (`SafeAgents/Models/Goals.lean`), which nothing
  uses since step 8 of the batch; its removal from the main library waits for step 1 (Section
  10.4).
-/

namespace SafeAgents

variable {S : GameSig} {X Y K D Γ Γ' A C F M V : Type}

/-! ### Section 5.2: the empty sequence

It has the volume 1 (by definition) and the capability 1 (`EventGameForm.seqCap_nil`, in the
core). -/

/-- the empty sequence has the volume 1: the volume `∏ᵢ Ψ(cell cᵢ) / p₀` of the trajectory goal
set is the empty product at `[]`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the world model
* `C`: the cell labels
* `[Field K]`, `[LinearOrder K]`: the division by `p₀` and the order in which positivity is stated
* `W`: the world model, read for its importance measure Ψ
* `cell`: the set of states of each cell label, as its indicator
* `p₀`: the reference mass, by which the mass of each cell is divided

The result is the equation `volume [] = 1`, by definition. -/
example [Field K] [LinearOrder K] (W : WorldModel S X K D) (cell : C → X → Bool) (p₀ : K) :
    (GoalSet.trajectory W cell p₀).volume [] = 1 := by
  simp [GoalSet.trajectory]

end SafeAgents

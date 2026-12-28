import SafeAgents.Power.CompoundMetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Trial.Power.VolumeShares

/-!
# The metric for a model whose states fill a continuum

The published note's formulas are sums over the next states. Where a person drives, the next state
is a place, and the places fill a continuum. Here is the metric for such models. Nobody can aim at
one exact place: from the state `x` and with the own action `a`, the chance to land in a small
region around `y` is a density `f(x, y)` times its volume. Different ways to aim give different
densities, and `reach` is the greatest one. A region of the volume `v` that `h` reaches with the
discounted chance `f v` adds `(Ψ_h(a) v/p₀)^(1−ζ) (f v)^ζ = (Ψ_h(a)/p₀)^(1−ζ) f^ζ v` to the count,
so the sum over the next states becomes an integral (`wideV_move`):

`V_h(x) = 1 + ∑_a (Ψ_h(a)/p₀)^(1−ζ) ∫ f_{h,a}(x, y)^ζ V_h(next(x, y)) Ψ_x(dy)`.

*The landing `y` and the state `next(x, y)` where the play goes on are kept apart.* In a model by
itself they are the same. In a hierarchy of models a move of a fine model changes the state of this
model only, and the place in a coarser model stays as it is. There the states `x` are the situations
of the hierarchy, the landings are the states of the finest model, and `next(x, y)` is the situation
with the new state, after the hand-overs that follow. The volume `Ψ_x` of a set of landings may
depend on the situation. If the result of a hand-over is random, the landing names it, too, and its
chance is a factor of the volume, as in the published note: `v_y = Ψ_h(a) Ψ(x′) Pr(s′)/p₀`. So the
levels of a hierarchy that have a continuum of states can be any.

Power now, long-term power and the rule are as in `CompoundMetric.lean`, with integrals over the
next state (`wideVL_move`). `WideGrid.lean` has the model on a grid. `WideGridLimit.lean` and
`WideGridLow.lean` prove that the metric on ever finer grids tends to this one, and `WideFix.lean`
that no other numbers are such limits. `WideSteer.lean` is an example, `WideVisit.lean` one with two
levels, of which the coarser one is a continuum. The behaviour of the robot is part of the data
here; `WideLoop.lean` treats a robot that follows the soft rule of its own metric. Specification:
`notes/weighted-metric.md`, Section 7.5.

* `WideModel`: the data. `rank` is a number that every move lowers, so every play ends.
* `WideModel.Fits`: the conditions at each single state, without a topology. `WideModel.Ok`: these
  and continuity.
* `wideV`, `wideI`, `wideP`, `wideLow`, `wideVL`, `wideL`, `wideQ`, `wideQMove`, `widePi`,
  `widePiMove`: the metric and the robot's rule.
* `wideV_unique`, `wideVL_unique`: the equations have only one solution.
-/

namespace SafeAgents

open MeasureTheory

/-- **A model whose states may fill a continuum.**

* `H`: the persons
* `A`: the own actions
* `Ar`: the robot's actions
* `J`: the ways to aim
* `S`: the states
* `Y`, `[MeasurableSpace Y]`: the landings, and the sets of landings that have a volume

The result is a type; its fields are the data. -/
structure WideModel (H A Ar J S Y : Type) [MeasurableSpace Y] where
  /-- the states at which the model ends -/
  terminal : Set S
  /-- the border: the states where the robot's behaviour may jump from one value to another -/
  border : Set S
  /-- `next x y`: the state where the play goes on after the landing `y` from `x` -/
  next : S → Y → S
  /-- `vol x`: the volume `Ψ_x` of a set of landings, seen from the state `x` -/
  vol : S → Measure Y
  /-- the weight `Ψ_h(a)` of each action; not acting (`none`) has the weight 1 -/
  actW : H → A → ℝ
  /-- for how many persons each player stands -/
  humans : H → ℝ
  /-- `aim h a j x y`: the discounted chance per volume with which `h`, who aims in the way `j`,
  takes the action `a` at `x` and lands at `y` -/
  aim : H → Option A → J → S → Y → ℝ
  /-- `move b x y`: the chance per volume to land at `y` from `x` if the robot does `b` and nobody
  aims at anything -/
  move : Ar → S → Y → ℝ
  /-- `dur b x y`: how long this move takes -/
  dur : Ar → S → Y → ℝ
  /-- how likely the robot is expected to do each of its actions -/
  robot : S → Ar → ℝ
  /-- a number that every move lowers -/
  rank : S → ℕ

namespace WideModel

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (W : WideModel H A Ar J S Y)

/-- **The data are sound.** Apart from signs and total chances: chances and durations depend
continuously on the state, on the landing and on the way to aim; the volumes seen from the states
are shares of one volume and change continuously with the state; where a landing leads to depends
continuously on the start and on the landing, except for a set of landings without volume; and
almost no landing leads to the border, which contains the frontier of the states where the model
ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[TopologicalSpace Y]`: nearness of ways to aim,
  of states and of landings
* `[MeasurableSpace S]`: the sets of states that can be measured
* `W`: the model

The result is a proposition, the conjunction of the fields. -/
structure Ok [Fintype Ar] [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S]
    [TopologicalSpace Y] : Prop where
  /-- volumes and next states change continuously with the state, and almost no landing leads to
  the border -/
  lands : WideGrid.Lands W.vol W.next W.border
  /-- the frontier of the states where the model ends belongs to the border -/
  end_border : frontier W.terminal ⊆ W.border
  /-- the set of states where the model ends is measurable -/
  end_meas : MeasurableSet W.terminal
  /-- the weights of actions are positive -/
  actW_pos : ∀ h a, 0 < W.actW h a
  /-- every player stands for a positive number of persons -/
  humans_pos : ∀ h, 0 < W.humans h
  /-- chances are not negative -/
  aim_nonneg : ∀ h a j x y, 0 ≤ W.aim h a j x y
  /-- they are continuous in the way to aim, the state and the landing -/
  aim_cont : ∀ h a, Continuous fun p : J × S × Y => W.aim h a p.1 p.2.1 p.2.2
  /-- their total is at most 1 -/
  aim_le : ∀ h a j, ∀ x ∉ W.terminal, ∫ y, W.aim h a j x y ∂W.vol x ≤ 1
  /-- one can only land where the play goes on at a lower rank -/
  aim_rank : ∀ h a j, ∀ x ∉ W.terminal, ∀ y, W.rank x ≤ W.rank (W.next x y) → W.aim h a j x y = 0
  /-- chances are not negative -/
  move_nonneg : ∀ b x y, 0 ≤ W.move b x y
  /-- they are continuous in the state and the landing -/
  move_cont : ∀ b, Continuous fun p : S × Y => W.move b p.1 p.2
  /-- their total is 1 -/
  move_prob : ∀ b, ∀ x ∉ W.terminal, ∫ y, W.move b x y ∂W.vol x = 1
  /-- a move leads to a state of a lower rank -/
  move_rank : ∀ b, ∀ x ∉ W.terminal, ∀ y, W.rank x ≤ W.rank (W.next x y) → W.move b x y = 0
  /-- no move has a negative duration -/
  dur_nonneg : ∀ b x y, 0 ≤ W.dur b x y
  /-- durations are continuous in the state and the landing -/
  dur_cont : ∀ b, Continuous fun p : S × Y => W.dur b p.1 p.2
  /-- the robot's chances are not negative -/
  robot_nonneg : ∀ x b, 0 ≤ W.robot x b
  /-- they add up to 1 -/
  robot_sum : ∀ x, ∑ b, W.robot x b = 1
  /-- they are measurable -/
  robot_meas : ∀ b, Measurable fun x => W.robot x b
  /-- they are continuous outside of the border -/
  robot_cont : ∀ b, ∀ x ∉ W.border, ContinuousAt (fun x => W.robot x b) x
  /-- there is a greatest rank -/
  rank_lt : ∃ K, ∀ x, W.rank x < K

/-- **The conditions at each single state**, without a topology: signs, total chances, and that
every move lowers the rank. They allow a behaviour of the robot that jumps from state to state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `[Fintype Ar]`: finitely many actions of the robot

The result is a proposition. -/
structure Fits [Fintype Ar] : Prop where
  /-- the volume of all landings is finite -/
  vol_fin : ∀ x, IsFiniteMeasure (W.vol x)
  /-- the weights of actions are positive -/
  actW_pos : ∀ h a, 0 < W.actW h a
  /-- every player stands for a positive number of persons -/
  humans_pos : ∀ h, 0 < W.humans h
  /-- chances are not negative -/
  aim_nonneg : ∀ h a j x y, 0 ≤ W.aim h a j x y
  /-- they can be added up over the landings -/
  aim_int : ∀ h a j x, Integrable (W.aim h a j x) (W.vol x)
  /-- their total is at most 1 -/
  aim_le : ∀ h a j, ∀ x ∉ W.terminal, ∫ y, W.aim h a j x y ∂W.vol x ≤ 1
  /-- one can only land where the play goes on at a lower rank -/
  aim_rank : ∀ h a j, ∀ x ∉ W.terminal, ∀ y, W.rank x ≤ W.rank (W.next x y) → W.aim h a j x y = 0
  /-- chances are not negative -/
  move_nonneg : ∀ b x y, 0 ≤ W.move b x y
  /-- they can be added up over the landings -/
  move_int : ∀ b x, Integrable (W.move b x) (W.vol x)
  /-- their total is 1 -/
  move_prob : ∀ b, ∀ x ∉ W.terminal, ∫ y, W.move b x y ∂W.vol x = 1
  /-- a move leads to a state of a lower rank -/
  move_rank : ∀ b, ∀ x ∉ W.terminal, ∀ y, W.rank x ≤ W.rank (W.next x y) → W.move b x y = 0
  /-- no move has a negative duration -/
  dur_nonneg : ∀ b x y, 0 ≤ W.dur b x y
  /-- the robot's chances are not negative -/
  robot_nonneg : ∀ x b, 0 ≤ W.robot x b
  /-- they add up to 1 -/
  robot_sum : ∀ x, ∑ b, W.robot x b = 1

/-- **The greatest chance per volume** with which `h` can take the action `a` and land at `y`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `h`: the player
* `a`: the own action, or none
* `x`: the state
* `y`: the landing

The result is a real. -/
noncomputable def reach (h : H) (a : Option A) (x : S) (y : Y) : ℝ := ⨆ j, W.aim h a j x y

/-- **What a landing adds to the count, per volume**: `∑_a (Ψ_h(a)/p₀)^(1−ζ) f_{h,a}(x, y)^ζ`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `h`, `x`, `y`: as in `reach`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric

The result is a real. -/
noncomputable def countDens [Fintype A] (m : MetricPar) (h : H) (x : S) (y : Y) : ℝ :=
  ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) * W.reach h a x y ^ m.ζ

open Classical in
/-- **One step of the count**: the given number where the model ends, and 1 plus the integral over
the next state elsewhere.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `h`: the player
* `x`: the state
* `u`: the numbers of the next states

The result is a real. -/
noncomputable def countStep [Fintype A] (m : MetricPar) (Vbar : H → S → ℝ) (h : H) (x : S)
    (u : S → ℝ) : ℝ :=
  if x ∈ W.terminal then Vbar h x else 1 + ∫ y, W.countDens m h x y * u (W.next x y) ∂W.vol x

/-- **The count `V_h`** of a model whose states may fill a continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`: as in
  `countStep`

The result is a function of the state. -/
noncomputable def wideV [Fintype A] (m : MetricPar) (Vbar : H → S → ℝ) (h : H) : S → ℝ :=
  rankFix W.rank (W.countStep m Vbar h) fun _ => 0

/-- **The power `I_h`** in bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`: as in `countStep`
* `m`, `Vbar`, `h`, `x`: as in `countStep`, too

The result is a real. -/
noncomputable def wideI [Fintype A] (m : MetricPar) (Vbar : H → S → ℝ) (h : H) (x : S) : ℝ :=
  levelI m.ζ (W.wideV m Vbar h x)

/-- **The power of all, `P`**, in bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players

The result is a real. -/
noncomputable def wideP [Fintype H] [Fintype A] (m : MetricPar) (Vbar : H → S → ℝ) (x : S) : ℝ :=
  levelP m.ξ W.humans fun h => W.wideI m Vbar h x

/-- **The lack of power** `2^(−η P)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players

The result is a real. -/
noncomputable def wideLow [Fintype H] [Fintype A] (m : MetricPar) (Vbar : H → S → ℝ) (x : S) : ℝ :=
  (2 : ℝ) ^ (-(m.η * W.wideP m Vbar x))

/-- **The mean of a function of the next state** after the robot's action `b`: `E_b u(s′)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `u`: the numbers of the next states
* `b`: the robot's action
* `x`: the state

The result is a real. -/
noncomputable def after (u : S → ℝ) (b : Ar) (x : S) : ℝ :=
  ∫ y, W.move b x y * u (W.next x y) ∂W.vol x

/-- **What the robot's action `b` leads to, the present stay included**: the mean of
`(1 − e^(−ω_r d))/ω_r · low + e^(−ω_r d) u(s′)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `m`, `u`, `x`: as in `countStep`
* `low`: the lack of power during the stay
* `b`: the robot's action

The result is a real. -/
noncomputable def withStay (m : MetricPar) (low : ℝ) (u : S → ℝ) (b : Ar) (x : S) : ℝ :=
  ∫ y, W.move b x y * (stayExp m.ωr (W.dur b x y) * low +
    expFactor m.ωr (W.dur b x y) * u (W.next x y)) ∂W.vol x

open Classical in
/-- **One step of long-term power**: the given number where the model ends, and the mean over what
the robot is expected to do elsewhere.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `m`, `x`, `u`: as in `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `low`: the lack of power at each state
* `VLbar`: the numbers of long-term power where the model ends

The result is a real. -/
noncomputable def lowStep [Fintype Ar] (m : MetricPar) (low VLbar : S → ℝ) (x : S) (u : S → ℝ) :
    ℝ :=
  if x ∈ W.terminal then VLbar x else ∑ b, W.robot x b * W.withStay m (low x) u b x

variable [Fintype H] [Fintype A] [Fintype Ar]

/-- **The count of powerlessness `V_L`.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends

The result is a function of the state. -/
noncomputable def wideVL (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) : S → ℝ :=
  rankFix W.rank (W.lowStep m (W.wideLow m Vbar) VLbar) fun _ => 0

/-- **Long-term power `L`** in bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends

The result is a real. -/
noncomputable def wideL (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) : ℝ :=
  levelL m.η (W.wideVL m Vbar VLbar x)

/-- **The value of an action of the robot**, the level of `E_b V_L(s′)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is a real. -/
noncomputable def wideQ (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) : ℝ :=
  levelL m.η (W.after (W.wideVL m Vbar VLbar) b x)

/-- **The value of an action of the robot, the present stay included.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is a real. -/
noncomputable def wideQMove (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    ℝ :=
  levelL m.η (W.withStay m (W.wideLow m Vbar x) (W.wideVL m Vbar VLbar) b x)

/-- **The soft rule of the robot**, from the values `wideQ`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is a real. -/
noncomputable def widePi (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) : ℝ :=
  softRule Finset.univ m.β (W.wideQ m Vbar VLbar x) b

/-- **The soft rule of the robot**, from the values `wideQMove`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is a real. -/
noncomputable def widePiMove (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    ℝ :=
  softRule Finset.univ m.β (W.wideQMove m Vbar VLbar x) b

variable {W}

section Topology

variable [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y]
  [CompactSpace Y] [OpensMeasurableSpace Y]

omit [Fintype H] [Fintype A] in
/-- The total chance to land anywhere, of one way to aim, is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `h`, `a`, `x`: as in `reach`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`,
  `[TopologicalSpace Y]`: as in `WideModel.Ok`
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `hW`: the conditions on the data
* `j`: the way to aim

The result is an integrability. -/
theorem integrable_aim (hW : W.Ok) (h : H) (a : Option A) (j : J) (x : S) :
    Integrable (W.aim h a j x) (W.vol x) := by
  have := hW.lands.steady.finite x
  have hc : Continuous (W.aim h a j x) :=
    (hW.aim_cont h a).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y => hM y (Set.mem_univ y))

omit [Fintype H] [Fintype A] in
/-- The chance to land anywhere if nobody aims at anything is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`,
  `[TopologicalSpace Y]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `hW`: the conditions on the data
* `b`: the robot's action
* `x`: the state

The result is an integrability. -/
theorem integrable_move (hW : W.Ok) (b : Ar) (x : S) : Integrable (W.move b x) (W.vol x) := by
  have := hW.lands.steady.finite x
  have hc : Continuous (W.move b x) := (hW.move_cont b).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y => hM y (Set.mem_univ y))

omit [Fintype H] [Fintype A] in
/-- **Sound data meet the conditions at each state.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[CompactSpace Y]`,
  `[OpensMeasurableSpace Y]`, `hW`: as in `integrable_move`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`,
  `[TopologicalSpace Y]`: as in `WideModel.Ok`

The result is the list of the conditions at each state. -/
theorem Ok.fits (hW : W.Ok) : W.Fits where
  vol_fin := hW.lands.steady.finite
  actW_pos := hW.actW_pos
  humans_pos := hW.humans_pos
  aim_nonneg := hW.aim_nonneg
  aim_int := integrable_aim hW
  aim_le := hW.aim_le
  aim_rank := hW.aim_rank
  move_nonneg := hW.move_nonneg
  move_int := integrable_move hW
  move_prob := hW.move_prob
  move_rank := hW.move_rank
  dur_nonneg := hW.dur_nonneg
  robot_nonneg := hW.robot_nonneg
  robot_sum := hW.robot_sum

end Topology

/-! ## The equations -/

variable {m : MetricPar}

omit [Fintype H] [Fintype A] in
/-- Nobody can land at a state whose rank is not lower.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `h`, `a`, `x`, `y`: as in `reach`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hx`: the model goes on there
* `hy`: a landing that does not lead to a lower rank

The result is an equality. -/
theorem reach_eq_zero (hW : W.Fits) (h : H) (a : Option A) {x : S} {y : Y}
    (hx : x ∉ W.terminal) (hy : W.rank x ≤ W.rank (W.next x y)) : W.reach h a x y = 0 := by
  rw [reach, funext fun j => hW.aim_rank h a j x hx y hy, Real.iSup_const_zero]

omit [Fintype H] in
/-- A landing at a state whose rank is not lower adds nothing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `h`, `x`: as in
  `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `y`, `hy`: a landing that does not lead to a lower rank
* `hx`: the model goes on there

The result is an equality. -/
theorem countDens_eq_zero (hW : W.Fits) (hζ : 0 < m.ζ) (h : H) {x : S} {y : Y}
    (hx : x ∉ W.terminal) (hy : W.rank x ≤ W.rank (W.next x y)) : W.countDens m h x y = 0 :=
  Finset.sum_eq_zero fun a _ => by
    rw [reach_eq_zero hW h a hx hy, Real.zero_rpow hζ.ne', mul_zero]

omit [Fintype H] in
/-- One step of the count reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`: as in
  `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive

The result is that the step reads lower ranks only. -/
theorem countStep_local (hW : W.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (h : H) :
    RankLocal W.rank (W.countStep m Vbar h) := fun x v v' hv => by
  unfold countStep
  split_ifs with hx
  · rfl
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show W.countDens m h x y * v (W.next x y) = W.countDens m h x y * v' (W.next x y)
    rcases lt_or_ge (W.rank (W.next x y)) (W.rank x) with hy | hy
    · rw [hv _ hy]
    · rw [countDens_eq_zero hW hζ h hx hy, zero_mul, zero_mul]

omit [Fintype H] in
/-- **The count meets its equation.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`, `x`:
  as in `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive

The result is an equality. -/
theorem wideV_eq (hW : W.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (h : H) (x : S) :
    W.wideV m Vbar h x = W.countStep m Vbar h x (W.wideV m Vbar h) :=
  rankFix_eq (countStep_local hW hζ Vbar h) _ x

omit [Fintype H] in
/-- **Only the count meets its equation.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`: as in
  `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `v`, `hv`: numbers that meet the equation

The result is an equality of functions. -/
theorem wideV_unique (hW : W.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (h : H) (v : S → ℝ)
    (hv : ∀ x, v x = W.countStep m Vbar h x v) : v = W.wideV m Vbar h :=
  rankFix_unique (countStep_local hW hζ Vbar h) _ v hv

omit [Fintype H] in
/-- Where the model ends the count is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`, `x`:
  as in `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `hx`: the model ends there

The result is an equality. -/
theorem wideV_end (hW : W.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (h : H) {x : S}
    (hx : x ∈ W.terminal) : W.wideV m Vbar h x = Vbar h x := by
  rw [wideV_eq hW hζ, countStep, ite_eq_left hx]

omit [Fintype H] in
/-- **The count of a model whose states fill a continuum**: 1 plus an integral over the next state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `h`, `x`:
  as in `countStep`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `hx`: the model goes on there

The result is an equality. -/
theorem wideV_move (hW : W.Fits) (hζ : 0 < m.ζ) (Vbar : H → S → ℝ) (h : H) {x : S}
    (hx : x ∉ W.terminal) :
    W.wideV m Vbar h x =
      1 + ∫ y, W.countDens m h x y * W.wideV m Vbar h (W.next x y) ∂W.vol x := by
  conv_lhs => rw [wideV_eq hW hζ, countStep, ite_eq_right hx]

omit [Fintype H] [Fintype A] in
/-- One step of long-term power reads the values at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `hW`: the conditions at each state
* `low`: the lack of power at each state
* `VLbar`: the numbers of long-term power where the model ends

The result is that the step reads lower ranks only. -/
theorem lowStep_local (hW : W.Fits) (low VLbar : S → ℝ) :
    RankLocal W.rank (W.lowStep m low VLbar) := fun x v v' hv => by
  unfold lowStep
  split_ifs with hx
  · rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show W.move b x y * (_ + _ * v (W.next x y)) = W.move b x y * (_ + _ * v' (W.next x y))
    rcases lt_or_ge (W.rank (W.next x y)) (W.rank x) with hy | hy
    · rw [hv _ hy]
    · rw [hW.move_rank b x hx y hy, zero_mul, zero_mul]

/-- **The count of powerlessness meets its equation.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `VLbar`: the numbers of long-term power where the model ends

The result is an equality. -/
theorem wideVL_eq (hW : W.Fits) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) :
    W.wideVL m Vbar VLbar x = W.lowStep m (W.wideLow m Vbar) VLbar x (W.wideVL m Vbar VLbar) :=
  rankFix_eq (lowStep_local hW _ VLbar) _ x

/-- **Only the count of powerlessness meets its equation.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `m`, `hW`, `VLbar`: as
  in `lowStep_local`
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends
* `v`, `hv`: numbers that meet the equation

The result is an equality of functions. -/
theorem wideVL_unique (hW : W.Fits) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (v : S → ℝ)
    (hv : ∀ x, v x = W.lowStep m (W.wideLow m Vbar) VLbar x v) : v = W.wideVL m Vbar VLbar :=
  rankFix_unique (lowStep_local hW _ VLbar) _ v hv

/-- Where the model ends `V_L` is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `VLbar`: the numbers of long-term power where the model ends
* `hx`: the model ends there

The result is an equality. -/
theorem wideVL_end (hW : W.Fits) (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S}
    (hx : x ∈ W.terminal) : W.wideVL m Vbar VLbar x = VLbar x := by
  rw [wideVL_eq hW, lowStep, ite_eq_left hx]

/-- **`V_L` of a model whose states fill a continuum**: the mean over what the robot is expected to
do, with integrals over the next state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype A]`, `m`, `Vbar`, `x`: as in
  `countStep`
* `[Fintype H]`: finitely many players
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `VLbar`: the numbers of long-term power where the model ends
* `hx`: the model goes on there

The result is an equality. -/
theorem wideVL_move (hW : W.Fits) (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S}
    (hx : x ∉ W.terminal) : W.wideVL m Vbar VLbar x = ∑ b, W.robot x b *
      W.withStay m (W.wideLow m Vbar x) (W.wideVL m Vbar VLbar) b x := by
  conv_lhs => rw [wideVL_eq hW, lowStep, ite_eq_right hx]

end WideModel

end SafeAgents

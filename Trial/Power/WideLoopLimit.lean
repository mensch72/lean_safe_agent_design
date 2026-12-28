import Trial.Power.WideLoop

/-!
# One step of the loop on ever finer grids

`Trial/Power/WideLoop.lean` writes the loop between the robot's soft rule and the metric as one step
(`WideOpen.loopStep`) that reads the numbers at states of a lower rank. Here is what this step does
if the grids become ever finer.

* `WideOpen.Ok`: the conditions on the data: signs, total chances, continuity and ranks, for each
  single action of the robot. `Ok.fits`: then the conditions at each state hold for every behaviour
  of the robot, also for one that jumps from state to state.
* `eventually_densOn`: what a small cell adds to a count is nearly what its points add, if the robot
  acts on the grid with nearly the same probabilities as on the continuum. This needs an estimate
  for all probabilities of the robot's actions at once, and these form a compact space (`probs`).
* `tendsto_ruleFor`, `tendsto_countAt`, `tendsto_lowFor`: the parts of the step carry uniform limits
  over.
* `tendsto_loopStep`: **so does the whole step**, for counts of powerlessness that stay away from 0.

`Trial/Power/WideOwnRule.lean` draws the conclusions.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

namespace WideGrid

/-- A continuous function on a compact space, of a tame argument, is tame.

* `S`, `[MeasurableSpace S]`, `[TopologicalSpace S]`: as in `Tame` (`S` implicit)
* `E`, `[TopologicalSpace E]`, `[CompactSpace E]`, `[MeasurableSpace E]`,
  `[OpensMeasurableSpace E]`: the space of the arguments; it is compact, and its open sets are
  measurable
* `N`: the exceptional set (implicit)
* `G`, `hG`: the function; it is continuous
* `e`, `he`: the argument; it is measurable
* `hc`: it is continuous outside of `N`

The result is a tame function. -/
theorem Tame.comp {S E : Type*} [MeasurableSpace S] [TopologicalSpace S] [TopologicalSpace E]
    [CompactSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {N : Set S} {G : E → ℝ}
    (hG : Continuous G) {e : S → E} (he : Measurable e) (hc : ∀ x ∉ N, ContinuousAt e x) :
    Tame N fun x => G (e x) := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := E)).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨⟨M, fun x => hM _ (mem_univ _)⟩, hG.measurable.comp he,
    fun x hx => hG.continuousAt.comp (hc x hx)⟩

/-- A uniform limit on finitely many copies of a space is one on each copy.

* `κ`, `[Finite κ]`: finitely many copies
* `S`: the space (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `F`, `f`: the functions and their limit (implicit)

The result is an equivalence. -/
theorem tendstoUniformly_copies {κ S ι : Type*} [Finite κ] {l : Filter ι} {F : ι → κ × S → ℝ}
    {f : κ × S → ℝ} : TendstoUniformly F f l ↔
      ∀ o, TendstoUniformly (fun n x => F n (o, x)) (fun x => f (o, x)) l := by
  simp only [Metric.tendstoUniformly_iff]
  constructor
  · exact fun h o ε hε => (h ε hε).mono fun n hn x => hn (o, x)
  · intro h ε hε
    filter_upwards [eventually_all.2 fun o => h o ε hε] with n hn y
    exact hn y.1 y.2

end WideGrid

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]

variable (O) in
/-- **The data are sound**: signs, total chances, continuity and ranks, for each action of the
robot.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets that have a measure
* `[TopologicalSpace Y]`: nearness of landings

The result is a proposition, the conjunction of the fields. -/
structure Ok [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y] :
    Prop where
  /-- volumes and next states change continuously with the state, and almost no landing leads to
  the border -/
  lands : Lands O.vol O.next O.border
  /-- the frontier of the states where the model ends belongs to the border -/
  end_border : frontier O.terminal ⊆ O.border
  /-- the set of states where the model ends is measurable -/
  end_meas : MeasurableSet O.terminal
  /-- the weights of actions are positive -/
  actW_pos : ∀ h a, 0 < O.actW h a
  /-- every player stands for a positive number of persons -/
  humans_pos : ∀ h, 0 < O.humans h
  /-- chances are not negative -/
  aim_nonneg : ∀ h a j b x y, 0 ≤ O.aimIf h a j b x y
  /-- they are continuous in the way to aim, the state and the landing -/
  aim_cont : ∀ h a b, Continuous fun p : J × S × Y => O.aimIf h a p.1 b p.2.1 p.2.2
  /-- their total is at most 1 -/
  aim_le : ∀ h a j b, ∀ x ∉ O.terminal, ∫ y, O.aimIf h a j b x y ∂O.vol x ≤ 1
  /-- one can only land where the play goes on at a lower rank -/
  aim_rank : ∀ h a j b, ∀ x ∉ O.terminal, ∀ y, O.rank x ≤ O.rank (O.next x y) →
    O.aimIf h a j b x y = 0
  /-- chances are not negative -/
  move_nonneg : ∀ b x y, 0 ≤ O.move b x y
  /-- they are continuous in the state and the landing -/
  move_cont : ∀ b, Continuous fun p : S × Y => O.move b p.1 p.2
  /-- their total is 1 -/
  move_prob : ∀ b, ∀ x ∉ O.terminal, ∫ y, O.move b x y ∂O.vol x = 1
  /-- a move leads to a state of a lower rank -/
  move_rank : ∀ b, ∀ x ∉ O.terminal, ∀ y, O.rank x ≤ O.rank (O.next x y) → O.move b x y = 0
  /-- no move has a negative duration -/
  dur_nonneg : ∀ b x y, 0 ≤ O.dur b x y
  /-- durations are continuous in the state and the landing -/
  dur_cont : ∀ b, Continuous fun p : S × Y => O.dur b p.1 p.2
  /-- there is a greatest rank -/
  rank_lt : ∃ K, ∀ x, O.rank x < K

section Conditions

variable [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y]
  [CompactSpace Y] [OpensMeasurableSpace Y]

/-- A robot that acts with the same probabilities at all states makes a sound model.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace Y]`: as in `Ok`
* `[Fintype Ar]`: finitely many actions of the robot
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `hO`: the conditions on the data
* `q`, `h0`, `h1`: probabilities of the robot's actions

The result is the list of conditions. -/
theorem Ok.under_const (hO : O.Ok) {q : Ar → ℝ} (h0 : ∀ b, 0 ≤ q b) (h1 : ∑ b, q b = 1) :
    (O.under fun _ => q).Ok where
  lands := hO.lands
  end_border := hO.end_border
  end_meas := hO.end_meas
  actW_pos := hO.actW_pos
  humans_pos := hO.humans_pos
  aim_nonneg h a j x y := Finset.sum_nonneg fun b _ => mul_nonneg (h0 b) (hO.aim_nonneg h a j b x y)
  aim_cont h a := continuous_finsetSum _ fun b _ => continuous_const.mul (hO.aim_cont h a b)
  aim_le h a j x hx := by
    have := hO.lands.steady.finite x
    have hi : ∀ b, Integrable (O.aimIf h a j b x) (O.vol x) := fun b => by
      have hc : Continuous (O.aimIf h a j b x) :=
        (hO.aim_cont h a b).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      obtain ⟨M, hM⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hc.continuousOn
      exact Integrable.of_bound hc.measurable.aestronglyMeasurable M
        (Eventually.of_forall fun y => hM y (mem_univ y))
    show ∫ y, ∑ b, q b * O.aimIf h a j b x y ∂O.vol x ≤ 1
    rw [integral_finsetSum _ fun b _ => (hi b).const_mul (q b), ← h1]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (h0 b) (hO.aim_le h a j b x hx)
  aim_rank h a j x hx y hy := Finset.sum_eq_zero fun b _ => by
    rw [hO.aim_rank h a j b x hx y hy, mul_zero]
  move_nonneg := hO.move_nonneg
  move_cont := hO.move_cont
  move_prob := hO.move_prob
  move_rank := hO.move_rank
  dur_nonneg := hO.dur_nonneg
  dur_cont := hO.dur_cont
  robot_nonneg _ := h0
  robot_sum _ := h1
  robot_meas _ := measurable_const
  robot_cont _ _ _ := continuousAt_const
  rank_lt := hO.rank_lt

/-- So does a robot that always takes the same action.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace Y]`: as in `Ok`
* `[Fintype Ar]`: finitely many actions of the robot
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `[DecidableEq Ar]`: equality of actions is decidable
* `hO`: the conditions on the data
* `b`: the robot's action

The result is the list of conditions. -/
theorem Ok.under_one [DecidableEq Ar] (hO : O.Ok) (b : Ar) :
    (O.under fun _ b' => if b' = b then (1 : ℝ) else 0).Ok :=
  hO.under_const (fun b' => by split_ifs; exacts [zero_le_one, le_rfl]) (by
    rw [Finset.sum_ite_eq' Finset.univ b fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ b)])

/-- **Whatever the robot does, the conditions at each state hold**, also for a behaviour that jumps
from state to state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace Y]`: as in `Ok`
* `[Fintype Ar]`: finitely many actions of the robot
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `hO`: the conditions on the data

The result holds for every behaviour of the robot. -/
theorem Ok.fits (hO : O.Ok) : O.Fits := fun _ hφ =>
  have h := fun x => (hO.under_const (hφ.nonneg x) (hφ.sum_one x)).fits
  { vol_fin := hO.lands.steady.finite
    actW_pos := hO.actW_pos
    humans_pos := hO.humans_pos
    aim_nonneg := fun i a j x => (h x).aim_nonneg i a j x
    aim_int := fun i a j x => (h x).aim_int i a j x
    aim_le := fun i a j x => (h x).aim_le i a j x
    aim_rank := fun i a j x => (h x).aim_rank i a j x
    move_nonneg := hO.move_nonneg
    move_int := fun b x => (h x).move_int b x
    move_prob := hO.move_prob
    move_rank := hO.move_rank
    dur_nonneg := hO.dur_nonneg
    robot_nonneg := hφ.nonneg
    robot_sum := hφ.sum_one }

end Conditions

variable [Fintype A] {m : MetricPar} [TopologicalSpace J] [CompactSpace J] [TopologicalSpace S]
  [CompactSpace S] [MeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y]

/-! ## What a landing adds, for all probabilities of the robot's actions at once -/

/-- The probabilities on finitely many actions of the robot.

* `Ar`: the robot's actions
* `[Fintype Ar]`: finitely many actions of the robot

The result is a set. -/
def probs (Ar : Type) [Fintype Ar] : Set (Ar → ℝ) := {q | (∀ b, 0 ≤ q b) ∧ ∑ b, q b = 1}

/-- They form a compact space.

* `Ar`: the robot's actions (implicit)
* `[Fintype Ar]`: finitely many actions of the robot

The result is a compact space. -/
instance compactSpace_probs : CompactSpace (probs Ar) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Ar => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ fun q hq b _ =>
      ⟨hq.1 b, hq.2 ▸ Finset.single_le_sum (fun b _ => hq.1 b) (Finset.mem_univ b)⟩)
  exact IsClosed.inter (isClosed_le (α := Ar → ℝ) (f := fun _ => 0) continuous_const continuous_id)
    (isClosed_eq (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)

omit [Fintype A] [CompactSpace J] [CompactSpace S] [CompactSpace Y] in
/-- The chance of a person is continuous in the probabilities of the robot's actions too.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`: as in `Ok`
* `[Fintype Ar]`: finitely many actions of the robot
* `[PseudoMetricSpace Y]`: the distances between landings
* `hO`: the conditions on the data
* `h`: the player
* `a`: the own action, or none

The result is a continuity. -/
theorem continuous_mix (hO : O.Ok) (h : H) (a : Option A) :
    Continuous fun q : J × (probs Ar × S) × Y =>
      ∑ b, q.2.1.1.1 b * O.aimIf h a q.1 b q.2.1.2 q.2.2 :=
  continuous_finsetSum _ fun b _ => ((continuous_apply b).comp (continuous_subtype_val.comp
    (continuous_fst.comp (continuous_fst.comp continuous_snd)))).mul ((hO.aim_cont h a b).comp
      (continuous_fst.prodMk ((continuous_snd.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))))

omit [CompactSpace S] [CompactSpace Y] in
/-- What a landing adds per volume is continuous in the probabilities of the robot's actions, in the
state and in the landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets that have a measure
* `[PseudoMetricSpace Y]`: the distances between landings
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `h`: the player

The result is a continuity. -/
theorem continuous_densAt (hO : O.Ok) (hζ : 0 < m.ζ) (h : H) :
    Continuous fun q : (probs Ar × S) × Y => O.densAt m q.1.1 h q.1.2 q.2 :=
  continuous_dens (P := probs Ar × S)
    (f := fun a j q y => ∑ b, q.1.1 b * O.aimIf h a j b q.2 y) (continuous_mix hO h)
    (fun a => (a.elim 1 (O.actW h) / m.p₀) ^ (1 - m.ζ)) hζ.le

/-- It is bounded.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[MeasurableSpace S]`, `hO`, `hζ`, `h`: as in `continuous_densAt`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space

The result is a bound. -/
theorem exists_densAt_le (hO : O.Ok) (hζ : 0 < m.ζ) (h : H) :
    ∃ B, ∀ (q : probs Ar) x z, |O.densAt m q h x z| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_densAt (m := m) hO hζ h).continuousOn
  exact ⟨B, fun q x z => hB ((q, x), z) (mem_univ _)⟩

variable [BorelSpace Y] [MeasurableSingletonClass Y] [Nonempty J] {ι : Type} {l : Filter ι}
  {r : ι → SimpleFunc Y Y}

/-- **What a small cell adds per volume is nearly what its points add**, for all probabilities of
the robot's actions at once.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `[MeasurableSpace S]`: the sets that have a measure
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hr`: the grids become ever finer
* `h`: the player
* `ε`, `hε`: the error that is allowed

The result holds for all states and almost all landings, for all indices that are far enough. -/
theorem eventually_densOn (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) (h : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ q : probs Ar × S, ∀ᵐ z ∂O.vol q.2,
      |O.densOn m (r n) q.1 h q.2 z - O.densAt m q.1 h q.2 z| ≤ ε := by
  have := fun q : probs Ar × S => hO.lands.steady.finite q.2
  have hw : ∀ a : Option A, 0 ≤ (a.elim 1 (O.actW h) / m.p₀) ^ (1 - m.ζ) := fun a =>
    Real.rpow_nonneg (div_nonneg (by
      cases a with
      | none => exact zero_le_one
      | some a => exact (hO.actW_pos h a).le) hp.le) _
  exact eventually_dens (vol := fun q : probs Ar × S => O.vol q.2) (P := probs Ar × S)
    (f := fun (a : Option A) j q y => ∑ b, q.1.1 b * O.aimIf h a j b q.2 y) (continuous_mix hO h)
    (fun a j q y => Finset.sum_nonneg fun b _ => mul_nonneg (q.1.2.1 b)
      (hO.aim_nonneg h a j b q.2 y)) hw hζ hr hε

omit [TopologicalSpace J] [CompactSpace J] [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty J]
  [MeasurableSingletonClass Y] in
/-- What a landing in a cell adds per volume is measurable in the landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `O`, `m`,
  `h`: as in `continuous_densAt`
* `r`: the grid
* `q`: the probabilities of the robot's actions
* `x`: the state

The result is a measurability. -/
theorem measurable_densOn (O : WideOpen H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (q : Ar → ℝ) (h : H) (x : S) : Measurable fun z => O.densOn m r q h x z :=
  (r.map fun y => ∑ a : Option A, (a.elim 1 (O.actW h) / m.p₀) ^ (1 - m.ζ) *
    ((O.under fun _ => q).cellChance r h a x y / (O.vol x).real (r ⁻¹' {y})) ^ m.ζ).measurable

omit [CompactSpace J] [CompactSpace S] [MeasurableSingletonClass Y] [Nonempty J] in
/-- What a landing adds per volume is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[BorelSpace Y]`, `hO`,
  `hp`, `h`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `q`: the probabilities of the robot's actions
* `x`: the state
* `z`: the landing

The result is an inequality. -/
theorem densAt_nonneg (hO : O.Ok) (hp : 0 < m.p₀) (h : H) (q : probs Ar) (x : S)
    (z : Y) : 0 ≤ O.densAt m q h x z :=
  WideModel.countDens_nonneg (hO.fits _ ⟨fun _ => q.2.1, fun _ => q.2.2⟩) hp h x z

omit [CompactSpace J] [CompactSpace S] [MeasurableSingletonClass Y] [Nonempty J] in
/-- One step of a count gives at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[BorelSpace Y]`, `hO`,
  `hp`, `h`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `Vbar`: the counts where the model ends (implicit)
* `h1`: the counts where the model ends are at least 1
* `u`, `h0`: the counts at the next states; those of the players are not negative
* `q`: the probabilities of the robot's actions
* `x`: the state

The result is an inequality. -/
theorem one_le_countAt (hO : O.Ok) (hp : 0 < m.p₀) {Vbar : H → S → ℝ} (h1 : ∀ h x, 1 ≤ Vbar h x)
    {u : Option H × S → ℝ} (h0 : ∀ h x, 0 ≤ u (some h, x)) (q : probs Ar) (h : H) (x : S) :
    1 ≤ O.countAt (O.densAt m) id Vbar q h x u := by
  unfold countAt
  split_ifs with hx
  · exact h1 h x
  · exact le_add_of_nonneg_right (integral_nonneg fun z =>
      mul_nonneg (densAt_nonneg hO hp h q x z) (h0 h _))

attribute [local irreducible] densAt densOn

omit [CompactSpace S] [CompactSpace Y] [Nonempty J] [MeasurableSingletonClass Y] in
/-- What a landing adds per volume is measurable in the landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[PseudoMetricSpace Y]`, `[BorelSpace Y]`, `hO`,
  `hζ`, `h`: as in `eventually_densOn`
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `q`: the probabilities of the robot's actions
* `x`: the state

The result is a measurability. -/
theorem measurable_densAt (hO : O.Ok) (hζ : 0 < m.ζ) (h : H) (q : probs Ar) (x : S) :
    Measurable fun z => O.densAt m q h x z :=
  ((continuous_densAt (m := m) hO hζ h).comp (f := fun y => ((q, x), y))
    (continuous_const.prodMk continuous_id)).measurable

omit [Fintype A] [TopologicalSpace J] [CompactSpace J] [Nonempty J] [BorelSpace Y]
  [MeasurableSingletonClass Y] [MeasurableSpace S] in
/-- **Fine grids keep the rank** if the rank after a landing is continuous, so that it is constant
near each landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `hc`: the rank of the next state is continuous, so it does not jump within small cells
* `hr`: the grids become ever finer

The result holds for all indices that are far enough. -/
theorem eventually_keeps (hc : Continuous fun p : S × Y => O.rank (O.next p.1 p.2))
    (hr : TendstoUniformly (fun n z => r n z) id l) : ∀ᶠ n in l, O.Keeps (r n) :=
  WideModel.eventually_keeps (W := O.under fun _ _ => 0) hc hr

/-! ## One step of the loop -/

variable [FirstCountableTopology S] [OpensMeasurableSpace S] [l.IsCountablyGenerated]
  {Vbar : H → S → ℝ} {VLbar : S → ℝ} {u : Option H × S → ℝ}
  {un : ι → Option H × S → ℝ}

omit [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass Y] in
/-- **A function of the mean powerlessness after each action** on ever finer grids tends to that on
the continuum, if the counts of powerlessness stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `u`, `un`: the counts on the continuum and on the grids (implicit)
* `hO`: the conditions on the data
* `hr`: the grids become ever finer
* `hu`, `hun`: the counts of powerlessness are tame, and those on the grids tend to them uniformly
* `c`, `hc`, `hcu`: a positive lower bound of the counts of powerlessness
* `g`, `hg`: the function; it is continuous where all means are at least some positive number

The result is a tame function and a uniform limit. -/
theorem tendsto_ofMeans [Nonempty Ar] (hO : O.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hu : Tame O.border fun x => u (none, x)) {c : ℝ} (hc : 0 < c)
    (hcu : ∀ x, c ≤ u (none, x))
    (hun : TendstoUniformly (fun n x => un n (none, x)) (fun x => u (none, x)) l)
    {g : (Ar → ℝ) → ℝ} (hg : ∀ c > 0, ContinuousOn g {v | ∀ b, c ≤ v b}) :
    Tame O.border (fun x => g fun b => O.meanAt id u x b) ∧
      TendstoUniformly (fun n x => g fun b => O.meanAt (r n) (un n) x b)
        (fun x => g fun b => O.meanAt id u x b) l := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Ar›
  have hW := hO.under_one b₀
  have h1 := fun b' => WideModel.tendsto_mean_move hW hr b' (continuous_const (y := (1 : ℝ)))
    (u := fun x => u (none, x)) hu hun
  simp only [mul_one] at h1
  obtain ⟨M, hM⟩ := hu.bdd
  have hc' : 0 < min (c / 2) 1 := lt_min (half_pos hc) one_pos
  refine tendsto_comp_ge (κ := Ar) (hg _ hc')
    (f := fun b' x => if x ∈ O.terminal then 1 else
      ∫ z, O.move b' x z * u (none, O.next x (id z)) ∂O.vol x)
    (fn := fun n b' x => if x ∈ O.terminal then 1 else
      ∫ z, O.move b' x z * un n (none, O.next x (r n z)) ∂O.vol x)
    (fun b' => Tame.ite hO.end_meas hO.end_border (Tame.of_continuous continuous_const _)
      (Tame.of_continuous (h1 b').1 _))
    (fun b' => tendstoUniformly_ite (fun _ => 1) (h1 b').2) (fun b' x => ?_) ?_
  · split_ifs with hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans ((half_le_self hc.le).trans
        (WideModel.le_mean_move hW b' hx (hu.meas.comp (hO.lands.next_meas x)) (fun z => hM _)
          fun z _ => hcu _))
  · filter_upwards [Metric.tendstoUniformly_iff.1 hun (c / 2) (half_pos hc)] with n hn b' x
    split_ifs with hx
    · exact min_le_right _ _
    · obtain ⟨C, hC⟩ := ((r n).map fun y => un n (none, O.next x y)).exists_forall_norm_le
      refine (min_le_left _ _).trans (WideModel.le_mean_move hW b' hx
        ((r n).map fun y => un n (none, O.next x y)).measurable hC fun z _ => ?_)
      have h2 := hn (O.next x (r n z))
      rw [Real.dist_eq] at h2
      have h3 := (abs_lt.1 h2).2
      have h4 := hcu (O.next x (r n z))
      show c / 2 ≤ un n (none, O.next x (r n z))
      linarith

omit [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass Y] in
/-- **The soft rule for given counts** on ever finer grids tends to that on the continuum, if the
counts of powerlessness stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `u`, `un`: the counts on the continuum and on the grids (implicit)
* `hO`: the conditions on the data
* `hr`: the grids become ever finer
* `hu`, `hun`: the counts of powerlessness are tame, and those on the grids tend to them uniformly
* `c`, `hc`, `hcu`: a positive lower bound of the counts of powerlessness
* `b`: the robot's action

The result is a uniform limit. -/
theorem tendsto_ruleFor [Nonempty Ar] (hO : O.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hu : Tame O.border fun x => u (none, x)) {c : ℝ} (hc : 0 < c)
    (hcu : ∀ x, c ≤ u (none, x))
    (hun : TendstoUniformly (fun n x => un n (none, x)) (fun x => u (none, x)) l) (b : Ar) :
    Tame O.border (fun x => O.ruleFor m id u x b) ∧
      TendstoUniformly (fun n x => O.ruleFor m (r n) (un n) x b) (fun x => O.ruleFor m id u x b)
        l :=
  tendsto_ofMeans hO hr hu hc hcu hun fun _ hc' => WideModel.continuousOn_softRule m.η m.β hc' b

omit [CompactSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [CompactSpace J]
  [Nonempty J] [MeasurableSingletonClass Y] [Fintype A] [TopologicalSpace J]
  [FirstCountableTopology S] [OpensMeasurableSpace S] in
/-- A state together with what a tame behaviour does there depends measurably on the state, and
continuously outside of the border.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[TopologicalSpace S]`,
  `[MeasurableSpace S]`: as in `continuous_densAt`
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hφt`: it is tame outside of the border

The result is a measurability and a continuity. -/
theorem tame_point {φ : S → Ar → ℝ} (hφ : IsBehaviour φ)
    (hφt : ∀ b, Tame O.border fun x => φ x b) :
    Measurable (fun x => ((⟨φ x, hφ.nonneg x, hφ.sum_one x⟩, x) : probs Ar × S)) ∧
      ∀ x ∉ O.border,
        ContinuousAt (fun x => ((⟨φ x, hφ.nonneg x, hφ.sum_one x⟩, x) : probs Ar × S)) x :=
  ⟨((Measurable.of_eval fun b => (hφt b).meas).subtype_mk).prodMk measurable_id, fun x hx =>
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      (continuousAt_pi.2 fun b => (hφt b).cont x hx)).prodMk continuousAt_id⟩

omit [Nonempty J] [MeasurableSingletonClass Y] in
/-- One step of a count for a tame behaviour gives a tame count.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[BorelSpace Y]`, `hO`, `hζ`, `h`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `Vbar`: the counts where the model ends (implicit)
* `u`, `hu`: the counts at the next states; those of this player are tame
* `hV`: the count of this player where the model ends is continuous
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hφt`: it is tame outside of the border

The result is a tame function. -/
theorem tame_countAt (hO : O.Ok) (hζ : 0 < m.ζ) {h : H} (hV : Continuous (Vbar h))
    {φ : S → Ar → ℝ} (hφ : IsBehaviour φ) (hφt : ∀ b, Tame O.border fun x => φ x b)
    (hu : Tame O.border fun x => u (some h, x)) :
    Tame O.border (fun x => O.countAt (O.densAt m) id Vbar (φ x) h x u) := by
  classical
  have hG : Continuous fun q : probs Ar × S =>
      1 + ∫ z, O.densAt m q.1 h q.2 z * u (some h, O.next q.2 z) ∂O.vol q.2 :=
    continuous_const.add ((hO.lands.comp continuous_snd).continuous_integral
      (continuous_densAt (m := m) hO hζ h) hu)
  obtain ⟨he, hec⟩ := tame_point hφ hφt
  exact Tame.ite hO.end_meas hO.end_border (Tame.of_continuous hV _) (Tame.comp hG he hec)

omit [OpensMeasurableSpace S] in
/-- **One step of a count** on ever finer grids tends to that on the continuum, for behaviours that
tend to one.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[MeasurableSpace S]`, `ι`, `l`, `r`, `hO`, `hζ`, `hp`, `hr`, `h`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `u`, `un`: the counts at the next states, on the continuum and on the grids (implicit)
* `Vbar`: the counts where the model ends
* `φ`, `φn`: the robot's behaviour on the continuum and on the grids (implicit)
* `hφ`, `hφn`: they are probabilities of its actions
* `hlim`: the behaviours on the grids tend uniformly to that on the continuum
* `hu`, `hun`: those of this player are tame, and those on the grids tend to them uniformly

The result is a uniform limit. -/
theorem tendsto_countAt (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) (Vbar : H → S → ℝ) {h : H}
    {φ : S → Ar → ℝ} (hφ : IsBehaviour φ) {φn : ι → S → Ar → ℝ} (hφn : ∀ n, IsBehaviour (φn n))
    (hlim : TendstoUniformly φn φ l) (hu : Tame O.border fun x => u (some h, x))
    (hun : TendstoUniformly (fun n x => un n (some h, x)) (fun x => u (some h, x)) l) :
    TendstoUniformly (fun n x => O.countAt (O.densOn m (r n)) (r n) Vbar (φn n x) h x (un n))
      (fun x => O.countAt (O.densAt m) id Vbar (φ x) h x u) l := by
  classical
  have hcont := continuous_densAt (m := m) hO hζ h
  have hL := hO.lands.comp (π := fun q : probs Ar × S => q.2) continuous_snd
  -- for all probabilities of the robot's actions at once
  have h1 := hL.tendsto_integral (fun z => hr.tendsto_at z)
    (k := fun n q z => O.densOn m (r n) q.1 h q.2 z) (K := fun q z => O.densAt m q.1 h q.2 z)
    (fun n q => (measurable_densOn O m (r n) q.1 h q.2).aestronglyMeasurable) hcont
    (fun ε hε => eventually_densOn hO hζ hp hr h hε) hu hun
  have hG := hL.continuous_integral (K := fun q z => O.densAt m q.1 h q.2 z) hcont hu
  refine tendstoUniformly_ite (Vbar h) ?_
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  obtain ⟨δ, hδ, h2⟩ := uniform_landing (Q := S) (S := probs Ar)
    (f := fun x q => ∫ z, O.densAt m q h x z * u (some h, O.next x z) ∂O.vol x)
    (hG.comp (continuous_snd.prodMk continuous_fst)) (half_pos hε)
  filter_upwards [h1 (ε / 2) (half_pos hε), Metric.tendstoUniformly_iff.1 hlim δ hδ]
    with n hn hn' x
  rw [dist_add_left]
  have h3 := hn (⟨φn n x, (hφn n).nonneg x, (hφn n).sum_one x⟩, x)
  have h4 := h2 x ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ ⟨φn n x, (hφn n).nonneg x, (hφn n).sum_one x⟩
    (hn' x)
  rw [← Real.dist_eq] at h4
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h4 h3).trans_eq (add_halves ε))

variable [Fintype H]

omit [MeasurableSpace Y] [Fintype Ar] [Fintype A] [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y] [MeasurableSingletonClass Y] [Nonempty J] [FirstCountableTopology S]
  [OpensMeasurableSpace S] [l.IsCountablyGenerated] in
/-- The lack of power is continuous in the counts where these stay away from 0.

* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `m`, `c`, `hc`: as in `tendsto_ruleFor`
* `w`, `hw`: the weights of the players; they are positive

The result is a continuity. -/
theorem continuousOn_low [Nonempty H] (m : MetricPar) {w : H → ℝ} (hw : ∀ h, 0 < w h) {c : ℝ}
    (hc : 0 < c) : ContinuousOn (fun v : H → ℝ => (2 : ℝ) ^ (-(m.η * levelP m.ξ w fun h =>
      levelI m.ζ (v h)))) {v | ∀ h, c ≤ v h} :=
  (Real.continuous_const_rpow two_ne_zero).comp_continuousOn ((continuousOn_const.mul
    (WideModel.continuousOn_levelP m.ζ m.ξ hc hw)).neg)

omit [Fintype Ar] [Fintype A] [TopologicalSpace J] [CompactSpace J] [CompactSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [MeasurableSingletonClass Y] [Nonempty J] [BorelSpace Y]
  [FirstCountableTopology S] [OpensMeasurableSpace S] [l.IsCountablyGenerated] in
/-- **The lack of power for counts that are at least 1** is tame, stays away from 0, and tends to
its value for the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets that have a measure
* `ι`, `l`: the index and how it runs (implicit)
* `hw`: each player stands for a positive number of persons
* `N`: the exceptional set (implicit)
* `v`, `hv`: the counts in the limit; they are tame
* `h1`: they are at least 1
* `vn`, `hvn`: the counts at each index; they tend to `v` uniformly

The result has three parts: the lack of power is tame, has a positive lower bound, and is a uniform
limit. -/
theorem tendsto_lowFor [Nonempty H] (hw : ∀ h, 0 < O.humans h) {N : Set S} {v : H → S → ℝ}
    (hv : ∀ h, Tame N (v h)) (h1 : ∀ h x, 1 ≤ v h x) {vn : ι → H → S → ℝ}
    (hvn : ∀ h, TendstoUniformly (fun n => vn n h) (v h) l) :
    (Tame N fun x => O.lowFor m fun h => v h x) ∧
      TendstoUniformly (fun n x => O.lowFor m fun h => vn n h x)
        (fun x => O.lowFor m fun h => v h x) l ∧
      ∃ c, 0 < c ∧ ∀ x, c ≤ O.lowFor m fun h => v h x := by
  have h3 : ∀ᶠ n in l, ∀ h x, (1 / 2 : ℝ) ≤ vn n h x := by
    filter_upwards [eventually_all.2 fun h =>
      Metric.tendstoUniformly_iff.1 (hvn h) (1 / 2) one_half_pos] with n hn h x
    have h4 := hn h x
    rw [Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).2, h1 h x]
  obtain ⟨h4, h5⟩ := tendsto_comp_ge (continuousOn_low m hw one_half_pos) hv hvn
    (fun h x => (half_le_self zero_le_one).trans (h1 h x)) h3
  refine ⟨h4, h5, ?_⟩
  obtain ⟨M, hM⟩ := (tendsto_comp_ge (l := l) (WideModel.continuousOn_levelP m.ζ m.ξ one_half_pos
    hw) hv hvn (fun h x => (half_le_self zero_le_one).trans (h1 h x)) h3).1.bdd
  refine ⟨(2 : ℝ) ^ (-(|m.η| * M)), Real.rpow_pos_of_pos two_pos _, fun x =>
    (Real.rpow_le_rpow_left_iff one_lt_two).2 (neg_le_neg ((le_abs_self _).trans ?_))⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

variable (O) in
/-- **The numbers with which the loop works**: each count is tame, the counts of the players are at
least 1, and the counts of powerlessness stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[TopologicalSpace S]`,
  `[MeasurableSpace S]`, `u`: as in `tendsto_ruleFor`

The result is a proposition, the conjunction of the fields. -/
structure Good (u : Option H × S → ℝ) : Prop where
  /-- each count is bounded, measurable, and continuous outside of the border -/
  tame : ∀ o, Tame O.border fun x => u (o, x)
  /-- the counts of the players are at least 1 -/
  one_le : ∀ h x, 1 ≤ u (some h, x)
  /-- the counts of powerlessness are at least some positive number -/
  away : ∃ c, 0 < c ∧ ∀ x, c ≤ u (none, x)

/-- **One step of the metric** gives such numbers again, and on ever finer grids it tends to that on
the continuum, if the behaviours of the robot on the grids tend to one on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `hO`, `hζ`, `hp`, `hr`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφt`: the robot's behaviour on the continuum; it is tame (`φ` implicit)
* `φn`, `hφn`, `hlim`: its behaviours on the grids; they tend to `φ` uniformly (`φn` implicit)
* `u`, `hu`: the counts on the continuum; they are such numbers
* `un`, `hun`: the counts on the grids; they tend to `u` uniformly
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result says that the numbers on the continuum are of this kind, and gives a uniform limit. -/
theorem tendsto_metricStep [Nonempty H] [Nonempty Ar] (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) {φ : S → Ar → ℝ} (hφ : IsBehaviour φ)
    (hφt : ∀ b, Tame O.border fun x => φ x b) {φn : ι → S → Ar → ℝ}
    (hφn : ∀ n, IsBehaviour (φn n))
    (hlim : ∀ b, TendstoUniformly (fun n x => φn n x b) (fun x => φ x b) l) (hu : O.Good u)
    (hun : TendstoUniformly un u l) :
    O.Good (fun y => O.metricStep m (O.densAt m) id Vbar VLbar φ y u) ∧
      TendstoUniformly
        (fun n y => O.metricStep m (O.densOn m (r n)) (r n) Vbar VLbar (φn n) y (un n))
        (fun y => O.metricStep m (O.densAt m) id Vbar VLbar φ y u) l := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Ar›
  have hW := hO.under_one b₀
  have : Nonempty Ar := ⟨b₀⟩
  obtain ⟨c, hc, hcu⟩ := hu.away
  have hun' := tendstoUniformly_copies.1 hun
  have ht := fun h => tame_countAt hO hζ (hV h) hφ hφt (hu.tame (some h))
  have hl := fun h => tendsto_countAt hO hζ hp hr Vbar hφ hφn (tendstoUniformly_pi_real hlim)
    (hu.tame (some h)) (hun' (some h))
  have h2 := fun h x => one_le_countAt (m := m) hO hp h1
    (fun h x => zero_le_one.trans (hu.one_le h x)) ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ h x
  obtain ⟨h3, h4, c₁, hc₁, h5⟩ := tendsto_lowFor (m := m) hO.humans_pos ht h2 hl
  obtain ⟨c₂, hc₂, h6⟩ := exists_pos_le hVL h0
  have h7 := WideModel.tendsto_lowStep (m := m) hW hr (φ := fun b x => φ x b) hφt
    (φn := fun n b x => φn n x b) hlim h3 h4 hVL (hu.tame none) (hun' none)
  refine ⟨⟨fun o => ?_, h2, min (c₁ / m.ωr) (min c₂ c),
    lt_min (div_pos hc₁ hωr) (lt_min hc₂ hc), fun x => ?_⟩,
    tendstoUniformly_copies.2 fun o => ?_⟩
  · cases o with
    | some h => exact ht h
    | none => exact h7.1
  · show _ ≤ O.lowAt m id VLbar (φ x) x _ u
    unfold lowAt
    split_ifs with hx
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (h6 x))
    · obtain ⟨M, hM⟩ := (hu.tame none).bdd
      have h8 : m.ωr * min (c₁ / m.ωr) (min c₂ c) ≤ O.lowFor m fun h =>
          O.countAt (O.densAt m) id Vbar (φ x) h x u :=
        ((mul_le_mul_of_nonneg_left (min_le_left _ _) hωr.le).trans
          (mul_div_cancel₀ _ hωr.ne').le).trans (h5 x)
      calc min (c₁ / m.ωr) (min c₂ c)
          = ∑ b, φ x b * min (c₁ / m.ωr) (min c₂ c) := by
            rw [← Finset.sum_mul, hφ.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (WideModel.le_mean_stay hW hωr b hx h8 (p := id) measurable_id
            ((hu.tame none).meas.comp (hO.lands.next_meas x)) (fun z => hM _)
            fun z _ => (min_le_right _ _).trans ((min_le_right _ _).trans (hcu _)))
          (hφ.nonneg x b)
  · cases o with
    | some h => exact hl h
    | none => exact h7.2

/-- **One step of the loop** gives such numbers again, and on ever finer grids it tends to that on
the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `hO`, `hζ`, `hp`, `hr`: as in `eventually_densOn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`: the counts on the continuum; they are such numbers
* `un`, `hun`: the counts on the grids; they tend to `u` uniformly
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result says that the numbers on the continuum are of this kind, and gives a uniform limit. -/
theorem tendsto_loopStep [Nonempty H] [Nonempty Ar] (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : O.Good u) (hun : TendstoUniformly un u l) :
    O.Good (fun y => O.loopStep m (O.densAt m) id Vbar VLbar y u) ∧
      TendstoUniformly
        (fun n y => O.loopStep m (O.densOn m (r n)) (r n) Vbar VLbar y (un n))
        (fun y => O.loopStep m (O.densAt m) id Vbar VLbar y u) l := by
  obtain ⟨c, hc, hcu⟩ := hu.away
  have hrule := fun b => tendsto_ruleFor (m := m) hO hr (hu.tame none) hc hcu
    (tendstoUniformly_copies.1 hun none) b
  exact tendsto_metricStep hO hζ hp hωr hr hV h1 hVL h0 (isBehaviour_ruleFor (O := O) m id u)
    (fun b => (hrule b).1) (fun n => isBehaviour_ruleFor (O := O) m (r n) (un n))
    (fun b => (hrule b).2) hu hun

end WideOpen

end SafeAgents

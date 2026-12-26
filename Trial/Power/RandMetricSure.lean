import Trial.Power.RandMetricIff

/-!
# Trial: sure durations as a special case, and exactly one choice of the six numbers

* `Hierarchy.mapDur Hy g`: the hierarchy with every duration `d` replaced by `g d`. The two counts
  change only through the discounts (`count_mapDur`, `lowCount_mapDur`).
* `timeMetric_sure`: on a hierarchy whose durations are numbers, read as sure durations, the metric
  for random durations has the values of the metric of `WholeMetric.lean`.
* `timeMetricAxioms_iff_unique`: a power metric on hierarchies with random durations meets the
  axioms if and only if there is exactly one choice of the six numbers, with the signs of
  `Numbers.Ok`, for which it has the values of the note's metric.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory WholeCount WholeLow WholeAgg WholeMetric

/-- **The model with every duration `d` replaced by `g d`.**

* `[Semiring K]`: `K` is a semiring
* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `D'`: the new durations (implicit)
* `M`: the model
* `g`: the new duration for each old one

The result is a model with the same states, moves, weights and ranks. -/
noncomputable def WayModel.mapDur {K D D' H A Ar X : Type} [Semiring K]
    (M : WayModel K D H A Ar X) (g : D → D') : WayModel K D' H A Ar X where
  terminal := M.terminal
  stateW := M.stateW
  actW := M.actW
  ways := M.ways
  aimLaw h x y := (M.aimLaw h x y).map g
  moveLaw x := (M.moveLaw x).map fun m => (g m.1, m.2)
  robotMenu := M.robotMenu
  moveLawOf x a := (M.moveLawOf x a).map fun m => (g m.1, m.2)
  rank := M.rank

namespace Hierarchy

/-- **The hierarchy with every duration `d` replaced by `g d`.**

* `[Semiring K]`: `K` is a semiring
* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `D'`: the new durations (implicit)
* `Hy`: the hierarchy
* `g`: the new duration for each old one

The result is a hierarchy with the same tree, states, weights and hand-overs. -/
noncomputable def mapDur {K D D' H A Ar ι : Type} {St : ι → Type} [Semiring K]
    (Hy : Hierarchy K D H A Ar ι St) (g : D → D') : Hierarchy K D' H A Ar ι St where
  model i := (Hy.model i).mapDur g
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter := Hy.enter
  exit := Hy.exit
  rank := Hy.rank

variable {D D' H A Ar ι : Type} {St : ι → Type} (Hy : Hierarchy ℝ D H A Ar ι St) (g : D → D')

/-- the hand-overs do not depend on the durations.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy and the new durations
* `s`: the situation

The result is that both hierarchies have the same hand-over at `s`. -/
theorem hand_mapDur (s : Sit ι St) : (Hy.mapDur g).hand s = Hy.hand s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    show (if (Hy.model ix.1).terminal ix.2 then _ else _) =
      if (Hy.model ix.1).terminal ix.2 then _ else _
    congr 1

/-- the edge does not depend on the durations.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy and the new durations
* `s`: the situation

The result is that `s` is at the edge of both or of none. -/
theorem atEdge_mapDur (s : Sit ι St) : (Hy.mapDur g).atEdge s = Hy.atEdge s := by
  cases s <;> rfl

/-- **The count with new durations** is the count with the old ones, if the discounts agree.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy and the new durations
* `term`, `p₀`: as in `Hierarchy.count`
* `disc`, `disc'`: the discounts of the new and of the old durations (implicit)
* `h`: the player
* `e`: `disc (g d) = disc' d` for all durations until a waypoint that occur
* `Vbar`: the counts at the edge

The result is that both counts are the same function. -/
theorem count_mapDur (term : ℝ → ℝ → ℝ) (p₀ : ℝ) {disc : D' → ℝ} {disc' : D → ℝ} (h : H)
    (e : ∀ i x y, ∀ d ∈ ((Hy.model i).aimLaw h x y).support, disc (g d) = disc' d)
    (Vbar : H → Sit ι St → ℝ) :
    (Hy.mapDur g).count term p₀ disc Vbar h = Hy.count term p₀ disc' Vbar h := by
  have hw : ∀ i x y, ((Hy.mapDur g).model i).wayTerm term p₀ disc h x y =
      (Hy.model i).wayTerm term p₀ disc' h x y := fun i x y => by
    have hq : ((Hy.mapDur g).model i).aimQ disc h x y = (Hy.model i).aimQ disc' h x y := by
      show Meas.expect (((Hy.model i).aimLaw h x y).map g) disc = _
      rw [Meas.expect_map]
      exact Meas.expect_congr fun d hd => e i x y d hd
    rw [WayModel.wayTerm, WayModel.wayTerm, hq]
    rfl
  have hk : (Hy.mapDur g).countKern term p₀ disc h = Hy.countKern term p₀ disc' h := by
    funext s
    rw [countKern, countKern, hand_mapDur]
    congr 1
    cases s with
    | nil => rfl
    | cons ix up =>
      show (if (Hy.model ix.1).terminal ix.2 then _ else ∑ y ∈ (Hy.model ix.1).ways h ix.2, _) =
        if (Hy.model ix.1).terminal ix.2 then _ else _
      congr 1
      exact Finset.sum_congr rfl fun y _ => by rw [hw]
  have hc : (Hy.mapDur g).countConst (Vbar h) = Hy.countConst (Vbar h) := by
    funext s
    rw [countConst, countConst, hand_mapDur, atEdge_mapDur]
  rw [count, count, hk, hc]
  rfl

/-- **The powerlessness count with new durations** is that with the old ones, if the discounts and
the weights of a stay agree.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy and the new durations
* `low`, `VLbar`: as in `Hierarchy.lowCount`
* `tw`, `tw'`: the weights of a stay of a new and of an old duration (implicit)
* `discR`, `discR'`: the discounts of the new and of the old durations (implicit)
* `e`: they agree for all durations of moves that occur

The result is that both counts are the same function. -/
theorem lowCount_mapDur (low : Sit ι St → ℝ) {tw discR : D' → ℝ} {tw' discR' : D → ℝ}
    (e : ∀ i x, (Hy.model i).terminal x = false → ∀ m ∈ ((Hy.model i).moveLaw x).support,
      tw (g m.1) = tw' m.1 ∧ discR (g m.1) = discR' m.1) (VLbar : Sit ι St → ℝ) :
    (Hy.mapDur g).lowCount low tw discR VLbar = Hy.lowCount low tw' discR' VLbar := by
  have hk : (Hy.mapDur g).lowKern discR = Hy.lowKern discR' := by
    funext s
    rw [lowKern, lowKern, hand_mapDur]
    congr 1
    cases s with
    | nil => rfl
    | cons ix up =>
      rw [flowKern_cons, flowKern_cons]
      show (if (Hy.model ix.1).terminal ix.2 then _ else _) =
        if (Hy.model ix.1).terminal ix.2 then _ else _
      cases ht : (Hy.model ix.1).terminal ix.2 with
      | true => rfl
      | false =>
        show Meas.bind (((Hy.model ix.1).moveLaw ix.2).map fun m => (g m.1, m.2)) _ =
          Meas.bind _ _
        rw [bind_map]
        exact Meas.expect_congr fun m hm => by
          show discR (g m.1) • _ = _
          rw [(e ix.1 ix.2 ht m hm).2]
  have hc : (Hy.mapDur g).lowConst low tw VLbar = Hy.lowConst low tw' VLbar := by
    funext s
    rw [lowConst, lowConst, hand_mapDur, atEdge_mapDur]
    congr 1
    cases s with
    | nil => rfl
    | cons ix up =>
      show (if (Hy.model ix.1).terminal ix.2 then _ else _) =
        if (Hy.model ix.1).terminal ix.2 then _ else _
      cases ht : (Hy.model ix.1).terminal ix.2 with
      | true => rfl
      | false =>
        show low _ * Meas.expect (((Hy.model ix.1).moveLaw ix.2).map fun m => (g m.1, m.2)) _ =
          low _ * Meas.expect _ _
        rw [Meas.expect_map]
        exact congrArg _ (Meas.expect_congr fun m hm => (e ix.1 ix.2 ht m hm).1)
  rw [lowCount, lowCount, hk, hc]
  rfl

variable {Hy}

/-- new durations keep the ranks lawful.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy (implicit) and the new durations
* `h`: its ranks are lawful

The result is that the ranks of the new hierarchy are lawful. -/
theorem Lawful.mapDur (h : Hy.Lawful) : (Hy.mapDur g).Lawful where
  hand s μ hμ := h.hand s μ (by rwa [hand_mapDur] at hμ)
  way i x up hs := h.way i x up (by rwa [hand_mapDur] at hs)
  model_rank i := h.model_rank i

/-- new durations keep the data sound.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy (implicit) and the new durations
* `h`: its data are sound

The result is that the data of the new hierarchy are sound. -/
theorem Sound.mapDur (h : Hy.Sound) : (Hy.mapDur g).Sound where
  model i :=
    { stateW_pos := (h.model i).stateW_pos
      actW_pos := (h.model i).actW_pos
      aim_sub := fun k x y => by
        have hs := (h.model i).aim_sub k x y
        refine ⟨?_, ?_⟩
        · refine (Meas.nonNeg_iff _).2 fun d => ?_
          show 0 ≤ Finsupp.mapDomain g ((Hy.model i).aimLaw k x y) d
          exact Finsupp.mapDomain_nonneg (Finsupp.le_def.2 ((Meas.nonNeg_iff _).1 hs.1)) d
        · rw [Meas.mass_eq_expect]
          show Meas.expect (((Hy.model i).aimLaw k x y).map g) _ ≤ 1
          rw [Meas.expect_map]
          exact (Meas.mass_eq_expect _).symm.trans_le hs.2
      move_prob := fun x hx => ((h.model i).move_prob x hx).map _
      menu_nonempty := (h.model i).menu_nonempty
      moveOf_prob := fun x hx a ha => ((h.model i).moveOf_prob x hx a ha).map _ }
  humans_pos := h.humans_pos
  enter_prob := h.enter_prob
  exit_prob := h.exit_prob

/-- new durations keep the ranks of the moves at which nobody aims.

* `D`, `D'`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the new durations, the players, the
  players' actions, the robot's actions, the names of the models, the states of each model
  (implicit)
* `Hy`, `g`: the hierarchy (implicit) and the new durations
* `h`: these moves lower the rank

The result is that the moves of the new hierarchy lower the rank. -/
theorem FlowLaw.mapDur (h : Hy.FlowLaw) : (Hy.mapDur g).FlowLaw := by
  intro i x up hs hx m hm
  rw [hand_mapDur] at hs
  obtain ⟨m', hm', rfl⟩ := exists_of_mem_support_map hm
  exact h i x up hs hx m' hm'

end Hierarchy

variable {H A Ar ι : Type} {St : ι → Type}

/-- **A hierarchy with sure durations is in the class for random durations.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy with numbers as durations, and the counts at its edge (implicit)
* `h`: it is in the class on which the axioms of `WholeMetric.lean` are read

The result is that the hierarchy with the sure durations is in `TimeClass`. -/
theorem MetricClass.sure {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ}
    (h : MetricClass ι St Hy Vbar) : TimeClass ι St (Hy.mapDur RandTime.sure) Vbar :=
  ⟨h.timed.lawful.mapDur _, h.timed.sound.mapDur _, h.timed.flow.mapDur _, h.one_le⟩

/-- **On sure durations the metric for random durations is the metric for numbers.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `n`: the six numbers
* `p₀`: the yardstick
* `Hy`, `Vbar`: the hierarchy with numbers as durations, and the counts at its edge (implicit)
* `hC`: it is in the class

The result is the conjunction of the four equalities, for `V`, `I`, `P` and `L`. -/
theorem timeMetric_sure (n : Numbers) (p₀ : ℝ) [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : MetricClass ι St Hy Vbar) :
    (timeMetric n p₀ : TimeMetric A Ar).V H ι St (Hy.mapDur RandTime.sure) Vbar =
        Hy.metricV (n.par p₀) Vbar ∧
      (timeMetric n p₀ : TimeMetric A Ar).I H ι St (Hy.mapDur RandTime.sure) Vbar =
        Hy.metricI (n.par p₀) Vbar ∧
      (timeMetric n p₀ : TimeMetric A Ar).P H ι St (Hy.mapDur RandTime.sure) Vbar =
        Hy.metricP (n.par p₀) Vbar ∧
      ∀ Lbar, (timeMetric n p₀ : TimeMetric A Ar).L H ι St (Hy.mapDur RandTime.sure) Vbar Lbar =
        Hy.metricLUnit (n.par p₀) n.κ Vbar Lbar := by
  have eV : (fun h => (Hy.mapDur RandTime.sure).count (termReal n.ζ) p₀ (RandTime.disc n.ωH)
      Vbar h) = Hy.metricV (n.par p₀) Vbar := funext fun h =>
    Hy.count_mapDur _ _ _ h (fun i x y d hd => RandTime.disc_sure _ (hC.aim_nonneg i h x y d hd)) _
  have eI : (fun h s => levelI n.ζ ((Hy.mapDur RandTime.sure).count (termReal n.ζ) p₀
      (RandTime.disc n.ωH) Vbar h s)) = Hy.metricI (n.par p₀) Vbar :=
    funext fun h => funext fun s => congrArg (levelI n.ζ) (congrFun (congrFun eV h) s)
  have eP : (fun s => levelP n.ξ Hy.humans fun h => levelI n.ζ ((Hy.mapDur RandTime.sure).count
      (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)) = Hy.metricP (n.par p₀) Vbar :=
    funext fun s => congrArg (levelP n.ξ Hy.humans) (funext fun h => congrFun (congrFun eI h) s)
  refine ⟨eV, eI, eP, fun Lbar => funext fun s => ?_⟩
  refine congrArg (levelL n.η) (congrFun ((Hy.lowCount_mapDur RandTime.sure _
    (tw' := fun d => n.κ * (1 - expFactor n.ωr d)) (discR' := expFactor n.ωr)
    (fun i x hx m hm => ?_) _).trans (congrArg (fun low => Hy.lowCount low _ _ _)
      (funext fun s => congrArg (lowOf n.η) (congrFun eP s)))) s)
  have e := RandTime.disc_sure n.ωr (hC.timed.wait_nonneg i x hx m hm)
  exact ⟨by rw [e], e⟩

/-- **The characterisation with exactly one choice of the numbers**: a power metric on hierarchies
with random durations meets the axioms if and only if there is exactly one choice of the six
numbers, with the signs of `Numbers.Ok`, for which it has the values of the note's metric.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `M`: the power metric

The result is the equivalence. -/
theorem timeMetricAxioms_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : TimeMetric A Ar) :
    TimeMetricAxioms M p₀ ↔ ∃! n : Numbers, n.Ok ∧ M.Same (timeMetric n p₀) := by
  rw [timeMetricAxioms_iff hp M]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, ⟨hn, h⟩, fun n' hn' => ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := metric_numbers_unique (A := A) (Ar := Ar)
      (m := n'.par p₀) (m' := n.par p₀) (κ := n'.κ) (κ' := n.κ) hp rfl hn'.1.ζ_pos
      hn'.1.ωH_nonneg hn'.1.ξ_pos hn'.1.η_pos hn.η_pos hn'.1.ωr_pos hn.ωr_pos hn'.1.κ_pos hn.κ_pos
      fun H _ _ ι St Hy Vbar hC => by
        obtain ⟨v, -, p, l⟩ := timeMetric_sure n p₀ hC
        obtain ⟨v', -, p', l'⟩ := timeMetric_sure n' p₀ hC
        obtain ⟨a, -, b, c⟩ := h H ι St _ Vbar hC.sure
        obtain ⟨a', -, b', c'⟩ := hn'.2 H ι St _ Vbar hC.sure
        exact ⟨v'.symm.trans (a'.symm.trans (a.trans v)), p'.symm.trans (b'.symm.trans (b.trans p)),
          fun Lbar => (l' Lbar).symm.trans ((c' Lbar).symm.trans ((c Lbar).trans (l Lbar)))⟩
    exact Numbers.ext e1 e2 e3 e4 e5 e6
  · rintro ⟨n, ⟨hn, h⟩, -⟩
    exact ⟨n, hn, h⟩

end SafeAgents

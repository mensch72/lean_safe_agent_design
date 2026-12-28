import SafeAgents.Power.CompoundSingle
import Trial.Power.GridTools
import Trial.Power.WideModel

/-!
# The model on a grid

A computer has finitely many states. To compute the metric of a model whose states fill a continuum
(`WideModel.lean`) one divides the states into cells and lets one point stand for each cell. This
file defines the finite model that one gets (`WideModel.onGrid`), and writes its metric with
integrals.

* The *grid* is a measurable map `r` with finitely many values: `r(z)` stands for the cell of `z`.
* The waypoints are the cells' points, with an own action or none. The volume of a cell is its
  weight.
* The chance of a waypoint is the best chance to land anywhere in the cell. It is discounted
  already, so the model has it as a chance with the wait 0.
* If nobody aims at anything, the chance to land at the point is the chance to land in the cell.

`onGrid_rankLaw`, `onGrid_sound`, `onGrid_flow`: this is a sound model. `gridV_move`, `gridVL_move`,
`gridAfter_eq`, `gridAct_eq`: the equations of its metric in the form of `WideModel.lean`, with an
integrand that is constant on cells. The metric is that of the hierarchy of this one model
(`Hierarchy.single`).
-/

namespace SafeAgents

open MeasureTheory WideGrid

namespace WideModel

variable {H A Ar J S : Type} [MeasurableSpace S] (W : WideModel H A Ar J S)

/-- **The best chance to land in a cell**, discounted: the supremum over the ways to aim.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model
* `r`: the grid
* `h`: the player
* `a`: the own action, or none
* `x`: the state
* `y`: the cell's point

The result is a real. -/
noncomputable def cellChance (r : SimpleFunc S S) (h : H) (a : Option A) (x y : S) : ℝ :=
  ⨆ j, ∫ z in r ⁻¹' {y}, W.aim h a j x z ∂W.vol

open Classical in
/-- **The model on a grid.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`, `[Fintype Ar]`: finitely many actions
* `W`: the model
* `r`: the grid

The result is a finite model: from each state one can go to finitely many states. -/
noncomputable def onGrid [Fintype A] [Fintype Ar] (r : SimpleFunc S S) :
    WayModel ℝ ℝ H A Ar S where
  terminal x := decide (x ∈ W.terminal)
  stateW y := if W.vol.real (r ⁻¹' {y}) = 0 then 1 else W.vol.real (r ⁻¹' {y})
  actW := W.actW
  ways _ x := (Finset.univ ×ˢ r.range).filter fun y =>
    W.rank y.2 < W.rank x ∧ W.vol.real (r ⁻¹' {y.2}) ≠ 0
  aimLaw h x y := if x ∈ W.terminal then 0 else Finsupp.single 0 (W.cellChance r h y.1 x y.2)
  moveLaw x := ∑ b, W.robot x b •
    ∑ y ∈ r.range, Finsupp.single (W.dur b x y, y) (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol)
  robotMenu _ := Finset.univ
  moveLawOf x b :=
    ∑ y ∈ r.range, Finsupp.single (W.dur b x y, y) (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol)
  rank := W.rank

variable {W} [Fintype Ar] [TopologicalSpace J] [TopologicalSpace S]

/-! ## Chances in a cell -/

/-- The total chance to land anywhere, of one way to aim, is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `[CompactSpace S]`: the space of the states is compact
* `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[SecondCountableTopology S]`: the topology of the states has a countable basis
* `hW`: the conditions on the data
* `h`: the player
* `a`: the own action, or none
* `j`: the way to aim
* `x`: the state

The result is an integrability. -/
theorem integrable_aim [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    (hW : W.Ok) (h : H) (a : Option A) (j : J) (x : S) : Integrable (W.aim h a j x) W.vol := by
  have := hW.vol_fin
  have hc : Continuous (W.aim h a j x) :=
    (hW.aim_cont h a).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y => hM y (Set.mem_univ y))

/-- The chance to land anywhere if nobody aims at anything is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`, `x`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `b`: the robot's action

The result is an integrability. -/
theorem integrable_move [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    (hW : W.Ok) (b : Ar) (x : S) : Integrable (W.move b x) W.vol := by
  have := hW.vol_fin
  have hc : Continuous (W.move b x) := (hW.move_cont b).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.measurable.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun y => hM y (Set.mem_univ y))

/-- The chance to land in a cell is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `hW`, `h`, `a`, `x`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `r`: the grid
* `y`: the point of a cell

The result is an inequality. -/
theorem cellChance_nonneg (hW : W.Ok) (r : SimpleFunc S S) (h : H) (a : Option A) (x y : S) :
    0 ≤ W.cellChance r h a x y :=
  Real.iSup_nonneg fun j => integral_nonneg fun z => hW.aim_nonneg h a j x z

/-- It is at most 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`, `h`, `a`, `x`: as in
  `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `r`: the grid
* `hx`: the model goes on there
* `y`: the point of a cell

The result is an inequality. -/
theorem cellChance_le [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    (hW : W.Ok) (r : SimpleFunc S S) (h : H) (a : Option A) {x : S} (hx : x ∉ W.terminal)
    (y : S) : W.cellChance r h a x y ≤ 1 :=
  Real.iSup_le (fun j => (setIntegral_le_integral (integrable_aim hW h a j x)
    (Filter.Eventually.of_forall fun z => hW.aim_nonneg h a j x z)).trans (hW.aim_le h a j x hx))
    zero_le_one

/-- Nobody can land in a cell whose rank is not lower.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `hW`: the conditions on the data
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `[MeasurableSingletonClass S]`: single states are measurable
* `h`: the player
* `a`: the own action, or none
* `x`: the state (implicit)
* `y`: the point of a cell (implicit)
* `hx`: the model goes on there
* `hy`: its rank is not lower

The result is an equality. -/
theorem cellChance_eq_zero (hW : W.Ok) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z)
    [MeasurableSingletonClass S] (h : H) (a : Option A) {x y : S} (hx : x ∉ W.terminal)
    (hy : W.rank x ≤ W.rank y) : W.cellChance r h a x y = 0 := by
  have e : ∀ j, ∫ z in r ⁻¹' {y}, W.aim h a j x z ∂W.vol = 0 := fun j =>
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => hW.aim_rank h a j x hx z (by
      have hz' : r z = y := hz
      rw [← hr z, hz']
      exact hy)
  rw [cellChance, funext e, Real.iSup_const_zero]

/-- Without aims no move leads to a cell whose rank is not lower.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `hW`, `r`, `hr`, `x`, `y`, `hx`, `hy`: as in
  `cellChance_eq_zero`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `b`: the robot's action

The result is an equality. -/
theorem cellMove_eq_zero (hW : W.Ok) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z)
    (b : Ar) {x y : S} (hx : x ∉ W.terminal) (hy : W.rank x ≤ W.rank y) :
    ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun z hz => hW.move_rank b x hx z (by
    have hz' : r z = y := hz
    rw [← hr z, hz']
    exact hy)

/-- The chances to land in the cells add up to 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`, `x`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[MeasurableSingletonClass S]`: single states are measurable
* `r`: the grid
* `b`: the robot's action
* `hx`: the model goes on there

The result is an equality. -/
theorem sum_cellMove [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (r : SimpleFunc S S) (b : Ar) {x : S}
    (hx : x ∉ W.terminal) :
    ∑ y ∈ r.range, ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol = 1 := by
  have e := sum_grid_mul r (integrable_move hW b x) fun _ => 1
  simp only [mul_one] at e
  rw [← e, hW.move_prob b x hx]

/-! ## The finite model is sound -/

variable [Fintype A]

omit [MeasurableSpace S] [TopologicalSpace S] [Fintype A] [Fintype Ar] [TopologicalSpace J] in
/-- The mean over a law with one value.

* `α`: the outcomes (implicit)
* `a`, `c`: the outcome and its weight
* `f`: the function

The result is an equality. -/
theorem expect_single_real {α : Type} (a : α) (c : ℝ) (f : α → ℝ) :
    Meas.expect (Finsupp.single a c) f = c * f a := by
  rw [Meas.expect, Finsupp.sum_single_index (by rw [zero_smul]), smul_eq_mul]

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- The model on a grid ends at the same states.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `W`, `r`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions

The result is an equivalence. -/
theorem onGrid_terminal_true {W : WideModel H A Ar J S} {r : SimpleFunc S S} {x : S} :
    (W.onGrid r).terminal x = true ↔ x ∈ W.terminal := by
  classical exact decide_eq_true_iff

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- The model on a grid goes on at the same states.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `W`, `r`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions

The result is an equivalence. -/
theorem onGrid_terminal_false {W : WideModel H A Ar J S} {r : SimpleFunc S S} {x : S} :
    (W.onGrid r).terminal x = false ↔ x ∉ W.terminal := by
  classical exact decide_eq_false_iff_not

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- Every way of the model on a grid leads to a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`: as in `WideModel.Ok`
* `[Fintype A]`: finitely many own actions
* `W`: the model
* `r`: the grid

The result is the rank law. -/
theorem onGrid_rankLaw (W : WideModel H A Ar J S) (r : SimpleFunc S S) :
    (W.onGrid r).RankLaw := fun _ _ _ _ hy => (Finset.mem_filter.1 hy).2.1

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- The mean after an action of the robot is a sum over the cells.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `W`, `r`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `b`: the robot's action
* `f`: a function of the wait and the landing

The result is an equality. -/
theorem expect_moveLawOf (W : WideModel H A Ar J S) (r : SimpleFunc S S) (x : S) (b : Ar)
    (f : ℝ × S → ℝ) : Meas.expect ((W.onGrid r).moveLawOf x b) f =
      ∑ y ∈ r.range, (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol) * f (W.dur b x y, y) := by
  show Meas.expect (∑ y ∈ r.range, Finsupp.single (W.dur b x y, y) _) f = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun y _ => expect_single_real _ _ _

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- The mean over a move is the mean over what the robot is expected to do.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `W`, `r`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `f`: a function of the wait and the landing

The result is an equality. -/
theorem expect_moveLaw (W : WideModel H A Ar J S) (r : SimpleFunc S S) (x : S)
    (f : ℝ × S → ℝ) : Meas.expect ((W.onGrid r).moveLaw x) f =
      ∑ b, W.robot x b * Meas.expect ((W.onGrid r).moveLawOf x b) f := by
  show Meas.expect (∑ b, W.robot x b • (W.onGrid r).moveLawOf x b) f = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Meas.expect_smul, smul_eq_mul]

/-- The law of the next state on a grid is a probability.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`, `x`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `r`: the grid
* `hx`: the model goes on there
* `b`: the robot's action

The result says that the law is a probability. -/
theorem onGrid_moveOf_prob [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (r : SimpleFunc S S) {x : S} (hx : x ∉ W.terminal)
    (b : Ar) : Meas.IsProb ((W.onGrid r).moveLawOf x b) := by
  classical
  have h0 : ∀ y, 0 ≤ ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol := fun y =>
    integral_nonneg fun z => hW.move_nonneg b x z
  refine ⟨fun d => ?_, ?_⟩
  · show 0 ≤ (∑ y ∈ r.range, Finsupp.single (W.dur b x y, y) _) d
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact h0 y
    · exact le_rfl
  · rw [Meas.mass_eq_expect, expect_moveLawOf]
    simpa only [mul_one] using sum_cellMove hW r b hx

/-- **The model on a grid is sound.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Nonempty Ar]`: the robot has an action
* `r`: the grid

The result says that the data are sound. -/
theorem onGrid_sound [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] [Nonempty Ar] (hW : W.Ok) (r : SimpleFunc S S) :
    (W.onGrid r).Sound where
  stateW_pos y := by
    show 0 < if W.vol.real (r ⁻¹' {y}) = 0 then 1 else W.vol.real (r ⁻¹' {y})
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  actW_pos := hW.actW_pos
  aim_sub h x y := by
    classical
    show Meas.IsSubProb (if x ∈ W.terminal then 0 else Finsupp.single 0 _)
    split_ifs with hx
    · exact ⟨fun _ => le_rfl, by rw [Meas.mass_eq_expect, Meas.expect_zero]; exact zero_le_one⟩
    · refine ⟨fun d => ?_, ?_⟩
      · rw [Finsupp.single_apply]
        split_ifs
        · exact cellChance_nonneg hW r h y.1 x y.2
        · exact le_rfl
      · rw [Meas.mass_eq_expect, expect_single_real, mul_one]
        exact cellChance_le hW r h y.1 hx y.2
  move_prob x hx := by
    have hx' : x ∉ W.terminal := onGrid_terminal_false.1 hx
    refine ⟨fun d => ?_, ?_⟩
    · show 0 ≤ (∑ b, W.robot x b • (W.onGrid r).moveLawOf x b) d
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hW.robot_nonneg x b)
        ((onGrid_moveOf_prob hW r hx' b).1 d)
    · rw [Meas.mass_eq_expect, expect_moveLaw]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans (hW.robot_sum x)
      rw [← Meas.mass_eq_expect, (onGrid_moveOf_prob hW r hx' b).2, mul_one]
  menu_nonempty _ _ := Finset.univ_nonempty
  moveOf_prob x hx b _ := onGrid_moveOf_prob hW r (onGrid_terminal_false.1 hx) b

/-- Without aims every move of the model on a grid lowers the rank.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `hW`, `r`, `hr`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype A]`: finitely many own actions
* `hx`: the model on the grid goes on there
* `d`: the wait and the landing

The result is an equality. -/
theorem onGrid_flow (hW : W.Ok) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (x : S)
    (hx : (W.onGrid r).terminal x = false) :
    ∀ d ∈ ((W.onGrid r).moveLaw x).support, W.rank d.2 < W.rank x := by
  classical
  intro d hd
  by_contra hlt
  refine Finsupp.mem_support_iff.1 hd ?_
  show (∑ b, W.robot x b • ∑ y ∈ r.range, Finsupp.single (W.dur b x y, y) _) d = 0
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
  intro y _
  rw [Finsupp.single_apply]
  split_ifs with e
  · refine cellMove_eq_zero hW hr b (onGrid_terminal_false.1 hx) ?_
    rw [← e] at hlt
    exact not_lt.1 hlt
  · rfl

/-! ## The metric of the model on a grid -/

/-- **What a cell adds to the count, per volume**: `∑_a (Ψ_h(a)/p₀)^(1−ζ) (chance/volume)^ζ`, for
the cell of `z`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`: finitely many own actions
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `h`: the player
* `x`: the state
* `z`: a state in the cell

The result is a real. -/
noncomputable def gridDens (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S) (h : H)
    (x z : S) : ℝ :=
  ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
    (W.cellChance r h a x (r z) / W.vol.real (r ⁻¹' {r z})) ^ m.ζ

/-- The hierarchy that has the model on a grid as its only model.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`, `[Fintype Ar]`: finitely many actions
* `W`: the model
* `r`: the grid

The result is a hierarchy. -/
noncomputable abbrev gridHier (W : WideModel H A Ar J S) (r : SimpleFunc S S) :
    Hierarchy ℝ ℝ H A Ar Unit fun _ => S :=
  Hierarchy.single (W.onGrid r) W.humans

/-- **The count of the model on a grid** at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`, `[Fintype Ar]`: finitely many actions
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts where the model ends
* `h`: the player
* `x`: the state

The result is a real, the metric of `CompoundMetric.lean`. -/
noncomputable def gridV (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (h : H) (x : S) : ℝ :=
  (W.gridHier r).metricV m (Hierarchy.singleBar Vbar) h [⟨(), x⟩]

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- Where the model ends its count is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `W`, `r`, `h`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `hx`: the model ends there

The result is an equality. -/
theorem gridV_end (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (h : H) {x : S} (hx : x ∈ W.terminal) :
    W.gridV m r Vbar h x = Vbar h x :=
  (W.gridHier r).count_edge _ _ _ (Hierarchy.singleBar Vbar) h
    (Hierarchy.single_hand_one _ _ ⟨(), x⟩) (onGrid_terminal_true.2 hx)

/-- **The count of the model on a grid is 1 plus an integral over the next state**, with an
integrand that is constant on each cell.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions on the data
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `Vbar`: the counts where the model ends
* `h`: the player
* `x`: the state (implicit)
* `hx`: the model goes on there

The result is an equality. -/
theorem gridV_move [MeasurableSingletonClass S] (hW : W.Ok) {m : MetricPar} (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ)
    (h : H) {x : S} (hx : x ∉ W.terminal) : W.gridV m r Vbar h x =
      1 + ∫ z, W.gridDens m r h x z * W.gridV m r Vbar h (r z) ∂W.vol := by
  classical
  have := hW.vol_fin
  have e := (W.gridHier r).count_move (Hierarchy.single_handLaw _ _)
    (Hierarchy.single_wayLaw (onGrid_rankLaw W r) _) (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (Hierarchy.singleBar Vbar) h (Hierarchy.single_hand_one _ _ ⟨(), x⟩)
    (onGrid_terminal_false.2 hx)
  refine e.trans (congrArg (1 + ·) ?_)
  -- both sides as sums over the cells
  refine Eq.trans ?_ (sum_grid (vol := W.vol) r fun y =>
    (∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
      (W.cellChance r h a x y / W.vol.real (r ⁻¹' {y})) ^ m.ζ) * W.gridV m r Vbar h y).symm
  show ∑ y ∈ (Finset.univ ×ˢ r.range).filter fun y : Option A × S =>
    W.rank y.2 < W.rank x ∧ W.vol.real (r ⁻¹' {y.2}) ≠ 0, _ = _
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set v := W.vol.real (r ⁻¹' {y}) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  by_cases hv1 : v = 0
  · rw [ite_eq_right fun h => h.2 hv1, hv1, zero_mul]
  by_cases hy : W.rank y < W.rank x
  · rw [ite_eq_left ⟨hy, hv1⟩]
    have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv1)
    have hq : 0 ≤ W.cellChance r h a x y := cellChance_nonneg hW r h a x y
    have hc : 0 < a.elim 1 (W.actW h) := by
      cases a with
      | none => exact one_pos
      | some a => exact hW.actW_pos h a
    have e1 : (W.onGrid r).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h x (a, y) =
        (a.elim 1 (W.actW h) * v / m.p₀) ^ (1 - m.ζ) * W.cellChance r h a x y ^ m.ζ := by
      have e2 : (W.onGrid r).aimQ (expFactor m.ωH) h x (a, y) = W.cellChance r h a x y := by
        show Meas.expect (if x ∈ W.terminal then 0 else Finsupp.single 0 _) _ = _
        rw [ite_eq_right hx, expect_single_real, expFactor, mul_zero, neg_zero, Real.exp_zero,
          mul_one]
      have e3 : (W.onGrid r).wayW h (a, y) = a.elim 1 (W.actW h) * v := by
        show a.elim 1 (W.actW h) * (if v = 0 then 1 else v) = _
        rw [ite_eq_right hv1]
      rw [WayModel.wayTerm, e2, e3, termReal]
    have e4 : (a.elim 1 (W.actW h) * v / m.p₀) ^ (1 - m.ζ) * W.cellChance r h a x y ^ m.ζ =
        v * ((a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) * (W.cellChance r h a x y / v) ^ m.ζ) := by
      rw [mul_div_right_comm, Real.mul_rpow (div_pos hc hp).le hv0, Real.div_rpow hq hv0,
        Real.rpow_sub hvp, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hvp m.ζ).ne'
      field_simp
    show (W.onGrid r).wayTerm _ _ _ h x (a, y) * W.gridV m r Vbar h y = _
    rw [e1, e4]
    ring
  · rw [ite_eq_right fun h => hy h.1, cellChance_eq_zero hW hr h a hx (not_lt.1 hy), zero_div,
      Real.zero_rpow hζ.ne', mul_zero, zero_mul, mul_zero]

variable [Fintype H]

/-- **The count of powerlessness of the model on a grid** at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype H]`, `[Fintype A]`, `[Fintype Ar]`: finitely many players and actions
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts where the model ends
* `VLbar`: the values of `V_L` there
* `x`: the state

The result is a real, the metric of `CompoundMetric.lean`. -/
noncomputable def gridVL (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) : ℝ :=
  (W.gridHier r).metricVL m (Hierarchy.singleBar Vbar)
    (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩]

omit [TopologicalSpace J] [TopologicalSpace S] in
/-- Where the model ends `V_L` is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `m`, `r`,
  `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `hx`: the model ends there

The result is an equality. -/
theorem gridVL_end (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S} (hx : x ∈ W.terminal) :
    W.gridVL m r Vbar VLbar x = VLbar x :=
  (W.gridHier r).lowCount_edge _ _ _ _ (Hierarchy.single_hand_one _ _ ⟨(), x⟩)
    (onGrid_terminal_true.2 hx)

/-- The lack of power `2^(−η P)` on a grid, at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype H]`, `[Fintype A]`, `[Fintype Ar]`: finitely many players and actions
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `Vbar`: the counts where the model ends
* `x`: the state

The result is a real. -/
noncomputable def gridLow (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (x : S) : ℝ :=
  (W.gridHier r).metricLow m (Hierarchy.singleBar Vbar) [⟨(), x⟩]

/-- **What an action of the robot leads to on a grid, the present stay included**, as an integral.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `low`: the lack of power now
* `u`: the counts of powerlessness at the next states
* `b`: the robot's action
* `x`: the state

The result is a real. -/
noncomputable def gridStay (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (low : ℝ) (u : S → ℝ) (b : Ar) (x : S) : ℝ :=
  ∫ z, W.move b x z * (stayExp m.ωr (W.dur b x (r z)) * low +
    expFactor m.ωr (W.dur b x (r z)) * u (r z)) ∂W.vol

omit [Fintype H] [Fintype A] in
/-- The mean over the cells is an integral.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[CompactSpace S]`,
  `[OpensMeasurableSpace S]`, `[SecondCountableTopology S]`, `hW`, `x`: as in `integrable_aim`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[MeasurableSingletonClass S]`: single states are measurable
* `m`: the parameters of the metric
* `r`: the grid
* `low`: the lack of power during the stay
* `u`: a function of the points of the grid
* `b`: the robot's action

The result is an equality. -/
theorem sum_cells_stay [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (m : MetricPar) (r : SimpleFunc S S) (low : ℝ)
    (u : S → ℝ) (b : Ar) (x : S) :
    ∑ y ∈ r.range, (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol) *
      (low * stayExp m.ωr (W.dur b x y) + expFactor m.ωr (W.dur b x y) * u y) =
        W.gridStay m r low u b x := by
  rw [gridStay, sum_grid_mul r (integrable_move hW b x) fun y =>
    stayExp m.ωr (W.dur b x y) * low + expFactor m.ωr (W.dur b x y) * u y]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm low]

/-- **`V_L` of the model on a grid** is the mean over what the robot is expected to do, with
integrals over the next state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hW`, `m`, `r`, `hr`, `Vbar`, `x`, `hx`: as in `gridV_move`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype H]`: finitely many players
* `[CompactSpace S]`: the space of the states is compact
* `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[SecondCountableTopology S]`: the topology of the states has a countable basis
* `VLbar`: the numbers of long-term power where the model ends

The result is an equality. -/
theorem gridVL_move [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (m : MetricPar) {r : SimpleFunc S S}
    (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S}
    (hx : x ∉ W.terminal) : W.gridVL m r Vbar VLbar x =
      ∑ b, W.robot x b * W.gridStay m r (W.gridLow m r Vbar x) (W.gridVL m r Vbar VLbar) b x := by
  have e := (W.gridHier r).lowCount_move (Hierarchy.single_handLaw _ _)
    (Hierarchy.single_flowLaw (onGrid_flow hW hr) _) ((W.gridHier r).metricLow m
      (Hierarchy.singleBar Vbar)) (stayExp m.ωr) (expFactor m.ωr)
    (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) (Hierarchy.single_hand_one _ _ ⟨(), x⟩)
    (onGrid_terminal_false.2 hx)
  refine e.trans ((expect_moveLaw W r x _).trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [expect_moveLawOf]
  exact congrArg (W.robot x b * ·) (sum_cells_stay hW m r _ _ b x)

/-- The mean of `V_L` after an action of the robot, on a grid.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hW`, `m`, `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype H]`: finitely many players
* `[CompactSpace S]`: the space of the states is compact
* `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[SecondCountableTopology S]`: the topology of the states has a countable basis
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is an equality. -/
theorem gridAfter_eq [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (b : Ar) (x : S) :
    (W.gridHier r).afterLow ((W.gridHier r).metricVL m (Hierarchy.singleBar Vbar)
      (Hierarchy.singleBar (fun _ : Unit => VLbar) ())) b [⟨(), x⟩] =
        ∫ z, W.move b x z * W.gridVL m r Vbar VLbar (r z) ∂W.vol := by
  rw [sum_grid_mul r (integrable_move hW b x) fun y => W.gridVL m r Vbar VLbar y]
  refine (expect_moveLawOf W r x b _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Hierarchy.settle_none _ (Hierarchy.single_hand_one _ _ ⟨(), y⟩), Meas.expect_pure]
  rfl

/-- The same with the present stay.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hW`, `m`, `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `[Fintype H]`: finitely many players
* `[CompactSpace S]`: the space of the states is compact
* `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[SecondCountableTopology S]`: the topology of the states has a countable basis
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is an equality. -/
theorem gridAct_eq [CompactSpace S] [OpensMeasurableSpace S] [SecondCountableTopology S]
    [MeasurableSingletonClass S] (hW : W.Ok) (m : MetricPar) (r : SimpleFunc S S)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (b : Ar) (x : S) :
    (W.gridHier r).actLow ((W.gridHier r).metricLow m (Hierarchy.singleBar Vbar)) (stayExp m.ωr)
      (expFactor m.ωr) ((W.gridHier r).metricVL m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ())) b [⟨(), x⟩] =
          W.gridStay m r (W.gridLow m r Vbar x) (W.gridVL m r Vbar VLbar) b x := by
  rw [← sum_cells_stay hW]
  refine (expect_moveLawOf W r x b _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Hierarchy.settle_none _ (Hierarchy.single_hand_one _ _ ⟨(), y⟩), Meas.expect_pure]
  rfl

end WideModel

end SafeAgents

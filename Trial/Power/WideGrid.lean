import SafeAgents.Power.CompoundSingle
import Trial.Power.GridTools
import Trial.Power.WideModel

/-!
# The model on a grid

A computer has finitely many states. To compute the metric of a model whose states fill a continuum
(`WideModel.lean`) one divides the landings into cells and lets one point stand for each cell. This
file defines the finite model that one gets (`WideModel.onGrid`), and writes its metric with
integrals.

* The *grid* is a measurable map `r` with finitely many values: `r(z)` stands for the cell of the
  landing `z`.
* From a state `x` the waypoints are the cells' points, with an own action or none. The weight of a
  cell is its volume, seen from `x`. After the landing at the point `y` the play goes on at
  `next x y`.
* The chance of a waypoint is the best chance to land anywhere in the cell. It is discounted
  already, so the model has it as a chance with the wait 0.
* If nobody aims at anything, the chance to land at the point is the chance to land in the cell.

So from each start one can come to finitely many states only. A state of the finite model is a pair
(`WideModel.arrive`): the state itself, and from where and with which landing one came there. The
second part matters only for the weights: the metric does not depend on it (`gridV_any`,
`gridVL_any`). For a hierarchy with cells in each of its models this is the finite hierarchy on
these cells, read as one model (`notes/hierarchy-metric.md`, Section 4).

`onGrid_rankLaw`, `onGrid_sound`, `onGrid_flow`: this is a sound model. `gridV_move`, `gridVL_move`,
`gridAfter_eq`, `gridAct_eq`: the equations of its metric in the form of `WideModel.lean`, with an
integrand that is constant on cells. The metric is that of the hierarchy of this one model
(`Hierarchy.single`). All this needs the conditions at each single state only (`WideModel.Fits`).
-/

namespace SafeAgents

open MeasureTheory WideGrid

namespace WideModel

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (W : WideModel H A Ar J S Y)

/-- **The best chance to land in a cell**, discounted: the supremum over the ways to aim.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `r`: the grid
* `h`: the player
* `a`: the own action, or none
* `x`: the state
* `y`: the point of a cell

The result is a real. -/
noncomputable def cellChance (r : SimpleFunc Y Y) (h : H) (a : Option A) (x : S) (y : Y) : ℝ :=
  ⨆ j, ∫ z in r ⁻¹' {y}, W.aim h a j x z ∂W.vol x

/-- **The grid keeps the rank**: from each state the point of a cell leads to the same rank as the
landings in the cell.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `r`: the grid

The result is a proposition. -/
def Keeps (r : SimpleFunc Y Y) : Prop :=
  ∀ x z, W.rank (W.next x (r z)) = W.rank (W.next x z)

/-- **A state of the model on a grid after a move**: from where and with which landing one came, and
the state where one is.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `x`: the state from which the move starts
* `y`: the landing

The result is a state of the finite model. -/
def arrive (x : S) (y : Y) : Option (S × Y) × S := (some (x, y), W.next x y)

open Classical in
/-- **The model on a grid.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `[Fintype A]`: finitely many own actions
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid

The result is a finite model: from each state one can go to finitely many states. -/
noncomputable def onGrid [Fintype A] [Fintype Ar] (r : SimpleFunc Y Y) :
    WayModel ℝ ℝ H A Ar (Option (S × Y) × S) where
  terminal p := decide (p.2 ∈ W.terminal)
  stateW p := p.1.elim 1 fun q =>
    if (W.vol q.1).real (r ⁻¹' {q.2}) = 0 then 1 else (W.vol q.1).real (r ⁻¹' {q.2})
  actW := W.actW
  ways _ p := ((Finset.univ ×ˢ r.range).filter fun y : Option A × Y =>
    W.rank (W.next p.2 y.2) < W.rank p.2 ∧ (W.vol p.2).real (r ⁻¹' {y.2}) ≠ 0).image fun y =>
      (y.1, W.arrive p.2 y.2)
  aimLaw h p y := if p.2 ∈ W.terminal then 0 else
    Finsupp.single 0 (y.2.1.elim 0 fun q => W.cellChance r h y.1 p.2 q.2)
  moveLaw p := ∑ b, W.robot p.2 b • ∑ y ∈ r.range,
    Finsupp.single (W.dur b p.2 y, W.arrive p.2 y) (∫ z in r ⁻¹' {y}, W.move b p.2 z ∂W.vol p.2)
  robotMenu _ := Finset.univ
  moveLawOf p b := ∑ y ∈ r.range,
    Finsupp.single (W.dur b p.2 y, W.arrive p.2 y) (∫ z in r ⁻¹' {y}, W.move b p.2 z ∂W.vol p.2)
  rank p := W.rank p.2

variable {W} [Fintype Ar]

/-! ## Chances in a cell -/

/-- The chance to land in a cell is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `h`, `a`, `x`, `y`: as in
  `cellChance`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state

The result is an inequality. -/
theorem cellChance_nonneg (hW : W.Fits) (r : SimpleFunc Y Y) (h : H) (a : Option A) (x : S)
    (y : Y) : 0 ≤ W.cellChance r h a x y :=
  Real.iSup_nonneg fun j => integral_nonneg fun z => hW.aim_nonneg h a j x z

/-- It is at most 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `h`, `a`, `x`, `y`: as in
  `cellChance`
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `hx`: the model goes on there

The result is an inequality. -/
theorem cellChance_le (hW : W.Fits) (r : SimpleFunc Y Y) (h : H) (a : Option A) {x : S}
    (hx : x ∉ W.terminal) (y : Y) : W.cellChance r h a x y ≤ 1 :=
  Real.iSup_le (fun j => (setIntegral_le_integral (hW.aim_int h a j x)
    (Filter.Eventually.of_forall fun z => hW.aim_nonneg h a j x z)).trans (hW.aim_le h a j x hx))
    zero_le_one

/-- Nobody can land in a cell that leads to a state whose rank is not lower.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `r`: the grid (implicit)
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `h`: the player
* `a`: the own action, or none
* `x`: the state (implicit)
* `y`, `hy`: the point of a cell; it does not lead to a lower rank
* `hx`: the model goes on there

The result is an equality. -/
theorem cellChance_eq_zero (hW : W.Fits) {r : SimpleFunc Y Y} (hr : W.Keeps r)
    [MeasurableSingletonClass Y] (h : H) (a : Option A) {x : S} {y : Y} (hx : x ∉ W.terminal)
    (hy : W.rank x ≤ W.rank (W.next x y)) : W.cellChance r h a x y = 0 := by
  have e : ∀ j, ∫ z in r ⁻¹' {y}, W.aim h a j x z ∂W.vol x = 0 := fun j =>
    setIntegral_eq_zero_of_forall_eq_zero fun z hz => hW.aim_rank h a j x hx z (by
      have hz' : r z = y := hz
      rw [← hr x z, hz']
      exact hy)
  rw [cellChance, funext e, Real.iSup_const_zero]

/-- Without aims no move leads to a cell whose rank is not lower.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `hW`, `r`, `hr`, `x`,
  `y`, `hx`, `hy`: as in `cellChance_eq_zero`
* `b`: the robot's action

The result is an equality. -/
theorem cellMove_eq_zero (hW : W.Fits) {r : SimpleFunc Y Y} (hr : W.Keeps r) (b : Ar) {x : S}
    {y : Y} (hx : x ∉ W.terminal) (hy : W.rank x ≤ W.rank (W.next x y)) :
    ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun z hz => hW.move_rank b x hx z (by
    have hz' : r z = y := hz
    rw [← hr x z, hz']
    exact hy)

/-- The chances to land in the cells add up to 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`,
  `[MeasurableSingletonClass Y]`, `hW`, `r`, `x`, `hx`: as in `cellChance_eq_zero`
* `b`: the robot's action

The result is an equality. -/
theorem sum_cellMove [MeasurableSingletonClass Y] (hW : W.Fits) (r : SimpleFunc Y Y) (b : Ar)
    {x : S} (hx : x ∉ W.terminal) :
    ∑ y ∈ r.range, ∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x = 1 := by
  have e := sum_grid_mul r (hW.move_int b x) fun _ => 1
  simp only [mul_one] at e
  rw [← e, hW.move_prob b x hx]

/-! ## The finite model is sound -/

variable [Fintype A]

omit [MeasurableSpace Y] [Fintype A] [Fintype Ar] in
/-- The mean over a law with one value.

* `α`: the outcomes (implicit)
* `a`, `c`: the outcome and its weight
* `f`: the function

The result is an equality. -/
theorem expect_single_real {α : Type} (a : α) (c : ℝ) (f : α → ℝ) :
    Meas.expect (Finsupp.single a c) f = c * f a := by
  rw [Meas.expect, Finsupp.sum_single_index (by rw [zero_smul]), smul_eq_mul]

/-- The model on a grid ends at the same states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`
* `p`: the state on the grid: the state itself, and from where and with which landing one came there
  (implicit)

The result is an equivalence. -/
theorem onGrid_terminal_true {W : WideModel H A Ar J S Y} {r : SimpleFunc Y Y}
    {p : Option (S × Y) × S} : (W.onGrid r).terminal p = true ↔ p.2 ∈ W.terminal := by
  classical exact decide_eq_true_iff

/-- The model on a grid goes on at the same states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`
* `p`: the state on the grid: the state itself, and from where and with which landing one came there
  (implicit)

The result is an equivalence. -/
theorem onGrid_terminal_false {W : WideModel H A Ar J S Y} {r : SimpleFunc Y Y}
    {p : Option (S × Y) × S} : (W.onGrid r).terminal p = false ↔ p.2 ∉ W.terminal := by
  classical exact decide_eq_false_iff_not

/-- Every way of the model on a grid leads to a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`

The result is the rank law. -/
theorem onGrid_rankLaw (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y) :
    (W.onGrid r).RankLaw := fun _ _ _ _ hy => by
  classical
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  exact (Finset.mem_filter.1 hq).2.1

/-- The mean after an action of the robot is a sum over the cells.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`
* `p`: the state on the grid: the state itself, and from where and with which landing one came there
* `b`: the robot's action
* `f`: a function of the wait and the landing

The result is an equality. -/
theorem expect_moveLawOf (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y)
    (p : Option (S × Y) × S) (b : Ar) (f : ℝ × (Option (S × Y) × S) → ℝ) :
    Meas.expect ((W.onGrid r).moveLawOf p b) f = ∑ y ∈ r.range,
      (∫ z in r ⁻¹' {y}, W.move b p.2 z ∂W.vol p.2) * f (W.dur b p.2 y, W.arrive p.2 y) := by
  show Meas.expect (∑ y ∈ r.range, Finsupp.single (W.dur b p.2 y, W.arrive p.2 y) _) f = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun y _ => expect_single_real _ _ _

/-- The mean over a move is the mean over what the robot is expected to do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`
* `p`: the state on the grid: the state itself, and from where and with which landing one came there
* `f`: a function of the wait and the landing

The result is an equality. -/
theorem expect_moveLaw (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y)
    (p : Option (S × Y) × S) (f : ℝ × (Option (S × Y) × S) → ℝ) :
    Meas.expect ((W.onGrid r).moveLaw p) f =
      ∑ b, W.robot p.2 b * Meas.expect ((W.onGrid r).moveLawOf p b) f := by
  show Meas.expect (∑ b, W.robot p.2 b • (W.onGrid r).moveLawOf p b) f = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Meas.expect_smul, smul_eq_mul]

/-- The law of the next state on a grid is a probability.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`,
  `[MeasurableSingletonClass Y]`, `hW`, `r`: as in `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `p`, `hx`: the state on the grid; the model goes on there
* `b`: the robot's action

The result says that the law is a probability. -/
theorem onGrid_moveOf_prob [MeasurableSingletonClass Y] (hW : W.Fits) (r : SimpleFunc Y Y)
    {p : Option (S × Y) × S} (hx : p.2 ∉ W.terminal) (b : Ar) :
    Meas.IsProb ((W.onGrid r).moveLawOf p b) := by
  classical
  have h0 : ∀ y, 0 ≤ ∫ z in r ⁻¹' {y}, W.move b p.2 z ∂W.vol p.2 := fun y =>
    integral_nonneg fun z => hW.move_nonneg b p.2 z
  refine ⟨fun d => ?_, ?_⟩
  · show 0 ≤ (∑ y ∈ r.range, Finsupp.single (W.dur b p.2 y, W.arrive p.2 y) _) d
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun y _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    · exact h0 y
    · exact le_rfl
  · rw [Meas.mass_eq_expect, expect_moveLawOf]
    simpa only [mul_one] using sum_cellMove hW r b hx

/-- **The model on a grid is sound.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[MeasurableSingletonClass Y]`, `hW`,
  `r`: as in `cellChance_eq_zero`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype A]`: finitely many own actions

The result says that the data are sound. -/
theorem onGrid_sound [MeasurableSingletonClass Y] [Nonempty Ar] (hW : W.Fits)
    (r : SimpleFunc Y Y) : (W.onGrid r).Sound where
  stateW_pos p := by
    obtain ⟨_ | q, x⟩ := p
    · exact one_pos
    · show 0 < if (W.vol q.1).real (r ⁻¹' {q.2}) = 0 then 1 else (W.vol q.1).real (r ⁻¹' {q.2})
      split_ifs with h
      · exact one_pos
      · exact lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  actW_pos := hW.actW_pos
  aim_sub h p y := by
    classical
    show Meas.IsSubProb (if p.2 ∈ W.terminal then 0 else Finsupp.single 0 _)
    split_ifs with hx
    · exact ⟨fun _ => le_rfl, by rw [Meas.mass_eq_expect, Meas.expect_zero]; exact zero_le_one⟩
    · have h1 : 0 ≤ y.2.1.elim 0 (fun q => W.cellChance r h y.1 p.2 q.2) ∧
          y.2.1.elim 0 (fun q => W.cellChance r h y.1 p.2 q.2) ≤ 1 := by
        rcases y.2.1 with _ | q
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨cellChance_nonneg hW r h y.1 p.2 q.2, cellChance_le hW r h y.1 hx q.2⟩
      refine ⟨fun d => ?_, ?_⟩
      · rw [Finsupp.single_apply]
        split_ifs
        · exact h1.1
        · exact le_rfl
      · rw [Meas.mass_eq_expect, expect_single_real, mul_one]
        exact h1.2
  move_prob p hx := by
    have hx' : p.2 ∉ W.terminal := onGrid_terminal_false.1 hx
    refine ⟨fun d => ?_, ?_⟩
    · show 0 ≤ (∑ b, W.robot p.2 b • (W.onGrid r).moveLawOf p b) d
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hW.robot_nonneg p.2 b)
        ((onGrid_moveOf_prob hW r hx' b).1 d)
    · rw [Meas.mass_eq_expect, expect_moveLaw]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans (hW.robot_sum p.2)
      rw [← Meas.mass_eq_expect, (onGrid_moveOf_prob hW r hx' b).2, mul_one]
  menu_nonempty _ _ := Finset.univ_nonempty
  moveOf_prob _ hx b _ := onGrid_moveOf_prob hW r (onGrid_terminal_false.1 hx) b

/-- Without aims every move of the model on a grid lowers the rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `hW`, `r`, `hr`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `p`, `hx`: the state on the grid; the model on the grid goes on there
* `d`: the wait and the landing

The result is an equality. -/
theorem onGrid_flow (hW : W.Fits) {r : SimpleFunc Y Y} (hr : W.Keeps r) (p : Option (S × Y) × S)
    (hx : (W.onGrid r).terminal p = false) :
    ∀ d ∈ ((W.onGrid r).moveLaw p).support, W.rank d.2.2 < W.rank p.2 := by
  classical
  intro d hd
  by_contra hlt
  refine Finsupp.mem_support_iff.1 hd ?_
  show (∑ b, W.robot p.2 b • ∑ y ∈ r.range,
    Finsupp.single (W.dur b p.2 y, W.arrive p.2 y) _) d = 0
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

/-! ## The count -/

/-- **What a cell adds to the count, per volume**: `∑_a (Ψ_h(a)/p₀)^(1−ζ) (chance/volume)^ζ`, for
the cell of the landing `z`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `r`, `h`, `x`: as in `cellChance`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `z`: a landing

The result is a real. -/
noncomputable def gridDens (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (h : H) (x : S) (z : Y) : ℝ :=
  ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
    (W.cellChance r h a x (r z) / (W.vol x).real (r ⁻¹' {r z})) ^ m.ζ

/-- The hierarchy that has the model on a grid as its only model.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `r`: as
  in `onGrid`

The result is a hierarchy. -/
noncomputable abbrev gridHier (W : WideModel H A Ar J S Y) (r : SimpleFunc Y Y) :
    Hierarchy ℝ ℝ H A Ar Unit fun _ => Option (S × Y) × S :=
  Hierarchy.single (W.onGrid r) W.humans

omit [MeasurableSpace Y] in
/-- The situation of the model on a grid if one starts at the state `x`.

* `S`: the states (implicit)
* `Y`: the landings (implicit)
* `x`: the state

The result is a situation of the finite hierarchy. -/
abbrev gridAt (x : S) : Sit Unit fun _ => Option (S × Y) × S := [⟨(), (none, x)⟩]

omit [MeasurableSpace Y] in
/-- The counts where the model ends, read at the situations of the model on a grid.

* `H`: the persons (implicit)
* `S`: the states (implicit)
* `Y`: the landings (implicit)
* `Vbar`: the counts where the model ends

The result is a real for each player and each situation of the finite hierarchy. -/
def gridBar (Vbar : H → S → ℝ) : H → Sit Unit (fun _ => Option (S × Y) × S) → ℝ :=
  Hierarchy.singleBar fun h p => Vbar h p.2

omit [MeasurableSpace Y] in
/-- The values of `V_L` where the model ends, read at the situations of the model on a grid.

* `S`: the states (implicit)
* `Y`: the landings (implicit)
* `VLbar`: the numbers of long-term power where the model ends

The result is a real for each situation of the finite hierarchy. -/
def gridBarL (VLbar : S → ℝ) : Sit Unit (fun _ => Option (S × Y) × S) → ℝ :=
  Hierarchy.singleBar (fun (_ : Unit) p => VLbar p.2) ()

/-- **The count of the model on a grid** at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `W`, `r`, `h`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends

The result is a real, the metric of `CompoundMetric.lean`. -/
noncomputable def gridV (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (h : H) (x : S) : ℝ :=
  (W.gridHier r).metricV m (gridBar Vbar) h (gridAt x)

/-- The count does not depend on how one came to a state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `W`, `r`, `h`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `o`: from where and with which landing one came there, or none

The result is an equality. -/
theorem gridV_any (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (h : H) (o : Option (S × Y)) (x : S) :
    (W.gridHier r).metricV m (gridBar Vbar) h [⟨(), (o, x)⟩] = W.gridV m r Vbar h x := by
  by_cases hx : x ∈ W.terminal
  · exact ((W.gridHier r).count_edge _ _ _ (gridBar Vbar) h
      (Hierarchy.single_hand_one _ _ ⟨(), (o, x)⟩) (onGrid_terminal_true.2 hx)).trans
        ((W.gridHier r).count_edge _ _ _ (gridBar Vbar) h
          (Hierarchy.single_hand_one _ _ ⟨(), (none, x)⟩) (onGrid_terminal_true.2 hx)).symm
  · exact ((W.gridHier r).count_move (Hierarchy.single_handLaw _ _)
      (Hierarchy.single_wayLaw (onGrid_rankLaw W r) _) (termReal m.ζ) m.p₀ (expFactor m.ωH)
      (gridBar Vbar) h (Hierarchy.single_hand_one _ _ ⟨(), (o, x)⟩)
      (onGrid_terminal_false.2 hx)).trans
        ((W.gridHier r).count_move (Hierarchy.single_handLaw _ _)
          (Hierarchy.single_wayLaw (onGrid_rankLaw W r) _) (termReal m.ζ) m.p₀ (expFactor m.ωH)
          (gridBar Vbar) h (Hierarchy.single_hand_one _ _ ⟨(), (none, x)⟩)
          (onGrid_terminal_false.2 hx)).symm

/-- Where the model ends its count is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `W`, `r`, `h`, `x`: as in
  `cellChance_eq_zero`
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `hx`: the model ends there

The result is an equality. -/
theorem gridV_end (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (h : H) {x : S} (hx : x ∈ W.terminal) :
    W.gridV m r Vbar h x = Vbar h x :=
  (W.gridHier r).count_edge _ _ _ (gridBar Vbar) h
    (Hierarchy.single_hand_one _ _ ⟨(), (none, x)⟩) (onGrid_terminal_true.2 hx)

/-- **The count of the model on a grid is 1 plus an integral over the landing**, with an integrand
that is constant on each cell.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `hW`: the conditions at each state
* `m`: the parameters of the metric (implicit)
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `r`: the grid (implicit)
* `hr`: the grid keeps the rank: a landing and the point of its cell lead to states with the same
  rank
* `Vbar`: the counts where the model ends
* `h`: the player
* `x`: the state (implicit)
* `hx`: the model goes on there

The result is an equality. -/
theorem gridV_move [MeasurableSingletonClass Y] (hW : W.Fits) {m : MetricPar} (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) {r : SimpleFunc Y Y} (hr : W.Keeps r) (Vbar : H → S → ℝ)
    (h : H) {x : S} (hx : x ∉ W.terminal) : W.gridV m r Vbar h x =
      1 + ∫ z, W.gridDens m r h x z * W.gridV m r Vbar h (W.next x (r z)) ∂W.vol x := by
  classical
  have := hW.vol_fin x
  have e := (W.gridHier r).count_move (Hierarchy.single_handLaw _ _)
    (Hierarchy.single_wayLaw (onGrid_rankLaw W r) _) (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (gridBar Vbar) h (Hierarchy.single_hand_one _ _ ⟨(), (none, x)⟩)
    (onGrid_terminal_false.2 hx)
  refine e.trans (congrArg (1 + ·) ?_)
  -- both sides as sums over the cells
  refine Eq.trans ?_ (sum_grid (vol := W.vol x) r fun y =>
    (∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
      (W.cellChance r h a x y / (W.vol x).real (r ⁻¹' {y})) ^ m.ζ) *
        W.gridV m r Vbar h (W.next x y)).symm
  show ∑ y ∈ ((Finset.univ ×ˢ r.range).filter fun y : Option A × Y =>
    W.rank (W.next x y.2) < W.rank x ∧ (W.vol x).real (r ⁻¹' {y.2}) ≠ 0).image
      fun y => (y.1, W.arrive x y.2), _ = _
  rw [Finset.sum_image fun y _ y' _ e => by
    have e1 := congrArg Prod.fst e
    have e2 : some (x, y.2) = some (x, y'.2) :=
      congrArg (fun q : Option A × (Option (S × Y) × S) => q.2.1) e
    have e3 : (x, y.2) = (x, y'.2) := Option.some.inj e2
    have e4 : y.2 = y'.2 := (Prod.mk.inj e3).2
    exact Prod.ext e1 e4]
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set v := (W.vol x).real (r ⁻¹' {y}) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  by_cases hv1 : v = 0
  · rw [ite_eq_right fun h => h.2 hv1, hv1, zero_mul]
  by_cases hy : W.rank (W.next x y) < W.rank x
  · rw [ite_eq_left ⟨hy, hv1⟩]
    have hvp : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hv1)
    have hq : 0 ≤ W.cellChance r h a x y := cellChance_nonneg hW r h a x y
    have hc : 0 < a.elim 1 (W.actW h) := by
      cases a with
      | none => exact one_pos
      | some a => exact hW.actW_pos h a
    have e1 : (W.onGrid r).wayTerm (termReal m.ζ) m.p₀ (expFactor m.ωH) h (none, x)
        (a, W.arrive x y) =
          (a.elim 1 (W.actW h) * v / m.p₀) ^ (1 - m.ζ) * W.cellChance r h a x y ^ m.ζ := by
      have e2 : (W.onGrid r).aimQ (expFactor m.ωH) h (none, x) (a, W.arrive x y) =
          W.cellChance r h a x y := by
        show Meas.expect (if x ∈ W.terminal then 0 else Finsupp.single 0 _) _ = _
        rw [ite_eq_right hx, expect_single_real, expFactor, mul_zero, neg_zero, Real.exp_zero,
          mul_one]
        rfl
      have e3 : (W.onGrid r).wayW h (a, W.arrive x y) = a.elim 1 (W.actW h) * v := by
        show a.elim 1 (W.actW h) * (if v = 0 then 1 else v) = _
        rw [ite_eq_right hv1]
      rw [WayModel.wayTerm, e2, e3, termReal]
    have e4 : (a.elim 1 (W.actW h) * v / m.p₀) ^ (1 - m.ζ) * W.cellChance r h a x y ^ m.ζ =
        v * ((a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) * (W.cellChance r h a x y / v) ^ m.ζ) := by
      rw [mul_div_right_comm, Real.mul_rpow (div_pos hc hp).le hv0, Real.div_rpow hq hv0,
        Real.rpow_sub hvp, Real.rpow_one]
      have := (Real.rpow_pos_of_pos hvp m.ζ).ne'
      field_simp
    show (W.onGrid r).wayTerm _ _ _ h (none, x) (a, W.arrive x y) *
      (W.gridHier r).metricV m (gridBar Vbar) h [⟨(), (some (x, y), W.next x y)⟩] = _
    rw [gridV_any, e1, e4]
    ring
  · rw [ite_eq_right fun h => hy h.1, cellChance_eq_zero hW hr h a hx (not_lt.1 hy), zero_div,
      Real.zero_rpow hζ.ne', mul_zero, zero_mul, mul_zero]

/-! ## Long-term power -/

variable [Fintype H]

/-- **The count of powerlessness of the model on a grid** at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `m`,
  `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends

The result is a real, the metric of `CompoundMetric.lean`. -/
noncomputable def gridVL (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) : ℝ :=
  (W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar) (gridAt x)

/-- Where the model ends `V_L` is the given number.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `m`,
  `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `hx`: the model ends there

The result is an equality. -/
theorem gridVL_end (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S} (hx : x ∈ W.terminal) :
    W.gridVL m r Vbar VLbar x = VLbar x :=
  (W.gridHier r).lowCount_edge _ _ _ _ (Hierarchy.single_hand_one _ _ ⟨(), (none, x)⟩)
    (onGrid_terminal_true.2 hx)

/-- The lack of power `2^(−η P)` on a grid, at the state `x`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `m`,
  `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players

The result is a real. -/
noncomputable def gridLow (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (x : S) : ℝ :=
  (W.gridHier r).metricLow m (gridBar Vbar) (gridAt x)

/-- The lack of power does not depend on how one came to a state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype A]`, `W`, `m`,
  `r`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `o`: from where and with which landing one came there, or none

The result is an equality. -/
theorem gridLow_any (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (o : Option (S × Y)) (x : S) :
    (W.gridHier r).metricLow m (gridBar Vbar) [⟨(), (o, x)⟩] = W.gridLow m r Vbar x := by
  simp only [gridLow, Hierarchy.metricLow, Hierarchy.metricP, Hierarchy.metricI, gridV_any]

/-- **What an action of the robot leads to on a grid, the present stay included**, as an integral.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `low`: the lack of power during the stay
* `u`: the numbers of the next states
* `b`: the robot's action
* `x`: the state from which the move starts

The result is a real. -/
noncomputable def gridStay (W : WideModel H A Ar J S Y) (m : MetricPar) (r : SimpleFunc Y Y)
    (low : ℝ) (u : S → ℝ) (b : Ar) (x : S) : ℝ :=
  ∫ z, W.move b x z * (stayExp m.ωr (W.dur b x (r z)) * low +
    expFactor m.ωr (W.dur b x (r z)) * u (W.next x (r z))) ∂W.vol x

omit [Fintype H] [Fintype A] in
/-- The mean over the cells is an integral.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`,
  `[MeasurableSingletonClass Y]`, `hW`, `m`, `r`, `x`: as in `gridV_move`
* `low`: the lack of power during the stay
* `u`: a function of the points of the grid
* `b`: the robot's action

The result is an equality. -/
theorem sum_cells_stay [MeasurableSingletonClass Y] (hW : W.Fits) (m : MetricPar)
    (r : SimpleFunc Y Y) (low : ℝ) (u : S → ℝ) (b : Ar) (x : S) :
    ∑ y ∈ r.range, (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x) *
      (low * stayExp m.ωr (W.dur b x y) + expFactor m.ωr (W.dur b x y) * u (W.next x y)) =
        W.gridStay m r low u b x := by
  rw [gridStay, sum_grid_mul r (hW.move_int b x) fun y =>
    stayExp m.ωr (W.dur b x y) * low + expFactor m.ωr (W.dur b x y) * u (W.next x y)]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm low]

/-- One step of long-term power on a grid, as a sum over the cells.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[Fintype A]`, `hW`,
  `m`, `r`, `hr`, `Vbar`, `x`, `hx`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `o`: from where and with which landing one came there, or none

The result is an equality. -/
theorem gridVL_sum (hW : W.Fits) (m : MetricPar) {r : SimpleFunc Y Y} (hr : W.Keeps r)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (o : Option (S × Y)) {x : S} (hx : x ∉ W.terminal) :
    (W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar) [⟨(), (o, x)⟩] =
      ∑ b, W.robot x b * ∑ y ∈ r.range, (∫ z in r ⁻¹' {y}, W.move b x z ∂W.vol x) *
        (W.gridLow m r Vbar x * stayExp m.ωr (W.dur b x y) + expFactor m.ωr (W.dur b x y) *
          (W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar) [⟨(), W.arrive x y⟩]) := by
  have e := (W.gridHier r).lowCount_move (Hierarchy.single_handLaw _ _)
    (Hierarchy.single_flowLaw (onGrid_flow hW hr) _) ((W.gridHier r).metricLow m
      (gridBar Vbar)) (stayExp m.ωr) (expFactor m.ωr) (gridBarL VLbar)
    (Hierarchy.single_hand_one _ _ ⟨(), (o, x)⟩) (onGrid_terminal_false.2 hx)
  refine e.trans ((expect_moveLaw W r (o, x) _).trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [expect_moveLawOf]
  simp only [gridLow_any]
  rfl

/-- `V_L` does not depend on how one came to a state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[Fintype A]`, `hW`,
  `m`, `r`, `hr`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `o`: from where and with which landing one came there, or none

The result is an equality. -/
theorem gridVL_any (hW : W.Fits) (m : MetricPar) {r : SimpleFunc Y Y} (hr : W.Keeps r)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (o : Option (S × Y)) (x : S) :
    (W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar) [⟨(), (o, x)⟩] =
      W.gridVL m r Vbar VLbar x := by
  by_cases hx : x ∈ W.terminal
  · exact ((W.gridHier r).lowCount_edge _ _ _ _ (Hierarchy.single_hand_one _ _ ⟨(), (o, x)⟩)
      (onGrid_terminal_true.2 hx)).trans (gridVL_end W m r Vbar VLbar hx).symm
  · exact (gridVL_sum hW m hr Vbar VLbar o hx).trans (gridVL_sum hW m hr Vbar VLbar none hx).symm

/-- **`V_L` of the model on a grid** is the mean over what the robot is expected to do, with
integrals over the landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[Fintype A]`,
  `[MeasurableSingletonClass Y]`, `hW`, `m`, `r`, `hr`, `Vbar`, `x`, `hx`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends

The result is an equality. -/
theorem gridVL_move [MeasurableSingletonClass Y] (hW : W.Fits) (m : MetricPar)
    {r : SimpleFunc Y Y} (hr : W.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S}
    (hx : x ∉ W.terminal) : W.gridVL m r Vbar VLbar x =
      ∑ b, W.robot x b * W.gridStay m r (W.gridLow m r Vbar x) (W.gridVL m r Vbar VLbar) b x := by
  refine (gridVL_sum hW m hr Vbar VLbar none hx).trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [← sum_cells_stay hW]
  exact congrArg (W.robot x b * ·) (Finset.sum_congr rfl fun y _ => by
    rw [arrive, gridVL_any hW m hr])

/-- What the robot's action leads to, counted from the next state on: the library's formula on a
grid is an integral.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[Fintype A]`,
  `[MeasurableSingletonClass Y]`, `hW`, `m`, `r`, `hr`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is an equality. -/
theorem gridAfter_eq [MeasurableSingletonClass Y] (hW : W.Fits) (m : MetricPar)
    {r : SimpleFunc Y Y} (hr : W.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (b : Ar) (x : S) :
    (W.gridHier r).afterLow ((W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar)) b
      (gridAt x) = ∫ z, W.move b x z * W.gridVL m r Vbar VLbar (W.next x (r z)) ∂W.vol x := by
  rw [sum_grid_mul r (hW.move_int b x) fun y => W.gridVL m r Vbar VLbar (W.next x y)]
  refine (expect_moveLawOf W r (none, x) b _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Hierarchy.settle_none _ (Hierarchy.single_hand_one _ _ ⟨(), W.arrive x y⟩),
    Meas.expect_pure, arrive, gridVL_any hW m hr]

/-- What the robot's action leads to, the present stay included: the library's formula on a grid is
an integral.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `W`, `[Fintype Ar]`, `[Fintype A]`,
  `[MeasurableSingletonClass Y]`, `hW`, `m`, `r`, `hr`, `Vbar`, `x`: as in `gridV_move`
* `[Fintype H]`: finitely many players
* `VLbar`: the numbers of long-term power where the model ends
* `b`: the robot's action

The result is an equality. -/
theorem gridAct_eq [MeasurableSingletonClass Y] (hW : W.Fits) (m : MetricPar)
    {r : SimpleFunc Y Y} (hr : W.Keeps r) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (b : Ar) (x : S) :
    (W.gridHier r).actLow ((W.gridHier r).metricLow m (gridBar Vbar)) (stayExp m.ωr)
      (expFactor m.ωr) ((W.gridHier r).metricVL m (gridBar Vbar) (gridBarL VLbar)) b (gridAt x) =
        W.gridStay m r (W.gridLow m r Vbar x) (W.gridVL m r Vbar VLbar) b x := by
  rw [← sum_cells_stay hW]
  refine (expect_moveLawOf W r (none, x) b _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Hierarchy.settle_none _ (Hierarchy.single_hand_one _ _ ⟨(), W.arrive x y⟩),
    Meas.expect_pure, arrive, gridVL_any hW m hr]
  rfl

end WideModel

end SafeAgents

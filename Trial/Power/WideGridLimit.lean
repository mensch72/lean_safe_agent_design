import Trial.Power.GridDens
import Trial.Power.WideGrid

/-!
# On ever finer grids the power of people tends to that of the continuum

`WideModel.lean` defines the metric for a model whose states fill a continuum, and `WideGrid.lean`
the finite model that has one state per cell of a grid. Here the cells get smaller and smaller. The
states form a compact metric space, and chances have continuous densities (`WideModel.Ok`).

* `tendsto_gridV`: the counts `V_h` on the grids tend to the count of the continuum, uniformly in
  the state.
* `tendsto_gridI`, `tendsto_gridP`, `tendsto_gridLow`: so do the powers `I_h`, the power of all `P`
  and the lack of power `2^(−η P)`.

`GridDens.lean` has the main step: what a small cell adds per volume. How far off a given grid is:
`WideError.lean`.

So here a coarse description is not a lower bound, and nothing grows with the number of cells: it is
an approximation. The reason is that nobody can aim at a point: the chance to land in a small cell
falls with its volume.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

/-- Enough steps from any start reach the solution that reads lower ranks only.

* `X`, `β`: the states and the values (implicit)
* `rank`: the rank (implicit)
* `F`, `h`: the step; it reads lower ranks only
* `v`, `hv`: the solution
* `u`: any start
* `k`: the number of steps
* `x`: a state with a rank below `k`

The result is an equality. -/
theorem iterate_eq_of_rankLocal {X β : Type} {rank : X → ℕ} {F : X → (X → β) → β}
    (h : RankLocal rank F) {v : X → β} (hv : ∀ x, v x = F x v) (u : X → β) :
    ∀ (k : ℕ) (x : X), rank x < k → ((fun (u : X → β) x => F x u)^[k] u) x = v x := by
  intro k
  induction k with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', hv x]
    exact h x _ _ fun y hy => ih y (by omega)

/-- **Solutions tend to the solution** if one step carries uniform limits over, and all steps read
lower ranks only.

* `X`: the states (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `rank`: the rank (implicit)
* `K`, `hK`: a bound of the ranks
* `F`, `Fn`: one step in the limit, and one step at each index (implicit)
* `hl`, `hln`: the steps read lower ranks only
* `v`, `hv`: the solution
* `vn`, `hvn`: the solutions at each index
* `C`, `hC`: a class of functions; the step in the limit does not lead out of it
* `hF`: one step carries uniform limits over
* `u`, `hu`: the start; it lies in the class

The result says that the solution lies in the class, and gives a uniform limit. -/
theorem tendstoUniformly_solution {X ι : Type} {l : Filter ι} {rank : X → ℕ} {K : ℕ}
    (hK : ∀ x, rank x < K) {F : X → (X → ℝ) → ℝ} {Fn : ι → X → (X → ℝ) → ℝ}
    (hl : RankLocal rank F) (hln : ∀ᶠ n in l, RankLocal rank (Fn n)) {v : X → ℝ}
    (hv : ∀ x, v x = F x v) {vn : ι → X → ℝ} (hvn : ∀ᶠ n in l, ∀ x, vn n x = Fn n x (vn n))
    {C : (X → ℝ) → Prop} (hC : ∀ u, C u → C fun x => F x u)
    (hF : ∀ u (un : ι → X → ℝ), C u → TendstoUniformly un u l →
      TendstoUniformly (fun n x => Fn n x (un n)) (fun x => F x u) l)
    {u : X → ℝ} (hu : C u) : C v ∧ TendstoUniformly vn v l := by
  obtain ⟨h1, h2⟩ := tendstoUniformly_iterate (F := fun u x => F x u)
    (Fn := fun n u x => Fn n x u) hC hF hu K
  have e : (fun (u : X → ℝ) x => F x u)^[K] u = v :=
    funext fun x => iterate_eq_of_rankLocal hl hv u K x (hK x)
  rw [e] at h1 h2
  refine ⟨h1, tendstoUniformly_congr_real h2 ?_⟩
  filter_upwards [hln, hvn] with n hn hvn
  exact fun x => iterate_eq_of_rankLocal hn hvn u K x (hK x)

namespace WideModel

variable {H A Ar J S : Type} [MeasurableSpace S] {W : WideModel H A Ar J S} [Fintype Ar]
  [TopologicalSpace J]

section Rank

variable [TopologicalSpace S]

/-- On a compact space the ranks are bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `[CompactSpace S]`: the space of the states is compact
* `hW`: the conditions on the data

The result is a bound. -/
theorem exists_rank_lt [CompactSpace S] (hW : W.Ok) : ∃ K, ∀ x, W.rank x < K := by
  obtain ⟨K, hK⟩ := (isCompact_range hW.rank_cont).bddAbove
  exact ⟨K + 1, fun x => Nat.lt_succ_of_le (hK (mem_range_self x))⟩

end Rank

variable [PseudoMetricSpace S] [CompactSpace S] {ι : Type} {l : Filter ι}
  {r : ι → SimpleFunc S S} {m : MetricPar}

/-- Cells that are small enough do not mix states of different ranks.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`: as in `exists_rank_lt`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `hr`: the grids become ever finer

The result holds for all indices that are far enough. -/
theorem eventually_rank_eq (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l) :
    ∀ᶠ n in l, ∀ z, W.rank (r n z) = W.rank z := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hW.rank_cont) 1 one_pos
  filter_upwards [Metric.tendstoUniformly_iff.1 hr δ hδ] with n hn z
  have h1 := h (hn z)
  by_contra hne
  exact absurd h1 (not_lt.2 (Nat.pairwise_one_le_dist (Ne.symm hne)))

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] in
/-- The greatest chance per volume is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `hW`: the conditions at each state
* `h`: the player
* `a`: the own action, or none
* `x`: the state
* `y`: the landing

The result is an inequality. -/
theorem reach_nonneg (hW : W.Fits) (h : H) (a : Option A) (x y : S) : 0 ≤ W.reach h a x y :=
  Real.iSup_nonneg fun j => hW.aim_nonneg h a j x y

variable [Fintype A]

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] [Fintype A] in
/-- The weight of an own action is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `hW`, `h`, `a`: as in
  `reach_nonneg`
* `m`: the parameters of the metric (implicit)
* `hp`: the reference chance `p₀` is positive

The result is an inequality. -/
theorem weight_nonneg (hW : W.Fits) (hp : 0 < m.p₀) (h : H) (a : Option A) :
    0 ≤ (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) :=
  Real.rpow_nonneg (div_nonneg (by
    cases a with
    | none => exact zero_le_one
    | some a => exact (hW.actW_pos h a).le) hp.le) _

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] in
/-- What a landing adds per volume is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hW`: the conditions at each state
* `hp`: the reference chance `p₀` is positive
* `h`: the player
* `x`: the state
* `y`: the landing

The result is an inequality. -/
theorem countDens_nonneg (hW : W.Fits) (hp : 0 < m.p₀) (h : H) (x y : S) :
    0 ≤ W.countDens m h x y :=
  Finset.sum_nonneg fun a _ => mul_nonneg (weight_nonneg hW hp h a)
    (Real.rpow_nonneg (reach_nonneg hW h a x y) _)

omit [CompactSpace S] in
/-- What a landing adds per volume is continuous in the state and the landing.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[TopologicalSpace J]`: nearness of ways to aim
* `[PseudoMetricSpace S]`: the distances between states
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `h`: the player

The result is a continuity. -/
theorem continuous_countDens [CompactSpace J] (hW : W.Ok) (hζ : 0 < m.ζ) (h : H) :
    Continuous fun p : S × S => W.countDens m h p.1 p.2 :=
  continuous_dens (fun a => hW.aim_cont h a) _ hζ.le

/-- It is bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `m`,
  `[Fintype A]`, `[CompactSpace J]`, `hW`, `hζ`, `h`: as in `continuous_countDens`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a bound. -/
theorem exists_countDens_le [CompactSpace J] (hW : W.Ok) (hζ : 0 < m.ζ) (h : H) :
    ∃ B, ∀ x y, |W.countDens m h x y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_countDens (m := m) hW hζ h).continuousOn
  exact ⟨B, fun x y => hB (x, y) (mem_univ _)⟩

/-- **What a small cell adds per volume is nearly what its points add.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `m`,
  `[Fintype A]`, `[CompactSpace J]`, `hW`, `hζ`, `h`: as in `continuous_countDens`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `hp`: the reference chance `p₀` is positive
* `hr`: the grids become ever finer
* `ε`, `hε`: the error that is allowed

The result holds for all states and almost all landings, for all indices that are far enough. -/
theorem eventually_gridDens [CompactSpace J] [Nonempty J] [BorelSpace S]
    [MeasurableSingletonClass S] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) (h : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x, ∀ᵐ z ∂W.vol, |W.gridDens m (r n) h x z - W.countDens m h x z| ≤ ε :=
  have := hW.vol_fin
  eventually_dens (fun a => hW.aim_cont h a) (fun a => hW.aim_nonneg h a)
    (weight_nonneg hW.fits hp h) hζ hr hε

/-! ## The counts -/

open Classical in
/-- One step of the count on a grid, written with an integral.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`: finitely many own actions
* `W`: the model
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `r`: the grid
* `h`: the player
* `x`: the state
* `u`: the counts at the next states

The result is a real. -/
noncomputable def gridStep (W : WideModel H A Ar J S) (m : MetricPar) (Vbar : H → S → ℝ)
    (r : SimpleFunc S S) (h : H) (x : S) (u : S → ℝ) : ℝ :=
  if x ∈ W.terminal then Vbar h x else 1 + ∫ z, W.gridDens m r h x z * u (r z) ∂W.vol

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] in
/-- A cell whose rank is not lower adds nothing.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `hW`, `h`, `x`: as in `reach_nonneg`
* `[Fintype Ar]`: as in `WideModel.Fits`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hζ`: `ζ` is positive
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `z`: a state in the cell (implicit)
* `hx`: the model goes on there
* `hz`: the rank of the cell's point is not lower

The result is an equality. -/
theorem gridDens_eq_zero [MeasurableSingletonClass S] (hW : W.Fits) (hζ : 0 < m.ζ)
    {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (h : H) {x z : S}
    (hx : x ∉ W.terminal) (hz : W.rank x ≤ W.rank (r z)) : W.gridDens m r h x z = 0 :=
  Finset.sum_eq_zero fun a _ => by
    rw [cellChance_eq_zero hW hr h a hx hz, zero_div, Real.zero_rpow hζ.ne', mul_zero]

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] in
/-- One step on a grid reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`: as in `WideModel.Fits`
* `W`: the model (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions at each state
* `hζ`: `ζ` is positive
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `Vbar`: the counts where the model ends
* `h`: the player

The result is that the step reads lower ranks only. -/
theorem gridStep_local [MeasurableSingletonClass S] (hW : W.Fits) (hζ : 0 < m.ζ)
    {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ) (h : H) :
    RankLocal W.rank (W.gridStep m Vbar r h) := fun x v v' hv => by
  unfold gridStep
  split_ifs with hx
  · rfl
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show W.gridDens m r h x z * v (r z) = W.gridDens m r h x z * v' (r z)
    rcases lt_or_ge (W.rank (r z)) (W.rank x) with hz | hz
    · rw [hv _ hz]
    · rw [gridDens_eq_zero hW hζ hr h hx hz, zero_mul, zero_mul]

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] in
/-- The count on a grid meets its equation.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `m`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `r`, `hr`, `Vbar`, `h`: as in `gridStep_local`
* `[Fintype Ar]`: as in `WideModel.Fits`
* `hp`: the reference chance `p₀` is positive
* `x`: the state

The result is an equality. -/
theorem gridV_eq [MeasurableSingletonClass S] (hW : W.Fits) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ)
    (h : H) (x : S) : W.gridV m r Vbar h x = W.gridStep m Vbar r h x (W.gridV m r Vbar h) := by
  by_cases hx : x ∈ W.terminal
  · rw [gridStep, ite_eq_left hx, gridV_end W m r Vbar h hx]
  · rw [gridStep, ite_eq_right hx, ← gridV_move hW hζ hp hr Vbar h hx]

variable [CompactSpace J] [Nonempty J] [BorelSpace S] [MeasurableSingletonClass S]
  [l.IsCountablyGenerated]

/-- **On ever finer grids the counts tend to the count of the continuum**, uniformly in the state.
That count is bounded, measurable, and continuous outside of the frontier of the states where the
model ends.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hr`: the grids become ever finer
* `Vbar`: the counts where the model ends (implicit)
* `hV`: the counts where the model ends are continuous
* `h`: the player

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridV (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h : H) :
    Tame (frontier W.terminal) (W.wideV m Vbar h) ∧
      TendstoUniformly (fun n => W.gridV m (r n) Vbar h) (W.wideV m Vbar h) l := by
  classical
  have := hW.vol_fin
  obtain ⟨K, hK⟩ := exists_rank_lt hW
  obtain ⟨B, hB⟩ := exists_countDens_le (m := m) hW hζ h
  have hcont := continuous_countDens (m := m) hW hζ h
  have hKm : ∀ x, AEStronglyMeasurable (W.countDens m h x) W.vol := fun x =>
    (hcont.comp (f := fun y => (x, y))
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  have hrz : ∀ z, Tendsto (fun n => r n z) l (𝓝 z) := fun z => hr.tendsto_at z
  refine tendstoUniformly_solution hK (F := W.countStep m Vbar h)
    (Fn := fun n => W.gridStep m Vbar (r n) h) (C := Tame (frontier W.terminal))
    (countStep_local hW.fits hζ Vbar h)
    ((eventually_rank_eq hW hr).mono fun n hn => gridStep_local hW.fits hζ hn Vbar h)
    (wideV_eq hW.fits hζ Vbar h)
    ((eventually_rank_eq hW hr).mono fun n hn => gridV_eq hW.fits hζ hp hn Vbar h)
    (fun u hu => ?_) (fun u un hu hun => ?_) (Tame.of_continuous continuous_const _)
      (u := fun _ => 0)
  · obtain ⟨M, hM⟩ := hu.bdd
    exact Tame.ite hW.end_meas (Tame.of_continuous (hV h) _) (Tame.of_continuous
      (continuous_const.add (continuous_integral_mul hKm hB (fun z => hcont.comp
        (f := fun x => (x, z)) (continuous_id.prodMk continuous_const)) hu.meas hM)) _)
  · have h1 := tendsto_integral_grid hW.end_null hrz (k := fun n x z => W.gridDens m (r n) h x z)
      (K := fun x z => W.countDens m h x z)
      (fun n x => ((r n).map fun y => ∑ a : Option A,
        (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
          (W.cellChance (r n) h a x y / W.vol.real (r n ⁻¹' {y})) ^
            m.ζ).measurable.aestronglyMeasurable) hKm hB
      (fun ε hε => eventually_gridDens hW hζ hp hr h hε) hu hun
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with n hn x
    show dist (W.countStep m Vbar h x u) (W.gridStep m Vbar (r n) h x (un n)) < ε
    unfold countStep gridStep
    split_ifs with hx
    · rwa [dist_self]
    · rw [dist_add_left]
      exact hn x

/-! ## The powers -/

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [BorelSpace S] [MeasurableSingletonClass S] in
/-- Every count is at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `m`, `[Fintype A]`, `hζ`, `hp`, `Vbar`, `h`:
  as in `tendsto_gridV`
* `[Fintype Ar]`: as in `WideModel.Fits`
* `hW`: the conditions at each state
* `h1`: the counts where the model ends are at least 1
* `x`: the state

The result is an inequality. -/
theorem one_le_wideV (hW : W.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    {Vbar : H → S → ℝ} (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) (x : S) : 1 ≤ W.wideV m Vbar h x := by
  by_cases hx : x ∈ W.terminal
  · rw [wideV_end hW hζ Vbar h hx]
    exact h1 h x
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [wideV_move hW hζ Vbar h hx]
    refine le_add_of_nonneg_right (integral_nonneg fun y => ?_)
    rcases lt_or_ge (W.rank y) (W.rank x) with hy | hy
    · refine mul_nonneg (countDens_nonneg hW hp h x y) (zero_le_one.trans ?_)
      by_cases hy' : y ∈ W.terminal
      · rw [wideV_end hW hζ Vbar h hy']
        exact h1 h y
      · exact ih _ (hn ▸ hy) y hy' rfl
    · show 0 ≤ W.countDens m h x y * _
      rw [countDens_eq_zero hW hζ h hx hy, zero_mul]

omit [PseudoMetricSpace S] [CompactSpace S] [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [BorelSpace S] in
/-- Every count on a grid is at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `m`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hp`, `Vbar`, `h`: as in `tendsto_gridV`
* `hW`: the conditions at each state
* `[Nonempty Ar]`: the robot has an action
* `r`: the grid
* `h1`: the counts where the model ends are at least 1
* `x`: the state

The result is an inequality. -/
theorem one_le_gridV [Nonempty Ar] (hW : W.Fits) (hp : 0 < m.p₀) (r : SimpleFunc S S)
    {Vbar : H → S → ℝ} (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) (x : S) : 1 ≤ W.gridV m r Vbar h x :=
  (W.gridHier r).one_le_metricV (Hierarchy.single_lawful (onGrid_rankLaw W r) _)
    (Hierarchy.single_sound (onGrid_sound hW r) hW.humans_pos) hp.le (fun h s => by
      rcases s with _ | ⟨ix, _ | ⟨jy, up⟩⟩
      · exact le_rfl
      · exact h1 h ix.2
      · exact le_rfl) h _

/-- **What depends continuously on the counts of all players tends to its value for the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1
* `g`, `hg`: the function; it is continuous where the counts are large enough

The result is a uniform limit. -/
theorem tendsto_of_counts [Fintype H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {g : (H → ℝ) → ℝ}
    (hg : ContinuousOn g {v | ∀ h, 1 ≤ v h}) :
    Tame (frontier W.terminal) (fun x => g fun h => W.wideV m Vbar h x) ∧
      TendstoUniformly (fun n x => g fun h => W.gridV m (r n) Vbar h x)
        (fun x => g fun h => W.wideV m Vbar h x) l := by
  have hlim := fun h => tendsto_gridV hW hζ hp hr hV h
  exact tendsto_comp_ge hg (fun h => (hlim h).1) (fun h => (hlim h).2)
    (fun h x => one_le_wideV hW.fits hζ hp h1 h x)
    (Eventually.of_forall fun n h x => one_le_gridV hW.fits hp (r n) h1 h x)

/-- The level of a count is continuous where the counts stay away from 0.

* `H`: the persons (implicit)
* `ζ`: the exponent of the counts
* `c`, `hc`: a positive number below the counts (the number implicit)
* `h`: the person

The result is a continuity. -/
theorem continuousOn_levelI (ζ : ℝ) {c : ℝ} (hc : 0 < c) (h : H) :
    ContinuousOn (fun v : H → ℝ => levelI ζ (v h)) {v | ∀ h, c ≤ v h} :=
  continuousOn_const.mul ((continuous_apply h).continuousOn.logb fun _ hv =>
    (hc.trans_le (hv h)).ne')

/-- The power of all is continuous where the counts stay away from 0.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `ζ`, `ξ`: the exponents of the counts and of the persons
* `c`, `hc`: a positive number below the counts (the number implicit)
* `ω`, `hω`: the weights of the persons; they are positive

The result is a continuity. -/
theorem continuousOn_levelP [Fintype H] [Nonempty H] (ζ ξ : ℝ) {c : ℝ} (hc : 0 < c) {ω : H → ℝ}
    (hω : ∀ h, 0 < ω h) :
    ContinuousOn (fun v : H → ℝ => levelP ξ ω fun h => levelI ζ (v h)) {v | ∀ h, c ≤ v h} := by
  refine continuousOn_const.mul (ContinuousOn.logb (continuousOn_finsetSum _ fun h _ =>
    continuousOn_const.mul ((Real.continuous_const_rpow two_ne_zero).comp_continuousOn
      ((continuousOn_const.mul (continuousOn_levelI ζ hc h)).neg))) fun v _ => ?_)
  exact (Finset.sum_pos (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos two_pos _))
    Finset.univ_nonempty).ne'

/-- **On ever finer grids the power of each person tends to that in the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`,
  `h`: as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result is a uniform limit. -/
theorem tendsto_gridI [Fintype H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) :
    TendstoUniformly (fun n x => (W.gridHier (r n)).metricI m (Hierarchy.singleBar Vbar) h
      [⟨(), x⟩]) (W.wideI m Vbar h) l :=
  (tendsto_of_counts hW hζ hp hr hV h1 (continuousOn_levelI m.ζ one_pos h)).2

/-- **On ever finer grids the power of all tends to that in the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result is a uniform limit. -/
theorem tendsto_gridP [Fintype H] [Nonempty H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) :
    TendstoUniformly (fun n x => (W.gridHier (r n)).metricP m (Hierarchy.singleBar Vbar)
      [⟨(), x⟩]) (W.wideP m Vbar) l :=
  (tendsto_of_counts hW hζ hp hr hV h1 (continuousOn_levelP m.ζ m.ξ one_pos hW.humans_pos)).2

/-- The lack of power on ever finer grids tends to that in the continuum, which is bounded,
measurable, and continuous outside of the frontier of the states where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridLow [Fintype H] [Nonempty H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) :
    Tame (frontier W.terminal) (W.wideLow m Vbar) ∧
      TendstoUniformly (fun n => W.gridLow m (r n) Vbar) (W.wideLow m Vbar) l :=
  tendsto_of_counts (g := fun v => (2 : ℝ) ^ (-(m.η * levelP m.ξ W.humans fun h =>
    levelI m.ζ (v h)))) hW hζ hp hr hV h1 ((Real.continuous_const_rpow
      two_ne_zero).comp_continuousOn ((continuousOn_const.mul
        (continuousOn_levelP m.ζ m.ξ one_pos hW.humans_pos)).neg))

end WideModel

end SafeAgents

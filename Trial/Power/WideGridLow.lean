import SafeAgents.Power.RandCells
import Trial.Power.WideGridLimit

/-!
# On ever finer grids long-term power and the robot's rule tend to those of the continuum

The continuation of `WideGridLimit.lean`, for the quantities that look ahead.

* `tendsto_gridVL`, `tendsto_gridL`: the counts of powerlessness `V_L` and long-term power `L` on
  the grids tend to those of the continuum, uniformly in the state.
* `tendsto_gridQ`, `tendsto_gridPi`: so do the values of the robot's actions and the probabilities
  of its soft rule, at the states where the model goes on. `tendsto_gridQMove`,
  `tendsto_gridPiMove` say it for the values that include the present stay.

`tendsto_lowStep` is one step, for any behaviour of the robot that tends to a limit.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

/-- The weight of a stay is continuous in its duration.

* `ω`: the discount rate

The result is a continuity. -/
theorem continuous_stayExp (ω : ℝ) : Continuous (stayExp ω) :=
  (continuous_const.sub (continuous_expFactor ω)).div_const ω

namespace WideModel

variable {H A Ar J S : Type} [MeasurableSpace S] {W : WideModel H A Ar J S} [Fintype Ar]
  [TopologicalSpace J] [PseudoMetricSpace S] [CompactSpace S] {ι : Type} {l : Filter ι}
  {r : ι → SimpleFunc S S} {m : MetricPar}

/-! ## Integrals over the next state -/

/-- The chance per volume to land somewhere is bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `hW`: the conditions on the data
* `b`: the robot's action

The result is a bound. -/
theorem exists_move_le (hW : W.Ok) (b : Ar) : ∃ B, ∀ x y, |W.move b x y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hW.move_cont b).continuousOn
  exact ⟨B, fun x y => hB (x, y) (mem_univ _)⟩

omit [CompactSpace S] in
/-- A continuous function of the duration of a move, times the chance per volume, is continuous.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[PseudoMetricSpace S]`, `hW`, `b`: as in `exists_move_le`
* `φ`, `hφ`: a function of the duration; it is continuous

The result is a continuity. -/
theorem continuous_move_dur (hW : W.Ok) (b : Ar) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous fun p : S × S => W.move b p.1 p.2 * φ (W.dur b p.1 p.2) :=
  (hW.move_cont b).mul (hφ.comp (hW.dur_cont b))

/-- On a fine grid the durations hardly change if one reads them at the cells' points.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `b`: as in `exists_move_le`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `hr`: the grids become ever finer
* `φ`, `hφ`: a function of the duration; it is continuous
* `ε`, `hε`: the error that is allowed

The result holds for all indices that are far enough. -/
theorem eventually_dur (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l) (b : Ar)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x z, |W.move b x z * φ (W.dur b x (r n z)) - W.move b x z * φ (W.dur b x z)| ≤
      ε := by
  obtain ⟨B, hB⟩ := exists_move_le hW b
  have hε1 : 0 < ε / (|B| + 1) := div_pos hε (by positivity)
  have hc : Continuous fun p : S × S => φ (W.dur b p.1 p.2) := hφ.comp (hW.dur_cont b)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) _ hε1
  filter_upwards [Metric.tendstoUniformly_iff.1 hr δ hδ] with n hn x z
  have h2 : dist (x, r n z) (x, z) < δ := by
    rw [Prod.dist_eq, dist_self, dist_comm (r n z)]
    exact max_lt hδ (hn z)
  have h3 := (h1 h2).le
  rw [Real.dist_eq] at h3
  rw [← mul_sub, abs_mul]
  calc |W.move b x z| * |φ (W.dur b x (r n z)) - φ (W.dur b x z)|
      ≤ |B| * (ε / (|B| + 1)) :=
        mul_le_mul ((hB x z).trans (le_abs_self B)) h3 (abs_nonneg _) (abs_nonneg _)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg B]

/-- A continuous function of the duration of a move is bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `b`: as in `exists_move_le`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `φ`, `hφ`: a function of the duration; it is continuous

The result is a bound. -/
theorem exists_dur_le (hW : W.Ok) (b : Ar) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ B, ∀ x y, |φ (W.dur b x y)| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hφ.comp (hW.dur_cont b)).continuousOn
  exact ⟨B, fun x y => hB (x, y) (mem_univ _)⟩

variable [BorelSpace S] [l.IsCountablyGenerated]

/-- **Means over the next state tend to those in the continuum**, for a function that depends on the
duration and one that depends on the next state. The limit is continuous in the state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `b`: as in `exists_move_le`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `hr`: the grids become ever finer
* `φ`, `hφ`: a function of the duration; it is continuous
* `u`, `un`: the function in the limit, and at each index (implicit)
* `hu`, `hun`: `u` is tame, and `un` tends to it uniformly

The result says that the limit is continuous, and gives a uniform limit. -/
theorem tendsto_mean_move (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l) (b : Ar)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {u : S → ℝ} (hu : Tame (frontier W.terminal) u)
    {un : ι → S → ℝ} (hun : TendstoUniformly un u l) :
    (Continuous fun x => ∫ z, W.move b x z * φ (W.dur b x z) * u z ∂W.vol) ∧
      TendstoUniformly
        (fun n x => ∫ z, W.move b x z * φ (W.dur b x (r n z)) * un n (r n z) ∂W.vol)
        (fun x => ∫ z, W.move b x z * φ (W.dur b x z) * u z ∂W.vol) l := by
  have := hW.vol_fin
  have hcont := continuous_move_dur hW b hφ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hB' : ∀ x z, |W.move b x z * φ (W.dur b x z)| ≤ B := fun x z => hB (x, z) (mem_univ _)
  have hKm : ∀ x, AEStronglyMeasurable (fun z => W.move b x z * φ (W.dur b x z)) W.vol := fun x =>
    (hcont.comp (f := fun y => (x, y))
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  obtain ⟨M, hM⟩ := hu.bdd
  refine ⟨continuous_integral_mul hKm hB' (fun z => hcont.comp (f := fun x => (x, z))
    (continuous_id.prodMk continuous_const)) hu.meas hM, ?_⟩
  refine tendsto_integral_grid hW.end_null (fun z => hr.tendsto_at z)
    (k := fun n x z => W.move b x z * φ (W.dur b x (r n z)))
    (K := fun x z => W.move b x z * φ (W.dur b x z)) (fun n x => ?_) hKm hB'
    (fun ε hε => (eventually_dur hW hr b hφ hε).mono fun n hn x => Eventually.of_forall (hn x))
    hu hun
  exact (((hW.move_cont b).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.mul
      ((r n).map fun y => φ (W.dur b x y)).measurable).aestronglyMeasurable

omit [l.IsCountablyGenerated] in
/-- A bounded function times the chance per volume is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `b`: as in `exists_move_le`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `x`: the state
* `f`, `hf`: the function; it is measurable
* `M`, `hM`: a bound of it

The result is an integrability. -/
theorem integrable_move_mul (hW : W.Ok) (b : Ar) (x : S) {f : S → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) : Integrable (fun z => W.move b x z * f z) W.vol := by
  have := hW.vol_fin
  obtain ⟨B, hB⟩ := exists_move_le hW b
  refine Integrable.of_bound (((hW.move_cont b).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.mul hf).aestronglyMeasurable (|B| * |M|)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB x z).trans (le_abs_self B)) ((hM z).trans (le_abs_self M)) (abs_nonneg _)
    (abs_nonneg _)

omit [l.IsCountablyGenerated] in
/-- The present stay and what comes after it are separate summands.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `b`: as in `exists_move_le`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `m`: the parameters of the metric
* `x`: the state
* `low`: the lack of power during the stay
* `p`, `hp`: the point at which the duration is read; it is measurable
* `w`, `hw`: the values after the stay; they are measurable
* `M`, `hM`: a bound of them

The result is an equality. -/
theorem stay_split (hW : W.Ok) (m : MetricPar) (b : Ar) (x : S) (low : ℝ) {p : S → S}
    (hp : Measurable p) {w : S → ℝ} (hw : Measurable w) {M : ℝ} (hM : ∀ z, |w z| ≤ M) :
    ∫ z, W.move b x z * (stayExp m.ωr (W.dur b x (p z)) * low +
      expFactor m.ωr (W.dur b x (p z)) * w z) ∂W.vol =
      low * (∫ z, W.move b x z * stayExp m.ωr (W.dur b x (p z)) * 1 ∂W.vol) +
        ∫ z, W.move b x z * expFactor m.ωr (W.dur b x (p z)) * w z ∂W.vol := by
  have hd : Measurable fun z => W.dur b x (p z) := ((hW.dur_cont b).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.comp hp
  obtain ⟨B, hB⟩ := exists_dur_le hW b (continuous_stayExp m.ωr)
  obtain ⟨B', hB'⟩ := exists_dur_le hW b (continuous_expFactor m.ωr)
  have i1 : Integrable (fun z => low * (W.move b x z * stayExp m.ωr (W.dur b x (p z)) * 1)) W.vol
    := by
    simp only [mul_one]
    exact (integrable_move_mul hW b x ((continuous_stayExp m.ωr).measurable.comp hd)
      fun z => hB x (p z)).const_mul low
  have i2 : Integrable (fun z => W.move b x z * expFactor m.ωr (W.dur b x (p z)) * w z) W.vol := by
    simp only [mul_assoc]
    refine integrable_move_mul hW b x (((continuous_expFactor m.ωr).measurable.comp hd).mul hw)
      (M := |B'| * |M|) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul ((hB' x (p z)).trans (le_abs_self _)) ((hM z).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)
  rw [← integral_const_mul, ← integral_add i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    show W.move b x z * _ = low * _ + _
    ring)

/-- **What an action of the robot leads to on ever finer grids**, the present stay included, tends
to the same for the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `m`: the parameters of the metric (implicit)
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `hW`: the conditions on the data
* `hr`: the grids become ever finer
* `b`: the robot's action
* `low`, `lown`: the lack of power in the continuum and on the grids (implicit)
* `hlow`, `hlown`: `low` is tame, and `lown` tends to it uniformly
* `u`, `un`: the function in the limit, and at each index (implicit)
* `hu`, `hun`: `u` is tame, and `un` tends to it uniformly

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridStay (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l) (b : Ar)
    {low : S → ℝ} (hlow : Tame (frontier W.terminal) low) {lown : ι → S → ℝ}
    (hlown : TendstoUniformly lown low l) {u : S → ℝ} (hu : Tame (frontier W.terminal) u)
    {un : ι → S → ℝ} (hun : TendstoUniformly un u l) :
    Tame (frontier W.terminal) (fun x => W.withStay m (low x) u b x) ∧
      TendstoUniformly (fun n x => W.gridStay m (r n) (lown n x) (un n) b x)
        (fun x => W.withStay m (low x) u b x) l := by
  have h1 := tendsto_mean_move hW hr b (continuous_stayExp m.ωr)
    (Tame.of_continuous (continuous_const (y := (1 : ℝ))) _) (un := fun _ _ => 1)
    (Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε)
  have h2 := tendsto_mean_move hW hr b (continuous_expFactor m.ωr) hu hun
  obtain ⟨M, hM⟩ := hu.bdd
  have e : ∀ x, W.withStay m (low x) u b x = low x *
      (∫ z, W.move b x z * stayExp m.ωr (W.dur b x z) * 1 ∂W.vol) +
        ∫ z, W.move b x z * expFactor m.ωr (W.dur b x z) * u z ∂W.vol := fun x =>
    stay_split hW m b x (low x) (p := id) measurable_id hu.meas hM
  have en : ∀ n x, W.gridStay m (r n) (lown n x) (un n) b x = lown n x *
      (∫ z, W.move b x z * stayExp m.ωr (W.dur b x (r n z)) * 1 ∂W.vol) +
        ∫ z, W.move b x z * expFactor m.ωr (W.dur b x (r n z)) * un n (r n z) ∂W.vol :=
    fun n x => by
      obtain ⟨C, hC⟩ := ((r n).map (un n)).exists_forall_norm_le
      exact stay_split hW m b x (lown n x) (r n).measurable ((r n).map (un n)).measurable hC
  simp only [e, en]
  exact tendsto_comp_continuous (κ := Fin 3) (g := fun v => v 0 * v 1 + v 2)
    (((continuous_apply 0).mul (continuous_apply 1)).add (continuous_apply 2))
    (f := ![low, fun x => ∫ z, W.move b x z * stayExp m.ωr (W.dur b x z) * 1 ∂W.vol,
      fun x => ∫ z, W.move b x z * expFactor m.ωr (W.dur b x z) * u z ∂W.vol])
    (fn := fun n => ![lown n,
      fun x => ∫ z, W.move b x z * stayExp m.ωr (W.dur b x (r n z)) * 1 ∂W.vol,
      fun x => ∫ z, W.move b x z * expFactor m.ωr (W.dur b x (r n z)) * un n (r n z) ∂W.vol])
    (Fin.forall_fin_succ.2 ⟨hlow, Fin.forall_fin_two.2
      ⟨Tame.of_continuous h1.1 _, Tame.of_continuous h2.1 _⟩⟩)
    (Fin.forall_fin_succ.2 ⟨hlown, Fin.forall_fin_two.2 ⟨h1.2, h2.2⟩⟩)

/-! ## Long-term power -/

open Classical in
/-- **One step of long-term power on ever finer grids tends to the same for the continuum**, for any
behaviour of the robot that tends to a limit.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `hW`, `hr`, `low`, `hlow`, `lown`,
  `hlown`, `u`, `hu`, `un`, `hun`: as in `tendsto_gridStay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `φ`, `φn`: the robot's behaviour in the continuum and on the grids (implicit)
* `hφ`, `hφn`: `φ` is tame, and `φn` tends to it uniformly
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hVL`: the numbers of long-term power where the model ends are continuous

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_lowStep (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    {φ : Ar → S → ℝ} (hφ : ∀ b, Tame (frontier W.terminal) (φ b)) {φn : ι → Ar → S → ℝ}
    (hφn : ∀ b, TendstoUniformly (fun n => φn n b) (φ b) l)
    {low : S → ℝ} (hlow : Tame (frontier W.terminal) low) {lown : ι → S → ℝ}
    (hlown : TendstoUniformly lown low l) {VLbar : S → ℝ} (hVL : Continuous VLbar) {u : S → ℝ}
    (hu : Tame (frontier W.terminal) u) {un : ι → S → ℝ} (hun : TendstoUniformly un u l) :
    Tame (frontier W.terminal) (fun x => if x ∈ W.terminal then VLbar x else
        ∑ b, φ b x * W.withStay m (low x) u b x) ∧
      TendstoUniformly (fun n x => if x ∈ W.terminal then VLbar x else
          ∑ b, φn n b x * W.gridStay m (r n) (lown n x) (un n) b x)
        (fun x => if x ∈ W.terminal then VLbar x else ∑ b, φ b x * W.withStay m (low x) u b x)
        l := by
  have h1 := fun b => tendsto_gridStay (m := m) hW hr b hlow hlown hu hun
  obtain ⟨h2, h3⟩ := tendsto_comp_continuous (κ := Ar ⊕ Ar)
    (g := fun v => ∑ b, v (Sum.inl b) * v (Sum.inr b))
    (continuous_finsetSum _ fun b _ => (continuous_apply _).mul (continuous_apply _))
    (f := Sum.elim φ fun b x => W.withStay m (low x) u b x)
    (fn := fun n => Sum.elim (φn n) fun b x => W.gridStay m (r n) (lown n x) (un n) b x)
    (Sum.forall.2 ⟨hφ, fun b => (h1 b).1⟩) (Sum.forall.2 ⟨hφn, fun b => (h1 b).2⟩)
  exact ⟨Tame.ite hW.end_meas (Tame.of_continuous hVL _) h2, tendstoUniformly_ite _ h3⟩

open Classical in
/-- One step of long-term power on a grid.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `W`: the model
* `m`: the parameters of the metric
* `r`: the grid
* `low`: the lack of power at each state
* `VLbar`: the numbers where the model ends
* `x`: the state
* `u`: the counts of powerlessness at the next states

The result is a real. -/
noncomputable def gridLowStep (W : WideModel H A Ar J S) (m : MetricPar) (r : SimpleFunc S S)
    (low VLbar : S → ℝ) (x : S) (u : S → ℝ) : ℝ :=
  if x ∈ W.terminal then VLbar x else ∑ b, W.robot x b * W.gridStay m r (low x) u b x

omit [TopologicalSpace J] [PseudoMetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- One step of long-term power on a grid reads the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `m`, `low`: as in `tendsto_gridStay`
* `[Fintype Ar]`: as in `WideModel.Fits`
* `hW`: the conditions at each state
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `VLbar`: the numbers of long-term power where the model ends

The result is that the step reads lower ranks only. -/
theorem gridLowStep_local (hW : W.Fits) {r : SimpleFunc S S}
    (hr : ∀ z, W.rank (r z) = W.rank z) (low VLbar : S → ℝ) :
    RankLocal W.rank (W.gridLowStep m r low VLbar) := fun x v v' hv => by
  unfold gridLowStep
  split_ifs with hx
  · rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show W.move b x z * (_ + _ * v (r z)) = W.move b x z * (_ + _ * v' (r z))
    rcases lt_or_ge (W.rank (r z)) (W.rank x) with hz | hz
    · rw [hv _ hz]
    · rw [hW.move_rank b x hx z (hr z ▸ hz), zero_mul, zero_mul]

variable [Fintype H] [Fintype A] [MeasurableSingletonClass S]

omit [TopologicalSpace J] [PseudoMetricSpace S] [CompactSpace S] [BorelSpace S] in
/-- The counts of powerlessness on a grid meet their equation.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `W`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions at each state
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `Vbar`: the counts where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `x`: the state

The result is an equality. -/
theorem gridVL_eq (hW : W.Fits) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) : W.gridVL m r Vbar VLbar x =
      W.gridLowStep m r (W.gridLow m r Vbar) VLbar x (W.gridVL m r Vbar VLbar) := by
  by_cases hx : x ∈ W.terminal
  · rw [gridLowStep, ite_eq_left hx, gridVL_end W m r Vbar VLbar hx]
  · rw [gridLowStep, ite_eq_right hx, ← gridVL_move hW m hr Vbar VLbar hx]

variable [CompactSpace J] [Nonempty J] [Nonempty H] [Nonempty Ar]

/-- **On ever finer grids the counts of powerlessness tend to those of the continuum**, uniformly in
the state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `hW`, `hr`: as in `tendsto_gridStay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `[MeasurableSingletonClass S]`: single states are measurable
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `Vbar`: the counts where the model ends (implicit)
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hVL`: the numbers of long-term power where the model ends are continuous

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridVL (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) : Tame (frontier W.terminal) (W.wideVL m Vbar VLbar) ∧
      TendstoUniformly (fun n => W.gridVL m (r n) Vbar VLbar) (W.wideVL m Vbar VLbar) l := by
  obtain ⟨K, hK⟩ := exists_rank_lt hW
  obtain ⟨hlow, hlown⟩ := tendsto_gridLow hW hζ hp hr hV h1
  have hφ : ∀ b, Tame (frontier W.terminal) fun x => W.robot x b := fun b =>
    ⟨⟨1, fun x => by
      rw [abs_of_nonneg (hW.robot_nonneg x b), ← hW.robot_sum x]
      exact Finset.single_le_sum (fun b _ => hW.robot_nonneg x b) (Finset.mem_univ b)⟩,
      hW.robot_meas b, hW.robot_cont b⟩
  have hφn : ∀ b, TendstoUniformly (fun (_ : ι) x => W.robot x b) (fun x => W.robot x b) l :=
    fun b => Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by
      simpa using hε
  refine tendstoUniformly_solution hK (F := W.lowStep m (W.wideLow m Vbar) VLbar)
    (Fn := fun n => W.gridLowStep m (r n) (W.gridLow m (r n) Vbar) VLbar)
    (C := Tame (frontier W.terminal)) (lowStep_local hW.fits _ VLbar)
    ((eventually_rank_eq hW hr).mono fun n hn => gridLowStep_local hW.fits hn _ VLbar)
    (wideVL_eq hW.fits Vbar VLbar)
    ((eventually_rank_eq hW hr).mono fun n hn => gridVL_eq hW.fits hn Vbar VLbar)
    (fun u hu => ?_) (fun u un hu hun => ?_)
    (Tame.of_continuous continuous_const _) (u := fun _ => 0)
  · exact (tendsto_lowStep (l := l) (un := fun _ => u) hW hr hφ hφn hlow hlown hVL hu
      (Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by
        simpa using hε)).1
  · exact (tendsto_lowStep hW hr hφ hφn hlow hlown hVL hu hun).2

/-! ## Levels and the robot's rule -/

omit [l.IsCountablyGenerated] [Fintype H] [Fintype A] [CompactSpace J] [Nonempty J] [Nonempty H]
  [Nonempty Ar] [MeasurableSingletonClass S] in
/-- A function that is at least `c` at all states of a lower rank has a mean of at least `c` after a
move.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[BorelSpace S]`, `hW`, `b`: as in `tendsto_gridStay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `x`: the state (implicit)
* `hx`: the model goes on there
* `f`, `hf`: the function; it is measurable
* `M`, `hM`: a bound of it
* `c`: the lower bound (implicit)
* `hc`: the values at states of a lower rank are at least `c`

The result is an inequality. -/
theorem le_mean_move (hW : W.Ok) (b : Ar) {x : S} (hx : x ∉ W.terminal) {f : S → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) {c : ℝ}
    (hc : ∀ z, W.rank z < W.rank x → c ≤ f z) : c ≤ ∫ z, W.move b x z * f z ∂W.vol := by
  have e : ∫ z, W.move b x z * c ∂W.vol = c := by
    rw [integral_mul_const, hW.move_prob b x hx, one_mul]
  rw [← e]
  refine integral_mono (integrable_move_mul hW b x measurable_const (M := |c|) fun _ => le_rfl)
    (integrable_move_mul hW b x hf hM) fun z => ?_
  show W.move b x z * c ≤ W.move b x z * f z
  rcases lt_or_ge (W.rank z) (W.rank x) with hz | hz
  · exact mul_le_mul_of_nonneg_left (hc z hz) (hW.move_nonneg b x z)
  · rw [hW.move_rank b x hx z hz, zero_mul, zero_mul]

/-- What a stay and the time after it add is at least `c` if the lack of power is at least `ω c` and
the count after the stay at least `c`.

* `ω`, `hω`: the discount rate; it is positive
* `c`: the lower bound (implicit)
* `d`, `hd`: the duration; it is not negative
* `low`, `hlow`: the lack of power; it is at least `ω c`
* `v`, `hv`: the number after the stay; it is at least `c`

The result is an inequality. -/
theorem le_stay_add {ω c d low v : ℝ} (hω : 0 < ω) (hd : 0 ≤ d) (hlow : ω * c ≤ low)
    (hv : c ≤ v) : c ≤ stayExp ω d * low + expFactor ω d * v := by
  have h1 := expFactor_le_one hω.le hd
  have h2 := expFactor_pos ω d
  have h3 : 0 ≤ stayExp ω d := div_nonneg (by linarith) hω.le
  calc c = stayExp ω d * (ω * c) + expFactor ω d * c := by
        rw [stayExp]
        field_simp
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlow h3) (mul_le_mul_of_nonneg_left hv h2.le)

omit [l.IsCountablyGenerated] [Fintype H] [Fintype A] [CompactSpace J] [Nonempty J] [Nonempty H]
  [Nonempty Ar] [MeasurableSingletonClass S] in
/-- What a move leads to is at least `c` if the lack of power now is at least `ω_r c` and the values
at states of a lower rank are at least `c`; the durations are read at the points `p z`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `m`: the parameters of the metric (implicit)
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `hW`: the conditions on the data
* `hωr`: the robot's discount rate is positive
* `b`: the robot's action
* `x`: the state (implicit)
* `hx`: the model goes on there
* `c`: the lower bound (implicit)
* `low`, `hlow`: the lack of power now; it is at least `ω_r c`
* `p`, `hp`: the point at which the duration is read; it is measurable
* `w`, `hw`: the values after the stay; they are measurable
* `M`, `hM`: a bound of them
* `hc`: the values at states of a lower rank are at least `c`

The result is an inequality. -/
theorem le_mean_stay (hW : W.Ok) (hωr : 0 < m.ωr) (b : Ar) {x : S} (hx : x ∉ W.terminal)
    {c low : ℝ} (hlow : m.ωr * c ≤ low) {p : S → S} (hp : Measurable p) {w : S → ℝ}
    (hw : Measurable w) {M : ℝ} (hM : ∀ z, |w z| ≤ M) (hc : ∀ z, W.rank z < W.rank x → c ≤ w z) :
    c ≤ ∫ z, W.move b x z * (stayExp m.ωr (W.dur b x (p z)) * low +
      expFactor m.ωr (W.dur b x (p z)) * w z) ∂W.vol := by
  have hd : Measurable fun z => W.dur b x (p z) := ((hW.dur_cont b).comp (f := fun y => (x, y))
    (continuous_const.prodMk continuous_id)).measurable.comp hp
  obtain ⟨B, hB⟩ := exists_dur_le hW b (continuous_stayExp m.ωr)
  obtain ⟨B', hB'⟩ := exists_dur_le hW b (continuous_expFactor m.ωr)
  refine le_mean_move hW b hx (f := fun z => stayExp m.ωr (W.dur b x (p z)) * low +
    expFactor m.ωr (W.dur b x (p z)) * w z) (((((continuous_stayExp m.ωr).measurable.comp
      hd).mul_const low).add (((continuous_expFactor m.ωr).measurable.comp hd).mul hw)))
    (M := |B| * |low| + |B'| * |M|) (fun z => ?_)
    fun z hz => le_stay_add hωr (hW.dur_nonneg b x (p z)) hlow (hc z hz)
  show |stayExp m.ωr (W.dur b x (p z)) * low + expFactor m.ωr (W.dur b x (p z)) * w z| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hB x (p z)).trans (le_abs_self _)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul ((hB' x (p z)).trans (le_abs_self _)) ((hM z).trans (le_abs_self _))
      (abs_nonneg _) (abs_nonneg _)

omit [l.IsCountablyGenerated] [CompactSpace J] [Nonempty J] [Nonempty H] [Nonempty Ar]
  [MeasurableSingletonClass S] in
/-- `V_L` is at least `c` if the lack of power is everywhere at least `ω_r c` and the values where
the model ends are at least `c`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `m`,
  `[BorelSpace S]`, `hW`, `hωr`, `c`, `x`: as in `le_mean_stay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hlow`: the lack of power is at least `ω_r c` everywhere
* `hVL`: the numbers of long-term power where the model ends are at least `c`
* `ht`: the counts of powerlessness are tame

The result is an inequality. -/
theorem le_wideVL (hW : W.Ok) (hωr : 0 < m.ωr) {Vbar : H → S → ℝ} {VLbar : S → ℝ} {c : ℝ}
    (hlow : ∀ x, m.ωr * c ≤ W.wideLow m Vbar x) (hVL : ∀ x, c ≤ VLbar x)
    (ht : Tame (frontier W.terminal) (W.wideVL m Vbar VLbar)) (x : S) :
    c ≤ W.wideVL m Vbar VLbar x := by
  obtain ⟨M, hM⟩ := ht.bdd
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ W.terminal
    · rw [wideVL_end hW.fits Vbar VLbar hx]
      exact hVL x
    · rw [wideVL_move hW.fits Vbar VLbar hx]
      calc c = ∑ b, W.robot x b * c := by rw [← Finset.sum_mul, hW.robot_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (le_mean_stay hW hωr b hx (hlow x) (p := id) measurable_id ht.meas hM
            fun z hz => ih _ (hn ▸ hz) z rfl) (hW.robot_nonneg x b)

omit [l.IsCountablyGenerated] [CompactSpace J] [Nonempty J] [Nonempty H] [Nonempty Ar] in
/-- The same on a grid.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `m`,
  `[BorelSpace S]`, `hW`, `hωr`, `c`, `x`: as in `le_mean_stay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hlow`: the lack of power is at least `ω_r c` everywhere
* `hVL`: the numbers of long-term power where the model ends are at least `c`

The result is an inequality. -/
theorem le_gridVL (hW : W.Ok) (hωr : 0 < m.ωr) {r : SimpleFunc S S}
    (hr : ∀ z, W.rank (r z) = W.rank z) {Vbar : H → S → ℝ} {VLbar : S → ℝ} {c : ℝ}
    (hlow : ∀ x, m.ωr * c ≤ W.gridLow m r Vbar x) (hVL : ∀ x, c ≤ VLbar x) (x : S) :
    c ≤ W.gridVL m r Vbar VLbar x := by
  obtain ⟨M, hM⟩ := (r.map (W.gridVL m r Vbar VLbar)).exists_forall_norm_le
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x ∈ W.terminal
    · rw [gridVL_end W m r Vbar VLbar hx]
      exact hVL x
    · rw [gridVL_move hW.fits m hr Vbar VLbar hx]
      calc c = ∑ b, W.robot x b * c := by rw [← Finset.sum_mul, hW.robot_sum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (le_mean_stay hW hωr b hx (hlow x) r.measurable
            (r.map (W.gridVL m r Vbar VLbar)).measurable hM
            fun z hz => ih _ (hn ▸ hr z ▸ hz) (r z) rfl) (hW.robot_nonneg x b)

/-- **The lack of power and the counts of powerlessness stay away from 0**, for the continuum and on
all fine grids.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `hW`, `hr`: as in `tendsto_gridStay`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `[MeasurableSingletonClass S]`: single states are measurable
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `Vbar`: the counts where the model ends (implicit)
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is one positive bound for all of them. -/
theorem exists_le_VL (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ c, 0 < c ∧ (∀ x, m.ωr * c ≤ W.wideLow m Vbar x) ∧ (∀ x, c ≤ W.wideVL m Vbar VLbar x) ∧
      ∀ᶠ n in l, (∀ x, m.ωr * c ≤ W.gridLow m (r n) Vbar x) ∧
        ∀ x, c ≤ W.gridVL m (r n) Vbar VLbar x := by
  obtain ⟨c₂, hc₂, h2⟩ := exists_pos_le hVL h0
  obtain ⟨hPt, hPn⟩ := tendsto_of_counts hW hζ hp hr hV h1
    (continuousOn_levelP m.ζ m.ξ one_pos hW.humans_pos)
  obtain ⟨M, hM⟩ := hPt.bdd
  have key : ∀ P : ℝ, |P| ≤ M + 1 → (2 : ℝ) ^ (-(|m.η| * (M + 1))) ≤ (2 : ℝ) ^ (-(m.η * P)) :=
    fun P hP => (Real.rpow_le_rpow_left_iff one_lt_two).2 (neg_le_neg ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hP (abs_nonneg _))))
  set c₁ : ℝ := (2 : ℝ) ^ (-(|m.η| * (M + 1))) with hc₁
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos two_pos _
  have h3 : m.ωr * min (c₁ / m.ωr) c₂ ≤ c₁ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hωr.le).trans (mul_div_cancel₀ _ hωr.ne').le
  have hlow : ∀ x, m.ωr * min (c₁ / m.ωr) c₂ ≤ W.wideLow m Vbar x := fun x =>
    h3.trans (key _ ((hM x).trans (by linarith)))
  refine ⟨min (c₁ / m.ωr) c₂, lt_min (div_pos hc₁0 hωr) hc₂, hlow, ?_, ?_⟩
  · exact le_wideVL hW hωr hlow (fun x => (min_le_right _ _).trans (h2 x))
      (tendsto_gridVL hW hζ hp hr hV h1 hVL).1
  · filter_upwards [Metric.tendstoUniformly_iff.1 hPn 1 one_pos, eventually_rank_eq hW hr]
      with n hn hrn
    suffices hlow' : ∀ x, m.ωr * min (c₁ / m.ωr) c₂ ≤ W.gridLow m (r n) Vbar x from
      ⟨hlow', le_gridVL hW hωr hrn hlow' fun x => (min_le_right _ _).trans (h2 x)⟩
    refine fun x => h3.trans (key _ ?_)
    have h4 := hn x
    rw [Real.dist_eq, abs_sub_comm] at h4
    have h5 := abs_sub_abs_le_abs_sub ((W.gridHier (r n)).metricP m (Hierarchy.singleBar Vbar)
      [⟨(), x⟩]) (W.wideP m Vbar x)
    have h6 : |W.wideP m Vbar x| ≤ M := hM x
    have h7 : |(W.gridHier (r n)).metricP m (Hierarchy.singleBar Vbar) [⟨(), x⟩] -
      W.wideP m Vbar x| < 1 := h4
    linarith

/-- The level of a count of powerlessness is continuous where the counts stay away from 0.

* `κ`: finitely many components (implicit)
* `η`: the exponent of time
* `c`, `hc`: the lower bound; it is positive
* `i`: the indices, and one of them

The result is a continuity. -/
theorem continuousOn_levelL {κ : Type} (η : ℝ) {c : ℝ} (hc : 0 < c) (i : κ) :
    ContinuousOn (fun v : κ → ℝ => levelL η (v i)) {v | ∀ i, c ≤ v i} :=
  continuousOn_const.mul ((continuous_apply i).continuousOn.logb fun _ hv =>
    (hc.trans_le (hv i)).ne')

omit [Nonempty Ar] in
/-- The soft rule is continuous in the counts of powerlessness after the actions, where these stay
away from 0.

* `Ar`, `[Fintype Ar]`, `c`, `b`: as in `le_mean_stay`
* `η`: the exponent of time
* `β`: how decided the robot's rule is
* `hc`: the lower bound; it is positive

The result is a continuity. -/
theorem continuousOn_softRule (η β : ℝ) {c : ℝ} (hc : 0 < c) (b : Ar) :
    ContinuousOn (fun v : Ar → ℝ => softRule Finset.univ β (fun b => levelL η (v b)) b)
      {v | ∀ i, c ≤ v i} := by
  have h1 : ∀ b : Ar, ContinuousOn (fun v : Ar → ℝ => (2 : ℝ) ^ (β * levelL η (v b)))
      {v | ∀ i, c ≤ v i} := fun b => (Real.continuous_const_rpow two_ne_zero).comp_continuousOn
    (continuousOn_const.mul (continuousOn_levelL η hc b))
  have e : (fun v : Ar → ℝ => softRule Finset.univ β (fun b => levelL η (v b)) b) =
      fun v => (2 : ℝ) ^ (β * levelL η (v b)) / ∑ b', (2 : ℝ) ^ (β * levelL η (v b')) :=
    funext fun v => ite_eq_left (Finset.mem_univ b)
  rw [e]
  exact (h1 b).div (continuousOn_finsetSum _ fun b' _ => h1 b') fun v _ =>
    (Finset.sum_pos (fun b' _ => Real.rpow_pos_of_pos two_pos _) ⟨b, Finset.mem_univ b⟩).ne'

/-- **On ever finer grids long-term power tends to that in the continuum**, uniformly in the state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `m`: the parameters of the metric (implicit)
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `[Fintype H]`: finitely many players
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `Vbar`: the counts where the model ends (implicit)
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is a uniform limit. -/
theorem tendsto_gridL (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    TendstoUniformly (fun n x => (W.gridHier (r n)).metricL m (Hierarchy.singleBar Vbar)
      (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩]) (W.wideL m Vbar VLbar) l := by
  obtain ⟨c, hc, -, h2, h3⟩ := exists_le_VL hW hζ hp hωr hr hV h1 hVL h0
  obtain ⟨h4, h5⟩ := tendsto_gridVL hW hζ hp hr hV h1 hVL
  exact (tendsto_comp_ge (κ := Unit) (continuousOn_levelL m.η hc ())
    (f := fun _ => W.wideVL m Vbar VLbar) (fn := fun n _ => W.gridVL m (r n) Vbar VLbar)
    (fun _ => h4) (fun _ => h5) (fun _ => h2) (h3.mono fun n hn _ => hn.2)).2

/-- **What depends continuously on what the robot's actions lead to tends to its value in the
continuum**, uniformly in the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `g`, `hg`: the function; it is continuous where the counts are large enough

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_of_after (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) {g : (Ar → ℝ) → ℝ}
    (hg : ∀ c > 0, ContinuousOn g {v | ∀ b, c ≤ v b}) :
    TendstoUniformlyOn (fun n x => g fun b => (W.gridHier (r n)).afterLow
        ((W.gridHier (r n)).metricVL m (Hierarchy.singleBar Vbar)
          (Hierarchy.singleBar (fun _ : Unit => VLbar) ())) b [⟨(), x⟩])
      (fun x => g fun b => W.after (W.wideVL m Vbar VLbar) b x) l W.terminalᶜ := by
  obtain ⟨c, hc, -, h2, h3⟩ := exists_le_VL hW hζ hp hωr hr hV h1 hVL h0
  obtain ⟨h4, h5⟩ := tendsto_gridVL hW hζ hp hr hV h1 hVL
  obtain ⟨M, hM⟩ := h4.bdd
  simp only [gridAfter_eq hW.fits]
  have h6 := fun b => tendsto_mean_move hW hr b (continuous_const (y := (1 : ℝ))) h4 h5
  simp only [mul_one] at h6
  refine tendstoUniformlyOn_comp_ge (hg c hc) hW.end_meas
    (f := fun b x => W.after (W.wideVL m Vbar VLbar) b x)
    (fn := fun n b x => ∫ z, W.move b x z * W.gridVL m (r n) Vbar VLbar (r n z) ∂W.vol)
    (fun b => Tame.of_continuous (h6 b).1 _) (fun b => (h6 b).2)
    (fun b x hx => le_mean_move hW b hx h4.meas hM fun z _ => h2 z)
    (h3.mono fun n hn b x hx => ?_)
  obtain ⟨C, hC⟩ := ((r n).map (W.gridVL m (r n) Vbar VLbar)).exists_forall_norm_le
  exact le_mean_move hW b hx ((r n).map (W.gridVL m (r n) Vbar VLbar)).measurable hC
    fun z _ => hn.2 _

/-- The same for what the actions lead to, the present stay included.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `g`, `hg`: the function; it is continuous where the counts are large enough

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_of_withStay (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) {g : (Ar → ℝ) → ℝ}
    (hg : ∀ c > 0, ContinuousOn g {v | ∀ b, c ≤ v b}) :
    TendstoUniformlyOn (fun n x => g fun b => (W.gridHier (r n)).actLow
        ((W.gridHier (r n)).metricLow m (Hierarchy.singleBar Vbar)) (stayExp m.ωr)
        (expFactor m.ωr) ((W.gridHier (r n)).metricVL m (Hierarchy.singleBar Vbar)
          (Hierarchy.singleBar (fun _ : Unit => VLbar) ())) b [⟨(), x⟩])
      (fun x => g fun b => W.withStay m (W.wideLow m Vbar x) (W.wideVL m Vbar VLbar) b x) l
      W.terminalᶜ := by
  obtain ⟨c, hc, h2, h3, h4⟩ := exists_le_VL hW hζ hp hωr hr hV h1 hVL h0
  obtain ⟨h5, h6⟩ := tendsto_gridVL hW hζ hp hr hV h1 hVL
  obtain ⟨h7, h8⟩ := tendsto_gridLow hW hζ hp hr hV h1
  obtain ⟨M, hM⟩ := h5.bdd
  simp only [gridAct_eq hW.fits]
  have h9 := fun b => tendsto_gridStay (m := m) hW hr b h7 h8 h5 h6
  refine tendstoUniformlyOn_comp_ge (hg c hc) hW.end_meas
    (f := fun b x => W.withStay m (W.wideLow m Vbar x) (W.wideVL m Vbar VLbar) b x)
    (fn := fun n b x => W.gridStay m (r n) (W.gridLow m (r n) Vbar x)
      (W.gridVL m (r n) Vbar VLbar) b x) (fun b => (h9 b).1) (fun b => (h9 b).2)
    (fun b x hx => le_mean_stay hW hωr b hx (h2 x) (p := id) measurable_id h5.meas hM
      fun z _ => h3 z) (h4.mono fun n hn b x hx => ?_)
  obtain ⟨C, hC⟩ := ((r n).map (W.gridVL m (r n) Vbar VLbar)).exists_forall_norm_le
  exact le_mean_stay hW hωr b hx (hn.1 x) (r n).measurable
    ((r n).map (W.gridVL m (r n) Vbar VLbar)).measurable hC fun z _ => hn.2 _

/-- **On ever finer grids the values of the robot's actions tend to those in the continuum**,
uniformly in the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_gridQ (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (b : Ar) :
    TendstoUniformlyOn (fun n x => (W.gridHier (r n)).metricQ m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] b)
      (fun x => W.wideQ m Vbar VLbar x b) l W.terminalᶜ :=
  tendsto_of_after hW hζ hp hωr hr hV h1 hVL h0 fun _ hc => continuousOn_levelL m.η hc b

/-- **On ever finer grids the probabilities of the robot's soft rule tend to those in the
continuum**, uniformly in the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_gridPi (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (b : Ar) :
    TendstoUniformlyOn (fun n x => (W.gridHier (r n)).metricPi m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] b)
      (fun x => W.widePi m Vbar VLbar x b) l W.terminalᶜ :=
  tendsto_of_after hW hζ hp hωr hr hV h1 hVL h0 fun _ hc => continuousOn_softRule m.η m.β hc b

/-- The values of the robot's actions that include the present stay tend to those in the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_gridQMove (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (b : Ar) :
    TendstoUniformlyOn (fun n x => (W.gridHier (r n)).metricQMove m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] b)
      (fun x => W.wideQMove m Vbar VLbar x b) l W.terminalᶜ :=
  tendsto_of_withStay hW hζ hp hωr hr hV h1 hVL h0 fun _ hc => continuousOn_levelL m.η hc b

/-- The soft rule for these values tends to that in the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[BorelSpace S]`, `[l.IsCountablyGenerated]`, `[Fintype H]`, `[Fintype A]`,
  `[CompactSpace J]`, `[Nonempty J]`, `[Nonempty H]`, `[Nonempty Ar]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `hp`, `hωr`, `hr`, `Vbar`, `hV`, `h1`, `VLbar`, `hVL`,
  `h0`: as in `tendsto_gridL`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_gridPiMove (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {VLbar : S → ℝ}
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (b : Ar) :
    TendstoUniformlyOn (fun n x => (W.gridHier (r n)).metricPiMove m (Hierarchy.singleBar Vbar)
        (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩] b)
      (fun x => W.widePiMove m Vbar VLbar x b) l W.terminalᶜ :=
  tendsto_of_withStay hW hζ hp hωr hr hV h1 hVL h0 fun _ hc => continuousOn_softRule m.η m.β hc b

end WideModel

end SafeAgents

import Trial.Power.GridTools

/-!
# What a small cell adds per volume

A person has ways `j` to aim, and with each of them a chance `f j p y` per volume to land at `y`. It
depends on something else as well: on the state, or on the state and on what the robot is going to
do. All this is the parameter `p` here. On a grid the best way to aim at a cell has the chance
`⨆ j, ∫_cell f j p`; divided by the volume of the cell this is nearly the greatest density
`⨆ j, f j p z` at each point `z` of the cell. **For a compact space of parameters it is so for all
parameters at once.** `Trial/Power/WideGridLimit.lean` uses this with the state as the parameter,
`Trial/Power/WideLoopLimit.lean` with the state and the probabilities of the robot's actions.
-/

namespace SafeAgents

open MeasureTheory Filter Set
open scoped Topology

namespace WideGrid

/-- A function that is continuous in a compact parameter and a landing hardly differs between near
landings, whatever the parameter.

* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the space; it is a compact metric space
* `Q`, `[TopologicalSpace Q]`, `[CompactSpace Q]`: the parameters; they form a compact space
* `S`: the landings (implicit)
* `f`, `hf`: the function; it is continuous in both together
* `ε`, `hε`: the error that is allowed

The result is one distance for all parameters. -/
theorem uniform_landing {Q S : Type*} [TopologicalSpace Q] [CompactSpace Q] [PseudoMetricSpace S]
    [CompactSpace S] {f : Q → S → ℝ} (hf : Continuous fun p : Q × S => f p.1 p.2) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ q y y', dist y y' < δ → |f q y - f q y'| < ε := by
  let g : C(S × Q, ℝ) := ⟨fun p => f p.2 p.1, hf.comp (continuous_snd.prodMk continuous_fst)⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.curry.continuous) ε hε
  exact ⟨δ, hδ, fun q y y' hy => (ContinuousMap.dist_apply_le_dist (f := g.curry y)
    (g := g.curry y') q).trans_lt (h1 hy)⟩

variable {J P S : Type*} [TopologicalSpace J] [CompactSpace J] [TopologicalSpace P]

/-- The greatest density is continuous in the parameter and the landing.

* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `J`: the ways to aim (implicit)
* `P`, `[TopologicalSpace P]`: the parameters
* `S`: the landings (implicit)
* `[TopologicalSpace S]`: nearness of landings
* `f`, `hf`: the density; it is continuous in the way to aim, the parameter and the landing together

The result is a continuity. -/
theorem continuous_greatest [TopologicalSpace S] {f : J → P → S → ℝ}
    (hf : Continuous fun q : J × P × S => f q.1 q.2.1 q.2.2) :
    Continuous fun q : P × S => ⨆ j, f j q.1 q.2 := by
  have h1 := (isCompact_univ (X := J)).continuous_sSup (f := fun (q : P × S) (j : J) => f j q.1 q.2)
    (hf.comp (continuous_snd.prodMk continuous_fst))
  simp only [image_univ, sSup_range] at h1
  exact h1

/-- No way to aim has a greater density than the greatest one.

* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `J`, `P`, `S`, `[TopologicalSpace P]`, `[TopologicalSpace S]`, `f`, `hf`: as in
  `continuous_greatest`
* `j`: a way to aim
* `p`: the parameter
* `y`: the landing

The result is an inequality. -/
theorem le_greatest [TopologicalSpace S] {f : J → P → S → ℝ}
    (hf : Continuous fun q : J × P × S => f q.1 q.2.1 q.2.2) (j : J) (p : P) (y : S) :
    f j p y ≤ ⨆ j, f j p y := by
  have hc : Continuous fun j => f j p y :=
    hf.comp (f := fun j : J => (j, p, y)) (continuous_id.prodMk continuous_const)
  exact le_ciSup (isCompact_range hc).bddAbove j

/-- Almost every state lies in a cell that has a volume.

* `S`: the landings (implicit)
* `[MeasurableSpace S]`: the measurable sets of landings, the Borel sets
* `[MeasurableSingletonClass S]`: single landings are measurable
* `vol`: the measure
* `[MeasureTheory.IsFiniteMeasure vol]`: the measure is finite
* `r`: the grid

The result holds almost everywhere. -/
theorem ae_cell_ne_zero [MeasurableSpace S] [MeasurableSingletonClass S] (vol : Measure S)
    [IsFiniteMeasure vol] (r : SimpleFunc S S) : ∀ᵐ z ∂vol, vol.real (r ⁻¹' {r z}) ≠ 0 := by
  have h1 : ∀ y ∈ r.range, ∀ᵐ z ∂vol, r z = y → vol.real (r ⁻¹' {y}) ≠ 0 := fun y _ => by
    by_cases hy : vol.real (r ⁻¹' {y}) = 0
    · have h2 : vol (r ⁻¹' {y}) = 0 := (measureReal_eq_zero_iff).1 hy
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz e
      exact absurd e hz
    · exact Eventually.of_forall fun _ _ => hy
  filter_upwards [(ae_ball_iff r.range.countable_toSet).2 h1] with z hz
  exact hz (r z) (r.mem_range_self z) rfl

variable [PseudoMetricSpace S] [CompactSpace S] [CompactSpace P] [Nonempty J] [MeasurableSpace S]
  [BorelSpace S] {vol : P → Measure S} [∀ p, IsFiniteMeasure (vol p)] {ι : Type*} {l : Filter ι}
  {r : ι → SimpleFunc S S}

/-- **In a small cell the chance per volume is nearly the greatest density**, for all parameters at
once.

* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the space; it is a compact metric space
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `J`: the ways to aim (implicit)
* `P`, `[TopologicalSpace P]`: the parameters
* `S`: the landings (implicit)
* `[CompactSpace P]`: they form a compact space
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of landings, the Borel sets
* `vol`, `[∀ (p : P), MeasureTheory.IsFiniteMeasure (vol p)]`: the volumes at each parameter; they
  are finite
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `f`, `hf`: the density; it is continuous in the way to aim, the parameter and the landing together
* `h0`: the density is not negative
* `hr`: the grids become ever finer
* `ε`, `hε`: the error that is allowed

The result holds for all parameters and all cells with a volume, for all indices that are far
enough. -/
theorem eventually_cell {f : J → P → S → ℝ}
    (hf : Continuous fun q : J × P × S => f q.1 q.2.1 q.2.2) (h0 : ∀ j p y, 0 ≤ f j p y)
    (hr : TendstoUniformly (fun n z => r n z) id l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ p z, (vol p).real (r n ⁻¹' {r n z}) ≠ 0 →
      |(⨆ j, ∫ z' in r n ⁻¹' {r n z}, f j p z' ∂vol p) / (vol p).real (r n ⁻¹' {r n z}) -
        ⨆ j, f j p z| ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := uniform_landing (Q := J × P) (f := fun q y => f q.1 q.2 y)
    (hf.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hr (δ / 2) (half_pos hδ)] with n hn p z hv
  set c : Set S := r n ⁻¹' {r n z} with hc
  have hcm : MeasurableSet c := (r n).measurableSet_fiber _
  have hv0 : 0 < (vol p).real c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
  -- all points of the cell are near `z`
  have hnear : ∀ z' ∈ c, dist z' z < δ := fun z' hz' => by
    have e : r n z' = r n z := hz'
    have h2 := hn z'
    have h3 := hn z
    rw [id, e] at h2
    rw [id, dist_comm] at h3
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hint : ∀ j, IntegrableOn (f j p) c (vol p) := fun j => by
    have hj : Continuous (f j p) :=
      hf.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    obtain ⟨M, hM⟩ := (isCompact_univ (X := S)).exists_bound_of_continuousOn hj.continuousOn
    exact (Integrable.of_bound hj.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun y => hM y (mem_univ y))).integrableOn
  have hconst : ∀ t : ℝ, ∫ _ in c, t ∂vol p = (vol p).real c * t := fun t => by
    rw [setIntegral_const, smul_eq_mul]
  have hup : ∀ j, ∫ z' in c, f j p z' ∂vol p ≤ (vol p).real c * ((⨆ j, f j p z) + ε) := fun j => by
    rw [← hconst]
    refine setIntegral_mono_on (hint j) (integrable_const _).integrableOn hcm fun z' hz' => ?_
    have h2 := (abs_lt.1 (h1 (j, p) z' z (hnear z' hz'))).2
    have h3 := le_greatest hf j p z
    linarith
  have hlow : ∀ j, (vol p).real c * (f j p z - ε) ≤ ∫ z' in c, f j p z' ∂vol p := fun j => by
    rw [← hconst]
    refine setIntegral_mono_on (integrable_const _).integrableOn (hint j) hcm fun z' hz' => ?_
    have h2 := (abs_lt.1 (h1 (j, p) z' z (hnear z' hz'))).1
    linarith
  have hR : 0 ≤ ⨆ j, f j p z := Real.iSup_nonneg fun j => h0 j p z
  have h2 : ⨆ j, ∫ z' in c, f j p z' ∂vol p ≤ (vol p).real c * ((⨆ j, f j p z) + ε) :=
    Real.iSup_le hup (mul_nonneg hv0.le (by linarith))
  have hbdd : BddAbove (range fun j => ∫ z' in c, f j p z' ∂vol p) :=
    ⟨_, by rintro _ ⟨j, rfl⟩; exact hup j⟩
  have h3 : ⨆ j, f j p z ≤ (⨆ j, ∫ z' in c, f j p z' ∂vol p) / (vol p).real c + ε := by
    refine ciSup_le fun j => ?_
    have h4 : (vol p).real c * (f j p z - ε) ≤ ⨆ j, ∫ z' in c, f j p z' ∂vol p :=
      (hlow j).trans (le_ciSup hbdd j)
    rw [mul_comm, ← le_div_iff₀ hv0] at h4
    linarith
  rw [abs_le]
  constructor
  · linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hv0]
    linarith [mul_comm ((vol p).real c) ((⨆ j, f j p z) + ε), add_comm ε (⨆ j, f j p z)]

/-- **What a small cell adds per volume is nearly what its points add**, for all parameters at once:
a weighted sum of powers of the greatest densities.

* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the space; it is a compact metric space
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `J`: the ways to aim (implicit)
* `P`, `[TopologicalSpace P]`: the parameters
* `S`: the landings (implicit)
* `[CompactSpace P]`: they form a compact space
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of landings, the Borel sets
* `vol`, `[∀ (p : P), MeasureTheory.IsFiniteMeasure (vol p)]`: the volumes at each parameter; they
  are finite
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[MeasurableSingletonClass S]`: single landings are measurable
* `κ`, `[Fintype κ]`: finitely many kinds of landing
* `f`, `hf`: the densities of each kind of landing; they are continuous in the way to aim, the
  parameter and the landing together
* `h0`: the densities are not negative
* `w`, `hw`: their weights; they are not negative
* `ζ`, `hζ`: the exponent; it is positive
* `hr`: the grids become ever finer
* `ε`, `hε`: the error that is allowed

The result holds for all parameters and almost all landings, for all indices that are far enough. -/
theorem eventually_dens [MeasurableSingletonClass S] {κ : Type*} [Fintype κ]
    {f : κ → J → P → S → ℝ} (hf : ∀ i, Continuous fun q : J × P × S => f i q.1 q.2.1 q.2.2)
    (h0 : ∀ i j p y, 0 ≤ f i j p y) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) {ζ : ℝ} (hζ : 0 < ζ)
    (hr : TendstoUniformly (fun n z => r n z) id l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ p, ∀ᵐ z ∂vol p,
      |∑ i, w i * ((⨆ j, ∫ z' in r n ⁻¹' {r n z}, f i j p z' ∂vol p) /
          (vol p).real (r n ⁻¹' {r n z})) ^ ζ - ∑ i, w i * (⨆ j, f i j p z) ^ ζ| ≤ ε := by
  set C : ℝ := ∑ i, w i with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => hw i
  have hε1 : 0 < ε / (C + 1) := div_pos hε (by linarith)
  -- one summand after the other
  have key : ∀ i, ∀ᶠ n in l, ∀ p z, (vol p).real (r n ⁻¹' {r n z}) ≠ 0 →
      |((⨆ j, ∫ z' in r n ⁻¹' {r n z}, f i j p z' ∂vol p) / (vol p).real (r n ⁻¹' {r n z})) ^ ζ -
        (⨆ j, f i j p z) ^ ζ| ≤ ε / (C + 1) := fun i => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_greatest (hf i)).continuousOn
    have hB' : ∀ p z, ⨆ j, f i j p z ≤ B := fun p z =>
      (le_abs_self _).trans (hB (p, z) (mem_univ _))
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := B + 1)).uniformContinuousOn_of_continuous
        ((continuous_id.rpow_const fun _ => Or.inr hζ.le).continuousOn (s := Icc 0 (B + 1))))
      _ hε1
    have hδ' : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    filter_upwards [eventually_cell (vol := vol) (hf i) (h0 i) hr hδ'] with n hn p z hv
    have h2 := hn p z hv
    have h3 : 0 ≤ ⨆ j, f i j p z := Real.iSup_nonneg fun j => h0 i j p z
    have h4 := hB' p z
    have h5 := (abs_le.1 (h2.trans (min_le_right _ _))).2
    refine (h1 _ ⟨div_nonneg (Real.iSup_nonneg fun j => integral_nonneg fun z' => h0 i j p z')
      measureReal_nonneg, by linarith⟩ _ ⟨h3, by linarith⟩ ?_).le
    rw [Real.dist_eq]
    exact (h2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  filter_upwards [eventually_all.2 key] with n hn p
  filter_upwards [ae_cell_ne_zero (vol p) (r n)] with z hz
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |w i * ((⨆ j, ∫ z' in r n ⁻¹' {r n z}, f i j p z' ∂vol p) /
          (vol p).real (r n ⁻¹' {r n z})) ^ ζ - w i * (⨆ j, f i j p z) ^ ζ|
      ≤ ∑ i, w i * (ε / (C + 1)) := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hn i p z hz) (hw i)
    _ = C * (ε / (C + 1)) := by rw [← Finset.sum_mul]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

omit [MeasurableSpace S] [BorelSpace S] [Nonempty J] [CompactSpace S] [CompactSpace P] in
/-- What a landing adds per volume is continuous in the parameter and the landing.

* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `J`, `P`, `S`, `[TopologicalSpace P]`, `[PseudoMetricSpace S]`, `κ`, `[Fintype κ]`, `f`, `hf`,
  `w`, `ζ`: as in `eventually_dens`
* `hζ`: the exponent; it is not negative

The result is a continuity. -/
theorem continuous_dens {κ : Type*} [Fintype κ] {f : κ → J → P → S → ℝ}
    (hf : ∀ i, Continuous fun q : J × P × S => f i q.1 q.2.1 q.2.2) (w : κ → ℝ) {ζ : ℝ}
    (hζ : 0 ≤ ζ) : Continuous fun q : P × S => ∑ i, w i * (⨆ j, f i j q.1 q.2) ^ ζ :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_greatest (hf i)).rpow_const fun _ => Or.inr hζ)

end WideGrid

end SafeAgents

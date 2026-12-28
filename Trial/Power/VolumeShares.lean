import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Trial.Power.GridTools

/-!
# Volumes that depend on the state, and where a landing leads

In a hierarchy of models a landing is a state at the level that has just moved, together with the
outcome of the hand-over of the levels that have ended. The volume of such a landing is the volume
of the state times the probability of the outcome, and this probability depends on where the levels
above stand. So for the metric on a continuum the volumes depend on the present state `x`, and a
landing `y` leads to a next state `next x y` that can keep parts of `x`.

* `Steady vol`: all volumes `vol x` are shares of one finite measure, with bounded densities that
  are continuous in `x` at almost every landing.
* `Lands vol next N`: besides, the next state depends continuously on the start and the landing, at
  almost every landing, and almost no landing leads into the set `N`.
* `Lands.continuous_integral`: then `∫ K(x, y) u(next x y) d vol_x(y)` is continuous in `x`, for
  continuous weights `K` and a bounded measurable `u` that is continuous outside of `N`.
* `Lands.tendsto_integral`: the integrals over ever finer grids tend to it uniformly in `x`.
* `Lands.same`: the simple case. The volume is always the same, and the landing is the next state.
-/

namespace SafeAgents

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace WideGrid

/-- **Volumes that are shares of one finite measure**, with bounded densities that depend
continuously on the state.

* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`: the volume of a set of landings, for each present state

The result is a proposition, the conjunction of the fields. -/
structure Steady {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] (vol : X → Measure Y) :
    Prop where
  /-- the common measure `Ψ`, the densities `g`, and a bound `B` of the densities -/
  exists_share : ∃ (Ψ : Measure Y) (g : X → Y → ℝ≥0) (B : ℝ≥0), IsFiniteMeasure Ψ ∧
    (∀ x, Measurable (g x)) ∧ (∀ x y, g x y ≤ B) ∧
      (∀ x, ∀ᵐ y ∂Ψ, ContinuousAt (fun x' => g x' y) x) ∧
        ∀ x, vol x = Ψ.withDensity fun y => (g x y : ℝ≥0∞)

/-- A volume that does not depend on the state.

* `X`, `Y`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`: as in `Steady`
* `Ψ`, `[MeasureTheory.IsFiniteMeasure Ψ]`: the measure; it is finite

The result is a steady family of volumes. -/
theorem Steady.const {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] (Ψ : Measure Y)
    [IsFiniteMeasure Ψ] : Steady fun _ : X => Ψ :=
  ⟨Ψ, fun _ _ => 1, 1, inferInstance, fun _ => measurable_const, fun _ _ => le_rfl,
    fun _ => Eventually.of_forall fun _ => continuousAt_const, fun _ => by
      simp only [ENNReal.coe_one, withDensity_const, one_smul]⟩

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace Y] {vol : X → Measure Y}

/-- The volumes of the whole space are bounded.

* `X`, `Y`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`, `vol`: as in `Steady`
* `hv`: the volumes; they are steady

The result is the existence of such a bound. -/
theorem Steady.exists_le (hv : Steady vol) : ∃ C : ℝ≥0, ∀ x, vol x univ ≤ C := by
  obtain ⟨Ψ, g, B, hΨ, -, hB, -, hg⟩ := hv.exists_share
  refine ⟨B * (Ψ univ).toNNReal, fun x => ?_⟩
  rw [hg x, withDensity_apply _ MeasurableSet.univ, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (measure_ne_top Ψ univ), ← lintegral_const]
  rw [Measure.restrict_univ]
  exact lintegral_mono fun y => ENNReal.coe_le_coe.2 (hB x y)

/-- Each volume is finite.

* `X`, `Y`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`, `vol`: as in `Steady`
* `hv`: the volumes; they are steady
* `x`: the present state

The result is that the volume is finite. -/
theorem Steady.finite (hv : Steady vol) (x : X) : IsFiniteMeasure (vol x) := by
  obtain ⟨C, hC⟩ := hv.exists_le
  exact ⟨(hC x).trans_lt ENNReal.coe_lt_top⟩

/-- The volumes of the whole space are bounded, as real numbers.

* `X`, `Y`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`, `vol`: as in `Steady`
* `hv`: the volumes; they are steady

The result is the existence of such a bound. -/
theorem Steady.exists_real_le (hv : Steady vol) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (vol x).real univ ≤ C := by
  obtain ⟨C, hC⟩ := hv.exists_le
  exact ⟨C, C.2, fun x => ENNReal.toReal_le_of_le_ofReal C.2 (by
    simpa only [ENNReal.ofReal_coe_nnreal] using hC x)⟩

variable {ι : Type*} {l : Filter ι} [FirstCountableTopology X]

/-- **The limit of an integral if the function and the volume change together**: with bounded
functions that converge at almost every landing.

* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`, `hv`: the volumes; they are steady
* `ι`, `l`: the index and how it runs (implicit)
* `[FirstCountableTopology X]`: each of them has a countable basis of neighbourhoods
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `G`, `g`: the functions, and their limit at `x₀` (implicit)
* `M`, `hM`: a bound of them
* `hm`: the functions are measurable
* `x₀`: the state in the limit
* `hG`: at almost every landing they tend to `g` if the state tends to `x₀` at the same time

The result is a limit. -/
theorem Steady.tendsto [l.IsCountablyGenerated] (hv : Steady vol) {G : ι → X → Y → ℝ} {g : Y → ℝ}
    {M : ℝ} (hm : ∀ n x, AEStronglyMeasurable (G n x) (vol x))
    (hM : ∀ᶠ n in l, ∀ x y, |G n x y| ≤ M) (x₀ : X)
    (hG : ∀ᵐ y ∂vol x₀, Tendsto (fun p : ι × X => G p.1 p.2 y) (l ×ˢ 𝓝 x₀) (𝓝 (g y))) :
    Tendsto (fun p : ι × X => ∫ y, G p.1 p.2 y ∂vol p.2) (l ×ˢ 𝓝 x₀)
      (𝓝 (∫ y, g y ∂vol x₀)) := by
  obtain ⟨Ψ, s, B, hΨ, hsm, hB, hsc, hs⟩ := hv.exists_share
  simp_rw [hs, integral_withDensity_eq_integral_smul (hsm _), NNReal.smul_def, smul_eq_mul]
  have hM' : ∀ᶠ p : ι × X in l ×ˢ 𝓝 x₀, ∀ y, |G p.1 p.2 y| ≤ M :=
    (hM.prod_inl _).mono fun p hp => hp p.2
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B : ℝ) * M)
    (Eventually.of_forall fun p => ?_) (hM'.mono fun p hp => Eventually.of_forall fun y => ?_)
    (integrable_const _) ?_
  · have h := hm p.1 p.2
    rw [hs, aestronglyMeasurable_withDensity_iff (hsm _)] at h
    exact h
  · rw [Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
    exact mul_le_mul (hB _ _) (hp y) (abs_nonneg _) B.2
  · rw [hs, ae_withDensity_iff (hsm x₀).coe_nnreal_ennreal] at hG
    filter_upwards [hG, hsc x₀] with y hy hc
    have hc' : Tendsto (fun p : ι × X => (s p.2 y : ℝ)) (l ×ˢ 𝓝 x₀) (𝓝 (s x₀ y)) :=
      (NNReal.continuous_coe.tendsto _).comp (hc.tendsto.comp tendsto_snd)
    by_cases h0 : s x₀ y = 0
    · rw [h0, NNReal.coe_zero] at hc' ⊢
      rw [zero_mul]
      refine squeeze_zero_norm' (a := fun p : ι × X => (s p.2 y : ℝ) * |M|) ?_ ?_
      · filter_upwards [hM'] with p hp
        rw [Real.norm_eq_abs, abs_mul, NNReal.abs_eq]
        exact mul_le_mul_of_nonneg_left ((hp y).trans (le_abs_self M)) (s p.2 y).2
      · simpa only [zero_mul] using hc'.mul_const |M|
    · exact hc'.mul (hy (ENNReal.coe_ne_zero.2 h0))

/-- An integral over the volume of a state is continuous in the state, for bounded functions that
are so at almost every landing.

* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`, `hv`: the volumes; they are steady
* `[FirstCountableTopology X]`: each of them has a countable basis of neighbourhoods
* `G`: the function (implicit)
* `M`, `hM`: a bound of them
* `hm`: the functions are measurable
* `hG`: it is continuous in the state at almost every landing

The result is a continuity. -/
theorem Steady.continuous (hv : Steady vol) {G : X → Y → ℝ} {M : ℝ}
    (hm : ∀ x, AEStronglyMeasurable (G x) (vol x)) (hM : ∀ x y, |G x y| ≤ M)
    (hG : ∀ x, ∀ᵐ y ∂vol x, ContinuousAt (fun x' => G x' y) x) :
    Continuous fun x => ∫ y, G x y ∂vol x := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h := hv.tendsto (l := (⊤ : Filter Unit)) (G := fun _ => G) (g := G x₀) (fun _ => hm)
    (Eventually.of_forall fun _ => hM) x₀ ((hG x₀).mono fun y hy => hy.tendsto.comp tendsto_snd)
  exact h.comp (f := fun x : X => ((), x)) (tendsto_top.prodMk tendsto_id)

/-- On a compact space of states the limits of such integrals are uniform.

* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`, `hv`: the volumes; they are steady
* `ι`, `l`: the index and how it runs (implicit)
* `[FirstCountableTopology X]`: each of them has a countable basis of neighbourhoods
* `[CompactSpace X]`: their space is compact
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `G`, `g`: the functions and their limits (implicit)
* `M`, `hM`: a bound of them
* `hm`: the functions are measurable
* `hG`: at almost every landing they tend to `g`, also if the state varies a little at the same time
* `hc`: the limit integral is continuous

The result is a uniform limit. -/
theorem Steady.tendstoUniformly [CompactSpace X] [l.IsCountablyGenerated] (hv : Steady vol)
    {G : ι → X → Y → ℝ} {g : X → Y → ℝ} {M : ℝ}
    (hm : ∀ n x, AEStronglyMeasurable (G n x) (vol x)) (hM : ∀ᶠ n in l, ∀ x y, |G n x y| ≤ M)
    (hG : ∀ x, ∀ᵐ y ∂vol x, Tendsto (fun p : ι × X => G p.1 p.2 y) (l ×ˢ 𝓝 x) (𝓝 (g x y)))
    (hc : Continuous fun x => ∫ y, g x y ∂vol x) :
    TendstoUniformly (fun n x => ∫ y, G n x y ∂vol x) (fun x => ∫ y, g x y ∂vol x) l := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  refine Tendsto.mono_right ?_ (nhds_le_uniformity (∫ y, g x y ∂vol x))
  exact ((hc.tendsto x).comp tendsto_snd).prodMk_nhds (hv.tendsto hm hM x (hG x))

/-- **Landings and the next states they lead to**, with a set `N` of states that almost no landing
leads to.

* `S`, `[TopologicalSpace S]`, `[MeasurableSpace S]`: as in `Tame` (`S` implicit)
* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `[TopologicalSpace Y]`: nearness of landings
* `vol`: the volumes
* `next`: the next state after each landing
* `N`: the exceptional set of next states

The result is a proposition, the conjunction of the fields. -/
structure Lands {X Y S : Type*} [TopologicalSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    [TopologicalSpace S] [MeasurableSpace S] (vol : X → Measure Y) (next : X → Y → S)
    (N : Set S) : Prop where
  /-- the volumes are shares of one measure -/
  steady : Steady vol
  /-- the next state is a measurable function of the landing -/
  next_meas : ∀ x, Measurable (next x)
  /-- it depends continuously on the start and the landing, at almost every landing -/
  next_cont : ∀ x, ∀ᵐ y ∂vol x, ContinuousAt (fun p : X × Y => next p.1 p.2) (x, y)
  /-- almost no landing leads into `N` -/
  next_null : ∀ x, ∀ᵐ y ∂vol x, next x y ∉ N

omit [FirstCountableTopology X] in
/-- The volumes can depend on the state through a continuous map.

* `X`, `Y`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`, `vol`, `hv`: as in `tendsto`
* `Z`, `[TopologicalSpace Z]`: other parameters
* `π`, `hπ`: the state that belongs to a parameter; it depends continuously on it

The result is a steady family of volumes. -/
theorem Steady.comp {Z : Type*} [TopologicalSpace Z] (hv : Steady vol) {π : Z → X}
    (hπ : Continuous π) : Steady fun z => vol (π z) := by
  obtain ⟨Ψ, g, B, hΨ, hm, hB, hc, hg⟩ := hv.exists_share
  exact ⟨Ψ, fun z => g (π z), B, hΨ, fun z => hm _, fun z => hB _, fun z => (hc (π z)).mono
    fun y hy => hy.comp (f := π) hπ.continuousAt, fun z => hg _⟩

variable {S : Type*} [TopologicalSpace Y] [TopologicalSpace S] [MeasurableSpace S]
  {next : X → Y → S} {N : Set S}

omit [FirstCountableTopology X] in
/-- Landings from states that are given by a continuous map.

* `S`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace X]`, `[MeasurableSpace Y]`,
  `vol`, `[TopologicalSpace Y]`, `next`, `N`: as in `Lands`
* `X`: the present states (implicit)
* `Y`: the landings (implicit)
* `Z`, `[TopologicalSpace Z]`: other parameters
* `hL`: the conditions on the volumes and on the next states
* `π`, `hπ`: the state that belongs to a parameter; it depends continuously on it

The result is the list of conditions. -/
theorem Lands.comp {Z : Type*} [TopologicalSpace Z] (hL : Lands vol next N) {π : Z → X}
    (hπ : Continuous π) : Lands (fun z => vol (π z)) (fun z => next (π z)) N where
  steady := hL.steady.comp hπ
  next_meas _ := hL.next_meas _
  next_cont z := (hL.next_cont (π z)).mono fun y hy =>
    ContinuousAt.comp (f := fun p : Z × Y => (π p.1, p.2)) (x := (z, y)) hy
      ((hπ.comp continuous_fst).prodMk continuous_snd).continuousAt
  next_null _ := hL.next_null _

omit [FirstCountableTopology X] in
/-- **The simple case**: one volume for all states, and the landing is the next state.

* `[TopologicalSpace X]`, `Y`, `[TopologicalSpace Y]`, `[MeasurableSpace Y]`: as in `Lands`
* `X`: the present states (implicit)
* `Ψ`, `[MeasureTheory.IsFiniteMeasure Ψ]`: the measure; it is finite
* `N`, `hN`: the exceptional set; it has no volume

The result is the list of conditions. -/
theorem Lands.same {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (Ψ : Measure Y)
    [IsFiniteMeasure Ψ] {N : Set Y} (hN : Ψ N = 0) :
    Lands (fun _ : X => Ψ) (fun _ y => y) N where
  steady := Steady.const Ψ
  next_meas _ := measurable_id
  next_cont _ := Eventually.of_forall fun _ => continuous_snd.continuousAt
  next_null _ := measure_eq_zero_iff_ae_notMem.1 hN

variable [CompactSpace X] [CompactSpace Y] [OpensMeasurableSpace Y]

/-- **The mean of a value at the next state is continuous in the present state**, for continuous
weights and a value that is continuous outside of `N`.

* `S`, `[TopologicalSpace S]`, `[MeasurableSpace S]`: as in `Tame` (`S` implicit)
* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`: the volumes; they are steady (implicit)
* `[FirstCountableTopology X]`: each of them has a countable basis of neighbourhoods
* `[TopologicalSpace Y]`: nearness of landings
* `next`: the next state after each landing (implicit)
* `N`: the exceptional set of next states (implicit)
* `[CompactSpace X]`: their space is compact
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `hL`: the conditions on the volumes and on the next states
* `K`, `hK`: the weights; they are continuous in the state and the landing together
* `u`, `hu`: the function of the next state; it is tame outside of `N`

The result is a continuity. -/
theorem Lands.continuous_integral (hL : Lands vol next N) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) {u : S → ℝ} (hu : Tame N u) :
    Continuous fun x => ∫ y, K x y * u (next x y) ∂vol x := by
  obtain ⟨M, hM⟩ := hu.bdd
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine hL.steady.continuous (M := |B| * |M|) (fun x => ?_) (fun x y => ?_) fun x => ?_
  · exact ((hK.comp (Continuous.prodMk_right x)).measurable.mul
      (hu.meas.comp (hL.next_meas x))).aestronglyMeasurable
  · rw [abs_mul]
    exact mul_le_mul ((hB (x, y) (mem_univ _)).trans (le_abs_self B))
      ((hM _).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg _)
  · filter_upwards [hL.next_cont x, hL.next_null x] with y h1 h2
    have h3 : ContinuousAt (fun x' => next x' y) x :=
      ContinuousAt.comp (f := fun x' : X => (x', y)) (x := x) h1
        (Continuous.prodMk_left y).continuousAt
    exact (hK.comp (Continuous.prodMk_left y)).continuousAt.mul
      (ContinuousAt.comp (f := fun x' => next x' y) (hu.cont _ h2) h3)

/-- **Means over ever finer grids tend to the mean over the continuum**, uniformly in the present
state: each landing is replaced by the point of its cell, and the weights and the values converge
uniformly.

* `S`, `[TopologicalSpace S]`, `[MeasurableSpace S]`: as in `Tame` (`S` implicit)
* `X`, `[TopologicalSpace X]`: the present states
* `Y`, `[MeasurableSpace Y]`: the landings
* `vol`: the volumes; they are steady (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `[FirstCountableTopology X]`: each of them has a countable basis of neighbourhoods
* `[TopologicalSpace Y]`: nearness of landings
* `next`: the next state after each landing (implicit)
* `N`: the exceptional set of next states (implicit)
* `[CompactSpace X]`: their space is compact
* `[CompactSpace Y]`: the space of the landings is compact
* `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `hL`: the conditions on the volumes and on the next states
* `r`: the grids (implicit)
* `hr`: the point of the cell of a landing tends to the landing
* `k`, `hkm`: the weights on the grids; they are measurable
* `K`, `hK`: the weights; they are continuous in the state and the landing together
* `hk`: they tend to `K`, uniformly in the state and at almost all landings
* `u`, `hu`: the function of the next state in the limit; it is tame outside of `N`
* `un`, `hun`: the functions on the grids; they tend to `u` uniformly

The result is a uniform limit. -/
theorem Lands.tendsto_integral [l.IsCountablyGenerated] (hL : Lands vol next N)
    {r : ι → SimpleFunc Y Y} (hr : ∀ z, Tendsto (fun n => r n z) l (𝓝 z)) {k : ι → X → Y → ℝ}
    {K : X → Y → ℝ} (hkm : ∀ n x, AEStronglyMeasurable (k n x) (vol x))
    (hK : Continuous fun p : X × Y => K p.1 p.2)
    (hk : ∀ ε > 0, ∀ᶠ n in l, ∀ x, ∀ᵐ z ∂vol x, |k n x z - K x z| ≤ ε) {u : S → ℝ}
    (hu : Tame N u) {un : ι → S → ℝ} (hun : TendstoUniformly un u l) :
    TendstoUniformly (fun n x => ∫ z, k n x z * un n (next x (r n z)) ∂vol x)
      (fun x => ∫ z, K x z * u (next x z) ∂vol x) l := by
  obtain ⟨M', hM'⟩ := hu.bdd
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨C, hC0, hC⟩ := hL.steady.exists_real_le
  set M := |M'| with hMd
  set B := |B'| with hBd
  have hM : ∀ x, |u x| ≤ M := fun x => (hM' x).trans (le_abs_self _)
  have hB : ∀ x y, |K x y| ≤ B := fun x y => (hB' (x, y) (mem_univ _)).trans (le_abs_self _)
  have hM0 : 0 ≤ M := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hwm : ∀ n x, Measurable fun z => un n (next x (r n z)) := fun n x =>
    ((r n).map fun y => un n (next x y)).measurable
  have hw : ∀ᶠ n in l, ∀ x z, |un n (next x (r n z))| ≤ M + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hun 1 one_pos] with n hn x z
    have h2 := hn (next x (r n z))
    rw [Real.dist_eq, abs_sub_comm] at h2
    have h3 := abs_sub_abs_le_abs_sub (un n (next x (r n z))) (u (next x (r n z)))
    linarith [hM (next x (r n z))]
  have hKm : ∀ x, Measurable (K x) := fun x => (hK.comp (Continuous.prodMk_right x)).measurable
  -- with the density in the limit
  have h1 : TendstoUniformly (fun n x => ∫ z, K x z * un n (next x (r n z)) ∂vol x)
      (fun x => ∫ z, K x z * u (next x z) ∂vol x) l := by
    refine hL.steady.tendstoUniformly (M := B * (M + 1))
      (G := fun n x z => K x z * un n (next x (r n z)))
      (fun n x => ((hKm x).mul (hwm n x)).aestronglyMeasurable)
      (hw.mono fun n hn x y => ?_) (fun x => ?_) (hL.continuous_integral hK hu)
    · rw [abs_mul]
      exact mul_le_mul (hB x y) (hn x y) (abs_nonneg _) hB0
    · filter_upwards [hL.next_cont x, hL.next_null x] with y h1 h2
      have h3 : Tendsto (fun p : ι × X => next p.2 (r p.1 y)) (l ×ˢ 𝓝 x) (𝓝 (next x y)) :=
        h1.tendsto.comp (tendsto_snd.prodMk_nhds ((hr y).comp tendsto_fst))
      have h4 : TendstoUniformly (fun p : ι × X => un p.1) u (l ×ˢ 𝓝 x) := fun V hV =>
        tendsto_fst.eventually (hun V hV)
      exact (((hK.comp (Continuous.prodMk_left y)).tendsto x).comp tendsto_snd).mul
        (h4.tendsto_comp (hu.cont _ h2) h3)
  -- the error of the densities
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  set e₁ : ℝ := ε / (2 * ((M + 1) * C + 1)) with he₁
  have hden : 0 < 2 * ((M + 1) * C + 1) := by positivity
  have he₁0 : 0 < e₁ := div_pos hε hden
  have h2 : e₁ * ((M + 1) * C) < ε / 2 := by
    have : e₁ * (2 * ((M + 1) * C + 1)) = ε := div_mul_cancel₀ _ hden.ne'
    nlinarith
  filter_upwards [h1 (ε / 2) (half_pos hε), hk e₁ he₁0, hw] with n h1n hkn hwn x
  have := hL.steady.finite x
  have i2 : Integrable (fun z => K x z * un n (next x (r n z))) (vol x) :=
    Integrable.of_bound ((hKm x).mul (hwm n x)).aestronglyMeasurable (B * (M + 1))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hB x z) (hwn x z) (abs_nonneg _) hB0)
  have i1 : Integrable (fun z => k n x z * un n (next x (r n z))) (vol x) := by
    refine Integrable.of_bound ((hkm n x).mul (hwm n x).aestronglyMeasurable)
      ((B + e₁) * (M + 1)) ?_
    filter_upwards [hkn x] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    have h3 := abs_sub_abs_le_abs_sub (k n x z) (K x z)
    have h4 := hB x z
    exact mul_le_mul (by linarith) (hwn x z) (abs_nonneg _) (by positivity)
  have h5 : ‖∫ z, (K x z * un n (next x (r n z)) - k n x z * un n (next x (r n z))) ∂vol x‖ ≤
      e₁ * (M + 1) * (vol x).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hkn x] with z hz
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    exact mul_le_mul hz (hwn x z) (abs_nonneg _) he₁0.le
  rw [integral_sub i2 i1, Real.norm_eq_abs, ← Real.dist_eq] at h5
  have h6 : e₁ * (M + 1) * (vol x).real univ ≤ e₁ * ((M + 1) * C) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC x) (by linarith)) he₁0.le
  exact (dist_triangle _ _ _).trans_lt (by linarith [h1n x])

end WideGrid

end SafeAgents

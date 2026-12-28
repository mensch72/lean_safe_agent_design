import Trial.Power.VolumeShares
import Trial.Power.GridTools
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Means over the landings of a function that is only measurable

On a continuum of states the mean of a function of the next state is continuous in the present state
if the function is continuous outside of a border that almost no landing hits
(`Lands.continuous_integral`). If a robot picks one of several solutions at each state, what it
picks can jump anywhere, and then the numbers at the next state are only measurable. This file shows
that their mean is still a measurable function of the present state.

* `landLaw`: the law of the next state, with the chances of the landings as weights.
* **`measurable_landLaw`**: it is a measurable function of the present state. *Reason:* the
  integrals of continuous functions are continuous in the present state; the indicators of closed
  sets are limits of such functions; and the closed sets generate the measurable ones.
* **`Lands.measurable_integral`**, `Lands.tame_integral`: so the mean of a bounded measurable
  function of the next state is measurable, and bounded.
* `tame_comp`, `tame_comp_ge`: a continuous function of finitely many bounded measurable functions
  is bounded and measurable.
-/

namespace SafeAgents

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace WideGrid

section Landing

variable {X Y S : Type*} [TopologicalSpace X] [MeasurableSpace Y] {vol : X → Measure Y}
  [FirstCountableTopology X] [TopologicalSpace Y] [TopologicalSpace S] [MeasurableSpace S]
  {next : X → Y → S} {N : Set S} [CompactSpace X] [CompactSpace Y] [OpensMeasurableSpace Y]

/-- **The law of the next state**, with the chances of the landings as weights. Its mass need not be
1.

* `X`: the present states (implicit)
* `Y`: the landings (implicit)
* `S`: the next states (implicit)
* `[MeasurableSpace Y]`: the sets of landings that have a volume
* `[MeasurableSpace S]`: the sets of next states that have a measure
* `vol`: the volume on the landings, for each present state
* `next`: the next state after a landing
* `K`: the chance of a landing per volume
* `x`: the present state

The result is a measure on the next states. -/
noncomputable def landLaw (vol : X → Measure Y) (next : X → Y → S) (K : X → Y → ℝ) (x : X) :
    Measure S :=
  ((vol x).withDensity fun y => ENNReal.ofReal (K x y)).map (next x)

omit [FirstCountableTopology X] in
/-- The law of the next state has a finite mass.

* `[TopologicalSpace Y]`, `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `X`, `Y`, `S`, `[MeasurableSpace Y]`, `vol`, `[MeasurableSpace S]`, `next`, `K`, `x`: as in
  `landLaw`
* `[TopologicalSpace X]`: nearness of present states
* `[TopologicalSpace S]`: nearness of next states
* `N`: a border that almost no landing hits (implicit)
* `[CompactSpace X]`: the space of the present states is compact
* `[CompactSpace Y]`: the space of the landings is compact
* `hL`: the volumes and the next states depend continuously on the present state, outside of the
  border
* `hK`: `K` is continuous in the present state and the landing

The result says that a mass is finite. -/
theorem finite_landLaw (hL : Lands vol next N) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) (x : X) :
    IsFiniteMeasure (landLaw vol next K x) := by
  have := hL.steady.finite x
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have h1 : Integrable (K x) (vol x) :=
    Integrable.of_bound (hK.comp (Continuous.prodMk_right x)).measurable.aestronglyMeasurable B
      (Eventually.of_forall fun y => hB (x, y) (mem_univ _))
  have := isFiniteMeasure_withDensity_ofReal h1.2
  unfold landLaw
  infer_instance

omit [FirstCountableTopology X] [TopologicalSpace S] [CompactSpace X] [CompactSpace Y] in
/-- An integral over the law of the next state is one over the landings.

* `[TopologicalSpace Y]`, `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `X`, `Y`, `S`, `[MeasurableSpace Y]`, `vol`, `[MeasurableSpace S]`, `next`, `K`, `x`: as in
  `landLaw`
* `[TopologicalSpace X]`: nearness of present states
* `hn`: the next state is a measurable function of the landing
* `hK`: `K` is continuous in the present state and the landing
* `h0`: `K` is not negative
* `u`, `hu`: a function of the next state; it is measurable

The result is an equality. -/
theorem integral_landLaw (hn : ∀ x, Measurable (next x)) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) (h0 : ∀ x y, 0 ≤ K x y) {u : S → ℝ}
    (hu : Measurable u) (x : X) :
    ∫ s, u s ∂landLaw vol next K x = ∫ y, K x y * u (next x y) ∂vol x := by
  have h1 : Measurable (K x) := (hK.comp (Continuous.prodMk_right x)).measurable
  unfold landLaw
  rw [integral_map (hn x).aemeasurable hu.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h1.ennreal_ofReal
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show (ENNReal.ofReal (K x y)).toReal * _ = _
  rw [ENNReal.toReal_ofReal (h0 x y)]

variable [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace S] [BorelSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S]

/-- **The law of the next state is a measurable function of the present state.**

* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace X]`, `[FirstCountableTopology X]`, `[CompactSpace X]`: the present states form
  a compact space, and each has a countable basis of neighbourhoods
* `[MeasurableSpace X]`, `[OpensMeasurableSpace X]`: open sets of present states are measurable
* `[TopologicalSpace Y]`, `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `X`: the present states (implicit)
* `Y`: the landings (implicit)
* `S`: the next states (implicit)
* `[MeasurableSpace Y]`: the sets of landings that have a volume
* `vol`: the volume on the landings, for each present state (implicit)
* `next`: the next state after a landing (implicit)
* `N`: a border that almost no landing hits (implicit)
* `[CompactSpace Y]`: the space of the landings is compact
* `hL`: the volumes and the next states depend continuously on the present state, outside of the
  border
* `K`: the chance of a landing per volume (implicit)
* `hK`: `K` is continuous in the present state and the landing
* `h0`: `K` is not negative

The result is a measurable function. -/
theorem measurable_landLaw (hL : Lands vol next N) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) (h0 : ∀ x y, 0 ≤ K x y) :
    Measurable (landLaw vol next K) := by
  have hfin := finite_landLaw hL hK
  have h1 : ∀ f : S →ᵇ ℝ≥0, Measurable fun x => ∫⁻ s, f s ∂landLaw vol next K x := fun f => by
    have h2 : ∀ x, ∫⁻ s, f s ∂landLaw vol next K x =
        ENNReal.ofReal (∫ y, K x y * (f (next x y) : ℝ) ∂vol x) := fun x => by
      have h5 := integral_landLaw (vol := vol) hL.next_meas hK h0 (u := fun s => (f s : ℝ))
        (NNReal.continuous_coe.comp f.continuous).measurable x
      rw [← h5, ← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,
        ENNReal.ofReal_toReal (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ f).ne]
    rw [funext h2]
    exact (hL.continuous_integral hK (Tame.of_continuous
      (NNReal.continuous_coe.comp f.continuous) N)).measurable.ennreal_ofReal
  have h3 : ∀ F : Set S, IsClosed F → Measurable fun x => landLaw vol next K x F := fun F hF =>
    measurable_of_tendsto_metrizable (fun n => h1 (hF.apprSeq n))
      (tendsto_pi_nhds.2 fun x => HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _)
  refine Measurable.measure_of_isPiSystem (S := {F : Set S | IsClosed F}) ?_ isPiSystem_isClosed
    (fun F hF => h3 F hF) (h3 univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := S), borel_eq_generateFrom_isClosed]

/-- **The mean of a bounded measurable function of the next state is a measurable function of the
present state.**

* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace X]`, `[FirstCountableTopology X]`, `[CompactSpace X]`: the present states form
  a compact space, and each has a countable basis of neighbourhoods
* `[MeasurableSpace X]`, `[OpensMeasurableSpace X]`: open sets of present states are measurable
* `[TopologicalSpace Y]`, `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `X`, `Y`, `S`, `[MeasurableSpace Y]`, `vol`, `next`, `N`, `[CompactSpace Y]`, `hL`, `K`, `hK`: as
  in `measurable_landLaw`
* `u`, `hu`, `hb`: a function of the next state; it is bounded and measurable

The result is a measurable function. -/
theorem Lands.measurable_integral (hL : Lands vol next N) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) {u : S → ℝ} (hu : Measurable u)
    (hb : ∃ M, ∀ s, |u s| ≤ M) : Measurable fun x => ∫ y, K x y * u (next x y) ∂vol x := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |K x y| ≤ B :=
    ⟨|B'|, abs_nonneg _, fun x y => (hB' (x, y) (mem_univ _)).trans (le_abs_self _)⟩
  have key : ∀ {k : X → Y → ℝ}, (Continuous fun p : X × Y => k p.1 p.2) → (∀ x y, 0 ≤ k x y) →
      Measurable fun x => ∫ y, k x y * u (next x y) ∂vol x := fun {k} hk h0 => by
    let κ : ProbabilityTheory.Kernel X S := ⟨landLaw vol next k, measurable_landLaw hL hk h0⟩
    have h1 : StronglyMeasurable fun x => ∫ s, u s ∂κ x :=
      hu.stronglyMeasurable.integral_kernel
    have h2 : (fun x => ∫ y, k x y * u (next x y) ∂vol x) = fun x => ∫ s, u s ∂κ x :=
      funext fun x => (integral_landLaw hL.next_meas hk h0 hu x).symm
    rw [h2]
    exact h1.measurable
  have h3 : ∀ x, ∫ y, K x y * u (next x y) ∂vol x =
      ∫ y, (K x y + B) * u (next x y) ∂vol x - ∫ y, B * u (next x y) ∂vol x := fun x => by
    have := hL.steady.finite x
    have h4 : Integrable (fun y => u (next x y)) (vol x) :=
      Integrable.of_bound (hu.comp (hL.next_meas x)).aestronglyMeasurable M
        (Eventually.of_forall fun y => hM _)
    have h5 : Integrable (fun y => K x y * u (next x y)) (vol x) :=
      h4.bdd_mul (hK.comp (Continuous.prodMk_right x)).measurable.aestronglyMeasurable
        (Eventually.of_forall fun y => hB x y)
    have h6 : Integrable (fun y => (K x y + B) * u (next x y)) (vol x) :=
      (h5.add (h4.const_mul B)).congr (Eventually.of_forall fun y => (add_mul _ _ _).symm)
    rw [← integral_sub h6 (h4.const_mul B)]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [funext h3]
  exact (key (hK.add continuous_const) fun x y => by
    linarith [hB x y, neg_abs_le (K x y)]).sub (key continuous_const fun _ _ => hB0)

/-- The mean of a bounded measurable function of the next state is bounded and measurable.

* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace X]`, `[FirstCountableTopology X]`, `[CompactSpace X]`: the present states form
  a compact space, and each has a countable basis of neighbourhoods
* `[MeasurableSpace X]`, `[OpensMeasurableSpace X]`: open sets of present states are measurable
* `[TopologicalSpace Y]`, `[OpensMeasurableSpace Y]`: open sets of landings are measurable
* `X`, `Y`, `S`, `[MeasurableSpace Y]`, `vol`, `next`, `N`, `[CompactSpace Y]`, `hL`, `K`, `hK`: as
  in `measurable_landLaw`
* `u`, `hu`: a function of the next state; it is bounded and measurable

The result says that a function is bounded and measurable. -/
theorem Lands.tame_integral (hL : Lands vol next N) {K : X → Y → ℝ}
    (hK : Continuous fun p : X × Y => K p.1 p.2) {u : S → ℝ} (hu : Tame univ u) :
    Tame univ fun x => ∫ y, K x y * u (next x y) ∂vol x := by
  obtain ⟨M, hM⟩ := hu.bdd
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨C, hC, hvC⟩ := hL.steady.exists_real_le
  refine ⟨⟨|B| * |M| * C, fun x => ?_⟩, hL.measurable_integral hK hu.meas ⟨M, hM⟩,
    fun x hx => absurd (mem_univ x) hx⟩
  have := hL.steady.finite x
  have h1 : ∀ y, ‖K x y * u (next x y)‖ ≤ |B| * |M| := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hB (x, y) (mem_univ _)).trans (le_abs_self B))
      ((hM _).trans (le_abs_self M)) (abs_nonneg _) (abs_nonneg _)
  exact (norm_integral_le_of_norm_le_const (μ := vol x) (Eventually.of_forall h1)).trans
    (mul_le_mul_of_nonneg_left (hvC x) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))

end Landing

section Bounded

variable {S κ : Type*} [TopologicalSpace S] [MeasurableSpace S] [Fintype κ]

/-- A continuous function of finitely many bounded measurable functions is bounded and measurable.

* `S`: what everything depends on (implicit)
* `κ`, `[Fintype κ]`: the names of the functions, finitely many
* `[TopologicalSpace S]`, `[MeasurableSpace S]`: its nearness and its measurable sets
* `g`, `hg`: what is made of their values; it is continuous
* `f`, `hf`: the functions; they are bounded and measurable

The result says that a function is bounded and measurable. -/
theorem tame_comp {g : (κ → ℝ) → ℝ} (hg : Continuous g) {f : κ → S → ℝ}
    (hf : ∀ i, Tame univ (f i)) : Tame univ fun x => g fun i => f i x :=
  (tendsto_comp_continuous (l := (⊥ : Filter Unit)) hg hf (fn := fun _ => f)
    fun _ _ _ => eventually_bot).1

/-- A function of finitely many bounded measurable functions is bounded and measurable, if they are
all at least `c` and it is continuous where all its arguments are at least `c`.

* `S`, `κ`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[Fintype κ]`, `g`, `f`, `hf`: as in
  `tame_comp`
* `c`, `hc`: a number that no function falls below
* `hg`: what is made of their values; it is continuous where all of them are at least `c`

The result says that a function is bounded and measurable. -/
theorem tame_comp_ge {c : ℝ} {g : (κ → ℝ) → ℝ} (hg : ContinuousOn g {v | ∀ i, c ≤ v i})
    {f : κ → S → ℝ} (hf : ∀ i, Tame univ (f i)) (hc : ∀ i x, c ≤ f i x) :
    Tame univ fun x => g fun i => f i x :=
  (tendsto_comp_ge (l := (⊥ : Filter Unit)) hg hf (fn := fun _ => f)
    (fun _ _ _ => eventually_bot) hc eventually_bot).1

end Bounded

end WideGrid

end SafeAgents

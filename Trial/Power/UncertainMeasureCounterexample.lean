import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity
import Trial.Power.UncertainLearning

open scoped unitInterval ENNReal
open MeasureTheory Set
namespace SafeAgents.Uncertain.MeasureCounterexample

noncomputable def invLikelihood (x : unitInterval) : ℝ := (x : ℝ)⁻¹

theorem measurable_invLikelihood : Measurable invLikelihood := by
  exact measurable_subtype_coe.inv

theorem invLikelihood_not_integrable :
    ¬ Integrable invLikelihood (volume : Measure unitInterval) := by
  rw [unitInterval.volume_def]
  change ¬ Integrable ((fun x : ℝ => x⁻¹) ∘ Subtype.val) (volume.comap Subtype.val)
  rw [← integrableOn_iff_comap_subtypeVal (μ := (volume : Measure ℝ))
    (f := fun x : ℝ => x⁻¹) measurableSet_Icc]
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  simp [intervalIntegrable_inv_iff]

theorem invLikelihood_mul_coe_ae :
    (fun x : unitInterval => invLikelihood x * (x : ℝ)) =ᵐ[volume] (fun _ => 1) := by
  filter_upwards [Measure.ae_ne (volume : Measure unitInterval) 0] with x hx
  have hx' : (x : ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
  simp [invLikelihood, hx']

theorem integral_invLikelihood_mul_coe :
    ∫ x : unitInterval, invLikelihood x * (x : ℝ) = 1 := by
  rw [integral_congr_ae invLikelihood_mul_coe_ae]
  simp [integral_const]

/-- The real Bochner integral used as a naive seen chance. -/
noncomputable def naiveSeen (l : unitInterval → ℝ) : ℝ := ∫ x, l x ∂volume

/-- The naive real-valued posterior density, with Lean's division by zero. -/
noncomputable def naiveBelief (l : unitInterval → ℝ) (x : unitInterval) : ℝ :=
  l x / naiveSeen l

theorem naiveSeen_invLikelihood : naiveSeen invLikelihood = 0 := by
  exact integral_undef invLikelihood_not_integrable

theorem naive_bayes_identity_counterexample :
    naiveSeen invLikelihood *
        (∫ x : unitInterval, naiveBelief invLikelihood x * (x : ℝ)) ≠
      ∫ x : unitInterval, invLikelihood x * (x : ℝ) := by
  have hzero : (fun x : unitInterval => naiveBelief invLikelihood x * (x : ℝ)) =
      fun _ => 0 := by
    funext x
    simp [naiveBelief, naiveSeen_invLikelihood]
  rw [hzero, naiveSeen_invLikelihood, zero_mul]
  simp [integral_invLikelihood_mul_coe]

theorem invLikelihood_pos_ae : ∀ᵐ x : unitInterval ∂volume, 0 < invLikelihood x := by
  filter_upwards [Measure.ae_ne (volume : Measure unitInterval) 0] with x hx
  have hx' : (x : ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx')
  exact inv_pos.mpr hxpos

/-- A zero-integral density gives the zero measure, not a probability posterior. -/
theorem withDensity_eq_zero_of_lintegral_eq_zero {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {l : M → ℝ≥0∞} (hl : AEMeasurable l μ)
    (hZ : ∫⁻ m, l m ∂μ = 0) : μ.withDensity l = 0 := by
  rw [withDensity_eq_zero_iff hl]
  exact (lintegral_eq_zero_iff' hl).mp hZ

theorem not_isProbabilityMeasure_withDensity_of_lintegral_eq_zero {M : Type*}
    [MeasurableSpace M] {μ : Measure M} {l : M → ℝ≥0∞} (hl : AEMeasurable l μ)
    (hZ : ∫⁻ m, l m ∂μ = 0) : ¬ IsProbabilityMeasure (μ.withDensity l) := by
  rw [withDensity_eq_zero_of_lintegral_eq_zero hl hZ]
  intro h
  have h' := h.measure_univ
  simpa using h'

/-- The non-integrable likelihood plus an integrable constant is still non-integrable. -/
theorem invLikelihood_add_one_not_integrable :
    ¬ Integrable (fun x : unitInterval => invLikelihood x + 1) volume := by
  intro h
  apply invLikelihood_not_integrable
  have h' := h.sub (integrable_const (1 : ℝ))
  have h'' : Integrable (fun x : unitInterval => (invLikelihood x + 1) - 1) volume := by
    exact h'
  have heq : (fun x : unitInterval => (invLikelihood x + 1) - 1) = invLikelihood := by
    funext x
    ring
  rwa [heq] at h''

/-- Integral linearity fails if its integrability hypothesis is dropped. -/
theorem integral_add_without_integrability_counterexample :
    (∫ x : unitInterval, (invLikelihood x + 1)) ≠
      (∫ x : unitInterval, invLikelihood x) + (∫ x : unitInterval, (1 : ℝ)) := by
  rw [integral_undef invLikelihood_add_one_not_integrable,
    integral_undef invLikelihood_not_integrable]
  simp [integral_const]
end SafeAgents.Uncertain.MeasureCounterexample

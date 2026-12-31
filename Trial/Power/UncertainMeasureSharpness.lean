import Trial.Power.UncertainMeasureMetric
import Trial.Power.UncertainMeasureCounterexample

/-!
# Sharpness of the general-measure aggregate time rule

This file records a concrete failure of the aggregate belief time rule when the
per-model powerlessness functions are not integrable.  The model space is the
probability space `unitInterval` with Lebesgue volume, the situation type is
`Unit`, and the per-model `TimeRule` holds at every model with common discount
`1 / 2`, `κ = 2`, and deterministic transition.  The per-model powerlessness is
`2 ^ (-η P x) = 1 / x`, which is measurable and positive a.e. but not integrable.

Because Lean's Bochner integral assigns `0` to a non-integrable function, both
aggregate integrals are `0`; after `levelL` the two aggregate levels become `0`
with powerlessness `1`.  The aggregate `TimeRule` would then demand
`1 = 2 * (1 - 1 / 2) * 1 + (1 / 2) * 1`, i.e. `1 = 3 / 2`, which is false.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace SafeAgents

open WholeLow WholeAgg Finset

namespace Uncertain.MeasureSharpness

open MeasureCounterexample

/-- The present power whose powerlessness at exponent `1` is `1 / x`. -/
noncomputable def badPresent (x : unitInterval) : ℝ :=
  Real.logb 2 (x : ℝ)

/-- The long-term power corresponding to `κ = 2`: subtracting `1` multiplies
powerlessness by `2`. -/
noncomputable def badLong (x : unitInterval) : ℝ :=
  badPresent x - 1

theorem lowOf_badPresent (x : unitInterval) :
    lowOf 1 (badPresent x) =
      if (x : ℝ) = 0 then 1 else ((x : ℝ)⁻¹) := by
  by_cases hx : (x : ℝ) = 0
  · simp [badPresent, hx, lowOf]
  · have hxpos : 0 < (x : ℝ) :=
      lt_of_le_of_ne x.2.1 (Ne.symm hx)
    simp only [badPresent, if_neg hx, lowOf, one_mul]
    rw [Real.rpow_neg (le_of_lt two_pos),
      Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) hxpos]

theorem lowOf_badLong (x : unitInterval) :
    lowOf 1 (badLong x) = 2 * lowOf 1 (badPresent x) := by
  have h : badLong x = badPresent x + (-1) := by
    unfold badLong
    ring
  rw [h, lowOf_add]
  have hneg : lowOf 1 (-1) = 2 := by
    unfold lowOf
    norm_num
  rw [hneg]
  ring

theorem measurable_badPresent : Measurable badPresent := by
  unfold badPresent Real.logb
  exact (Real.measurable_log.comp measurable_subtype_coe).div_const (Real.log 2)

theorem lowOf_badPresent_ae :
    (fun x : unitInterval => lowOf 1 (badPresent x)) =ᵐ[volume] invLikelihood := by
  filter_upwards [Measure.ae_ne (volume : Measure unitInterval) 0] with x hx
  have hx' : (x : ℝ) ≠ 0 := fun h => hx (Subtype.ext h)
  rw [lowOf_badPresent x, if_neg hx']
  rfl

theorem measurable_lowOf_badPresent : Measurable fun x : unitInterval => lowOf 1 (badPresent x) := by
  have h : (fun x : unitInterval => lowOf 1 (badPresent x)) =
      fun x => (2 : ℝ) ^ (-(1 * badPresent x)) := rfl
  rw [h]
  exact (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).measurable.comp
    (measurable_const.mul measurable_badPresent).neg

theorem not_integrable_lowOf_badPresent :
    ¬ Integrable (fun x : unitInterval => lowOf 1 (badPresent x)) volume := by
  intro h
  apply invLikelihood_not_integrable
  exact h.congr lowOf_badPresent_ae

theorem not_integrable_lowOf_badLong :
    ¬ Integrable (fun x : unitInterval => lowOf 1 (badLong x)) volume := by
  intro h
  have h' : Integrable (fun x : unitInterval => 2 * lowOf 1 (badPresent x)) volume := by
    refine h.congr ?_
    filter_upwards with x
    exact lowOf_badLong x
  have hhalf : Integrable (fun x : unitInterval => (1 / 2 : ℝ) *
      (2 * lowOf 1 (badPresent x))) volume := h'.const_mul (1 / 2 : ℝ)
  apply not_integrable_lowOf_badPresent
  refine hhalf.congr ?_
  filter_upwards with x
  ring

theorem integral_lowOf_badPresent_eq_zero :
    (∫ x : unitInterval, lowOf 1 (badPresent x) ∂volume) = 0 := by
  rw [integral_congr_ae lowOf_badPresent_ae]
  exact integral_undef invLikelihood_not_integrable

theorem integral_lowOf_badLong_eq_zero :
    (∫ x : unitInterval, lowOf 1 (badLong x) ∂volume) = 0 := by
  apply integral_undef
  exact not_integrable_lowOf_badLong

theorem bad_model_timeRule (x : unitInterval) :
    TimeRule 1 2 (fun _ : Unit => (1 / 2 : ℝ)) (fun _ _ : Unit => (1 : ℝ))
      (fun _ => badPresent x) (fun _ => badLong x) := by
  intro s
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [lowOf_badLong x]
  ring

/-- Aggregate present level for the non-integrable family. -/
noncomputable def badPagg : ℝ :=
  MeasureMetric.levelPMeasure 1 (volume : Measure unitInterval) (fun x => badPresent x)

/-- Aggregate long-term level for the non-integrable family. -/
noncomputable def badLagg : ℝ :=
  MeasureMetric.levelPMeasure 1 (volume : Measure unitInterval) (fun x => badLong x)

theorem badPagg_eq_zero : badPagg = 0 := by
  unfold badPagg MeasureMetric.levelPMeasure
  rw [integral_lowOf_badPresent_eq_zero]
  simp [levelL]

theorem badLagg_eq_zero : badLagg = 0 := by
  unfold badLagg MeasureMetric.levelPMeasure
  rw [integral_lowOf_badLong_eq_zero]
  simp [levelL]

/-- Even though the per-model `TimeRule` holds at every model and all involved
functions are measurable, the aggregate rule fails without integrability. -/
theorem aggregate_timeRule_failure :
    ¬ TimeRule 1 2 (fun _ : Unit => (1 / 2 : ℝ)) (fun _ _ : Unit => (1 : ℝ))
      (fun _ => badPagg) (fun _ => badLagg) := by
  intro h
  have hs := h ()
  simp only [Finset.univ_unique, Finset.sum_singleton] at hs
  rw [badLagg_eq_zero, badPagg_eq_zero] at hs
  norm_num [lowOf] at hs

end Uncertain.MeasureSharpness

end SafeAgents

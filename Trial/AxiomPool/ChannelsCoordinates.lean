import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The pool of axioms without goals: a continuum of outcomes in other coordinates (trial, for review)

If the outcomes form a continuum (a position, a temperature), no single outcome has a positive
chance. The count of the note then becomes an integral: with a measure `μ` of the volumes and the
densities `p_a` of the options relative to it,

`V = 1 + ∫ (sup_a p_a(y))^ζ dμ(y)`,

since `w (m/w)^ζ = w^(1−ζ) m^ζ` for finitely many outcomes.

* `continuum_coordinates`: **other coordinates for the same outcomes change nothing**, if the
  volumes go along with the outcomes (the axiom `AxiomCoordinates` of `ChannelsSplit.lean`, for a
  continuum).
* `not_continuum_length`: the reading in which the volume is the length in the coordinates that are
  used: for `ζ ≠ 1` it fails, already if a length is measured in another unit.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `continuumCount`.
-/

namespace SafeAgents

namespace Pool

open MeasureTheory

/-- **the note's count for a continuum of outcomes.**

* `A`: the options (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `Ω`: the outcomes, `A`: the options (implicit)
* `ζ`: the exponent
* `μ`: the measure of the volumes
* `p`: the density of the outcome under each option, relative to `μ`

The result is `1 + ∫ (sup_a p_a(y))^ζ dμ(y)`; the 1 is the goal to stay. -/
noncomputable def continuumCount {Ω A : Type*} [MeasurableSpace Ω] (ζ : ℝ) (μ : Measure Ω)
    (p : A → Ω → ℝ) : ℝ := 1 + ∫ y, (⨆ a, p a y) ^ ζ ∂μ

/-- **other coordinates for the same outcomes change nothing**, if the volumes go along: the
densities relative to them then stay the same numbers.

* `A`: the options (implicit)
* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`: the measurable sets of `Ω`; the measurable sets of
  `Ω'`
* `Ω`, `Ω'`: the outcomes in the old and the new coordinates, `A`: the options (implicit)
* `ζ`: the exponent
* `μ`: the measure of the volumes in the old coordinates
* `p`: the density of the outcome under each option, relative to `μ`
* `φ`: the change of coordinates, one to one and measurable in both directions

The result is the equation between the counts. -/
theorem continuum_coordinates {Ω Ω' A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (ζ : ℝ)
    (μ : Measure Ω) (p : A → Ω → ℝ) (φ : Ω ≃ᵐ Ω') :
    continuumCount ζ (μ.map φ) (fun a z => p a (φ.symm z)) = continuumCount ζ μ p := by
  unfold continuumCount
  rw [integral_map_equiv]
  simp

/-- the count of one option whose outcome is spread evenly over an interval, with the length as the
volume.

* `hζ`, `hb`: `0 < ζ`; `0 < b`
* `ζ`: the exponent, with `hζ`: positive
* `b`: the length of the interval, with `hb`: positive

The result: the count is `1 + b^(1−ζ)`. -/
theorem continuum_even {ζ : ℝ} (hζ : 0 < ζ) {b : ℝ} (hb : 0 < b) :
    continuumCount ζ volume (fun _ : Unit => (Set.Ioc 0 b).indicator fun _ => 1 / b)
      = 1 + b ^ (1 - ζ) := by
  have e : (fun y : ℝ => (⨆ _ : Unit, (Set.Ioc 0 b).indicator (fun _ => 1 / b) y) ^ ζ)
      = (Set.Ioc 0 b).indicator fun _ => (1 / b) ^ ζ := by
    funext y
    rw [ciSup_const]
    by_cases hy : y ∈ Set.Ioc 0 b
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Real.zero_rpow hζ.ne']
  unfold continuumCount
  rw [e, integral_indicator_const _ measurableSet_Ioc, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hb.le, smul_eq_mul, Real.div_rpow zero_le_one hb.le, Real.one_rpow,
    Real.rpow_sub hb, Real.rpow_one, mul_one_div]

/-- **if the volume is the length in the coordinates that are used, another unit of length changes
the count**, for every positive `ζ` except 1. The example: an even spread over an interval of length
1, which has length 2 in the other unit.

* `hζ`, `h1`: `0 < ζ`; `ζ ≠ 1`
* `ζ`: the exponent, with `hζ`: positive, and `h1`: not 1

The result: the two counts differ. -/
theorem not_continuum_length {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≠ 1) :
    continuumCount ζ volume (fun _ : Unit => (Set.Ioc (0 : ℝ) 1).indicator fun _ => 1 / 1)
      ≠ continuumCount ζ volume (fun _ : Unit => (Set.Ioc (0 : ℝ) 2).indicator fun _ => 1 / 2) := by
  rw [continuum_even hζ one_pos, continuum_even hζ two_pos, Real.one_rpow]
  intro h
  have h2 : (2 : ℝ) ^ (1 - ζ) = 1 := by linarith
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · exact (Real.one_lt_rpow one_lt_two (sub_pos.2 h3)).ne' h2
  · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 h3)).ne h2

end Pool

end SafeAgents

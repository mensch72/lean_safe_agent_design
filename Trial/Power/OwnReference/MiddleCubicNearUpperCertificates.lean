import Trial.Power.OwnReference.MiddleCubicCriticalGapBounds
import Trial.Power.OwnReference.MiddleCubicCriticalPointSharpLocation

/-!
# A rational near-upper sharpness certificate for middle-cubic bounds

The cubic with roots `0`, `59`, and `2640` has critical discriminant `2611²`.
Its critical points and all normalized quantities below are therefore rational.
This single tuple simultaneously approaches the upper critical-gap constant and
the two opposite endpoint constants in the sharp critical-point location bounds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperCertificates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

/-- The fresh rational tuple factors with roots `0`, `59`, and `2640`. -/
theorem monicCubicEval_nearUpperWitness_factor (t : ℝ) :
    monicCubicEval (-2699 : ℝ) 155760 0 t =
      t * (t - 59) * (t - 2640) := by
  unfold monicCubicEval
  ring

private theorem sqrt_nearUpperWitness_discriminant :
    Real.sqrt ((-2699 : ℝ) ^ 2 - 3 * 155760) = 2611 := by
  rw [show (-2699 : ℝ) ^ 2 - 3 * 155760 = (2611 : ℝ) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Both critical points of the fresh tuple are explicit rational numbers. -/
theorem monicCubic_criticalPoints_nearUpperWitness :
    monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 = 88 / 3 ∧
      monicCubicUpperCriticalPoint (-2699 : ℝ) 155760 = 1770 := by
  have hl : monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 = 88 / 3 := by
    unfold monicCubicLowerCriticalPoint
    rw [sqrt_nearUpperWitness_discriminant]
    norm_num
  have hr : monicCubicUpperCriticalPoint (-2699 : ℝ) 155760 = 1770 := by
    unfold monicCubicUpperCriticalPoint
    rw [sqrt_nearUpperWitness_discriminant]
    norm_num
  exact ⟨hl, hr⟩

/-- The normalized location certificate.  The lower critical point is within
`1/100` of the upper midpoint constant `1/2`, while the upper critical point's
outer normalized distance is within `1/100` of the lower constant `1/3`.
All the strict sharp-location inequalities hold as well. -/
theorem monicCubic_nearUpperWitness_normalized_location :
    (monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 - 0) / (59 - 0) = 88 / 177 ∧
      (2640 - monicCubicUpperCriticalPoint (-2699 : ℝ) 155760) / (2640 - 59) = 30 / 89 ∧
      (1 / 3 : ℝ) <
        (monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 - 0) / (59 - 0) ∧
      (monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 - 0) / (59 - 0) < 1 / 2 ∧
      1 / 2 -
        (monicCubicLowerCriticalPoint (-2699 : ℝ) 155760 - 0) / (59 - 0) < 1 / 100 ∧
      (1 / 3 : ℝ) <
        (2640 - monicCubicUpperCriticalPoint (-2699 : ℝ) 155760) / (2640 - 59) ∧
      (2640 - monicCubicUpperCriticalPoint (-2699 : ℝ) 155760) / (2640 - 59) < 1 / 2 ∧
      (2640 - monicCubicUpperCriticalPoint (-2699 : ℝ) 155760) / (2640 - 59) -
        1 / 3 < 1 / 100 := by
  obtain ⟨hl, hr⟩ := monicCubic_criticalPoints_nearUpperWitness
  rw [hl, hr]
  norm_num

/-- The normalized critical-point gap is `2611/3960`.  It is strictly below
the sharp upper constant `2/3`, with exact defect `29/3960 < 1/100`. -/
theorem monicCubicCriticalPointGap_nearUpperWitness :
    monicCubicCriticalPointGap (-2699 : ℝ) 155760 = 5222 / 3 ∧
      monicCubicCriticalPointGap (-2699 : ℝ) 155760 / (2640 - 0) = 2611 / 3960 ∧
      monicCubicCriticalPointGap (-2699 : ℝ) 155760 / (2640 - 0) < 2 / 3 ∧
      2 / 3 - monicCubicCriticalPointGap (-2699 : ℝ) 155760 / (2640 - 0) =
        29 / 3960 ∧
      2 / 3 - monicCubicCriticalPointGap (-2699 : ℝ) 155760 / (2640 - 0) <
        1 / 100 := by
  have hgap : monicCubicCriticalPointGap (-2699 : ℝ) 155760 = 5222 / 3 := by
    rw [monicCubicCriticalPointGap_eq, sqrt_nearUpperWitness_discriminant]
    norm_num
  rw [hgap]
  norm_num

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperCertificates

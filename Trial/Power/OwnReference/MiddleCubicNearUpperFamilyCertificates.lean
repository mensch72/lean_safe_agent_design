import Trial.Power.OwnReference.MiddleCubicCriticalGapBounds
import Trial.Power.OwnReference.MiddleCubicCriticalPointSharpLocation

/-!
# A rational family approaching the upper middle-cubic sharpness bounds

For `n > 1`, the cubic with roots `0`, `4n`, and `w = 3n² + 2n - 1`
has critical discriminant `(3n² + 1)²`.  Its critical points and all
normalized quantities below are therefore rational functions of `n`.
The three defects from the sharp upper/midpoint/lower constants are
respectively `4(n-1)/(3w)`, `1/(6n)`, and `2/(3(3n+1))`; all are positive
and less than `1/n`.  Thus one explicit family simultaneously certifies
sharpness of the critical-gap and critical-location bounds.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperFamilyCertificates

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicFourthOrderStatics
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes

/-- The members of the family factor with roots `0`, `4n`, and
`3n² + 2n - 1`. -/
theorem monicCubicEval_nearUpperFamily_factor (n t : ℝ) :
    monicCubicEval (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) 0 t =
      t * (t - 4 * n) * (t - (3 * n ^ 2 + 2 * n - 1)) := by
  unfold monicCubicEval
  ring

private theorem sqrt_nearUpperFamily_discriminant (n : ℝ) :
    Real.sqrt ((-(3 * n ^ 2 + 6 * n - 1)) ^ 2 -
      3 * (4 * n * (3 * n ^ 2 + 2 * n - 1))) = 3 * n ^ 2 + 1 := by
  rw [show (-(3 * n ^ 2 + 6 * n - 1)) ^ 2 -
      3 * (4 * n * (3 * n ^ 2 + 2 * n - 1)) = (3 * n ^ 2 + 1) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- Both critical points are explicit rational functions of the parameter. -/
theorem monicCubic_criticalPoints_nearUpperFamily (n : ℝ) :
    monicCubicLowerCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) = 2 * (3 * n - 1) / 3 ∧
      monicCubicUpperCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) = 2 * n * (n + 1) := by
  constructor
  · unfold monicCubicLowerCriticalPoint
    rw [sqrt_nearUpperFamily_discriminant]
    ring
  · unfold monicCubicUpperCriticalPoint
    rw [sqrt_nearUpperFamily_discriminant]
    ring

/-- The critical-point gap is also an explicit rational function. -/
theorem monicCubicCriticalPointGap_nearUpperFamily (n : ℝ) :
    monicCubicCriticalPointGap (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) =
      2 * (3 * n ^ 2 + 1) / 3 := by
  rw [monicCubicCriticalPointGap_eq, sqrt_nearUpperFamily_discriminant]
  ring

/-- For `n > 1` the three roots are strict and ordered. -/
theorem monicCubic_nearUpperFamily_isOrderedRootTriple (n : ℝ) (hn : 1 < n) :
    IsOrderedRootTriple (-(3 * n ^ 2 + 6 * n - 1))
      (4 * n * (3 * n ^ 2 + 2 * n - 1)) 0 0 (4 * n)
      (3 * n ^ 2 + 2 * n - 1) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hb : 0 < 3 * n ^ 2 - 2 * n - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 3 * n + 1 by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [monicCubicEval_nearUpperFamily_factor]
    ring
  · rw [monicCubicEval_nearUpperFamily_factor]
    ring
  · rw [monicCubicEval_nearUpperFamily_factor]
    ring
  · linarith
  · nlinarith

/-- The two normalized critical-point locations are explicit rational
functions of `n`. -/
theorem monicCubic_nearUpperFamily_normalized_location (n : ℝ) (hn : 1 < n) :
    (monicCubicLowerCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) - 0) / (4 * n - 0) =
      (3 * n - 1) / (6 * n) ∧
    (3 * n ^ 2 + 2 * n - 1 -
        monicCubicUpperCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
          (4 * n * (3 * n ^ 2 + 2 * n - 1))) /
        (3 * n ^ 2 + 2 * n - 1 - 4 * n) =
      (n + 1) / (3 * n + 1) := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hn3 : 0 < 3 * n + 1 := by linarith
  have hb : 0 < 3 * n ^ 2 - 2 * n - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hn) hn3]
  have hbw : 0 < 3 * n ^ 2 + 2 * n - 1 - 4 * n := by
    nlinarith
  obtain ⟨hl, hr⟩ := monicCubic_criticalPoints_nearUpperFamily n
  simp only [hl, hr]
  constructor
  · field_simp [ne_of_gt hn0]
    ring
  · rw [div_eq_div_iff (ne_of_gt hbw) (ne_of_gt hn3)]
    ring

/-- The two location defects have exact formulas, are positive, and are
both bounded by `1/n`. -/
theorem monicCubic_nearUpperFamily_location_defects (n : ℝ) (hn : 1 < n) :
    1 / 2 -
        (monicCubicLowerCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
          (4 * n * (3 * n ^ 2 + 2 * n - 1)) - 0) / (4 * n - 0) =
      1 / (6 * n) ∧
    (3 * n ^ 2 + 2 * n - 1 -
        monicCubicUpperCriticalPoint (-(3 * n ^ 2 + 6 * n - 1))
          (4 * n * (3 * n ^ 2 + 2 * n - 1))) /
        (3 * n ^ 2 + 2 * n - 1 - 4 * n) - 1 / 3 =
      2 / (3 * (3 * n + 1)) ∧
    0 < 1 / (6 * n) ∧ 1 / (6 * n) < 1 / n ∧
    0 < 2 / (3 * (3 * n + 1)) ∧ 2 / (3 * (3 * n + 1)) < 1 / n := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hn3 : 0 < 3 * n + 1 := by linarith
  obtain ⟨hl, hr⟩ := monicCubic_nearUpperFamily_normalized_location n hn
  rw [hl, hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [ne_of_gt hn0]
    ring
  · field_simp [ne_of_gt hn3]
    ring
  · positivity
  · rw [div_lt_div_iff₀ (by positivity : 0 < 6 * n) hn0]
    nlinarith
  · positivity
  · rw [div_lt_div_iff₀ (by positivity : 0 < 3 * (3 * n + 1)) hn0]
    nlinarith

/-- The normalized critical-gap defect is exact, positive, and less than
`1/n`; in particular the sharp upper gap inequality is strict. -/
theorem monicCubicCriticalPointGap_nearUpperFamily_defect (n : ℝ) (hn : 1 < n) :
    2 / 3 -
        monicCubicCriticalPointGap (-(3 * n ^ 2 + 6 * n - 1))
          (4 * n * (3 * n ^ 2 + 2 * n - 1)) /
          (3 * n ^ 2 + 2 * n - 1 - 0) =
      4 * (n - 1) / (3 * (3 * n ^ 2 + 2 * n - 1)) ∧
    0 < 4 * (n - 1) / (3 * (3 * n ^ 2 + 2 * n - 1)) ∧
    4 * (n - 1) / (3 * (3 * n ^ 2 + 2 * n - 1)) < 1 / n ∧
    monicCubicCriticalPointGap (-(3 * n ^ 2 + 6 * n - 1))
        (4 * n * (3 * n ^ 2 + 2 * n - 1)) /
        (3 * n ^ 2 + 2 * n - 1 - 0) < 2 / 3 := by
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hb : 0 < 3 * n ^ 2 - 2 * n - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 3 * n + 1 by linarith)]
  have hw : 0 < 3 * n ^ 2 + 2 * n - 1 := by
    nlinarith
  rw [monicCubicCriticalPointGap_nearUpperFamily]
  have hQ : (3 * n ^ 2 + 2 * n - 1 : ℝ) ≠ 0 := by nlinarith
  have hdef :
      2 / 3 - (2 * (3 * n ^ 2 + 1) / 3) / (3 * n ^ 2 + 2 * n - 1 - 0) =
        4 * (n - 1) / (3 * (3 * n ^ 2 + 2 * n - 1)) := by
    rw [show (2 * (3 * n ^ 2 + 1) / 3) / (3 * n ^ 2 + 2 * n - 1 - 0)
        = (2 * (3 * n ^ 2 + 1)) / (3 * (3 * n ^ 2 + 2 * n - 1)) by
      rw [div_div]
      congr 1
      ring]
    have h2 : (2 : ℝ) / 3 =
        (2 * (3 * n ^ 2 + 2 * n - 1)) / (3 * (3 * n ^ 2 + 2 * n - 1)) := by
      exact (mul_div_mul_right (2 : ℝ) 3 hQ).symm
    rw [h2, ← sub_div, show (2 * (3 * n ^ 2 + 2 * n - 1)) - 2 * (3 * n ^ 2 + 1)
        = 4 * (n - 1) by ring]
  have hpos : 0 < 4 * (n - 1) / (3 * (3 * n ^ 2 + 2 * n - 1)) :=
    div_pos (by linarith) (by positivity)
  refine ⟨hdef, hpos, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity : 0 < 3 * (3 * n ^ 2 + 2 * n - 1)) hn0]
    nlinarith [sq_nonneg n]
  · linarith

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicNearUpperFamilyCertificates

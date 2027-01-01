import Trial.Rules.RoughBoundaryLayer
import Trial.Rules.RoughRationalTwoAction

/-!
# Certified obstructions to simple boundary reductions

The exact quotient can exceed both one and the boundary profile evaluated at
the same `y = t * (1 - w)`.  The rational parameter choice `t = 2`, `w = 1 / 2`
gives a particularly small formal counterexample.
-/

namespace SafeAgents.Rough.Falsification

open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum

/-- At `t = 2`, `w = 1 / 2`, the quotient is exactly `16 / 15`. -/
lemma pairU_two_one_half : pairU 2 (1 / 2) = (16 / 15 : ℝ) := by
  rw [RationalCap.pairU_eq_quotient (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num [Real.rpow_natCast]

/-- The boundary profile at `y = 1` is strictly below one. -/
lemma boundaryU_one_lt_one : boundaryU 1 < 1 := by
  rw [boundaryU]
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hden : 0 < (1 + Real.exp (-1)) ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith [sq_pos_of_pos he]

/-- The same-`y` boundary comparison is false: at `(2, 1 / 2)`, `pairU`
exceeds `max 1 (boundaryU (t * (1 - w)))`. -/
lemma pairU_not_le_max_one_boundaryU_same_y :
    ¬ pairU 2 (1 / 2) ≤ max 1 (boundaryU (2 * (1 - (1 / 2 : ℝ)))) := by
  have hB : boundaryU (2 * (1 - (1 / 2 : ℝ))) ≤ 1 := by
    convert boundaryU_one_lt_one.le using 1 <;> norm_num
  rw [max_eq_left hB, pairU_two_one_half]
  norm_num

/-- The scalar value at the same rational point is exactly `17 / 15`. -/
lemma pairValue_two_one_half : pairValue 2 (1 / 2) = (17 / 15 : ℝ) := by
  have hu : (1 : ℝ) ≤ pairU 2 (1 / 2) := by
    rw [pairU_two_one_half]
    norm_num
  rw [BoundaryLayer.pairValue_eq_two_mul_pairU_sub_one_of_one_le
    (by norm_num) (by norm_num) (by norm_num) hu, pairU_two_one_half]
  norm_num

/-- The boundary scalar profile at `y = 1` is also strictly below one. -/
lemma boundaryValue_one_lt_one : boundaryValue 1 < 1 := by
  rw [boundaryValue_eq_two_boundaryU_sub_one]
  linarith [boundaryU_one_lt_one]

/-- Consequently the analogous same-`y` comparison for `pairValue` is false
as well. -/
lemma pairValue_not_le_max_one_boundaryValue_same_y :
    ¬ pairValue 2 (1 / 2) ≤
      max 1 (boundaryValue (2 * (1 - (1 / 2 : ℝ)))) := by
  have hB : boundaryValue (2 * (1 - (1 / 2 : ℝ))) ≤ 1 := by
    convert boundaryValue_one_lt_one.le using 1 <;> norm_num
  rw [max_eq_left hB, pairValue_two_one_half]
  norm_num

end SafeAgents.Rough.Falsification

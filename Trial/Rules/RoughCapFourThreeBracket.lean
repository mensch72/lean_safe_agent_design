import Trial.Rules.RoughCapFourThreeBelow27
import Trial.Rules.RoughCapFourSymmetricThreeMax

/-!
# The four-entry exponent-three bracket of width below `10⁻³`

The lower endpoint is the high-precision symmetric witness from
`RoughCapFourSymmetricThreeMax`; the upper endpoint is the universal four-entry
cap `351 / 250` from `RoughCapFourThreeBelow27`.  We also round the endpoints
outward to a decimal grid with denominator `10^12`.
-/

namespace SafeAgents.Rough.Cap4.ThreeBracket.M7

open scoped Real
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The best symmetric four-entry exponent-three lower witness used here. -/
noncomputable def lowerWitness : ℝ :=
  SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue

/-- The universal four-entry exponent-three upper cap. -/
noncomputable def upperCap : ℝ := 351 / 250

/-- The lower endpoint rounded down to the `10⁻¹²` decimal grid. -/
noncomputable def decimalLower : ℝ := 1403192801228 / 1000000000000

/-- The upper endpoint on the same decimal grid (exactly `1.404`). -/
noncomputable def decimalUpper : ℝ := 1404000000000 / 1000000000000

lemma lowerWitness_le_sharpMenuConstant_four_three :
    lowerWitness ≤ sharpMenuConstant 4 3 := by
  simpa [lowerWitness] using
    (SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant
      (K := 4) (by norm_num))

lemma sharpMenuConstant_four_three_le_upperCap :
    sharpMenuConstant 4 3 ≤ upperCap := by
  simpa [upperCap] using
    SafeAgents.Rough.Cap4.ThreeBelow27.M10.sharpMenuConstant_four_three_le_351_250

/-- The exact rational bracket for the four-entry exponent-three sharp constant. -/
theorem sharpMenuConstant_four_three_bracket :
    lowerWitness ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ upperCap :=
  ⟨lowerWitness_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_upperCap⟩

/-- The two exact endpoints are strictly ordered. -/
lemma lowerWitness_lt_upperCap : lowerWitness < upperCap := by
  norm_num [lowerWitness, upperCap,
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

/-- The exact rational width of the unrounded bracket. -/
lemma bracket_width_eq :
    upperCap - lowerWitness =
      (5395035054418307350201258598433632566440311 /
        6683651218321086535240394836229038501803802750 : ℝ) := by
  norm_num [lowerWitness, upperCap,
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

lemma bracket_width_pos : 0 < upperCap - lowerWitness :=
  sub_pos.mpr lowerWitness_lt_upperCap

/-- Exact rational certificate that the unrounded bracket has width below
`10⁻³`. -/
lemma bracket_width_lt_one_thousandth :
    upperCap - lowerWitness < (1 / 1000 : ℝ) := by
  rw [bracket_width_eq]
  norm_num

/-- The decimal lower endpoint lies strictly below the exact witness. -/
lemma decimalLower_lt_lowerWitness : decimalLower < lowerWitness := by
  simpa [decimalLower, lowerWitness] using
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThree_decimal_grid_bracket.1

lemma decimalUpper_eq_upperCap : decimalUpper = upperCap := by
  norm_num [decimalUpper, upperCap]

lemma lowerWitness_lt_decimalUpper : lowerWitness < decimalUpper := by
  rw [decimalUpper_eq_upperCap]
  exact lowerWitness_lt_upperCap

/-- The outward-rounded decimal-grid endpoints also bracket the sharp constant. -/
theorem sharpMenuConstant_four_three_decimal_grid_bracket :
    decimalLower ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ decimalUpper := by
  constructor
  · exact decimalLower_lt_lowerWitness.le.trans lowerWitness_le_sharpMenuConstant_four_three
  · rw [decimalUpper_eq_upperCap]
    exact sharpMenuConstant_four_three_le_upperCap

/-- The exact width of the decimal-grid bracket. -/
lemma decimal_grid_bracket_width_eq :
    decimalUpper - decimalLower = (201799693 / 250000000000 : ℝ) := by
  norm_num [decimalUpper, decimalLower]

lemma decimal_grid_bracket_width_pos : 0 < decimalUpper - decimalLower := by
  rw [decimal_grid_bracket_width_eq]
  norm_num

/-- Exact rational certificate for the requested decimal-grid width bound. -/
lemma decimal_grid_bracket_width_lt_one_thousandth :
    decimalUpper - decimalLower < (1 / 1000 : ℝ) := by
  rw [decimal_grid_bracket_width_eq]
  norm_num

/-- Combined exact certificate: both brackets hold and both widths are positive
and below `10⁻³`. -/
theorem four_three_bracket_certificate :
    (lowerWitness ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ upperCap) ∧
    (0 < upperCap - lowerWitness ∧ upperCap - lowerWitness < 1 / 1000) ∧
    (decimalLower ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ decimalUpper) ∧
    (0 < decimalUpper - decimalLower ∧
      decimalUpper - decimalLower < 1 / 1000) := by
  exact ⟨sharpMenuConstant_four_three_bracket,
    ⟨bracket_width_pos, bracket_width_lt_one_thousandth⟩,
    sharpMenuConstant_four_three_decimal_grid_bracket,
    ⟨decimal_grid_bracket_width_pos, decimal_grid_bracket_width_lt_one_thousandth⟩⟩

end SafeAgents.Rough.Cap4.ThreeBracket.M7

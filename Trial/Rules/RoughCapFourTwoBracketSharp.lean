import Trial.Rules.RoughCapFourTwoCapSharp
import Trial.Rules.RoughCapFourFiveTwoSeparation

/-!
# The narrow four-entry exponent-two bracket and the five-entry comparison

This file packages the high-precision cap and nearby symmetric witness from
`RoughCapFourTwoCapSharp`.  It certifies that their bracket has width below
`10⁻¹²`, and combines the upper endpoint with the optimized five-entry witness
from `RoughCapFourFiveTwoSeparation`.
-/

namespace SafeAgents.Rough.Cap4.TwoBracketSharp.M9

open scoped Real
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap4.TwoCapSharpM9
open SafeAgents.Rough.Cap4.FiveTwoSeparationM7

/-- The exact value of the nearby rational symmetric four-entry witness. -/
noncomputable def symmetricLower : ℝ :=
  23213846297788827799866344746101702269459 /
    16951602634204422298474020477351702269459

/-- The high-precision universal four-entry exponent-two cap. -/
noncomputable def highPrecisionCap : ℝ :=
  6847094873185809 / 5000000000000000

/-- The optimized symmetric five-entry exponent-two witness. -/
noncomputable def fiveEntryWitness : ℝ := 145071799 / 101351399

lemma symmetricLower_le_sharpMenuConstant_four_two :
    symmetricLower ≤ sharpMenuConstant 4 2 := by
  simpa [symmetricLower] using nearMaximizer_le_sharpMenuConstant_four_two

lemma sharpMenuConstant_four_two_le_highPrecisionCap :
    sharpMenuConstant 4 2 ≤ highPrecisionCap := by
  simpa [highPrecisionCap] using
    sharpMenuConstant_four_two_le_6847094873185809_5000000000000000

/-- An explicit rational bracket for the four-entry exponent-two sharp constant. -/
theorem sharpMenuConstant_four_two_bracket :
    symmetricLower ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ highPrecisionCap :=
  ⟨symmetricLower_le_sharpMenuConstant_four_two,
    sharpMenuConstant_four_two_le_highPrecisionCap⟩

/-- The exact width of the bracket. -/
lemma bracket_width_eq :
    highPrecisionCap - symmetricLower =
      15688335507106520501150616425830692907331 /
        84758013171022111492370102386758511347295000000000000000 := by
  simpa [highPrecisionCap, symmetricLower] using
    cap_6847094873185809_5000000000000000_gap_above_nearMaximizer

lemma bracket_width_pos : 0 < highPrecisionCap - symmetricLower := by
  rw [bracket_width_eq]
  norm_num

/-- Exact rational certificate that the bracket width is below `10⁻¹²`. -/
lemma bracket_width_lt_one_trillionth :
    highPrecisionCap - symmetricLower < (1 / 10 ^ 12 : ℝ) := by
  rw [bracket_width_eq]
  norm_num

/-- The exact gap between the optimized five-entry witness and the four-entry cap. -/
lemma fiveEntryWitness_sub_highPrecisionCap_eq :
    fiveEntryWitness - highPrecisionCap =
      31396350516890670903209 / 506756995000000000000000 := by
  norm_num [fiveEntryWitness, highPrecisionCap]

lemma highPrecisionCap_lt_fiveEntryWitness :
    highPrecisionCap < fiveEntryWitness := by
  rw [← sub_pos, fiveEntryWitness_sub_highPrecisionCap_eq]
  norm_num

lemma fiveEntryWitness_le_sharpMenuConstant_five_two :
    fiveEntryWitness ≤ sharpMenuConstant 5 2 := by
  simpa [fiveEntryWitness] using
    (witnessValue_le_sharpMenuConstant (K := 5) (by norm_num))

/-- The four-entry sharp constant is strictly below the explicit five-entry witness. -/
theorem sharpMenuConstant_four_two_lt_fiveEntryWitness :
    sharpMenuConstant 4 2 < fiveEntryWitness :=
  sharpMenuConstant_four_two_le_highPrecisionCap.trans_lt
    highPrecisionCap_lt_fiveEntryWitness

/-- Unconditional strict four/five separation at exponent two, using the narrow cap. -/
theorem sharpMenuConstant_four_two_lt_five_of_narrow_cap :
    sharpMenuConstant 4 2 < sharpMenuConstant 5 2 :=
  sharpMenuConstant_four_two_lt_fiveEntryWitness.trans_le
    fiveEntryWitness_le_sharpMenuConstant_five_two

/-- The rational witness/cap gap lower-bounds the actual gap of sharp constants. -/
theorem separation_gap_le_sharpConstant_sub :
    fiveEntryWitness - highPrecisionCap ≤
      sharpMenuConstant 5 2 - sharpMenuConstant 4 2 := by
  have h₄ := sharpMenuConstant_four_two_le_highPrecisionCap
  have h₅ := fiveEntryWitness_le_sharpMenuConstant_five_two
  linarith

/-- The same certified separation gap in fully explicit rational form. -/
theorem certified_separation_gap_le_sharpConstant_sub :
    (31396350516890670903209 / 506756995000000000000000 : ℝ) ≤
      sharpMenuConstant 5 2 - sharpMenuConstant 4 2 := by
  rw [← fiveEntryWitness_sub_highPrecisionCap_eq]
  exact separation_gap_le_sharpConstant_sub

end SafeAgents.Rough.Cap4.TwoBracketSharp.M9

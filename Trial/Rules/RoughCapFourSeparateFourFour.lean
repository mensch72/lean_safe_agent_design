import Trial.Rules.RoughCapFourFourOrdered
import Trial.Rules.RoughCapFiveFourSymmetricMax

/-!
# Unconditional four/five separation at exponent four

The four-entry exponent-four cap `883 / 625` lies strictly below the
five-entry symmetric milestone `743083 / 500000`; indeed the explicit
margin `7 / 100` fits between them.
-/

namespace SafeAgents.Rough.Cap4.SeparateFourFour

open scoped Real
open SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- Exact endpoint comparisons for the four/five separation at exponent four. -/
lemma fourCap_lt_fiveMilestone :
    (883 / 625 : ℝ) < 743083 / 500000 := by
  norm_num

/-- The four-entry sharp constant plus `7 / 100` is below every sharp
constant whose budget is at least five. -/
theorem sharpMenuConstant_four_four_add_gap_lt_of_five_le {K : ℕ} (hK : 5 ≤ K) :
    sharpMenuConstant 4 4 + 7 / 100 < sharpMenuConstant K 4 := by
  calc
    sharpMenuConstant 4 4 + 7 / 100 ≤ (883 / 625 : ℝ) + 7 / 100 := by
      have h := SafeAgents.Rough.Cap4.FourFourOrderedM8.sharpMenuConstant_four_four_le_orderedAbsCap
      have hc : SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedAbsCap = (883 / 625 : ℝ) := by
        norm_num [SafeAgents.Rough.Cap4.FourFourOrderedM8.orderedAbsCap]
      linarith
    _ < (743083 / 500000 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant K 4 :=
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourMilestone_le_sharpMenuConstant hK

/-- The four-entry sharp constant is strictly below every sharp constant whose
budget is at least five. -/
theorem sharpMenuConstant_four_four_lt_of_five_le {K : ℕ} (hK : 5 ≤ K) :
    sharpMenuConstant 4 4 < sharpMenuConstant K 4 := by
  have h := sharpMenuConstant_four_four_add_gap_lt_of_five_le hK
  linarith

/-- Unconditional four-versus-five separation at exponent four. -/
theorem sharpMenuConstant_four_four_lt_five_four :
    sharpMenuConstant 4 4 < sharpMenuConstant 5 4 :=
  sharpMenuConstant_four_four_lt_of_five_le (by norm_num)

/-- The budget-five specialization of the explicit positive gap certificate. -/
theorem sharpMenuConstant_four_four_add_gap_lt_five_four :
    sharpMenuConstant 4 4 + 7 / 100 < sharpMenuConstant 5 4 :=
  sharpMenuConstant_four_four_add_gap_lt_of_five_le (by norm_num)

/-- The same certificate written as a strict lower bound on the difference. -/
lemma seven_hundredths_lt_sharpMenuConstant_five_sub_four_four :
    (7 / 100 : ℝ) < sharpMenuConstant 5 4 - sharpMenuConstant 4 4 := by
  have h := sharpMenuConstant_four_four_add_gap_lt_five_four
  linarith

end SafeAgents.Rough.Cap4.SeparateFourFour

import Trial.Rules.RoughCapFourTwoCap
import Trial.Rules.RoughCapFourFiveWitness

/-!
# Unconditional exponent-two separation of four and five actions

The four-action upper cap `137 / 100` is strictly below the exact five-action
lower witness `73 / 51`.  Their difference is the positive rational `313 / 5100`.
-/

namespace SafeAgents.Rough.Cap4.SeparateFive.M10Exact

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The exact rational gap between the four-action cap and five-action witness. -/
lemma cap_137_100_lt_witness_73_51_certificate :
    (137 / 100 : ℝ) < 73 / 51 ∧
      (73 / 51 : ℝ) - 137 / 100 = 313 / 5100 := by
  norm_num

/-- The proved universal four-action exponent-two upper bound. -/
lemma sharpMenuConstant_four_two_upper_137_100 :
    sharpMenuConstant 4 2 ≤ 137 / 100 :=
  SafeAgents.Rough.Cap4.TwoCap.M7Exact.sharpMenuConstant_four_two_le_137_100

/-- The exact five-entry witness gives the budget-five lower bound. -/
lemma witness_73_51_lower_sharpMenuConstant_five_two :
    (73 / 51 : ℝ) ≤ sharpMenuConstant 5 2 :=
  SafeAgents.Rough.Cap4.FiveWitness.M8.witnessTwo_le_sharpMenuConstant (by norm_num)

/-- The complete rational certificate chaining the upper and lower bounds. -/
lemma four_five_separation_certificate :
    sharpMenuConstant 4 2 ≤ 137 / 100 ∧
      (137 / 100 : ℝ) < 73 / 51 ∧
      (73 / 51 : ℝ) ≤ sharpMenuConstant 5 2 :=
  ⟨sharpMenuConstant_four_two_upper_137_100,
    (cap_137_100_lt_witness_73_51_certificate).1,
    witness_73_51_lower_sharpMenuConstant_five_two⟩

/-- **Unconditional strict separation at exponent two.** -/
theorem sharpMenuConstant_four_two_lt_five :
    sharpMenuConstant 4 2 < sharpMenuConstant 5 2 :=
  (sharpMenuConstant_four_two_upper_137_100.trans_lt
    (cap_137_100_lt_witness_73_51_certificate).1).trans_le
      witness_73_51_lower_sharpMenuConstant_five_two

end SafeAgents.Rough.Cap4.SeparateFive.M10Exact

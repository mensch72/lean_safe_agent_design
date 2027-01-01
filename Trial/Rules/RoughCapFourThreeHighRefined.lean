import Trial.Rules.RoughCapThreeTwoLevelMaxFive
import Trial.Rules.RoughCapThreeTwoLevelMaxSix
import Trial.Rules.RoughCapThreeBetterWitness56
import Trial.Rules.RoughCapThreeBelow6623

/-!
# Refined exact rational witnesses at exponents five and six

The ratios below are nine-decimal approximations to the certified two-level
maximizers.  Evaluating the original rational functions gives stronger exact
lower certificates than the endpoint/continued-fraction witnesses in the
imported modules.  The brackets use the best available global upper caps.
-/

namespace SafeAgents.Rough.Cap4.ThreeHigh.M9Exact

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7

/-- A closer rational ratio for the exponent-five two-level maximum. -/
noncomputable def refinedR5 : ℝ := 1808265797 / 1000000000

/-- The exact exponent-five coefficient sum at `refinedR5`. -/
noncomputable def refinedValue5 : ℝ :=
  358261551222732734699535786230097150230517791576666678671595643090081799896062724517 /
    270760077210094213727624925590120709850120211464666678671595643090081799896062724517

/-- A closer rational ratio for the exponent-six two-level maximum. -/
noncomputable def refinedR6 : ℝ := 1622552961 / 1000000000

/-- The exact exponent-six coefficient sum at `refinedR6`. -/
noncomputable def refinedValue6 : ℝ :=
  355230655300838543787873781186273342034116628133453630670281902708689720556398763233610676986523410561 /
    268190847024130392143718844736137255220107310627584395450281902708689720556398763233610676986523410561

lemma refinedR5_ge_eight_fifths : (8 / 5 : ℝ) ≤ refinedR5 := by
  norm_num [refinedR5]

lemma refinedR6_ge_three_halves : (3 / 2 : ℝ) ≤ refinedR6 := by
  norm_num [refinedR6]

lemma fFive_refinedR5 : fFive refinedR5 = refinedValue5 := by
  norm_num [fFive, fFiveNum, fFiveDen, refinedR5, refinedValue5]

lemma fSix_refinedR6 : fSix refinedR6 = refinedValue6 := by
  norm_num [fSix, fSixNum, fSixDen, refinedR6, refinedValue6]

/-- Exact rational coefficient-sum certificate at exponent five. -/
lemma sum_abs_menuCoeff_five_refined :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ refinedR5) a|) = refinedValue5 := by
  rw [sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le refinedR5_ge_eight_fifths]
  exact fFive_refinedR5

/-- Exact rational coefficient-sum certificate at exponent six. -/
lemma sum_abs_menuCoeff_six_refined :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (witnessQ refinedR6) a|) = refinedValue6 := by
  rw [sum_abs_menuCoeff_six_twoLevel_of_three_halves_le refinedR6_ge_three_halves]
  exact fSix_refinedR6

/-- The refined exponent-five value lower-bounds every budget at least three. -/
theorem refinedValue5_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    refinedValue5 ≤ sharpMenuConstant K 5 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num)
    (fun i => witnessQ_pos (r := refinedR5) (by linarith [refinedR5_ge_eight_fifths]) i)
    sum_abs_menuCoeff_five_refined

/-- The refined exponent-six value lower-bounds every budget at least three. -/
theorem refinedValue6_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    refinedValue6 ≤ sharpMenuConstant K 6 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num)
    (fun i => witnessQ_pos (r := refinedR6) (by linarith [refinedR6_ge_three_halves]) i)
    sum_abs_menuCoeff_six_refined

/-- This strictly improves the previous endpoint exponent-five certificate. -/
lemma previousValue5_lt_refinedValue5 :
    SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveWitnessValue < refinedValue5 := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelMaxFive.M9.fiveWitnessValue, refinedValue5]

/-- This strictly improves the previous continued-fraction exponent-six certificate. -/
lemma previousValue6_lt_refinedValue6 :
    SafeAgents.Rough.Cap3.BetterWitness56.M5.witnessValue6 < refinedValue6 := by
  norm_num [SafeAgents.Rough.Cap3.BetterWitness56.M5.witnessValue6, refinedValue6]

/-- Refined exact bracket at exponent five, using the global `331/250` cap. -/
theorem sharpMenuConstant_three_five_refined_bracket :
    refinedValue5 ≤ sharpMenuConstant 3 5 ∧ sharpMenuConstant 3 5 ≤ 331 / 250 :=
  ⟨refinedValue5_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap3.BelowCardFive.M8.sharpMenuConstant_three_five_le_331_250⟩

/-- Refined exact bracket at exponent six, using the global `264909/200000` cap. -/
theorem sharpMenuConstant_three_six_refined_bracket :
    refinedValue6 ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ 264909 / 200000 :=
  ⟨refinedValue6_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap3.Below6623.M1.sharpMenuConstant_three_six_le_264909_200000⟩

/-- The refined exponent-five bracket has width below `0.0008303`. -/
lemma refined_five_bracket_width_lt :
    (331 / 250 : ℝ) - refinedValue5 < 8303 / 10000000 := by
  norm_num [refinedValue5]

/-- The refined exponent-six bracket has width below `0.00000071`. -/
lemma refined_six_bracket_width_lt :
    (264909 / 200000 : ℝ) - refinedValue6 < 71 / 100000000 := by
  norm_num [refinedValue6]

/-- The refined exponent-six witness separates the exponent-five global cap
from the exponent-six sharp constant. -/
theorem sharpMenuConstant_three_five_lt_six_refined :
    sharpMenuConstant 3 5 < sharpMenuConstant 3 6 := by
  apply (SafeAgents.Rough.Cap3.BelowCardFive.M8.sharpMenuConstant_three_five_le_331_250.trans_lt
    (by norm_num [refinedValue6] : (331 / 250 : ℝ) < refinedValue6)).trans_le
  exact refinedValue6_le_sharpMenuConstant (by norm_num)

end SafeAgents.Rough.Cap4.ThreeHigh.M9Exact

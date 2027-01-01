import Trial.Rules.RoughCapThreeBelow661
import Trial.Rules.RoughCapThreeBelowCardFive
import Trial.Rules.RoughCapThreeBelowCardSix
import Trial.Rules.RoughCapThreeTightBracketsM3
import Trial.Rules.RoughCapThreeLowerWitness24

/-!
# Rational brackets and exponent ordering at exponents four, five and six

The exponent-four bracket uses the sharper cap `66023 / 50000` from
`RoughCapThreeBelow661`, rather than the weaker `2641 / 2000` cap in the
later bracket module.  Its width is below `1 / 200000`.  The exponent-five
bracket has width below `1 / 1200`.  We also record the best bracket obtained
here at exponent six from the existing `7 / 5` cap; its width is below
`19 / 250`, but is not below `1 / 100`.

All endpoints are exact rational numbers (or the existing exact rational
witness definitions), and the strict ordering
`sharpMenuConstant 3 2 < ... < sharpMenuConstant 3 6` follows by comparing
each upper cap with the next exact lower witness.
-/

namespace SafeAgents.Rough.Cap3.Brackets456.M8

open scoped Real
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The exact exponent-four lower endpoint. -/
noncomputable def lowerFour : ℝ :=
  SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4

/-- The sharpest existing exponent-four upper endpoint used here. -/
noncomputable def upperFour : ℝ := 66023 / 50000

/-- The exact exponent-five lower endpoint. -/
noncomputable def lowerFive : ℝ := 646771187982277 / 488804488366149

/-- The existing exponent-five upper endpoint. -/
noncomputable def upperFive : ℝ := 331 / 250

/-- The exact exponent-six lower endpoint. -/
noncomputable def lowerSix : ℝ := 274531713646811042593 / 207265033075978544319

/-- The existing exponent-six upper endpoint. -/
noncomputable def upperSix : ℝ := 7 / 5

lemma lowerFour_le_sharpMenuConstant :
    lowerFour ≤ sharpMenuConstant 3 4 := by
  simpa [lowerFour] using
    (SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4_le_sharpMenuConstant
      (K := 3) (by norm_num))

lemma upperFour_le_sharpMenuConstant :
    sharpMenuConstant 3 4 ≤ upperFour := by
  simpa [upperFour] using
    SafeAgents.Rough.Cap3.Below661.sharpMenuConstant_three_four_le_66023_50000

lemma lowerFive_le_sharpMenuConstant :
    lowerFive ≤ sharpMenuConstant 3 5 := by
  simpa [lowerFive] using
    (SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26
      (K := 3) (by norm_num))

lemma upperFive_le_sharpMenuConstant :
    sharpMenuConstant 3 5 ≤ upperFive := by
  simpa [upperFive] using
    SafeAgents.Rough.Cap3.BelowCardFive.M8.sharpMenuConstant_three_five_le_331_250

lemma lowerSix_le_sharpMenuConstant :
    lowerSix ≤ sharpMenuConstant 3 6 := by
  simpa [lowerSix] using
    (SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_six_86_53
      (K := 3) (by norm_num))

lemma upperSix_le_sharpMenuConstant :
    sharpMenuConstant 3 6 ≤ upperSix := by
  simpa [upperSix] using
    SafeAgents.Rough.Cap3.BelowCardSix.M9.sharpMenuConstant_three_six_le_seven_fifths

/-- Exact rational width certificate at exponent four, stronger than the
requested `10⁻⁵` target. -/
lemma width_four_lt_one_200000 :
    upperFour - lowerFour < 1 / 200000 := by
  norm_num [upperFour, lowerFour,
    SafeAgents.Rough.Cap3.LowerWitnessM4.witnessValue4]

lemma width_four_lt_target :
    upperFour - lowerFour < 1 / 100000 :=
  width_four_lt_one_200000.trans (by norm_num)

/-- Exact rational width certificate at exponent five, stronger than the
requested `10⁻³` target. -/
lemma width_five_lt_one_1200 :
    upperFive - lowerFive < 1 / 1200 := by
  norm_num [upperFive, lowerFive]

lemma width_five_lt_target :
    upperFive - lowerFive < 1 / 1000 :=
  width_five_lt_one_1200.trans (by norm_num)

/-- The width of the bracket supplied by the existing exponent-six cap. -/
lemma width_six_lt_19_250 :
    upperSix - lowerSix < 19 / 250 := by
  norm_num [upperSix, lowerSix]

/-- The existing exponent-six endpoints do not yet meet the requested
`10⁻²` width target. -/
lemma target_six_le_current_width :
    1 / 100 ≤ upperSix - lowerSix := by
  norm_num [upperSix, lowerSix]

/-- Tight exact rational bracket at exponent four. -/
theorem sharpMenuConstant_three_four_bracket :
    lowerFour ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ upperFour ∧
      upperFour - lowerFour < 1 / 100000 :=
  ⟨lowerFour_le_sharpMenuConstant, upperFour_le_sharpMenuConstant,
    width_four_lt_target⟩

/-- Tight exact rational bracket at exponent five. -/
theorem sharpMenuConstant_three_five_bracket :
    lowerFive ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ upperFive ∧
      upperFive - lowerFive < 1 / 1000 :=
  ⟨lowerFive_le_sharpMenuConstant, upperFive_le_sharpMenuConstant,
    width_five_lt_target⟩

/-- The exact rational bracket at exponent six obtained from the currently
available global cap. -/
theorem sharpMenuConstant_three_six_bracket_current :
    lowerSix ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ upperSix ∧
      upperSix - lowerSix < 19 / 250 :=
  ⟨lowerSix_le_sharpMenuConstant, upperSix_le_sharpMenuConstant,
    width_six_lt_19_250⟩

/-- The three upper endpoints are themselves certified finite menu-mean
bounds, not merely bounds on the infimum defining `sharpMenuConstant`. -/
theorem menuMeanBound_upper_endpoints_456 :
    MenuMeanBound (Fin 3) 3 4 upperFour ∧
      MenuMeanBound (Fin 3) 3 5 upperFive ∧
      MenuMeanBound (Fin 3) 3 6 upperSix := by
  refine ⟨?_, ?_, ?_⟩
  · change MenuMeanBound (Fin 3) 3 4 (66023 / 50000 : ℝ)
    intro t ht hcard b q q' hq hq' hup
    exact SafeAgents.Rough.Cap3.Below661.menuMeanBound_fin_three_four_66023_50000
      ht hcard hq hq' hup
  · change MenuMeanBound (Fin 3) 3 5 (331 / 250 : ℝ)
    intro t ht hcard b q q' hq hq' hup
    exact SafeAgents.Rough.Cap3.BelowCardFive.M8.menuMeanBound_fin_three_five_331_250
      ht hcard hq hq' hup
  · change MenuMeanBound (Fin 3) 3 6 (7 / 5 : ℝ)
    intro t ht hcard b q q' hq hq' hup
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuMeanBound_fin_three_six_seven_fifths
      ht hcard hq hq' hup

/-- The exponent-four cap is strictly below the exponent-five witness. -/
lemma upperFour_lt_lowerFive : upperFour < lowerFive := by
  norm_num [upperFour, lowerFive]

/-- The exponent-five cap is strictly below the exponent-six witness. -/
lemma upperFive_lt_lowerSix : upperFive < lowerSix := by
  norm_num [upperFive, lowerSix]

lemma sharpMenuConstant_three_four_lt_five :
    sharpMenuConstant 3 4 < sharpMenuConstant 3 5 :=
  lt_of_le_of_lt upperFour_le_sharpMenuConstant
    (upperFour_lt_lowerFive.trans_le lowerFive_le_sharpMenuConstant)

lemma sharpMenuConstant_three_five_lt_six :
    sharpMenuConstant 3 5 < sharpMenuConstant 3 6 :=
  lt_of_le_of_lt upperFive_le_sharpMenuConstant
    (upperFive_lt_lowerSix.trans_le lowerSix_le_sharpMenuConstant)

/-- Strict ordering of the budget-three sharp constants at every exponent
from two through six. -/
theorem sharpMenuConstant_exponent_chain_two_through_six :
    sharpMenuConstant 3 2 < sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 < sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 < sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 < sharpMenuConstant 3 6 := by
  refine ⟨?_, ?_, sharpMenuConstant_three_four_lt_five,
    sharpMenuConstant_three_five_lt_six⟩
  · exact SafeAgents.Rough.Cap3.TightBracketsM3.exponent_two_lt_exponent_three_from_brackets
  · exact SafeAgents.Rough.Cap3.TightBracketsM3.exponent_three_lt_exponent_four_from_brackets

end SafeAgents.Rough.Cap3.Brackets456.M8

import Trial.Rules.RoughCapThreeBelow12901
import Trial.Rules.RoughCapThreeBelow33_25Bracket
import Trial.Rules.RoughCapThreeMaxValueBounds
import Trial.Rules.RoughCapThreeFourEntryLower
import Trial.Rules.RoughCapThreeExponentChain2
import Trial.Rules.RoughCapThreeTwoLevelFour

/-!
# Tight rational brackets for the budget-three constants at exponents two and three

This file packages the sharpest currently certified lower and upper bounds for
`sharpMenuConstant 3 2` and `sharpMenuConstant 3 3` into narrow rational
brackets, exhibits simple explicit rational midpoints inside those brackets,
and orders both brackets against every certified four-entry budget witness.

The rational ordering chain established below is

```
twoWitnessValue < 129003568 / 100000000 < 322509 / 250000
  < threeWitnessValue < 131393364 / 100000000 < 657 / 500
  < witnessFourValue < 37 / 28 < 4940335 / 3520783,
```

with bracket widths `< 10⁻⁶` (hence `< 10⁻⁵`) at exponent two and
`< 1 / 1000` at exponent three.  Every inequality is checked by exact rational
arithmetic.
-/

namespace SafeAgents.Rough.Cap3.TightBracketsM3

open scoped Real
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.MaxValueBoundsM10
open SafeAgents.Rough.Cap3.TwoLevelFourM2

/-! ## Explicit rational midpoints -/

/-- Explicit rational inside the exponent-two bracket. -/
noncomputable def twoBracketMidpoint : ℝ := 129003568 / 100000000

/-- Explicit rational inside the exponent-three bracket. -/
noncomputable def threeBracketMidpoint : ℝ := 131393364 / 100000000

/-- The exact arithmetic midpoint of the exponent-two bracket. -/
noncomputable def twoBracketArithmeticMidpoint : ℝ :=
  (twoWitnessValue + 322509 / 250000) / 2

/-- The exact arithmetic midpoint of the exponent-three bracket. -/
noncomputable def threeBracketArithmeticMidpoint : ℝ :=
  (threeWitnessValue + 657 / 500) / 2

lemma twoBracket_width_pos :
    0 < (322509 / 250000 : ℝ) - twoWitnessValue := by
  norm_num [twoWitnessValue]

lemma threeBracket_width_pos :
    0 < (657 / 500 : ℝ) - threeWitnessValue := by
  norm_num [threeWitnessValue]

lemma twoWitnessValue_lt_twoArithmeticMidpoint :
    twoWitnessValue < twoBracketArithmeticMidpoint := by
  unfold twoBracketArithmeticMidpoint
  linarith [twoBracket_width_pos]

lemma twoArithmeticMidpoint_lt_twoUpper :
    twoBracketArithmeticMidpoint < (322509 / 250000 : ℝ) := by
  unfold twoBracketArithmeticMidpoint
  linarith [twoBracket_width_pos]

lemma threeWitnessValue_lt_threeArithmeticMidpoint :
    threeWitnessValue < threeBracketArithmeticMidpoint := by
  unfold threeBracketArithmeticMidpoint
  linarith [threeBracket_width_pos]

lemma threeArithmeticMidpoint_lt_threeUpper :
    threeBracketArithmeticMidpoint < (657 / 500 : ℝ) := by
  unfold threeBracketArithmeticMidpoint
  linarith [threeBracket_width_pos]

/-- Exact fraction certificate for the exponent-two arithmetic midpoint. -/
lemma twoArithmeticMidpoint_eq_explicit :
    twoBracketArithmeticMidpoint =
      222656315734034860908416060357148102389073422867 /
        172597021035890140896504845746659093908631500000 := by
  norm_num [twoBracketArithmeticMidpoint, twoWitnessValue]

/-- Exact fraction certificate for the exponent-three arithmetic midpoint. -/
lemma threeArithmeticMidpoint_eq_explicit :
    threeBracketArithmeticMidpoint =
      3798823815615981283178390286753434427616134273793476875301788241502903919251 /
        2891183926003665476978633554045279188473068620391941983839056388507263543000 := by
  norm_num [threeBracketArithmeticMidpoint, threeWitnessValue]

lemma twoWitnessValue_lt_twoBracketMidpoint :
    twoWitnessValue < twoBracketMidpoint := by
  norm_num [twoWitnessValue, twoBracketMidpoint]

lemma twoBracketMidpoint_lt_twoUpper :
    twoBracketMidpoint < (322509 / 250000 : ℝ) := by
  norm_num [twoBracketMidpoint]

lemma threeWitnessValue_lt_threeBracketMidpoint :
    threeWitnessValue < threeBracketMidpoint := by
  norm_num [threeWitnessValue, threeBracketMidpoint]

lemma threeBracketMidpoint_lt_threeUpper :
    threeBracketMidpoint < (657 / 500 : ℝ) := by
  norm_num [threeBracketMidpoint]

/-! ## Bracket widths -/

lemma twoBracket_width_lt_one_1000000 :
    (322509 / 250000 : ℝ) - twoWitnessValue < 1 / 1000000 := by
  norm_num [twoWitnessValue]

lemma twoBracket_width_lt_one_100000 :
    (322509 / 250000 : ℝ) - twoWitnessValue < 1 / 100000 := by
  norm_num [twoWitnessValue]

lemma threeBracket_width_lt_one_1000 :
    (657 / 500 : ℝ) - threeWitnessValue < 1 / 1000 := by
  norm_num [threeWitnessValue]

/-! ## Tight bracket statements -/

/-- Tight rational bracket at exponent two, with an explicit interior rational. -/
theorem tight_bracket_exponent_two :
    twoWitnessValue ≤ sharpMenuConstant 3 2 ∧
      sharpMenuConstant 3 2 ≤ 322509 / 250000 ∧
      (322509 / 250000 : ℝ) - twoWitnessValue < 1 / 100000 ∧
      twoWitnessValue < 322509 / 250000 ∧
      twoWitnessValue < twoBracketMidpoint ∧
      twoBracketMidpoint < (322509 / 250000 : ℝ) := by
  refine ⟨MaxValueBoundsM10.twoWitnessValue_le_sharpMenuConstant (by norm_num),
    Below12901M1.sharpMenuConstant_three_two_le_322509_250000,
    twoBracket_width_lt_one_100000, ?_, twoWitnessValue_lt_twoBracketMidpoint,
    twoBracketMidpoint_lt_twoUpper⟩
  norm_num [twoWitnessValue]

/-- Tight rational bracket at exponent three, with an explicit interior rational. -/
theorem tight_bracket_exponent_three :
    threeWitnessValue ≤ sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 ≤ 657 / 500 ∧
      (657 / 500 : ℝ) - threeWitnessValue < 1 / 1000 ∧
      threeWitnessValue < 657 / 500 ∧
      threeWitnessValue < threeBracketMidpoint ∧
      threeBracketMidpoint < (657 / 500 : ℝ) := by
  refine ⟨MaxValueBoundsM10.threeWitnessValue_le_sharpMenuConstant (by norm_num),
    Below33_25.M9.sharpMenuConstant_three_three_le_657_500,
    threeBracket_width_lt_one_1000, ?_,
    threeWitnessValue_lt_threeBracketMidpoint, threeBracketMidpoint_lt_threeUpper⟩
  norm_num [threeWitnessValue]

/-! ## Exact rational ordering chain -/

lemma twoUpper_lt_threeWitnessValue :
    (322509 / 250000 : ℝ) < threeWitnessValue := by
  norm_num [threeWitnessValue]

lemma threeUpper_lt_witnessFourValue :
    (657 / 500 : ℝ) < witnessFourValue := by
  norm_num [witnessFourValue]

lemma witnessFourValue_lt_budgetTwoWitness :
    witnessFourValue < (37 / 28 : ℝ) := by
  norm_num [witnessFourValue]

lemma budgetTwoWitness_lt_fourEntryThreeWitness :
    (37 / 28 : ℝ) < 4940335 / 3520783 := by
  norm_num

/-- The complete exact rational ordering chain: sharp brackets at exponents two
and three are strictly separated from each other and lie strictly below all
certified four-entry budget witnesses. -/
theorem rational_ordering_chain :
    twoWitnessValue < twoBracketMidpoint ∧
      twoBracketMidpoint < (322509 / 250000 : ℝ) ∧
      (322509 / 250000 : ℝ) < threeWitnessValue ∧
      threeWitnessValue < threeBracketMidpoint ∧
      threeBracketMidpoint < (657 / 500 : ℝ) ∧
      (657 / 500 : ℝ) < witnessFourValue ∧
      witnessFourValue < (37 / 28 : ℝ) ∧
      (37 / 28 : ℝ) < 4940335 / 3520783 := by
  refine ⟨twoWitnessValue_lt_twoBracketMidpoint, twoBracketMidpoint_lt_twoUpper,
    twoUpper_lt_threeWitnessValue, threeWitnessValue_lt_threeBracketMidpoint,
    threeBracketMidpoint_lt_threeUpper, threeUpper_lt_witnessFourValue,
    witnessFourValue_lt_budgetTwoWitness, budgetTwoWitness_lt_fourEntryThreeWitness⟩

/-! ## Ordering against four-entry budget witnesses -/

lemma twoBracketMidpoint_lt_budgetTwoWitness :
    twoBracketMidpoint < (37 / 28 : ℝ) := by
  norm_num [twoBracketMidpoint]

lemma threeBracketMidpoint_lt_budgetTwoWitness :
    threeBracketMidpoint < (37 / 28 : ℝ) := by
  norm_num [threeBracketMidpoint]

lemma twoBracketMidpoint_lt_fourEntryThreeWitness :
    twoBracketMidpoint < 4940335 / 3520783 := by
  norm_num [twoBracketMidpoint]

lemma threeBracketMidpoint_lt_fourEntryThreeWitness :
    threeBracketMidpoint < 4940335 / 3520783 := by
  norm_num [threeBracketMidpoint]

lemma twoBracketMidpoint_lt_witnessFourValue :
    twoBracketMidpoint < witnessFourValue := by
  norm_num [twoBracketMidpoint, witnessFourValue]

lemma threeBracketMidpoint_lt_witnessFourValue :
    threeBracketMidpoint < witnessFourValue := by
  norm_num [threeBracketMidpoint, witnessFourValue]

/-- Every rational in the exponent-two and exponent-three brackets is strictly
below every certified four-entry budget witness. -/
theorem both_brackets_lt_fourEntry_budget_values :
    twoBracketMidpoint < 37 / 28 ∧
      threeBracketMidpoint < 37 / 28 ∧
      twoBracketMidpoint < 4940335 / 3520783 ∧
      threeBracketMidpoint < 4940335 / 3520783 ∧
      twoBracketMidpoint < witnessFourValue ∧
      threeBracketMidpoint < witnessFourValue := by
  exact ⟨twoBracketMidpoint_lt_budgetTwoWitness,
    threeBracketMidpoint_lt_budgetTwoWitness,
    twoBracketMidpoint_lt_fourEntryThreeWitness,
    threeBracketMidpoint_lt_fourEntryThreeWitness,
    twoBracketMidpoint_lt_witnessFourValue,
    threeBracketMidpoint_lt_witnessFourValue⟩

/-- Ordering against every four-entry budget `K ≥ 4`, at all three exponents. -/
theorem ordering_against_all_four_entry_budgets {K : ℕ} (hK : 4 ≤ K) :
    twoBracketMidpoint < sharpMenuConstant K 2 ∧
      threeBracketMidpoint < sharpMenuConstant K 2 ∧
      twoBracketMidpoint < sharpMenuConstant K 3 ∧
      threeBracketMidpoint < sharpMenuConstant K 3 ∧
      twoBracketMidpoint < sharpMenuConstant K 4 ∧
      threeBracketMidpoint < sharpMenuConstant K 4 := by
  have h2 : (37 / 28 : ℝ) ≤ sharpMenuConstant K 2 :=
    ExponentChain2.budgetTwoWitness_le_sharpMenuConstant hK
  have h3 : (4940335 / 3520783 : ℝ) ≤ sharpMenuConstant K 3 :=
    FourEntryLower.fourEntry_witness_le_sharpMenuConstant hK
  have h3' : 3 ≤ K := by omega
  have h4 : witnessFourValue ≤ sharpMenuConstant K 4 :=
    TwoLevelFourM2.witnessFourValue_le_sharpMenuConstant h3'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact twoBracketMidpoint_lt_budgetTwoWitness.trans_le h2
  · exact threeBracketMidpoint_lt_budgetTwoWitness.trans_le h2
  · exact twoBracketMidpoint_lt_fourEntryThreeWitness.trans_le h3
  · exact threeBracketMidpoint_lt_fourEntryThreeWitness.trans_le h3
  · exact twoBracketMidpoint_lt_witnessFourValue.trans_le h4
  · exact threeBracketMidpoint_lt_witnessFourValue.trans_le h4

/-! ## Strict exponent and budget separations from the brackets -/

/-- The exponent-two upper cap is strictly below the exponent-three lower
witness, so the two tight brackets are disjoint. -/
theorem exponent_two_cap_lt_exponent_three_lower :
    (322509 / 250000 : ℝ) < threeWitnessValue :=
  twoUpper_lt_threeWitnessValue

/-- The strict exponent ordering at budget three follows from the disjoint
tight brackets. -/
theorem exponent_two_lt_exponent_three_from_brackets :
    sharpMenuConstant 3 2 < sharpMenuConstant 3 3 := by
  have h2 := Below12901M1.sharpMenuConstant_three_two_le_322509_250000
  have h3 := MaxValueBoundsM10.threeWitnessValue_le_sharpMenuConstant (K := 3) (by norm_num)
  exact lt_of_le_of_lt h2 (twoUpper_lt_threeWitnessValue.trans_le h3)

/-- The exponent-three upper cap is strictly below the exponent-four witness,
so the budget-three exponent-three bound is strictly separated from the
exponent-four constant. -/
theorem exponent_three_lt_exponent_four_from_brackets :
    sharpMenuConstant 3 3 < sharpMenuConstant 3 4 := by
  have h3 := Below33_25.M9.sharpMenuConstant_three_three_le_657_500
  have h4 := TwoLevelFourM2.witnessFourValue_le_sharpMenuConstant (K := 3) (by norm_num)
  exact lt_of_le_of_lt h3 (threeUpper_lt_witnessFourValue.trans_le h4)

/-- Exact arithmetic midpoints strictly separate the endpoints of both tight
brackets. -/
theorem exact_arithmetic_midpoint_brackets :
    twoWitnessValue < twoBracketArithmeticMidpoint ∧
      twoBracketArithmeticMidpoint < (322509 / 250000 : ℝ) ∧
      threeWitnessValue < threeBracketArithmeticMidpoint ∧
      threeBracketArithmeticMidpoint < (657 / 500 : ℝ) := by
  exact ⟨twoWitnessValue_lt_twoArithmeticMidpoint,
    twoArithmeticMidpoint_lt_twoUpper,
    threeWitnessValue_lt_threeArithmeticMidpoint,
    threeArithmeticMidpoint_lt_threeUpper⟩

/-- Both exact arithmetic midpoints also lie strictly below every certified
four-entry budget witness. -/
theorem arithmetic_midpoints_lt_four_entry_values :
    twoBracketArithmeticMidpoint < (37 / 28 : ℝ) ∧
      twoBracketArithmeticMidpoint < 4940335 / 3520783 ∧
      twoBracketArithmeticMidpoint < witnessFourValue ∧
      threeBracketArithmeticMidpoint < (37 / 28 : ℝ) ∧
      threeBracketArithmeticMidpoint < 4940335 / 3520783 ∧
      threeBracketArithmeticMidpoint < witnessFourValue := by
  have h2 := twoArithmeticMidpoint_lt_twoUpper
  have h3 := threeArithmeticMidpoint_lt_threeUpper
  have h37 : witnessFourValue < (37 / 28 : ℝ) := witnessFourValue_lt_budgetTwoWitness
  have h494 : (37 / 28 : ℝ) < 4940335 / 3520783 :=
    budgetTwoWitness_lt_fourEntryThreeWitness
  have h2w : twoBracketArithmeticMidpoint < witnessFourValue :=
    h2.trans (twoUpper_lt_threeWitnessValue.trans
      (threeWitnessValue_lt_threeBracketMidpoint.trans
        (threeBracketMidpoint_lt_threeUpper.trans threeUpper_lt_witnessFourValue)))
  have h3w : threeBracketArithmeticMidpoint < witnessFourValue :=
    h3.trans threeUpper_lt_witnessFourValue
  have h2_37 : twoBracketArithmeticMidpoint < (37 / 28 : ℝ) := h2w.trans h37
  have h3_37 : threeBracketArithmeticMidpoint < (37 / 28 : ℝ) := h3w.trans h37
  exact ⟨h2_37, h2_37.trans h494, h2w, h3_37, h3_37.trans h494, h3w⟩

/-- Strict budget separation at exponent two, with the tight cap and the
four-entry witness. -/
theorem budget_separation_two_from_tight_bracket {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 ≤ 322509 / 250000 ∧
      (322509 / 250000 : ℝ) < sharpMenuConstant K 2 := by
  refine ⟨Below12901M1.sharpMenuConstant_three_two_le_322509_250000, ?_⟩
  have hgap : (322509 / 250000 : ℝ) < 37 / 28 := by norm_num
  exact hgap.trans_le (ExponentChain2.budgetTwoWitness_le_sharpMenuConstant hK)

/-- Strict budget separation at exponent three, with the tight cap and the
four-entry witness. -/
theorem budget_separation_three_from_tight_bracket {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 ≤ 657 / 500 ∧
      (657 / 500 : ℝ) < sharpMenuConstant K 3 := by
  refine ⟨Below33_25.M9.sharpMenuConstant_three_three_le_657_500, ?_⟩
  have hgap : (657 / 500 : ℝ) < 4940335 / 3520783 := by norm_num
  exact hgap.trans_le (FourEntryLower.fourEntry_witness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.TightBracketsM3

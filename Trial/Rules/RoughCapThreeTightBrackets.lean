import Trial.Rules.RoughCapThreeBelow12901
import Trial.Rules.RoughCapThreeBelow33_25Bracket
import Trial.Rules.RoughCapThreeExponentChain2
import Trial.Rules.RoughCapThreeLowerThreeBetter

/-!
# Tight rational brackets and four-entry budget separation

This module packages the strongest proved rational witness values from
`RoughCapThreeMaxValueBounds` with the universal coefficient-sum caps from
`RoughCapThreeBelow12901` and `RoughCapThreeBelow33_25Bracket`.

At exponent two the bracket width is less than `10⁻⁵`; at exponent three it
is less than `10⁻³`.  Exact rational midpoints and midpoint-error bounds are
included.  Finally, the four-entry witnesses separate the budget-three
constants from `sharpMenuConstant K 2` and `sharpMenuConstant K 3` for every
`K ≥ 4`, with explicit rational separators.
-/

namespace SafeAgents.Rough.Cap3.TightBracketsM7

open scoped Real
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The exact exponent-two lower witness from `MaxValueBoundsM10`. -/
noncomputable def bracketTwoLower : ℝ :=
  445312521678028296030537191053318187817263 /
    345194042071780281793009691493318187817263

/-- The proved universal exponent-two upper cap. -/
noncomputable def bracketTwoUpper : ℝ := 322509 / 250000

/-- The exact midpoint of the exponent-two bracket. -/
noncomputable def bracketTwoMidpoint : ℝ :=
  (bracketTwoLower + bracketTwoUpper) / 2

/-- The exact exponent-three lower witness from `MaxValueBoundsM10`. -/
noncomputable def bracketThreeLower : ℝ :=
  3798631952463146129606856083491372001578656380391941983839056388507263543 /
    2891183926003665476978633554045279188473068620391941983839056388507263543

/-- The proved universal exponent-three upper cap. -/
noncomputable def bracketThreeUpper : ℝ := 657 / 500

/-- The exact midpoint of the exponent-three bracket. -/
noncomputable def bracketThreeMidpoint : ℝ :=
  (bracketThreeLower + bracketThreeUpper) / 2

/-- The exponent-two sharp constant lies in the stated rational bracket. -/
lemma sharpMenuConstant_three_two_bracket :
    bracketTwoLower ≤ sharpMenuConstant 3 2 ∧
      sharpMenuConstant 3 2 ≤ bracketTwoUpper := by
  constructor
  · change SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue ≤
      sharpMenuConstant 3 2
    exact SafeAgents.Rough.Cap3.MaxValueBoundsM10.twoWitnessValue_le_sharpMenuConstant
      (by norm_num)
  · change sharpMenuConstant 3 2 ≤ 322509 / 250000
    exact SafeAgents.Rough.Cap3.Below12901M1.sharpMenuConstant_three_two_le_322509_250000

/-- The exponent-three sharp constant lies in the stated rational bracket. -/
lemma sharpMenuConstant_three_three_bracket :
    bracketThreeLower ≤ sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 ≤ bracketThreeUpper := by
  constructor
  · change SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue ≤
      sharpMenuConstant 3 3
    exact SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue_le_sharpMenuConstant
      (by norm_num)
  · change sharpMenuConstant 3 3 ≤ 657 / 500
    exact SafeAgents.Rough.Cap3.Below33_25.M9.sharpMenuConstant_three_three_le_657_500

/-- The exponent-two endpoints are strictly ordered. -/
lemma bracketTwoLower_lt_upper : bracketTwoLower < bracketTwoUpper := by
  norm_num [bracketTwoLower, bracketTwoUpper]

/-- The exponent-three endpoints are strictly ordered. -/
lemma bracketThreeLower_lt_upper : bracketThreeLower < bracketThreeUpper := by
  norm_num [bracketThreeLower, bracketThreeUpper]

/-- The exponent-two bracket has width strictly below `10⁻⁵`. -/
lemma bracketTwo_width_lt : bracketTwoUpper - bracketTwoLower < 1 / 100000 := by
  norm_num [bracketTwoLower, bracketTwoUpper]

/-- The exponent-three bracket has width strictly below `10⁻³`. -/
lemma bracketThree_width_lt : bracketThreeUpper - bracketThreeLower < 1 / 1000 := by
  norm_num [bracketThreeLower, bracketThreeUpper]

/-- The exact rational midpoint certificate at exponent two. -/
lemma bracketTwoMidpoint_eq :
    bracketTwoMidpoint =
      222656315734034860908416060357148102389073422867 /
        172597021035890140896504845746659093908631500000 := by
  norm_num [bracketTwoMidpoint, bracketTwoLower, bracketTwoUpper]

/-- The exact rational midpoint certificate at exponent three. -/
lemma bracketThreeMidpoint_eq :
    bracketThreeMidpoint =
      3798823815615981283178390286753434427616134273793476875301788241502903919251 /
        2891183926003665476978633554045279188473068620391941983839056388507263543000 := by
  norm_num [bracketThreeMidpoint, bracketThreeLower, bracketThreeUpper]

/-- The exponent-two midpoint strictly separates the two endpoints. -/
lemma bracketTwoLower_lt_midpoint : bracketTwoLower < bracketTwoMidpoint := by
  unfold bracketTwoMidpoint
  linarith [bracketTwoLower_lt_upper]

lemma bracketTwoMidpoint_lt_upper : bracketTwoMidpoint < bracketTwoUpper := by
  unfold bracketTwoMidpoint
  linarith [bracketTwoLower_lt_upper]

/-- The exponent-three midpoint strictly separates the two endpoints. -/
lemma bracketThreeLower_lt_midpoint : bracketThreeLower < bracketThreeMidpoint := by
  unfold bracketThreeMidpoint
  linarith [bracketThreeLower_lt_upper]

lemma bracketThreeMidpoint_lt_upper : bracketThreeMidpoint < bracketThreeUpper := by
  unfold bracketThreeMidpoint
  linarith [bracketThreeLower_lt_upper]

/-- The exponent-two midpoint approximates the sharp constant to within half
the requested bracket-width threshold. -/
lemma abs_sharpMenuConstant_three_two_sub_midpoint_lt :
    |sharpMenuConstant 3 2 - bracketTwoMidpoint| < 1 / 200000 := by
  have h := sharpMenuConstant_three_two_bracket
  rw [abs_lt]
  constructor
  · unfold bracketTwoMidpoint
    linarith [h.1, h.2, bracketTwo_width_lt]
  · unfold bracketTwoMidpoint
    linarith [h.1, h.2, bracketTwo_width_lt]

/-- The exponent-three midpoint approximates the sharp constant to within half
the requested bracket-width threshold. -/
lemma abs_sharpMenuConstant_three_three_sub_midpoint_lt :
    |sharpMenuConstant 3 3 - bracketThreeMidpoint| < 1 / 2000 := by
  have h := sharpMenuConstant_three_three_bracket
  rw [abs_lt]
  constructor
  · unfold bracketThreeMidpoint
    linarith [h.1, h.2, bracketThree_width_lt]
  · unfold bracketThreeMidpoint
    linarith [h.1, h.2, bracketThree_width_lt]

/-- The newer `LowerThreeBetter` witness is also dominated by the exact lower
endpoint used here, so the packaging does not discard that improvement. -/
lemma lowerThreeBetter_witness_lt_bracketThreeLower :
    (1959175679946723191351849075 /
        1491151894935844711644941471 : ℝ) < bracketThreeLower := by
  norm_num [bracketThreeLower]

/-- Every budget at least four has a strictly larger exponent-two sharp
constant than budget three. -/
lemma sharpMenuConstant_three_two_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < sharpMenuConstant K 2 := by
  calc
    sharpMenuConstant 3 2 ≤ bracketTwoUpper :=
      sharpMenuConstant_three_two_bracket.2
    _ < 37 / 28 := by norm_num [bracketTwoUpper]
    _ ≤ sharpMenuConstant K 2 :=
      SafeAgents.Rough.Cap3.ExponentChain2.budgetTwoWitness_le_sharpMenuConstant hK

/-- Every budget at least four has a strictly larger exponent-three sharp
constant than budget three. -/
lemma sharpMenuConstant_three_three_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < sharpMenuConstant K 3 := by
  calc
    sharpMenuConstant 3 3 ≤ bracketThreeUpper :=
      sharpMenuConstant_three_three_bracket.2
    _ < 4940335 / 3520783 := by norm_num [bracketThreeUpper]
    _ ≤ sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap3.FourEntryLower.fourEntry_witness_le_sharpMenuConstant hK

/-- The exact midpoint between the exponent-two budget-three cap and the
four-entry witness value. -/
noncomputable def budgetTwoSeparator : ℝ := (bracketTwoUpper + 37 / 28) / 2

/-- The exact midpoint between the exponent-three budget-three cap and the
four-entry witness value. -/
noncomputable def budgetThreeSeparator : ℝ :=
  (bracketThreeUpper + 4940335 / 3520783) / 2

lemma budgetTwoSeparator_eq : budgetTwoSeparator = 4570063 / 3500000 := by
  norm_num [budgetTwoSeparator, bracketTwoUpper]

lemma budgetThreeSeparator_eq :
    budgetThreeSeparator = 4783321931 / 3520783000 := by
  norm_num [budgetThreeSeparator, bracketThreeUpper]

/-- An explicit rational separator for all exponent-two budgets `K ≥ 4`. -/
lemma rational_budget_separator_two {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < budgetTwoSeparator ∧
      budgetTwoSeparator < sharpMenuConstant K 2 := by
  constructor
  · apply lt_of_le_of_lt sharpMenuConstant_three_two_bracket.2
    norm_num [budgetTwoSeparator, bracketTwoUpper]
  · apply lt_of_lt_of_le ?_
      (SafeAgents.Rough.Cap3.ExponentChain2.budgetTwoWitness_le_sharpMenuConstant hK)
    norm_num [budgetTwoSeparator, bracketTwoUpper]

/-- An explicit rational separator for all exponent-three budgets `K ≥ 4`. -/
lemma rational_budget_separator_three {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < budgetThreeSeparator ∧
      budgetThreeSeparator < sharpMenuConstant K 3 := by
  constructor
  · apply lt_of_le_of_lt sharpMenuConstant_three_three_bracket.2
    norm_num [budgetThreeSeparator, bracketThreeUpper]
  · apply lt_of_lt_of_le ?_
      (SafeAgents.Rough.Cap3.FourEntryLower.fourEntry_witness_le_sharpMenuConstant hK)
    norm_num [budgetThreeSeparator, bracketThreeUpper]

end SafeAgents.Rough.Cap3.TightBracketsM7

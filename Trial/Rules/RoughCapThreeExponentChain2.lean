import Trial.Rules.RoughCapThreeMaxValueBounds
import Trial.Rules.RoughCapThreeBelowThirteenTenths
import Trial.Rules.RoughCapThreeThreeTwoNegative
import Trial.Rules.RoughCapThreeTwoLevelFour
import Trial.Rules.RoughCapThreeExponentFourSharp
import Trial.Rules.RoughCapThreeFourEntryLower

/-!
# Rational exponent and budget chains for the three-action sharp constants

At budget three, the certified bounds separate the exponents two, three and
four.  The rational number `13 / 10` separates exponents two and three, while
`33 / 25` separates the budget-three exponent-three upper bound from the
exponent-four lower witness.

The file also gives a new four-entry exponent-two witness `(1, 5, 5, 5)`.
Its exact coefficient sum is `37 / 28`, so `13 / 10` also separates the
budget-three exponent-two constant from every budget at least four.
-/

namespace SafeAgents.Rough.Cap3.ExponentChain2

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The four-entry exponent-two witness `(1, 5, 5, 5)`. -/
noncomputable def budgetTwoQ : Fin 4 → ℝ := fun i => if i = 0 then 1 else 5

lemma budgetTwoQ_pos : ∀ i, 0 < budgetTwoQ i := by
  intro i
  fin_cases i <;> norm_num [budgetTwoQ]

/-- Exact rational coefficient-sum certificate for `(1, 5, 5, 5)` at exponent
two.  The four coefficients are `65/56` and three copies of `-3/56`. -/
lemma coeffSum_budgetTwoQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2 budgetTwoQ a|) =
      (37 / 28 : ℝ) := by
  norm_num [budgetTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The four-entry exponent-two witness lower-bounds every sharp constant with
budget at least four. -/
theorem budgetTwoWitness_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (37 / 28 : ℝ) ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := budgetTwoQ) (fun a _ => budgetTwoQ_pos a) h4
  rwa [coeffSum_budgetTwoQ] at hle

/-- The old budget-three exponent-two cap lies below `13 / 10`. -/
lemma cap_12901_10000_lt_thirteen_tenths :
    (12901 / 10000 : ℝ) < 13 / 10 := by
  norm_num

/-- The new four-entry exponent-two value lies above `13 / 10`. -/
lemma thirteen_tenths_lt_37_28 : (13 / 10 : ℝ) < 37 / 28 := by
  norm_num

/-- The sharp exponent-three lower witness lies above `13 / 10`. -/
lemma thirteen_tenths_lt_threeWitnessValue :
    (13 / 10 : ℝ) <
      SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue := by
  norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue]

/-- The sharp exponent-four lower witness lies above `33 / 25`. -/
lemma thirtyThree_twentyfifths_lt_witnessFourValue :
    (33 / 25 : ℝ) < SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue]

/-- `13 / 10` is a strict lower separator for exponent three at every budget
at least three. -/
theorem thirteen_tenths_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (13 / 10 : ℝ) < sharpMenuConstant K 3 :=
  thirteen_tenths_lt_threeWitnessValue.trans_le
    (SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue_le_sharpMenuConstant hK)

/-- `33 / 25` is a strict lower separator for exponent four at every budget
at least three. -/
theorem thirtyThree_twentyfifths_lt_sharpMenuConstant_four {K : ℕ} (hK : 3 ≤ K) :
    (33 / 25 : ℝ) < sharpMenuConstant K 4 :=
  thirtyThree_twentyfifths_lt_witnessFourValue.trans_le
    (SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue_le_sharpMenuConstant hK)

/-- The budget-three exponent-two constant is strictly below the exponent-three
constant at every budget at least three. -/
theorem exponent_two_lt_exponent_three {K : ℕ} (hK : 3 ≤ K) :
    sharpMenuConstant 3 2 < sharpMenuConstant K 3 := by
  calc
    sharpMenuConstant 3 2 ≤ 12901 / 10000 :=
      SafeAgents.Rough.Cap3.BelowThirteenTenths.sharpMenuConstant_three_two_le_12901_10000
    _ < 13 / 10 := cap_12901_10000_lt_thirteen_tenths
    _ < sharpMenuConstant K 3 := thirteen_tenths_lt_sharpMenuConstant_three hK

/-- The budget-three exponent-three constant is strictly below the
exponent-four constant at every budget at least three. -/
theorem exponent_three_lt_exponent_four {K : ℕ} (hK : 3 ≤ K) :
    sharpMenuConstant 3 3 < sharpMenuConstant K 4 := by
  calc
    sharpMenuConstant 3 3 ≤ 33 / 25 :=
      SafeAgents.Rough.Cap3.ThreeTwoNegative.sharpMenuConstant_three_three_le_33_25
    _ < sharpMenuConstant K 4 := thirtyThree_twentyfifths_lt_sharpMenuConstant_four hK

/-- The strict exponent ordering at budget three. -/
theorem exponent_chain_at_three :
    sharpMenuConstant 3 2 < sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 < sharpMenuConstant 3 4 :=
  ⟨exponent_two_lt_exponent_three (by norm_num),
    exponent_three_lt_exponent_four (by norm_num)⟩

/-- The fully rational separator chain at budget three. -/
theorem rational_exponent_chain_at_three :
    sharpMenuConstant 3 2 < (13 / 10 : ℝ) ∧
      (13 / 10 : ℝ) < sharpMenuConstant 3 3 ∧
      sharpMenuConstant 3 3 ≤ (33 / 25 : ℝ) ∧
      (33 / 25 : ℝ) < sharpMenuConstant 3 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SafeAgents.Rough.Cap3.BelowThirteenTenths.sharpMenuConstant_three_two_le_12901_10000.trans_lt
      cap_12901_10000_lt_thirteen_tenths
  · exact thirteen_tenths_lt_sharpMenuConstant_three (by norm_num)
  · exact SafeAgents.Rough.Cap3.ThreeTwoNegative.sharpMenuConstant_three_three_le_33_25
  · exact thirtyThree_twentyfifths_lt_sharpMenuConstant_four (by norm_num)

/-- Strict budget separation at exponent two, with the explicit rational
separator `13 / 10`. -/
theorem rational_separation_sharpMenuConstant_at_two {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < (13 / 10 : ℝ) ∧
      (13 / 10 : ℝ) < sharpMenuConstant K 2 := by
  constructor
  · exact SafeAgents.Rough.Cap3.BelowThirteenTenths.sharpMenuConstant_three_two_le_12901_10000.trans_lt
      cap_12901_10000_lt_thirteen_tenths
  · exact thirteen_tenths_lt_37_28.trans_le (budgetTwoWitness_le_sharpMenuConstant hK)

/-- The new four-entry witness makes the budget-three exponent-two constant
strictly smaller than the constant at every budget at least four. -/
theorem sharpMenuConstant_three_two_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < sharpMenuConstant K 2 :=
  (rational_separation_sharpMenuConstant_at_two hK).1.trans
    (rational_separation_sharpMenuConstant_at_two hK).2

/-- Rational budget separations at exponents two and three simultaneously. -/
theorem rational_budget_separations_two_and_three {K : ℕ} (hK : 4 ≤ K) :
    (sharpMenuConstant 3 2 < (13 / 10 : ℝ) ∧
        (13 / 10 : ℝ) < sharpMenuConstant K 2) ∧
      (sharpMenuConstant 3 3 < (7 / 5 : ℝ) ∧
        (7 / 5 : ℝ) < sharpMenuConstant K 3) :=
  ⟨rational_separation_sharpMenuConstant_at_two hK,
    SafeAgents.Rough.Cap3.FourEntryLower.rational_separation_sharpMenuConstant_at_three hK⟩

/-- Budget comparison at all three exponents.  The first two inequalities are
strict by the explicit four-entry witnesses; at exponent four the current
bounds prove monotonicity, but not a strict rational separation. -/
theorem budget_comparison_chain {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 2 < sharpMenuConstant K 2 ∧
      sharpMenuConstant 3 3 < sharpMenuConstant K 3 ∧
      sharpMenuConstant 3 4 ≤ sharpMenuConstant K 4 := by
  refine ⟨sharpMenuConstant_three_two_lt_of_four_le hK, ?_, ?_⟩
  · exact SafeAgents.Rough.Cap3.FourEntryLower.sharpMenuConstant_three_three_lt_of_four_le hK
  · exact sharpMenuConstant_mono (by norm_num) (by omega) (by norm_num : (1 : ℝ) ≤ 4)

/-- The exponent-four rational bracket at budget three, including the current
universal upper cap. -/
theorem exponent_four_rational_bracket :
    SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue ≤ sharpMenuConstant 3 4 ∧
      sharpMenuConstant 3 4 ≤ (13 / 9 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap3.ExponentFourSharpM8.sharpMenuConstant_three_four_le_thirteen_ninths⟩

end SafeAgents.Rough.Cap3.ExponentChain2

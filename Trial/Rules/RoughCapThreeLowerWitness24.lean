import Trial.Rules.RoughCapThreeMaxValueBounds
import Trial.Rules.RoughCapThreeTwoLevelFour

/-!
# Sharper certified lower bounds at exponents three and four

This file improves the rational lower witnesses for `sharpMenuConstant K 3`
and `sharpMenuConstant K 4` at every budget `K ≥ 3` by evaluating the exact
two-level coefficient-sum rational functions at much closer continued-fraction
convergents to the certified maximizers.
-/

namespace SafeAgents.Rough.Cap3.LowerWitnessM4

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-! ## Exponent three -/

/-- A continued-fraction convergent to the exponent-three two-level
maximizer (accurate to better than `2e-19`). -/
noncomputable def witnessR3 : ℝ := 5618607581 / 1915048339

lemma witnessR3_ge_two : (2 : ℝ) ≤ witnessR3 := by
  norm_num [witnessR3]

/-- The exact rational coefficient sum at `witnessR3`. -/
noncomputable def witnessValue3 : ℝ :=
  9784213499796067749134633700399154951804572357125 /
    7446881180698673006676132550041804054612621787737

lemma fThree_witnessR3 :
    SafeAgents.Rough.Cap3.TwoLevelClass.fThree witnessR3 = witnessValue3 := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelClass.fThree, witnessR3, witnessValue3]

/-- Exact rational coefficient-sum certificate for the improved
exponent-three two-level witness. -/
lemma sum_abs_menuCoeff_three_witness3 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevelQ witnessR3) a|) =
        witnessValue3 := by
  rw [SafeAgents.Rough.Cap3.TwoLevelOptM9.sum_abs_menuCoeff_twoLevel_three_of_two_le
    witnessR3_ge_two]
  exact fThree_witnessR3

lemma old_threeWitnessValue_lt_witnessValue3 :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue < witnessValue3 := by
  norm_num [SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue, witnessValue3]

/-- **Improved exponent-three lower bound.**  Every budget `K ≥ 3` satisfies
`witnessValue3 ≤ sharpMenuConstant K 3`. -/
theorem witnessValue3_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    witnessValue3 ≤ sharpMenuConstant K 3 := by
  have h := SafeAgents.Rough.Cap3.TwoLevelOptM9.twoLevel_three_le_sharpMenuConstant
    hK (r := witnessR3) witnessR3_ge_two
  have heq :
      (witnessR3 ^ 5 + 10 * witnessR3 ^ 3 - 10 * witnessR3 ^ 2 - 4) /
          ((witnessR3 ^ 2 + 2) * (witnessR3 ^ 3 + 2)) = witnessValue3 := by
    norm_num [witnessR3, witnessValue3]
  rwa [heq] at h

/-- The improved exponent-three witness strictly beats the previous
`threeWitnessValue` lower bound at every budget `K ≥ 3`. -/
theorem old_threeWitnessValue_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    SafeAgents.Rough.Cap3.MaxValueBoundsM10.threeWitnessValue <
      sharpMenuConstant K 3 :=
  old_threeWitnessValue_lt_witnessValue3.trans_le
    (witnessValue3_le_sharpMenuConstant hK)

/-- A clean decimal rational milestone below the new exponent-three value. -/
lemma cleanMilestone3_lt_witnessValue3 :
    (1313867277103258971 / 1000000000000000000 : ℝ) < witnessValue3 := by
  norm_num [witnessValue3]

/-- The clean rational milestone is also a lower bound for
`sharpMenuConstant K 3` for every budget `K ≥ 3`. -/
theorem cleanMilestone3_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1313867277103258971 / 1000000000000000000 : ℝ) ≤
      sharpMenuConstant K 3 :=
  cleanMilestone3_lt_witnessValue3.le.trans
    (witnessValue3_le_sharpMenuConstant hK)

/-! ## Exponent four -/

/-- A continued-fraction convergent to the exponent-four two-level
maximizer (accurate to better than `6e-17`). -/
noncomputable def witnessR4 : ℝ := 104613418 / 48743887

lemma witnessR4_ge_two : (2 : ℝ) ≤ witnessR4 := by
  norm_num [witnessR4]

/-- The exact rational coefficient sum at `witnessR4`. -/
noncomputable def witnessValue4 : ℝ :=
  19851624100519519491215645478194110284262753866019876847 /
    15033919447871146206726629830592298524691104096236414377

lemma fFour_witnessR4 :
    SafeAgents.Rough.Cap3.TwoLevelFourM2.fFour witnessR4 = witnessValue4 := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelFourM2.fFour, witnessR4, witnessValue4]

/-- Exact rational coefficient-sum certificate for the improved
exponent-four two-level witness. -/
lemma sum_abs_menuCoeff_four_witness4 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (SafeAgents.Rough.Cap3.TwoLevelFourM2.twoLevelQ witnessR4) a|) =
        witnessValue4 := by
  rw [SafeAgents.Rough.Cap3.TwoLevelFourM2.sum_abs_menuCoeff_four_twoLevel_of_two_le
    witnessR4_ge_two]
  exact fFour_witnessR4

lemma old_witnessFourValue_lt_witnessValue4 :
    SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue < witnessValue4 := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue, witnessValue4]

/-- **Improved exponent-four lower bound.**  Every budget `K ≥ 3` satisfies
`witnessValue4 ≤ sharpMenuConstant K 4`. -/
theorem witnessValue4_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    witnessValue4 ≤ sharpMenuConstant K 4 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := K) hK (s := 4) (c := witnessValue4) (by norm_num)
    (q := SafeAgents.Rough.Cap3.TwoLevelFourM2.twoLevelQ witnessR4)
    (fun i => SafeAgents.Rough.Cap3.TwoLevelFourM2.twoLevelQ_pos
      (r := witnessR4) (by linarith [witnessR4_ge_two]) i)
    sum_abs_menuCoeff_four_witness4

/-- The improved exponent-four witness strictly beats the previous
`witnessFourValue` lower bound at every budget `K ≥ 3`. -/
theorem old_witnessFourValue_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    SafeAgents.Rough.Cap3.TwoLevelFourM2.witnessFourValue <
      sharpMenuConstant K 4 :=
  old_witnessFourValue_lt_witnessValue4.trans_le
    (witnessValue4_le_sharpMenuConstant hK)

/-- A clean decimal rational milestone below the new exponent-four value. -/
lemma cleanMilestone4_lt_witnessValue4 :
    (1320455664895196478 / 1000000000000000000 : ℝ) < witnessValue4 := by
  norm_num [witnessValue4]

/-- The clean rational milestone is also a lower bound for
`sharpMenuConstant K 4` for every budget `K ≥ 3`. -/
theorem cleanMilestone4_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1320455664895196478 / 1000000000000000000 : ℝ) ≤
      sharpMenuConstant K 4 :=
  cleanMilestone4_lt_witnessValue4.le.trans
    (witnessValue4_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.LowerWitnessM4

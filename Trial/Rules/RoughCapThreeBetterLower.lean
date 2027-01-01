import Trial.Rules.RoughCapThreeTwoLevelBest
import Trial.Rules.RoughCapThreeTwoLevelClass

/-!
# Closer rational witnesses for the three-action coefficient sum

A numerical search over arbitrary positive triples found no three-distinct-entry
point improving on the two-level optimum.  The two-level witnesses can,
however, be improved by using continued-fraction convergents closer to the
critical ratios.  This file gives exact rational evaluations and transfers them
to lower bounds for `sharpMenuConstant`.
-/

namespace SafeAgents.Rough.Cap3.BetterLowerM9

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.TwoLevelOptM5

/-- A closer exponent-two ratio than `1026 / 163`. -/
noncomputable def betterR2 : ℝ := 70792 / 11247

/-- The exact exponent-two coefficient sum at `betterR2`. -/
noncomputable def betterValue2 : ℝ := 158385347473669 / 122775973362163

/-- A closer exponent-three ratio than both `311 / 106` and `117357 / 40000`. -/
noncomputable def betterR3 : ℝ := 39030 / 13303

/-- The exact exponent-three coefficient sum at `betterR3`. -/
noncomputable def betterValue3 : ℝ :=
  39565365463539713260007 / 30113669891201808730393

/-- Exact rational certificate for the improved exponent-two witness. -/
lemma coeffSum_two_betterR2 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevel betterR2) a|) = betterValue2 := by
  rw [coeffSum_two_twoLevel betterR2 (by norm_num [betterR2])]
  norm_num [betterR2, betterValue2]

/-- Exact rational certificate for the improved exponent-three witness. -/
lemma coeffSum_three_betterR3 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevel betterR3) a|) = betterValue3 := by
  rw [coeffSum_three_twoLevel betterR3 (by norm_num [betterR3])]
  norm_num [betterR3, betterValue3]

/-- The new exponent-two value strictly beats the `1026 / 163` witness. -/
lemma witness1026_lt_betterValue2 :
    (241085119 / 186882566 : ℝ) < betterValue2 := by
  norm_num [betterValue2]

/-- The new exponent-three value strictly beats the `311 / 106` witness. -/
lemma witness311_lt_betterValue3 :
    (5083713169247 / 3869274513759 : ℝ) < betterValue3 := by
  norm_num [betterValue3]

/-- It also strictly beats the closer endpoint witness already proved in
`RoughCapThreeTwoLevelClass`. -/
lemma classThreeWitness_lt_betterValue3 :
    SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeWitnessValue < betterValue3 := by
  norm_num [SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeWitnessValue,
    betterValue3]

/-- The improved exponent-two coefficient sum is a lower bound for every
universal sharp constant with budget at least three. -/
theorem betterValue2_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    betterValue2 ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 := by
  exact coeffSum_witness_le_sharpMenuConstant hK (by norm_num)
    (fun i => twoLevel_pos (by norm_num [betterR2]) i) coeffSum_two_betterR2

/-- The improved exponent-three coefficient sum is a lower bound for every
universal sharp constant with budget at least three. -/
theorem betterValue3_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    betterValue3 ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  exact coeffSum_witness_le_sharpMenuConstant hK (by norm_num)
    (fun i => twoLevel_pos (by norm_num [betterR3]) i) coeffSum_three_betterR3

/-- Strict improvement of the exponent-two lower bound at every budget `K ≥ 3`. -/
theorem witness1026_lt_sharpMenuConstant_better {K : ℕ} (hK : 3 ≤ K) :
    (241085119 / 186882566 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
  witness1026_lt_betterValue2.trans_le (betterValue2_le_sharpMenuConstant hK)

/-- Strict improvement of the exponent-three lower bound at every budget `K ≥ 3`. -/
theorem witness311_lt_sharpMenuConstant_better {K : ℕ} (hK : 3 ≤ K) :
    (5083713169247 / 3869274513759 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  witness311_lt_betterValue3.trans_le (betterValue3_le_sharpMenuConstant hK)

/-- Even the newer exponent-three endpoint lower bound is strictly improved. -/
theorem classThreeWitness_lt_sharpMenuConstant_better {K : ℕ} (hK : 3 ≤ K) :
    SafeAgents.Rough.Cap3.TwoLevelClassM8.twoLevelThreeWitnessValue <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  classThreeWitness_lt_betterValue3.trans_le (betterValue3_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.BetterLowerM9

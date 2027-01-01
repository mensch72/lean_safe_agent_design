import Trial.Rules.RoughCapThreeExactCaseFiveSix
import Trial.Rules.RoughCapThreeBelowCardFive
import Trial.Rules.RoughCapThreeExponentSixPositiveSOS

/-!
# Sharper rational two-level lower witnesses at exponents five and six

The earlier rational witnesses `r = 47 / 26` and `r = 86 / 53` are not
particularly close to the respective two-level optima.  Here we use the
continued-fraction convergents `r = 481 / 266` (exponent five) and
`r = 12101 / 7458` (exponent six), evaluate the exact two-level
coefficient sums, and prove exact rational improvements of the universal
lower bounds for `sharpMenuConstant K 5` and `sharpMenuConstant K 6`.
-/

namespace SafeAgents.Rough.Cap3.BetterWitness56.M5

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7

/-! ## Exponent five -/

/-- A continued-fraction convergent to the exponent-five two-level maximizer
(accurate to better than `5e-6`). -/
noncomputable def witnessR5 : ℝ := 481 / 266

lemma witnessR5_ge_eight_fifths : (8 / 5 : ℝ) ≤ witnessR5 := by
  norm_num [witnessR5]

/-- The exact rational coefficient sum at `witnessR5`. -/
noncomputable def witnessValue5 : ℝ :=
  2388604198150113626082497 / 1805213690718941179531329

lemma fFive_witnessR5 : fFive witnessR5 = witnessValue5 := by
  norm_num [fFive, fFiveNum, fFiveDen, witnessR5, witnessValue5]

/-- Exact rational coefficient-sum certificate for the improved exponent-five
two-level witness. -/
lemma sum_abs_menuCoeff_five_witness5 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ witnessR5) a|) = witnessValue5 := by
  rw [sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le witnessR5_ge_eight_fifths]
  exact fFive_witnessR5

/-- The improved exponent-five witness strictly improves the previous
`47 / 26` exact value. -/
lemma old_witness_five_lt_witnessValue5 :
    (646771187982277 / 488804488366149 : ℝ) < witnessValue5 := by
  norm_num [witnessValue5]

/-- **Improved exponent-five lower bound.**  Every budget `K ≥ 3` satisfies
`witnessValue5 ≤ sharpMenuConstant K 5`. -/
theorem witnessValue5_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    witnessValue5 ≤ sharpMenuConstant K 5 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num)
    (fun i => witnessQ_pos (r := witnessR5)
      (by linarith [witnessR5_ge_eight_fifths]) i)
    sum_abs_menuCoeff_five_witness5

/-- The improved exponent-five witness strictly beats the previous `47 / 26`
lower bound at every budget `K ≥ 3`. -/
theorem old_witness_five_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (646771187982277 / 488804488366149 : ℝ) < sharpMenuConstant K 5 :=
  old_witness_five_lt_witnessValue5.trans_le
    (witnessValue5_le_sharpMenuConstant hK)

/-- A clean decimal rational milestone below the improved exponent-five
value. -/
lemma cleanMilestone5_lt_witnessValue5 :
    (1323169777 / 1000000000 : ℝ) < witnessValue5 := by
  norm_num [witnessValue5]

/-- The clean decimal milestone is a lower bound for `sharpMenuConstant K 5`
for every budget `K ≥ 3`. -/
theorem cleanMilestone5_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1323169777 / 1000000000 : ℝ) ≤ sharpMenuConstant K 5 :=
  cleanMilestone5_lt_witnessValue5.le.trans
    (witnessValue5_le_sharpMenuConstant hK)

/-- The improved exponent-five witness remains strictly below the current
`331 / 250` cap. -/
lemma witnessValue5_lt_331_250 : witnessValue5 < 331 / 250 := by
  norm_num [witnessValue5]

/-- The new exact lower witness tightens the exponent-five bracket width with
the existing cap from below `1 / 1000` to below `831 / 1000000`. -/
lemma cap_sub_witnessValue5_lt :
    (331 / 250 : ℝ) - witnessValue5 < 831 / 1000000 := by
  norm_num [witnessValue5]

/-- Improved exact rational bracket for the exponent-five sharp constant. -/
theorem sharpMenuConstant_three_five_bracket_better :
    witnessValue5 ≤ sharpMenuConstant 3 5 ∧
      sharpMenuConstant 3 5 ≤ 331 / 250 :=
  ⟨witnessValue5_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap3.BelowCardFive.M8.sharpMenuConstant_three_five_le_331_250⟩

/-! ## Exponent six -/

/-- A continued-fraction convergent to the exponent-six two-level maximizer
(accurate to better than `3e-9`). -/
noncomputable def witnessR6 : ℝ := 12101 / 7458

lemma witnessR6_ge_three_halves : (3 / 2 : ℝ) ≤ witnessR6 := by
  norm_num [witnessR6]

/-- The exact rational coefficient sum at `witnessR6`. -/
noncomputable def witnessValue6 : ℝ :=
  1410446482577991925970677406358061853087197661 /
    1064854148143402364392235475806235080762067293

lemma fSix_witnessR6 : fSix witnessR6 = witnessValue6 := by
  norm_num [fSix, fSixNum, fSixDen, witnessR6, witnessValue6]

/-- Exact rational coefficient-sum certificate for the improved exponent-six
two-level witness. -/
lemma sum_abs_menuCoeff_six_witness6 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (witnessQ witnessR6) a|) = witnessValue6 := by
  rw [sum_abs_menuCoeff_six_twoLevel_of_three_halves_le witnessR6_ge_three_halves]
  exact fSix_witnessR6

/-- The improved exponent-six witness strictly improves the previous
`86 / 53` exact value. -/
lemma old_witness_six_lt_witnessValue6 :
    (274531713646811042593 / 207265033075978544319 : ℝ) < witnessValue6 := by
  norm_num [witnessValue6]

/-- **Improved exponent-six lower bound.**  Every budget `K ≥ 3` satisfies
`witnessValue6 ≤ sharpMenuConstant K 6`. -/
theorem witnessValue6_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    witnessValue6 ≤ sharpMenuConstant K 6 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num)
    (fun i => witnessQ_pos (r := witnessR6)
      (by linarith [witnessR6_ge_three_halves]) i)
    sum_abs_menuCoeff_six_witness6

/-- The improved exponent-six witness strictly beats the previous `86 / 53`
lower bound at every budget `K ≥ 3`. -/
theorem old_witness_six_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (274531713646811042593 / 207265033075978544319 : ℝ) <
      sharpMenuConstant K 6 :=
  old_witness_six_lt_witnessValue6.trans_le
    (witnessValue6_le_sharpMenuConstant hK)

/-- A clean decimal rational milestone below the improved exponent-six
value. -/
lemma cleanMilestone6_lt_witnessValue6 :
    (1324544290 / 1000000000 : ℝ) < witnessValue6 := by
  norm_num [witnessValue6]

/-- The clean decimal milestone is a lower bound for `sharpMenuConstant K 6`
for every budget `K ≥ 3`. -/
theorem cleanMilestone6_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1324544290 / 1000000000 : ℝ) ≤ sharpMenuConstant K 6 :=
  cleanMilestone6_lt_witnessValue6.le.trans
    (witnessValue6_le_sharpMenuConstant hK)

/-- The improved exponent-six witness remains strictly below the current
`6623 / 5000` cap. -/
lemma witnessValue6_lt_6623_5000 : witnessValue6 < 6623 / 5000 := by
  norm_num [witnessValue6]

/-- The new exact lower witness tightens the exponent-six bracket width with
the existing `6623 / 5000` cap below `56 / 1000000`. -/
lemma cap_sub_witnessValue6_lt :
    (6623 / 5000 : ℝ) - witnessValue6 < 56 / 1000000 := by
  norm_num [witnessValue6]

/-- Improved exact rational bracket for the exponent-six sharp constant. -/
theorem sharpMenuConstant_three_six_bracket_better :
    witnessValue6 ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ 6623 / 5000 :=
  ⟨witnessValue6_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10.sharpMenuConstant_three_six_le_6623_5000⟩

end SafeAgents.Rough.Cap3.BetterWitness56.M5

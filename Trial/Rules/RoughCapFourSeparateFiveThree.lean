import Trial.Rules.RoughCapFourThreeBelow27
import Trial.Rules.RoughCapFourFiveThreeWitness
import Trial.Rules.RoughCapFourFiveThreeSharp

/-!
# Unconditional four/five separation at exponent three

The four-entry cap `351 / 250` lies strictly below the five-entry witness
`31553899 / 21405035`.  The rational separator `737 / 500` also gives the
explicit margin `7 / 100`: every sharp constant at budget at least five is
strictly more than `7 / 100` above the four-entry sharp constant.
-/

namespace SafeAgents.Rough.Cap4.SeparateFiveThree.M8

open scoped Real
open SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The exact rational separator between the four-entry cap and the first
sharpened five-entry witness. -/
lemma fourCap_add_gap_eq_separator :
    (351 / 250 : ℝ) + 7 / 100 = 737 / 500 := by
  norm_num

/-- Exact endpoint comparisons for the four/five separation. -/
lemma fourCap_lt_separator_lt_fiveWitness :
    (351 / 250 : ℝ) < 737 / 500 ∧
      (737 / 500 : ℝ) < 31553899 / 21405035 := by
  constructor <;> norm_num

/-- The exact gap between the requested five-entry witness and the four-entry
cap, together with the clean positive lower margin `7 / 100`. -/
lemma fiveWitness_sub_fourCap_certificate :
    (31553899 / 21405035 : ℝ) - 351 / 250 = 75061493 / 1070251750 ∧
      (7 / 100 : ℝ) < 31553899 / 21405035 - 351 / 250 := by
  constructor <;> norm_num

/-- The four-entry sharp constant is strictly below every sharp constant whose
budget is at least five. -/
theorem sharpMenuConstant_four_three_lt_of_five_le {K : ℕ} (hK : 5 ≤ K) :
    sharpMenuConstant 4 3 < sharpMenuConstant K 3 := by
  calc
    sharpMenuConstant 4 3 ≤ (351 / 250 : ℝ) :=
      SafeAgents.Rough.Cap4.ThreeBelow27.M10.sharpMenuConstant_four_three_le_351_250
    _ < (31553899 / 21405035 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8.witnessQ_coeffSum_le_sharpMenuConstant hK

/-- An explicit positive gap certificate, uniformly for every budget at least
five: the five-or-larger sharp constant exceeds the four-entry one by more
than `7 / 100`. -/
theorem sharpMenuConstant_four_three_add_gap_lt_of_five_le {K : ℕ} (hK : 5 ≤ K) :
    sharpMenuConstant 4 3 + 7 / 100 < sharpMenuConstant K 3 := by
  calc
    sharpMenuConstant 4 3 + 7 / 100 ≤ (351 / 250 : ℝ) + 7 / 100 := by
      have h :=
        SafeAgents.Rough.Cap4.ThreeBelow27.M10.sharpMenuConstant_four_three_le_351_250
      linarith
    _ = (737 / 500 : ℝ) := fourCap_add_gap_eq_separator
    _ < (31553899 / 21405035 : ℝ) := fourCap_lt_separator_lt_fiveWitness.2
    _ ≤ sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8.witnessQ_coeffSum_le_sharpMenuConstant hK

/-- **Unconditional four-versus-five separation at exponent three.** -/
theorem sharpMenuConstant_four_three_lt_five_three :
    sharpMenuConstant 4 3 < sharpMenuConstant 5 3 :=
  sharpMenuConstant_four_three_lt_of_five_le (by norm_num)

/-- The budget-five specialization of the explicit positive gap certificate. -/
theorem sharpMenuConstant_four_three_add_gap_lt_five_three :
    sharpMenuConstant 4 3 + 7 / 100 < sharpMenuConstant 5 3 :=
  sharpMenuConstant_four_three_add_gap_lt_of_five_le (by norm_num)

/-- The same certificate written as a strict lower bound on the actual
difference of sharp constants. -/
lemma seven_hundredths_lt_sharpMenuConstant_five_sub_four :
    (7 / 100 : ℝ) < sharpMenuConstant 5 3 - sharpMenuConstant 4 3 := by
  have h := sharpMenuConstant_four_three_add_gap_lt_five_three
  linarith

/-- The generic finite-menu upper factor at budget five and exponent three. -/
lemma cardFactor_five_three_eq : cardFactor 5 3 = (21 / 5 : ℝ) := by
  norm_num [cardFactor]

/-- A generic exact upper endpoint for the five-entry sharp constant. -/
lemma sharpMenuConstant_five_three_le_21_5 :
    sharpMenuConstant 5 3 ≤ (21 / 5 : ℝ) := by
  calc
    sharpMenuConstant 5 3 ≤ cardFactor 5 3 :=
      sharpMenuConstant_le_cardFactor (by norm_num) (by norm_num)
    _ = (21 / 5 : ℝ) := cardFactor_five_three_eq

/-- An exact rational bracket for `sharpMenuConstant 5 3`, using the requested
`27 / 8` symmetric witness and the generic finite-menu upper bound. -/
theorem sharpMenuConstant_five_three_bracket :
    (31553899 / 21405035 : ℝ) ≤ sharpMenuConstant 5 3 ∧
      sharpMenuConstant 5 3 ≤ (21 / 5 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8.witnessQ_coeffSum_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_three_le_21_5⟩

/-- The refined `1352 / 401` witness strictly improves the requested lower
endpoint and gives a sharper five-entry bracket with the same upper endpoint. -/
theorem sharpMenuConstant_five_three_refined_bracket :
    (31553899 / 21405035 : ℝ) < 621373400129631 / 421517125610081 ∧
      (621373400129631 / 421517125610081 : ℝ) ≤ sharpMenuConstant 5 3 ∧
      sharpMenuConstant 5 3 ≤ (21 / 5 : ℝ) := by
  refine ⟨by norm_num, ?_, sharpMenuConstant_five_three_le_21_5⟩
  exact SafeAgents.Rough.Cap4.FiveThreeWitness.M1352_401.witnessQ_coeffSum_le_sharpMenuConstant
    (by norm_num)

/-- The refined witness also gives the four/five separation directly. -/
theorem sharpMenuConstant_four_three_lt_five_three_refined :
    sharpMenuConstant 4 3 < sharpMenuConstant 5 3 := by
  calc
    sharpMenuConstant 4 3 ≤ (351 / 250 : ℝ) :=
      SafeAgents.Rough.Cap4.ThreeBelow27.M10.sharpMenuConstant_four_three_le_351_250
    _ < (621373400129631 / 421517125610081 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant 5 3 :=
      SafeAgents.Rough.Cap4.FiveThreeWitness.M1352_401.witnessQ_coeffSum_le_sharpMenuConstant
        (by norm_num)

/-- Combined exact certificate for the separator, both sharp-constant bounds,
the strict separation, and its explicit positive margin. -/
theorem four_five_three_separation_certificate :
    sharpMenuConstant 4 3 ≤ (351 / 250 : ℝ) ∧
      (351 / 250 : ℝ) < 737 / 500 ∧
      (737 / 500 : ℝ) < 31553899 / 21405035 ∧
      (31553899 / 21405035 : ℝ) ≤ sharpMenuConstant 5 3 ∧
      sharpMenuConstant 4 3 < sharpMenuConstant 5 3 ∧
      sharpMenuConstant 4 3 + 7 / 100 < sharpMenuConstant 5 3 := by
  exact ⟨SafeAgents.Rough.Cap4.ThreeBelow27.M10.sharpMenuConstant_four_three_le_351_250,
    fourCap_lt_separator_lt_fiveWitness.1,
    fourCap_lt_separator_lt_fiveWitness.2,
    SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8.witnessQ_coeffSum_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_four_three_lt_five_three,
    sharpMenuConstant_four_three_add_gap_lt_five_three⟩

end SafeAgents.Rough.Cap4.SeparateFiveThree.M8

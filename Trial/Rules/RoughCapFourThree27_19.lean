import Trial.Rules.RoughCapFourThreeSign
import Trial.Rules.RoughCapFourSymmetricThreeMax

/-!
# The four-entry exponent-three `27 / 19` package

This file packages the coefficient estimate from `RoughCapFourThreeSign` through
the bridge and combines it with the high-precision symmetric lower witness from
`RoughCapFourSymmetricThreeMax`.  All rational arithmetic certificates are exact.
-/

namespace SafeAgents.Rough.Cap4.Three27_19.M8

open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The four-entry exponent-three coefficient cap gives a finite-menu mean bound. -/
lemma menuMeanBound_fin_four_three_27_19 :
    MenuMeanBound (Fin 4) 4 3 (27 / 19) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_abs_menuCoeff_three_le_27_19
    ht hcard hq

/-- The same coefficient cap is universal over all action types. -/
lemma universalMenuBound_four_three_27_19 :
    UniversalMenuBound 4 3 (27 / 19) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_abs_menuCoeff_three_le_27_19
    ht hcard hq

/-- The universal `27 / 19` bound bounds the sharp four-entry constant. -/
lemma sharpMenuConstant_four_three_le_27_19 :
    sharpMenuConstant 4 3 ≤ 27 / 19 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_three_27_19

/-- The high-precision symmetric four-entry witness is a lower bound. -/
lemma fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant_four_three :
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue ≤
      sharpMenuConstant 4 3 :=
  SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant
    (by norm_num)

/-- An exact rational bracket using the high-precision symmetric witness. -/
lemma sharpMenuConstant_four_three_sandwich_27_19 :
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue ≤
        sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ 27 / 19 :=
  ⟨fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_27_19⟩

/-- A decimal-grid lower endpoint, also coming from the symmetric witness. -/
lemma decimal_grid_lower_le_sharpMenuConstant_four_three :
    (1403192801228 / 1000000000000 : ℝ) ≤ sharpMenuConstant 4 3 := by
  have hgrid :=
    SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThree_decimal_grid_bracket.1
  exact hgrid.le.trans fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant_four_three

/-- A clean decimal-grid bracket for the sharp four-entry exponent-three constant. -/
lemma sharpMenuConstant_four_three_decimal_grid_sandwich_27_19 :
    (1403192801228 / 1000000000000 : ℝ) ≤ sharpMenuConstant 4 3 ∧
      sharpMenuConstant 4 3 ≤ 27 / 19 :=
  ⟨decimal_grid_lower_le_sharpMenuConstant_four_three,
    sharpMenuConstant_four_three_le_27_19⟩

/-- The exact width between the cap and the high-precision symmetric witness. -/
lemma cap_sub_symmetricWitness_eq :
    (27 / 19 : ℝ) -
        SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue =
      9072034643079919508286847361233789973387192 /
        507957492592402576678270007553406926137089009 := by
  norm_num [SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue]

/-- The exact width of the clean decimal-grid bracket. -/
lemma decimal_grid_bracket_width_eq :
    (27 / 19 : ℝ) - 1403192801228 / 1000000000000 =
      84834194167 / 4750000000000 := by
  norm_num

/-- The high-precision symmetric-witness bracket has width below `1 / 50`. -/
lemma cap_sub_symmetricWitness_lt_one_fiftieth :
    (27 / 19 : ℝ) -
        SafeAgents.Rough.Cap4.SymmetricThreeMax.fourSymmetricThreeWitnessTighterValue <
      1 / 50 := by
  rw [cap_sub_symmetricWitness_eq]
  norm_num

/-- The decimal-grid bracket has width below `1 / 50`. -/
lemma decimal_grid_bracket_width_lt_one_fiftieth :
    (27 / 19 : ℝ) - 1403192801228 / 1000000000000 < 1 / 50 := by
  rw [decimal_grid_bracket_width_eq]
  norm_num

end SafeAgents.Rough.Cap4.Three27_19.M8

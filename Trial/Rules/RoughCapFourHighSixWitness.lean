import Trial.Rules.RoughCapFourThreeHighSeparation

/-!
# A sharper symmetric four-entry witness at exponent six

The previous four-entry certificate used ratio `5 / 3`.  The nearby rational
ratio `42 / 25` gives a strictly larger exact coefficient sum.  Besides the
exact value, we record the clean rational milestone `17731 / 12500` and use it
to strengthen the budget-three/budget-four separation margin.
-/

namespace SafeAgents.Rough.Cap4.HighSixWitness.M10

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The improved rational ratio for the symmetric vector `(1, r, r, r)`. -/
noncomputable def ratioSixM10 : ℝ := 42 / 25

/-- The exact exponent-six coefficient sum at `ratioSixM10`. -/
noncomputable def valueSixM10 : ℝ :=
  156878289505980887 / 110595398588012137

/-- A short exact rational lower endpoint for `valueSixM10`. -/
noncomputable def milestoneSixM10 : ℝ := 17731 / 12500

lemma ratioSixM10_pos : 0 < ratioSixM10 := by
  norm_num [ratioSixM10]

/-- Direct exact evaluation of all four absolute menu coefficients. -/
lemma coeffSum_four_six_ratioSixM10 :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 6
      (SafeAgents.Rough.Cap4.ThreeHigh.fourOneThree ratioSixM10) a|) = valueSixM10 := by
  norm_num [SafeAgents.Rough.Cap4.ThreeHigh.fourOneThree, menuCoeff, menuDenWeight,
    menuNumWeight, Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast,
    ratioSixM10, valueSixM10]

/-- The exact value strictly improves the previous `5 / 3` witness. -/
lemma previousValue6_lt_valueSixM10 :
    (12169069 / 8580931 : ℝ) < valueSixM10 := by
  norm_num [valueSixM10]

/-- The clean milestone lies strictly between the old and new exact values. -/
lemma previousValue6_lt_milestoneSixM10 :
    (12169069 / 8580931 : ℝ) < milestoneSixM10 := by
  norm_num [milestoneSixM10]

lemma milestoneSixM10_lt_valueSixM10 : milestoneSixM10 < valueSixM10 := by
  norm_num [milestoneSixM10, valueSixM10]

/-- The improved four-entry exponent-six value lower-bounds every budget at
least four. -/
theorem valueSixM10_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    valueSixM10 ≤ sharpMenuConstant K 6 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 6)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 6 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SafeAgents.Rough.Cap4.ThreeHigh.fourOneThree ratioSixM10)
    (fun a _ => SafeAgents.Rough.Cap4.ThreeHigh.fourOneThree_pos ratioSixM10_pos a) h4
  rwa [coeffSum_four_six_ratioSixM10] at hle

/-- The clean rational milestone is also a universal lower bound for budgets
at least four. -/
theorem milestoneSixM10_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    milestoneSixM10 ≤ sharpMenuConstant K 6 :=
  milestoneSixM10_lt_valueSixM10.le.trans (valueSixM10_le_sharpMenuConstant hK)

/-- The old four-entry witness is now strictly below every budget-`K ≥ 4`
sharp constant, rather than merely below or equal to it. -/
theorem previousValue6_lt_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (12169069 / 8580931 : ℝ) < sharpMenuConstant K 6 :=
  previousValue6_lt_valueSixM10.trans_le (valueSixM10_le_sharpMenuConstant hK)

/-- Strengthened strict budget separation at exponent six. -/
theorem sharpMenuConstant_three_six_lt_of_four_le_improved {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 6 < sharpMenuConstant K 6 := by
  calc
    sharpMenuConstant 3 6 ≤ (264909 / 200000 : ℝ) :=
      SafeAgents.Rough.Cap3.Below6623.M1.sharpMenuConstant_three_six_le_264909_200000
    _ < milestoneSixM10 := by norm_num [milestoneSixM10]
    _ ≤ sharpMenuConstant K 6 := milestoneSixM10_le_sharpMenuConstant hK

/-- Specialization of the strengthened separation to budget four. -/
theorem sharpMenuConstant_three_six_lt_four_improved :
    sharpMenuConstant 3 6 < sharpMenuConstant 4 6 :=
  sharpMenuConstant_three_six_lt_of_four_le_improved (by norm_num)

/-- The exact rational separation margin increases by more than
`3274 / 10000000`. -/
lemma separation_margin_improvement :
    (12169069 / 8580931 : ℝ) - 264909 / 200000 + 3274 / 10000000 <
      milestoneSixM10 - 264909 / 200000 := by
  norm_num [milestoneSixM10]

/-- Combined exact certificate for the improved witness and separation. -/
theorem improved_six_certificate :
    (12169069 / 8580931 : ℝ) < milestoneSixM10 ∧
      milestoneSixM10 < valueSixM10 ∧
      (264909 / 200000 : ℝ) < milestoneSixM10 ∧
      milestoneSixM10 ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 3 6 < sharpMenuConstant 4 6 := by
  refine ⟨previousValue6_lt_milestoneSixM10, milestoneSixM10_lt_valueSixM10,
    by norm_num [milestoneSixM10], milestoneSixM10_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_three_six_lt_four_improved⟩

end SafeAgents.Rough.Cap4.HighSixWitness.M10

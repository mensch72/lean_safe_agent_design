import Trial.Rules.RoughCapThreeBelow331
import Trial.Rules.RoughCapThreeBelow6623
import Trial.Rules.RoughCapThreeFourEntryBetter

/-!
# Four-entry witnesses separate budget three at exponents five and six

The three-entry upper caps `827 / 625` (exponent five) and
`264909 / 200000` (exponent six) are strictly below explicit symmetric
four-entry witnesses.  Embedding those witnesses into every budget `K ≥ 4`
gives unconditional budget separations `sharpMenuConstant 3 s < sharpMenuConstant K s`
at exponents `s = 5` and `s = 6`.
-/

namespace SafeAgents.Rough.Cap4.ThreeHigh

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The symmetric four-entry positive vector `(1, r, r, r)`. -/
def fourOneThree (r : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then 1 else r

lemma fourOneThree_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < fourOneThree r i := by
  intro i
  fin_cases i <;> norm_num [fourOneThree, hr]

/-- Exact exponent-five coefficient sum for the four-entry witness `(1, 2, 2, 2)`. -/
lemma coeffSum_four_five_two :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 5
      (fourOneThree 2) a|) = (187 / 133 : ℝ) := by
  norm_num [fourOneThree, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact exponent-six coefficient sum for the four-entry witness
`(1, 5/3, 5/3, 5/3)`. -/
lemma coeffSum_four_six_five_thirds :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 6
      (fourOneThree (5 / 3)) a|) = (12169069 / 8580931 : ℝ) := by
  norm_num [fourOneThree, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The four-entry exponent-five witness is a lower bound for every budget
`K ≥ 4`. -/
theorem fourEntry_five_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (187 / 133 : ℝ) ≤ sharpMenuConstant K 5 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 5)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 5 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fourOneThree 2) (fun a _ => fourOneThree_pos (by norm_num) a) h4
  rwa [coeffSum_four_five_two] at hle

/-- The four-entry exponent-six witness is a lower bound for every budget
`K ≥ 4`. -/
theorem fourEntry_six_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (12169069 / 8580931 : ℝ) ≤ sharpMenuConstant K 6 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 6)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 6 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fourOneThree (5 / 3)) (fun a _ => fourOneThree_pos (by norm_num) a) h4
  rwa [coeffSum_four_six_five_thirds] at hle

/-- Strict budget separation at exponent five: budget three is strictly below
every budget `K ≥ 4`. -/
theorem sharpMenuConstant_three_five_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 5 < sharpMenuConstant K 5 := by
  calc
    sharpMenuConstant 3 5 ≤ (827 / 625 : ℝ) :=
      SafeAgents.Rough.Cap3.Below331.M7SOS.sharpMenuConstant_three_five_le_827_625
    _ < (187 / 133 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant K 5 := fourEntry_five_le_sharpMenuConstant hK

/-- Strict budget separation at exponent six: budget three is strictly below
every budget `K ≥ 4`. -/
theorem sharpMenuConstant_three_six_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 6 < sharpMenuConstant K 6 := by
  calc
    sharpMenuConstant 3 6 ≤ (264909 / 200000 : ℝ) :=
      SafeAgents.Rough.Cap3.Below6623.M1.sharpMenuConstant_three_six_le_264909_200000
    _ < (12169069 / 8580931 : ℝ) := by norm_num
    _ ≤ sharpMenuConstant K 6 := fourEntry_six_le_sharpMenuConstant hK

/-- Specialization of the exponent-five separation to budget four. -/
theorem sharpMenuConstant_three_five_lt_four :
    sharpMenuConstant 3 5 < sharpMenuConstant 4 5 :=
  sharpMenuConstant_three_five_lt_of_four_le (by norm_num)

/-- Specialization of the exponent-six separation to budget four. -/
theorem sharpMenuConstant_three_six_lt_four :
    sharpMenuConstant 3 6 < sharpMenuConstant 4 6 :=
  sharpMenuConstant_three_six_lt_of_four_le (by norm_num)

/-- Combined exact rational certificate for the two budget separations. -/
theorem budget_separation_five_six_certificate :
    sharpMenuConstant 3 5 ≤ (827 / 625 : ℝ) ∧
      (827 / 625 : ℝ) < (187 / 133 : ℝ) ∧
      (187 / 133 : ℝ) ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 3 5 < sharpMenuConstant 4 5 ∧
      sharpMenuConstant 3 6 ≤ (264909 / 200000 : ℝ) ∧
      (264909 / 200000 : ℝ) < (12169069 / 8580931 : ℝ) ∧
      (12169069 / 8580931 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 3 6 < sharpMenuConstant 4 6 := by
  refine ⟨SafeAgents.Rough.Cap3.Below331.M7SOS.sharpMenuConstant_three_five_le_827_625,
    by norm_num, fourEntry_five_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_three_five_lt_four,
    SafeAgents.Rough.Cap3.Below6623.M1.sharpMenuConstant_three_six_le_264909_200000,
    by norm_num, fourEntry_six_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_three_six_lt_four⟩

end SafeAgents.Rough.Cap4.ThreeHigh

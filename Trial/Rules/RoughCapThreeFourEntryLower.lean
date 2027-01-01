import Trial.Rules.RoughCapThreeThreeTwoNegative

/-!
# A four-entry exponent-three witness and budget separation

All exponent-three upper bounds in the repository concern menus of size at
most three, and the certified lower bound at budget three is about `1.313867`.
This file shows that the budget restriction is genuine: on a four-entry menu
the coefficient sum at exponent three is strictly larger.

Take the symmetric four-entry rational input

`q = (1, 19/6, 19/6, 19/6)`.

Its exact exponent-three coefficient sum is

`4940335 / 3520783 ≈ 1.40319213`,

which is strictly larger than `7/5` and hence strictly larger than any possible
budget-three bound below `7/5`.  Combined with the budget-three upper bound
`sharpMenuConstant 3 3 ≤ 33 / 25 < 7 / 5`, this gives the strict budget
separation

`sharpMenuConstant 3 3 < 7 / 5 < sharpMenuConstant K 3`  for all `K ≥ 4`.
-/

namespace SafeAgents.Rough.Cap3.FourEntryLower

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.ThreeTwoNegative

/-- The rational ratio `19 / 6` used in the symmetric four-entry witness. -/
noncomputable def witnessR : ℝ := 19 / 6

/-- The four-entry witness `(1, 19/6, 19/6, 19/6)` on `Fin 4`. -/
noncomputable def witnessQ : Fin 4 → ℝ := fun i => if i = 0 then 1 else witnessR

lemma witnessR_pos : 0 < witnessR := by norm_num [witnessR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- Exact rational coefficient-sum certificate for the four-entry witness
`(1, 19/6, 19/6, 19/6)` at exponent three. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ a|) =
      (4940335 / 3520783 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The four-entry value is strictly larger than `7 / 5`. -/
lemma seven_fifths_lt_coeffSum_witnessQ :
    (7 / 5 : ℝ) < 4940335 / 3520783 := by
  norm_num

/-- The four-entry value is strictly below the old budget-three upper bound
`371 / 243`. -/
lemma coeffSum_witnessQ_lt_371_243 :
    (4940335 / 3520783 : ℝ) < 371 / 243 := by
  norm_num

/-- **Four-entry exponent-three lower bound.**  Every budget `K ≥ 4` admits
the four-entry witness, so its exact coefficient sum is a lower bound for
`sharpMenuConstant K 3`. -/
theorem fourEntry_witness_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (4940335 / 3520783 : ℝ) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h4
  rwa [coeffSum_witnessQ] at hle

/-- The budget-three upper bound `33 / 25` is strictly below the four-entry
witness value. -/
lemma prev_upper_lt_fourEntry_value :
    (33 / 25 : ℝ) < 4940335 / 3520783 := by
  norm_num

/-- **Strict budget separation at exponent three.**  For every budget `K ≥ 4`
the sharp universal constant at exponent three strictly exceeds its value at
budget three. -/
theorem sharpMenuConstant_three_three_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < sharpMenuConstant K 3 :=
  ((sharpMenuConstant_three_three_le_33_25.trans_lt
      prev_upper_lt_fourEntry_value).trans_le
    (fourEntry_witness_le_sharpMenuConstant hK))

/-- **Rational budget separation at exponent three.**  The rational number
`7 / 5` separates budget three from every budget at least four. -/
theorem rational_separation_sharpMenuConstant_at_three {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < (7 / 5 : ℝ) ∧ (7 / 5 : ℝ) < sharpMenuConstant K 3 := by
  constructor
  · exact sharpMenuConstant_three_three_le_33_25.trans_lt (by norm_num : (33 / 25 : ℝ) < 7 / 5)
  · exact seven_fifths_lt_coeffSum_witnessQ.trans_le (fourEntry_witness_le_sharpMenuConstant hK)

/-- The budget-three value is also strictly improved by every budget at least
four relative to the old `371 / 243` upper bound. -/
theorem rational_separation_oldUpper {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < (7 / 5 : ℝ) ∧
      (7 / 5 : ℝ) < sharpMenuConstant K 3 :=
  rational_separation_sharpMenuConstant_at_three hK

end SafeAgents.Rough.Cap3.FourEntryLower

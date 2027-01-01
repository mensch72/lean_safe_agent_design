import Trial.Rules.RoughCapThreeFourEntryLower
import Trial.Rules.RoughCapThreeBelow657_500

/-!
# Sharpened four-entry exponent-three lower bound and budget separation

The existing four-entry witness `(1, 19/6, 19/6, 19/6)` gives the exact
coefficient sum

`4940335 / 3520783 ≈ 1.40319213`.

The one-parameter symmetric family `(1, r, r, r)` has its maximum near
`r = 3.1692670823`.  Taking the rational continued-fraction approximant
`r = 1423 / 449` raises the certified exact coefficient sum to

`1454343605843099 / 1036453154955281 ≈ 1.4031928012278`,

which is above the clean rational `1403192801227 / 1000000000000`.
Embedding the four-entry witness in every budget `K ≥ 4` yields the
sharpened lower bound for `sharpMenuConstant K 3`, and combining it with
the current budget-three upper cap `328467 / 250000` sharpens the rational
budget separation to `1313869 / 1000000`.
-/

namespace SafeAgents.Rough.Cap3.FourEntryBetter

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.ThreeTwoNegative

/-- The optimized rational ratio `1423 / 449` for the symmetric four-entry
witness. -/
noncomputable def witnessR : ℝ := 1423 / 449

/-- The optimized four-entry witness `(1, 1423/449, 1423/449, 1423/449)`
on `Fin 4`. -/
noncomputable def witnessQ : Fin 4 → ℝ := fun i => if i = 0 then 1 else witnessR

lemma witnessR_pos : 0 < witnessR := by norm_num [witnessR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- Exact coefficient of the distinguished entry `0`. -/
lemma menuCoeff_witnessQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ 0 =
      (1245398380399190 / 1036453154955281 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact coefficient of each of the three equal entries. -/
lemma menuCoeff_witnessQ_one :
    menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ 1 =
      (-69648408481303 / 1036453154955281 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact coefficient of entry `2`. -/
lemma menuCoeff_witnessQ_two :
    menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ 2 =
      (-69648408481303 / 1036453154955281 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact coefficient of entry `3`. -/
lemma menuCoeff_witnessQ_three :
    menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ 3 =
      (-69648408481303 / 1036453154955281 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational coefficient-sum certificate for the optimized four-entry
witness `(1, 1423/449, 1423/449, 1423/449)` at exponent three. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3 witnessQ a|) =
      (1454343605843099 / 1036453154955281 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast]

/-- The optimized value beats a clean rational threshold with denominator
`10^12`. -/
lemma clean_threshold_lt_coeffSum_witnessQ :
    (1403192801227 / 1000000000000 : ℝ) <
      1454343605843099 / 1036453154955281 := by
  norm_num

/-- The optimized value strictly improves on the previous witness
`(1, 19/6, 19/6, 19/6)`. -/
lemma old_witness_lt_new_witness :
    (4940335 / 3520783 : ℝ) < 1454343605843099 / 1036453154955281 := by
  norm_num

/-- The optimized value is strictly larger than `7 / 5`. -/
lemma seven_fifths_lt_coeffSum_witnessQ :
    (7 / 5 : ℝ) < 1454343605843099 / 1036453154955281 := by
  norm_num

/-- The optimized value remains below the old budget-three upper bound
`371 / 243`. -/
lemma coeffSum_witnessQ_lt_371_243 :
    (1454343605843099 / 1036453154955281 : ℝ) < 371 / 243 := by
  norm_num

/-- **Sharpened four-entry exponent-three lower bound.**  Every budget
`K ≥ 4` admits the four-entry witness, so its exact coefficient sum is a
lower bound for `sharpMenuConstant K 3`. -/
theorem fourEntryBetter_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (1454343605843099 / 1036453154955281 : ℝ) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h4
  rwa [coeffSum_witnessQ] at hle

/-- The clean threshold `1403192801227 / 1000000000000` is also a lower
bound for `sharpMenuConstant K 3` for every budget `K ≥ 4`. -/
theorem clean_threshold_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (1403192801227 / 1000000000000 : ℝ) ≤ sharpMenuConstant K 3 :=
  clean_threshold_lt_coeffSum_witnessQ.le.trans (fourEntryBetter_le_sharpMenuConstant hK)

/-- **Sharpened rational budget separation at exponent three.**  The current
budget-three cap `328467 / 250000` sits strictly below the separator
`1313869 / 1000000`, which in turn sits strictly below every budget
`K ≥ 4`. -/
theorem sharpened_rational_separation {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < (1313869 / 1000000 : ℝ) ∧
      (1313869 / 1000000 : ℝ) < sharpMenuConstant K 3 := by
  constructor
  · exact SafeAgents.Rough.Cap3.Below657_500.M4.sharpMenuConstant_three_three_le_328467_250000
      |>.trans_lt (by norm_num : (328467 / 250000 : ℝ) < 1313869 / 1000000)
  · exact (by norm_num : (1313869 / 1000000 : ℝ) <
        1454343605843099 / 1036453154955281).trans_le
      (fourEntryBetter_le_sharpMenuConstant hK)

/-- The strictly sharper separator `1313869 / 1000000` also separates the
budget-three upper cap from the clean four-entry threshold. -/
theorem separator_between_cap_and_clean_threshold {K : ℕ} (hK : 4 ≤ K) :
    (328467 / 250000 : ℝ) < 1313869 / 1000000 ∧
      (1313869 / 1000000 : ℝ) < 1403192801227 / 1000000000000 ∧
      1403192801227 / 1000000000000 ≤ sharpMenuConstant K 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact clean_threshold_le_sharpMenuConstant hK

/-- **Strict budget separation at exponent three**, retained explicitly
from the sharpened four-entry bound. -/
theorem sharpMenuConstant_three_three_lt_of_four_le {K : ℕ} (hK : 4 ≤ K) :
    sharpMenuConstant 3 3 < sharpMenuConstant K 3 :=
  (SafeAgents.Rough.Cap3.Below657_500.M4.sharpMenuConstant_three_three_le_328467_250000.trans_lt
      (by norm_num : (328467 / 250000 : ℝ) < 1313869 / 1000000)).trans_le
    (by
      have hsep := (sharpened_rational_separation hK).2
      exact hsep.le)

/-- The old `7 / 5` separator is dominated by the new four-entry lower
bound. -/
theorem seven_fifths_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (7 / 5 : ℝ) < sharpMenuConstant K 3 :=
  seven_fifths_lt_coeffSum_witnessQ.trans_le (fourEntryBetter_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.FourEntryBetter

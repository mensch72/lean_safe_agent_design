import Trial.Rules.RoughCapThreeThreeDistinctLower

/-!
# Mediant witnesses for the exponent-three lower bound

The mediant of the two nonunit coordinates in the previous three-distinct
witness is `178943 / 60991`.  Replacing the first coordinate by this mediant
gives a strictly larger exact coefficient sum.  For the strongest bound, the
continued-fraction convergent `257003 / 87597` gives a diagonal menu with a
short rational certificate extremely close to the numerical two-level maximum.
-/

namespace SafeAgents.Rough.Cap3.MediantLowerM7

open scoped Real
open Finset
open SafeAgents.Rough

/-- The mediant of `139913 / 47688` and `39030 / 13303`. -/
noncomputable def mediantR : ℝ := 178943 / 60991

/-- The three-distinct rational witness `(1, 178943/60991, 39030/13303)`. -/
noncomputable def witnessQ : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then 1
    else if i = 1 then mediantR
    else (39030 / 13303 : ℝ)

lemma mediantR_pos : 0 < mediantR := by
  norm_num [mediantR]

/-- A continued-fraction convergent to the numerical two-level maximizer. -/
noncomputable def convergentR : ℝ := 257003 / 87597

lemma convergentR_pos : 0 < convergentR := by
  norm_num [convergentR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, mediantR]

lemma witnessQ_pairwise_distinct :
    witnessQ 0 ≠ witnessQ 1 ∧ witnessQ 0 ≠ witnessQ 2 ∧
      witnessQ 1 ≠ witnessQ 2 := by
  norm_num [witnessQ, mediantR]

lemma witness_coeff_zero :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 0 =
      (25568526209274269330995983392298544952203605097200 /
        22100253080447746558190453956801466489983830763649 : ℝ) := by
  norm_num [witnessQ, mediantR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_one :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 1 =
      (-1734136564630793583801175231826395007764366525200 /
        22100253080447746558190453956801466489983830763649 : ℝ) := by
  norm_num [witnessQ, mediantR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_two :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 2 =
      (-1734136564195729189004354203670683454455407808351 /
        22100253080447746558190453956801466489983830763649 : ℝ) := by
  norm_num [witnessQ, mediantR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational coefficient-sum certificate for the new three-distinct witness. -/
lemma witness_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ a|) =
      (29036799338100792103801512827795623414423379430751 /
        22100253080447746558190453956801466489983830763649 : ℝ) := by
  rw [Fin.sum_univ_three]
  rw [witness_coeff_zero, witness_coeff_one, witness_coeff_two]
  norm_num

/-- The diagonal convergent menu, using the existing two-level notation. -/
noncomputable def diagonalQ : Fin 3 → ℝ :=
  SafeAgents.Rough.Cap3.TwoLevelOptM5.twoLevel convergentR

lemma diagonalQ_pos : ∀ i, 0 < diagonalQ i := by
  exact SafeAgents.Rough.Cap3.TwoLevelOptM5.twoLevel_pos convergentR_pos

/-- A short exact certificate obtained from the proved two-level formula. -/
lemma diagonal_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 diagonalQ a|) =
      (1959175679946723191351849075 / 1491151894935844711644941471 : ℝ) := by
  rw [diagonalQ]
  rw [SafeAgents.Rough.Cap3.TwoLevelOptM5.coeffSum_three_twoLevel convergentR
    (by norm_num [convergentR] : (2 : ℝ) ≤ convergentR)]
  norm_num [convergentR]

lemma old_witness_lt_threeDistinct_witness :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) <
      29036799338100792103801512827795623414423379430751 /
        22100253080447746558190453956801466489983830763649 := by
  norm_num

lemma threeDistinct_witness_lt_diagonal :
    (29036799338100792103801512827795623414423379430751 /
        22100253080447746558190453956801466489983830763649 : ℝ) <
      1959175679946723191351849075 / 1491151894935844711644941471 := by
  norm_num

/-- The new three-distinct witness improves the universal exponent-three lower bound. -/
theorem threeDistinct_witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (29036799338100792103801512827795623414423379430751 /
        22100253080447746558190453956801466489983830763649 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  SafeAgents.Rough.Cap3.TwoLevelOptM5.coeffSum_witness_le_sharpMenuConstant hK
    (by norm_num : (1 : ℝ) ≤ 3) witnessQ_pos witness_coeffSum

/-- The diagonal convergent witness gives the stronger universal lower bound. -/
theorem diagonal_witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1959175679946723191351849075 / 1491151894935844711644941471 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  SafeAgents.Rough.Cap3.TwoLevelOptM5.coeffSum_witness_le_sharpMenuConstant hK
    (by norm_num : (1 : ℝ) ≤ 3) diagonalQ_pos diagonal_coeffSum

/-- The previous three-distinct rational value is strictly below the sharp constant. -/
theorem old_witness_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  old_witness_lt_threeDistinct_witness.trans_le
    (threeDistinct_witness_le_sharpMenuConstant hK)

/-- Even the new three-distinct value is strictly improved by the diagonal witness. -/
theorem threeDistinct_witness_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (29036799338100792103801512827795623414423379430751 /
        22100253080447746558190453956801466489983830763649 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  threeDistinct_witness_lt_diagonal.trans_le (diagonal_witness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.MediantLowerM7

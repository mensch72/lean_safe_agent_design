import Trial.Rules.RoughCapThreeThreeDistinctLower

/-!
# Improved exponent-three rational lower bound from a closer two-level witness

The best certified exponent-three lower bound in
`RoughCapThreeThreeDistinctLower` is the rational value

`8485267087235426265944671104359308759438749231901 /
  6458237628037489584182773378073747953503104242499`

obtained at the three-distinct input `(1, 139913/47688, 39030/13303)`.
Since the three-action coefficient sum at exponent three is maximized at a
two-level input `(1, r, r)` with `r ≈ 2.93392467781462095`, a closer rational
approximation to that critical point strictly improves the certified value.

This file takes the convergent `r = 257003 / 87597` of the critical point and
certifies the exact coefficient sum

`1959175679946723191351849075 / 1491151894935844711644941471`,

which strictly beats both earlier three-distinct and two-level rational
witnesses.  The general witness transfer turns this into a strict improvement
of the certified lower bound for `sharpMenuConstant K 3` at every `K ≥ 3`.
-/

namespace SafeAgents.Rough.Cap3.LowerThreeBetter

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.TwoLevelOptM5

/-- The improved rational two-level witness ratio `r = 257003 / 87597`,
a continued-fraction convergent to the two-level critical point. -/
noncomputable def witnessR : ℝ := 257003 / 87597

lemma witnessR_ge_two : 2 ≤ witnessR := by norm_num [witnessR]

lemma witnessR_pos : 0 < witnessR := by linarith [witnessR_ge_two]

/-- Exact rational coefficient-sum certificate for the improved witness
`(1, 257003/87597, 257003/87597)`. -/
lemma coeffSum_witnessR :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevel witnessR) a|) =
      (1959175679946723191351849075 /
        1491151894935844711644941471 : ℝ) := by
  rw [coeffSum_three_twoLevel witnessR witnessR_ge_two]
  norm_num [witnessR]

/-- The new rational value strictly beats the previous three-distinct witness
value `8485267.../6458237...`. -/
lemma prev_threeDistinct_lt_new_witness :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) <
      1959175679946723191351849075 / 1491151894935844711644941471 := by
  norm_num

/-- The new rational value strictly beats the sharper two-level rational value
obtained at `r = 39030 / 13303`. -/
lemma prev_twoLevel_lt_new_witness :
    (39565365463539713260007 / 30113669891201808730393 : ℝ) <
      1959175679946723191351849075 / 1491151894935844711644941471 := by
  norm_num

/-- The improved witness remains strictly below the current universal
exponent-three upper bound `371 / 243`. -/
lemma new_witness_lt_upper :
    (1959175679946723191351849075 /
        1491151894935844711644941471 : ℝ) < 371 / 243 := by
  norm_num

/-- **Improved exponent-three lower bound.**  The two-level witness
`(1, 257003/87597, 257003/87597)` certifies the rational value
`1959175679946723191351849075 / 1491151894935844711644941471` as a lower
bound for `sharpMenuConstant K 3` at every budget `K ≥ 3`. -/
theorem witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (1959175679946723191351849075 /
        1491151894935844711644941471 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  coeffSum_witness_le_sharpMenuConstant hK (by norm_num : (1 : ℝ) ≤ 3)
    (fun i => twoLevel_pos witnessR_pos i) coeffSum_witnessR

/-- The previous three-distinct lower bound is strictly improved at every
budget `K ≥ 3`. -/
theorem prev_threeDistinct_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  prev_threeDistinct_lt_new_witness.trans_le (witness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.LowerThreeBetter

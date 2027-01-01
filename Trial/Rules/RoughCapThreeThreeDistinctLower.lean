import Trial.Rules.RoughCapThreeTwoLevelBest

/-!
# Three-distinct exponent-three witnesses improving the certified lower bounds

The exponent-three witness in `RoughCapThreeTwoLevelBest` uses the two-level
input `(1, 311/106, 311/106)` and gives `5083713169247 / 3869274513759`.
Here we certify the genuinely three-distinct rational input

`(1, 139913/47688, 39030/13303)`,

whose exact coefficient sum is

`8485267087235426265944671104359308759438749231901 /
  6458237628037489584182773378073747953503104242499`.

This strictly improves both the old `5083713169247 / 3869274513759` witness
and the sharper two-level rational value
`39565365463539713260007 / 30113669891201808730393` (attained at
`(1, 39030/13303, 39030/13303)`).  The generic witness transfer from
`RoughCapThreeTwoLevelBest` then gives the corresponding lower bound on
`sharpMenuConstant K 3` for every `K ≥ 3`, together with strict comparisons.
-/

namespace SafeAgents.Rough.Cap3.BetterLowerThree

open scoped Real
open Finset
open SafeAgents.Rough

/-- The three-distinct rational witness `(1, 139913/47688, 39030/13303)`. -/
noncomputable def witnessQ : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then 1
    else if i = 1 then (139913 / 47688 : ℝ)
    else (39030 / 13303 : ℝ)

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ]

/-- The three entries of the witness are pairwise distinct. -/
lemma witnessQ_pairwise_distinct :
    witnessQ 0 ≠ witnessQ 1 ∧ witnessQ 0 ≠ witnessQ 2 ∧
      witnessQ 1 ≠ witnessQ 2 := by
  norm_num [witnessQ]

/-! ## Exact coefficient certificates -/

lemma witness_coeff_zero :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 0 =
      (7471752357636457925063722241216528356470926737200 /
        6458237628037489584182773378073747953503104242499 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_one :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 1 =
      (-506757364880785372275747646133746507876996492800 /
        6458237628037489584182773378073747953503104242499 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_two :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ 2 =
      (-506757364718182968605201217009033895090826001901 /
        6458237628037489584182773378073747953503104242499 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational coefficient-sum certificate for the three-distinct witness. -/
lemma witness_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 witnessQ a|) =
      (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) := by
  rw [Fin.sum_univ_three]
  rw [witness_coeff_zero, witness_coeff_one, witness_coeff_two]
  norm_num

/-! ## Strict comparisons with previously certified rational lower bounds -/

/-- The new three-distinct witness strictly beats the earlier two-level witness
`(1, 311/106, 311/106)`. -/
lemma old_witness_lt_threeDistinct_witness :
    (5083713169247 / 3869274513759 : ℝ) <
      8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 := by
  norm_num

/-- It also strictly beats the sharper two-level rational value obtained at
`(1, 39030/13303, 39030/13303)`. -/
lemma stronger_twoLevel_witness_lt_threeDistinct_witness :
    (39565365463539713260007 / 30113669891201808730393 : ℝ) <
      8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 := by
  norm_num

/-- The new witness is below the current uniform exponent-three upper bound
`371 / 243`. -/
lemma threeDistinct_witness_lt_upper :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) < 371 / 243 := by
  norm_num

/-! ## Transfer to the sharp universal constant -/

/-- **Improved exponent-three lower bound.**  For every budget `K ≥ 3`, the
three-distinct witness certifies

`8485267087235426265944671104359308759438749231901 /
  6458237628037489584182773378073747953503104242499 ≤ sharpMenuConstant K 3`. -/
theorem threeDistinct_witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (8485267087235426265944671104359308759438749231901 /
        6458237628037489584182773378073747953503104242499 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  SafeAgents.Rough.Cap3.TwoLevelOptM5.coeffSum_witness_le_sharpMenuConstant hK
    (by norm_num : (1 : ℝ) ≤ 3) witnessQ_pos witness_coeffSum

/-- The earlier two-level lower bound `5083713169247 / 3869274513759` is
strictly improved at every `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (5083713169247 / 3869274513759 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  old_witness_lt_threeDistinct_witness.trans_le
    (threeDistinct_witness_le_sharpMenuConstant hK)

/-- The sharper two-level rational bound at `r = 39030/13303` is also strictly
improved at every `K ≥ 3`. -/
theorem stronger_twoLevel_witness_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (39565365463539713260007 / 30113669891201808730393 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  stronger_twoLevel_witness_lt_threeDistinct_witness.trans_le
    (threeDistinct_witness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.BetterLowerThree

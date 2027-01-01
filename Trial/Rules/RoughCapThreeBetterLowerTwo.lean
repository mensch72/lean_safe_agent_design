import Trial.Rules.RoughCapThreeTwoLevelBest

/-!
# A three-distinct exponent-two witness improving the certified lower bounds

The exponent-two witness in `RoughCapThreeTwoLevelBest` uses the two-level
input `(1, 1026/163, 1026/163)` and gives `241085119 / 186882566`.
The sharper two-level rational input `(1, 70792/11247, 70792/11247)` gives
`158385347473669 / 122775973362163`.
Here we certify the genuinely three-distinct rational input

`(1, 70792/11247, 109225/17353)`,

whose exact coefficient sum is

`825545763871411145353738875849 / 639940413245443375092182211751`.

This strictly beats both rational values above.  The generic witness transfer
from `RoughCapThreeTwoLevelBest` gives the corresponding lower bound on
`sharpMenuConstant K 2` for every `K ≥ 3`, together with strict comparisons.
-/

namespace SafeAgents.Rough.Cap3.BetterLowerTwo

open scoped Real
open Finset
open SafeAgents.Rough

/-- The three-distinct rational witness `(1, 70792/11247, 109225/17353)`. -/
noncomputable def witnessQ : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then 1
    else if i = 1 then (70792 / 11247 : ℝ)
    else (109225 / 17353 : ℝ)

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
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 witnessQ 0 =
      (732743088558427260222960543800 /
        639940413245443375092182211751 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_one :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 witnessQ 1 =
      (-46401337650122779706790234825 /
        639940413245443375092182211751 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

lemma witness_coeff_two :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 witnessQ 2 =
      (-46401337662861105423988097224 /
        639940413245443375092182211751 : ℝ) := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational coefficient-sum certificate for the three-distinct witness. -/
lemma witness_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2 witnessQ a|) =
      (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) := by
  rw [Fin.sum_univ_three]
  rw [witness_coeff_zero, witness_coeff_one, witness_coeff_two]
  norm_num

/-! ## The two-level values compared against -/

/-- The sharper two-level input `(1, 70792/11247, 70792/11247)`. -/
noncomputable def twoLevel70792Q : Fin 3 → ℝ :=
  fun i => if i = 0 then 1 else (70792 / 11247 : ℝ)

lemma twoLevel70792Q_pos : ∀ i, 0 < twoLevel70792Q i := by
  intro i
  fin_cases i <;> norm_num [twoLevel70792Q]

/-- Exact coefficient sum at `(1, 70792/11247, 70792/11247)`. -/
lemma twoLevel70792Q_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2 twoLevel70792Q a|) =
      (158385347473669 / 122775973362163 : ℝ) := by
  rw [Fin.sum_univ_three]
  norm_num [twoLevel70792Q, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast]

/-! ## Strict comparisons with previously certified rational lower bounds -/

/-- The new three-distinct witness strictly beats the original two-level witness
`(1, 1026/163, 1026/163)`. -/
lemma old_witness_lt_threeDistinct_witness :
    (241085119 / 186882566 : ℝ) <
      825545763871411145353738875849 /
        639940413245443375092182211751 := by
  norm_num

/-- It also strictly beats the sharper two-level rational value obtained at
`(1, 70792/11247, 70792/11247)`. -/
lemma stronger_twoLevel_witness_lt_threeDistinct_witness :
    (158385347473669 / 122775973362163 : ℝ) <
      825545763871411145353738875849 /
        639940413245443375092182211751 := by
  norm_num

/-- The new witness is below the current uniform exponent-two upper bound
`15 / 11`. -/
lemma threeDistinct_witness_lt_upper :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) < 15 / 11 := by
  norm_num

/-! ## Transfer to the sharp universal constant -/

/-- **Improved exponent-two lower bound.**  For every budget `K ≥ 3`, the
three-distinct witness certifies

`825545763871411145353738875849 /
  639940413245443375092182211751 ≤ sharpMenuConstant K 2`. -/
theorem threeDistinct_witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
  SafeAgents.Rough.Cap3.TwoLevelOptM5.coeffSum_witness_le_sharpMenuConstant hK
    (by norm_num : (1 : ℝ) ≤ 2) witnessQ_pos witness_coeffSum

/-- The original two-level lower bound `241085119 / 186882566` is strictly
improved at every `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_two {K : ℕ} (hK : 3 ≤ K) :
    (241085119 / 186882566 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
  old_witness_lt_threeDistinct_witness.trans_le
    (threeDistinct_witness_le_sharpMenuConstant hK)

/-- The sharper two-level rational bound at `r = 70792/11247` is also strictly
improved at every `K ≥ 3`. -/
theorem stronger_twoLevel_witness_lt_sharpMenuConstant_two {K : ℕ} (hK : 3 ≤ K) :
    (158385347473669 / 122775973362163 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
  stronger_twoLevel_witness_lt_threeDistinct_witness.trans_le
    (threeDistinct_witness_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.BetterLowerTwo

import Trial.Rules.RoughCapThreeExponentBounds

/-!
# Sharper rational two-level witnesses at exponents four, five and six

The witnesses in `RoughCapThreeExponentBounds` are not stationary points of
the two-level coefficient sum.  This file records closer rational points,
evaluates their coefficient sums exactly, and transfers the resulting strict
improvements to `sharpMenuConstant` through the existing general bridge.
-/

namespace SafeAgents.Rough.Cap3.HigherExponentWitnessM7

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget

/-- The positive three-action vector `(1, r, r)`. -/
def witnessQ (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then 1 else r

lemma witnessQ_pos {r : ℝ} (hr : 0 < r) (i : Fin 3) : 0 < witnessQ r i := by
  fin_cases i <;> simp [witnessQ, hr]

/-- At exponent four, `r = 88 / 41` gives an exact coefficient-sum witness. -/
lemma coeffSum_four_88_41 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (witnessQ (88 / 41)) a|) = 17748327501991 / 13441062878553 := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- At exponent five, `r = 47 / 26` gives an exact coefficient-sum witness. -/
lemma coeffSum_five_47_26 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ (47 / 26)) a|) = 646771187982277 / 488804488366149 := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- At exponent six, `r = 86 / 53` gives an exact coefficient-sum witness. -/
lemma coeffSum_six_86_53 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (witnessQ (86 / 53)) a|) = 274531713646811042593 / 207265033075978544319 := by
  norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The exponent-four witness strictly improves the previous rational lower bound. -/
lemma old_witness_lt_four_88_41 :
    (297219203 / 225089047 : ℝ) < 17748327501991 / 13441062878553 := by
  norm_num

/-- The exponent-five witness strictly improves the previous rational lower bound. -/
lemma old_witness_lt_five_47_26 :
    (674852989 / 510050489 : ℝ) < 646771187982277 / 488804488366149 := by
  norm_num

/-- The exponent-six witness strictly improves the previous rational lower bound. -/
lemma old_witness_lt_six_86_53 :
    (1032039616103 / 779171450471 : ℝ) <
      274531713646811042593 / 207265033075978544319 := by
  norm_num

/-- Sharper exponent-four lower bound for every budget at least three. -/
theorem lowerBound_four_88_41 {K : ℕ} (hK : 3 ≤ K) :
    (17748327501991 / 13441062878553 : ℝ) ≤ sharpMenuConstant K 4 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num) (witnessQ_pos (by norm_num)) coeffSum_four_88_41

/-- Sharper exponent-five lower bound for every budget at least three. -/
theorem lowerBound_five_47_26 {K : ℕ} (hK : 3 ≤ K) :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant K 5 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num) (witnessQ_pos (by norm_num)) coeffSum_five_47_26

/-- Sharper exponent-six lower bound for every budget at least three. -/
theorem lowerBound_six_86_53 {K : ℕ} (hK : 3 ≤ K) :
    (274531713646811042593 / 207265033075978544319 : ℝ) ≤
      sharpMenuConstant K 6 :=
  SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant hK
    (by norm_num) (witnessQ_pos (by norm_num)) coeffSum_six_86_53

/-- The old exponent-four value is strictly below every sharp constant with `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_four {K : ℕ} (hK : 3 ≤ K) :
    (297219203 / 225089047 : ℝ) < sharpMenuConstant K 4 :=
  old_witness_lt_four_88_41.trans_le (lowerBound_four_88_41 hK)

/-- The old exponent-five value is strictly below every sharp constant with `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_five {K : ℕ} (hK : 3 ≤ K) :
    (674852989 / 510050489 : ℝ) < sharpMenuConstant K 5 :=
  old_witness_lt_five_47_26.trans_le (lowerBound_five_47_26 hK)

/-- The old exponent-six value is strictly below every sharp constant with `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_six {K : ℕ} (hK : 3 ≤ K) :
    (1032039616103 / 779171450471 : ℝ) < sharpMenuConstant K 6 :=
  old_witness_lt_six_86_53.trans_le (lowerBound_six_86_53 hK)

end SafeAgents.Rough.Cap3.HigherExponentWitnessM7

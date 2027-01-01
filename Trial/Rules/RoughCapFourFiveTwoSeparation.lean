import Trial.Rules.RoughCapFourTwoCapTighter
import Trial.Rules.RoughCapFourFiveCap

/-!
# An optimized five-entry exponent-two witness and four/five separation

The symmetric menu `(1, 399/50, 399/50, 399/50, 399/50)` has exact
absolute coefficient sum `145071799/101351399`.  This strictly improves the
previous `(1,8,8,8,8)` witness `73/51`.  The new lower bound also lies strictly
above the best proved four-entry cap `54776759/40000000`, giving an
unconditional strict four/five separation with an explicit rational gap.
-/

namespace SafeAgents.Rough.Cap4.FiveTwoSeparationM7

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The ratio used in the optimized symmetric five-entry witness. -/
noncomputable def witnessR : ℝ := 399 / 50

/-- The symmetric five-entry menu `(1,r,r,r,r)` at `r = 399/50`. -/
noncomputable def witnessQ : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else witnessR

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- The distinguished exponent-two coefficient. -/
lemma menuCoeff_witnessQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 0 =
      (123211599 / 101351399 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Each of the other four exponent-two coefficients. -/
lemma menuCoeff_witnessQ_one :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 1 =
      (-5465050 / 101351399 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_two :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 2 =
      (-5465050 / 101351399 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_three :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 3 =
      (-5465050 / 101351399 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_four :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 4 =
      (-5465050 / 101351399 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ a|) =
      (145071799 / 101351399 : ℝ) := by
  rw [Fin.sum_univ_five, menuCoeff_witnessQ_zero, menuCoeff_witnessQ_one,
    menuCoeff_witnessQ_two, menuCoeff_witnessQ_three, menuCoeff_witnessQ_four]
  norm_num

/-- The sign pattern is one positive and four negative coefficients, so the
absolute sum is also `2 * c₀ - 1`. -/
lemma coeffSum_witnessQ_eq_two_mul_zero_sub_one :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ a|) =
      2 * menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessQ 0 - 1 := by
  rw [coeffSum_witnessQ, menuCoeff_witnessQ_zero]
  norm_num

/-- Embed the optimized witness into every budget `K ≥ 5`. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (145071799 / 101351399 : ℝ) ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h5
  rwa [coeffSum_witnessQ] at hle

/-- The new witness strictly improves the previous rational witness `73/51`. -/
lemma witness_improvement_certificate :
    (73 / 51 : ℝ) < 145071799 / 101351399 ∧
      (145071799 / 101351399 : ℝ) - 73 / 51 = 566 / 304054197 := by
  norm_num

/-- The optimized five-entry lower bound strictly exceeds the sharpest existing
four-entry upper cap. -/
lemma fourCap_lt_witnessValue :
    (54776759 / 40000000 : ℝ) < 145071799 / 101351399 := by
  norm_num

/-- Exact rational gap certifying the four/five separation. -/
lemma separation_gap_certificate :
    (145071799 / 101351399 : ℝ) - 54776759 / 40000000 =
        251170802664159 / 4054055960000000 ∧
      (0 : ℝ) < 251170802664159 / 4054055960000000 := by
  norm_num

/-- **Unconditional strict separation at exponent two**, using the optimized
five-entry witness and the tighter four-entry cap. -/
theorem sharpMenuConstant_four_two_lt_five :
    sharpMenuConstant 4 2 < sharpMenuConstant 5 2 :=
  (SafeAgents.Rough.Cap4.TwoCapTighter.sharpMenuConstant_four_two_le_54776759_40000000.trans_lt
    fourCap_lt_witnessValue).trans_le (witnessValue_le_sharpMenuConstant (by norm_num))

/-- The certified gap is a lower bound for the actual difference of sharp
constants, not merely for the difference of the two bounding rationals. -/
theorem separation_gap_le_sharpConstant_sub :
    (251170802664159 / 4054055960000000 : ℝ) ≤
      sharpMenuConstant 5 2 - sharpMenuConstant 4 2 := by
  have h4 := SafeAgents.Rough.Cap4.TwoCapTighter.sharpMenuConstant_four_two_le_54776759_40000000
  have h5 := witnessValue_le_sharpMenuConstant (K := 5) (by norm_num)
  rw [← separation_gap_certificate.1]
  linarith

/-- An exact rational bracket for the five-entry exponent-two sharp constant. -/
lemma sharpMenuConstant_five_two_bracket :
    (145071799 / 101351399 : ℝ) ≤ sharpMenuConstant 5 2 ∧
      sharpMenuConstant 5 2 ≤ 29 / 20 ∧
      (29 / 20 : ℝ) - 145071799 / 101351399 = 37754591 / 2027027980 := by
  refine ⟨witnessValue_le_sharpMenuConstant (by norm_num),
    SafeAgents.Rough.Cap4.FiveCap.M8TwoSmaller.sharpMenuConstant_five_two_le_29_20, ?_⟩
  norm_num

end SafeAgents.Rough.Cap4.FiveTwoSeparationM7

import Trial.Rules.RoughCapFourAsymmetricTwo
import Trial.Rules.RoughCapFourThreeCap

/-!
# Exact five-entry symmetric witnesses at exponents two and three

The rational menus `(1, 8, 8, 8, 8)` and
`(1, 10/3, 10/3, 10/3, 10/3)` have absolute coefficient sums `73/51`
and `6941/4709`, respectively.  Both strictly improve the strongest existing
four-entry rational lower certificates.

A five-entry lower witness alone does **not** prove
`sharpMenuConstant 4 s < sharpMenuConstant 5 s`: one also needs a four-entry
upper cap below the witness value.  The final separation theorems isolate
exactly that additional hypothesis; no unproved separation is asserted here.
-/

namespace SafeAgents.Rough.Cap4.FiveWitness.M8

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The five-entry exponent-two witness `(1, 8, 8, 8, 8)`. -/
noncomputable def witnessTwoQ : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else 8

/-- The five-entry exponent-three witness `(1, 10/3, 10/3, 10/3, 10/3)`. -/
noncomputable def witnessThreeQ : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else 10 / 3

lemma witnessTwoQ_pos : ∀ i, 0 < witnessTwoQ i := by
  intro i
  fin_cases i <;> norm_num [witnessTwoQ]

lemma witnessThreeQ_pos : ∀ i, 0 < witnessThreeQ i := by
  intro i
  fin_cases i <;> norm_num [witnessThreeQ]

/-- The distinguished exponent-two coefficient is `62/51`. -/
lemma menuCoeff_witnessTwoQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 0 =
      (62 / 51 : ℝ) := by
  norm_num [witnessTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Each of the other four exponent-two coefficients is `-11/204`. -/
lemma menuCoeff_witnessTwoQ_one :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 1 =
      (-11 / 204 : ℝ) := by
  norm_num [witnessTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessTwoQ_two :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 2 =
      (-11 / 204 : ℝ) := by
  norm_num [witnessTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessTwoQ_three :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 3 =
      (-11 / 204 : ℝ) := by
  norm_num [witnessTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessTwoQ_four :
    menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 4 =
      (-11 / 204 : ℝ) := by
  norm_num [witnessTwoQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate at exponent two. -/
lemma coeffSum_witnessTwoQ :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ a|) =
      (73 / 51 : ℝ) := by
  rw [Fin.sum_univ_five, menuCoeff_witnessTwoQ_zero, menuCoeff_witnessTwoQ_one,
    menuCoeff_witnessTwoQ_two, menuCoeff_witnessTwoQ_three,
    menuCoeff_witnessTwoQ_four]
  norm_num

/-- The distinguished exponent-three coefficient is `5825/4709`. -/
lemma menuCoeff_witnessThreeQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 0 =
      (5825 / 4709 : ℝ) := by
  norm_num [witnessThreeQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Each of the other four exponent-three coefficients is `-279/4709`. -/
lemma menuCoeff_witnessThreeQ_one :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 1 =
      (-279 / 4709 : ℝ) := by
  norm_num [witnessThreeQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessThreeQ_two :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 2 =
      (-279 / 4709 : ℝ) := by
  norm_num [witnessThreeQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessThreeQ_three :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 3 =
      (-279 / 4709 : ℝ) := by
  norm_num [witnessThreeQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessThreeQ_four :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 4 =
      (-279 / 4709 : ℝ) := by
  norm_num [witnessThreeQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate at exponent three. -/
lemma coeffSum_witnessThreeQ :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ a|) =
      (6941 / 4709 : ℝ) := by
  rw [Fin.sum_univ_five, menuCoeff_witnessThreeQ_zero, menuCoeff_witnessThreeQ_one,
    menuCoeff_witnessThreeQ_two, menuCoeff_witnessThreeQ_three,
    menuCoeff_witnessThreeQ_four]
  norm_num

/-- The coefficient signs in the exponent-two certificate. -/
lemma coeffSum_witnessTwoQ_eq_two_mul_zero_sub_one :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ a|) =
      2 * menuCoeff (Finset.univ : Finset (Fin 5)) 2 witnessTwoQ 0 - 1 := by
  rw [coeffSum_witnessTwoQ, menuCoeff_witnessTwoQ_zero]
  norm_num

/-- The coefficient signs in the exponent-three certificate. -/
lemma coeffSum_witnessThreeQ_eq_two_mul_zero_sub_one :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ a|) =
      2 * menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessThreeQ 0 - 1 := by
  rw [coeffSum_witnessThreeQ, menuCoeff_witnessThreeQ_zero]
  norm_num

/-- The five-entry exponent-two value strictly improves the symmetric
four-entry witness `(1, 5, 5, 5)`. -/
lemma thirtySeven_twentyEighth_lt_witnessTwo :
    (37 / 28 : ℝ) < 73 / 51 := by
  norm_num

/-- The five-entry exponent-two value strictly improves the asymmetric
four-entry witness `(1, 22/3, 7, 7)`. -/
lemma asymmetricFour_lt_witnessTwo :
    (837149 / 611375 : ℝ) < 73 / 51 := by
  norm_num

/-- The five-entry exponent-three value strictly improves the optimized
four-entry witness with ratio `1423/449`. -/
lemma optimizedFour_lt_witnessThree :
    (1454343605843099 / 1036453154955281 : ℝ) < 6941 / 4709 := by
  norm_num

/-- Embed the exponent-two witness into every budget `K ≥ 5`. -/
theorem witnessTwo_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (73 / 51 : ℝ) ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessTwoQ) (fun a _ => witnessTwoQ_pos a) h5
  rwa [coeffSum_witnessTwoQ] at hle

/-- Embed the exponent-three witness into every budget `K ≥ 5`. -/
theorem witnessThree_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (6941 / 4709 : ℝ) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessThreeQ) (fun a _ => witnessThreeQ_pos a) h5
  rwa [coeffSum_witnessThreeQ] at hle

/-- Exact lower brackets at budget five, including the old four-entry lower
certificates and their strict improvements. -/
lemma budgetFive_witness_certificates :
    (837149 / 611375 : ℝ) < 73 / 51 ∧
      (73 / 51 : ℝ) ≤ sharpMenuConstant 5 2 ∧
      (1454343605843099 / 1036453154955281 : ℝ) < 6941 / 4709 ∧
      (6941 / 4709 : ℝ) ≤ sharpMenuConstant 5 3 :=
  ⟨asymmetricFour_lt_witnessTwo, witnessTwo_le_sharpMenuConstant (by norm_num),
    optimizedFour_lt_witnessThree, witnessThree_le_sharpMenuConstant (by norm_num)⟩

/-- Non-strict budget monotonicity from four to five actions. -/
lemma sharpMenuConstant_four_two_le_five :
    sharpMenuConstant 4 2 ≤ sharpMenuConstant 5 2 :=
  sharpMenuConstant_mono (by norm_num) (by norm_num) (by norm_num)

lemma sharpMenuConstant_four_three_le_five :
    sharpMenuConstant 4 3 ≤ sharpMenuConstant 5 3 :=
  sharpMenuConstant_mono (by norm_num) (by norm_num) (by norm_num)

/-- A universal four-action cap strictly below `73/51` would prove strict
budget separation at exponent two. -/
theorem sharpMenuConstant_four_two_lt_five_of_universalCap {c : ℝ}
    (hcap : UniversalMenuBound 4 2 c) (hc : c < 73 / 51) :
    sharpMenuConstant 4 2 < sharpMenuConstant 5 2 :=
  ((sharpMenuConstant_le_of_bound (by norm_num) hcap).trans_lt hc).trans_le
    (witnessTwo_le_sharpMenuConstant (by norm_num))

/-- A universal four-action cap strictly below `6941/4709` would prove strict
budget separation at exponent three. -/
theorem sharpMenuConstant_four_three_lt_five_of_universalCap {c : ℝ}
    (hcap : UniversalMenuBound 4 3 c) (hc : c < 6941 / 4709) :
    sharpMenuConstant 4 3 < sharpMenuConstant 5 3 :=
  ((sharpMenuConstant_le_of_bound (by norm_num) hcap).trans_lt hc).trans_le
    (witnessThree_le_sharpMenuConstant (by norm_num))

/-- The currently available generic exponent-two upper cap is still above the
new lower witness, so it does not close the strict separation. -/
lemma witnessTwo_lt_current_four_cap : (73 / 51 : ℝ) < 5 / 2 := by
  norm_num

/-- The currently available exponent-three negative-mass cap is still above
the new lower witness, so it does not close the strict separation. -/
lemma witnessThree_lt_current_four_cap : (6941 / 4709 : ℝ) < 145 / 81 := by
  norm_num

end SafeAgents.Rough.Cap4.FiveWitness.M8

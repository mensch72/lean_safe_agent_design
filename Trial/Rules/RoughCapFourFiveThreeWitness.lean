import Trial.Rules.RoughCapFourFiveWitness

/-!
# A sharper five-entry exponent-three witness

The symmetric five-entry menu `(1, 27/8, 27/8, 27/8, 27/8)` has exact
exponent-three coefficient sum

`31553899 / 21405035 ≈ 1.4741344268`,

strictly exceeding the previous five-entry witness value `6941 / 4709`
and even the simple rational separator `199 / 135 ≈ 1.4740740741`.
Hence `199 / 135` and `6941 / 4709` are strict lower bounds for
`sharpMenuConstant K 3` for every `K ≥ 5`.
-/

namespace SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The improved symmetric ratio `27 / 8`. -/
noncomputable def witnessR : ℝ := 27 / 8

/-- The improved five-entry exponent-three witness
`(1, 27/8, 27/8, 27/8, 27/8)`. -/
noncomputable def witnessQ : Fin 5 → ℝ :=
  fun i => if i = 0 then 1 else witnessR

lemma witnessR_pos : 0 < witnessR := by
  norm_num [witnessR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- The distinguished exponent-three coefficient is `26479467 / 21405035`. -/
lemma menuCoeff_witnessQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 0 =
      (26479467 / 21405035 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Each of the other four exponent-three coefficients is
`-1268608 / 21405035`. -/
lemma menuCoeff_witnessQ_one :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 1 =
      (-1268608 / 21405035 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_two :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 2 =
      (-1268608 / 21405035 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_three :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 3 =
      (-1268608 / 21405035 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_four :
    menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ 4 =
      (-1268608 / 21405035 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_five, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate for the improved
witness. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 5, |menuCoeff (Finset.univ : Finset (Fin 5)) 3 witnessQ a|) =
      (31553899 / 21405035 : ℝ) := by
  rw [Fin.sum_univ_five, menuCoeff_witnessQ_zero, menuCoeff_witnessQ_one,
    menuCoeff_witnessQ_two, menuCoeff_witnessQ_three,
    menuCoeff_witnessQ_four]
  norm_num

lemma oldFiveWitness_lt_separator : (6941 / 4709 : ℝ) < 199 / 135 := by
  norm_num

lemma separator_lt_newFiveWitness :
    (199 / 135 : ℝ) < 31553899 / 21405035 := by
  norm_num

lemma oldFiveWitness_lt_newFiveWitness :
    (6941 / 4709 : ℝ) < 31553899 / 21405035 := by
  norm_num

/-- **Improved five-entry exponent-three lower bound.**  The exact coefficient
sum of `(1, 27/8, 27/8, 27/8, 27/8)` is a lower bound for
`sharpMenuConstant K 3` for every budget `K ≥ 5`. -/
theorem witnessQ_coeffSum_le_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (31553899 / 21405035 : ℝ) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h5 : MenuMeanBound (Fin 5) 5 3 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 5))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h5
  rwa [coeffSum_witnessQ] at hle

/-- The simple rational separator `199 / 135` is a strict lower bound at every
budget `K ≥ 5`. -/
theorem sep199_135_lt_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (199 / 135 : ℝ) < sharpMenuConstant K 3 :=
  separator_lt_newFiveWitness.trans_le
    (witnessQ_coeffSum_le_sharpMenuConstant hK)

/-- The old witness value `6941 / 4709` is strictly below
`sharpMenuConstant K 3` for every `K ≥ 5`. -/
theorem oldFiveWitness_lt_sharpMenuConstant {K : ℕ} (hK : 5 ≤ K) :
    (6941 / 4709 : ℝ) < sharpMenuConstant K 3 :=
  oldFiveWitness_lt_separator.trans
    (sep199_135_lt_sharpMenuConstant hK)

/-- Budget-five specialization of the strict improved lower bound. -/
theorem sharpMenuConstant_five_three_gt_separator :
    (199 / 135 : ℝ) < sharpMenuConstant 5 3 :=
  sep199_135_lt_sharpMenuConstant (by norm_num)

/-- Exact rational bracket between the old and new witness values. -/
lemma improvedFiveThree_bracket :
    (6941 / 4709 : ℝ) < 199 / 135 ∧
      (199 / 135 : ℝ) < 31553899 / 21405035 ∧
      (31553899 / 21405035 : ℝ) ≤ sharpMenuConstant 5 3 :=
  ⟨oldFiveWitness_lt_separator, separator_lt_newFiveWitness,
    witnessQ_coeffSum_le_sharpMenuConstant (by norm_num)⟩

end SafeAgents.Rough.Cap4.FiveThreeWitness.M27_8

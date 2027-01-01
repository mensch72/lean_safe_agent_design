import Trial.Rules.RoughCapFourFiveTwoTight

/-!
# An optimized six-entry exponent-two witness and a stronger five/six gap

The symmetric menu `(1, 218/25, 218/25, 218/25, 218/25, 218/25)` has exact
absolute coefficient sum `25747357/17372607`.  This improves the previous
ratio-`8` witness `1327/897`.  Combined with the five-entry cap
`35881/25000`, it gives an explicit rational separation gap larger than the
previously packaged certificate.
-/

namespace SafeAgents.Rough.Cap4.FiveSixTwoOptimizedM9

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget

/-- The near-optimal rational ratio for the symmetric six-entry witness. -/
noncomputable def witnessR : ℝ := 218 / 25

/-- The symmetric six-entry menu `(1,r,r,r,r,r)` at `r = 218/25`. -/
noncomputable def witnessQ : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else witnessR

/-- The exact absolute-coefficient-sum value of `witnessQ`. -/
noncomputable def witnessValue : ℝ := 25747357 / 17372607

lemma witnessR_pos : 0 < witnessR := by
  norm_num [witnessR]

lemma witnessQ_pos : ∀ i, 0 < witnessQ i := by
  intro i
  fin_cases i <;> norm_num [witnessQ, witnessR]

/-- The distinguished exponent-two coefficient. -/
lemma menuCoeff_witnessQ_zero :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 0 =
      (21559982 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

/-- Every other exponent-two coefficient has the same exact negative value. -/
lemma menuCoeff_witnessQ_one :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 1 =
      (-837475 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_two :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 2 =
      (-837475 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_three :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 3 =
      (-837475 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_four :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 4 =
      (-837475 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

lemma menuCoeff_witnessQ_five :
    menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 5 =
      (-837475 / 17372607 : ℝ) := by
  norm_num [witnessQ, witnessR, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

/-- Exact rational absolute-coefficient-sum certificate. -/
lemma coeffSum_witnessQ :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ a|) =
      witnessValue := by
  rw [Fin.sum_univ_six, menuCoeff_witnessQ_zero, menuCoeff_witnessQ_one,
    menuCoeff_witnessQ_two, menuCoeff_witnessQ_three, menuCoeff_witnessQ_four,
    menuCoeff_witnessQ_five]
  norm_num [witnessValue]

/-- The sign pattern is one positive and five negative coefficients. -/
lemma coeffSum_witnessQ_eq_two_mul_zero_sub_one :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ a|) =
      2 * menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessQ 0 - 1 := by
  rw [coeffSum_witnessQ, menuCoeff_witnessQ_zero]
  norm_num [witnessValue]

/-- Embed the optimized witness into every budget `K ≥ 6`. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessQ) (fun a _ => witnessQ_pos a) h6
  rwa [coeffSum_witnessQ] at hle

/-- The optimized value strictly improves the previous ratio-`8` witness. -/
lemma previousValue_lt_witnessValue :
    (1327 / 897 : ℝ) < witnessValue ∧
      witnessValue - 1327 / 897 = 4658860 / 1731469831 := by
  norm_num [witnessValue]

/-- The tighter five-entry cap lies strictly below the optimized witness. -/
lemma fiveCap_lt_witnessValue :
    (35881 / 25000 : ℝ) < witnessValue := by
  norm_num [witnessValue]

/-- Exact rational gap certifying the strengthened five/six separation. -/
lemma separation_gap_certificate :
    witnessValue - 35881 / 25000 = 20337413233 / 434315175000 ∧
      (0 : ℝ) < 20337413233 / 434315175000 := by
  norm_num [witnessValue]

/-- **Unconditional strict separation of five and six actions at exponent two.** -/
theorem sharpMenuConstant_five_two_lt_six :
    sharpMenuConstant 5 2 < sharpMenuConstant 6 2 :=
  (SafeAgents.Rough.Cap4.FiveTwoTight.sharpMenuConstant_five_two_le_35881_25000.trans_lt
    fiveCap_lt_witnessValue).trans_le (witnessValue_le_sharpMenuConstant (by norm_num))

/-- The explicit rational gap lower-bounds the actual difference of sharp constants. -/
theorem separation_gap_le_sharpConstant_sub :
    (20337413233 / 434315175000 : ℝ) ≤
      sharpMenuConstant 6 2 - sharpMenuConstant 5 2 := by
  have h5 := SafeAgents.Rough.Cap4.FiveTwoTight.sharpMenuConstant_five_two_le_35881_25000
  have h6 := witnessValue_le_sharpMenuConstant (K := 6) (by norm_num)
  rw [← separation_gap_certificate.1]
  linarith

/-- The new certified gap strictly improves the previous `527/17940` gap. -/
lemma gap_improvement_certificate :
    (20337413233 / 434315175000 : ℝ) - 527 / 17940 =
      755383867639 / 43286745775000 ∧
      (527 / 17940 : ℝ) < 20337413233 / 434315175000 := by
  norm_num

end SafeAgents.Rough.Cap4.FiveSixTwoOptimizedM9

import Trial.Rules.RoughCapThreeBridge

/-!
# Exact two-level optimization of the three-action coefficient sum

For the input `(1, r, r)`, the menu coefficients are rational functions of `r`.
In the sign regime containing the numerical maximizers, their absolute sum is
therefore also an explicit rational function.  This file proves those formulas,
recovers the old witnesses, and certifies strictly stronger rational witnesses
at both exponents two and three.  The bridge then gives the corresponding lower
bounds for `sharpMenuConstant`.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelOptM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The three-action input with one coordinate `1` and two coordinates `r`. -/
def twoLevelQ (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then 1 else r

lemma twoLevelQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < twoLevelQ r i := by
  intro i
  fin_cases i <;> norm_num [twoLevelQ, hr]

/-- The exact exponent-three coefficients on `(1, r, r)`. -/
lemma menuCoeff_twoLevel_three_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevelQ r) a =
      if a = 0 then
        r ^ 2 * (r ^ 3 + 6 * r - 4) / ((r ^ 2 + 2) * (r ^ 3 + 2))
      else
        (3 * r ^ 2 + 2 - 2 * r ^ 3) / ((r ^ 2 + 2) * (r ^ 3 + 2)) := by
  fin_cases a <;>
    norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three] <;>
    field_simp [hr.ne'] <;> ring

/-- The exact exponent-two coefficients on `(1, r, r)`. -/
lemma menuCoeff_twoLevel_two_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevelQ r) a =
      if a = 0 then
        r * (r ^ 2 + 4 * r - 2) / ((r ^ 2 + 2) * (r + 2))
      else
        (-r ^ 2 + 2 * r + 2) / ((r ^ 2 + 2) * (r + 2)) := by
  fin_cases a <;>
    norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg_one] <;>
    field_simp [hr.ne'] <;> ring

/-- At exponent three and `r ≥ 2`, the first coefficient is positive and the
other two are negative, giving an exact rational absolute-sum formula. -/
lemma sum_abs_menuCoeff_twoLevel_three_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevelQ r) a|) =
        (r ^ 5 + 10 * r ^ 3 - 10 * r ^ 2 - 4) /
          ((r ^ 2 + 2) * (r ^ 3 + 2)) := by
  have hrpos : 0 < r := by linarith
  have hr0 : 0 ≤ r := hrpos.le
  have hD : 0 < (r ^ 2 + 2) * (r ^ 3 + 2) := by positivity
  have hc0num : 0 < r ^ 2 * (r ^ 3 + 6 * r - 4) := by
    apply mul_pos (sq_pos_of_pos hrpos)
    have hcube : 0 ≤ r ^ 3 := pow_nonneg hr0 _
    nlinarith
  have hc0 : 0 < r ^ 2 * (r ^ 3 + 6 * r - 4) /
      ((r ^ 2 + 2) * (r ^ 3 + 2)) := div_pos hc0num hD
  have hcrnum : 3 * r ^ 2 + 2 - 2 * r ^ 3 < 0 := by
    have hcube : 2 * r ^ 2 ≤ r ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
      nlinarith
    have hsq : 4 ≤ r ^ 2 := by
      nlinarith [sq_nonneg (r - 2)]
    nlinarith
  have hcr : (3 * r ^ 2 + 2 - 2 * r ^ 3) /
      ((r ^ 2 + 2) * (r ^ 3 + 2)) < 0 := div_neg_of_neg_of_pos hcrnum hD
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twoLevel_three_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  field_simp [hD.ne']
  ring

/-- At exponent two and `r ≥ 3`, the first coefficient is positive and the
other two are negative, giving an exact rational absolute-sum formula. -/
lemma sum_abs_menuCoeff_twoLevel_two_of_three_le {r : ℝ} (hr : 3 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevelQ r) a|) =
        (r ^ 3 + 6 * r ^ 2 - 6 * r - 4) / ((r ^ 2 + 2) * (r + 2)) := by
  have hrpos : 0 < r := by linarith
  have hr0 : 0 ≤ r := hrpos.le
  have hD : 0 < (r ^ 2 + 2) * (r + 2) := by positivity
  have hc0num : 0 < r * (r ^ 2 + 4 * r - 2) := by
    apply mul_pos hrpos
    nlinarith [sq_nonneg r]
  have hc0 : 0 < r * (r ^ 2 + 4 * r - 2) /
      ((r ^ 2 + 2) * (r + 2)) := div_pos hc0num hD
  have hcrnum : -r ^ 2 + 2 * r + 2 < 0 := by
    have hsq : 3 * r ≤ r ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hr hr0
      nlinarith
    nlinarith
  have hcr : (-r ^ 2 + 2 * r + 2) / ((r ^ 2 + 2) * (r + 2)) < 0 :=
    div_neg_of_neg_of_pos hcrnum hD
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twoLevel_two_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  field_simp [hD.ne']
  ring

/-- The general formula recovers the old `(1, 3, 3)` witness. -/
lemma witness_coeffSum_three_3 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevelQ 3) a|) = 419 / 319 := by
  rw [sum_abs_menuCoeff_twoLevel_three_of_two_le (by norm_num : (2 : ℝ) ≤ 3)]
  norm_num

/-- The general formula recovers the old `(1, 6, 6)` witness. -/
lemma witness_coeffSum_two_6 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevelQ 6) a|) = 49 / 38 := by
  rw [sum_abs_menuCoeff_twoLevel_two_of_three_le (by norm_num : (3 : ℝ) ≤ 6)]
  norm_num

/-- A stronger exact exponent-three witness, at `r = 44 / 15`. -/
lemma witness_coeffSum_three_44_15 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevelQ (44 / 15)) a|) = 72050681 / 54838631 := by
  rw [sum_abs_menuCoeff_twoLevel_three_of_two_le
    (by norm_num : (2 : ℝ) ≤ 44 / 15)]
  norm_num

/-- A stronger exact exponent-two witness, at `r = 44 / 7`. -/
lemma witness_coeffSum_two_44_7 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevelQ (44 / 7)) a|) = 38047 / 29493 := by
  rw [sum_abs_menuCoeff_twoLevel_two_of_three_le
    (by norm_num : (3 : ℝ) ≤ 44 / 7)]
  norm_num

lemma old_witness_lt_44_15 :
    (419 / 319 : ℝ) < 72050681 / 54838631 := by
  norm_num

lemma old_witness_two_lt_44_7 :
    (49 / 38 : ℝ) < 38047 / 29493 := by
  norm_num

/-- Every point in the proved exponent-three sign regime gives a lower bound
for the universal sharp constant. -/
theorem twoLevel_three_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K)
    {r : ℝ} (hr : 2 ≤ r) :
    (r ^ 5 + 10 * r ^ 3 - 10 * r ^ 2 - 4) /
        ((r ^ 2 + 2) * (r ^ 3 + 2)) ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro c hc
  have h3 : MenuMeanBound (Fin 3) 3 3 c :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hc (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := twoLevelQ r) (fun _ _ => twoLevelQ_pos (by linarith) _) h3
  rwa [sum_abs_menuCoeff_twoLevel_three_of_two_le hr] at hle

/-- Every point in the proved exponent-two sign regime gives a lower bound
for the universal sharp constant. -/
theorem twoLevel_two_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K)
    {r : ℝ} (hr : 3 ≤ r) :
    (r ^ 3 + 6 * r ^ 2 - 6 * r - 4) / ((r ^ 2 + 2) * (r + 2)) ≤
      sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro c hc
  have h3 : MenuMeanBound (Fin 3) 3 2 c :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hc (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := twoLevelQ r) (fun _ _ => twoLevelQ_pos (by linarith) _) h3
  rwa [sum_abs_menuCoeff_twoLevel_two_of_three_le hr] at hle

/-- The new exponent-three rational lower bound. -/
theorem witness_44_15_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (72050681 / 54838631 : ℝ) ≤ sharpMenuConstant K 3 := by
  convert twoLevel_three_le_sharpMenuConstant hK
    (r := (44 / 15 : ℝ)) (by norm_num) using 1
  norm_num

/-- The new exponent-two rational lower bound. -/
theorem witness_44_7_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (38047 / 29493 : ℝ) ≤ sharpMenuConstant K 2 := by
  convert twoLevel_two_le_sharpMenuConstant hK
    (r := (44 / 7 : ℝ)) (by norm_num) using 1
  norm_num

/-- The exponent-three improvement is strict. -/
theorem old_witness_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (419 / 319 : ℝ) < sharpMenuConstant K 3 :=
  old_witness_lt_44_15.trans_le (witness_44_15_le_sharpMenuConstant hK)

/-- The exponent-two improvement over `49 / 38` is strict. -/
theorem old_witness_two_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (49 / 38 : ℝ) < sharpMenuConstant K 2 :=
  old_witness_two_lt_44_7.trans_le (witness_44_7_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.TwoLevelOptM9

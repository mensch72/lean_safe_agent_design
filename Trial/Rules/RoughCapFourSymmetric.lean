import Trial.Rules.RoughCapFourAsymmetricTwo
import Trial.Rules.RoughCapThreeFourEntryBetter
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact optimization of the symmetric four-entry family

For the menu `(1, r, r, r)`, the three equal coefficients have a particularly
simple form.  In the sign regimes `r ≥ 3` at exponent two and `r ≥ 2` at
exponent three, the distinguished coefficient is nonnegative and the other
three are nonpositive.  Since all four coefficients sum to one, the absolute
sum is therefore `1 - 6c`, where `c` is either equal coefficient.  This file
proves the resulting rational formulas, classifies their unique maximizers on
those regimes, and gives exact rational improvements of the previous witnesses.
-/

namespace SafeAgents.Rough.Cap4.Symmetric

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- The symmetric four-entry input `(1, r, r, r)`. -/
def fourQ (r : ℝ) : Fin 4 → ℝ := fun i => if i = 0 then 1 else r

lemma fourQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < fourQ r i := by
  intro i
  fin_cases i <;> norm_num [fourQ, hr]

/-- The exponent-two absolute coefficient sum in the regime `r ≥ 3`. -/
noncomputable def fTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 9 * r ^ 2 - 9 * r - 9) / ((r + 3) * (r ^ 2 + 3))

/-- The exponent-three absolute coefficient sum in the regime `r ≥ 2`. -/
noncomputable def fThree (r : ℝ) : ℝ :=
  (r ^ 5 + 15 * r ^ 3 - 15 * r ^ 2 - 9) / ((r ^ 2 + 3) * (r ^ 3 + 3))

/-- The exact exponent-two coefficients on `(1, r, r, r)`. -/
lemma menuCoeff_fourQ_two_apply {r : ℝ} (hr : 0 < r) (a : Fin 4) :
    menuCoeff (Finset.univ : Finset (Fin 4)) 2 (fourQ r) a =
      if a = 0 then
        r * (r ^ 2 + 6 * r - 3) / ((r + 3) * (r ^ 2 + 3))
      else
        -(r - 3) * (r + 1) / ((r + 3) * (r ^ 2 + 3)) := by
  fin_cases a <;>
    norm_num [fourQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast, Real.rpow_neg_one] <;>
    field_simp [hr.ne'] <;> ring

/-- The exact exponent-three coefficients on `(1, r, r, r)`. -/
lemma menuCoeff_fourQ_three_apply {r : ℝ} (hr : 0 < r) (a : Fin 4) :
    menuCoeff (Finset.univ : Finset (Fin 4)) 3 (fourQ r) a =
      if a = 0 then
        r ^ 2 * (r ^ 3 + 9 * r - 6) / ((r ^ 2 + 3) * (r ^ 3 + 3))
      else
        -(2 * r ^ 3 - 3 * r ^ 2 - 3) / ((r ^ 2 + 3) * (r ^ 3 + 3)) := by
  fin_cases a <;>
    norm_num [fourQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_four, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- At exponent two and `r ≥ 3`, the first coefficient is positive and the
other three are nonpositive, giving an exact rational absolute-sum formula. -/
lemma sum_abs_menuCoeff_fourQ_two_of_three_le {r : ℝ} (hr : 3 ≤ r) :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2 (fourQ r) a|) =
      fTwo r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r + 3) * (r ^ 2 + 3) := by positivity
  have hc0num : 0 < r * (r ^ 2 + 6 * r - 3) := by
    apply mul_pos hrpos
    nlinarith [sq_nonneg r]
  have hc0 : 0 < r * (r ^ 2 + 6 * r - 3) / ((r + 3) * (r ^ 2 + 3)) :=
    div_pos hc0num hD
  have hprod : 0 ≤ (r - 3) * (r + 1) :=
    mul_nonneg (sub_nonneg.2 hr) (by linarith)
  have hcrnum : (3 - r) * (r + 1) ≤ 0 := by nlinarith
  have hcr : (3 - r) * (r + 1) / ((r + 3) * (r ^ 2 + 3)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hcrnum hD.le
  rw [Fin.sum_univ_four]
  norm_num [menuCoeff_fourQ_two_apply hrpos]
  rw [abs_of_pos hc0, abs_of_nonpos hcr]
  unfold fTwo
  field_simp [hD.ne']
  ring

/-- At exponent three and `r ≥ 2`, the first coefficient is positive and the
other three are negative, giving an exact rational absolute-sum formula. -/
lemma sum_abs_menuCoeff_fourQ_three_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3 (fourQ r) a|) =
      fThree r := by
  have hrpos : 0 < r := by linarith
  have hr0 : 0 ≤ r := hrpos.le
  have hD : 0 < (r ^ 2 + 3) * (r ^ 3 + 3) := by positivity
  have hc0num : 0 < r ^ 2 * (r ^ 3 + 9 * r - 6) := by
    apply mul_pos (sq_pos_of_pos hrpos)
    have hcube : 8 ≤ r ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
      nlinarith
    nlinarith
  have hc0 : 0 < r ^ 2 * (r ^ 3 + 9 * r - 6) / ((r ^ 2 + 3) * (r ^ 3 + 3)) :=
    div_pos hc0num hD
  have hcrnum : 3 - (2 * r ^ 3 - 3 * r ^ 2) < 0 := by
    have hcube : 2 * r ^ 2 ≤ r ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
      nlinarith
    have hsq : 4 ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 2)]
    nlinarith
  have hcr : (3 - (2 * r ^ 3 - 3 * r ^ 2)) / ((r ^ 2 + 3) * (r ^ 3 + 3)) < 0 :=
    div_neg_of_neg_of_pos hcrnum hD
  rw [Fin.sum_univ_four]
  norm_num [menuCoeff_fourQ_three_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThree
  field_simp [hD.ne']
  ring

/-- Every point in the exponent-two sign regime gives a lower bound for the
universal sharp constant at every budget at least four. -/
theorem fourQ_two_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K)
    {r : ℝ} (hr : 3 ≤ r) : fTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 2 d :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fourQ r) (fun a _ => fourQ_pos (by linarith) a) h4
  rwa [sum_abs_menuCoeff_fourQ_two_of_three_le hr] at hle

/-- Every point in the exponent-three sign regime gives a lower bound for the
universal sharp constant at every budget at least four. -/
theorem fourQ_three_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K)
    {r : ℝ} (hr : 2 ≤ r) : fThree r ≤ sharpMenuConstant K 3 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 3)
  intro d hd
  have h4 : MenuMeanBound (Fin 4) 4 3 d :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 4))) (by exact ⟨0, by simp⟩) (by simp)
    (q := fourQ r) (fun a _ => fourQ_pos (by linarith) a) h4
  rwa [sum_abs_menuCoeff_fourQ_three_of_two_le hr] at hle

/-! ## Exact rational certificates

The first two evaluations recover the old symmetric witnesses.  The next two
are strictly stronger; in particular, the exponent-two symmetric family also
improves the existing asymmetric witness `(1, 22/3, 7, 7)`. -/

lemma coeffSum_fourQ_two_five :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2 (fourQ 5) a|) =
      (37 / 28 : ℝ) := by
  rw [sum_abs_menuCoeff_fourQ_two_of_three_le (by norm_num : (3 : ℝ) ≤ 5)]
  norm_num [fTwo]

lemma coeffSum_fourQ_three_1423_449 :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3
      (fourQ (1423 / 449)) a|) =
      (1454343605843099 / 1036453154955281 : ℝ) := by
  rw [sum_abs_menuCoeff_fourQ_three_of_two_le (by norm_num : (2 : ℝ) ≤ 1423 / 449)]
  norm_num [fThree]

/-- A small exact exponent-two certificate at `r = 36 / 5`. -/
lemma coeffSum_fourQ_two_36_5 :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 2
      (fourQ (36 / 5)) a|) = (10639 / 7769 : ℝ) := by
  rw [sum_abs_menuCoeff_fourQ_two_of_three_le (by norm_num : (3 : ℝ) ≤ 36 / 5)]
  norm_num [fTwo]

/-- The new symmetric exponent-two value strictly improves the asymmetric
witness `837149 / 611375`. -/
lemma asymmetric_two_lt_symmetric_36_5 :
    (837149 / 611375 : ℝ) < 10639 / 7769 := by norm_num

lemma symmetric_36_5_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (10639 / 7769 : ℝ) ≤ sharpMenuConstant K 2 := by
  have h := fourQ_two_le_sharpMenuConstant hK (r := (36 / 5 : ℝ)) (by norm_num)
  rwa [show fTwo (36 / 5 : ℝ) = 10639 / 7769 by norm_num [fTwo]] at h

/-- The symmetric exponent-two family strictly improves the previous best
asymmetric lower bound at every budget at least four. -/
theorem asymmetric_two_lt_sharpMenuConstant_of_symmetric {K : ℕ} (hK : 4 ≤ K) :
    (837149 / 611375 : ℝ) < sharpMenuConstant K 2 :=
  asymmetric_two_lt_symmetric_36_5.trans_le (symmetric_36_5_le_sharpMenuConstant hK)

/-- An exact exponent-three certificate at `r = 2640 / 833`. -/
lemma coeffSum_fourQ_three_2640_833 :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3
      (fourQ (2640 / 833)) a|) =
      (28412495119548607 / 20248461291049793 : ℝ) := by
  rw [sum_abs_menuCoeff_fourQ_three_of_two_le (by norm_num : (2 : ℝ) ≤ 2640 / 833)]
  norm_num [fThree]

/-- The new exponent-three certificate strictly improves the `1423 / 449`
witness. -/
lemma witness_1423_449_lt_2640_833 :
    (1454343605843099 / 1036453154955281 : ℝ) <
      28412495119548607 / 20248461291049793 := by norm_num

lemma symmetric_2640_833_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    (28412495119548607 / 20248461291049793 : ℝ) ≤ sharpMenuConstant K 3 := by
  have h := fourQ_three_le_sharpMenuConstant hK (r := (2640 / 833 : ℝ)) (by norm_num)
  rwa [show fThree (2640 / 833 : ℝ) =
    28412495119548607 / 20248461291049793 by norm_num [fThree]] at h

/-- The improved symmetric exponent-three lower bound is strict relative to
the previous `1423 / 449` certificate. -/
theorem witness_1423_449_lt_sharpMenuConstant_of_symmetric {K : ℕ} (hK : 4 ≤ K) :
    (1454343605843099 / 1036453154955281 : ℝ) < sharpMenuConstant K 3 :=
  witness_1423_449_lt_2640_833.trans_le (symmetric_2640_833_le_sharpMenuConstant hK)

/-! ## Critical polynomials and derivatives

The shifted critical ratios are strictly increasing on the positive half-line.
This is the key to uniqueness: below the root the derivative is positive and
above it the derivative is negative. -/

/-- The exponent-two derivative polynomial. -/
noncomputable def critTwo (r : ℝ) : ℝ :=
  r ^ 4 - 4 * r ^ 3 - 18 * r ^ 2 - 36 * r + 9

/-- The exponent-three derivative polynomial. -/
noncomputable def critThree (r : ℝ) : ℝ :=
  4 * r ^ 6 - 9 * r ^ 5 - 30 * r ^ 3 - 81 * r + 36

/-- The reduced value at an exponent-two critical point. -/
noncomputable def gTwo (r : ℝ) : ℝ :=
  (r ^ 2 + 6 * r - 3) / (r ^ 2 + 2 * r + 1)

/-- The reduced value at an exponent-three critical point. -/
noncomputable def gThree (r : ℝ) : ℝ :=
  (5 * r ^ 3 + 45 * r - 30) / (5 * r ^ 3 + 9 * r + 6)

/-- After `r = x + 3`, division of `critTwo` by `x` gives this ratio. -/
noncomputable def critTwoRatio (x : ℝ) : ℝ :=
  x ^ 3 + 8 * x ^ 2 - 144 - 288 / x

/-- After `r = x + 2`, division of `critThree` by `x` gives this ratio. -/
noncomputable def critThreeRatio (x : ℝ) : ℝ :=
  4 * x ^ 5 + 39 * x ^ 4 + 150 * x ^ 3 + 250 * x ^ 2 + 60 * x - 393 - 398 / x

lemma hasDerivAt_fTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwo (-6 * critTwo r / ((r + 3) * (r ^ 2 + 3)) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 3 + 9 * x ^ 2 - 9 * x - 9)
      (3 * r ^ 2 + 18 * r - 9) r := by
    convert (((hasDerivAt_pow 3 r).add ((hasDerivAt_pow 2 r).const_mul 9)).sub
      ((hasDerivAt_id r).const_mul 9) |>.sub_const 9) using 1 <;> norm_num <;> ring
  have hD : HasDerivAt (fun x : ℝ => (x + 3) * (x ^ 2 + 3))
      (3 * r ^ 2 + 6 * r + 3) r := by
    convert ((hasDerivAt_id r).add_const (3 : ℝ)).mul
      ((hasDerivAt_pow 2 r).add_const (3 : ℝ)) using 1
    · ext x
      simp only [Pi.mul_apply]
      simp
    · simp
      ring
  have hDne : (r + 3) * (r ^ 2 + 3) ≠ 0 := by positivity
  unfold fTwo
  convert hN.div hD hDne using 1
  unfold critTwo
  field_simp [hDne]
  ring

lemma hasDerivAt_fThree {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThree
      (-6 * r * critThree r / ((r ^ 2 + 3) * (r ^ 3 + 3)) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 5 + 15 * x ^ 3 - 15 * x ^ 2 - 9)
      (5 * r ^ 4 + 45 * r ^ 2 - 30 * r) r := by
    convert (((hasDerivAt_pow 5 r).add ((hasDerivAt_pow 3 r).const_mul 15)).sub
      ((hasDerivAt_pow 2 r).const_mul 15) |>.sub_const 9) using 1 <;> norm_num <;> ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 3) * (x ^ 3 + 3))
      (5 * r ^ 4 + 9 * r ^ 2 + 6 * r) r := by
    convert ((hasDerivAt_pow 2 r).add_const (3 : ℝ)).mul
      ((hasDerivAt_pow 3 r).add_const (3 : ℝ)) using 1 <;> norm_num <;> ring
  have hDne : (r ^ 2 + 3) * (r ^ 3 + 3) ≠ 0 := by positivity
  unfold fThree
  convert hN.div hD hDne using 1
  unfold critThree
  field_simp [hDne]
  ring

lemma strictMonoOn_critTwoRatio : StrictMonoOn critTwoRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 288 / b < 288 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critTwoRatio
  linarith

lemma strictMonoOn_critThreeRatio : StrictMonoOn critThreeRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 398 / b < 398 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critThreeRatio
  linarith

lemma critTwo_add_three_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critTwo (x + 3) = x * critTwoRatio x := by
  unfold critTwo critTwoRatio
  field_simp [hx]
  ring

lemma critThree_add_two_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critThree (x + 2) = x * critThreeRatio x := by
  unfold critThree critThreeRatio
  field_simp [hx]
  ring

end SafeAgents.Rough.Cap4.Symmetric

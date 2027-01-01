import Trial.Rules.RoughCapThreeHigherExponentWitness
import Mathlib.Analysis.Calculus.MeanValue

namespace SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7

noncomputable def fFiveNum (r : ℝ) : ℝ := r ^ 9 + 18 * r ^ 5 - 18 * r ^ 4 - 4
noncomputable def fFiveDen (r : ℝ) : ℝ := (r ^ 5 + 2) * (r ^ 4 + 2)
noncomputable def fFive (r : ℝ) : ℝ := fFiveNum r / fFiveDen r
noncomputable def critFive (r : ℝ) : ℝ :=
  16 * r ^ 10 - 25 * r ^ 9 - 36 * r ^ 5 - 100 * r + 64
noncomputable def critFiveDeriv (r : ℝ) : ℝ :=
  160 * r ^ 9 - 225 * r ^ 8 - 180 * r ^ 4 - 100

lemma menuCoeff_five_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 5 (witnessQ r) a =
      if a = 0 then
        r ^ 4 * (r ^ 5 + 10 * r - 8) / ((r ^ 5 + 2) * (r ^ 4 + 2))
      else
        (-4 * r ^ 5 + 5 * r ^ 4 + 2) / ((r ^ 5 + 2) * (r ^ 4 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critFiveDeriv_pos_of_eight_fifths_le {r : ℝ} (hr : 8 / 5 ≤ r) :
    0 < critFiveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h4 : (8 / 5 : ℝ) ^ 4 ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hr 4
    norm_num at h ⊢
    exact h
  have h4' : (8 / 5 : ℝ) ^ 4 * r ^ 4 ≤ r ^ 8 := by
    calc
      (8 / 5 : ℝ) ^ 4 * r ^ 4 ≤ r ^ 4 * r ^ 4 :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = r ^ 8 := by ring
  have hlin : (31 : ℝ) ≤ 160 * r - 225 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 8)
  have hprod := mul_le_mul_of_nonneg_left h4' (by norm_num : (0 : ℝ) ≤ 31)
  unfold critFiveDeriv
  nlinarith [h4, hmul, hprod]


noncomputable def fSixNum (r : ℝ) : ℝ := r ^ 11 + 22 * r ^ 6 - 22 * r ^ 5 - 4
noncomputable def fSixDen (r : ℝ) : ℝ := (r ^ 6 + 2) * (r ^ 5 + 2)
noncomputable def fSix (r : ℝ) : ℝ := fSixNum r / fSixDen r
noncomputable def critSix (r : ℝ) : ℝ :=
  25 * r ^ 12 - 36 * r ^ 11 - 44 * r ^ 6 - 144 * r + 100
noncomputable def critSixDeriv (r : ℝ) : ℝ :=
  300 * r ^ 11 - 396 * r ^ 10 - 264 * r ^ 5 - 144

lemma menuCoeff_six_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 6 (witnessQ r) a =
      if a = 0 then
        r ^ 5 * (r ^ 6 + 12 * r - 10) / ((r ^ 6 + 2) * (r ^ 5 + 2))
      else
        (-5 * r ^ 6 + 6 * r ^ 5 + 2) / ((r ^ 6 + 2) * (r ^ 5 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critSixDeriv_pos_of_three_halves_le {r : ℝ} (hr : 3 / 2 ≤ r) :
    0 < critSixDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h5 : (3 / 2 : ℝ) ^ 5 ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 5
    norm_num at h ⊢
    exact h
  have h5' : (3 / 2 : ℝ) ^ 5 * r ^ 5 ≤ r ^ 10 := by
    calc
      (3 / 2 : ℝ) ^ 5 * r ^ 5 ≤ r ^ 5 * r ^ 5 :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = r ^ 10 := by ring
  have hlin : (54 : ℝ) ≤ 300 * r - 396 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 10)
  have hprod := mul_le_mul_of_nonneg_left h5' (by norm_num : (0 : ℝ) ≤ 54)
  unfold critSixDeriv
  nlinarith [h5, hmul, hprod]

/-- The scalar positive-coefficient function at exponent five. -/
noncomputable def scalarFive (X : ℝ) : ℝ :=
  5 / (1 + X ^ 5 / 16) - 4 / (1 + X ^ 4 / 8)

/-- The one-positive/two-negative sign-case value at exponent five. -/
noncomputable def caseCapFive (r : ℝ) : ℝ := 2 * scalarFive (2 / r) - 1

/-- The numerator of the derivative of `scalarFive`, up to a positive factor. -/
noncomputable def scalarCritFive (X : ℝ) : ℝ :=
  8 * X ^ 10 - 25 * X ^ 9 - 144 * X ^ 5 - 1600 * X + 2048

/-- The scalar positive-coefficient function at exponent six. -/
noncomputable def scalarSix (X : ℝ) : ℝ :=
  6 / (1 + X ^ 6 / 32) - 5 / (1 + X ^ 5 / 16)

/-- The one-positive/two-negative sign-case value at exponent six. -/
noncomputable def caseCapSix (r : ℝ) : ℝ := 2 * scalarSix (2 / r) - 1

/-- The numerator of the derivative of `scalarSix`, up to a positive factor. -/
noncomputable def scalarCritSix (X : ℝ) : ℝ :=
  25 * X ^ 12 - 72 * X ^ 11 - 704 * X ^ 6 - 18432 * X + 25600

lemma fFiveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiveDen r := by
  unfold fFiveDen
  positivity

lemma fSixDen_pos {r : ℝ} (hr : 0 < r) : 0 < fSixDen r := by
  unfold fSixDen
  positivity

lemma caseCapFive_eq_fFive {r : ℝ} (hr : 0 < r) :
    caseCapFive r = fFive r := by
  have hr₄ : 0 < r ^ 4 + 2 := by positivity
  have hr₅ : 0 < r ^ 5 + 2 := by positivity
  have hD : 0 < (r ^ 5 + 2) * (r ^ 4 + 2) := by positivity
  unfold caseCapFive scalarFive fFive fFiveNum fFiveDen
  field_simp [hr.ne', hr₄.ne', hr₅.ne', hD.ne']
  ring

lemma caseCapSix_eq_fSix {r : ℝ} (hr : 0 < r) :
    caseCapSix r = fSix r := by
  have hr₅ : 0 < r ^ 5 + 2 := by positivity
  have hr₆ : 0 < r ^ 6 + 2 := by positivity
  have hD : 0 < (r ^ 6 + 2) * (r ^ 5 + 2) := by positivity
  unfold caseCapSix scalarSix fSix fSixNum fSixDen
  field_simp [hr.ne', hr₅.ne', hr₆.ne', hD.ne']
  ring

lemma twoLevel_positive_eq_scalarFive {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 5 (witnessQ r) 0 =
      scalarFive (2 / r) := by
  rw [menuCoeff_five_twoLevel_apply hr]
  simp only [ite_true]
  have hr₄ : 0 < r ^ 4 + 2 := by positivity
  have hr₅ : 0 < r ^ 5 + 2 := by positivity
  unfold scalarFive
  field_simp [hr.ne', hr₄.ne', hr₅.ne']
  ring

lemma twoLevel_positive_eq_scalarSix {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 6 (witnessQ r) 0 =
      scalarSix (2 / r) := by
  rw [menuCoeff_six_twoLevel_apply hr]
  simp only [ite_true]
  have hr₅ : 0 < r ^ 5 + 2 := by positivity
  have hr₆ : 0 < r ^ 6 + 2 := by positivity
  unfold scalarSix
  field_simp [hr.ne', hr₅.ne', hr₆.ne']
  ring

lemma scalarCritFive_two_div {r : ℝ} (hr : 0 < r) :
    scalarCritFive (2 / r) = 128 * critFive r / r ^ 10 := by
  unfold scalarCritFive critFive
  field_simp [hr.ne']
  ring

lemma scalarCritSix_two_div {r : ℝ} (hr : 0 < r) :
    scalarCritSix (2 / r) = 1024 * critSix r / r ^ 12 := by
  unfold scalarCritSix critSix
  field_simp [hr.ne']
  ring

/-- On `r ≥ 8/5`, the exponent-five absolute coefficient sum is `fFive`. -/
lemma sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le {r : ℝ}
    (hr : 8 / 5 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ r) a|) = fFive r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 5 + 2) * (r ^ 4 + 2) := by positivity
  have hc0num : 0 < r ^ 4 * (r ^ 5 + 10 * r - 8) := by
    apply mul_pos (pow_pos hrpos 4)
    nlinarith [pow_pos hrpos 5]
  have hc0 : 0 < r ^ 4 * (r ^ 5 + 10 * r - 8) /
      ((r ^ 5 + 2) * (r ^ 4 + 2)) := div_pos hc0num hD
  have h4 : (8 / 5 : ℝ) ^ 4 ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hr 4
    norm_num at h ⊢
    exact h
  have hlin : (7 / 5 : ℝ) ≤ 4 * r - 5 := by linarith
  have hprod : (8 / 5 : ℝ) ^ 4 * (7 / 5) ≤ r ^ 4 * (4 * r - 5) :=
    mul_le_mul h4 hlin (by norm_num) (by positivity)
  have hcrnum : -4 * r ^ 5 + 5 * r ^ 4 + 2 < 0 := by
    have hfactor : -4 * r ^ 5 + 5 * r ^ 4 + 2 =
        2 - r ^ 4 * (4 * r - 5) := by ring
    rw [hfactor]
    norm_num at hprod
    linarith
  have hcr : (-(4 * r ^ 5) + 5 * r ^ 4 + 2) /
      ((r ^ 5 + 2) * (r ^ 4 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_five_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFive fFiveNum fFiveDen
  field_simp [hD.ne']
  ring

/-- On `r ≥ 3/2`, the exponent-six absolute coefficient sum is `fSix`. -/
lemma sum_abs_menuCoeff_six_twoLevel_of_three_halves_le {r : ℝ}
    (hr : 3 / 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (witnessQ r) a|) = fSix r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 6 + 2) * (r ^ 5 + 2) := by positivity
  have hc0num : 0 < r ^ 5 * (r ^ 6 + 12 * r - 10) := by
    apply mul_pos (pow_pos hrpos 5)
    nlinarith [pow_pos hrpos 6]
  have hc0 : 0 < r ^ 5 * (r ^ 6 + 12 * r - 10) /
      ((r ^ 6 + 2) * (r ^ 5 + 2)) := div_pos hc0num hD
  have h5 : (3 / 2 : ℝ) ^ 5 ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 5
    norm_num at h ⊢
    exact h
  have hlin : (3 / 2 : ℝ) ≤ 5 * r - 6 := by linarith
  have hprod : (3 / 2 : ℝ) ^ 5 * (3 / 2) ≤ r ^ 5 * (5 * r - 6) :=
    mul_le_mul h5 hlin (by norm_num) (by positivity)
  have hcrnum : -5 * r ^ 6 + 6 * r ^ 5 + 2 < 0 := by
    have hfactor : -5 * r ^ 6 + 6 * r ^ 5 + 2 =
        2 - r ^ 5 * (5 * r - 6) := by ring
    rw [hfactor]
    norm_num at hprod
    linarith
  have hcr : (-(5 * r ^ 6) + 6 * r ^ 5 + 2) /
      ((r ^ 6 + 2) * (r ^ 5 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_six_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fSix fSixNum fSixDen
  field_simp [hD.ne']
  ring

lemma twoLevel_signCaseFive_eq_sum_abs {r : ℝ} (hr : 8 / 5 ≤ r) :
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 5 (witnessQ r) 0 - 1 =
    ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (witnessQ r) a| := by
  have hrpos : 0 < r := by linarith
  calc
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 5 (witnessQ r) 0 - 1 =
        caseCapFive r := by
      rw [twoLevel_positive_eq_scalarFive hrpos]
      rfl
    _ = fFive r := caseCapFive_eq_fFive hrpos
    _ = _ := (sum_abs_menuCoeff_five_twoLevel_of_eight_fifths_le hr).symm

lemma twoLevel_signCaseSix_eq_sum_abs {r : ℝ} (hr : 3 / 2 ≤ r) :
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 6 (witnessQ r) 0 - 1 =
    ∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (witnessQ r) a| := by
  have hrpos : 0 < r := by linarith
  calc
    2 * menuCoeff (Finset.univ : Finset (Fin 3)) 6 (witnessQ r) 0 - 1 =
        caseCapSix r := by
      rw [twoLevel_positive_eq_scalarSix hrpos]
      rfl
    _ = fSix r := caseCapSix_eq_fSix hrpos
    _ = _ := (sum_abs_menuCoeff_six_twoLevel_of_three_halves_le hr).symm

/-- Derivative of the exponent-five numerator. -/
lemma hasDerivAt_fFiveNum (r : ℝ) :
    HasDerivAt fFiveNum (9 * r ^ 8 + 90 * r ^ 4 - 72 * r ^ 3) r := by
  unfold fFiveNum
  convert (((hasDerivAt_pow 9 r).add ((hasDerivAt_pow 5 r).const_mul (18 : ℝ))).sub
    ((hasDerivAt_pow 4 r).const_mul (18 : ℝ)) |>.sub_const 4) using 1 <;>
    norm_num <;> ring

/-- The exact derivative formula for `fFive` on the positive half-line. -/
lemma hasDerivAt_fFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFive
      (-4 * r ^ 3 * critFive r / ((r ^ 5 + 2) ^ 2 * (r ^ 4 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiveNum (9 * r ^ 8 + 90 * r ^ 4 - 72 * r ^ 3) r :=
    hasDerivAt_fFiveNum r
  have hD : HasDerivAt fFiveDen
      ((5 * r ^ 4) * (r ^ 4 + 2) + (r ^ 5 + 2) * (4 * r ^ 3)) r := by
    unfold fFiveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 5 + 2) (5 * r ^ 4) r := by
      simpa using (hasDerivAt_pow 5 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 4 + 2) (4 * r ^ 3) r := by
      simpa using (hasDerivAt_pow 4 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiveDen r ≠ 0 := (fFiveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFive
  refine h.congr_deriv ?_
  unfold critFive fFiveNum fFiveDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critFive (r : ℝ) :
    HasDerivAt critFive (critFiveDeriv r) r := by
  unfold critFive critFiveDeriv
  convert ((((hasDerivAt_pow 10 r).const_mul (16 : ℝ)).sub
    ((hasDerivAt_pow 9 r).const_mul (25 : ℝ))).sub
    ((hasDerivAt_pow 5 r).const_mul (36 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (100 : ℝ)) |>.add_const 64 using 1 <;>
    norm_num <;> ring

/-- The exponent-five critical polynomial is strictly increasing on `[8/5, ∞)`. -/
lemma strictMonoOn_critFive : StrictMonoOn critFive (Set.Ici (8 / 5 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (8 / 5 : ℝ))
  · intro r _
    exact (hasDerivAt_critFive r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFive r).hasDerivWithinAt
  · intro r hr
    have hr' : 8 / 5 ≤ r := interior_subset hr
    exact critFiveDeriv_pos_of_eight_fifths_le hr'

/-- Rational endpoints of width `10⁻⁸` around the exponent-five maximizer. -/
noncomputable def maximizerLowerFive : ℝ := 180826579 / 100000000
noncomputable def maximizerUpperFive : ℝ := 180826580 / 100000000

lemma maximizerFive_interval_width :
    maximizerUpperFive - maximizerLowerFive = 1 / 100000000 := by
  norm_num [maximizerUpperFive, maximizerLowerFive]

lemma critFive_lower_neg : critFive maximizerLowerFive < 0 := by
  norm_num [critFive, maximizerLowerFive]

lemma critFive_upper_pos : 0 < critFive maximizerUpperFive := by
  norm_num [critFive, maximizerUpperFive]

/-- The exponent-five critical polynomial has a root in the certified interval. -/
lemma exists_critFive_root :
    ∃ r ∈ Ioo maximizerLowerFive maximizerUpperFive, critFive r = 0 := by
  have hcont : ContinuousOn critFive
      (Icc maximizerLowerFive maximizerUpperFive) := by
    unfold critFive
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFive maximizerLowerFive)
      (critFive maximizerUpperFive) := by
    constructor
    · exact critFive_lower_neg.le
    · exact critFive_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFive, maximizerUpperFive] :
      maximizerLowerFive ≤ maximizerUpperFive) hcont hzero
  have hrlow : r ≠ maximizerLowerFive := by
    intro h
    subst r
    exact (ne_of_lt critFive_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFive := by
    intro h
    subst r
    exact (ne_of_gt critFive_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFive_neg_of_lt_root {r r₀ : ℝ} (hr : 8 / 5 ≤ r) (hr₀ : 8 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFive r₀ = 0) : critFive r < 0 := by
  have hlt := strictMonoOn_critFive hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFive_pos_of_root_lt {r r₀ : ℝ} (hr : 8 / 5 ≤ r) (hr₀ : 8 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFive r₀ = 0) : 0 < critFive r := by
  have hlt := strictMonoOn_critFive hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFive_Ici : ContinuousOn fFive (Set.Ici (8 / 5 : ℝ)) := by
  intro r hr
  change 8 / 5 ≤ r at hr
  exact (hasDerivAt_fFive (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFive_pos_of_lt_root {r r₀ : ℝ} (hr : 8 / 5 ≤ r) (hr₀ : 8 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFive r₀ = 0) : 0 < deriv fFive r := by
  rw [(hasDerivAt_fFive (by linarith : 0 < r)).deriv]
  have hcrit := critFive_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 3 * critFive r := by
    have hpos : 0 < (4 * r ^ 3) * (-critFive r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFive_neg_of_root_lt {r r₀ : ℝ} (hr : 8 / 5 ≤ r) (hr₀ : 8 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFive r₀ = 0) : deriv fFive r < 0 := by
  rw [(hasDerivAt_fFive (by linarith : 0 < r)).deriv]
  have hcrit := critFive_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 3 * critFive r < 0 := by
    have hpos : 0 < (4 * r ^ 3) * critFive r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

/-- The exponent-five two-level sum has a unique global maximizer on `[8/5, ∞)`. -/
theorem exists_twoLevelFive_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFive maximizerUpperFive,
      critFive r₀ = 0 ∧
      IsMaxOn fFive (Set.Ici (8 / 5 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (8 / 5 : ℝ), r ≠ r₀ → fFive r < fFive r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFive_root
  have hr₀2 : 8 / 5 ≤ r₀ := by
    have hlow : 8 / 5 ≤ maximizerLowerFive := by
      norm_num [maximizerLowerFive]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFive (Icc (8 / 5 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (8 / 5 : ℝ) r₀)
    · exact continuousOn_fFive_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFive_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFive (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFive_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 8 / 5 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFive_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (8 / 5 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
  have hroot_right : r₀ ∈ Set.Ici r₀ := Set.mem_Ici.mpr le_rfl
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro r hr
    by_cases h : r ≤ r₀
    · exact hleft.monotoneOn ⟨hr, h⟩ hroot_left h
    · have hle : r₀ ≤ r := (not_le.mp h).le
      exact hright.antitoneOn hroot_right hle hle
  · intro r hr hne
    by_cases h : r < r₀
    · exact hleft ⟨hr, h.le⟩ hroot_left h
    · have hle : r₀ ≤ r := not_lt.mp h
      have hlt : r₀ < r := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right hlt.le hlt

end SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7

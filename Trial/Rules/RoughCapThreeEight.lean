import Trial.Rules.RoughCapThreeSeven
import Trial.Rules.RoughCapThreePowerMeanPropagation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent eight: exact two-level scalar classification

The exponent-eight maximizer lies below `3/2`, so the classified domain is
`[4/3, ∞)` rather than the exponent-seven domain.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionEightM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

set_option maxHeartbeats 4000000

noncomputable def fEightNum (r : ℝ) : ℝ :=
  r ^ 15 + 30 * r ^ 8 - 30 * r ^ 7 - 4

noncomputable def fEightDen (r : ℝ) : ℝ := (r ^ 8 + 2) * (r ^ 7 + 2)

noncomputable def fEight (r : ℝ) : ℝ := fEightNum r / fEightDen r

noncomputable def critEight (r : ℝ) : ℝ :=
  49 * r ^ 16 - 64 * r ^ 15 - 60 * r ^ 8 - 256 * r + 196

noncomputable def critEightDeriv (r : ℝ) : ℝ :=
  784 * r ^ 15 - 960 * r ^ 14 - 480 * r ^ 7 - 256

noncomputable def capNormEight (t : ℝ) : ℝ :=
  8 / (1 + 2 * t ^ 8) - 7 / (1 + 2 * t ^ 7)

lemma menuCoeff_eight_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 8 (witnessQ r) a =
      if a = 0 then
        r ^ 7 * (r ^ 8 + 16 * r - 14) / ((r ^ 8 + 2) * (r ^ 7 + 2))
      else
        (-7 * r ^ 8 + 8 * r ^ 7 + 2) / ((r ^ 8 + 2) * (r ^ 7 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critEightDeriv_pos_of_four_thirds_le {r : ℝ} (hr : 4 / 3 ≤ r) :
    0 < critEightDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h7 : (4 / 3 : ℝ) ^ 7 ≤ r ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hr 7
    norm_num at h ⊢
    exact h
  have h7' : (4 / 3 : ℝ) ^ 7 * r ^ 7 ≤ r ^ 14 := by
    calc
      (4 / 3 : ℝ) ^ 7 * r ^ 7 ≤ r ^ 7 * r ^ 7 :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = r ^ 14 := by ring
  have hlin : (256 / 3 : ℝ) ≤ 784 * r - 960 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 14)
  have hprod := mul_le_mul_of_nonneg_left h7' (by norm_num : (0 : ℝ) ≤ 256 / 3)
  have hA : (600 : ℝ) ≤ (256 / 3 : ℝ) * (4 / 3 : ℝ) ^ 7 := by norm_num
  have hcoef := mul_le_mul_of_nonneg_right hA (pow_nonneg hr0 7)
  have hlow : 600 * r ^ 7 ≤ (784 * r - 960) * r ^ 14 := by
    calc
      600 * r ^ 7 ≤ ((256 / 3 : ℝ) * (4 / 3 : ℝ) ^ 7) * r ^ 7 := hcoef
      _ = (256 / 3 : ℝ) * ((4 / 3 : ℝ) ^ 7 * r ^ 7) := by ring
      _ ≤ (256 / 3 : ℝ) * r ^ 14 := hprod
      _ ≤ (784 * r - 960) * r ^ 14 := hmul
  have hidentity : (784 * r - 960) * r ^ 14 = 784 * r ^ 15 - 960 * r ^ 14 := by ring
  rw [hidentity] at hlow
  have hmargin : (256 : ℝ) < 120 * (4 / 3 : ℝ) ^ 7 := by norm_num
  have hmargin' : 120 * (4 / 3 : ℝ) ^ 7 ≤ 120 * r ^ 7 :=
    mul_le_mul_of_nonneg_left h7 (by norm_num)
  unfold critEightDeriv
  linarith

lemma eight_negative_numerator_neg {r : ℝ} (hr : 4 / 3 ≤ r) :
    -7 * r ^ 8 + 8 * r ^ 7 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h7 : (4 / 3 : ℝ) ^ 7 ≤ r ^ 7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hr 7
    norm_num at h ⊢
    exact h
  have hlin : (4 / 3 : ℝ) ≤ 7 * r - 8 := by linarith
  have hprod : (4 / 3 : ℝ) ^ 7 * (4 / 3) ≤ r ^ 7 * (7 * r - 8) :=
    mul_le_mul h7 hlin (by norm_num) (by positivity)
  have hfactor : -7 * r ^ 8 + 8 * r ^ 7 + 2 =
      2 - r ^ 7 * (7 * r - 8) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fEightDen_pos {r : ℝ} (hr : 0 < r) : 0 < fEightDen r := by
  unfold fEightDen
  positivity

lemma fEight_inv_eq_capNormEight {t : ℝ} (ht : 0 < t) :
    fEight (1 / t) = 2 * capNormEight t - 1 := by
  unfold fEight fEightNum fEightDen capNormEight
  field_simp [ht.ne']
  ring

/-- On `r ≥ 4/3`, the exponent-eight absolute coefficient sum is `fEight`. -/
lemma sum_abs_menuCoeff_eight_twoLevel_of_four_thirds_le {r : ℝ}
    (hr : 4 / 3 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 8
      (witnessQ r) a|) = fEight r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 8 + 2) * (r ^ 7 + 2) := by positivity
  have hc0num : 0 < r ^ 7 * (r ^ 8 + 16 * r - 14) := by
    apply mul_pos (pow_pos hrpos 7)
    nlinarith [pow_pos hrpos 8]
  have hc0 : 0 < r ^ 7 * (r ^ 8 + 16 * r - 14) /
      ((r ^ 8 + 2) * (r ^ 7 + 2)) := div_pos hc0num hD
  have hcrnum : -7 * r ^ 8 + 8 * r ^ 7 + 2 < 0 :=
    eight_negative_numerator_neg hr
  have hcr : (-(7 * r ^ 8) + 8 * r ^ 7 + 2) /
      ((r ^ 8 + 2) * (r ^ 7 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_eight_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fEight fEightNum fEightDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fEightNum (r : ℝ) :
    HasDerivAt fEightNum (15 * r ^ 14 + 240 * r ^ 7 - 210 * r ^ 6) r := by
  unfold fEightNum
  convert (((hasDerivAt_pow 15 r).add ((hasDerivAt_pow 8 r).const_mul (30 : ℝ))).sub
    ((hasDerivAt_pow 7 r).const_mul (30 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fEight {r : ℝ} (hr : 0 < r) :
    HasDerivAt fEight
      (-4 * r ^ 6 * critEight r / ((r ^ 8 + 2) ^ 2 * (r ^ 7 + 2) ^ 2)) r := by
  have hN : HasDerivAt fEightNum (15 * r ^ 14 + 240 * r ^ 7 - 210 * r ^ 6) r :=
    hasDerivAt_fEightNum r
  have hD : HasDerivAt fEightDen
      ((8 * r ^ 7) * (r ^ 7 + 2) + (r ^ 8 + 2) * (7 * r ^ 6)) r := by
    unfold fEightDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 8 + 2) (8 * r ^ 7) r := by
      simpa using (hasDerivAt_pow 8 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 7 + 2) (7 * r ^ 6) r := by
      simpa using (hasDerivAt_pow 7 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fEightDen r ≠ 0 := (fEightDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fEight
  refine h.congr_deriv ?_
  unfold critEight fEightNum fEightDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critEight (r : ℝ) :
    HasDerivAt critEight (critEightDeriv r) r := by
  unfold critEight critEightDeriv
  convert (((((hasDerivAt_pow 16 r).const_mul (49 : ℝ)).sub
    ((hasDerivAt_pow 15 r).const_mul (64 : ℝ))).sub
    ((hasDerivAt_pow 8 r).const_mul (60 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (256 : ℝ))) |>.add_const 196 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critEight : StrictMonoOn critEight (Set.Ici (4 / 3 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (4 / 3 : ℝ))
  · intro r _
    exact (hasDerivAt_critEight r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critEight r).hasDerivWithinAt
  · intro r hr
    have hr' : 4 / 3 ≤ r := interior_subset hr
    exact critEightDeriv_pos_of_four_thirds_le hr'

noncomputable def maximizerLowerEight : ℝ := 142543931440413 / 100000000000000
noncomputable def maximizerUpperEight : ℝ := 142543931440414 / 100000000000000

lemma maximizerEight_interval_width :
    maximizerUpperEight - maximizerLowerEight = 1 / 100000000000000 := by
  norm_num [maximizerUpperEight, maximizerLowerEight]

lemma critEight_lower_neg : critEight maximizerLowerEight < 0 := by
  norm_num [critEight, maximizerLowerEight]

lemma critEight_upper_pos : 0 < critEight maximizerUpperEight := by
  norm_num [critEight, maximizerUpperEight]

lemma exists_critEight_root :
    ∃ r ∈ Ioo maximizerLowerEight maximizerUpperEight, critEight r = 0 := by
  have hcont : ContinuousOn critEight
      (Icc maximizerLowerEight maximizerUpperEight) := by
    unfold critEight
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critEight maximizerLowerEight)
      (critEight maximizerUpperEight) := by
    constructor
    · exact critEight_lower_neg.le
    · exact critEight_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerEight, maximizerUpperEight] :
      maximizerLowerEight ≤ maximizerUpperEight) hcont hzero
  have hrlow : r ≠ maximizerLowerEight := by
    intro h
    subst r
    exact (ne_of_lt critEight_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperEight := by
    intro h
    subst r
    exact (ne_of_gt critEight_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critEight_neg_of_lt_root {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r < r₀) (hroot : critEight r₀ = 0) : critEight r < 0 := by
  have hlt := strictMonoOn_critEight hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critEight_pos_of_root_lt {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r₀ < r) (hroot : critEight r₀ = 0) : 0 < critEight r := by
  have hlt := strictMonoOn_critEight hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fEight_Ici : ContinuousOn fEight (Set.Ici (4 / 3 : ℝ)) := by
  intro r hr
  change 4 / 3 ≤ r at hr
  exact (hasDerivAt_fEight (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fEight_pos_of_lt_root {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r < r₀) (hroot : critEight r₀ = 0) : 0 < deriv fEight r := by
  rw [(hasDerivAt_fEight (by linarith : 0 < r)).deriv]
  have hcrit := critEight_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 6 * critEight r := by
    have hpos : 0 < (4 * r ^ 6) * (-critEight r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fEight_neg_of_root_lt {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r₀ < r) (hroot : critEight r₀ = 0) : deriv fEight r < 0 := by
  rw [(hasDerivAt_fEight (by linarith : 0 < r)).deriv]
  have hcrit := critEight_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 6 * critEight r < 0 := by
    have hpos : 0 < (4 * r ^ 6) * critEight r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelEight_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerEight maximizerUpperEight,
      critEight r₀ = 0 ∧
      IsMaxOn fEight (Set.Ici (4 / 3 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (4 / 3 : ℝ), r ≠ r₀ → fEight r < fEight r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEight_root
  have hr₀2 : 4 / 3 ≤ r₀ := by
    have hlow : 4 / 3 ≤ maximizerLowerEight := by
      norm_num [maximizerLowerEight]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fEight (Icc (4 / 3 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (4 / 3 : ℝ) r₀)
    · exact continuousOn_fEight_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fEight_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fEight (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fEight_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 4 / 3 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fEight_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (4 / 3 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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

noncomputable def criticalValueEightNum (r : ℝ) : ℝ :=
  15 * r ^ 8 + 240 * r - 210

noncomputable def criticalValueEightDen (r : ℝ) : ℝ :=
  15 * r ^ 8 + 16 * r + 14

noncomputable def criticalValueEight (r : ℝ) : ℝ :=
  criticalValueEightNum r / criticalValueEightDen r

lemma criticalValueEightDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueEightDen r := by
  unfold criticalValueEightDen
  positivity

lemma fEight_eq_criticalValueEight_of_critEight_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critEight r = 0) : fEight r = criticalValueEight r := by
  have hD : 0 < fEightDen r := fEightDen_pos hr
  have hB : 0 < criticalValueEightDen r := criticalValueEightDen_pos hr.le
  change fEightNum r / fEightDen r = criticalValueEightNum r / criticalValueEightDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fEightNum r * criticalValueEightDen r -
      criticalValueEightNum r * fEightDen r = 4 * critEight r := by
    unfold fEightNum fEightDen criticalValueEightNum criticalValueEightDen critEight
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueEightNum (r : ℝ) :
    HasDerivAt criticalValueEightNum (120 * r ^ 7 + 240) r := by
  unfold criticalValueEightNum
  convert (((hasDerivAt_pow 8 r).const_mul (15 : ℝ)).add
    ((hasDerivAt_id r).const_mul (240 : ℝ))) |>.sub_const 210 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueEightDen (r : ℝ) :
    HasDerivAt criticalValueEightDen (120 * r ^ 7 + 16) r := by
  unfold criticalValueEightDen
  convert (((hasDerivAt_pow 8 r).const_mul (15 : ℝ)).add
    ((hasDerivAt_id r).const_mul (16 : ℝ))) |>.add_const 14 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueEight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueEight
      (3360 * (-7 * r ^ 8 + 8 * r ^ 7 + 2) / (criticalValueEightDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueEightNum (120 * r ^ 7 + 240) r :=
    hasDerivAt_criticalValueEightNum r
  have hD : HasDerivAt criticalValueEightDen (120 * r ^ 7 + 16) r :=
    hasDerivAt_criticalValueEightDen r
  have hne : criticalValueEightDen r ≠ 0 := (criticalValueEightDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueEight
  refine h.congr_deriv ?_
  have hB : 0 < 15 * r ^ 8 + 16 * r + 14 := by positivity
  unfold criticalValueEightNum criticalValueEightDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueEight :
    StrictAntiOn criticalValueEight (Set.Ici (4 / 3 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (4 / 3 : ℝ))
  · intro r hr
    change 4 / 3 ≤ r at hr
    exact (hasDerivAt_criticalValueEight (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 4 / 3 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueEight hr0).deriv]
    have hnum : 3360 * (-7 * r ^ 8 + 8 * r ^ 7 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (eight_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueEightDen_pos hr0))

noncomputable def maximumLowerEight : ℝ := 132583122143607 / 100000000000000
noncomputable def maximumUpperEight : ℝ := 132583122143609 / 100000000000000
noncomputable def eightWitnessValue : ℝ := maximumLowerEight
noncomputable def eightCap : ℝ := maximumUpperEight
noncomputable def eightPos : ℝ := (eightCap + 1) / 2

lemma maximumLowerEight_le_criticalValueEight_upper :
    maximumLowerEight ≤ criticalValueEight maximizerUpperEight := by
  norm_num [maximumLowerEight, criticalValueEight, criticalValueEightNum,
    criticalValueEightDen, maximizerUpperEight]

lemma criticalValueEight_lower_le_maximumUpperEight :
    criticalValueEight maximizerLowerEight ≤ maximumUpperEight := by
  norm_num [maximumUpperEight, criticalValueEight, criticalValueEightNum,
    criticalValueEightDen, maximizerLowerEight]

lemma fEight_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerEight maximizerUpperEight)
    (hroot : critEight r₀ = 0) :
    maximumLowerEight ≤ fEight r₀ ∧ fEight r₀ ≤ maximumUpperEight := by
  have hLdom : 4 / 3 ≤ maximizerLowerEight := by
    norm_num [maximizerLowerEight]
  have hUdom : 4 / 3 ≤ maximizerUpperEight := by
    norm_num [maximizerUpperEight]
  have hrdom : 4 / 3 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fEight_eq_criticalValueEight_of_critEight_eq_zero hrpos hroot
  have hlower : criticalValueEight maximizerUpperEight ≤ fEight r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueEight hrdom hUdom hr₀.2).le
  have hupper : fEight r₀ ≤ criticalValueEight maximizerLowerEight := by
    rw [hid]
    exact (strictAntiOn_criticalValueEight hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerEight_le_criticalValueEight_upper.trans hlower,
    hupper.trans criticalValueEight_lower_le_maximumUpperEight⟩

theorem exists_twoLevelEight_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerEight maximizerUpperEight,
      critEight r₀ = 0 ∧
      IsMaxOn fEight (Set.Ici (4 / 3 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (4 / 3 : ℝ), r ≠ r₀ → fEight r < fEight r₀) ∧
      maximumLowerEight ≤ fEight r₀ ∧ fEight r₀ ≤ maximumUpperEight := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelEight_unique_maximizer
  have hbounds := fEight_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumEight_value_width :
    maximumUpperEight - maximumLowerEight = 1 / 50000000000000 := by
  norm_num [maximumUpperEight, maximumLowerEight]

lemma fEight_le_sharpMenuConstant {r : ℝ} (hr : 4 / 3 ≤ r) :
    fEight r ≤ sharpMenuConstant 3 8 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 8) (c := fEight r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_eight_twoLevel_of_four_thirds_le hr)

lemma maximumLowerEight_le_sharpMenuConstant :
    maximumLowerEight ≤ sharpMenuConstant 3 8 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEight_root
  have hLdom : 4 / 3 ≤ maximizerLowerEight := by
    norm_num [maximizerLowerEight]
  have hrdom : 4 / 3 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fEight_maximizer_value_bounds hr₀ hroot).1.trans
    (fEight_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionEightM7

namespace SafeAgents.Rough.Cap4.ThreeActionEightM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Outside the classified region, the normalized coefficient is at most
`23/20`.  Every coefficient after shifting by `3/4` is nonnegative. -/
lemma capNormEight_le_complementCap {t : ℝ} (ht : 3 / 4 ≤ t) :
    capNormEight t ≤ 23 / 20 := by
  have ht0 : 0 ≤ t := by linarith
  have h₈ : 0 < 1 + 2 * t ^ 8 := by positivity
  have h₇ : 0 < 1 + 2 * t ^ 7 := by positivity
  have hg : capNormEight t =
      (1 + 16 * t ^ 7 - 14 * t ^ 8) /
        ((1 + 2 * t ^ 8) * (1 + 2 * t ^ 7)) := by
    unfold capNormEight
    field_simp [h₈.ne', h₇.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₈ h₇)]
  have hu : 0 ≤ t - 3 / 4 := by linarith
  have hcert : (23 / 20 : ℝ) *
        ((1 + 2 * t ^ 8) * (1 + 2 * t ^ 7)) -
        (1 + 16 * t ^ 7 - 14 * t ^ 8) =
      78292893 / 5368709120 + (2103993873 / 1342177280 : ℝ) * (t - 3 / 4) +
        (8197882749 / 335544320 : ℝ) * (t - 3 / 4) ^ 2 +
        (11005310673 / 83886080 : ℝ) * (t - 3 / 4) ^ 3 +
        (1778069853 / 4194304 : ℝ) * (t - 3 / 4) ^ 4 +
        (5248961109 / 5242880 : ℝ) * (t - 3 / 4) ^ 5 +
        (2508029601 / 1310720 : ℝ) * (t - 3 / 4) ^ 6 +
        (998618693 / 327680 : ℝ) * (t - 3 / 4) ^ 7 +
        (325022231 / 81920 : ℝ) * (t - 3 / 4) ^ 8 +
        (16783767 / 4096 : ℝ) * (t - 3 / 4) ^ 9 +
        (16783767 / 5120 : ℝ) * (t - 3 / 4) ^ 10 +
        (508599 / 256 : ℝ) * (t - 3 / 4) ^ 11 +
        (56511 / 64 : ℝ) * (t - 3 / 4) ^ 12 +
        (4347 / 16 : ℝ) * (t - 3 / 4) ^ 13 +
        (207 / 4 : ℝ) * (t - 3 / 4) ^ 14 +
        (23 / 5 : ℝ) * (t - 3 / 4) ^ 15 := by
    ring
  have hpoly : 0 ≤ (23 / 20 : ℝ) *
      ((1 + 2 * t ^ 8) * (1 + 2 * t ^ 7)) -
      (1 + 16 * t ^ 7 - 14 * t ^ 8) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_eightPos : 1 ≤ eightPos := by
  norm_num [eightPos, eightCap, maximumUpperEight]

lemma complementCap_le_eightPos : 23 / 20 ≤ eightPos := by
  norm_num [eightPos, eightCap, maximumUpperEight]

lemma one_add_negEight_le_eightPos : 1 + 27 / 200 ≤ eightPos := by
  norm_num [eightPos, eightCap, maximumUpperEight]

lemma capNormEight_le_eightPos {t : ℝ} (ht : 0 ≤ t) :
    capNormEight t ≤ eightPos := by
  by_cases hsmall : t ≤ 3 / 4
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormEight 0 = 1 := by norm_num [capNormEight]
      rw [h0]
      exact one_le_eightPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelEight_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (4 / 3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fEight (1 / t) ≤ fEight r₀ := hmax hmem
      rw [fEight_inv_eq_capNormEight htpos] at hle
      have hup' : fEight r₀ ≤ eightCap := by simpa [eightCap] using hup
      dsimp [eightPos]
      linarith
  · have hlarge : 3 / 4 ≤ t := le_of_not_ge hsmall
    exact (capNormEight_le_complementCap hlarge).trans complementCap_le_eightPos

/-- The two-term power-mean inequality at exponents seven and eight. -/
lemma power_mean_eight_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 7 + v ^ 7) ^ 8 ≤ 2 * (u ^ 8 + v ^ 8) ^ 7 := by
  have hfactor : 2 * (u ^ 8 + v ^ 8) ^ 7 - (u ^ 7 + v ^ 7) ^ 8 =
      (u - v) ^ 2 * (u ^ 54 + 2 * u ^ 53 * v + 3 * u ^ 52 * v ^ 2 +
        4 * u ^ 51 * v ^ 3 + 5 * u ^ 50 * v ^ 4 + 6 * u ^ 49 * v ^ 5 +
        7 * u ^ 48 * v ^ 6 + 7 * u ^ 46 * v ^ 8 + 14 * u ^ 45 * v ^ 9 +
        21 * u ^ 44 * v ^ 10 + 28 * u ^ 43 * v ^ 11 + 35 * u ^ 42 * v ^ 12 +
        42 * u ^ 41 * v ^ 13 + 21 * u ^ 40 * v ^ 14 + 21 * u ^ 38 * v ^ 16 +
        42 * u ^ 37 * v ^ 17 + 63 * u ^ 36 * v ^ 18 + 84 * u ^ 35 * v ^ 19 +
        105 * u ^ 34 * v ^ 20 + 70 * u ^ 33 * v ^ 21 + 35 * u ^ 32 * v ^ 22 +
        35 * u ^ 30 * v ^ 24 + 70 * u ^ 29 * v ^ 25 + 105 * u ^ 28 * v ^ 26 +
        140 * u ^ 27 * v ^ 27 + 105 * u ^ 26 * v ^ 28 + 70 * u ^ 25 * v ^ 29 +
        35 * u ^ 24 * v ^ 30 + 35 * u ^ 22 * v ^ 32 + 70 * u ^ 21 * v ^ 33 +
        105 * u ^ 20 * v ^ 34 + 84 * u ^ 19 * v ^ 35 + 63 * u ^ 18 * v ^ 36 +
        42 * u ^ 17 * v ^ 37 + 21 * u ^ 16 * v ^ 38 + 21 * u ^ 14 * v ^ 40 +
        42 * u ^ 13 * v ^ 41 + 35 * u ^ 12 * v ^ 42 + 28 * u ^ 11 * v ^ 43 +
        21 * u ^ 10 * v ^ 44 + 14 * u ^ 9 * v ^ 45 + 7 * u ^ 8 * v ^ 46 +
        7 * u ^ 6 * v ^ 48 + 6 * u ^ 5 * v ^ 49 + 5 * u ^ 4 * v ^ 50 +
        4 * u ^ 3 * v ^ 51 + 3 * u ^ 2 * v ^ 52 + 2 * u * v ^ 53 + v ^ 54) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 8 + v ^ 8) ^ 7 - (u ^ 7 + v ^ 7) ^ 8 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_eight_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 8 q a =
      8 / (∑ b ∈ t, (q a / q b) ^ 8) -
        7 / (∑ b ∈ t, (q a / q b) ^ 7) := by
  have hZ₇pos : 0 < ∑ b ∈ t, q b ^ (-7 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₈pos : 0 < ∑ b ∈ t, q b ^ (-8 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₇pos : 0 < ∑ b ∈ t, (q a / q b) ^ 7 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₈pos : 0 < ∑ b ∈ t, (q a / q b) ^ 8 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₇ (b : A) (hb : b ∈ t) : q b ^ (-7 : ℝ) = ((q b) ^ 7)⁻¹ := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₈ (b : A) (hb : b ∈ t) : q b ^ (-8 : ℝ) = ((q b) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₇ : (∑ b ∈ t, (q a / q b) ^ 7) =
      q a ^ 7 * ∑ b ∈ t, q b ^ (-7 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 7) = ∑ b ∈ t, q a ^ 7 * ((q b) ^ 7)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 7 * ∑ b ∈ t, ((q b) ^ 7)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 7 * ∑ b ∈ t, q b ^ (-7 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₇ b hb).symm)
  have hN₈ : (∑ b ∈ t, (q a / q b) ^ 8) =
      q a ^ 8 * ∑ b ∈ t, q b ^ (-8 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 8) = ∑ b ∈ t, q a ^ 8 * ((q b) ^ 8)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 8 * ∑ b ∈ t, ((q b) ^ 8)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 8 * ∑ b ∈ t, q b ^ (-8 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₈ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₇, hN₈]
  field_simp [hZ₇pos.ne', hZ₈pos.ne', hN₇pos.ne', hN₈pos.ne']
  rw [hpow₇ a ha, hpow₈ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-eight coefficient using only the other entries' ratios. -/
lemma menuCoeff_eight_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 8 q a =
      8 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8) -
        7 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7) := by
  classical
  have hsum₇ : (∑ b ∈ t, (q a / q b) ^ 7) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 7) =
          (q a / q a) ^ 7 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 7) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₈ : (∑ b ∈ t, (q a / q b) ^ 8) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 8) =
          (q a / q a) ^ 8 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 8) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_eight_eq_normalized ht hq ha
  rwa [hsum₇, hsum₈] at hcoeff

/-- Every exponent-eight coefficient on at most three actions is at most
`eightPos`. -/
lemma menuCoeff_eight_le_eightPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 8 q a ≤ eightPos := by
  classical
  rw [menuCoeff_eight_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormEight] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 7) (c := eightPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_eight_two hu hv)
      (fun u hu => by simpa [capNormEight] using capNormEight_le_eightPos hu))



end SafeAgents.Rough.Cap4.ThreeActionEightM7

namespace SafeAgents.Rough.Cap4.ThreeActionEightM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_seven_div_sum_neg_eight {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-7 : ℝ)) / (∑ a ∈ t, q a ^ (-8 : ℝ)) := by
  have hZ₈ : 0 < ∑ a ∈ t, q a ^ (-8 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-8 : ℝ) ≤ q a ^ (-7 : ℝ) := by
    intro a ha
    rw [show (-7 : ℝ) = 1 + (-8) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₈).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_eight_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 8 q a =
      (q a ^ (-8 : ℝ) / (∑ b ∈ t, q b ^ (-8 : ℝ))) *
        (8 - 7 * q a / ((∑ b ∈ t, q b ^ (-7 : ℝ)) /
          (∑ b ∈ t, q b ^ (-8 : ℝ)))) := by
  have hZ₇ : 0 < ∑ b ∈ t, q b ^ (-7 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₈ : 0 < ∑ b ∈ t, q b ^ (-8 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-7 : ℝ) = q a * q a ^ (-8 : ℝ) := by
    rw [show (-7 : ℝ) = 1 + (-8) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₇.ne', hZ₈.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 64/49`. -/
lemma rpow_neg_eight_mul_le {x : ℝ} (hx : 8 / 7 ≤ x) :
    x ^ (-8 : ℝ) * (7 * x - 8) ≤ (7 / 8) ^ 15 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-8 : ℝ) = (x ^ (8 : ℕ))⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (8 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (7 / 8 : ℝ) ^ 15 * x ^ 8 - (7 * x - 8) =
      ((49 * x - 64) ^ 2 * (1977326743 * x ^ 6 + 5165261696 * x ^ 5 +
        10119696384 * x ^ 4 + 17623416832 * x ^ 3 + 28772925440 * x ^ 2 +
        45097156608 * x + 68719476736)) / 35184372088832 := by
    ring
  have hnonneg : 0 ≤ (7 / 8 : ℝ) ^ 15 * x ^ 8 - (7 * x - 8) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_eight_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 8 q a ≤ (7 / 8) ^ 15 := by
  let Z₇ : ℝ := ∑ b ∈ t, q b ^ (-7 : ℝ)
  let Z₈ : ℝ := ∑ b ∈ t, q b ^ (-8 : ℝ)
  let μ : ℝ := Z₇ / Z₈
  let x : ℝ := q a / q a₀
  have hZ₇ : 0 < Z₇ := by
    dsimp [Z₇]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₈ : 0 < Z₈ := by
    dsimp [Z₈]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₇ hZ₈
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₇, Z₈]
    exact min_le_sum_neg_seven_div_sum_neg_eight ht hq hmin
  have hZ₈min : q a₀ ^ (-8 : ℝ) ≤ Z₈ := by
    dsimp [Z₈]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 8 q a =
      (q a ^ (-8 : ℝ) / Z₈) * (8 - 7 * q a / μ) := by
    dsimp [μ, Z₇, Z₈]
    exact menuCoeff_eight_eq_ratio ht hq ha
  have hM : 0 ≤ (7 / 8 : ℝ) ^ 15 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 8 q a
  · linarith
  have hcneg : menuCoeff t 8 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-8 : ℝ) / Z₈ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₈
  have hbracket : 8 - 7 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-8 : ℝ) / Z₈) * (8 - 7 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (8 : ℝ) / 7 < q a / μ := by
    have h1 : 8 < (7 * q a) / μ := by linarith [hbracket]
    have h2 : 8 * μ < 7 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 8 / 7 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-8 : ℝ) = q a₀ ^ (-8 : ℝ) * x ^ (-8 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-8 : ℝ) / Z₈ ≤ x ^ (-8 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₈).2
    have hmul := mul_le_mul_of_nonneg_right hZ₈min
      (Real.rpow_nonneg hx0.le (-8 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 7 * q a / q a₀ - 8 = 7 * x - 8 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-8 : ℝ) / Z₈) * (8 - 7 * q a / μ)) =
        (q a ^ (-8 : ℝ) / Z₈) * (7 * q a / μ - 8) := by ring
    _ ≤ (q a ^ (-8 : ℝ) / Z₈) * (7 * q a / q a₀ - 8) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 7 * q a / μ = 7 * (q a / μ) := by ring
      have h2q0 : 7 * q a / q a₀ = 7 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-8 : ℝ) / Z₈) * (7 * x - 8) := by rw [hfactor]
    _ ≤ x ^ (-8 : ℝ) * (7 * x - 8) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (7 / 8) ^ 15 := rpow_neg_eight_mul_le hx

lemma neg_eight_constant_le_27_200 : (7 / 8 : ℝ) ^ 15 ≤ 27 / 200 := by
  norm_num

lemma sum_abs_menuCoeff_eight_le_eightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 8 q a|) ≤ eightCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * eightPos - 1 = eightCap := by
    dsimp [eightPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 8 q a) ht hcard (sum_menuCoeff ht hq)
    (P := eightPos) (N := 27 / 200) (by norm_num)
    (fun a ha => menuCoeff_eight_le_eightPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_eight_le ht hq ha₀ hmin ha).trans
      neg_eight_constant_le_27_200)
    one_le_eightPos one_add_negEight_le_eightPos

lemma menuMeanBound_fin_three_eight_eightCap :
    MenuMeanBound (Fin 3) 3 8 eightCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eight_le_eightCap ht hcard hq

lemma universalMenuBound_three_eight_eightCap :
    UniversalMenuBound 3 8 eightCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eight_le_eightCap ht hcard hq

lemma sharpMenuConstant_three_eight_le_eightCap :
    sharpMenuConstant 3 8 ≤ eightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_eight_eightCap

noncomputable def eightRationalWitnessValue : ℝ := fEight maximizerUpperEight

lemma sum_abs_menuCoeff_eight_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 8
      (witnessQ maximizerUpperEight) a|) = eightRationalWitnessValue := by
  rw [sum_abs_menuCoeff_eight_twoLevel_of_four_thirds_le
    (by norm_num [maximizerUpperEight] : 4 / 3 ≤ maximizerUpperEight)]
  rfl

lemma eightRationalWitnessValue_le_sharpMenuConstant :
    eightRationalWitnessValue ≤ sharpMenuConstant 3 8 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 8) (c := eightRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperEight)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperEight]) i)
    sum_abs_menuCoeff_eight_twoLevel_maximizerUpper

lemma eightWitnessValue_le_eightRationalWitnessValue :
    eightWitnessValue ≤ eightRationalWitnessValue := by
  norm_num [eightWitnessValue, maximumLowerEight, eightRationalWitnessValue,
    fEight, fEightNum, fEightDen, maximizerUpperEight]

lemma eightWitnessValue_le_sharpMenuConstant :
    eightWitnessValue ≤ sharpMenuConstant 3 8 :=
  eightWitnessValue_le_eightRationalWitnessValue.trans
    eightRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_eight_bracket_eightCap :
    eightWitnessValue ≤ sharpMenuConstant 3 8 ∧
      sharpMenuConstant 3 8 ≤ eightCap :=
  ⟨eightWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_eight_le_eightCap⟩

lemma eightCap_bracket_width :
    eightCap - eightWitnessValue = 1 / 50000000000000 := by
  norm_num [eightCap, eightWitnessValue, maximumUpperEight, maximumLowerEight]

lemma eightCap_eq_explicit : eightCap = 132583122143609 / 100000000000000 := by
  rfl

lemma eightPos_eq_explicit : eightPos = 232583122143609 / 200000000000000 := by
  norm_num [eightPos, eightCap, maximumUpperEight]

lemma eightCap_lt_four_thirds : eightCap < 4 / 3 := by
  norm_num [eightCap, maximumUpperEight]

lemma sharpMenuConstant_three_eight_lt_four_thirds :
    sharpMenuConstant 3 8 < 4 / 3 :=
  sharpMenuConstant_three_eight_le_eightCap.trans_lt eightCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_eight_explicit :
    MenuMeanBound (Fin 3) 3 8 (132583122143609 / 100000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_eight_le_eightCap (A := Fin 3) ht hcard hq
  norm_num [eightCap, maximumUpperEight] at h
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_eight_bracket_explicit :
    (132583122143607 / 100000000000000 : ℝ) ≤ sharpMenuConstant 3 8 ∧
      sharpMenuConstant 3 8 ≤ 132583122143609 / 100000000000000 := by
  simpa only [eightWitnessValue, eightCap, maximumLowerEight, maximumUpperEight] using
    sharpMenuConstant_three_eight_bracket_eightCap

end SafeAgents.Rough.Cap4.ThreeActionEightM7

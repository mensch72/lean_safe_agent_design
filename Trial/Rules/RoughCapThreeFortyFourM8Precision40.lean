import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-four: two-level scalar classification

The critical point is approximately
`1.062930065893991878253467532702961441183090532653576347725497074262014297555916`,
above the `106/100` cutoff.  We classify the two-level signs on
`[106/100, ∞)`; its reciprocal `100/106` is used for the complementary
normalized-coefficient estimate.  The packaged rational bracket has width
`1/10^40`, and the negative coefficient bound is certified by
`(43/44)^87 ≤ 17/125`.  The explicit cap is
`13272844555972116820678098117352826734417/10000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyFourNum (r : ℝ) : ℝ :=
  r ^ 87 + 174 * r ^ 44 - 174 * r ^ 43 - 4

noncomputable def fFortyFourDen (r : ℝ) : ℝ := (r ^ 44 + 2) * (r ^ 43 + 2)

noncomputable def fFortyFour (r : ℝ) : ℝ := fFortyFourNum r / fFortyFourDen r

noncomputable def critFortyFour (r : ℝ) : ℝ :=
  1849 * r ^ 88 - 1936 * r ^ 87 - 348 * r ^ 44 - 7744 * r + 7396

noncomputable def critFortyFourDeriv (r : ℝ) : ℝ :=
  162712 * r ^ 87 - 168432 * r ^ 86 - 15312 * r ^ 43 - 7744

noncomputable def capNormFortyFour (t : ℝ) : ℝ :=
  44 / (1 + 2 * t ^ 44) - 43 / (1 + 2 * t ^ 43)

lemma menuCoeff_fortyFour_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 44 (witnessQ r) a =
      if a = 0 then
        r ^ 43 * (r ^ 44 + 88 * r - 86) / ((r ^ 44 + 2) * (r ^ 43 + 2))
      else
        (-43 * r ^ 44 + 44 * r ^ 43 + 2) / ((r ^ 44 + 2) * (r ^ 43 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyFourDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyFourDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 43 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 43).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 43)
  have hlin : (3600 : ℝ) ≤ 162712 * r - 168432 := by linarith
  have h82 : (10 : ℝ) * r ^ 43 ≤ r ^ 86 := by
    calc
      (10 : ℝ) * r ^ 43 ≤ r ^ 43 * r ^ 43 :=
        mul_le_mul_of_nonneg_right h41 (pow_nonneg hr0 43)
      _ = r ^ 86 := by ring
  have hmul : (3600 : ℝ) * (10 * r ^ 43) ≤
      (162712 * r - 168432) * r ^ 86 := by
    apply mul_le_mul hlin h82
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 43)
    · linarith
  have hid : (162712 * r - 168432) * r ^ 86 =
      162712 * r ^ 87 - 168432 * r ^ 86 := by ring
  unfold critFortyFourDeriv
  rw [← hid]
  nlinarith [h41]


lemma fortyFour_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -43 * r ^ 44 + 44 * r ^ 43 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 43 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 43).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 43)
  have hlin : (1 : ℝ) ≤ 43 * r - 44 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 43 * (43 * r - 44) :=
    mul_le_mul h41 hlin (by norm_num) (pow_nonneg hrpos.le 43)
  have hfactor : -43 * r ^ 44 + 44 * r ^ 43 + 2 =
      2 - r ^ 43 * (43 * r - 44) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyFourDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyFourDen r := by
  unfold fFortyFourDen
  positivity

lemma fFortyFour_inv_eq_capNormFortyFour {t : ℝ} (ht : 0 < t) :
    fFortyFour (1 / t) = 2 * capNormFortyFour t - 1 := by
  unfold fFortyFour fFortyFourNum fFortyFourDen capNormFortyFour
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-four absolute coefficient sum is `fFortyFour`. -/
lemma sum_abs_menuCoeff_fortyFour_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 44
      (witnessQ r) a|) = fFortyFour r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 44 + 2) * (r ^ 43 + 2) := by positivity
  have hc0num : 0 < r ^ 43 * (r ^ 44 + 88 * r - 86) := by
    apply mul_pos (pow_pos hrpos 43)
    nlinarith [pow_pos hrpos 44]
  have hc0 : 0 < r ^ 43 * (r ^ 44 + 88 * r - 86) /
      ((r ^ 44 + 2) * (r ^ 43 + 2)) := div_pos hc0num hD
  have hcrnum : -43 * r ^ 44 + 44 * r ^ 43 + 2 < 0 :=
    fortyFour_negative_numerator_neg hr
  have hcr : (-(43 * r ^ 44) + 44 * r ^ 43 + 2) /
      ((r ^ 44 + 2) * (r ^ 43 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyFour_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyFour fFortyFourNum fFortyFourDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyFourNum (r : ℝ) :
    HasDerivAt fFortyFourNum (87 * r ^ 86 + 7656 * r ^ 43 - 7482 * r ^ 42) r := by
  unfold fFortyFourNum
  convert (((hasDerivAt_pow 87 r).add ((hasDerivAt_pow 44 r).const_mul (174 : ℝ))).sub
    ((hasDerivAt_pow 43 r).const_mul (174 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyFour
      (-4 * r ^ 42 * critFortyFour r / ((r ^ 44 + 2) ^ 2 * (r ^ 43 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyFourNum (87 * r ^ 86 + 7656 * r ^ 43 - 7482 * r ^ 42) r :=
    hasDerivAt_fFortyFourNum r
  have hD : HasDerivAt fFortyFourDen
      ((44 * r ^ 43) * (r ^ 43 + 2) + (r ^ 44 + 2) * (43 * r ^ 42)) r := by
    unfold fFortyFourDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 44 + 2) (44 * r ^ 43) r := by
      simpa using (hasDerivAt_pow 44 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 43 + 2) (43 * r ^ 42) r := by
      simpa using (hasDerivAt_pow 43 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyFourDen r ≠ 0 := (fFortyFourDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyFour
  refine h.congr_deriv ?_
  unfold critFortyFour fFortyFourNum fFortyFourDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyFour (r : ℝ) :
    HasDerivAt critFortyFour (critFortyFourDeriv r) r := by
  unfold critFortyFour critFortyFourDeriv
  convert (((((hasDerivAt_pow 88 r).const_mul (1849 : ℝ)).sub
    ((hasDerivAt_pow 87 r).const_mul (1936 : ℝ))).sub
    ((hasDerivAt_pow 44 r).const_mul (348 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (7744 : ℝ))) |>.add_const 7396 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyFour : StrictMonoOn critFortyFour (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyFour r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyFour r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyFourDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyFour : ℝ :=
  1062930065893991878253467532702961441183090532653576347725497 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortyFour : ℝ :=
  1062930065893991878253467532702961441183090532653576347725498 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortyFour_interval_width :
    maximizerUpperFortyFour - maximizerLowerFortyFour =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyFour, maximizerLowerFortyFour]

lemma critFortyFour_lower_neg : critFortyFour maximizerLowerFortyFour < 0 := by
  norm_num [critFortyFour, maximizerLowerFortyFour]

lemma critFortyFour_upper_pos : 0 < critFortyFour maximizerUpperFortyFour := by
  norm_num [critFortyFour, maximizerUpperFortyFour]

lemma exists_critFortyFour_root :
    ∃ r ∈ Ioo maximizerLowerFortyFour maximizerUpperFortyFour, critFortyFour r = 0 := by
  have hcont : ContinuousOn critFortyFour
      (Icc maximizerLowerFortyFour maximizerUpperFortyFour) := by
    unfold critFortyFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyFour maximizerLowerFortyFour)
      (critFortyFour maximizerUpperFortyFour) := by
    constructor
    · exact critFortyFour_lower_neg.le
    · exact critFortyFour_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyFour, maximizerUpperFortyFour] :
      maximizerLowerFortyFour ≤ maximizerUpperFortyFour) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyFour := by
    intro h
    subst r
    exact (ne_of_lt critFortyFour_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyFour := by
    intro h
    subst r
    exact (ne_of_gt critFortyFour_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyFour_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyFour r₀ = 0) : critFortyFour r < 0 := by
  have hlt := strictMonoOn_critFortyFour hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyFour_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyFour r₀ = 0) : 0 < critFortyFour r := by
  have hlt := strictMonoOn_critFortyFour hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyFour_Ici : ContinuousOn fFortyFour (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortyFour (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyFour_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyFour r₀ = 0) : 0 < deriv fFortyFour r := by
  rw [(hasDerivAt_fFortyFour (by linarith : 0 < r)).deriv]
  have hcrit := critFortyFour_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 42 * critFortyFour r := by
    have hpos : 0 < (4 * r ^ 42) * (-critFortyFour r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyFour_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyFour r₀ = 0) : deriv fFortyFour r < 0 := by
  rw [(hasDerivAt_fFortyFour (by linarith : 0 < r)).deriv]
  have hcrit := critFortyFour_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 42 * critFortyFour r < 0 := by
    have hpos : 0 < (4 * r ^ 42) * critFortyFour r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyFour maximizerUpperFortyFour,
      critFortyFour r₀ = 0 ∧
      IsMaxOn fFortyFour (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyFour r < fFortyFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyFour_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortyFour := by
      norm_num [maximizerLowerFortyFour]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyFour (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortyFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyFour_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (106 / 100 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFortyFourNum (r : ℝ) : ℝ :=
  87 * r ^ 44 + 7656 * r - 7482

noncomputable def criticalValueFortyFourDen (r : ℝ) : ℝ :=
  87 * r ^ 44 + 88 * r + 86

noncomputable def criticalValueFortyFour (r : ℝ) : ℝ :=
  criticalValueFortyFourNum r / criticalValueFortyFourDen r

lemma criticalValueFortyFourDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyFourDen r := by
  unfold criticalValueFortyFourDen
  positivity

lemma fFortyFour_eq_criticalValueFortyFour_of_critFortyFour_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyFour r = 0) : fFortyFour r = criticalValueFortyFour r := by
  have hD : 0 < fFortyFourDen r := fFortyFourDen_pos hr
  have hB : 0 < criticalValueFortyFourDen r := criticalValueFortyFourDen_pos hr.le
  change fFortyFourNum r / fFortyFourDen r = criticalValueFortyFourNum r / criticalValueFortyFourDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyFourNum r * criticalValueFortyFourDen r -
      criticalValueFortyFourNum r * fFortyFourDen r = 4 * critFortyFour r := by
    unfold fFortyFourNum fFortyFourDen criticalValueFortyFourNum criticalValueFortyFourDen critFortyFour
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyFourNum (r : ℝ) :
    HasDerivAt criticalValueFortyFourNum (3828 * r ^ 43 + 7656) r := by
  unfold criticalValueFortyFourNum
  convert (((hasDerivAt_pow 44 r).const_mul (87 : ℝ)).add
    ((hasDerivAt_id r).const_mul (7656 : ℝ))) |>.sub_const 7482 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyFourDen (r : ℝ) :
    HasDerivAt criticalValueFortyFourDen (3828 * r ^ 43 + 88) r := by
  unfold criticalValueFortyFourDen
  convert (((hasDerivAt_pow 44 r).const_mul (87 : ℝ)).add
    ((hasDerivAt_id r).const_mul (88 : ℝ))) |>.add_const 86 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyFour {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyFour
      (658416 * (-43 * r ^ 44 + 44 * r ^ 43 + 2) / (criticalValueFortyFourDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyFourNum (3828 * r ^ 43 + 7656) r :=
    hasDerivAt_criticalValueFortyFourNum r
  have hD : HasDerivAt criticalValueFortyFourDen (3828 * r ^ 43 + 88) r :=
    hasDerivAt_criticalValueFortyFourDen r
  have hne : criticalValueFortyFourDen r ≠ 0 := (criticalValueFortyFourDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyFour
  refine h.congr_deriv ?_
  have hB : 0 < 87 * r ^ 44 + 88 * r + 86 := by positivity
  unfold criticalValueFortyFourNum criticalValueFortyFourDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyFour :
    StrictAntiOn criticalValueFortyFour (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyFour (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyFour hr0).deriv]
    have hnum : 658416 * (-43 * r ^ 44 + 44 * r ^ 43 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyFour_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyFourDen_pos hr0))


noncomputable def maximumLowerFortyFour : ℝ :=
  13272844555972116820678098117352826734416 / 10000000000000000000000000000000000000000
noncomputable def maximumUpperFortyFour : ℝ :=
  13272844555972116820678098117352826734417 / 10000000000000000000000000000000000000000
noncomputable def fortyFourWitnessValue : ℝ :=
  13272844555972116820678098117352826734416 / 10000000000000000000000000000000000000000
noncomputable def fortyFourCap : ℝ := maximumUpperFortyFour
noncomputable def fortyFourPos : ℝ := (fortyFourCap + 1) / 2

lemma maximumLowerFortyFour_le_criticalValueFortyFour_upper :
    maximumLowerFortyFour ≤ criticalValueFortyFour maximizerUpperFortyFour := by
  norm_num [maximumLowerFortyFour, criticalValueFortyFour, criticalValueFortyFourNum,
    criticalValueFortyFourDen, maximizerUpperFortyFour]

lemma criticalValueFortyFour_lower_le_maximumUpperFortyFour :
    criticalValueFortyFour maximizerLowerFortyFour ≤ maximumUpperFortyFour := by
  norm_num [maximumUpperFortyFour, criticalValueFortyFour, criticalValueFortyFourNum,
    criticalValueFortyFourDen, maximizerLowerFortyFour]

lemma fFortyFour_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyFour maximizerUpperFortyFour)
    (hroot : critFortyFour r₀ = 0) :
    maximumLowerFortyFour ≤ fFortyFour r₀ ∧ fFortyFour r₀ ≤ maximumUpperFortyFour := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortyFour := by
    norm_num [maximizerLowerFortyFour]
  have hUdom : 106 / 100 ≤ maximizerUpperFortyFour := by
    norm_num [maximizerUpperFortyFour]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyFour_eq_criticalValueFortyFour_of_critFortyFour_eq_zero hrpos hroot
  have hlower : criticalValueFortyFour maximizerUpperFortyFour ≤ fFortyFour r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyFour hrdom hUdom hr₀.2).le
  have hupper : fFortyFour r₀ ≤ criticalValueFortyFour maximizerLowerFortyFour := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyFour hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyFour_le_criticalValueFortyFour_upper.trans hlower,
    hupper.trans criticalValueFortyFour_lower_le_maximumUpperFortyFour⟩

theorem exists_twoLevelFortyFour_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyFour maximizerUpperFortyFour,
      critFortyFour r₀ = 0 ∧
      IsMaxOn fFortyFour (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyFour r < fFortyFour r₀) ∧
      maximumLowerFortyFour ≤ fFortyFour r₀ ∧ fFortyFour r₀ ≤ maximumUpperFortyFour := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyFour_unique_maximizer
  have hbounds := fFortyFour_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyFour_value_width :
    maximumUpperFortyFour - maximumLowerFortyFour =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortyFour, maximumLowerFortyFour]

lemma fFortyFour_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortyFour r ≤ sharpMenuConstant 3 44 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 44) (c := fFortyFour r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyFour_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyFour_le_sharpMenuConstant :
    maximumLowerFortyFour ≤ sharpMenuConstant 3 44 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyFour_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortyFour := by
    norm_num [maximizerLowerFortyFour]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyFour_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyFour_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortyFourSign (t : ℝ) : ℝ :=
  7396 * t ^ 88 - 7744 * t ^ 87 - 348 * t ^ 44 - 1936 * t + 1849

lemma hasDerivAt_capNormFortyFourSign (t : ℝ) :
    HasDerivAt capNormFortyFourSign
      (650848 * t ^ 87 - 673728 * t ^ 86 - 15312 * t ^ 43 - 1936) t := by
  unfold capNormFortyFourSign
  convert (((((hasDerivAt_pow 88 t).const_mul (7396 : ℝ)).sub
    ((hasDerivAt_pow 87 t).const_mul (7744 : ℝ))).sub
    ((hasDerivAt_pow 44 t).const_mul (348 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1936 : ℝ))) |>.add_const 1849 using 1 <;>
    norm_num <;> ring

lemma capNormFortyFourSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    650848 * t ^ 87 - 673728 * t ^ 86 - 15312 * t ^ 43 - 1936 < 0 := by
  have hpow : t ^ 87 ≤ t ^ 86 := by
    rw [show 87 = 86 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 86]
  have h41 := pow_nonneg ht0 43
  have h82 := pow_nonneg ht0 86
  nlinarith

lemma strictAntiOn_capNormFortyFourSign :
    StrictAntiOn capNormFortyFourSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyFourSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyFourSign t).deriv]
    exact capNormFortyFourSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyFourSign_endpoint_neg :
    capNormFortyFourSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortyFourSign]

lemma hasDerivAt_capNormFortyFour {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyFour
      (2 * t ^ 42 * capNormFortyFourSign t /
        ((1 + 2 * t ^ 44) ^ 2 * (1 + 2 * t ^ 43) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 44) (88 * t ^ 43) t := by
    convert ((hasDerivAt_pow 44 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 43) (86 * t ^ 42) t := by
    convert ((hasDerivAt_pow 43 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 44 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 43 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (44 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (43 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyFour
  refine h.congr_deriv ?_
  unfold capNormFortyFourSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyFour_Icc :
    StrictAntiOn capNormFortyFour (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyFour (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyFour ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortyFourSign t < 0 :=
      (strictAntiOn_capNormFortyFourSign hleft hmem ht.1).trans
        capNormFortyFourSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 44 := by positivity
    have hB : 0 < 1 + 2 * t ^ 43 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 42) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyFour_endpoint_le_complementCap :
    capNormFortyFour (100 / 106 : ℝ) ≤ 1163 / 1000 := by
  norm_num [capNormFortyFour]

lemma capNormFortyFour_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyFour t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 44 := by positivity
  have hB : 0 < 1 + 2 * t ^ 43 := by positivity
  have hg : capNormFortyFour t =
      (1 + 88 * t ^ 43 - 86 * t ^ 44) /
        ((1 + 2 * t ^ 44) * (1 + 2 * t ^ 43)) := by
    unfold capNormFortyFour
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 44 * t - 43 + 2 * t ^ 44 := by
    nlinarith [pow_nonneg ht0 44]
  have hfactor : (1 + 2 * t ^ 44) * (1 + 2 * t ^ 43) -
      (1 + 88 * t ^ 43 - 86 * t ^ 44) =
      2 * t ^ 43 * (44 * t - 43 + 2 * t ^ 44) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 44) * (1 + 2 * t ^ 43) -
      (1 + 88 * t ^ 43 - 86 * t ^ 44) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyFour_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortyFour t ≤ 1163 / 1000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyFour_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyFour_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyFour_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163 / 1000)


lemma one_le_fortyFourPos : 1 ≤ fortyFourPos := by
  norm_num [fortyFourPos, fortyFourCap, maximumUpperFortyFour]

lemma complementCap_le_fortyFourPos : 1163 / 1000 ≤ fortyFourPos := by
  norm_num [fortyFourPos, fortyFourCap, maximumUpperFortyFour]

lemma one_add_negFortyFour_le_fortyFourPos : 1 + 17 / 125 ≤ fortyFourPos := by
  norm_num [fortyFourPos, fortyFourCap, maximumUpperFortyFour]

lemma capNormFortyFour_le_fortyFourPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyFour t ≤ fortyFourPos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyFour 0 = 1 := by norm_num [capNormFortyFour]
      rw [h0]
      exact one_le_fortyFourPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyFour_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortyFour (1 / t) ≤ fFortyFour r₀ := hmax hmem
      rw [fFortyFour_inv_eq_capNormFortyFour htpos] at hle
      have hup' : fFortyFour r₀ ≤ fortyFourCap := by simpa [fortyFourCap] using hup
      dsimp [fortyFourPos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyFour_le_complementCap hlarge).trans complementCap_le_fortyFourPos


lemma power_mean_fortyFour_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 43 + v ^ 43) ^ 44 ≤ 2 * (u ^ 44 + v ^ 44) ^ 43 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 43, v ^ 43]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (44 : ℝ) / 43) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 43) ^ ((44 : ℝ) / 43) = u ^ 44 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 43) ^ ((44 : ℝ) / 43) = v ^ 44 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 43 + 1 / 2 * v ^ 43
  let B : ℝ := 1 / 2 * u ^ 44 + 1 / 2 * v ^ 44
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((44 : ℝ) / 43) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 43
  have hleft : (A ^ ((44 : ℝ) / 43)) ^ (43 : ℕ) = A ^ (44 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 43 + 1 / 2 * v ^ 43 = (u ^ 43 + v ^ 43) / 2 by ring,
    show 1 / 2 * u ^ 44 + 1 / 2 * v ^ 44 = (u ^ 44 + v ^ 44) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyFour_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 44 q a =
      44 / (∑ b ∈ t, (q a / q b) ^ 44) -
        43 / (∑ b ∈ t, (q a / q b) ^ 43) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-43 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-44 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 43 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 44 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-43 : ℝ) = ((q b) ^ 43)⁻¹ := by
    rw [show (-43 : ℝ) = -((43 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-44 : ℝ) = ((q b) ^ 44)⁻¹ := by
    rw [show (-44 : ℝ) = -((44 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 43) =
      q a ^ 43 * ∑ b ∈ t, q b ^ (-43 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 43) = ∑ b ∈ t, q a ^ 43 * ((q b) ^ 43)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 43 * ∑ b ∈ t, ((q b) ^ 43)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 43 * ∑ b ∈ t, q b ^ (-43 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 44) =
      q a ^ 44 * ∑ b ∈ t, q b ^ (-44 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 44) = ∑ b ∈ t, q a ^ 44 * ((q b) ^ 44)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 44 * ∑ b ∈ t, ((q b) ^ 44)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 44 * ∑ b ∈ t, q b ^ (-44 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-four coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyFour_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 44 q a =
      44 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44) -
        43 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 43) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 43) =
          (q a / q a) ^ 43 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 43) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 44) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 44) =
          (q a / q a) ^ 44 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 44) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyFour_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-four coefficient on at most three actions is at most
`fortyFourPos`. -/
lemma menuCoeff_fortyFour_le_fortyFourPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 44 q a ≤ fortyFourPos := by
  classical
  rw [menuCoeff_fortyFour_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyFour] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 43) (c := fortyFourPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyFour_two hu hv)
      (fun u hu => by simpa [capNormFortyFour] using capNormFortyFour_le_fortyFourPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_n_div_sum_neg_succ {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-43 : ℝ)) / (∑ a ∈ t, q a ^ (-44 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-44 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-44 : ℝ) ≤ q a ^ (-43 : ℝ) := by
    intro a ha
    rw [show (-43 : ℝ) = 1 + (-44) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyFour_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 44 q a =
      (q a ^ (-44 : ℝ) / (∑ b ∈ t, q b ^ (-44 : ℝ))) *
        (44 - 43 * q a / ((∑ b ∈ t, q b ^ (-43 : ℝ)) /
          (∑ b ∈ t, q b ^ (-44 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-43 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-44 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-43 : ℝ) = q a * q a ^ (-44 : ℝ) := by
    rw [show (-43 : ℝ) = 1 + (-44) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (44/43)^2`. -/
lemma bernoulliFortyFour_left_identity (x : ℝ) :
    (43 / 44 : ℝ) ^ 87 * ((44 / 43 : ℝ) ^ 2) ^ 44 *
      (1 + 44 * (x / ((44 / 43 : ℝ) ^ 2) - 1)) = 43 * x - 44 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyFour_right_identity (x : ℝ) :
    (43 / 44 : ℝ) ^ 87 * ((44 / 43 : ℝ) ^ 2) ^ 44 *
      (x / ((44 / 43 : ℝ) ^ 2)) ^ 44 =
    (43 / 44 : ℝ) ^ 87 * x ^ 44 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyFour_mul_le {x : ℝ} (hx : 44 / 43 ≤ x) :
    x ^ (-44 : ℝ) * (43 * x - 44) ≤ (43 / 44 : ℝ) ^ 87 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-44 : ℝ) = (x ^ (44 : ℕ))⁻¹ := by
    rw [show (-44 : ℝ) = -((44 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (44 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((44 / 43 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((44 / 43 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 44
  have hM : 0 ≤ (43 / 44 : ℝ) ^ 87 * ((44 / 43 : ℝ) ^ 2) ^ 44 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyFour_left_identity, bernoulliFortyFour_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyFour_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 44 q a ≤ (43 / 44) ^ 87 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-43 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-44 : ℝ)
  let μ : ℝ := Z₁₀ / Z₁₁
  let x : ℝ := q a / q a₀
  have hZ₁₀ : 0 < Z₁₀ := by
    dsimp [Z₁₀]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < Z₁₁ := by
    dsimp [Z₁₁]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₁₀ hZ₁₁
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact min_le_sum_neg_n_div_sum_neg_succ ht hq hmin
  have hZ₁₁min : q a₀ ^ (-44 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 44 q a =
      (q a ^ (-44 : ℝ) / Z₁₁) * (44 - 43 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyFour_eq_ratio ht hq ha
  have hM : 0 ≤ (43 / 44 : ℝ) ^ 87 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 44 q a
  · linarith
  have hcneg : menuCoeff t 44 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-44 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 44 - 43 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-44 : ℝ) / Z₁₁) * (44 - 43 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (44 : ℝ) / 43 < q a / μ := by
    have h1 : 44 < (43 * q a) / μ := by linarith [hbracket]
    have h2 : 44 * μ < 43 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 44 / 43 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-44 : ℝ) = q a₀ ^ (-44 : ℝ) * x ^ (-44 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-44 : ℝ) / Z₁₁ ≤ x ^ (-44 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-44 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 43 * q a / q a₀ - 44 = 43 * x - 44 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-44 : ℝ) / Z₁₁) * (44 - 43 * q a / μ)) =
        (q a ^ (-44 : ℝ) / Z₁₁) * (43 * q a / μ - 44) := by ring
    _ ≤ (q a ^ (-44 : ℝ) / Z₁₁) * (43 * q a / q a₀ - 44) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 43 * q a / μ = 43 * (q a / μ) := by ring
      have h2q0 : 43 * q a / q a₀ = 43 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-44 : ℝ) / Z₁₁) * (43 * x - 44) := by rw [hfactor]
    _ ≤ x ^ (-44 : ℝ) * (43 * x - 44) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (43 / 44) ^ 87 := rpow_neg_fortyFour_mul_le hx

lemma neg_fortyFour_constant_le_17_125 : (43 / 44 : ℝ) ^ 87 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyFour_le_fortyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 44 q a|) ≤ fortyFourCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyFourPos - 1 = fortyFourCap := by
    dsimp [fortyFourPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 44 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyFourPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyFour_le_fortyFourPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyFour_le ht hq ha₀ hmin ha).trans
      neg_fortyFour_constant_le_17_125)
    one_le_fortyFourPos one_add_negFortyFour_le_fortyFourPos

lemma menuMeanBound_fin_three_fortyFour_fortyFourCap :
    MenuMeanBound (Fin 3) 3 44 fortyFourCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyFour_le_fortyFourCap ht hcard hq

lemma universalMenuBound_three_fortyFour_fortyFourCap :
    UniversalMenuBound 3 44 fortyFourCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyFour_le_fortyFourCap ht hcard hq

lemma sharpMenuConstant_three_fortyFour_le_fortyFourCap :
    sharpMenuConstant 3 44 ≤ fortyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyFour_fortyFourCap

noncomputable def fortyFourRationalWitnessValue : ℝ := fFortyFour maximizerUpperFortyFour

lemma sum_abs_menuCoeff_fortyFour_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 44
      (witnessQ maximizerUpperFortyFour) a|) = fortyFourRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyFour_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyFour] : 106 / 100 ≤ maximizerUpperFortyFour)]
  rfl

lemma fortyFourRationalWitnessValue_le_sharpMenuConstant :
    fortyFourRationalWitnessValue ≤ sharpMenuConstant 3 44 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 44) (c := fortyFourRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyFour)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyFour]) i)
    sum_abs_menuCoeff_fortyFour_twoLevel_maximizerUpper

lemma fortyFourWitnessValue_le_fortyFourRationalWitnessValue :
    fortyFourWitnessValue ≤ fortyFourRationalWitnessValue := by
  norm_num [fortyFourWitnessValue, maximumLowerFortyFour, fortyFourRationalWitnessValue,
    fFortyFour, fFortyFourNum, fFortyFourDen, maximizerUpperFortyFour]

lemma fortyFourWitnessValue_le_sharpMenuConstant :
    fortyFourWitnessValue ≤ sharpMenuConstant 3 44 :=
  fortyFourWitnessValue_le_fortyFourRationalWitnessValue.trans
    fortyFourRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyFour_bracket_fortyFourCap :
    fortyFourWitnessValue ≤ sharpMenuConstant 3 44 ∧
      sharpMenuConstant 3 44 ≤ fortyFourCap :=
  ⟨fortyFourWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyFour_le_fortyFourCap⟩

lemma fortyFourCap_bracket_width :
    fortyFourCap - fortyFourWitnessValue =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [fortyFourCap, fortyFourWitnessValue, maximumUpperFortyFour, maximumLowerFortyFour]

lemma fortyFourCap_eq_explicit :
    fortyFourCap = 13272844555972116820678098117352826734417 / 10000000000000000000000000000000000000000 := by
  rfl

lemma fortyFourPos_eq_explicit :
    fortyFourPos = 23272844555972116820678098117352826734417 / 20000000000000000000000000000000000000000 := by
  norm_num [fortyFourPos, fortyFourCap, maximumUpperFortyFour]

lemma fortyFourCap_lt_four_thirds : fortyFourCap < 4 / 3 := by
  norm_num [fortyFourCap, maximumUpperFortyFour]

lemma sharpMenuConstant_three_fortyFour_lt_four_thirds :
    sharpMenuConstant 3 44 < 4 / 3 :=
  sharpMenuConstant_three_fortyFour_le_fortyFourCap.trans_lt fortyFourCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyFour_explicit :
    MenuMeanBound (Fin 3) 3 44
      (13272844555972116820678098117352826734417 / 10000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyFour_le_fortyFourCap (A := Fin 3) ht hcard hq
  norm_num [fortyFourCap, maximumUpperFortyFour] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyFour_bracket_explicit :
    (13272844555972116820678098117352826734416 / 10000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 44 ∧
      sharpMenuConstant 3 44 ≤
        13272844555972116820678098117352826734417 / 10000000000000000000000000000000000000000 := by
  simpa only [fortyFourWitnessValue, fortyFourCap, maximumLowerFortyFour, maximumUpperFortyFour] using
    sharpMenuConstant_three_fortyFour_bracket_fortyFourCap

end SafeAgents.Rough.Cap4.ThreeActionFortyFourM8Precision40

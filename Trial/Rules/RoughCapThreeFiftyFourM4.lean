import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty-four: two-level scalar classification

The critical point is approximately
`1.050872971228195726394933956349562472995658901571091316537734766241659749204628908870921894427036258525552792`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^57`, strictly below `1/10^56`.  The negative
coefficient bound is certified by `(53/54)^107 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`1327299546721848938705572317455783315678056986946222308653/1000000000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyFourNum (r : ℝ) : ℝ :=
  r ^ 107 + 214 * r ^ 54 - 214 * r ^ 53 - 4

noncomputable def fFiftyFourDen (r : ℝ) : ℝ := (r ^ 54 + 2) * (r ^ 53 + 2)

noncomputable def fFiftyFour (r : ℝ) : ℝ := fFiftyFourNum r / fFiftyFourDen r

noncomputable def critFiftyFour (r : ℝ) : ℝ :=
  2809 * r ^ 108 - 2916 * r ^ 107 - 428 * r ^ 54 - 11664 * r + 11236

noncomputable def critFiftyFourDeriv (r : ℝ) : ℝ :=
  303372 * r ^ 107 - 312012 * r ^ 106 - 23112 * r ^ 53 - 11664

noncomputable def capNormFiftyFour (t : ℝ) : ℝ :=
  54 / (1 + 2 * t ^ 54) - 53 / (1 + 2 * t ^ 53)

lemma menuCoeff_fiftyFour_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 54 (witnessQ r) a =
      if a = 0 then
        r ^ 53 * (r ^ 54 + 108 * r - 106) / ((r ^ 54 + 2) * (r ^ 53 + 2))
      else
        (-53 * r ^ 54 + 54 * r ^ 53 + 2) / ((r ^ 54 + 2) * (r ^ 53 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyFourDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFiftyFourDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 53 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 53).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 53)
  have hlin : (6528 : ℝ) ≤ 303372 * r - 312012 := by linarith
  have hp0 : 0 ≤ r ^ 53 := pow_nonneg hr0 53
  have hp2 : 0 ≤ (r ^ 53) ^ 2 := sq_nonneg _
  have hstep1 : (6528 : ℝ) * (r ^ 53) ^ 2 ≤
      (303372 * r - 312012) * (r ^ 53) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (12 : ℝ) * r ^ 53 ≤ (r ^ 53) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h50 hp0
  have hstep2 : (6528 * 12 : ℝ) * r ^ 53 ≤ (6528 : ℝ) * (r ^ 53) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyFourDeriv r =
      (303372 * r - 312012) * (r ^ 53) ^ 2 - 23112 * r ^ 53 - 11664 := by
    unfold critFiftyFourDeriv
    ring
  have hlow : (55224 : ℝ) * r ^ 53 - 11664 ≤ critFiftyFourDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h50]


lemma fiftyFour_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -53 * r ^ 54 + 54 * r ^ 53 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 53 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 53).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 53)
  have hlin : (1 : ℝ) ≤ 53 * r - 54 := by linarith
  have hprod : (12 : ℝ) * 1 ≤ r ^ 53 * (53 * r - 54) :=
    mul_le_mul h50 hlin (by norm_num) (pow_nonneg hrpos.le 53)
  have hfactor : -53 * r ^ 54 + 54 * r ^ 53 + 2 =
      2 - r ^ 53 * (53 * r - 54) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyFourDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyFourDen r := by
  unfold fFiftyFourDen
  positivity

lemma fFiftyFour_inv_eq_capNormFiftyFour {t : ℝ} (ht : 0 < t) :
    fFiftyFour (1 / t) = 2 * capNormFiftyFour t - 1 := by
  unfold fFiftyFour fFiftyFourNum fFiftyFourDen capNormFiftyFour
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-fiftyFour absolute coefficient sum is `fFiftyFour`. -/
lemma sum_abs_menuCoeff_fiftyFour_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 54
      (witnessQ r) a|) = fFiftyFour r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 54 + 2) * (r ^ 53 + 2) := by positivity
  have hc0num : 0 < r ^ 53 * (r ^ 54 + 108 * r - 106) := by
    apply mul_pos (pow_pos hrpos 53)
    nlinarith [pow_pos hrpos 54, hr]
  have hc0 : 0 < r ^ 53 * (r ^ 54 + 108 * r - 106) /
      ((r ^ 54 + 2) * (r ^ 53 + 2)) := div_pos hc0num hD
  have hcrnum : -53 * r ^ 54 + 54 * r ^ 53 + 2 < 0 :=
    fiftyFour_negative_numerator_neg hr
  have hcr : (-(53 * r ^ 54) + 54 * r ^ 53 + 2) /
      ((r ^ 54 + 2) * (r ^ 53 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fiftyFour_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFiftyFour fFiftyFourNum fFiftyFourDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyFourNum (r : ℝ) :
    HasDerivAt fFiftyFourNum (107 * r ^ 106 + 11556 * r ^ 53 - 11342 * r ^ 52) r := by
  unfold fFiftyFourNum
  convert (((hasDerivAt_pow 107 r).add ((hasDerivAt_pow 54 r).const_mul (214 : ℝ))).sub
    ((hasDerivAt_pow 53 r).const_mul (214 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFiftyFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFiftyFour
      (-4 * r ^ 52 * critFiftyFour r / ((r ^ 54 + 2) ^ 2 * (r ^ 53 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyFourNum (107 * r ^ 106 + 11556 * r ^ 53 - 11342 * r ^ 52) r :=
    hasDerivAt_fFiftyFourNum r
  have hD : HasDerivAt fFiftyFourDen
      ((54 * r ^ 53) * (r ^ 53 + 2) + (r ^ 54 + 2) * (53 * r ^ 52)) r := by
    unfold fFiftyFourDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 54 + 2) (54 * r ^ 53) r := by
      simpa using (hasDerivAt_pow 54 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 53 + 2) (53 * r ^ 52) r := by
      simpa using (hasDerivAt_pow 53 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyFourDen r ≠ 0 := (fFiftyFourDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFiftyFour
  refine h.congr_deriv ?_
  unfold critFiftyFour fFiftyFourNum fFiftyFourDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFiftyFour (r : ℝ) :
    HasDerivAt critFiftyFour (critFiftyFourDeriv r) r := by
  unfold critFiftyFour critFiftyFourDeriv
  convert (((((hasDerivAt_pow 108 r).const_mul (2809 : ℝ)).sub
    ((hasDerivAt_pow 107 r).const_mul (2916 : ℝ))).sub
    ((hasDerivAt_pow 54 r).const_mul (428 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (11664 : ℝ))) |>.add_const 11236 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFiftyFour : StrictMonoOn critFiftyFour (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFiftyFour r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFiftyFour r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFiftyFourDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFiftyFour : ℝ :=
  1050872971228195726394933956349562472995658901571091316537734 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFiftyFour : ℝ :=
  1050872971228195726394933956349562472995658901571091316537735 / 1000000000000000000000000000000000000000000000000000000000000

lemma cutoff_lt_maximizerLowerFiftyFour : (21 / 20 : ℝ) < maximizerLowerFiftyFour := by
  norm_num [maximizerLowerFiftyFour]

lemma maximizerFiftyFour_interval_width :
    maximizerUpperFiftyFour - maximizerLowerFiftyFour =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiftyFour, maximizerLowerFiftyFour]

lemma maximizerUpperFiftyFour_lt_53_50 :
    maximizerUpperFiftyFour < 54 / 50 := by
  norm_num [maximizerUpperFiftyFour]

lemma critFiftyFour_lower_neg : critFiftyFour maximizerLowerFiftyFour < 0 := by
  norm_num [critFiftyFour, maximizerLowerFiftyFour]

lemma critFiftyFour_upper_pos : 0 < critFiftyFour maximizerUpperFiftyFour := by
  norm_num [critFiftyFour, maximizerUpperFiftyFour]

lemma exists_critFiftyFour_root :
    ∃ r ∈ Ioo maximizerLowerFiftyFour maximizerUpperFiftyFour, critFiftyFour r = 0 := by
  have hcont : ContinuousOn critFiftyFour
      (Icc maximizerLowerFiftyFour maximizerUpperFiftyFour) := by
    unfold critFiftyFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiftyFour maximizerLowerFiftyFour)
      (critFiftyFour maximizerUpperFiftyFour) := by
    constructor
    · exact critFiftyFour_lower_neg.le
    · exact critFiftyFour_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFiftyFour, maximizerUpperFiftyFour] :
      maximizerLowerFiftyFour ≤ maximizerUpperFiftyFour) hcont hzero
  have hrlow : r ≠ maximizerLowerFiftyFour := by
    intro h
    subst r
    exact (ne_of_lt critFiftyFour_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFiftyFour := by
    intro h
    subst r
    exact (ne_of_gt critFiftyFour_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFiftyFour_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyFour r₀ = 0) : critFiftyFour r < 0 := by
  have hlt := strictMonoOn_critFiftyFour hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFiftyFour_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyFour r₀ = 0) : 0 < critFiftyFour r := by
  have hlt := strictMonoOn_critFiftyFour hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFiftyFour_Ici : ContinuousOn fFiftyFour (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFiftyFour (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFiftyFour_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyFour r₀ = 0) : 0 < deriv fFiftyFour r := by
  rw [(hasDerivAt_fFiftyFour (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyFour_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 52 * critFiftyFour r := by
    have hpos : 0 < (4 * r ^ 52) * (-critFiftyFour r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFiftyFour_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyFour r₀ = 0) : deriv fFiftyFour r < 0 := by
  rw [(hasDerivAt_fFiftyFour (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyFour_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 52 * critFiftyFour r < 0 := by
    have hpos : 0 < (4 * r ^ 52) * critFiftyFour r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFiftyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyFour maximizerUpperFiftyFour,
      critFiftyFour r₀ = 0 ∧
      IsMaxOn fFiftyFour (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyFour r < fFiftyFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyFour_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFiftyFour := by
      norm_num [maximizerLowerFiftyFour]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFiftyFour (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFiftyFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFiftyFour_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFiftyFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFiftyFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFiftyFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (21 / 20 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFiftyFourNum (r : ℝ) : ℝ :=
  107 * r ^ 54 + 11556 * r - 11342

noncomputable def criticalValueFiftyFourDen (r : ℝ) : ℝ :=
  107 * r ^ 54 + 108 * r + 106

noncomputable def criticalValueFiftyFour (r : ℝ) : ℝ :=
  criticalValueFiftyFourNum r / criticalValueFiftyFourDen r

lemma criticalValueFiftyFourDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyFourDen r := by
  unfold criticalValueFiftyFourDen
  positivity

lemma fFiftyFour_eq_criticalValueFiftyFour_of_critFiftyFour_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiftyFour r = 0) : fFiftyFour r = criticalValueFiftyFour r := by
  have hD : 0 < fFiftyFourDen r := fFiftyFourDen_pos hr
  have hB : 0 < criticalValueFiftyFourDen r := criticalValueFiftyFourDen_pos hr.le
  change fFiftyFourNum r / fFiftyFourDen r = criticalValueFiftyFourNum r / criticalValueFiftyFourDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyFourNum r * criticalValueFiftyFourDen r -
      criticalValueFiftyFourNum r * fFiftyFourDen r = 4 * critFiftyFour r := by
    unfold fFiftyFourNum fFiftyFourDen criticalValueFiftyFourNum criticalValueFiftyFourDen critFiftyFour
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyFourNum (r : ℝ) :
    HasDerivAt criticalValueFiftyFourNum (5778 * r ^ 53 + 11556) r := by
  unfold criticalValueFiftyFourNum
  convert (((hasDerivAt_pow 54 r).const_mul (107 : ℝ)).add
    ((hasDerivAt_id r).const_mul (11556 : ℝ))) |>.sub_const 11342 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyFourDen (r : ℝ) :
    HasDerivAt criticalValueFiftyFourDen (5778 * r ^ 53 + 108) r := by
  unfold criticalValueFiftyFourDen
  convert (((hasDerivAt_pow 54 r).const_mul (107 : ℝ)).add
    ((hasDerivAt_id r).const_mul (108 : ℝ))) |>.add_const 106 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyFour {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFiftyFour
      (1224936 * (-53 * r ^ 54 + 54 * r ^ 53 + 2) / (criticalValueFiftyFourDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyFourNum (5778 * r ^ 53 + 11556) r :=
    hasDerivAt_criticalValueFiftyFourNum r
  have hD : HasDerivAt criticalValueFiftyFourDen (5778 * r ^ 53 + 108) r :=
    hasDerivAt_criticalValueFiftyFourDen r
  have hne : criticalValueFiftyFourDen r ≠ 0 := (criticalValueFiftyFourDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFiftyFour
  refine h.congr_deriv ?_
  have hB : 0 < 107 * r ^ 54 + 108 * r + 106 := by positivity
  unfold criticalValueFiftyFourNum criticalValueFiftyFourDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFiftyFour :
    StrictAntiOn criticalValueFiftyFour (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFiftyFour (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFiftyFour hr0).deriv]
    have hnum : 1224936 * (-53 * r ^ 54 + 54 * r ^ 53 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fiftyFour_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyFourDen_pos hr0))


noncomputable def maximumLowerFiftyFour : ℝ :=
  1327299546721848938705572317455783315678056986946222308652 / 1000000000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFiftyFour : ℝ :=
  1327299546721848938705572317455783315678056986946222308653 / 1000000000000000000000000000000000000000000000000000000000
noncomputable def fiftyFourWitnessValue : ℝ :=
  1327299546721848938705572317455783315678056986946222308652 / 1000000000000000000000000000000000000000000000000000000000
noncomputable def fiftyFourCap : ℝ := maximumUpperFiftyFour
noncomputable def fiftyFourPos : ℝ := (fiftyFourCap + 1) / 2

lemma maximumLowerFiftyFour_le_criticalValueFiftyFour_upper :
    maximumLowerFiftyFour ≤ criticalValueFiftyFour maximizerUpperFiftyFour := by
  norm_num [maximumLowerFiftyFour, criticalValueFiftyFour, criticalValueFiftyFourNum,
    criticalValueFiftyFourDen, maximizerUpperFiftyFour]

lemma criticalValueFiftyFour_lower_le_maximumUpperFiftyFour :
    criticalValueFiftyFour maximizerLowerFiftyFour ≤ maximumUpperFiftyFour := by
  norm_num [maximumUpperFiftyFour, criticalValueFiftyFour, criticalValueFiftyFourNum,
    criticalValueFiftyFourDen, maximizerLowerFiftyFour]

lemma fFiftyFour_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFiftyFour maximizerUpperFiftyFour)
    (hroot : critFiftyFour r₀ = 0) :
    maximumLowerFiftyFour ≤ fFiftyFour r₀ ∧ fFiftyFour r₀ ≤ maximumUpperFiftyFour := by
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyFour := by
    norm_num [maximizerLowerFiftyFour]
  have hUdom : 21 / 20 ≤ maximizerUpperFiftyFour := by
    norm_num [maximizerUpperFiftyFour]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFiftyFour_eq_criticalValueFiftyFour_of_critFiftyFour_eq_zero hrpos hroot
  have hlower : criticalValueFiftyFour maximizerUpperFiftyFour ≤ fFiftyFour r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyFour hrdom hUdom hr₀.2).le
  have hupper : fFiftyFour r₀ ≤ criticalValueFiftyFour maximizerLowerFiftyFour := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyFour hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFiftyFour_le_criticalValueFiftyFour_upper.trans hlower,
    hupper.trans criticalValueFiftyFour_lower_le_maximumUpperFiftyFour⟩

theorem exists_twoLevelFiftyFour_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyFour maximizerUpperFiftyFour,
      critFiftyFour r₀ = 0 ∧
      IsMaxOn fFiftyFour (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyFour r < fFiftyFour r₀) ∧
      maximumLowerFiftyFour ≤ fFiftyFour r₀ ∧ fFiftyFour r₀ ≤ maximumUpperFiftyFour := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFiftyFour_unique_maximizer
  have hbounds := fFiftyFour_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFiftyFour_value_width :
    maximumUpperFiftyFour - maximumLowerFiftyFour =
      1 / 1000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFiftyFour, maximumLowerFiftyFour]

lemma fFiftyFour_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFiftyFour r ≤ sharpMenuConstant 3 54 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 54) (c := fFiftyFour r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fiftyFour_twoLevel_of_cutoff_le hr)

lemma maximumLowerFiftyFour_le_sharpMenuConstant :
    maximumLowerFiftyFour ≤ sharpMenuConstant 3 54 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyFour_root
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyFour := by
    norm_num [maximizerLowerFiftyFour]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFiftyFour_maximizer_value_bounds hr₀ hroot).1.trans
    (fFiftyFour_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftyFourSign (t : ℝ) : ℝ :=
  11236 * t ^ 108 - 11664 * t ^ 107 - 428 * t ^ 54 - 2916 * t + 2809

lemma hasDerivAt_capNormFiftyFourSign (t : ℝ) :
    HasDerivAt capNormFiftyFourSign
      (1213488 * t ^ 107 - 1248048 * t ^ 106 - 23112 * t ^ 53 - 2916) t := by
  unfold capNormFiftyFourSign
  convert (((((hasDerivAt_pow 108 t).const_mul (11236 : ℝ)).sub
    ((hasDerivAt_pow 107 t).const_mul (11664 : ℝ))).sub
    ((hasDerivAt_pow 54 t).const_mul (428 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2916 : ℝ))) |>.add_const 2809 using 1 <;>
    norm_num <;> ring

lemma capNormFiftyFourSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1213488 * t ^ 107 - 1248048 * t ^ 106 - 23112 * t ^ 53 - 2916 < 0 := by
  have hpow : t ^ 107 ≤ t ^ 106 := by
    rw [show 107 = 106 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 106]
  have h50 := pow_nonneg ht0 53
  have h100 := pow_nonneg ht0 106
  nlinarith

lemma strictAntiOn_capNormFiftyFourSign :
    StrictAntiOn capNormFiftyFourSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyFourSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftyFourSign t).deriv]
    exact capNormFiftyFourSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftyFourSign_endpoint_neg :
    capNormFiftyFourSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFiftyFourSign]

lemma hasDerivAt_capNormFiftyFour {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFiftyFour
      (2 * t ^ 52 * capNormFiftyFourSign t /
        ((1 + 2 * t ^ 54) ^ 2 * (1 + 2 * t ^ 53) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 54) (108 * t ^ 53) t := by
    convert ((hasDerivAt_pow 54 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 53) (106 * t ^ 52) t := by
    convert ((hasDerivAt_pow 53 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 54 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 53 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (54 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (53 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFiftyFour
  refine h.congr_deriv ?_
  unfold capNormFiftyFourSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFiftyFour_Icc :
    StrictAntiOn capNormFiftyFour (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyFour (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFiftyFour ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFiftyFourSign t < 0 :=
      (strictAntiOn_capNormFiftyFourSign hleft hmem ht.1).trans
        capNormFiftyFourSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 54 := by positivity
    have hB : 0 < 1 + 2 * t ^ 53 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 52) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFiftyFour_endpoint_le_complementCap :
    capNormFiftyFour (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFiftyFour]

lemma capNormFiftyFour_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFiftyFour t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 54 := by positivity
  have hB : 0 < 1 + 2 * t ^ 53 := by positivity
  have hg : capNormFiftyFour t =
      (1 + 108 * t ^ 53 - 106 * t ^ 54) /
        ((1 + 2 * t ^ 54) * (1 + 2 * t ^ 53)) := by
    unfold capNormFiftyFour
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 54 + 54 * t - 53 := by
    nlinarith [pow_nonneg ht0 54]
  have hfactor : (1 + 2 * t ^ 54) * (1 + 2 * t ^ 53) -
      (1 + 108 * t ^ 53 - 106 * t ^ 54) =
      2 * t ^ 53 * (2 * t ^ 54 + 54 * t - 53) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 54) * (1 + 2 * t ^ 53) -
      (1 + 108 * t ^ 53 - 106 * t ^ 54) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFiftyFour_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFiftyFour t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFiftyFour_Icc.antitoneOn hleft hmem ht).trans
      capNormFiftyFour_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFiftyFour_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyFourPos : 1 ≤ fiftyFourPos := by
  norm_num [fiftyFourPos, fiftyFourCap, maximumUpperFiftyFour]

lemma complementCap_le_fiftyFourPos : 2909 / 2500 ≤ fiftyFourPos := by
  norm_num [fiftyFourPos, fiftyFourCap, maximumUpperFiftyFour]

lemma one_add_negFiftyFour_le_fiftyFourPos : 1 + 17 / 125 ≤ fiftyFourPos := by
  norm_num [fiftyFourPos, fiftyFourCap, maximumUpperFiftyFour]

lemma capNormFiftyFour_le_fiftyFourPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFiftyFour t ≤ fiftyFourPos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFiftyFour 0 = 1 := by norm_num [capNormFiftyFour]
      rw [h0]
      exact one_le_fiftyFourPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFiftyFour_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFiftyFour (1 / t) ≤ fFiftyFour r₀ := hmax hmem
      rw [fFiftyFour_inv_eq_capNormFiftyFour htpos] at hle
      have hup' : fFiftyFour r₀ ≤ fiftyFourCap := by simpa [fiftyFourCap] using hup
      dsimp [fiftyFourPos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFiftyFour_le_complementCap hlarge).trans complementCap_le_fiftyFourPos


lemma power_mean_fiftyFour_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 53 + v ^ 53) ^ 54 ≤ 2 * (u ^ 54 + v ^ 54) ^ 53 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 53, v ^ 53]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (54 : ℝ) / 53) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 53) ^ ((54 : ℝ) / 53) = u ^ 54 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 53) ^ ((54 : ℝ) / 53) = v ^ 54 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 53 + 1 / 2 * v ^ 53
  let B : ℝ := 1 / 2 * u ^ 54 + 1 / 2 * v ^ 54
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((54 : ℝ) / 53) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 53
  have hleft : (A ^ ((54 : ℝ) / 53)) ^ (53 : ℕ) = A ^ (54 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 53 + 1 / 2 * v ^ 53 = (u ^ 53 + v ^ 53) / 2 by ring,
    show 1 / 2 * u ^ 54 + 1 / 2 * v ^ 54 = (u ^ 54 + v ^ 54) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fiftyFour_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 54 q a =
      54 / (∑ b ∈ t, (q a / q b) ^ 54) -
        53 / (∑ b ∈ t, (q a / q b) ^ 53) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-53 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-54 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 53 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 54 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-53 : ℝ) = ((q b) ^ 53)⁻¹ := by
    rw [show (-53 : ℝ) = -((53 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-54 : ℝ) = ((q b) ^ 54)⁻¹ := by
    rw [show (-54 : ℝ) = -((54 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 53) =
      q a ^ 53 * ∑ b ∈ t, q b ^ (-53 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 53) = ∑ b ∈ t, q a ^ 53 * ((q b) ^ 53)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 53 * ∑ b ∈ t, ((q b) ^ 53)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 53 * ∑ b ∈ t, q b ^ (-53 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 54) =
      q a ^ 54 * ∑ b ∈ t, q b ^ (-54 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 54) = ∑ b ∈ t, q a ^ 54 * ((q b) ^ 54)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 54 * ∑ b ∈ t, ((q b) ^ 54)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 54 * ∑ b ∈ t, q b ^ (-54 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fiftyFour coefficient using only the other entries' ratios. -/
lemma menuCoeff_fiftyFour_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 54 q a =
      54 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54) -
        53 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 53) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 53) =
          (q a / q a) ^ 53 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 53) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 53 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 54) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 54) =
          (q a / q a) ^ 54 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 54) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fiftyFour_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fiftyFour coefficient on at most three actions is at most
`fiftyFourPos`. -/
lemma menuCoeff_fiftyFour_le_fiftyFourPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 54 q a ≤ fiftyFourPos := by
  classical
  rw [menuCoeff_fiftyFour_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFiftyFour] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 53) (c := fiftyFourPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fiftyFour_two hu hv)
      (fun u hu => by simpa [capNormFiftyFour] using capNormFiftyFour_le_fiftyFourPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-53 : ℝ)) / (∑ a ∈ t, q a ^ (-54 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-54 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-54 : ℝ) ≤ q a ^ (-53 : ℝ) := by
    intro a ha
    rw [show (-53 : ℝ) = 1 + (-54) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fiftyFour_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 54 q a =
      (q a ^ (-54 : ℝ) / (∑ b ∈ t, q b ^ (-54 : ℝ))) *
        (54 - 53 * q a / ((∑ b ∈ t, q b ^ (-53 : ℝ)) /
          (∑ b ∈ t, q b ^ (-54 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-53 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-54 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-53 : ℝ) = q a * q a ^ (-54 : ℝ) := by
    rw [show (-53 : ℝ) = 1 + (-54) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (54/53)^2`. -/
lemma bernoulliFiftyFour_left_identity (x : ℝ) :
    (53 / 54 : ℝ) ^ 107 * ((54 / 53 : ℝ) ^ 2) ^ 54 *
      (1 + 54 * (x / ((54 / 53 : ℝ) ^ 2) - 1)) = 53 * x - 54 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFiftyFour_right_identity (x : ℝ) :
    (53 / 54 : ℝ) ^ 107 * ((54 / 53 : ℝ) ^ 2) ^ 54 *
      (x / ((54 / 53 : ℝ) ^ 2)) ^ 54 =
    (53 / 54 : ℝ) ^ 107 * x ^ 54 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fiftyFour_mul_le {x : ℝ} (hx : 54 / 53 ≤ x) :
    x ^ (-54 : ℝ) * (53 * x - 54) ≤ (53 / 54 : ℝ) ^ 107 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-54 : ℝ) = (x ^ (54 : ℕ))⁻¹ := by
    rw [show (-54 : ℝ) = -((54 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (54 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((54 / 53 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((54 / 53 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 54
  have hM : 0 ≤ (53 / 54 : ℝ) ^ 107 * ((54 / 53 : ℝ) ^ 2) ^ 54 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFiftyFour_left_identity, bernoulliFiftyFour_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fiftyFour_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 54 q a ≤ (53 / 54) ^ 107 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-53 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-54 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-54 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 54 q a =
      (q a ^ (-54 : ℝ) / Z₁₁) * (54 - 53 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fiftyFour_eq_ratio ht hq ha
  have hM : 0 ≤ (53 / 54 : ℝ) ^ 107 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 54 q a
  · linarith
  have hcneg : menuCoeff t 54 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-54 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 54 - 53 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-54 : ℝ) / Z₁₁) * (54 - 53 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (54 : ℝ) / 53 < q a / μ := by
    have h1 : 54 < (53 * q a) / μ := by linarith [hbracket]
    have h2 : 54 * μ < 53 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 54 / 53 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-54 : ℝ) = q a₀ ^ (-54 : ℝ) * x ^ (-54 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-54 : ℝ) / Z₁₁ ≤ x ^ (-54 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-54 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 53 * q a / q a₀ - 54 = 53 * x - 54 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-54 : ℝ) / Z₁₁) * (54 - 53 * q a / μ)) =
        (q a ^ (-54 : ℝ) / Z₁₁) * (53 * q a / μ - 54) := by ring
    _ ≤ (q a ^ (-54 : ℝ) / Z₁₁) * (53 * q a / q a₀ - 54) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 53 * q a / μ = 53 * (q a / μ) := by ring
      have h2q0 : 53 * q a / q a₀ = 53 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-54 : ℝ) / Z₁₁) * (53 * x - 54) := by rw [hfactor]
    _ ≤ x ^ (-54 : ℝ) * (53 * x - 54) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (53 / 54) ^ 107 := rpow_neg_fiftyFour_mul_le hx

lemma neg_fiftyFour_constant_le_17_125 : (53 / 54 : ℝ) ^ 107 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fiftyFour_le_fiftyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 54 q a|) ≤ fiftyFourCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyFourPos - 1 = fiftyFourCap := by
    dsimp [fiftyFourPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 54 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyFourPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fiftyFour_le_fiftyFourPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fiftyFour_le ht hq ha₀ hmin ha).trans
      neg_fiftyFour_constant_le_17_125)
    one_le_fiftyFourPos one_add_negFiftyFour_le_fiftyFourPos

lemma menuMeanBound_fin_three_fiftyFour_fiftyFourCap :
    MenuMeanBound (Fin 3) 3 54 fiftyFourCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyFour_le_fiftyFourCap ht hcard hq

lemma universalMenuBound_three_fiftyFour_fiftyFourCap :
    UniversalMenuBound 3 54 fiftyFourCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyFour_le_fiftyFourCap ht hcard hq

lemma universalMenuBound_three_fiftyFour_explicit :
    UniversalMenuBound 3 54
      (1327299546721848938705572317455783315678056986946222308653 /
        1000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  simpa [fiftyFourCap, maximumUpperFiftyFour] using
    universalMenuBound_three_fiftyFour_fiftyFourCap

lemma sharpMenuConstant_three_fiftyFour_le_fiftyFourCap :
    sharpMenuConstant 3 54 ≤ fiftyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fiftyFour_fiftyFourCap

noncomputable def fiftyFourRationalWitnessValue : ℝ := fFiftyFour maximizerUpperFiftyFour

lemma sum_abs_menuCoeff_fiftyFour_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 54
      (witnessQ maximizerUpperFiftyFour) a|) = fiftyFourRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fiftyFour_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFiftyFour] : 21 / 20 ≤ maximizerUpperFiftyFour)]
  rfl

lemma fiftyFourRationalWitnessValue_le_sharpMenuConstant :
    fiftyFourRationalWitnessValue ≤ sharpMenuConstant 3 54 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 54) (c := fiftyFourRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFiftyFour)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFiftyFour]) i)
    sum_abs_menuCoeff_fiftyFour_twoLevel_maximizerUpper

lemma fiftyFourWitnessValue_le_fiftyFourRationalWitnessValue :
    fiftyFourWitnessValue ≤ fiftyFourRationalWitnessValue := by
  norm_num [fiftyFourWitnessValue, maximumLowerFiftyFour, fiftyFourRationalWitnessValue,
    fFiftyFour, fFiftyFourNum, fFiftyFourDen, maximizerUpperFiftyFour]

lemma fiftyFourWitnessValue_le_sharpMenuConstant :
    fiftyFourWitnessValue ≤ sharpMenuConstant 3 54 :=
  fiftyFourWitnessValue_le_fiftyFourRationalWitnessValue.trans
    fiftyFourRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fiftyFour_bracket_fiftyFourCap :
    fiftyFourWitnessValue ≤ sharpMenuConstant 3 54 ∧
      sharpMenuConstant 3 54 ≤ fiftyFourCap :=
  ⟨fiftyFourWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fiftyFour_le_fiftyFourCap⟩

lemma fiftyFourCap_bracket_width :
    fiftyFourCap - fiftyFourWitnessValue =
      1 / 1000000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyFourCap, fiftyFourWitnessValue, maximumUpperFiftyFour, maximumLowerFiftyFour]

lemma fiftyFourCap_bracket_width_lt :
    fiftyFourCap - fiftyFourWitnessValue <
      1 / 100000000000000000000000000000000000000000000000000000000 := by
  rw [fiftyFourCap_bracket_width]
  norm_num

lemma fiftyFourCap_eq_explicit :
    fiftyFourCap = 1327299546721848938705572317455783315678056986946222308653 / 1000000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyFourPos_eq_explicit :
    fiftyFourPos = 2327299546721848938705572317455783315678056986946222308653 / 2000000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyFourPos, fiftyFourCap, maximumUpperFiftyFour]

lemma fiftyFourCap_lt_four_thirds : fiftyFourCap < 4 / 3 := by
  norm_num [fiftyFourCap, maximumUpperFiftyFour]

lemma sharpMenuConstant_three_fiftyFour_lt_four_thirds :
    sharpMenuConstant 3 54 < 4 / 3 :=
  sharpMenuConstant_three_fiftyFour_le_fiftyFourCap.trans_lt fiftyFourCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fiftyFour_explicit :
    MenuMeanBound (Fin 3) 3 54
      (1327299546721848938705572317455783315678056986946222308653 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fiftyFour_le_fiftyFourCap (A := Fin 3) ht hcard hq
  norm_num [fiftyFourCap, maximumUpperFiftyFour] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fiftyFour_bracket_explicit :
    (1327299546721848938705572317455783315678056986946222308652 / 1000000000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 54 ∧
      sharpMenuConstant 3 54 ≤
        1327299546721848938705572317455783315678056986946222308653 / 1000000000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyFourWitnessValue, fiftyFourCap, maximumLowerFiftyFour, maximumUpperFiftyFour] using
    sharpMenuConstant_three_fiftyFour_bracket_fiftyFourCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyFourM4

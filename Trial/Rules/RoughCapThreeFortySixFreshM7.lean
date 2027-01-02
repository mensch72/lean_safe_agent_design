import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-six: two-level scalar classification

The critical point is approximately
`1.060082229306441633036096472645168848073014483587460780988021442`,
above the `106/100` cutoff.  We classify the two-level signs on
`[106/100, ∞)`; its reciprocal `100/106` is used for the complementary
normalized-coefficient estimate.  The critical-point interval has width
`1/10^60`, and the packaged rational bracket has width `1/10^40`.
The negative coefficient bound is certified by `(45/46)^91 ≤ 17/125`.
Outside the classified region the normalized coefficient is at most
`116364325/100000000`.  The explicit cap is
`13272882843214926355931516624948101351769/10000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortySixNum (r : ℝ) : ℝ :=
  r ^ 91 + 182 * r ^ 46 - 182 * r ^ 45 - 4

noncomputable def fFortySixDen (r : ℝ) : ℝ := (r ^ 46 + 2) * (r ^ 45 + 2)

noncomputable def fFortySix (r : ℝ) : ℝ := fFortySixNum r / fFortySixDen r

noncomputable def critFortySix (r : ℝ) : ℝ :=
  2025 * r ^ 92 - 2116 * r ^ 91 - 364 * r ^ 46 - 8464 * r + 8100

noncomputable def critFortySixDeriv (r : ℝ) : ℝ :=
  186300 * r ^ 91 - 192556 * r ^ 90 - 16744 * r ^ 45 - 8464

noncomputable def capNormFortySix (t : ℝ) : ℝ :=
  46 / (1 + 2 * t ^ 46) - 45 / (1 + 2 * t ^ 45)

lemma menuCoeff_fortySix_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 46 (witnessQ r) a =
      if a = 0 then
        r ^ 45 * (r ^ 46 + 92 * r - 90) / ((r ^ 46 + 2) * (r ^ 45 + 2))
      else
        (-45 * r ^ 46 + 46 * r ^ 45 + 2) / ((r ^ 46 + 2) * (r ^ 45 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortySixDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortySixDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 45 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 45).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 45)
  have hlin : (3600 : ℝ) ≤ 186300 * r - 192556 := by linarith
  have h82 : (10 : ℝ) * r ^ 45 ≤ r ^ 90 := by
    calc
      (10 : ℝ) * r ^ 45 ≤ r ^ 45 * r ^ 45 :=
        mul_le_mul_of_nonneg_right h41 (pow_nonneg hr0 45)
      _ = r ^ 90 := by ring
  have hmul : (3600 : ℝ) * (10 * r ^ 45) ≤
      (186300 * r - 192556) * r ^ 90 := by
    apply mul_le_mul hlin h82
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 45)
    · linarith
  have hid : (186300 * r - 192556) * r ^ 90 =
      186300 * r ^ 91 - 192556 * r ^ 90 := by ring
  unfold critFortySixDeriv
  rw [← hid]
  nlinarith [h41]


lemma fortySix_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -45 * r ^ 46 + 46 * r ^ 45 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 45 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 45).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 45)
  have hlin : (1 : ℝ) ≤ 45 * r - 46 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 45 * (45 * r - 46) :=
    mul_le_mul h41 hlin (by norm_num) (pow_nonneg hrpos.le 45)
  have hfactor : -45 * r ^ 46 + 46 * r ^ 45 + 2 =
      2 - r ^ 45 * (45 * r - 46) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortySixDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortySixDen r := by
  unfold fFortySixDen
  positivity

lemma fFortySix_inv_eq_capNormFortySix {t : ℝ} (ht : 0 < t) :
    fFortySix (1 / t) = 2 * capNormFortySix t - 1 := by
  unfold fFortySix fFortySixNum fFortySixDen capNormFortySix
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-six absolute coefficient sum is `fFortySix`. -/
lemma sum_abs_menuCoeff_fortySix_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 46
      (witnessQ r) a|) = fFortySix r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 46 + 2) * (r ^ 45 + 2) := by positivity
  have hc0num : 0 < r ^ 45 * (r ^ 46 + 92 * r - 90) := by
    apply mul_pos (pow_pos hrpos 45)
    nlinarith [pow_pos hrpos 46]
  have hc0 : 0 < r ^ 45 * (r ^ 46 + 92 * r - 90) /
      ((r ^ 46 + 2) * (r ^ 45 + 2)) := div_pos hc0num hD
  have hcrnum : -45 * r ^ 46 + 46 * r ^ 45 + 2 < 0 :=
    fortySix_negative_numerator_neg hr
  have hcr : (-(45 * r ^ 46) + 46 * r ^ 45 + 2) /
      ((r ^ 46 + 2) * (r ^ 45 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortySix_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortySix fFortySixNum fFortySixDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortySixNum (r : ℝ) :
    HasDerivAt fFortySixNum (91 * r ^ 90 + 8372 * r ^ 45 - 8190 * r ^ 44) r := by
  unfold fFortySixNum
  convert (((hasDerivAt_pow 91 r).add ((hasDerivAt_pow 46 r).const_mul (182 : ℝ))).sub
    ((hasDerivAt_pow 45 r).const_mul (182 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortySix {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortySix
      (-4 * r ^ 44 * critFortySix r / ((r ^ 46 + 2) ^ 2 * (r ^ 45 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortySixNum (91 * r ^ 90 + 8372 * r ^ 45 - 8190 * r ^ 44) r :=
    hasDerivAt_fFortySixNum r
  have hD : HasDerivAt fFortySixDen
      ((46 * r ^ 45) * (r ^ 45 + 2) + (r ^ 46 + 2) * (45 * r ^ 44)) r := by
    unfold fFortySixDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 46 + 2) (46 * r ^ 45) r := by
      simpa using (hasDerivAt_pow 46 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 45 + 2) (45 * r ^ 44) r := by
      simpa using (hasDerivAt_pow 45 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortySixDen r ≠ 0 := (fFortySixDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortySix
  refine h.congr_deriv ?_
  unfold critFortySix fFortySixNum fFortySixDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortySix (r : ℝ) :
    HasDerivAt critFortySix (critFortySixDeriv r) r := by
  unfold critFortySix critFortySixDeriv
  convert (((((hasDerivAt_pow 92 r).const_mul (2025 : ℝ)).sub
    ((hasDerivAt_pow 91 r).const_mul (2116 : ℝ))).sub
    ((hasDerivAt_pow 46 r).const_mul (364 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (8464 : ℝ))) |>.add_const 8100 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortySix : StrictMonoOn critFortySix (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortySix r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortySix r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortySixDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortySix : ℝ :=
  1060082229306441633036096472645168848073014483587460780988021 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortySix : ℝ :=
  1060082229306441633036096472645168848073014483587460780988022 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortySix_interval_width :
    maximizerUpperFortySix - maximizerLowerFortySix =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortySix, maximizerLowerFortySix]

lemma critFortySix_lower_neg : critFortySix maximizerLowerFortySix < 0 := by
  norm_num [critFortySix, maximizerLowerFortySix]

lemma critFortySix_upper_pos : 0 < critFortySix maximizerUpperFortySix := by
  norm_num [critFortySix, maximizerUpperFortySix]

lemma exists_critFortySix_root :
    ∃ r ∈ Ioo maximizerLowerFortySix maximizerUpperFortySix, critFortySix r = 0 := by
  have hcont : ContinuousOn critFortySix
      (Icc maximizerLowerFortySix maximizerUpperFortySix) := by
    unfold critFortySix
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortySix maximizerLowerFortySix)
      (critFortySix maximizerUpperFortySix) := by
    constructor
    · exact critFortySix_lower_neg.le
    · exact critFortySix_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortySix, maximizerUpperFortySix] :
      maximizerLowerFortySix ≤ maximizerUpperFortySix) hcont hzero
  have hrlow : r ≠ maximizerLowerFortySix := by
    intro h
    subst r
    exact (ne_of_lt critFortySix_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortySix := by
    intro h
    subst r
    exact (ne_of_gt critFortySix_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortySix_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortySix r₀ = 0) : critFortySix r < 0 := by
  have hlt := strictMonoOn_critFortySix hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortySix_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortySix r₀ = 0) : 0 < critFortySix r := by
  have hlt := strictMonoOn_critFortySix hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortySix_Ici : ContinuousOn fFortySix (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortySix (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortySix_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortySix r₀ = 0) : 0 < deriv fFortySix r := by
  rw [(hasDerivAt_fFortySix (by linarith : 0 < r)).deriv]
  have hcrit := critFortySix_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 44 * critFortySix r := by
    have hpos : 0 < (4 * r ^ 44) * (-critFortySix r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortySix_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortySix r₀ = 0) : deriv fFortySix r < 0 := by
  rw [(hasDerivAt_fFortySix (by linarith : 0 < r)).deriv]
  have hcrit := critFortySix_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 44 * critFortySix r < 0 := by
    have hpos : 0 < (4 * r ^ 44) * critFortySix r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortySix_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortySix maximizerUpperFortySix,
      critFortySix r₀ = 0 ∧
      IsMaxOn fFortySix (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortySix r < fFortySix r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortySix_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortySix := by
      norm_num [maximizerLowerFortySix]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortySix (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortySix_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortySix_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortySix (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortySix_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortySix_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortySixNum (r : ℝ) : ℝ :=
  91 * r ^ 46 + 8372 * r - 8190

noncomputable def criticalValueFortySixDen (r : ℝ) : ℝ :=
  91 * r ^ 46 + 92 * r + 90

noncomputable def criticalValueFortySix (r : ℝ) : ℝ :=
  criticalValueFortySixNum r / criticalValueFortySixDen r

lemma criticalValueFortySixDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortySixDen r := by
  unfold criticalValueFortySixDen
  positivity

lemma fFortySix_eq_criticalValueFortySix_of_critFortySix_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortySix r = 0) : fFortySix r = criticalValueFortySix r := by
  have hD : 0 < fFortySixDen r := fFortySixDen_pos hr
  have hB : 0 < criticalValueFortySixDen r := criticalValueFortySixDen_pos hr.le
  change fFortySixNum r / fFortySixDen r = criticalValueFortySixNum r / criticalValueFortySixDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortySixNum r * criticalValueFortySixDen r -
      criticalValueFortySixNum r * fFortySixDen r = 4 * critFortySix r := by
    unfold fFortySixNum fFortySixDen criticalValueFortySixNum criticalValueFortySixDen critFortySix
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortySixNum (r : ℝ) :
    HasDerivAt criticalValueFortySixNum (4186 * r ^ 45 + 8372) r := by
  unfold criticalValueFortySixNum
  convert (((hasDerivAt_pow 46 r).const_mul (91 : ℝ)).add
    ((hasDerivAt_id r).const_mul (8372 : ℝ))) |>.sub_const 8190 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortySixDen (r : ℝ) :
    HasDerivAt criticalValueFortySixDen (4186 * r ^ 45 + 92) r := by
  unfold criticalValueFortySixDen
  convert (((hasDerivAt_pow 46 r).const_mul (91 : ℝ)).add
    ((hasDerivAt_id r).const_mul (92 : ℝ))) |>.add_const 90 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortySix {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortySix
      (753480 * (-45 * r ^ 46 + 46 * r ^ 45 + 2) / (criticalValueFortySixDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortySixNum (4186 * r ^ 45 + 8372) r :=
    hasDerivAt_criticalValueFortySixNum r
  have hD : HasDerivAt criticalValueFortySixDen (4186 * r ^ 45 + 92) r :=
    hasDerivAt_criticalValueFortySixDen r
  have hne : criticalValueFortySixDen r ≠ 0 := (criticalValueFortySixDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortySix
  refine h.congr_deriv ?_
  have hB : 0 < 91 * r ^ 46 + 92 * r + 90 := by positivity
  unfold criticalValueFortySixNum criticalValueFortySixDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortySix :
    StrictAntiOn criticalValueFortySix (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortySix (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortySix hr0).deriv]
    have hnum : 753480 * (-45 * r ^ 46 + 46 * r ^ 45 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortySix_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortySixDen_pos hr0))


noncomputable def maximumLowerFortySix : ℝ :=
  13272882843214926355931516624948101351768 / 10000000000000000000000000000000000000000
noncomputable def maximumUpperFortySix : ℝ :=
  13272882843214926355931516624948101351769 / 10000000000000000000000000000000000000000
noncomputable def fortySixWitnessValue : ℝ :=
  13272882843214926355931516624948101351768 / 10000000000000000000000000000000000000000
noncomputable def fortySixCap : ℝ := maximumUpperFortySix
noncomputable def fortySixPos : ℝ := (fortySixCap + 1) / 2

lemma maximumLowerFortySix_le_criticalValueFortySix_upper :
    maximumLowerFortySix ≤ criticalValueFortySix maximizerUpperFortySix := by
  norm_num [maximumLowerFortySix, criticalValueFortySix, criticalValueFortySixNum,
    criticalValueFortySixDen, maximizerUpperFortySix]

lemma criticalValueFortySix_lower_le_maximumUpperFortySix :
    criticalValueFortySix maximizerLowerFortySix ≤ maximumUpperFortySix := by
  norm_num [maximumUpperFortySix, criticalValueFortySix, criticalValueFortySixNum,
    criticalValueFortySixDen, maximizerLowerFortySix]

lemma fFortySix_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortySix maximizerUpperFortySix)
    (hroot : critFortySix r₀ = 0) :
    maximumLowerFortySix ≤ fFortySix r₀ ∧ fFortySix r₀ ≤ maximumUpperFortySix := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortySix := by
    norm_num [maximizerLowerFortySix]
  have hUdom : 106 / 100 ≤ maximizerUpperFortySix := by
    norm_num [maximizerUpperFortySix]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortySix_eq_criticalValueFortySix_of_critFortySix_eq_zero hrpos hroot
  have hlower : criticalValueFortySix maximizerUpperFortySix ≤ fFortySix r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortySix hrdom hUdom hr₀.2).le
  have hupper : fFortySix r₀ ≤ criticalValueFortySix maximizerLowerFortySix := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortySix hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortySix_le_criticalValueFortySix_upper.trans hlower,
    hupper.trans criticalValueFortySix_lower_le_maximumUpperFortySix⟩

theorem exists_twoLevelFortySix_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortySix maximizerUpperFortySix,
      critFortySix r₀ = 0 ∧
      IsMaxOn fFortySix (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortySix r < fFortySix r₀) ∧
      maximumLowerFortySix ≤ fFortySix r₀ ∧ fFortySix r₀ ≤ maximumUpperFortySix := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortySix_unique_maximizer
  have hbounds := fFortySix_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortySix_value_width :
    maximumUpperFortySix - maximumLowerFortySix =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortySix, maximumLowerFortySix]

lemma fFortySix_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortySix r ≤ sharpMenuConstant 3 46 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 46) (c := fFortySix r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortySix_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortySix_le_sharpMenuConstant :
    maximumLowerFortySix ≤ sharpMenuConstant 3 46 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortySix_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortySix := by
    norm_num [maximizerLowerFortySix]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortySix_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortySix_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

namespace SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`116364325/100000000`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortySixSign (t : ℝ) : ℝ :=
  8100 * t ^ 92 - 8464 * t ^ 91 - 364 * t ^ 46 - 2116 * t + 2025

lemma hasDerivAt_capNormFortySixSign (t : ℝ) :
    HasDerivAt capNormFortySixSign
      (745200 * t ^ 91 - 770224 * t ^ 90 - 16744 * t ^ 45 - 2116) t := by
  unfold capNormFortySixSign
  convert (((((hasDerivAt_pow 92 t).const_mul (8100 : ℝ)).sub
    ((hasDerivAt_pow 91 t).const_mul (8464 : ℝ))).sub
    ((hasDerivAt_pow 46 t).const_mul (364 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2116 : ℝ))) |>.add_const 2025 using 1 <;>
    norm_num <;> ring

lemma capNormFortySixSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    745200 * t ^ 91 - 770224 * t ^ 90 - 16744 * t ^ 45 - 2116 < 0 := by
  have hpow : t ^ 91 ≤ t ^ 90 := by
    rw [show 91 = 90 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 90]
  have h41 := pow_nonneg ht0 45
  have h82 := pow_nonneg ht0 90
  nlinarith

lemma strictAntiOn_capNormFortySixSign :
    StrictAntiOn capNormFortySixSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortySixSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortySixSign t).deriv]
    exact capNormFortySixSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortySixSign_endpoint_neg :
    capNormFortySixSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortySixSign]

lemma hasDerivAt_capNormFortySix {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortySix
      (2 * t ^ 44 * capNormFortySixSign t /
        ((1 + 2 * t ^ 46) ^ 2 * (1 + 2 * t ^ 45) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 46) (92 * t ^ 45) t := by
    convert ((hasDerivAt_pow 46 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 45) (90 * t ^ 44) t := by
    convert ((hasDerivAt_pow 45 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 46 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 45 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (46 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (45 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortySix
  refine h.congr_deriv ?_
  unfold capNormFortySixSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortySix_Icc :
    StrictAntiOn capNormFortySix (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortySix (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortySix ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortySixSign t < 0 :=
      (strictAntiOn_capNormFortySixSign hleft hmem ht.1).trans
        capNormFortySixSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 46 := by positivity
    have hB : 0 < 1 + 2 * t ^ 45 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 44) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortySix_endpoint_le_complementCap :
    capNormFortySix (100 / 106 : ℝ) ≤ 116364325 / 100000000 := by
  norm_num [capNormFortySix]

lemma capNormFortySix_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortySix t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 46 := by positivity
  have hB : 0 < 1 + 2 * t ^ 45 := by positivity
  have hg : capNormFortySix t =
      (1 + 92 * t ^ 45 - 90 * t ^ 46) /
        ((1 + 2 * t ^ 46) * (1 + 2 * t ^ 45)) := by
    unfold capNormFortySix
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 46 * t - 45 + 2 * t ^ 46 := by
    nlinarith [pow_nonneg ht0 46]
  have hfactor : (1 + 2 * t ^ 46) * (1 + 2 * t ^ 45) -
      (1 + 92 * t ^ 45 - 90 * t ^ 46) =
      2 * t ^ 45 * (46 * t - 45 + 2 * t ^ 46) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 46) * (1 + 2 * t ^ 45) -
      (1 + 92 * t ^ 45 - 90 * t ^ 46) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortySix_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortySix t ≤ 116364325 / 100000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortySix_Icc.antitoneOn hleft hmem ht).trans
      capNormFortySix_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortySix_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 116364325 / 100000000)


lemma one_le_fortySixPos : 1 ≤ fortySixPos := by
  norm_num [fortySixPos, fortySixCap, maximumUpperFortySix]

lemma complementCap_le_fortySixPos : 116364325 / 100000000 ≤ fortySixPos := by
  norm_num [fortySixPos, fortySixCap, maximumUpperFortySix]

lemma one_add_negFortySix_le_fortySixPos : 1 + 17 / 125 ≤ fortySixPos := by
  norm_num [fortySixPos, fortySixCap, maximumUpperFortySix]

lemma capNormFortySix_le_fortySixPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortySix t ≤ fortySixPos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortySix 0 = 1 := by norm_num [capNormFortySix]
      rw [h0]
      exact one_le_fortySixPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortySix_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortySix (1 / t) ≤ fFortySix r₀ := hmax hmem
      rw [fFortySix_inv_eq_capNormFortySix htpos] at hle
      have hup' : fFortySix r₀ ≤ fortySixCap := by simpa [fortySixCap] using hup
      dsimp [fortySixPos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortySix_le_complementCap hlarge).trans complementCap_le_fortySixPos


lemma power_mean_fortySix_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 45 + v ^ 45) ^ 46 ≤ 2 * (u ^ 46 + v ^ 46) ^ 45 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 45, v ^ 45]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (46 : ℝ) / 45) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 45) ^ ((46 : ℝ) / 45) = u ^ 46 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 45) ^ ((46 : ℝ) / 45) = v ^ 46 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 45 + 1 / 2 * v ^ 45
  let B : ℝ := 1 / 2 * u ^ 46 + 1 / 2 * v ^ 46
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((46 : ℝ) / 45) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 45
  have hleft : (A ^ ((46 : ℝ) / 45)) ^ (45 : ℕ) = A ^ (46 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 45 + 1 / 2 * v ^ 45 = (u ^ 45 + v ^ 45) / 2 by ring,
    show 1 / 2 * u ^ 46 + 1 / 2 * v ^ 46 = (u ^ 46 + v ^ 46) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortySix_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 46 q a =
      46 / (∑ b ∈ t, (q a / q b) ^ 46) -
        45 / (∑ b ∈ t, (q a / q b) ^ 45) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-45 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-46 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 45 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 46 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-45 : ℝ) = ((q b) ^ 45)⁻¹ := by
    rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-46 : ℝ) = ((q b) ^ 46)⁻¹ := by
    rw [show (-46 : ℝ) = -((46 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 45) =
      q a ^ 45 * ∑ b ∈ t, q b ^ (-45 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 45) = ∑ b ∈ t, q a ^ 45 * ((q b) ^ 45)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 45 * ∑ b ∈ t, ((q b) ^ 45)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 45 * ∑ b ∈ t, q b ^ (-45 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 46) =
      q a ^ 46 * ∑ b ∈ t, q b ^ (-46 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 46) = ∑ b ∈ t, q a ^ 46 * ((q b) ^ 46)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 46 * ∑ b ∈ t, ((q b) ^ 46)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 46 * ∑ b ∈ t, q b ^ (-46 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-six coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortySix_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 46 q a =
      46 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46) -
        45 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 45) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 45) =
          (q a / q a) ^ 45 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 45) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 46) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 46) =
          (q a / q a) ^ 46 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 46) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortySix_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-six coefficient on at most three actions is at most
`fortySixPos`. -/
lemma menuCoeff_fortySix_le_fortySixPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 46 q a ≤ fortySixPos := by
  classical
  rw [menuCoeff_fortySix_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortySix] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 45) (c := fortySixPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortySix_two hu hv)
      (fun u hu => by simpa [capNormFortySix] using capNormFortySix_le_fortySixPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

namespace SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-45 : ℝ)) / (∑ a ∈ t, q a ^ (-46 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-46 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-46 : ℝ) ≤ q a ^ (-45 : ℝ) := by
    intro a ha
    rw [show (-45 : ℝ) = 1 + (-46) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortySix_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 46 q a =
      (q a ^ (-46 : ℝ) / (∑ b ∈ t, q b ^ (-46 : ℝ))) *
        (46 - 45 * q a / ((∑ b ∈ t, q b ^ (-45 : ℝ)) /
          (∑ b ∈ t, q b ^ (-46 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-45 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-46 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-45 : ℝ) = q a * q a ^ (-46 : ℝ) := by
    rw [show (-45 : ℝ) = 1 + (-46) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (46/45)^2`. -/
lemma bernoulliFortySix_left_identity (x : ℝ) :
    (45 / 46 : ℝ) ^ 91 * ((46 / 45 : ℝ) ^ 2) ^ 46 *
      (1 + 46 * (x / ((46 / 45 : ℝ) ^ 2) - 1)) = 45 * x - 46 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortySix_right_identity (x : ℝ) :
    (45 / 46 : ℝ) ^ 91 * ((46 / 45 : ℝ) ^ 2) ^ 46 *
      (x / ((46 / 45 : ℝ) ^ 2)) ^ 46 =
    (45 / 46 : ℝ) ^ 91 * x ^ 46 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortySix_mul_le {x : ℝ} (hx : 46 / 45 ≤ x) :
    x ^ (-46 : ℝ) * (45 * x - 46) ≤ (45 / 46 : ℝ) ^ 91 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-46 : ℝ) = (x ^ (46 : ℕ))⁻¹ := by
    rw [show (-46 : ℝ) = -((46 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (46 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((46 / 45 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((46 / 45 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 46
  have hM : 0 ≤ (45 / 46 : ℝ) ^ 91 * ((46 / 45 : ℝ) ^ 2) ^ 46 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortySix_left_identity, bernoulliFortySix_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortySix_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 46 q a ≤ (45 / 46) ^ 91 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-45 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-46 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-46 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 46 q a =
      (q a ^ (-46 : ℝ) / Z₁₁) * (46 - 45 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortySix_eq_ratio ht hq ha
  have hM : 0 ≤ (45 / 46 : ℝ) ^ 91 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 46 q a
  · linarith
  have hcneg : menuCoeff t 46 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-46 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 46 - 45 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-46 : ℝ) / Z₁₁) * (46 - 45 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (46 : ℝ) / 45 < q a / μ := by
    have h1 : 46 < (45 * q a) / μ := by linarith [hbracket]
    have h2 : 46 * μ < 45 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 46 / 45 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-46 : ℝ) = q a₀ ^ (-46 : ℝ) * x ^ (-46 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-46 : ℝ) / Z₁₁ ≤ x ^ (-46 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-46 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 45 * q a / q a₀ - 46 = 45 * x - 46 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-46 : ℝ) / Z₁₁) * (46 - 45 * q a / μ)) =
        (q a ^ (-46 : ℝ) / Z₁₁) * (45 * q a / μ - 46) := by ring
    _ ≤ (q a ^ (-46 : ℝ) / Z₁₁) * (45 * q a / q a₀ - 46) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 45 * q a / μ = 45 * (q a / μ) := by ring
      have h2q0 : 45 * q a / q a₀ = 45 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-46 : ℝ) / Z₁₁) * (45 * x - 46) := by rw [hfactor]
    _ ≤ x ^ (-46 : ℝ) * (45 * x - 46) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (45 / 46) ^ 91 := rpow_neg_fortySix_mul_le hx

lemma neg_fortySix_constant_le_17_125 : (45 / 46 : ℝ) ^ 91 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortySix_le_fortySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 46 q a|) ≤ fortySixCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortySixPos - 1 = fortySixCap := by
    dsimp [fortySixPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 46 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortySixPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortySix_le_fortySixPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortySix_le ht hq ha₀ hmin ha).trans
      neg_fortySix_constant_le_17_125)
    one_le_fortySixPos one_add_negFortySix_le_fortySixPos

lemma menuMeanBound_fin_three_fortySix_fortySixCap :
    MenuMeanBound (Fin 3) 3 46 fortySixCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortySix_le_fortySixCap ht hcard hq

lemma universalMenuBound_three_fortySix_fortySixCap :
    UniversalMenuBound 3 46 fortySixCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortySix_le_fortySixCap ht hcard hq

lemma sharpMenuConstant_three_fortySix_le_fortySixCap :
    sharpMenuConstant 3 46 ≤ fortySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortySix_fortySixCap

noncomputable def fortySixRationalWitnessValue : ℝ := fFortySix maximizerUpperFortySix

lemma sum_abs_menuCoeff_fortySix_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 46
      (witnessQ maximizerUpperFortySix) a|) = fortySixRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortySix_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortySix] : 106 / 100 ≤ maximizerUpperFortySix)]
  rfl

lemma fortySixRationalWitnessValue_le_sharpMenuConstant :
    fortySixRationalWitnessValue ≤ sharpMenuConstant 3 46 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 46) (c := fortySixRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortySix)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortySix]) i)
    sum_abs_menuCoeff_fortySix_twoLevel_maximizerUpper

lemma fortySixWitnessValue_le_fortySixRationalWitnessValue :
    fortySixWitnessValue ≤ fortySixRationalWitnessValue := by
  norm_num [fortySixWitnessValue, maximumLowerFortySix, fortySixRationalWitnessValue,
    fFortySix, fFortySixNum, fFortySixDen, maximizerUpperFortySix]

lemma fortySixWitnessValue_le_sharpMenuConstant :
    fortySixWitnessValue ≤ sharpMenuConstant 3 46 :=
  fortySixWitnessValue_le_fortySixRationalWitnessValue.trans
    fortySixRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortySix_bracket_fortySixCap :
    fortySixWitnessValue ≤ sharpMenuConstant 3 46 ∧
      sharpMenuConstant 3 46 ≤ fortySixCap :=
  ⟨fortySixWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortySix_le_fortySixCap⟩

lemma fortySixCap_bracket_width :
    fortySixCap - fortySixWitnessValue =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [fortySixCap, fortySixWitnessValue, maximumUpperFortySix, maximumLowerFortySix]

lemma fortySixCap_eq_explicit :
    fortySixCap = 13272882843214926355931516624948101351769 / 10000000000000000000000000000000000000000 := by
  rfl

lemma fortySixPos_eq_explicit :
    fortySixPos = 23272882843214926355931516624948101351769 / 20000000000000000000000000000000000000000 := by
  norm_num [fortySixPos, fortySixCap, maximumUpperFortySix]

lemma fortySixCap_lt_four_thirds : fortySixCap < 4 / 3 := by
  norm_num [fortySixCap, maximumUpperFortySix]

lemma sharpMenuConstant_three_fortySix_lt_four_thirds :
    sharpMenuConstant 3 46 < 4 / 3 :=
  sharpMenuConstant_three_fortySix_le_fortySixCap.trans_lt fortySixCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortySix_explicit :
    MenuMeanBound (Fin 3) 3 46
      (13272882843214926355931516624948101351769 / 10000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortySix_le_fortySixCap (A := Fin 3) ht hcard hq
  norm_num [fortySixCap, maximumUpperFortySix] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortySix_bracket_explicit :
    (13272882843214926355931516624948101351768 / 10000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 46 ∧
      sharpMenuConstant 3 46 ≤
        13272882843214926355931516624948101351769 / 10000000000000000000000000000000000000000 := by
  simpa only [fortySixWitnessValue, fortySixCap, maximumLowerFortySix, maximumUpperFortySix] using
    sharpMenuConstant_three_fortySix_bracket_fortySixCap

end SafeAgents.Rough.Cap4.ThreeActionFortySixFreshM7

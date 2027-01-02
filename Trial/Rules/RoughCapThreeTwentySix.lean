import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-six: exact two-level scalar classification

The exponent-twenty-six maximizer lies in `[11/10, 3/2)`, so the classified domain is
`[11/10, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentySixNum (r : ℝ) : ℝ :=
  r ^ 51 + 102 * r ^ 26 - 102 * r ^ 25 - 4

noncomputable def fTwentySixDen (r : ℝ) : ℝ := (r ^ 26 + 2) * (r ^ 25 + 2)

noncomputable def fTwentySix (r : ℝ) : ℝ := fTwentySixNum r / fTwentySixDen r

noncomputable def critTwentySix (r : ℝ) : ℝ :=
  625 * r ^ 52 - 676 * r ^ 51 - 204 * r ^ 26 - 2704 * r + 2500

noncomputable def critTwentySixDeriv (r : ℝ) : ℝ :=
  32500 * r ^ 51 - 34476 * r ^ 50 - 5304 * r ^ 25 - 2704

noncomputable def capNormTwentySix (t : ℝ) : ℝ :=
  26 / (1 + 2 * t ^ 26) - 25 / (1 + 2 * t ^ 25)

lemma menuCoeff_twentySix_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 26 (witnessQ r) a =
      if a = 0 then
        r ^ 25 * (r ^ 26 + 52 * r - 50) / ((r ^ 26 + 2) * (r ^ 25 + 2))
      else
        (-25 * r ^ 26 + 26 * r ^ 25 + 2) / ((r ^ 26 + 2) * (r ^ 25 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentySixDeriv_pos_of_eleven_tenths_le {r : ℝ} (hr : 11 / 10 ≤ r) :
    0 < critTwentySixDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 25 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 25).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 25)
  have hlin : (2548 / 2 : ℝ) ≤ 32500 * r - 34476 := by linarith
  have h38 : (8 : ℝ) * r ^ 25 ≤ r ^ 50 := by
    calc
      (8 : ℝ) * r ^ 25 ≤ r ^ 25 * r ^ 25 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 25)
      _ = r ^ 50 := by ring
  have hmul : (2548 / 2 : ℝ) * (8 * r ^ 25) ≤
      (32500 * r - 34476) * r ^ 50 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 25)
    · linarith
  have hid : (32500 * r - 34476) * r ^ 50 =
      32500 * r ^ 51 - 34476 * r ^ 50 := by ring
  unfold critTwentySixDeriv
  rw [← hid]
  linarith



lemma twentySix_negative_numerator_neg {r : ℝ} (hr : 11 / 10 ≤ r) :
    -25 * r ^ 26 + 26 * r ^ 25 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 25 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 25).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 25)
  have hlin : (5 / 4 : ℝ) ≤ 25 * r - 26 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 25 * (25 * r - 26) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -25 * r ^ 26 + 26 * r ^ 25 + 2 =
      2 - r ^ 25 * (25 * r - 26) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentySixDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentySixDen r := by
  unfold fTwentySixDen
  positivity

lemma fTwentySix_inv_eq_capNormTwentySix {t : ℝ} (ht : 0 < t) :
    fTwentySix (1 / t) = 2 * capNormTwentySix t - 1 := by
  unfold fTwentySix fTwentySixNum fTwentySixDen capNormTwentySix
  field_simp [ht.ne']
  ring

/-- On `r ≥ 11/10`, the exponent-twenty-six absolute coefficient sum is `fTwentySix`. -/
lemma sum_abs_menuCoeff_twentySix_twoLevel_of_eleven_tenths_le {r : ℝ}
    (hr : 11 / 10 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 26
      (witnessQ r) a|) = fTwentySix r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 26 + 2) * (r ^ 25 + 2) := by positivity
  have hc0num : 0 < r ^ 25 * (r ^ 26 + 52 * r - 50) := by
    apply mul_pos (pow_pos hrpos 25)
    nlinarith [pow_pos hrpos 26]
  have hc0 : 0 < r ^ 25 * (r ^ 26 + 52 * r - 50) /
      ((r ^ 26 + 2) * (r ^ 25 + 2)) := div_pos hc0num hD
  have hcrnum : -25 * r ^ 26 + 26 * r ^ 25 + 2 < 0 :=
    twentySix_negative_numerator_neg hr
  have hcr : (-(25 * r ^ 26) + 26 * r ^ 25 + 2) /
      ((r ^ 26 + 2) * (r ^ 25 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentySix_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentySix fTwentySixNum fTwentySixDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentySixNum (r : ℝ) :
    HasDerivAt fTwentySixNum (51 * r ^ 50 + 2652 * r ^ 25 - 2550 * r ^ 24) r := by
  unfold fTwentySixNum
  convert (((hasDerivAt_pow 51 r).add ((hasDerivAt_pow 26 r).const_mul (102 : ℝ))).sub
    ((hasDerivAt_pow 25 r).const_mul (102 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentySix {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentySix
      (-4 * r ^ 24 * critTwentySix r / ((r ^ 26 + 2) ^ 2 * (r ^ 25 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentySixNum (51 * r ^ 50 + 2652 * r ^ 25 - 2550 * r ^ 24) r :=
    hasDerivAt_fTwentySixNum r
  have hD : HasDerivAt fTwentySixDen
      ((26 * r ^ 25) * (r ^ 25 + 2) + (r ^ 26 + 2) * (25 * r ^ 24)) r := by
    unfold fTwentySixDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 26 + 2) (26 * r ^ 25) r := by
      simpa using (hasDerivAt_pow 26 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 25 + 2) (25 * r ^ 24) r := by
      simpa using (hasDerivAt_pow 25 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentySixDen r ≠ 0 := (fTwentySixDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentySix
  refine h.congr_deriv ?_
  unfold critTwentySix fTwentySixNum fTwentySixDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentySix (r : ℝ) :
    HasDerivAt critTwentySix (critTwentySixDeriv r) r := by
  unfold critTwentySix critTwentySixDeriv
  convert (((((hasDerivAt_pow 52 r).const_mul (625 : ℝ)).sub
    ((hasDerivAt_pow 51 r).const_mul (676 : ℝ))).sub
    ((hasDerivAt_pow 26 r).const_mul (204 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (2704 : ℝ))) |>.add_const 2500 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentySix : StrictMonoOn critTwentySix (Set.Ici (11 / 10 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (11 / 10 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentySix r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentySix r).hasDerivWithinAt
  · intro r hr
    have hr' : 11 / 10 ≤ r := interior_subset hr
    exact critTwentySixDeriv_pos_of_eleven_tenths_le hr'


noncomputable def maximizerLowerTwentySix : ℝ := 1109730927851010710 / 1000000000000000000
noncomputable def maximizerUpperTwentySix : ℝ := 1109730927851010711 / 1000000000000000000

lemma maximizerTwentySix_interval_width :
    maximizerUpperTwentySix - maximizerLowerTwentySix = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentySix, maximizerLowerTwentySix]

lemma critTwentySix_lower_neg : critTwentySix maximizerLowerTwentySix < 0 := by
  norm_num [critTwentySix, maximizerLowerTwentySix]

lemma critTwentySix_upper_pos : 0 < critTwentySix maximizerUpperTwentySix := by
  norm_num [critTwentySix, maximizerUpperTwentySix]

lemma exists_critTwentySix_root :
    ∃ r ∈ Ioo maximizerLowerTwentySix maximizerUpperTwentySix, critTwentySix r = 0 := by
  have hcont : ContinuousOn critTwentySix
      (Icc maximizerLowerTwentySix maximizerUpperTwentySix) := by
    unfold critTwentySix
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentySix maximizerLowerTwentySix)
      (critTwentySix maximizerUpperTwentySix) := by
    constructor
    · exact critTwentySix_lower_neg.le
    · exact critTwentySix_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentySix, maximizerUpperTwentySix] :
      maximizerLowerTwentySix ≤ maximizerUpperTwentySix) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentySix := by
    intro h
    subst r
    exact (ne_of_lt critTwentySix_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentySix := by
    intro h
    subst r
    exact (ne_of_gt critTwentySix_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentySix_neg_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentySix r₀ = 0) : critTwentySix r < 0 := by
  have hlt := strictMonoOn_critTwentySix hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentySix_pos_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentySix r₀ = 0) : 0 < critTwentySix r := by
  have hlt := strictMonoOn_critTwentySix hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentySix_Ici : ContinuousOn fTwentySix (Set.Ici (11 / 10 : ℝ)) := by
  intro r hr
  change 11 / 10 ≤ r at hr
  exact (hasDerivAt_fTwentySix (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentySix_pos_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentySix r₀ = 0) : 0 < deriv fTwentySix r := by
  rw [(hasDerivAt_fTwentySix (by linarith : 0 < r)).deriv]
  have hcrit := critTwentySix_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 24 * critTwentySix r := by
    have hpos : 0 < (4 * r ^ 24) * (-critTwentySix r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentySix_neg_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentySix r₀ = 0) : deriv fTwentySix r < 0 := by
  rw [(hasDerivAt_fTwentySix (by linarith : 0 < r)).deriv]
  have hcrit := critTwentySix_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 24 * critTwentySix r < 0 := by
    have hpos : 0 < (4 * r ^ 24) * critTwentySix r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentySix_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentySix maximizerUpperTwentySix,
      critTwentySix r₀ = 0 ∧
      IsMaxOn fTwentySix (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentySix r < fTwentySix r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentySix_root
  have hr₀2 : 11 / 10 ≤ r₀ := by
    have hlow : 11 / 10 ≤ maximizerLowerTwentySix := by
      norm_num [maximizerLowerTwentySix]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentySix (Icc (11 / 10 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (11 / 10 : ℝ) r₀)
    · exact continuousOn_fTwentySix_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentySix_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentySix (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentySix_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 11 / 10 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentySix_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (11 / 10 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueTwentySixNum (r : ℝ) : ℝ :=
  51 * r ^ 26 + 2652 * r - 2550

noncomputable def criticalValueTwentySixDen (r : ℝ) : ℝ :=
  51 * r ^ 26 + 52 * r + 50

noncomputable def criticalValueTwentySix (r : ℝ) : ℝ :=
  criticalValueTwentySixNum r / criticalValueTwentySixDen r

lemma criticalValueTwentySixDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentySixDen r := by
  unfold criticalValueTwentySixDen
  positivity

lemma fTwentySix_eq_criticalValueTwentySix_of_critTwentySix_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentySix r = 0) : fTwentySix r = criticalValueTwentySix r := by
  have hD : 0 < fTwentySixDen r := fTwentySixDen_pos hr
  have hB : 0 < criticalValueTwentySixDen r := criticalValueTwentySixDen_pos hr.le
  change fTwentySixNum r / fTwentySixDen r = criticalValueTwentySixNum r / criticalValueTwentySixDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentySixNum r * criticalValueTwentySixDen r -
      criticalValueTwentySixNum r * fTwentySixDen r = 4 * critTwentySix r := by
    unfold fTwentySixNum fTwentySixDen criticalValueTwentySixNum criticalValueTwentySixDen critTwentySix
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentySixNum (r : ℝ) :
    HasDerivAt criticalValueTwentySixNum (1326 * r ^ 25 + 2652) r := by
  unfold criticalValueTwentySixNum
  convert (((hasDerivAt_pow 26 r).const_mul (51 : ℝ)).add
    ((hasDerivAt_id r).const_mul (2652 : ℝ))) |>.sub_const 2550 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentySixDen (r : ℝ) :
    HasDerivAt criticalValueTwentySixDen (1326 * r ^ 25 + 52) r := by
  unfold criticalValueTwentySixDen
  convert (((hasDerivAt_pow 26 r).const_mul (51 : ℝ)).add
    ((hasDerivAt_id r).const_mul (52 : ℝ))) |>.add_const 50 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentySix {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentySix
      (132600 * (-25 * r ^ 26 + 26 * r ^ 25 + 2) / (criticalValueTwentySixDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentySixNum (1326 * r ^ 25 + 2652) r :=
    hasDerivAt_criticalValueTwentySixNum r
  have hD : HasDerivAt criticalValueTwentySixDen (1326 * r ^ 25 + 52) r :=
    hasDerivAt_criticalValueTwentySixDen r
  have hne : criticalValueTwentySixDen r ≠ 0 := (criticalValueTwentySixDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentySix
  refine h.congr_deriv ?_
  have hB : 0 < 51 * r ^ 26 + 52 * r + 50 := by positivity
  unfold criticalValueTwentySixNum criticalValueTwentySixDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentySix :
    StrictAntiOn criticalValueTwentySix (Set.Ici (11 / 10 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (11 / 10 : ℝ))
  · intro r hr
    change 11 / 10 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentySix (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 11 / 10 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentySix hr0).deriv]
    have hnum : 132600 * (-25 * r ^ 26 + 26 * r ^ 25 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentySix_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentySixDen_pos hr0))


noncomputable def maximumLowerTwentySix : ℝ := 1327199401789619 / 1000000000000000
noncomputable def maximumUpperTwentySix : ℝ := 1327199401789620 / 1000000000000000
noncomputable def twentySixWitnessValue : ℝ := maximumLowerTwentySix
noncomputable def twentySixCap : ℝ := maximumUpperTwentySix
noncomputable def twentySixPos : ℝ := (twentySixCap + 1) / 2

lemma maximumLowerTwentySix_le_criticalValueTwentySix_upper :
    maximumLowerTwentySix ≤ criticalValueTwentySix maximizerUpperTwentySix := by
  norm_num [maximumLowerTwentySix, criticalValueTwentySix, criticalValueTwentySixNum,
    criticalValueTwentySixDen, maximizerUpperTwentySix]

lemma criticalValueTwentySix_lower_le_maximumUpperTwentySix :
    criticalValueTwentySix maximizerLowerTwentySix ≤ maximumUpperTwentySix := by
  norm_num [maximumUpperTwentySix, criticalValueTwentySix, criticalValueTwentySixNum,
    criticalValueTwentySixDen, maximizerLowerTwentySix]

lemma fTwentySix_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentySix maximizerUpperTwentySix)
    (hroot : critTwentySix r₀ = 0) :
    maximumLowerTwentySix ≤ fTwentySix r₀ ∧ fTwentySix r₀ ≤ maximumUpperTwentySix := by
  have hLdom : 11 / 10 ≤ maximizerLowerTwentySix := by
    norm_num [maximizerLowerTwentySix]
  have hUdom : 11 / 10 ≤ maximizerUpperTwentySix := by
    norm_num [maximizerUpperTwentySix]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentySix_eq_criticalValueTwentySix_of_critTwentySix_eq_zero hrpos hroot
  have hlower : criticalValueTwentySix maximizerUpperTwentySix ≤ fTwentySix r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentySix hrdom hUdom hr₀.2).le
  have hupper : fTwentySix r₀ ≤ criticalValueTwentySix maximizerLowerTwentySix := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentySix hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentySix_le_criticalValueTwentySix_upper.trans hlower,
    hupper.trans criticalValueTwentySix_lower_le_maximumUpperTwentySix⟩

theorem exists_twoLevelTwentySix_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentySix maximizerUpperTwentySix,
      critTwentySix r₀ = 0 ∧
      IsMaxOn fTwentySix (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentySix r < fTwentySix r₀) ∧
      maximumLowerTwentySix ≤ fTwentySix r₀ ∧ fTwentySix r₀ ≤ maximumUpperTwentySix := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentySix_unique_maximizer
  have hbounds := fTwentySix_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentySix_value_width :
    maximumUpperTwentySix - maximumLowerTwentySix = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentySix, maximumLowerTwentySix]

lemma fTwentySix_le_sharpMenuConstant {r : ℝ} (hr : 11 / 10 ≤ r) :
    fTwentySix r ≤ sharpMenuConstant 3 26 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 26) (c := fTwentySix r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentySix_twoLevel_of_eleven_tenths_le hr)

lemma maximumLowerTwentySix_le_sharpMenuConstant :
    maximumLowerTwentySix ≤ sharpMenuConstant 3 26 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentySix_root
  have hLdom : 11 / 10 ≤ maximizerLowerTwentySix := by
    norm_num [maximizerLowerTwentySix]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentySix_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentySix_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58179/50000`. Every coefficient after shifting by `10/11` is nonnegative. -/
lemma capNormTwentySix_le_complementCap {t : ℝ} (ht : 10 / 11 ≤ t) :
    capNormTwentySix t ≤ 58179 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 26 := by positivity
  have hB : 0 < 1 + 2 * t ^ 25 := by positivity
  have hg : capNormTwentySix t =
      (1 + 52 * t ^ 25 - 50 * t ^ 26) /
        ((1 + 2 * t ^ 26) * (1 + 2 * t ^ 25)) := by
    unfold capNormTwentySix
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 10 / 11 := by linarith
  have hcert : (58179 / 50000 : ℝ) *
        ((1 + 2 * t ^ 26) * (1 + 2 * t ^ 25)) -
        (1 + 52 * t ^ 25 - 50 * t ^ 26) =
        (58179/12500 : ℝ) * (t - 10 / 11) ^ 51 +
        (269739/1250 : ℝ) * (t - 10 / 11) ^ 50 +
        (269739/55 : ℝ) * (t - 10 / 11) ^ 49 +
        (8811474/121 : ℝ) * (t - 10 / 11) ^ 48 +
        (1057376880/1331 : ℝ) * (t - 10 / 11) ^ 47 +
        (99393426720/14641 : ℝ) * (t - 10 / 11) ^ 46 +
        (7620162715200/161051 : ℝ) * (t - 10 / 11) ^ 45 +
        (489867603120000/1771561 : ℝ) * (t - 10 / 11) ^ 44 +
        (2449338015600000/1771561 : ℝ) * (t - 10 / 11) ^ 43 +
        (117023927412000000/19487171 : ℝ) * (t - 10 / 11) ^ 42 +
        (4915004951304000000/214358881 : ℝ) * (t - 10 / 11) ^ 41 +
        (2015152030034640000000/25937424601 : ℝ) * (t - 10 / 11) ^ 40 +
        (67171734334488000000000/285311670611 : ℝ) * (t - 10 / 11) ^ 39 +
        (2015152030034640000000000/3138428376721 : ℝ) * (t - 10 / 11) ^ 38 +
        (54696983672368800000000000/34522712143931 : ℝ) * (t - 10 / 11) ^ 37 +
        (1349192263918430400000000000/379749833583241 : ℝ) * (t - 10 / 11) ^ 36 +
        (30356825938164684000000000000/4177248169415651 : ℝ) * (t - 10 / 11) ^ 35 +
        (624993475197508200000000000000/45949729863572161 : ℝ) * (t - 10 / 11) ^ 34 +
        (11805432309286266000000000000000/505447028499293771 : ℝ) * (t - 10 / 11) ^ 33 +
        (18640156277820420000000000000000/505447028499293771 : ℝ) * (t - 10 / 11) ^ 32 +
        (298242500445126720000000000000000/5559917313492231481 : ℝ) * (t - 10 / 11) ^ 31 +
        (4402627387523299200000000000000000/61159090448414546291 : ℝ) * (t - 10 / 11) ^ 30 +
        (660394108128494880000000000000000000/7400249944258160101211 : ℝ) * (t - 10 / 11) ^ 29 +
        (8326708319881022400000000000000000000/81402749386839761113321 : ℝ) * (t - 10 / 11) ^ 28 +
        (97144930398611928000000000000000000000/895430243255237372246531 : ℝ) * (t - 10 / 11) ^ 27 +
        (26229131207638105773442105324874269041447539/246243316895190277367796025000 : ℝ) * (t - 10 / 11) ^ 26 +
        (262291312079467813441254139549720243092233069/2708676485847093051045756275000 : ℝ) * (t - 10 / 11) ^ 25 +
        (9714493041401722893780447316065267704052999/119181765377272094246013276100 : ℝ) * (t - 10 / 11) ^ 24 +
        (4163354165833536267735299429081655447957854/65549970957499651835307301855 : ℝ) * (t - 10 / 11) ^ 23 +
        (6603941145960141044011310329875760916592688/144209936106499234037676064081 : ℝ) * (t - 10 / 11) ^ 22 +
        (4402627633845684036266708901249936726680220/144209936106499234037676064081 : ℝ) * (t - 10 / 11) ^ 21 +
        (29824258232552696377086176904889042544639080/1586309297171491574414436704891 : ℝ) * (t - 10 / 11) ^ 20 +
        (186401784343820756709644064743722847299156000/17449402268886407318558803753801 : ℝ) * (t - 10 / 11) ^ 19 +
        (11805486959450734923252917645673405862753020000/2111377674535255285545615254209921 : ℝ) * (t - 10 / 11) ^ 18 +
        (62500375845983068122226467540984357372030700000/23225154419887808141001767796309131 : ℝ) * (t - 10 / 11) ^ 17 +
        (303584641417623842249707896864510157313017000000/255476698618765889551019445759400441 : ℝ) * (t - 10 / 11) ^ 16 +
        (1349414555205787293404594116833254389840176000000/2810243684806424785061213903353404851 : ℝ) * (t - 10 / 11) ^ 15 +
        (5472277097424983744258871672738603870910400000000/30912680532870672635673352936887453361 : ℝ) * (t - 10 / 11) ^ 14 +
        (20177138354176744994957258762201069356508000000000/340039485861577398992406882305761986971 : ℝ) * (t - 10 / 11) ^ 13 +
        (67389625172526889766176209738445186672680000000000/3740434344477351388916475705363381856681 : ℝ) * (t - 10 / 11) ^ 12 +
        (203098400984689179490565847765900691708000000000000/41144777789250865278081232758997200423491 : ℝ) * (t - 10 / 11) ^ 11 +
        (50039592799377025532326261015149931271600000000000/41144777789250865278081232758997200423491 : ℝ) * (t - 10 / 11) ^ 10 +
        (121668561732048905194405101038893707210000000000000/452592555681759518058893560348969204658401 : ℝ) * (t - 10 / 11) ^ 9 +
        (265217106927047124522690392296292034700000000000000/4978518112499354698647829163838661251242411 : ℝ) * (t - 10 / 11) ^ 8 +
        (5701951106873039805502770835281140492000000000000000/602400691612421918536387328824478011400331731 : ℝ) * (t - 10 / 11) ^ 7 +
        (9955057690674165821156953306305906240000000000000000/6626407607736641103900260617069258125403649041 : ℝ) * (t - 10 / 11) ^ 6 +
        (15248848917979120923012024826079487880000000000000000/72890483685103052142902866787761839379440139451 : ℝ) * (t - 10 / 11) ^ 5 +
        (19546232415007914447736779687985294000000000000000000/801795320536133573571931534665380233173841533961 : ℝ) * (t - 10 / 11) ^ 4 +
        (19033852400110054509866961657500280000000000000000000/8819748525897469309291246881319182564912256873571 : ℝ) * (t - 10 / 11) ^ 3 +
        (11445370315475322257848317865521800000000000000000000/97017233784872162402203715694511008214034825609281 : ℝ) * (t - 10 / 11) ^ 2 +
        (1616478104650461102690346927334600000000000000000000/1067189571633593786424240872639621090354383081702091 : ℝ) * (t - 10 / 11) ^ 1 +
        (3259593126469422430457134036894069878093491477655425179/586954264398476582533332479951791599694910694936150050000 : ℝ) * (t - 10 / 11) ^ 0 := by
    ring


  have hpoly : 0 ≤ (58179 / 50000 : ℝ) *
      ((1 + 2 * t ^ 26) * (1 + 2 * t ^ 25)) -
      (1 + 52 * t ^ 25 - 50 * t ^ 26) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentySixPos : 1 ≤ twentySixPos := by
  norm_num [twentySixPos, twentySixCap, maximumUpperTwentySix]

lemma complementCap_le_twentySixPos : 58179 / 50000 ≤ twentySixPos := by
  norm_num [twentySixPos, twentySixCap, maximumUpperTwentySix]

lemma one_add_negTwentySix_le_twentySixPos : 1 + 18 / 125 ≤ twentySixPos := by
  norm_num [twentySixPos, twentySixCap, maximumUpperTwentySix]

lemma capNormTwentySix_le_twentySixPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentySix t ≤ twentySixPos := by
  by_cases hsmall : t ≤ 10 / 11
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentySix 0 = 1 := by norm_num [capNormTwentySix]
      rw [h0]
      exact one_le_twentySixPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentySix_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (11 / 10 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentySix (1 / t) ≤ fTwentySix r₀ := hmax hmem
      rw [fTwentySix_inv_eq_capNormTwentySix htpos] at hle
      have hup' : fTwentySix r₀ ≤ twentySixCap := by simpa [twentySixCap] using hup
      dsimp [twentySixPos]
      linarith
  · have hlarge : 10 / 11 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentySix_le_complementCap hlarge).trans complementCap_le_twentySixPos


lemma power_mean_twentySix_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 25 + v ^ 25) ^ 26 ≤ 2 * (u ^ 26 + v ^ 26) ^ 25 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 25, v ^ 25]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (26 : ℝ) / 25) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 25) ^ ((26 : ℝ) / 25) = u ^ 26 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 25) ^ ((26 : ℝ) / 25) = v ^ 26 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 25 + 1 / 2 * v ^ 25
  let B : ℝ := 1 / 2 * u ^ 26 + 1 / 2 * v ^ 26
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((26 : ℝ) / 25) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 25
  have hleft : (A ^ ((26 : ℝ) / 25)) ^ (25 : ℕ) = A ^ (26 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 25 + 1 / 2 * v ^ 25 = (u ^ 25 + v ^ 25) / 2 by ring,
    show 1 / 2 * u ^ 26 + 1 / 2 * v ^ 26 = (u ^ 26 + v ^ 26) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentySix_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 26 q a =
      26 / (∑ b ∈ t, (q a / q b) ^ 26) -
        25 / (∑ b ∈ t, (q a / q b) ^ 25) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-25 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-26 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 25 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 26 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-25 : ℝ) = ((q b) ^ 25)⁻¹ := by
    rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-26 : ℝ) = ((q b) ^ 26)⁻¹ := by
    rw [show (-26 : ℝ) = -((26 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 25) =
      q a ^ 25 * ∑ b ∈ t, q b ^ (-25 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 25) = ∑ b ∈ t, q a ^ 25 * ((q b) ^ 25)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 25 * ∑ b ∈ t, ((q b) ^ 25)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 25 * ∑ b ∈ t, q b ^ (-25 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 26) =
      q a ^ 26 * ∑ b ∈ t, q b ^ (-26 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 26) = ∑ b ∈ t, q a ^ 26 * ((q b) ^ 26)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 26 * ∑ b ∈ t, ((q b) ^ 26)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 26 * ∑ b ∈ t, q b ^ (-26 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-six coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentySix_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 26 q a =
      26 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26) -
        25 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 25) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 25) =
          (q a / q a) ^ 25 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 25) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 26) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 26) =
          (q a / q a) ^ 26 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 26) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentySix_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-six coefficient on at most three actions is at most
`twentySixPos`. -/
lemma menuCoeff_twentySix_le_twentySixPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 26 q a ≤ twentySixPos := by
  classical
  rw [menuCoeff_twentySix_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentySix] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 25) (c := twentySixPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentySix_two hu hv)
      (fun u hu => by simpa [capNormTwentySix] using capNormTwentySix_le_twentySixPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-25 : ℝ)) / (∑ a ∈ t, q a ^ (-26 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-26 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-26 : ℝ) ≤ q a ^ (-25 : ℝ) := by
    intro a ha
    rw [show (-25 : ℝ) = 1 + (-26) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentySix_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 26 q a =
      (q a ^ (-26 : ℝ) / (∑ b ∈ t, q b ^ (-26 : ℝ))) *
        (26 - 25 * q a / ((∑ b ∈ t, q b ^ (-25 : ℝ)) /
          (∑ b ∈ t, q b ^ (-26 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-25 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-26 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-25 : ℝ) = q a * q a ^ (-26 : ℝ) := by
    rw [show (-25 : ℝ) = 1 + (-26) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 676/625`. -/
lemma rpow_neg_twentySix_mul_le {x : ℝ} (hx : 26 / 25 ≤ x) :
    x ^ (-26 : ℝ) * (25 * x - 26) ≤ (25 / 26) ^ 51 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-26 : ℝ) = (x ^ (26 : ℕ))⁻¹ := by
    rw [show (-26 : ℝ) = -((26 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (26 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (25 / 26 : ℝ) ^ 51 * x ^ 26 - (25 * x - 26) =
      ((625 * x - 676) ^ 2 * (
        (504870979341447555463506281780983186990852118469774723052978515625 : ℝ) * x ^ 24 +
        (1092136902511419351978656788748622830098611302673816680908203125000 : ℝ) * x ^ 23 +
        (1771882910634526756650172774065765679551986977458000183105468750000 : ℝ) * x ^ 22 +
        (2555291408189738853323769163239376212004572153091430664062500000000 : ℝ) * x ^ 21 +
        (3454753983872526929693735908699636638630181550979614257812500000000 : ℝ) * x ^ 20 +
        (4483994290747830152588093710619432386010885238647460937500000000000 : ℝ) * x ^ 19 +
        (5658202929018328608545829183640307746827602386474609375000000000000 : ℝ) * x ^ 18 +
        (6994185472029970540575050108600407838821411132812500000000000000000 : ℝ) * x ^ 17 +
        (8510524882366068153771720972144976258277893066406250000000000000000 : ℝ) * x ^ 16 +
        (10227759680852377016799437114968895912170410156250000000000000000000 : ℝ) * x ^ 15 +
        (12168579357890924079507298301905393600463867187500000000000000000000 : ℝ) * x ^ 14 +
        (14358038654721625619340102374553680419921875000000000000000000000000 : ℝ) * x ^ 13 +
        (16823792493025819459034775955677032470703125000000000000000000000000 : ℝ) * x ^ 12 +
        (19596353495876474505883707033172607421875000000000000000000000000000 : ℝ) * x ^ 11 +
        (22709374222649994455961233064728027343750000000000000000000000000000 : ℝ) * x ^ 10 +
        (26199956436499449603805514328330490000000000000000000000000000000000 : ℝ) * x ^ 9 +
        (30108989936825167484693297066117399108000000000000000000000000000000 : ℝ) * x ^ 8 +
        (34481523722474224748588050701225083514931200000000000000000000000000 : ℝ) * x ^ 7 +
        (39367172505907461570743548729469775348069007360000000000000000000000 : ℝ) * x ^ 6 +
        (44820561876199484668332865585046851596285724590080000000000000000000 : ℝ) * x ^ 5 +
        (50901815711562230748132268787626008420869771702462054400000000000000 : ℝ) * x ^ 4 +
        (57677089772369790147521760107396114075060971029258336993280000000000 : ℝ) * x ^ 3 +
        (65219155765876763433721332810894165937385307459120627168837632000000 : ℝ) * x ^ 2 +
        (73608040566649364170343993288622396394305337615079864708676295065600 : ℝ) * x ^ 1 +
        (82931725705091616965254232438514566604250680379656647571775292440576 : ℝ) * x ^ 0) / 1457608010992690259781308389339332022636309958352845237721522539935563776) := by
    ring_nf
  have hnonneg : 0 ≤ (25 / 26 : ℝ) ^ 51 * x ^ 26 - (25 * x - 26) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentySix_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 26 q a ≤ (25 / 26) ^ 51 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-25 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-26 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-26 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 26 q a =
      (q a ^ (-26 : ℝ) / Z₁₁) * (26 - 25 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentySix_eq_ratio ht hq ha
  have hM : 0 ≤ (25 / 26 : ℝ) ^ 51 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 26 q a
  · linarith
  have hcneg : menuCoeff t 26 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-26 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 26 - 25 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-26 : ℝ) / Z₁₁) * (26 - 25 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (26 : ℝ) / 25 < q a / μ := by
    have h1 : 26 < (25 * q a) / μ := by linarith [hbracket]
    have h2 : 26 * μ < 25 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 26 / 25 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-26 : ℝ) = q a₀ ^ (-26 : ℝ) * x ^ (-26 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-26 : ℝ) / Z₁₁ ≤ x ^ (-26 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-26 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 25 * q a / q a₀ - 26 = 25 * x - 26 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-26 : ℝ) / Z₁₁) * (26 - 25 * q a / μ)) =
        (q a ^ (-26 : ℝ) / Z₁₁) * (25 * q a / μ - 26) := by ring
    _ ≤ (q a ^ (-26 : ℝ) / Z₁₁) * (25 * q a / q a₀ - 26) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 25 * q a / μ = 25 * (q a / μ) := by ring
      have h2q0 : 25 * q a / q a₀ = 25 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-26 : ℝ) / Z₁₁) * (25 * x - 26) := by rw [hfactor]
    _ ≤ x ^ (-26 : ℝ) * (25 * x - 26) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (25 / 26) ^ 51 := rpow_neg_twentySix_mul_le hx

lemma neg_twentySix_constant_le_18_125 : (25 / 26 : ℝ) ^ 51 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentySix_le_twentySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 26 q a|) ≤ twentySixCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentySixPos - 1 = twentySixCap := by
    dsimp [twentySixPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 26 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentySixPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentySix_le_twentySixPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentySix_le ht hq ha₀ hmin ha).trans
      neg_twentySix_constant_le_18_125)
    one_le_twentySixPos one_add_negTwentySix_le_twentySixPos

lemma menuMeanBound_fin_three_twentySix_twentySixCap :
    MenuMeanBound (Fin 3) 3 26 twentySixCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentySix_le_twentySixCap ht hcard hq

lemma universalMenuBound_three_twentySix_twentySixCap :
    UniversalMenuBound 3 26 twentySixCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentySix_le_twentySixCap ht hcard hq

lemma sharpMenuConstant_three_twentySix_le_twentySixCap :
    sharpMenuConstant 3 26 ≤ twentySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentySix_twentySixCap

noncomputable def twentySixRationalWitnessValue : ℝ := fTwentySix maximizerUpperTwentySix

lemma sum_abs_menuCoeff_twentySix_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 26
      (witnessQ maximizerUpperTwentySix) a|) = twentySixRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentySix_twoLevel_of_eleven_tenths_le
    (by norm_num [maximizerUpperTwentySix] : 11 / 10 ≤ maximizerUpperTwentySix)]
  rfl

lemma twentySixRationalWitnessValue_le_sharpMenuConstant :
    twentySixRationalWitnessValue ≤ sharpMenuConstant 3 26 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 26) (c := twentySixRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentySix)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentySix]) i)
    sum_abs_menuCoeff_twentySix_twoLevel_maximizerUpper

lemma twentySixWitnessValue_le_twentySixRationalWitnessValue :
    twentySixWitnessValue ≤ twentySixRationalWitnessValue := by
  norm_num [twentySixWitnessValue, maximumLowerTwentySix, twentySixRationalWitnessValue,
    fTwentySix, fTwentySixNum, fTwentySixDen, maximizerUpperTwentySix]

lemma twentySixWitnessValue_le_sharpMenuConstant :
    twentySixWitnessValue ≤ sharpMenuConstant 3 26 :=
  twentySixWitnessValue_le_twentySixRationalWitnessValue.trans
    twentySixRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentySix_bracket_twentySixCap :
    twentySixWitnessValue ≤ sharpMenuConstant 3 26 ∧
      sharpMenuConstant 3 26 ≤ twentySixCap :=
  ⟨twentySixWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentySix_le_twentySixCap⟩

lemma twentySixCap_bracket_width :
    twentySixCap - twentySixWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentySixCap, twentySixWitnessValue, maximumUpperTwentySix, maximumLowerTwentySix]

lemma twentySixCap_eq_explicit : twentySixCap = 1327199401789620 / 1000000000000000 := by
  rfl

lemma twentySixPos_eq_explicit : twentySixPos = 2327199401789620 / 2000000000000000 := by
  norm_num [twentySixPos, twentySixCap, maximumUpperTwentySix]

lemma twentySixCap_lt_four_thirds : twentySixCap < 4 / 3 := by
  norm_num [twentySixCap, maximumUpperTwentySix]

lemma sharpMenuConstant_three_twentySix_lt_four_thirds :
    sharpMenuConstant 3 26 < 4 / 3 :=
  sharpMenuConstant_three_twentySix_le_twentySixCap.trans_lt twentySixCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentySix_explicit :
    MenuMeanBound (Fin 3) 3 26 (1327199401789620 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentySix_le_twentySixCap (A := Fin 3) ht hcard hq
  norm_num [twentySixCap, maximumUpperTwentySix] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentySix_bracket_explicit :
    (1327199401789619 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 26 ∧
      sharpMenuConstant 3 26 ≤ 1327199401789620 / 1000000000000000 := by
  simpa only [twentySixWitnessValue, twentySixCap, maximumLowerTwentySix, maximumUpperTwentySix] using
    sharpMenuConstant_three_twentySix_bracket_twentySixCap

end SafeAgents.Rough.Cap4.ThreeActionTwentySixTightM8

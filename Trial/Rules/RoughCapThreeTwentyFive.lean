import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-five: exact two-level scalar classification

The exponent-twenty-five maximizer lies in `[10/9, 3/2)`, so the classified domain is
`[10/9, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyFiveNum (r : ℝ) : ℝ :=
  r ^ 49 + 98 * r ^ 25 - 98 * r ^ 24 - 4

noncomputable def fTwentyFiveDen (r : ℝ) : ℝ := (r ^ 25 + 2) * (r ^ 24 + 2)

noncomputable def fTwentyFive (r : ℝ) : ℝ := fTwentyFiveNum r / fTwentyFiveDen r

noncomputable def critTwentyFive (r : ℝ) : ℝ :=
  576 * r ^ 50 - 625 * r ^ 49 - 196 * r ^ 25 - 2500 * r + 2304

noncomputable def critTwentyFiveDeriv (r : ℝ) : ℝ :=
  28800 * r ^ 49 - 30625 * r ^ 48 - 4900 * r ^ 24 - 2500

noncomputable def capNormTwentyFive (t : ℝ) : ℝ :=
  25 / (1 + 2 * t ^ 25) - 24 / (1 + 2 * t ^ 24)

lemma menuCoeff_twentyFive_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 25 (witnessQ r) a =
      if a = 0 then
        r ^ 24 * (r ^ 25 + 50 * r - 48) / ((r ^ 25 + 2) * (r ^ 24 + 2))
      else
        (-24 * r ^ 25 + 25 * r ^ 24 + 2) / ((r ^ 25 + 2) * (r ^ 24 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyFiveDeriv_pos_of_ten_ninths_le {r : ℝ} (hr : 10 / 9 ≤ r) :
    0 < critTwentyFiveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 24 :=
    (by norm_num : (8 : ℝ) ≤ (10 / 9 : ℝ) ^ 24).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 / 9) hr 24)
  have hlin : (2750 / 2 : ℝ) ≤ 28800 * r - 30625 := by linarith
  have h38 : (8 : ℝ) * r ^ 24 ≤ r ^ 48 := by
    calc
      (8 : ℝ) * r ^ 24 ≤ r ^ 24 * r ^ 24 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 24)
      _ = r ^ 48 := by ring
  have hmul : (2750 / 2 : ℝ) * (8 * r ^ 24) ≤
      (28800 * r - 30625) * r ^ 48 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 24)
    · linarith
  have hid : (28800 * r - 30625) * r ^ 48 =
      28800 * r ^ 49 - 30625 * r ^ 48 := by ring
  unfold critTwentyFiveDeriv
  rw [← hid]
  linarith



lemma twentyFive_negative_numerator_neg {r : ℝ} (hr : 10 / 9 ≤ r) :
    -24 * r ^ 25 + 25 * r ^ 24 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 24 :=
    (by norm_num : (8 : ℝ) ≤ (10 / 9 : ℝ) ^ 24).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 / 9) hr 24)
  have hlin : (5 / 4 : ℝ) ≤ 24 * r - 25 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 24 * (24 * r - 25) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -24 * r ^ 25 + 25 * r ^ 24 + 2 =
      2 - r ^ 24 * (24 * r - 25) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyFiveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyFiveDen r := by
  unfold fTwentyFiveDen
  positivity

lemma fTwentyFive_inv_eq_capNormTwentyFive {t : ℝ} (ht : 0 < t) :
    fTwentyFive (1 / t) = 2 * capNormTwentyFive t - 1 := by
  unfold fTwentyFive fTwentyFiveNum fTwentyFiveDen capNormTwentyFive
  field_simp [ht.ne']
  ring

/-- On `r ≥ 10/9`, the exponent-twenty-five absolute coefficient sum is `fTwentyFive`. -/
lemma sum_abs_menuCoeff_twentyFive_twoLevel_of_ten_ninths_le {r : ℝ}
    (hr : 10 / 9 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 25
      (witnessQ r) a|) = fTwentyFive r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 25 + 2) * (r ^ 24 + 2) := by positivity
  have hc0num : 0 < r ^ 24 * (r ^ 25 + 50 * r - 48) := by
    apply mul_pos (pow_pos hrpos 24)
    nlinarith [pow_pos hrpos 25]
  have hc0 : 0 < r ^ 24 * (r ^ 25 + 50 * r - 48) /
      ((r ^ 25 + 2) * (r ^ 24 + 2)) := div_pos hc0num hD
  have hcrnum : -24 * r ^ 25 + 25 * r ^ 24 + 2 < 0 :=
    twentyFive_negative_numerator_neg hr
  have hcr : (-(24 * r ^ 25) + 25 * r ^ 24 + 2) /
      ((r ^ 25 + 2) * (r ^ 24 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyFive_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyFive fTwentyFiveNum fTwentyFiveDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyFiveNum (r : ℝ) :
    HasDerivAt fTwentyFiveNum (49 * r ^ 48 + 2450 * r ^ 24 - 2352 * r ^ 23) r := by
  unfold fTwentyFiveNum
  convert (((hasDerivAt_pow 49 r).add ((hasDerivAt_pow 25 r).const_mul (98 : ℝ))).sub
    ((hasDerivAt_pow 24 r).const_mul (98 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyFive
      (-4 * r ^ 23 * critTwentyFive r / ((r ^ 25 + 2) ^ 2 * (r ^ 24 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyFiveNum (49 * r ^ 48 + 2450 * r ^ 24 - 2352 * r ^ 23) r :=
    hasDerivAt_fTwentyFiveNum r
  have hD : HasDerivAt fTwentyFiveDen
      ((25 * r ^ 24) * (r ^ 24 + 2) + (r ^ 25 + 2) * (24 * r ^ 23)) r := by
    unfold fTwentyFiveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 25 + 2) (25 * r ^ 24) r := by
      simpa using (hasDerivAt_pow 25 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 24 + 2) (24 * r ^ 23) r := by
      simpa using (hasDerivAt_pow 24 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyFiveDen r ≠ 0 := (fTwentyFiveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyFive
  refine h.congr_deriv ?_
  unfold critTwentyFive fTwentyFiveNum fTwentyFiveDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyFive (r : ℝ) :
    HasDerivAt critTwentyFive (critTwentyFiveDeriv r) r := by
  unfold critTwentyFive critTwentyFiveDeriv
  convert (((((hasDerivAt_pow 50 r).const_mul (576 : ℝ)).sub
    ((hasDerivAt_pow 49 r).const_mul (625 : ℝ))).sub
    ((hasDerivAt_pow 25 r).const_mul (196 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (2500 : ℝ))) |>.add_const 2304 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyFive : StrictMonoOn critTwentyFive (Set.Ici (10 / 9 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (10 / 9 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyFive r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyFive r).hasDerivWithinAt
  · intro r hr
    have hr' : 10 / 9 ≤ r := interior_subset hr
    exact critTwentyFiveDeriv_pos_of_ten_ninths_le hr'


noncomputable def maximizerLowerTwentyFive : ℝ := 1114458272834453161 / 1000000000000000000
noncomputable def maximizerUpperTwentyFive : ℝ := 1114458272834453162 / 1000000000000000000

lemma maximizerTwentyFive_interval_width :
    maximizerUpperTwentyFive - maximizerLowerTwentyFive = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyFive, maximizerLowerTwentyFive]

lemma critTwentyFive_lower_neg : critTwentyFive maximizerLowerTwentyFive < 0 := by
  norm_num [critTwentyFive, maximizerLowerTwentyFive]

lemma critTwentyFive_upper_pos : 0 < critTwentyFive maximizerUpperTwentyFive := by
  norm_num [critTwentyFive, maximizerUpperTwentyFive]

lemma exists_critTwentyFive_root :
    ∃ r ∈ Ioo maximizerLowerTwentyFive maximizerUpperTwentyFive, critTwentyFive r = 0 := by
  have hcont : ContinuousOn critTwentyFive
      (Icc maximizerLowerTwentyFive maximizerUpperTwentyFive) := by
    unfold critTwentyFive
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyFive maximizerLowerTwentyFive)
      (critTwentyFive maximizerUpperTwentyFive) := by
    constructor
    · exact critTwentyFive_lower_neg.le
    · exact critTwentyFive_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyFive, maximizerUpperTwentyFive] :
      maximizerLowerTwentyFive ≤ maximizerUpperTwentyFive) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyFive := by
    intro h
    subst r
    exact (ne_of_lt critTwentyFive_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyFive := by
    intro h
    subst r
    exact (ne_of_gt critTwentyFive_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyFive_neg_of_lt_root {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyFive r₀ = 0) : critTwentyFive r < 0 := by
  have hlt := strictMonoOn_critTwentyFive hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyFive_pos_of_root_lt {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyFive r₀ = 0) : 0 < critTwentyFive r := by
  have hlt := strictMonoOn_critTwentyFive hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyFive_Ici : ContinuousOn fTwentyFive (Set.Ici (10 / 9 : ℝ)) := by
  intro r hr
  change 10 / 9 ≤ r at hr
  exact (hasDerivAt_fTwentyFive (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyFive_pos_of_lt_root {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyFive r₀ = 0) : 0 < deriv fTwentyFive r := by
  rw [(hasDerivAt_fTwentyFive (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyFive_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 23 * critTwentyFive r := by
    have hpos : 0 < (4 * r ^ 23) * (-critTwentyFive r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyFive_neg_of_root_lt {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyFive r₀ = 0) : deriv fTwentyFive r < 0 := by
  rw [(hasDerivAt_fTwentyFive (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyFive_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 23 * critTwentyFive r < 0 := by
    have hpos : 0 < (4 * r ^ 23) * critTwentyFive r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyFive maximizerUpperTwentyFive,
      critTwentyFive r₀ = 0 ∧
      IsMaxOn fTwentyFive (Set.Ici (10 / 9 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (10 / 9 : ℝ), r ≠ r₀ → fTwentyFive r < fTwentyFive r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyFive_root
  have hr₀2 : 10 / 9 ≤ r₀ := by
    have hlow : 10 / 9 ≤ maximizerLowerTwentyFive := by
      norm_num [maximizerLowerTwentyFive]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyFive (Icc (10 / 9 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (10 / 9 : ℝ) r₀)
    · exact continuousOn_fTwentyFive_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyFive_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyFive (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyFive_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 10 / 9 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyFive_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (10 / 9 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueTwentyFiveNum (r : ℝ) : ℝ :=
  49 * r ^ 25 + 2450 * r - 2352

noncomputable def criticalValueTwentyFiveDen (r : ℝ) : ℝ :=
  49 * r ^ 25 + 50 * r + 48

noncomputable def criticalValueTwentyFive (r : ℝ) : ℝ :=
  criticalValueTwentyFiveNum r / criticalValueTwentyFiveDen r

lemma criticalValueTwentyFiveDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyFiveDen r := by
  unfold criticalValueTwentyFiveDen
  positivity

lemma fTwentyFive_eq_criticalValueTwentyFive_of_critTwentyFive_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyFive r = 0) : fTwentyFive r = criticalValueTwentyFive r := by
  have hD : 0 < fTwentyFiveDen r := fTwentyFiveDen_pos hr
  have hB : 0 < criticalValueTwentyFiveDen r := criticalValueTwentyFiveDen_pos hr.le
  change fTwentyFiveNum r / fTwentyFiveDen r = criticalValueTwentyFiveNum r / criticalValueTwentyFiveDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyFiveNum r * criticalValueTwentyFiveDen r -
      criticalValueTwentyFiveNum r * fTwentyFiveDen r = 4 * critTwentyFive r := by
    unfold fTwentyFiveNum fTwentyFiveDen criticalValueTwentyFiveNum criticalValueTwentyFiveDen critTwentyFive
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyFiveNum (r : ℝ) :
    HasDerivAt criticalValueTwentyFiveNum (1225 * r ^ 24 + 2450) r := by
  unfold criticalValueTwentyFiveNum
  convert (((hasDerivAt_pow 25 r).const_mul (49 : ℝ)).add
    ((hasDerivAt_id r).const_mul (2450 : ℝ))) |>.sub_const 2352 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyFiveDen (r : ℝ) :
    HasDerivAt criticalValueTwentyFiveDen (1225 * r ^ 24 + 50) r := by
  unfold criticalValueTwentyFiveDen
  convert (((hasDerivAt_pow 25 r).const_mul (49 : ℝ)).add
    ((hasDerivAt_id r).const_mul (50 : ℝ))) |>.add_const 48 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyFive {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyFive
      (117600 * (-24 * r ^ 25 + 25 * r ^ 24 + 2) / (criticalValueTwentyFiveDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyFiveNum (1225 * r ^ 24 + 2450) r :=
    hasDerivAt_criticalValueTwentyFiveNum r
  have hD : HasDerivAt criticalValueTwentyFiveDen (1225 * r ^ 24 + 50) r :=
    hasDerivAt_criticalValueTwentyFiveDen r
  have hne : criticalValueTwentyFiveDen r ≠ 0 := (criticalValueTwentyFiveDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyFive
  refine h.congr_deriv ?_
  have hB : 0 < 49 * r ^ 25 + 50 * r + 48 := by positivity
  unfold criticalValueTwentyFiveNum criticalValueTwentyFiveDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyFive :
    StrictAntiOn criticalValueTwentyFive (Set.Ici (10 / 9 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (10 / 9 : ℝ))
  · intro r hr
    change 10 / 9 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyFive (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 10 / 9 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyFive hr0).deriv]
    have hnum : 117600 * (-24 * r ^ 25 + 25 * r ^ 24 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyFive_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyFiveDen_pos hr0))


noncomputable def maximumLowerTwentyFive : ℝ := 1327188607754803 / 1000000000000000
noncomputable def maximumUpperTwentyFive : ℝ := 1327188607754804 / 1000000000000000
noncomputable def twentyFiveWitnessValue : ℝ := maximumLowerTwentyFive
noncomputable def twentyFiveCap : ℝ := maximumUpperTwentyFive
noncomputable def twentyFivePos : ℝ := (twentyFiveCap + 1) / 2

lemma maximumLowerTwentyFive_le_criticalValueTwentyFive_upper :
    maximumLowerTwentyFive ≤ criticalValueTwentyFive maximizerUpperTwentyFive := by
  norm_num [maximumLowerTwentyFive, criticalValueTwentyFive, criticalValueTwentyFiveNum,
    criticalValueTwentyFiveDen, maximizerUpperTwentyFive]

lemma criticalValueTwentyFive_lower_le_maximumUpperTwentyFive :
    criticalValueTwentyFive maximizerLowerTwentyFive ≤ maximumUpperTwentyFive := by
  norm_num [maximumUpperTwentyFive, criticalValueTwentyFive, criticalValueTwentyFiveNum,
    criticalValueTwentyFiveDen, maximizerLowerTwentyFive]

lemma fTwentyFive_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyFive maximizerUpperTwentyFive)
    (hroot : critTwentyFive r₀ = 0) :
    maximumLowerTwentyFive ≤ fTwentyFive r₀ ∧ fTwentyFive r₀ ≤ maximumUpperTwentyFive := by
  have hLdom : 10 / 9 ≤ maximizerLowerTwentyFive := by
    norm_num [maximizerLowerTwentyFive]
  have hUdom : 10 / 9 ≤ maximizerUpperTwentyFive := by
    norm_num [maximizerUpperTwentyFive]
  have hrdom : 10 / 9 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyFive_eq_criticalValueTwentyFive_of_critTwentyFive_eq_zero hrpos hroot
  have hlower : criticalValueTwentyFive maximizerUpperTwentyFive ≤ fTwentyFive r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyFive hrdom hUdom hr₀.2).le
  have hupper : fTwentyFive r₀ ≤ criticalValueTwentyFive maximizerLowerTwentyFive := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyFive hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyFive_le_criticalValueTwentyFive_upper.trans hlower,
    hupper.trans criticalValueTwentyFive_lower_le_maximumUpperTwentyFive⟩

theorem exists_twoLevelTwentyFive_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyFive maximizerUpperTwentyFive,
      critTwentyFive r₀ = 0 ∧
      IsMaxOn fTwentyFive (Set.Ici (10 / 9 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (10 / 9 : ℝ), r ≠ r₀ → fTwentyFive r < fTwentyFive r₀) ∧
      maximumLowerTwentyFive ≤ fTwentyFive r₀ ∧ fTwentyFive r₀ ≤ maximumUpperTwentyFive := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyFive_unique_maximizer
  have hbounds := fTwentyFive_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyFive_value_width :
    maximumUpperTwentyFive - maximumLowerTwentyFive = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyFive, maximumLowerTwentyFive]

lemma fTwentyFive_le_sharpMenuConstant {r : ℝ} (hr : 10 / 9 ≤ r) :
    fTwentyFive r ≤ sharpMenuConstant 3 25 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 25) (c := fTwentyFive r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyFive_twoLevel_of_ten_ninths_le hr)

lemma maximumLowerTwentyFive_le_sharpMenuConstant :
    maximumLowerTwentyFive ≤ sharpMenuConstant 3 25 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyFive_root
  have hLdom : 10 / 9 ≤ maximizerLowerTwentyFive := by
    norm_num [maximizerLowerTwentyFive]
  have hrdom : 10 / 9 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyFive_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyFive_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58179/50000`. Every coefficient after shifting by `9/10` is nonnegative. -/
lemma capNormTwentyFive_le_complementCap {t : ℝ} (ht : 9 / 10 ≤ t) :
    capNormTwentyFive t ≤ 58179 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 25 := by positivity
  have hB : 0 < 1 + 2 * t ^ 24 := by positivity
  have hg : capNormTwentyFive t =
      (1 + 50 * t ^ 24 - 48 * t ^ 25) /
        ((1 + 2 * t ^ 25) * (1 + 2 * t ^ 24)) := by
    unfold capNormTwentyFive
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 9 / 10 := by linarith
  have hcert : (58179 / 50000 : ℝ) *
        ((1 + 2 * t ^ 25) * (1 + 2 * t ^ 24)) -
        (1 + 50 * t ^ 24 - 48 * t ^ 25) =
        (58179/12500 : ℝ) * (t - 9 / 10) ^ 49 +
        (25656939/125000 : ℝ) * (t - 9 / 10) ^ 48 +
        (692737353/156250 : ℝ) * (t - 9 / 10) ^ 47 +
        (97675966773/1562500 : ℝ) * (t - 9 / 10) ^ 46 +
        (20218925122011/31250000 : ℝ) * (t - 9 / 10) ^ 45 +
        (1637732934882891/312500000 : ℝ) * (t - 9 / 10) ^ 44 +
        (54045186851135403/1562500000 : ℝ) * (t - 9 / 10) ^ 43 +
        (2987926758769914423/15625000000 : ℝ) * (t - 9 / 10) ^ 42 +
        (564718157407513825947/625000000000 : ℝ) * (t - 9 / 10) ^ 41 +
        (23153444453708066863827/6250000000000 : ℝ) * (t - 9 / 10) ^ 40 +
        (208381000083372601774443/15625000000000 : ℝ) * (t - 9 / 10) ^ 39 +
        (6649248275387616656620863/156250000000000 : ℝ) * (t - 9 / 10) ^ 38 +
        (379007151697094149427389191/3125000000000000 : ℝ) * (t - 9 / 10) ^ 37 +
        (9708413962702488596870815431/31250000000000000 : ℝ) * (t - 9 / 10) ^ 36 +
        (112340218711271653763790864273/156250000000000000 : ℝ) * (t - 9 / 10) ^ 35 +
        (2359144592936704729039608149733/1562500000000000000 : ℝ) * (t - 9 / 10) ^ 34 +
        (360949122719315823543060046909149/125000000000000000000 : ℝ) * (t - 9 / 10) ^ 33 +
        (6305993496919811740722872584236309/1250000000000000000000 : ℝ) * (t - 9 / 10) ^ 32 +
        (6305993496919811740722872584236309/781250000000000000000 : ℝ) * (t - 9 / 10) ^ 31 +
        (92598536086348814508509550052733169/7812500000000000000000 : ℝ) * (t - 9 / 10) ^ 30 +
        (2500160474331417991729757851423795563/156250000000000000000000 : ℝ) * (t - 9 / 10) ^ 29 +
        (31073423038119052182926990439124316283/1562500000000000000000000 : ℝ) * (t - 9 / 10) ^ 28 +
        (177965968309227298865854581605893811439/7812500000000000000000000 : ℝ) * (t - 9 / 10) ^ 27 +
        (1880249143440966679321854927401399833899/78125000000000000000000000 : ℝ) * (t - 9 / 10) ^ 26 +
        (73329716594354972868552342168654593522061/3125000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 25 +
        (659967449381675812566971079517891341698549/31250000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 24 +
        (1370701626443446469850632242075620478912371/78125000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 23 +
        (10508712520289851100104847189246423671661511/781250000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 22 +
        (148623224542669927287197124533627991927784227/15625000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 21 +
        (968613588315662908679965742650196223253490307/156250000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 20 +
        (2905842946413032873718647227950588669760470921/781250000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 19 +
        (16029053141731191441427658902566150404162597661/7812500000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 18 +
        (1298367564642657266982768496107858182737170410541/1250000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 17 +
        (6019923359238915134491633481954615210872335539781/12500000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 16 +
        (3187373452578110803821844490446560993991236462237/15625000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 15 +
        (12298058737550436973492399463151020976823340640057/156250000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 14 +
        (86159364387225619318800646242057146837763384480399/3125000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 13 +
        (273029578819815493161705679332991518378873404978559/31250000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 12 +
        (389944437107439810541138087736356368222609575495847/156250000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 11 +
        (1001003087443946599305560653869212319334316614720227/1562500000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 10 +
        (9222169914728007258764155388572910874008849532482043/62500000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 9 +
        (19064550844608994784619621956997701970602849076366963/625000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 8 +
        (8853361340085572073629073661927586558829792461300127/1562500000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 7 +
        (14722226026284044708767145442765998911773881978183907/15625000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 6 +
        (42946941018819937251047625849516542783444983037360499/312500000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 5 +
        (52125161617522663873493689997016542783444983037360499/3125000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 4 +
        (23667761323535239034594444116767342828304558579836717/15625000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 3 +
        (12672299869143003235617777639153579922643044290544497/156250000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 2 +
        (5080061213633650337239036223710739767929132871633491/12500000000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 1 +
        (64548442985973168141069943681564447170657058055131/125000000000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 0 := by
    ring
  have hpoly : 0 ≤ (58179 / 50000 : ℝ) *
      ((1 + 2 * t ^ 25) * (1 + 2 * t ^ 24)) -
      (1 + 50 * t ^ 24 - 48 * t ^ 25) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyFivePos : 1 ≤ twentyFivePos := by
  norm_num [twentyFivePos, twentyFiveCap, maximumUpperTwentyFive]

lemma complementCap_le_twentyFivePos : 58179 / 50000 ≤ twentyFivePos := by
  norm_num [twentyFivePos, twentyFiveCap, maximumUpperTwentyFive]

lemma one_add_negTwentyFive_le_twentyFivePos : 1 + 18 / 125 ≤ twentyFivePos := by
  norm_num [twentyFivePos, twentyFiveCap, maximumUpperTwentyFive]

lemma capNormTwentyFive_le_twentyFivePos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyFive t ≤ twentyFivePos := by
  by_cases hsmall : t ≤ 9 / 10
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyFive 0 = 1 := by norm_num [capNormTwentyFive]
      rw [h0]
      exact one_le_twentyFivePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyFive_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (10 / 9 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyFive (1 / t) ≤ fTwentyFive r₀ := hmax hmem
      rw [fTwentyFive_inv_eq_capNormTwentyFive htpos] at hle
      have hup' : fTwentyFive r₀ ≤ twentyFiveCap := by simpa [twentyFiveCap] using hup
      dsimp [twentyFivePos]
      linarith
  · have hlarge : 9 / 10 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyFive_le_complementCap hlarge).trans complementCap_le_twentyFivePos


lemma power_mean_twentyFive_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 24 + v ^ 24) ^ 25 ≤ 2 * (u ^ 25 + v ^ 25) ^ 24 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 24, v ^ 24]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (25 : ℝ) / 24) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 24) ^ ((25 : ℝ) / 24) = u ^ 25 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 24) ^ ((25 : ℝ) / 24) = v ^ 25 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 24 + 1 / 2 * v ^ 24
  let B : ℝ := 1 / 2 * u ^ 25 + 1 / 2 * v ^ 25
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((25 : ℝ) / 24) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 24
  have hleft : (A ^ ((25 : ℝ) / 24)) ^ (24 : ℕ) = A ^ (25 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 24 + 1 / 2 * v ^ 24 = (u ^ 24 + v ^ 24) / 2 by ring,
    show 1 / 2 * u ^ 25 + 1 / 2 * v ^ 25 = (u ^ 25 + v ^ 25) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyFive_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 25 q a =
      25 / (∑ b ∈ t, (q a / q b) ^ 25) -
        24 / (∑ b ∈ t, (q a / q b) ^ 24) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-24 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-25 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 24 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 25 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-24 : ℝ) = ((q b) ^ 24)⁻¹ := by
    rw [show (-24 : ℝ) = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-25 : ℝ) = ((q b) ^ 25)⁻¹ := by
    rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 24) =
      q a ^ 24 * ∑ b ∈ t, q b ^ (-24 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 24) = ∑ b ∈ t, q a ^ 24 * ((q b) ^ 24)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 24 * ∑ b ∈ t, ((q b) ^ 24)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 24 * ∑ b ∈ t, q b ^ (-24 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 25) =
      q a ^ 25 * ∑ b ∈ t, q b ^ (-25 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 25) = ∑ b ∈ t, q a ^ 25 * ((q b) ^ 25)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 25 * ∑ b ∈ t, ((q b) ^ 25)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 25 * ∑ b ∈ t, q b ^ (-25 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-five coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyFive_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 25 q a =
      25 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25) -
        24 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 24) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 24) =
          (q a / q a) ^ 24 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 24) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 25) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 25) =
          (q a / q a) ^ 25 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 25) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 25 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyFive_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-five coefficient on at most three actions is at most
`twentyFivePos`. -/
lemma menuCoeff_twentyFive_le_twentyFivePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 25 q a ≤ twentyFivePos := by
  classical
  rw [menuCoeff_twentyFive_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 24) (c := twentyFivePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyFive_two hu hv)
      (fun u hu => by simpa [capNormTwentyFive] using capNormTwentyFive_le_twentyFivePos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-24 : ℝ)) / (∑ a ∈ t, q a ^ (-25 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-25 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-25 : ℝ) ≤ q a ^ (-24 : ℝ) := by
    intro a ha
    rw [show (-24 : ℝ) = 1 + (-25) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyFive_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 25 q a =
      (q a ^ (-25 : ℝ) / (∑ b ∈ t, q b ^ (-25 : ℝ))) *
        (25 - 24 * q a / ((∑ b ∈ t, q b ^ (-24 : ℝ)) /
          (∑ b ∈ t, q b ^ (-25 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-24 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-25 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-24 : ℝ) = q a * q a ^ (-25 : ℝ) := by
    rw [show (-24 : ℝ) = 1 + (-25) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 625/576`. -/
lemma rpow_neg_twentyFive_mul_le {x : ℝ} (hx : 25 / 24 ≤ x) :
    x ^ (-25 : ℝ) * (24 * x - 25) ≤ (24 / 25) ^ 49 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-25 : ℝ) = (x ^ (25 : ℕ))⁻¹ := by
    rw [show (-25 : ℝ) = -((25 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (25 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (24 / 25 : ℝ) ^ 49 * x ^ 25 - (24 * x - 25) =
      ((576 * x - 625) ^ 2 * (
        (128678466612444364135426475233736551645343308686052019744538624 : ℝ) * x ^ 23 +
        (279250144558255998557783149378768558258123499752717056737280000 : ℝ) * x ^ 22 +
        (454508698825286455985975178025339450289914550378771251200000000 : ℝ) * x ^ 21 +
        (657564668439361192109339088578326750998140263858176000000000000 : ℝ) * x ^ 20 +
        (891879161837241200235106185680239191349474099200000000000000000 : ℝ) * x ^ 19 +
        (1161300991975574479472794512604478113736294400000000000000000000 : ℝ) * x ^ 18 +
        (1470107592561671975605751155279106408448000000000000000000000000 : ℝ) * x ^ 17 +
        (1823050089982232112606338238193336320000000000000000000000000000 : ℝ) * x ^ 16 +
        (2225402941872841934333908982169600000000000000000000000000000000 : ℝ) * x ^ 15 +
        (2683018593114440989503651840000000000000000000000000000000000000 : ℝ) * x ^ 14 +
        (3202387643691281562992640000000000000000000000000000000000000000 : ℝ) * x ^ 13 +
        (3790705070657293516800000000000000000000000000000000000000000000 : ℝ) * x ^ 12 +
        (4455943098826752000000000000000000000000000000000000000000000000 : ℝ) * x ^ 11 +
        (5206931372160000000000000000000000000000000000000000000000000000 : ℝ) * x ^ 10 +
        (6053445140625000000000000000000000000000000000000000000000000000 : ℝ) * x ^ 9 +
        (7006302246093750000000000000000000000000000000000000000000000000 : ℝ) * x ^ 8 +
        (8077469766139984130859375000000000000000000000000000000000000000 : ℝ) * x ^ 7 +
        (9280181257054209709167480468750000000000000000000000000000000000 : ℝ) * x ^ 6 +
        (10629065627654199488461017608642578125000000000000000000000000000 : ℝ) * x ^ 5 +
        (12140288774276086769532412290573120117187500000000000000000000000 : ℝ) * x ^ 4 +
        (13831709215483822816850079107098281383514404296875000000000000000 : ℝ) * x ^ 3 +
        (15723049083407950043955736418865853920578956604003906250000000000 : ℝ) * x ^ 2 +
        (17836081958174659239414749922758574030012823641300201416015625000 : ℝ) * x ^ 1 +
        (20194839173657902218540251271239327479634084738790988922119140625 : ℝ) * x ^ 0) / 315544362088404722164691426113114491869282574043609201908111572265625) := by
    ring_nf
  have hnonneg : 0 ≤ (24 / 25 : ℝ) ^ 49 * x ^ 25 - (24 * x - 25) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyFive_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 25 q a ≤ (24 / 25) ^ 49 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-24 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-25 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-25 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 25 q a =
      (q a ^ (-25 : ℝ) / Z₁₁) * (25 - 24 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyFive_eq_ratio ht hq ha
  have hM : 0 ≤ (24 / 25 : ℝ) ^ 49 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 25 q a
  · linarith
  have hcneg : menuCoeff t 25 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-25 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 25 - 24 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-25 : ℝ) / Z₁₁) * (25 - 24 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (25 : ℝ) / 24 < q a / μ := by
    have h1 : 25 < (24 * q a) / μ := by linarith [hbracket]
    have h2 : 25 * μ < 24 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 25 / 24 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-25 : ℝ) = q a₀ ^ (-25 : ℝ) * x ^ (-25 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-25 : ℝ) / Z₁₁ ≤ x ^ (-25 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-25 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 24 * q a / q a₀ - 25 = 24 * x - 25 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-25 : ℝ) / Z₁₁) * (25 - 24 * q a / μ)) =
        (q a ^ (-25 : ℝ) / Z₁₁) * (24 * q a / μ - 25) := by ring
    _ ≤ (q a ^ (-25 : ℝ) / Z₁₁) * (24 * q a / q a₀ - 25) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 24 * q a / μ = 24 * (q a / μ) := by ring
      have h2q0 : 24 * q a / q a₀ = 24 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-25 : ℝ) / Z₁₁) * (24 * x - 25) := by rw [hfactor]
    _ ≤ x ^ (-25 : ℝ) * (24 * x - 25) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (24 / 25) ^ 49 := rpow_neg_twentyFive_mul_le hx

lemma neg_twentyFive_constant_le_18_125 : (24 / 25 : ℝ) ^ 49 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyFive_le_twentyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 25 q a|) ≤ twentyFiveCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyFivePos - 1 = twentyFiveCap := by
    dsimp [twentyFivePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 25 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyFivePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyFive_le_twentyFivePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyFive_le ht hq ha₀ hmin ha).trans
      neg_twentyFive_constant_le_18_125)
    one_le_twentyFivePos one_add_negTwentyFive_le_twentyFivePos

lemma menuMeanBound_fin_three_twentyFive_twentyFiveCap :
    MenuMeanBound (Fin 3) 3 25 twentyFiveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyFive_le_twentyFiveCap ht hcard hq

lemma universalMenuBound_three_twentyFive_twentyFiveCap :
    UniversalMenuBound 3 25 twentyFiveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyFive_le_twentyFiveCap ht hcard hq

lemma sharpMenuConstant_three_twentyFive_le_twentyFiveCap :
    sharpMenuConstant 3 25 ≤ twentyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyFive_twentyFiveCap

noncomputable def twentyFiveRationalWitnessValue : ℝ := fTwentyFive maximizerUpperTwentyFive

lemma sum_abs_menuCoeff_twentyFive_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 25
      (witnessQ maximizerUpperTwentyFive) a|) = twentyFiveRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyFive_twoLevel_of_ten_ninths_le
    (by norm_num [maximizerUpperTwentyFive] : 10 / 9 ≤ maximizerUpperTwentyFive)]
  rfl

lemma twentyFiveRationalWitnessValue_le_sharpMenuConstant :
    twentyFiveRationalWitnessValue ≤ sharpMenuConstant 3 25 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 25) (c := twentyFiveRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyFive)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyFive]) i)
    sum_abs_menuCoeff_twentyFive_twoLevel_maximizerUpper

lemma twentyFiveWitnessValue_le_twentyFiveRationalWitnessValue :
    twentyFiveWitnessValue ≤ twentyFiveRationalWitnessValue := by
  norm_num [twentyFiveWitnessValue, maximumLowerTwentyFive, twentyFiveRationalWitnessValue,
    fTwentyFive, fTwentyFiveNum, fTwentyFiveDen, maximizerUpperTwentyFive]

lemma twentyFiveWitnessValue_le_sharpMenuConstant :
    twentyFiveWitnessValue ≤ sharpMenuConstant 3 25 :=
  twentyFiveWitnessValue_le_twentyFiveRationalWitnessValue.trans
    twentyFiveRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyFive_bracket_twentyFiveCap :
    twentyFiveWitnessValue ≤ sharpMenuConstant 3 25 ∧
      sharpMenuConstant 3 25 ≤ twentyFiveCap :=
  ⟨twentyFiveWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyFive_le_twentyFiveCap⟩

lemma twentyFiveCap_bracket_width :
    twentyFiveCap - twentyFiveWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyFiveCap, twentyFiveWitnessValue, maximumUpperTwentyFive, maximumLowerTwentyFive]

lemma twentyFiveCap_eq_explicit : twentyFiveCap = 1327188607754804 / 1000000000000000 := by
  rfl

lemma twentyFivePos_eq_explicit : twentyFivePos = 2327188607754804 / 2000000000000000 := by
  norm_num [twentyFivePos, twentyFiveCap, maximumUpperTwentyFive]

lemma twentyFiveCap_lt_four_thirds : twentyFiveCap < 4 / 3 := by
  norm_num [twentyFiveCap, maximumUpperTwentyFive]

lemma sharpMenuConstant_three_twentyFive_lt_four_thirds :
    sharpMenuConstant 3 25 < 4 / 3 :=
  sharpMenuConstant_three_twentyFive_le_twentyFiveCap.trans_lt twentyFiveCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyFive_explicit :
    MenuMeanBound (Fin 3) 3 25 (1327188607754804 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyFive_le_twentyFiveCap (A := Fin 3) ht hcard hq
  norm_num [twentyFiveCap, maximumUpperTwentyFive] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyFive_bracket_explicit :
    (1327188607754803 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 25 ∧
      sharpMenuConstant 3 25 ≤ 1327188607754804 / 1000000000000000 := by
  simpa only [twentyFiveWitnessValue, twentyFiveCap, maximumLowerTwentyFive, maximumUpperTwentyFive] using
    sharpMenuConstant_three_twentyFive_bracket_twentyFiveCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyFiveTight

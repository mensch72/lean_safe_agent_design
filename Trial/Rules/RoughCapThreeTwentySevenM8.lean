import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-seven: exact two-level scalar classification

The exponent-twenty-seven maximizer lies in `[11/10, 3/2)`, so the classified domain is
`[11/10, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentySevenNum (r : ℝ) : ℝ :=
  r ^ 53 + 106 * r ^ 27 - 106 * r ^ 26 - 4

noncomputable def fTwentySevenDen (r : ℝ) : ℝ := (r ^ 27 + 2) * (r ^ 26 + 2)

noncomputable def fTwentySeven (r : ℝ) : ℝ := fTwentySevenNum r / fTwentySevenDen r

noncomputable def critTwentySeven (r : ℝ) : ℝ :=
  676 * r ^ 54 - 729 * r ^ 53 - 212 * r ^ 27 - 2916 * r + 2704

noncomputable def critTwentySevenDeriv (r : ℝ) : ℝ :=
  36504 * r ^ 53 - 38637 * r ^ 52 - 5724 * r ^ 26 - 2916

noncomputable def capNormTwentySeven (t : ℝ) : ℝ :=
  27 / (1 + 2 * t ^ 27) - 26 / (1 + 2 * t ^ 26)

lemma menuCoeff_twentySeven_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 27 (witnessQ r) a =
      if a = 0 then
        r ^ 26 * (r ^ 27 + 54 * r - 52) / ((r ^ 27 + 2) * (r ^ 26 + 2))
      else
        (-26 * r ^ 27 + 27 * r ^ 26 + 2) / ((r ^ 27 + 2) * (r ^ 26 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentySevenDeriv_pos_of_eleven_tenths_le {r : ℝ} (hr : 11 / 10 ≤ r) :
    0 < critTwentySevenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 26 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 26).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 26)
  have hlin : (7587 / 5 : ℝ) ≤ 36504 * r - 38637 := by linarith
  have h38 : (8 : ℝ) * r ^ 26 ≤ r ^ 52 := by
    calc
      (8 : ℝ) * r ^ 26 ≤ r ^ 26 * r ^ 26 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 26)
      _ = r ^ 52 := by ring
  have hmul : (7587 / 5 : ℝ) * (8 * r ^ 26) ≤
      (36504 * r - 38637) * r ^ 52 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 26)
    · linarith
  have hid : (36504 * r - 38637) * r ^ 52 =
      36504 * r ^ 53 - 38637 * r ^ 52 := by ring
  unfold critTwentySevenDeriv
  rw [← hid]
  linarith



lemma twentySeven_negative_numerator_neg {r : ℝ} (hr : 11 / 10 ≤ r) :
    -26 * r ^ 27 + 27 * r ^ 26 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 26 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 26).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 26)
  have hlin : (5 / 4 : ℝ) ≤ 26 * r - 27 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 26 * (26 * r - 27) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -26 * r ^ 27 + 27 * r ^ 26 + 2 =
      2 - r ^ 26 * (26 * r - 27) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentySevenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentySevenDen r := by
  unfold fTwentySevenDen
  positivity

lemma fTwentySeven_inv_eq_capNormTwentySeven {t : ℝ} (ht : 0 < t) :
    fTwentySeven (1 / t) = 2 * capNormTwentySeven t - 1 := by
  unfold fTwentySeven fTwentySevenNum fTwentySevenDen capNormTwentySeven
  field_simp [ht.ne']
  ring

/-- On `r ≥ 11/10`, the exponent-twenty-seven absolute coefficient sum is `fTwentySeven`. -/
lemma sum_abs_menuCoeff_twentySeven_twoLevel_of_eleven_tenths_le {r : ℝ}
    (hr : 11 / 10 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 27
      (witnessQ r) a|) = fTwentySeven r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 27 + 2) * (r ^ 26 + 2) := by positivity
  have hc0num : 0 < r ^ 26 * (r ^ 27 + 54 * r - 52) := by
    apply mul_pos (pow_pos hrpos 26)
    nlinarith [pow_pos hrpos 27]
  have hc0 : 0 < r ^ 26 * (r ^ 27 + 54 * r - 52) /
      ((r ^ 27 + 2) * (r ^ 26 + 2)) := div_pos hc0num hD
  have hcrnum : -26 * r ^ 27 + 27 * r ^ 26 + 2 < 0 :=
    twentySeven_negative_numerator_neg hr
  have hcr : (-(26 * r ^ 27) + 27 * r ^ 26 + 2) /
      ((r ^ 27 + 2) * (r ^ 26 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentySeven_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentySeven fTwentySevenNum fTwentySevenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentySevenNum (r : ℝ) :
    HasDerivAt fTwentySevenNum (53 * r ^ 52 + 2862 * r ^ 26 - 2756 * r ^ 25) r := by
  unfold fTwentySevenNum
  convert (((hasDerivAt_pow 53 r).add ((hasDerivAt_pow 27 r).const_mul (106 : ℝ))).sub
    ((hasDerivAt_pow 26 r).const_mul (106 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentySeven {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentySeven
      (-4 * r ^ 25 * critTwentySeven r / ((r ^ 27 + 2) ^ 2 * (r ^ 26 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentySevenNum (53 * r ^ 52 + 2862 * r ^ 26 - 2756 * r ^ 25) r :=
    hasDerivAt_fTwentySevenNum r
  have hD : HasDerivAt fTwentySevenDen
      ((27 * r ^ 26) * (r ^ 26 + 2) + (r ^ 27 + 2) * (26 * r ^ 25)) r := by
    unfold fTwentySevenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 27 + 2) (27 * r ^ 26) r := by
      simpa using (hasDerivAt_pow 27 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 26 + 2) (26 * r ^ 25) r := by
      simpa using (hasDerivAt_pow 26 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentySevenDen r ≠ 0 := (fTwentySevenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentySeven
  refine h.congr_deriv ?_
  unfold critTwentySeven fTwentySevenNum fTwentySevenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentySeven (r : ℝ) :
    HasDerivAt critTwentySeven (critTwentySevenDeriv r) r := by
  unfold critTwentySeven critTwentySevenDeriv
  convert (((((hasDerivAt_pow 54 r).const_mul (676 : ℝ)).sub
    ((hasDerivAt_pow 53 r).const_mul (729 : ℝ))).sub
    ((hasDerivAt_pow 27 r).const_mul (212 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (2916 : ℝ))) |>.add_const 2704 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentySeven : StrictMonoOn critTwentySeven (Set.Ici (11 / 10 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (11 / 10 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentySeven r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentySeven r).hasDerivWithinAt
  · intro r hr
    have hr' : 11 / 10 ≤ r := interior_subset hr
    exact critTwentySevenDeriv_pos_of_eleven_tenths_le hr'


noncomputable def maximizerLowerTwentySeven : ℝ := 1105378336506782854 / 1000000000000000000
noncomputable def maximizerUpperTwentySeven : ℝ := 1105378336506782855 / 1000000000000000000

lemma maximizerTwentySeven_interval_width :
    maximizerUpperTwentySeven - maximizerLowerTwentySeven = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentySeven, maximizerLowerTwentySeven]

lemma critTwentySeven_lower_neg : critTwentySeven maximizerLowerTwentySeven < 0 := by
  norm_num [critTwentySeven, maximizerLowerTwentySeven]

lemma critTwentySeven_upper_pos : 0 < critTwentySeven maximizerUpperTwentySeven := by
  norm_num [critTwentySeven, maximizerUpperTwentySeven]

lemma exists_critTwentySeven_root :
    ∃ r ∈ Ioo maximizerLowerTwentySeven maximizerUpperTwentySeven, critTwentySeven r = 0 := by
  have hcont : ContinuousOn critTwentySeven
      (Icc maximizerLowerTwentySeven maximizerUpperTwentySeven) := by
    unfold critTwentySeven
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentySeven maximizerLowerTwentySeven)
      (critTwentySeven maximizerUpperTwentySeven) := by
    constructor
    · exact critTwentySeven_lower_neg.le
    · exact critTwentySeven_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentySeven, maximizerUpperTwentySeven] :
      maximizerLowerTwentySeven ≤ maximizerUpperTwentySeven) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentySeven := by
    intro h
    subst r
    exact (ne_of_lt critTwentySeven_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentySeven := by
    intro h
    subst r
    exact (ne_of_gt critTwentySeven_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentySeven_neg_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentySeven r₀ = 0) : critTwentySeven r < 0 := by
  have hlt := strictMonoOn_critTwentySeven hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentySeven_pos_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentySeven r₀ = 0) : 0 < critTwentySeven r := by
  have hlt := strictMonoOn_critTwentySeven hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentySeven_Ici : ContinuousOn fTwentySeven (Set.Ici (11 / 10 : ℝ)) := by
  intro r hr
  change 11 / 10 ≤ r at hr
  exact (hasDerivAt_fTwentySeven (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentySeven_pos_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentySeven r₀ = 0) : 0 < deriv fTwentySeven r := by
  rw [(hasDerivAt_fTwentySeven (by linarith : 0 < r)).deriv]
  have hcrit := critTwentySeven_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 25 * critTwentySeven r := by
    have hpos : 0 < (4 * r ^ 25) * (-critTwentySeven r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentySeven_neg_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentySeven r₀ = 0) : deriv fTwentySeven r < 0 := by
  rw [(hasDerivAt_fTwentySeven (by linarith : 0 < r)).deriv]
  have hcrit := critTwentySeven_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 25 * critTwentySeven r < 0 := by
    have hpos : 0 < (4 * r ^ 25) * critTwentySeven r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentySeven maximizerUpperTwentySeven,
      critTwentySeven r₀ = 0 ∧
      IsMaxOn fTwentySeven (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentySeven r < fTwentySeven r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentySeven_root
  have hr₀2 : 11 / 10 ≤ r₀ := by
    have hlow : 11 / 10 ≤ maximizerLowerTwentySeven := by
      norm_num [maximizerLowerTwentySeven]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentySeven (Icc (11 / 10 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (11 / 10 : ℝ) r₀)
    · exact continuousOn_fTwentySeven_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentySeven_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentySeven (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentySeven_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 11 / 10 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentySeven_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentySevenNum (r : ℝ) : ℝ :=
  53 * r ^ 27 + 2862 * r - 2756

noncomputable def criticalValueTwentySevenDen (r : ℝ) : ℝ :=
  53 * r ^ 27 + 54 * r + 52

noncomputable def criticalValueTwentySeven (r : ℝ) : ℝ :=
  criticalValueTwentySevenNum r / criticalValueTwentySevenDen r

lemma criticalValueTwentySevenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentySevenDen r := by
  unfold criticalValueTwentySevenDen
  positivity

lemma fTwentySeven_eq_criticalValueTwentySeven_of_critTwentySeven_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentySeven r = 0) : fTwentySeven r = criticalValueTwentySeven r := by
  have hD : 0 < fTwentySevenDen r := fTwentySevenDen_pos hr
  have hB : 0 < criticalValueTwentySevenDen r := criticalValueTwentySevenDen_pos hr.le
  change fTwentySevenNum r / fTwentySevenDen r = criticalValueTwentySevenNum r / criticalValueTwentySevenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentySevenNum r * criticalValueTwentySevenDen r -
      criticalValueTwentySevenNum r * fTwentySevenDen r = 4 * critTwentySeven r := by
    unfold fTwentySevenNum fTwentySevenDen criticalValueTwentySevenNum criticalValueTwentySevenDen critTwentySeven
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentySevenNum (r : ℝ) :
    HasDerivAt criticalValueTwentySevenNum (1431 * r ^ 26 + 2862) r := by
  unfold criticalValueTwentySevenNum
  convert (((hasDerivAt_pow 27 r).const_mul (53 : ℝ)).add
    ((hasDerivAt_id r).const_mul (2862 : ℝ))) |>.sub_const 2756 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentySevenDen (r : ℝ) :
    HasDerivAt criticalValueTwentySevenDen (1431 * r ^ 26 + 54) r := by
  unfold criticalValueTwentySevenDen
  convert (((hasDerivAt_pow 27 r).const_mul (53 : ℝ)).add
    ((hasDerivAt_id r).const_mul (54 : ℝ))) |>.add_const 52 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentySeven {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentySeven
      (148824 * (-26 * r ^ 27 + 27 * r ^ 26 + 2) / (criticalValueTwentySevenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentySevenNum (1431 * r ^ 26 + 2862) r :=
    hasDerivAt_criticalValueTwentySevenNum r
  have hD : HasDerivAt criticalValueTwentySevenDen (1431 * r ^ 26 + 54) r :=
    hasDerivAt_criticalValueTwentySevenDen r
  have hne : criticalValueTwentySevenDen r ≠ 0 := (criticalValueTwentySevenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentySeven
  refine h.congr_deriv ?_
  have hB : 0 < 53 * r ^ 27 + 54 * r + 52 := by positivity
  unfold criticalValueTwentySevenNum criticalValueTwentySevenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentySeven :
    StrictAntiOn criticalValueTwentySeven (Set.Ici (11 / 10 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (11 / 10 : ℝ))
  · intro r hr
    change 11 / 10 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentySeven (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 11 / 10 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentySeven hr0).deriv]
    have hnum : 148824 * (-26 * r ^ 27 + 27 * r ^ 26 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentySeven_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentySevenDen_pos hr0))


noncomputable def maximumLowerTwentySeven : ℝ := 1327208997089988 / 1000000000000000
noncomputable def maximumUpperTwentySeven : ℝ := 1327208997089989 / 1000000000000000
noncomputable def twentySevenWitnessValue : ℝ := maximumLowerTwentySeven
noncomputable def twentySevenCap : ℝ := maximumUpperTwentySeven
noncomputable def twentySevenPos : ℝ := (twentySevenCap + 1) / 2

lemma maximumLowerTwentySeven_le_criticalValueTwentySeven_upper :
    maximumLowerTwentySeven ≤ criticalValueTwentySeven maximizerUpperTwentySeven := by
  norm_num [maximumLowerTwentySeven, criticalValueTwentySeven, criticalValueTwentySevenNum,
    criticalValueTwentySevenDen, maximizerUpperTwentySeven]

lemma criticalValueTwentySeven_lower_le_maximumUpperTwentySeven :
    criticalValueTwentySeven maximizerLowerTwentySeven ≤ maximumUpperTwentySeven := by
  norm_num [maximumUpperTwentySeven, criticalValueTwentySeven, criticalValueTwentySevenNum,
    criticalValueTwentySevenDen, maximizerLowerTwentySeven]

lemma fTwentySeven_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentySeven maximizerUpperTwentySeven)
    (hroot : critTwentySeven r₀ = 0) :
    maximumLowerTwentySeven ≤ fTwentySeven r₀ ∧ fTwentySeven r₀ ≤ maximumUpperTwentySeven := by
  have hLdom : 11 / 10 ≤ maximizerLowerTwentySeven := by
    norm_num [maximizerLowerTwentySeven]
  have hUdom : 11 / 10 ≤ maximizerUpperTwentySeven := by
    norm_num [maximizerUpperTwentySeven]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentySeven_eq_criticalValueTwentySeven_of_critTwentySeven_eq_zero hrpos hroot
  have hlower : criticalValueTwentySeven maximizerUpperTwentySeven ≤ fTwentySeven r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentySeven hrdom hUdom hr₀.2).le
  have hupper : fTwentySeven r₀ ≤ criticalValueTwentySeven maximizerLowerTwentySeven := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentySeven hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentySeven_le_criticalValueTwentySeven_upper.trans hlower,
    hupper.trans criticalValueTwentySeven_lower_le_maximumUpperTwentySeven⟩

theorem exists_twoLevelTwentySeven_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentySeven maximizerUpperTwentySeven,
      critTwentySeven r₀ = 0 ∧
      IsMaxOn fTwentySeven (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentySeven r < fTwentySeven r₀) ∧
      maximumLowerTwentySeven ≤ fTwentySeven r₀ ∧ fTwentySeven r₀ ≤ maximumUpperTwentySeven := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentySeven_unique_maximizer
  have hbounds := fTwentySeven_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentySeven_value_width :
    maximumUpperTwentySeven - maximumLowerTwentySeven = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentySeven, maximumLowerTwentySeven]

lemma fTwentySeven_le_sharpMenuConstant {r : ℝ} (hr : 11 / 10 ≤ r) :
    fTwentySeven r ≤ sharpMenuConstant 3 27 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 27) (c := fTwentySeven r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentySeven_twoLevel_of_eleven_tenths_le hr)

lemma maximumLowerTwentySeven_le_sharpMenuConstant :
    maximumLowerTwentySeven ≤ sharpMenuConstant 3 27 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentySeven_root
  have hLdom : 11 / 10 ≤ maximizerLowerTwentySeven := by
    norm_num [maximizerLowerTwentySeven]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentySeven_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentySeven_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58179/50000`. Every coefficient after shifting by `10/11` is nonnegative. -/
lemma capNormTwentySeven_le_complementCap {t : ℝ} (ht : 10 / 11 ≤ t) :
    capNormTwentySeven t ≤ 58179 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 27 := by positivity
  have hB : 0 < 1 + 2 * t ^ 26 := by positivity
  have hg : capNormTwentySeven t =
      (1 + 54 * t ^ 26 - 52 * t ^ 27) /
        ((1 + 2 * t ^ 27) * (1 + 2 * t ^ 26)) := by
    unfold capNormTwentySeven
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 10 / 11 := by linarith
  have hcert : (58179 / 50000 : ℝ) *
        ((1 + 2 * t ^ 27) * (1 + 2 * t ^ 26)) -
        (1 + 54 * t ^ 26 - 52 * t ^ 27) =
        (58179/12500 : ℝ) * (t - 10 / 11) ^ 53 +
        (280317/1250 : ℝ) * (t - 10 / 11) ^ 52 +
        (7288242/1375 : ℝ) * (t - 10 / 11) ^ 51 +
        (247800228/3025 : ℝ) * (t - 10 / 11) ^ 50 +
        (1239001140/1331 : ℝ) * (t - 10 / 11) ^ 49 +
        (121422111720/14641 : ℝ) * (t - 10 / 11) ^ 48 +
        (9713768937600/161051 : ℝ) * (t - 10 / 11) ^ 47 +
        (652210200096000/1771561 : ℝ) * (t - 10 / 11) ^ 46 +
        (37502086505520000/19487171 : ℝ) * (t - 10 / 11) ^ 45 +
        (1875104325276000000/214358881 : ℝ) * (t - 10 / 11) ^ 44 +
        (7500417301104000000/214358881 : ℝ) * (t - 10 / 11) ^ 43 +
        (3225179439474720000000/25937424601 : ℝ) * (t - 10 / 11) ^ 42 +
        (112881280381615200000000/285311670611 : ℝ) * (t - 10 / 11) ^ 41 +
        (3560101919727864000000000/3138428376721 : ℝ) * (t - 10 / 11) ^ 40 +
        (101717197706510400000000000/34522712143931 : ℝ) * (t - 10 / 11) ^ 39 +
        (2644647140369270400000000000/379749833583241 : ℝ) * (t - 10 / 11) ^ 38 +
        (62810369583770172000000000000/4177248169415651 : ℝ) * (t - 10 / 11) ^ 37 +
        (1367049220352644920000000000000/45949729863572161 : ℝ) * (t - 10 / 11) ^ 36 +
        (27340984407052898400000000000000/505447028499293771 : ℝ) * (t - 10 / 11) ^ 35 +
        (503649712761500760000000000000000/5559917313492231481 : ℝ) * (t - 10 / 11) ^ 34 +
        (8562045116945512920000000000000000/61159090448414546291 : ℝ) * (t - 10 / 11) ^ 33 +
        (12231493024207875600000000000000000/61159090448414546291 : ℝ) * (t - 10 / 11) ^ 32 +
        (1957038883873260096000000000000000000/7400249944258160101211 : ℝ) * (t - 10 / 11) ^ 31 +
        (26377480608726549120000000000000000000/81402749386839761113321 : ℝ) * (t - 10 / 11) ^ 30 +
        (329718507609081864000000000000000000000/895430243255237372246531 : ℝ) * (t - 10 / 11) ^ 29 +
        (3824734688265349622400000000000000000000/9849732675807611094711841 : ℝ) * (t - 10 / 11) ^ 28 +
        (1029736262225433591500834852759719050968472929/2708676485847093051045756275000 : ℝ) * (t - 10 / 11) ^ 27 +
        (10297362622291056522152095914983533970324243049/29795441344318023561503319025000 : ℝ) * (t - 10 / 11) ^ 26 +
        (2390459180284964266006040150739503582272584621/8193746369687456479413412731875 : ℝ) * (t - 10 / 11) ^ 25 +
        (329718507761237868023691437043362347988505777/1442099361064992340376760640810 : ℝ) * (t - 10 / 11) ^ 24 +
        (263774806960171523435976038604319517681392356/1586309297171491574414436704891 : ℝ) * (t - 10 / 11) ^ 23 +
        (1957038922185557951170958927629387581860502300/17449402268886407318558803753801 : ℝ) * (t - 10 / 11) ^ 22 +
        (1223149423990514984956733598200257834589854080/17449402268886407318558803753801 : ℝ) * (t - 10 / 11) ^ 21 +
        (85620489261947588983389354419843830782751162800/2111377674535255285545615254209921 : ℝ) * (t - 10 / 11) ^ 20 +
        (503650614435872493276415535840064403771261980000/23225154419887808141001767796309131 : ℝ) * (t - 10 / 11) ^ 19 +
        (2734116407029964803770941124996253023890169900000/255476698618765889551019445759400441 : ℝ) * (t - 10 / 11) ^ 18 +
        (13670796354953489250715976880640635426966564000000/2810243684806424785061213903353404851 : ℝ) * (t - 10 / 11) ^ 17 +
        (62814772723014556373122936084480162914973806000000/30912680532870672635673352936887453361 : ℝ) * (t - 10 / 11) ^ 16 +
        (264519457456053885559986089878370377630433760000000/340039485861577398992406882305761986971 : ℝ) * (t - 10 / 11) ^ 15 +
        (1017757880699664378596150368811599035321732000000000/3740434344477351388916475705363381856681 : ℝ) * (t - 10 / 11) ^ 14 +
        (3565503444058281699616920082573860210615360000000000/41144777789250865278081232758997200423491 : ℝ) * (t - 10 / 11) ^ 13 +
        (11330976144893527315026916134274993922782800000000000/452592555681759518058893560348969204658401 : ℝ) * (t - 10 / 11) ^ 12 +
        (32543416914250159250303936646823995151743600000000000/4978518112499354698647829163838661251242411 : ℝ) * (t - 10 / 11) ^ 11 +
        (7654466853172155081121177815638550519186000000000000/4978518112499354698647829163838661251242411 : ℝ) * (t - 10 / 11) ^ 10 +
        (195855548647915190459440350293522361922800000000000000/602400691612421918536387328824478011400331731 : ℝ) * (t - 10 / 11) ^ 9 +
        (409486568491088491396462371937999857399000000000000000/6626407607736641103900260617069258125403649041 : ℝ) * (t - 10 / 11) ^ 8 +
        (769817837935030638255987075205680422760000000000000000/72890483685103052142902866787761839379440139451 : ℝ) * (t - 10 / 11) ^ 7 +
        (1295885100208357703087082208864538053080000000000000000/801795320536133573571931534665380233173841533961 : ℝ) * (t - 10 / 11) ^ 6 +
        (1915105535654399850875111364664021900800000000000000000/8819748525897469309291246881319182564912256873571 : ℝ) * (t - 10 / 11) ^ 5 +
        (2362363000186969491430826829381885420000000000000000000/97017233784872162402203715694511008214034825609281 : ℝ) * (t - 10 / 11) ^ 4 +
        (2196304147208739424787135211475770600000000000000000000/1067189571633593786424240872639621090354383081702091 : ℝ) * (t - 10 / 11) ^ 3 +
        (1228583404127035636627470848778078600000000000000000000/11739085287969531650666649599035831993898213898723001 : ℝ) * (t - 10 / 11) ^ 2 +
        (104964527695064587315676495219409600000000000000000000/129129938167664848157333145589394151932880352885953011 : ℝ) * (t - 10 / 11) ^ 1 +
        (119678413846130040010810031834002455249312468796306446659/71021465992215666486533230074166783563084194087274156050000 : ℝ) * (t - 10 / 11) ^ 0 := by
    ring


  have hpoly : 0 ≤ (58179 / 50000 : ℝ) *
      ((1 + 2 * t ^ 27) * (1 + 2 * t ^ 26)) -
      (1 + 54 * t ^ 26 - 52 * t ^ 27) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentySevenPos : 1 ≤ twentySevenPos := by
  norm_num [twentySevenPos, twentySevenCap, maximumUpperTwentySeven]

lemma complementCap_le_twentySevenPos : 58179 / 50000 ≤ twentySevenPos := by
  norm_num [twentySevenPos, twentySevenCap, maximumUpperTwentySeven]

lemma one_add_negTwentySeven_le_twentySevenPos : 1 + 18 / 125 ≤ twentySevenPos := by
  norm_num [twentySevenPos, twentySevenCap, maximumUpperTwentySeven]

lemma capNormTwentySeven_le_twentySevenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentySeven t ≤ twentySevenPos := by
  by_cases hsmall : t ≤ 10 / 11
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentySeven 0 = 1 := by norm_num [capNormTwentySeven]
      rw [h0]
      exact one_le_twentySevenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentySeven_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (11 / 10 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentySeven (1 / t) ≤ fTwentySeven r₀ := hmax hmem
      rw [fTwentySeven_inv_eq_capNormTwentySeven htpos] at hle
      have hup' : fTwentySeven r₀ ≤ twentySevenCap := by simpa [twentySevenCap] using hup
      dsimp [twentySevenPos]
      linarith
  · have hlarge : 10 / 11 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentySeven_le_complementCap hlarge).trans complementCap_le_twentySevenPos


lemma power_mean_twentySeven_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 26 + v ^ 26) ^ 27 ≤ 2 * (u ^ 27 + v ^ 27) ^ 26 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 26, v ^ 26]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (27 : ℝ) / 26) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 26) ^ ((27 : ℝ) / 26) = u ^ 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 26) ^ ((27 : ℝ) / 26) = v ^ 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 26 + 1 / 2 * v ^ 26
  let B : ℝ := 1 / 2 * u ^ 27 + 1 / 2 * v ^ 27
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((27 : ℝ) / 26) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 26
  have hleft : (A ^ ((27 : ℝ) / 26)) ^ (26 : ℕ) = A ^ (27 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 26 + 1 / 2 * v ^ 26 = (u ^ 26 + v ^ 26) / 2 by ring,
    show 1 / 2 * u ^ 27 + 1 / 2 * v ^ 27 = (u ^ 27 + v ^ 27) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentySeven_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 27 q a =
      27 / (∑ b ∈ t, (q a / q b) ^ 27) -
        26 / (∑ b ∈ t, (q a / q b) ^ 26) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-26 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-27 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 26 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 27 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-26 : ℝ) = ((q b) ^ 26)⁻¹ := by
    rw [show (-26 : ℝ) = -((26 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-27 : ℝ) = ((q b) ^ 27)⁻¹ := by
    rw [show (-27 : ℝ) = -((27 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 26) =
      q a ^ 26 * ∑ b ∈ t, q b ^ (-26 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 26) = ∑ b ∈ t, q a ^ 26 * ((q b) ^ 26)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 26 * ∑ b ∈ t, ((q b) ^ 26)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 26 * ∑ b ∈ t, q b ^ (-26 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 27) =
      q a ^ 27 * ∑ b ∈ t, q b ^ (-27 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 27) = ∑ b ∈ t, q a ^ 27 * ((q b) ^ 27)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 27 * ∑ b ∈ t, ((q b) ^ 27)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 27 * ∑ b ∈ t, q b ^ (-27 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-seven coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentySeven_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 27 q a =
      27 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27) -
        26 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 26) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 26) =
          (q a / q a) ^ 26 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 26) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 26 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 27) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 27) =
          (q a / q a) ^ 27 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 27) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentySeven_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-seven coefficient on at most three actions is at most
`twentySevenPos`. -/
lemma menuCoeff_twentySeven_le_twentySevenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 27 q a ≤ twentySevenPos := by
  classical
  rw [menuCoeff_twentySeven_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentySeven] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 26) (c := twentySevenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentySeven_two hu hv)
      (fun u hu => by simpa [capNormTwentySeven] using capNormTwentySeven_le_twentySevenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-26 : ℝ)) / (∑ a ∈ t, q a ^ (-27 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-27 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-27 : ℝ) ≤ q a ^ (-26 : ℝ) := by
    intro a ha
    rw [show (-26 : ℝ) = 1 + (-27) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentySeven_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 27 q a =
      (q a ^ (-27 : ℝ) / (∑ b ∈ t, q b ^ (-27 : ℝ))) *
        (27 - 26 * q a / ((∑ b ∈ t, q b ^ (-26 : ℝ)) /
          (∑ b ∈ t, q b ^ (-27 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-26 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-27 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-26 : ℝ) = q a * q a ^ (-27 : ℝ) := by
    rw [show (-26 : ℝ) = 1 + (-27) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 729/676`. -/
lemma rpow_neg_twentySeven_mul_le {x : ℝ} (hx : 27 / 26 ≤ x) :
    x ^ (-27 : ℝ) * (26 * x - 27) ≤ (26 / 27) ^ 53 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-27 : ℝ) = (x ^ (27 : ℕ))⁻¹ := by
    rw [show (-27 : ℝ) = -((27 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (27 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (26 / 27 : ℝ) ^ 53 * x ^ 27 - (26 * x - 27) =
      ((676 * x - 729) ^ 2 * (
        (2156224868332382041096610043401378731710517689871072836866157603454976 : ℝ) * x ^ 25 +
        (4650556003000906828282333495975163004192211230520745852294168322244608 : ℝ) * x ^ 24 +
        (7522755901303981681548419641788225954266542870672241996277622870376448 : ℝ) * x ^ 23 +
        (10816743692407500287670212857719165129507514305167779911807469571014656 : ℝ) * x ^ 22 +
        (14581002499565583782750712228693179325833908891396655983187213974241280 : ℝ) * x ^ 21 +
        (18869025128136054279808170203640226737040685648215672565225110628204544 : ℝ) * x ^ 20 +
        (23739801585029162965942083961828421360729442520425191592786918031491072 : ℝ) * x ^ 19 +
        (29258352249342789183722365525228941964449304475722679072090723998236672 : ℝ) * x ^ 18 +
        (35496310855757773638018202701743174598511813362650979547334918667239424 : ℝ) * x ^ 17 +
        (42532561824206799773365006195875697373956462757022623422102491302461440 : ℝ) * x ^ 16 +
        (50453936874010995174942897142711126810910780303042073553526609135271936 : ℝ) * x ^ 15 +
        (59355976300947846394620826278165268604336673761566979484433939848757248 : ℝ) * x ^ 14 +
        (69343760774665032086023369161510385917566402519522961609218497034846208 : ℝ) * x ^ 13 +
        (80532820034846531346148669283383591110000307705308528241202091572330496 : ℝ) * x ^ 12 +
        (93050125431217964948239190470604350040981970071592218545809897648291840 : ℝ) * x ^ 11 +
        (107035173868809304058802950458493997916963875632648090445594343803715584 : ℝ) * x ^ 10 +
        (122641171390176932803323314074714877605855520591291400230422587163410432 : ℝ) * x ^ 9 +
        (140036325355195067198504048667630405842676308840839345094292132679974912 : ℝ) * x ^ 8 +
        (159405254971631071315456901552872185349022810137612242677600290084675584 : ℝ) * x ^ 7 +
        (180950530791527640904652882640990070257610757692804928234149192575098880 : ℝ) * x ^ 6 +
        (204894354725406557293589569552582617276165908988102858456848371977232896 : ℝ) * x ^ 5 +
        (231480393144975370940729044553699634817916937753676644402010016185605888 : ℝ) * x ^ 4 +
        (260975776752407345653792623052170641271652319480627776807995020265199968 : ℝ) * x ^ 3 +
        (293673282098026686362153057172676713383639630925718007655819454242342336 : ℝ) * x ^ 2 +
        (329893710936670140467840203832102631990682462624581526721357837374672650 : ℝ) * x ^ 1 +
        (369988485035126972924700782451696644186473100389722973815184405301748249 : ℝ) * x ^ 0) / 7282483350946404208076885500996745047522350034970917293604274649554310785067) := by
    ring_nf
  have hnonneg : 0 ≤ (26 / 27 : ℝ) ^ 53 * x ^ 27 - (26 * x - 27) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentySeven_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 27 q a ≤ (26 / 27) ^ 53 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-26 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-27 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-27 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 27 q a =
      (q a ^ (-27 : ℝ) / Z₁₁) * (27 - 26 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentySeven_eq_ratio ht hq ha
  have hM : 0 ≤ (26 / 27 : ℝ) ^ 53 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 27 q a
  · linarith
  have hcneg : menuCoeff t 27 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-27 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 27 - 26 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-27 : ℝ) / Z₁₁) * (27 - 26 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (27 : ℝ) / 26 < q a / μ := by
    have h1 : 27 < (26 * q a) / μ := by linarith [hbracket]
    have h2 : 27 * μ < 26 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 27 / 26 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-27 : ℝ) = q a₀ ^ (-27 : ℝ) * x ^ (-27 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-27 : ℝ) / Z₁₁ ≤ x ^ (-27 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-27 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 26 * q a / q a₀ - 27 = 26 * x - 27 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-27 : ℝ) / Z₁₁) * (27 - 26 * q a / μ)) =
        (q a ^ (-27 : ℝ) / Z₁₁) * (26 * q a / μ - 27) := by ring
    _ ≤ (q a ^ (-27 : ℝ) / Z₁₁) * (26 * q a / q a₀ - 27) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 26 * q a / μ = 26 * (q a / μ) := by ring
      have h2q0 : 26 * q a / q a₀ = 26 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-27 : ℝ) / Z₁₁) * (26 * x - 27) := by rw [hfactor]
    _ ≤ x ^ (-27 : ℝ) * (26 * x - 27) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (26 / 27) ^ 53 := rpow_neg_twentySeven_mul_le hx

lemma neg_twentySeven_constant_le_18_125 : (26 / 27 : ℝ) ^ 53 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentySeven_le_twentySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 27 q a|) ≤ twentySevenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentySevenPos - 1 = twentySevenCap := by
    dsimp [twentySevenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 27 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentySevenPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentySeven_le_twentySevenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentySeven_le ht hq ha₀ hmin ha).trans
      neg_twentySeven_constant_le_18_125)
    one_le_twentySevenPos one_add_negTwentySeven_le_twentySevenPos

lemma menuMeanBound_fin_three_twentySeven_twentySevenCap :
    MenuMeanBound (Fin 3) 3 27 twentySevenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentySeven_le_twentySevenCap ht hcard hq

lemma universalMenuBound_three_twentySeven_twentySevenCap :
    UniversalMenuBound 3 27 twentySevenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentySeven_le_twentySevenCap ht hcard hq

lemma sharpMenuConstant_three_twentySeven_le_twentySevenCap :
    sharpMenuConstant 3 27 ≤ twentySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentySeven_twentySevenCap

noncomputable def twentySevenRationalWitnessValue : ℝ := fTwentySeven maximizerUpperTwentySeven

lemma sum_abs_menuCoeff_twentySeven_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 27
      (witnessQ maximizerUpperTwentySeven) a|) = twentySevenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentySeven_twoLevel_of_eleven_tenths_le
    (by norm_num [maximizerUpperTwentySeven] : 11 / 10 ≤ maximizerUpperTwentySeven)]
  rfl

lemma twentySevenRationalWitnessValue_le_sharpMenuConstant :
    twentySevenRationalWitnessValue ≤ sharpMenuConstant 3 27 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 27) (c := twentySevenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentySeven)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentySeven]) i)
    sum_abs_menuCoeff_twentySeven_twoLevel_maximizerUpper

lemma twentySevenWitnessValue_le_twentySevenRationalWitnessValue :
    twentySevenWitnessValue ≤ twentySevenRationalWitnessValue := by
  norm_num [twentySevenWitnessValue, maximumLowerTwentySeven, twentySevenRationalWitnessValue,
    fTwentySeven, fTwentySevenNum, fTwentySevenDen, maximizerUpperTwentySeven]

lemma twentySevenWitnessValue_le_sharpMenuConstant :
    twentySevenWitnessValue ≤ sharpMenuConstant 3 27 :=
  twentySevenWitnessValue_le_twentySevenRationalWitnessValue.trans
    twentySevenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentySeven_bracket_twentySevenCap :
    twentySevenWitnessValue ≤ sharpMenuConstant 3 27 ∧
      sharpMenuConstant 3 27 ≤ twentySevenCap :=
  ⟨twentySevenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentySeven_le_twentySevenCap⟩

lemma twentySevenCap_bracket_width :
    twentySevenCap - twentySevenWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentySevenCap, twentySevenWitnessValue, maximumUpperTwentySeven, maximumLowerTwentySeven]

lemma twentySevenCap_eq_explicit : twentySevenCap = 1327208997089989 / 1000000000000000 := by
  rfl

lemma twentySevenPos_eq_explicit : twentySevenPos = 2327208997089989 / 2000000000000000 := by
  norm_num [twentySevenPos, twentySevenCap, maximumUpperTwentySeven]

lemma twentySevenCap_lt_four_thirds : twentySevenCap < 4 / 3 := by
  norm_num [twentySevenCap, maximumUpperTwentySeven]

lemma sharpMenuConstant_three_twentySeven_lt_four_thirds :
    sharpMenuConstant 3 27 < 4 / 3 :=
  sharpMenuConstant_three_twentySeven_le_twentySevenCap.trans_lt twentySevenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentySeven_explicit :
    MenuMeanBound (Fin 3) 3 27 (1327208997089989 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentySeven_le_twentySevenCap (A := Fin 3) ht hcard hq
  norm_num [twentySevenCap, maximumUpperTwentySeven] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentySeven_bracket_explicit :
    (1327208997089988 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 27 ∧
      sharpMenuConstant 3 27 ≤ 1327208997089989 / 1000000000000000 := by
  simpa only [twentySevenWitnessValue, twentySevenCap, maximumLowerTwentySeven, maximumUpperTwentySeven] using
    sharpMenuConstant_three_twentySeven_bracket_twentySevenCap

end SafeAgents.Rough.Cap4.ThreeActionTwentySevenTightM8

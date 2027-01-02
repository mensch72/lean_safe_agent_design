import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-eight: two-level scalar classification

The exponent-twenty-eight maximizer lies in `[11/10, 3/2)`, so the classified domain is
`[11/10, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyEightNum (r : ℝ) : ℝ :=
  r ^ 55 + 110 * r ^ 28 - 110 * r ^ 27 - 4

noncomputable def fTwentyEightDen (r : ℝ) : ℝ := (r ^ 28 + 2) * (r ^ 27 + 2)

noncomputable def fTwentyEight (r : ℝ) : ℝ := fTwentyEightNum r / fTwentyEightDen r

noncomputable def critTwentyEight (r : ℝ) : ℝ :=
  729 * r ^ 56 - 784 * r ^ 55 - 220 * r ^ 28 - 3136 * r + 2916

noncomputable def critTwentyEightDeriv (r : ℝ) : ℝ :=
  40824 * r ^ 55 - 43120 * r ^ 54 - 6160 * r ^ 27 - 3136

noncomputable def capNormTwentyEight (t : ℝ) : ℝ :=
  28 / (1 + 2 * t ^ 28) - 27 / (1 + 2 * t ^ 27)

lemma menuCoeff_twentyEight_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 28 (witnessQ r) a =
      if a = 0 then
        r ^ 27 * (r ^ 28 + 56 * r - 54) / ((r ^ 28 + 2) * (r ^ 27 + 2))
      else
        (-27 * r ^ 28 + 28 * r ^ 27 + 2) / ((r ^ 28 + 2) * (r ^ 27 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyEightDeriv_pos_of_eleven_tenths_le {r : ℝ} (hr : 11 / 10 ≤ r) :
    0 < critTwentyEightDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 27 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 27).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 27)
  have hlin : (8932 / 5 : ℝ) ≤ 40824 * r - 43120 := by linarith
  have h38 : (8 : ℝ) * r ^ 27 ≤ r ^ 54 := by
    calc
      (8 : ℝ) * r ^ 27 ≤ r ^ 27 * r ^ 27 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 27)
      _ = r ^ 54 := by ring
  have hmul : (8932 / 5 : ℝ) * (8 * r ^ 27) ≤
      (40824 * r - 43120) * r ^ 54 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 27)
    · linarith
  have hid : (40824 * r - 43120) * r ^ 54 =
      40824 * r ^ 55 - 43120 * r ^ 54 := by ring
  unfold critTwentyEightDeriv
  rw [← hid]
  linarith



lemma twentyEight_negative_numerator_neg {r : ℝ} (hr : 11 / 10 ≤ r) :
    -27 * r ^ 28 + 28 * r ^ 27 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 27 :=
    (by norm_num : (8 : ℝ) ≤ (11 / 10 : ℝ) ^ 27).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 11 / 10) hr 27)
  have hlin : (5 / 4 : ℝ) ≤ 27 * r - 28 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 27 * (27 * r - 28) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -27 * r ^ 28 + 28 * r ^ 27 + 2 =
      2 - r ^ 27 * (27 * r - 28) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyEightDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyEightDen r := by
  unfold fTwentyEightDen
  positivity

lemma fTwentyEight_inv_eq_capNormTwentyEight {t : ℝ} (ht : 0 < t) :
    fTwentyEight (1 / t) = 2 * capNormTwentyEight t - 1 := by
  unfold fTwentyEight fTwentyEightNum fTwentyEightDen capNormTwentyEight
  field_simp [ht.ne']
  ring

/-- On `r ≥ 11/10`, the exponent-twenty-eight absolute coefficient sum is `fTwentyEight`. -/
lemma sum_abs_menuCoeff_twentyEight_twoLevel_of_eleven_tenths_le {r : ℝ}
    (hr : 11 / 10 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 28
      (witnessQ r) a|) = fTwentyEight r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 28 + 2) * (r ^ 27 + 2) := by positivity
  have hc0num : 0 < r ^ 27 * (r ^ 28 + 56 * r - 54) := by
    apply mul_pos (pow_pos hrpos 27)
    nlinarith [pow_pos hrpos 28]
  have hc0 : 0 < r ^ 27 * (r ^ 28 + 56 * r - 54) /
      ((r ^ 28 + 2) * (r ^ 27 + 2)) := div_pos hc0num hD
  have hcrnum : -27 * r ^ 28 + 28 * r ^ 27 + 2 < 0 :=
    twentyEight_negative_numerator_neg hr
  have hcr : (-(27 * r ^ 28) + 28 * r ^ 27 + 2) /
      ((r ^ 28 + 2) * (r ^ 27 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyEight_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyEight fTwentyEightNum fTwentyEightDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyEightNum (r : ℝ) :
    HasDerivAt fTwentyEightNum (55 * r ^ 54 + 3080 * r ^ 27 - 2970 * r ^ 26) r := by
  unfold fTwentyEightNum
  convert (((hasDerivAt_pow 55 r).add ((hasDerivAt_pow 28 r).const_mul (110 : ℝ))).sub
    ((hasDerivAt_pow 27 r).const_mul (110 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyEight {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyEight
      (-4 * r ^ 26 * critTwentyEight r / ((r ^ 28 + 2) ^ 2 * (r ^ 27 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyEightNum (55 * r ^ 54 + 3080 * r ^ 27 - 2970 * r ^ 26) r :=
    hasDerivAt_fTwentyEightNum r
  have hD : HasDerivAt fTwentyEightDen
      ((28 * r ^ 27) * (r ^ 27 + 2) + (r ^ 28 + 2) * (27 * r ^ 26)) r := by
    unfold fTwentyEightDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 28 + 2) (28 * r ^ 27) r := by
      simpa using (hasDerivAt_pow 28 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 27 + 2) (27 * r ^ 26) r := by
      simpa using (hasDerivAt_pow 27 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyEightDen r ≠ 0 := (fTwentyEightDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyEight
  refine h.congr_deriv ?_
  unfold critTwentyEight fTwentyEightNum fTwentyEightDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyEight (r : ℝ) :
    HasDerivAt critTwentyEight (critTwentyEightDeriv r) r := by
  unfold critTwentyEight critTwentyEightDeriv
  convert (((((hasDerivAt_pow 56 r).const_mul (729 : ℝ)).sub
    ((hasDerivAt_pow 55 r).const_mul (784 : ℝ))).sub
    ((hasDerivAt_pow 28 r).const_mul (220 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (3136 : ℝ))) |>.add_const 2916 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyEight : StrictMonoOn critTwentyEight (Set.Ici (11 / 10 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (11 / 10 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyEight r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyEight r).hasDerivWithinAt
  · intro r hr
    have hr' : 11 / 10 ≤ r := interior_subset hr
    exact critTwentyEightDeriv_pos_of_eleven_tenths_le hr'


noncomputable def maximizerLowerTwentyEight : ℝ := 1101357661359995557 / 1000000000000000000
noncomputable def maximizerUpperTwentyEight : ℝ := 1101357661359995558 / 1000000000000000000

lemma maximizerTwentyEight_interval_width :
    maximizerUpperTwentyEight - maximizerLowerTwentyEight = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyEight, maximizerLowerTwentyEight]

lemma critTwentyEight_lower_neg : critTwentyEight maximizerLowerTwentyEight < 0 := by
  norm_num [critTwentyEight, maximizerLowerTwentyEight]

lemma critTwentyEight_upper_pos : 0 < critTwentyEight maximizerUpperTwentyEight := by
  norm_num [critTwentyEight, maximizerUpperTwentyEight]

lemma exists_critTwentyEight_root :
    ∃ r ∈ Ioo maximizerLowerTwentyEight maximizerUpperTwentyEight, critTwentyEight r = 0 := by
  have hcont : ContinuousOn critTwentyEight
      (Icc maximizerLowerTwentyEight maximizerUpperTwentyEight) := by
    unfold critTwentyEight
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyEight maximizerLowerTwentyEight)
      (critTwentyEight maximizerUpperTwentyEight) := by
    constructor
    · exact critTwentyEight_lower_neg.le
    · exact critTwentyEight_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyEight, maximizerUpperTwentyEight] :
      maximizerLowerTwentyEight ≤ maximizerUpperTwentyEight) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyEight := by
    intro h
    subst r
    exact (ne_of_lt critTwentyEight_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyEight := by
    intro h
    subst r
    exact (ne_of_gt critTwentyEight_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyEight_neg_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyEight r₀ = 0) : critTwentyEight r < 0 := by
  have hlt := strictMonoOn_critTwentyEight hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyEight_pos_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyEight r₀ = 0) : 0 < critTwentyEight r := by
  have hlt := strictMonoOn_critTwentyEight hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyEight_Ici : ContinuousOn fTwentyEight (Set.Ici (11 / 10 : ℝ)) := by
  intro r hr
  change 11 / 10 ≤ r at hr
  exact (hasDerivAt_fTwentyEight (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyEight_pos_of_lt_root {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyEight r₀ = 0) : 0 < deriv fTwentyEight r := by
  rw [(hasDerivAt_fTwentyEight (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyEight_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 26 * critTwentyEight r := by
    have hpos : 0 < (4 * r ^ 26) * (-critTwentyEight r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyEight_neg_of_root_lt {r r₀ : ℝ} (hr : 11 / 10 ≤ r) (hr₀ : 11 / 10 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyEight r₀ = 0) : deriv fTwentyEight r < 0 := by
  rw [(hasDerivAt_fTwentyEight (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyEight_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 26 * critTwentyEight r < 0 := by
    have hpos : 0 < (4 * r ^ 26) * critTwentyEight r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyEight maximizerUpperTwentyEight,
      critTwentyEight r₀ = 0 ∧
      IsMaxOn fTwentyEight (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentyEight r < fTwentyEight r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyEight_root
  have hr₀2 : 11 / 10 ≤ r₀ := by
    have hlow : 11 / 10 ≤ maximizerLowerTwentyEight := by
      norm_num [maximizerLowerTwentyEight]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyEight (Icc (11 / 10 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (11 / 10 : ℝ) r₀)
    · exact continuousOn_fTwentyEight_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyEight_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyEight (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyEight_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 11 / 10 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyEight_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentyEightNum (r : ℝ) : ℝ :=
  55 * r ^ 28 + 3080 * r - 2970

noncomputable def criticalValueTwentyEightDen (r : ℝ) : ℝ :=
  55 * r ^ 28 + 56 * r + 54

noncomputable def criticalValueTwentyEight (r : ℝ) : ℝ :=
  criticalValueTwentyEightNum r / criticalValueTwentyEightDen r

lemma criticalValueTwentyEightDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyEightDen r := by
  unfold criticalValueTwentyEightDen
  positivity

lemma fTwentyEight_eq_criticalValueTwentyEight_of_critTwentyEight_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyEight r = 0) : fTwentyEight r = criticalValueTwentyEight r := by
  have hD : 0 < fTwentyEightDen r := fTwentyEightDen_pos hr
  have hB : 0 < criticalValueTwentyEightDen r := criticalValueTwentyEightDen_pos hr.le
  change fTwentyEightNum r / fTwentyEightDen r = criticalValueTwentyEightNum r / criticalValueTwentyEightDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyEightNum r * criticalValueTwentyEightDen r -
      criticalValueTwentyEightNum r * fTwentyEightDen r = 4 * critTwentyEight r := by
    unfold fTwentyEightNum fTwentyEightDen criticalValueTwentyEightNum criticalValueTwentyEightDen critTwentyEight
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyEightNum (r : ℝ) :
    HasDerivAt criticalValueTwentyEightNum (1540 * r ^ 27 + 3080) r := by
  unfold criticalValueTwentyEightNum
  convert (((hasDerivAt_pow 28 r).const_mul (55 : ℝ)).add
    ((hasDerivAt_id r).const_mul (3080 : ℝ))) |>.sub_const 2970 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyEightDen (r : ℝ) :
    HasDerivAt criticalValueTwentyEightDen (1540 * r ^ 27 + 56) r := by
  unfold criticalValueTwentyEightDen
  convert (((hasDerivAt_pow 28 r).const_mul (55 : ℝ)).add
    ((hasDerivAt_id r).const_mul (56 : ℝ))) |>.add_const 54 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyEight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyEight
      (166320 * (-27 * r ^ 28 + 28 * r ^ 27 + 2) / (criticalValueTwentyEightDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyEightNum (1540 * r ^ 27 + 3080) r :=
    hasDerivAt_criticalValueTwentyEightNum r
  have hD : HasDerivAt criticalValueTwentyEightDen (1540 * r ^ 27 + 56) r :=
    hasDerivAt_criticalValueTwentyEightDen r
  have hne : criticalValueTwentyEightDen r ≠ 0 := (criticalValueTwentyEightDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyEight
  refine h.congr_deriv ?_
  have hB : 0 < 55 * r ^ 28 + 56 * r + 54 := by positivity
  unfold criticalValueTwentyEightNum criticalValueTwentyEightDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyEight :
    StrictAntiOn criticalValueTwentyEight (Set.Ici (11 / 10 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (11 / 10 : ℝ))
  · intro r hr
    change 11 / 10 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyEight (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 11 / 10 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyEight hr0).deriv]
    have hnum : 166320 * (-27 * r ^ 28 + 28 * r ^ 27 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyEight_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyEightDen_pos hr0))


noncomputable def maximumLowerTwentyEight : ℝ := 1327217564801888 / 1000000000000000
noncomputable def maximumUpperTwentyEight : ℝ := 1327217564801889 / 1000000000000000
noncomputable def twentyEightWitnessValue : ℝ := maximumLowerTwentyEight
noncomputable def twentyEightCap : ℝ := maximumUpperTwentyEight
noncomputable def twentyEightPos : ℝ := (twentyEightCap + 1) / 2

lemma maximumLowerTwentyEight_le_criticalValueTwentyEight_upper :
    maximumLowerTwentyEight ≤ criticalValueTwentyEight maximizerUpperTwentyEight := by
  norm_num [maximumLowerTwentyEight, criticalValueTwentyEight, criticalValueTwentyEightNum,
    criticalValueTwentyEightDen, maximizerUpperTwentyEight]

lemma criticalValueTwentyEight_lower_le_maximumUpperTwentyEight :
    criticalValueTwentyEight maximizerLowerTwentyEight ≤ maximumUpperTwentyEight := by
  norm_num [maximumUpperTwentyEight, criticalValueTwentyEight, criticalValueTwentyEightNum,
    criticalValueTwentyEightDen, maximizerLowerTwentyEight]

lemma fTwentyEight_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyEight maximizerUpperTwentyEight)
    (hroot : critTwentyEight r₀ = 0) :
    maximumLowerTwentyEight ≤ fTwentyEight r₀ ∧ fTwentyEight r₀ ≤ maximumUpperTwentyEight := by
  have hLdom : 11 / 10 ≤ maximizerLowerTwentyEight := by
    norm_num [maximizerLowerTwentyEight]
  have hUdom : 11 / 10 ≤ maximizerUpperTwentyEight := by
    norm_num [maximizerUpperTwentyEight]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyEight_eq_criticalValueTwentyEight_of_critTwentyEight_eq_zero hrpos hroot
  have hlower : criticalValueTwentyEight maximizerUpperTwentyEight ≤ fTwentyEight r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyEight hrdom hUdom hr₀.2).le
  have hupper : fTwentyEight r₀ ≤ criticalValueTwentyEight maximizerLowerTwentyEight := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyEight hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyEight_le_criticalValueTwentyEight_upper.trans hlower,
    hupper.trans criticalValueTwentyEight_lower_le_maximumUpperTwentyEight⟩

theorem exists_twoLevelTwentyEight_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyEight maximizerUpperTwentyEight,
      critTwentyEight r₀ = 0 ∧
      IsMaxOn fTwentyEight (Set.Ici (11 / 10 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (11 / 10 : ℝ), r ≠ r₀ → fTwentyEight r < fTwentyEight r₀) ∧
      maximumLowerTwentyEight ≤ fTwentyEight r₀ ∧ fTwentyEight r₀ ≤ maximumUpperTwentyEight := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyEight_unique_maximizer
  have hbounds := fTwentyEight_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyEight_value_width :
    maximumUpperTwentyEight - maximumLowerTwentyEight = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyEight, maximumLowerTwentyEight]

lemma fTwentyEight_le_sharpMenuConstant {r : ℝ} (hr : 11 / 10 ≤ r) :
    fTwentyEight r ≤ sharpMenuConstant 3 28 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 28) (c := fTwentyEight r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyEight_twoLevel_of_eleven_tenths_le hr)

lemma maximumLowerTwentyEight_le_sharpMenuConstant :
    maximumLowerTwentyEight ≤ sharpMenuConstant 3 28 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyEight_root
  have hLdom : 11 / 10 ≤ maximizerLowerTwentyEight := by
    norm_num [maximizerLowerTwentyEight]
  have hrdom : 11 / 10 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyEight_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyEight_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58177/50000`. Every coefficient after shifting by `10/11` is nonnegative. -/
lemma capNormTwentyEight_le_complementCap {t : ℝ} (ht : 10 / 11 ≤ t) :
    capNormTwentyEight t ≤ 58177 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 28 := by positivity
  have hB : 0 < 1 + 2 * t ^ 27 := by positivity
  have hg : capNormTwentyEight t =
      (1 + 56 * t ^ 27 - 54 * t ^ 28) /
        ((1 + 2 * t ^ 28) * (1 + 2 * t ^ 27)) := by
    unfold capNormTwentyEight
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 10 / 11 := by linarith
  have hcert : (58177 / 50000 : ℝ) *
        ((1 + 2 * t ^ 28) * (1 + 2 * t ^ 27)) -
        (1 + 56 * t ^ 27 - 54 * t ^ 28) =
        (58177/12500 : ℝ) * (t - 10 / 11) ^ 55 +
        (58177/250 : ℝ) * (t - 10 / 11) ^ 54 +
        (1570779/275 : ℝ) * (t - 10 / 11) ^ 53 +
        (55500858/605 : ℝ) * (t - 10 / 11) ^ 52 +
        (1443022308/1331 : ℝ) * (t - 10 / 11) ^ 51 +
        (147188275416/14641 : ℝ) * (t - 10 / 11) ^ 50 +
        (12265689618000/161051 : ℝ) * (t - 10 / 11) ^ 49 +
        (858598273260000/1771561 : ℝ) * (t - 10 / 11) ^ 48 +
        (51515896395600000/19487171 : ℝ) * (t - 10 / 11) ^ 47 +
        (2690274589548000000/214358881 : ℝ) * (t - 10 / 11) ^ 46 +
        (123752631119208000000/2357947691 : ℝ) * (t - 10 / 11) ^ 45 +
        (55688684003643600000000/285311670611 : ℝ) * (t - 10 / 11) ^ 44 +
        (185628946678812000000000/285311670611 : ℝ) * (t - 10 / 11) ^ 43 +
        (6140034390145320000000000/3138428376721 : ℝ) * (t - 10 / 11) ^ 42 +
        (184201031704359600000000000/34522712143931 : ℝ) * (t - 10 / 11) ^ 41 +
        (5034828199919162400000000000/379749833583241 : ℝ) * (t - 10 / 11) ^ 40 +
        (125870704997979060000000000000/4177248169415651 : ℝ) * (t - 10 / 11) ^ 39 +
        (2887622055835990200000000000000/45949729863572161 : ℝ) * (t - 10 / 11) ^ 38 +
        (60960910067648682000000000000000/505447028499293771 : ℝ) * (t - 10 / 11) ^ 37 +
        (1187133511843684860000000000000000/5559917313492231481 : ℝ) * (t - 10 / 11) ^ 36 +
        (21368403213186327480000000000000000/61159090448414546291 : ℝ) * (t - 10 / 11) ^ 35 +
        (356140053553105458000000000000000000/672749994932560009201 : ℝ) * (t - 10 / 11) ^ 34 +
        (60543809104027927860000000000000000000/81402749386839761113321 : ℝ) * (t - 10 / 11) ^ 33 +
        (78970185787862514600000000000000000000/81402749386839761113321 : ℝ) * (t - 10 / 11) ^ 32 +
        (1052935810504833528000000000000000000000/895430243255237372246531 : ℝ) * (t - 10 / 11) ^ 31 +
        (13056404050259935747200000000000000000000/9849732675807611094711841 : ℝ) * (t - 10 / 11) ^ 30 +
        (150650815964537720160000000000000000000000/108347059433883722041830251 : ℝ) * (t - 10 / 11) ^ 29 +
        (40452533916405325370208236708858590682370986697/29795441344318023561503319025000 : ℝ) * (t - 10 / 11) ^ 28 +
        (404525339164488800766570257469340469553936878827/327749854787498259176536509275000 : ℝ) * (t - 10 / 11) ^ 27 +
        (376627039917213272510262192186719898593966013669/360524840266248085094190160202500 : ℝ) * (t - 10 / 11) ^ 26 +
        (326410101305304637502491207323643304484796080837/396577324292872893603609176222750 : ℝ) * (t - 10 / 11) ^ 25 +
        (10529358116735350952344187257261871955471677469/17449402268886407318558803753801 : ℝ) * (t - 10 / 11) ^ 24 +
        (78970186324141093275147488813420053907728066980/191943424957750480504146841291811 : ℝ) * (t - 10 / 11) ^ 23 +
        (6054381126119196927128032145670623750103917847240/23225154419887808141001767796309131 : ℝ) * (t - 10 / 11) ^ 22 +
        (3561401122108219173053923357187975530807145098800/23225154419887808141001767796309131 : ℝ) * (t - 10 / 11) ^ 21 +
        (21368417829757158030728565327071934109581279144000/255476698618765889551019445759400441 : ℝ) * (t - 10 / 11) ^ 20 +
        (118713658639726053417592056176878011899444432100000/2810243684806424785061213903353404851 : ℝ) * (t - 10 / 11) ^ 19 +
        (609614612539057038227548329957658939244570559000000/30912680532870672635673352936887453361 : ℝ) * (t - 10 / 11) ^ 18 +
        (2887706853399844563068415150894037948358676678000000/340039485861577398992406882305761986971 : ℝ) * (t - 10 / 11) ^ 17 +
        (12588195347480986606915861876055593833163573260000000/3740434344477351388916475705363381856681 : ℝ) * (t - 10 / 11) ^ 16 +
        (50361185341282591019846266023946462333282792800000000/41144777789250865278081232758997200423491 : ℝ) * (t - 10 / 11) ^ 15 +
        (184329200329419142919888749824488742328995240000000000/452592555681759518058893560348969204658401 : ℝ) * (t - 10 / 11) ^ 14 +
        (615105585806546765853296727662476956812965200000000000/4978518112499354698647829163838661251242411 : ℝ) * (t - 10 / 11) ^ 13 +
        (1864479898091344607024508296158187588261878800000000000/54763699237492901685126120802225273763666521 : ℝ) * (t - 10 / 11) ^ 12 +
        (56265284844593870515770264569267639481900486000000000000/6626407607736641103900260617069258125403649041 : ℝ) * (t - 10 / 11) ^ 11 +
        (12662617990092457394243073347264448558135180000000000000/6626407607736641103900260617069258125403649041 : ℝ) * (t - 10 / 11) ^ 10 +
        (28241566715560982758785963394398758267211000000000000000/72890483685103052142902866787761839379440139451 : ℝ) * (t - 10 / 11) ^ 9 +
        (56759510345947485491737722851220305922750000000000000000/801795320536133573571931534665380233173841533961 : ℝ) * (t - 10 / 11) ^ 8 +
        (102859957651068756453099468295795046259240000000000000000/8819748525897469309291246881319182564912256873571 : ℝ) * (t - 10 / 11) ^ 7 +
        (167280586729255898741084824291782949858800000000000000000/97017233784872162402203715694511008214034825609281 : ℝ) * (t - 10 / 11) ^ 6 +
        (238899729338424497180723654719303939404000000000000000000/1067189571633593786424240872639621090354383081702091 : ℝ) * (t - 10 / 11) ^ 5 +
        (283913231477189578428278864092482266400000000000000000000/11739085287969531650666649599035831993898213898723001 : ℝ) * (t - 10 / 11) ^ 4 +
        (252052071758924993701413516031596787800000000000000000000/129129938167664848157333145589394151932880352885953011 : ℝ) * (t - 10 / 11) ^ 3 +
        (130588595116553840674131749440640710800000000000000000000/1420429319844313329730664601483335671261683881745483121 : ℝ) * (t - 10 / 11) ^ 2 +
        (3096325734844726610041182050296676000000000000000000000/15624722518287446627037310616316692383878522699200314331 : ℝ) * (t - 10 / 11) ^ 1 +
        (1873699490116041060277708418226828379936293474677404435027/94529571235639052093575729228715988922465062330161901702550000 : ℝ) * (t - 10 / 11) ^ 0 := by
    ring


  have hpoly : 0 ≤ (58177 / 50000 : ℝ) *
      ((1 + 2 * t ^ 28) * (1 + 2 * t ^ 27)) -
      (1 + 56 * t ^ 27 - 54 * t ^ 28) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyEightPos : 1 ≤ twentyEightPos := by
  norm_num [twentyEightPos, twentyEightCap, maximumUpperTwentyEight]

lemma complementCap_le_twentyEightPos : 58177 / 50000 ≤ twentyEightPos := by
  norm_num [twentyEightPos, twentyEightCap, maximumUpperTwentyEight]

lemma one_add_negTwentyEight_le_twentyEightPos : 1 + 18 / 125 ≤ twentyEightPos := by
  norm_num [twentyEightPos, twentyEightCap, maximumUpperTwentyEight]

lemma capNormTwentyEight_le_twentyEightPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyEight t ≤ twentyEightPos := by
  by_cases hsmall : t ≤ 10 / 11
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyEight 0 = 1 := by norm_num [capNormTwentyEight]
      rw [h0]
      exact one_le_twentyEightPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyEight_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (11 / 10 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyEight (1 / t) ≤ fTwentyEight r₀ := hmax hmem
      rw [fTwentyEight_inv_eq_capNormTwentyEight htpos] at hle
      have hup' : fTwentyEight r₀ ≤ twentyEightCap := by simpa [twentyEightCap] using hup
      dsimp [twentyEightPos]
      linarith
  · have hlarge : 10 / 11 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyEight_le_complementCap hlarge).trans complementCap_le_twentyEightPos


lemma power_mean_twentyEight_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 27 + v ^ 27) ^ 28 ≤ 2 * (u ^ 28 + v ^ 28) ^ 27 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 27, v ^ 27]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (28 : ℝ) / 27) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 27) ^ ((28 : ℝ) / 27) = u ^ 28 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 27) ^ ((28 : ℝ) / 27) = v ^ 28 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 27 + 1 / 2 * v ^ 27
  let B : ℝ := 1 / 2 * u ^ 28 + 1 / 2 * v ^ 28
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((28 : ℝ) / 27) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 27
  have hleft : (A ^ ((28 : ℝ) / 27)) ^ (27 : ℕ) = A ^ (28 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 27 + 1 / 2 * v ^ 27 = (u ^ 27 + v ^ 27) / 2 by ring,
    show 1 / 2 * u ^ 28 + 1 / 2 * v ^ 28 = (u ^ 28 + v ^ 28) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyEight_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 28 q a =
      28 / (∑ b ∈ t, (q a / q b) ^ 28) -
        27 / (∑ b ∈ t, (q a / q b) ^ 27) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-27 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-28 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 27 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 28 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-27 : ℝ) = ((q b) ^ 27)⁻¹ := by
    rw [show (-27 : ℝ) = -((27 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-28 : ℝ) = ((q b) ^ 28)⁻¹ := by
    rw [show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 27) =
      q a ^ 27 * ∑ b ∈ t, q b ^ (-27 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 27) = ∑ b ∈ t, q a ^ 27 * ((q b) ^ 27)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 27 * ∑ b ∈ t, ((q b) ^ 27)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 27 * ∑ b ∈ t, q b ^ (-27 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 28) =
      q a ^ 28 * ∑ b ∈ t, q b ^ (-28 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 28) = ∑ b ∈ t, q a ^ 28 * ((q b) ^ 28)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 28 * ∑ b ∈ t, ((q b) ^ 28)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 28 * ∑ b ∈ t, q b ^ (-28 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-eight coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyEight_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 28 q a =
      28 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28) -
        27 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 27) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 27) =
          (q a / q a) ^ 27 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 27) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 27 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 28) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 28) =
          (q a / q a) ^ 28 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 28) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyEight_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-eight coefficient on at most three actions is at most
`twentyEightPos`. -/
lemma menuCoeff_twentyEight_le_twentyEightPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 28 q a ≤ twentyEightPos := by
  classical
  rw [menuCoeff_twentyEight_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyEight] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 27) (c := twentyEightPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyEight_two hu hv)
      (fun u hu => by simpa [capNormTwentyEight] using capNormTwentyEight_le_twentyEightPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-27 : ℝ)) / (∑ a ∈ t, q a ^ (-28 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-28 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-28 : ℝ) ≤ q a ^ (-27 : ℝ) := by
    intro a ha
    rw [show (-27 : ℝ) = 1 + (-28) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyEight_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 28 q a =
      (q a ^ (-28 : ℝ) / (∑ b ∈ t, q b ^ (-28 : ℝ))) *
        (28 - 27 * q a / ((∑ b ∈ t, q b ^ (-27 : ℝ)) /
          (∑ b ∈ t, q b ^ (-28 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-27 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-28 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-27 : ℝ) = q a * q a ^ (-28 : ℝ) := by
    rw [show (-27 : ℝ) = 1 + (-28) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar maximum behind the negative-part bound occurs at
`x = 784/729`. -/
lemma rpow_neg_twentyEight_mul_le {x : ℝ} (hx : 28 / 27 ≤ x) :
    x ^ (-28 : ℝ) * (27 * x - 28) ≤ (27 / 28) ^ 55 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-28 : ℝ) = (x ^ (28 : ℕ))⁻¹ := by
    rw [show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (28 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (27 / 28 : ℝ) ^ 55 * x ^ 28 - (27 * x - 28) =
      ((729 * x - 784) ^ 2 * (
        (9989689095948428268966921126195809393034773710522520293009978943147202723 : ℝ) * x ^ 26 +
        (21486738686484410872071512106824456966088511904114282331192931389375602016 : ℝ) * x ^ 25 +
        (34661734835810243052889023645576901772455541837089706476656909895618255104 : ℝ) * x ^ 24 +
        (49702423614586612809263821743268936423603374120307873576038440527050227712 : ℝ) * x ^ 23 +
        (66815329413298875930148896170649599033101929544446798497280756812769853440 : ℝ) * x ^ 22 +
        (86227519769590648113969933494303350850949650638430107031881668051377061888 : ℝ) * x ^ 21 +
        (108188529605741535630879514178494922146779076978441798671917374089153478656 : ℝ) * x ^ 20 +
        (132972458884423067112850541432004732844326547287632169561094605190509625344 : ℝ) * x ^ 19 +
        (160880258897203217000732753831314368132641995483801884160336682823085719552 : ℝ) * x ^ 18 +
        (192242223708897000653215179094269874433762116231215785980344397703550074880 : ℝ) * x ^ 17 +
        (227420704700346739867397490330450397409707063151989703469751726446559100928 : ℝ) * x ^ 16 +
        (266813067691839646922618230331572183418197287708432364414942541764462903296 : ℝ) * x ^ 15 +
        (310854913799180347672076475027364391106340507124410454745895563061660483584 : ℝ) * x ^ 14 +
        (360023586985312176432279348939574924214750807871428632614851714695028539392 : ℝ) * x ^ 13 +
        (414841993234104565436371266267822957942922741580246984082956708290567864320 : ℝ) * x ^ 12 +
        (475882758402250358375294116512443638265754263409475827008377590196331347968 : ℝ) * x ^ 11 +
        (543772754113956856689465019279650961145916737201774161725622129812817575936 : ℝ) * x ^ 10 +
        (619198023566219572468468518685906105357151375404779873337527595894334029824 : ℝ) * x ^ 9 +
        (702909141826124580970149905071273993705237531476116521356181303798353887232 : ℝ) * x ^ 8 +
        (795727048143356683965919465130140511248149916507508992481764698834610421760 : ℝ) * x ^ 7 +
        (898549390989864502387853091488520807763342950986257068053482441811593003008 : ℝ) * x ^ 6 +
        (1012357429994982228570493835129270814050698231015151996197430606595228696576 : ℝ) * x ^ 5 +
        (1138223542690455140639926726215925384646601228436539518358403086302853464064 : ℝ) * x ^ 4 +
        (1277319388039816540006015463737034176508048471059934846867758840095096963072 : ℝ) * x ^ 3 +
        (1430924783126451999549491488868648254432884661223978223514407479759024947200 : ℝ) * x ^ 2 +
        (1600437354142639097877466914079480165616456567044695314574358412477803266048 : ℝ) * x ^ 1 +
        (1787383027988360473982812052191328276130059755787807872687032756955267465216 : ℝ) * x ^ 0) / 39236632230400489124870690169704038317607071759053958421225743080682031396421632) := by
    ring_nf
  have hnonneg : 0 ≤ (27 / 28 : ℝ) ^ 55 * x ^ 28 - (27 * x - 28) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyEight_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 28 q a ≤ (27 / 28) ^ 55 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-27 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-28 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-28 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 28 q a =
      (q a ^ (-28 : ℝ) / Z₁₁) * (28 - 27 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyEight_eq_ratio ht hq ha
  have hM : 0 ≤ (27 / 28 : ℝ) ^ 55 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 28 q a
  · linarith
  have hcneg : menuCoeff t 28 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-28 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 28 - 27 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-28 : ℝ) / Z₁₁) * (28 - 27 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (28 : ℝ) / 27 < q a / μ := by
    have h1 : 28 < (27 * q a) / μ := by linarith [hbracket]
    have h2 : 28 * μ < 27 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 28 / 27 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-28 : ℝ) = q a₀ ^ (-28 : ℝ) * x ^ (-28 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-28 : ℝ) / Z₁₁ ≤ x ^ (-28 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-28 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 27 * q a / q a₀ - 28 = 27 * x - 28 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-28 : ℝ) / Z₁₁) * (28 - 27 * q a / μ)) =
        (q a ^ (-28 : ℝ) / Z₁₁) * (27 * q a / μ - 28) := by ring
    _ ≤ (q a ^ (-28 : ℝ) / Z₁₁) * (27 * q a / q a₀ - 28) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 27 * q a / μ = 27 * (q a / μ) := by ring
      have h2q0 : 27 * q a / q a₀ = 27 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-28 : ℝ) / Z₁₁) * (27 * x - 28) := by rw [hfactor]
    _ ≤ x ^ (-28 : ℝ) * (27 * x - 28) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (27 / 28) ^ 55 := rpow_neg_twentyEight_mul_le hx

lemma neg_twentyEight_constant_le_18_126 : (27 / 28 : ℝ) ^ 55 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyEight_le_twentyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 28 q a|) ≤ twentyEightCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyEightPos - 1 = twentyEightCap := by
    dsimp [twentyEightPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 28 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyEightPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyEight_le_twentyEightPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyEight_le ht hq ha₀ hmin ha).trans
      neg_twentyEight_constant_le_18_126)
    one_le_twentyEightPos one_add_negTwentyEight_le_twentyEightPos

lemma menuMeanBound_fin_three_twentyEight_twentyEightCap :
    MenuMeanBound (Fin 3) 3 28 twentyEightCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyEight_le_twentyEightCap ht hcard hq

lemma universalMenuBound_three_twentyEight_twentyEightCap :
    UniversalMenuBound 3 28 twentyEightCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyEight_le_twentyEightCap ht hcard hq

lemma sharpMenuConstant_three_twentyEight_le_twentyEightCap :
    sharpMenuConstant 3 28 ≤ twentyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyEight_twentyEightCap

noncomputable def twentyEightRationalWitnessValue : ℝ := fTwentyEight maximizerUpperTwentyEight

lemma sum_abs_menuCoeff_twentyEight_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 28
      (witnessQ maximizerUpperTwentyEight) a|) = twentyEightRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyEight_twoLevel_of_eleven_tenths_le
    (by norm_num [maximizerUpperTwentyEight] : 11 / 10 ≤ maximizerUpperTwentyEight)]
  rfl

lemma twentyEightRationalWitnessValue_le_sharpMenuConstant :
    twentyEightRationalWitnessValue ≤ sharpMenuConstant 3 28 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 28) (c := twentyEightRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyEight)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyEight]) i)
    sum_abs_menuCoeff_twentyEight_twoLevel_maximizerUpper

lemma twentyEightWitnessValue_le_twentyEightRationalWitnessValue :
    twentyEightWitnessValue ≤ twentyEightRationalWitnessValue := by
  norm_num [twentyEightWitnessValue, maximumLowerTwentyEight, twentyEightRationalWitnessValue,
    fTwentyEight, fTwentyEightNum, fTwentyEightDen, maximizerUpperTwentyEight]

lemma twentyEightWitnessValue_le_sharpMenuConstant :
    twentyEightWitnessValue ≤ sharpMenuConstant 3 28 :=
  twentyEightWitnessValue_le_twentyEightRationalWitnessValue.trans
    twentyEightRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyEight_bracket_twentyEightCap :
    twentyEightWitnessValue ≤ sharpMenuConstant 3 28 ∧
      sharpMenuConstant 3 28 ≤ twentyEightCap :=
  ⟨twentyEightWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyEight_le_twentyEightCap⟩

lemma twentyEightCap_bracket_width :
    twentyEightCap - twentyEightWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyEightCap, twentyEightWitnessValue, maximumUpperTwentyEight, maximumLowerTwentyEight]

lemma twentyEightCap_eq_explicit : twentyEightCap = 1327217564801889 / 1000000000000000 := by
  rfl

lemma twentyEightPos_eq_explicit : twentyEightPos = 2327217564801889 / 2000000000000000 := by
  norm_num [twentyEightPos, twentyEightCap, maximumUpperTwentyEight]

lemma twentyEightCap_lt_four_thirds : twentyEightCap < 4 / 3 := by
  norm_num [twentyEightCap, maximumUpperTwentyEight]

lemma sharpMenuConstant_three_twentyEight_lt_four_thirds :
    sharpMenuConstant 3 28 < 4 / 3 :=
  sharpMenuConstant_three_twentyEight_le_twentyEightCap.trans_lt twentyEightCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyEight_explicit :
    MenuMeanBound (Fin 3) 3 28 (1327217564801889 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyEight_le_twentyEightCap (A := Fin 3) ht hcard hq
  norm_num [twentyEightCap, maximumUpperTwentyEight] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyEight_bracket_explicit :
    (1327217564801888 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 28 ∧
      sharpMenuConstant 3 28 ≤ 1327217564801889 / 1000000000000000 := by
  simpa only [twentyEightWitnessValue, twentyEightCap, maximumLowerTwentyEight, maximumUpperTwentyEight] using
    sharpMenuConstant_three_twentyEight_bracket_twentyEightCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyEightTightM10

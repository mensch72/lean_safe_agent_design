import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-four: exact two-level scalar classification

The exponent-twenty-four maximizer lies in `[10/9, 3/2)`, so the classified domain is
`[10/9, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyFourNum (r : ℝ) : ℝ :=
  r ^ 47 + 94 * r ^ 24 - 94 * r ^ 23 - 4

noncomputable def fTwentyFourDen (r : ℝ) : ℝ := (r ^ 24 + 2) * (r ^ 23 + 2)

noncomputable def fTwentyFour (r : ℝ) : ℝ := fTwentyFourNum r / fTwentyFourDen r

noncomputable def critTwentyFour (r : ℝ) : ℝ :=
  529 * r ^ 48 - 576 * r ^ 47 - 188 * r ^ 24 - 2304 * r + 2116

noncomputable def critTwentyFourDeriv (r : ℝ) : ℝ :=
  25392 * r ^ 47 - 27072 * r ^ 46 - 4512 * r ^ 23 - 2304

noncomputable def capNormTwentyFour (t : ℝ) : ℝ :=
  24 / (1 + 2 * t ^ 24) - 23 / (1 + 2 * t ^ 23)

lemma menuCoeff_twentyFour_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 24 (witnessQ r) a =
      if a = 0 then
        r ^ 23 * (r ^ 24 + 48 * r - 46) / ((r ^ 24 + 2) * (r ^ 23 + 2))
      else
        (-23 * r ^ 24 + 24 * r ^ 23 + 2) / ((r ^ 24 + 2) * (r ^ 23 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyFourDeriv_pos_of_ten_ninths_le {r : ℝ} (hr : 10 / 9 ≤ r) :
    0 < critTwentyFourDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 23 :=
    (by norm_num : (8 : ℝ) ≤ (10 / 9 : ℝ) ^ 23).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 / 9) hr 23)
  have hlin : (2282 / 2 : ℝ) ≤ 25392 * r - 27072 := by linarith
  have h38 : (8 : ℝ) * r ^ 23 ≤ r ^ 46 := by
    calc
      (8 : ℝ) * r ^ 23 ≤ r ^ 23 * r ^ 23 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 23)
      _ = r ^ 46 := by ring
  have hmul : (2282 / 2 : ℝ) * (8 * r ^ 23) ≤
      (25392 * r - 27072) * r ^ 46 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 23)
    · linarith
  have hid : (25392 * r - 27072) * r ^ 46 =
      25392 * r ^ 47 - 27072 * r ^ 46 := by ring
  unfold critTwentyFourDeriv
  rw [← hid]
  linarith



lemma twentyFour_negative_numerator_neg {r : ℝ} (hr : 10 / 9 ≤ r) :
    -23 * r ^ 24 + 24 * r ^ 23 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 23 :=
    (by norm_num : (8 : ℝ) ≤ (10 / 9 : ℝ) ^ 23).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 / 9) hr 23)
  have hlin : (5 / 4 : ℝ) ≤ 23 * r - 24 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 23 * (23 * r - 24) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -23 * r ^ 24 + 24 * r ^ 23 + 2 =
      2 - r ^ 23 * (23 * r - 24) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyFourDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyFourDen r := by
  unfold fTwentyFourDen
  positivity

lemma fTwentyFour_inv_eq_capNormTwentyFour {t : ℝ} (ht : 0 < t) :
    fTwentyFour (1 / t) = 2 * capNormTwentyFour t - 1 := by
  unfold fTwentyFour fTwentyFourNum fTwentyFourDen capNormTwentyFour
  field_simp [ht.ne']
  ring

/-- On `r ≥ 10/9`, the exponent-twenty-four absolute coefficient sum is `fTwentyFour`. -/
lemma sum_abs_menuCoeff_twentyFour_twoLevel_of_ten_ninths_le {r : ℝ}
    (hr : 10 / 9 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 24
      (witnessQ r) a|) = fTwentyFour r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 24 + 2) * (r ^ 23 + 2) := by positivity
  have hc0num : 0 < r ^ 23 * (r ^ 24 + 48 * r - 46) := by
    apply mul_pos (pow_pos hrpos 23)
    nlinarith [pow_pos hrpos 24]
  have hc0 : 0 < r ^ 23 * (r ^ 24 + 48 * r - 46) /
      ((r ^ 24 + 2) * (r ^ 23 + 2)) := div_pos hc0num hD
  have hcrnum : -23 * r ^ 24 + 24 * r ^ 23 + 2 < 0 :=
    twentyFour_negative_numerator_neg hr
  have hcr : (-(23 * r ^ 24) + 24 * r ^ 23 + 2) /
      ((r ^ 24 + 2) * (r ^ 23 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyFour_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyFour fTwentyFourNum fTwentyFourDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyFourNum (r : ℝ) :
    HasDerivAt fTwentyFourNum (47 * r ^ 46 + 2256 * r ^ 23 - 2162 * r ^ 22) r := by
  unfold fTwentyFourNum
  convert (((hasDerivAt_pow 47 r).add ((hasDerivAt_pow 24 r).const_mul (94 : ℝ))).sub
    ((hasDerivAt_pow 23 r).const_mul (94 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyFour
      (-4 * r ^ 22 * critTwentyFour r / ((r ^ 24 + 2) ^ 2 * (r ^ 23 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyFourNum (47 * r ^ 46 + 2256 * r ^ 23 - 2162 * r ^ 22) r :=
    hasDerivAt_fTwentyFourNum r
  have hD : HasDerivAt fTwentyFourDen
      ((24 * r ^ 23) * (r ^ 23 + 2) + (r ^ 24 + 2) * (23 * r ^ 22)) r := by
    unfold fTwentyFourDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 24 + 2) (24 * r ^ 23) r := by
      simpa using (hasDerivAt_pow 24 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 23 + 2) (23 * r ^ 22) r := by
      simpa using (hasDerivAt_pow 23 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyFourDen r ≠ 0 := (fTwentyFourDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyFour
  refine h.congr_deriv ?_
  unfold critTwentyFour fTwentyFourNum fTwentyFourDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyFour (r : ℝ) :
    HasDerivAt critTwentyFour (critTwentyFourDeriv r) r := by
  unfold critTwentyFour critTwentyFourDeriv
  convert (((((hasDerivAt_pow 48 r).const_mul (529 : ℝ)).sub
    ((hasDerivAt_pow 47 r).const_mul (576 : ℝ))).sub
    ((hasDerivAt_pow 24 r).const_mul (188 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (2304 : ℝ))) |>.add_const 2116 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyFour : StrictMonoOn critTwentyFour (Set.Ici (10 / 9 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (10 / 9 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyFour r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyFour r).hasDerivWithinAt
  · intro r hr
    have hr' : 10 / 9 ≤ r := interior_subset hr
    exact critTwentyFourDeriv_pos_of_ten_ninths_le hr'


noncomputable def maximizerLowerTwentyFour : ℝ := 1119610905707824119 / 1000000000000000000
noncomputable def maximizerUpperTwentyFour : ℝ := 1119610905707824120 / 1000000000000000000

lemma maximizerTwentyFour_interval_width :
    maximizerUpperTwentyFour - maximizerLowerTwentyFour = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyFour, maximizerLowerTwentyFour]

lemma critTwentyFour_lower_neg : critTwentyFour maximizerLowerTwentyFour < 0 := by
  norm_num [critTwentyFour, maximizerLowerTwentyFour]

lemma critTwentyFour_upper_pos : 0 < critTwentyFour maximizerUpperTwentyFour := by
  norm_num [critTwentyFour, maximizerUpperTwentyFour]

lemma exists_critTwentyFour_root :
    ∃ r ∈ Ioo maximizerLowerTwentyFour maximizerUpperTwentyFour, critTwentyFour r = 0 := by
  have hcont : ContinuousOn critTwentyFour
      (Icc maximizerLowerTwentyFour maximizerUpperTwentyFour) := by
    unfold critTwentyFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyFour maximizerLowerTwentyFour)
      (critTwentyFour maximizerUpperTwentyFour) := by
    constructor
    · exact critTwentyFour_lower_neg.le
    · exact critTwentyFour_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyFour, maximizerUpperTwentyFour] :
      maximizerLowerTwentyFour ≤ maximizerUpperTwentyFour) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyFour := by
    intro h
    subst r
    exact (ne_of_lt critTwentyFour_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyFour := by
    intro h
    subst r
    exact (ne_of_gt critTwentyFour_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyFour_neg_of_lt_root {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyFour r₀ = 0) : critTwentyFour r < 0 := by
  have hlt := strictMonoOn_critTwentyFour hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyFour_pos_of_root_lt {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyFour r₀ = 0) : 0 < critTwentyFour r := by
  have hlt := strictMonoOn_critTwentyFour hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyFour_Ici : ContinuousOn fTwentyFour (Set.Ici (10 / 9 : ℝ)) := by
  intro r hr
  change 10 / 9 ≤ r at hr
  exact (hasDerivAt_fTwentyFour (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyFour_pos_of_lt_root {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyFour r₀ = 0) : 0 < deriv fTwentyFour r := by
  rw [(hasDerivAt_fTwentyFour (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyFour_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 22 * critTwentyFour r := by
    have hpos : 0 < (4 * r ^ 22) * (-critTwentyFour r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyFour_neg_of_root_lt {r r₀ : ℝ} (hr : 10 / 9 ≤ r) (hr₀ : 10 / 9 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyFour r₀ = 0) : deriv fTwentyFour r < 0 := by
  rw [(hasDerivAt_fTwentyFour (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyFour_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 22 * critTwentyFour r < 0 := by
    have hpos : 0 < (4 * r ^ 22) * critTwentyFour r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyFour maximizerUpperTwentyFour,
      critTwentyFour r₀ = 0 ∧
      IsMaxOn fTwentyFour (Set.Ici (10 / 9 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (10 / 9 : ℝ), r ≠ r₀ → fTwentyFour r < fTwentyFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyFour_root
  have hr₀2 : 10 / 9 ≤ r₀ := by
    have hlow : 10 / 9 ≤ maximizerLowerTwentyFour := by
      norm_num [maximizerLowerTwentyFour]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyFour (Icc (10 / 9 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (10 / 9 : ℝ) r₀)
    · exact continuousOn_fTwentyFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyFour_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 10 / 9 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentyFourNum (r : ℝ) : ℝ :=
  47 * r ^ 24 + 2256 * r - 2162

noncomputable def criticalValueTwentyFourDen (r : ℝ) : ℝ :=
  47 * r ^ 24 + 48 * r + 46

noncomputable def criticalValueTwentyFour (r : ℝ) : ℝ :=
  criticalValueTwentyFourNum r / criticalValueTwentyFourDen r

lemma criticalValueTwentyFourDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyFourDen r := by
  unfold criticalValueTwentyFourDen
  positivity

lemma fTwentyFour_eq_criticalValueTwentyFour_of_critTwentyFour_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyFour r = 0) : fTwentyFour r = criticalValueTwentyFour r := by
  have hD : 0 < fTwentyFourDen r := fTwentyFourDen_pos hr
  have hB : 0 < criticalValueTwentyFourDen r := criticalValueTwentyFourDen_pos hr.le
  change fTwentyFourNum r / fTwentyFourDen r = criticalValueTwentyFourNum r / criticalValueTwentyFourDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyFourNum r * criticalValueTwentyFourDen r -
      criticalValueTwentyFourNum r * fTwentyFourDen r = 4 * critTwentyFour r := by
    unfold fTwentyFourNum fTwentyFourDen criticalValueTwentyFourNum criticalValueTwentyFourDen critTwentyFour
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyFourNum (r : ℝ) :
    HasDerivAt criticalValueTwentyFourNum (1128 * r ^ 23 + 2256) r := by
  unfold criticalValueTwentyFourNum
  convert (((hasDerivAt_pow 24 r).const_mul (47 : ℝ)).add
    ((hasDerivAt_id r).const_mul (2256 : ℝ))) |>.sub_const 2162 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyFourDen (r : ℝ) :
    HasDerivAt criticalValueTwentyFourDen (1128 * r ^ 23 + 48) r := by
  unfold criticalValueTwentyFourDen
  convert (((hasDerivAt_pow 24 r).const_mul (47 : ℝ)).add
    ((hasDerivAt_id r).const_mul (48 : ℝ))) |>.add_const 46 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyFour {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyFour
      (103776 * (-23 * r ^ 24 + 24 * r ^ 23 + 2) / (criticalValueTwentyFourDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyFourNum (1128 * r ^ 23 + 2256) r :=
    hasDerivAt_criticalValueTwentyFourNum r
  have hD : HasDerivAt criticalValueTwentyFourDen (1128 * r ^ 23 + 48) r :=
    hasDerivAt_criticalValueTwentyFourDen r
  have hne : criticalValueTwentyFourDen r ≠ 0 := (criticalValueTwentyFourDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyFour
  refine h.congr_deriv ?_
  have hB : 0 < 47 * r ^ 24 + 48 * r + 46 := by positivity
  unfold criticalValueTwentyFourNum criticalValueTwentyFourDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyFour :
    StrictAntiOn criticalValueTwentyFour (Set.Ici (10 / 9 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (10 / 9 : ℝ))
  · intro r hr
    change 10 / 9 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyFour (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 10 / 9 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyFour hr0).deriv]
    have hnum : 103776 * (-23 * r ^ 24 + 24 * r ^ 23 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyFour_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyFourDen_pos hr0))


noncomputable def maximumLowerTwentyFour : ℝ := 1327176406666890 / 1000000000000000
noncomputable def maximumUpperTwentyFour : ℝ := 1327176406666891 / 1000000000000000
noncomputable def twentyFourWitnessValue : ℝ := maximumLowerTwentyFour
noncomputable def twentyFourCap : ℝ := maximumUpperTwentyFour
noncomputable def twentyFourPos : ℝ := (twentyFourCap + 1) / 2

lemma maximumLowerTwentyFour_le_criticalValueTwentyFour_upper :
    maximumLowerTwentyFour ≤ criticalValueTwentyFour maximizerUpperTwentyFour := by
  norm_num [maximumLowerTwentyFour, criticalValueTwentyFour, criticalValueTwentyFourNum,
    criticalValueTwentyFourDen, maximizerUpperTwentyFour]

lemma criticalValueTwentyFour_lower_le_maximumUpperTwentyFour :
    criticalValueTwentyFour maximizerLowerTwentyFour ≤ maximumUpperTwentyFour := by
  norm_num [maximumUpperTwentyFour, criticalValueTwentyFour, criticalValueTwentyFourNum,
    criticalValueTwentyFourDen, maximizerLowerTwentyFour]

lemma fTwentyFour_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyFour maximizerUpperTwentyFour)
    (hroot : critTwentyFour r₀ = 0) :
    maximumLowerTwentyFour ≤ fTwentyFour r₀ ∧ fTwentyFour r₀ ≤ maximumUpperTwentyFour := by
  have hLdom : 10 / 9 ≤ maximizerLowerTwentyFour := by
    norm_num [maximizerLowerTwentyFour]
  have hUdom : 10 / 9 ≤ maximizerUpperTwentyFour := by
    norm_num [maximizerUpperTwentyFour]
  have hrdom : 10 / 9 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyFour_eq_criticalValueTwentyFour_of_critTwentyFour_eq_zero hrpos hroot
  have hlower : criticalValueTwentyFour maximizerUpperTwentyFour ≤ fTwentyFour r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyFour hrdom hUdom hr₀.2).le
  have hupper : fTwentyFour r₀ ≤ criticalValueTwentyFour maximizerLowerTwentyFour := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyFour hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyFour_le_criticalValueTwentyFour_upper.trans hlower,
    hupper.trans criticalValueTwentyFour_lower_le_maximumUpperTwentyFour⟩

theorem exists_twoLevelTwentyFour_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyFour maximizerUpperTwentyFour,
      critTwentyFour r₀ = 0 ∧
      IsMaxOn fTwentyFour (Set.Ici (10 / 9 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (10 / 9 : ℝ), r ≠ r₀ → fTwentyFour r < fTwentyFour r₀) ∧
      maximumLowerTwentyFour ≤ fTwentyFour r₀ ∧ fTwentyFour r₀ ≤ maximumUpperTwentyFour := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyFour_unique_maximizer
  have hbounds := fTwentyFour_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyFour_value_width :
    maximumUpperTwentyFour - maximumLowerTwentyFour = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyFour, maximumLowerTwentyFour]

lemma fTwentyFour_le_sharpMenuConstant {r : ℝ} (hr : 10 / 9 ≤ r) :
    fTwentyFour r ≤ sharpMenuConstant 3 24 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 24) (c := fTwentyFour r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyFour_twoLevel_of_ten_ninths_le hr)

lemma maximumLowerTwentyFour_le_sharpMenuConstant :
    maximumLowerTwentyFour ≤ sharpMenuConstant 3 24 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyFour_root
  have hLdom : 10 / 9 ≤ maximizerLowerTwentyFour := by
    norm_num [maximizerLowerTwentyFour]
  have hrdom : 10 / 9 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyFour_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyFour_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58179/50000`. Every coefficient after shifting by `9/10` is nonnegative. -/
lemma capNormTwentyFour_le_complementCap {t : ℝ} (ht : 9 / 10 ≤ t) :
    capNormTwentyFour t ≤ 58179 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 24 := by positivity
  have hB : 0 < 1 + 2 * t ^ 23 := by positivity
  have hg : capNormTwentyFour t =
      (1 + 48 * t ^ 23 - 46 * t ^ 24) /
        ((1 + 2 * t ^ 24) * (1 + 2 * t ^ 23)) := by
    unfold capNormTwentyFour
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 9 / 10 := by linarith
  have hcert : (58179 / 50000 : ℝ) *
        ((1 + 2 * t ^ 24) * (1 + 2 * t ^ 23)) -
        (1 + 48 * t ^ 23 - 46 * t ^ 24) =
        (58179/12500 : ℝ) * (t - 9 / 10) ^ 47 +
        (24609717/125000 : ℝ) * (t - 9 / 10) ^ 46 +
        (5094211419/1250000 : ℝ) * (t - 9 / 10) ^ 45 +
        (137543708313/2500000 : ℝ) * (t - 9 / 10) ^ 44 +
        (13616827122987/25000000 : ℝ) * (t - 9 / 10) ^ 43 +
        (5269712096595969/1250000000 : ℝ) * (t - 9 / 10) ^ 42 +
        (331991862085546047/12500000000 : ℝ) * (t - 9 / 10) ^ 41 +
        (17500713872795213049/125000000000 : ℝ) * (t - 9 / 10) ^ 40 +
        (157506424855156917441/250000000000 : ℝ) * (t - 9 / 10) ^ 39 +
        (6142750569351119780199/2500000000000 : ℝ) * (t - 9 / 10) ^ 38 +
        (1050410347359041482414029/125000000000000 : ℝ) * (t - 9 / 10) ^ 37 +
        (31798785970050983058533787/1250000000000000 : ℝ) * (t - 9 / 10) ^ 36 +
        (858567221191376542580412249/12500000000000000 : ℝ) * (t - 9 / 10) ^ 35 +
        (4160748841158209398658920899/25000000000000000 : ℝ) * (t - 9 / 10) ^ 34 +
        (90942081813886576856402128221/250000000000000000 : ℝ) * (t - 9 / 10) ^ 33 +
        (9003266099574771108783810693879/12500000000000000000 : ℝ) * (t - 9 / 10) ^ 32 +
        (81029394896172939979054296244911/62500000000000000000 : ℝ) * (t - 9 / 10) ^ 31 +
        (1329835363296014720832714626607657/625000000000000000000 : ℝ) * (t - 9 / 10) ^ 30 +
        (3989506089888044162498143879822971/1250000000000000000000 : ℝ) * (t - 9 / 10) ^ 29 +
        (54803215234777869811158713296515549/12500000000000000000000 : ℝ) * (t - 9 / 10) ^ 28 +
        (3452602559791005798102998937680479587/625000000000000000000000 : ℝ) * (t - 9 / 10) ^ 27 +
        (39951543906153067092334701993159835221/6250000000000000000000000 : ℝ) * (t - 9 / 10) ^ 26 +
        (424939148819991713618469103018154610987/62500000000000000000000000 : ℝ) * (t - 9 / 10) ^ 25 +
        (166280536495987545198531388137538760821/25000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 24 +
        (1496524828702562749786782493237848847389/250000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 23 +
        (309780640105935965577863976100234711409523/62500000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 22 +
        (2359098754831180065085271817994095109964829/625000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 21 +
        (16513692750032459208746902725958665769753803/6250000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 20 +
        (21231900289724977213787446361946855989683461/12500000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 19 +
        (125195247084975229946948735444583185318478339/125000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 18 +
        (3380297753970844988174875857003746003598915153/6250000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 17 +
        (16683855391524744831629892939405585114536581239/62500000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 16 +
        (150167655147528535614544961454650266030829231151/1250000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 15 +
        (122895738854801083766032953917441126752496643669/2500000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 14 +
        (455755833572449592187183238635222999141605208891/25000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 13 +
        (7631340966179130333392852891474441557081115634321/1250000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 12 +
        (22993559234395904491200831274423324671243346902963/12500000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 11 +
        (62131225407397342752674265182916463309543009280901/125000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 10 +
        (30051007125274961815533948674013061567678267554111/250000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 9 +
        (65030664351217099751234711745257897102101017227769/2500000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 8 +
        (630156376903443215995533689597321073918909155049921/125000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 7 +
        (1090282803306443558457364360664176284314421384588903/1250000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 6 +
        (1653537110086586817469460016082512365547113208757161/12500000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 5 +
        (418623865585183008923872715468897936974977183228243/25000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 4 +
        (400172975679198968600464672436371039343163149914017/250000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 3 +
        (1163354342833400902728103436389113118029489449742051/12500000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 2 +
        (133442463278094422169367252404435567924582828159933/125000000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 1 +
        (4268157735418154502208911180636598113217988371051/1250000000000000000000000000000000000000000000000000 : ℝ) * (t - 9 / 10) ^ 0 := by
    ring
  have hpoly : 0 ≤ (58179 / 50000 : ℝ) *
      ((1 + 2 * t ^ 24) * (1 + 2 * t ^ 23)) -
      (1 + 48 * t ^ 23 - 46 * t ^ 24) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyFourPos : 1 ≤ twentyFourPos := by
  norm_num [twentyFourPos, twentyFourCap, maximumUpperTwentyFour]

lemma complementCap_le_twentyFourPos : 58179 / 50000 ≤ twentyFourPos := by
  norm_num [twentyFourPos, twentyFourCap, maximumUpperTwentyFour]

lemma one_add_negTwentyFour_le_twentyFourPos : 1 + 18 / 125 ≤ twentyFourPos := by
  norm_num [twentyFourPos, twentyFourCap, maximumUpperTwentyFour]

lemma capNormTwentyFour_le_twentyFourPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyFour t ≤ twentyFourPos := by
  by_cases hsmall : t ≤ 9 / 10
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyFour 0 = 1 := by norm_num [capNormTwentyFour]
      rw [h0]
      exact one_le_twentyFourPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyFour_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (10 / 9 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyFour (1 / t) ≤ fTwentyFour r₀ := hmax hmem
      rw [fTwentyFour_inv_eq_capNormTwentyFour htpos] at hle
      have hup' : fTwentyFour r₀ ≤ twentyFourCap := by simpa [twentyFourCap] using hup
      dsimp [twentyFourPos]
      linarith
  · have hlarge : 9 / 10 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyFour_le_complementCap hlarge).trans complementCap_le_twentyFourPos


lemma power_mean_twentyFour_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 23 + v ^ 23) ^ 24 ≤ 2 * (u ^ 24 + v ^ 24) ^ 23 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 23, v ^ 23]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (24 : ℝ) / 23) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 23) ^ ((24 : ℝ) / 23) = u ^ 24 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 23) ^ ((24 : ℝ) / 23) = v ^ 24 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 23 + 1 / 2 * v ^ 23
  let B : ℝ := 1 / 2 * u ^ 24 + 1 / 2 * v ^ 24
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((24 : ℝ) / 23) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 23
  have hleft : (A ^ ((24 : ℝ) / 23)) ^ (23 : ℕ) = A ^ (24 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 23 + 1 / 2 * v ^ 23 = (u ^ 23 + v ^ 23) / 2 by ring,
    show 1 / 2 * u ^ 24 + 1 / 2 * v ^ 24 = (u ^ 24 + v ^ 24) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyFour_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 24 q a =
      24 / (∑ b ∈ t, (q a / q b) ^ 24) -
        23 / (∑ b ∈ t, (q a / q b) ^ 23) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-23 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-24 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 23 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 24 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-23 : ℝ) = ((q b) ^ 23)⁻¹ := by
    rw [show (-23 : ℝ) = -((23 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-24 : ℝ) = ((q b) ^ 24)⁻¹ := by
    rw [show (-24 : ℝ) = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 23) =
      q a ^ 23 * ∑ b ∈ t, q b ^ (-23 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 23) = ∑ b ∈ t, q a ^ 23 * ((q b) ^ 23)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 23 * ∑ b ∈ t, ((q b) ^ 23)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 23 * ∑ b ∈ t, q b ^ (-23 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 24) =
      q a ^ 24 * ∑ b ∈ t, q b ^ (-24 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 24) = ∑ b ∈ t, q a ^ 24 * ((q b) ^ 24)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 24 * ∑ b ∈ t, ((q b) ^ 24)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 24 * ∑ b ∈ t, q b ^ (-24 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-four coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyFour_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 24 q a =
      24 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24) -
        23 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 23) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 23) =
          (q a / q a) ^ 23 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 23) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 24) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 24) =
          (q a / q a) ^ 24 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 24) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 24 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyFour_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-four coefficient on at most three actions is at most
`twentyFourPos`. -/
lemma menuCoeff_twentyFour_le_twentyFourPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 24 q a ≤ twentyFourPos := by
  classical
  rw [menuCoeff_twentyFour_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyFour] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 23) (c := twentyFourPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyFour_two hu hv)
      (fun u hu => by simpa [capNormTwentyFour] using capNormTwentyFour_le_twentyFourPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-23 : ℝ)) / (∑ a ∈ t, q a ^ (-24 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-24 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-24 : ℝ) ≤ q a ^ (-23 : ℝ) := by
    intro a ha
    rw [show (-23 : ℝ) = 1 + (-24) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyFour_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 24 q a =
      (q a ^ (-24 : ℝ) / (∑ b ∈ t, q b ^ (-24 : ℝ))) *
        (24 - 23 * q a / ((∑ b ∈ t, q b ^ (-23 : ℝ)) /
          (∑ b ∈ t, q b ^ (-24 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-23 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-24 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-23 : ℝ) = q a * q a ^ (-24 : ℝ) := by
    rw [show (-23 : ℝ) = 1 + (-24) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 576/529`. -/
lemma rpow_neg_twentyFour_mul_le {x : ℝ} (hx : 24 / 23 ≤ x) :
    x ^ (-24 : ℝ) * (23 * x - 24) ≤ (23 / 24) ^ 47 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-24 : ℝ) = (x ^ (24 : ℕ))⁻¹ := by
    rw [show (-24 : ℝ) = -((24 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (24 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (23 / 24 : ℝ) ^ 47 * x ^ 24 - (23 * x - 24) =
      ((529 * x - 576) ^ 2 * (
        (35834136918934220777541995677272642015423987712183913488967 : ℝ) * x ^22 +
        (78035776428378492128030962231036074861566037513111282304896 : ℝ) * x ^21 +
        (127453517644837461623097828672240394480894246524249807015936 : ℝ) * x ^20 +
        (185036486864338696647521989452326319397593159415167961792512 : ℝ) * x ^19 +
        (251845501970366468026873029122258884624323392776788152156160 : ℝ) * x ^18 +
        (329065427149182046692201583609272856431630111696249472155648 : ℝ) * x ^17 +
        (418018841293478894852853429462063061478365661738902921150464 : ℝ) * x ^16 +
        (520181156003335335533877559535832186684393456465801960751104 : ℝ) * x ^15 +
        (637197332873650845795751717541057196543453610188732836610048 : ℝ) * x ^14 +
        (770900364913301590376712852979728933436314386617748611399680 : ℝ) * x ^13 +
        (923331703608823984239480649618064749008031749264660718682112 : ℝ) * x ^12 +
        (1096763831473481934879410594631390882478693151901930724786176 : ℝ) * x ^11 +
        (1293725200074579824886110039792037638311350712262390873849856 : ℝ) * x ^10 +
        (1517027775687278131144625761361493604092297825168521158459392 : ℝ) * x ^9 +
        (1769797459078866196744472937910249087139812747698625818132480 : ℝ) * x ^8 +
        (2055507672699537601663145884786497238447449815096475808432128 : ℝ) * x ^7 +
        (2378016437981317603436380494308764290982682961888550462685184 : ℝ) * x ^6 +
        (2741607297786089281933547533080536880785995435211886044381184 : ℝ) * x ^5 +
        (3151034474582121518744039508720163371489386057861676209799168 : ℝ) * x ^4 +
        (3611572693979309511086591895379194312959678378924137890447360 : ℝ) * x ^3 +
        (4129072146160087698119415459972281135119118116395687327301632 : ℝ) * x ^2 +
        (4710019104882584509007942452855229682620349695829161023635456 : ℝ) * x ^1 +
        (5361602775518515172309436468072356318555971195252167489355776 : ℝ) * x ^0) / 74118796768767953742005649734632253747717745803165963372854247424) := by
    ring_nf
  have hnonneg : 0 ≤ (23 / 24 : ℝ) ^ 47 * x ^ 24 - (23 * x - 24) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyFour_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 24 q a ≤ (23 / 24) ^ 47 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-23 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-24 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-24 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 24 q a =
      (q a ^ (-24 : ℝ) / Z₁₁) * (24 - 23 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyFour_eq_ratio ht hq ha
  have hM : 0 ≤ (23 / 24 : ℝ) ^ 47 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 24 q a
  · linarith
  have hcneg : menuCoeff t 24 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-24 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 24 - 23 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-24 : ℝ) / Z₁₁) * (24 - 23 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (24 : ℝ) / 23 < q a / μ := by
    have h1 : 24 < (23 * q a) / μ := by linarith [hbracket]
    have h2 : 24 * μ < 23 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 24 / 23 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-24 : ℝ) = q a₀ ^ (-24 : ℝ) * x ^ (-24 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-24 : ℝ) / Z₁₁ ≤ x ^ (-24 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-24 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 23 * q a / q a₀ - 24 = 23 * x - 24 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-24 : ℝ) / Z₁₁) * (24 - 23 * q a / μ)) =
        (q a ^ (-24 : ℝ) / Z₁₁) * (23 * q a / μ - 24) := by ring
    _ ≤ (q a ^ (-24 : ℝ) / Z₁₁) * (23 * q a / q a₀ - 24) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 23 * q a / μ = 23 * (q a / μ) := by ring
      have h2q0 : 23 * q a / q a₀ = 23 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-24 : ℝ) / Z₁₁) * (23 * x - 24) := by rw [hfactor]
    _ ≤ x ^ (-24 : ℝ) * (23 * x - 24) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (23 / 24) ^ 47 := rpow_neg_twentyFour_mul_le hx

lemma neg_twentyFour_constant_le_18_125 : (23 / 24 : ℝ) ^ 47 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyFour_le_twentyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 24 q a|) ≤ twentyFourCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyFourPos - 1 = twentyFourCap := by
    dsimp [twentyFourPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 24 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyFourPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyFour_le_twentyFourPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyFour_le ht hq ha₀ hmin ha).trans
      neg_twentyFour_constant_le_18_125)
    one_le_twentyFourPos one_add_negTwentyFour_le_twentyFourPos

lemma menuMeanBound_fin_three_twentyFour_twentyFourCap :
    MenuMeanBound (Fin 3) 3 24 twentyFourCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyFour_le_twentyFourCap ht hcard hq

lemma universalMenuBound_three_twentyFour_twentyFourCap :
    UniversalMenuBound 3 24 twentyFourCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyFour_le_twentyFourCap ht hcard hq

lemma sharpMenuConstant_three_twentyFour_le_twentyFourCap :
    sharpMenuConstant 3 24 ≤ twentyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyFour_twentyFourCap

noncomputable def twentyFourRationalWitnessValue : ℝ := fTwentyFour maximizerUpperTwentyFour

lemma sum_abs_menuCoeff_twentyFour_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 24
      (witnessQ maximizerUpperTwentyFour) a|) = twentyFourRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyFour_twoLevel_of_ten_ninths_le
    (by norm_num [maximizerUpperTwentyFour] : 10 / 9 ≤ maximizerUpperTwentyFour)]
  rfl

lemma twentyFourRationalWitnessValue_le_sharpMenuConstant :
    twentyFourRationalWitnessValue ≤ sharpMenuConstant 3 24 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 24) (c := twentyFourRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyFour)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyFour]) i)
    sum_abs_menuCoeff_twentyFour_twoLevel_maximizerUpper

lemma twentyFourWitnessValue_le_twentyFourRationalWitnessValue :
    twentyFourWitnessValue ≤ twentyFourRationalWitnessValue := by
  norm_num [twentyFourWitnessValue, maximumLowerTwentyFour, twentyFourRationalWitnessValue,
    fTwentyFour, fTwentyFourNum, fTwentyFourDen, maximizerUpperTwentyFour]

lemma twentyFourWitnessValue_le_sharpMenuConstant :
    twentyFourWitnessValue ≤ sharpMenuConstant 3 24 :=
  twentyFourWitnessValue_le_twentyFourRationalWitnessValue.trans
    twentyFourRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyFour_bracket_twentyFourCap :
    twentyFourWitnessValue ≤ sharpMenuConstant 3 24 ∧
      sharpMenuConstant 3 24 ≤ twentyFourCap :=
  ⟨twentyFourWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyFour_le_twentyFourCap⟩

lemma twentyFourCap_bracket_width :
    twentyFourCap - twentyFourWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyFourCap, twentyFourWitnessValue, maximumUpperTwentyFour, maximumLowerTwentyFour]

lemma twentyFourCap_eq_explicit : twentyFourCap = 1327176406666891 / 1000000000000000 := by
  rfl

lemma twentyFourPos_eq_explicit : twentyFourPos = 2327176406666891 / 2000000000000000 := by
  norm_num [twentyFourPos, twentyFourCap, maximumUpperTwentyFour]

lemma twentyFourCap_lt_four_thirds : twentyFourCap < 4 / 3 := by
  norm_num [twentyFourCap, maximumUpperTwentyFour]

lemma sharpMenuConstant_three_twentyFour_lt_four_thirds :
    sharpMenuConstant 3 24 < 4 / 3 :=
  sharpMenuConstant_three_twentyFour_le_twentyFourCap.trans_lt twentyFourCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyFour_explicit :
    MenuMeanBound (Fin 3) 3 24 (1327176406666891 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyFour_le_twentyFourCap (A := Fin 3) ht hcard hq
  norm_num [twentyFourCap, maximumUpperTwentyFour] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyFour_bracket_explicit :
    (1327176406666890 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 24 ∧
      sharpMenuConstant 3 24 ≤ 1327176406666891 / 1000000000000000 := by
  simpa only [twentyFourWitnessValue, twentyFourCap, maximumLowerTwentyFour, maximumUpperTwentyFour] using
    sharpMenuConstant_three_twentyFour_bracket_twentyFourCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyFourTight

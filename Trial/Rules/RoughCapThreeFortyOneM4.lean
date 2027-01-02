import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-one: two-level scalar classification

The critical point is approximately `1.0677465939990382149163183588`, below the
`106/100` cutoff.  We classify on `[106/100, ∞)`; its reciprocal
`100/106` is used for the complementary normalized-coefficient estimate.
The packaged rational bracket has width `5/10^25`, and the negative
coefficient bound is certified by `(40/41)^81 ≤ 17/125`.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyOneNum (r : ℝ) : ℝ :=
  r ^ 81 + 162 * r ^ 41 - 162 * r ^ 40 - 4

noncomputable def fFortyOneDen (r : ℝ) : ℝ := (r ^ 41 + 2) * (r ^ 40 + 2)

noncomputable def fFortyOne (r : ℝ) : ℝ := fFortyOneNum r / fFortyOneDen r

noncomputable def critFortyOne (r : ℝ) : ℝ :=
  1600 * r ^ 82 - 1681 * r ^ 81 - 324 * r ^ 41 - 6724 * r + 6400

noncomputable def critFortyOneDeriv (r : ℝ) : ℝ :=
  131200 * r ^ 81 - 136161 * r ^ 80 - 13284 * r ^ 40 - 6724

noncomputable def capNormFortyOne (t : ℝ) : ℝ :=
  41 / (1 + 2 * t ^ 41) - 40 / (1 + 2 * t ^ 40)

lemma menuCoeff_fortyOne_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 41 (witnessQ r) a =
      if a = 0 then
        r ^ 40 * (r ^ 41 + 82 * r - 80) / ((r ^ 41 + 2) * (r ^ 40 + 2))
      else
        (-40 * r ^ 41 + 41 * r ^ 40 + 2) / ((r ^ 41 + 2) * (r ^ 40 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyOneDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyOneDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h40 : (10 : ℝ) ≤ r ^ 40 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 40).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 40)
  have hlin : (2900 : ℝ) ≤ 131200 * r - 136161 := by linarith
  have h80 : (10 : ℝ) * r ^ 40 ≤ r ^ 80 := by
    calc
      (10 : ℝ) * r ^ 40 ≤ r ^ 40 * r ^ 40 :=
        mul_le_mul_of_nonneg_right h40 (pow_nonneg hr0 40)
      _ = r ^ 80 := by ring
  have hmul : (2900 : ℝ) * (10 * r ^ 40) ≤
      (131200 * r - 136161) * r ^ 80 := by
    apply mul_le_mul hlin h80
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 40)
    · linarith
  have hid : (131200 * r - 136161) * r ^ 80 =
      131200 * r ^ 81 - 136161 * r ^ 80 := by ring
  unfold critFortyOneDeriv
  rw [← hid]
  nlinarith [h40]


lemma fortyOne_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -40 * r ^ 41 + 41 * r ^ 40 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h40 : (10 : ℝ) ≤ r ^ 40 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 40).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 40)
  have hlin : (1 : ℝ) ≤ 40 * r - 41 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 40 * (40 * r - 41) :=
    mul_le_mul h40 hlin (by norm_num) (pow_nonneg hrpos.le 40)
  have hfactor : -40 * r ^ 41 + 41 * r ^ 40 + 2 =
      2 - r ^ 40 * (40 * r - 41) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyOneDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyOneDen r := by
  unfold fFortyOneDen
  positivity

lemma fFortyOne_inv_eq_capNormFortyOne {t : ℝ} (ht : 0 < t) :
    fFortyOne (1 / t) = 2 * capNormFortyOne t - 1 := by
  unfold fFortyOne fFortyOneNum fFortyOneDen capNormFortyOne
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-one absolute coefficient sum is `fFortyOne`. -/
lemma sum_abs_menuCoeff_fortyOne_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 41
      (witnessQ r) a|) = fFortyOne r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 41 + 2) * (r ^ 40 + 2) := by positivity
  have hc0num : 0 < r ^ 40 * (r ^ 41 + 82 * r - 80) := by
    apply mul_pos (pow_pos hrpos 40)
    nlinarith [pow_pos hrpos 41]
  have hc0 : 0 < r ^ 40 * (r ^ 41 + 82 * r - 80) /
      ((r ^ 41 + 2) * (r ^ 40 + 2)) := div_pos hc0num hD
  have hcrnum : -40 * r ^ 41 + 41 * r ^ 40 + 2 < 0 :=
    fortyOne_negative_numerator_neg hr
  have hcr : (-(40 * r ^ 41) + 41 * r ^ 40 + 2) /
      ((r ^ 41 + 2) * (r ^ 40 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyOne_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyOne fFortyOneNum fFortyOneDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyOneNum (r : ℝ) :
    HasDerivAt fFortyOneNum (81 * r ^ 80 + 6642 * r ^ 40 - 6480 * r ^ 39) r := by
  unfold fFortyOneNum
  convert (((hasDerivAt_pow 81 r).add ((hasDerivAt_pow 41 r).const_mul (162 : ℝ))).sub
    ((hasDerivAt_pow 40 r).const_mul (162 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyOne {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyOne
      (-4 * r ^ 39 * critFortyOne r / ((r ^ 41 + 2) ^ 2 * (r ^ 40 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyOneNum (81 * r ^ 80 + 6642 * r ^ 40 - 6480 * r ^ 39) r :=
    hasDerivAt_fFortyOneNum r
  have hD : HasDerivAt fFortyOneDen
      ((41 * r ^ 40) * (r ^ 40 + 2) + (r ^ 41 + 2) * (40 * r ^ 39)) r := by
    unfold fFortyOneDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 41 + 2) (41 * r ^ 40) r := by
      simpa using (hasDerivAt_pow 41 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 40 + 2) (40 * r ^ 39) r := by
      simpa using (hasDerivAt_pow 40 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyOneDen r ≠ 0 := (fFortyOneDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyOne
  refine h.congr_deriv ?_
  unfold critFortyOne fFortyOneNum fFortyOneDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyOne (r : ℝ) :
    HasDerivAt critFortyOne (critFortyOneDeriv r) r := by
  unfold critFortyOne critFortyOneDeriv
  convert (((((hasDerivAt_pow 82 r).const_mul (1600 : ℝ)).sub
    ((hasDerivAt_pow 81 r).const_mul (1681 : ℝ))).sub
    ((hasDerivAt_pow 41 r).const_mul (324 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (6724 : ℝ))) |>.add_const 6400 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyOne : StrictMonoOn critFortyOne (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyOne r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyOne r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyOneDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyOne : ℝ :=
  10677465939990382149163183 / 10000000000000000000000000
noncomputable def maximizerUpperFortyOne : ℝ :=
  10677465939990382149163184 / 10000000000000000000000000

lemma maximizerFortyOne_interval_width :
    maximizerUpperFortyOne - maximizerLowerFortyOne =
      1 / 10000000000000000000000000 := by
  norm_num [maximizerUpperFortyOne, maximizerLowerFortyOne]

lemma critFortyOne_lower_neg : critFortyOne maximizerLowerFortyOne < 0 := by
  norm_num [critFortyOne, maximizerLowerFortyOne]

lemma critFortyOne_upper_pos : 0 < critFortyOne maximizerUpperFortyOne := by
  norm_num [critFortyOne, maximizerUpperFortyOne]

lemma exists_critFortyOne_root :
    ∃ r ∈ Ioo maximizerLowerFortyOne maximizerUpperFortyOne, critFortyOne r = 0 := by
  have hcont : ContinuousOn critFortyOne
      (Icc maximizerLowerFortyOne maximizerUpperFortyOne) := by
    unfold critFortyOne
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyOne maximizerLowerFortyOne)
      (critFortyOne maximizerUpperFortyOne) := by
    constructor
    · exact critFortyOne_lower_neg.le
    · exact critFortyOne_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyOne, maximizerUpperFortyOne] :
      maximizerLowerFortyOne ≤ maximizerUpperFortyOne) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyOne := by
    intro h
    subst r
    exact (ne_of_lt critFortyOne_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyOne := by
    intro h
    subst r
    exact (ne_of_gt critFortyOne_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyOne_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyOne r₀ = 0) : critFortyOne r < 0 := by
  have hlt := strictMonoOn_critFortyOne hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyOne_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyOne r₀ = 0) : 0 < critFortyOne r := by
  have hlt := strictMonoOn_critFortyOne hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyOne_Ici : ContinuousOn fFortyOne (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortyOne (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyOne_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyOne r₀ = 0) : 0 < deriv fFortyOne r := by
  rw [(hasDerivAt_fFortyOne (by linarith : 0 < r)).deriv]
  have hcrit := critFortyOne_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 39 * critFortyOne r := by
    have hpos : 0 < (4 * r ^ 39) * (-critFortyOne r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyOne_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyOne r₀ = 0) : deriv fFortyOne r < 0 := by
  rw [(hasDerivAt_fFortyOne (by linarith : 0 < r)).deriv]
  have hcrit := critFortyOne_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 39 * critFortyOne r < 0 := by
    have hpos : 0 < (4 * r ^ 39) * critFortyOne r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyOne maximizerUpperFortyOne,
      critFortyOne r₀ = 0 ∧
      IsMaxOn fFortyOne (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyOne r < fFortyOne r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyOne_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortyOne := by
      norm_num [maximizerLowerFortyOne]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyOne (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortyOne_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyOne_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyOne (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyOne_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyOne_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyOneNum (r : ℝ) : ℝ :=
  81 * r ^ 41 + 6642 * r - 6480

noncomputable def criticalValueFortyOneDen (r : ℝ) : ℝ :=
  81 * r ^ 41 + 82 * r + 80

noncomputable def criticalValueFortyOne (r : ℝ) : ℝ :=
  criticalValueFortyOneNum r / criticalValueFortyOneDen r

lemma criticalValueFortyOneDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyOneDen r := by
  unfold criticalValueFortyOneDen
  positivity

lemma fFortyOne_eq_criticalValueFortyOne_of_critFortyOne_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyOne r = 0) : fFortyOne r = criticalValueFortyOne r := by
  have hD : 0 < fFortyOneDen r := fFortyOneDen_pos hr
  have hB : 0 < criticalValueFortyOneDen r := criticalValueFortyOneDen_pos hr.le
  change fFortyOneNum r / fFortyOneDen r = criticalValueFortyOneNum r / criticalValueFortyOneDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyOneNum r * criticalValueFortyOneDen r -
      criticalValueFortyOneNum r * fFortyOneDen r = 4 * critFortyOne r := by
    unfold fFortyOneNum fFortyOneDen criticalValueFortyOneNum criticalValueFortyOneDen critFortyOne
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyOneNum (r : ℝ) :
    HasDerivAt criticalValueFortyOneNum (3321 * r ^ 40 + 6642) r := by
  unfold criticalValueFortyOneNum
  convert (((hasDerivAt_pow 41 r).const_mul (81 : ℝ)).add
    ((hasDerivAt_id r).const_mul (6642 : ℝ))) |>.sub_const 6480 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyOneDen (r : ℝ) :
    HasDerivAt criticalValueFortyOneDen (3321 * r ^ 40 + 82) r := by
  unfold criticalValueFortyOneDen
  convert (((hasDerivAt_pow 41 r).const_mul (81 : ℝ)).add
    ((hasDerivAt_id r).const_mul (82 : ℝ))) |>.add_const 80 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyOne {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyOne
      (531360 * (-40 * r ^ 41 + 41 * r ^ 40 + 2) / (criticalValueFortyOneDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyOneNum (3321 * r ^ 40 + 6642) r :=
    hasDerivAt_criticalValueFortyOneNum r
  have hD : HasDerivAt criticalValueFortyOneDen (3321 * r ^ 40 + 82) r :=
    hasDerivAt_criticalValueFortyOneDen r
  have hne : criticalValueFortyOneDen r ≠ 0 := (criticalValueFortyOneDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyOne
  refine h.congr_deriv ?_
  have hB : 0 < 81 * r ^ 41 + 82 * r + 80 := by positivity
  unfold criticalValueFortyOneNum criticalValueFortyOneDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyOne :
    StrictAntiOn criticalValueFortyOne (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyOne (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyOne hr0).deriv]
    have hnum : 531360 * (-40 * r ^ 41 + 41 * r ^ 40 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyOne_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyOneDen_pos hr0))


noncomputable def maximumLowerFortyOne : ℝ :=
  13272776141677321766258683 / 10000000000000000000000000
noncomputable def maximumUpperFortyOne : ℝ :=
  13272776141677321766258690 / 10000000000000000000000000
noncomputable def fortyOneWitnessValue : ℝ :=
  13272776141677321766258685 / 10000000000000000000000000
noncomputable def fortyOneCap : ℝ := maximumUpperFortyOne
noncomputable def fortyOnePos : ℝ := (fortyOneCap + 1) / 2

lemma maximumLowerFortyOne_le_criticalValueFortyOne_upper :
    maximumLowerFortyOne ≤ criticalValueFortyOne maximizerUpperFortyOne := by
  norm_num [maximumLowerFortyOne, criticalValueFortyOne, criticalValueFortyOneNum,
    criticalValueFortyOneDen, maximizerUpperFortyOne]

lemma criticalValueFortyOne_lower_le_maximumUpperFortyOne :
    criticalValueFortyOne maximizerLowerFortyOne ≤ maximumUpperFortyOne := by
  norm_num [maximumUpperFortyOne, criticalValueFortyOne, criticalValueFortyOneNum,
    criticalValueFortyOneDen, maximizerLowerFortyOne]

lemma fFortyOne_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyOne maximizerUpperFortyOne)
    (hroot : critFortyOne r₀ = 0) :
    maximumLowerFortyOne ≤ fFortyOne r₀ ∧ fFortyOne r₀ ≤ maximumUpperFortyOne := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortyOne := by
    norm_num [maximizerLowerFortyOne]
  have hUdom : 106 / 100 ≤ maximizerUpperFortyOne := by
    norm_num [maximizerUpperFortyOne]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyOne_eq_criticalValueFortyOne_of_critFortyOne_eq_zero hrpos hroot
  have hlower : criticalValueFortyOne maximizerUpperFortyOne ≤ fFortyOne r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyOne hrdom hUdom hr₀.2).le
  have hupper : fFortyOne r₀ ≤ criticalValueFortyOne maximizerLowerFortyOne := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyOne hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyOne_le_criticalValueFortyOne_upper.trans hlower,
    hupper.trans criticalValueFortyOne_lower_le_maximumUpperFortyOne⟩

theorem exists_twoLevelFortyOne_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyOne maximizerUpperFortyOne,
      critFortyOne r₀ = 0 ∧
      IsMaxOn fFortyOne (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyOne r < fFortyOne r₀) ∧
      maximumLowerFortyOne ≤ fFortyOne r₀ ∧ fFortyOne r₀ ≤ maximumUpperFortyOne := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyOne_unique_maximizer
  have hbounds := fFortyOne_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyOne_value_width :
    maximumUpperFortyOne - maximumLowerFortyOne =
      7 / 10000000000000000000000000 := by
  norm_num [maximumUpperFortyOne, maximumLowerFortyOne]

lemma fFortyOne_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortyOne r ≤ sharpMenuConstant 3 41 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 41) (c := fFortyOne r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyOne_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyOne_le_sharpMenuConstant :
    maximumLowerFortyOne ≤ sharpMenuConstant 3 41 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyOne_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortyOne := by
    norm_num [maximizerLowerFortyOne]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyOne_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyOne_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

namespace SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`29/25`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortyOneSign (t : ℝ) : ℝ :=
  6400 * t ^ 82 - 6724 * t ^ 81 - 324 * t ^ 41 - 1681 * t + 1600

lemma hasDerivAt_capNormFortyOneSign (t : ℝ) :
    HasDerivAt capNormFortyOneSign
      (524800 * t ^ 81 - 544644 * t ^ 80 - 13284 * t ^ 40 - 1681) t := by
  unfold capNormFortyOneSign
  convert (((((hasDerivAt_pow 82 t).const_mul (6400 : ℝ)).sub
    ((hasDerivAt_pow 81 t).const_mul (6724 : ℝ))).sub
    ((hasDerivAt_pow 41 t).const_mul (324 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1681 : ℝ))) |>.add_const 1600 using 1 <;>
    norm_num <;> ring

lemma capNormFortyOneSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    524800 * t ^ 81 - 544644 * t ^ 80 - 13284 * t ^ 40 - 1681 < 0 := by
  have hpow : t ^ 81 ≤ t ^ 80 := by
    rw [show 81 = 80 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 80]
  have h40 := pow_nonneg ht0 40
  have h80 := pow_nonneg ht0 80
  nlinarith

lemma strictAntiOn_capNormFortyOneSign :
    StrictAntiOn capNormFortyOneSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyOneSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyOneSign t).deriv]
    exact capNormFortyOneSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyOneSign_endpoint_neg :
    capNormFortyOneSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortyOneSign]

lemma hasDerivAt_capNormFortyOne {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyOne
      (2 * t ^ 39 * capNormFortyOneSign t /
        ((1 + 2 * t ^ 41) ^ 2 * (1 + 2 * t ^ 40) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 41) (82 * t ^ 40) t := by
    convert ((hasDerivAt_pow 41 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 40) (80 * t ^ 39) t := by
    convert ((hasDerivAt_pow 40 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 41 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 40 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (41 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (40 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyOne
  refine h.congr_deriv ?_
  unfold capNormFortyOneSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyOne_Icc :
    StrictAntiOn capNormFortyOne (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyOne (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyOne ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortyOneSign t < 0 :=
      (strictAntiOn_capNormFortyOneSign hleft hmem ht.1).trans
        capNormFortyOneSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 41 := by positivity
    have hB : 0 < 1 + 2 * t ^ 40 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 39) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyOne_endpoint_le_complementCap :
    capNormFortyOne (100 / 106 : ℝ) ≤ 29 / 25 := by
  norm_num [capNormFortyOne]

lemma capNormFortyOne_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyOne t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 41 := by positivity
  have hB : 0 < 1 + 2 * t ^ 40 := by positivity
  have hg : capNormFortyOne t =
      (1 + 82 * t ^ 40 - 80 * t ^ 41) /
        ((1 + 2 * t ^ 41) * (1 + 2 * t ^ 40)) := by
    unfold capNormFortyOne
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 41 * t - 40 + 2 * t ^ 41 := by
    nlinarith [pow_nonneg ht0 41]
  have hfactor : (1 + 2 * t ^ 41) * (1 + 2 * t ^ 40) -
      (1 + 82 * t ^ 40 - 80 * t ^ 41) =
      2 * t ^ 40 * (41 * t - 40 + 2 * t ^ 41) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 41) * (1 + 2 * t ^ 40) -
      (1 + 82 * t ^ 40 - 80 * t ^ 41) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyOne_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortyOne t ≤ 29 / 25 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyOne_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyOne_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyOne_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 29 / 25)


lemma one_le_fortyOnePos : 1 ≤ fortyOnePos := by
  norm_num [fortyOnePos, fortyOneCap, maximumUpperFortyOne]

lemma complementCap_le_fortyOnePos : 29 / 25 ≤ fortyOnePos := by
  norm_num [fortyOnePos, fortyOneCap, maximumUpperFortyOne]

lemma one_add_negFortyOne_le_fortyOnePos : 1 + 17 / 125 ≤ fortyOnePos := by
  norm_num [fortyOnePos, fortyOneCap, maximumUpperFortyOne]

lemma capNormFortyOne_le_fortyOnePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyOne t ≤ fortyOnePos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyOne 0 = 1 := by norm_num [capNormFortyOne]
      rw [h0]
      exact one_le_fortyOnePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyOne_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortyOne (1 / t) ≤ fFortyOne r₀ := hmax hmem
      rw [fFortyOne_inv_eq_capNormFortyOne htpos] at hle
      have hup' : fFortyOne r₀ ≤ fortyOneCap := by simpa [fortyOneCap] using hup
      dsimp [fortyOnePos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyOne_le_complementCap hlarge).trans complementCap_le_fortyOnePos


lemma power_mean_fortyOne_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 40 + v ^ 40) ^ 41 ≤ 2 * (u ^ 41 + v ^ 41) ^ 40 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 40, v ^ 40]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (41 : ℝ) / 40) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 40) ^ ((41 : ℝ) / 40) = u ^ 41 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 40) ^ ((41 : ℝ) / 40) = v ^ 41 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 40 + 1 / 2 * v ^ 40
  let B : ℝ := 1 / 2 * u ^ 41 + 1 / 2 * v ^ 41
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((41 : ℝ) / 40) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 40
  have hleft : (A ^ ((41 : ℝ) / 40)) ^ (40 : ℕ) = A ^ (41 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 40 + 1 / 2 * v ^ 40 = (u ^ 40 + v ^ 40) / 2 by ring,
    show 1 / 2 * u ^ 41 + 1 / 2 * v ^ 41 = (u ^ 41 + v ^ 41) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyOne_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 41 q a =
      41 / (∑ b ∈ t, (q a / q b) ^ 41) -
        40 / (∑ b ∈ t, (q a / q b) ^ 40) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-40 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-41 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 40 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 41 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-40 : ℝ) = ((q b) ^ 40)⁻¹ := by
    rw [show (-40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-41 : ℝ) = ((q b) ^ 41)⁻¹ := by
    rw [show (-41 : ℝ) = -((41 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 40) =
      q a ^ 40 * ∑ b ∈ t, q b ^ (-40 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 40) = ∑ b ∈ t, q a ^ 40 * ((q b) ^ 40)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 40 * ∑ b ∈ t, ((q b) ^ 40)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 40 * ∑ b ∈ t, q b ^ (-40 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 41) =
      q a ^ 41 * ∑ b ∈ t, q b ^ (-41 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 41) = ∑ b ∈ t, q a ^ 41 * ((q b) ^ 41)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 41 * ∑ b ∈ t, ((q b) ^ 41)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 41 * ∑ b ∈ t, q b ^ (-41 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fortyOne coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyOne_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 41 q a =
      41 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41) -
        40 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 40) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 40) =
          (q a / q a) ^ 40 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 40) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 41) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 41) =
          (q a / q a) ^ 41 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 41) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyOne_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fortyOne coefficient on at most three actions is at most
`fortyOnePos`. -/
lemma menuCoeff_fortyOne_le_fortyOnePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 41 q a ≤ fortyOnePos := by
  classical
  rw [menuCoeff_fortyOne_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyOne] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 40) (c := fortyOnePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyOne_two hu hv)
      (fun u hu => by simpa [capNormFortyOne] using capNormFortyOne_le_fortyOnePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

namespace SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-40 : ℝ)) / (∑ a ∈ t, q a ^ (-41 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-41 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-41 : ℝ) ≤ q a ^ (-40 : ℝ) := by
    intro a ha
    rw [show (-40 : ℝ) = 1 + (-41) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyOne_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 41 q a =
      (q a ^ (-41 : ℝ) / (∑ b ∈ t, q b ^ (-41 : ℝ))) *
        (41 - 40 * q a / ((∑ b ∈ t, q b ^ (-40 : ℝ)) /
          (∑ b ∈ t, q b ^ (-41 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-40 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-41 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-40 : ℝ) = q a * q a ^ (-41 : ℝ) := by
    rw [show (-40 : ℝ) = 1 + (-41) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (41/40)^2`. -/
lemma bernoulliFortyOne_left_identity (x : ℝ) :
    (40 / 41 : ℝ) ^ 81 * ((41 / 40 : ℝ) ^ 2) ^ 41 *
      (1 + 41 * (x / ((41 / 40 : ℝ) ^ 2) - 1)) = 40 * x - 41 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyOne_right_identity (x : ℝ) :
    (40 / 41 : ℝ) ^ 81 * ((41 / 40 : ℝ) ^ 2) ^ 41 *
      (x / ((41 / 40 : ℝ) ^ 2)) ^ 41 =
    (40 / 41 : ℝ) ^ 81 * x ^ 41 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyOne_mul_le {x : ℝ} (hx : 41 / 40 ≤ x) :
    x ^ (-41 : ℝ) * (40 * x - 41) ≤ (40 / 41 : ℝ) ^ 81 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-41 : ℝ) = (x ^ (41 : ℕ))⁻¹ := by
    rw [show (-41 : ℝ) = -((41 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (41 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((41 / 40 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((41 / 40 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 41
  have hM : 0 ≤ (40 / 41 : ℝ) ^ 81 * ((41 / 40 : ℝ) ^ 2) ^ 41 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyOne_left_identity, bernoulliFortyOne_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyOne_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 41 q a ≤ (40 / 41) ^ 81 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-40 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-41 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-41 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 41 q a =
      (q a ^ (-41 : ℝ) / Z₁₁) * (41 - 40 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyOne_eq_ratio ht hq ha
  have hM : 0 ≤ (40 / 41 : ℝ) ^ 81 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 41 q a
  · linarith
  have hcneg : menuCoeff t 41 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-41 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 41 - 40 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-41 : ℝ) / Z₁₁) * (41 - 40 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (41 : ℝ) / 40 < q a / μ := by
    have h1 : 41 < (40 * q a) / μ := by linarith [hbracket]
    have h2 : 41 * μ < 40 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 41 / 40 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-41 : ℝ) = q a₀ ^ (-41 : ℝ) * x ^ (-41 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-41 : ℝ) / Z₁₁ ≤ x ^ (-41 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-41 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 40 * q a / q a₀ - 41 = 40 * x - 41 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-41 : ℝ) / Z₁₁) * (41 - 40 * q a / μ)) =
        (q a ^ (-41 : ℝ) / Z₁₁) * (40 * q a / μ - 41) := by ring
    _ ≤ (q a ^ (-41 : ℝ) / Z₁₁) * (40 * q a / q a₀ - 41) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 40 * q a / μ = 40 * (q a / μ) := by ring
      have h2q0 : 40 * q a / q a₀ = 40 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-41 : ℝ) / Z₁₁) * (40 * x - 41) := by rw [hfactor]
    _ ≤ x ^ (-41 : ℝ) * (40 * x - 41) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (40 / 41) ^ 81 := rpow_neg_fortyOne_mul_le hx

lemma neg_fortyOne_constant_le_17_125 : (40 / 41 : ℝ) ^ 81 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyOne_le_fortyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 41 q a|) ≤ fortyOneCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyOnePos - 1 = fortyOneCap := by
    dsimp [fortyOnePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 41 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyOnePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyOne_le_fortyOnePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyOne_le ht hq ha₀ hmin ha).trans
      neg_fortyOne_constant_le_17_125)
    one_le_fortyOnePos one_add_negFortyOne_le_fortyOnePos

lemma menuMeanBound_fin_three_fortyOne_fortyOneCap :
    MenuMeanBound (Fin 3) 3 41 fortyOneCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyOne_le_fortyOneCap ht hcard hq

lemma universalMenuBound_three_fortyOne_fortyOneCap :
    UniversalMenuBound 3 41 fortyOneCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyOne_le_fortyOneCap ht hcard hq

lemma sharpMenuConstant_three_fortyOne_le_fortyOneCap :
    sharpMenuConstant 3 41 ≤ fortyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyOne_fortyOneCap

noncomputable def fortyOneRationalWitnessValue : ℝ := fFortyOne maximizerUpperFortyOne

lemma sum_abs_menuCoeff_fortyOne_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 41
      (witnessQ maximizerUpperFortyOne) a|) = fortyOneRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyOne_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyOne] : 106 / 100 ≤ maximizerUpperFortyOne)]
  rfl

lemma fortyOneRationalWitnessValue_le_sharpMenuConstant :
    fortyOneRationalWitnessValue ≤ sharpMenuConstant 3 41 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 41) (c := fortyOneRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyOne)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyOne]) i)
    sum_abs_menuCoeff_fortyOne_twoLevel_maximizerUpper

lemma fortyOneWitnessValue_le_fortyOneRationalWitnessValue :
    fortyOneWitnessValue ≤ fortyOneRationalWitnessValue := by
  norm_num [fortyOneWitnessValue, maximumLowerFortyOne, fortyOneRationalWitnessValue,
    fFortyOne, fFortyOneNum, fFortyOneDen, maximizerUpperFortyOne]

lemma fortyOneWitnessValue_le_sharpMenuConstant :
    fortyOneWitnessValue ≤ sharpMenuConstant 3 41 :=
  fortyOneWitnessValue_le_fortyOneRationalWitnessValue.trans
    fortyOneRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyOne_bracket_fortyOneCap :
    fortyOneWitnessValue ≤ sharpMenuConstant 3 41 ∧
      sharpMenuConstant 3 41 ≤ fortyOneCap :=
  ⟨fortyOneWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyOne_le_fortyOneCap⟩

lemma fortyOneCap_bracket_width :
    fortyOneCap - fortyOneWitnessValue =
      5 / 10000000000000000000000000 := by
  norm_num [fortyOneCap, fortyOneWitnessValue, maximumUpperFortyOne, maximumLowerFortyOne]

lemma fortyOneCap_eq_explicit :
    fortyOneCap = 13272776141677321766258690 / 10000000000000000000000000 := by
  rfl

lemma fortyOnePos_eq_explicit :
    fortyOnePos = 23272776141677321766258690 / 20000000000000000000000000 := by
  norm_num [fortyOnePos, fortyOneCap, maximumUpperFortyOne]

lemma fortyOneCap_lt_four_thirds : fortyOneCap < 4 / 3 := by
  norm_num [fortyOneCap, maximumUpperFortyOne]

lemma sharpMenuConstant_three_fortyOne_lt_four_thirds :
    sharpMenuConstant 3 41 < 4 / 3 :=
  sharpMenuConstant_three_fortyOne_le_fortyOneCap.trans_lt fortyOneCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyOne_explicit :
    MenuMeanBound (Fin 3) 3 41
      (13272776141677321766258690 / 10000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyOne_le_fortyOneCap (A := Fin 3) ht hcard hq
  norm_num [fortyOneCap, maximumUpperFortyOne] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyOne_bracket_explicit :
    (13272776141677321766258685 / 10000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 41 ∧
      sharpMenuConstant 3 41 ≤
        13272776141677321766258690 / 10000000000000000000000000 := by
  simpa only [fortyOneWitnessValue, fortyOneCap, maximumLowerFortyOne, maximumUpperFortyOne] using
    sharpMenuConstant_three_fortyOne_bracket_fortyOneCap

end SafeAgents.Rough.Cap4.ThreeActionFortyOneM4

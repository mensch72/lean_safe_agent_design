import Trial.Rules.RoughCapThreeTwenty
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-one: exact two-level scalar classification

The exponent-twenty-one maximizer lies in `[9/8, 3/2)`, so the classified domain is
`[9/8, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyOneNum (r : ℝ) : ℝ :=
  r ^ 41 + 82 * r ^ 21 - 82 * r ^ 20 - 4

noncomputable def fTwentyOneDen (r : ℝ) : ℝ := (r ^ 21 + 2) * (r ^ 20 + 2)

noncomputable def fTwentyOne (r : ℝ) : ℝ := fTwentyOneNum r / fTwentyOneDen r

noncomputable def critTwentyOne (r : ℝ) : ℝ :=
  400 * r ^ 42 - 441 * r ^ 41 - 164 * r ^ 21 - 1764 * r + 1600

noncomputable def critTwentyOneDeriv (r : ℝ) : ℝ :=
  16800 * r ^ 41 - 18081 * r ^ 40 - 3444 * r ^ 20 - 1764

noncomputable def capNormTwentyOne (t : ℝ) : ℝ :=
  21 / (1 + 2 * t ^ 21) - 20 / (1 + 2 * t ^ 20)

lemma menuCoeff_twentyOne_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 21 (witnessQ r) a =
      if a = 0 then
        r ^ 20 * (r ^ 21 + 42 * r - 40) / ((r ^ 21 + 2) * (r ^ 20 + 2))
      else
        (-20 * r ^ 21 + 21 * r ^ 20 + 2) / ((r ^ 21 + 2) * (r ^ 20 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyOneDeriv_pos_of_nine_eighths_le {r : ℝ} (hr : 9 / 8 ≤ r) :
    0 < critTwentyOneDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 20 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 20).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 20)
  have hlin : (819 : ℝ) ≤ 16800 * r - 18081 := by linarith
  have h38 : (8 : ℝ) * r ^ 20 ≤ r ^ 40 := by
    calc
      (8 : ℝ) * r ^ 20 ≤ r ^ 20 * r ^ 20 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 20)
      _ = r ^ 40 := by ring
  have hmul : (819 : ℝ) * (8 * r ^ 20) ≤
      (16800 * r - 18081) * r ^ 40 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 20)
    · linarith
  have hid : (16800 * r - 18081) * r ^ 40 =
      16800 * r ^ 41 - 18081 * r ^ 40 := by ring
  unfold critTwentyOneDeriv
  rw [← hid]
  linarith



lemma twentyOne_negative_numerator_neg {r : ℝ} (hr : 9 / 8 ≤ r) :
    -20 * r ^ 21 + 21 * r ^ 20 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 20 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 20).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 20)
  have hlin : (5 / 4 : ℝ) ≤ 20 * r - 21 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 20 * (20 * r - 21) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -20 * r ^ 21 + 21 * r ^ 20 + 2 =
      2 - r ^ 20 * (20 * r - 21) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyOneDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyOneDen r := by
  unfold fTwentyOneDen
  positivity

lemma fTwentyOne_inv_eq_capNormTwentyOne {t : ℝ} (ht : 0 < t) :
    fTwentyOne (1 / t) = 2 * capNormTwentyOne t - 1 := by
  unfold fTwentyOne fTwentyOneNum fTwentyOneDen capNormTwentyOne
  field_simp [ht.ne']
  ring

/-- On `r ≥ 9/8`, the exponent-twenty-one absolute coefficient sum is `fTwentyOne`. -/
lemma sum_abs_menuCoeff_twentyOne_twoLevel_of_nine_eighths_le {r : ℝ}
    (hr : 9 / 8 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 21
      (witnessQ r) a|) = fTwentyOne r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 21 + 2) * (r ^ 20 + 2) := by positivity
  have hc0num : 0 < r ^ 20 * (r ^ 21 + 42 * r - 40) := by
    apply mul_pos (pow_pos hrpos 20)
    nlinarith [pow_pos hrpos 21]
  have hc0 : 0 < r ^ 20 * (r ^ 21 + 42 * r - 40) /
      ((r ^ 21 + 2) * (r ^ 20 + 2)) := div_pos hc0num hD
  have hcrnum : -20 * r ^ 21 + 21 * r ^ 20 + 2 < 0 :=
    twentyOne_negative_numerator_neg hr
  have hcr : (-(20 * r ^ 21) + 21 * r ^ 20 + 2) /
      ((r ^ 21 + 2) * (r ^ 20 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyOne_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyOne fTwentyOneNum fTwentyOneDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyOneNum (r : ℝ) :
    HasDerivAt fTwentyOneNum (41 * r ^ 40 + 1722 * r ^ 20 - 1640 * r ^ 19) r := by
  unfold fTwentyOneNum
  convert (((hasDerivAt_pow 41 r).add ((hasDerivAt_pow 21 r).const_mul (82 : ℝ))).sub
    ((hasDerivAt_pow 20 r).const_mul (82 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyOne {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyOne
      (-4 * r ^ 19 * critTwentyOne r / ((r ^ 21 + 2) ^ 2 * (r ^ 20 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyOneNum (41 * r ^ 40 + 1722 * r ^ 20 - 1640 * r ^ 19) r :=
    hasDerivAt_fTwentyOneNum r
  have hD : HasDerivAt fTwentyOneDen
      ((21 * r ^ 20) * (r ^ 20 + 2) + (r ^ 21 + 2) * (20 * r ^ 19)) r := by
    unfold fTwentyOneDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 21 + 2) (21 * r ^ 20) r := by
      simpa using (hasDerivAt_pow 21 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 20 + 2) (20 * r ^ 19) r := by
      simpa using (hasDerivAt_pow 20 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyOneDen r ≠ 0 := (fTwentyOneDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyOne
  refine h.congr_deriv ?_
  unfold critTwentyOne fTwentyOneNum fTwentyOneDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyOne (r : ℝ) :
    HasDerivAt critTwentyOne (critTwentyOneDeriv r) r := by
  unfold critTwentyOne critTwentyOneDeriv
  convert (((((hasDerivAt_pow 42 r).const_mul (400 : ℝ)).sub
    ((hasDerivAt_pow 41 r).const_mul (441 : ℝ))).sub
    ((hasDerivAt_pow 21 r).const_mul (164 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1764 : ℝ))) |>.add_const 1600 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyOne : StrictMonoOn critTwentyOne (Set.Ici (9 / 8 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (9 / 8 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyOne r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyOne r).hasDerivWithinAt
  · intro r hr
    have hr' : 9 / 8 ≤ r := interior_subset hr
    exact critTwentyOneDeriv_pos_of_nine_eighths_le hr'


noncomputable def maximizerLowerTwentyOne : ℝ := 1138283239981736217 / 1000000000000000000
noncomputable def maximizerUpperTwentyOne : ℝ := 1138283239981736218 / 1000000000000000000

lemma maximizerTwentyOne_interval_width :
    maximizerUpperTwentyOne - maximizerLowerTwentyOne = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyOne, maximizerLowerTwentyOne]

lemma critTwentyOne_lower_neg : critTwentyOne maximizerLowerTwentyOne < 0 := by
  norm_num [critTwentyOne, maximizerLowerTwentyOne]

lemma critTwentyOne_upper_pos : 0 < critTwentyOne maximizerUpperTwentyOne := by
  norm_num [critTwentyOne, maximizerUpperTwentyOne]

lemma exists_critTwentyOne_root :
    ∃ r ∈ Ioo maximizerLowerTwentyOne maximizerUpperTwentyOne, critTwentyOne r = 0 := by
  have hcont : ContinuousOn critTwentyOne
      (Icc maximizerLowerTwentyOne maximizerUpperTwentyOne) := by
    unfold critTwentyOne
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyOne maximizerLowerTwentyOne)
      (critTwentyOne maximizerUpperTwentyOne) := by
    constructor
    · exact critTwentyOne_lower_neg.le
    · exact critTwentyOne_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyOne, maximizerUpperTwentyOne] :
      maximizerLowerTwentyOne ≤ maximizerUpperTwentyOne) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyOne := by
    intro h
    subst r
    exact (ne_of_lt critTwentyOne_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyOne := by
    intro h
    subst r
    exact (ne_of_gt critTwentyOne_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyOne_neg_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyOne r₀ = 0) : critTwentyOne r < 0 := by
  have hlt := strictMonoOn_critTwentyOne hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyOne_pos_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyOne r₀ = 0) : 0 < critTwentyOne r := by
  have hlt := strictMonoOn_critTwentyOne hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyOne_Ici : ContinuousOn fTwentyOne (Set.Ici (9 / 8 : ℝ)) := by
  intro r hr
  change 9 / 8 ≤ r at hr
  exact (hasDerivAt_fTwentyOne (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyOne_pos_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyOne r₀ = 0) : 0 < deriv fTwentyOne r := by
  rw [(hasDerivAt_fTwentyOne (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyOne_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 19 * critTwentyOne r := by
    have hpos : 0 < (4 * r ^ 19) * (-critTwentyOne r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyOne_neg_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyOne r₀ = 0) : deriv fTwentyOne r < 0 := by
  rw [(hasDerivAt_fTwentyOne (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyOne_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 19 * critTwentyOne r < 0 := by
    have hpos : 0 < (4 * r ^ 19) * critTwentyOne r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyOne maximizerUpperTwentyOne,
      critTwentyOne r₀ = 0 ∧
      IsMaxOn fTwentyOne (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyOne r < fTwentyOne r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyOne_root
  have hr₀2 : 9 / 8 ≤ r₀ := by
    have hlow : 9 / 8 ≤ maximizerLowerTwentyOne := by
      norm_num [maximizerLowerTwentyOne]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyOne (Icc (9 / 8 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (9 / 8 : ℝ) r₀)
    · exact continuousOn_fTwentyOne_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyOne_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyOne (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyOne_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 9 / 8 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyOne_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (9 / 8 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueTwentyOneNum (r : ℝ) : ℝ :=
  41 * r ^ 21 + 1722 * r - 1640

noncomputable def criticalValueTwentyOneDen (r : ℝ) : ℝ :=
  41 * r ^ 21 + 42 * r + 40

noncomputable def criticalValueTwentyOne (r : ℝ) : ℝ :=
  criticalValueTwentyOneNum r / criticalValueTwentyOneDen r

lemma criticalValueTwentyOneDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyOneDen r := by
  unfold criticalValueTwentyOneDen
  positivity

lemma fTwentyOne_eq_criticalValueTwentyOne_of_critTwentyOne_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyOne r = 0) : fTwentyOne r = criticalValueTwentyOne r := by
  have hD : 0 < fTwentyOneDen r := fTwentyOneDen_pos hr
  have hB : 0 < criticalValueTwentyOneDen r := criticalValueTwentyOneDen_pos hr.le
  change fTwentyOneNum r / fTwentyOneDen r = criticalValueTwentyOneNum r / criticalValueTwentyOneDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyOneNum r * criticalValueTwentyOneDen r -
      criticalValueTwentyOneNum r * fTwentyOneDen r = 4 * critTwentyOne r := by
    unfold fTwentyOneNum fTwentyOneDen criticalValueTwentyOneNum criticalValueTwentyOneDen critTwentyOne
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyOneNum (r : ℝ) :
    HasDerivAt criticalValueTwentyOneNum (861 * r ^ 20 + 1722) r := by
  unfold criticalValueTwentyOneNum
  convert (((hasDerivAt_pow 21 r).const_mul (41 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1722 : ℝ))) |>.sub_const 1640 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyOneDen (r : ℝ) :
    HasDerivAt criticalValueTwentyOneDen (861 * r ^ 20 + 42) r := by
  unfold criticalValueTwentyOneDen
  convert (((hasDerivAt_pow 21 r).const_mul (41 : ℝ)).add
    ((hasDerivAt_id r).const_mul (42 : ℝ))) |>.add_const 40 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyOne {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyOne
      (68880 * (-20 * r ^ 21 + 21 * r ^ 20 + 2) / (criticalValueTwentyOneDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyOneNum (861 * r ^ 20 + 1722) r :=
    hasDerivAt_criticalValueTwentyOneNum r
  have hD : HasDerivAt criticalValueTwentyOneDen (861 * r ^ 20 + 42) r :=
    hasDerivAt_criticalValueTwentyOneDen r
  have hne : criticalValueTwentyOneDen r ≠ 0 := (criticalValueTwentyOneDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyOne
  refine h.congr_deriv ?_
  have hB : 0 < 41 * r ^ 21 + 42 * r + 40 := by positivity
  unfold criticalValueTwentyOneNum criticalValueTwentyOneDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyOne :
    StrictAntiOn criticalValueTwentyOne (Set.Ici (9 / 8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (9 / 8 : ℝ))
  · intro r hr
    change 9 / 8 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyOne (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 9 / 8 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyOne hr0).deriv]
    have hnum : 68880 * (-20 * r ^ 21 + 21 * r ^ 20 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyOne_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyOneDen_pos hr0))


noncomputable def maximumLowerTwentyOne : ℝ := 1327128482701166 / 1000000000000000
noncomputable def maximumUpperTwentyOne : ℝ := 1327128482701167 / 1000000000000000
noncomputable def twentyOneWitnessValue : ℝ := maximumLowerTwentyOne
noncomputable def twentyOneCap : ℝ := maximumUpperTwentyOne
noncomputable def twentyOnePos : ℝ := (twentyOneCap + 1) / 2

lemma maximumLowerTwentyOne_le_criticalValueTwentyOne_upper :
    maximumLowerTwentyOne ≤ criticalValueTwentyOne maximizerUpperTwentyOne := by
  norm_num [maximumLowerTwentyOne, criticalValueTwentyOne, criticalValueTwentyOneNum,
    criticalValueTwentyOneDen, maximizerUpperTwentyOne]

lemma criticalValueTwentyOne_lower_le_maximumUpperTwentyOne :
    criticalValueTwentyOne maximizerLowerTwentyOne ≤ maximumUpperTwentyOne := by
  norm_num [maximumUpperTwentyOne, criticalValueTwentyOne, criticalValueTwentyOneNum,
    criticalValueTwentyOneDen, maximizerLowerTwentyOne]

lemma fTwentyOne_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyOne maximizerUpperTwentyOne)
    (hroot : critTwentyOne r₀ = 0) :
    maximumLowerTwentyOne ≤ fTwentyOne r₀ ∧ fTwentyOne r₀ ≤ maximumUpperTwentyOne := by
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyOne := by
    norm_num [maximizerLowerTwentyOne]
  have hUdom : 9 / 8 ≤ maximizerUpperTwentyOne := by
    norm_num [maximizerUpperTwentyOne]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyOne_eq_criticalValueTwentyOne_of_critTwentyOne_eq_zero hrpos hroot
  have hlower : criticalValueTwentyOne maximizerUpperTwentyOne ≤ fTwentyOne r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyOne hrdom hUdom hr₀.2).le
  have hupper : fTwentyOne r₀ ≤ criticalValueTwentyOne maximizerLowerTwentyOne := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyOne hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyOne_le_criticalValueTwentyOne_upper.trans hlower,
    hupper.trans criticalValueTwentyOne_lower_le_maximumUpperTwentyOne⟩

theorem exists_twoLevelTwentyOne_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyOne maximizerUpperTwentyOne,
      critTwentyOne r₀ = 0 ∧
      IsMaxOn fTwentyOne (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyOne r < fTwentyOne r₀) ∧
      maximumLowerTwentyOne ≤ fTwentyOne r₀ ∧ fTwentyOne r₀ ≤ maximumUpperTwentyOne := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyOne_unique_maximizer
  have hbounds := fTwentyOne_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyOne_value_width :
    maximumUpperTwentyOne - maximumLowerTwentyOne = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyOne, maximumLowerTwentyOne]

lemma fTwentyOne_le_sharpMenuConstant {r : ℝ} (hr : 9 / 8 ≤ r) :
    fTwentyOne r ≤ sharpMenuConstant 3 21 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 21) (c := fTwentyOne r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyOne_twoLevel_of_nine_eighths_le hr)

lemma maximumLowerTwentyOne_le_sharpMenuConstant :
    maximumLowerTwentyOne ≤ sharpMenuConstant 3 21 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyOne_root
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyOne := by
    norm_num [maximizerLowerTwentyOne]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyOne_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyOne_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `8/9` is nonnegative. -/
lemma capNormTwentyOne_le_complementCap {t : ℝ} (ht : 8 / 9 ≤ t) :
    capNormTwentyOne t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 21 := by positivity
  have hB : 0 < 1 + 2 * t ^ 20 := by positivity
  have hg : capNormTwentyOne t =
      (1 + 42 * t ^ 20 - 40 * t ^ 21) /
        ((1 + 2 * t ^ 21) * (1 + 2 * t ^ 20)) := by
    unfold capNormTwentyOne
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 8 / 9 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 21) * (1 + 2 * t ^ 20)) -
        (1 + 42 * t ^ 20 - 40 * t ^ 21) =
        (1163 / 250 : ℝ) * (t - 8 / 9) ^ 41 +
        (190732 / 1125 : ℝ) * (t - 8 / 9) ^ 40 +
        (6103424 / 2025 : ℝ) * (t - 8 / 9) ^ 39 +
        (634756096 / 18225 : ℝ) * (t - 8 / 9) ^ 38 +
        (48241463296 / 164025 : ℝ) * (t - 8 / 9) ^ 37 +
        (14279473135616 / 7381125 : ℝ) * (t - 8 / 9) ^ 36 +
        (228471570169856 / 22143375 : ℝ) * (t - 8 / 9) ^ 35 +
        (1827772561358848 / 39858075 : ℝ) * (t - 8 / 9) ^ 34 +
        (62144267086200832 / 358722675 : ℝ) * (t - 8 / 9) ^ 33 +
        (5468695503585673216 / 9685512225 : ℝ) * (t - 8 / 9) ^ 32 +
        (699993024458966171648 / 435848050125 : ℝ) * (t - 8 / 9) ^ 31 +
        (15781660915074873688064 / 3922632451125 : ℝ) * (t - 8 / 9) ^ 30 +
        (63126643660299494752256 / 7060738412025 : ℝ) * (t - 8 / 9) ^ 29 +
        (1126567794553037137117184 / 63546645708225 : ℝ) * (t - 8 / 9) ^ 28 +
        (18025084712848594193874944 / 571919811374025 : ℝ) * (t - 8 / 9) ^ 27 +
        (144200677702788753550999552 / 2859599056870125 : ℝ) * (t - 8 / 9) ^ 26 +
        (1874608810136253796162994176 / 25736391511831125 : ℝ) * (t - 8 / 9) ^ 25 +
        (882168851828825315841409024 / 9265100944259205 : ℝ) * (t - 8 / 9) ^ 24 +
        (28229403258522410106925088768 / 250157725494998535 : ℝ) * (t - 8 / 9) ^ 23 +
        (273379484187795971561800859648 / 2251419529454986815 : ℝ) * (t - 8 / 9) ^ 22 +
        (240573946171024679677725351228761 / 2026277576509488133500 : ℝ) * (t - 8 / 9) ^ 21 +
        (1924591582366958560822361078117137 / 18236498188585393201500 : ℝ) * (t - 8 / 9) ^ 20 +
        (699851531366198054771594745974504 / 8206424184863426940675 : ℝ) * (t - 8 / 9) ^ 19 +
        (925021582015923651565109431223008 / 14771563532754168493215 : ℝ) * (t - 8 / 9) ^ 18 +
        (9250238862604237920985984256700928 / 221573452991312527398225 : ℝ) * (t - 8 / 9) ^ 17 +
        (251609304469114171736710874621901824 / 9970805384609063732920125 : ℝ) * (t - 8 / 9) ^ 16 +
        (1238745424892837298627109424377757696 / 89737248461481573596281125 : ℝ) * (t - 8 / 9) ^ 15 +
        (1982285906568097333773489665662779392 / 290748685015200298451950845 : ℝ) * (t - 8 / 9) ^ 14 +
        (39663856867194683880487814957910458368 / 13083690825684013430337788025 : ℝ) * (t - 8 / 9) ^ 13 +
        (142426717920523497075386320710749126656 / 117753217431156120873040092225 : ℝ) * (t - 8 / 9) ^ 12 +
        (2286505122351466887973468381250685239296 / 5298894784402025439286804150125 : ℝ) * (t - 8 / 9) ^ 11 +
        (1308706922266773979674983278813198155776 / 9538010611923645790716247470225 : ℝ) * (t - 8 / 9) ^ 10 +
        (3331417798137765660511018253744787685376 / 85842095507312812116446227232025 : ℝ) * (t - 8 / 9) ^ 9 +
        (2514306758864127449924932030224134045696 / 257526286521938436349338681696075 : ℝ) * (t - 8 / 9) ^ 8 +
        (5070590768849425101140889955182370095104 / 2317736578697445927144048135264675 : ℝ) * (t - 8 / 9) ^ 7 +
        (9091280950377801581437741102315341873152 / 20859629208277013344296433217382075 : ℝ) * (t - 8 / 9) ^ 6 +
        (213835877850004771508057734911372751273984 / 2816049943117396801480018484346580125 : ℝ) * (t - 8 / 9) ^ 5 +
        (55950013364221356452240275620871119306752 / 5068889897611314242664033271823844225 : ℝ) * (t - 8 / 9) ^ 4 +
        (55379449824054121928786648145882515505152 / 45620009078501828183976299446414598025 : ℝ) * (t - 8 / 9) ^ 3 +
        (33723099792915306040224317798318652522496 / 410580081706516453655786695017731382225 : ℝ) * (t - 8 / 9) ^ 2 +
        (24999503152924122126901922101098117595136 / 18476103676793240414510401275797912200125 : ℝ) * (t - 8 / 9) ^ 1 +
        (303255229084731727981611207737702160307 / 53211178589164532393789955674297987136360 : ℝ) * (t - 8 / 9) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 21) * (1 + 2 * t ^ 20)) -
      (1 + 42 * t ^ 20 - 40 * t ^ 21) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyOnePos : 1 ≤ twentyOnePos := by
  norm_num [twentyOnePos, twentyOneCap, maximumUpperTwentyOne]

lemma complementCap_le_twentyOnePos : 1163 / 1000 ≤ twentyOnePos := by
  norm_num [twentyOnePos, twentyOneCap, maximumUpperTwentyOne]

lemma one_add_negTwentyOne_le_twentyOnePos : 1 + 18 / 125 ≤ twentyOnePos := by
  norm_num [twentyOnePos, twentyOneCap, maximumUpperTwentyOne]

lemma capNormTwentyOne_le_twentyOnePos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyOne t ≤ twentyOnePos := by
  by_cases hsmall : t ≤ 8 / 9
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyOne 0 = 1 := by norm_num [capNormTwentyOne]
      rw [h0]
      exact one_le_twentyOnePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyOne_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (9 / 8 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyOne (1 / t) ≤ fTwentyOne r₀ := hmax hmem
      rw [fTwentyOne_inv_eq_capNormTwentyOne htpos] at hle
      have hup' : fTwentyOne r₀ ≤ twentyOneCap := by simpa [twentyOneCap] using hup
      dsimp [twentyOnePos]
      linarith
  · have hlarge : 8 / 9 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyOne_le_complementCap hlarge).trans complementCap_le_twentyOnePos


lemma power_mean_twentyOne_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 20 + v ^ 20) ^ 21 ≤ 2 * (u ^ 21 + v ^ 21) ^ 20 := by
  have hfactor : 2 * (u ^ 21 + v ^ 21) ^ 20 - (u ^ 20 + v ^ 20) ^ 21 =
      (u - v) ^ 2 * (
        1 * u ^ 418 * v ^ 0 +
        2 * u ^ 417 * v ^ 1 +
        3 * u ^ 416 * v ^ 2 +
        4 * u ^ 415 * v ^ 3 +
        5 * u ^ 414 * v ^ 4 +
        6 * u ^ 413 * v ^ 5 +
        7 * u ^ 412 * v ^ 6 +
        8 * u ^ 411 * v ^ 7 +
        9 * u ^ 410 * v ^ 8 +
        10 * u ^ 409 * v ^ 9 +
        11 * u ^ 408 * v ^ 10 +
        12 * u ^ 407 * v ^ 11 +
        13 * u ^ 406 * v ^ 12 +
        14 * u ^ 405 * v ^ 13 +
        15 * u ^ 404 * v ^ 14 +
        16 * u ^ 403 * v ^ 15 +
        17 * u ^ 402 * v ^ 16 +
        18 * u ^ 401 * v ^ 17 +
        19 * u ^ 400 * v ^ 18 +
        20 * u ^ 399 * v ^ 19 +
        20 * u ^ 397 * v ^ 21 +
        40 * u ^ 396 * v ^ 22 +
        60 * u ^ 395 * v ^ 23 +
        80 * u ^ 394 * v ^ 24 +
        100 * u ^ 393 * v ^ 25 +
        120 * u ^ 392 * v ^ 26 +
        140 * u ^ 391 * v ^ 27 +
        160 * u ^ 390 * v ^ 28 +
        180 * u ^ 389 * v ^ 29 +
        200 * u ^ 388 * v ^ 30 +
        220 * u ^ 387 * v ^ 31 +
        240 * u ^ 386 * v ^ 32 +
        260 * u ^ 385 * v ^ 33 +
        280 * u ^ 384 * v ^ 34 +
        300 * u ^ 383 * v ^ 35 +
        320 * u ^ 382 * v ^ 36 +
        340 * u ^ 381 * v ^ 37 +
        360 * u ^ 380 * v ^ 38 +
        380 * u ^ 379 * v ^ 39 +
        190 * u ^ 378 * v ^ 40 +
        190 * u ^ 376 * v ^ 42 +
        380 * u ^ 375 * v ^ 43 +
        570 * u ^ 374 * v ^ 44 +
        760 * u ^ 373 * v ^ 45 +
        950 * u ^ 372 * v ^ 46 +
        1140 * u ^ 371 * v ^ 47 +
        1330 * u ^ 370 * v ^ 48 +
        1520 * u ^ 369 * v ^ 49 +
        1710 * u ^ 368 * v ^ 50 +
        1900 * u ^ 367 * v ^ 51 +
        2090 * u ^ 366 * v ^ 52 +
        2280 * u ^ 365 * v ^ 53 +
        2470 * u ^ 364 * v ^ 54 +
        2660 * u ^ 363 * v ^ 55 +
        2850 * u ^ 362 * v ^ 56 +
        3040 * u ^ 361 * v ^ 57 +
        3230 * u ^ 360 * v ^ 58 +
        3420 * u ^ 359 * v ^ 59 +
        2280 * u ^ 358 * v ^ 60 +
        1140 * u ^ 357 * v ^ 61 +
        1140 * u ^ 355 * v ^ 63 +
        2280 * u ^ 354 * v ^ 64 +
        3420 * u ^ 353 * v ^ 65 +
        4560 * u ^ 352 * v ^ 66 +
        5700 * u ^ 351 * v ^ 67 +
        6840 * u ^ 350 * v ^ 68 +
        7980 * u ^ 349 * v ^ 69 +
        9120 * u ^ 348 * v ^ 70 +
        10260 * u ^ 347 * v ^ 71 +
        11400 * u ^ 346 * v ^ 72 +
        12540 * u ^ 345 * v ^ 73 +
        13680 * u ^ 344 * v ^ 74 +
        14820 * u ^ 343 * v ^ 75 +
        15960 * u ^ 342 * v ^ 76 +
        17100 * u ^ 341 * v ^ 77 +
        18240 * u ^ 340 * v ^ 78 +
        19380 * u ^ 339 * v ^ 79 +
        14535 * u ^ 338 * v ^ 80 +
        9690 * u ^ 337 * v ^ 81 +
        4845 * u ^ 336 * v ^ 82 +
        4845 * u ^ 334 * v ^ 84 +
        9690 * u ^ 333 * v ^ 85 +
        14535 * u ^ 332 * v ^ 86 +
        19380 * u ^ 331 * v ^ 87 +
        24225 * u ^ 330 * v ^ 88 +
        29070 * u ^ 329 * v ^ 89 +
        33915 * u ^ 328 * v ^ 90 +
        38760 * u ^ 327 * v ^ 91 +
        43605 * u ^ 326 * v ^ 92 +
        48450 * u ^ 325 * v ^ 93 +
        53295 * u ^ 324 * v ^ 94 +
        58140 * u ^ 323 * v ^ 95 +
        62985 * u ^ 322 * v ^ 96 +
        67830 * u ^ 321 * v ^ 97 +
        72675 * u ^ 320 * v ^ 98 +
        77520 * u ^ 319 * v ^ 99 +
        62016 * u ^ 318 * v ^ 100 +
        46512 * u ^ 317 * v ^ 101 +
        31008 * u ^ 316 * v ^ 102 +
        15504 * u ^ 315 * v ^ 103 +
        15504 * u ^ 313 * v ^ 105 +
        31008 * u ^ 312 * v ^ 106 +
        46512 * u ^ 311 * v ^ 107 +
        62016 * u ^ 310 * v ^ 108 +
        77520 * u ^ 309 * v ^ 109 +
        93024 * u ^ 308 * v ^ 110 +
        108528 * u ^ 307 * v ^ 111 +
        124032 * u ^ 306 * v ^ 112 +
        139536 * u ^ 305 * v ^ 113 +
        155040 * u ^ 304 * v ^ 114 +
        170544 * u ^ 303 * v ^ 115 +
        186048 * u ^ 302 * v ^ 116 +
        201552 * u ^ 301 * v ^ 117 +
        217056 * u ^ 300 * v ^ 118 +
        232560 * u ^ 299 * v ^ 119 +
        193800 * u ^ 298 * v ^ 120 +
        155040 * u ^ 297 * v ^ 121 +
        116280 * u ^ 296 * v ^ 122 +
        77520 * u ^ 295 * v ^ 123 +
        38760 * u ^ 294 * v ^ 124 +
        38760 * u ^ 292 * v ^ 126 +
        77520 * u ^ 291 * v ^ 127 +
        116280 * u ^ 290 * v ^ 128 +
        155040 * u ^ 289 * v ^ 129 +
        193800 * u ^ 288 * v ^ 130 +
        232560 * u ^ 287 * v ^ 131 +
        271320 * u ^ 286 * v ^ 132 +
        310080 * u ^ 285 * v ^ 133 +
        348840 * u ^ 284 * v ^ 134 +
        387600 * u ^ 283 * v ^ 135 +
        426360 * u ^ 282 * v ^ 136 +
        465120 * u ^ 281 * v ^ 137 +
        503880 * u ^ 280 * v ^ 138 +
        542640 * u ^ 279 * v ^ 139 +
        465120 * u ^ 278 * v ^ 140 +
        387600 * u ^ 277 * v ^ 141 +
        310080 * u ^ 276 * v ^ 142 +
        232560 * u ^ 275 * v ^ 143 +
        155040 * u ^ 274 * v ^ 144 +
        77520 * u ^ 273 * v ^ 145 +
        77520 * u ^ 271 * v ^ 147 +
        155040 * u ^ 270 * v ^ 148 +
        232560 * u ^ 269 * v ^ 149 +
        310080 * u ^ 268 * v ^ 150 +
        387600 * u ^ 267 * v ^ 151 +
        465120 * u ^ 266 * v ^ 152 +
        542640 * u ^ 265 * v ^ 153 +
        620160 * u ^ 264 * v ^ 154 +
        697680 * u ^ 263 * v ^ 155 +
        775200 * u ^ 262 * v ^ 156 +
        852720 * u ^ 261 * v ^ 157 +
        930240 * u ^ 260 * v ^ 158 +
        1007760 * u ^ 259 * v ^ 159 +
        881790 * u ^ 258 * v ^ 160 +
        755820 * u ^ 257 * v ^ 161 +
        629850 * u ^ 256 * v ^ 162 +
        503880 * u ^ 255 * v ^ 163 +
        377910 * u ^ 254 * v ^ 164 +
        251940 * u ^ 253 * v ^ 165 +
        125970 * u ^ 252 * v ^ 166 +
        125970 * u ^ 250 * v ^ 168 +
        251940 * u ^ 249 * v ^ 169 +
        377910 * u ^ 248 * v ^ 170 +
        503880 * u ^ 247 * v ^ 171 +
        629850 * u ^ 246 * v ^ 172 +
        755820 * u ^ 245 * v ^ 173 +
        881790 * u ^ 244 * v ^ 174 +
        1007760 * u ^ 243 * v ^ 175 +
        1133730 * u ^ 242 * v ^ 176 +
        1259700 * u ^ 241 * v ^ 177 +
        1385670 * u ^ 240 * v ^ 178 +
        1511640 * u ^ 239 * v ^ 179 +
        1343680 * u ^ 238 * v ^ 180 +
        1175720 * u ^ 237 * v ^ 181 +
        1007760 * u ^ 236 * v ^ 182 +
        839800 * u ^ 235 * v ^ 183 +
        671840 * u ^ 234 * v ^ 184 +
        503880 * u ^ 233 * v ^ 185 +
        335920 * u ^ 232 * v ^ 186 +
        167960 * u ^ 231 * v ^ 187 +
        167960 * u ^ 229 * v ^ 189 +
        335920 * u ^ 228 * v ^ 190 +
        503880 * u ^ 227 * v ^ 191 +
        671840 * u ^ 226 * v ^ 192 +
        839800 * u ^ 225 * v ^ 193 +
        1007760 * u ^ 224 * v ^ 194 +
        1175720 * u ^ 223 * v ^ 195 +
        1343680 * u ^ 222 * v ^ 196 +
        1511640 * u ^ 221 * v ^ 197 +
        1679600 * u ^ 220 * v ^ 198 +
        1847560 * u ^ 219 * v ^ 199 +
        1662804 * u ^ 218 * v ^ 200 +
        1478048 * u ^ 217 * v ^ 201 +
        1293292 * u ^ 216 * v ^ 202 +
        1108536 * u ^ 215 * v ^ 203 +
        923780 * u ^ 214 * v ^ 204 +
        739024 * u ^ 213 * v ^ 205 +
        554268 * u ^ 212 * v ^ 206 +
        369512 * u ^ 211 * v ^ 207 +
        184756 * u ^ 210 * v ^ 208 +
        184756 * u ^ 208 * v ^ 210 +
        369512 * u ^ 207 * v ^ 211 +
        554268 * u ^ 206 * v ^ 212 +
        739024 * u ^ 205 * v ^ 213 +
        923780 * u ^ 204 * v ^ 214 +
        1108536 * u ^ 203 * v ^ 215 +
        1293292 * u ^ 202 * v ^ 216 +
        1478048 * u ^ 201 * v ^ 217 +
        1662804 * u ^ 200 * v ^ 218 +
        1847560 * u ^ 199 * v ^ 219 +
        1679600 * u ^ 198 * v ^ 220 +
        1511640 * u ^ 197 * v ^ 221 +
        1343680 * u ^ 196 * v ^ 222 +
        1175720 * u ^ 195 * v ^ 223 +
        1007760 * u ^ 194 * v ^ 224 +
        839800 * u ^ 193 * v ^ 225 +
        671840 * u ^ 192 * v ^ 226 +
        503880 * u ^ 191 * v ^ 227 +
        335920 * u ^ 190 * v ^ 228 +
        167960 * u ^ 189 * v ^ 229 +
        167960 * u ^ 187 * v ^ 231 +
        335920 * u ^ 186 * v ^ 232 +
        503880 * u ^ 185 * v ^ 233 +
        671840 * u ^ 184 * v ^ 234 +
        839800 * u ^ 183 * v ^ 235 +
        1007760 * u ^ 182 * v ^ 236 +
        1175720 * u ^ 181 * v ^ 237 +
        1343680 * u ^ 180 * v ^ 238 +
        1511640 * u ^ 179 * v ^ 239 +
        1385670 * u ^ 178 * v ^ 240 +
        1259700 * u ^ 177 * v ^ 241 +
        1133730 * u ^ 176 * v ^ 242 +
        1007760 * u ^ 175 * v ^ 243 +
        881790 * u ^ 174 * v ^ 244 +
        755820 * u ^ 173 * v ^ 245 +
        629850 * u ^ 172 * v ^ 246 +
        503880 * u ^ 171 * v ^ 247 +
        377910 * u ^ 170 * v ^ 248 +
        251940 * u ^ 169 * v ^ 249 +
        125970 * u ^ 168 * v ^ 250 +
        125970 * u ^ 166 * v ^ 252 +
        251940 * u ^ 165 * v ^ 253 +
        377910 * u ^ 164 * v ^ 254 +
        503880 * u ^ 163 * v ^ 255 +
        629850 * u ^ 162 * v ^ 256 +
        755820 * u ^ 161 * v ^ 257 +
        881790 * u ^ 160 * v ^ 258 +
        1007760 * u ^ 159 * v ^ 259 +
        930240 * u ^ 158 * v ^ 260 +
        852720 * u ^ 157 * v ^ 261 +
        775200 * u ^ 156 * v ^ 262 +
        697680 * u ^ 155 * v ^ 263 +
        620160 * u ^ 154 * v ^ 264 +
        542640 * u ^ 153 * v ^ 265 +
        465120 * u ^ 152 * v ^ 266 +
        387600 * u ^ 151 * v ^ 267 +
        310080 * u ^ 150 * v ^ 268 +
        232560 * u ^ 149 * v ^ 269 +
        155040 * u ^ 148 * v ^ 270 +
        77520 * u ^ 147 * v ^ 271 +
        77520 * u ^ 145 * v ^ 273 +
        155040 * u ^ 144 * v ^ 274 +
        232560 * u ^ 143 * v ^ 275 +
        310080 * u ^ 142 * v ^ 276 +
        387600 * u ^ 141 * v ^ 277 +
        465120 * u ^ 140 * v ^ 278 +
        542640 * u ^ 139 * v ^ 279 +
        503880 * u ^ 138 * v ^ 280 +
        465120 * u ^ 137 * v ^ 281 +
        426360 * u ^ 136 * v ^ 282 +
        387600 * u ^ 135 * v ^ 283 +
        348840 * u ^ 134 * v ^ 284 +
        310080 * u ^ 133 * v ^ 285 +
        271320 * u ^ 132 * v ^ 286 +
        232560 * u ^ 131 * v ^ 287 +
        193800 * u ^ 130 * v ^ 288 +
        155040 * u ^ 129 * v ^ 289 +
        116280 * u ^ 128 * v ^ 290 +
        77520 * u ^ 127 * v ^ 291 +
        38760 * u ^ 126 * v ^ 292 +
        38760 * u ^ 124 * v ^ 294 +
        77520 * u ^ 123 * v ^ 295 +
        116280 * u ^ 122 * v ^ 296 +
        155040 * u ^ 121 * v ^ 297 +
        193800 * u ^ 120 * v ^ 298 +
        232560 * u ^ 119 * v ^ 299 +
        217056 * u ^ 118 * v ^ 300 +
        201552 * u ^ 117 * v ^ 301 +
        186048 * u ^ 116 * v ^ 302 +
        170544 * u ^ 115 * v ^ 303 +
        155040 * u ^ 114 * v ^ 304 +
        139536 * u ^ 113 * v ^ 305 +
        124032 * u ^ 112 * v ^ 306 +
        108528 * u ^ 111 * v ^ 307 +
        93024 * u ^ 110 * v ^ 308 +
        77520 * u ^ 109 * v ^ 309 +
        62016 * u ^ 108 * v ^ 310 +
        46512 * u ^ 107 * v ^ 311 +
        31008 * u ^ 106 * v ^ 312 +
        15504 * u ^ 105 * v ^ 313 +
        15504 * u ^ 103 * v ^ 315 +
        31008 * u ^ 102 * v ^ 316 +
        46512 * u ^ 101 * v ^ 317 +
        62016 * u ^ 100 * v ^ 318 +
        77520 * u ^ 99 * v ^ 319 +
        72675 * u ^ 98 * v ^ 320 +
        67830 * u ^ 97 * v ^ 321 +
        62985 * u ^ 96 * v ^ 322 +
        58140 * u ^ 95 * v ^ 323 +
        53295 * u ^ 94 * v ^ 324 +
        48450 * u ^ 93 * v ^ 325 +
        43605 * u ^ 92 * v ^ 326 +
        38760 * u ^ 91 * v ^ 327 +
        33915 * u ^ 90 * v ^ 328 +
        29070 * u ^ 89 * v ^ 329 +
        24225 * u ^ 88 * v ^ 330 +
        19380 * u ^ 87 * v ^ 331 +
        14535 * u ^ 86 * v ^ 332 +
        9690 * u ^ 85 * v ^ 333 +
        4845 * u ^ 84 * v ^ 334 +
        4845 * u ^ 82 * v ^ 336 +
        9690 * u ^ 81 * v ^ 337 +
        14535 * u ^ 80 * v ^ 338 +
        19380 * u ^ 79 * v ^ 339 +
        18240 * u ^ 78 * v ^ 340 +
        17100 * u ^ 77 * v ^ 341 +
        15960 * u ^ 76 * v ^ 342 +
        14820 * u ^ 75 * v ^ 343 +
        13680 * u ^ 74 * v ^ 344 +
        12540 * u ^ 73 * v ^ 345 +
        11400 * u ^ 72 * v ^ 346 +
        10260 * u ^ 71 * v ^ 347 +
        9120 * u ^ 70 * v ^ 348 +
        7980 * u ^ 69 * v ^ 349 +
        6840 * u ^ 68 * v ^ 350 +
        5700 * u ^ 67 * v ^ 351 +
        4560 * u ^ 66 * v ^ 352 +
        3420 * u ^ 65 * v ^ 353 +
        2280 * u ^ 64 * v ^ 354 +
        1140 * u ^ 63 * v ^ 355 +
        1140 * u ^ 61 * v ^ 357 +
        2280 * u ^ 60 * v ^ 358 +
        3420 * u ^ 59 * v ^ 359 +
        3230 * u ^ 58 * v ^ 360 +
        3040 * u ^ 57 * v ^ 361 +
        2850 * u ^ 56 * v ^ 362 +
        2660 * u ^ 55 * v ^ 363 +
        2470 * u ^ 54 * v ^ 364 +
        2280 * u ^ 53 * v ^ 365 +
        2090 * u ^ 52 * v ^ 366 +
        1900 * u ^ 51 * v ^ 367 +
        1710 * u ^ 50 * v ^ 368 +
        1520 * u ^ 49 * v ^ 369 +
        1330 * u ^ 48 * v ^ 370 +
        1140 * u ^ 47 * v ^ 371 +
        950 * u ^ 46 * v ^ 372 +
        760 * u ^ 45 * v ^ 373 +
        570 * u ^ 44 * v ^ 374 +
        380 * u ^ 43 * v ^ 375 +
        190 * u ^ 42 * v ^ 376 +
        190 * u ^ 40 * v ^ 378 +
        380 * u ^ 39 * v ^ 379 +
        360 * u ^ 38 * v ^ 380 +
        340 * u ^ 37 * v ^ 381 +
        320 * u ^ 36 * v ^ 382 +
        300 * u ^ 35 * v ^ 383 +
        280 * u ^ 34 * v ^ 384 +
        260 * u ^ 33 * v ^ 385 +
        240 * u ^ 32 * v ^ 386 +
        220 * u ^ 31 * v ^ 387 +
        200 * u ^ 30 * v ^ 388 +
        180 * u ^ 29 * v ^ 389 +
        160 * u ^ 28 * v ^ 390 +
        140 * u ^ 27 * v ^ 391 +
        120 * u ^ 26 * v ^ 392 +
        100 * u ^ 25 * v ^ 393 +
        80 * u ^ 24 * v ^ 394 +
        60 * u ^ 23 * v ^ 395 +
        40 * u ^ 22 * v ^ 396 +
        20 * u ^ 21 * v ^ 397 +
        20 * u ^ 19 * v ^ 399 +
        19 * u ^ 18 * v ^ 400 +
        18 * u ^ 17 * v ^ 401 +
        17 * u ^ 16 * v ^ 402 +
        16 * u ^ 15 * v ^ 403 +
        15 * u ^ 14 * v ^ 404 +
        14 * u ^ 13 * v ^ 405 +
        13 * u ^ 12 * v ^ 406 +
        12 * u ^ 11 * v ^ 407 +
        11 * u ^ 10 * v ^ 408 +
        10 * u ^ 9 * v ^ 409 +
        9 * u ^ 8 * v ^ 410 +
        8 * u ^ 7 * v ^ 411 +
        7 * u ^ 6 * v ^ 412 +
        6 * u ^ 5 * v ^ 413 +
        5 * u ^ 4 * v ^ 414 +
        4 * u ^ 3 * v ^ 415 +
        3 * u ^ 2 * v ^ 416 +
        2 * u ^ 1 * v ^ 417 +
        1 * u ^ 0 * v ^ 418) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 21 + v ^ 21) ^ 20 -
      (u ^ 20 + v ^ 20) ^ 21 := by
    rw [hfactor]
    positivity
  linarith


variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyOne_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 21 q a =
      21 / (∑ b ∈ t, (q a / q b) ^ 21) -
        20 / (∑ b ∈ t, (q a / q b) ^ 20) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-20 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-21 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 20 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 21 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-20 : ℝ) = ((q b) ^ 20)⁻¹ := by
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-21 : ℝ) = ((q b) ^ 21)⁻¹ := by
    rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 20) =
      q a ^ 20 * ∑ b ∈ t, q b ^ (-20 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 20) = ∑ b ∈ t, q a ^ 20 * ((q b) ^ 20)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 20 * ∑ b ∈ t, ((q b) ^ 20)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 20 * ∑ b ∈ t, q b ^ (-20 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 21) =
      q a ^ 21 * ∑ b ∈ t, q b ^ (-21 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 21) = ∑ b ∈ t, q a ^ 21 * ((q b) ^ 21)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 21 * ∑ b ∈ t, ((q b) ^ 21)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 21 * ∑ b ∈ t, q b ^ (-21 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-one coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyOne_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 21 q a =
      21 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21) -
        20 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 20) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 20) =
          (q a / q a) ^ 20 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 20) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 21) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 21) =
          (q a / q a) ^ 21 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 21) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyOne_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-one coefficient on at most three actions is at most
`twentyOnePos`. -/
lemma menuCoeff_twentyOne_le_twentyOnePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 21 q a ≤ twentyOnePos := by
  classical
  rw [menuCoeff_twentyOne_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyOne] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 20) (c := twentyOnePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyOne_two hu hv)
      (fun u hu => by simpa [capNormTwentyOne] using capNormTwentyOne_le_twentyOnePos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_twenty_div_sum_neg_twentyOne {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-20 : ℝ)) / (∑ a ∈ t, q a ^ (-21 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-21 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-21 : ℝ) ≤ q a ^ (-20 : ℝ) := by
    intro a ha
    rw [show (-20 : ℝ) = 1 + (-21) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyOne_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 21 q a =
      (q a ^ (-21 : ℝ) / (∑ b ∈ t, q b ^ (-21 : ℝ))) *
        (21 - 20 * q a / ((∑ b ∈ t, q b ^ (-20 : ℝ)) /
          (∑ b ∈ t, q b ^ (-21 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-20 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-21 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-20 : ℝ) = q a * q a ^ (-21 : ℝ) := by
    rw [show (-20 : ℝ) = 1 + (-21) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 441/400`. -/
lemma rpow_neg_twentyOne_mul_le {x : ℝ} (hx : 21 / 20 ≤ x) :
    x ^ (-21 : ℝ) * (20 * x - 21) ≤ (20 / 21) ^ 41 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-21 : ℝ) = (x ^ (21 : ℕ))⁻¹ := by
    rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (21 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (20 / 21 : ℝ) ^ 41 * x ^ 21 - (20 * x - 21) =
      ((400 * x - 441) ^ 2 * (
        (1374389534720000000000000000000000000000000000000 : ℝ) * x ^ 19 +
        (3030528924057600000000000000000000000000000000000 : ℝ) * x ^ 18 +
        (5011737208160256000000000000000000000000000000000 : ℝ) * x ^ 17 +
        (7367253695995576320000000000000000000000000000000 : ℝ) * x ^ 16 +
        (10152996499793903616000000000000000000000000000000 : ℝ) * x ^ 15 +
        (13432414369227334483968000000000000000000000000000 : ℝ) * x ^ 14 +
        (17277442982418658980003840000000000000000000000000 : ℝ) * x ^ 13 +
        (21769578157847510314804838400000000000000000000000 : ℝ) * x ^ 12 +
        (27001079908905240137331376128000000000000000000000 : ℝ) * x ^ 11 +
        (33076322888408919168230935756800000000000000000000 : ℝ) * x ^ 10 +
        (40113310582917916721272067339059200000000000000000 : ℝ) * x ^ 9 +
        (48245372637454912565675404626886656000000000000000 : ℝ) * x ^ 8 +
        (57623066943860211195628561401237749760000000000000 : ℝ) * x ^ 7 +
        (68416310636806335369578988094469589811200000000000 : ℝ) * x ^ 6 +
        (80816766939727483655315179686592202964480000000000 : ℝ) * x ^ 5 +
        (95040517921119520778650651311432430686228480000000 : ℝ) * x ^ 4 +
        (111331056696036413637116239512782645758539830400000 : ℝ) * x ^ 3 +
        (129962636478402507566386574890068917945777819664000 : ℝ) * x ^ 2 +
        (151244018201740918180382376528317703259398937633980 : ℝ) * x ^ 1 +
        (175522663228862486625127968549968702993144556569961 : ℝ) * x ^ 0) /
        1625515384162495488635310116741260158419511738394408821) := by
    ring_nf
  have hnonneg : 0 ≤ (20 / 21 : ℝ) ^ 41 * x ^ 21 - (20 * x - 21) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyOne_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 21 q a ≤ (20 / 21) ^ 41 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-20 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-21 : ℝ)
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
    exact min_le_sum_neg_twenty_div_sum_neg_twentyOne ht hq hmin
  have hZ₁₁min : q a₀ ^ (-21 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 21 q a =
      (q a ^ (-21 : ℝ) / Z₁₁) * (21 - 20 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyOne_eq_ratio ht hq ha
  have hM : 0 ≤ (20 / 21 : ℝ) ^ 41 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 21 q a
  · linarith
  have hcneg : menuCoeff t 21 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-21 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 21 - 20 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-21 : ℝ) / Z₁₁) * (21 - 20 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (21 : ℝ) / 20 < q a / μ := by
    have h1 : 21 < (20 * q a) / μ := by linarith [hbracket]
    have h2 : 21 * μ < 20 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 21 / 20 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-21 : ℝ) = q a₀ ^ (-21 : ℝ) * x ^ (-21 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-21 : ℝ) / Z₁₁ ≤ x ^ (-21 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-21 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 20 * q a / q a₀ - 21 = 20 * x - 21 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-21 : ℝ) / Z₁₁) * (21 - 20 * q a / μ)) =
        (q a ^ (-21 : ℝ) / Z₁₁) * (20 * q a / μ - 21) := by ring
    _ ≤ (q a ^ (-21 : ℝ) / Z₁₁) * (20 * q a / q a₀ - 21) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 20 * q a / μ = 20 * (q a / μ) := by ring
      have h2q0 : 20 * q a / q a₀ = 20 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-21 : ℝ) / Z₁₁) * (20 * x - 21) := by rw [hfactor]
    _ ≤ x ^ (-21 : ℝ) * (20 * x - 21) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (20 / 21) ^ 41 := rpow_neg_twentyOne_mul_le hx

lemma neg_twentyOne_constant_le_18_125 : (20 / 21 : ℝ) ^ 41 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyOne_le_twentyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 21 q a|) ≤ twentyOneCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyOnePos - 1 = twentyOneCap := by
    dsimp [twentyOnePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 21 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyOnePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyOne_le_twentyOnePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyOne_le ht hq ha₀ hmin ha).trans
      neg_twentyOne_constant_le_18_125)
    one_le_twentyOnePos one_add_negTwentyOne_le_twentyOnePos

lemma menuMeanBound_fin_three_twentyOne_twentyOneCap :
    MenuMeanBound (Fin 3) 3 21 twentyOneCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyOne_le_twentyOneCap ht hcard hq

lemma universalMenuBound_three_twentyOne_twentyOneCap :
    UniversalMenuBound 3 21 twentyOneCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyOne_le_twentyOneCap ht hcard hq

lemma sharpMenuConstant_three_twentyOne_le_twentyOneCap :
    sharpMenuConstant 3 21 ≤ twentyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyOne_twentyOneCap

noncomputable def twentyOneRationalWitnessValue : ℝ := fTwentyOne maximizerUpperTwentyOne

lemma sum_abs_menuCoeff_twentyOne_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 21
      (witnessQ maximizerUpperTwentyOne) a|) = twentyOneRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyOne_twoLevel_of_nine_eighths_le
    (by norm_num [maximizerUpperTwentyOne] : 9 / 8 ≤ maximizerUpperTwentyOne)]
  rfl

lemma twentyOneRationalWitnessValue_le_sharpMenuConstant :
    twentyOneRationalWitnessValue ≤ sharpMenuConstant 3 21 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 21) (c := twentyOneRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyOne)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyOne]) i)
    sum_abs_menuCoeff_twentyOne_twoLevel_maximizerUpper

lemma twentyOneWitnessValue_le_twentyOneRationalWitnessValue :
    twentyOneWitnessValue ≤ twentyOneRationalWitnessValue := by
  norm_num [twentyOneWitnessValue, maximumLowerTwentyOne, twentyOneRationalWitnessValue,
    fTwentyOne, fTwentyOneNum, fTwentyOneDen, maximizerUpperTwentyOne]

lemma twentyOneWitnessValue_le_sharpMenuConstant :
    twentyOneWitnessValue ≤ sharpMenuConstant 3 21 :=
  twentyOneWitnessValue_le_twentyOneRationalWitnessValue.trans
    twentyOneRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyOne_bracket_twentyOneCap :
    twentyOneWitnessValue ≤ sharpMenuConstant 3 21 ∧
      sharpMenuConstant 3 21 ≤ twentyOneCap :=
  ⟨twentyOneWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyOne_le_twentyOneCap⟩

lemma twentyOneCap_bracket_width :
    twentyOneCap - twentyOneWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyOneCap, twentyOneWitnessValue, maximumUpperTwentyOne, maximumLowerTwentyOne]

lemma twentyOneCap_eq_explicit : twentyOneCap = 1327128482701167 / 1000000000000000 := by
  rfl

lemma twentyOnePos_eq_explicit : twentyOnePos = 2327128482701167 / 2000000000000000 := by
  norm_num [twentyOnePos, twentyOneCap, maximumUpperTwentyOne]

lemma twentyOneCap_lt_four_thirds : twentyOneCap < 4 / 3 := by
  norm_num [twentyOneCap, maximumUpperTwentyOne]

lemma sharpMenuConstant_three_twentyOne_lt_four_thirds :
    sharpMenuConstant 3 21 < 4 / 3 :=
  sharpMenuConstant_three_twentyOne_le_twentyOneCap.trans_lt twentyOneCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyOne_explicit :
    MenuMeanBound (Fin 3) 3 21 (1327128482701167 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyOne_le_twentyOneCap (A := Fin 3) ht hcard hq
  norm_num [twentyOneCap, maximumUpperTwentyOne] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyOne_bracket_explicit :
    (1327128482701166 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 21 ∧
      sharpMenuConstant 3 21 ≤ 1327128482701167 / 1000000000000000 := by
  simpa only [twentyOneWitnessValue, twentyOneCap, maximumLowerTwentyOne, maximumUpperTwentyOne] using
    sharpMenuConstant_three_twentyOne_bracket_twentyOneCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyOneTight

import Trial.Rules.RoughCapThreeTwentyTwo
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-three: exact two-level scalar classification

The exponent-twenty-three maximizer lies in `[9/8, 3/2)`, so the classified domain is
`[9/8, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyThreeNum (r : ℝ) : ℝ :=
  r ^ 45 + 90 * r ^ 23 - 90 * r ^ 22 - 4

noncomputable def fTwentyThreeDen (r : ℝ) : ℝ := (r ^ 23 + 2) * (r ^ 22 + 2)

noncomputable def fTwentyThree (r : ℝ) : ℝ := fTwentyThreeNum r / fTwentyThreeDen r

noncomputable def critTwentyThree (r : ℝ) : ℝ :=
  484 * r ^ 46 - 529 * r ^ 45 - 180 * r ^ 23 - 2116 * r + 1936

noncomputable def critTwentyThreeDeriv (r : ℝ) : ℝ :=
  22264 * r ^ 45 - 23805 * r ^ 44 - 4140 * r ^ 22 - 2116

noncomputable def capNormTwentyThree (t : ℝ) : ℝ :=
  23 / (1 + 2 * t ^ 23) - 22 / (1 + 2 * t ^ 22)

lemma menuCoeff_twentyThree_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 23 (witnessQ r) a =
      if a = 0 then
        r ^ 22 * (r ^ 23 + 46 * r - 44) / ((r ^ 23 + 2) * (r ^ 22 + 2))
      else
        (-22 * r ^ 23 + 23 * r ^ 22 + 2) / ((r ^ 23 + 2) * (r ^ 22 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyThreeDeriv_pos_of_nine_eighths_le {r : ℝ} (hr : 9 / 8 ≤ r) :
    0 < critTwentyThreeDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 22 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 22).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 22)
  have hlin : (2484 / 2 : ℝ) ≤ 22264 * r - 23805 := by linarith
  have h38 : (8 : ℝ) * r ^ 22 ≤ r ^ 44 := by
    calc
      (8 : ℝ) * r ^ 22 ≤ r ^ 22 * r ^ 22 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 22)
      _ = r ^ 44 := by ring
  have hmul : (2484 / 2 : ℝ) * (8 * r ^ 22) ≤
      (22264 * r - 23805) * r ^ 44 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 22)
    · linarith
  have hid : (22264 * r - 23805) * r ^ 44 =
      22264 * r ^ 45 - 23805 * r ^ 44 := by ring
  unfold critTwentyThreeDeriv
  rw [← hid]
  linarith



lemma twentyThree_negative_numerator_neg {r : ℝ} (hr : 9 / 8 ≤ r) :
    -22 * r ^ 23 + 23 * r ^ 22 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 22 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 22).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 22)
  have hlin : (5 / 4 : ℝ) ≤ 22 * r - 23 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 22 * (22 * r - 23) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -22 * r ^ 23 + 23 * r ^ 22 + 2 =
      2 - r ^ 22 * (22 * r - 23) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyThreeDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyThreeDen r := by
  unfold fTwentyThreeDen
  positivity

lemma fTwentyThree_inv_eq_capNormTwentyThree {t : ℝ} (ht : 0 < t) :
    fTwentyThree (1 / t) = 2 * capNormTwentyThree t - 1 := by
  unfold fTwentyThree fTwentyThreeNum fTwentyThreeDen capNormTwentyThree
  field_simp [ht.ne']
  ring

/-- On `r ≥ 9/8`, the exponent-twenty-three absolute coefficient sum is `fTwentyThree`. -/
lemma sum_abs_menuCoeff_twentyThree_twoLevel_of_nine_eighths_le {r : ℝ}
    (hr : 9 / 8 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 23
      (witnessQ r) a|) = fTwentyThree r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 23 + 2) * (r ^ 22 + 2) := by positivity
  have hc0num : 0 < r ^ 22 * (r ^ 23 + 46 * r - 44) := by
    apply mul_pos (pow_pos hrpos 22)
    nlinarith [pow_pos hrpos 23]
  have hc0 : 0 < r ^ 22 * (r ^ 23 + 46 * r - 44) /
      ((r ^ 23 + 2) * (r ^ 22 + 2)) := div_pos hc0num hD
  have hcrnum : -22 * r ^ 23 + 23 * r ^ 22 + 2 < 0 :=
    twentyThree_negative_numerator_neg hr
  have hcr : (-(22 * r ^ 23) + 23 * r ^ 22 + 2) /
      ((r ^ 23 + 2) * (r ^ 22 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyThree_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyThree fTwentyThreeNum fTwentyThreeDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyThreeNum (r : ℝ) :
    HasDerivAt fTwentyThreeNum (45 * r ^ 44 + 2070 * r ^ 22 - 1980 * r ^ 21) r := by
  unfold fTwentyThreeNum
  convert (((hasDerivAt_pow 45 r).add ((hasDerivAt_pow 23 r).const_mul (90 : ℝ))).sub
    ((hasDerivAt_pow 22 r).const_mul (90 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyThree {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyThree
      (-4 * r ^ 21 * critTwentyThree r / ((r ^ 23 + 2) ^ 2 * (r ^ 22 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyThreeNum (45 * r ^ 44 + 2070 * r ^ 22 - 1980 * r ^ 21) r :=
    hasDerivAt_fTwentyThreeNum r
  have hD : HasDerivAt fTwentyThreeDen
      ((23 * r ^ 22) * (r ^ 22 + 2) + (r ^ 23 + 2) * (22 * r ^ 21)) r := by
    unfold fTwentyThreeDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 23 + 2) (23 * r ^ 22) r := by
      simpa using (hasDerivAt_pow 23 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 22 + 2) (22 * r ^ 21) r := by
      simpa using (hasDerivAt_pow 22 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyThreeDen r ≠ 0 := (fTwentyThreeDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyThree
  refine h.congr_deriv ?_
  unfold critTwentyThree fTwentyThreeNum fTwentyThreeDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyThree (r : ℝ) :
    HasDerivAt critTwentyThree (critTwentyThreeDeriv r) r := by
  unfold critTwentyThree critTwentyThreeDeriv
  convert (((((hasDerivAt_pow 46 r).const_mul (484 : ℝ)).sub
    ((hasDerivAt_pow 45 r).const_mul (529 : ℝ))).sub
    ((hasDerivAt_pow 23 r).const_mul (180 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (2116 : ℝ))) |>.add_const 1936 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyThree : StrictMonoOn critTwentyThree (Set.Ici (9 / 8 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (9 / 8 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyThree r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyThree r).hasDerivWithinAt
  · intro r hr
    have hr' : 9 / 8 ≤ r := interior_subset hr
    exact critTwentyThreeDeriv_pos_of_nine_eighths_le hr'


noncomputable def maximizerLowerTwentyThree : ℝ := 1125248865996579748 / 1000000000000000000
noncomputable def maximizerUpperTwentyThree : ℝ := 1125248865996579749 / 1000000000000000000

lemma maximizerTwentyThree_interval_width :
    maximizerUpperTwentyThree - maximizerLowerTwentyThree = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyThree, maximizerLowerTwentyThree]

lemma critTwentyThree_lower_neg : critTwentyThree maximizerLowerTwentyThree < 0 := by
  norm_num [critTwentyThree, maximizerLowerTwentyThree]

lemma critTwentyThree_upper_pos : 0 < critTwentyThree maximizerUpperTwentyThree := by
  norm_num [critTwentyThree, maximizerUpperTwentyThree]

lemma exists_critTwentyThree_root :
    ∃ r ∈ Ioo maximizerLowerTwentyThree maximizerUpperTwentyThree, critTwentyThree r = 0 := by
  have hcont : ContinuousOn critTwentyThree
      (Icc maximizerLowerTwentyThree maximizerUpperTwentyThree) := by
    unfold critTwentyThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyThree maximizerLowerTwentyThree)
      (critTwentyThree maximizerUpperTwentyThree) := by
    constructor
    · exact critTwentyThree_lower_neg.le
    · exact critTwentyThree_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyThree, maximizerUpperTwentyThree] :
      maximizerLowerTwentyThree ≤ maximizerUpperTwentyThree) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyThree := by
    intro h
    subst r
    exact (ne_of_lt critTwentyThree_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyThree := by
    intro h
    subst r
    exact (ne_of_gt critTwentyThree_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyThree_neg_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyThree r₀ = 0) : critTwentyThree r < 0 := by
  have hlt := strictMonoOn_critTwentyThree hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyThree_pos_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyThree r₀ = 0) : 0 < critTwentyThree r := by
  have hlt := strictMonoOn_critTwentyThree hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyThree_Ici : ContinuousOn fTwentyThree (Set.Ici (9 / 8 : ℝ)) := by
  intro r hr
  change 9 / 8 ≤ r at hr
  exact (hasDerivAt_fTwentyThree (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyThree_pos_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyThree r₀ = 0) : 0 < deriv fTwentyThree r := by
  rw [(hasDerivAt_fTwentyThree (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 21 * critTwentyThree r := by
    have hpos : 0 < (4 * r ^ 21) * (-critTwentyThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyThree_neg_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyThree r₀ = 0) : deriv fTwentyThree r < 0 := by
  rw [(hasDerivAt_fTwentyThree (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 21 * critTwentyThree r < 0 := by
    have hpos : 0 < (4 * r ^ 21) * critTwentyThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyThree maximizerUpperTwentyThree,
      critTwentyThree r₀ = 0 ∧
      IsMaxOn fTwentyThree (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyThree r < fTwentyThree r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyThree_root
  have hr₀2 : 9 / 8 ≤ r₀ := by
    have hlow : 9 / 8 ≤ maximizerLowerTwentyThree := by
      norm_num [maximizerLowerTwentyThree]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyThree (Icc (9 / 8 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (9 / 8 : ℝ) r₀)
    · exact continuousOn_fTwentyThree_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyThree_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyThree (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyThree_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 9 / 8 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyThree_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentyThreeNum (r : ℝ) : ℝ :=
  45 * r ^ 23 + 2070 * r - 1980

noncomputable def criticalValueTwentyThreeDen (r : ℝ) : ℝ :=
  45 * r ^ 23 + 46 * r + 44

noncomputable def criticalValueTwentyThree (r : ℝ) : ℝ :=
  criticalValueTwentyThreeNum r / criticalValueTwentyThreeDen r

lemma criticalValueTwentyThreeDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyThreeDen r := by
  unfold criticalValueTwentyThreeDen
  positivity

lemma fTwentyThree_eq_criticalValueTwentyThree_of_critTwentyThree_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyThree r = 0) : fTwentyThree r = criticalValueTwentyThree r := by
  have hD : 0 < fTwentyThreeDen r := fTwentyThreeDen_pos hr
  have hB : 0 < criticalValueTwentyThreeDen r := criticalValueTwentyThreeDen_pos hr.le
  change fTwentyThreeNum r / fTwentyThreeDen r = criticalValueTwentyThreeNum r / criticalValueTwentyThreeDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyThreeNum r * criticalValueTwentyThreeDen r -
      criticalValueTwentyThreeNum r * fTwentyThreeDen r = 4 * critTwentyThree r := by
    unfold fTwentyThreeNum fTwentyThreeDen criticalValueTwentyThreeNum criticalValueTwentyThreeDen critTwentyThree
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyThreeNum (r : ℝ) :
    HasDerivAt criticalValueTwentyThreeNum (1035 * r ^ 22 + 2070) r := by
  unfold criticalValueTwentyThreeNum
  convert (((hasDerivAt_pow 23 r).const_mul (45 : ℝ)).add
    ((hasDerivAt_id r).const_mul (2070 : ℝ))) |>.sub_const 1980 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyThreeDen (r : ℝ) :
    HasDerivAt criticalValueTwentyThreeDen (1035 * r ^ 22 + 46) r := by
  unfold criticalValueTwentyThreeDen
  convert (((hasDerivAt_pow 23 r).const_mul (45 : ℝ)).add
    ((hasDerivAt_id r).const_mul (46 : ℝ))) |>.add_const 44 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyThree {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyThree
      (91080 * (-22 * r ^ 23 + 23 * r ^ 22 + 2) / (criticalValueTwentyThreeDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyThreeNum (1035 * r ^ 22 + 2070) r :=
    hasDerivAt_criticalValueTwentyThreeNum r
  have hD : HasDerivAt criticalValueTwentyThreeDen (1035 * r ^ 22 + 46) r :=
    hasDerivAt_criticalValueTwentyThreeDen r
  have hne : criticalValueTwentyThreeDen r ≠ 0 := (criticalValueTwentyThreeDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyThree
  refine h.congr_deriv ?_
  have hB : 0 < 45 * r ^ 23 + 46 * r + 44 := by positivity
  unfold criticalValueTwentyThreeNum criticalValueTwentyThreeDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyThree :
    StrictAntiOn criticalValueTwentyThree (Set.Ici (9 / 8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (9 / 8 : ℝ))
  · intro r hr
    change 9 / 8 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyThree (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 9 / 8 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyThree hr0).deriv]
    have hnum : 91080 * (-22 * r ^ 23 + 23 * r ^ 22 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyThree_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyThreeDen_pos hr0))


noncomputable def maximumLowerTwentyThree : ℝ := 1327162542907730 / 1000000000000000
noncomputable def maximumUpperTwentyThree : ℝ := 1327162542907731 / 1000000000000000
noncomputable def twentyThreeWitnessValue : ℝ := maximumLowerTwentyThree
noncomputable def twentyThreeCap : ℝ := maximumUpperTwentyThree
noncomputable def twentyThreePos : ℝ := (twentyThreeCap + 1) / 2

lemma maximumLowerTwentyThree_le_criticalValueTwentyThree_upper :
    maximumLowerTwentyThree ≤ criticalValueTwentyThree maximizerUpperTwentyThree := by
  norm_num [maximumLowerTwentyThree, criticalValueTwentyThree, criticalValueTwentyThreeNum,
    criticalValueTwentyThreeDen, maximizerUpperTwentyThree]

lemma criticalValueTwentyThree_lower_le_maximumUpperTwentyThree :
    criticalValueTwentyThree maximizerLowerTwentyThree ≤ maximumUpperTwentyThree := by
  norm_num [maximumUpperTwentyThree, criticalValueTwentyThree, criticalValueTwentyThreeNum,
    criticalValueTwentyThreeDen, maximizerLowerTwentyThree]

lemma fTwentyThree_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyThree maximizerUpperTwentyThree)
    (hroot : critTwentyThree r₀ = 0) :
    maximumLowerTwentyThree ≤ fTwentyThree r₀ ∧ fTwentyThree r₀ ≤ maximumUpperTwentyThree := by
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyThree := by
    norm_num [maximizerLowerTwentyThree]
  have hUdom : 9 / 8 ≤ maximizerUpperTwentyThree := by
    norm_num [maximizerUpperTwentyThree]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyThree_eq_criticalValueTwentyThree_of_critTwentyThree_eq_zero hrpos hroot
  have hlower : criticalValueTwentyThree maximizerUpperTwentyThree ≤ fTwentyThree r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyThree hrdom hUdom hr₀.2).le
  have hupper : fTwentyThree r₀ ≤ criticalValueTwentyThree maximizerLowerTwentyThree := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyThree hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyThree_le_criticalValueTwentyThree_upper.trans hlower,
    hupper.trans criticalValueTwentyThree_lower_le_maximumUpperTwentyThree⟩

theorem exists_twoLevelTwentyThree_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyThree maximizerUpperTwentyThree,
      critTwentyThree r₀ = 0 ∧
      IsMaxOn fTwentyThree (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyThree r < fTwentyThree r₀) ∧
      maximumLowerTwentyThree ≤ fTwentyThree r₀ ∧ fTwentyThree r₀ ≤ maximumUpperTwentyThree := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyThree_unique_maximizer
  have hbounds := fTwentyThree_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyThree_value_width :
    maximumUpperTwentyThree - maximumLowerTwentyThree = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyThree, maximumLowerTwentyThree]

lemma fTwentyThree_le_sharpMenuConstant {r : ℝ} (hr : 9 / 8 ≤ r) :
    fTwentyThree r ≤ sharpMenuConstant 3 23 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 23) (c := fTwentyThree r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyThree_twoLevel_of_nine_eighths_le hr)

lemma maximumLowerTwentyThree_le_sharpMenuConstant :
    maximumLowerTwentyThree ≤ sharpMenuConstant 3 23 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyThree_root
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyThree := by
    norm_num [maximizerLowerTwentyThree]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyThree_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyThree_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58179/50000`. Every coefficient after shifting by `8/9` is nonnegative. -/
lemma capNormTwentyThree_le_complementCap {t : ℝ} (ht : 8 / 9 ≤ t) :
    capNormTwentyThree t ≤ 58179 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 23 := by positivity
  have hB : 0 < 1 + 2 * t ^ 22 := by positivity
  have hg : capNormTwentyThree t =
      (1 + 46 * t ^ 22 - 44 * t ^ 23) /
        ((1 + 2 * t ^ 23) * (1 + 2 * t ^ 22)) := by
    unfold capNormTwentyThree
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 8 / 9 := by linarith
  have hcert : (58179 / 50000 : ℝ) *
        ((1 + 2 * t ^ 23) * (1 + 2 * t ^ 22)) -
        (1 + 46 * t ^ 22 - 44 * t ^ 23) =
        (58179/12500 : ℝ) * (t - 8 / 9) ^ 45 +
        (116358/625 : ℝ) * (t - 8 / 9) ^ 44 +
        (6826336/1875 : ℝ) * (t - 8 / 9) ^ 43 +
        (2348259584/50625 : ℝ) * (t - 8 / 9) ^ 42 +
        (65751268352/151875 : ℝ) * (t - 8 / 9) ^ 41 +
        (21566416019456/6834375 : ℝ) * (t - 8 / 9) ^ 40 +
        (690125312622592/36905625 : ℝ) * (t - 8 / 9) ^ 39 +
        (10253290358964224/110716875 : ℝ) * (t - 8 / 9) ^ 38 +
        (389625033640640512/996451875 : ℝ) * (t - 8 / 9) ^ 37 +
        (115329009957629591552/80712601875 : ℝ) * (t - 8 / 9) ^ 36 +
        (1845264159322073464832/403563009375 : ℝ) * (t - 8 / 9) ^ 35 +
        (9394072083821464911872/726413416875 : ℝ) * (t - 8 / 9) ^ 34 +
        (638796901699859614007296/19613162255625 : ℝ) * (t - 8 / 9) ^ 33 +
        (4324163642275972771741696/58839486766875 : ℝ) * (t - 8 / 9) ^ 32 +
        (79070420887332073540419584/529555380901875 : ℝ) * (t - 8 / 9) ^ 31 +
        (19609464380058354238024056832/71489976421753125 : ℝ) * (t - 8 / 9) ^ 30 +
        (19609464380058354238024056832/42893985853051875 : ℝ) * (t - 8 / 9) ^ 29 +
        (267611513892561069601269481472/386045872677466875 : ℝ) * (t - 8 / 9) ^ 28 +
        (29972489555966839795342181924864/31269715686874816875 : ℝ) * (t - 8 / 9) ^ 27 +
        (12619995602512353598038813442048/10423238562291605625 : ℝ) * (t - 8 / 9) ^ 26 +
        (656239771330642387098018298986496/469045735303122253125 : ℝ) * (t - 8 / 9) ^ 25 +
        (749988310092162728112020913127424/506569394127372033375 : ℝ) * (t - 8 / 9) ^ 24 +
        (436356834976793612816153626015950979/303941636476423220025000 : ℝ) * (t - 8 / 9) ^ 23 +
        (3490854682173095449368768727142832947/2735474728287808980225000 : ℝ) * (t - 8 / 9) ^ 22 +
        (9599850446793261356622443894422511614/9232227207971355308259375 : ℝ) * (t - 8 / 9) ^ 21 +
        (21503666202158261945492868192103249832/27696681623914065924778125 : ℝ) * (t - 8 / 9) ^ 20 +
        (26466059430637962760113653334442823936/49854026923045318664600625 : ℝ) * (t - 8 / 9) ^ 19 +
        (20114237571674499345448817111488768189952/60572642711500062177489759375 : ℝ) * (t - 8 / 9) ^ 18 +
        (11493928074031906235655697369327724355584/60572642711500062177489759375 : ℝ) * (t - 8 / 9) ^ 17 +
        (53903923756623259649334703734776085250048/545153784403500559597407834375 : ℝ) * (t - 8 / 9) ^ 16 +
        (690028930892207569285466465477977016631296/14719152178894515109130011528125 : ℝ) * (t - 8 / 9) ^ 15 +
        (178118519986705816329594795063382210772992/8831491307336709065478006916875 : ℝ) * (t - 8 / 9) ^ 14 +
        (3119383802329728114750044453203456238288896/397417108830151907946510311259375 : ℝ) * (t - 8 / 9) ^ 13 +
        (29549969634465338625762280046535752437202944/10730261938414101514555778404003125 : ℝ) * (t - 8 / 9) ^ 12 +
        (27945550494097978557590659007700426058366976/32190785815242304543667335212009375 : ℝ) * (t - 8 / 9) ^ 11 +
        (71042405632297572197470800417957503926534144/289717072337180740893006016908084375 : ℝ) * (t - 8 / 9) ^ 10 +
        (290956369940351991773758573775736781599145984/4693416571862328002466697473910966875 : ℝ) * (t - 8 / 9) ^ 9 +
        (329545279548801726058026627607293299242565632/23467082859311640012333487369554834375 : ℝ) * (t - 8 / 9) ^ 8 +
        (603267138178155001775755248486568934544244736/211203745733804760111001386325993509375 : ℝ) * (t - 8 / 9) ^ 7 +
        (2965305382765183789991631669006006068514390016/5702501134812728522997037430801824753125 : ℝ) * (t - 8 / 9) ^ 6 +
        (1418993368599389807010078036807688398724661248/17107503404438185568991112292405474259375 : ℝ) * (t - 8 / 9) ^ 5 +
        (337676103807601045714010079427180567887609856/30793506127988734024184002126329853666875 : ℝ) * (t - 8 / 9) ^ 4 +
        (4466872666678349237244862935177358091183194112/4157123327278479093264840287054530245028125 : ℝ) * (t - 8 / 9) ^ 3 +
        (753275844698410453941173837025557015777247232/12471369981835437279794520861163590735084375 : ℝ) * (t - 8 / 9) ^ 2 +
        (2650470200182792327298760279537233527046144/112242329836518935518150687750472316615759375 : ℝ) * (t - 8 / 9) ^ 1 +
        (96205095450579003987914728595805300312761/145466059468128540431523291324612122334024150000 : ℝ) * (t - 8 / 9) ^ 0 := by
    ring
  have hpoly : 0 ≤ (58179 / 50000 : ℝ) *
      ((1 + 2 * t ^ 23) * (1 + 2 * t ^ 22)) -
      (1 + 46 * t ^ 22 - 44 * t ^ 23) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyThreePos : 1 ≤ twentyThreePos := by
  norm_num [twentyThreePos, twentyThreeCap, maximumUpperTwentyThree]

lemma complementCap_le_twentyThreePos : 58179 / 50000 ≤ twentyThreePos := by
  norm_num [twentyThreePos, twentyThreeCap, maximumUpperTwentyThree]

lemma one_add_negTwentyThree_le_twentyThreePos : 1 + 18 / 125 ≤ twentyThreePos := by
  norm_num [twentyThreePos, twentyThreeCap, maximumUpperTwentyThree]

lemma capNormTwentyThree_le_twentyThreePos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyThree t ≤ twentyThreePos := by
  by_cases hsmall : t ≤ 8 / 9
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyThree 0 = 1 := by norm_num [capNormTwentyThree]
      rw [h0]
      exact one_le_twentyThreePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyThree_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (9 / 8 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyThree (1 / t) ≤ fTwentyThree r₀ := hmax hmem
      rw [fTwentyThree_inv_eq_capNormTwentyThree htpos] at hle
      have hup' : fTwentyThree r₀ ≤ twentyThreeCap := by simpa [twentyThreeCap] using hup
      dsimp [twentyThreePos]
      linarith
  · have hlarge : 8 / 9 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyThree_le_complementCap hlarge).trans complementCap_le_twentyThreePos


lemma power_mean_twentyThree_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 22 + v ^ 22) ^ 23 ≤ 2 * (u ^ 23 + v ^ 23) ^ 22 := by
  have hfactor : 2 * (u ^ 23 + v ^ 23) ^ 22 - (u ^ 22 + v ^ 22) ^ 23 =
      (u - v) ^ 2 * (
        1 * u ^ 504 * v ^ 0 +
        2 * u ^ 503 * v ^ 1 +
        3 * u ^ 502 * v ^ 2 +
        4 * u ^ 501 * v ^ 3 +
        5 * u ^ 500 * v ^ 4 +
        6 * u ^ 499 * v ^ 5 +
        7 * u ^ 498 * v ^ 6 +
        8 * u ^ 497 * v ^ 7 +
        9 * u ^ 496 * v ^ 8 +
        10 * u ^ 495 * v ^ 9 +
        11 * u ^ 494 * v ^ 10 +
        12 * u ^ 493 * v ^ 11 +
        13 * u ^ 492 * v ^ 12 +
        14 * u ^ 491 * v ^ 13 +
        15 * u ^ 490 * v ^ 14 +
        16 * u ^ 489 * v ^ 15 +
        17 * u ^ 488 * v ^ 16 +
        18 * u ^ 487 * v ^ 17 +
        19 * u ^ 486 * v ^ 18 +
        20 * u ^ 485 * v ^ 19 +
        21 * u ^ 484 * v ^ 20 +
        22 * u ^ 483 * v ^ 21 +
        22 * u ^ 481 * v ^ 23 +
        44 * u ^ 480 * v ^ 24 +
        66 * u ^ 479 * v ^ 25 +
        88 * u ^ 478 * v ^ 26 +
        110 * u ^ 477 * v ^ 27 +
        132 * u ^ 476 * v ^ 28 +
        154 * u ^ 475 * v ^ 29 +
        176 * u ^ 474 * v ^ 30 +
        198 * u ^ 473 * v ^ 31 +
        220 * u ^ 472 * v ^ 32 +
        242 * u ^ 471 * v ^ 33 +
        264 * u ^ 470 * v ^ 34 +
        286 * u ^ 469 * v ^ 35 +
        308 * u ^ 468 * v ^ 36 +
        330 * u ^ 467 * v ^ 37 +
        352 * u ^ 466 * v ^ 38 +
        374 * u ^ 465 * v ^ 39 +
        396 * u ^ 464 * v ^ 40 +
        418 * u ^ 463 * v ^ 41 +
        440 * u ^ 462 * v ^ 42 +
        462 * u ^ 461 * v ^ 43 +
        231 * u ^ 460 * v ^ 44 +
        231 * u ^ 458 * v ^ 46 +
        462 * u ^ 457 * v ^ 47 +
        693 * u ^ 456 * v ^ 48 +
        924 * u ^ 455 * v ^ 49 +
        1155 * u ^ 454 * v ^ 50 +
        1386 * u ^ 453 * v ^ 51 +
        1617 * u ^ 452 * v ^ 52 +
        1848 * u ^ 451 * v ^ 53 +
        2079 * u ^ 450 * v ^ 54 +
        2310 * u ^ 449 * v ^ 55 +
        2541 * u ^ 448 * v ^ 56 +
        2772 * u ^ 447 * v ^ 57 +
        3003 * u ^ 446 * v ^ 58 +
        3234 * u ^ 445 * v ^ 59 +
        3465 * u ^ 444 * v ^ 60 +
        3696 * u ^ 443 * v ^ 61 +
        3927 * u ^ 442 * v ^ 62 +
        4158 * u ^ 441 * v ^ 63 +
        4389 * u ^ 440 * v ^ 64 +
        4620 * u ^ 439 * v ^ 65 +
        3080 * u ^ 438 * v ^ 66 +
        1540 * u ^ 437 * v ^ 67 +
        1540 * u ^ 435 * v ^ 69 +
        3080 * u ^ 434 * v ^ 70 +
        4620 * u ^ 433 * v ^ 71 +
        6160 * u ^ 432 * v ^ 72 +
        7700 * u ^ 431 * v ^ 73 +
        9240 * u ^ 430 * v ^ 74 +
        10780 * u ^ 429 * v ^ 75 +
        12320 * u ^ 428 * v ^ 76 +
        13860 * u ^ 427 * v ^ 77 +
        15400 * u ^ 426 * v ^ 78 +
        16940 * u ^ 425 * v ^ 79 +
        18480 * u ^ 424 * v ^ 80 +
        20020 * u ^ 423 * v ^ 81 +
        21560 * u ^ 422 * v ^ 82 +
        23100 * u ^ 421 * v ^ 83 +
        24640 * u ^ 420 * v ^ 84 +
        26180 * u ^ 419 * v ^ 85 +
        27720 * u ^ 418 * v ^ 86 +
        29260 * u ^ 417 * v ^ 87 +
        21945 * u ^ 416 * v ^ 88 +
        14630 * u ^ 415 * v ^ 89 +
        7315 * u ^ 414 * v ^ 90 +
        7315 * u ^ 412 * v ^ 92 +
        14630 * u ^ 411 * v ^ 93 +
        21945 * u ^ 410 * v ^ 94 +
        29260 * u ^ 409 * v ^ 95 +
        36575 * u ^ 408 * v ^ 96 +
        43890 * u ^ 407 * v ^ 97 +
        51205 * u ^ 406 * v ^ 98 +
        58520 * u ^ 405 * v ^ 99 +
        65835 * u ^ 404 * v ^ 100 +
        73150 * u ^ 403 * v ^ 101 +
        80465 * u ^ 402 * v ^ 102 +
        87780 * u ^ 401 * v ^ 103 +
        95095 * u ^ 400 * v ^ 104 +
        102410 * u ^ 399 * v ^ 105 +
        109725 * u ^ 398 * v ^ 106 +
        117040 * u ^ 397 * v ^ 107 +
        124355 * u ^ 396 * v ^ 108 +
        131670 * u ^ 395 * v ^ 109 +
        105336 * u ^ 394 * v ^ 110 +
        79002 * u ^ 393 * v ^ 111 +
        52668 * u ^ 392 * v ^ 112 +
        26334 * u ^ 391 * v ^ 113 +
        26334 * u ^ 389 * v ^ 115 +
        52668 * u ^ 388 * v ^ 116 +
        79002 * u ^ 387 * v ^ 117 +
        105336 * u ^ 386 * v ^ 118 +
        131670 * u ^ 385 * v ^ 119 +
        158004 * u ^ 384 * v ^ 120 +
        184338 * u ^ 383 * v ^ 121 +
        210672 * u ^ 382 * v ^ 122 +
        237006 * u ^ 381 * v ^ 123 +
        263340 * u ^ 380 * v ^ 124 +
        289674 * u ^ 379 * v ^ 125 +
        316008 * u ^ 378 * v ^ 126 +
        342342 * u ^ 377 * v ^ 127 +
        368676 * u ^ 376 * v ^ 128 +
        395010 * u ^ 375 * v ^ 129 +
        421344 * u ^ 374 * v ^ 130 +
        447678 * u ^ 373 * v ^ 131 +
        373065 * u ^ 372 * v ^ 132 +
        298452 * u ^ 371 * v ^ 133 +
        223839 * u ^ 370 * v ^ 134 +
        149226 * u ^ 369 * v ^ 135 +
        74613 * u ^ 368 * v ^ 136 +
        74613 * u ^ 366 * v ^ 138 +
        149226 * u ^ 365 * v ^ 139 +
        223839 * u ^ 364 * v ^ 140 +
        298452 * u ^ 363 * v ^ 141 +
        373065 * u ^ 362 * v ^ 142 +
        447678 * u ^ 361 * v ^ 143 +
        522291 * u ^ 360 * v ^ 144 +
        596904 * u ^ 359 * v ^ 145 +
        671517 * u ^ 358 * v ^ 146 +
        746130 * u ^ 357 * v ^ 147 +
        820743 * u ^ 356 * v ^ 148 +
        895356 * u ^ 355 * v ^ 149 +
        969969 * u ^ 354 * v ^ 150 +
        1044582 * u ^ 353 * v ^ 151 +
        1119195 * u ^ 352 * v ^ 152 +
        1193808 * u ^ 351 * v ^ 153 +
        1023264 * u ^ 350 * v ^ 154 +
        852720 * u ^ 349 * v ^ 155 +
        682176 * u ^ 348 * v ^ 156 +
        511632 * u ^ 347 * v ^ 157 +
        341088 * u ^ 346 * v ^ 158 +
        170544 * u ^ 345 * v ^ 159 +
        170544 * u ^ 343 * v ^ 161 +
        341088 * u ^ 342 * v ^ 162 +
        511632 * u ^ 341 * v ^ 163 +
        682176 * u ^ 340 * v ^ 164 +
        852720 * u ^ 339 * v ^ 165 +
        1023264 * u ^ 338 * v ^ 166 +
        1193808 * u ^ 337 * v ^ 167 +
        1364352 * u ^ 336 * v ^ 168 +
        1534896 * u ^ 335 * v ^ 169 +
        1705440 * u ^ 334 * v ^ 170 +
        1875984 * u ^ 333 * v ^ 171 +
        2046528 * u ^ 332 * v ^ 172 +
        2217072 * u ^ 331 * v ^ 173 +
        2387616 * u ^ 330 * v ^ 174 +
        2558160 * u ^ 329 * v ^ 175 +
        2238390 * u ^ 328 * v ^ 176 +
        1918620 * u ^ 327 * v ^ 177 +
        1598850 * u ^ 326 * v ^ 178 +
        1279080 * u ^ 325 * v ^ 179 +
        959310 * u ^ 324 * v ^ 180 +
        639540 * u ^ 323 * v ^ 181 +
        319770 * u ^ 322 * v ^ 182 +
        319770 * u ^ 320 * v ^ 184 +
        639540 * u ^ 319 * v ^ 185 +
        959310 * u ^ 318 * v ^ 186 +
        1279080 * u ^ 317 * v ^ 187 +
        1598850 * u ^ 316 * v ^ 188 +
        1918620 * u ^ 315 * v ^ 189 +
        2238390 * u ^ 314 * v ^ 190 +
        2558160 * u ^ 313 * v ^ 191 +
        2877930 * u ^ 312 * v ^ 192 +
        3197700 * u ^ 311 * v ^ 193 +
        3517470 * u ^ 310 * v ^ 194 +
        3837240 * u ^ 309 * v ^ 195 +
        4157010 * u ^ 308 * v ^ 196 +
        4476780 * u ^ 307 * v ^ 197 +
        3979360 * u ^ 306 * v ^ 198 +
        3481940 * u ^ 305 * v ^ 199 +
        2984520 * u ^ 304 * v ^ 200 +
        2487100 * u ^ 303 * v ^ 201 +
        1989680 * u ^ 302 * v ^ 202 +
        1492260 * u ^ 301 * v ^ 203 +
        994840 * u ^ 300 * v ^ 204 +
        497420 * u ^ 299 * v ^ 205 +
        497420 * u ^ 297 * v ^ 207 +
        994840 * u ^ 296 * v ^ 208 +
        1492260 * u ^ 295 * v ^ 209 +
        1989680 * u ^ 294 * v ^ 210 +
        2487100 * u ^ 293 * v ^ 211 +
        2984520 * u ^ 292 * v ^ 212 +
        3481940 * u ^ 291 * v ^ 213 +
        3979360 * u ^ 290 * v ^ 214 +
        4476780 * u ^ 289 * v ^ 215 +
        4974200 * u ^ 288 * v ^ 216 +
        5471620 * u ^ 287 * v ^ 217 +
        5969040 * u ^ 286 * v ^ 218 +
        6466460 * u ^ 285 * v ^ 219 +
        5819814 * u ^ 284 * v ^ 220 +
        5173168 * u ^ 283 * v ^ 221 +
        4526522 * u ^ 282 * v ^ 222 +
        3879876 * u ^ 281 * v ^ 223 +
        3233230 * u ^ 280 * v ^ 224 +
        2586584 * u ^ 279 * v ^ 225 +
        1939938 * u ^ 278 * v ^ 226 +
        1293292 * u ^ 277 * v ^ 227 +
        646646 * u ^ 276 * v ^ 228 +
        646646 * u ^ 274 * v ^ 230 +
        1293292 * u ^ 273 * v ^ 231 +
        1939938 * u ^ 272 * v ^ 232 +
        2586584 * u ^ 271 * v ^ 233 +
        3233230 * u ^ 270 * v ^ 234 +
        3879876 * u ^ 269 * v ^ 235 +
        4526522 * u ^ 268 * v ^ 236 +
        5173168 * u ^ 267 * v ^ 237 +
        5819814 * u ^ 266 * v ^ 238 +
        6466460 * u ^ 265 * v ^ 239 +
        7113106 * u ^ 264 * v ^ 240 +
        7759752 * u ^ 263 * v ^ 241 +
        7054320 * u ^ 262 * v ^ 242 +
        6348888 * u ^ 261 * v ^ 243 +
        5643456 * u ^ 260 * v ^ 244 +
        4938024 * u ^ 259 * v ^ 245 +
        4232592 * u ^ 258 * v ^ 246 +
        3527160 * u ^ 257 * v ^ 247 +
        2821728 * u ^ 256 * v ^ 248 +
        2116296 * u ^ 255 * v ^ 249 +
        1410864 * u ^ 254 * v ^ 250 +
        705432 * u ^ 253 * v ^ 251 +
        705432 * u ^ 251 * v ^ 253 +
        1410864 * u ^ 250 * v ^ 254 +
        2116296 * u ^ 249 * v ^ 255 +
        2821728 * u ^ 248 * v ^ 256 +
        3527160 * u ^ 247 * v ^ 257 +
        4232592 * u ^ 246 * v ^ 258 +
        4938024 * u ^ 245 * v ^ 259 +
        5643456 * u ^ 244 * v ^ 260 +
        6348888 * u ^ 243 * v ^ 261 +
        7054320 * u ^ 242 * v ^ 262 +
        7759752 * u ^ 241 * v ^ 263 +
        7113106 * u ^ 240 * v ^ 264 +
        6466460 * u ^ 239 * v ^ 265 +
        5819814 * u ^ 238 * v ^ 266 +
        5173168 * u ^ 237 * v ^ 267 +
        4526522 * u ^ 236 * v ^ 268 +
        3879876 * u ^ 235 * v ^ 269 +
        3233230 * u ^ 234 * v ^ 270 +
        2586584 * u ^ 233 * v ^ 271 +
        1939938 * u ^ 232 * v ^ 272 +
        1293292 * u ^ 231 * v ^ 273 +
        646646 * u ^ 230 * v ^ 274 +
        646646 * u ^ 228 * v ^ 276 +
        1293292 * u ^ 227 * v ^ 277 +
        1939938 * u ^ 226 * v ^ 278 +
        2586584 * u ^ 225 * v ^ 279 +
        3233230 * u ^ 224 * v ^ 280 +
        3879876 * u ^ 223 * v ^ 281 +
        4526522 * u ^ 222 * v ^ 282 +
        5173168 * u ^ 221 * v ^ 283 +
        5819814 * u ^ 220 * v ^ 284 +
        6466460 * u ^ 219 * v ^ 285 +
        5969040 * u ^ 218 * v ^ 286 +
        5471620 * u ^ 217 * v ^ 287 +
        4974200 * u ^ 216 * v ^ 288 +
        4476780 * u ^ 215 * v ^ 289 +
        3979360 * u ^ 214 * v ^ 290 +
        3481940 * u ^ 213 * v ^ 291 +
        2984520 * u ^ 212 * v ^ 292 +
        2487100 * u ^ 211 * v ^ 293 +
        1989680 * u ^ 210 * v ^ 294 +
        1492260 * u ^ 209 * v ^ 295 +
        994840 * u ^ 208 * v ^ 296 +
        497420 * u ^ 207 * v ^ 297 +
        497420 * u ^ 205 * v ^ 299 +
        994840 * u ^ 204 * v ^ 300 +
        1492260 * u ^ 203 * v ^ 301 +
        1989680 * u ^ 202 * v ^ 302 +
        2487100 * u ^ 201 * v ^ 303 +
        2984520 * u ^ 200 * v ^ 304 +
        3481940 * u ^ 199 * v ^ 305 +
        3979360 * u ^ 198 * v ^ 306 +
        4476780 * u ^ 197 * v ^ 307 +
        4157010 * u ^ 196 * v ^ 308 +
        3837240 * u ^ 195 * v ^ 309 +
        3517470 * u ^ 194 * v ^ 310 +
        3197700 * u ^ 193 * v ^ 311 +
        2877930 * u ^ 192 * v ^ 312 +
        2558160 * u ^ 191 * v ^ 313 +
        2238390 * u ^ 190 * v ^ 314 +
        1918620 * u ^ 189 * v ^ 315 +
        1598850 * u ^ 188 * v ^ 316 +
        1279080 * u ^ 187 * v ^ 317 +
        959310 * u ^ 186 * v ^ 318 +
        639540 * u ^ 185 * v ^ 319 +
        319770 * u ^ 184 * v ^ 320 +
        319770 * u ^ 182 * v ^ 322 +
        639540 * u ^ 181 * v ^ 323 +
        959310 * u ^ 180 * v ^ 324 +
        1279080 * u ^ 179 * v ^ 325 +
        1598850 * u ^ 178 * v ^ 326 +
        1918620 * u ^ 177 * v ^ 327 +
        2238390 * u ^ 176 * v ^ 328 +
        2558160 * u ^ 175 * v ^ 329 +
        2387616 * u ^ 174 * v ^ 330 +
        2217072 * u ^ 173 * v ^ 331 +
        2046528 * u ^ 172 * v ^ 332 +
        1875984 * u ^ 171 * v ^ 333 +
        1705440 * u ^ 170 * v ^ 334 +
        1534896 * u ^ 169 * v ^ 335 +
        1364352 * u ^ 168 * v ^ 336 +
        1193808 * u ^ 167 * v ^ 337 +
        1023264 * u ^ 166 * v ^ 338 +
        852720 * u ^ 165 * v ^ 339 +
        682176 * u ^ 164 * v ^ 340 +
        511632 * u ^ 163 * v ^ 341 +
        341088 * u ^ 162 * v ^ 342 +
        170544 * u ^ 161 * v ^ 343 +
        170544 * u ^ 159 * v ^ 345 +
        341088 * u ^ 158 * v ^ 346 +
        511632 * u ^ 157 * v ^ 347 +
        682176 * u ^ 156 * v ^ 348 +
        852720 * u ^ 155 * v ^ 349 +
        1023264 * u ^ 154 * v ^ 350 +
        1193808 * u ^ 153 * v ^ 351 +
        1119195 * u ^ 152 * v ^ 352 +
        1044582 * u ^ 151 * v ^ 353 +
        969969 * u ^ 150 * v ^ 354 +
        895356 * u ^ 149 * v ^ 355 +
        820743 * u ^ 148 * v ^ 356 +
        746130 * u ^ 147 * v ^ 357 +
        671517 * u ^ 146 * v ^ 358 +
        596904 * u ^ 145 * v ^ 359 +
        522291 * u ^ 144 * v ^ 360 +
        447678 * u ^ 143 * v ^ 361 +
        373065 * u ^ 142 * v ^ 362 +
        298452 * u ^ 141 * v ^ 363 +
        223839 * u ^ 140 * v ^ 364 +
        149226 * u ^ 139 * v ^ 365 +
        74613 * u ^ 138 * v ^ 366 +
        74613 * u ^ 136 * v ^ 368 +
        149226 * u ^ 135 * v ^ 369 +
        223839 * u ^ 134 * v ^ 370 +
        298452 * u ^ 133 * v ^ 371 +
        373065 * u ^ 132 * v ^ 372 +
        447678 * u ^ 131 * v ^ 373 +
        421344 * u ^ 130 * v ^ 374 +
        395010 * u ^ 129 * v ^ 375 +
        368676 * u ^ 128 * v ^ 376 +
        342342 * u ^ 127 * v ^ 377 +
        316008 * u ^ 126 * v ^ 378 +
        289674 * u ^ 125 * v ^ 379 +
        263340 * u ^ 124 * v ^ 380 +
        237006 * u ^ 123 * v ^ 381 +
        210672 * u ^ 122 * v ^ 382 +
        184338 * u ^ 121 * v ^ 383 +
        158004 * u ^ 120 * v ^ 384 +
        131670 * u ^ 119 * v ^ 385 +
        105336 * u ^ 118 * v ^ 386 +
        79002 * u ^ 117 * v ^ 387 +
        52668 * u ^ 116 * v ^ 388 +
        26334 * u ^ 115 * v ^ 389 +
        26334 * u ^ 113 * v ^ 391 +
        52668 * u ^ 112 * v ^ 392 +
        79002 * u ^ 111 * v ^ 393 +
        105336 * u ^ 110 * v ^ 394 +
        131670 * u ^ 109 * v ^ 395 +
        124355 * u ^ 108 * v ^ 396 +
        117040 * u ^ 107 * v ^ 397 +
        109725 * u ^ 106 * v ^ 398 +
        102410 * u ^ 105 * v ^ 399 +
        95095 * u ^ 104 * v ^ 400 +
        87780 * u ^ 103 * v ^ 401 +
        80465 * u ^ 102 * v ^ 402 +
        73150 * u ^ 101 * v ^ 403 +
        65835 * u ^ 100 * v ^ 404 +
        58520 * u ^ 99 * v ^ 405 +
        51205 * u ^ 98 * v ^ 406 +
        43890 * u ^ 97 * v ^ 407 +
        36575 * u ^ 96 * v ^ 408 +
        29260 * u ^ 95 * v ^ 409 +
        21945 * u ^ 94 * v ^ 410 +
        14630 * u ^ 93 * v ^ 411 +
        7315 * u ^ 92 * v ^ 412 +
        7315 * u ^ 90 * v ^ 414 +
        14630 * u ^ 89 * v ^ 415 +
        21945 * u ^ 88 * v ^ 416 +
        29260 * u ^ 87 * v ^ 417 +
        27720 * u ^ 86 * v ^ 418 +
        26180 * u ^ 85 * v ^ 419 +
        24640 * u ^ 84 * v ^ 420 +
        23100 * u ^ 83 * v ^ 421 +
        21560 * u ^ 82 * v ^ 422 +
        20020 * u ^ 81 * v ^ 423 +
        18480 * u ^ 80 * v ^ 424 +
        16940 * u ^ 79 * v ^ 425 +
        15400 * u ^ 78 * v ^ 426 +
        13860 * u ^ 77 * v ^ 427 +
        12320 * u ^ 76 * v ^ 428 +
        10780 * u ^ 75 * v ^ 429 +
        9240 * u ^ 74 * v ^ 430 +
        7700 * u ^ 73 * v ^ 431 +
        6160 * u ^ 72 * v ^ 432 +
        4620 * u ^ 71 * v ^ 433 +
        3080 * u ^ 70 * v ^ 434 +
        1540 * u ^ 69 * v ^ 435 +
        1540 * u ^ 67 * v ^ 437 +
        3080 * u ^ 66 * v ^ 438 +
        4620 * u ^ 65 * v ^ 439 +
        4389 * u ^ 64 * v ^ 440 +
        4158 * u ^ 63 * v ^ 441 +
        3927 * u ^ 62 * v ^ 442 +
        3696 * u ^ 61 * v ^ 443 +
        3465 * u ^ 60 * v ^ 444 +
        3234 * u ^ 59 * v ^ 445 +
        3003 * u ^ 58 * v ^ 446 +
        2772 * u ^ 57 * v ^ 447 +
        2541 * u ^ 56 * v ^ 448 +
        2310 * u ^ 55 * v ^ 449 +
        2079 * u ^ 54 * v ^ 450 +
        1848 * u ^ 53 * v ^ 451 +
        1617 * u ^ 52 * v ^ 452 +
        1386 * u ^ 51 * v ^ 453 +
        1155 * u ^ 50 * v ^ 454 +
        924 * u ^ 49 * v ^ 455 +
        693 * u ^ 48 * v ^ 456 +
        462 * u ^ 47 * v ^ 457 +
        231 * u ^ 46 * v ^ 458 +
        231 * u ^ 44 * v ^ 460 +
        462 * u ^ 43 * v ^ 461 +
        440 * u ^ 42 * v ^ 462 +
        418 * u ^ 41 * v ^ 463 +
        396 * u ^ 40 * v ^ 464 +
        374 * u ^ 39 * v ^ 465 +
        352 * u ^ 38 * v ^ 466 +
        330 * u ^ 37 * v ^ 467 +
        308 * u ^ 36 * v ^ 468 +
        286 * u ^ 35 * v ^ 469 +
        264 * u ^ 34 * v ^ 470 +
        242 * u ^ 33 * v ^ 471 +
        220 * u ^ 32 * v ^ 472 +
        198 * u ^ 31 * v ^ 473 +
        176 * u ^ 30 * v ^ 474 +
        154 * u ^ 29 * v ^ 475 +
        132 * u ^ 28 * v ^ 476 +
        110 * u ^ 27 * v ^ 477 +
        88 * u ^ 26 * v ^ 478 +
        66 * u ^ 25 * v ^ 479 +
        44 * u ^ 24 * v ^ 480 +
        22 * u ^ 23 * v ^ 481 +
        22 * u ^ 21 * v ^ 483 +
        21 * u ^ 20 * v ^ 484 +
        20 * u ^ 19 * v ^ 485 +
        19 * u ^ 18 * v ^ 486 +
        18 * u ^ 17 * v ^ 487 +
        17 * u ^ 16 * v ^ 488 +
        16 * u ^ 15 * v ^ 489 +
        15 * u ^ 14 * v ^ 490 +
        14 * u ^ 13 * v ^ 491 +
        13 * u ^ 12 * v ^ 492 +
        12 * u ^ 11 * v ^ 493 +
        11 * u ^ 10 * v ^ 494 +
        10 * u ^ 9 * v ^ 495 +
        9 * u ^ 8 * v ^ 496 +
        8 * u ^ 7 * v ^ 497 +
        7 * u ^ 6 * v ^ 498 +
        6 * u ^ 5 * v ^ 499 +
        5 * u ^ 4 * v ^ 500 +
        4 * u ^ 3 * v ^ 501 +
        3 * u ^ 2 * v ^ 502 +
        2 * u ^ 1 * v ^ 503 +
        1 * u ^ 0 * v ^ 504) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 23 + v ^ 23) ^ 22 -
      (u ^ 22 + v ^ 22) ^ 23 := by
    rw [hfactor]
    positivity
  linarith


variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyThree_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 23 q a =
      23 / (∑ b ∈ t, (q a / q b) ^ 23) -
        22 / (∑ b ∈ t, (q a / q b) ^ 22) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-22 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-23 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 22 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 23 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-22 : ℝ) = ((q b) ^ 22)⁻¹ := by
    rw [show (-22 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-23 : ℝ) = ((q b) ^ 23)⁻¹ := by
    rw [show (-23 : ℝ) = -((23 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 22) =
      q a ^ 22 * ∑ b ∈ t, q b ^ (-22 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 22) = ∑ b ∈ t, q a ^ 22 * ((q b) ^ 22)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 22 * ∑ b ∈ t, ((q b) ^ 22)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 22 * ∑ b ∈ t, q b ^ (-22 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 23) =
      q a ^ 23 * ∑ b ∈ t, q b ^ (-23 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 23) = ∑ b ∈ t, q a ^ 23 * ((q b) ^ 23)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 23 * ∑ b ∈ t, ((q b) ^ 23)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 23 * ∑ b ∈ t, q b ^ (-23 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-three coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyThree_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 23 q a =
      23 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23) -
        22 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 22) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 22) =
          (q a / q a) ^ 22 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 22) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 23) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 23) =
          (q a / q a) ^ 23 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 23) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 23 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyThree_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-three coefficient on at most three actions is at most
`twentyThreePos`. -/
lemma menuCoeff_twentyThree_le_twentyThreePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 23 q a ≤ twentyThreePos := by
  classical
  rw [menuCoeff_twentyThree_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyThree] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 22) (c := twentyThreePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyThree_two hu hv)
      (fun u hu => by simpa [capNormTwentyThree] using capNormTwentyThree_le_twentyThreePos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-22 : ℝ)) / (∑ a ∈ t, q a ^ (-23 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-23 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-23 : ℝ) ≤ q a ^ (-22 : ℝ) := by
    intro a ha
    rw [show (-22 : ℝ) = 1 + (-23) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyThree_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 23 q a =
      (q a ^ (-23 : ℝ) / (∑ b ∈ t, q b ^ (-23 : ℝ))) *
        (23 - 22 * q a / ((∑ b ∈ t, q b ^ (-22 : ℝ)) /
          (∑ b ∈ t, q b ^ (-23 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-22 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-23 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-22 : ℝ) = q a * q a ^ (-23 : ℝ) := by
    rw [show (-22 : ℝ) = 1 + (-23) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 529/484`. -/
lemma rpow_neg_twentyThree_mul_le {x : ℝ} (hx : 23 / 22 ≤ x) :
    x ^ (-23 : ℝ) * (22 * x - 23) ≤ (22 / 23) ^ 45 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-23 : ℝ) = (x ^ (23 : ℕ))⁻¹ := by
    rw [show (-23 : ℝ) = -((23 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (23 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (22 / 23 : ℝ) ^ 45 * x ^ 23 - (22 * x - 23) =
      ((484 * x - 529) ^ 2 * (
        (10947877107572929152919737180202022857988400441953615872 : ℝ) * x ^ 21 +
        (23931516487215204635927855241020124346594478652039102464 : ℝ) * x ^ 20 +
        (39234831265713357187208167631713778241782476880977330176 : ℝ) * x ^ 19 +
        (57176930412017537057942481204343219531413031046933905408 : ℝ) * x ^ 18 +
        (78116209163112802437116664661925524618072038801208770560 : ℝ) * x ^ 17 +
        (102454895819719022700581939519401493858578781469023404032 : ℝ) * x ^ 16 +
        (130644104414745021026258581969815334627519706535741620224 : ℝ) * x ^ 15 +
        (163189448017473709853343069331835447504032880182779969536 : ℝ) * x ^ 14 +
        (200657273246692234662129739950637542759994974832183738368 : ℝ) * x ^ 13 +
        (243681582983241947052953701638859642148846055294364549120 : ℝ) * x ^ 12 +
        (292971721359397704525028427652174433401680825569815560192 : ℝ) * x ^ 11 +
        (349320902928147375718422325081893933740396296152740265984 : ℝ) * x ^ 10 +
        (413615676555934831751995580163254921200534664022450896896 : ℝ) * x ^ 9 +
        (486846424121623230126395306212502534394653484067112419328 : ℝ) * x ^ 8 +
        (570119004634752114972394739491766176272369450423928135680 : ℝ) * x ^ 7 +
        (664667666009441033212995740366158252888338158180182884352 : ℝ) * x ^ 6 +
        (771869359558742666798097971734615336805891665355679839744 : ℝ) * x ^ 5 +
        (893259606431495828056816831168814686079934423616526912256 : ℝ) * x ^ 4 +
        (1030550080835969303007238977281652480462513876465761248288 : ℝ) * x ^ 3 +
        (1185648092131856810114896518012166511884884385929507830240 : ℝ) * x ^ 2 +
        (1360678166889751787558510890350946051707559983811043645262 : ℝ) * x ^ 1 +
        (1558005952997140033806173725098810522409738596181909282129 : ℝ) * x ^ 0) / 18956258430116202791319715713277227626159289499745290235663543) := by
    ring_nf
  have hnonneg : 0 ≤ (22 / 23 : ℝ) ^ 45 * x ^ 23 - (22 * x - 23) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyThree_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 23 q a ≤ (22 / 23) ^ 45 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-22 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-23 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-23 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 23 q a =
      (q a ^ (-23 : ℝ) / Z₁₁) * (23 - 22 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyThree_eq_ratio ht hq ha
  have hM : 0 ≤ (22 / 23 : ℝ) ^ 45 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 23 q a
  · linarith
  have hcneg : menuCoeff t 23 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-23 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 23 - 22 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-23 : ℝ) / Z₁₁) * (23 - 22 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (23 : ℝ) / 22 < q a / μ := by
    have h1 : 23 < (22 * q a) / μ := by linarith [hbracket]
    have h2 : 23 * μ < 22 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 23 / 22 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-23 : ℝ) = q a₀ ^ (-23 : ℝ) * x ^ (-23 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-23 : ℝ) / Z₁₁ ≤ x ^ (-23 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-23 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 22 * q a / q a₀ - 23 = 22 * x - 23 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-23 : ℝ) / Z₁₁) * (23 - 22 * q a / μ)) =
        (q a ^ (-23 : ℝ) / Z₁₁) * (22 * q a / μ - 23) := by ring
    _ ≤ (q a ^ (-23 : ℝ) / Z₁₁) * (22 * q a / q a₀ - 23) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 22 * q a / μ = 22 * (q a / μ) := by ring
      have h2q0 : 22 * q a / q a₀ = 22 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-23 : ℝ) / Z₁₁) * (22 * x - 23) := by rw [hfactor]
    _ ≤ x ^ (-23 : ℝ) * (22 * x - 23) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (22 / 23) ^ 45 := rpow_neg_twentyThree_mul_le hx

lemma neg_twentyThree_constant_le_18_125 : (22 / 23 : ℝ) ^ 45 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyThree_le_twentyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 23 q a|) ≤ twentyThreeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyThreePos - 1 = twentyThreeCap := by
    dsimp [twentyThreePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 23 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyThreePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyThree_le_twentyThreePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyThree_le ht hq ha₀ hmin ha).trans
      neg_twentyThree_constant_le_18_125)
    one_le_twentyThreePos one_add_negTwentyThree_le_twentyThreePos

lemma menuMeanBound_fin_three_twentyThree_twentyThreeCap :
    MenuMeanBound (Fin 3) 3 23 twentyThreeCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyThree_le_twentyThreeCap ht hcard hq

lemma universalMenuBound_three_twentyThree_twentyThreeCap :
    UniversalMenuBound 3 23 twentyThreeCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyThree_le_twentyThreeCap ht hcard hq

lemma sharpMenuConstant_three_twentyThree_le_twentyThreeCap :
    sharpMenuConstant 3 23 ≤ twentyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyThree_twentyThreeCap

noncomputable def twentyThreeRationalWitnessValue : ℝ := fTwentyThree maximizerUpperTwentyThree

lemma sum_abs_menuCoeff_twentyThree_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 23
      (witnessQ maximizerUpperTwentyThree) a|) = twentyThreeRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyThree_twoLevel_of_nine_eighths_le
    (by norm_num [maximizerUpperTwentyThree] : 9 / 8 ≤ maximizerUpperTwentyThree)]
  rfl

lemma twentyThreeRationalWitnessValue_le_sharpMenuConstant :
    twentyThreeRationalWitnessValue ≤ sharpMenuConstant 3 23 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 23) (c := twentyThreeRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyThree)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyThree]) i)
    sum_abs_menuCoeff_twentyThree_twoLevel_maximizerUpper

lemma twentyThreeWitnessValue_le_twentyThreeRationalWitnessValue :
    twentyThreeWitnessValue ≤ twentyThreeRationalWitnessValue := by
  norm_num [twentyThreeWitnessValue, maximumLowerTwentyThree, twentyThreeRationalWitnessValue,
    fTwentyThree, fTwentyThreeNum, fTwentyThreeDen, maximizerUpperTwentyThree]

lemma twentyThreeWitnessValue_le_sharpMenuConstant :
    twentyThreeWitnessValue ≤ sharpMenuConstant 3 23 :=
  twentyThreeWitnessValue_le_twentyThreeRationalWitnessValue.trans
    twentyThreeRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyThree_bracket_twentyThreeCap :
    twentyThreeWitnessValue ≤ sharpMenuConstant 3 23 ∧
      sharpMenuConstant 3 23 ≤ twentyThreeCap :=
  ⟨twentyThreeWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyThree_le_twentyThreeCap⟩

lemma twentyThreeCap_bracket_width :
    twentyThreeCap - twentyThreeWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyThreeCap, twentyThreeWitnessValue, maximumUpperTwentyThree, maximumLowerTwentyThree]

lemma twentyThreeCap_eq_explicit : twentyThreeCap = 1327162542907731 / 1000000000000000 := by
  rfl

lemma twentyThreePos_eq_explicit : twentyThreePos = 2327162542907731 / 2000000000000000 := by
  norm_num [twentyThreePos, twentyThreeCap, maximumUpperTwentyThree]

lemma twentyThreeCap_lt_four_thirds : twentyThreeCap < 4 / 3 := by
  norm_num [twentyThreeCap, maximumUpperTwentyThree]

lemma sharpMenuConstant_three_twentyThree_lt_four_thirds :
    sharpMenuConstant 3 23 < 4 / 3 :=
  sharpMenuConstant_three_twentyThree_le_twentyThreeCap.trans_lt twentyThreeCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyThree_explicit :
    MenuMeanBound (Fin 3) 3 23 (1327162542907731 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyThree_le_twentyThreeCap (A := Fin 3) ht hcard hq
  norm_num [twentyThreeCap, maximumUpperTwentyThree] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyThree_bracket_explicit :
    (1327162542907730 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 23 ∧
      sharpMenuConstant 3 23 ≤ 1327162542907731 / 1000000000000000 := by
  simpa only [twentyThreeWitnessValue, twentyThreeCap, maximumLowerTwentyThree, maximumUpperTwentyThree] using
    sharpMenuConstant_three_twentyThree_bracket_twentyThreeCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyThreeTight

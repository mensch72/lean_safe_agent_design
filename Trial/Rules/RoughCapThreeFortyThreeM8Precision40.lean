import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-three: two-level scalar classification

The critical point is approximately
`1.0644576520244354400009003673310272389846125940165963303768244431300100722098760`,
above the `106/100` cutoff.  We classify on `[106/100, ∞)`; its reciprocal
`100/106` is used for the complementary normalized-coefficient estimate.
The packaged rational bracket has width `2/10^40`, and the negative
coefficient bound is certified by `(42/43)^85 ≤ 17/125`.
The explicit cap is
`13272823353954894177760986634431532966035/10000000000000000000000000000000000000000`.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyThreeNum (r : ℝ) : ℝ :=
  r ^ 85 + 170 * r ^ 43 - 170 * r ^ 42 - 4

noncomputable def fFortyThreeDen (r : ℝ) : ℝ := (r ^ 43 + 2) * (r ^ 42 + 2)

noncomputable def fFortyThree (r : ℝ) : ℝ := fFortyThreeNum r / fFortyThreeDen r

noncomputable def critFortyThree (r : ℝ) : ℝ :=
  1764 * r ^ 86 - 1849 * r ^ 85 - 340 * r ^ 43 - 7396 * r + 7056

noncomputable def critFortyThreeDeriv (r : ℝ) : ℝ :=
  151704 * r ^ 85 - 157165 * r ^ 84 - 14620 * r ^ 42 - 7396

noncomputable def capNormFortyThree (t : ℝ) : ℝ :=
  43 / (1 + 2 * t ^ 43) - 42 / (1 + 2 * t ^ 42)

lemma menuCoeff_fortyThree_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 43 (witnessQ r) a =
      if a = 0 then
        r ^ 42 * (r ^ 43 + 86 * r - 84) / ((r ^ 43 + 2) * (r ^ 42 + 2))
      else
        (-42 * r ^ 43 + 43 * r ^ 42 + 2) / ((r ^ 43 + 2) * (r ^ 42 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyThreeDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyThreeDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 42 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 42).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 42)
  have hlin : (3600 : ℝ) ≤ 151704 * r - 157165 := by linarith
  have h82 : (10 : ℝ) * r ^ 42 ≤ r ^ 84 := by
    calc
      (10 : ℝ) * r ^ 42 ≤ r ^ 42 * r ^ 42 :=
        mul_le_mul_of_nonneg_right h41 (pow_nonneg hr0 42)
      _ = r ^ 84 := by ring
  have hmul : (3600 : ℝ) * (10 * r ^ 42) ≤
      (151704 * r - 157165) * r ^ 84 := by
    apply mul_le_mul hlin h82
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 42)
    · linarith
  have hid : (151704 * r - 157165) * r ^ 84 =
      151704 * r ^ 85 - 157165 * r ^ 84 := by ring
  unfold critFortyThreeDeriv
  rw [← hid]
  nlinarith [h41]


lemma fortyThree_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -42 * r ^ 43 + 43 * r ^ 42 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 42 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 42).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 42)
  have hlin : (1 : ℝ) ≤ 42 * r - 43 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 42 * (42 * r - 43) :=
    mul_le_mul h41 hlin (by norm_num) (pow_nonneg hrpos.le 42)
  have hfactor : -42 * r ^ 43 + 43 * r ^ 42 + 2 =
      2 - r ^ 42 * (42 * r - 43) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyThreeDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyThreeDen r := by
  unfold fFortyThreeDen
  positivity

lemma fFortyThree_inv_eq_capNormFortyThree {t : ℝ} (ht : 0 < t) :
    fFortyThree (1 / t) = 2 * capNormFortyThree t - 1 := by
  unfold fFortyThree fFortyThreeNum fFortyThreeDen capNormFortyThree
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-three absolute coefficient sum is `fFortyThree`. -/
lemma sum_abs_menuCoeff_fortyThree_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 43
      (witnessQ r) a|) = fFortyThree r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 43 + 2) * (r ^ 42 + 2) := by positivity
  have hc0num : 0 < r ^ 42 * (r ^ 43 + 86 * r - 84) := by
    apply mul_pos (pow_pos hrpos 42)
    nlinarith [pow_pos hrpos 43]
  have hc0 : 0 < r ^ 42 * (r ^ 43 + 86 * r - 84) /
      ((r ^ 43 + 2) * (r ^ 42 + 2)) := div_pos hc0num hD
  have hcrnum : -42 * r ^ 43 + 43 * r ^ 42 + 2 < 0 :=
    fortyThree_negative_numerator_neg hr
  have hcr : (-(42 * r ^ 43) + 43 * r ^ 42 + 2) /
      ((r ^ 43 + 2) * (r ^ 42 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyThree_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyThree fFortyThreeNum fFortyThreeDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyThreeNum (r : ℝ) :
    HasDerivAt fFortyThreeNum (85 * r ^ 84 + 7310 * r ^ 42 - 7140 * r ^ 41) r := by
  unfold fFortyThreeNum
  convert (((hasDerivAt_pow 85 r).add ((hasDerivAt_pow 43 r).const_mul (170 : ℝ))).sub
    ((hasDerivAt_pow 42 r).const_mul (170 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyThree {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyThree
      (-4 * r ^ 41 * critFortyThree r / ((r ^ 43 + 2) ^ 2 * (r ^ 42 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyThreeNum (85 * r ^ 84 + 7310 * r ^ 42 - 7140 * r ^ 41) r :=
    hasDerivAt_fFortyThreeNum r
  have hD : HasDerivAt fFortyThreeDen
      ((43 * r ^ 42) * (r ^ 42 + 2) + (r ^ 43 + 2) * (42 * r ^ 41)) r := by
    unfold fFortyThreeDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 43 + 2) (43 * r ^ 42) r := by
      simpa using (hasDerivAt_pow 43 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 42 + 2) (42 * r ^ 41) r := by
      simpa using (hasDerivAt_pow 42 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyThreeDen r ≠ 0 := (fFortyThreeDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyThree
  refine h.congr_deriv ?_
  unfold critFortyThree fFortyThreeNum fFortyThreeDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyThree (r : ℝ) :
    HasDerivAt critFortyThree (critFortyThreeDeriv r) r := by
  unfold critFortyThree critFortyThreeDeriv
  convert (((((hasDerivAt_pow 86 r).const_mul (1764 : ℝ)).sub
    ((hasDerivAt_pow 85 r).const_mul (1849 : ℝ))).sub
    ((hasDerivAt_pow 43 r).const_mul (340 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (7396 : ℝ))) |>.add_const 7056 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyThree : StrictMonoOn critFortyThree (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyThree r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyThree r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyThreeDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyThree : ℝ :=
  10644576520244354400009003673310272389846 / 10000000000000000000000000000000000000000
noncomputable def maximizerUpperFortyThree : ℝ :=
  10644576520244354400009003673310272389847 / 10000000000000000000000000000000000000000

lemma maximizerFortyThree_interval_width :
    maximizerUpperFortyThree - maximizerLowerFortyThree =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyThree, maximizerLowerFortyThree]

lemma critFortyThree_lower_neg : critFortyThree maximizerLowerFortyThree < 0 := by
  norm_num [critFortyThree, maximizerLowerFortyThree]

lemma critFortyThree_upper_pos : 0 < critFortyThree maximizerUpperFortyThree := by
  norm_num [critFortyThree, maximizerUpperFortyThree]

lemma exists_critFortyThree_root :
    ∃ r ∈ Ioo maximizerLowerFortyThree maximizerUpperFortyThree, critFortyThree r = 0 := by
  have hcont : ContinuousOn critFortyThree
      (Icc maximizerLowerFortyThree maximizerUpperFortyThree) := by
    unfold critFortyThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyThree maximizerLowerFortyThree)
      (critFortyThree maximizerUpperFortyThree) := by
    constructor
    · exact critFortyThree_lower_neg.le
    · exact critFortyThree_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyThree, maximizerUpperFortyThree] :
      maximizerLowerFortyThree ≤ maximizerUpperFortyThree) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyThree := by
    intro h
    subst r
    exact (ne_of_lt critFortyThree_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyThree := by
    intro h
    subst r
    exact (ne_of_gt critFortyThree_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyThree_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyThree r₀ = 0) : critFortyThree r < 0 := by
  have hlt := strictMonoOn_critFortyThree hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyThree_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyThree r₀ = 0) : 0 < critFortyThree r := by
  have hlt := strictMonoOn_critFortyThree hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyThree_Ici : ContinuousOn fFortyThree (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortyThree (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyThree_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyThree r₀ = 0) : 0 < deriv fFortyThree r := by
  rw [(hasDerivAt_fFortyThree (by linarith : 0 < r)).deriv]
  have hcrit := critFortyThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 41 * critFortyThree r := by
    have hpos : 0 < (4 * r ^ 41) * (-critFortyThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyThree_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyThree r₀ = 0) : deriv fFortyThree r < 0 := by
  rw [(hasDerivAt_fFortyThree (by linarith : 0 < r)).deriv]
  have hcrit := critFortyThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 41 * critFortyThree r < 0 := by
    have hpos : 0 < (4 * r ^ 41) * critFortyThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyThree_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyThree maximizerUpperFortyThree,
      critFortyThree r₀ = 0 ∧
      IsMaxOn fFortyThree (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyThree r < fFortyThree r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyThree_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortyThree := by
      norm_num [maximizerLowerFortyThree]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyThree (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortyThree_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyThree_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyThree (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyThree_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyThree_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyThreeNum (r : ℝ) : ℝ :=
  85 * r ^ 43 + 7310 * r - 7140

noncomputable def criticalValueFortyThreeDen (r : ℝ) : ℝ :=
  85 * r ^ 43 + 86 * r + 84

noncomputable def criticalValueFortyThree (r : ℝ) : ℝ :=
  criticalValueFortyThreeNum r / criticalValueFortyThreeDen r

lemma criticalValueFortyThreeDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyThreeDen r := by
  unfold criticalValueFortyThreeDen
  positivity

lemma fFortyThree_eq_criticalValueFortyThree_of_critFortyThree_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyThree r = 0) : fFortyThree r = criticalValueFortyThree r := by
  have hD : 0 < fFortyThreeDen r := fFortyThreeDen_pos hr
  have hB : 0 < criticalValueFortyThreeDen r := criticalValueFortyThreeDen_pos hr.le
  change fFortyThreeNum r / fFortyThreeDen r = criticalValueFortyThreeNum r / criticalValueFortyThreeDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyThreeNum r * criticalValueFortyThreeDen r -
      criticalValueFortyThreeNum r * fFortyThreeDen r = 4 * critFortyThree r := by
    unfold fFortyThreeNum fFortyThreeDen criticalValueFortyThreeNum criticalValueFortyThreeDen critFortyThree
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyThreeNum (r : ℝ) :
    HasDerivAt criticalValueFortyThreeNum (3655 * r ^ 42 + 7310) r := by
  unfold criticalValueFortyThreeNum
  convert (((hasDerivAt_pow 43 r).const_mul (85 : ℝ)).add
    ((hasDerivAt_id r).const_mul (7310 : ℝ))) |>.sub_const 7140 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyThreeDen (r : ℝ) :
    HasDerivAt criticalValueFortyThreeDen (3655 * r ^ 42 + 86) r := by
  unfold criticalValueFortyThreeDen
  convert (((hasDerivAt_pow 43 r).const_mul (85 : ℝ)).add
    ((hasDerivAt_id r).const_mul (86 : ℝ))) |>.add_const 84 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyThree {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyThree
      (614040 * (-42 * r ^ 43 + 43 * r ^ 42 + 2) / (criticalValueFortyThreeDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyThreeNum (3655 * r ^ 42 + 7310) r :=
    hasDerivAt_criticalValueFortyThreeNum r
  have hD : HasDerivAt criticalValueFortyThreeDen (3655 * r ^ 42 + 86) r :=
    hasDerivAt_criticalValueFortyThreeDen r
  have hne : criticalValueFortyThreeDen r ≠ 0 := (criticalValueFortyThreeDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyThree
  refine h.congr_deriv ?_
  have hB : 0 < 85 * r ^ 43 + 86 * r + 84 := by positivity
  unfold criticalValueFortyThreeNum criticalValueFortyThreeDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyThree :
    StrictAntiOn criticalValueFortyThree (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyThree (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyThree hr0).deriv]
    have hnum : 614040 * (-42 * r ^ 43 + 43 * r ^ 42 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyThree_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyThreeDen_pos hr0))


noncomputable def maximumLowerFortyThree : ℝ :=
  13272823353954894177760986634431532966027 / 10000000000000000000000000000000000000000
noncomputable def maximumUpperFortyThree : ℝ :=
  13272823353954894177760986634431532966035 / 10000000000000000000000000000000000000000
noncomputable def fortyThreeWitnessValue : ℝ :=
  13272823353954894177760986634431532966033 / 10000000000000000000000000000000000000000
noncomputable def fortyThreeCap : ℝ := maximumUpperFortyThree
noncomputable def fortyThreePos : ℝ := (fortyThreeCap + 1) / 2

lemma maximumLowerFortyThree_le_criticalValueFortyThree_upper :
    maximumLowerFortyThree ≤ criticalValueFortyThree maximizerUpperFortyThree := by
  norm_num [maximumLowerFortyThree, criticalValueFortyThree, criticalValueFortyThreeNum,
    criticalValueFortyThreeDen, maximizerUpperFortyThree]

lemma criticalValueFortyThree_lower_le_maximumUpperFortyThree :
    criticalValueFortyThree maximizerLowerFortyThree ≤ maximumUpperFortyThree := by
  norm_num [maximumUpperFortyThree, criticalValueFortyThree, criticalValueFortyThreeNum,
    criticalValueFortyThreeDen, maximizerLowerFortyThree]

lemma fFortyThree_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyThree maximizerUpperFortyThree)
    (hroot : critFortyThree r₀ = 0) :
    maximumLowerFortyThree ≤ fFortyThree r₀ ∧ fFortyThree r₀ ≤ maximumUpperFortyThree := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortyThree := by
    norm_num [maximizerLowerFortyThree]
  have hUdom : 106 / 100 ≤ maximizerUpperFortyThree := by
    norm_num [maximizerUpperFortyThree]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyThree_eq_criticalValueFortyThree_of_critFortyThree_eq_zero hrpos hroot
  have hlower : criticalValueFortyThree maximizerUpperFortyThree ≤ fFortyThree r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyThree hrdom hUdom hr₀.2).le
  have hupper : fFortyThree r₀ ≤ criticalValueFortyThree maximizerLowerFortyThree := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyThree hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyThree_le_criticalValueFortyThree_upper.trans hlower,
    hupper.trans criticalValueFortyThree_lower_le_maximumUpperFortyThree⟩

theorem exists_twoLevelFortyThree_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyThree maximizerUpperFortyThree,
      critFortyThree r₀ = 0 ∧
      IsMaxOn fFortyThree (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyThree r < fFortyThree r₀) ∧
      maximumLowerFortyThree ≤ fFortyThree r₀ ∧ fFortyThree r₀ ≤ maximumUpperFortyThree := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyThree_unique_maximizer
  have hbounds := fFortyThree_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyThree_value_width :
    maximumUpperFortyThree - maximumLowerFortyThree =
      8 / 10000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortyThree, maximumLowerFortyThree]

lemma fFortyThree_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortyThree r ≤ sharpMenuConstant 3 43 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 43) (c := fFortyThree r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyThree_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyThree_le_sharpMenuConstant :
    maximumLowerFortyThree ≤ sharpMenuConstant 3 43 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyThree_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortyThree := by
    norm_num [maximizerLowerFortyThree]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyThree_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyThree_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`581/500`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortyThreeSign (t : ℝ) : ℝ :=
  7056 * t ^ 86 - 7396 * t ^ 85 - 340 * t ^ 43 - 1849 * t + 1764

lemma hasDerivAt_capNormFortyThreeSign (t : ℝ) :
    HasDerivAt capNormFortyThreeSign
      (606816 * t ^ 85 - 628660 * t ^ 84 - 14620 * t ^ 42 - 1849) t := by
  unfold capNormFortyThreeSign
  convert (((((hasDerivAt_pow 86 t).const_mul (7056 : ℝ)).sub
    ((hasDerivAt_pow 85 t).const_mul (7396 : ℝ))).sub
    ((hasDerivAt_pow 43 t).const_mul (340 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1849 : ℝ))) |>.add_const 1764 using 1 <;>
    norm_num <;> ring

lemma capNormFortyThreeSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    606816 * t ^ 85 - 628660 * t ^ 84 - 14620 * t ^ 42 - 1849 < 0 := by
  have hpow : t ^ 85 ≤ t ^ 84 := by
    rw [show 85 = 84 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 84]
  have h41 := pow_nonneg ht0 42
  have h82 := pow_nonneg ht0 84
  nlinarith

lemma strictAntiOn_capNormFortyThreeSign :
    StrictAntiOn capNormFortyThreeSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyThreeSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyThreeSign t).deriv]
    exact capNormFortyThreeSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyThreeSign_endpoint_neg :
    capNormFortyThreeSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortyThreeSign]

lemma hasDerivAt_capNormFortyThree {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyThree
      (2 * t ^ 41 * capNormFortyThreeSign t /
        ((1 + 2 * t ^ 43) ^ 2 * (1 + 2 * t ^ 42) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 43) (86 * t ^ 42) t := by
    convert ((hasDerivAt_pow 43 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 42) (84 * t ^ 41) t := by
    convert ((hasDerivAt_pow 42 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 43 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 42 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (43 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (42 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyThree
  refine h.congr_deriv ?_
  unfold capNormFortyThreeSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyThree_Icc :
    StrictAntiOn capNormFortyThree (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyThree (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyThree ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortyThreeSign t < 0 :=
      (strictAntiOn_capNormFortyThreeSign hleft hmem ht.1).trans
        capNormFortyThreeSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 43 := by positivity
    have hB : 0 < 1 + 2 * t ^ 42 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 41) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyThree_endpoint_le_complementCap :
    capNormFortyThree (100 / 106 : ℝ) ≤ 581 / 500 := by
  norm_num [capNormFortyThree]

lemma capNormFortyThree_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyThree t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 43 := by positivity
  have hB : 0 < 1 + 2 * t ^ 42 := by positivity
  have hg : capNormFortyThree t =
      (1 + 86 * t ^ 42 - 84 * t ^ 43) /
        ((1 + 2 * t ^ 43) * (1 + 2 * t ^ 42)) := by
    unfold capNormFortyThree
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 43 * t - 42 + 2 * t ^ 43 := by
    nlinarith [pow_nonneg ht0 43]
  have hfactor : (1 + 2 * t ^ 43) * (1 + 2 * t ^ 42) -
      (1 + 86 * t ^ 42 - 84 * t ^ 43) =
      2 * t ^ 42 * (43 * t - 42 + 2 * t ^ 43) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 43) * (1 + 2 * t ^ 42) -
      (1 + 86 * t ^ 42 - 84 * t ^ 43) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyThree_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortyThree t ≤ 581 / 500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyThree_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyThree_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyThree_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 581 / 500)


lemma one_le_fortyThreePos : 1 ≤ fortyThreePos := by
  norm_num [fortyThreePos, fortyThreeCap, maximumUpperFortyThree]

lemma complementCap_le_fortyThreePos : 581 / 500 ≤ fortyThreePos := by
  norm_num [fortyThreePos, fortyThreeCap, maximumUpperFortyThree]

lemma one_add_negFortyThree_le_fortyThreePos : 1 + 17 / 125 ≤ fortyThreePos := by
  norm_num [fortyThreePos, fortyThreeCap, maximumUpperFortyThree]

lemma capNormFortyThree_le_fortyThreePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyThree t ≤ fortyThreePos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyThree 0 = 1 := by norm_num [capNormFortyThree]
      rw [h0]
      exact one_le_fortyThreePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyThree_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortyThree (1 / t) ≤ fFortyThree r₀ := hmax hmem
      rw [fFortyThree_inv_eq_capNormFortyThree htpos] at hle
      have hup' : fFortyThree r₀ ≤ fortyThreeCap := by simpa [fortyThreeCap] using hup
      dsimp [fortyThreePos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyThree_le_complementCap hlarge).trans complementCap_le_fortyThreePos


lemma power_mean_fortyThree_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 42 + v ^ 42) ^ 43 ≤ 2 * (u ^ 43 + v ^ 43) ^ 42 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 42, v ^ 42]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (43 : ℝ) / 42) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 42) ^ ((43 : ℝ) / 42) = u ^ 43 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 42) ^ ((43 : ℝ) / 42) = v ^ 43 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 42 + 1 / 2 * v ^ 42
  let B : ℝ := 1 / 2 * u ^ 43 + 1 / 2 * v ^ 43
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((43 : ℝ) / 42) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 42
  have hleft : (A ^ ((43 : ℝ) / 42)) ^ (42 : ℕ) = A ^ (43 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 42 + 1 / 2 * v ^ 42 = (u ^ 42 + v ^ 42) / 2 by ring,
    show 1 / 2 * u ^ 43 + 1 / 2 * v ^ 43 = (u ^ 43 + v ^ 43) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyThree_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 43 q a =
      43 / (∑ b ∈ t, (q a / q b) ^ 43) -
        42 / (∑ b ∈ t, (q a / q b) ^ 42) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-42 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-43 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 42 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 43 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-42 : ℝ) = ((q b) ^ 42)⁻¹ := by
    rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-43 : ℝ) = ((q b) ^ 43)⁻¹ := by
    rw [show (-43 : ℝ) = -((43 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 42) =
      q a ^ 42 * ∑ b ∈ t, q b ^ (-42 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 42) = ∑ b ∈ t, q a ^ 42 * ((q b) ^ 42)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 42 * ∑ b ∈ t, ((q b) ^ 42)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 42 * ∑ b ∈ t, q b ^ (-42 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 43) =
      q a ^ 43 * ∑ b ∈ t, q b ^ (-43 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 43) = ∑ b ∈ t, q a ^ 43 * ((q b) ^ 43)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 43 * ∑ b ∈ t, ((q b) ^ 43)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 43 * ∑ b ∈ t, q b ^ (-43 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-three coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyThree_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 43 q a =
      43 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43) -
        42 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 42) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 42) =
          (q a / q a) ^ 42 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 42) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 43) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 43) =
          (q a / q a) ^ 43 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 43) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 43 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyThree_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-three coefficient on at most three actions is at most
`fortyThreePos`. -/
lemma menuCoeff_fortyThree_le_fortyThreePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 43 q a ≤ fortyThreePos := by
  classical
  rw [menuCoeff_fortyThree_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyThree] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 42) (c := fortyThreePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyThree_two hu hv)
      (fun u hu => by simpa [capNormFortyThree] using capNormFortyThree_le_fortyThreePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-42 : ℝ)) / (∑ a ∈ t, q a ^ (-43 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-43 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-43 : ℝ) ≤ q a ^ (-42 : ℝ) := by
    intro a ha
    rw [show (-42 : ℝ) = 1 + (-43) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyThree_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 43 q a =
      (q a ^ (-43 : ℝ) / (∑ b ∈ t, q b ^ (-43 : ℝ))) *
        (43 - 42 * q a / ((∑ b ∈ t, q b ^ (-42 : ℝ)) /
          (∑ b ∈ t, q b ^ (-43 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-42 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-43 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-42 : ℝ) = q a * q a ^ (-43 : ℝ) := by
    rw [show (-42 : ℝ) = 1 + (-43) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (43/42)^2`. -/
lemma bernoulliFortyThree_left_identity (x : ℝ) :
    (42 / 43 : ℝ) ^ 85 * ((43 / 42 : ℝ) ^ 2) ^ 43 *
      (1 + 43 * (x / ((43 / 42 : ℝ) ^ 2) - 1)) = 42 * x - 43 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyThree_right_identity (x : ℝ) :
    (42 / 43 : ℝ) ^ 85 * ((43 / 42 : ℝ) ^ 2) ^ 43 *
      (x / ((43 / 42 : ℝ) ^ 2)) ^ 43 =
    (42 / 43 : ℝ) ^ 85 * x ^ 43 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyThree_mul_le {x : ℝ} (hx : 43 / 42 ≤ x) :
    x ^ (-43 : ℝ) * (42 * x - 43) ≤ (42 / 43 : ℝ) ^ 85 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-43 : ℝ) = (x ^ (43 : ℕ))⁻¹ := by
    rw [show (-43 : ℝ) = -((43 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (43 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((43 / 42 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((43 / 42 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 43
  have hM : 0 ≤ (42 / 43 : ℝ) ^ 85 * ((43 / 42 : ℝ) ^ 2) ^ 43 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyThree_left_identity, bernoulliFortyThree_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyThree_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 43 q a ≤ (42 / 43) ^ 85 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-42 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-43 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-43 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 43 q a =
      (q a ^ (-43 : ℝ) / Z₁₁) * (43 - 42 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyThree_eq_ratio ht hq ha
  have hM : 0 ≤ (42 / 43 : ℝ) ^ 85 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 43 q a
  · linarith
  have hcneg : menuCoeff t 43 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-43 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 43 - 42 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-43 : ℝ) / Z₁₁) * (43 - 42 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (43 : ℝ) / 42 < q a / μ := by
    have h1 : 43 < (42 * q a) / μ := by linarith [hbracket]
    have h2 : 43 * μ < 42 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 43 / 42 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-43 : ℝ) = q a₀ ^ (-43 : ℝ) * x ^ (-43 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-43 : ℝ) / Z₁₁ ≤ x ^ (-43 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-43 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 42 * q a / q a₀ - 43 = 42 * x - 43 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-43 : ℝ) / Z₁₁) * (43 - 42 * q a / μ)) =
        (q a ^ (-43 : ℝ) / Z₁₁) * (42 * q a / μ - 43) := by ring
    _ ≤ (q a ^ (-43 : ℝ) / Z₁₁) * (42 * q a / q a₀ - 43) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 42 * q a / μ = 42 * (q a / μ) := by ring
      have h2q0 : 42 * q a / q a₀ = 42 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-43 : ℝ) / Z₁₁) * (42 * x - 43) := by rw [hfactor]
    _ ≤ x ^ (-43 : ℝ) * (42 * x - 43) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (42 / 43) ^ 85 := rpow_neg_fortyThree_mul_le hx

lemma neg_fortyThree_constant_le_17_125 : (42 / 43 : ℝ) ^ 85 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyThree_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 43 q a|) ≤ fortyThreeCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyThreePos - 1 = fortyThreeCap := by
    dsimp [fortyThreePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 43 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyThreePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyThree_le_fortyThreePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyThree_le ht hq ha₀ hmin ha).trans
      neg_fortyThree_constant_le_17_125)
    one_le_fortyThreePos one_add_negFortyThree_le_fortyThreePos

lemma menuMeanBound_fin_three_fortyThree_fortyThreeCap :
    MenuMeanBound (Fin 3) 3 43 fortyThreeCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyThree_le_fortyThreeCap ht hcard hq

lemma universalMenuBound_three_fortyThree_fortyThreeCap :
    UniversalMenuBound 3 43 fortyThreeCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyThree_le_fortyThreeCap ht hcard hq

lemma sharpMenuConstant_three_fortyThree_le_fortyThreeCap :
    sharpMenuConstant 3 43 ≤ fortyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyThree_fortyThreeCap

noncomputable def fortyThreeRationalWitnessValue : ℝ := fFortyThree maximizerUpperFortyThree

lemma sum_abs_menuCoeff_fortyThree_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 43
      (witnessQ maximizerUpperFortyThree) a|) = fortyThreeRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyThree_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyThree] : 106 / 100 ≤ maximizerUpperFortyThree)]
  rfl

lemma fortyThreeRationalWitnessValue_le_sharpMenuConstant :
    fortyThreeRationalWitnessValue ≤ sharpMenuConstant 3 43 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 43) (c := fortyThreeRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyThree)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyThree]) i)
    sum_abs_menuCoeff_fortyThree_twoLevel_maximizerUpper

lemma fortyThreeWitnessValue_le_fortyThreeRationalWitnessValue :
    fortyThreeWitnessValue ≤ fortyThreeRationalWitnessValue := by
  norm_num [fortyThreeWitnessValue, maximumLowerFortyThree, fortyThreeRationalWitnessValue,
    fFortyThree, fFortyThreeNum, fFortyThreeDen, maximizerUpperFortyThree]

lemma fortyThreeWitnessValue_le_sharpMenuConstant :
    fortyThreeWitnessValue ≤ sharpMenuConstant 3 43 :=
  fortyThreeWitnessValue_le_fortyThreeRationalWitnessValue.trans
    fortyThreeRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyThree_bracket_fortyThreeCap :
    fortyThreeWitnessValue ≤ sharpMenuConstant 3 43 ∧
      sharpMenuConstant 3 43 ≤ fortyThreeCap :=
  ⟨fortyThreeWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyThree_le_fortyThreeCap⟩

lemma fortyThreeCap_bracket_width :
    fortyThreeCap - fortyThreeWitnessValue =
      2 / 10000000000000000000000000000000000000000 := by
  norm_num [fortyThreeCap, fortyThreeWitnessValue, maximumUpperFortyThree, maximumLowerFortyThree]

lemma fortyThreeCap_eq_explicit :
    fortyThreeCap = 13272823353954894177760986634431532966035 / 10000000000000000000000000000000000000000 := by
  rfl

lemma fortyThreePos_eq_explicit :
    fortyThreePos = 23272823353954894177760986634431532966035 / 20000000000000000000000000000000000000000 := by
  norm_num [fortyThreePos, fortyThreeCap, maximumUpperFortyThree]

lemma fortyThreeCap_lt_four_thirds : fortyThreeCap < 4 / 3 := by
  norm_num [fortyThreeCap, maximumUpperFortyThree]

lemma sharpMenuConstant_three_fortyThree_lt_four_thirds :
    sharpMenuConstant 3 43 < 4 / 3 :=
  sharpMenuConstant_three_fortyThree_le_fortyThreeCap.trans_lt fortyThreeCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyThree_explicit :
    MenuMeanBound (Fin 3) 3 43
      (13272823353954894177760986634431532966035 / 10000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyThree_le_fortyThreeCap (A := Fin 3) ht hcard hq
  norm_num [fortyThreeCap, maximumUpperFortyThree] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyThree_bracket_explicit :
    (13272823353954894177760986634431532966033 / 10000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 43 ∧
      sharpMenuConstant 3 43 ≤
        13272823353954894177760986634431532966035 / 10000000000000000000000000000000000000000 := by
  simpa only [fortyThreeWitnessValue, fortyThreeCap, maximumLowerFortyThree, maximumUpperFortyThree] using
    sharpMenuConstant_three_fortyThree_bracket_fortyThreeCap

end SafeAgents.Rough.Cap4.ThreeActionFortyThreeM8Precision40

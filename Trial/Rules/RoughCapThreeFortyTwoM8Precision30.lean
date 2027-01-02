import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-two: two-level scalar classification

The critical point is approximately
`1.0660612238966652754103748640365155132145346809869603665815584621317699629691033`,
above the `106/100` cutoff.  We classify on `[106/100, ∞)`; its reciprocal
`100/106` is used for the complementary normalized-coefficient estimate.
The packaged rational bracket has width `4/10^30`, and the negative
coefficient bound is certified by `(41/42)^83 ≤ 17/125`.
The explicit cap is
`1327280060087861743191993465763/1000000000000000000000000000000`.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyTwoNum (r : ℝ) : ℝ :=
  r ^ 83 + 166 * r ^ 42 - 166 * r ^ 41 - 4

noncomputable def fFortyTwoDen (r : ℝ) : ℝ := (r ^ 42 + 2) * (r ^ 41 + 2)

noncomputable def fFortyTwo (r : ℝ) : ℝ := fFortyTwoNum r / fFortyTwoDen r

noncomputable def critFortyTwo (r : ℝ) : ℝ :=
  1681 * r ^ 84 - 1764 * r ^ 83 - 332 * r ^ 42 - 7056 * r + 6724

noncomputable def critFortyTwoDeriv (r : ℝ) : ℝ :=
  141204 * r ^ 83 - 146412 * r ^ 82 - 13944 * r ^ 41 - 7056

noncomputable def capNormFortyTwo (t : ℝ) : ℝ :=
  42 / (1 + 2 * t ^ 42) - 41 / (1 + 2 * t ^ 41)

lemma menuCoeff_fortyTwo_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 42 (witnessQ r) a =
      if a = 0 then
        r ^ 41 * (r ^ 42 + 84 * r - 82) / ((r ^ 42 + 2) * (r ^ 41 + 2))
      else
        (-41 * r ^ 42 + 42 * r ^ 41 + 2) / ((r ^ 42 + 2) * (r ^ 41 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyTwoDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyTwoDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 41 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 41).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 41)
  have hlin : (3200 : ℝ) ≤ 141204 * r - 146412 := by linarith
  have h82 : (10 : ℝ) * r ^ 41 ≤ r ^ 82 := by
    calc
      (10 : ℝ) * r ^ 41 ≤ r ^ 41 * r ^ 41 :=
        mul_le_mul_of_nonneg_right h41 (pow_nonneg hr0 41)
      _ = r ^ 82 := by ring
  have hmul : (3200 : ℝ) * (10 * r ^ 41) ≤
      (141204 * r - 146412) * r ^ 82 := by
    apply mul_le_mul hlin h82
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 41)
    · linarith
  have hid : (141204 * r - 146412) * r ^ 82 =
      141204 * r ^ 83 - 146412 * r ^ 82 := by ring
  unfold critFortyTwoDeriv
  rw [← hid]
  nlinarith [h41]


lemma fortyTwo_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -41 * r ^ 42 + 42 * r ^ 41 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 41 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 41).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 41)
  have hlin : (1 : ℝ) ≤ 41 * r - 42 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 41 * (41 * r - 42) :=
    mul_le_mul h41 hlin (by norm_num) (pow_nonneg hrpos.le 41)
  have hfactor : -41 * r ^ 42 + 42 * r ^ 41 + 2 =
      2 - r ^ 41 * (41 * r - 42) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyTwoDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyTwoDen r := by
  unfold fFortyTwoDen
  positivity

lemma fFortyTwo_inv_eq_capNormFortyTwo {t : ℝ} (ht : 0 < t) :
    fFortyTwo (1 / t) = 2 * capNormFortyTwo t - 1 := by
  unfold fFortyTwo fFortyTwoNum fFortyTwoDen capNormFortyTwo
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-two absolute coefficient sum is `fFortyTwo`. -/
lemma sum_abs_menuCoeff_fortyTwo_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 42
      (witnessQ r) a|) = fFortyTwo r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 42 + 2) * (r ^ 41 + 2) := by positivity
  have hc0num : 0 < r ^ 41 * (r ^ 42 + 84 * r - 82) := by
    apply mul_pos (pow_pos hrpos 41)
    nlinarith [pow_pos hrpos 42]
  have hc0 : 0 < r ^ 41 * (r ^ 42 + 84 * r - 82) /
      ((r ^ 42 + 2) * (r ^ 41 + 2)) := div_pos hc0num hD
  have hcrnum : -41 * r ^ 42 + 42 * r ^ 41 + 2 < 0 :=
    fortyTwo_negative_numerator_neg hr
  have hcr : (-(41 * r ^ 42) + 42 * r ^ 41 + 2) /
      ((r ^ 42 + 2) * (r ^ 41 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyTwo_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyTwo fFortyTwoNum fFortyTwoDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyTwoNum (r : ℝ) :
    HasDerivAt fFortyTwoNum (83 * r ^ 82 + 6972 * r ^ 41 - 6806 * r ^ 40) r := by
  unfold fFortyTwoNum
  convert (((hasDerivAt_pow 83 r).add ((hasDerivAt_pow 42 r).const_mul (166 : ℝ))).sub
    ((hasDerivAt_pow 41 r).const_mul (166 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyTwo
      (-4 * r ^ 40 * critFortyTwo r / ((r ^ 42 + 2) ^ 2 * (r ^ 41 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyTwoNum (83 * r ^ 82 + 6972 * r ^ 41 - 6806 * r ^ 40) r :=
    hasDerivAt_fFortyTwoNum r
  have hD : HasDerivAt fFortyTwoDen
      ((42 * r ^ 41) * (r ^ 41 + 2) + (r ^ 42 + 2) * (41 * r ^ 40)) r := by
    unfold fFortyTwoDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 42 + 2) (42 * r ^ 41) r := by
      simpa using (hasDerivAt_pow 42 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 41 + 2) (41 * r ^ 40) r := by
      simpa using (hasDerivAt_pow 41 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyTwoDen r ≠ 0 := (fFortyTwoDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyTwo
  refine h.congr_deriv ?_
  unfold critFortyTwo fFortyTwoNum fFortyTwoDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyTwo (r : ℝ) :
    HasDerivAt critFortyTwo (critFortyTwoDeriv r) r := by
  unfold critFortyTwo critFortyTwoDeriv
  convert (((((hasDerivAt_pow 84 r).const_mul (1681 : ℝ)).sub
    ((hasDerivAt_pow 83 r).const_mul (1764 : ℝ))).sub
    ((hasDerivAt_pow 42 r).const_mul (332 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (7056 : ℝ))) |>.add_const 6724 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyTwo : StrictMonoOn critFortyTwo (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyTwo r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyTwo r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyTwoDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyTwo : ℝ :=
  1066061223896665275410374864036 / 1000000000000000000000000000000
noncomputable def maximizerUpperFortyTwo : ℝ :=
  1066061223896665275410374864037 / 1000000000000000000000000000000

lemma maximizerFortyTwo_interval_width :
    maximizerUpperFortyTwo - maximizerLowerFortyTwo =
      1 / 1000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyTwo, maximizerLowerFortyTwo]

lemma critFortyTwo_lower_neg : critFortyTwo maximizerLowerFortyTwo < 0 := by
  norm_num [critFortyTwo, maximizerLowerFortyTwo]

lemma critFortyTwo_upper_pos : 0 < critFortyTwo maximizerUpperFortyTwo := by
  norm_num [critFortyTwo, maximizerUpperFortyTwo]

lemma exists_critFortyTwo_root :
    ∃ r ∈ Ioo maximizerLowerFortyTwo maximizerUpperFortyTwo, critFortyTwo r = 0 := by
  have hcont : ContinuousOn critFortyTwo
      (Icc maximizerLowerFortyTwo maximizerUpperFortyTwo) := by
    unfold critFortyTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyTwo maximizerLowerFortyTwo)
      (critFortyTwo maximizerUpperFortyTwo) := by
    constructor
    · exact critFortyTwo_lower_neg.le
    · exact critFortyTwo_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyTwo, maximizerUpperFortyTwo] :
      maximizerLowerFortyTwo ≤ maximizerUpperFortyTwo) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyTwo := by
    intro h
    subst r
    exact (ne_of_lt critFortyTwo_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyTwo := by
    intro h
    subst r
    exact (ne_of_gt critFortyTwo_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyTwo r₀ = 0) : critFortyTwo r < 0 := by
  have hlt := strictMonoOn_critFortyTwo hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyTwo_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyTwo r₀ = 0) : 0 < critFortyTwo r := by
  have hlt := strictMonoOn_critFortyTwo hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyTwo_Ici : ContinuousOn fFortyTwo (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortyTwo (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyTwo r₀ = 0) : 0 < deriv fFortyTwo r := by
  rw [(hasDerivAt_fFortyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critFortyTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 40 * critFortyTwo r := by
    have hpos : 0 < (4 * r ^ 40) * (-critFortyTwo r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyTwo r₀ = 0) : deriv fFortyTwo r < 0 := by
  rw [(hasDerivAt_fFortyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critFortyTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 40 * critFortyTwo r < 0 := by
    have hpos : 0 < (4 * r ^ 40) * critFortyTwo r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyTwo maximizerUpperFortyTwo,
      critFortyTwo r₀ = 0 ∧
      IsMaxOn fFortyTwo (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyTwo r < fFortyTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyTwo_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortyTwo := by
      norm_num [maximizerLowerFortyTwo]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyTwo (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortyTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyTwo_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyTwo_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyTwoNum (r : ℝ) : ℝ :=
  83 * r ^ 42 + 6972 * r - 6806

noncomputable def criticalValueFortyTwoDen (r : ℝ) : ℝ :=
  83 * r ^ 42 + 84 * r + 82

noncomputable def criticalValueFortyTwo (r : ℝ) : ℝ :=
  criticalValueFortyTwoNum r / criticalValueFortyTwoDen r

lemma criticalValueFortyTwoDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyTwoDen r := by
  unfold criticalValueFortyTwoDen
  positivity

lemma fFortyTwo_eq_criticalValueFortyTwo_of_critFortyTwo_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyTwo r = 0) : fFortyTwo r = criticalValueFortyTwo r := by
  have hD : 0 < fFortyTwoDen r := fFortyTwoDen_pos hr
  have hB : 0 < criticalValueFortyTwoDen r := criticalValueFortyTwoDen_pos hr.le
  change fFortyTwoNum r / fFortyTwoDen r = criticalValueFortyTwoNum r / criticalValueFortyTwoDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyTwoNum r * criticalValueFortyTwoDen r -
      criticalValueFortyTwoNum r * fFortyTwoDen r = 4 * critFortyTwo r := by
    unfold fFortyTwoNum fFortyTwoDen criticalValueFortyTwoNum criticalValueFortyTwoDen critFortyTwo
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyTwoNum (r : ℝ) :
    HasDerivAt criticalValueFortyTwoNum (3486 * r ^ 41 + 6972) r := by
  unfold criticalValueFortyTwoNum
  convert (((hasDerivAt_pow 42 r).const_mul (83 : ℝ)).add
    ((hasDerivAt_id r).const_mul (6972 : ℝ))) |>.sub_const 6806 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyTwoDen (r : ℝ) :
    HasDerivAt criticalValueFortyTwoDen (3486 * r ^ 41 + 84) r := by
  unfold criticalValueFortyTwoDen
  convert (((hasDerivAt_pow 42 r).const_mul (83 : ℝ)).add
    ((hasDerivAt_id r).const_mul (84 : ℝ))) |>.add_const 82 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyTwo {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyTwo
      (571704 * (-41 * r ^ 42 + 42 * r ^ 41 + 2) / (criticalValueFortyTwoDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyTwoNum (3486 * r ^ 41 + 6972) r :=
    hasDerivAt_criticalValueFortyTwoNum r
  have hD : HasDerivAt criticalValueFortyTwoDen (3486 * r ^ 41 + 84) r :=
    hasDerivAt_criticalValueFortyTwoDen r
  have hne : criticalValueFortyTwoDen r ≠ 0 := (criticalValueFortyTwoDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyTwo
  refine h.congr_deriv ?_
  have hB : 0 < 83 * r ^ 42 + 84 * r + 82 := by positivity
  unfold criticalValueFortyTwoNum criticalValueFortyTwoDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyTwo :
    StrictAntiOn criticalValueFortyTwo (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyTwo (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyTwo hr0).deriv]
    have hnum : 571704 * (-41 * r ^ 42 + 42 * r ^ 41 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyTwo_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyTwoDen_pos hr0))


noncomputable def maximumLowerFortyTwo : ℝ :=
  1327280060087861743191993465756 / 1000000000000000000000000000000
noncomputable def maximumUpperFortyTwo : ℝ :=
  1327280060087861743191993465763 / 1000000000000000000000000000000
noncomputable def fortyTwoWitnessValue : ℝ :=
  1327280060087861743191993465759 / 1000000000000000000000000000000
noncomputable def fortyTwoCap : ℝ := maximumUpperFortyTwo
noncomputable def fortyTwoPos : ℝ := (fortyTwoCap + 1) / 2

lemma maximumLowerFortyTwo_le_criticalValueFortyTwo_upper :
    maximumLowerFortyTwo ≤ criticalValueFortyTwo maximizerUpperFortyTwo := by
  norm_num [maximumLowerFortyTwo, criticalValueFortyTwo, criticalValueFortyTwoNum,
    criticalValueFortyTwoDen, maximizerUpperFortyTwo]

lemma criticalValueFortyTwo_lower_le_maximumUpperFortyTwo :
    criticalValueFortyTwo maximizerLowerFortyTwo ≤ maximumUpperFortyTwo := by
  norm_num [maximumUpperFortyTwo, criticalValueFortyTwo, criticalValueFortyTwoNum,
    criticalValueFortyTwoDen, maximizerLowerFortyTwo]

lemma fFortyTwo_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyTwo maximizerUpperFortyTwo)
    (hroot : critFortyTwo r₀ = 0) :
    maximumLowerFortyTwo ≤ fFortyTwo r₀ ∧ fFortyTwo r₀ ≤ maximumUpperFortyTwo := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortyTwo := by
    norm_num [maximizerLowerFortyTwo]
  have hUdom : 106 / 100 ≤ maximizerUpperFortyTwo := by
    norm_num [maximizerUpperFortyTwo]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyTwo_eq_criticalValueFortyTwo_of_critFortyTwo_eq_zero hrpos hroot
  have hlower : criticalValueFortyTwo maximizerUpperFortyTwo ≤ fFortyTwo r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyTwo hrdom hUdom hr₀.2).le
  have hupper : fFortyTwo r₀ ≤ criticalValueFortyTwo maximizerLowerFortyTwo := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyTwo hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyTwo_le_criticalValueFortyTwo_upper.trans hlower,
    hupper.trans criticalValueFortyTwo_lower_le_maximumUpperFortyTwo⟩

theorem exists_twoLevelFortyTwo_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyTwo maximizerUpperFortyTwo,
      critFortyTwo r₀ = 0 ∧
      IsMaxOn fFortyTwo (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyTwo r < fFortyTwo r₀) ∧
      maximumLowerFortyTwo ≤ fFortyTwo r₀ ∧ fFortyTwo r₀ ≤ maximumUpperFortyTwo := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyTwo_unique_maximizer
  have hbounds := fFortyTwo_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyTwo_value_width :
    maximumUpperFortyTwo - maximumLowerFortyTwo =
      7 / 1000000000000000000000000000000 := by
  norm_num [maximumUpperFortyTwo, maximumLowerFortyTwo]

lemma fFortyTwo_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortyTwo r ≤ sharpMenuConstant 3 42 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 42) (c := fFortyTwo r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyTwo_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyTwo_le_sharpMenuConstant :
    maximumLowerFortyTwo ≤ sharpMenuConstant 3 42 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyTwo_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortyTwo := by
    norm_num [maximizerLowerFortyTwo]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyTwo_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyTwo_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`29/25`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortyTwoSign (t : ℝ) : ℝ :=
  6724 * t ^ 84 - 7056 * t ^ 83 - 332 * t ^ 42 - 1764 * t + 1681

lemma hasDerivAt_capNormFortyTwoSign (t : ℝ) :
    HasDerivAt capNormFortyTwoSign
      (564816 * t ^ 83 - 585648 * t ^ 82 - 13944 * t ^ 41 - 1764) t := by
  unfold capNormFortyTwoSign
  convert (((((hasDerivAt_pow 84 t).const_mul (6724 : ℝ)).sub
    ((hasDerivAt_pow 83 t).const_mul (7056 : ℝ))).sub
    ((hasDerivAt_pow 42 t).const_mul (332 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1764 : ℝ))) |>.add_const 1681 using 1 <;>
    norm_num <;> ring

lemma capNormFortyTwoSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    564816 * t ^ 83 - 585648 * t ^ 82 - 13944 * t ^ 41 - 1764 < 0 := by
  have hpow : t ^ 83 ≤ t ^ 82 := by
    rw [show 83 = 82 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 82]
  have h41 := pow_nonneg ht0 41
  have h82 := pow_nonneg ht0 82
  nlinarith

lemma strictAntiOn_capNormFortyTwoSign :
    StrictAntiOn capNormFortyTwoSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyTwoSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyTwoSign t).deriv]
    exact capNormFortyTwoSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyTwoSign_endpoint_neg :
    capNormFortyTwoSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortyTwoSign]

lemma hasDerivAt_capNormFortyTwo {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyTwo
      (2 * t ^ 40 * capNormFortyTwoSign t /
        ((1 + 2 * t ^ 42) ^ 2 * (1 + 2 * t ^ 41) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 42) (84 * t ^ 41) t := by
    convert ((hasDerivAt_pow 42 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 41) (82 * t ^ 40) t := by
    convert ((hasDerivAt_pow 41 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 42 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 41 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (42 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (41 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyTwo
  refine h.congr_deriv ?_
  unfold capNormFortyTwoSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyTwo_Icc :
    StrictAntiOn capNormFortyTwo (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyTwo (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyTwo ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortyTwoSign t < 0 :=
      (strictAntiOn_capNormFortyTwoSign hleft hmem ht.1).trans
        capNormFortyTwoSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 42 := by positivity
    have hB : 0 < 1 + 2 * t ^ 41 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 40) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyTwo_endpoint_le_complementCap :
    capNormFortyTwo (100 / 106 : ℝ) ≤ 29 / 25 := by
  norm_num [capNormFortyTwo]

lemma capNormFortyTwo_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyTwo t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 42 := by positivity
  have hB : 0 < 1 + 2 * t ^ 41 := by positivity
  have hg : capNormFortyTwo t =
      (1 + 84 * t ^ 41 - 82 * t ^ 42) /
        ((1 + 2 * t ^ 42) * (1 + 2 * t ^ 41)) := by
    unfold capNormFortyTwo
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 42 * t - 41 + 2 * t ^ 42 := by
    nlinarith [pow_nonneg ht0 42]
  have hfactor : (1 + 2 * t ^ 42) * (1 + 2 * t ^ 41) -
      (1 + 84 * t ^ 41 - 82 * t ^ 42) =
      2 * t ^ 41 * (42 * t - 41 + 2 * t ^ 42) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 42) * (1 + 2 * t ^ 41) -
      (1 + 84 * t ^ 41 - 82 * t ^ 42) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyTwo_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortyTwo t ≤ 29 / 25 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyTwo_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyTwo_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyTwo_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 29 / 25)


lemma one_le_fortyTwoPos : 1 ≤ fortyTwoPos := by
  norm_num [fortyTwoPos, fortyTwoCap, maximumUpperFortyTwo]

lemma complementCap_le_fortyTwoPos : 29 / 25 ≤ fortyTwoPos := by
  norm_num [fortyTwoPos, fortyTwoCap, maximumUpperFortyTwo]

lemma one_add_negFortyTwo_le_fortyTwoPos : 1 + 17 / 125 ≤ fortyTwoPos := by
  norm_num [fortyTwoPos, fortyTwoCap, maximumUpperFortyTwo]

lemma capNormFortyTwo_le_fortyTwoPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyTwo t ≤ fortyTwoPos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyTwo 0 = 1 := by norm_num [capNormFortyTwo]
      rw [h0]
      exact one_le_fortyTwoPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyTwo_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortyTwo (1 / t) ≤ fFortyTwo r₀ := hmax hmem
      rw [fFortyTwo_inv_eq_capNormFortyTwo htpos] at hle
      have hup' : fFortyTwo r₀ ≤ fortyTwoCap := by simpa [fortyTwoCap] using hup
      dsimp [fortyTwoPos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyTwo_le_complementCap hlarge).trans complementCap_le_fortyTwoPos


lemma power_mean_fortyTwo_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 41 + v ^ 41) ^ 42 ≤ 2 * (u ^ 42 + v ^ 42) ^ 41 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 41, v ^ 41]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (42 : ℝ) / 41) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 41) ^ ((42 : ℝ) / 41) = u ^ 42 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 41) ^ ((42 : ℝ) / 41) = v ^ 42 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 41 + 1 / 2 * v ^ 41
  let B : ℝ := 1 / 2 * u ^ 42 + 1 / 2 * v ^ 42
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((42 : ℝ) / 41) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 41
  have hleft : (A ^ ((42 : ℝ) / 41)) ^ (41 : ℕ) = A ^ (42 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 41 + 1 / 2 * v ^ 41 = (u ^ 41 + v ^ 41) / 2 by ring,
    show 1 / 2 * u ^ 42 + 1 / 2 * v ^ 42 = (u ^ 42 + v ^ 42) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyTwo_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 42 q a =
      42 / (∑ b ∈ t, (q a / q b) ^ 42) -
        41 / (∑ b ∈ t, (q a / q b) ^ 41) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-41 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-42 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 41 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 42 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-41 : ℝ) = ((q b) ^ 41)⁻¹ := by
    rw [show (-41 : ℝ) = -((41 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-42 : ℝ) = ((q b) ^ 42)⁻¹ := by
    rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 41) =
      q a ^ 41 * ∑ b ∈ t, q b ^ (-41 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 41) = ∑ b ∈ t, q a ^ 41 * ((q b) ^ 41)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 41 * ∑ b ∈ t, ((q b) ^ 41)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 41 * ∑ b ∈ t, q b ^ (-41 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 42) =
      q a ^ 42 * ∑ b ∈ t, q b ^ (-42 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 42) = ∑ b ∈ t, q a ^ 42 * ((q b) ^ 42)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 42 * ∑ b ∈ t, ((q b) ^ 42)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 42 * ∑ b ∈ t, q b ^ (-42 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fortyTwo coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyTwo_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 42 q a =
      42 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42) -
        41 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 41) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 41) =
          (q a / q a) ^ 41 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 41) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 41 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 42) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 42) =
          (q a / q a) ^ 42 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 42) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 42 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyTwo_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fortyTwo coefficient on at most three actions is at most
`fortyTwoPos`. -/
lemma menuCoeff_fortyTwo_le_fortyTwoPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 42 q a ≤ fortyTwoPos := by
  classical
  rw [menuCoeff_fortyTwo_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyTwo] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 41) (c := fortyTwoPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyTwo_two hu hv)
      (fun u hu => by simpa [capNormFortyTwo] using capNormFortyTwo_le_fortyTwoPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-41 : ℝ)) / (∑ a ∈ t, q a ^ (-42 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-42 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-42 : ℝ) ≤ q a ^ (-41 : ℝ) := by
    intro a ha
    rw [show (-41 : ℝ) = 1 + (-42) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyTwo_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 42 q a =
      (q a ^ (-42 : ℝ) / (∑ b ∈ t, q b ^ (-42 : ℝ))) *
        (42 - 41 * q a / ((∑ b ∈ t, q b ^ (-41 : ℝ)) /
          (∑ b ∈ t, q b ^ (-42 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-41 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-42 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-41 : ℝ) = q a * q a ^ (-42 : ℝ) := by
    rw [show (-41 : ℝ) = 1 + (-42) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (42/41)^2`. -/
lemma bernoulliFortyTwo_left_identity (x : ℝ) :
    (41 / 42 : ℝ) ^ 83 * ((42 / 41 : ℝ) ^ 2) ^ 42 *
      (1 + 42 * (x / ((42 / 41 : ℝ) ^ 2) - 1)) = 41 * x - 42 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyTwo_right_identity (x : ℝ) :
    (41 / 42 : ℝ) ^ 83 * ((42 / 41 : ℝ) ^ 2) ^ 42 *
      (x / ((42 / 41 : ℝ) ^ 2)) ^ 42 =
    (41 / 42 : ℝ) ^ 83 * x ^ 42 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyTwo_mul_le {x : ℝ} (hx : 42 / 41 ≤ x) :
    x ^ (-42 : ℝ) * (41 * x - 42) ≤ (41 / 42 : ℝ) ^ 83 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-42 : ℝ) = (x ^ (42 : ℕ))⁻¹ := by
    rw [show (-42 : ℝ) = -((42 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (42 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((42 / 41 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((42 / 41 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 42
  have hM : 0 ≤ (41 / 42 : ℝ) ^ 83 * ((42 / 41 : ℝ) ^ 2) ^ 42 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyTwo_left_identity, bernoulliFortyTwo_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyTwo_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 42 q a ≤ (41 / 42) ^ 83 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-41 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-42 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-42 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 42 q a =
      (q a ^ (-42 : ℝ) / Z₁₁) * (42 - 41 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyTwo_eq_ratio ht hq ha
  have hM : 0 ≤ (41 / 42 : ℝ) ^ 83 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 42 q a
  · linarith
  have hcneg : menuCoeff t 42 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-42 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 42 - 41 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-42 : ℝ) / Z₁₁) * (42 - 41 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (42 : ℝ) / 41 < q a / μ := by
    have h1 : 42 < (41 * q a) / μ := by linarith [hbracket]
    have h2 : 42 * μ < 41 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 42 / 41 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-42 : ℝ) = q a₀ ^ (-42 : ℝ) * x ^ (-42 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-42 : ℝ) / Z₁₁ ≤ x ^ (-42 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-42 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 41 * q a / q a₀ - 42 = 41 * x - 42 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-42 : ℝ) / Z₁₁) * (42 - 41 * q a / μ)) =
        (q a ^ (-42 : ℝ) / Z₁₁) * (41 * q a / μ - 42) := by ring
    _ ≤ (q a ^ (-42 : ℝ) / Z₁₁) * (41 * q a / q a₀ - 42) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 41 * q a / μ = 41 * (q a / μ) := by ring
      have h2q0 : 41 * q a / q a₀ = 41 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-42 : ℝ) / Z₁₁) * (41 * x - 42) := by rw [hfactor]
    _ ≤ x ^ (-42 : ℝ) * (41 * x - 42) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (41 / 42) ^ 83 := rpow_neg_fortyTwo_mul_le hx

lemma neg_fortyTwo_constant_le_17_125 : (41 / 42 : ℝ) ^ 83 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyTwo_le_fortyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 42 q a|) ≤ fortyTwoCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyTwoPos - 1 = fortyTwoCap := by
    dsimp [fortyTwoPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 42 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyTwoPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyTwo_le_fortyTwoPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyTwo_le ht hq ha₀ hmin ha).trans
      neg_fortyTwo_constant_le_17_125)
    one_le_fortyTwoPos one_add_negFortyTwo_le_fortyTwoPos

lemma menuMeanBound_fin_three_fortyTwo_fortyTwoCap :
    MenuMeanBound (Fin 3) 3 42 fortyTwoCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyTwo_le_fortyTwoCap ht hcard hq

lemma universalMenuBound_three_fortyTwo_fortyTwoCap :
    UniversalMenuBound 3 42 fortyTwoCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyTwo_le_fortyTwoCap ht hcard hq

lemma sharpMenuConstant_three_fortyTwo_le_fortyTwoCap :
    sharpMenuConstant 3 42 ≤ fortyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyTwo_fortyTwoCap

noncomputable def fortyTwoRationalWitnessValue : ℝ := fFortyTwo maximizerUpperFortyTwo

lemma sum_abs_menuCoeff_fortyTwo_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 42
      (witnessQ maximizerUpperFortyTwo) a|) = fortyTwoRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyTwo_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyTwo] : 106 / 100 ≤ maximizerUpperFortyTwo)]
  rfl

lemma fortyTwoRationalWitnessValue_le_sharpMenuConstant :
    fortyTwoRationalWitnessValue ≤ sharpMenuConstant 3 42 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 42) (c := fortyTwoRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyTwo)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyTwo]) i)
    sum_abs_menuCoeff_fortyTwo_twoLevel_maximizerUpper

lemma fortyTwoWitnessValue_le_fortyTwoRationalWitnessValue :
    fortyTwoWitnessValue ≤ fortyTwoRationalWitnessValue := by
  norm_num [fortyTwoWitnessValue, maximumLowerFortyTwo, fortyTwoRationalWitnessValue,
    fFortyTwo, fFortyTwoNum, fFortyTwoDen, maximizerUpperFortyTwo]

lemma fortyTwoWitnessValue_le_sharpMenuConstant :
    fortyTwoWitnessValue ≤ sharpMenuConstant 3 42 :=
  fortyTwoWitnessValue_le_fortyTwoRationalWitnessValue.trans
    fortyTwoRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyTwo_bracket_fortyTwoCap :
    fortyTwoWitnessValue ≤ sharpMenuConstant 3 42 ∧
      sharpMenuConstant 3 42 ≤ fortyTwoCap :=
  ⟨fortyTwoWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyTwo_le_fortyTwoCap⟩

lemma fortyTwoCap_bracket_width :
    fortyTwoCap - fortyTwoWitnessValue =
      4 / 1000000000000000000000000000000 := by
  norm_num [fortyTwoCap, fortyTwoWitnessValue, maximumUpperFortyTwo, maximumLowerFortyTwo]

lemma fortyTwoCap_eq_explicit :
    fortyTwoCap = 1327280060087861743191993465763 / 1000000000000000000000000000000 := by
  rfl

lemma fortyTwoPos_eq_explicit :
    fortyTwoPos = 2327280060087861743191993465763 / 2000000000000000000000000000000 := by
  norm_num [fortyTwoPos, fortyTwoCap, maximumUpperFortyTwo]

lemma fortyTwoCap_lt_four_thirds : fortyTwoCap < 4 / 3 := by
  norm_num [fortyTwoCap, maximumUpperFortyTwo]

lemma sharpMenuConstant_three_fortyTwo_lt_four_thirds :
    sharpMenuConstant 3 42 < 4 / 3 :=
  sharpMenuConstant_three_fortyTwo_le_fortyTwoCap.trans_lt fortyTwoCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyTwo_explicit :
    MenuMeanBound (Fin 3) 3 42
      (1327280060087861743191993465763 / 1000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyTwo_le_fortyTwoCap (A := Fin 3) ht hcard hq
  norm_num [fortyTwoCap, maximumUpperFortyTwo] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyTwo_bracket_explicit :
    (1327280060087861743191993465759 / 1000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 42 ∧
      sharpMenuConstant 3 42 ≤
        1327280060087861743191993465763 / 1000000000000000000000000000000 := by
  simpa only [fortyTwoWitnessValue, fortyTwoCap, maximumLowerFortyTwo, maximumUpperFortyTwo] using
    sharpMenuConstant_three_fortyTwo_bracket_fortyTwoCap

end SafeAgents.Rough.Cap4.ThreeActionFortyTwoM8Precision30

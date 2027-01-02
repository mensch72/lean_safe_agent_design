import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty-two: two-level scalar classification

The critical point is approximately
`1.052900120601475745515462093366869595055563745337873642070650066586530774306559355486312272141324691`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^54`, strictly below `1/10^53`.  The negative
coefficient bound is certified by `(51/52)^103 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`1327297215767071520576187323592559699923016168475729152/1000000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyTwoNum (r : ℝ) : ℝ :=
  r ^ 103 + 206 * r ^ 52 - 206 * r ^ 51 - 4

noncomputable def fFiftyTwoDen (r : ℝ) : ℝ := (r ^ 52 + 2) * (r ^ 51 + 2)

noncomputable def fFiftyTwo (r : ℝ) : ℝ := fFiftyTwoNum r / fFiftyTwoDen r

noncomputable def critFiftyTwo (r : ℝ) : ℝ :=
  2601 * r ^ 104 - 2704 * r ^ 103 - 412 * r ^ 52 - 10816 * r + 10404

noncomputable def critFiftyTwoDeriv (r : ℝ) : ℝ :=
  270504 * r ^ 103 - 278512 * r ^ 102 - 21424 * r ^ 51 - 10816

noncomputable def capNormFiftyTwo (t : ℝ) : ℝ :=
  52 / (1 + 2 * t ^ 52) - 51 / (1 + 2 * t ^ 51)

lemma menuCoeff_fiftyTwo_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 52 (witnessQ r) a =
      if a = 0 then
        r ^ 51 * (r ^ 52 + 104 * r - 102) / ((r ^ 52 + 2) * (r ^ 51 + 2))
      else
        (-51 * r ^ 52 + 52 * r ^ 51 + 2) / ((r ^ 52 + 2) * (r ^ 51 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyTwoDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFiftyTwoDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 51 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 51).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 51)
  have hlin : (5517 : ℝ) ≤ 270504 * r - 278512 := by linarith
  have hp0 : 0 ≤ r ^ 51 := pow_nonneg hr0 51
  have hp2 : 0 ≤ (r ^ 51) ^ 2 := sq_nonneg _
  have hstep1 : (5517 : ℝ) * (r ^ 51) ^ 2 ≤
      (270504 * r - 278512) * (r ^ 51) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (12 : ℝ) * r ^ 51 ≤ (r ^ 51) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h50 hp0
  have hstep2 : (5517 * 12 : ℝ) * r ^ 51 ≤ (5517 : ℝ) * (r ^ 51) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyTwoDeriv r =
      (270504 * r - 278512) * (r ^ 51) ^ 2 - 21424 * r ^ 51 - 10816 := by
    unfold critFiftyTwoDeriv
    ring
  have hlow : (44780 : ℝ) * r ^ 51 - 10816 ≤ critFiftyTwoDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h50]


lemma fiftyTwo_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -51 * r ^ 52 + 52 * r ^ 51 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 51 :=
    (by norm_num : (12 : ℝ) ≤ (21 / 20 : ℝ) ^ 51).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 51)
  have hlin : (1 : ℝ) ≤ 51 * r - 52 := by linarith
  have hprod : (12 : ℝ) * 1 ≤ r ^ 51 * (51 * r - 52) :=
    mul_le_mul h50 hlin (by norm_num) (pow_nonneg hrpos.le 51)
  have hfactor : -51 * r ^ 52 + 52 * r ^ 51 + 2 =
      2 - r ^ 51 * (51 * r - 52) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyTwoDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyTwoDen r := by
  unfold fFiftyTwoDen
  positivity

lemma fFiftyTwo_inv_eq_capNormFiftyTwo {t : ℝ} (ht : 0 < t) :
    fFiftyTwo (1 / t) = 2 * capNormFiftyTwo t - 1 := by
  unfold fFiftyTwo fFiftyTwoNum fFiftyTwoDen capNormFiftyTwo
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-fiftyTwo absolute coefficient sum is `fFiftyTwo`. -/
lemma sum_abs_menuCoeff_fiftyTwo_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 52
      (witnessQ r) a|) = fFiftyTwo r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 52 + 2) * (r ^ 51 + 2) := by positivity
  have hc0num : 0 < r ^ 51 * (r ^ 52 + 104 * r - 102) := by
    apply mul_pos (pow_pos hrpos 51)
    nlinarith [pow_pos hrpos 52, hr]
  have hc0 : 0 < r ^ 51 * (r ^ 52 + 104 * r - 102) /
      ((r ^ 52 + 2) * (r ^ 51 + 2)) := div_pos hc0num hD
  have hcrnum : -51 * r ^ 52 + 52 * r ^ 51 + 2 < 0 :=
    fiftyTwo_negative_numerator_neg hr
  have hcr : (-(51 * r ^ 52) + 52 * r ^ 51 + 2) /
      ((r ^ 52 + 2) * (r ^ 51 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fiftyTwo_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFiftyTwo fFiftyTwoNum fFiftyTwoDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyTwoNum (r : ℝ) :
    HasDerivAt fFiftyTwoNum (103 * r ^ 102 + 10712 * r ^ 51 - 10506 * r ^ 50) r := by
  unfold fFiftyTwoNum
  convert (((hasDerivAt_pow 103 r).add ((hasDerivAt_pow 52 r).const_mul (206 : ℝ))).sub
    ((hasDerivAt_pow 51 r).const_mul (206 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFiftyTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFiftyTwo
      (-4 * r ^ 50 * critFiftyTwo r / ((r ^ 52 + 2) ^ 2 * (r ^ 51 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyTwoNum (103 * r ^ 102 + 10712 * r ^ 51 - 10506 * r ^ 50) r :=
    hasDerivAt_fFiftyTwoNum r
  have hD : HasDerivAt fFiftyTwoDen
      ((52 * r ^ 51) * (r ^ 51 + 2) + (r ^ 52 + 2) * (51 * r ^ 50)) r := by
    unfold fFiftyTwoDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 52 + 2) (52 * r ^ 51) r := by
      simpa using (hasDerivAt_pow 52 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 51 + 2) (51 * r ^ 50) r := by
      simpa using (hasDerivAt_pow 51 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyTwoDen r ≠ 0 := (fFiftyTwoDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFiftyTwo
  refine h.congr_deriv ?_
  unfold critFiftyTwo fFiftyTwoNum fFiftyTwoDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFiftyTwo (r : ℝ) :
    HasDerivAt critFiftyTwo (critFiftyTwoDeriv r) r := by
  unfold critFiftyTwo critFiftyTwoDeriv
  convert (((((hasDerivAt_pow 104 r).const_mul (2601 : ℝ)).sub
    ((hasDerivAt_pow 103 r).const_mul (2704 : ℝ))).sub
    ((hasDerivAt_pow 52 r).const_mul (412 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (10816 : ℝ))) |>.add_const 10404 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFiftyTwo : StrictMonoOn critFiftyTwo (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFiftyTwo r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFiftyTwo r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFiftyTwoDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFiftyTwo : ℝ :=
  1052900120601475745515462093366869595055563745337873642070650 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFiftyTwo : ℝ :=
  1052900120601475745515462093366869595055563745337873642070651 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFiftyTwo_interval_width :
    maximizerUpperFiftyTwo - maximizerLowerFiftyTwo =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiftyTwo, maximizerLowerFiftyTwo]

lemma maximizerUpperFiftyTwo_lt_53_50 :
    maximizerUpperFiftyTwo < 53 / 50 := by
  norm_num [maximizerUpperFiftyTwo]

lemma critFiftyTwo_lower_neg : critFiftyTwo maximizerLowerFiftyTwo < 0 := by
  norm_num [critFiftyTwo, maximizerLowerFiftyTwo]

lemma critFiftyTwo_upper_pos : 0 < critFiftyTwo maximizerUpperFiftyTwo := by
  norm_num [critFiftyTwo, maximizerUpperFiftyTwo]

lemma exists_critFiftyTwo_root :
    ∃ r ∈ Ioo maximizerLowerFiftyTwo maximizerUpperFiftyTwo, critFiftyTwo r = 0 := by
  have hcont : ContinuousOn critFiftyTwo
      (Icc maximizerLowerFiftyTwo maximizerUpperFiftyTwo) := by
    unfold critFiftyTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiftyTwo maximizerLowerFiftyTwo)
      (critFiftyTwo maximizerUpperFiftyTwo) := by
    constructor
    · exact critFiftyTwo_lower_neg.le
    · exact critFiftyTwo_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFiftyTwo, maximizerUpperFiftyTwo] :
      maximizerLowerFiftyTwo ≤ maximizerUpperFiftyTwo) hcont hzero
  have hrlow : r ≠ maximizerLowerFiftyTwo := by
    intro h
    subst r
    exact (ne_of_lt critFiftyTwo_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFiftyTwo := by
    intro h
    subst r
    exact (ne_of_gt critFiftyTwo_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFiftyTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyTwo r₀ = 0) : critFiftyTwo r < 0 := by
  have hlt := strictMonoOn_critFiftyTwo hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFiftyTwo_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyTwo r₀ = 0) : 0 < critFiftyTwo r := by
  have hlt := strictMonoOn_critFiftyTwo hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFiftyTwo_Ici : ContinuousOn fFiftyTwo (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFiftyTwo (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFiftyTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyTwo r₀ = 0) : 0 < deriv fFiftyTwo r := by
  rw [(hasDerivAt_fFiftyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 50 * critFiftyTwo r := by
    have hpos : 0 < (4 * r ^ 50) * (-critFiftyTwo r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFiftyTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyTwo r₀ = 0) : deriv fFiftyTwo r < 0 := by
  rw [(hasDerivAt_fFiftyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 50 * critFiftyTwo r < 0 := by
    have hpos : 0 < (4 * r ^ 50) * critFiftyTwo r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFiftyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyTwo maximizerUpperFiftyTwo,
      critFiftyTwo r₀ = 0 ∧
      IsMaxOn fFiftyTwo (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyTwo r < fFiftyTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyTwo_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFiftyTwo := by
      norm_num [maximizerLowerFiftyTwo]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFiftyTwo (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFiftyTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFiftyTwo_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFiftyTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFiftyTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFiftyTwo_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (21 / 20 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFiftyTwoNum (r : ℝ) : ℝ :=
  103 * r ^ 52 + 10712 * r - 10506

noncomputable def criticalValueFiftyTwoDen (r : ℝ) : ℝ :=
  103 * r ^ 52 + 104 * r + 102

noncomputable def criticalValueFiftyTwo (r : ℝ) : ℝ :=
  criticalValueFiftyTwoNum r / criticalValueFiftyTwoDen r

lemma criticalValueFiftyTwoDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyTwoDen r := by
  unfold criticalValueFiftyTwoDen
  positivity

lemma fFiftyTwo_eq_criticalValueFiftyTwo_of_critFiftyTwo_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiftyTwo r = 0) : fFiftyTwo r = criticalValueFiftyTwo r := by
  have hD : 0 < fFiftyTwoDen r := fFiftyTwoDen_pos hr
  have hB : 0 < criticalValueFiftyTwoDen r := criticalValueFiftyTwoDen_pos hr.le
  change fFiftyTwoNum r / fFiftyTwoDen r = criticalValueFiftyTwoNum r / criticalValueFiftyTwoDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyTwoNum r * criticalValueFiftyTwoDen r -
      criticalValueFiftyTwoNum r * fFiftyTwoDen r = 4 * critFiftyTwo r := by
    unfold fFiftyTwoNum fFiftyTwoDen criticalValueFiftyTwoNum criticalValueFiftyTwoDen critFiftyTwo
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyTwoNum (r : ℝ) :
    HasDerivAt criticalValueFiftyTwoNum (5356 * r ^ 51 + 10712) r := by
  unfold criticalValueFiftyTwoNum
  convert (((hasDerivAt_pow 52 r).const_mul (103 : ℝ)).add
    ((hasDerivAt_id r).const_mul (10712 : ℝ))) |>.sub_const 10506 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyTwoDen (r : ℝ) :
    HasDerivAt criticalValueFiftyTwoDen (5356 * r ^ 51 + 104) r := by
  unfold criticalValueFiftyTwoDen
  convert (((hasDerivAt_pow 52 r).const_mul (103 : ℝ)).add
    ((hasDerivAt_id r).const_mul (104 : ℝ))) |>.add_const 102 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyTwo {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFiftyTwo
      (1092624 * (-51 * r ^ 52 + 52 * r ^ 51 + 2) / (criticalValueFiftyTwoDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyTwoNum (5356 * r ^ 51 + 10712) r :=
    hasDerivAt_criticalValueFiftyTwoNum r
  have hD : HasDerivAt criticalValueFiftyTwoDen (5356 * r ^ 51 + 104) r :=
    hasDerivAt_criticalValueFiftyTwoDen r
  have hne : criticalValueFiftyTwoDen r ≠ 0 := (criticalValueFiftyTwoDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFiftyTwo
  refine h.congr_deriv ?_
  have hB : 0 < 103 * r ^ 52 + 104 * r + 102 := by positivity
  unfold criticalValueFiftyTwoNum criticalValueFiftyTwoDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFiftyTwo :
    StrictAntiOn criticalValueFiftyTwo (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFiftyTwo (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFiftyTwo hr0).deriv]
    have hnum : 1092624 * (-51 * r ^ 52 + 52 * r ^ 51 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fiftyTwo_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyTwoDen_pos hr0))


noncomputable def maximumLowerFiftyTwo : ℝ :=
  1327297215767071520576187323592559699923016168475729151 / 1000000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFiftyTwo : ℝ :=
  1327297215767071520576187323592559699923016168475729152 / 1000000000000000000000000000000000000000000000000000000
noncomputable def fiftyTwoWitnessValue : ℝ :=
  1327297215767071520576187323592559699923016168475729151 / 1000000000000000000000000000000000000000000000000000000
noncomputable def fiftyTwoCap : ℝ := maximumUpperFiftyTwo
noncomputable def fiftyTwoPos : ℝ := (fiftyTwoCap + 1) / 2

lemma maximumLowerFiftyTwo_le_criticalValueFiftyTwo_upper :
    maximumLowerFiftyTwo ≤ criticalValueFiftyTwo maximizerUpperFiftyTwo := by
  norm_num [maximumLowerFiftyTwo, criticalValueFiftyTwo, criticalValueFiftyTwoNum,
    criticalValueFiftyTwoDen, maximizerUpperFiftyTwo]

lemma criticalValueFiftyTwo_lower_le_maximumUpperFiftyTwo :
    criticalValueFiftyTwo maximizerLowerFiftyTwo ≤ maximumUpperFiftyTwo := by
  norm_num [maximumUpperFiftyTwo, criticalValueFiftyTwo, criticalValueFiftyTwoNum,
    criticalValueFiftyTwoDen, maximizerLowerFiftyTwo]

lemma fFiftyTwo_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFiftyTwo maximizerUpperFiftyTwo)
    (hroot : critFiftyTwo r₀ = 0) :
    maximumLowerFiftyTwo ≤ fFiftyTwo r₀ ∧ fFiftyTwo r₀ ≤ maximumUpperFiftyTwo := by
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyTwo := by
    norm_num [maximizerLowerFiftyTwo]
  have hUdom : 21 / 20 ≤ maximizerUpperFiftyTwo := by
    norm_num [maximizerUpperFiftyTwo]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFiftyTwo_eq_criticalValueFiftyTwo_of_critFiftyTwo_eq_zero hrpos hroot
  have hlower : criticalValueFiftyTwo maximizerUpperFiftyTwo ≤ fFiftyTwo r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyTwo hrdom hUdom hr₀.2).le
  have hupper : fFiftyTwo r₀ ≤ criticalValueFiftyTwo maximizerLowerFiftyTwo := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyTwo hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFiftyTwo_le_criticalValueFiftyTwo_upper.trans hlower,
    hupper.trans criticalValueFiftyTwo_lower_le_maximumUpperFiftyTwo⟩

theorem exists_twoLevelFiftyTwo_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyTwo maximizerUpperFiftyTwo,
      critFiftyTwo r₀ = 0 ∧
      IsMaxOn fFiftyTwo (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFiftyTwo r < fFiftyTwo r₀) ∧
      maximumLowerFiftyTwo ≤ fFiftyTwo r₀ ∧ fFiftyTwo r₀ ≤ maximumUpperFiftyTwo := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFiftyTwo_unique_maximizer
  have hbounds := fFiftyTwo_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFiftyTwo_value_width :
    maximumUpperFiftyTwo - maximumLowerFiftyTwo =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFiftyTwo, maximumLowerFiftyTwo]

lemma fFiftyTwo_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFiftyTwo r ≤ sharpMenuConstant 3 52 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 52) (c := fFiftyTwo r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fiftyTwo_twoLevel_of_cutoff_le hr)

lemma maximumLowerFiftyTwo_le_sharpMenuConstant :
    maximumLowerFiftyTwo ≤ sharpMenuConstant 3 52 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyTwo_root
  have hLdom : 21 / 20 ≤ maximizerLowerFiftyTwo := by
    norm_num [maximizerLowerFiftyTwo]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFiftyTwo_maximizer_value_bounds hr₀ hroot).1.trans
    (fFiftyTwo_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftyTwoSign (t : ℝ) : ℝ :=
  10404 * t ^ 104 - 10816 * t ^ 103 - 412 * t ^ 52 - 2704 * t + 2601

lemma hasDerivAt_capNormFiftyTwoSign (t : ℝ) :
    HasDerivAt capNormFiftyTwoSign
      (1082016 * t ^ 103 - 1114048 * t ^ 102 - 21424 * t ^ 51 - 2704) t := by
  unfold capNormFiftyTwoSign
  convert (((((hasDerivAt_pow 104 t).const_mul (10404 : ℝ)).sub
    ((hasDerivAt_pow 103 t).const_mul (10816 : ℝ))).sub
    ((hasDerivAt_pow 52 t).const_mul (412 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2704 : ℝ))) |>.add_const 2601 using 1 <;>
    norm_num <;> ring

lemma capNormFiftyTwoSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1082016 * t ^ 103 - 1114048 * t ^ 102 - 21424 * t ^ 51 - 2704 < 0 := by
  have hpow : t ^ 103 ≤ t ^ 102 := by
    rw [show 103 = 102 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 102]
  have h50 := pow_nonneg ht0 51
  have h100 := pow_nonneg ht0 102
  nlinarith

lemma strictAntiOn_capNormFiftyTwoSign :
    StrictAntiOn capNormFiftyTwoSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyTwoSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftyTwoSign t).deriv]
    exact capNormFiftyTwoSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftyTwoSign_endpoint_neg :
    capNormFiftyTwoSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFiftyTwoSign]

lemma hasDerivAt_capNormFiftyTwo {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFiftyTwo
      (2 * t ^ 50 * capNormFiftyTwoSign t /
        ((1 + 2 * t ^ 52) ^ 2 * (1 + 2 * t ^ 51) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 52) (104 * t ^ 51) t := by
    convert ((hasDerivAt_pow 52 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 51) (102 * t ^ 50) t := by
    convert ((hasDerivAt_pow 51 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 52 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 51 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (52 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (51 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFiftyTwo
  refine h.congr_deriv ?_
  unfold capNormFiftyTwoSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFiftyTwo_Icc :
    StrictAntiOn capNormFiftyTwo (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyTwo (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFiftyTwo ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFiftyTwoSign t < 0 :=
      (strictAntiOn_capNormFiftyTwoSign hleft hmem ht.1).trans
        capNormFiftyTwoSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 52 := by positivity
    have hB : 0 < 1 + 2 * t ^ 51 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 50) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFiftyTwo_endpoint_le_complementCap :
    capNormFiftyTwo (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFiftyTwo]

lemma capNormFiftyTwo_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFiftyTwo t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 52 := by positivity
  have hB : 0 < 1 + 2 * t ^ 51 := by positivity
  have hg : capNormFiftyTwo t =
      (1 + 104 * t ^ 51 - 102 * t ^ 52) /
        ((1 + 2 * t ^ 52) * (1 + 2 * t ^ 51)) := by
    unfold capNormFiftyTwo
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 52 + 52 * t - 51 := by
    nlinarith [pow_nonneg ht0 52]
  have hfactor : (1 + 2 * t ^ 52) * (1 + 2 * t ^ 51) -
      (1 + 104 * t ^ 51 - 102 * t ^ 52) =
      2 * t ^ 51 * (2 * t ^ 52 + 52 * t - 51) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 52) * (1 + 2 * t ^ 51) -
      (1 + 104 * t ^ 51 - 102 * t ^ 52) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFiftyTwo_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFiftyTwo t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFiftyTwo_Icc.antitoneOn hleft hmem ht).trans
      capNormFiftyTwo_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFiftyTwo_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyTwoPos : 1 ≤ fiftyTwoPos := by
  norm_num [fiftyTwoPos, fiftyTwoCap, maximumUpperFiftyTwo]

lemma complementCap_le_fiftyTwoPos : 2909 / 2500 ≤ fiftyTwoPos := by
  norm_num [fiftyTwoPos, fiftyTwoCap, maximumUpperFiftyTwo]

lemma one_add_negFiftyTwo_le_fiftyTwoPos : 1 + 17 / 125 ≤ fiftyTwoPos := by
  norm_num [fiftyTwoPos, fiftyTwoCap, maximumUpperFiftyTwo]

lemma capNormFiftyTwo_le_fiftyTwoPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFiftyTwo t ≤ fiftyTwoPos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFiftyTwo 0 = 1 := by norm_num [capNormFiftyTwo]
      rw [h0]
      exact one_le_fiftyTwoPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFiftyTwo_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFiftyTwo (1 / t) ≤ fFiftyTwo r₀ := hmax hmem
      rw [fFiftyTwo_inv_eq_capNormFiftyTwo htpos] at hle
      have hup' : fFiftyTwo r₀ ≤ fiftyTwoCap := by simpa [fiftyTwoCap] using hup
      dsimp [fiftyTwoPos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFiftyTwo_le_complementCap hlarge).trans complementCap_le_fiftyTwoPos


lemma power_mean_fiftyTwo_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 51 + v ^ 51) ^ 52 ≤ 2 * (u ^ 52 + v ^ 52) ^ 51 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 51, v ^ 51]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (52 : ℝ) / 51) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 51) ^ ((52 : ℝ) / 51) = u ^ 52 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 51) ^ ((52 : ℝ) / 51) = v ^ 52 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 51 + 1 / 2 * v ^ 51
  let B : ℝ := 1 / 2 * u ^ 52 + 1 / 2 * v ^ 52
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((52 : ℝ) / 51) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 51
  have hleft : (A ^ ((52 : ℝ) / 51)) ^ (51 : ℕ) = A ^ (52 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 51 + 1 / 2 * v ^ 51 = (u ^ 51 + v ^ 51) / 2 by ring,
    show 1 / 2 * u ^ 52 + 1 / 2 * v ^ 52 = (u ^ 52 + v ^ 52) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fiftyTwo_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 52 q a =
      52 / (∑ b ∈ t, (q a / q b) ^ 52) -
        51 / (∑ b ∈ t, (q a / q b) ^ 51) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-51 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-52 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 51 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 52 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-51 : ℝ) = ((q b) ^ 51)⁻¹ := by
    rw [show (-51 : ℝ) = -((51 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-52 : ℝ) = ((q b) ^ 52)⁻¹ := by
    rw [show (-52 : ℝ) = -((52 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 51) =
      q a ^ 51 * ∑ b ∈ t, q b ^ (-51 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 51) = ∑ b ∈ t, q a ^ 51 * ((q b) ^ 51)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 51 * ∑ b ∈ t, ((q b) ^ 51)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 51 * ∑ b ∈ t, q b ^ (-51 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 52) =
      q a ^ 52 * ∑ b ∈ t, q b ^ (-52 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 52) = ∑ b ∈ t, q a ^ 52 * ((q b) ^ 52)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 52 * ∑ b ∈ t, ((q b) ^ 52)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 52 * ∑ b ∈ t, q b ^ (-52 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fiftyTwo coefficient using only the other entries' ratios. -/
lemma menuCoeff_fiftyTwo_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 52 q a =
      52 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52) -
        51 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 51) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 51) =
          (q a / q a) ^ 51 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 51) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 51 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 52) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 52) =
          (q a / q a) ^ 52 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 52) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 52 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fiftyTwo_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fiftyTwo coefficient on at most three actions is at most
`fiftyTwoPos`. -/
lemma menuCoeff_fiftyTwo_le_fiftyTwoPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 52 q a ≤ fiftyTwoPos := by
  classical
  rw [menuCoeff_fiftyTwo_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFiftyTwo] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 51) (c := fiftyTwoPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fiftyTwo_two hu hv)
      (fun u hu => by simpa [capNormFiftyTwo] using capNormFiftyTwo_le_fiftyTwoPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-51 : ℝ)) / (∑ a ∈ t, q a ^ (-52 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-52 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-52 : ℝ) ≤ q a ^ (-51 : ℝ) := by
    intro a ha
    rw [show (-51 : ℝ) = 1 + (-52) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fiftyTwo_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 52 q a =
      (q a ^ (-52 : ℝ) / (∑ b ∈ t, q b ^ (-52 : ℝ))) *
        (52 - 51 * q a / ((∑ b ∈ t, q b ^ (-51 : ℝ)) /
          (∑ b ∈ t, q b ^ (-52 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-51 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-52 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-51 : ℝ) = q a * q a ^ (-52 : ℝ) := by
    rw [show (-51 : ℝ) = 1 + (-52) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (52/51)^2`. -/
lemma bernoulliFiftyTwo_left_identity (x : ℝ) :
    (51 / 52 : ℝ) ^ 103 * ((52 / 51 : ℝ) ^ 2) ^ 52 *
      (1 + 52 * (x / ((52 / 51 : ℝ) ^ 2) - 1)) = 51 * x - 52 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFiftyTwo_right_identity (x : ℝ) :
    (51 / 52 : ℝ) ^ 103 * ((52 / 51 : ℝ) ^ 2) ^ 52 *
      (x / ((52 / 51 : ℝ) ^ 2)) ^ 52 =
    (51 / 52 : ℝ) ^ 103 * x ^ 52 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fiftyTwo_mul_le {x : ℝ} (hx : 52 / 51 ≤ x) :
    x ^ (-52 : ℝ) * (51 * x - 52) ≤ (51 / 52 : ℝ) ^ 103 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-52 : ℝ) = (x ^ (52 : ℕ))⁻¹ := by
    rw [show (-52 : ℝ) = -((52 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (52 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((52 / 51 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((52 / 51 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 52
  have hM : 0 ≤ (51 / 52 : ℝ) ^ 103 * ((52 / 51 : ℝ) ^ 2) ^ 52 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFiftyTwo_left_identity, bernoulliFiftyTwo_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fiftyTwo_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 52 q a ≤ (51 / 52) ^ 103 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-51 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-52 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-52 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 52 q a =
      (q a ^ (-52 : ℝ) / Z₁₁) * (52 - 51 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fiftyTwo_eq_ratio ht hq ha
  have hM : 0 ≤ (51 / 52 : ℝ) ^ 103 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 52 q a
  · linarith
  have hcneg : menuCoeff t 52 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-52 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 52 - 51 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-52 : ℝ) / Z₁₁) * (52 - 51 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (52 : ℝ) / 51 < q a / μ := by
    have h1 : 52 < (51 * q a) / μ := by linarith [hbracket]
    have h2 : 52 * μ < 51 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 52 / 51 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-52 : ℝ) = q a₀ ^ (-52 : ℝ) * x ^ (-52 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-52 : ℝ) / Z₁₁ ≤ x ^ (-52 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-52 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 51 * q a / q a₀ - 52 = 51 * x - 52 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-52 : ℝ) / Z₁₁) * (52 - 51 * q a / μ)) =
        (q a ^ (-52 : ℝ) / Z₁₁) * (51 * q a / μ - 52) := by ring
    _ ≤ (q a ^ (-52 : ℝ) / Z₁₁) * (51 * q a / q a₀ - 52) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 51 * q a / μ = 51 * (q a / μ) := by ring
      have h2q0 : 51 * q a / q a₀ = 51 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-52 : ℝ) / Z₁₁) * (51 * x - 52) := by rw [hfactor]
    _ ≤ x ^ (-52 : ℝ) * (51 * x - 52) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (51 / 52) ^ 103 := rpow_neg_fiftyTwo_mul_le hx

lemma neg_fiftyTwo_constant_le_17_125 : (51 / 52 : ℝ) ^ 103 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fiftyTwo_le_fiftyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 52 q a|) ≤ fiftyTwoCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyTwoPos - 1 = fiftyTwoCap := by
    dsimp [fiftyTwoPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 52 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyTwoPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fiftyTwo_le_fiftyTwoPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fiftyTwo_le ht hq ha₀ hmin ha).trans
      neg_fiftyTwo_constant_le_17_125)
    one_le_fiftyTwoPos one_add_negFiftyTwo_le_fiftyTwoPos

lemma menuMeanBound_fin_three_fiftyTwo_fiftyTwoCap :
    MenuMeanBound (Fin 3) 3 52 fiftyTwoCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyTwo_le_fiftyTwoCap ht hcard hq

lemma universalMenuBound_three_fiftyTwo_fiftyTwoCap :
    UniversalMenuBound 3 52 fiftyTwoCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyTwo_le_fiftyTwoCap ht hcard hq

lemma sharpMenuConstant_three_fiftyTwo_le_fiftyTwoCap :
    sharpMenuConstant 3 52 ≤ fiftyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fiftyTwo_fiftyTwoCap

noncomputable def fiftyTwoRationalWitnessValue : ℝ := fFiftyTwo maximizerUpperFiftyTwo

lemma sum_abs_menuCoeff_fiftyTwo_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 52
      (witnessQ maximizerUpperFiftyTwo) a|) = fiftyTwoRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fiftyTwo_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFiftyTwo] : 21 / 20 ≤ maximizerUpperFiftyTwo)]
  rfl

lemma fiftyTwoRationalWitnessValue_le_sharpMenuConstant :
    fiftyTwoRationalWitnessValue ≤ sharpMenuConstant 3 52 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 52) (c := fiftyTwoRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFiftyTwo)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFiftyTwo]) i)
    sum_abs_menuCoeff_fiftyTwo_twoLevel_maximizerUpper

lemma fiftyTwoWitnessValue_le_fiftyTwoRationalWitnessValue :
    fiftyTwoWitnessValue ≤ fiftyTwoRationalWitnessValue := by
  norm_num [fiftyTwoWitnessValue, maximumLowerFiftyTwo, fiftyTwoRationalWitnessValue,
    fFiftyTwo, fFiftyTwoNum, fFiftyTwoDen, maximizerUpperFiftyTwo]

lemma fiftyTwoWitnessValue_le_sharpMenuConstant :
    fiftyTwoWitnessValue ≤ sharpMenuConstant 3 52 :=
  fiftyTwoWitnessValue_le_fiftyTwoRationalWitnessValue.trans
    fiftyTwoRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fiftyTwo_bracket_fiftyTwoCap :
    fiftyTwoWitnessValue ≤ sharpMenuConstant 3 52 ∧
      sharpMenuConstant 3 52 ≤ fiftyTwoCap :=
  ⟨fiftyTwoWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fiftyTwo_le_fiftyTwoCap⟩

lemma fiftyTwoCap_bracket_width :
    fiftyTwoCap - fiftyTwoWitnessValue =
      1 / 1000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyTwoCap, fiftyTwoWitnessValue, maximumUpperFiftyTwo, maximumLowerFiftyTwo]

lemma fiftyTwoCap_bracket_width_lt :
    fiftyTwoCap - fiftyTwoWitnessValue <
      1 / 100000000000000000000000000000000000000000000000000000 := by
  rw [fiftyTwoCap_bracket_width]
  norm_num

lemma fiftyTwoCap_eq_explicit :
    fiftyTwoCap = 1327297215767071520576187323592559699923016168475729152 / 1000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyTwoPos_eq_explicit :
    fiftyTwoPos = 2327297215767071520576187323592559699923016168475729152 / 2000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyTwoPos, fiftyTwoCap, maximumUpperFiftyTwo]

lemma fiftyTwoCap_lt_four_thirds : fiftyTwoCap < 4 / 3 := by
  norm_num [fiftyTwoCap, maximumUpperFiftyTwo]

lemma sharpMenuConstant_three_fiftyTwo_lt_four_thirds :
    sharpMenuConstant 3 52 < 4 / 3 :=
  sharpMenuConstant_three_fiftyTwo_le_fiftyTwoCap.trans_lt fiftyTwoCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fiftyTwo_explicit :
    MenuMeanBound (Fin 3) 3 52
      (1327297215767071520576187323592559699923016168475729152 / 1000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fiftyTwo_le_fiftyTwoCap (A := Fin 3) ht hcard hq
  norm_num [fiftyTwoCap, maximumUpperFiftyTwo] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fiftyTwo_bracket_explicit :
    (1327297215767071520576187323592559699923016168475729151 / 1000000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 52 ∧
      sharpMenuConstant 3 52 ≤
        1327297215767071520576187323592559699923016168475729152 / 1000000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyTwoWitnessValue, fiftyTwoCap, maximumLowerFiftyTwo, maximumUpperFiftyTwo] using
    sharpMenuConstant_three_fiftyTwo_bracket_fiftyTwoCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyTwoM1

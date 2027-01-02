import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-seven: two-level scalar classification

The critical point is approximately
`1.0587528079677467797709045785742960389313902106623313078986025349`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the
packaged rational bracket has width `1/10^40`.  The negative coefficient
bound is certified by `(46/47)^93 ≤ 17/125`.  Outside the classified
region the normalized coefficient is at most `2909/2500`.  The explicit
cap is
`13272900161097810494174686371142599179190/10000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortySevenNum (r : ℝ) : ℝ :=
  r ^ 93 + 186 * r ^ 47 - 186 * r ^ 46 - 4

noncomputable def fFortySevenDen (r : ℝ) : ℝ := (r ^ 47 + 2) * (r ^ 46 + 2)

noncomputable def fFortySeven (r : ℝ) : ℝ := fFortySevenNum r / fFortySevenDen r

noncomputable def critFortySeven (r : ℝ) : ℝ :=
  2116 * r ^ 94 - 2209 * r ^ 93 - 372 * r ^ 47 - 8836 * r + 8464

noncomputable def critFortySevenDeriv (r : ℝ) : ℝ :=
  198904 * r ^ 93 - 205437 * r ^ 92 - 17484 * r ^ 46 - 8836

noncomputable def capNormFortySeven (t : ℝ) : ℝ :=
  47 / (1 + 2 * t ^ 47) - 46 / (1 + 2 * t ^ 46)

lemma menuCoeff_fortySeven_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 47 (witnessQ r) a =
      if a = 0 then
        r ^ 46 * (r ^ 47 + 94 * r - 92) / ((r ^ 47 + 2) * (r ^ 46 + 2))
      else
        (-46 * r ^ 47 + 47 * r ^ 46 + 2) / ((r ^ 47 + 2) * (r ^ 46 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortySevenDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFortySevenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h46 : (9 : ℝ) ≤ r ^ 46 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 46).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 46)
  have hlin : (3400 : ℝ) ≤ 198904 * r - 205437 := by linarith
  have hp0 : 0 ≤ r ^ 46 := pow_nonneg hr0 46
  have hp2 : 0 ≤ (r ^ 46) ^ 2 := sq_nonneg _
  have hstep1 : (3400 : ℝ) * (r ^ 46) ^ 2 ≤
      (198904 * r - 205437) * (r ^ 46) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (9 : ℝ) * r ^ 46 ≤ (r ^ 46) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h46 hp0
  have hstep2 : (3400 * 9 : ℝ) * r ^ 46 ≤ (3400 : ℝ) * (r ^ 46) ^ 2 := by
    nlinarith [hsq]
  have hed : critFortySevenDeriv r =
      (198904 * r - 205437) * (r ^ 46) ^ 2 - 17484 * r ^ 46 - 8836 := by
    unfold critFortySevenDeriv
    ring
  have hlow : (13116 : ℝ) * r ^ 46 - 8836 ≤ critFortySevenDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h46]


lemma fortySeven_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -46 * r ^ 47 + 47 * r ^ 46 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h46 : (9 : ℝ) ≤ r ^ 46 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 46).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 46)
  have hlin : (1 : ℝ) ≤ 46 * r - 47 := by linarith
  have hprod : (9 : ℝ) * 1 ≤ r ^ 46 * (46 * r - 47) :=
    mul_le_mul h46 hlin (by norm_num) (pow_nonneg hrpos.le 46)
  have hfactor : -46 * r ^ 47 + 47 * r ^ 46 + 2 =
      2 - r ^ 46 * (46 * r - 47) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortySevenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortySevenDen r := by
  unfold fFortySevenDen
  positivity

lemma fFortySeven_inv_eq_capNormFortySeven {t : ℝ} (ht : 0 < t) :
    fFortySeven (1 / t) = 2 * capNormFortySeven t - 1 := by
  unfold fFortySeven fFortySevenNum fFortySevenDen capNormFortySeven
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-forty-seven absolute coefficient sum is `fFortySeven`. -/
lemma sum_abs_menuCoeff_fortySeven_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 47
      (witnessQ r) a|) = fFortySeven r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 47 + 2) * (r ^ 46 + 2) := by positivity
  have hc0num : 0 < r ^ 46 * (r ^ 47 + 94 * r - 92) := by
    apply mul_pos (pow_pos hrpos 46)
    nlinarith [pow_pos hrpos 47, hr]
  have hc0 : 0 < r ^ 46 * (r ^ 47 + 94 * r - 92) /
      ((r ^ 47 + 2) * (r ^ 46 + 2)) := div_pos hc0num hD
  have hcrnum : -46 * r ^ 47 + 47 * r ^ 46 + 2 < 0 :=
    fortySeven_negative_numerator_neg hr
  have hcr : (-(46 * r ^ 47) + 47 * r ^ 46 + 2) /
      ((r ^ 47 + 2) * (r ^ 46 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortySeven_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortySeven fFortySevenNum fFortySevenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortySevenNum (r : ℝ) :
    HasDerivAt fFortySevenNum (93 * r ^ 92 + 8742 * r ^ 46 - 8556 * r ^ 45) r := by
  unfold fFortySevenNum
  convert (((hasDerivAt_pow 93 r).add ((hasDerivAt_pow 47 r).const_mul (186 : ℝ))).sub
    ((hasDerivAt_pow 46 r).const_mul (186 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortySeven {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortySeven
      (-4 * r ^ 45 * critFortySeven r / ((r ^ 47 + 2) ^ 2 * (r ^ 46 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortySevenNum (93 * r ^ 92 + 8742 * r ^ 46 - 8556 * r ^ 45) r :=
    hasDerivAt_fFortySevenNum r
  have hD : HasDerivAt fFortySevenDen
      ((47 * r ^ 46) * (r ^ 46 + 2) + (r ^ 47 + 2) * (46 * r ^ 45)) r := by
    unfold fFortySevenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 47 + 2) (47 * r ^ 46) r := by
      simpa using (hasDerivAt_pow 47 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 46 + 2) (46 * r ^ 45) r := by
      simpa using (hasDerivAt_pow 46 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortySevenDen r ≠ 0 := (fFortySevenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortySeven
  refine h.congr_deriv ?_
  unfold critFortySeven fFortySevenNum fFortySevenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortySeven (r : ℝ) :
    HasDerivAt critFortySeven (critFortySevenDeriv r) r := by
  unfold critFortySeven critFortySevenDeriv
  convert (((((hasDerivAt_pow 94 r).const_mul (2116 : ℝ)).sub
    ((hasDerivAt_pow 93 r).const_mul (2209 : ℝ))).sub
    ((hasDerivAt_pow 47 r).const_mul (372 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (8836 : ℝ))) |>.add_const 8464 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortySeven : StrictMonoOn critFortySeven (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortySeven r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortySeven r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFortySevenDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortySeven : ℝ :=
  1058752807967746779770904578574296038931390210662331307898602 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortySeven : ℝ :=
  1058752807967746779770904578574296038931390210662331307898603 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortySeven_interval_width :
    maximizerUpperFortySeven - maximizerLowerFortySeven =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortySeven, maximizerLowerFortySeven]

lemma critFortySeven_lower_neg : critFortySeven maximizerLowerFortySeven < 0 := by
  norm_num [critFortySeven, maximizerLowerFortySeven]

lemma critFortySeven_upper_pos : 0 < critFortySeven maximizerUpperFortySeven := by
  norm_num [critFortySeven, maximizerUpperFortySeven]

lemma exists_critFortySeven_root :
    ∃ r ∈ Ioo maximizerLowerFortySeven maximizerUpperFortySeven, critFortySeven r = 0 := by
  have hcont : ContinuousOn critFortySeven
      (Icc maximizerLowerFortySeven maximizerUpperFortySeven) := by
    unfold critFortySeven
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortySeven maximizerLowerFortySeven)
      (critFortySeven maximizerUpperFortySeven) := by
    constructor
    · exact critFortySeven_lower_neg.le
    · exact critFortySeven_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortySeven, maximizerUpperFortySeven] :
      maximizerLowerFortySeven ≤ maximizerUpperFortySeven) hcont hzero
  have hrlow : r ≠ maximizerLowerFortySeven := by
    intro h
    subst r
    exact (ne_of_lt critFortySeven_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortySeven := by
    intro h
    subst r
    exact (ne_of_gt critFortySeven_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortySeven_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortySeven r₀ = 0) : critFortySeven r < 0 := by
  have hlt := strictMonoOn_critFortySeven hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortySeven_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortySeven r₀ = 0) : 0 < critFortySeven r := by
  have hlt := strictMonoOn_critFortySeven hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortySeven_Ici : ContinuousOn fFortySeven (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFortySeven (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortySeven_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortySeven r₀ = 0) : 0 < deriv fFortySeven r := by
  rw [(hasDerivAt_fFortySeven (by linarith : 0 < r)).deriv]
  have hcrit := critFortySeven_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 45 * critFortySeven r := by
    have hpos : 0 < (4 * r ^ 45) * (-critFortySeven r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortySeven_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortySeven r₀ = 0) : deriv fFortySeven r < 0 := by
  rw [(hasDerivAt_fFortySeven (by linarith : 0 < r)).deriv]
  have hcrit := critFortySeven_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 45 * critFortySeven r < 0 := by
    have hpos : 0 < (4 * r ^ 45) * critFortySeven r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortySeven maximizerUpperFortySeven,
      critFortySeven r₀ = 0 ∧
      IsMaxOn fFortySeven (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortySeven r < fFortySeven r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortySeven_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFortySeven := by
      norm_num [maximizerLowerFortySeven]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortySeven (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFortySeven_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortySeven_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortySeven (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortySeven_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortySeven_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortySevenNum (r : ℝ) : ℝ :=
  93 * r ^ 47 + 8742 * r - 8556

noncomputable def criticalValueFortySevenDen (r : ℝ) : ℝ :=
  93 * r ^ 47 + 94 * r + 92

noncomputable def criticalValueFortySeven (r : ℝ) : ℝ :=
  criticalValueFortySevenNum r / criticalValueFortySevenDen r

lemma criticalValueFortySevenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortySevenDen r := by
  unfold criticalValueFortySevenDen
  positivity

lemma fFortySeven_eq_criticalValueFortySeven_of_critFortySeven_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortySeven r = 0) : fFortySeven r = criticalValueFortySeven r := by
  have hD : 0 < fFortySevenDen r := fFortySevenDen_pos hr
  have hB : 0 < criticalValueFortySevenDen r := criticalValueFortySevenDen_pos hr.le
  change fFortySevenNum r / fFortySevenDen r = criticalValueFortySevenNum r / criticalValueFortySevenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortySevenNum r * criticalValueFortySevenDen r -
      criticalValueFortySevenNum r * fFortySevenDen r = 4 * critFortySeven r := by
    unfold fFortySevenNum fFortySevenDen criticalValueFortySevenNum criticalValueFortySevenDen critFortySeven
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortySevenNum (r : ℝ) :
    HasDerivAt criticalValueFortySevenNum (4371 * r ^ 46 + 8742) r := by
  unfold criticalValueFortySevenNum
  convert (((hasDerivAt_pow 47 r).const_mul (93 : ℝ)).add
    ((hasDerivAt_id r).const_mul (8742 : ℝ))) |>.sub_const 8556 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortySevenDen (r : ℝ) :
    HasDerivAt criticalValueFortySevenDen (4371 * r ^ 46 + 94) r := by
  unfold criticalValueFortySevenDen
  convert (((hasDerivAt_pow 47 r).const_mul (93 : ℝ)).add
    ((hasDerivAt_id r).const_mul (94 : ℝ))) |>.add_const 92 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortySeven {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortySeven
      (804264 * (-46 * r ^ 47 + 47 * r ^ 46 + 2) / (criticalValueFortySevenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortySevenNum (4371 * r ^ 46 + 8742) r :=
    hasDerivAt_criticalValueFortySevenNum r
  have hD : HasDerivAt criticalValueFortySevenDen (4371 * r ^ 46 + 94) r :=
    hasDerivAt_criticalValueFortySevenDen r
  have hne : criticalValueFortySevenDen r ≠ 0 := (criticalValueFortySevenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortySeven
  refine h.congr_deriv ?_
  have hB : 0 < 93 * r ^ 47 + 94 * r + 92 := by positivity
  unfold criticalValueFortySevenNum criticalValueFortySevenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortySeven :
    StrictAntiOn criticalValueFortySeven (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFortySeven (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortySeven hr0).deriv]
    have hnum : 804264 * (-46 * r ^ 47 + 47 * r ^ 46 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortySeven_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortySevenDen_pos hr0))


noncomputable def maximumLowerFortySeven : ℝ :=
  13272900161097810494174686371142599179189 / 10000000000000000000000000000000000000000
noncomputable def maximumUpperFortySeven : ℝ :=
  13272900161097810494174686371142599179190 / 10000000000000000000000000000000000000000
noncomputable def fortySevenWitnessValue : ℝ :=
  13272900161097810494174686371142599179189 / 10000000000000000000000000000000000000000
noncomputable def fortySevenCap : ℝ := maximumUpperFortySeven
noncomputable def fortySevenPos : ℝ := (fortySevenCap + 1) / 2

lemma maximumLowerFortySeven_le_criticalValueFortySeven_upper :
    maximumLowerFortySeven ≤ criticalValueFortySeven maximizerUpperFortySeven := by
  norm_num [maximumLowerFortySeven, criticalValueFortySeven, criticalValueFortySevenNum,
    criticalValueFortySevenDen, maximizerUpperFortySeven]

lemma criticalValueFortySeven_lower_le_maximumUpperFortySeven :
    criticalValueFortySeven maximizerLowerFortySeven ≤ maximumUpperFortySeven := by
  norm_num [maximumUpperFortySeven, criticalValueFortySeven, criticalValueFortySevenNum,
    criticalValueFortySevenDen, maximizerLowerFortySeven]

lemma fFortySeven_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortySeven maximizerUpperFortySeven)
    (hroot : critFortySeven r₀ = 0) :
    maximumLowerFortySeven ≤ fFortySeven r₀ ∧ fFortySeven r₀ ≤ maximumUpperFortySeven := by
  have hLdom : 21 / 20 ≤ maximizerLowerFortySeven := by
    norm_num [maximizerLowerFortySeven]
  have hUdom : 21 / 20 ≤ maximizerUpperFortySeven := by
    norm_num [maximizerUpperFortySeven]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortySeven_eq_criticalValueFortySeven_of_critFortySeven_eq_zero hrpos hroot
  have hlower : criticalValueFortySeven maximizerUpperFortySeven ≤ fFortySeven r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortySeven hrdom hUdom hr₀.2).le
  have hupper : fFortySeven r₀ ≤ criticalValueFortySeven maximizerLowerFortySeven := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortySeven hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortySeven_le_criticalValueFortySeven_upper.trans hlower,
    hupper.trans criticalValueFortySeven_lower_le_maximumUpperFortySeven⟩

theorem exists_twoLevelFortySeven_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortySeven maximizerUpperFortySeven,
      critFortySeven r₀ = 0 ∧
      IsMaxOn fFortySeven (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortySeven r < fFortySeven r₀) ∧
      maximumLowerFortySeven ≤ fFortySeven r₀ ∧ fFortySeven r₀ ≤ maximumUpperFortySeven := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortySeven_unique_maximizer
  have hbounds := fFortySeven_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortySeven_value_width :
    maximumUpperFortySeven - maximumLowerFortySeven =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortySeven, maximumLowerFortySeven]

lemma fFortySeven_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFortySeven r ≤ sharpMenuConstant 3 47 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 47) (c := fFortySeven r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortySeven_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortySeven_le_sharpMenuConstant :
    maximumLowerFortySeven ≤ sharpMenuConstant 3 47 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortySeven_root
  have hLdom : 21 / 20 ≤ maximizerLowerFortySeven := by
    norm_num [maximizerLowerFortySeven]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortySeven_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortySeven_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

namespace SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFortySevenSign (t : ℝ) : ℝ :=
  8464 * t ^ 94 - 8836 * t ^ 93 - 372 * t ^ 47 - 2209 * t + 2116

lemma hasDerivAt_capNormFortySevenSign (t : ℝ) :
    HasDerivAt capNormFortySevenSign
      (795616 * t ^ 93 - 821748 * t ^ 92 - 17484 * t ^ 46 - 2209) t := by
  unfold capNormFortySevenSign
  convert (((((hasDerivAt_pow 94 t).const_mul (8464 : ℝ)).sub
    ((hasDerivAt_pow 93 t).const_mul (8836 : ℝ))).sub
    ((hasDerivAt_pow 47 t).const_mul (372 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2209 : ℝ))) |>.add_const 2116 using 1 <;>
    norm_num <;> ring

lemma capNormFortySevenSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    795616 * t ^ 93 - 821748 * t ^ 92 - 17484 * t ^ 46 - 2209 < 0 := by
  have hpow : t ^ 93 ≤ t ^ 92 := by
    rw [show 93 = 92 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 92]
  have h46 := pow_nonneg ht0 46
  have h92 := pow_nonneg ht0 92
  nlinarith

lemma strictAntiOn_capNormFortySevenSign :
    StrictAntiOn capNormFortySevenSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortySevenSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortySevenSign t).deriv]
    exact capNormFortySevenSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortySevenSign_endpoint_neg :
    capNormFortySevenSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFortySevenSign]

lemma hasDerivAt_capNormFortySeven {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortySeven
      (2 * t ^ 45 * capNormFortySevenSign t /
        ((1 + 2 * t ^ 47) ^ 2 * (1 + 2 * t ^ 46) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 47) (94 * t ^ 46) t := by
    convert ((hasDerivAt_pow 47 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 46) (92 * t ^ 45) t := by
    convert ((hasDerivAt_pow 46 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 47 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 46 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (47 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (46 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortySeven
  refine h.congr_deriv ?_
  unfold capNormFortySevenSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortySeven_Icc :
    StrictAntiOn capNormFortySeven (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortySeven (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortySeven ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFortySevenSign t < 0 :=
      (strictAntiOn_capNormFortySevenSign hleft hmem ht.1).trans
        capNormFortySevenSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 47 := by positivity
    have hB : 0 < 1 + 2 * t ^ 46 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 45) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortySeven_endpoint_le_complementCap :
    capNormFortySeven (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFortySeven]

lemma capNormFortySeven_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortySeven t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 47 := by positivity
  have hB : 0 < 1 + 2 * t ^ 46 := by positivity
  have hg : capNormFortySeven t =
      (1 + 94 * t ^ 46 - 92 * t ^ 47) /
        ((1 + 2 * t ^ 47) * (1 + 2 * t ^ 46)) := by
    unfold capNormFortySeven
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 47 + 47 * t - 46 := by
    nlinarith [pow_nonneg ht0 47]
  have hfactor : (1 + 2 * t ^ 47) * (1 + 2 * t ^ 46) -
      (1 + 94 * t ^ 46 - 92 * t ^ 47) =
      2 * t ^ 46 * (2 * t ^ 47 + 47 * t - 46) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 47) * (1 + 2 * t ^ 46) -
      (1 + 94 * t ^ 46 - 92 * t ^ 47) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortySeven_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFortySeven t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortySeven_Icc.antitoneOn hleft hmem ht).trans
      capNormFortySeven_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortySeven_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fortySevenPos : 1 ≤ fortySevenPos := by
  norm_num [fortySevenPos, fortySevenCap, maximumUpperFortySeven]

lemma complementCap_le_fortySevenPos : 2909 / 2500 ≤ fortySevenPos := by
  norm_num [fortySevenPos, fortySevenCap, maximumUpperFortySeven]

lemma one_add_negFortySeven_le_fortySevenPos : 1 + 17 / 125 ≤ fortySevenPos := by
  norm_num [fortySevenPos, fortySevenCap, maximumUpperFortySeven]

lemma capNormFortySeven_le_fortySevenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortySeven t ≤ fortySevenPos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortySeven 0 = 1 := by norm_num [capNormFortySeven]
      rw [h0]
      exact one_le_fortySevenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortySeven_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFortySeven (1 / t) ≤ fFortySeven r₀ := hmax hmem
      rw [fFortySeven_inv_eq_capNormFortySeven htpos] at hle
      have hup' : fFortySeven r₀ ≤ fortySevenCap := by simpa [fortySevenCap] using hup
      dsimp [fortySevenPos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFortySeven_le_complementCap hlarge).trans complementCap_le_fortySevenPos


lemma power_mean_fortySeven_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 46 + v ^ 46) ^ 47 ≤ 2 * (u ^ 47 + v ^ 47) ^ 46 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 46, v ^ 46]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (47 : ℝ) / 46) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 46) ^ ((47 : ℝ) / 46) = u ^ 47 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 46) ^ ((47 : ℝ) / 46) = v ^ 47 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 46 + 1 / 2 * v ^ 46
  let B : ℝ := 1 / 2 * u ^ 47 + 1 / 2 * v ^ 47
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((47 : ℝ) / 46) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 46
  have hleft : (A ^ ((47 : ℝ) / 46)) ^ (46 : ℕ) = A ^ (47 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 46 + 1 / 2 * v ^ 46 = (u ^ 46 + v ^ 46) / 2 by ring,
    show 1 / 2 * u ^ 47 + 1 / 2 * v ^ 47 = (u ^ 47 + v ^ 47) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortySeven_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 47 q a =
      47 / (∑ b ∈ t, (q a / q b) ^ 47) -
        46 / (∑ b ∈ t, (q a / q b) ^ 46) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-46 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-47 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 46 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 47 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-46 : ℝ) = ((q b) ^ 46)⁻¹ := by
    rw [show (-46 : ℝ) = -((46 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-47 : ℝ) = ((q b) ^ 47)⁻¹ := by
    rw [show (-47 : ℝ) = -((47 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 46) =
      q a ^ 46 * ∑ b ∈ t, q b ^ (-46 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 46) = ∑ b ∈ t, q a ^ 46 * ((q b) ^ 46)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 46 * ∑ b ∈ t, ((q b) ^ 46)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 46 * ∑ b ∈ t, q b ^ (-46 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 47) =
      q a ^ 47 * ∑ b ∈ t, q b ^ (-47 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 47) = ∑ b ∈ t, q a ^ 47 * ((q b) ^ 47)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 47 * ∑ b ∈ t, ((q b) ^ 47)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 47 * ∑ b ∈ t, q b ^ (-47 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-seven coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortySeven_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 47 q a =
      47 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47) -
        46 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 46) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 46) =
          (q a / q a) ^ 46 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 46) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 46 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 47) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 47) =
          (q a / q a) ^ 47 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 47) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortySeven_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-seven coefficient on at most three actions is at most
`fortySevenPos`. -/
lemma menuCoeff_fortySeven_le_fortySevenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 47 q a ≤ fortySevenPos := by
  classical
  rw [menuCoeff_fortySeven_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortySeven] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 46) (c := fortySevenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortySeven_two hu hv)
      (fun u hu => by simpa [capNormFortySeven] using capNormFortySeven_le_fortySevenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

namespace SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-46 : ℝ)) / (∑ a ∈ t, q a ^ (-47 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-47 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-47 : ℝ) ≤ q a ^ (-46 : ℝ) := by
    intro a ha
    rw [show (-46 : ℝ) = 1 + (-47) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortySeven_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 47 q a =
      (q a ^ (-47 : ℝ) / (∑ b ∈ t, q b ^ (-47 : ℝ))) *
        (47 - 46 * q a / ((∑ b ∈ t, q b ^ (-46 : ℝ)) /
          (∑ b ∈ t, q b ^ (-47 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-46 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-47 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-46 : ℝ) = q a * q a ^ (-47 : ℝ) := by
    rw [show (-46 : ℝ) = 1 + (-47) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (47/46)^2`. -/
lemma bernoulliFortySeven_left_identity (x : ℝ) :
    (46 / 47 : ℝ) ^ 93 * ((47 / 46 : ℝ) ^ 2) ^ 47 *
      (1 + 47 * (x / ((47 / 46 : ℝ) ^ 2) - 1)) = 46 * x - 47 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortySeven_right_identity (x : ℝ) :
    (46 / 47 : ℝ) ^ 93 * ((47 / 46 : ℝ) ^ 2) ^ 47 *
      (x / ((47 / 46 : ℝ) ^ 2)) ^ 47 =
    (46 / 47 : ℝ) ^ 93 * x ^ 47 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortySeven_mul_le {x : ℝ} (hx : 47 / 46 ≤ x) :
    x ^ (-47 : ℝ) * (46 * x - 47) ≤ (46 / 47 : ℝ) ^ 93 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-47 : ℝ) = (x ^ (47 : ℕ))⁻¹ := by
    rw [show (-47 : ℝ) = -((47 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (47 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((47 / 46 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((47 / 46 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 47
  have hM : 0 ≤ (46 / 47 : ℝ) ^ 93 * ((47 / 46 : ℝ) ^ 2) ^ 47 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortySeven_left_identity, bernoulliFortySeven_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortySeven_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 47 q a ≤ (46 / 47) ^ 93 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-46 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-47 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-47 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 47 q a =
      (q a ^ (-47 : ℝ) / Z₁₁) * (47 - 46 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortySeven_eq_ratio ht hq ha
  have hM : 0 ≤ (46 / 47 : ℝ) ^ 93 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 47 q a
  · linarith
  have hcneg : menuCoeff t 47 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-47 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 47 - 46 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-47 : ℝ) / Z₁₁) * (47 - 46 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (47 : ℝ) / 46 < q a / μ := by
    have h1 : 47 < (46 * q a) / μ := by linarith [hbracket]
    have h2 : 47 * μ < 46 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 47 / 46 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-47 : ℝ) = q a₀ ^ (-47 : ℝ) * x ^ (-47 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-47 : ℝ) / Z₁₁ ≤ x ^ (-47 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-47 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 46 * q a / q a₀ - 47 = 46 * x - 47 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-47 : ℝ) / Z₁₁) * (47 - 46 * q a / μ)) =
        (q a ^ (-47 : ℝ) / Z₁₁) * (46 * q a / μ - 47) := by ring
    _ ≤ (q a ^ (-47 : ℝ) / Z₁₁) * (46 * q a / q a₀ - 47) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 46 * q a / μ = 46 * (q a / μ) := by ring
      have h2q0 : 46 * q a / q a₀ = 46 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-47 : ℝ) / Z₁₁) * (46 * x - 47) := by rw [hfactor]
    _ ≤ x ^ (-47 : ℝ) * (46 * x - 47) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (46 / 47) ^ 93 := rpow_neg_fortySeven_mul_le hx

lemma neg_fortySeven_constant_le_17_125 : (46 / 47 : ℝ) ^ 93 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortySeven_le_fortySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 47 q a|) ≤ fortySevenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortySevenPos - 1 = fortySevenCap := by
    dsimp [fortySevenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 47 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortySevenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortySeven_le_fortySevenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortySeven_le ht hq ha₀ hmin ha).trans
      neg_fortySeven_constant_le_17_125)
    one_le_fortySevenPos one_add_negFortySeven_le_fortySevenPos

lemma menuMeanBound_fin_three_fortySeven_fortySevenCap :
    MenuMeanBound (Fin 3) 3 47 fortySevenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortySeven_le_fortySevenCap ht hcard hq

lemma universalMenuBound_three_fortySeven_fortySevenCap :
    UniversalMenuBound 3 47 fortySevenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortySeven_le_fortySevenCap ht hcard hq

lemma sharpMenuConstant_three_fortySeven_le_fortySevenCap :
    sharpMenuConstant 3 47 ≤ fortySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortySeven_fortySevenCap

noncomputable def fortySevenRationalWitnessValue : ℝ := fFortySeven maximizerUpperFortySeven

lemma sum_abs_menuCoeff_fortySeven_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 47
      (witnessQ maximizerUpperFortySeven) a|) = fortySevenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortySeven_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortySeven] : 21 / 20 ≤ maximizerUpperFortySeven)]
  rfl

lemma fortySevenRationalWitnessValue_le_sharpMenuConstant :
    fortySevenRationalWitnessValue ≤ sharpMenuConstant 3 47 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 47) (c := fortySevenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortySeven)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortySeven]) i)
    sum_abs_menuCoeff_fortySeven_twoLevel_maximizerUpper

lemma fortySevenWitnessValue_le_fortySevenRationalWitnessValue :
    fortySevenWitnessValue ≤ fortySevenRationalWitnessValue := by
  norm_num [fortySevenWitnessValue, maximumLowerFortySeven, fortySevenRationalWitnessValue,
    fFortySeven, fFortySevenNum, fFortySevenDen, maximizerUpperFortySeven]

lemma fortySevenWitnessValue_le_sharpMenuConstant :
    fortySevenWitnessValue ≤ sharpMenuConstant 3 47 :=
  fortySevenWitnessValue_le_fortySevenRationalWitnessValue.trans
    fortySevenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortySeven_bracket_fortySevenCap :
    fortySevenWitnessValue ≤ sharpMenuConstant 3 47 ∧
      sharpMenuConstant 3 47 ≤ fortySevenCap :=
  ⟨fortySevenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortySeven_le_fortySevenCap⟩

lemma fortySevenCap_bracket_width :
    fortySevenCap - fortySevenWitnessValue =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [fortySevenCap, fortySevenWitnessValue, maximumUpperFortySeven, maximumLowerFortySeven]

lemma fortySevenCap_eq_explicit :
    fortySevenCap = 13272900161097810494174686371142599179190 / 10000000000000000000000000000000000000000 := by
  rfl

lemma fortySevenPos_eq_explicit :
    fortySevenPos = 23272900161097810494174686371142599179190 / 20000000000000000000000000000000000000000 := by
  norm_num [fortySevenPos, fortySevenCap, maximumUpperFortySeven]

lemma fortySevenCap_lt_four_thirds : fortySevenCap < 4 / 3 := by
  norm_num [fortySevenCap, maximumUpperFortySeven]

lemma sharpMenuConstant_three_fortySeven_lt_four_thirds :
    sharpMenuConstant 3 47 < 4 / 3 :=
  sharpMenuConstant_three_fortySeven_le_fortySevenCap.trans_lt fortySevenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortySeven_explicit :
    MenuMeanBound (Fin 3) 3 47
      (13272900161097810494174686371142599179190 / 10000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortySeven_le_fortySevenCap (A := Fin 3) ht hcard hq
  norm_num [fortySevenCap, maximumUpperFortySeven] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortySeven_bracket_explicit :
    (13272900161097810494174686371142599179189 / 10000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 47 ∧
      sharpMenuConstant 3 47 ≤
        13272900161097810494174686371142599179190 / 10000000000000000000000000000000000000000 := by
  simpa only [fortySevenWitnessValue, fortySevenCap, maximumLowerFortySeven, maximumUpperFortySeven] using
    sharpMenuConstant_three_fortySeven_bracket_fortySevenCap

end SafeAgents.Rough.Cap4.ThreeActionFortySevenFreshM6

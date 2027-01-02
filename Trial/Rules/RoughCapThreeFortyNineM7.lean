import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-nine: two-level scalar classification

The critical point is approximately
`1.0562629449084445577884053808572497493788015348603249271406600488707174`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^51`, strictly below `1/10^50`.  The negative
coefficient bound is certified by `(48/49)^97 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`1327293163859017677519133054180402950574711802482683/1000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyNineNum (r : ℝ) : ℝ :=
  r ^ 97 + 194 * r ^ 49 - 194 * r ^ 48 - 4

noncomputable def fFortyNineDen (r : ℝ) : ℝ := (r ^ 49 + 2) * (r ^ 48 + 2)

noncomputable def fFortyNine (r : ℝ) : ℝ := fFortyNineNum r / fFortyNineDen r

noncomputable def critFortyNine (r : ℝ) : ℝ :=
  2304 * r ^ 98 - 2401 * r ^ 97 - 388 * r ^ 49 - 9604 * r + 9216

noncomputable def critFortyNineDeriv (r : ℝ) : ℝ :=
  225792 * r ^ 97 - 232897 * r ^ 96 - 19012 * r ^ 48 - 9604

noncomputable def capNormFortyNine (t : ℝ) : ℝ :=
  49 / (1 + 2 * t ^ 49) - 48 / (1 + 2 * t ^ 48)

lemma menuCoeff_fortyNine_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 49 (witnessQ r) a =
      if a = 0 then
        r ^ 48 * (r ^ 49 + 98 * r - 96) / ((r ^ 49 + 2) * (r ^ 48 + 2))
      else
        (-48 * r ^ 49 + 49 * r ^ 48 + 2) / ((r ^ 49 + 2) * (r ^ 48 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyNineDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFortyNineDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 48 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 48).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 48)
  have hlin : (4184 : ℝ) ≤ 225792 * r - 232897 := by linarith
  have hp0 : 0 ≤ r ^ 48 := pow_nonneg hr0 48
  have hp2 : 0 ≤ (r ^ 48) ^ 2 := sq_nonneg _
  have hstep1 : (4184 : ℝ) * (r ^ 48) ^ 2 ≤
      (225792 * r - 232897) * (r ^ 48) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (9 : ℝ) * r ^ 48 ≤ (r ^ 48) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h47 hp0
  have hstep2 : (4184 * 9 : ℝ) * r ^ 48 ≤ (4184 : ℝ) * (r ^ 48) ^ 2 := by
    nlinarith [hsq]
  have hed : critFortyNineDeriv r =
      (225792 * r - 232897) * (r ^ 48) ^ 2 - 19012 * r ^ 48 - 9604 := by
    unfold critFortyNineDeriv
    ring
  have hlow : (18644 : ℝ) * r ^ 48 - 9604 ≤ critFortyNineDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h47]


lemma fortyNine_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -48 * r ^ 49 + 49 * r ^ 48 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 48 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 48).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 48)
  have hlin : (1 : ℝ) ≤ 48 * r - 49 := by linarith
  have hprod : (9 : ℝ) * 1 ≤ r ^ 48 * (48 * r - 49) :=
    mul_le_mul h47 hlin (by norm_num) (pow_nonneg hrpos.le 48)
  have hfactor : -48 * r ^ 49 + 49 * r ^ 48 + 2 =
      2 - r ^ 48 * (48 * r - 49) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyNineDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyNineDen r := by
  unfold fFortyNineDen
  positivity

lemma fFortyNine_inv_eq_capNormFortyNine {t : ℝ} (ht : 0 < t) :
    fFortyNine (1 / t) = 2 * capNormFortyNine t - 1 := by
  unfold fFortyNine fFortyNineNum fFortyNineDen capNormFortyNine
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-forty-nine absolute coefficient sum is `fFortyNine`. -/
lemma sum_abs_menuCoeff_fortyNine_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 49
      (witnessQ r) a|) = fFortyNine r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 49 + 2) * (r ^ 48 + 2) := by positivity
  have hc0num : 0 < r ^ 48 * (r ^ 49 + 98 * r - 96) := by
    apply mul_pos (pow_pos hrpos 48)
    nlinarith [pow_pos hrpos 49, hr]
  have hc0 : 0 < r ^ 48 * (r ^ 49 + 98 * r - 96) /
      ((r ^ 49 + 2) * (r ^ 48 + 2)) := div_pos hc0num hD
  have hcrnum : -48 * r ^ 49 + 49 * r ^ 48 + 2 < 0 :=
    fortyNine_negative_numerator_neg hr
  have hcr : (-(48 * r ^ 49) + 49 * r ^ 48 + 2) /
      ((r ^ 49 + 2) * (r ^ 48 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyNine_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyNine fFortyNineNum fFortyNineDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyNineNum (r : ℝ) :
    HasDerivAt fFortyNineNum (97 * r ^ 96 + 9506 * r ^ 48 - 9312 * r ^ 47) r := by
  unfold fFortyNineNum
  convert (((hasDerivAt_pow 97 r).add ((hasDerivAt_pow 49 r).const_mul (194 : ℝ))).sub
    ((hasDerivAt_pow 48 r).const_mul (194 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyNine {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyNine
      (-4 * r ^ 47 * critFortyNine r / ((r ^ 49 + 2) ^ 2 * (r ^ 48 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyNineNum (97 * r ^ 96 + 9506 * r ^ 48 - 9312 * r ^ 47) r :=
    hasDerivAt_fFortyNineNum r
  have hD : HasDerivAt fFortyNineDen
      ((49 * r ^ 48) * (r ^ 48 + 2) + (r ^ 49 + 2) * (48 * r ^ 47)) r := by
    unfold fFortyNineDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 49 + 2) (49 * r ^ 48) r := by
      simpa using (hasDerivAt_pow 49 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 48 + 2) (48 * r ^ 47) r := by
      simpa using (hasDerivAt_pow 48 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyNineDen r ≠ 0 := (fFortyNineDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyNine
  refine h.congr_deriv ?_
  unfold critFortyNine fFortyNineNum fFortyNineDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyNine (r : ℝ) :
    HasDerivAt critFortyNine (critFortyNineDeriv r) r := by
  unfold critFortyNine critFortyNineDeriv
  convert (((((hasDerivAt_pow 98 r).const_mul (2304 : ℝ)).sub
    ((hasDerivAt_pow 97 r).const_mul (2401 : ℝ))).sub
    ((hasDerivAt_pow 49 r).const_mul (388 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (9604 : ℝ))) |>.add_const 9216 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyNine : StrictMonoOn critFortyNine (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyNine r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyNine r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFortyNineDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyNine : ℝ :=
  1056262944908444557788405380857249749378801534860324927140660 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortyNine : ℝ :=
  1056262944908444557788405380857249749378801534860324927140661 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortyNine_interval_width :
    maximizerUpperFortyNine - maximizerLowerFortyNine =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyNine, maximizerLowerFortyNine]

lemma maximizerUpperFortyNine_lt_53_50 :
    maximizerUpperFortyNine < 53 / 50 := by
  norm_num [maximizerUpperFortyNine]

lemma critFortyNine_lower_neg : critFortyNine maximizerLowerFortyNine < 0 := by
  norm_num [critFortyNine, maximizerLowerFortyNine]

lemma critFortyNine_upper_pos : 0 < critFortyNine maximizerUpperFortyNine := by
  norm_num [critFortyNine, maximizerUpperFortyNine]

lemma exists_critFortyNine_root :
    ∃ r ∈ Ioo maximizerLowerFortyNine maximizerUpperFortyNine, critFortyNine r = 0 := by
  have hcont : ContinuousOn critFortyNine
      (Icc maximizerLowerFortyNine maximizerUpperFortyNine) := by
    unfold critFortyNine
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyNine maximizerLowerFortyNine)
      (critFortyNine maximizerUpperFortyNine) := by
    constructor
    · exact critFortyNine_lower_neg.le
    · exact critFortyNine_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyNine, maximizerUpperFortyNine] :
      maximizerLowerFortyNine ≤ maximizerUpperFortyNine) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyNine := by
    intro h
    subst r
    exact (ne_of_lt critFortyNine_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyNine := by
    intro h
    subst r
    exact (ne_of_gt critFortyNine_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyNine_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortyNine r₀ = 0) : critFortyNine r < 0 := by
  have hlt := strictMonoOn_critFortyNine hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyNine_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyNine r₀ = 0) : 0 < critFortyNine r := by
  have hlt := strictMonoOn_critFortyNine hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyNine_Ici : ContinuousOn fFortyNine (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFortyNine (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyNine_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortyNine r₀ = 0) : 0 < deriv fFortyNine r := by
  rw [(hasDerivAt_fFortyNine (by linarith : 0 < r)).deriv]
  have hcrit := critFortyNine_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 47 * critFortyNine r := by
    have hpos : 0 < (4 * r ^ 47) * (-critFortyNine r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyNine_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyNine r₀ = 0) : deriv fFortyNine r < 0 := by
  rw [(hasDerivAt_fFortyNine (by linarith : 0 < r)).deriv]
  have hcrit := critFortyNine_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 47 * critFortyNine r < 0 := by
    have hpos : 0 < (4 * r ^ 47) * critFortyNine r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyNine maximizerUpperFortyNine,
      critFortyNine r₀ = 0 ∧
      IsMaxOn fFortyNine (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortyNine r < fFortyNine r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyNine_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFortyNine := by
      norm_num [maximizerLowerFortyNine]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyNine (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFortyNine_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyNine_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyNine (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyNine_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyNine_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyNineNum (r : ℝ) : ℝ :=
  97 * r ^ 49 + 9506 * r - 9312

noncomputable def criticalValueFortyNineDen (r : ℝ) : ℝ :=
  97 * r ^ 49 + 98 * r + 96

noncomputable def criticalValueFortyNine (r : ℝ) : ℝ :=
  criticalValueFortyNineNum r / criticalValueFortyNineDen r

lemma criticalValueFortyNineDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyNineDen r := by
  unfold criticalValueFortyNineDen
  positivity

lemma fFortyNine_eq_criticalValueFortyNine_of_critFortyNine_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyNine r = 0) : fFortyNine r = criticalValueFortyNine r := by
  have hD : 0 < fFortyNineDen r := fFortyNineDen_pos hr
  have hB : 0 < criticalValueFortyNineDen r := criticalValueFortyNineDen_pos hr.le
  change fFortyNineNum r / fFortyNineDen r = criticalValueFortyNineNum r / criticalValueFortyNineDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyNineNum r * criticalValueFortyNineDen r -
      criticalValueFortyNineNum r * fFortyNineDen r = 4 * critFortyNine r := by
    unfold fFortyNineNum fFortyNineDen criticalValueFortyNineNum criticalValueFortyNineDen critFortyNine
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyNineNum (r : ℝ) :
    HasDerivAt criticalValueFortyNineNum (4753 * r ^ 48 + 9506) r := by
  unfold criticalValueFortyNineNum
  convert (((hasDerivAt_pow 49 r).const_mul (97 : ℝ)).add
    ((hasDerivAt_id r).const_mul (9506 : ℝ))) |>.sub_const 9312 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyNineDen (r : ℝ) :
    HasDerivAt criticalValueFortyNineDen (4753 * r ^ 48 + 98) r := by
  unfold criticalValueFortyNineDen
  convert (((hasDerivAt_pow 49 r).const_mul (97 : ℝ)).add
    ((hasDerivAt_id r).const_mul (98 : ℝ))) |>.add_const 96 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyNine {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyNine
      (912576 * (-48 * r ^ 49 + 49 * r ^ 48 + 2) / (criticalValueFortyNineDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyNineNum (4753 * r ^ 48 + 9506) r :=
    hasDerivAt_criticalValueFortyNineNum r
  have hD : HasDerivAt criticalValueFortyNineDen (4753 * r ^ 48 + 98) r :=
    hasDerivAt_criticalValueFortyNineDen r
  have hne : criticalValueFortyNineDen r ≠ 0 := (criticalValueFortyNineDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyNine
  refine h.congr_deriv ?_
  have hB : 0 < 97 * r ^ 49 + 98 * r + 96 := by positivity
  unfold criticalValueFortyNineNum criticalValueFortyNineDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyNine :
    StrictAntiOn criticalValueFortyNine (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyNine (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyNine hr0).deriv]
    have hnum : 912576 * (-48 * r ^ 49 + 49 * r ^ 48 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyNine_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyNineDen_pos hr0))


noncomputable def maximumLowerFortyNine : ℝ :=
  1327293163859017677519133054180402950574711802482682 / 1000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFortyNine : ℝ :=
  1327293163859017677519133054180402950574711802482683 / 1000000000000000000000000000000000000000000000000000
noncomputable def fortyNineWitnessValue : ℝ :=
  1327293163859017677519133054180402950574711802482682 / 1000000000000000000000000000000000000000000000000000
noncomputable def fortyNineCap : ℝ := maximumUpperFortyNine
noncomputable def fortyNinePos : ℝ := (fortyNineCap + 1) / 2

lemma maximumLowerFortyNine_le_criticalValueFortyNine_upper :
    maximumLowerFortyNine ≤ criticalValueFortyNine maximizerUpperFortyNine := by
  norm_num [maximumLowerFortyNine, criticalValueFortyNine, criticalValueFortyNineNum,
    criticalValueFortyNineDen, maximizerUpperFortyNine]

lemma criticalValueFortyNine_lower_le_maximumUpperFortyNine :
    criticalValueFortyNine maximizerLowerFortyNine ≤ maximumUpperFortyNine := by
  norm_num [maximumUpperFortyNine, criticalValueFortyNine, criticalValueFortyNineNum,
    criticalValueFortyNineDen, maximizerLowerFortyNine]

lemma fFortyNine_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyNine maximizerUpperFortyNine)
    (hroot : critFortyNine r₀ = 0) :
    maximumLowerFortyNine ≤ fFortyNine r₀ ∧ fFortyNine r₀ ≤ maximumUpperFortyNine := by
  have hLdom : 21 / 20 ≤ maximizerLowerFortyNine := by
    norm_num [maximizerLowerFortyNine]
  have hUdom : 21 / 20 ≤ maximizerUpperFortyNine := by
    norm_num [maximizerUpperFortyNine]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyNine_eq_criticalValueFortyNine_of_critFortyNine_eq_zero hrpos hroot
  have hlower : criticalValueFortyNine maximizerUpperFortyNine ≤ fFortyNine r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyNine hrdom hUdom hr₀.2).le
  have hupper : fFortyNine r₀ ≤ criticalValueFortyNine maximizerLowerFortyNine := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyNine hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyNine_le_criticalValueFortyNine_upper.trans hlower,
    hupper.trans criticalValueFortyNine_lower_le_maximumUpperFortyNine⟩

theorem exists_twoLevelFortyNine_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyNine maximizerUpperFortyNine,
      critFortyNine r₀ = 0 ∧
      IsMaxOn fFortyNine (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortyNine r < fFortyNine r₀) ∧
      maximumLowerFortyNine ≤ fFortyNine r₀ ∧ fFortyNine r₀ ≤ maximumUpperFortyNine := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyNine_unique_maximizer
  have hbounds := fFortyNine_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyNine_value_width :
    maximumUpperFortyNine - maximumLowerFortyNine =
      1 / 1000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortyNine, maximumLowerFortyNine]

lemma fFortyNine_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFortyNine r ≤ sharpMenuConstant 3 49 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 49) (c := fFortyNine r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyNine_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyNine_le_sharpMenuConstant :
    maximumLowerFortyNine ≤ sharpMenuConstant 3 49 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyNine_root
  have hLdom : 21 / 20 ≤ maximizerLowerFortyNine := by
    norm_num [maximizerLowerFortyNine]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyNine_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyNine_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

namespace SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFortyNineSign (t : ℝ) : ℝ :=
  9216 * t ^ 98 - 9604 * t ^ 97 - 388 * t ^ 49 - 2401 * t + 2304

lemma hasDerivAt_capNormFortyNineSign (t : ℝ) :
    HasDerivAt capNormFortyNineSign
      (903168 * t ^ 97 - 931588 * t ^ 96 - 19012 * t ^ 48 - 2401) t := by
  unfold capNormFortyNineSign
  convert (((((hasDerivAt_pow 98 t).const_mul (9216 : ℝ)).sub
    ((hasDerivAt_pow 97 t).const_mul (9604 : ℝ))).sub
    ((hasDerivAt_pow 49 t).const_mul (388 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2401 : ℝ))) |>.add_const 2304 using 1 <;>
    norm_num <;> ring

lemma capNormFortyNineSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    903168 * t ^ 97 - 931588 * t ^ 96 - 19012 * t ^ 48 - 2401 < 0 := by
  have hpow : t ^ 97 ≤ t ^ 96 := by
    rw [show 97 = 96 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 96]
  have h47 := pow_nonneg ht0 48
  have h94 := pow_nonneg ht0 96
  nlinarith

lemma strictAntiOn_capNormFortyNineSign :
    StrictAntiOn capNormFortyNineSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyNineSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyNineSign t).deriv]
    exact capNormFortyNineSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyNineSign_endpoint_neg :
    capNormFortyNineSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFortyNineSign]

lemma hasDerivAt_capNormFortyNine {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyNine
      (2 * t ^ 47 * capNormFortyNineSign t /
        ((1 + 2 * t ^ 49) ^ 2 * (1 + 2 * t ^ 48) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 49) (98 * t ^ 48) t := by
    convert ((hasDerivAt_pow 49 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 48) (96 * t ^ 47) t := by
    convert ((hasDerivAt_pow 48 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 49 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 48 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (49 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (48 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyNine
  refine h.congr_deriv ?_
  unfold capNormFortyNineSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyNine_Icc :
    StrictAntiOn capNormFortyNine (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyNine (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyNine ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFortyNineSign t < 0 :=
      (strictAntiOn_capNormFortyNineSign hleft hmem ht.1).trans
        capNormFortyNineSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 49 := by positivity
    have hB : 0 < 1 + 2 * t ^ 48 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 47) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyNine_endpoint_le_complementCap :
    capNormFortyNine (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFortyNine]

lemma capNormFortyNine_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyNine t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 49 := by positivity
  have hB : 0 < 1 + 2 * t ^ 48 := by positivity
  have hg : capNormFortyNine t =
      (1 + 98 * t ^ 48 - 96 * t ^ 49) /
        ((1 + 2 * t ^ 49) * (1 + 2 * t ^ 48)) := by
    unfold capNormFortyNine
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 49 + 49 * t - 48 := by
    nlinarith [pow_nonneg ht0 49]
  have hfactor : (1 + 2 * t ^ 49) * (1 + 2 * t ^ 48) -
      (1 + 98 * t ^ 48 - 96 * t ^ 49) =
      2 * t ^ 48 * (2 * t ^ 49 + 49 * t - 48) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 49) * (1 + 2 * t ^ 48) -
      (1 + 98 * t ^ 48 - 96 * t ^ 49) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyNine_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFortyNine t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyNine_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyNine_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyNine_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fortyNinePos : 1 ≤ fortyNinePos := by
  norm_num [fortyNinePos, fortyNineCap, maximumUpperFortyNine]

lemma complementCap_le_fortyNinePos : 2909 / 2500 ≤ fortyNinePos := by
  norm_num [fortyNinePos, fortyNineCap, maximumUpperFortyNine]

lemma one_add_negFortyNine_le_fortyNinePos : 1 + 17 / 125 ≤ fortyNinePos := by
  norm_num [fortyNinePos, fortyNineCap, maximumUpperFortyNine]

lemma capNormFortyNine_le_fortyNinePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyNine t ≤ fortyNinePos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyNine 0 = 1 := by norm_num [capNormFortyNine]
      rw [h0]
      exact one_le_fortyNinePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyNine_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFortyNine (1 / t) ≤ fFortyNine r₀ := hmax hmem
      rw [fFortyNine_inv_eq_capNormFortyNine htpos] at hle
      have hup' : fFortyNine r₀ ≤ fortyNineCap := by simpa [fortyNineCap] using hup
      dsimp [fortyNinePos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyNine_le_complementCap hlarge).trans complementCap_le_fortyNinePos


lemma power_mean_fortyNine_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 48 + v ^ 48) ^ 49 ≤ 2 * (u ^ 49 + v ^ 49) ^ 48 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 48, v ^ 48]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (49 : ℝ) / 48) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 48) ^ ((49 : ℝ) / 48) = u ^ 49 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 48) ^ ((49 : ℝ) / 48) = v ^ 49 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 48 + 1 / 2 * v ^ 48
  let B : ℝ := 1 / 2 * u ^ 49 + 1 / 2 * v ^ 49
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((49 : ℝ) / 48) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 48
  have hleft : (A ^ ((49 : ℝ) / 48)) ^ (48 : ℕ) = A ^ (49 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 48 + 1 / 2 * v ^ 48 = (u ^ 48 + v ^ 48) / 2 by ring,
    show 1 / 2 * u ^ 49 + 1 / 2 * v ^ 49 = (u ^ 49 + v ^ 49) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyNine_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 49 q a =
      49 / (∑ b ∈ t, (q a / q b) ^ 49) -
        48 / (∑ b ∈ t, (q a / q b) ^ 48) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-48 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-49 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 48 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 49 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-48 : ℝ) = ((q b) ^ 48)⁻¹ := by
    rw [show (-48 : ℝ) = -((48 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-49 : ℝ) = ((q b) ^ 49)⁻¹ := by
    rw [show (-49 : ℝ) = -((49 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 48) =
      q a ^ 48 * ∑ b ∈ t, q b ^ (-48 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 48) = ∑ b ∈ t, q a ^ 48 * ((q b) ^ 48)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 48 * ∑ b ∈ t, ((q b) ^ 48)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 48 * ∑ b ∈ t, q b ^ (-48 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 49) =
      q a ^ 49 * ∑ b ∈ t, q b ^ (-49 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 49) = ∑ b ∈ t, q a ^ 49 * ((q b) ^ 49)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 49 * ∑ b ∈ t, ((q b) ^ 49)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 49 * ∑ b ∈ t, q b ^ (-49 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-nine coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyNine_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 49 q a =
      49 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49) -
        48 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 48) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 48) =
          (q a / q a) ^ 48 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 48) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 49) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 49) =
          (q a / q a) ^ 49 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 49) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyNine_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-nine coefficient on at most three actions is at most
`fortyNinePos`. -/
lemma menuCoeff_fortyNine_le_fortyNinePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 49 q a ≤ fortyNinePos := by
  classical
  rw [menuCoeff_fortyNine_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyNine] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 48) (c := fortyNinePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyNine_two hu hv)
      (fun u hu => by simpa [capNormFortyNine] using capNormFortyNine_le_fortyNinePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

namespace SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-48 : ℝ)) / (∑ a ∈ t, q a ^ (-49 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-49 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-49 : ℝ) ≤ q a ^ (-48 : ℝ) := by
    intro a ha
    rw [show (-48 : ℝ) = 1 + (-49) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyNine_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 49 q a =
      (q a ^ (-49 : ℝ) / (∑ b ∈ t, q b ^ (-49 : ℝ))) *
        (49 - 48 * q a / ((∑ b ∈ t, q b ^ (-48 : ℝ)) /
          (∑ b ∈ t, q b ^ (-49 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-48 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-49 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-48 : ℝ) = q a * q a ^ (-49 : ℝ) := by
    rw [show (-48 : ℝ) = 1 + (-49) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (49/48)^2`. -/
lemma bernoulliFortyNine_left_identity (x : ℝ) :
    (48 / 49 : ℝ) ^ 97 * ((49 / 48 : ℝ) ^ 2) ^ 49 *
      (1 + 49 * (x / ((49 / 48 : ℝ) ^ 2) - 1)) = 48 * x - 49 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyNine_right_identity (x : ℝ) :
    (48 / 49 : ℝ) ^ 97 * ((49 / 48 : ℝ) ^ 2) ^ 49 *
      (x / ((49 / 48 : ℝ) ^ 2)) ^ 49 =
    (48 / 49 : ℝ) ^ 97 * x ^ 49 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyNine_mul_le {x : ℝ} (hx : 49 / 48 ≤ x) :
    x ^ (-49 : ℝ) * (48 * x - 49) ≤ (48 / 49 : ℝ) ^ 97 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-49 : ℝ) = (x ^ (49 : ℕ))⁻¹ := by
    rw [show (-49 : ℝ) = -((49 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (49 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((49 / 48 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((49 / 48 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 49
  have hM : 0 ≤ (48 / 49 : ℝ) ^ 97 * ((49 / 48 : ℝ) ^ 2) ^ 49 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyNine_left_identity, bernoulliFortyNine_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyNine_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 49 q a ≤ (48 / 49) ^ 97 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-48 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-49 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-49 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 49 q a =
      (q a ^ (-49 : ℝ) / Z₁₁) * (49 - 48 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyNine_eq_ratio ht hq ha
  have hM : 0 ≤ (48 / 49 : ℝ) ^ 97 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 49 q a
  · linarith
  have hcneg : menuCoeff t 49 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-49 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 49 - 48 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-49 : ℝ) / Z₁₁) * (49 - 48 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (49 : ℝ) / 48 < q a / μ := by
    have h1 : 49 < (48 * q a) / μ := by linarith [hbracket]
    have h2 : 49 * μ < 48 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 49 / 48 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-49 : ℝ) = q a₀ ^ (-49 : ℝ) * x ^ (-49 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-49 : ℝ) / Z₁₁ ≤ x ^ (-49 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-49 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 48 * q a / q a₀ - 49 = 48 * x - 49 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-49 : ℝ) / Z₁₁) * (49 - 48 * q a / μ)) =
        (q a ^ (-49 : ℝ) / Z₁₁) * (48 * q a / μ - 49) := by ring
    _ ≤ (q a ^ (-49 : ℝ) / Z₁₁) * (48 * q a / q a₀ - 49) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 48 * q a / μ = 48 * (q a / μ) := by ring
      have h2q0 : 48 * q a / q a₀ = 48 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-49 : ℝ) / Z₁₁) * (48 * x - 49) := by rw [hfactor]
    _ ≤ x ^ (-49 : ℝ) * (48 * x - 49) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (48 / 49) ^ 97 := rpow_neg_fortyNine_mul_le hx

lemma neg_fortyNine_constant_le_17_125 : (48 / 49 : ℝ) ^ 97 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyNine_le_fortyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 49 q a|) ≤ fortyNineCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyNinePos - 1 = fortyNineCap := by
    dsimp [fortyNinePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 49 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyNinePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyNine_le_fortyNinePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyNine_le ht hq ha₀ hmin ha).trans
      neg_fortyNine_constant_le_17_125)
    one_le_fortyNinePos one_add_negFortyNine_le_fortyNinePos

lemma menuMeanBound_fin_three_fortyNine_fortyNineCap :
    MenuMeanBound (Fin 3) 3 49 fortyNineCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyNine_le_fortyNineCap ht hcard hq

lemma universalMenuBound_three_fortyNine_fortyNineCap :
    UniversalMenuBound 3 49 fortyNineCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyNine_le_fortyNineCap ht hcard hq

lemma sharpMenuConstant_three_fortyNine_le_fortyNineCap :
    sharpMenuConstant 3 49 ≤ fortyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyNine_fortyNineCap

noncomputable def fortyNineRationalWitnessValue : ℝ := fFortyNine maximizerUpperFortyNine

lemma sum_abs_menuCoeff_fortyNine_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 49
      (witnessQ maximizerUpperFortyNine) a|) = fortyNineRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyNine_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyNine] : 21 / 20 ≤ maximizerUpperFortyNine)]
  rfl

lemma fortyNineRationalWitnessValue_le_sharpMenuConstant :
    fortyNineRationalWitnessValue ≤ sharpMenuConstant 3 49 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 49) (c := fortyNineRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyNine)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyNine]) i)
    sum_abs_menuCoeff_fortyNine_twoLevel_maximizerUpper

lemma fortyNineWitnessValue_le_fortyNineRationalWitnessValue :
    fortyNineWitnessValue ≤ fortyNineRationalWitnessValue := by
  norm_num [fortyNineWitnessValue, maximumLowerFortyNine, fortyNineRationalWitnessValue,
    fFortyNine, fFortyNineNum, fFortyNineDen, maximizerUpperFortyNine]

lemma fortyNineWitnessValue_le_sharpMenuConstant :
    fortyNineWitnessValue ≤ sharpMenuConstant 3 49 :=
  fortyNineWitnessValue_le_fortyNineRationalWitnessValue.trans
    fortyNineRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyNine_bracket_fortyNineCap :
    fortyNineWitnessValue ≤ sharpMenuConstant 3 49 ∧
      sharpMenuConstant 3 49 ≤ fortyNineCap :=
  ⟨fortyNineWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyNine_le_fortyNineCap⟩

lemma fortyNineCap_bracket_width :
    fortyNineCap - fortyNineWitnessValue =
      1 / 1000000000000000000000000000000000000000000000000000 := by
  norm_num [fortyNineCap, fortyNineWitnessValue, maximumUpperFortyNine, maximumLowerFortyNine]

lemma fortyNineCap_bracket_width_lt :
    fortyNineCap - fortyNineWitnessValue <
      1 / 100000000000000000000000000000000000000000000000000 := by
  rw [fortyNineCap_bracket_width]
  norm_num

lemma fortyNineCap_eq_explicit :
    fortyNineCap = 1327293163859017677519133054180402950574711802482683 / 1000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fortyNinePos_eq_explicit :
    fortyNinePos = 2327293163859017677519133054180402950574711802482683 / 2000000000000000000000000000000000000000000000000000 := by
  norm_num [fortyNinePos, fortyNineCap, maximumUpperFortyNine]

lemma fortyNineCap_lt_four_thirds : fortyNineCap < 4 / 3 := by
  norm_num [fortyNineCap, maximumUpperFortyNine]

lemma sharpMenuConstant_three_fortyNine_lt_four_thirds :
    sharpMenuConstant 3 49 < 4 / 3 :=
  sharpMenuConstant_three_fortyNine_le_fortyNineCap.trans_lt fortyNineCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyNine_explicit :
    MenuMeanBound (Fin 3) 3 49
      (1327293163859017677519133054180402950574711802482683 / 1000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyNine_le_fortyNineCap (A := Fin 3) ht hcard hq
  norm_num [fortyNineCap, maximumUpperFortyNine] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyNine_bracket_explicit :
    (1327293163859017677519133054180402950574711802482682 / 1000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 49 ∧
      sharpMenuConstant 3 49 ≤
        1327293163859017677519133054180402950574711802482683 / 1000000000000000000000000000000000000000000000000000 := by
  simpa only [fortyNineWitnessValue, fortyNineCap, maximumLowerFortyNine, maximumUpperFortyNine] using
    sharpMenuConstant_three_fortyNine_bracket_fortyNineCap

end SafeAgents.Rough.Cap4.ThreeActionFortyNineM7

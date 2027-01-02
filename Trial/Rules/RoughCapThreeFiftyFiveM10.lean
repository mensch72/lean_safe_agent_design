import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty-five: two-level scalar classification

The critical point is approximately
`1.04991655254809632608203593182024699165181623324104535837481007384095211425784828906978007562014870319140249214783455385`,
below `21/20`, so this proof uses the valid exact cutoff `1049/1000`.
We classify the two-level signs on `[1049/1000, ∞)`; its reciprocal
`1000/1049` is used for the complementary normalized-coefficient estimate.
The critical-point interval has width `1/10^65`, and the packaged rational
bracket has width `1/10^60`, strictly below `1/10^57`.  The negative
coefficient bound is certified by `(54/55)^109 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`1327300617155932511854244402351068596366195316485892415703887/1000000000000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyFiveNum (r : ℝ) : ℝ :=
  r ^ 109 + 218 * r ^ 55 - 218 * r ^ 54 - 4

noncomputable def fFiftyFiveDen (r : ℝ) : ℝ := (r ^ 55 + 2) * (r ^ 54 + 2)

noncomputable def fFiftyFive (r : ℝ) : ℝ := fFiftyFiveNum r / fFiftyFiveDen r

noncomputable def critFiftyFive (r : ℝ) : ℝ :=
  2916 * r ^ 110 - 3025 * r ^ 109 - 436 * r ^ 55 - 12100 * r + 11664

noncomputable def critFiftyFiveDeriv (r : ℝ) : ℝ :=
  320760 * r ^ 109 - 329725 * r ^ 108 - 23980 * r ^ 54 - 12100

noncomputable def capNormFiftyFive (t : ℝ) : ℝ :=
  55 / (1 + 2 * t ^ 55) - 54 / (1 + 2 * t ^ 54)

lemma menuCoeff_fiftyFive_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 55 (witnessQ r) a =
      if a = 0 then
        r ^ 54 * (r ^ 55 + 110 * r - 108) / ((r ^ 55 + 2) * (r ^ 54 + 2))
      else
        (-54 * r ^ 55 + 55 * r ^ 54 + 2) / ((r ^ 55 + 2) * (r ^ 54 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyFiveDeriv_pos_of_cutoff_le {r : ℝ} (hr : 1049 / 1000 ≤ r) :
    0 < critFiftyFiveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 54 :=
    (by norm_num : (12 : ℝ) ≤ (1049 / 1000 : ℝ) ^ 54).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1049 / 1000) hr 54)
  have hlin : (6752 : ℝ) ≤ 320760 * r - 329725 := by linarith
  have hp0 : 0 ≤ r ^ 54 := pow_nonneg hr0 54
  have hp2 : 0 ≤ (r ^ 54) ^ 2 := sq_nonneg _
  have hstep1 : (6752 : ℝ) * (r ^ 54) ^ 2 ≤
      (320760 * r - 329725) * (r ^ 54) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (12 : ℝ) * r ^ 54 ≤ (r ^ 54) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h50 hp0
  have hstep2 : (6752 * 12 : ℝ) * r ^ 54 ≤ (6752 : ℝ) * (r ^ 54) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyFiveDeriv r =
      (320760 * r - 329725) * (r ^ 54) ^ 2 - 23980 * r ^ 54 - 12100 := by
    unfold critFiftyFiveDeriv
    ring
  have hlow : (57044 : ℝ) * r ^ 54 - 12100 ≤ critFiftyFiveDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h50]


lemma fiftyFive_negative_numerator_neg {r : ℝ} (hr : 1049 / 1000 ≤ r) :
    -54 * r ^ 55 + 55 * r ^ 54 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h50 : (12 : ℝ) ≤ r ^ 54 :=
    (by norm_num : (12 : ℝ) ≤ (1049 / 1000 : ℝ) ^ 54).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1049 / 1000) hr 54)
  have hlin : (1 : ℝ) ≤ 54 * r - 55 := by linarith
  have hprod : (12 : ℝ) * 1 ≤ r ^ 54 * (54 * r - 55) :=
    mul_le_mul h50 hlin (by norm_num) (pow_nonneg hrpos.le 54)
  have hfactor : -54 * r ^ 55 + 55 * r ^ 54 + 2 =
      2 - r ^ 54 * (54 * r - 55) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyFiveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyFiveDen r := by
  unfold fFiftyFiveDen
  positivity

lemma fFiftyFive_inv_eq_capNormFiftyFive {t : ℝ} (ht : 0 < t) :
    fFiftyFive (1 / t) = 2 * capNormFiftyFive t - 1 := by
  unfold fFiftyFive fFiftyFiveNum fFiftyFiveDen capNormFiftyFive
  field_simp [ht.ne']
  ring

/-- On `r ≥ 1049 / 1000`, the exponent-fiftyFive absolute coefficient sum is `fFiftyFive`. -/
lemma sum_abs_menuCoeff_fiftyFive_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 1049 / 1000 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 55
      (witnessQ r) a|) = fFiftyFive r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 55 + 2) * (r ^ 54 + 2) := by positivity
  have hc0num : 0 < r ^ 54 * (r ^ 55 + 110 * r - 108) := by
    apply mul_pos (pow_pos hrpos 54)
    nlinarith [pow_pos hrpos 55, hr]
  have hc0 : 0 < r ^ 54 * (r ^ 55 + 110 * r - 108) /
      ((r ^ 55 + 2) * (r ^ 54 + 2)) := div_pos hc0num hD
  have hcrnum : -54 * r ^ 55 + 55 * r ^ 54 + 2 < 0 :=
    fiftyFive_negative_numerator_neg hr
  have hcr : (-(54 * r ^ 55) + 55 * r ^ 54 + 2) /
      ((r ^ 55 + 2) * (r ^ 54 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fiftyFive_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFiftyFive fFiftyFiveNum fFiftyFiveDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyFiveNum (r : ℝ) :
    HasDerivAt fFiftyFiveNum (109 * r ^ 108 + 11990 * r ^ 54 - 11772 * r ^ 53) r := by
  unfold fFiftyFiveNum
  convert (((hasDerivAt_pow 109 r).add ((hasDerivAt_pow 55 r).const_mul (218 : ℝ))).sub
    ((hasDerivAt_pow 54 r).const_mul (218 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFiftyFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFiftyFive
      (-4 * r ^ 53 * critFiftyFive r / ((r ^ 55 + 2) ^ 2 * (r ^ 54 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyFiveNum (109 * r ^ 108 + 11990 * r ^ 54 - 11772 * r ^ 53) r :=
    hasDerivAt_fFiftyFiveNum r
  have hD : HasDerivAt fFiftyFiveDen
      ((55 * r ^ 54) * (r ^ 54 + 2) + (r ^ 55 + 2) * (54 * r ^ 53)) r := by
    unfold fFiftyFiveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 55 + 2) (55 * r ^ 54) r := by
      simpa using (hasDerivAt_pow 55 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 54 + 2) (54 * r ^ 53) r := by
      simpa using (hasDerivAt_pow 54 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyFiveDen r ≠ 0 := (fFiftyFiveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFiftyFive
  refine h.congr_deriv ?_
  unfold critFiftyFive fFiftyFiveNum fFiftyFiveDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFiftyFive (r : ℝ) :
    HasDerivAt critFiftyFive (critFiftyFiveDeriv r) r := by
  unfold critFiftyFive critFiftyFiveDeriv
  convert (((((hasDerivAt_pow 110 r).const_mul (2916 : ℝ)).sub
    ((hasDerivAt_pow 109 r).const_mul (3025 : ℝ))).sub
    ((hasDerivAt_pow 55 r).const_mul (436 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (12100 : ℝ))) |>.add_const 11664 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFiftyFive : StrictMonoOn critFiftyFive (Set.Ici (1049 / 1000 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (1049 / 1000 : ℝ))
  · intro r _
    exact (hasDerivAt_critFiftyFive r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFiftyFive r).hasDerivWithinAt
  · intro r hr
    have hr' : 1049 / 1000 ≤ r := interior_subset hr
    exact critFiftyFiveDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFiftyFive : ℝ :=
  104991655254809632608203593182024699165181623324104535837481007384 / 100000000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFiftyFive : ℝ :=
  104991655254809632608203593182024699165181623324104535837481007385 / 100000000000000000000000000000000000000000000000000000000000000000

lemma cutoff_lt_maximizerLowerFiftyFive : (1049 / 1000 : ℝ) < maximizerLowerFiftyFive := by
  norm_num [maximizerLowerFiftyFive]

lemma maximizerFiftyFive_interval_width :
    maximizerUpperFiftyFive - maximizerLowerFiftyFive =
      1 / 100000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFiftyFive, maximizerLowerFiftyFive]

lemma maximizerUpperFiftyFive_lt_55_50 :
    maximizerUpperFiftyFive < 55 / 50 := by
  norm_num [maximizerUpperFiftyFive]

lemma critFiftyFive_lower_neg : critFiftyFive maximizerLowerFiftyFive < 0 := by
  norm_num [critFiftyFive, maximizerLowerFiftyFive]

lemma critFiftyFive_upper_pos : 0 < critFiftyFive maximizerUpperFiftyFive := by
  norm_num [critFiftyFive, maximizerUpperFiftyFive]

lemma exists_critFiftyFive_root :
    ∃ r ∈ Ioo maximizerLowerFiftyFive maximizerUpperFiftyFive, critFiftyFive r = 0 := by
  have hcont : ContinuousOn critFiftyFive
      (Icc maximizerLowerFiftyFive maximizerUpperFiftyFive) := by
    unfold critFiftyFive
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFiftyFive maximizerLowerFiftyFive)
      (critFiftyFive maximizerUpperFiftyFive) := by
    constructor
    · exact critFiftyFive_lower_neg.le
    · exact critFiftyFive_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFiftyFive, maximizerUpperFiftyFive] :
      maximizerLowerFiftyFive ≤ maximizerUpperFiftyFive) hcont hzero
  have hrlow : r ≠ maximizerLowerFiftyFive := by
    intro h
    subst r
    exact (ne_of_lt critFiftyFive_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFiftyFive := by
    intro h
    subst r
    exact (ne_of_gt critFiftyFive_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFiftyFive_neg_of_lt_root {r r₀ : ℝ} (hr : 1049 / 1000 ≤ r) (hr₀ : 1049 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyFive r₀ = 0) : critFiftyFive r < 0 := by
  have hlt := strictMonoOn_critFiftyFive hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFiftyFive_pos_of_root_lt {r r₀ : ℝ} (hr : 1049 / 1000 ≤ r) (hr₀ : 1049 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyFive r₀ = 0) : 0 < critFiftyFive r := by
  have hlt := strictMonoOn_critFiftyFive hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFiftyFive_Ici : ContinuousOn fFiftyFive (Set.Ici (1049 / 1000 : ℝ)) := by
  intro r hr
  change 1049 / 1000 ≤ r at hr
  exact (hasDerivAt_fFiftyFive (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFiftyFive_pos_of_lt_root {r r₀ : ℝ} (hr : 1049 / 1000 ≤ r) (hr₀ : 1049 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critFiftyFive r₀ = 0) : 0 < deriv fFiftyFive r := by
  rw [(hasDerivAt_fFiftyFive (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyFive_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 53 * critFiftyFive r := by
    have hpos : 0 < (4 * r ^ 53) * (-critFiftyFive r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFiftyFive_neg_of_root_lt {r r₀ : ℝ} (hr : 1049 / 1000 ≤ r) (hr₀ : 1049 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critFiftyFive r₀ = 0) : deriv fFiftyFive r < 0 := by
  rw [(hasDerivAt_fFiftyFive (by linarith : 0 < r)).deriv]
  have hcrit := critFiftyFive_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 53 * critFiftyFive r < 0 := by
    have hpos : 0 < (4 * r ^ 53) * critFiftyFive r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFiftyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyFive maximizerUpperFiftyFive,
      critFiftyFive r₀ = 0 ∧
      IsMaxOn fFiftyFive (Set.Ici (1049 / 1000 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (1049 / 1000 : ℝ), r ≠ r₀ → fFiftyFive r < fFiftyFive r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyFive_root
  have hr₀2 : 1049 / 1000 ≤ r₀ := by
    have hlow : 1049 / 1000 ≤ maximizerLowerFiftyFive := by
      norm_num [maximizerLowerFiftyFive]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFiftyFive (Icc (1049 / 1000 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1049 / 1000 : ℝ) r₀)
    · exact continuousOn_fFiftyFive_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFiftyFive_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFiftyFive (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFiftyFive_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 1049 / 1000 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFiftyFive_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (1049 / 1000 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFiftyFiveNum (r : ℝ) : ℝ :=
  109 * r ^ 55 + 11990 * r - 11772

noncomputable def criticalValueFiftyFiveDen (r : ℝ) : ℝ :=
  109 * r ^ 55 + 110 * r + 108

noncomputable def criticalValueFiftyFive (r : ℝ) : ℝ :=
  criticalValueFiftyFiveNum r / criticalValueFiftyFiveDen r

lemma criticalValueFiftyFiveDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyFiveDen r := by
  unfold criticalValueFiftyFiveDen
  positivity

lemma fFiftyFive_eq_criticalValueFiftyFive_of_critFiftyFive_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFiftyFive r = 0) : fFiftyFive r = criticalValueFiftyFive r := by
  have hD : 0 < fFiftyFiveDen r := fFiftyFiveDen_pos hr
  have hB : 0 < criticalValueFiftyFiveDen r := criticalValueFiftyFiveDen_pos hr.le
  change fFiftyFiveNum r / fFiftyFiveDen r = criticalValueFiftyFiveNum r / criticalValueFiftyFiveDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyFiveNum r * criticalValueFiftyFiveDen r -
      criticalValueFiftyFiveNum r * fFiftyFiveDen r = 4 * critFiftyFive r := by
    unfold fFiftyFiveNum fFiftyFiveDen criticalValueFiftyFiveNum criticalValueFiftyFiveDen critFiftyFive
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyFiveNum (r : ℝ) :
    HasDerivAt criticalValueFiftyFiveNum (5995 * r ^ 54 + 11990) r := by
  unfold criticalValueFiftyFiveNum
  convert (((hasDerivAt_pow 55 r).const_mul (109 : ℝ)).add
    ((hasDerivAt_id r).const_mul (11990 : ℝ))) |>.sub_const 11772 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyFiveDen (r : ℝ) :
    HasDerivAt criticalValueFiftyFiveDen (5995 * r ^ 54 + 110) r := by
  unfold criticalValueFiftyFiveDen
  convert (((hasDerivAt_pow 55 r).const_mul (109 : ℝ)).add
    ((hasDerivAt_id r).const_mul (110 : ℝ))) |>.add_const 108 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyFive {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFiftyFive
      (1294920 * (-54 * r ^ 55 + 55 * r ^ 54 + 2) / (criticalValueFiftyFiveDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyFiveNum (5995 * r ^ 54 + 11990) r :=
    hasDerivAt_criticalValueFiftyFiveNum r
  have hD : HasDerivAt criticalValueFiftyFiveDen (5995 * r ^ 54 + 110) r :=
    hasDerivAt_criticalValueFiftyFiveDen r
  have hne : criticalValueFiftyFiveDen r ≠ 0 := (criticalValueFiftyFiveDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFiftyFive
  refine h.congr_deriv ?_
  have hB : 0 < 109 * r ^ 55 + 110 * r + 108 := by positivity
  unfold criticalValueFiftyFiveNum criticalValueFiftyFiveDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFiftyFive :
    StrictAntiOn criticalValueFiftyFive (Set.Ici (1049 / 1000 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1049 / 1000 : ℝ))
  · intro r hr
    change 1049 / 1000 ≤ r at hr
    exact (hasDerivAt_criticalValueFiftyFive (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 1049 / 1000 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFiftyFive hr0).deriv]
    have hnum : 1294920 * (-54 * r ^ 55 + 55 * r ^ 54 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fiftyFive_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyFiveDen_pos hr0))


noncomputable def maximumLowerFiftyFive : ℝ :=
  1327300617155932511854244402351068596366195316485892415703886 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFiftyFive : ℝ :=
  1327300617155932511854244402351068596366195316485892415703887 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def fiftyFiveWitnessValue : ℝ :=
  1327300617155932511854244402351068596366195316485892415703886 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def fiftyFiveCap : ℝ := maximumUpperFiftyFive
noncomputable def fiftyFivePos : ℝ := (fiftyFiveCap + 1) / 2

lemma maximumLowerFiftyFive_le_criticalValueFiftyFive_upper :
    maximumLowerFiftyFive ≤ criticalValueFiftyFive maximizerUpperFiftyFive := by
  norm_num [maximumLowerFiftyFive, criticalValueFiftyFive, criticalValueFiftyFiveNum,
    criticalValueFiftyFiveDen, maximizerUpperFiftyFive]

lemma criticalValueFiftyFive_lower_le_maximumUpperFiftyFive :
    criticalValueFiftyFive maximizerLowerFiftyFive ≤ maximumUpperFiftyFive := by
  norm_num [maximumUpperFiftyFive, criticalValueFiftyFive, criticalValueFiftyFiveNum,
    criticalValueFiftyFiveDen, maximizerLowerFiftyFive]

lemma fFiftyFive_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFiftyFive maximizerUpperFiftyFive)
    (hroot : critFiftyFive r₀ = 0) :
    maximumLowerFiftyFive ≤ fFiftyFive r₀ ∧ fFiftyFive r₀ ≤ maximumUpperFiftyFive := by
  have hLdom : 1049 / 1000 ≤ maximizerLowerFiftyFive := by
    norm_num [maximizerLowerFiftyFive]
  have hUdom : 1049 / 1000 ≤ maximizerUpperFiftyFive := by
    norm_num [maximizerUpperFiftyFive]
  have hrdom : 1049 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFiftyFive_eq_criticalValueFiftyFive_of_critFiftyFive_eq_zero hrpos hroot
  have hlower : criticalValueFiftyFive maximizerUpperFiftyFive ≤ fFiftyFive r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyFive hrdom hUdom hr₀.2).le
  have hupper : fFiftyFive r₀ ≤ criticalValueFiftyFive maximizerLowerFiftyFive := by
    rw [hid]
    exact (strictAntiOn_criticalValueFiftyFive hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFiftyFive_le_criticalValueFiftyFive_upper.trans hlower,
    hupper.trans criticalValueFiftyFive_lower_le_maximumUpperFiftyFive⟩

theorem exists_twoLevelFiftyFive_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFiftyFive maximizerUpperFiftyFive,
      critFiftyFive r₀ = 0 ∧
      IsMaxOn fFiftyFive (Set.Ici (1049 / 1000 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (1049 / 1000 : ℝ), r ≠ r₀ → fFiftyFive r < fFiftyFive r₀) ∧
      maximumLowerFiftyFive ≤ fFiftyFive r₀ ∧ fFiftyFive r₀ ≤ maximumUpperFiftyFive := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFiftyFive_unique_maximizer
  have hbounds := fFiftyFive_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFiftyFive_value_width :
    maximumUpperFiftyFive - maximumLowerFiftyFive =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFiftyFive, maximumLowerFiftyFive]

lemma fFiftyFive_le_sharpMenuConstant {r : ℝ} (hr : 1049 / 1000 ≤ r) :
    fFiftyFive r ≤ sharpMenuConstant 3 55 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 55) (c := fFiftyFive r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fiftyFive_twoLevel_of_cutoff_le hr)

lemma maximumLowerFiftyFive_le_sharpMenuConstant :
    maximumLowerFiftyFive ≤ sharpMenuConstant 3 55 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFiftyFive_root
  have hLdom : 1049 / 1000 ≤ maximizerLowerFiftyFive := by
    norm_num [maximizerLowerFiftyFive]
  have hrdom : 1049 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFiftyFive_maximizer_value_bounds hr₀ hroot).1.trans
    (fFiftyFive_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[1000 / 1049, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftyFiveSign (t : ℝ) : ℝ :=
  11664 * t ^ 110 - 12100 * t ^ 109 - 436 * t ^ 55 - 3025 * t + 2916

lemma hasDerivAt_capNormFiftyFiveSign (t : ℝ) :
    HasDerivAt capNormFiftyFiveSign
      (1283040 * t ^ 109 - 1318900 * t ^ 108 - 23980 * t ^ 54 - 3025) t := by
  unfold capNormFiftyFiveSign
  convert (((((hasDerivAt_pow 110 t).const_mul (11664 : ℝ)).sub
    ((hasDerivAt_pow 109 t).const_mul (12100 : ℝ))).sub
    ((hasDerivAt_pow 55 t).const_mul (436 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (3025 : ℝ))) |>.add_const 2916 using 1 <;>
    norm_num <;> ring

lemma capNormFiftyFiveSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1283040 * t ^ 109 - 1318900 * t ^ 108 - 23980 * t ^ 54 - 3025 < 0 := by
  have hpow : t ^ 109 ≤ t ^ 108 := by
    rw [show 109 = 108 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 108]
  have h50 := pow_nonneg ht0 54
  have h100 := pow_nonneg ht0 108
  nlinarith

lemma strictAntiOn_capNormFiftyFiveSign :
    StrictAntiOn capNormFiftyFiveSign (Icc (1000 / 1049 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1049 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyFiveSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftyFiveSign t).deriv]
    exact capNormFiftyFiveSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftyFiveSign_endpoint_neg :
    capNormFiftyFiveSign (1000 / 1049 : ℝ) < 0 := by
  norm_num [capNormFiftyFiveSign]

lemma hasDerivAt_capNormFiftyFive {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFiftyFive
      (2 * t ^ 53 * capNormFiftyFiveSign t /
        ((1 + 2 * t ^ 55) ^ 2 * (1 + 2 * t ^ 54) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 55) (110 * t ^ 54) t := by
    convert ((hasDerivAt_pow 55 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 54) (108 * t ^ 53) t := by
    convert ((hasDerivAt_pow 54 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 55 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 54 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (55 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (54 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFiftyFive
  refine h.congr_deriv ?_
  unfold capNormFiftyFiveSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFiftyFive_Icc :
    StrictAntiOn capNormFiftyFive (Icc (1000 / 1049 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1049 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftyFive (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFiftyFive ht0).deriv]
    have hmem : t ∈ Icc (1000 / 1049 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (1000 / 1049 : ℝ) ∈ Icc (1000 / 1049 : ℝ) 1 := by norm_num
    have hsign : capNormFiftyFiveSign t < 0 :=
      (strictAntiOn_capNormFiftyFiveSign hleft hmem ht.1).trans
        capNormFiftyFiveSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 55 := by positivity
    have hB : 0 < 1 + 2 * t ^ 54 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 53) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFiftyFive_endpoint_le_complementCap :
    capNormFiftyFive (1000 / 1049 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFiftyFive]

lemma capNormFiftyFive_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFiftyFive t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 55 := by positivity
  have hB : 0 < 1 + 2 * t ^ 54 := by positivity
  have hg : capNormFiftyFive t =
      (1 + 110 * t ^ 54 - 108 * t ^ 55) /
        ((1 + 2 * t ^ 55) * (1 + 2 * t ^ 54)) := by
    unfold capNormFiftyFive
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 55 + 55 * t - 54 := by
    nlinarith [pow_nonneg ht0 55]
  have hfactor : (1 + 2 * t ^ 55) * (1 + 2 * t ^ 54) -
      (1 + 110 * t ^ 54 - 108 * t ^ 55) =
      2 * t ^ 54 * (2 * t ^ 55 + 55 * t - 54) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 55) * (1 + 2 * t ^ 54) -
      (1 + 110 * t ^ 54 - 108 * t ^ 55) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFiftyFive_le_complementCap {t : ℝ} (ht : 1000 / 1049 ≤ t) :
    capNormFiftyFive t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (1000 / 1049 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (1000 / 1049 : ℝ) ∈ Icc (1000 / 1049 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFiftyFive_Icc.antitoneOn hleft hmem ht).trans
      capNormFiftyFive_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFiftyFive_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyFivePos : 1 ≤ fiftyFivePos := by
  norm_num [fiftyFivePos, fiftyFiveCap, maximumUpperFiftyFive]

lemma complementCap_le_fiftyFivePos : 2909 / 2500 ≤ fiftyFivePos := by
  norm_num [fiftyFivePos, fiftyFiveCap, maximumUpperFiftyFive]

lemma one_add_negFiftyFive_le_fiftyFivePos : 1 + 17 / 125 ≤ fiftyFivePos := by
  norm_num [fiftyFivePos, fiftyFiveCap, maximumUpperFiftyFive]

lemma capNormFiftyFive_le_fiftyFivePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFiftyFive t ≤ fiftyFivePos := by
  by_cases hsmall : t ≤ 1000 / 1049
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFiftyFive 0 = 1 := by norm_num [capNormFiftyFive]
      rw [h0]
      exact one_le_fiftyFivePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFiftyFive_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (1049 / 1000 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFiftyFive (1 / t) ≤ fFiftyFive r₀ := hmax hmem
      rw [fFiftyFive_inv_eq_capNormFiftyFive htpos] at hle
      have hup' : fFiftyFive r₀ ≤ fiftyFiveCap := by simpa [fiftyFiveCap] using hup
      dsimp [fiftyFivePos]
      linarith
  · have hlarge : 1000 / 1049 ≤ t := le_of_not_ge hsmall
    exact (capNormFiftyFive_le_complementCap hlarge).trans complementCap_le_fiftyFivePos


lemma power_mean_fiftyFive_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 54 + v ^ 54) ^ 55 ≤ 2 * (u ^ 55 + v ^ 55) ^ 54 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 54, v ^ 54]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (55 : ℝ) / 54) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 54) ^ ((55 : ℝ) / 54) = u ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 54) ^ ((55 : ℝ) / 54) = v ^ 55 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 54 + 1 / 2 * v ^ 54
  let B : ℝ := 1 / 2 * u ^ 55 + 1 / 2 * v ^ 55
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((55 : ℝ) / 54) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 54
  have hleft : (A ^ ((55 : ℝ) / 54)) ^ (54 : ℕ) = A ^ (55 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 54 + 1 / 2 * v ^ 54 = (u ^ 54 + v ^ 54) / 2 by ring,
    show 1 / 2 * u ^ 55 + 1 / 2 * v ^ 55 = (u ^ 55 + v ^ 55) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fiftyFive_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 55 q a =
      55 / (∑ b ∈ t, (q a / q b) ^ 55) -
        54 / (∑ b ∈ t, (q a / q b) ^ 54) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-54 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-55 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 54 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 55 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-54 : ℝ) = ((q b) ^ 54)⁻¹ := by
    rw [show (-54 : ℝ) = -((54 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-55 : ℝ) = ((q b) ^ 55)⁻¹ := by
    rw [show (-55 : ℝ) = -((55 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 54) =
      q a ^ 54 * ∑ b ∈ t, q b ^ (-54 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 54) = ∑ b ∈ t, q a ^ 54 * ((q b) ^ 54)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 54 * ∑ b ∈ t, ((q b) ^ 54)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 54 * ∑ b ∈ t, q b ^ (-54 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 55) =
      q a ^ 55 * ∑ b ∈ t, q b ^ (-55 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 55) = ∑ b ∈ t, q a ^ 55 * ((q b) ^ 55)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 55 * ∑ b ∈ t, ((q b) ^ 55)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 55 * ∑ b ∈ t, q b ^ (-55 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fiftyFive coefficient using only the other entries' ratios. -/
lemma menuCoeff_fiftyFive_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 55 q a =
      55 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 55) -
        54 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 54) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 54) =
          (q a / q a) ^ 54 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 54) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 54 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 55) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 55 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 55) =
          (q a / q a) ^ 55 + ∑ b ∈ t.erase a, (q a / q b) ^ 55 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 55) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 55 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fiftyFive_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fiftyFive coefficient on at most three actions is at most
`fiftyFivePos`. -/
lemma menuCoeff_fiftyFive_le_fiftyFivePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 55 q a ≤ fiftyFivePos := by
  classical
  rw [menuCoeff_fiftyFive_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFiftyFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 54) (c := fiftyFivePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fiftyFive_two hu hv)
      (fun u hu => by simpa [capNormFiftyFive] using capNormFiftyFive_le_fiftyFivePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-54 : ℝ)) / (∑ a ∈ t, q a ^ (-55 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-55 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-55 : ℝ) ≤ q a ^ (-54 : ℝ) := by
    intro a ha
    rw [show (-54 : ℝ) = 1 + (-55) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fiftyFive_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 55 q a =
      (q a ^ (-55 : ℝ) / (∑ b ∈ t, q b ^ (-55 : ℝ))) *
        (55 - 54 * q a / ((∑ b ∈ t, q b ^ (-54 : ℝ)) /
          (∑ b ∈ t, q b ^ (-55 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-54 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-55 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-54 : ℝ) = q a * q a ^ (-55 : ℝ) := by
    rw [show (-54 : ℝ) = 1 + (-55) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (55/54)^2`. -/
lemma bernoulliFiftyFive_left_identity (x : ℝ) :
    (54 / 55 : ℝ) ^ 109 * ((55 / 54 : ℝ) ^ 2) ^ 55 *
      (1 + 55 * (x / ((55 / 54 : ℝ) ^ 2) - 1)) = 54 * x - 55 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFiftyFive_right_identity (x : ℝ) :
    (54 / 55 : ℝ) ^ 109 * ((55 / 54 : ℝ) ^ 2) ^ 55 *
      (x / ((55 / 54 : ℝ) ^ 2)) ^ 55 =
    (54 / 55 : ℝ) ^ 109 * x ^ 55 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fiftyFive_mul_le {x : ℝ} (hx : 55 / 54 ≤ x) :
    x ^ (-55 : ℝ) * (54 * x - 55) ≤ (54 / 55 : ℝ) ^ 109 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-55 : ℝ) = (x ^ (55 : ℕ))⁻¹ := by
    rw [show (-55 : ℝ) = -((55 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (55 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((55 / 54 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((55 / 54 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 55
  have hM : 0 ≤ (54 / 55 : ℝ) ^ 109 * ((55 / 54 : ℝ) ^ 2) ^ 55 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFiftyFive_left_identity, bernoulliFiftyFive_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fiftyFive_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 55 q a ≤ (54 / 55) ^ 109 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-54 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-55 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-55 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 55 q a =
      (q a ^ (-55 : ℝ) / Z₁₁) * (55 - 54 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fiftyFive_eq_ratio ht hq ha
  have hM : 0 ≤ (54 / 55 : ℝ) ^ 109 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 55 q a
  · linarith
  have hcneg : menuCoeff t 55 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-55 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 55 - 54 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-55 : ℝ) / Z₁₁) * (55 - 54 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (55 : ℝ) / 54 < q a / μ := by
    have h1 : 55 < (54 * q a) / μ := by linarith [hbracket]
    have h2 : 55 * μ < 54 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 55 / 54 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-55 : ℝ) = q a₀ ^ (-55 : ℝ) * x ^ (-55 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-55 : ℝ) / Z₁₁ ≤ x ^ (-55 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-55 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 54 * q a / q a₀ - 55 = 54 * x - 55 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-55 : ℝ) / Z₁₁) * (55 - 54 * q a / μ)) =
        (q a ^ (-55 : ℝ) / Z₁₁) * (54 * q a / μ - 55) := by ring
    _ ≤ (q a ^ (-55 : ℝ) / Z₁₁) * (54 * q a / q a₀ - 55) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 54 * q a / μ = 54 * (q a / μ) := by ring
      have h2q0 : 54 * q a / q a₀ = 54 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-55 : ℝ) / Z₁₁) * (54 * x - 55) := by rw [hfactor]
    _ ≤ x ^ (-55 : ℝ) * (54 * x - 55) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (54 / 55) ^ 109 := rpow_neg_fiftyFive_mul_le hx

lemma neg_fiftyFive_constant_le_17_125 : (54 / 55 : ℝ) ^ 109 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fiftyFive_le_fiftyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 55 q a|) ≤ fiftyFiveCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyFivePos - 1 = fiftyFiveCap := by
    dsimp [fiftyFivePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 55 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyFivePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fiftyFive_le_fiftyFivePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fiftyFive_le ht hq ha₀ hmin ha).trans
      neg_fiftyFive_constant_le_17_125)
    one_le_fiftyFivePos one_add_negFiftyFive_le_fiftyFivePos

lemma menuMeanBound_fin_three_fiftyFive_fiftyFiveCap :
    MenuMeanBound (Fin 3) 3 55 fiftyFiveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyFive_le_fiftyFiveCap ht hcard hq

lemma universalMenuBound_three_fiftyFive_fiftyFiveCap :
    UniversalMenuBound 3 55 fiftyFiveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fiftyFive_le_fiftyFiveCap ht hcard hq

lemma universalMenuBound_three_fiftyFive_explicit :
    UniversalMenuBound 3 55
      (1327300617155932511854244402351068596366195316485892415703887 /
        1000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  simpa [fiftyFiveCap, maximumUpperFiftyFive] using
    universalMenuBound_three_fiftyFive_fiftyFiveCap

lemma sharpMenuConstant_three_fiftyFive_le_fiftyFiveCap :
    sharpMenuConstant 3 55 ≤ fiftyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fiftyFive_fiftyFiveCap

noncomputable def fiftyFiveRationalWitnessValue : ℝ := fFiftyFive maximizerUpperFiftyFive

lemma sum_abs_menuCoeff_fiftyFive_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 55
      (witnessQ maximizerUpperFiftyFive) a|) = fiftyFiveRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fiftyFive_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFiftyFive] : 1049 / 1000 ≤ maximizerUpperFiftyFive)]
  rfl

lemma fiftyFiveRationalWitnessValue_le_sharpMenuConstant :
    fiftyFiveRationalWitnessValue ≤ sharpMenuConstant 3 55 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 55) (c := fiftyFiveRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFiftyFive)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFiftyFive]) i)
    sum_abs_menuCoeff_fiftyFive_twoLevel_maximizerUpper

lemma fiftyFiveWitnessValue_le_fiftyFiveRationalWitnessValue :
    fiftyFiveWitnessValue ≤ fiftyFiveRationalWitnessValue := by
  norm_num [fiftyFiveWitnessValue, maximumLowerFiftyFive, fiftyFiveRationalWitnessValue,
    fFiftyFive, fFiftyFiveNum, fFiftyFiveDen, maximizerUpperFiftyFive]

lemma fiftyFiveWitnessValue_le_sharpMenuConstant :
    fiftyFiveWitnessValue ≤ sharpMenuConstant 3 55 :=
  fiftyFiveWitnessValue_le_fiftyFiveRationalWitnessValue.trans
    fiftyFiveRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fiftyFive_bracket_fiftyFiveCap :
    fiftyFiveWitnessValue ≤ sharpMenuConstant 3 55 ∧
      sharpMenuConstant 3 55 ≤ fiftyFiveCap :=
  ⟨fiftyFiveWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fiftyFive_le_fiftyFiveCap⟩

lemma fiftyFiveCap_bracket_width :
    fiftyFiveCap - fiftyFiveWitnessValue =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyFiveCap, fiftyFiveWitnessValue, maximumUpperFiftyFive, maximumLowerFiftyFive]

lemma fiftyFiveCap_bracket_width_lt :
    fiftyFiveCap - fiftyFiveWitnessValue <
      1 / 1000000000000000000000000000000000000000000000000000000000 := by
  rw [fiftyFiveCap_bracket_width]
  norm_num

lemma fiftyFiveCap_eq_explicit :
    fiftyFiveCap = 1327300617155932511854244402351068596366195316485892415703887 / 1000000000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyFivePos_eq_explicit :
    fiftyFivePos = 2327300617155932511854244402351068596366195316485892415703887 / 2000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyFivePos, fiftyFiveCap, maximumUpperFiftyFive]

lemma fiftyFiveCap_lt_four_thirds : fiftyFiveCap < 4 / 3 := by
  norm_num [fiftyFiveCap, maximumUpperFiftyFive]

lemma sharpMenuConstant_three_fiftyFive_lt_four_thirds :
    sharpMenuConstant 3 55 < 4 / 3 :=
  sharpMenuConstant_three_fiftyFive_le_fiftyFiveCap.trans_lt fiftyFiveCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fiftyFive_explicit :
    MenuMeanBound (Fin 3) 3 55
      (1327300617155932511854244402351068596366195316485892415703887 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fiftyFive_le_fiftyFiveCap (A := Fin 3) ht hcard hq
  norm_num [fiftyFiveCap, maximumUpperFiftyFive] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fiftyFive_bracket_explicit :
    (1327300617155932511854244402351068596366195316485892415703886 / 1000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 55 ∧
      sharpMenuConstant 3 55 ≤
        1327300617155932511854244402351068596366195316485892415703887 / 1000000000000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyFiveWitnessValue, fiftyFiveCap, maximumLowerFiftyFive, maximumUpperFiftyFive] using
    sharpMenuConstant_three_fiftyFive_bracket_fiftyFiveCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyFiveM10

import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-five: two-level scalar classification

The critical point is approximately
`1.061473190855073618157646819444511558777325639646206494881008298`,
above the `106/100` cutoff.  We classify the two-level signs on
`[106/100, ∞)`; its reciprocal `100/106` is used for the complementary
normalized-coefficient estimate.  The critical-point interval has width
`1/10^60`, and the packaged rational bracket has width `1/10^40`.
The negative coefficient bound is certified by `(44/45)^89 ≤ 17/125`.
Outside the classified region the normalized coefficient is at most
`116337/100000`.  The explicit cap is
`13272864344771376789994372750647410630270/10000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyFiveNum (r : ℝ) : ℝ :=
  r ^ 89 + 178 * r ^ 45 - 178 * r ^ 44 - 4

noncomputable def fFortyFiveDen (r : ℝ) : ℝ := (r ^ 45 + 2) * (r ^ 44 + 2)

noncomputable def fFortyFive (r : ℝ) : ℝ := fFortyFiveNum r / fFortyFiveDen r

noncomputable def critFortyFive (r : ℝ) : ℝ :=
  1936 * r ^ 90 - 2025 * r ^ 89 - 356 * r ^ 45 - 8100 * r + 7744

noncomputable def critFortyFiveDeriv (r : ℝ) : ℝ :=
  174240 * r ^ 89 - 180225 * r ^ 88 - 16020 * r ^ 44 - 8100

noncomputable def capNormFortyFive (t : ℝ) : ℝ :=
  45 / (1 + 2 * t ^ 45) - 44 / (1 + 2 * t ^ 44)

lemma menuCoeff_fortyFive_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 45 (witnessQ r) a =
      if a = 0 then
        r ^ 44 * (r ^ 45 + 90 * r - 88) / ((r ^ 45 + 2) * (r ^ 44 + 2))
      else
        (-44 * r ^ 45 + 45 * r ^ 44 + 2) / ((r ^ 45 + 2) * (r ^ 44 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyFiveDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyFiveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 44 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 44).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 44)
  have hlin : (3600 : ℝ) ≤ 174240 * r - 180225 := by linarith
  have h82 : (10 : ℝ) * r ^ 44 ≤ r ^ 88 := by
    calc
      (10 : ℝ) * r ^ 44 ≤ r ^ 44 * r ^ 44 :=
        mul_le_mul_of_nonneg_right h41 (pow_nonneg hr0 44)
      _ = r ^ 88 := by ring
  have hmul : (3600 : ℝ) * (10 * r ^ 44) ≤
      (174240 * r - 180225) * r ^ 88 := by
    apply mul_le_mul hlin h82
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 44)
    · linarith
  have hid : (174240 * r - 180225) * r ^ 88 =
      174240 * r ^ 89 - 180225 * r ^ 88 := by ring
  unfold critFortyFiveDeriv
  rw [← hid]
  nlinarith [h41]


lemma fortyFive_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -44 * r ^ 45 + 45 * r ^ 44 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h41 : (10 : ℝ) ≤ r ^ 44 :=
    (by norm_num : (10 : ℝ) ≤ (106 / 100 : ℝ) ^ 44).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 44)
  have hlin : (1 : ℝ) ≤ 44 * r - 45 := by linarith
  have hprod : (10 : ℝ) * 1 ≤ r ^ 44 * (44 * r - 45) :=
    mul_le_mul h41 hlin (by norm_num) (pow_nonneg hrpos.le 44)
  have hfactor : -44 * r ^ 45 + 45 * r ^ 44 + 2 =
      2 - r ^ 44 * (44 * r - 45) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyFiveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyFiveDen r := by
  unfold fFortyFiveDen
  positivity

lemma fFortyFive_inv_eq_capNormFortyFive {t : ℝ} (ht : 0 < t) :
    fFortyFive (1 / t) = 2 * capNormFortyFive t - 1 := by
  unfold fFortyFive fFortyFiveNum fFortyFiveDen capNormFortyFive
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty-five absolute coefficient sum is `fFortyFive`. -/
lemma sum_abs_menuCoeff_fortyFive_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 45
      (witnessQ r) a|) = fFortyFive r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 45 + 2) * (r ^ 44 + 2) := by positivity
  have hc0num : 0 < r ^ 44 * (r ^ 45 + 90 * r - 88) := by
    apply mul_pos (pow_pos hrpos 44)
    nlinarith [pow_pos hrpos 45]
  have hc0 : 0 < r ^ 44 * (r ^ 45 + 90 * r - 88) /
      ((r ^ 45 + 2) * (r ^ 44 + 2)) := div_pos hc0num hD
  have hcrnum : -44 * r ^ 45 + 45 * r ^ 44 + 2 < 0 :=
    fortyFive_negative_numerator_neg hr
  have hcr : (-(44 * r ^ 45) + 45 * r ^ 44 + 2) /
      ((r ^ 45 + 2) * (r ^ 44 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyFive_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyFive fFortyFiveNum fFortyFiveDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyFiveNum (r : ℝ) :
    HasDerivAt fFortyFiveNum (89 * r ^ 88 + 8010 * r ^ 44 - 7832 * r ^ 43) r := by
  unfold fFortyFiveNum
  convert (((hasDerivAt_pow 89 r).add ((hasDerivAt_pow 45 r).const_mul (178 : ℝ))).sub
    ((hasDerivAt_pow 44 r).const_mul (178 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyFive
      (-4 * r ^ 43 * critFortyFive r / ((r ^ 45 + 2) ^ 2 * (r ^ 44 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyFiveNum (89 * r ^ 88 + 8010 * r ^ 44 - 7832 * r ^ 43) r :=
    hasDerivAt_fFortyFiveNum r
  have hD : HasDerivAt fFortyFiveDen
      ((45 * r ^ 44) * (r ^ 44 + 2) + (r ^ 45 + 2) * (44 * r ^ 43)) r := by
    unfold fFortyFiveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 45 + 2) (45 * r ^ 44) r := by
      simpa using (hasDerivAt_pow 45 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 44 + 2) (44 * r ^ 43) r := by
      simpa using (hasDerivAt_pow 44 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyFiveDen r ≠ 0 := (fFortyFiveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyFive
  refine h.congr_deriv ?_
  unfold critFortyFive fFortyFiveNum fFortyFiveDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyFive (r : ℝ) :
    HasDerivAt critFortyFive (critFortyFiveDeriv r) r := by
  unfold critFortyFive critFortyFiveDeriv
  convert (((((hasDerivAt_pow 90 r).const_mul (1936 : ℝ)).sub
    ((hasDerivAt_pow 89 r).const_mul (2025 : ℝ))).sub
    ((hasDerivAt_pow 45 r).const_mul (356 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (8100 : ℝ))) |>.add_const 7744 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyFive : StrictMonoOn critFortyFive (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyFive r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyFive r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyFiveDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyFive : ℝ :=
  1061473190855073618157646819444511558777325639646206494881008 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortyFive : ℝ :=
  1061473190855073618157646819444511558777325639646206494881009 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortyFive_interval_width :
    maximizerUpperFortyFive - maximizerLowerFortyFive =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyFive, maximizerLowerFortyFive]

lemma critFortyFive_lower_neg : critFortyFive maximizerLowerFortyFive < 0 := by
  norm_num [critFortyFive, maximizerLowerFortyFive]

lemma critFortyFive_upper_pos : 0 < critFortyFive maximizerUpperFortyFive := by
  norm_num [critFortyFive, maximizerUpperFortyFive]

lemma exists_critFortyFive_root :
    ∃ r ∈ Ioo maximizerLowerFortyFive maximizerUpperFortyFive, critFortyFive r = 0 := by
  have hcont : ContinuousOn critFortyFive
      (Icc maximizerLowerFortyFive maximizerUpperFortyFive) := by
    unfold critFortyFive
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyFive maximizerLowerFortyFive)
      (critFortyFive maximizerUpperFortyFive) := by
    constructor
    · exact critFortyFive_lower_neg.le
    · exact critFortyFive_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyFive, maximizerUpperFortyFive] :
      maximizerLowerFortyFive ≤ maximizerUpperFortyFive) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyFive := by
    intro h
    subst r
    exact (ne_of_lt critFortyFive_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyFive := by
    intro h
    subst r
    exact (ne_of_gt critFortyFive_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyFive_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyFive r₀ = 0) : critFortyFive r < 0 := by
  have hlt := strictMonoOn_critFortyFive hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyFive_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyFive r₀ = 0) : 0 < critFortyFive r := by
  have hlt := strictMonoOn_critFortyFive hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyFive_Ici : ContinuousOn fFortyFive (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fFortyFive (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyFive_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critFortyFive r₀ = 0) : 0 < deriv fFortyFive r := by
  rw [(hasDerivAt_fFortyFive (by linarith : 0 < r)).deriv]
  have hcrit := critFortyFive_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 43 * critFortyFive r := by
    have hpos : 0 < (4 * r ^ 43) * (-critFortyFive r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyFive_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyFive r₀ = 0) : deriv fFortyFive r < 0 := by
  rw [(hasDerivAt_fFortyFive (by linarith : 0 < r)).deriv]
  have hcrit := critFortyFive_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 43 * critFortyFive r < 0 := by
    have hpos : 0 < (4 * r ^ 43) * critFortyFive r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyFive maximizerUpperFortyFive,
      critFortyFive r₀ = 0 ∧
      IsMaxOn fFortyFive (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyFive r < fFortyFive r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyFive_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerFortyFive := by
      norm_num [maximizerLowerFortyFive]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyFive (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fFortyFive_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyFive_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyFive (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyFive_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyFive_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyFiveNum (r : ℝ) : ℝ :=
  89 * r ^ 45 + 8010 * r - 7832

noncomputable def criticalValueFortyFiveDen (r : ℝ) : ℝ :=
  89 * r ^ 45 + 90 * r + 88

noncomputable def criticalValueFortyFive (r : ℝ) : ℝ :=
  criticalValueFortyFiveNum r / criticalValueFortyFiveDen r

lemma criticalValueFortyFiveDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyFiveDen r := by
  unfold criticalValueFortyFiveDen
  positivity

lemma fFortyFive_eq_criticalValueFortyFive_of_critFortyFive_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyFive r = 0) : fFortyFive r = criticalValueFortyFive r := by
  have hD : 0 < fFortyFiveDen r := fFortyFiveDen_pos hr
  have hB : 0 < criticalValueFortyFiveDen r := criticalValueFortyFiveDen_pos hr.le
  change fFortyFiveNum r / fFortyFiveDen r = criticalValueFortyFiveNum r / criticalValueFortyFiveDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyFiveNum r * criticalValueFortyFiveDen r -
      criticalValueFortyFiveNum r * fFortyFiveDen r = 4 * critFortyFive r := by
    unfold fFortyFiveNum fFortyFiveDen criticalValueFortyFiveNum criticalValueFortyFiveDen critFortyFive
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyFiveNum (r : ℝ) :
    HasDerivAt criticalValueFortyFiveNum (4005 * r ^ 44 + 8010) r := by
  unfold criticalValueFortyFiveNum
  convert (((hasDerivAt_pow 45 r).const_mul (89 : ℝ)).add
    ((hasDerivAt_id r).const_mul (8010 : ℝ))) |>.sub_const 7832 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyFiveDen (r : ℝ) :
    HasDerivAt criticalValueFortyFiveDen (4005 * r ^ 44 + 90) r := by
  unfold criticalValueFortyFiveDen
  convert (((hasDerivAt_pow 45 r).const_mul (89 : ℝ)).add
    ((hasDerivAt_id r).const_mul (90 : ℝ))) |>.add_const 88 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyFive {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyFive
      (704880 * (-44 * r ^ 45 + 45 * r ^ 44 + 2) / (criticalValueFortyFiveDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyFiveNum (4005 * r ^ 44 + 8010) r :=
    hasDerivAt_criticalValueFortyFiveNum r
  have hD : HasDerivAt criticalValueFortyFiveDen (4005 * r ^ 44 + 90) r :=
    hasDerivAt_criticalValueFortyFiveDen r
  have hne : criticalValueFortyFiveDen r ≠ 0 := (criticalValueFortyFiveDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyFive
  refine h.congr_deriv ?_
  have hB : 0 < 89 * r ^ 45 + 90 * r + 88 := by positivity
  unfold criticalValueFortyFiveNum criticalValueFortyFiveDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyFive :
    StrictAntiOn criticalValueFortyFive (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyFive (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyFive hr0).deriv]
    have hnum : 704880 * (-44 * r ^ 45 + 45 * r ^ 44 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyFive_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyFiveDen_pos hr0))


noncomputable def maximumLowerFortyFive : ℝ :=
  13272864344771376789994372750647410630269 / 10000000000000000000000000000000000000000
noncomputable def maximumUpperFortyFive : ℝ :=
  13272864344771376789994372750647410630270 / 10000000000000000000000000000000000000000
noncomputable def fortyFiveWitnessValue : ℝ :=
  13272864344771376789994372750647410630269 / 10000000000000000000000000000000000000000
noncomputable def fortyFiveCap : ℝ := maximumUpperFortyFive
noncomputable def fortyFivePos : ℝ := (fortyFiveCap + 1) / 2

lemma maximumLowerFortyFive_le_criticalValueFortyFive_upper :
    maximumLowerFortyFive ≤ criticalValueFortyFive maximizerUpperFortyFive := by
  norm_num [maximumLowerFortyFive, criticalValueFortyFive, criticalValueFortyFiveNum,
    criticalValueFortyFiveDen, maximizerUpperFortyFive]

lemma criticalValueFortyFive_lower_le_maximumUpperFortyFive :
    criticalValueFortyFive maximizerLowerFortyFive ≤ maximumUpperFortyFive := by
  norm_num [maximumUpperFortyFive, criticalValueFortyFive, criticalValueFortyFiveNum,
    criticalValueFortyFiveDen, maximizerLowerFortyFive]

lemma fFortyFive_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyFive maximizerUpperFortyFive)
    (hroot : critFortyFive r₀ = 0) :
    maximumLowerFortyFive ≤ fFortyFive r₀ ∧ fFortyFive r₀ ≤ maximumUpperFortyFive := by
  have hLdom : 106 / 100 ≤ maximizerLowerFortyFive := by
    norm_num [maximizerLowerFortyFive]
  have hUdom : 106 / 100 ≤ maximizerUpperFortyFive := by
    norm_num [maximizerUpperFortyFive]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyFive_eq_criticalValueFortyFive_of_critFortyFive_eq_zero hrpos hroot
  have hlower : criticalValueFortyFive maximizerUpperFortyFive ≤ fFortyFive r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyFive hrdom hUdom hr₀.2).le
  have hupper : fFortyFive r₀ ≤ criticalValueFortyFive maximizerLowerFortyFive := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyFive hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyFive_le_criticalValueFortyFive_upper.trans hlower,
    hupper.trans criticalValueFortyFive_lower_le_maximumUpperFortyFive⟩

theorem exists_twoLevelFortyFive_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyFive maximizerUpperFortyFive,
      critFortyFive r₀ = 0 ∧
      IsMaxOn fFortyFive (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fFortyFive r < fFortyFive r₀) ∧
      maximumLowerFortyFive ≤ fFortyFive r₀ ∧ fFortyFive r₀ ≤ maximumUpperFortyFive := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyFive_unique_maximizer
  have hbounds := fFortyFive_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyFive_value_width :
    maximumUpperFortyFive - maximumLowerFortyFive =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortyFive, maximumLowerFortyFive]

lemma fFortyFive_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fFortyFive r ≤ sharpMenuConstant 3 45 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 45) (c := fFortyFive r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyFive_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyFive_le_sharpMenuConstant :
    maximumLowerFortyFive ≤ sharpMenuConstant 3 45 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyFive_root
  have hLdom : 106 / 100 ≤ maximizerLowerFortyFive := by
    norm_num [maximizerLowerFortyFive]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyFive_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyFive_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`116337/100000`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortyFiveSign (t : ℝ) : ℝ :=
  7744 * t ^ 90 - 8100 * t ^ 89 - 356 * t ^ 45 - 2025 * t + 1936

lemma hasDerivAt_capNormFortyFiveSign (t : ℝ) :
    HasDerivAt capNormFortyFiveSign
      (696960 * t ^ 89 - 720900 * t ^ 88 - 16020 * t ^ 44 - 2025) t := by
  unfold capNormFortyFiveSign
  convert (((((hasDerivAt_pow 90 t).const_mul (7744 : ℝ)).sub
    ((hasDerivAt_pow 89 t).const_mul (8100 : ℝ))).sub
    ((hasDerivAt_pow 45 t).const_mul (356 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2025 : ℝ))) |>.add_const 1936 using 1 <;>
    norm_num <;> ring

lemma capNormFortyFiveSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    696960 * t ^ 89 - 720900 * t ^ 88 - 16020 * t ^ 44 - 2025 < 0 := by
  have hpow : t ^ 89 ≤ t ^ 88 := by
    rw [show 89 = 88 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 88]
  have h41 := pow_nonneg ht0 44
  have h82 := pow_nonneg ht0 88
  nlinarith

lemma strictAntiOn_capNormFortyFiveSign :
    StrictAntiOn capNormFortyFiveSign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyFiveSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyFiveSign t).deriv]
    exact capNormFortyFiveSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyFiveSign_endpoint_neg :
    capNormFortyFiveSign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortyFiveSign]

lemma hasDerivAt_capNormFortyFive {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyFive
      (2 * t ^ 43 * capNormFortyFiveSign t /
        ((1 + 2 * t ^ 45) ^ 2 * (1 + 2 * t ^ 44) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 45) (90 * t ^ 44) t := by
    convert ((hasDerivAt_pow 45 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 44) (88 * t ^ 43) t := by
    convert ((hasDerivAt_pow 44 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 45 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 44 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (45 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (44 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyFive
  refine h.congr_deriv ?_
  unfold capNormFortyFiveSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyFive_Icc :
    StrictAntiOn capNormFortyFive (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyFive (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyFive ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortyFiveSign t < 0 :=
      (strictAntiOn_capNormFortyFiveSign hleft hmem ht.1).trans
        capNormFortyFiveSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 45 := by positivity
    have hB : 0 < 1 + 2 * t ^ 44 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 43) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyFive_endpoint_le_complementCap :
    capNormFortyFive (100 / 106 : ℝ) ≤ 116337 / 100000 := by
  norm_num [capNormFortyFive]

lemma capNormFortyFive_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyFive t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 45 := by positivity
  have hB : 0 < 1 + 2 * t ^ 44 := by positivity
  have hg : capNormFortyFive t =
      (1 + 90 * t ^ 44 - 88 * t ^ 45) /
        ((1 + 2 * t ^ 45) * (1 + 2 * t ^ 44)) := by
    unfold capNormFortyFive
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 45 * t - 44 + 2 * t ^ 45 := by
    nlinarith [pow_nonneg ht0 45]
  have hfactor : (1 + 2 * t ^ 45) * (1 + 2 * t ^ 44) -
      (1 + 90 * t ^ 44 - 88 * t ^ 45) =
      2 * t ^ 44 * (45 * t - 44 + 2 * t ^ 45) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 45) * (1 + 2 * t ^ 44) -
      (1 + 90 * t ^ 44 - 88 * t ^ 45) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyFive_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormFortyFive t ≤ 116337 / 100000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyFive_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyFive_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyFive_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 116337 / 100000)


lemma one_le_fortyFivePos : 1 ≤ fortyFivePos := by
  norm_num [fortyFivePos, fortyFiveCap, maximumUpperFortyFive]

lemma complementCap_le_fortyFivePos : 116337 / 100000 ≤ fortyFivePos := by
  norm_num [fortyFivePos, fortyFiveCap, maximumUpperFortyFive]

lemma one_add_negFortyFive_le_fortyFivePos : 1 + 17 / 125 ≤ fortyFivePos := by
  norm_num [fortyFivePos, fortyFiveCap, maximumUpperFortyFive]

lemma capNormFortyFive_le_fortyFivePos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyFive t ≤ fortyFivePos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyFive 0 = 1 := by norm_num [capNormFortyFive]
      rw [h0]
      exact one_le_fortyFivePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyFive_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFortyFive (1 / t) ≤ fFortyFive r₀ := hmax hmem
      rw [fFortyFive_inv_eq_capNormFortyFive htpos] at hle
      have hup' : fFortyFive r₀ ≤ fortyFiveCap := by simpa [fortyFiveCap] using hup
      dsimp [fortyFivePos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyFive_le_complementCap hlarge).trans complementCap_le_fortyFivePos


lemma power_mean_fortyFive_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 44 + v ^ 44) ^ 45 ≤ 2 * (u ^ 45 + v ^ 45) ^ 44 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 44, v ^ 44]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (45 : ℝ) / 44) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 44) ^ ((45 : ℝ) / 44) = u ^ 45 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 44) ^ ((45 : ℝ) / 44) = v ^ 45 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 44 + 1 / 2 * v ^ 44
  let B : ℝ := 1 / 2 * u ^ 45 + 1 / 2 * v ^ 45
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((45 : ℝ) / 44) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 44
  have hleft : (A ^ ((45 : ℝ) / 44)) ^ (44 : ℕ) = A ^ (45 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 44 + 1 / 2 * v ^ 44 = (u ^ 44 + v ^ 44) / 2 by ring,
    show 1 / 2 * u ^ 45 + 1 / 2 * v ^ 45 = (u ^ 45 + v ^ 45) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyFive_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 45 q a =
      45 / (∑ b ∈ t, (q a / q b) ^ 45) -
        44 / (∑ b ∈ t, (q a / q b) ^ 44) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-44 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-45 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 44 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 45 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-44 : ℝ) = ((q b) ^ 44)⁻¹ := by
    rw [show (-44 : ℝ) = -((44 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-45 : ℝ) = ((q b) ^ 45)⁻¹ := by
    rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 44) =
      q a ^ 44 * ∑ b ∈ t, q b ^ (-44 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 44) = ∑ b ∈ t, q a ^ 44 * ((q b) ^ 44)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 44 * ∑ b ∈ t, ((q b) ^ 44)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 44 * ∑ b ∈ t, q b ^ (-44 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 45) =
      q a ^ 45 * ∑ b ∈ t, q b ^ (-45 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 45) = ∑ b ∈ t, q a ^ 45 * ((q b) ^ 45)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 45 * ∑ b ∈ t, ((q b) ^ 45)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 45 * ∑ b ∈ t, q b ^ (-45 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-five coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyFive_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 45 q a =
      45 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45) -
        44 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 44) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 44) =
          (q a / q a) ^ 44 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 44) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 44 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 45) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 45) =
          (q a / q a) ^ 45 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 45) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 45 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyFive_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-five coefficient on at most three actions is at most
`fortyFivePos`. -/
lemma menuCoeff_fortyFive_le_fortyFivePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 45 q a ≤ fortyFivePos := by
  classical
  rw [menuCoeff_fortyFive_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 44) (c := fortyFivePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyFive_two hu hv)
      (fun u hu => by simpa [capNormFortyFive] using capNormFortyFive_le_fortyFivePos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

namespace SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-44 : ℝ)) / (∑ a ∈ t, q a ^ (-45 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-45 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-45 : ℝ) ≤ q a ^ (-44 : ℝ) := by
    intro a ha
    rw [show (-44 : ℝ) = 1 + (-45) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyFive_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 45 q a =
      (q a ^ (-45 : ℝ) / (∑ b ∈ t, q b ^ (-45 : ℝ))) *
        (45 - 44 * q a / ((∑ b ∈ t, q b ^ (-44 : ℝ)) /
          (∑ b ∈ t, q b ^ (-45 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-44 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-45 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-44 : ℝ) = q a * q a ^ (-45 : ℝ) := by
    rw [show (-44 : ℝ) = 1 + (-45) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (45/44)^2`. -/
lemma bernoulliFortyFive_left_identity (x : ℝ) :
    (44 / 45 : ℝ) ^ 89 * ((45 / 44 : ℝ) ^ 2) ^ 45 *
      (1 + 45 * (x / ((45 / 44 : ℝ) ^ 2) - 1)) = 44 * x - 45 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyFive_right_identity (x : ℝ) :
    (44 / 45 : ℝ) ^ 89 * ((45 / 44 : ℝ) ^ 2) ^ 45 *
      (x / ((45 / 44 : ℝ) ^ 2)) ^ 45 =
    (44 / 45 : ℝ) ^ 89 * x ^ 45 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyFive_mul_le {x : ℝ} (hx : 45 / 44 ≤ x) :
    x ^ (-45 : ℝ) * (44 * x - 45) ≤ (44 / 45 : ℝ) ^ 89 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-45 : ℝ) = (x ^ (45 : ℕ))⁻¹ := by
    rw [show (-45 : ℝ) = -((45 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (45 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((45 / 44 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((45 / 44 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 45
  have hM : 0 ≤ (44 / 45 : ℝ) ^ 89 * ((45 / 44 : ℝ) ^ 2) ^ 45 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyFive_left_identity, bernoulliFortyFive_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyFive_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 45 q a ≤ (44 / 45) ^ 89 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-44 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-45 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-45 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 45 q a =
      (q a ^ (-45 : ℝ) / Z₁₁) * (45 - 44 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyFive_eq_ratio ht hq ha
  have hM : 0 ≤ (44 / 45 : ℝ) ^ 89 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 45 q a
  · linarith
  have hcneg : menuCoeff t 45 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-45 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 45 - 44 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-45 : ℝ) / Z₁₁) * (45 - 44 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (45 : ℝ) / 44 < q a / μ := by
    have h1 : 45 < (44 * q a) / μ := by linarith [hbracket]
    have h2 : 45 * μ < 44 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 45 / 44 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-45 : ℝ) = q a₀ ^ (-45 : ℝ) * x ^ (-45 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-45 : ℝ) / Z₁₁ ≤ x ^ (-45 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-45 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 44 * q a / q a₀ - 45 = 44 * x - 45 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-45 : ℝ) / Z₁₁) * (45 - 44 * q a / μ)) =
        (q a ^ (-45 : ℝ) / Z₁₁) * (44 * q a / μ - 45) := by ring
    _ ≤ (q a ^ (-45 : ℝ) / Z₁₁) * (44 * q a / q a₀ - 45) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 44 * q a / μ = 44 * (q a / μ) := by ring
      have h2q0 : 44 * q a / q a₀ = 44 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-45 : ℝ) / Z₁₁) * (44 * x - 45) := by rw [hfactor]
    _ ≤ x ^ (-45 : ℝ) * (44 * x - 45) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (44 / 45) ^ 89 := rpow_neg_fortyFive_mul_le hx

lemma neg_fortyFive_constant_le_17_125 : (44 / 45 : ℝ) ^ 89 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyFive_le_fortyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 45 q a|) ≤ fortyFiveCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyFivePos - 1 = fortyFiveCap := by
    dsimp [fortyFivePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 45 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyFivePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyFive_le_fortyFivePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyFive_le ht hq ha₀ hmin ha).trans
      neg_fortyFive_constant_le_17_125)
    one_le_fortyFivePos one_add_negFortyFive_le_fortyFivePos

lemma menuMeanBound_fin_three_fortyFive_fortyFiveCap :
    MenuMeanBound (Fin 3) 3 45 fortyFiveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyFive_le_fortyFiveCap ht hcard hq

lemma universalMenuBound_three_fortyFive_fortyFiveCap :
    UniversalMenuBound 3 45 fortyFiveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyFive_le_fortyFiveCap ht hcard hq

lemma sharpMenuConstant_three_fortyFive_le_fortyFiveCap :
    sharpMenuConstant 3 45 ≤ fortyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyFive_fortyFiveCap

noncomputable def fortyFiveRationalWitnessValue : ℝ := fFortyFive maximizerUpperFortyFive

lemma sum_abs_menuCoeff_fortyFive_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 45
      (witnessQ maximizerUpperFortyFive) a|) = fortyFiveRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyFive_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyFive] : 106 / 100 ≤ maximizerUpperFortyFive)]
  rfl

lemma fortyFiveRationalWitnessValue_le_sharpMenuConstant :
    fortyFiveRationalWitnessValue ≤ sharpMenuConstant 3 45 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 45) (c := fortyFiveRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyFive)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyFive]) i)
    sum_abs_menuCoeff_fortyFive_twoLevel_maximizerUpper

lemma fortyFiveWitnessValue_le_fortyFiveRationalWitnessValue :
    fortyFiveWitnessValue ≤ fortyFiveRationalWitnessValue := by
  norm_num [fortyFiveWitnessValue, maximumLowerFortyFive, fortyFiveRationalWitnessValue,
    fFortyFive, fFortyFiveNum, fFortyFiveDen, maximizerUpperFortyFive]

lemma fortyFiveWitnessValue_le_sharpMenuConstant :
    fortyFiveWitnessValue ≤ sharpMenuConstant 3 45 :=
  fortyFiveWitnessValue_le_fortyFiveRationalWitnessValue.trans
    fortyFiveRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyFive_bracket_fortyFiveCap :
    fortyFiveWitnessValue ≤ sharpMenuConstant 3 45 ∧
      sharpMenuConstant 3 45 ≤ fortyFiveCap :=
  ⟨fortyFiveWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyFive_le_fortyFiveCap⟩

lemma fortyFiveCap_bracket_width :
    fortyFiveCap - fortyFiveWitnessValue =
      1 / 10000000000000000000000000000000000000000 := by
  norm_num [fortyFiveCap, fortyFiveWitnessValue, maximumUpperFortyFive, maximumLowerFortyFive]

lemma fortyFiveCap_eq_explicit :
    fortyFiveCap = 13272864344771376789994372750647410630270 / 10000000000000000000000000000000000000000 := by
  rfl

lemma fortyFivePos_eq_explicit :
    fortyFivePos = 23272864344771376789994372750647410630270 / 20000000000000000000000000000000000000000 := by
  norm_num [fortyFivePos, fortyFiveCap, maximumUpperFortyFive]

lemma fortyFiveCap_lt_four_thirds : fortyFiveCap < 4 / 3 := by
  norm_num [fortyFiveCap, maximumUpperFortyFive]

lemma sharpMenuConstant_three_fortyFive_lt_four_thirds :
    sharpMenuConstant 3 45 < 4 / 3 :=
  sharpMenuConstant_three_fortyFive_le_fortyFiveCap.trans_lt fortyFiveCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyFive_explicit :
    MenuMeanBound (Fin 3) 3 45
      (13272864344771376789994372750647410630270 / 10000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyFive_le_fortyFiveCap (A := Fin 3) ht hcard hq
  norm_num [fortyFiveCap, maximumUpperFortyFive] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyFive_bracket_explicit :
    (13272864344771376789994372750647410630269 / 10000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 45 ∧
      sharpMenuConstant 3 45 ≤
        13272864344771376789994372750647410630270 / 10000000000000000000000000000000000000000 := by
  simpa only [fortyFiveWitnessValue, fortyFiveCap, maximumLowerFortyFive, maximumUpperFortyFive] using
    sharpMenuConstant_three_fortyFive_bracket_fortyFiveCap

end SafeAgents.Rough.Cap4.ThreeActionFortyFiveM10Precision40

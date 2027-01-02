import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty-eight: two-level scalar classification

The critical point is approximately
`1.057480931992457477601474771413924659149395087342381141325828592661666045686184644726063470968650398`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
the cutoff `53/50` from exponent forty-six is too high (the maximizer lies
strictly below it), while `21/20` is valid.  The reciprocal `20/21` is used
for the complementary normalized-coefficient estimate.  The critical-point interval has width `1/10^60`, and the
packaged rational bracket has width `1/10^50`, strictly below `1/10^40`.  The negative coefficient
bound is certified by `(47/48)^95 ≤ 17/125`.  Outside the classified
region the normalized coefficient is at most `2909/2500`.  The explicit
cap is
`132729163967808095335090381927109211774498336689480/100000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyEightNum (r : ℝ) : ℝ :=
  r ^ 95 + 190 * r ^ 48 - 190 * r ^ 47 - 4

noncomputable def fFortyEightDen (r : ℝ) : ℝ := (r ^ 48 + 2) * (r ^ 47 + 2)

noncomputable def fFortyEight (r : ℝ) : ℝ := fFortyEightNum r / fFortyEightDen r

noncomputable def critFortyEight (r : ℝ) : ℝ :=
  2209 * r ^ 96 - 2304 * r ^ 95 - 380 * r ^ 48 - 9216 * r + 8836

noncomputable def critFortyEightDeriv (r : ℝ) : ℝ :=
  212064 * r ^ 95 - 218880 * r ^ 94 - 18240 * r ^ 47 - 9216

noncomputable def capNormFortyEight (t : ℝ) : ℝ :=
  48 / (1 + 2 * t ^ 48) - 47 / (1 + 2 * t ^ 47)

lemma menuCoeff_fortyEight_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 48 (witnessQ r) a =
      if a = 0 then
        r ^ 47 * (r ^ 48 + 96 * r - 94) / ((r ^ 48 + 2) * (r ^ 47 + 2))
      else
        (-47 * r ^ 48 + 48 * r ^ 47 + 2) / ((r ^ 48 + 2) * (r ^ 47 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyEightDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFortyEightDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 47 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 47).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 47)
  have hlin : (3787 : ℝ) ≤ 212064 * r - 218880 := by linarith
  have hp0 : 0 ≤ r ^ 47 := pow_nonneg hr0 47
  have hp2 : 0 ≤ (r ^ 47) ^ 2 := sq_nonneg _
  have hstep1 : (3787 : ℝ) * (r ^ 47) ^ 2 ≤
      (212064 * r - 218880) * (r ^ 47) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (9 : ℝ) * r ^ 47 ≤ (r ^ 47) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h47 hp0
  have hstep2 : (3787 * 9 : ℝ) * r ^ 47 ≤ (3787 : ℝ) * (r ^ 47) ^ 2 := by
    nlinarith [hsq]
  have hed : critFortyEightDeriv r =
      (212064 * r - 218880) * (r ^ 47) ^ 2 - 18240 * r ^ 47 - 9216 := by
    unfold critFortyEightDeriv
    ring
  have hlow : (15843 : ℝ) * r ^ 47 - 9216 ≤ critFortyEightDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h47]


lemma fortyEight_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -47 * r ^ 48 + 48 * r ^ 47 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 47 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 47).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 47)
  have hlin : (1 : ℝ) ≤ 47 * r - 48 := by linarith
  have hprod : (9 : ℝ) * 1 ≤ r ^ 47 * (47 * r - 48) :=
    mul_le_mul h47 hlin (by norm_num) (pow_nonneg hrpos.le 47)
  have hfactor : -47 * r ^ 48 + 48 * r ^ 47 + 2 =
      2 - r ^ 47 * (47 * r - 48) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyEightDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyEightDen r := by
  unfold fFortyEightDen
  positivity

lemma fFortyEight_inv_eq_capNormFortyEight {t : ℝ} (ht : 0 < t) :
    fFortyEight (1 / t) = 2 * capNormFortyEight t - 1 := by
  unfold fFortyEight fFortyEightNum fFortyEightDen capNormFortyEight
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-forty-eight absolute coefficient sum is `fFortyEight`. -/
lemma sum_abs_menuCoeff_fortyEight_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 48
      (witnessQ r) a|) = fFortyEight r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 48 + 2) * (r ^ 47 + 2) := by positivity
  have hc0num : 0 < r ^ 47 * (r ^ 48 + 96 * r - 94) := by
    apply mul_pos (pow_pos hrpos 47)
    nlinarith [pow_pos hrpos 48, hr]
  have hc0 : 0 < r ^ 47 * (r ^ 48 + 96 * r - 94) /
      ((r ^ 48 + 2) * (r ^ 47 + 2)) := div_pos hc0num hD
  have hcrnum : -47 * r ^ 48 + 48 * r ^ 47 + 2 < 0 :=
    fortyEight_negative_numerator_neg hr
  have hcr : (-(47 * r ^ 48) + 48 * r ^ 47 + 2) /
      ((r ^ 48 + 2) * (r ^ 47 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fortyEight_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFortyEight fFortyEightNum fFortyEightDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyEightNum (r : ℝ) :
    HasDerivAt fFortyEightNum (95 * r ^ 94 + 9120 * r ^ 47 - 8930 * r ^ 46) r := by
  unfold fFortyEightNum
  convert (((hasDerivAt_pow 95 r).add ((hasDerivAt_pow 48 r).const_mul (190 : ℝ))).sub
    ((hasDerivAt_pow 47 r).const_mul (190 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFortyEight {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFortyEight
      (-4 * r ^ 46 * critFortyEight r / ((r ^ 48 + 2) ^ 2 * (r ^ 47 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyEightNum (95 * r ^ 94 + 9120 * r ^ 47 - 8930 * r ^ 46) r :=
    hasDerivAt_fFortyEightNum r
  have hD : HasDerivAt fFortyEightDen
      ((48 * r ^ 47) * (r ^ 47 + 2) + (r ^ 48 + 2) * (47 * r ^ 46)) r := by
    unfold fFortyEightDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 48 + 2) (48 * r ^ 47) r := by
      simpa using (hasDerivAt_pow 48 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 47 + 2) (47 * r ^ 46) r := by
      simpa using (hasDerivAt_pow 47 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyEightDen r ≠ 0 := (fFortyEightDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFortyEight
  refine h.congr_deriv ?_
  unfold critFortyEight fFortyEightNum fFortyEightDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFortyEight (r : ℝ) :
    HasDerivAt critFortyEight (critFortyEightDeriv r) r := by
  unfold critFortyEight critFortyEightDeriv
  convert (((((hasDerivAt_pow 96 r).const_mul (2209 : ℝ)).sub
    ((hasDerivAt_pow 95 r).const_mul (2304 : ℝ))).sub
    ((hasDerivAt_pow 48 r).const_mul (380 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (9216 : ℝ))) |>.add_const 8836 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFortyEight : StrictMonoOn critFortyEight (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFortyEight r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFortyEight r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFortyEightDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFortyEight : ℝ :=
  1057480931992457477601474771413924659149395087342381141325828 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFortyEight : ℝ :=
  1057480931992457477601474771413924659149395087342381141325829 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFortyEight_interval_width :
    maximizerUpperFortyEight - maximizerLowerFortyEight =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFortyEight, maximizerLowerFortyEight]

lemma maximizerUpperFortyEight_lt_53_50 :
    maximizerUpperFortyEight < 53 / 50 := by
  norm_num [maximizerUpperFortyEight]

lemma critFortyEight_lower_neg : critFortyEight maximizerLowerFortyEight < 0 := by
  norm_num [critFortyEight, maximizerLowerFortyEight]

lemma critFortyEight_upper_pos : 0 < critFortyEight maximizerUpperFortyEight := by
  norm_num [critFortyEight, maximizerUpperFortyEight]

lemma exists_critFortyEight_root :
    ∃ r ∈ Ioo maximizerLowerFortyEight maximizerUpperFortyEight, critFortyEight r = 0 := by
  have hcont : ContinuousOn critFortyEight
      (Icc maximizerLowerFortyEight maximizerUpperFortyEight) := by
    unfold critFortyEight
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFortyEight maximizerLowerFortyEight)
      (critFortyEight maximizerUpperFortyEight) := by
    constructor
    · exact critFortyEight_lower_neg.le
    · exact critFortyEight_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFortyEight, maximizerUpperFortyEight] :
      maximizerLowerFortyEight ≤ maximizerUpperFortyEight) hcont hzero
  have hrlow : r ≠ maximizerLowerFortyEight := by
    intro h
    subst r
    exact (ne_of_lt critFortyEight_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFortyEight := by
    intro h
    subst r
    exact (ne_of_gt critFortyEight_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFortyEight_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortyEight r₀ = 0) : critFortyEight r < 0 := by
  have hlt := strictMonoOn_critFortyEight hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFortyEight_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyEight r₀ = 0) : 0 < critFortyEight r := by
  have hlt := strictMonoOn_critFortyEight hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFortyEight_Ici : ContinuousOn fFortyEight (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFortyEight (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFortyEight_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFortyEight r₀ = 0) : 0 < deriv fFortyEight r := by
  rw [(hasDerivAt_fFortyEight (by linarith : 0 < r)).deriv]
  have hcrit := critFortyEight_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 46 * critFortyEight r := by
    have hpos : 0 < (4 * r ^ 46) * (-critFortyEight r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFortyEight_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFortyEight r₀ = 0) : deriv fFortyEight r < 0 := by
  rw [(hasDerivAt_fFortyEight (by linarith : 0 < r)).deriv]
  have hcrit := critFortyEight_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 46 * critFortyEight r < 0 := by
    have hpos : 0 < (4 * r ^ 46) * critFortyEight r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFortyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFortyEight maximizerUpperFortyEight,
      critFortyEight r₀ = 0 ∧
      IsMaxOn fFortyEight (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortyEight r < fFortyEight r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyEight_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFortyEight := by
      norm_num [maximizerLowerFortyEight]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFortyEight (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFortyEight_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFortyEight_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFortyEight (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFortyEight_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFortyEight_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFortyEightNum (r : ℝ) : ℝ :=
  95 * r ^ 48 + 9120 * r - 8930

noncomputable def criticalValueFortyEightDen (r : ℝ) : ℝ :=
  95 * r ^ 48 + 96 * r + 94

noncomputable def criticalValueFortyEight (r : ℝ) : ℝ :=
  criticalValueFortyEightNum r / criticalValueFortyEightDen r

lemma criticalValueFortyEightDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyEightDen r := by
  unfold criticalValueFortyEightDen
  positivity

lemma fFortyEight_eq_criticalValueFortyEight_of_critFortyEight_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFortyEight r = 0) : fFortyEight r = criticalValueFortyEight r := by
  have hD : 0 < fFortyEightDen r := fFortyEightDen_pos hr
  have hB : 0 < criticalValueFortyEightDen r := criticalValueFortyEightDen_pos hr.le
  change fFortyEightNum r / fFortyEightDen r = criticalValueFortyEightNum r / criticalValueFortyEightDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyEightNum r * criticalValueFortyEightDen r -
      criticalValueFortyEightNum r * fFortyEightDen r = 4 * critFortyEight r := by
    unfold fFortyEightNum fFortyEightDen criticalValueFortyEightNum criticalValueFortyEightDen critFortyEight
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyEightNum (r : ℝ) :
    HasDerivAt criticalValueFortyEightNum (4560 * r ^ 47 + 9120) r := by
  unfold criticalValueFortyEightNum
  convert (((hasDerivAt_pow 48 r).const_mul (95 : ℝ)).add
    ((hasDerivAt_id r).const_mul (9120 : ℝ))) |>.sub_const 8930 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyEightDen (r : ℝ) :
    HasDerivAt criticalValueFortyEightDen (4560 * r ^ 47 + 96) r := by
  unfold criticalValueFortyEightDen
  convert (((hasDerivAt_pow 48 r).const_mul (95 : ℝ)).add
    ((hasDerivAt_id r).const_mul (96 : ℝ))) |>.add_const 94 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyEight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFortyEight
      (857280 * (-47 * r ^ 48 + 48 * r ^ 47 + 2) / (criticalValueFortyEightDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyEightNum (4560 * r ^ 47 + 9120) r :=
    hasDerivAt_criticalValueFortyEightNum r
  have hD : HasDerivAt criticalValueFortyEightDen (4560 * r ^ 47 + 96) r :=
    hasDerivAt_criticalValueFortyEightDen r
  have hne : criticalValueFortyEightDen r ≠ 0 := (criticalValueFortyEightDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFortyEight
  refine h.congr_deriv ?_
  have hB : 0 < 95 * r ^ 48 + 96 * r + 94 := by positivity
  unfold criticalValueFortyEightNum criticalValueFortyEightDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFortyEight :
    StrictAntiOn criticalValueFortyEight (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFortyEight (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFortyEight hr0).deriv]
    have hnum : 857280 * (-47 * r ^ 48 + 48 * r ^ 47 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fortyEight_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyEightDen_pos hr0))


noncomputable def maximumLowerFortyEight : ℝ :=
  132729163967808095335090381927109211774498336689479 / 100000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFortyEight : ℝ :=
  132729163967808095335090381927109211774498336689480 / 100000000000000000000000000000000000000000000000000
noncomputable def fortyEightWitnessValue : ℝ :=
  132729163967808095335090381927109211774498336689479 / 100000000000000000000000000000000000000000000000000
noncomputable def fortyEightCap : ℝ := maximumUpperFortyEight
noncomputable def fortyEightPos : ℝ := (fortyEightCap + 1) / 2

lemma maximumLowerFortyEight_le_criticalValueFortyEight_upper :
    maximumLowerFortyEight ≤ criticalValueFortyEight maximizerUpperFortyEight := by
  norm_num [maximumLowerFortyEight, criticalValueFortyEight, criticalValueFortyEightNum,
    criticalValueFortyEightDen, maximizerUpperFortyEight]

lemma criticalValueFortyEight_lower_le_maximumUpperFortyEight :
    criticalValueFortyEight maximizerLowerFortyEight ≤ maximumUpperFortyEight := by
  norm_num [maximumUpperFortyEight, criticalValueFortyEight, criticalValueFortyEightNum,
    criticalValueFortyEightDen, maximizerLowerFortyEight]

lemma fFortyEight_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFortyEight maximizerUpperFortyEight)
    (hroot : critFortyEight r₀ = 0) :
    maximumLowerFortyEight ≤ fFortyEight r₀ ∧ fFortyEight r₀ ≤ maximumUpperFortyEight := by
  have hLdom : 21 / 20 ≤ maximizerLowerFortyEight := by
    norm_num [maximizerLowerFortyEight]
  have hUdom : 21 / 20 ≤ maximizerUpperFortyEight := by
    norm_num [maximizerUpperFortyEight]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFortyEight_eq_criticalValueFortyEight_of_critFortyEight_eq_zero hrpos hroot
  have hlower : criticalValueFortyEight maximizerUpperFortyEight ≤ fFortyEight r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyEight hrdom hUdom hr₀.2).le
  have hupper : fFortyEight r₀ ≤ criticalValueFortyEight maximizerLowerFortyEight := by
    rw [hid]
    exact (strictAntiOn_criticalValueFortyEight hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFortyEight_le_criticalValueFortyEight_upper.trans hlower,
    hupper.trans criticalValueFortyEight_lower_le_maximumUpperFortyEight⟩

theorem exists_twoLevelFortyEight_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFortyEight maximizerUpperFortyEight,
      critFortyEight r₀ = 0 ∧
      IsMaxOn fFortyEight (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFortyEight r < fFortyEight r₀) ∧
      maximumLowerFortyEight ≤ fFortyEight r₀ ∧ fFortyEight r₀ ≤ maximumUpperFortyEight := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFortyEight_unique_maximizer
  have hbounds := fFortyEight_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFortyEight_value_width :
    maximumUpperFortyEight - maximumLowerFortyEight =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFortyEight, maximumLowerFortyEight]

lemma fFortyEight_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFortyEight r ≤ sharpMenuConstant 3 48 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 48) (c := fFortyEight r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fortyEight_twoLevel_of_cutoff_le hr)

lemma maximumLowerFortyEight_le_sharpMenuConstant :
    maximumLowerFortyEight ≤ sharpMenuConstant 3 48 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFortyEight_root
  have hLdom : 21 / 20 ≤ maximizerLowerFortyEight := by
    norm_num [maximizerLowerFortyEight]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFortyEight_maximizer_value_bounds hr₀ hroot).1.trans
    (fFortyEight_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

namespace SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFortyEightSign (t : ℝ) : ℝ :=
  8836 * t ^ 96 - 9216 * t ^ 95 - 380 * t ^ 48 - 2304 * t + 2209

lemma hasDerivAt_capNormFortyEightSign (t : ℝ) :
    HasDerivAt capNormFortyEightSign
      (848256 * t ^ 95 - 875520 * t ^ 94 - 18240 * t ^ 47 - 2304) t := by
  unfold capNormFortyEightSign
  convert (((((hasDerivAt_pow 96 t).const_mul (8836 : ℝ)).sub
    ((hasDerivAt_pow 95 t).const_mul (9216 : ℝ))).sub
    ((hasDerivAt_pow 48 t).const_mul (380 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2304 : ℝ))) |>.add_const 2209 using 1 <;>
    norm_num <;> ring

lemma capNormFortyEightSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    848256 * t ^ 95 - 875520 * t ^ 94 - 18240 * t ^ 47 - 2304 < 0 := by
  have hpow : t ^ 95 ≤ t ^ 94 := by
    rw [show 95 = 94 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 94]
  have h47 := pow_nonneg ht0 47
  have h94 := pow_nonneg ht0 94
  nlinarith

lemma strictAntiOn_capNormFortyEightSign :
    StrictAntiOn capNormFortyEightSign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyEightSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortyEightSign t).deriv]
    exact capNormFortyEightSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortyEightSign_endpoint_neg :
    capNormFortyEightSign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFortyEightSign]

lemma hasDerivAt_capNormFortyEight {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFortyEight
      (2 * t ^ 46 * capNormFortyEightSign t /
        ((1 + 2 * t ^ 48) ^ 2 * (1 + 2 * t ^ 47) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 48) (96 * t ^ 47) t := by
    convert ((hasDerivAt_pow 48 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 47) (94 * t ^ 46) t := by
    convert ((hasDerivAt_pow 47 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 48 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 47 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (48 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (47 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFortyEight
  refine h.congr_deriv ?_
  unfold capNormFortyEightSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFortyEight_Icc :
    StrictAntiOn capNormFortyEight (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortyEight (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFortyEight ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFortyEightSign t < 0 :=
      (strictAntiOn_capNormFortyEightSign hleft hmem ht.1).trans
        capNormFortyEightSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 48 := by positivity
    have hB : 0 < 1 + 2 * t ^ 47 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 46) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFortyEight_endpoint_le_complementCap :
    capNormFortyEight (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFortyEight]

lemma capNormFortyEight_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFortyEight t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 48 := by positivity
  have hB : 0 < 1 + 2 * t ^ 47 := by positivity
  have hg : capNormFortyEight t =
      (1 + 96 * t ^ 47 - 94 * t ^ 48) /
        ((1 + 2 * t ^ 48) * (1 + 2 * t ^ 47)) := by
    unfold capNormFortyEight
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 48 + 48 * t - 47 := by
    nlinarith [pow_nonneg ht0 48]
  have hfactor : (1 + 2 * t ^ 48) * (1 + 2 * t ^ 47) -
      (1 + 96 * t ^ 47 - 94 * t ^ 48) =
      2 * t ^ 47 * (2 * t ^ 48 + 48 * t - 47) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 48) * (1 + 2 * t ^ 47) -
      (1 + 96 * t ^ 47 - 94 * t ^ 48) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFortyEight_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFortyEight t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFortyEight_Icc.antitoneOn hleft hmem ht).trans
      capNormFortyEight_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFortyEight_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fortyEightPos : 1 ≤ fortyEightPos := by
  norm_num [fortyEightPos, fortyEightCap, maximumUpperFortyEight]

lemma complementCap_le_fortyEightPos : 2909 / 2500 ≤ fortyEightPos := by
  norm_num [fortyEightPos, fortyEightCap, maximumUpperFortyEight]

lemma one_add_negFortyEight_le_fortyEightPos : 1 + 17 / 125 ≤ fortyEightPos := by
  norm_num [fortyEightPos, fortyEightCap, maximumUpperFortyEight]

lemma capNormFortyEight_le_fortyEightPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFortyEight t ≤ fortyEightPos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFortyEight 0 = 1 := by norm_num [capNormFortyEight]
      rw [h0]
      exact one_le_fortyEightPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFortyEight_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFortyEight (1 / t) ≤ fFortyEight r₀ := hmax hmem
      rw [fFortyEight_inv_eq_capNormFortyEight htpos] at hle
      have hup' : fFortyEight r₀ ≤ fortyEightCap := by simpa [fortyEightCap] using hup
      dsimp [fortyEightPos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFortyEight_le_complementCap hlarge).trans complementCap_le_fortyEightPos


lemma power_mean_fortyEight_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 47 + v ^ 47) ^ 48 ≤ 2 * (u ^ 48 + v ^ 48) ^ 47 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 47, v ^ 47]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (48 : ℝ) / 47) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 47) ^ ((48 : ℝ) / 47) = u ^ 48 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 47) ^ ((48 : ℝ) / 47) = v ^ 48 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 47 + 1 / 2 * v ^ 47
  let B : ℝ := 1 / 2 * u ^ 48 + 1 / 2 * v ^ 48
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((48 : ℝ) / 47) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 47
  have hleft : (A ^ ((48 : ℝ) / 47)) ^ (47 : ℕ) = A ^ (48 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 47 + 1 / 2 * v ^ 47 = (u ^ 47 + v ^ 47) / 2 by ring,
    show 1 / 2 * u ^ 48 + 1 / 2 * v ^ 48 = (u ^ 48 + v ^ 48) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fortyEight_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 48 q a =
      48 / (∑ b ∈ t, (q a / q b) ^ 48) -
        47 / (∑ b ∈ t, (q a / q b) ^ 47) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-47 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-48 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 47 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 48 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-47 : ℝ) = ((q b) ^ 47)⁻¹ := by
    rw [show (-47 : ℝ) = -((47 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-48 : ℝ) = ((q b) ^ 48)⁻¹ := by
    rw [show (-48 : ℝ) = -((48 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 47) =
      q a ^ 47 * ∑ b ∈ t, q b ^ (-47 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 47) = ∑ b ∈ t, q a ^ 47 * ((q b) ^ 47)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 47 * ∑ b ∈ t, ((q b) ^ 47)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 47 * ∑ b ∈ t, q b ^ (-47 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 48) =
      q a ^ 48 * ∑ b ∈ t, q b ^ (-48 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 48) = ∑ b ∈ t, q a ^ 48 * ((q b) ^ 48)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 48 * ∑ b ∈ t, ((q b) ^ 48)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 48 * ∑ b ∈ t, q b ^ (-48 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty-eight coefficient using only the other entries' ratios. -/
lemma menuCoeff_fortyEight_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 48 q a =
      48 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48) -
        47 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 47) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 47) =
          (q a / q a) ^ 47 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 47) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 47 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 48) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 48) =
          (q a / q a) ^ 48 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 48) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 48 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fortyEight_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty-eight coefficient on at most three actions is at most
`fortyEightPos`. -/
lemma menuCoeff_fortyEight_le_fortyEightPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 48 q a ≤ fortyEightPos := by
  classical
  rw [menuCoeff_fortyEight_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFortyEight] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 47) (c := fortyEightPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fortyEight_two hu hv)
      (fun u hu => by simpa [capNormFortyEight] using capNormFortyEight_le_fortyEightPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

namespace SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-47 : ℝ)) / (∑ a ∈ t, q a ^ (-48 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-48 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-48 : ℝ) ≤ q a ^ (-47 : ℝ) := by
    intro a ha
    rw [show (-47 : ℝ) = 1 + (-48) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fortyEight_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 48 q a =
      (q a ^ (-48 : ℝ) / (∑ b ∈ t, q b ^ (-48 : ℝ))) *
        (48 - 47 * q a / ((∑ b ∈ t, q b ^ (-47 : ℝ)) /
          (∑ b ∈ t, q b ^ (-48 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-47 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-48 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-47 : ℝ) = q a * q a ^ (-48 : ℝ) := by
    rw [show (-47 : ℝ) = 1 + (-48) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (48/47)^2`. -/
lemma bernoulliFortyEight_left_identity (x : ℝ) :
    (47 / 48 : ℝ) ^ 95 * ((48 / 47 : ℝ) ^ 2) ^ 48 *
      (1 + 48 * (x / ((48 / 47 : ℝ) ^ 2) - 1)) = 47 * x - 48 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFortyEight_right_identity (x : ℝ) :
    (47 / 48 : ℝ) ^ 95 * ((48 / 47 : ℝ) ^ 2) ^ 48 *
      (x / ((48 / 47 : ℝ) ^ 2)) ^ 48 =
    (47 / 48 : ℝ) ^ 95 * x ^ 48 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fortyEight_mul_le {x : ℝ} (hx : 48 / 47 ≤ x) :
    x ^ (-48 : ℝ) * (47 * x - 48) ≤ (47 / 48 : ℝ) ^ 95 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-48 : ℝ) = (x ^ (48 : ℕ))⁻¹ := by
    rw [show (-48 : ℝ) = -((48 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (48 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((48 / 47 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((48 / 47 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 48
  have hM : 0 ≤ (47 / 48 : ℝ) ^ 95 * ((48 / 47 : ℝ) ^ 2) ^ 48 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFortyEight_left_identity, bernoulliFortyEight_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fortyEight_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 48 q a ≤ (47 / 48) ^ 95 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-47 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-48 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-48 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 48 q a =
      (q a ^ (-48 : ℝ) / Z₁₁) * (48 - 47 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fortyEight_eq_ratio ht hq ha
  have hM : 0 ≤ (47 / 48 : ℝ) ^ 95 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 48 q a
  · linarith
  have hcneg : menuCoeff t 48 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-48 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 48 - 47 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-48 : ℝ) / Z₁₁) * (48 - 47 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (48 : ℝ) / 47 < q a / μ := by
    have h1 : 48 < (47 * q a) / μ := by linarith [hbracket]
    have h2 : 48 * μ < 47 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 48 / 47 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-48 : ℝ) = q a₀ ^ (-48 : ℝ) * x ^ (-48 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-48 : ℝ) / Z₁₁ ≤ x ^ (-48 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-48 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 47 * q a / q a₀ - 48 = 47 * x - 48 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-48 : ℝ) / Z₁₁) * (48 - 47 * q a / μ)) =
        (q a ^ (-48 : ℝ) / Z₁₁) * (47 * q a / μ - 48) := by ring
    _ ≤ (q a ^ (-48 : ℝ) / Z₁₁) * (47 * q a / q a₀ - 48) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 47 * q a / μ = 47 * (q a / μ) := by ring
      have h2q0 : 47 * q a / q a₀ = 47 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-48 : ℝ) / Z₁₁) * (47 * x - 48) := by rw [hfactor]
    _ ≤ x ^ (-48 : ℝ) * (47 * x - 48) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (47 / 48) ^ 95 := rpow_neg_fortyEight_mul_le hx

lemma neg_fortyEight_constant_le_17_125 : (47 / 48 : ℝ) ^ 95 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fortyEight_le_fortyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 48 q a|) ≤ fortyEightCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyEightPos - 1 = fortyEightCap := by
    dsimp [fortyEightPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 48 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyEightPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fortyEight_le_fortyEightPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fortyEight_le ht hq ha₀ hmin ha).trans
      neg_fortyEight_constant_le_17_125)
    one_le_fortyEightPos one_add_negFortyEight_le_fortyEightPos

lemma menuMeanBound_fin_three_fortyEight_fortyEightCap :
    MenuMeanBound (Fin 3) 3 48 fortyEightCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyEight_le_fortyEightCap ht hcard hq

lemma universalMenuBound_three_fortyEight_fortyEightCap :
    UniversalMenuBound 3 48 fortyEightCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fortyEight_le_fortyEightCap ht hcard hq

lemma sharpMenuConstant_three_fortyEight_le_fortyEightCap :
    sharpMenuConstant 3 48 ≤ fortyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fortyEight_fortyEightCap

noncomputable def fortyEightRationalWitnessValue : ℝ := fFortyEight maximizerUpperFortyEight

lemma sum_abs_menuCoeff_fortyEight_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 48
      (witnessQ maximizerUpperFortyEight) a|) = fortyEightRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fortyEight_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFortyEight] : 21 / 20 ≤ maximizerUpperFortyEight)]
  rfl

lemma fortyEightRationalWitnessValue_le_sharpMenuConstant :
    fortyEightRationalWitnessValue ≤ sharpMenuConstant 3 48 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 48) (c := fortyEightRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFortyEight)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFortyEight]) i)
    sum_abs_menuCoeff_fortyEight_twoLevel_maximizerUpper

lemma fortyEightWitnessValue_le_fortyEightRationalWitnessValue :
    fortyEightWitnessValue ≤ fortyEightRationalWitnessValue := by
  norm_num [fortyEightWitnessValue, maximumLowerFortyEight, fortyEightRationalWitnessValue,
    fFortyEight, fFortyEightNum, fFortyEightDen, maximizerUpperFortyEight]

lemma fortyEightWitnessValue_le_sharpMenuConstant :
    fortyEightWitnessValue ≤ sharpMenuConstant 3 48 :=
  fortyEightWitnessValue_le_fortyEightRationalWitnessValue.trans
    fortyEightRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fortyEight_bracket_fortyEightCap :
    fortyEightWitnessValue ≤ sharpMenuConstant 3 48 ∧
      sharpMenuConstant 3 48 ≤ fortyEightCap :=
  ⟨fortyEightWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fortyEight_le_fortyEightCap⟩

lemma fortyEightCap_bracket_width :
    fortyEightCap - fortyEightWitnessValue =
      1 / 100000000000000000000000000000000000000000000000000 := by
  norm_num [fortyEightCap, fortyEightWitnessValue, maximumUpperFortyEight, maximumLowerFortyEight]

lemma fortyEightCap_bracket_width_lt :
    fortyEightCap - fortyEightWitnessValue <
      1 / 10000000000000000000000000000000000000000 := by
  rw [fortyEightCap_bracket_width]
  norm_num

lemma fortyEightCap_eq_explicit :
    fortyEightCap = 132729163967808095335090381927109211774498336689480 / 100000000000000000000000000000000000000000000000000 := by
  rfl

lemma fortyEightPos_eq_explicit :
    fortyEightPos = 232729163967808095335090381927109211774498336689480 / 200000000000000000000000000000000000000000000000000 := by
  norm_num [fortyEightPos, fortyEightCap, maximumUpperFortyEight]

lemma fortyEightCap_lt_four_thirds : fortyEightCap < 4 / 3 := by
  norm_num [fortyEightCap, maximumUpperFortyEight]

lemma sharpMenuConstant_three_fortyEight_lt_four_thirds :
    sharpMenuConstant 3 48 < 4 / 3 :=
  sharpMenuConstant_three_fortyEight_le_fortyEightCap.trans_lt fortyEightCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fortyEight_explicit :
    MenuMeanBound (Fin 3) 3 48
      (132729163967808095335090381927109211774498336689480 / 100000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fortyEight_le_fortyEightCap (A := Fin 3) ht hcard hq
  norm_num [fortyEightCap, maximumUpperFortyEight] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fortyEight_bracket_explicit :
    (132729163967808095335090381927109211774498336689479 / 100000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 48 ∧
      sharpMenuConstant 3 48 ≤
        132729163967808095335090381927109211774498336689480 / 100000000000000000000000000000000000000000000000000 := by
  simpa only [fortyEightWitnessValue, fortyEightCap, maximumLowerFortyEight, maximumUpperFortyEight] using
    sharpMenuConstant_three_fortyEight_bracket_fortyEightCap

end SafeAgents.Rough.Cap4.ThreeActionFortyEightFreshM2

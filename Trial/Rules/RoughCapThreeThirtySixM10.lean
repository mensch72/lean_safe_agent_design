import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-six: two-level scalar classification

The critical point is approximately `1.077651399477490965`, below the former
`1079/1000` cutoff.  We therefore classify on `[1077/1000, ∞)`; its reciprocal
`1000/1077` is used for the complementary normalized-coefficient estimate.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtySixNum (r : ℝ) : ℝ :=
  r ^ 71 + 142 * r ^ 36 - 142 * r ^ 35 - 4

noncomputable def fThirtySixDen (r : ℝ) : ℝ := (r ^ 36 + 2) * (r ^ 35 + 2)

noncomputable def fThirtySix (r : ℝ) : ℝ := fThirtySixNum r / fThirtySixDen r

noncomputable def critThirtySix (r : ℝ) : ℝ :=
  1225 * r ^ 72 - 1296 * r ^ 71 - 284 * r ^ 36 - 5184 * r + 4900

noncomputable def critThirtySixDeriv (r : ℝ) : ℝ :=
  88200 * r ^ 71 - 92016 * r ^ 70 - 10224 * r ^ 35 - 5184

noncomputable def capNormThirtySix (t : ℝ) : ℝ :=
  36 / (1 + 2 * t ^ 36) - 35 / (1 + 2 * t ^ 35)

lemma menuCoeff_thirtySix_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 36 (witnessQ r) a =
      if a = 0 then
        r ^ 35 * (r ^ 36 + 72 * r - 70) / ((r ^ 36 + 2) * (r ^ 35 + 2))
      else
        (-35 * r ^ 36 + 36 * r ^ 35 + 2) / ((r ^ 36 + 2) * (r ^ 35 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtySixDeriv_pos_of_cutoff_le {r : ℝ} (hr : 1077 / 1000 ≤ r) :
    0 < critThirtySixDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h34 : (12 : ℝ) ≤ r ^ 35 :=
    (by norm_num : (12 : ℝ) ≤ (1077 / 1000 : ℝ) ^ 35).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1077 / 1000) hr 35)
  have hlin : (74385 / 25 : ℝ) ≤ 88200 * r - 92016 := by linarith
  have h68 : (12 : ℝ) * r ^ 35 ≤ r ^ 70 := by
    calc
      (12 : ℝ) * r ^ 35 ≤ r ^ 35 * r ^ 35 :=
        mul_le_mul_of_nonneg_right h34 (pow_nonneg hr0 35)
      _ = r ^ 70 := by ring
  have hmul : (74385 / 25 : ℝ) * (12 * r ^ 35) ≤
      (88200 * r - 92016) * r ^ 70 := by
    apply mul_le_mul hlin h68
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 35)
    · linarith
  have hid : (88200 * r - 92016) * r ^ 70 =
      88200 * r ^ 71 - 92016 * r ^ 70 := by ring
  unfold critThirtySixDeriv
  rw [← hid]
  nlinarith [h34]



lemma thirtySix_negative_numerator_neg {r : ℝ} (hr : 1077 / 1000 ≤ r) :
    -35 * r ^ 36 + 36 * r ^ 35 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h34 : (12 : ℝ) ≤ r ^ 35 :=
    (by norm_num : (12 : ℝ) ≤ (1077 / 1000 : ℝ) ^ 35).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1077 / 1000) hr 35)
  have hlin : (339 / 200 : ℝ) ≤ 35 * r - 36 := by linarith
  have hprod : (12 : ℝ) * (339 / 200) ≤ r ^ 35 * (35 * r - 36) :=
    mul_le_mul h34 hlin (by norm_num) (by positivity)
  have hfactor : -35 * r ^ 36 + 36 * r ^ 35 + 2 =
      2 - r ^ 35 * (35 * r - 36) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtySixDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtySixDen r := by
  unfold fThirtySixDen
  positivity

lemma fThirtySix_inv_eq_capNormThirtySix {t : ℝ} (ht : 0 < t) :
    fThirtySix (1 / t) = 2 * capNormThirtySix t - 1 := by
  unfold fThirtySix fThirtySixNum fThirtySixDen capNormThirtySix
  field_simp [ht.ne']
  ring

/-- On `r ≥ 1077/1000`, the exponent-thirty-six absolute coefficient sum is `fThirtySix`. -/
lemma sum_abs_menuCoeff_thirtySix_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 1077 / 1000 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 36
      (witnessQ r) a|) = fThirtySix r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 36 + 2) * (r ^ 35 + 2) := by positivity
  have hc0num : 0 < r ^ 35 * (r ^ 36 + 72 * r - 70) := by
    apply mul_pos (pow_pos hrpos 35)
    nlinarith [pow_pos hrpos 36]
  have hc0 : 0 < r ^ 35 * (r ^ 36 + 72 * r - 70) /
      ((r ^ 36 + 2) * (r ^ 35 + 2)) := div_pos hc0num hD
  have hcrnum : -35 * r ^ 36 + 36 * r ^ 35 + 2 < 0 :=
    thirtySix_negative_numerator_neg hr
  have hcr : (-(35 * r ^ 36) + 36 * r ^ 35 + 2) /
      ((r ^ 36 + 2) * (r ^ 35 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtySix_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtySix fThirtySixNum fThirtySixDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtySixNum (r : ℝ) :
    HasDerivAt fThirtySixNum (71 * r ^ 70 + 5112 * r ^ 35 - 4970 * r ^ 34) r := by
  unfold fThirtySixNum
  convert (((hasDerivAt_pow 71 r).add ((hasDerivAt_pow 36 r).const_mul (142 : ℝ))).sub
    ((hasDerivAt_pow 35 r).const_mul (142 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtySix {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtySix
      (-4 * r ^ 34 * critThirtySix r / ((r ^ 36 + 2) ^ 2 * (r ^ 35 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtySixNum (71 * r ^ 70 + 5112 * r ^ 35 - 4970 * r ^ 34) r :=
    hasDerivAt_fThirtySixNum r
  have hD : HasDerivAt fThirtySixDen
      ((36 * r ^ 35) * (r ^ 35 + 2) + (r ^ 36 + 2) * (35 * r ^ 34)) r := by
    unfold fThirtySixDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 36 + 2) (36 * r ^ 35) r := by
      simpa using (hasDerivAt_pow 36 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 35 + 2) (35 * r ^ 34) r := by
      simpa using (hasDerivAt_pow 35 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtySixDen r ≠ 0 := (fThirtySixDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtySix
  refine h.congr_deriv ?_
  unfold critThirtySix fThirtySixNum fThirtySixDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtySix (r : ℝ) :
    HasDerivAt critThirtySix (critThirtySixDeriv r) r := by
  unfold critThirtySix critThirtySixDeriv
  convert (((((hasDerivAt_pow 72 r).const_mul (1225 : ℝ)).sub
    ((hasDerivAt_pow 71 r).const_mul (1296 : ℝ))).sub
    ((hasDerivAt_pow 36 r).const_mul (284 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (5184 : ℝ))) |>.add_const 4900 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtySix : StrictMonoOn critThirtySix (Set.Ici (1077 / 1000 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (1077 / 1000 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtySix r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtySix r).hasDerivWithinAt
  · intro r hr
    have hr' : 1077 / 1000 ≤ r := interior_subset hr
    exact critThirtySixDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerThirtySix : ℝ := 1077651399477490965 / 1000000000000000000
noncomputable def maximizerUpperThirtySix : ℝ := 1077651399477490966 / 1000000000000000000

lemma maximizerThirtySix_interval_width :
    maximizerUpperThirtySix - maximizerLowerThirtySix = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtySix, maximizerLowerThirtySix]

lemma critThirtySix_lower_neg : critThirtySix maximizerLowerThirtySix < 0 := by
  norm_num [critThirtySix, maximizerLowerThirtySix]

lemma critThirtySix_upper_pos : 0 < critThirtySix maximizerUpperThirtySix := by
  norm_num [critThirtySix, maximizerUpperThirtySix]

lemma exists_critThirtySix_root :
    ∃ r ∈ Ioo maximizerLowerThirtySix maximizerUpperThirtySix, critThirtySix r = 0 := by
  have hcont : ContinuousOn critThirtySix
      (Icc maximizerLowerThirtySix maximizerUpperThirtySix) := by
    unfold critThirtySix
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtySix maximizerLowerThirtySix)
      (critThirtySix maximizerUpperThirtySix) := by
    constructor
    · exact critThirtySix_lower_neg.le
    · exact critThirtySix_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtySix, maximizerUpperThirtySix] :
      maximizerLowerThirtySix ≤ maximizerUpperThirtySix) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtySix := by
    intro h
    subst r
    exact (ne_of_lt critThirtySix_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtySix := by
    intro h
    subst r
    exact (ne_of_gt critThirtySix_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtySix_neg_of_lt_root {r r₀ : ℝ} (hr : 1077 / 1000 ≤ r) (hr₀ : 1077 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critThirtySix r₀ = 0) : critThirtySix r < 0 := by
  have hlt := strictMonoOn_critThirtySix hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtySix_pos_of_root_lt {r r₀ : ℝ} (hr : 1077 / 1000 ≤ r) (hr₀ : 1077 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtySix r₀ = 0) : 0 < critThirtySix r := by
  have hlt := strictMonoOn_critThirtySix hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtySix_Ici : ContinuousOn fThirtySix (Set.Ici (1077 / 1000 : ℝ)) := by
  intro r hr
  change 1077 / 1000 ≤ r at hr
  exact (hasDerivAt_fThirtySix (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtySix_pos_of_lt_root {r r₀ : ℝ} (hr : 1077 / 1000 ≤ r) (hr₀ : 1077 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critThirtySix r₀ = 0) : 0 < deriv fThirtySix r := by
  rw [(hasDerivAt_fThirtySix (by linarith : 0 < r)).deriv]
  have hcrit := critThirtySix_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 34 * critThirtySix r := by
    have hpos : 0 < (4 * r ^ 34) * (-critThirtySix r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtySix_neg_of_root_lt {r r₀ : ℝ} (hr : 1077 / 1000 ≤ r) (hr₀ : 1077 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtySix r₀ = 0) : deriv fThirtySix r < 0 := by
  rw [(hasDerivAt_fThirtySix (by linarith : 0 < r)).deriv]
  have hcrit := critThirtySix_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 34 * critThirtySix r < 0 := by
    have hpos : 0 < (4 * r ^ 34) * critThirtySix r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtySix_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtySix maximizerUpperThirtySix,
      critThirtySix r₀ = 0 ∧
      IsMaxOn fThirtySix (Set.Ici (1077 / 1000 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (1077 / 1000 : ℝ), r ≠ r₀ → fThirtySix r < fThirtySix r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtySix_root
  have hr₀2 : 1077 / 1000 ≤ r₀ := by
    have hlow : 1077 / 1000 ≤ maximizerLowerThirtySix := by
      norm_num [maximizerLowerThirtySix]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtySix (Icc (1077 / 1000 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1077 / 1000 : ℝ) r₀)
    · exact continuousOn_fThirtySix_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtySix_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtySix (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtySix_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 1077 / 1000 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtySix_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (1077 / 1000 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtySixNum (r : ℝ) : ℝ :=
  71 * r ^ 36 + 5112 * r - 4970

noncomputable def criticalValueThirtySixDen (r : ℝ) : ℝ :=
  71 * r ^ 36 + 72 * r + 70

noncomputable def criticalValueThirtySix (r : ℝ) : ℝ :=
  criticalValueThirtySixNum r / criticalValueThirtySixDen r

lemma criticalValueThirtySixDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtySixDen r := by
  unfold criticalValueThirtySixDen
  positivity

lemma fThirtySix_eq_criticalValueThirtySix_of_critThirtySix_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtySix r = 0) : fThirtySix r = criticalValueThirtySix r := by
  have hD : 0 < fThirtySixDen r := fThirtySixDen_pos hr
  have hB : 0 < criticalValueThirtySixDen r := criticalValueThirtySixDen_pos hr.le
  change fThirtySixNum r / fThirtySixDen r = criticalValueThirtySixNum r / criticalValueThirtySixDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtySixNum r * criticalValueThirtySixDen r -
      criticalValueThirtySixNum r * fThirtySixDen r = 4 * critThirtySix r := by
    unfold fThirtySixNum fThirtySixDen criticalValueThirtySixNum criticalValueThirtySixDen critThirtySix
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtySixNum (r : ℝ) :
    HasDerivAt criticalValueThirtySixNum (2556 * r ^ 35 + 5112) r := by
  unfold criticalValueThirtySixNum
  convert (((hasDerivAt_pow 36 r).const_mul (71 : ℝ)).add
    ((hasDerivAt_id r).const_mul (5112 : ℝ))) |>.sub_const 4970 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtySixDen (r : ℝ) :
    HasDerivAt criticalValueThirtySixDen (2556 * r ^ 35 + 72) r := by
  unfold criticalValueThirtySixDen
  convert (((hasDerivAt_pow 36 r).const_mul (71 : ℝ)).add
    ((hasDerivAt_id r).const_mul (72 : ℝ))) |>.add_const 70 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtySix {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtySix
      (357840 * (-35 * r ^ 36 + 36 * r ^ 35 + 2) / (criticalValueThirtySixDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtySixNum (2556 * r ^ 35 + 5112) r :=
    hasDerivAt_criticalValueThirtySixNum r
  have hD : HasDerivAt criticalValueThirtySixDen (2556 * r ^ 35 + 72) r :=
    hasDerivAt_criticalValueThirtySixDen r
  have hne : criticalValueThirtySixDen r ≠ 0 := (criticalValueThirtySixDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtySix
  refine h.congr_deriv ?_
  have hB : 0 < 71 * r ^ 36 + 72 * r + 70 := by positivity
  unfold criticalValueThirtySixNum criticalValueThirtySixDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtySix :
    StrictAntiOn criticalValueThirtySix (Set.Ici (1077 / 1000 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1077 / 1000 : ℝ))
  · intro r hr
    change 1077 / 1000 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtySix (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 1077 / 1000 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtySix hr0).deriv]
    have hnum : 357840 * (-35 * r ^ 36 + 36 * r ^ 35 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtySix_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtySixDen_pos hr0))


noncomputable def maximumLowerThirtySix : ℝ := 1327262124196066358 / 1000000000000000000
noncomputable def maximumUpperThirtySix : ℝ := 1327262124196066364 / 1000000000000000000
noncomputable def thirtySixWitnessValue : ℝ := maximumLowerThirtySix
noncomputable def thirtySixCap : ℝ := maximumUpperThirtySix
noncomputable def thirtySixPos : ℝ := (thirtySixCap + 1) / 2

lemma maximumLowerThirtySix_le_criticalValueThirtySix_upper :
    maximumLowerThirtySix ≤ criticalValueThirtySix maximizerUpperThirtySix := by
  norm_num [maximumLowerThirtySix, criticalValueThirtySix, criticalValueThirtySixNum,
    criticalValueThirtySixDen, maximizerUpperThirtySix]

lemma criticalValueThirtySix_lower_le_maximumUpperThirtySix :
    criticalValueThirtySix maximizerLowerThirtySix ≤ maximumUpperThirtySix := by
  norm_num [maximumUpperThirtySix, criticalValueThirtySix, criticalValueThirtySixNum,
    criticalValueThirtySixDen, maximizerLowerThirtySix]

lemma fThirtySix_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtySix maximizerUpperThirtySix)
    (hroot : critThirtySix r₀ = 0) :
    maximumLowerThirtySix ≤ fThirtySix r₀ ∧ fThirtySix r₀ ≤ maximumUpperThirtySix := by
  have hLdom : 1077 / 1000 ≤ maximizerLowerThirtySix := by
    norm_num [maximizerLowerThirtySix]
  have hUdom : 1077 / 1000 ≤ maximizerUpperThirtySix := by
    norm_num [maximizerUpperThirtySix]
  have hrdom : 1077 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtySix_eq_criticalValueThirtySix_of_critThirtySix_eq_zero hrpos hroot
  have hlower : criticalValueThirtySix maximizerUpperThirtySix ≤ fThirtySix r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtySix hrdom hUdom hr₀.2).le
  have hupper : fThirtySix r₀ ≤ criticalValueThirtySix maximizerLowerThirtySix := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtySix hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtySix_le_criticalValueThirtySix_upper.trans hlower,
    hupper.trans criticalValueThirtySix_lower_le_maximumUpperThirtySix⟩

theorem exists_twoLevelThirtySix_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtySix maximizerUpperThirtySix,
      critThirtySix r₀ = 0 ∧
      IsMaxOn fThirtySix (Set.Ici (1077 / 1000 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (1077 / 1000 : ℝ), r ≠ r₀ → fThirtySix r < fThirtySix r₀) ∧
      maximumLowerThirtySix ≤ fThirtySix r₀ ∧ fThirtySix r₀ ≤ maximumUpperThirtySix := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtySix_unique_maximizer
  have hbounds := fThirtySix_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtySix_value_width :
    maximumUpperThirtySix - maximumLowerThirtySix = 6 / 1000000000000000000 := by
  norm_num [maximumUpperThirtySix, maximumLowerThirtySix]

lemma fThirtySix_le_sharpMenuConstant {r : ℝ} (hr : 1077 / 1000 ≤ r) :
    fThirtySix r ≤ sharpMenuConstant 3 36 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 36) (c := fThirtySix r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtySix_twoLevel_of_cutoff_le hr)

lemma maximumLowerThirtySix_le_sharpMenuConstant :
    maximumLowerThirtySix ≤ sharpMenuConstant 3 36 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtySix_root
  have hLdom : 1077 / 1000 ≤ maximizerLowerThirtySix := by
    norm_num [maximizerLowerThirtySix]
  have hrdom : 1077 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtySix_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtySix_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163600000000000/1000000000000000`. On `[1000/1077, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtySixSign (t : ℝ) : ℝ :=
  4900 * t ^ 72 - 5184 * t ^ 71 - 284 * t ^ 36 - 1296 * t + 1225

lemma hasDerivAt_capNormThirtySixSign (t : ℝ) :
    HasDerivAt capNormThirtySixSign
      (352800 * t ^ 71 - 368064 * t ^ 70 - 10224 * t ^ 35 - 1296) t := by
  unfold capNormThirtySixSign
  convert (((((hasDerivAt_pow 72 t).const_mul (4900 : ℝ)).sub
    ((hasDerivAt_pow 71 t).const_mul (5184 : ℝ))).sub
    ((hasDerivAt_pow 36 t).const_mul (284 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1296 : ℝ))) |>.add_const 1225 using 1 <;>
    norm_num <;> ring

lemma capNormThirtySixSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    352800 * t ^ 71 - 368064 * t ^ 70 - 10224 * t ^ 35 - 1296 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 70)
  have hpow : t ^ 71 ≤ t ^ 70 := by
    rw [show 71 = 70 + 1 by norm_num, pow_succ]
    nlinarith
  have h34 := pow_nonneg ht0 35
  have h68 := pow_nonneg ht0 70
  nlinarith

lemma strictAntiOn_capNormThirtySixSign :
    StrictAntiOn capNormThirtySixSign (Icc (1000 / 1077 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1077 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtySixSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtySixSign t).deriv]
    exact capNormThirtySixSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtySixSign_endpoint_neg :
    capNormThirtySixSign (1000 / 1077 : ℝ) < 0 := by
  norm_num [capNormThirtySixSign]

lemma hasDerivAt_capNormThirtySix {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtySix
      (2 * t ^ 34 * capNormThirtySixSign t /
        ((1 + 2 * t ^ 36) ^ 2 * (1 + 2 * t ^ 35) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 36) (72 * t ^ 35) t := by
    convert ((hasDerivAt_pow 36 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 35) (70 * t ^ 34) t := by
    convert ((hasDerivAt_pow 35 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 36 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 35 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (36 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (35 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtySix
  refine h.congr_deriv ?_
  unfold capNormThirtySixSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtySix_Icc :
    StrictAntiOn capNormThirtySix (Icc (1000 / 1077 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1077 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtySix (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtySix ht0).deriv]
    have hmem : t ∈ Icc (1000 / 1077 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (1000 / 1077 : ℝ) ∈ Icc (1000 / 1077 : ℝ) 1 := by norm_num
    have hsign : capNormThirtySixSign t < 0 :=
      (strictAntiOn_capNormThirtySixSign hleft hmem ht.1).trans
        capNormThirtySixSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 36 := by positivity
    have hB : 0 < 1 + 2 * t ^ 35 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 34) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtySix_endpoint_le_complementCap :
    capNormThirtySix (1000 / 1077 : ℝ) ≤ 1163600000000000 / 1000000000000000 := by
  norm_num [capNormThirtySix]

lemma capNormThirtySix_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtySix t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 36 := by positivity
  have hB : 0 < 1 + 2 * t ^ 35 := by positivity
  have hg : capNormThirtySix t =
      (1 + 72 * t ^ 35 - 70 * t ^ 36) /
        ((1 + 2 * t ^ 36) * (1 + 2 * t ^ 35)) := by
    unfold capNormThirtySix
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 36 * t - 35 + 2 * t ^ 36 := by
    nlinarith [pow_nonneg ht0 36]
  have hfactor : (1 + 2 * t ^ 36) * (1 + 2 * t ^ 35) -
      (1 + 72 * t ^ 35 - 70 * t ^ 36) =
      2 * t ^ 35 * (36 * t - 35 + 2 * t ^ 36) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 36) * (1 + 2 * t ^ 35) -
      (1 + 72 * t ^ 35 - 70 * t ^ 36) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtySix_le_complementCap {t : ℝ} (ht : 1000 / 1077 ≤ t) :
    capNormThirtySix t ≤ 1163600000000000 / 1000000000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (1000 / 1077 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (1000 / 1077 : ℝ) ∈ Icc (1000 / 1077 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtySix_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtySix_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtySix_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163600000000000 / 1000000000000000)


lemma one_le_thirtySixPos : 1 ≤ thirtySixPos := by
  norm_num [thirtySixPos, thirtySixCap, maximumUpperThirtySix]

lemma complementCap_le_thirtySixPos : 1163600000000000 / 1000000000000000 ≤ thirtySixPos := by
  norm_num [thirtySixPos, thirtySixCap, maximumUpperThirtySix]

lemma one_add_negThirtySix_le_thirtySixPos : 1 + 18 / 125 ≤ thirtySixPos := by
  norm_num [thirtySixPos, thirtySixCap, maximumUpperThirtySix]

lemma capNormThirtySix_le_thirtySixPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtySix t ≤ thirtySixPos := by
  by_cases hsmall : t ≤ 1000 / 1077
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtySix 0 = 1 := by norm_num [capNormThirtySix]
      rw [h0]
      exact one_le_thirtySixPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtySix_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (1077 / 1000 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtySix (1 / t) ≤ fThirtySix r₀ := hmax hmem
      rw [fThirtySix_inv_eq_capNormThirtySix htpos] at hle
      have hup' : fThirtySix r₀ ≤ thirtySixCap := by simpa [thirtySixCap] using hup
      dsimp [thirtySixPos]
      linarith
  · have hlarge : 1000 / 1077 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtySix_le_complementCap hlarge).trans complementCap_le_thirtySixPos


lemma power_mean_thirtySix_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 35 + v ^ 35) ^ 36 ≤ 2 * (u ^ 36 + v ^ 36) ^ 35 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 35, v ^ 35]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (36 : ℝ) / 35) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 35) ^ ((36 : ℝ) / 35) = u ^ 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 35) ^ ((36 : ℝ) / 35) = v ^ 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 35 + 1 / 2 * v ^ 35
  let B : ℝ := 1 / 2 * u ^ 36 + 1 / 2 * v ^ 36
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((36 : ℝ) / 35) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 35
  have hleft : (A ^ ((36 : ℝ) / 35)) ^ (35 : ℕ) = A ^ (36 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 35 + 1 / 2 * v ^ 35 = (u ^ 35 + v ^ 35) / 2 by ring,
    show 1 / 2 * u ^ 36 + 1 / 2 * v ^ 36 = (u ^ 36 + v ^ 36) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtySix_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 36 q a =
      36 / (∑ b ∈ t, (q a / q b) ^ 36) -
        35 / (∑ b ∈ t, (q a / q b) ^ 35) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-35 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-36 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 35 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 36 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-35 : ℝ) = ((q b) ^ 35)⁻¹ := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-36 : ℝ) = ((q b) ^ 36)⁻¹ := by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 35) =
      q a ^ 35 * ∑ b ∈ t, q b ^ (-35 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 35) = ∑ b ∈ t, q a ^ 35 * ((q b) ^ 35)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 35 * ∑ b ∈ t, ((q b) ^ 35)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 35 * ∑ b ∈ t, q b ^ (-35 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 36) =
      q a ^ 36 * ∑ b ∈ t, q b ^ (-36 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 36) = ∑ b ∈ t, q a ^ 36 * ((q b) ^ 36)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 36 * ∑ b ∈ t, ((q b) ^ 36)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 36 * ∑ b ∈ t, q b ^ (-36 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-six coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtySix_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 36 q a =
      36 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36) -
        35 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 35) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 35) =
          (q a / q a) ^ 35 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 35) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 36) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 36) =
          (q a / q a) ^ 36 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 36) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtySix_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-six coefficient on at most three actions is at most
`thirtySixPos`. -/
lemma menuCoeff_thirtySix_le_thirtySixPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 36 q a ≤ thirtySixPos := by
  classical
  rw [menuCoeff_thirtySix_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtySix] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 35) (c := thirtySixPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtySix_two hu hv)
      (fun u hu => by simpa [capNormThirtySix] using capNormThirtySix_le_thirtySixPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-35 : ℝ)) / (∑ a ∈ t, q a ^ (-36 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-36 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-36 : ℝ) ≤ q a ^ (-35 : ℝ) := by
    intro a ha
    rw [show (-35 : ℝ) = 1 + (-36) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtySix_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 36 q a =
      (q a ^ (-36 : ℝ) / (∑ b ∈ t, q b ^ (-36 : ℝ))) *
        (36 - 35 * q a / ((∑ b ∈ t, q b ^ (-35 : ℝ)) /
          (∑ b ∈ t, q b ^ (-36 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-35 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-36 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-35 : ℝ) = q a * q a ^ (-36 : ℝ) := by
    rw [show (-35 : ℝ) = 1 + (-36) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (36/35)^2`. -/
lemma bernoulliThirtySix_left_identity (x : ℝ) :
    (35 / 36 : ℝ) ^ 71 * ((36 / 35 : ℝ) ^ 2) ^ 36 *
      (1 + 36 * (x / ((36 / 35 : ℝ) ^ 2) - 1)) = 35 * x - 36 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtySix_right_identity (x : ℝ) :
    (35 / 36 : ℝ) ^ 71 * ((36 / 35 : ℝ) ^ 2) ^ 36 *
      (x / ((36 / 35 : ℝ) ^ 2)) ^ 36 =
    (35 / 36 : ℝ) ^ 71 * x ^ 36 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtySix_mul_le {x : ℝ} (hx : 36 / 35 ≤ x) :
    x ^ (-36 : ℝ) * (35 * x - 36) ≤ (35 / 36 : ℝ) ^ 71 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-36 : ℝ) = (x ^ (36 : ℕ))⁻¹ := by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (36 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((36 / 35 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((36 / 35 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 36
  have hM : 0 ≤ (35 / 36 : ℝ) ^ 71 * ((36 / 35 : ℝ) ^ 2) ^ 36 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtySix_left_identity, bernoulliThirtySix_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtySix_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 36 q a ≤ (35 / 36) ^ 71 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-35 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-36 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-36 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 36 q a =
      (q a ^ (-36 : ℝ) / Z₁₁) * (36 - 35 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtySix_eq_ratio ht hq ha
  have hM : 0 ≤ (35 / 36 : ℝ) ^ 71 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 36 q a
  · linarith
  have hcneg : menuCoeff t 36 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-36 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 36 - 35 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-36 : ℝ) / Z₁₁) * (36 - 35 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (36 : ℝ) / 35 < q a / μ := by
    have h1 : 36 < (35 * q a) / μ := by linarith [hbracket]
    have h2 : 36 * μ < 35 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 36 / 35 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-36 : ℝ) = q a₀ ^ (-36 : ℝ) * x ^ (-36 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-36 : ℝ) / Z₁₁ ≤ x ^ (-36 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-36 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 35 * q a / q a₀ - 36 = 35 * x - 36 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-36 : ℝ) / Z₁₁) * (36 - 35 * q a / μ)) =
        (q a ^ (-36 : ℝ) / Z₁₁) * (35 * q a / μ - 36) := by ring
    _ ≤ (q a ^ (-36 : ℝ) / Z₁₁) * (35 * q a / q a₀ - 36) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 35 * q a / μ = 35 * (q a / μ) := by ring
      have h2q0 : 35 * q a / q a₀ = 35 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-36 : ℝ) / Z₁₁) * (35 * x - 36) := by rw [hfactor]
    _ ≤ x ^ (-36 : ℝ) * (35 * x - 36) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (35 / 36) ^ 71 := rpow_neg_thirtySix_mul_le hx

lemma neg_thirtySix_constant_le_18_125 : (35 / 36 : ℝ) ^ 71 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtySix_le_thirtySixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 36 q a|) ≤ thirtySixCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtySixPos - 1 = thirtySixCap := by
    dsimp [thirtySixPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 36 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtySixPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtySix_le_thirtySixPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtySix_le ht hq ha₀ hmin ha).trans
      neg_thirtySix_constant_le_18_125)
    one_le_thirtySixPos one_add_negThirtySix_le_thirtySixPos

lemma menuMeanBound_fin_three_thirtySix_thirtySixCap :
    MenuMeanBound (Fin 3) 3 36 thirtySixCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtySix_le_thirtySixCap ht hcard hq

lemma universalMenuBound_three_thirtySix_thirtySixCap :
    UniversalMenuBound 3 36 thirtySixCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtySix_le_thirtySixCap ht hcard hq

lemma sharpMenuConstant_three_thirtySix_le_thirtySixCap :
    sharpMenuConstant 3 36 ≤ thirtySixCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtySix_thirtySixCap

noncomputable def thirtySixRationalWitnessValue : ℝ := fThirtySix maximizerUpperThirtySix

lemma sum_abs_menuCoeff_thirtySix_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 36
      (witnessQ maximizerUpperThirtySix) a|) = thirtySixRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtySix_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperThirtySix] : 1077 / 1000 ≤ maximizerUpperThirtySix)]
  rfl

lemma thirtySixRationalWitnessValue_le_sharpMenuConstant :
    thirtySixRationalWitnessValue ≤ sharpMenuConstant 3 36 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 36) (c := thirtySixRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtySix)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtySix]) i)
    sum_abs_menuCoeff_thirtySix_twoLevel_maximizerUpper

lemma thirtySixWitnessValue_le_thirtySixRationalWitnessValue :
    thirtySixWitnessValue ≤ thirtySixRationalWitnessValue := by
  norm_num [thirtySixWitnessValue, maximumLowerThirtySix, thirtySixRationalWitnessValue,
    fThirtySix, fThirtySixNum, fThirtySixDen, maximizerUpperThirtySix]

lemma thirtySixWitnessValue_le_sharpMenuConstant :
    thirtySixWitnessValue ≤ sharpMenuConstant 3 36 :=
  thirtySixWitnessValue_le_thirtySixRationalWitnessValue.trans
    thirtySixRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtySix_bracket_thirtySixCap :
    thirtySixWitnessValue ≤ sharpMenuConstant 3 36 ∧
      sharpMenuConstant 3 36 ≤ thirtySixCap :=
  ⟨thirtySixWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtySix_le_thirtySixCap⟩

lemma thirtySixCap_bracket_width :
    thirtySixCap - thirtySixWitnessValue = 6 / 1000000000000000000 := by
  norm_num [thirtySixCap, thirtySixWitnessValue, maximumUpperThirtySix, maximumLowerThirtySix]

lemma thirtySixCap_eq_explicit : thirtySixCap = 1327262124196066364 / 1000000000000000000 := by
  rfl

lemma thirtySixPos_eq_explicit : thirtySixPos = 2327262124196066364 / 2000000000000000000 := by
  norm_num [thirtySixPos, thirtySixCap, maximumUpperThirtySix]

lemma thirtySixCap_lt_four_thirds : thirtySixCap < 4 / 3 := by
  norm_num [thirtySixCap, maximumUpperThirtySix]

lemma sharpMenuConstant_three_thirtySix_lt_four_thirds :
    sharpMenuConstant 3 36 < 4 / 3 :=
  sharpMenuConstant_three_thirtySix_le_thirtySixCap.trans_lt thirtySixCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtySix_explicit :
    MenuMeanBound (Fin 3) 3 36 (1327262124196066364 / 1000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtySix_le_thirtySixCap (A := Fin 3) ht hcard hq
  norm_num [thirtySixCap, maximumUpperThirtySix] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtySix_bracket_explicit :
    (1327262124196066358 / 1000000000000000000 : ℝ) ≤ sharpMenuConstant 3 36 ∧
      sharpMenuConstant 3 36 ≤ 1327262124196066364 / 1000000000000000000 := by
  simpa only [thirtySixWitnessValue, thirtySixCap, maximumLowerThirtySix, maximumUpperThirtySix] using
    sharpMenuConstant_three_thirtySix_bracket_thirtySixCap

end SafeAgents.Rough.Cap4.ThreeActionThirtySixTightM10

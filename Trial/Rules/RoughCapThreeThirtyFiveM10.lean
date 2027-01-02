import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-five: two-level scalar classification

The critical point is approximately `1.079990231086725778`, below the former
`27/25` cutoff.  We therefore classify on `[1079/1000, ∞)`; its reciprocal
`1000/1079` is used for the complementary normalized-coefficient estimate.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyFiveNum (r : ℝ) : ℝ :=
  r ^ 69 + 138 * r ^ 35 - 138 * r ^ 34 - 4

noncomputable def fThirtyFiveDen (r : ℝ) : ℝ := (r ^ 35 + 2) * (r ^ 34 + 2)

noncomputable def fThirtyFive (r : ℝ) : ℝ := fThirtyFiveNum r / fThirtyFiveDen r

noncomputable def critThirtyFive (r : ℝ) : ℝ :=
  1156 * r ^ 70 - 1225 * r ^ 69 - 276 * r ^ 35 - 4900 * r + 4624

noncomputable def critThirtyFiveDeriv (r : ℝ) : ℝ :=
  80920 * r ^ 69 - 84525 * r ^ 68 - 9660 * r ^ 34 - 4900

noncomputable def capNormThirtyFive (t : ℝ) : ℝ :=
  35 / (1 + 2 * t ^ 35) - 34 / (1 + 2 * t ^ 34)

lemma menuCoeff_thirtyFive_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 35 (witnessQ r) a =
      if a = 0 then
        r ^ 34 * (r ^ 35 + 70 * r - 68) / ((r ^ 35 + 2) * (r ^ 34 + 2))
      else
        (-34 * r ^ 35 + 35 * r ^ 34 + 2) / ((r ^ 35 + 2) * (r ^ 34 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyFiveDeriv_pos_of_cutoff_le {r : ℝ} (hr : 1079 / 1000 ≤ r) :
    0 < critThirtyFiveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h34 : (12 : ℝ) ≤ r ^ 34 :=
    (by norm_num : (12 : ℝ) ≤ (1079 / 1000 : ℝ) ^ 34).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1079 / 1000) hr 34)
  have hlin : (69692 / 25 : ℝ) ≤ 80920 * r - 84525 := by linarith
  have h68 : (12 : ℝ) * r ^ 34 ≤ r ^ 68 := by
    calc
      (12 : ℝ) * r ^ 34 ≤ r ^ 34 * r ^ 34 :=
        mul_le_mul_of_nonneg_right h34 (pow_nonneg hr0 34)
      _ = r ^ 68 := by ring
  have hmul : (69692 / 25 : ℝ) * (12 * r ^ 34) ≤
      (80920 * r - 84525) * r ^ 68 := by
    apply mul_le_mul hlin h68
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 34)
    · linarith
  have hid : (80920 * r - 84525) * r ^ 68 =
      80920 * r ^ 69 - 84525 * r ^ 68 := by ring
  unfold critThirtyFiveDeriv
  rw [← hid]
  nlinarith [h34]



lemma thirtyFive_negative_numerator_neg {r : ℝ} (hr : 1079 / 1000 ≤ r) :
    -34 * r ^ 35 + 35 * r ^ 34 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h34 : (12 : ℝ) ≤ r ^ 34 :=
    (by norm_num : (12 : ℝ) ≤ (1079 / 1000 : ℝ) ^ 34).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1079 / 1000) hr 34)
  have hlin : (843 / 500 : ℝ) ≤ 34 * r - 35 := by linarith
  have hprod : (12 : ℝ) * (843 / 500) ≤ r ^ 34 * (34 * r - 35) :=
    mul_le_mul h34 hlin (by norm_num) (by positivity)
  have hfactor : -34 * r ^ 35 + 35 * r ^ 34 + 2 =
      2 - r ^ 34 * (34 * r - 35) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyFiveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyFiveDen r := by
  unfold fThirtyFiveDen
  positivity

lemma fThirtyFive_inv_eq_capNormThirtyFive {t : ℝ} (ht : 0 < t) :
    fThirtyFive (1 / t) = 2 * capNormThirtyFive t - 1 := by
  unfold fThirtyFive fThirtyFiveNum fThirtyFiveDen capNormThirtyFive
  field_simp [ht.ne']
  ring

/-- On `r ≥ 1079/1000`, the exponent-thirty-five absolute coefficient sum is `fThirtyFive`. -/
lemma sum_abs_menuCoeff_thirtyFive_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 1079 / 1000 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 35
      (witnessQ r) a|) = fThirtyFive r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 35 + 2) * (r ^ 34 + 2) := by positivity
  have hc0num : 0 < r ^ 34 * (r ^ 35 + 70 * r - 68) := by
    apply mul_pos (pow_pos hrpos 34)
    nlinarith [pow_pos hrpos 35]
  have hc0 : 0 < r ^ 34 * (r ^ 35 + 70 * r - 68) /
      ((r ^ 35 + 2) * (r ^ 34 + 2)) := div_pos hc0num hD
  have hcrnum : -34 * r ^ 35 + 35 * r ^ 34 + 2 < 0 :=
    thirtyFive_negative_numerator_neg hr
  have hcr : (-(34 * r ^ 35) + 35 * r ^ 34 + 2) /
      ((r ^ 35 + 2) * (r ^ 34 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyFive_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyFive fThirtyFiveNum fThirtyFiveDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyFiveNum (r : ℝ) :
    HasDerivAt fThirtyFiveNum (69 * r ^ 68 + 4830 * r ^ 34 - 4692 * r ^ 33) r := by
  unfold fThirtyFiveNum
  convert (((hasDerivAt_pow 69 r).add ((hasDerivAt_pow 35 r).const_mul (138 : ℝ))).sub
    ((hasDerivAt_pow 34 r).const_mul (138 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyFive {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyFive
      (-4 * r ^ 33 * critThirtyFive r / ((r ^ 35 + 2) ^ 2 * (r ^ 34 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyFiveNum (69 * r ^ 68 + 4830 * r ^ 34 - 4692 * r ^ 33) r :=
    hasDerivAt_fThirtyFiveNum r
  have hD : HasDerivAt fThirtyFiveDen
      ((35 * r ^ 34) * (r ^ 34 + 2) + (r ^ 35 + 2) * (34 * r ^ 33)) r := by
    unfold fThirtyFiveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 35 + 2) (35 * r ^ 34) r := by
      simpa using (hasDerivAt_pow 35 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 34 + 2) (34 * r ^ 33) r := by
      simpa using (hasDerivAt_pow 34 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyFiveDen r ≠ 0 := (fThirtyFiveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyFive
  refine h.congr_deriv ?_
  unfold critThirtyFive fThirtyFiveNum fThirtyFiveDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyFive (r : ℝ) :
    HasDerivAt critThirtyFive (critThirtyFiveDeriv r) r := by
  unfold critThirtyFive critThirtyFiveDeriv
  convert (((((hasDerivAt_pow 70 r).const_mul (1156 : ℝ)).sub
    ((hasDerivAt_pow 69 r).const_mul (1225 : ℝ))).sub
    ((hasDerivAt_pow 35 r).const_mul (276 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (4900 : ℝ))) |>.add_const 4624 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyFive : StrictMonoOn critThirtyFive (Set.Ici (1079 / 1000 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (1079 / 1000 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyFive r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyFive r).hasDerivWithinAt
  · intro r hr
    have hr' : 1079 / 1000 ≤ r := interior_subset hr
    exact critThirtyFiveDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerThirtyFive : ℝ := 1079990231086725777 / 1000000000000000000
noncomputable def maximizerUpperThirtyFive : ℝ := 1079990231086725778 / 1000000000000000000

lemma maximizerThirtyFive_interval_width :
    maximizerUpperThirtyFive - maximizerLowerThirtyFive = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyFive, maximizerLowerThirtyFive]

lemma critThirtyFive_lower_neg : critThirtyFive maximizerLowerThirtyFive < 0 := by
  norm_num [critThirtyFive, maximizerLowerThirtyFive]

lemma critThirtyFive_upper_pos : 0 < critThirtyFive maximizerUpperThirtyFive := by
  norm_num [critThirtyFive, maximizerUpperThirtyFive]

lemma exists_critThirtyFive_root :
    ∃ r ∈ Ioo maximizerLowerThirtyFive maximizerUpperThirtyFive, critThirtyFive r = 0 := by
  have hcont : ContinuousOn critThirtyFive
      (Icc maximizerLowerThirtyFive maximizerUpperThirtyFive) := by
    unfold critThirtyFive
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyFive maximizerLowerThirtyFive)
      (critThirtyFive maximizerUpperThirtyFive) := by
    constructor
    · exact critThirtyFive_lower_neg.le
    · exact critThirtyFive_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyFive, maximizerUpperThirtyFive] :
      maximizerLowerThirtyFive ≤ maximizerUpperThirtyFive) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyFive := by
    intro h
    subst r
    exact (ne_of_lt critThirtyFive_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyFive := by
    intro h
    subst r
    exact (ne_of_gt critThirtyFive_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyFive_neg_of_lt_root {r r₀ : ℝ} (hr : 1079 / 1000 ≤ r) (hr₀ : 1079 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyFive r₀ = 0) : critThirtyFive r < 0 := by
  have hlt := strictMonoOn_critThirtyFive hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyFive_pos_of_root_lt {r r₀ : ℝ} (hr : 1079 / 1000 ≤ r) (hr₀ : 1079 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyFive r₀ = 0) : 0 < critThirtyFive r := by
  have hlt := strictMonoOn_critThirtyFive hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyFive_Ici : ContinuousOn fThirtyFive (Set.Ici (1079 / 1000 : ℝ)) := by
  intro r hr
  change 1079 / 1000 ≤ r at hr
  exact (hasDerivAt_fThirtyFive (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyFive_pos_of_lt_root {r r₀ : ℝ} (hr : 1079 / 1000 ≤ r) (hr₀ : 1079 / 1000 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyFive r₀ = 0) : 0 < deriv fThirtyFive r := by
  rw [(hasDerivAt_fThirtyFive (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyFive_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 33 * critThirtyFive r := by
    have hpos : 0 < (4 * r ^ 33) * (-critThirtyFive r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyFive_neg_of_root_lt {r r₀ : ℝ} (hr : 1079 / 1000 ≤ r) (hr₀ : 1079 / 1000 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyFive r₀ = 0) : deriv fThirtyFive r < 0 := by
  rw [(hasDerivAt_fThirtyFive (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyFive_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 33 * critThirtyFive r < 0 := by
    have hpos : 0 < (4 * r ^ 33) * critThirtyFive r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyFive_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyFive maximizerUpperThirtyFive,
      critThirtyFive r₀ = 0 ∧
      IsMaxOn fThirtyFive (Set.Ici (1079 / 1000 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (1079 / 1000 : ℝ), r ≠ r₀ → fThirtyFive r < fThirtyFive r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyFive_root
  have hr₀2 : 1079 / 1000 ≤ r₀ := by
    have hlow : 1079 / 1000 ≤ maximizerLowerThirtyFive := by
      norm_num [maximizerLowerThirtyFive]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyFive (Icc (1079 / 1000 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (1079 / 1000 : ℝ) r₀)
    · exact continuousOn_fThirtyFive_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyFive_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyFive (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyFive_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 1079 / 1000 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyFive_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (1079 / 1000 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyFiveNum (r : ℝ) : ℝ :=
  69 * r ^ 35 + 4830 * r - 4692

noncomputable def criticalValueThirtyFiveDen (r : ℝ) : ℝ :=
  69 * r ^ 35 + 70 * r + 68

noncomputable def criticalValueThirtyFive (r : ℝ) : ℝ :=
  criticalValueThirtyFiveNum r / criticalValueThirtyFiveDen r

lemma criticalValueThirtyFiveDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyFiveDen r := by
  unfold criticalValueThirtyFiveDen
  positivity

lemma fThirtyFive_eq_criticalValueThirtyFive_of_critThirtyFive_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyFive r = 0) : fThirtyFive r = criticalValueThirtyFive r := by
  have hD : 0 < fThirtyFiveDen r := fThirtyFiveDen_pos hr
  have hB : 0 < criticalValueThirtyFiveDen r := criticalValueThirtyFiveDen_pos hr.le
  change fThirtyFiveNum r / fThirtyFiveDen r = criticalValueThirtyFiveNum r / criticalValueThirtyFiveDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyFiveNum r * criticalValueThirtyFiveDen r -
      criticalValueThirtyFiveNum r * fThirtyFiveDen r = 4 * critThirtyFive r := by
    unfold fThirtyFiveNum fThirtyFiveDen criticalValueThirtyFiveNum criticalValueThirtyFiveDen critThirtyFive
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyFiveNum (r : ℝ) :
    HasDerivAt criticalValueThirtyFiveNum (2415 * r ^ 34 + 4830) r := by
  unfold criticalValueThirtyFiveNum
  convert (((hasDerivAt_pow 35 r).const_mul (69 : ℝ)).add
    ((hasDerivAt_id r).const_mul (4830 : ℝ))) |>.sub_const 4692 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyFiveDen (r : ℝ) :
    HasDerivAt criticalValueThirtyFiveDen (2415 * r ^ 34 + 70) r := by
  unfold criticalValueThirtyFiveDen
  convert (((hasDerivAt_pow 35 r).const_mul (69 : ℝ)).add
    ((hasDerivAt_id r).const_mul (70 : ℝ))) |>.add_const 68 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyFive {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyFive
      (328440 * (-34 * r ^ 35 + 35 * r ^ 34 + 2) / (criticalValueThirtyFiveDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyFiveNum (2415 * r ^ 34 + 4830) r :=
    hasDerivAt_criticalValueThirtyFiveNum r
  have hD : HasDerivAt criticalValueThirtyFiveDen (2415 * r ^ 34 + 70) r :=
    hasDerivAt_criticalValueThirtyFiveDen r
  have hne : criticalValueThirtyFiveDen r ≠ 0 := (criticalValueThirtyFiveDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyFive
  refine h.congr_deriv ?_
  have hB : 0 < 69 * r ^ 35 + 70 * r + 68 := by positivity
  unfold criticalValueThirtyFiveNum criticalValueThirtyFiveDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyFive :
    StrictAntiOn criticalValueThirtyFive (Set.Ici (1079 / 1000 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1079 / 1000 : ℝ))
  · intro r hr
    change 1079 / 1000 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyFive (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 1079 / 1000 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyFive hr0).deriv]
    have hnum : 328440 * (-34 * r ^ 35 + 35 * r ^ 34 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyFive_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyFiveDen_pos hr0))


noncomputable def maximumLowerThirtyFive : ℝ := 1327258191992699409 / 1000000000000000000
noncomputable def maximumUpperThirtyFive : ℝ := 1327258191992699415 / 1000000000000000000
noncomputable def thirtyFiveWitnessValue : ℝ := maximumLowerThirtyFive
noncomputable def thirtyFiveCap : ℝ := maximumUpperThirtyFive
noncomputable def thirtyFivePos : ℝ := (thirtyFiveCap + 1) / 2

lemma maximumLowerThirtyFive_le_criticalValueThirtyFive_upper :
    maximumLowerThirtyFive ≤ criticalValueThirtyFive maximizerUpperThirtyFive := by
  norm_num [maximumLowerThirtyFive, criticalValueThirtyFive, criticalValueThirtyFiveNum,
    criticalValueThirtyFiveDen, maximizerUpperThirtyFive]

lemma criticalValueThirtyFive_lower_le_maximumUpperThirtyFive :
    criticalValueThirtyFive maximizerLowerThirtyFive ≤ maximumUpperThirtyFive := by
  norm_num [maximumUpperThirtyFive, criticalValueThirtyFive, criticalValueThirtyFiveNum,
    criticalValueThirtyFiveDen, maximizerLowerThirtyFive]

lemma fThirtyFive_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyFive maximizerUpperThirtyFive)
    (hroot : critThirtyFive r₀ = 0) :
    maximumLowerThirtyFive ≤ fThirtyFive r₀ ∧ fThirtyFive r₀ ≤ maximumUpperThirtyFive := by
  have hLdom : 1079 / 1000 ≤ maximizerLowerThirtyFive := by
    norm_num [maximizerLowerThirtyFive]
  have hUdom : 1079 / 1000 ≤ maximizerUpperThirtyFive := by
    norm_num [maximizerUpperThirtyFive]
  have hrdom : 1079 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyFive_eq_criticalValueThirtyFive_of_critThirtyFive_eq_zero hrpos hroot
  have hlower : criticalValueThirtyFive maximizerUpperThirtyFive ≤ fThirtyFive r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyFive hrdom hUdom hr₀.2).le
  have hupper : fThirtyFive r₀ ≤ criticalValueThirtyFive maximizerLowerThirtyFive := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyFive hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyFive_le_criticalValueThirtyFive_upper.trans hlower,
    hupper.trans criticalValueThirtyFive_lower_le_maximumUpperThirtyFive⟩

theorem exists_twoLevelThirtyFive_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyFive maximizerUpperThirtyFive,
      critThirtyFive r₀ = 0 ∧
      IsMaxOn fThirtyFive (Set.Ici (1079 / 1000 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (1079 / 1000 : ℝ), r ≠ r₀ → fThirtyFive r < fThirtyFive r₀) ∧
      maximumLowerThirtyFive ≤ fThirtyFive r₀ ∧ fThirtyFive r₀ ≤ maximumUpperThirtyFive := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyFive_unique_maximizer
  have hbounds := fThirtyFive_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyFive_value_width :
    maximumUpperThirtyFive - maximumLowerThirtyFive = 6 / 1000000000000000000 := by
  norm_num [maximumUpperThirtyFive, maximumLowerThirtyFive]

lemma fThirtyFive_le_sharpMenuConstant {r : ℝ} (hr : 1079 / 1000 ≤ r) :
    fThirtyFive r ≤ sharpMenuConstant 3 35 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 35) (c := fThirtyFive r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyFive_twoLevel_of_cutoff_le hr)

lemma maximumLowerThirtyFive_le_sharpMenuConstant :
    maximumLowerThirtyFive ≤ sharpMenuConstant 3 35 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyFive_root
  have hLdom : 1079 / 1000 ≤ maximizerLowerThirtyFive := by
    norm_num [maximizerLowerThirtyFive]
  have hrdom : 1079 / 1000 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyFive_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyFive_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163556137187911/1000000000000000`. On `[1000/1079, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyFiveSign (t : ℝ) : ℝ :=
  4624 * t ^ 70 - 4900 * t ^ 69 - 276 * t ^ 35 - 1225 * t + 1156

lemma hasDerivAt_capNormThirtyFiveSign (t : ℝ) :
    HasDerivAt capNormThirtyFiveSign
      (323680 * t ^ 69 - 338100 * t ^ 68 - 9660 * t ^ 34 - 1225) t := by
  unfold capNormThirtyFiveSign
  convert (((((hasDerivAt_pow 70 t).const_mul (4624 : ℝ)).sub
    ((hasDerivAt_pow 69 t).const_mul (4900 : ℝ))).sub
    ((hasDerivAt_pow 35 t).const_mul (276 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1225 : ℝ))) |>.add_const 1156 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyFiveSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    323680 * t ^ 69 - 338100 * t ^ 68 - 9660 * t ^ 34 - 1225 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 68)
  have hpow : t ^ 69 ≤ t ^ 68 := by
    rw [show 69 = 68 + 1 by norm_num, pow_succ]
    nlinarith
  have h34 := pow_nonneg ht0 34
  have h68 := pow_nonneg ht0 68
  nlinarith

lemma strictAntiOn_capNormThirtyFiveSign :
    StrictAntiOn capNormThirtyFiveSign (Icc (1000 / 1079 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1079 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyFiveSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyFiveSign t).deriv]
    exact capNormThirtyFiveSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyFiveSign_endpoint_neg :
    capNormThirtyFiveSign (1000 / 1079 : ℝ) < 0 := by
  norm_num [capNormThirtyFiveSign]

lemma hasDerivAt_capNormThirtyFive {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyFive
      (2 * t ^ 33 * capNormThirtyFiveSign t /
        ((1 + 2 * t ^ 35) ^ 2 * (1 + 2 * t ^ 34) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 35) (70 * t ^ 34) t := by
    convert ((hasDerivAt_pow 35 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 34) (68 * t ^ 33) t := by
    convert ((hasDerivAt_pow 34 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 35 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 34 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (35 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (34 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyFive
  refine h.congr_deriv ?_
  unfold capNormThirtyFiveSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyFive_Icc :
    StrictAntiOn capNormThirtyFive (Icc (1000 / 1079 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1000 / 1079 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyFive (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyFive ht0).deriv]
    have hmem : t ∈ Icc (1000 / 1079 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (1000 / 1079 : ℝ) ∈ Icc (1000 / 1079 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyFiveSign t < 0 :=
      (strictAntiOn_capNormThirtyFiveSign hleft hmem ht.1).trans
        capNormThirtyFiveSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 35 := by positivity
    have hB : 0 < 1 + 2 * t ^ 34 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 33) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyFive_endpoint_le_complementCap :
    capNormThirtyFive (1000 / 1079 : ℝ) ≤ 1163556137187911 / 1000000000000000 := by
  norm_num [capNormThirtyFive]

lemma capNormThirtyFive_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyFive t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 35 := by positivity
  have hB : 0 < 1 + 2 * t ^ 34 := by positivity
  have hg : capNormThirtyFive t =
      (1 + 70 * t ^ 34 - 68 * t ^ 35) /
        ((1 + 2 * t ^ 35) * (1 + 2 * t ^ 34)) := by
    unfold capNormThirtyFive
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 35 * t - 34 + 2 * t ^ 35 := by
    nlinarith [pow_nonneg ht0 35]
  have hfactor : (1 + 2 * t ^ 35) * (1 + 2 * t ^ 34) -
      (1 + 70 * t ^ 34 - 68 * t ^ 35) =
      2 * t ^ 34 * (35 * t - 34 + 2 * t ^ 35) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 35) * (1 + 2 * t ^ 34) -
      (1 + 70 * t ^ 34 - 68 * t ^ 35) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyFive_le_complementCap {t : ℝ} (ht : 1000 / 1079 ≤ t) :
    capNormThirtyFive t ≤ 1163556137187911 / 1000000000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (1000 / 1079 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (1000 / 1079 : ℝ) ∈ Icc (1000 / 1079 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyFive_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyFive_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyFive_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163556137187911 / 1000000000000000)


lemma one_le_thirtyFivePos : 1 ≤ thirtyFivePos := by
  norm_num [thirtyFivePos, thirtyFiveCap, maximumUpperThirtyFive]

lemma complementCap_le_thirtyFivePos : 1163556137187911 / 1000000000000000 ≤ thirtyFivePos := by
  norm_num [thirtyFivePos, thirtyFiveCap, maximumUpperThirtyFive]

lemma one_add_negThirtyFive_le_thirtyFivePos : 1 + 18 / 125 ≤ thirtyFivePos := by
  norm_num [thirtyFivePos, thirtyFiveCap, maximumUpperThirtyFive]

lemma capNormThirtyFive_le_thirtyFivePos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyFive t ≤ thirtyFivePos := by
  by_cases hsmall : t ≤ 1000 / 1079
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyFive 0 = 1 := by norm_num [capNormThirtyFive]
      rw [h0]
      exact one_le_thirtyFivePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyFive_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (1079 / 1000 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyFive (1 / t) ≤ fThirtyFive r₀ := hmax hmem
      rw [fThirtyFive_inv_eq_capNormThirtyFive htpos] at hle
      have hup' : fThirtyFive r₀ ≤ thirtyFiveCap := by simpa [thirtyFiveCap] using hup
      dsimp [thirtyFivePos]
      linarith
  · have hlarge : 1000 / 1079 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyFive_le_complementCap hlarge).trans complementCap_le_thirtyFivePos


lemma power_mean_thirtyFive_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 34 + v ^ 34) ^ 35 ≤ 2 * (u ^ 35 + v ^ 35) ^ 34 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 34, v ^ 34]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (35 : ℝ) / 34) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 34) ^ ((35 : ℝ) / 34) = u ^ 35 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 34) ^ ((35 : ℝ) / 34) = v ^ 35 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 34 + 1 / 2 * v ^ 34
  let B : ℝ := 1 / 2 * u ^ 35 + 1 / 2 * v ^ 35
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((35 : ℝ) / 34) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 34
  have hleft : (A ^ ((35 : ℝ) / 34)) ^ (34 : ℕ) = A ^ (35 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 34 + 1 / 2 * v ^ 34 = (u ^ 34 + v ^ 34) / 2 by ring,
    show 1 / 2 * u ^ 35 + 1 / 2 * v ^ 35 = (u ^ 35 + v ^ 35) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyFive_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 35 q a =
      35 / (∑ b ∈ t, (q a / q b) ^ 35) -
        34 / (∑ b ∈ t, (q a / q b) ^ 34) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-34 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-35 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 34 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 35 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-34 : ℝ) = ((q b) ^ 34)⁻¹ := by
    rw [show (-34 : ℝ) = -((34 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-35 : ℝ) = ((q b) ^ 35)⁻¹ := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 34) =
      q a ^ 34 * ∑ b ∈ t, q b ^ (-34 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 34) = ∑ b ∈ t, q a ^ 34 * ((q b) ^ 34)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 34 * ∑ b ∈ t, ((q b) ^ 34)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 34 * ∑ b ∈ t, q b ^ (-34 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 35) =
      q a ^ 35 * ∑ b ∈ t, q b ^ (-35 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 35) = ∑ b ∈ t, q a ^ 35 * ((q b) ^ 35)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 35 * ∑ b ∈ t, ((q b) ^ 35)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 35 * ∑ b ∈ t, q b ^ (-35 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-five coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyFive_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 35 q a =
      35 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35) -
        34 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 34) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 34) =
          (q a / q a) ^ 34 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 34) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 35) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 35) =
          (q a / q a) ^ 35 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 35) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 35 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyFive_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-five coefficient on at most three actions is at most
`thirtyFivePos`. -/
lemma menuCoeff_thirtyFive_le_thirtyFivePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 35 q a ≤ thirtyFivePos := by
  classical
  rw [menuCoeff_thirtyFive_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyFive] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 34) (c := thirtyFivePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyFive_two hu hv)
      (fun u hu => by simpa [capNormThirtyFive] using capNormThirtyFive_le_thirtyFivePos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-34 : ℝ)) / (∑ a ∈ t, q a ^ (-35 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-35 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-35 : ℝ) ≤ q a ^ (-34 : ℝ) := by
    intro a ha
    rw [show (-34 : ℝ) = 1 + (-35) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyFive_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 35 q a =
      (q a ^ (-35 : ℝ) / (∑ b ∈ t, q b ^ (-35 : ℝ))) *
        (35 - 34 * q a / ((∑ b ∈ t, q b ^ (-34 : ℝ)) /
          (∑ b ∈ t, q b ^ (-35 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-34 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-35 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-34 : ℝ) = q a * q a ^ (-35 : ℝ) := by
    rw [show (-34 : ℝ) = 1 + (-35) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (35/34)^2`. -/
lemma bernoulliThirtyFive_left_identity (x : ℝ) :
    (34 / 35 : ℝ) ^ 69 * ((35 / 34 : ℝ) ^ 2) ^ 35 *
      (1 + 35 * (x / ((35 / 34 : ℝ) ^ 2) - 1)) = 34 * x - 35 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyFive_right_identity (x : ℝ) :
    (34 / 35 : ℝ) ^ 69 * ((35 / 34 : ℝ) ^ 2) ^ 35 *
      (x / ((35 / 34 : ℝ) ^ 2)) ^ 35 =
    (34 / 35 : ℝ) ^ 69 * x ^ 35 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyFive_mul_le {x : ℝ} (hx : 35 / 34 ≤ x) :
    x ^ (-35 : ℝ) * (34 * x - 35) ≤ (34 / 35 : ℝ) ^ 69 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-35 : ℝ) = (x ^ (35 : ℕ))⁻¹ := by
    rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (35 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((35 / 34 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((35 / 34 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 35
  have hM : 0 ≤ (34 / 35 : ℝ) ^ 69 * ((35 / 34 : ℝ) ^ 2) ^ 35 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyFive_left_identity, bernoulliThirtyFive_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyFive_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 35 q a ≤ (34 / 35) ^ 69 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-34 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-35 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-35 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 35 q a =
      (q a ^ (-35 : ℝ) / Z₁₁) * (35 - 34 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyFive_eq_ratio ht hq ha
  have hM : 0 ≤ (34 / 35 : ℝ) ^ 69 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 35 q a
  · linarith
  have hcneg : menuCoeff t 35 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-35 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 35 - 34 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-35 : ℝ) / Z₁₁) * (35 - 34 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (35 : ℝ) / 34 < q a / μ := by
    have h1 : 35 < (34 * q a) / μ := by linarith [hbracket]
    have h2 : 35 * μ < 34 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 35 / 34 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-35 : ℝ) = q a₀ ^ (-35 : ℝ) * x ^ (-35 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-35 : ℝ) / Z₁₁ ≤ x ^ (-35 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-35 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 34 * q a / q a₀ - 35 = 34 * x - 35 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-35 : ℝ) / Z₁₁) * (35 - 34 * q a / μ)) =
        (q a ^ (-35 : ℝ) / Z₁₁) * (34 * q a / μ - 35) := by ring
    _ ≤ (q a ^ (-35 : ℝ) / Z₁₁) * (34 * q a / q a₀ - 35) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 34 * q a / μ = 34 * (q a / μ) := by ring
      have h2q0 : 34 * q a / q a₀ = 34 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-35 : ℝ) / Z₁₁) * (34 * x - 35) := by rw [hfactor]
    _ ≤ x ^ (-35 : ℝ) * (34 * x - 35) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (34 / 35) ^ 69 := rpow_neg_thirtyFive_mul_le hx

lemma neg_thirtyFive_constant_le_18_125 : (34 / 35 : ℝ) ^ 69 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyFive_le_thirtyFiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 35 q a|) ≤ thirtyFiveCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyFivePos - 1 = thirtyFiveCap := by
    dsimp [thirtyFivePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 35 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyFivePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyFive_le_thirtyFivePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyFive_le ht hq ha₀ hmin ha).trans
      neg_thirtyFive_constant_le_18_125)
    one_le_thirtyFivePos one_add_negThirtyFive_le_thirtyFivePos

lemma menuMeanBound_fin_three_thirtyFive_thirtyFiveCap :
    MenuMeanBound (Fin 3) 3 35 thirtyFiveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyFive_le_thirtyFiveCap ht hcard hq

lemma universalMenuBound_three_thirtyFive_thirtyFiveCap :
    UniversalMenuBound 3 35 thirtyFiveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyFive_le_thirtyFiveCap ht hcard hq

lemma sharpMenuConstant_three_thirtyFive_le_thirtyFiveCap :
    sharpMenuConstant 3 35 ≤ thirtyFiveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyFive_thirtyFiveCap

noncomputable def thirtyFiveRationalWitnessValue : ℝ := fThirtyFive maximizerUpperThirtyFive

lemma sum_abs_menuCoeff_thirtyFive_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 35
      (witnessQ maximizerUpperThirtyFive) a|) = thirtyFiveRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyFive_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperThirtyFive] : 1079 / 1000 ≤ maximizerUpperThirtyFive)]
  rfl

lemma thirtyFiveRationalWitnessValue_le_sharpMenuConstant :
    thirtyFiveRationalWitnessValue ≤ sharpMenuConstant 3 35 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 35) (c := thirtyFiveRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyFive)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyFive]) i)
    sum_abs_menuCoeff_thirtyFive_twoLevel_maximizerUpper

lemma thirtyFiveWitnessValue_le_thirtyFiveRationalWitnessValue :
    thirtyFiveWitnessValue ≤ thirtyFiveRationalWitnessValue := by
  norm_num [thirtyFiveWitnessValue, maximumLowerThirtyFive, thirtyFiveRationalWitnessValue,
    fThirtyFive, fThirtyFiveNum, fThirtyFiveDen, maximizerUpperThirtyFive]

lemma thirtyFiveWitnessValue_le_sharpMenuConstant :
    thirtyFiveWitnessValue ≤ sharpMenuConstant 3 35 :=
  thirtyFiveWitnessValue_le_thirtyFiveRationalWitnessValue.trans
    thirtyFiveRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyFive_bracket_thirtyFiveCap :
    thirtyFiveWitnessValue ≤ sharpMenuConstant 3 35 ∧
      sharpMenuConstant 3 35 ≤ thirtyFiveCap :=
  ⟨thirtyFiveWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyFive_le_thirtyFiveCap⟩

lemma thirtyFiveCap_bracket_width :
    thirtyFiveCap - thirtyFiveWitnessValue = 6 / 1000000000000000000 := by
  norm_num [thirtyFiveCap, thirtyFiveWitnessValue, maximumUpperThirtyFive, maximumLowerThirtyFive]

lemma thirtyFiveCap_eq_explicit : thirtyFiveCap = 1327258191992699415 / 1000000000000000000 := by
  rfl

lemma thirtyFivePos_eq_explicit : thirtyFivePos = 2327258191992699415 / 2000000000000000000 := by
  norm_num [thirtyFivePos, thirtyFiveCap, maximumUpperThirtyFive]

lemma thirtyFiveCap_lt_four_thirds : thirtyFiveCap < 4 / 3 := by
  norm_num [thirtyFiveCap, maximumUpperThirtyFive]

lemma sharpMenuConstant_three_thirtyFive_lt_four_thirds :
    sharpMenuConstant 3 35 < 4 / 3 :=
  sharpMenuConstant_three_thirtyFive_le_thirtyFiveCap.trans_lt thirtyFiveCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyFive_explicit :
    MenuMeanBound (Fin 3) 3 35 (1327258191992699415 / 1000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyFive_le_thirtyFiveCap (A := Fin 3) ht hcard hq
  norm_num [thirtyFiveCap, maximumUpperThirtyFive] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyFive_bracket_explicit :
    (1327258191992699409 / 1000000000000000000 : ℝ) ≤ sharpMenuConstant 3 35 ∧
      sharpMenuConstant 3 35 ≤ 1327258191992699415 / 1000000000000000000 := by
  simpa only [thirtyFiveWitnessValue, thirtyFiveCap, maximumLowerThirtyFive, maximumUpperThirtyFive] using
    sharpMenuConstant_three_thirtyFive_bracket_thirtyFiveCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyFiveTightM10

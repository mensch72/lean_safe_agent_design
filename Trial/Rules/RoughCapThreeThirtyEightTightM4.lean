import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-eight: two-level scalar classification

The critical point is approximately `1.07336124444389259076`, below the
previous `43/40` cutoff.  We classify on `[107/100, ∞)`; its reciprocal
`100/107` is used for the complementary normalized-coefficient estimate.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyEightNum (r : ℝ) : ℝ :=
  r ^ 75 + 150 * r ^ 38 - 150 * r ^ 37 - 4

noncomputable def fThirtyEightDen (r : ℝ) : ℝ := (r ^ 38 + 2) * (r ^ 37 + 2)

noncomputable def fThirtyEight (r : ℝ) : ℝ := fThirtyEightNum r / fThirtyEightDen r

noncomputable def critThirtyEight (r : ℝ) : ℝ :=
  1369 * r ^ 76 - 1444 * r ^ 75 - 300 * r ^ 38 - 5776 * r + 5476

noncomputable def critThirtyEightDeriv (r : ℝ) : ℝ :=
  104044 * r ^ 75 - 108300 * r ^ 74 - 11400 * r ^ 37 - 5776

noncomputable def capNormThirtyEight (t : ℝ) : ℝ :=
  38 / (1 + 2 * t ^ 38) - 37 / (1 + 2 * t ^ 37)

lemma menuCoeff_thirtyEight_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 38 (witnessQ r) a =
      if a = 0 then
        r ^ 37 * (r ^ 38 + 76 * r - 74) / ((r ^ 38 + 2) * (r ^ 37 + 2))
      else
        (-37 * r ^ 38 + 38 * r ^ 37 + 2) / ((r ^ 38 + 2) * (r ^ 37 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyEightDeriv_pos_of_cutoff_le {r : ℝ} (hr : 107 / 100 ≤ r) :
    0 < critThirtyEightDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h36 : (12 : ℝ) ≤ r ^ 37 :=
    (by norm_num : (12 : ℝ) ≤ (107 / 100 : ℝ) ^ 37).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 107 / 100) hr 37)
  have hlin : (3000 : ℝ) ≤ 104044 * r - 108300 := by linarith
  have h72 : (12 : ℝ) * r ^ 37 ≤ r ^ 74 := by
    calc
      (12 : ℝ) * r ^ 37 ≤ r ^ 37 * r ^ 37 :=
        mul_le_mul_of_nonneg_right h36 (pow_nonneg hr0 37)
      _ = r ^ 74 := by ring
  have hmul : (3000 : ℝ) * (12 * r ^ 37) ≤
      (104044 * r - 108300) * r ^ 74 := by
    apply mul_le_mul hlin h72
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 37)
    · linarith
  have hid : (104044 * r - 108300) * r ^ 74 =
      104044 * r ^ 75 - 108300 * r ^ 74 := by ring
  unfold critThirtyEightDeriv
  rw [← hid]
  nlinarith [h36]



lemma thirtyEight_negative_numerator_neg {r : ℝ} (hr : 107 / 100 ≤ r) :
    -37 * r ^ 38 + 38 * r ^ 37 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h36 : (12 : ℝ) ≤ r ^ 37 :=
    (by norm_num : (12 : ℝ) ≤ (107 / 100 : ℝ) ^ 37).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 107 / 100) hr 37)
  have hlin : (159 / 100 : ℝ) ≤ 37 * r - 38 := by linarith
  have hprod : (12 : ℝ) * (159 / 100) ≤ r ^ 37 * (37 * r - 38) :=
    mul_le_mul h36 hlin (by norm_num) (pow_nonneg hrpos.le 37)
  have hfactor : -37 * r ^ 38 + 38 * r ^ 37 + 2 =
      2 - r ^ 37 * (37 * r - 38) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyEightDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyEightDen r := by
  unfold fThirtyEightDen
  positivity

lemma fThirtyEight_inv_eq_capNormThirtyEight {t : ℝ} (ht : 0 < t) :
    fThirtyEight (1 / t) = 2 * capNormThirtyEight t - 1 := by
  unfold fThirtyEight fThirtyEightNum fThirtyEightDen capNormThirtyEight
  field_simp [ht.ne']
  ring

/-- On `r ≥ 107/100`, the exponent-thirty-eight absolute coefficient sum is `fThirtyEight`. -/
lemma sum_abs_menuCoeff_thirtyEight_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 107 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 38
      (witnessQ r) a|) = fThirtyEight r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 38 + 2) * (r ^ 37 + 2) := by positivity
  have hc0num : 0 < r ^ 37 * (r ^ 38 + 76 * r - 74) := by
    apply mul_pos (pow_pos hrpos 37)
    nlinarith [pow_pos hrpos 38]
  have hc0 : 0 < r ^ 37 * (r ^ 38 + 76 * r - 74) /
      ((r ^ 38 + 2) * (r ^ 37 + 2)) := div_pos hc0num hD
  have hcrnum : -37 * r ^ 38 + 38 * r ^ 37 + 2 < 0 :=
    thirtyEight_negative_numerator_neg hr
  have hcr : (-(37 * r ^ 38) + 38 * r ^ 37 + 2) /
      ((r ^ 38 + 2) * (r ^ 37 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyEight_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyEight fThirtyEightNum fThirtyEightDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyEightNum (r : ℝ) :
    HasDerivAt fThirtyEightNum (75 * r ^ 74 + 5700 * r ^ 37 - 5550 * r ^ 36) r := by
  unfold fThirtyEightNum
  convert (((hasDerivAt_pow 75 r).add ((hasDerivAt_pow 38 r).const_mul (150 : ℝ))).sub
    ((hasDerivAt_pow 37 r).const_mul (150 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyEight {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyEight
      (-4 * r ^ 36 * critThirtyEight r / ((r ^ 38 + 2) ^ 2 * (r ^ 37 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyEightNum (75 * r ^ 74 + 5700 * r ^ 37 - 5550 * r ^ 36) r :=
    hasDerivAt_fThirtyEightNum r
  have hD : HasDerivAt fThirtyEightDen
      ((38 * r ^ 37) * (r ^ 37 + 2) + (r ^ 38 + 2) * (37 * r ^ 36)) r := by
    unfold fThirtyEightDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 38 + 2) (38 * r ^ 37) r := by
      simpa using (hasDerivAt_pow 38 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 37 + 2) (37 * r ^ 36) r := by
      simpa using (hasDerivAt_pow 37 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyEightDen r ≠ 0 := (fThirtyEightDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyEight
  refine h.congr_deriv ?_
  unfold critThirtyEight fThirtyEightNum fThirtyEightDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyEight (r : ℝ) :
    HasDerivAt critThirtyEight (critThirtyEightDeriv r) r := by
  unfold critThirtyEight critThirtyEightDeriv
  convert (((((hasDerivAt_pow 76 r).const_mul (1369 : ℝ)).sub
    ((hasDerivAt_pow 75 r).const_mul (1444 : ℝ))).sub
    ((hasDerivAt_pow 38 r).const_mul (300 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (5776 : ℝ))) |>.add_const 5476 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyEight : StrictMonoOn critThirtyEight (Set.Ici (107 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (107 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyEight r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyEight r).hasDerivWithinAt
  · intro r hr
    have hr' : 107 / 100 ≤ r := interior_subset hr
    exact critThirtyEightDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerThirtyEight : ℝ := 1073361244443892590 / 1000000000000000000
noncomputable def maximizerUpperThirtyEight : ℝ := 1073361244443892591 / 1000000000000000000

lemma maximizerThirtyEight_interval_width :
    maximizerUpperThirtyEight - maximizerLowerThirtyEight = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyEight, maximizerLowerThirtyEight]

lemma critThirtyEight_lower_neg : critThirtyEight maximizerLowerThirtyEight < 0 := by
  norm_num [critThirtyEight, maximizerLowerThirtyEight]

lemma critThirtyEight_upper_pos : 0 < critThirtyEight maximizerUpperThirtyEight := by
  norm_num [critThirtyEight, maximizerUpperThirtyEight]

lemma exists_critThirtyEight_root :
    ∃ r ∈ Ioo maximizerLowerThirtyEight maximizerUpperThirtyEight, critThirtyEight r = 0 := by
  have hcont : ContinuousOn critThirtyEight
      (Icc maximizerLowerThirtyEight maximizerUpperThirtyEight) := by
    unfold critThirtyEight
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyEight maximizerLowerThirtyEight)
      (critThirtyEight maximizerUpperThirtyEight) := by
    constructor
    · exact critThirtyEight_lower_neg.le
    · exact critThirtyEight_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyEight, maximizerUpperThirtyEight] :
      maximizerLowerThirtyEight ≤ maximizerUpperThirtyEight) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyEight := by
    intro h
    subst r
    exact (ne_of_lt critThirtyEight_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyEight := by
    intro h
    subst r
    exact (ne_of_gt critThirtyEight_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyEight_neg_of_lt_root {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyEight r₀ = 0) : critThirtyEight r < 0 := by
  have hlt := strictMonoOn_critThirtyEight hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyEight_pos_of_root_lt {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyEight r₀ = 0) : 0 < critThirtyEight r := by
  have hlt := strictMonoOn_critThirtyEight hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyEight_Ici : ContinuousOn fThirtyEight (Set.Ici (107 / 100 : ℝ)) := by
  intro r hr
  change 107 / 100 ≤ r at hr
  exact (hasDerivAt_fThirtyEight (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyEight_pos_of_lt_root {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyEight r₀ = 0) : 0 < deriv fThirtyEight r := by
  rw [(hasDerivAt_fThirtyEight (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyEight_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 36 * critThirtyEight r := by
    have hpos : 0 < (4 * r ^ 36) * (-critThirtyEight r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyEight_neg_of_root_lt {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyEight r₀ = 0) : deriv fThirtyEight r < 0 := by
  rw [(hasDerivAt_fThirtyEight (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyEight_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 36 * critThirtyEight r < 0 := by
    have hpos : 0 < (4 * r ^ 36) * critThirtyEight r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyEight_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyEight maximizerUpperThirtyEight,
      critThirtyEight r₀ = 0 ∧
      IsMaxOn fThirtyEight (Set.Ici (107 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (107 / 100 : ℝ), r ≠ r₀ → fThirtyEight r < fThirtyEight r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyEight_root
  have hr₀2 : 107 / 100 ≤ r₀ := by
    have hlow : 107 / 100 ≤ maximizerLowerThirtyEight := by
      norm_num [maximizerLowerThirtyEight]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyEight (Icc (107 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (107 / 100 : ℝ) r₀)
    · exact continuousOn_fThirtyEight_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyEight_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyEight (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyEight_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 107 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyEight_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (107 / 100 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyEightNum (r : ℝ) : ℝ :=
  75 * r ^ 38 + 5700 * r - 5550

noncomputable def criticalValueThirtyEightDen (r : ℝ) : ℝ :=
  75 * r ^ 38 + 76 * r + 74

noncomputable def criticalValueThirtyEight (r : ℝ) : ℝ :=
  criticalValueThirtyEightNum r / criticalValueThirtyEightDen r

lemma criticalValueThirtyEightDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyEightDen r := by
  unfold criticalValueThirtyEightDen
  positivity

lemma fThirtyEight_eq_criticalValueThirtyEight_of_critThirtyEight_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyEight r = 0) : fThirtyEight r = criticalValueThirtyEight r := by
  have hD : 0 < fThirtyEightDen r := fThirtyEightDen_pos hr
  have hB : 0 < criticalValueThirtyEightDen r := criticalValueThirtyEightDen_pos hr.le
  change fThirtyEightNum r / fThirtyEightDen r = criticalValueThirtyEightNum r / criticalValueThirtyEightDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyEightNum r * criticalValueThirtyEightDen r -
      criticalValueThirtyEightNum r * fThirtyEightDen r = 4 * critThirtyEight r := by
    unfold fThirtyEightNum fThirtyEightDen criticalValueThirtyEightNum criticalValueThirtyEightDen critThirtyEight
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyEightNum (r : ℝ) :
    HasDerivAt criticalValueThirtyEightNum (2850 * r ^ 37 + 5700) r := by
  unfold criticalValueThirtyEightNum
  convert (((hasDerivAt_pow 38 r).const_mul (75 : ℝ)).add
    ((hasDerivAt_id r).const_mul (5700 : ℝ))) |>.sub_const 5550 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyEightDen (r : ℝ) :
    HasDerivAt criticalValueThirtyEightDen (2850 * r ^ 37 + 76) r := by
  unfold criticalValueThirtyEightDen
  convert (((hasDerivAt_pow 38 r).const_mul (75 : ℝ)).add
    ((hasDerivAt_id r).const_mul (76 : ℝ))) |>.add_const 74 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyEight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyEight
      (421800 * (-37 * r ^ 38 + 38 * r ^ 37 + 2) / (criticalValueThirtyEightDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyEightNum (2850 * r ^ 37 + 5700) r :=
    hasDerivAt_criticalValueThirtyEightNum r
  have hD : HasDerivAt criticalValueThirtyEightDen (2850 * r ^ 37 + 76) r :=
    hasDerivAt_criticalValueThirtyEightDen r
  have hne : criticalValueThirtyEightDen r ≠ 0 := (criticalValueThirtyEightDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyEight
  refine h.congr_deriv ?_
  have hB : 0 < 75 * r ^ 38 + 76 * r + 74 := by positivity
  unfold criticalValueThirtyEightNum criticalValueThirtyEightDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyEight :
    StrictAntiOn criticalValueThirtyEight (Set.Ici (107 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (107 / 100 : ℝ))
  · intro r hr
    change 107 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyEight (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 107 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyEight hr0).deriv]
    have hnum : 421800 * (-37 * r ^ 38 + 38 * r ^ 37 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyEight_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyEightDen_pos hr0))


noncomputable def maximumLowerThirtyEight : ℝ := 13272690659141849080 / 10000000000000000000
noncomputable def maximumUpperThirtyEight : ℝ := 13272690659141849138 / 10000000000000000000
noncomputable def thirtyEightWitnessValue : ℝ := maximumLowerThirtyEight
noncomputable def thirtyEightCap : ℝ := maximumUpperThirtyEight
noncomputable def thirtyEightPos : ℝ := (thirtyEightCap + 1) / 2

lemma maximumLowerThirtyEight_le_criticalValueThirtyEight_upper :
    maximumLowerThirtyEight ≤ criticalValueThirtyEight maximizerUpperThirtyEight := by
  norm_num [maximumLowerThirtyEight, criticalValueThirtyEight, criticalValueThirtyEightNum,
    criticalValueThirtyEightDen, maximizerUpperThirtyEight]

lemma criticalValueThirtyEight_lower_le_maximumUpperThirtyEight :
    criticalValueThirtyEight maximizerLowerThirtyEight ≤ maximumUpperThirtyEight := by
  norm_num [maximumUpperThirtyEight, criticalValueThirtyEight, criticalValueThirtyEightNum,
    criticalValueThirtyEightDen, maximizerLowerThirtyEight]

lemma fThirtyEight_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyEight maximizerUpperThirtyEight)
    (hroot : critThirtyEight r₀ = 0) :
    maximumLowerThirtyEight ≤ fThirtyEight r₀ ∧ fThirtyEight r₀ ≤ maximumUpperThirtyEight := by
  have hLdom : 107 / 100 ≤ maximizerLowerThirtyEight := by
    norm_num [maximizerLowerThirtyEight]
  have hUdom : 107 / 100 ≤ maximizerUpperThirtyEight := by
    norm_num [maximizerUpperThirtyEight]
  have hrdom : 107 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyEight_eq_criticalValueThirtyEight_of_critThirtyEight_eq_zero hrpos hroot
  have hlower : criticalValueThirtyEight maximizerUpperThirtyEight ≤ fThirtyEight r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyEight hrdom hUdom hr₀.2).le
  have hupper : fThirtyEight r₀ ≤ criticalValueThirtyEight maximizerLowerThirtyEight := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyEight hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyEight_le_criticalValueThirtyEight_upper.trans hlower,
    hupper.trans criticalValueThirtyEight_lower_le_maximumUpperThirtyEight⟩

theorem exists_twoLevelThirtyEight_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyEight maximizerUpperThirtyEight,
      critThirtyEight r₀ = 0 ∧
      IsMaxOn fThirtyEight (Set.Ici (107 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (107 / 100 : ℝ), r ≠ r₀ → fThirtyEight r < fThirtyEight r₀) ∧
      maximumLowerThirtyEight ≤ fThirtyEight r₀ ∧ fThirtyEight r₀ ≤ maximumUpperThirtyEight := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyEight_unique_maximizer
  have hbounds := fThirtyEight_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyEight_value_width :
    maximumUpperThirtyEight - maximumLowerThirtyEight = 58 / 10000000000000000000 := by
  norm_num [maximumUpperThirtyEight, maximumLowerThirtyEight]

lemma fThirtyEight_le_sharpMenuConstant {r : ℝ} (hr : 107 / 100 ≤ r) :
    fThirtyEight r ≤ sharpMenuConstant 3 38 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 38) (c := fThirtyEight r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyEight_twoLevel_of_cutoff_le hr)

lemma maximumLowerThirtyEight_le_sharpMenuConstant :
    maximumLowerThirtyEight ≤ sharpMenuConstant 3 38 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyEight_root
  have hLdom : 107 / 100 ≤ maximizerLowerThirtyEight := by
    norm_num [maximizerLowerThirtyEight]
  have hrdom : 107 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyEight_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyEight_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. On `[100/107, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyEightSign (t : ℝ) : ℝ :=
  5476 * t ^ 76 - 5776 * t ^ 75 - 300 * t ^ 38 - 1444 * t + 1369

lemma hasDerivAt_capNormThirtyEightSign (t : ℝ) :
    HasDerivAt capNormThirtyEightSign
      (416176 * t ^ 75 - 433200 * t ^ 74 - 11400 * t ^ 37 - 1444) t := by
  unfold capNormThirtyEightSign
  convert (((((hasDerivAt_pow 76 t).const_mul (5476 : ℝ)).sub
    ((hasDerivAt_pow 75 t).const_mul (5776 : ℝ))).sub
    ((hasDerivAt_pow 38 t).const_mul (300 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1444 : ℝ))) |>.add_const 1369 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyEightSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    416176 * t ^ 75 - 433200 * t ^ 74 - 11400 * t ^ 37 - 1444 < 0 := by
  have hpow : t ^ 75 ≤ t ^ 74 := by
    rw [show 75 = 74 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 74]
  have h36 := pow_nonneg ht0 37
  have h72 := pow_nonneg ht0 74
  nlinarith

lemma strictAntiOn_capNormThirtyEightSign :
    StrictAntiOn capNormThirtyEightSign (Icc (100 / 107 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 107 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyEightSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyEightSign t).deriv]
    exact capNormThirtyEightSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyEightSign_endpoint_neg :
    capNormThirtyEightSign (100 / 107 : ℝ) < 0 := by
  norm_num [capNormThirtyEightSign]

lemma hasDerivAt_capNormThirtyEight {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyEight
      (2 * t ^ 36 * capNormThirtyEightSign t /
        ((1 + 2 * t ^ 38) ^ 2 * (1 + 2 * t ^ 37) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 38) (76 * t ^ 37) t := by
    convert ((hasDerivAt_pow 38 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 37) (74 * t ^ 36) t := by
    convert ((hasDerivAt_pow 37 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 38 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 37 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (38 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (37 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyEight
  refine h.congr_deriv ?_
  unfold capNormThirtyEightSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyEight_Icc :
    StrictAntiOn capNormThirtyEight (Icc (100 / 107 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 107 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyEight (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyEight ht0).deriv]
    have hmem : t ∈ Icc (100 / 107 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 107 : ℝ) ∈ Icc (100 / 107 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyEightSign t < 0 :=
      (strictAntiOn_capNormThirtyEightSign hleft hmem ht.1).trans
        capNormThirtyEightSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 38 := by positivity
    have hB : 0 < 1 + 2 * t ^ 37 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 36) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyEight_endpoint_le_complementCap :
    capNormThirtyEight (100 / 107 : ℝ) ≤ 1163 / 1000 := by
  norm_num [capNormThirtyEight]

lemma capNormThirtyEight_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyEight t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 38 := by positivity
  have hB : 0 < 1 + 2 * t ^ 37 := by positivity
  have hg : capNormThirtyEight t =
      (1 + 76 * t ^ 37 - 74 * t ^ 38) /
        ((1 + 2 * t ^ 38) * (1 + 2 * t ^ 37)) := by
    unfold capNormThirtyEight
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 38 * t - 37 + 2 * t ^ 38 := by
    nlinarith [pow_nonneg ht0 38]
  have hfactor : (1 + 2 * t ^ 38) * (1 + 2 * t ^ 37) -
      (1 + 76 * t ^ 37 - 74 * t ^ 38) =
      2 * t ^ 37 * (38 * t - 37 + 2 * t ^ 38) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 38) * (1 + 2 * t ^ 37) -
      (1 + 76 * t ^ 37 - 74 * t ^ 38) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyEight_le_complementCap {t : ℝ} (ht : 100 / 107 ≤ t) :
    capNormThirtyEight t ≤ 1163 / 1000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 107 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 107 : ℝ) ∈ Icc (100 / 107 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyEight_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyEight_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyEight_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163 / 1000)


lemma one_le_thirtyEightPos : 1 ≤ thirtyEightPos := by
  norm_num [thirtyEightPos, thirtyEightCap, maximumUpperThirtyEight]

lemma complementCap_le_thirtyEightPos : 1163 / 1000 ≤ thirtyEightPos := by
  norm_num [thirtyEightPos, thirtyEightCap, maximumUpperThirtyEight]

lemma one_add_negThirtyEight_le_thirtyEightPos : 1 + 17 / 125 ≤ thirtyEightPos := by
  norm_num [thirtyEightPos, thirtyEightCap, maximumUpperThirtyEight]

lemma capNormThirtyEight_le_thirtyEightPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyEight t ≤ thirtyEightPos := by
  by_cases hsmall : t ≤ 100 / 107
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyEight 0 = 1 := by norm_num [capNormThirtyEight]
      rw [h0]
      exact one_le_thirtyEightPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyEight_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (107 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyEight (1 / t) ≤ fThirtyEight r₀ := hmax hmem
      rw [fThirtyEight_inv_eq_capNormThirtyEight htpos] at hle
      have hup' : fThirtyEight r₀ ≤ thirtyEightCap := by simpa [thirtyEightCap] using hup
      dsimp [thirtyEightPos]
      linarith
  · have hlarge : 100 / 107 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyEight_le_complementCap hlarge).trans complementCap_le_thirtyEightPos


lemma power_mean_thirtyEight_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 37 + v ^ 37) ^ 38 ≤ 2 * (u ^ 38 + v ^ 38) ^ 37 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 37, v ^ 37]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (38 : ℝ) / 37) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 37) ^ ((38 : ℝ) / 37) = u ^ 38 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 37) ^ ((38 : ℝ) / 37) = v ^ 38 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 37 + 1 / 2 * v ^ 37
  let B : ℝ := 1 / 2 * u ^ 38 + 1 / 2 * v ^ 38
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((38 : ℝ) / 37) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 37
  have hleft : (A ^ ((38 : ℝ) / 37)) ^ (37 : ℕ) = A ^ (38 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 37 + 1 / 2 * v ^ 37 = (u ^ 37 + v ^ 37) / 2 by ring,
    show 1 / 2 * u ^ 38 + 1 / 2 * v ^ 38 = (u ^ 38 + v ^ 38) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyEight_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 38 q a =
      38 / (∑ b ∈ t, (q a / q b) ^ 38) -
        37 / (∑ b ∈ t, (q a / q b) ^ 37) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-37 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-38 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 37 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 38 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-37 : ℝ) = ((q b) ^ 37)⁻¹ := by
    rw [show (-37 : ℝ) = -((37 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-38 : ℝ) = ((q b) ^ 38)⁻¹ := by
    rw [show (-38 : ℝ) = -((38 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 37) =
      q a ^ 37 * ∑ b ∈ t, q b ^ (-37 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 37) = ∑ b ∈ t, q a ^ 37 * ((q b) ^ 37)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 37 * ∑ b ∈ t, ((q b) ^ 37)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 37 * ∑ b ∈ t, q b ^ (-37 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 38) =
      q a ^ 38 * ∑ b ∈ t, q b ^ (-38 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 38) = ∑ b ∈ t, q a ^ 38 * ((q b) ^ 38)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 38 * ∑ b ∈ t, ((q b) ^ 38)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 38 * ∑ b ∈ t, q b ^ (-38 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-eight coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyEight_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 38 q a =
      38 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38) -
        37 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 37) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 37) =
          (q a / q a) ^ 37 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 37) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 38) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 38) =
          (q a / q a) ^ 38 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 38) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyEight_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-eight coefficient on at most three actions is at most
`thirtyEightPos`. -/
lemma menuCoeff_thirtyEight_le_thirtyEightPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 38 q a ≤ thirtyEightPos := by
  classical
  rw [menuCoeff_thirtyEight_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyEight] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 37) (c := thirtyEightPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyEight_two hu hv)
      (fun u hu => by simpa [capNormThirtyEight] using capNormThirtyEight_le_thirtyEightPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-37 : ℝ)) / (∑ a ∈ t, q a ^ (-38 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-38 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-38 : ℝ) ≤ q a ^ (-37 : ℝ) := by
    intro a ha
    rw [show (-37 : ℝ) = 1 + (-38) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyEight_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 38 q a =
      (q a ^ (-38 : ℝ) / (∑ b ∈ t, q b ^ (-38 : ℝ))) *
        (38 - 37 * q a / ((∑ b ∈ t, q b ^ (-37 : ℝ)) /
          (∑ b ∈ t, q b ^ (-38 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-37 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-38 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-37 : ℝ) = q a * q a ^ (-38 : ℝ) := by
    rw [show (-37 : ℝ) = 1 + (-38) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (38/37)^2`. -/
lemma bernoulliThirtyEight_left_identity (x : ℝ) :
    (37 / 38 : ℝ) ^ 75 * ((38 / 37 : ℝ) ^ 2) ^ 38 *
      (1 + 38 * (x / ((38 / 37 : ℝ) ^ 2) - 1)) = 37 * x - 38 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyEight_right_identity (x : ℝ) :
    (37 / 38 : ℝ) ^ 75 * ((38 / 37 : ℝ) ^ 2) ^ 38 *
      (x / ((38 / 37 : ℝ) ^ 2)) ^ 38 =
    (37 / 38 : ℝ) ^ 75 * x ^ 38 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyEight_mul_le {x : ℝ} (hx : 38 / 37 ≤ x) :
    x ^ (-38 : ℝ) * (37 * x - 38) ≤ (37 / 38 : ℝ) ^ 75 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-38 : ℝ) = (x ^ (38 : ℕ))⁻¹ := by
    rw [show (-38 : ℝ) = -((38 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (38 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((38 / 37 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((38 / 37 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 38
  have hM : 0 ≤ (37 / 38 : ℝ) ^ 75 * ((38 / 37 : ℝ) ^ 2) ^ 38 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyEight_left_identity, bernoulliThirtyEight_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyEight_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 38 q a ≤ (37 / 38) ^ 75 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-37 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-38 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-38 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 38 q a =
      (q a ^ (-38 : ℝ) / Z₁₁) * (38 - 37 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyEight_eq_ratio ht hq ha
  have hM : 0 ≤ (37 / 38 : ℝ) ^ 75 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 38 q a
  · linarith
  have hcneg : menuCoeff t 38 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-38 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 38 - 37 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-38 : ℝ) / Z₁₁) * (38 - 37 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (38 : ℝ) / 37 < q a / μ := by
    have h1 : 38 < (37 * q a) / μ := by linarith [hbracket]
    have h2 : 38 * μ < 37 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 38 / 37 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-38 : ℝ) = q a₀ ^ (-38 : ℝ) * x ^ (-38 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-38 : ℝ) / Z₁₁ ≤ x ^ (-38 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-38 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 37 * q a / q a₀ - 38 = 37 * x - 38 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-38 : ℝ) / Z₁₁) * (38 - 37 * q a / μ)) =
        (q a ^ (-38 : ℝ) / Z₁₁) * (37 * q a / μ - 38) := by ring
    _ ≤ (q a ^ (-38 : ℝ) / Z₁₁) * (37 * q a / q a₀ - 38) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 37 * q a / μ = 37 * (q a / μ) := by ring
      have h2q0 : 37 * q a / q a₀ = 37 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-38 : ℝ) / Z₁₁) * (37 * x - 38) := by rw [hfactor]
    _ ≤ x ^ (-38 : ℝ) * (37 * x - 38) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (37 / 38) ^ 75 := rpow_neg_thirtyEight_mul_le hx

lemma neg_thirtyEight_constant_le_17_125 : (37 / 38 : ℝ) ^ 75 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyEight_le_thirtyEightCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 38 q a|) ≤ thirtyEightCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyEightPos - 1 = thirtyEightCap := by
    dsimp [thirtyEightPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 38 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyEightPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyEight_le_thirtyEightPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyEight_le ht hq ha₀ hmin ha).trans
      neg_thirtyEight_constant_le_17_125)
    one_le_thirtyEightPos one_add_negThirtyEight_le_thirtyEightPos

lemma menuMeanBound_fin_three_thirtyEight_thirtyEightCap :
    MenuMeanBound (Fin 3) 3 38 thirtyEightCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyEight_le_thirtyEightCap ht hcard hq

lemma universalMenuBound_three_thirtyEight_thirtyEightCap :
    UniversalMenuBound 3 38 thirtyEightCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyEight_le_thirtyEightCap ht hcard hq

lemma sharpMenuConstant_three_thirtyEight_le_thirtyEightCap :
    sharpMenuConstant 3 38 ≤ thirtyEightCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyEight_thirtyEightCap

noncomputable def thirtyEightRationalWitnessValue : ℝ := fThirtyEight maximizerUpperThirtyEight

lemma sum_abs_menuCoeff_thirtyEight_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 38
      (witnessQ maximizerUpperThirtyEight) a|) = thirtyEightRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyEight_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperThirtyEight] : 107 / 100 ≤ maximizerUpperThirtyEight)]
  rfl

lemma thirtyEightRationalWitnessValue_le_sharpMenuConstant :
    thirtyEightRationalWitnessValue ≤ sharpMenuConstant 3 38 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 38) (c := thirtyEightRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyEight)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyEight]) i)
    sum_abs_menuCoeff_thirtyEight_twoLevel_maximizerUpper

lemma thirtyEightWitnessValue_le_thirtyEightRationalWitnessValue :
    thirtyEightWitnessValue ≤ thirtyEightRationalWitnessValue := by
  norm_num [thirtyEightWitnessValue, maximumLowerThirtyEight, thirtyEightRationalWitnessValue,
    fThirtyEight, fThirtyEightNum, fThirtyEightDen, maximizerUpperThirtyEight]

lemma thirtyEightWitnessValue_le_sharpMenuConstant :
    thirtyEightWitnessValue ≤ sharpMenuConstant 3 38 :=
  thirtyEightWitnessValue_le_thirtyEightRationalWitnessValue.trans
    thirtyEightRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyEight_bracket_thirtyEightCap :
    thirtyEightWitnessValue ≤ sharpMenuConstant 3 38 ∧
      sharpMenuConstant 3 38 ≤ thirtyEightCap :=
  ⟨thirtyEightWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyEight_le_thirtyEightCap⟩

lemma thirtyEightCap_bracket_width :
    thirtyEightCap - thirtyEightWitnessValue = 58 / 10000000000000000000 := by
  norm_num [thirtyEightCap, thirtyEightWitnessValue, maximumUpperThirtyEight, maximumLowerThirtyEight]

lemma thirtyEightCap_eq_explicit : thirtyEightCap = 13272690659141849138 / 10000000000000000000 := by
  rfl

lemma thirtyEightPos_eq_explicit : thirtyEightPos = 23272690659141849138 / 20000000000000000000 := by
  norm_num [thirtyEightPos, thirtyEightCap, maximumUpperThirtyEight]

lemma thirtyEightCap_lt_four_thirds : thirtyEightCap < 4 / 3 := by
  norm_num [thirtyEightCap, maximumUpperThirtyEight]

lemma sharpMenuConstant_three_thirtyEight_lt_four_thirds :
    sharpMenuConstant 3 38 < 4 / 3 :=
  sharpMenuConstant_three_thirtyEight_le_thirtyEightCap.trans_lt thirtyEightCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyEight_explicit :
    MenuMeanBound (Fin 3) 3 38 (13272690659141849138 / 10000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyEight_le_thirtyEightCap (A := Fin 3) ht hcard hq
  norm_num [thirtyEightCap, maximumUpperThirtyEight] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyEight_bracket_explicit :
    (13272690659141849080 / 10000000000000000000 : ℝ) ≤ sharpMenuConstant 3 38 ∧
      sharpMenuConstant 3 38 ≤ 13272690659141849138 / 10000000000000000000 := by
  simpa only [thirtyEightWitnessValue, thirtyEightCap, maximumLowerThirtyEight, maximumUpperThirtyEight] using
    sharpMenuConstant_three_thirtyEight_bracket_thirtyEightCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyEightTightM4

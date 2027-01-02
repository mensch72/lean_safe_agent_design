import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-seven: two-level scalar classification

The critical point is approximately `1.075445404162543468`, below the old
`1077/1000` cutoff used at exponent thirty-six.  We therefore classify on
`[43/40, ∞)`; its reciprocal `40/43` is used for the complementary
normalized-coefficient estimate.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtySevenNum (r : ℝ) : ℝ :=
  r ^ 73 + 146 * r ^ 37 - 146 * r ^ 36 - 4

noncomputable def fThirtySevenDen (r : ℝ) : ℝ := (r ^ 37 + 2) * (r ^ 36 + 2)

noncomputable def fThirtySeven (r : ℝ) : ℝ := fThirtySevenNum r / fThirtySevenDen r

noncomputable def critThirtySeven (r : ℝ) : ℝ :=
  1296 * r ^ 74 - 1369 * r ^ 73 - 292 * r ^ 37 - 5476 * r + 5184

noncomputable def critThirtySevenDeriv (r : ℝ) : ℝ :=
  95904 * r ^ 73 - 99937 * r ^ 72 - 10804 * r ^ 36 - 5476

noncomputable def capNormThirtySeven (t : ℝ) : ℝ :=
  37 / (1 + 2 * t ^ 37) - 36 / (1 + 2 * t ^ 36)

lemma menuCoeff_thirtySeven_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 37 (witnessQ r) a =
      if a = 0 then
        r ^ 36 * (r ^ 37 + 74 * r - 72) / ((r ^ 37 + 2) * (r ^ 36 + 2))
      else
        (-36 * r ^ 37 + 37 * r ^ 36 + 2) / ((r ^ 37 + 2) * (r ^ 36 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtySevenDeriv_pos_of_cutoff_le {r : ℝ} (hr : 43 / 40 ≤ r) :
    0 < critThirtySevenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h36 : (13 : ℝ) ≤ r ^ 36 :=
    (by norm_num : (13 : ℝ) ≤ (43 / 40 : ℝ) ^ 36).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 43 / 40) hr 36)
  have hlin : (15799 / 5 : ℝ) ≤ 95904 * r - 99937 := by linarith
  have h72 : (13 : ℝ) * r ^ 36 ≤ r ^ 72 := by
    calc
      (13 : ℝ) * r ^ 36 ≤ r ^ 36 * r ^ 36 :=
        mul_le_mul_of_nonneg_right h36 (pow_nonneg hr0 36)
      _ = r ^ 72 := by ring
  have hmul : (15799 / 5 : ℝ) * (13 * r ^ 36) ≤
      (95904 * r - 99937) * r ^ 72 := by
    apply mul_le_mul hlin h72
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 36)
    · linarith
  have hid : (95904 * r - 99937) * r ^ 72 =
      95904 * r ^ 73 - 99937 * r ^ 72 := by ring
  unfold critThirtySevenDeriv
  rw [← hid]
  nlinarith [h36]



lemma thirtySeven_negative_numerator_neg {r : ℝ} (hr : 43 / 40 ≤ r) :
    -36 * r ^ 37 + 37 * r ^ 36 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h36 : (13 : ℝ) ≤ r ^ 36 :=
    (by norm_num : (13 : ℝ) ≤ (43 / 40 : ℝ) ^ 36).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 43 / 40) hr 36)
  have hlin : (17 / 10 : ℝ) ≤ 36 * r - 37 := by linarith
  have hprod : (13 : ℝ) * (17 / 10) ≤ r ^ 36 * (36 * r - 37) :=
    mul_le_mul h36 hlin (by norm_num) (by positivity)
  have hfactor : -36 * r ^ 37 + 37 * r ^ 36 + 2 =
      2 - r ^ 36 * (36 * r - 37) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtySevenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtySevenDen r := by
  unfold fThirtySevenDen
  positivity

lemma fThirtySeven_inv_eq_capNormThirtySeven {t : ℝ} (ht : 0 < t) :
    fThirtySeven (1 / t) = 2 * capNormThirtySeven t - 1 := by
  unfold fThirtySeven fThirtySevenNum fThirtySevenDen capNormThirtySeven
  field_simp [ht.ne']
  ring

/-- On `r ≥ 43/40`, the exponent-thirty-seven absolute coefficient sum is `fThirtySeven`. -/
lemma sum_abs_menuCoeff_thirtySeven_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 43 / 40 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 37
      (witnessQ r) a|) = fThirtySeven r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 37 + 2) * (r ^ 36 + 2) := by positivity
  have hc0num : 0 < r ^ 36 * (r ^ 37 + 74 * r - 72) := by
    apply mul_pos (pow_pos hrpos 36)
    nlinarith [pow_pos hrpos 37]
  have hc0 : 0 < r ^ 36 * (r ^ 37 + 74 * r - 72) /
      ((r ^ 37 + 2) * (r ^ 36 + 2)) := div_pos hc0num hD
  have hcrnum : -36 * r ^ 37 + 37 * r ^ 36 + 2 < 0 :=
    thirtySeven_negative_numerator_neg hr
  have hcr : (-(36 * r ^ 37) + 37 * r ^ 36 + 2) /
      ((r ^ 37 + 2) * (r ^ 36 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtySeven_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtySeven fThirtySevenNum fThirtySevenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtySevenNum (r : ℝ) :
    HasDerivAt fThirtySevenNum (73 * r ^ 72 + 5402 * r ^ 36 - 5256 * r ^ 35) r := by
  unfold fThirtySevenNum
  convert (((hasDerivAt_pow 73 r).add ((hasDerivAt_pow 37 r).const_mul (146 : ℝ))).sub
    ((hasDerivAt_pow 36 r).const_mul (146 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtySeven {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtySeven
      (-4 * r ^ 35 * critThirtySeven r / ((r ^ 37 + 2) ^ 2 * (r ^ 36 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtySevenNum (73 * r ^ 72 + 5402 * r ^ 36 - 5256 * r ^ 35) r :=
    hasDerivAt_fThirtySevenNum r
  have hD : HasDerivAt fThirtySevenDen
      ((37 * r ^ 36) * (r ^ 36 + 2) + (r ^ 37 + 2) * (36 * r ^ 35)) r := by
    unfold fThirtySevenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 37 + 2) (37 * r ^ 36) r := by
      simpa using (hasDerivAt_pow 37 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 36 + 2) (36 * r ^ 35) r := by
      simpa using (hasDerivAt_pow 36 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtySevenDen r ≠ 0 := (fThirtySevenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtySeven
  refine h.congr_deriv ?_
  unfold critThirtySeven fThirtySevenNum fThirtySevenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtySeven (r : ℝ) :
    HasDerivAt critThirtySeven (critThirtySevenDeriv r) r := by
  unfold critThirtySeven critThirtySevenDeriv
  convert (((((hasDerivAt_pow 74 r).const_mul (1296 : ℝ)).sub
    ((hasDerivAt_pow 73 r).const_mul (1369 : ℝ))).sub
    ((hasDerivAt_pow 37 r).const_mul (292 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (5476 : ℝ))) |>.add_const 5184 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtySeven : StrictMonoOn critThirtySeven (Set.Ici (43 / 40 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (43 / 40 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtySeven r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtySeven r).hasDerivWithinAt
  · intro r hr
    have hr' : 43 / 40 ≤ r := interior_subset hr
    exact critThirtySevenDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerThirtySeven : ℝ := 1075445404162543467 / 1000000000000000000
noncomputable def maximizerUpperThirtySeven : ℝ := 1075445404162543468 / 1000000000000000000

lemma maximizerThirtySeven_interval_width :
    maximizerUpperThirtySeven - maximizerLowerThirtySeven = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtySeven, maximizerLowerThirtySeven]

lemma critThirtySeven_lower_neg : critThirtySeven maximizerLowerThirtySeven < 0 := by
  norm_num [critThirtySeven, maximizerLowerThirtySeven]

lemma critThirtySeven_upper_pos : 0 < critThirtySeven maximizerUpperThirtySeven := by
  norm_num [critThirtySeven, maximizerUpperThirtySeven]

lemma exists_critThirtySeven_root :
    ∃ r ∈ Ioo maximizerLowerThirtySeven maximizerUpperThirtySeven, critThirtySeven r = 0 := by
  have hcont : ContinuousOn critThirtySeven
      (Icc maximizerLowerThirtySeven maximizerUpperThirtySeven) := by
    unfold critThirtySeven
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtySeven maximizerLowerThirtySeven)
      (critThirtySeven maximizerUpperThirtySeven) := by
    constructor
    · exact critThirtySeven_lower_neg.le
    · exact critThirtySeven_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtySeven, maximizerUpperThirtySeven] :
      maximizerLowerThirtySeven ≤ maximizerUpperThirtySeven) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtySeven := by
    intro h
    subst r
    exact (ne_of_lt critThirtySeven_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtySeven := by
    intro h
    subst r
    exact (ne_of_gt critThirtySeven_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtySeven_neg_of_lt_root {r r₀ : ℝ} (hr : 43 / 40 ≤ r) (hr₀ : 43 / 40 ≤ r₀)
    (h : r < r₀) (hroot : critThirtySeven r₀ = 0) : critThirtySeven r < 0 := by
  have hlt := strictMonoOn_critThirtySeven hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtySeven_pos_of_root_lt {r r₀ : ℝ} (hr : 43 / 40 ≤ r) (hr₀ : 43 / 40 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtySeven r₀ = 0) : 0 < critThirtySeven r := by
  have hlt := strictMonoOn_critThirtySeven hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtySeven_Ici : ContinuousOn fThirtySeven (Set.Ici (43 / 40 : ℝ)) := by
  intro r hr
  change 43 / 40 ≤ r at hr
  exact (hasDerivAt_fThirtySeven (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtySeven_pos_of_lt_root {r r₀ : ℝ} (hr : 43 / 40 ≤ r) (hr₀ : 43 / 40 ≤ r₀)
    (h : r < r₀) (hroot : critThirtySeven r₀ = 0) : 0 < deriv fThirtySeven r := by
  rw [(hasDerivAt_fThirtySeven (by linarith : 0 < r)).deriv]
  have hcrit := critThirtySeven_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 35 * critThirtySeven r := by
    have hpos : 0 < (4 * r ^ 35) * (-critThirtySeven r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtySeven_neg_of_root_lt {r r₀ : ℝ} (hr : 43 / 40 ≤ r) (hr₀ : 43 / 40 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtySeven r₀ = 0) : deriv fThirtySeven r < 0 := by
  rw [(hasDerivAt_fThirtySeven (by linarith : 0 < r)).deriv]
  have hcrit := critThirtySeven_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 35 * critThirtySeven r < 0 := by
    have hpos : 0 < (4 * r ^ 35) * critThirtySeven r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtySeven_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtySeven maximizerUpperThirtySeven,
      critThirtySeven r₀ = 0 ∧
      IsMaxOn fThirtySeven (Set.Ici (43 / 40 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (43 / 40 : ℝ), r ≠ r₀ → fThirtySeven r < fThirtySeven r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtySeven_root
  have hr₀2 : 43 / 40 ≤ r₀ := by
    have hlow : 43 / 40 ≤ maximizerLowerThirtySeven := by
      norm_num [maximizerLowerThirtySeven]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtySeven (Icc (43 / 40 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (43 / 40 : ℝ) r₀)
    · exact continuousOn_fThirtySeven_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtySeven_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtySeven (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtySeven_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 43 / 40 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtySeven_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (43 / 40 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtySevenNum (r : ℝ) : ℝ :=
  73 * r ^ 37 + 5402 * r - 5256

noncomputable def criticalValueThirtySevenDen (r : ℝ) : ℝ :=
  73 * r ^ 37 + 74 * r + 72

noncomputable def criticalValueThirtySeven (r : ℝ) : ℝ :=
  criticalValueThirtySevenNum r / criticalValueThirtySevenDen r

lemma criticalValueThirtySevenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtySevenDen r := by
  unfold criticalValueThirtySevenDen
  positivity

lemma fThirtySeven_eq_criticalValueThirtySeven_of_critThirtySeven_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtySeven r = 0) : fThirtySeven r = criticalValueThirtySeven r := by
  have hD : 0 < fThirtySevenDen r := fThirtySevenDen_pos hr
  have hB : 0 < criticalValueThirtySevenDen r := criticalValueThirtySevenDen_pos hr.le
  change fThirtySevenNum r / fThirtySevenDen r = criticalValueThirtySevenNum r / criticalValueThirtySevenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtySevenNum r * criticalValueThirtySevenDen r -
      criticalValueThirtySevenNum r * fThirtySevenDen r = 4 * critThirtySeven r := by
    unfold fThirtySevenNum fThirtySevenDen criticalValueThirtySevenNum criticalValueThirtySevenDen critThirtySeven
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtySevenNum (r : ℝ) :
    HasDerivAt criticalValueThirtySevenNum (2701 * r ^ 36 + 5402) r := by
  unfold criticalValueThirtySevenNum
  convert (((hasDerivAt_pow 37 r).const_mul (73 : ℝ)).add
    ((hasDerivAt_id r).const_mul (5402 : ℝ))) |>.sub_const 5256 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtySevenDen (r : ℝ) :
    HasDerivAt criticalValueThirtySevenDen (2701 * r ^ 36 + 74) r := by
  unfold criticalValueThirtySevenDen
  convert (((hasDerivAt_pow 37 r).const_mul (73 : ℝ)).add
    ((hasDerivAt_id r).const_mul (74 : ℝ))) |>.add_const 72 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtySeven {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtySeven
      (388944 * (-36 * r ^ 37 + 37 * r ^ 36 + 2) / (criticalValueThirtySevenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtySevenNum (2701 * r ^ 36 + 5402) r :=
    hasDerivAt_criticalValueThirtySevenNum r
  have hD : HasDerivAt criticalValueThirtySevenDen (2701 * r ^ 36 + 74) r :=
    hasDerivAt_criticalValueThirtySevenDen r
  have hne : criticalValueThirtySevenDen r ≠ 0 := (criticalValueThirtySevenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtySeven
  refine h.congr_deriv ?_
  have hB : 0 < 73 * r ^ 37 + 74 * r + 72 := by positivity
  unfold criticalValueThirtySevenNum criticalValueThirtySevenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtySeven :
    StrictAntiOn criticalValueThirtySeven (Set.Ici (43 / 40 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (43 / 40 : ℝ))
  · intro r hr
    change 43 / 40 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtySeven (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 43 / 40 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtySeven hr0).deriv]
    have hnum : 388944 * (-36 * r ^ 37 + 37 * r ^ 36 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtySeven_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtySevenDen_pos hr0))


noncomputable def maximumLowerThirtySeven : ℝ := 13272657376561228577 / 10000000000000000000
noncomputable def maximumUpperThirtySeven : ℝ := 13272657376561228634 / 10000000000000000000
noncomputable def thirtySevenWitnessValue : ℝ := maximumLowerThirtySeven
noncomputable def thirtySevenCap : ℝ := maximumUpperThirtySeven
noncomputable def thirtySevenPos : ℝ := (thirtySevenCap + 1) / 2

lemma maximumLowerThirtySeven_le_criticalValueThirtySeven_upper :
    maximumLowerThirtySeven ≤ criticalValueThirtySeven maximizerUpperThirtySeven := by
  norm_num [maximumLowerThirtySeven, criticalValueThirtySeven, criticalValueThirtySevenNum,
    criticalValueThirtySevenDen, maximizerUpperThirtySeven]

lemma criticalValueThirtySeven_lower_le_maximumUpperThirtySeven :
    criticalValueThirtySeven maximizerLowerThirtySeven ≤ maximumUpperThirtySeven := by
  norm_num [maximumUpperThirtySeven, criticalValueThirtySeven, criticalValueThirtySevenNum,
    criticalValueThirtySevenDen, maximizerLowerThirtySeven]

lemma fThirtySeven_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtySeven maximizerUpperThirtySeven)
    (hroot : critThirtySeven r₀ = 0) :
    maximumLowerThirtySeven ≤ fThirtySeven r₀ ∧ fThirtySeven r₀ ≤ maximumUpperThirtySeven := by
  have hLdom : 43 / 40 ≤ maximizerLowerThirtySeven := by
    norm_num [maximizerLowerThirtySeven]
  have hUdom : 43 / 40 ≤ maximizerUpperThirtySeven := by
    norm_num [maximizerUpperThirtySeven]
  have hrdom : 43 / 40 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtySeven_eq_criticalValueThirtySeven_of_critThirtySeven_eq_zero hrpos hroot
  have hlower : criticalValueThirtySeven maximizerUpperThirtySeven ≤ fThirtySeven r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtySeven hrdom hUdom hr₀.2).le
  have hupper : fThirtySeven r₀ ≤ criticalValueThirtySeven maximizerLowerThirtySeven := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtySeven hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtySeven_le_criticalValueThirtySeven_upper.trans hlower,
    hupper.trans criticalValueThirtySeven_lower_le_maximumUpperThirtySeven⟩

theorem exists_twoLevelThirtySeven_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtySeven maximizerUpperThirtySeven,
      critThirtySeven r₀ = 0 ∧
      IsMaxOn fThirtySeven (Set.Ici (43 / 40 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (43 / 40 : ℝ), r ≠ r₀ → fThirtySeven r < fThirtySeven r₀) ∧
      maximumLowerThirtySeven ≤ fThirtySeven r₀ ∧ fThirtySeven r₀ ≤ maximumUpperThirtySeven := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtySeven_unique_maximizer
  have hbounds := fThirtySeven_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtySeven_value_width :
    maximumUpperThirtySeven - maximumLowerThirtySeven = 57 / 10000000000000000000 := by
  norm_num [maximumUpperThirtySeven, maximumLowerThirtySeven]

lemma fThirtySeven_le_sharpMenuConstant {r : ℝ} (hr : 43 / 40 ≤ r) :
    fThirtySeven r ≤ sharpMenuConstant 3 37 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 37) (c := fThirtySeven r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtySeven_twoLevel_of_cutoff_le hr)

lemma maximumLowerThirtySeven_le_sharpMenuConstant :
    maximumLowerThirtySeven ≤ sharpMenuConstant 3 37 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtySeven_root
  have hLdom : 43 / 40 ≤ maximizerLowerThirtySeven := by
    norm_num [maximizerLowerThirtySeven]
  have hrdom : 43 / 40 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtySeven_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtySeven_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`116362/100000`. On `[40/43, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtySevenSign (t : ℝ) : ℝ :=
  5184 * t ^ 74 - 5476 * t ^ 73 - 292 * t ^ 37 - 1369 * t + 1296

lemma hasDerivAt_capNormThirtySevenSign (t : ℝ) :
    HasDerivAt capNormThirtySevenSign
      (383616 * t ^ 73 - 399748 * t ^ 72 - 10804 * t ^ 36 - 1369) t := by
  unfold capNormThirtySevenSign
  convert (((((hasDerivAt_pow 74 t).const_mul (5184 : ℝ)).sub
    ((hasDerivAt_pow 73 t).const_mul (5476 : ℝ))).sub
    ((hasDerivAt_pow 37 t).const_mul (292 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1369 : ℝ))) |>.add_const 1296 using 1 <;>
    norm_num <;> ring

lemma capNormThirtySevenSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    383616 * t ^ 73 - 399748 * t ^ 72 - 10804 * t ^ 36 - 1369 < 0 := by
  have hpow : t ^ 73 ≤ t ^ 72 := by
    rw [show 73 = 72 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 72]
  have h36 := pow_nonneg ht0 36
  have h72 := pow_nonneg ht0 72
  nlinarith

lemma strictAntiOn_capNormThirtySevenSign :
    StrictAntiOn capNormThirtySevenSign (Icc (40 / 43 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (40 / 43 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtySevenSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtySevenSign t).deriv]
    exact capNormThirtySevenSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtySevenSign_endpoint_neg :
    capNormThirtySevenSign (40 / 43 : ℝ) < 0 := by
  norm_num [capNormThirtySevenSign]

lemma hasDerivAt_capNormThirtySeven {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtySeven
      (2 * t ^ 35 * capNormThirtySevenSign t /
        ((1 + 2 * t ^ 37) ^ 2 * (1 + 2 * t ^ 36) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 37) (74 * t ^ 36) t := by
    convert ((hasDerivAt_pow 37 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 36) (72 * t ^ 35) t := by
    convert ((hasDerivAt_pow 36 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 37 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 36 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (37 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (36 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtySeven
  refine h.congr_deriv ?_
  unfold capNormThirtySevenSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtySeven_Icc :
    StrictAntiOn capNormThirtySeven (Icc (40 / 43 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (40 / 43 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtySeven (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtySeven ht0).deriv]
    have hmem : t ∈ Icc (40 / 43 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (40 / 43 : ℝ) ∈ Icc (40 / 43 : ℝ) 1 := by norm_num
    have hsign : capNormThirtySevenSign t < 0 :=
      (strictAntiOn_capNormThirtySevenSign hleft hmem ht.1).trans
        capNormThirtySevenSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 37 := by positivity
    have hB : 0 < 1 + 2 * t ^ 36 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 35) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtySeven_endpoint_le_complementCap :
    capNormThirtySeven (40 / 43 : ℝ) ≤ 116362 / 100000 := by
  norm_num [capNormThirtySeven]

lemma capNormThirtySeven_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtySeven t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 37 := by positivity
  have hB : 0 < 1 + 2 * t ^ 36 := by positivity
  have hg : capNormThirtySeven t =
      (1 + 74 * t ^ 36 - 72 * t ^ 37) /
        ((1 + 2 * t ^ 37) * (1 + 2 * t ^ 36)) := by
    unfold capNormThirtySeven
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 37 * t - 36 + 2 * t ^ 37 := by
    nlinarith [pow_nonneg ht0 37]
  have hfactor : (1 + 2 * t ^ 37) * (1 + 2 * t ^ 36) -
      (1 + 74 * t ^ 36 - 72 * t ^ 37) =
      2 * t ^ 36 * (37 * t - 36 + 2 * t ^ 37) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 37) * (1 + 2 * t ^ 36) -
      (1 + 74 * t ^ 36 - 72 * t ^ 37) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtySeven_le_complementCap {t : ℝ} (ht : 40 / 43 ≤ t) :
    capNormThirtySeven t ≤ 116362 / 100000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (40 / 43 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (40 / 43 : ℝ) ∈ Icc (40 / 43 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtySeven_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtySeven_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtySeven_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 116362 / 100000)


lemma one_le_thirtySevenPos : 1 ≤ thirtySevenPos := by
  norm_num [thirtySevenPos, thirtySevenCap, maximumUpperThirtySeven]

lemma complementCap_le_thirtySevenPos : 116362 / 100000 ≤ thirtySevenPos := by
  norm_num [thirtySevenPos, thirtySevenCap, maximumUpperThirtySeven]

lemma one_add_negThirtySeven_le_thirtySevenPos : 1 + 18 / 125 ≤ thirtySevenPos := by
  norm_num [thirtySevenPos, thirtySevenCap, maximumUpperThirtySeven]

lemma capNormThirtySeven_le_thirtySevenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtySeven t ≤ thirtySevenPos := by
  by_cases hsmall : t ≤ 40 / 43
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtySeven 0 = 1 := by norm_num [capNormThirtySeven]
      rw [h0]
      exact one_le_thirtySevenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtySeven_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (43 / 40 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtySeven (1 / t) ≤ fThirtySeven r₀ := hmax hmem
      rw [fThirtySeven_inv_eq_capNormThirtySeven htpos] at hle
      have hup' : fThirtySeven r₀ ≤ thirtySevenCap := by simpa [thirtySevenCap] using hup
      dsimp [thirtySevenPos]
      linarith
  · have hlarge : 40 / 43 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtySeven_le_complementCap hlarge).trans complementCap_le_thirtySevenPos


lemma power_mean_thirtySeven_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 36 + v ^ 36) ^ 37 ≤ 2 * (u ^ 37 + v ^ 37) ^ 36 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 36, v ^ 36]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (37 : ℝ) / 36) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 36) ^ ((37 : ℝ) / 36) = u ^ 37 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 36) ^ ((37 : ℝ) / 36) = v ^ 37 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 36 + 1 / 2 * v ^ 36
  let B : ℝ := 1 / 2 * u ^ 37 + 1 / 2 * v ^ 37
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((37 : ℝ) / 36) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 36
  have hleft : (A ^ ((37 : ℝ) / 36)) ^ (36 : ℕ) = A ^ (37 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 36 + 1 / 2 * v ^ 36 = (u ^ 36 + v ^ 36) / 2 by ring,
    show 1 / 2 * u ^ 37 + 1 / 2 * v ^ 37 = (u ^ 37 + v ^ 37) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtySeven_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 37 q a =
      37 / (∑ b ∈ t, (q a / q b) ^ 37) -
        36 / (∑ b ∈ t, (q a / q b) ^ 36) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-36 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-37 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 36 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 37 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-36 : ℝ) = ((q b) ^ 36)⁻¹ := by
    rw [show (-36 : ℝ) = -((36 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-37 : ℝ) = ((q b) ^ 37)⁻¹ := by
    rw [show (-37 : ℝ) = -((37 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 36) =
      q a ^ 36 * ∑ b ∈ t, q b ^ (-36 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 36) = ∑ b ∈ t, q a ^ 36 * ((q b) ^ 36)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 36 * ∑ b ∈ t, ((q b) ^ 36)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 36 * ∑ b ∈ t, q b ^ (-36 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 37) =
      q a ^ 37 * ∑ b ∈ t, q b ^ (-37 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 37) = ∑ b ∈ t, q a ^ 37 * ((q b) ^ 37)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 37 * ∑ b ∈ t, ((q b) ^ 37)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 37 * ∑ b ∈ t, q b ^ (-37 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-seven coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtySeven_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 37 q a =
      37 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37) -
        36 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 36) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 36) =
          (q a / q a) ^ 36 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 36) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 36 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 37) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 37) =
          (q a / q a) ^ 37 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 37) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 37 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtySeven_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-seven coefficient on at most three actions is at most
`thirtySevenPos`. -/
lemma menuCoeff_thirtySeven_le_thirtySevenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 37 q a ≤ thirtySevenPos := by
  classical
  rw [menuCoeff_thirtySeven_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtySeven] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 36) (c := thirtySevenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtySeven_two hu hv)
      (fun u hu => by simpa [capNormThirtySeven] using capNormThirtySeven_le_thirtySevenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

namespace SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-36 : ℝ)) / (∑ a ∈ t, q a ^ (-37 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-37 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-37 : ℝ) ≤ q a ^ (-36 : ℝ) := by
    intro a ha
    rw [show (-36 : ℝ) = 1 + (-37) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtySeven_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 37 q a =
      (q a ^ (-37 : ℝ) / (∑ b ∈ t, q b ^ (-37 : ℝ))) *
        (37 - 36 * q a / ((∑ b ∈ t, q b ^ (-36 : ℝ)) /
          (∑ b ∈ t, q b ^ (-37 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-36 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-37 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-36 : ℝ) = q a * q a ^ (-37 : ℝ) := by
    rw [show (-36 : ℝ) = 1 + (-37) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (37/36)^2`. -/
lemma bernoulliThirtySeven_left_identity (x : ℝ) :
    (36 / 37 : ℝ) ^ 73 * ((37 / 36 : ℝ) ^ 2) ^ 37 *
      (1 + 37 * (x / ((37 / 36 : ℝ) ^ 2) - 1)) = 36 * x - 37 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtySeven_right_identity (x : ℝ) :
    (36 / 37 : ℝ) ^ 73 * ((37 / 36 : ℝ) ^ 2) ^ 37 *
      (x / ((37 / 36 : ℝ) ^ 2)) ^ 37 =
    (36 / 37 : ℝ) ^ 73 * x ^ 37 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtySeven_mul_le {x : ℝ} (hx : 37 / 36 ≤ x) :
    x ^ (-37 : ℝ) * (36 * x - 37) ≤ (36 / 37 : ℝ) ^ 73 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-37 : ℝ) = (x ^ (37 : ℕ))⁻¹ := by
    rw [show (-37 : ℝ) = -((37 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (37 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((37 / 36 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((37 / 36 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 37
  have hM : 0 ≤ (36 / 37 : ℝ) ^ 73 * ((37 / 36 : ℝ) ^ 2) ^ 37 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtySeven_left_identity, bernoulliThirtySeven_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtySeven_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 37 q a ≤ (36 / 37) ^ 73 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-36 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-37 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-37 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 37 q a =
      (q a ^ (-37 : ℝ) / Z₁₁) * (37 - 36 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtySeven_eq_ratio ht hq ha
  have hM : 0 ≤ (36 / 37 : ℝ) ^ 73 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 37 q a
  · linarith
  have hcneg : menuCoeff t 37 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-37 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 37 - 36 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-37 : ℝ) / Z₁₁) * (37 - 36 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (37 : ℝ) / 36 < q a / μ := by
    have h1 : 37 < (36 * q a) / μ := by linarith [hbracket]
    have h2 : 37 * μ < 36 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 37 / 36 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-37 : ℝ) = q a₀ ^ (-37 : ℝ) * x ^ (-37 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-37 : ℝ) / Z₁₁ ≤ x ^ (-37 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-37 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 36 * q a / q a₀ - 37 = 36 * x - 37 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-37 : ℝ) / Z₁₁) * (37 - 36 * q a / μ)) =
        (q a ^ (-37 : ℝ) / Z₁₁) * (36 * q a / μ - 37) := by ring
    _ ≤ (q a ^ (-37 : ℝ) / Z₁₁) * (36 * q a / q a₀ - 37) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 36 * q a / μ = 36 * (q a / μ) := by ring
      have h2q0 : 36 * q a / q a₀ = 36 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-37 : ℝ) / Z₁₁) * (36 * x - 37) := by rw [hfactor]
    _ ≤ x ^ (-37 : ℝ) * (36 * x - 37) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (36 / 37) ^ 73 := rpow_neg_thirtySeven_mul_le hx

lemma neg_thirtySeven_constant_le_18_125 : (36 / 37 : ℝ) ^ 73 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtySeven_le_thirtySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 37 q a|) ≤ thirtySevenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtySevenPos - 1 = thirtySevenCap := by
    dsimp [thirtySevenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 37 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtySevenPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtySeven_le_thirtySevenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtySeven_le ht hq ha₀ hmin ha).trans
      neg_thirtySeven_constant_le_18_125)
    one_le_thirtySevenPos one_add_negThirtySeven_le_thirtySevenPos

lemma menuMeanBound_fin_three_thirtySeven_thirtySevenCap :
    MenuMeanBound (Fin 3) 3 37 thirtySevenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtySeven_le_thirtySevenCap ht hcard hq

lemma universalMenuBound_three_thirtySeven_thirtySevenCap :
    UniversalMenuBound 3 37 thirtySevenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtySeven_le_thirtySevenCap ht hcard hq

lemma sharpMenuConstant_three_thirtySeven_le_thirtySevenCap :
    sharpMenuConstant 3 37 ≤ thirtySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtySeven_thirtySevenCap

noncomputable def thirtySevenRationalWitnessValue : ℝ := fThirtySeven maximizerUpperThirtySeven

lemma sum_abs_menuCoeff_thirtySeven_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 37
      (witnessQ maximizerUpperThirtySeven) a|) = thirtySevenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtySeven_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperThirtySeven] : 43 / 40 ≤ maximizerUpperThirtySeven)]
  rfl

lemma thirtySevenRationalWitnessValue_le_sharpMenuConstant :
    thirtySevenRationalWitnessValue ≤ sharpMenuConstant 3 37 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 37) (c := thirtySevenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtySeven)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtySeven]) i)
    sum_abs_menuCoeff_thirtySeven_twoLevel_maximizerUpper

lemma thirtySevenWitnessValue_le_thirtySevenRationalWitnessValue :
    thirtySevenWitnessValue ≤ thirtySevenRationalWitnessValue := by
  norm_num [thirtySevenWitnessValue, maximumLowerThirtySeven, thirtySevenRationalWitnessValue,
    fThirtySeven, fThirtySevenNum, fThirtySevenDen, maximizerUpperThirtySeven]

lemma thirtySevenWitnessValue_le_sharpMenuConstant :
    thirtySevenWitnessValue ≤ sharpMenuConstant 3 37 :=
  thirtySevenWitnessValue_le_thirtySevenRationalWitnessValue.trans
    thirtySevenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtySeven_bracket_thirtySevenCap :
    thirtySevenWitnessValue ≤ sharpMenuConstant 3 37 ∧
      sharpMenuConstant 3 37 ≤ thirtySevenCap :=
  ⟨thirtySevenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtySeven_le_thirtySevenCap⟩

lemma thirtySevenCap_bracket_width :
    thirtySevenCap - thirtySevenWitnessValue = 57 / 10000000000000000000 := by
  norm_num [thirtySevenCap, thirtySevenWitnessValue, maximumUpperThirtySeven, maximumLowerThirtySeven]

lemma thirtySevenCap_eq_explicit : thirtySevenCap = 13272657376561228634 / 10000000000000000000 := by
  rfl

lemma thirtySevenPos_eq_explicit : thirtySevenPos = 23272657376561228634 / 20000000000000000000 := by
  norm_num [thirtySevenPos, thirtySevenCap, maximumUpperThirtySeven]

lemma thirtySevenCap_lt_four_thirds : thirtySevenCap < 4 / 3 := by
  norm_num [thirtySevenCap, maximumUpperThirtySeven]

lemma sharpMenuConstant_three_thirtySeven_lt_four_thirds :
    sharpMenuConstant 3 37 < 4 / 3 :=
  sharpMenuConstant_three_thirtySeven_le_thirtySevenCap.trans_lt thirtySevenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtySeven_explicit :
    MenuMeanBound (Fin 3) 3 37 (13272657376561228634 / 10000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtySeven_le_thirtySevenCap (A := Fin 3) ht hcard hq
  norm_num [thirtySevenCap, maximumUpperThirtySeven] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtySeven_bracket_explicit :
    (13272657376561228577 / 10000000000000000000 : ℝ) ≤ sharpMenuConstant 3 37 ∧
      sharpMenuConstant 3 37 ≤ 13272657376561228634 / 10000000000000000000 := by
  simpa only [thirtySevenWitnessValue, thirtySevenCap, maximumLowerThirtySeven, maximumUpperThirtySeven] using
    sharpMenuConstant_three_thirtySeven_bracket_thirtySevenCap

end SafeAgents.Rough.Cap4.ThreeActionThirtySevenTightM2

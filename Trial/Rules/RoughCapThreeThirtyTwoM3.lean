import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-two: two-level scalar classification

The exponent-thirty-two maximizer lies in `[13/12, 3/2)`, so the classified domain is
`[13/12, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyTwoNum (r : ℝ) : ℝ :=
  r ^ 63 + 126 * r ^ 32 - 126 * r ^ 31 - 4

noncomputable def fThirtyTwoDen (r : ℝ) : ℝ := (r ^ 32 + 2) * (r ^ 31 + 2)

noncomputable def fThirtyTwo (r : ℝ) : ℝ := fThirtyTwoNum r / fThirtyTwoDen r

noncomputable def critThirtyTwo (r : ℝ) : ℝ :=
  961 * r ^ 64 - 1024 * r ^ 63 - 252 * r ^ 32 - 4096 * r + 3844

noncomputable def critThirtyTwoDeriv (r : ℝ) : ℝ :=
  61504 * r ^ 63 - 64512 * r ^ 62 - 8064 * r ^ 31 - 4096

noncomputable def capNormThirtyTwo (t : ℝ) : ℝ :=
  32 / (1 + 2 * t ^ 32) - 31 / (1 + 2 * t ^ 31)

lemma menuCoeff_thirtyTwo_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 32 (witnessQ r) a =
      if a = 0 then
        r ^ 31 * (r ^ 32 + 64 * r - 62) / ((r ^ 32 + 2) * (r ^ 31 + 2))
      else
        (-31 * r ^ 32 + 32 * r ^ 31 + 2) / ((r ^ 32 + 2) * (r ^ 31 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyTwoDeriv_pos_of_thirteen_twelfths_le {r : ℝ} (hr : 13 / 12 ≤ r) :
    0 < critThirtyTwoDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 31 :=
    (by norm_num : (8 : ℝ) ≤ (13 / 12 : ℝ) ^ 31).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 12) hr 31)
  have hlin : (6352 / 3 : ℝ) ≤ 61504 * r - 64512 := by linarith
  have h38 : (8 : ℝ) * r ^ 31 ≤ r ^ 62 := by
    calc
      (8 : ℝ) * r ^ 31 ≤ r ^ 31 * r ^ 31 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 31)
      _ = r ^ 62 := by ring
  have hmul : (6352 / 3 : ℝ) * (8 * r ^ 31) ≤
      (61504 * r - 64512) * r ^ 62 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 31)
    · linarith
  have hid : (61504 * r - 64512) * r ^ 62 =
      61504 * r ^ 63 - 64512 * r ^ 62 := by ring
  unfold critThirtyTwoDeriv
  rw [← hid]
  linarith



lemma thirtyTwo_negative_numerator_neg {r : ℝ} (hr : 13 / 12 ≤ r) :
    -31 * r ^ 32 + 32 * r ^ 31 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 31 :=
    (by norm_num : (8 : ℝ) ≤ (13 / 12 : ℝ) ^ 31).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 12) hr 31)
  have hlin : (19 / 12 : ℝ) ≤ 31 * r - 32 := by linarith
  have hprod : (8 : ℝ) * (19 / 12) ≤ r ^ 31 * (31 * r - 32) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -31 * r ^ 32 + 32 * r ^ 31 + 2 =
      2 - r ^ 31 * (31 * r - 32) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyTwoDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyTwoDen r := by
  unfold fThirtyTwoDen
  positivity

lemma fThirtyTwo_inv_eq_capNormThirtyTwo {t : ℝ} (ht : 0 < t) :
    fThirtyTwo (1 / t) = 2 * capNormThirtyTwo t - 1 := by
  unfold fThirtyTwo fThirtyTwoNum fThirtyTwoDen capNormThirtyTwo
  field_simp [ht.ne']
  ring

/-- On `r ≥ 13/12`, the exponent-thirty-two absolute coefficient sum is `fThirtyTwo`. -/
lemma sum_abs_menuCoeff_thirtyTwo_twoLevel_of_thirteen_twelfths_le {r : ℝ}
    (hr : 13 / 12 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 32
      (witnessQ r) a|) = fThirtyTwo r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 32 + 2) * (r ^ 31 + 2) := by positivity
  have hc0num : 0 < r ^ 31 * (r ^ 32 + 64 * r - 62) := by
    apply mul_pos (pow_pos hrpos 31)
    nlinarith [pow_pos hrpos 32]
  have hc0 : 0 < r ^ 31 * (r ^ 32 + 64 * r - 62) /
      ((r ^ 32 + 2) * (r ^ 31 + 2)) := div_pos hc0num hD
  have hcrnum : -31 * r ^ 32 + 32 * r ^ 31 + 2 < 0 :=
    thirtyTwo_negative_numerator_neg hr
  have hcr : (-(31 * r ^ 32) + 32 * r ^ 31 + 2) /
      ((r ^ 32 + 2) * (r ^ 31 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyTwo_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyTwo fThirtyTwoNum fThirtyTwoDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyTwoNum (r : ℝ) :
    HasDerivAt fThirtyTwoNum (63 * r ^ 62 + 4032 * r ^ 31 - 3906 * r ^ 30) r := by
  unfold fThirtyTwoNum
  convert (((hasDerivAt_pow 63 r).add ((hasDerivAt_pow 32 r).const_mul (126 : ℝ))).sub
    ((hasDerivAt_pow 31 r).const_mul (126 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyTwo
      (-4 * r ^ 30 * critThirtyTwo r / ((r ^ 32 + 2) ^ 2 * (r ^ 31 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyTwoNum (63 * r ^ 62 + 4032 * r ^ 31 - 3906 * r ^ 30) r :=
    hasDerivAt_fThirtyTwoNum r
  have hD : HasDerivAt fThirtyTwoDen
      ((32 * r ^ 31) * (r ^ 31 + 2) + (r ^ 32 + 2) * (31 * r ^ 30)) r := by
    unfold fThirtyTwoDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 32 + 2) (32 * r ^ 31) r := by
      simpa using (hasDerivAt_pow 32 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 31 + 2) (31 * r ^ 30) r := by
      simpa using (hasDerivAt_pow 31 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyTwoDen r ≠ 0 := (fThirtyTwoDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyTwo
  refine h.congr_deriv ?_
  unfold critThirtyTwo fThirtyTwoNum fThirtyTwoDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyTwo (r : ℝ) :
    HasDerivAt critThirtyTwo (critThirtyTwoDeriv r) r := by
  unfold critThirtyTwo critThirtyTwoDeriv
  convert (((((hasDerivAt_pow 64 r).const_mul (961 : ℝ)).sub
    ((hasDerivAt_pow 63 r).const_mul (1024 : ℝ))).sub
    ((hasDerivAt_pow 32 r).const_mul (252 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (4096 : ℝ))) |>.add_const 3844 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyTwo : StrictMonoOn critThirtyTwo (Set.Ici (13 / 12 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (13 / 12 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyTwo r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyTwo r).hasDerivWithinAt
  · intro r hr
    have hr' : 13 / 12 ≤ r := interior_subset hr
    exact critThirtyTwoDeriv_pos_of_thirteen_twelfths_le hr'


noncomputable def maximizerLowerThirtyTwo : ℝ := 1087935577697433289 / 1000000000000000000
noncomputable def maximizerUpperThirtyTwo : ℝ := 1087935577697433290 / 1000000000000000000

lemma maximizerThirtyTwo_interval_width :
    maximizerUpperThirtyTwo - maximizerLowerThirtyTwo = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyTwo, maximizerLowerThirtyTwo]

lemma critThirtyTwo_lower_neg : critThirtyTwo maximizerLowerThirtyTwo < 0 := by
  norm_num [critThirtyTwo, maximizerLowerThirtyTwo]

lemma critThirtyTwo_upper_pos : 0 < critThirtyTwo maximizerUpperThirtyTwo := by
  norm_num [critThirtyTwo, maximizerUpperThirtyTwo]

lemma exists_critThirtyTwo_root :
    ∃ r ∈ Ioo maximizerLowerThirtyTwo maximizerUpperThirtyTwo, critThirtyTwo r = 0 := by
  have hcont : ContinuousOn critThirtyTwo
      (Icc maximizerLowerThirtyTwo maximizerUpperThirtyTwo) := by
    unfold critThirtyTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyTwo maximizerLowerThirtyTwo)
      (critThirtyTwo maximizerUpperThirtyTwo) := by
    constructor
    · exact critThirtyTwo_lower_neg.le
    · exact critThirtyTwo_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyTwo, maximizerUpperThirtyTwo] :
      maximizerLowerThirtyTwo ≤ maximizerUpperThirtyTwo) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyTwo := by
    intro h
    subst r
    exact (ne_of_lt critThirtyTwo_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyTwo := by
    intro h
    subst r
    exact (ne_of_gt critThirtyTwo_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyTwo r₀ = 0) : critThirtyTwo r < 0 := by
  have hlt := strictMonoOn_critThirtyTwo hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyTwo_pos_of_root_lt {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyTwo r₀ = 0) : 0 < critThirtyTwo r := by
  have hlt := strictMonoOn_critThirtyTwo hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyTwo_Ici : ContinuousOn fThirtyTwo (Set.Ici (13 / 12 : ℝ)) := by
  intro r hr
  change 13 / 12 ≤ r at hr
  exact (hasDerivAt_fThirtyTwo (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyTwo r₀ = 0) : 0 < deriv fThirtyTwo r := by
  rw [(hasDerivAt_fThirtyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 30 * critThirtyTwo r := by
    have hpos : 0 < (4 * r ^ 30) * (-critThirtyTwo r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 13 / 12 ≤ r) (hr₀ : 13 / 12 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyTwo r₀ = 0) : deriv fThirtyTwo r < 0 := by
  rw [(hasDerivAt_fThirtyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 30 * critThirtyTwo r < 0 := by
    have hpos : 0 < (4 * r ^ 30) * critThirtyTwo r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyTwo maximizerUpperThirtyTwo,
      critThirtyTwo r₀ = 0 ∧
      IsMaxOn fThirtyTwo (Set.Ici (13 / 12 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (13 / 12 : ℝ), r ≠ r₀ → fThirtyTwo r < fThirtyTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyTwo_root
  have hr₀2 : 13 / 12 ≤ r₀ := by
    have hlow : 13 / 12 ≤ maximizerLowerThirtyTwo := by
      norm_num [maximizerLowerThirtyTwo]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyTwo (Icc (13 / 12 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (13 / 12 : ℝ) r₀)
    · exact continuousOn_fThirtyTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyTwo_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 13 / 12 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyTwo_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (13 / 12 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyTwoNum (r : ℝ) : ℝ :=
  63 * r ^ 32 + 4032 * r - 3906

noncomputable def criticalValueThirtyTwoDen (r : ℝ) : ℝ :=
  63 * r ^ 32 + 64 * r + 62

noncomputable def criticalValueThirtyTwo (r : ℝ) : ℝ :=
  criticalValueThirtyTwoNum r / criticalValueThirtyTwoDen r

lemma criticalValueThirtyTwoDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyTwoDen r := by
  unfold criticalValueThirtyTwoDen
  positivity

lemma fThirtyTwo_eq_criticalValueThirtyTwo_of_critThirtyTwo_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyTwo r = 0) : fThirtyTwo r = criticalValueThirtyTwo r := by
  have hD : 0 < fThirtyTwoDen r := fThirtyTwoDen_pos hr
  have hB : 0 < criticalValueThirtyTwoDen r := criticalValueThirtyTwoDen_pos hr.le
  change fThirtyTwoNum r / fThirtyTwoDen r = criticalValueThirtyTwoNum r / criticalValueThirtyTwoDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyTwoNum r * criticalValueThirtyTwoDen r -
      criticalValueThirtyTwoNum r * fThirtyTwoDen r = 4 * critThirtyTwo r := by
    unfold fThirtyTwoNum fThirtyTwoDen criticalValueThirtyTwoNum criticalValueThirtyTwoDen critThirtyTwo
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyTwoNum (r : ℝ) :
    HasDerivAt criticalValueThirtyTwoNum (2016 * r ^ 31 + 4032) r := by
  unfold criticalValueThirtyTwoNum
  convert (((hasDerivAt_pow 32 r).const_mul (63 : ℝ)).add
    ((hasDerivAt_id r).const_mul (4032 : ℝ))) |>.sub_const 3906 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyTwoDen (r : ℝ) :
    HasDerivAt criticalValueThirtyTwoDen (2016 * r ^ 31 + 64) r := by
  unfold criticalValueThirtyTwoDen
  convert (((hasDerivAt_pow 32 r).const_mul (63 : ℝ)).add
    ((hasDerivAt_id r).const_mul (64 : ℝ))) |>.add_const 62 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyTwo {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyTwo
      (249984 * (-31 * r ^ 32 + 32 * r ^ 31 + 2) / (criticalValueThirtyTwoDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyTwoNum (2016 * r ^ 31 + 4032) r :=
    hasDerivAt_criticalValueThirtyTwoNum r
  have hD : HasDerivAt criticalValueThirtyTwoDen (2016 * r ^ 31 + 64) r :=
    hasDerivAt_criticalValueThirtyTwoDen r
  have hne : criticalValueThirtyTwoDen r ≠ 0 := (criticalValueThirtyTwoDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyTwo
  refine h.congr_deriv ?_
  have hB : 0 < 63 * r ^ 32 + 64 * r + 62 := by positivity
  unfold criticalValueThirtyTwoNum criticalValueThirtyTwoDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyTwo :
    StrictAntiOn criticalValueThirtyTwo (Set.Ici (13 / 12 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (13 / 12 : ℝ))
  · intro r hr
    change 13 / 12 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyTwo (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 13 / 12 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyTwo hr0).deriv]
    have hnum : 249984 * (-31 * r ^ 32 + 32 * r ^ 31 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyTwo_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyTwoDen_pos hr0))


noncomputable def maximumLowerThirtyTwo : ℝ := 132724406538665192 / 100000000000000000
noncomputable def maximumUpperThirtyTwo : ℝ := 132724406538665193 / 100000000000000000
noncomputable def thirtyTwoWitnessValue : ℝ := maximumLowerThirtyTwo
noncomputable def thirtyTwoCap : ℝ := maximumUpperThirtyTwo
noncomputable def thirtyTwoPos : ℝ := (thirtyTwoCap + 1) / 2

lemma maximumLowerThirtyTwo_le_criticalValueThirtyTwo_upper :
    maximumLowerThirtyTwo ≤ criticalValueThirtyTwo maximizerUpperThirtyTwo := by
  norm_num [maximumLowerThirtyTwo, criticalValueThirtyTwo, criticalValueThirtyTwoNum,
    criticalValueThirtyTwoDen, maximizerUpperThirtyTwo]

lemma criticalValueThirtyTwo_lower_le_maximumUpperThirtyTwo :
    criticalValueThirtyTwo maximizerLowerThirtyTwo ≤ maximumUpperThirtyTwo := by
  norm_num [maximumUpperThirtyTwo, criticalValueThirtyTwo, criticalValueThirtyTwoNum,
    criticalValueThirtyTwoDen, maximizerLowerThirtyTwo]

lemma fThirtyTwo_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyTwo maximizerUpperThirtyTwo)
    (hroot : critThirtyTwo r₀ = 0) :
    maximumLowerThirtyTwo ≤ fThirtyTwo r₀ ∧ fThirtyTwo r₀ ≤ maximumUpperThirtyTwo := by
  have hLdom : 13 / 12 ≤ maximizerLowerThirtyTwo := by
    norm_num [maximizerLowerThirtyTwo]
  have hUdom : 13 / 12 ≤ maximizerUpperThirtyTwo := by
    norm_num [maximizerUpperThirtyTwo]
  have hrdom : 13 / 12 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyTwo_eq_criticalValueThirtyTwo_of_critThirtyTwo_eq_zero hrpos hroot
  have hlower : criticalValueThirtyTwo maximizerUpperThirtyTwo ≤ fThirtyTwo r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyTwo hrdom hUdom hr₀.2).le
  have hupper : fThirtyTwo r₀ ≤ criticalValueThirtyTwo maximizerLowerThirtyTwo := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyTwo hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyTwo_le_criticalValueThirtyTwo_upper.trans hlower,
    hupper.trans criticalValueThirtyTwo_lower_le_maximumUpperThirtyTwo⟩

theorem exists_twoLevelThirtyTwo_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyTwo maximizerUpperThirtyTwo,
      critThirtyTwo r₀ = 0 ∧
      IsMaxOn fThirtyTwo (Set.Ici (13 / 12 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (13 / 12 : ℝ), r ≠ r₀ → fThirtyTwo r < fThirtyTwo r₀) ∧
      maximumLowerThirtyTwo ≤ fThirtyTwo r₀ ∧ fThirtyTwo r₀ ≤ maximumUpperThirtyTwo := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyTwo_unique_maximizer
  have hbounds := fThirtyTwo_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyTwo_value_width :
    maximumUpperThirtyTwo - maximumLowerThirtyTwo = 1 / 100000000000000000 := by
  norm_num [maximumUpperThirtyTwo, maximumLowerThirtyTwo]

lemma fThirtyTwo_le_sharpMenuConstant {r : ℝ} (hr : 13 / 12 ≤ r) :
    fThirtyTwo r ≤ sharpMenuConstant 3 32 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 32) (c := fThirtyTwo r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyTwo_twoLevel_of_thirteen_twelfths_le hr)

lemma maximumLowerThirtyTwo_le_sharpMenuConstant :
    maximumLowerThirtyTwo ≤ sharpMenuConstant 3 32 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyTwo_root
  have hLdom : 13 / 12 ≤ maximizerLowerThirtyTwo := by
    norm_num [maximizerLowerThirtyTwo]
  have hrdom : 13 / 12 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyTwo_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyTwo_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`116225636825/100000000000`. On `[12/13, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyTwoSign (t : ℝ) : ℝ :=
  3844 * t ^ 64 - 4096 * t ^ 63 - 252 * t ^ 32 - 1024 * t + 961

lemma hasDerivAt_capNormThirtyTwoSign (t : ℝ) :
    HasDerivAt capNormThirtyTwoSign
      (246016 * t ^ 63 - 258048 * t ^ 62 - 8064 * t ^ 31 - 1024) t := by
  unfold capNormThirtyTwoSign
  convert (((((hasDerivAt_pow 64 t).const_mul (3844 : ℝ)).sub
    ((hasDerivAt_pow 63 t).const_mul (4096 : ℝ))).sub
    ((hasDerivAt_pow 32 t).const_mul (252 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1024 : ℝ))) |>.add_const 961 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyTwoSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    246016 * t ^ 63 - 258048 * t ^ 62 - 8064 * t ^ 31 - 1024 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 62)
  have hpow : t ^ 63 ≤ t ^ 62 := by
    rw [show 63 = 62 + 1 by norm_num, pow_succ]
    nlinarith
  have h30 := pow_nonneg ht0 31
  have h60 := pow_nonneg ht0 62
  nlinarith

lemma strictAntiOn_capNormThirtyTwoSign :
    StrictAntiOn capNormThirtyTwoSign (Icc (12 / 13 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (12 / 13 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyTwoSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyTwoSign t).deriv]
    exact capNormThirtyTwoSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyTwoSign_endpoint_neg :
    capNormThirtyTwoSign (12 / 13 : ℝ) < 0 := by
  norm_num [capNormThirtyTwoSign]

lemma hasDerivAt_capNormThirtyTwo {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyTwo
      (2 * t ^ 30 * capNormThirtyTwoSign t /
        ((1 + 2 * t ^ 32) ^ 2 * (1 + 2 * t ^ 31) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 32) (64 * t ^ 31) t := by
    convert ((hasDerivAt_pow 32 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 31) (62 * t ^ 30) t := by
    convert ((hasDerivAt_pow 31 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 32 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 31 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (32 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (31 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyTwo
  refine h.congr_deriv ?_
  unfold capNormThirtyTwoSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyTwo_Icc :
    StrictAntiOn capNormThirtyTwo (Icc (12 / 13 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (12 / 13 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyTwo (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyTwo ht0).deriv]
    have hmem : t ∈ Icc (12 / 13 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (12 / 13 : ℝ) ∈ Icc (12 / 13 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyTwoSign t < 0 :=
      (strictAntiOn_capNormThirtyTwoSign hleft hmem ht.1).trans
        capNormThirtyTwoSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 32 := by positivity
    have hB : 0 < 1 + 2 * t ^ 31 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 30) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyTwo_endpoint_le_complementCap :
    capNormThirtyTwo (12 / 13 : ℝ) ≤ 116225636825 / 100000000000 := by
  norm_num [capNormThirtyTwo]

lemma capNormThirtyTwo_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyTwo t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 32 := by positivity
  have hB : 0 < 1 + 2 * t ^ 31 := by positivity
  have hg : capNormThirtyTwo t =
      (1 + 64 * t ^ 31 - 62 * t ^ 32) /
        ((1 + 2 * t ^ 32) * (1 + 2 * t ^ 31)) := by
    unfold capNormThirtyTwo
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 32 * t - 31 + 2 * t ^ 32 := by
    nlinarith [pow_nonneg ht0 32]
  have hfactor : (1 + 2 * t ^ 32) * (1 + 2 * t ^ 31) -
      (1 + 64 * t ^ 31 - 62 * t ^ 32) =
      2 * t ^ 31 * (32 * t - 31 + 2 * t ^ 32) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 32) * (1 + 2 * t ^ 31) -
      (1 + 64 * t ^ 31 - 62 * t ^ 32) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyTwo_le_complementCap {t : ℝ} (ht : 12 / 13 ≤ t) :
    capNormThirtyTwo t ≤ 116225636825 / 100000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (12 / 13 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (12 / 13 : ℝ) ∈ Icc (12 / 13 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyTwo_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyTwo_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyTwo_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 116225636825 / 100000000000)


lemma one_le_thirtyTwoPos : 1 ≤ thirtyTwoPos := by
  norm_num [thirtyTwoPos, thirtyTwoCap, maximumUpperThirtyTwo]

lemma complementCap_le_thirtyTwoPos : 116225636825 / 100000000000 ≤ thirtyTwoPos := by
  norm_num [thirtyTwoPos, thirtyTwoCap, maximumUpperThirtyTwo]

lemma one_add_negThirtyTwo_le_thirtyTwoPos : 1 + 18 / 125 ≤ thirtyTwoPos := by
  norm_num [thirtyTwoPos, thirtyTwoCap, maximumUpperThirtyTwo]

lemma capNormThirtyTwo_le_thirtyTwoPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyTwo t ≤ thirtyTwoPos := by
  by_cases hsmall : t ≤ 12 / 13
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyTwo 0 = 1 := by norm_num [capNormThirtyTwo]
      rw [h0]
      exact one_le_thirtyTwoPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyTwo_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (13 / 12 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyTwo (1 / t) ≤ fThirtyTwo r₀ := hmax hmem
      rw [fThirtyTwo_inv_eq_capNormThirtyTwo htpos] at hle
      have hup' : fThirtyTwo r₀ ≤ thirtyTwoCap := by simpa [thirtyTwoCap] using hup
      dsimp [thirtyTwoPos]
      linarith
  · have hlarge : 12 / 13 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyTwo_le_complementCap hlarge).trans complementCap_le_thirtyTwoPos


lemma power_mean_thirtyTwo_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 31 + v ^ 31) ^ 32 ≤ 2 * (u ^ 32 + v ^ 32) ^ 31 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 31, v ^ 31]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (32 : ℝ) / 31) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 31) ^ ((32 : ℝ) / 31) = u ^ 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 31) ^ ((32 : ℝ) / 31) = v ^ 32 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 31 + 1 / 2 * v ^ 31
  let B : ℝ := 1 / 2 * u ^ 32 + 1 / 2 * v ^ 32
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((32 : ℝ) / 31) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 31
  have hleft : (A ^ ((32 : ℝ) / 31)) ^ (31 : ℕ) = A ^ (32 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 31 + 1 / 2 * v ^ 31 = (u ^ 31 + v ^ 31) / 2 by ring,
    show 1 / 2 * u ^ 32 + 1 / 2 * v ^ 32 = (u ^ 32 + v ^ 32) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyTwo_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 32 q a =
      32 / (∑ b ∈ t, (q a / q b) ^ 32) -
        31 / (∑ b ∈ t, (q a / q b) ^ 31) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-31 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-32 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 31 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 32 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-31 : ℝ) = ((q b) ^ 31)⁻¹ := by
    rw [show (-31 : ℝ) = -((31 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-32 : ℝ) = ((q b) ^ 32)⁻¹ := by
    rw [show (-32 : ℝ) = -((32 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 31) =
      q a ^ 31 * ∑ b ∈ t, q b ^ (-31 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 31) = ∑ b ∈ t, q a ^ 31 * ((q b) ^ 31)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 31 * ∑ b ∈ t, ((q b) ^ 31)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 31 * ∑ b ∈ t, q b ^ (-31 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 32) =
      q a ^ 32 * ∑ b ∈ t, q b ^ (-32 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 32) = ∑ b ∈ t, q a ^ 32 * ((q b) ^ 32)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 32 * ∑ b ∈ t, ((q b) ^ 32)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 32 * ∑ b ∈ t, q b ^ (-32 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-two coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyTwo_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 32 q a =
      32 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32) -
        31 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 31) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 31) =
          (q a / q a) ^ 31 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 31) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 32) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 32) =
          (q a / q a) ^ 32 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 32) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 32 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyTwo_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-two coefficient on at most three actions is at most
`thirtyTwoPos`. -/
lemma menuCoeff_thirtyTwo_le_thirtyTwoPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 32 q a ≤ thirtyTwoPos := by
  classical
  rw [menuCoeff_thirtyTwo_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyTwo] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 31) (c := thirtyTwoPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyTwo_two hu hv)
      (fun u hu => by simpa [capNormThirtyTwo] using capNormThirtyTwo_le_thirtyTwoPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-31 : ℝ)) / (∑ a ∈ t, q a ^ (-32 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-32 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-32 : ℝ) ≤ q a ^ (-31 : ℝ) := by
    intro a ha
    rw [show (-31 : ℝ) = 1 + (-32) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyTwo_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 32 q a =
      (q a ^ (-32 : ℝ) / (∑ b ∈ t, q b ^ (-32 : ℝ))) *
        (32 - 31 * q a / ((∑ b ∈ t, q b ^ (-31 : ℝ)) /
          (∑ b ∈ t, q b ^ (-32 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-31 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-32 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-31 : ℝ) = q a * q a ^ (-32 : ℝ) := by
    rw [show (-31 : ℝ) = 1 + (-32) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (32/31)^2`. -/
lemma bernoulliThirtyTwo_left_identity (x : ℝ) :
    (31 / 32 : ℝ) ^ 63 * ((32 / 31 : ℝ) ^ 2) ^ 32 *
      (1 + 32 * (x / ((32 / 31 : ℝ) ^ 2) - 1)) = 31 * x - 32 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyTwo_right_identity (x : ℝ) :
    (31 / 32 : ℝ) ^ 63 * ((32 / 31 : ℝ) ^ 2) ^ 32 *
      (x / ((32 / 31 : ℝ) ^ 2)) ^ 32 =
    (31 / 32 : ℝ) ^ 63 * x ^ 32 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyTwo_mul_le {x : ℝ} (hx : 32 / 31 ≤ x) :
    x ^ (-32 : ℝ) * (31 * x - 32) ≤ (31 / 32 : ℝ) ^ 63 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-32 : ℝ) = (x ^ (32 : ℕ))⁻¹ := by
    rw [show (-32 : ℝ) = -((32 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (32 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((32 / 31 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((32 / 31 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 32
  have hM : 0 ≤ (31 / 32 : ℝ) ^ 63 * ((32 / 31 : ℝ) ^ 2) ^ 32 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyTwo_left_identity, bernoulliThirtyTwo_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyTwo_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 32 q a ≤ (31 / 32) ^ 63 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-31 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-32 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-32 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 32 q a =
      (q a ^ (-32 : ℝ) / Z₁₁) * (32 - 31 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyTwo_eq_ratio ht hq ha
  have hM : 0 ≤ (31 / 32 : ℝ) ^ 63 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 32 q a
  · linarith
  have hcneg : menuCoeff t 32 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-32 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 32 - 31 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-32 : ℝ) / Z₁₁) * (32 - 31 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (32 : ℝ) / 31 < q a / μ := by
    have h1 : 32 < (31 * q a) / μ := by linarith [hbracket]
    have h2 : 32 * μ < 31 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 32 / 31 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-32 : ℝ) = q a₀ ^ (-32 : ℝ) * x ^ (-32 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-32 : ℝ) / Z₁₁ ≤ x ^ (-32 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-32 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 31 * q a / q a₀ - 32 = 31 * x - 32 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-32 : ℝ) / Z₁₁) * (32 - 31 * q a / μ)) =
        (q a ^ (-32 : ℝ) / Z₁₁) * (31 * q a / μ - 32) := by ring
    _ ≤ (q a ^ (-32 : ℝ) / Z₁₁) * (31 * q a / q a₀ - 32) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 31 * q a / μ = 31 * (q a / μ) := by ring
      have h2q0 : 31 * q a / q a₀ = 31 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-32 : ℝ) / Z₁₁) * (31 * x - 32) := by rw [hfactor]
    _ ≤ x ^ (-32 : ℝ) * (31 * x - 32) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (31 / 32) ^ 63 := rpow_neg_thirtyTwo_mul_le hx

lemma neg_thirtyTwo_constant_le_18_125 : (31 / 32 : ℝ) ^ 63 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyTwo_le_thirtyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 32 q a|) ≤ thirtyTwoCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyTwoPos - 1 = thirtyTwoCap := by
    dsimp [thirtyTwoPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 32 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyTwoPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyTwo_le_thirtyTwoPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyTwo_le ht hq ha₀ hmin ha).trans
      neg_thirtyTwo_constant_le_18_125)
    one_le_thirtyTwoPos one_add_negThirtyTwo_le_thirtyTwoPos

lemma menuMeanBound_fin_three_thirtyTwo_thirtyTwoCap :
    MenuMeanBound (Fin 3) 3 32 thirtyTwoCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyTwo_le_thirtyTwoCap ht hcard hq

lemma universalMenuBound_three_thirtyTwo_thirtyTwoCap :
    UniversalMenuBound 3 32 thirtyTwoCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyTwo_le_thirtyTwoCap ht hcard hq

lemma sharpMenuConstant_three_thirtyTwo_le_thirtyTwoCap :
    sharpMenuConstant 3 32 ≤ thirtyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyTwo_thirtyTwoCap

noncomputable def thirtyTwoRationalWitnessValue : ℝ := fThirtyTwo maximizerUpperThirtyTwo

lemma sum_abs_menuCoeff_thirtyTwo_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 32
      (witnessQ maximizerUpperThirtyTwo) a|) = thirtyTwoRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyTwo_twoLevel_of_thirteen_twelfths_le
    (by norm_num [maximizerUpperThirtyTwo] : 13 / 12 ≤ maximizerUpperThirtyTwo)]
  rfl

lemma thirtyTwoRationalWitnessValue_le_sharpMenuConstant :
    thirtyTwoRationalWitnessValue ≤ sharpMenuConstant 3 32 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 32) (c := thirtyTwoRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyTwo)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyTwo]) i)
    sum_abs_menuCoeff_thirtyTwo_twoLevel_maximizerUpper

lemma thirtyTwoWitnessValue_le_thirtyTwoRationalWitnessValue :
    thirtyTwoWitnessValue ≤ thirtyTwoRationalWitnessValue := by
  norm_num [thirtyTwoWitnessValue, maximumLowerThirtyTwo, thirtyTwoRationalWitnessValue,
    fThirtyTwo, fThirtyTwoNum, fThirtyTwoDen, maximizerUpperThirtyTwo]

lemma thirtyTwoWitnessValue_le_sharpMenuConstant :
    thirtyTwoWitnessValue ≤ sharpMenuConstant 3 32 :=
  thirtyTwoWitnessValue_le_thirtyTwoRationalWitnessValue.trans
    thirtyTwoRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyTwo_bracket_thirtyTwoCap :
    thirtyTwoWitnessValue ≤ sharpMenuConstant 3 32 ∧
      sharpMenuConstant 3 32 ≤ thirtyTwoCap :=
  ⟨thirtyTwoWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyTwo_le_thirtyTwoCap⟩

lemma thirtyTwoCap_bracket_width :
    thirtyTwoCap - thirtyTwoWitnessValue = 1 / 100000000000000000 := by
  norm_num [thirtyTwoCap, thirtyTwoWitnessValue, maximumUpperThirtyTwo, maximumLowerThirtyTwo]

lemma thirtyTwoCap_eq_explicit : thirtyTwoCap = 132724406538665193 / 100000000000000000 := by
  rfl

lemma thirtyTwoPos_eq_explicit : thirtyTwoPos = 232724406538665193 / 200000000000000000 := by
  norm_num [thirtyTwoPos, thirtyTwoCap, maximumUpperThirtyTwo]

lemma thirtyTwoCap_lt_four_thirds : thirtyTwoCap < 4 / 3 := by
  norm_num [thirtyTwoCap, maximumUpperThirtyTwo]

lemma sharpMenuConstant_three_thirtyTwo_lt_four_thirds :
    sharpMenuConstant 3 32 < 4 / 3 :=
  sharpMenuConstant_three_thirtyTwo_le_thirtyTwoCap.trans_lt thirtyTwoCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyTwo_explicit :
    MenuMeanBound (Fin 3) 3 32 (132724406538665193 / 100000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyTwo_le_thirtyTwoCap (A := Fin 3) ht hcard hq
  norm_num [thirtyTwoCap, maximumUpperThirtyTwo] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyTwo_bracket_explicit :
    (132724406538665192 / 100000000000000000 : ℝ) ≤ sharpMenuConstant 3 32 ∧
      sharpMenuConstant 3 32 ≤ 132724406538665193 / 100000000000000000 := by
  simpa only [thirtyTwoWitnessValue, thirtyTwoCap, maximumLowerThirtyTwo, maximumUpperThirtyTwo] using
    sharpMenuConstant_three_thirtyTwo_bracket_thirtyTwoCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyTwoTightM3

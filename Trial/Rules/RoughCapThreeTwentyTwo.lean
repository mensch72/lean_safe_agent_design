import Trial.Rules.RoughCapThreeTwentyOne
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-two: exact two-level scalar classification

The exponent-twenty-two maximizer lies in `[9/8, 3/2)`, so the classified domain is
`[9/8, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyTwoNum (r : ℝ) : ℝ :=
  r ^ 43 + 86 * r ^ 22 - 86 * r ^ 21 - 4

noncomputable def fTwentyTwoDen (r : ℝ) : ℝ := (r ^ 22 + 2) * (r ^ 21 + 2)

noncomputable def fTwentyTwo (r : ℝ) : ℝ := fTwentyTwoNum r / fTwentyTwoDen r

noncomputable def critTwentyTwo (r : ℝ) : ℝ :=
  441 * r ^ 44 - 484 * r ^ 43 - 172 * r ^ 22 - 1936 * r + 1764

noncomputable def critTwentyTwoDeriv (r : ℝ) : ℝ :=
  19404 * r ^ 43 - 20812 * r ^ 42 - 3784 * r ^ 21 - 1936

noncomputable def capNormTwentyTwo (t : ℝ) : ℝ :=
  22 / (1 + 2 * t ^ 22) - 21 / (1 + 2 * t ^ 21)

lemma menuCoeff_twentyTwo_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 22 (witnessQ r) a =
      if a = 0 then
        r ^ 21 * (r ^ 22 + 44 * r - 42) / ((r ^ 22 + 2) * (r ^ 21 + 2))
      else
        (-21 * r ^ 22 + 22 * r ^ 21 + 2) / ((r ^ 22 + 2) * (r ^ 21 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyTwoDeriv_pos_of_nine_eighths_le {r : ℝ} (hr : 9 / 8 ≤ r) :
    0 < critTwentyTwoDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 21 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 21).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 21)
  have hlin : (2035 / 2 : ℝ) ≤ 19404 * r - 20812 := by linarith
  have h38 : (8 : ℝ) * r ^ 21 ≤ r ^ 42 := by
    calc
      (8 : ℝ) * r ^ 21 ≤ r ^ 21 * r ^ 21 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 21)
      _ = r ^ 42 := by ring
  have hmul : (2035 / 2 : ℝ) * (8 * r ^ 21) ≤
      (19404 * r - 20812) * r ^ 42 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 21)
    · linarith
  have hid : (19404 * r - 20812) * r ^ 42 =
      19404 * r ^ 43 - 20812 * r ^ 42 := by ring
  unfold critTwentyTwoDeriv
  rw [← hid]
  linarith



lemma twentyTwo_negative_numerator_neg {r : ℝ} (hr : 9 / 8 ≤ r) :
    -21 * r ^ 22 + 22 * r ^ 21 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 21 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 21).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 21)
  have hlin : (5 / 4 : ℝ) ≤ 21 * r - 22 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 21 * (21 * r - 22) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -21 * r ^ 22 + 22 * r ^ 21 + 2 =
      2 - r ^ 21 * (21 * r - 22) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyTwoDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyTwoDen r := by
  unfold fTwentyTwoDen
  positivity

lemma fTwentyTwo_inv_eq_capNormTwentyTwo {t : ℝ} (ht : 0 < t) :
    fTwentyTwo (1 / t) = 2 * capNormTwentyTwo t - 1 := by
  unfold fTwentyTwo fTwentyTwoNum fTwentyTwoDen capNormTwentyTwo
  field_simp [ht.ne']
  ring

/-- On `r ≥ 9/8`, the exponent-twenty-two absolute coefficient sum is `fTwentyTwo`. -/
lemma sum_abs_menuCoeff_twentyTwo_twoLevel_of_nine_eighths_le {r : ℝ}
    (hr : 9 / 8 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 22
      (witnessQ r) a|) = fTwentyTwo r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 22 + 2) * (r ^ 21 + 2) := by positivity
  have hc0num : 0 < r ^ 21 * (r ^ 22 + 44 * r - 42) := by
    apply mul_pos (pow_pos hrpos 21)
    nlinarith [pow_pos hrpos 22]
  have hc0 : 0 < r ^ 21 * (r ^ 22 + 44 * r - 42) /
      ((r ^ 22 + 2) * (r ^ 21 + 2)) := div_pos hc0num hD
  have hcrnum : -21 * r ^ 22 + 22 * r ^ 21 + 2 < 0 :=
    twentyTwo_negative_numerator_neg hr
  have hcr : (-(21 * r ^ 22) + 22 * r ^ 21 + 2) /
      ((r ^ 22 + 2) * (r ^ 21 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyTwo_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyTwo fTwentyTwoNum fTwentyTwoDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyTwoNum (r : ℝ) :
    HasDerivAt fTwentyTwoNum (43 * r ^ 42 + 1892 * r ^ 21 - 1806 * r ^ 20) r := by
  unfold fTwentyTwoNum
  convert (((hasDerivAt_pow 43 r).add ((hasDerivAt_pow 22 r).const_mul (86 : ℝ))).sub
    ((hasDerivAt_pow 21 r).const_mul (86 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyTwo {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyTwo
      (-4 * r ^ 20 * critTwentyTwo r / ((r ^ 22 + 2) ^ 2 * (r ^ 21 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyTwoNum (43 * r ^ 42 + 1892 * r ^ 21 - 1806 * r ^ 20) r :=
    hasDerivAt_fTwentyTwoNum r
  have hD : HasDerivAt fTwentyTwoDen
      ((22 * r ^ 21) * (r ^ 21 + 2) + (r ^ 22 + 2) * (21 * r ^ 20)) r := by
    unfold fTwentyTwoDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 22 + 2) (22 * r ^ 21) r := by
      simpa using (hasDerivAt_pow 22 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 21 + 2) (21 * r ^ 20) r := by
      simpa using (hasDerivAt_pow 21 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyTwoDen r ≠ 0 := (fTwentyTwoDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyTwo
  refine h.congr_deriv ?_
  unfold critTwentyTwo fTwentyTwoNum fTwentyTwoDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyTwo (r : ℝ) :
    HasDerivAt critTwentyTwo (critTwentyTwoDeriv r) r := by
  unfold critTwentyTwo critTwentyTwoDeriv
  convert (((((hasDerivAt_pow 44 r).const_mul (441 : ℝ)).sub
    ((hasDerivAt_pow 43 r).const_mul (484 : ℝ))).sub
    ((hasDerivAt_pow 22 r).const_mul (172 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1936 : ℝ))) |>.add_const 1764 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyTwo : StrictMonoOn critTwentyTwo (Set.Ici (9 / 8 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (9 / 8 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyTwo r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyTwo r).hasDerivWithinAt
  · intro r hr
    have hr' : 9 / 8 ≤ r := interior_subset hr
    exact critTwentyTwoDeriv_pos_of_nine_eighths_le hr'


noncomputable def maximizerLowerTwentyTwo : ℝ := 1131444041558819025 / 1000000000000000000
noncomputable def maximizerUpperTwentyTwo : ℝ := 1131444041558819026 / 1000000000000000000

lemma maximizerTwentyTwo_interval_width :
    maximizerUpperTwentyTwo - maximizerLowerTwentyTwo = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyTwo, maximizerLowerTwentyTwo]

lemma critTwentyTwo_lower_neg : critTwentyTwo maximizerLowerTwentyTwo < 0 := by
  norm_num [critTwentyTwo, maximizerLowerTwentyTwo]

lemma critTwentyTwo_upper_pos : 0 < critTwentyTwo maximizerUpperTwentyTwo := by
  norm_num [critTwentyTwo, maximizerUpperTwentyTwo]

lemma exists_critTwentyTwo_root :
    ∃ r ∈ Ioo maximizerLowerTwentyTwo maximizerUpperTwentyTwo, critTwentyTwo r = 0 := by
  have hcont : ContinuousOn critTwentyTwo
      (Icc maximizerLowerTwentyTwo maximizerUpperTwentyTwo) := by
    unfold critTwentyTwo
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyTwo maximizerLowerTwentyTwo)
      (critTwentyTwo maximizerUpperTwentyTwo) := by
    constructor
    · exact critTwentyTwo_lower_neg.le
    · exact critTwentyTwo_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyTwo, maximizerUpperTwentyTwo] :
      maximizerLowerTwentyTwo ≤ maximizerUpperTwentyTwo) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyTwo := by
    intro h
    subst r
    exact (ne_of_lt critTwentyTwo_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyTwo := by
    intro h
    subst r
    exact (ne_of_gt critTwentyTwo_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyTwo_neg_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyTwo r₀ = 0) : critTwentyTwo r < 0 := by
  have hlt := strictMonoOn_critTwentyTwo hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyTwo_pos_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyTwo r₀ = 0) : 0 < critTwentyTwo r := by
  have hlt := strictMonoOn_critTwentyTwo hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyTwo_Ici : ContinuousOn fTwentyTwo (Set.Ici (9 / 8 : ℝ)) := by
  intro r hr
  change 9 / 8 ≤ r at hr
  exact (hasDerivAt_fTwentyTwo (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyTwo_pos_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyTwo r₀ = 0) : 0 < deriv fTwentyTwo r := by
  rw [(hasDerivAt_fTwentyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyTwo_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 20 * critTwentyTwo r := by
    have hpos : 0 < (4 * r ^ 20) * (-critTwentyTwo r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyTwo_neg_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyTwo r₀ = 0) : deriv fTwentyTwo r < 0 := by
  rw [(hasDerivAt_fTwentyTwo (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyTwo_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 20 * critTwentyTwo r < 0 := by
    have hpos : 0 < (4 * r ^ 20) * critTwentyTwo r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyTwo_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyTwo maximizerUpperTwentyTwo,
      critTwentyTwo r₀ = 0 ∧
      IsMaxOn fTwentyTwo (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyTwo r < fTwentyTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyTwo_root
  have hr₀2 : 9 / 8 ≤ r₀ := by
    have hlow : 9 / 8 ≤ maximizerLowerTwentyTwo := by
      norm_num [maximizerLowerTwentyTwo]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyTwo (Icc (9 / 8 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (9 / 8 : ℝ) r₀)
    · exact continuousOn_fTwentyTwo_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyTwo_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyTwo (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyTwo_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 9 / 8 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyTwo_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (9 / 8 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueTwentyTwoNum (r : ℝ) : ℝ :=
  43 * r ^ 22 + 1892 * r - 1806

noncomputable def criticalValueTwentyTwoDen (r : ℝ) : ℝ :=
  43 * r ^ 22 + 44 * r + 42

noncomputable def criticalValueTwentyTwo (r : ℝ) : ℝ :=
  criticalValueTwentyTwoNum r / criticalValueTwentyTwoDen r

lemma criticalValueTwentyTwoDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyTwoDen r := by
  unfold criticalValueTwentyTwoDen
  positivity

lemma fTwentyTwo_eq_criticalValueTwentyTwo_of_critTwentyTwo_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyTwo r = 0) : fTwentyTwo r = criticalValueTwentyTwo r := by
  have hD : 0 < fTwentyTwoDen r := fTwentyTwoDen_pos hr
  have hB : 0 < criticalValueTwentyTwoDen r := criticalValueTwentyTwoDen_pos hr.le
  change fTwentyTwoNum r / fTwentyTwoDen r = criticalValueTwentyTwoNum r / criticalValueTwentyTwoDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyTwoNum r * criticalValueTwentyTwoDen r -
      criticalValueTwentyTwoNum r * fTwentyTwoDen r = 4 * critTwentyTwo r := by
    unfold fTwentyTwoNum fTwentyTwoDen criticalValueTwentyTwoNum criticalValueTwentyTwoDen critTwentyTwo
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyTwoNum (r : ℝ) :
    HasDerivAt criticalValueTwentyTwoNum (946 * r ^ 21 + 1892) r := by
  unfold criticalValueTwentyTwoNum
  convert (((hasDerivAt_pow 22 r).const_mul (43 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1892 : ℝ))) |>.sub_const 1806 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyTwoDen (r : ℝ) :
    HasDerivAt criticalValueTwentyTwoDen (946 * r ^ 21 + 44) r := by
  unfold criticalValueTwentyTwoDen
  convert (((hasDerivAt_pow 22 r).const_mul (43 : ℝ)).add
    ((hasDerivAt_id r).const_mul (44 : ℝ))) |>.add_const 42 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyTwo {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyTwo
      (79464 * (-21 * r ^ 22 + 22 * r ^ 21 + 2) / (criticalValueTwentyTwoDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyTwoNum (946 * r ^ 21 + 1892) r :=
    hasDerivAt_criticalValueTwentyTwoNum r
  have hD : HasDerivAt criticalValueTwentyTwoDen (946 * r ^ 21 + 44) r :=
    hasDerivAt_criticalValueTwentyTwoDen r
  have hne : criticalValueTwentyTwoDen r ≠ 0 := (criticalValueTwentyTwoDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyTwo
  refine h.congr_deriv ?_
  have hB : 0 < 43 * r ^ 22 + 44 * r + 42 := by positivity
  unfold criticalValueTwentyTwoNum criticalValueTwentyTwoDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyTwo :
    StrictAntiOn criticalValueTwentyTwo (Set.Ici (9 / 8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (9 / 8 : ℝ))
  · intro r hr
    change 9 / 8 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyTwo (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 9 / 8 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyTwo hr0).deriv]
    have hnum : 79464 * (-21 * r ^ 22 + 22 * r ^ 21 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyTwo_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyTwoDen_pos hr0))


noncomputable def maximumLowerTwentyTwo : ℝ := 1327146700061820 / 1000000000000000
noncomputable def maximumUpperTwentyTwo : ℝ := 1327146700061821 / 1000000000000000
noncomputable def twentyTwoWitnessValue : ℝ := maximumLowerTwentyTwo
noncomputable def twentyTwoCap : ℝ := maximumUpperTwentyTwo
noncomputable def twentyTwoPos : ℝ := (twentyTwoCap + 1) / 2

lemma maximumLowerTwentyTwo_le_criticalValueTwentyTwo_upper :
    maximumLowerTwentyTwo ≤ criticalValueTwentyTwo maximizerUpperTwentyTwo := by
  norm_num [maximumLowerTwentyTwo, criticalValueTwentyTwo, criticalValueTwentyTwoNum,
    criticalValueTwentyTwoDen, maximizerUpperTwentyTwo]

lemma criticalValueTwentyTwo_lower_le_maximumUpperTwentyTwo :
    criticalValueTwentyTwo maximizerLowerTwentyTwo ≤ maximumUpperTwentyTwo := by
  norm_num [maximumUpperTwentyTwo, criticalValueTwentyTwo, criticalValueTwentyTwoNum,
    criticalValueTwentyTwoDen, maximizerLowerTwentyTwo]

lemma fTwentyTwo_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyTwo maximizerUpperTwentyTwo)
    (hroot : critTwentyTwo r₀ = 0) :
    maximumLowerTwentyTwo ≤ fTwentyTwo r₀ ∧ fTwentyTwo r₀ ≤ maximumUpperTwentyTwo := by
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyTwo := by
    norm_num [maximizerLowerTwentyTwo]
  have hUdom : 9 / 8 ≤ maximizerUpperTwentyTwo := by
    norm_num [maximizerUpperTwentyTwo]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyTwo_eq_criticalValueTwentyTwo_of_critTwentyTwo_eq_zero hrpos hroot
  have hlower : criticalValueTwentyTwo maximizerUpperTwentyTwo ≤ fTwentyTwo r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyTwo hrdom hUdom hr₀.2).le
  have hupper : fTwentyTwo r₀ ≤ criticalValueTwentyTwo maximizerLowerTwentyTwo := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyTwo hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyTwo_le_criticalValueTwentyTwo_upper.trans hlower,
    hupper.trans criticalValueTwentyTwo_lower_le_maximumUpperTwentyTwo⟩

theorem exists_twoLevelTwentyTwo_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyTwo maximizerUpperTwentyTwo,
      critTwentyTwo r₀ = 0 ∧
      IsMaxOn fTwentyTwo (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwentyTwo r < fTwentyTwo r₀) ∧
      maximumLowerTwentyTwo ≤ fTwentyTwo r₀ ∧ fTwentyTwo r₀ ≤ maximumUpperTwentyTwo := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyTwo_unique_maximizer
  have hbounds := fTwentyTwo_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyTwo_value_width :
    maximumUpperTwentyTwo - maximumLowerTwentyTwo = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyTwo, maximumLowerTwentyTwo]

lemma fTwentyTwo_le_sharpMenuConstant {r : ℝ} (hr : 9 / 8 ≤ r) :
    fTwentyTwo r ≤ sharpMenuConstant 3 22 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 22) (c := fTwentyTwo r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyTwo_twoLevel_of_nine_eighths_le hr)

lemma maximumLowerTwentyTwo_le_sharpMenuConstant :
    maximumLowerTwentyTwo ≤ sharpMenuConstant 3 22 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyTwo_root
  have hLdom : 9 / 8 ≤ maximizerLowerTwentyTwo := by
    norm_num [maximizerLowerTwentyTwo]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyTwo_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyTwo_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `8/9` is nonnegative. -/
lemma capNormTwentyTwo_le_complementCap {t : ℝ} (ht : 8 / 9 ≤ t) :
    capNormTwentyTwo t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 22 := by positivity
  have hB : 0 < 1 + 2 * t ^ 21 := by positivity
  have hg : capNormTwentyTwo t =
      (1 + 44 * t ^ 21 - 42 * t ^ 22) /
        ((1 + 2 * t ^ 22) * (1 + 2 * t ^ 21)) := by
    unfold capNormTwentyTwo
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 8 / 9 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 22) * (1 + 2 * t ^ 21)) -
        (1 + 44 * t ^ 21 - 42 * t ^ 22) =
        (1163/250 : ℝ) * (t - 8 / 9) ^ 43 +
        (200036/1125 : ℝ) * (t - 8 / 9) ^ 42 +
        (11202016/3375 : ℝ) * (t - 8 / 9) ^ 41 +
        (3674261248/91125 : ℝ) * (t - 8 / 9) ^ 40 +
        (58788179968/164025 : ℝ) * (t - 8 / 9) ^ 39 +
        (6113970716672/2460375 : ℝ) * (t - 8 / 9) ^ 38 +
        (929323548934144/66430125 : ℝ) * (t - 8 / 9) ^ 37 +
        (39297110069215232/597871125 : ℝ) * (t - 8 / 9) ^ 36 +
        (157188440276860928/597871125 : ℝ) * (t - 8 / 9) ^ 35 +
        (8802552655504211968/9685512225 : ℝ) * (t - 8 / 9) ^ 34 +
        (1197147161148572827648/435848050125 : ℝ) * (t - 8 / 9) ^ 33 +
        (9577177289188582621184/1307544150375 : ℝ) * (t - 8 / 9) ^ 32 +
        (612939346508069287755776/35303692060125 : ℝ) * (t - 8 / 9) ^ 31 +
        (11692996764153937181802496/317733228541125 : ℝ) * (t - 8 / 9) ^ 30 +
        (13363424873318785350631424/190639937124675 : ℝ) * (t - 8 / 9) ^ 29 +
        (3100314570609958201346490368/25736391511831125 : ℝ) * (t - 8 / 9) ^ 28 +
        (43404403988539414818850865152/231627523606480125 : ℝ) * (t - 8 / 9) ^ 27 +
        (20425601876959724620635701248/77209174535493375 : ℝ) * (t - 8 / 9) ^ 26 +
        (2124262595203811360546112929792/6253943137374963375 : ℝ) * (t - 8 / 9) ^ 25 +
        (894426355875288993914152812544/2251419529454986815 : ℝ) * (t - 8 / 9) ^ 24 +
        (14310821694004623902626445000704/33771292941824802225 : ℝ) * (t - 8 / 9) ^ 23 +
        (7523403405656496156087995796562649/18236498188585393201500 : ℝ) * (t - 8 / 9) ^ 22 +
        (12037445474843009992383933729267029/32825696739453707762700 : ℝ) * (t - 8 / 9) ^ 21 +
        (36635704436781826223639055299825902/123096362772951404110125 : ℝ) * (t - 8 / 9) ^ 20 +
        (146542841418631541585793116564875168/664720358973937582194675 : ℝ) * (t - 8 / 9) ^ 19 +
        (4454906440635723354967998254868446464/29912416153827191198760375 : ℝ) * (t - 8 / 9) ^ 18 +
        (2741492595272064246251584488879752192/29912416153827191198760375 : ℝ) * (t - 8 / 9) ^ 17 +
        (372849428772987379024032320032150052864/7268717125380007461298771125 : ℝ) * (t - 8 / 9) ^ 16 +
        (340911964239687458153242326236142239744/13083690825684013430337788025 : ℝ) * (t - 8 / 9) ^ 15 +
        (94063429907050926021010768833045069824/7850214495410408058202672815 : ℝ) * (t - 8 / 9) ^ 14 +
        (26353250118677713394497803785456077242368/5298894784402025439286804150125 : ℝ) * (t - 8 / 9) ^ 13 +
        (88552438069715450705014592814504994668544/47690053059618228953581237351125 : ℝ) * (t - 8 / 9) ^ 12 +
        (88910832186980530320246188388774704054272/143070159178854686860743712053375 : ℝ) * (t - 8 / 9) ^ 11 +
        (718068917396227219933924550158364042067968/3862894297829076545240080225441125 : ℝ) * (t - 8 / 9) ^ 10 +
        (344985180851461151730932441953007789146112/6953209736092337781432144405794025 : ℝ) * (t - 8 / 9) ^ 9 +
        (411029826834692949452239293730580831666176/34766048680461688907160722028970125 : ℝ) * (t - 8 / 9) ^ 8 +
        (1419068229413278084772023094815769287983104/563209988623479360296003696869316025 : ℝ) * (t - 8 / 9) ^ 7 +
        (12141860495297994482152591997981092770480128/25344449488056571213320166359119221125 : ℝ) * (t - 8 / 9) ^ 6 +
        (6064501373846626949669171644492011047747584/76033348464169713639960499077357663375 : ℝ) * (t - 8 / 9) ^ 5 +
        (4535636682795121073151644530852405585117184/410580081706516453655786695017731382225 : ℝ) * (t - 8 / 9) ^ 4 +
        (21182943139217565055636465935382785434845184/18476103676793240414510401275797912200125 : ℝ) * (t - 8 / 9) ^ 3 +
        (3931313636995393823471447379704738352201728/55428311030379721243531203827393736600375 : ℝ) * (t - 8 / 9) ^ 2 +
        (944319556704828882661084089898931907985408/1496564397820252473575342503339630888210125 : ℝ) * (t - 8 / 9) ^ 1 +
        (3328276202722378103080935223275108204451/4310105465722327123896986409618136958045160 : ℝ) * (t - 8 / 9) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 22) * (1 + 2 * t ^ 21)) -
      (1 + 44 * t ^ 21 - 42 * t ^ 22) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyTwoPos : 1 ≤ twentyTwoPos := by
  norm_num [twentyTwoPos, twentyTwoCap, maximumUpperTwentyTwo]

lemma complementCap_le_twentyTwoPos : 1163 / 1000 ≤ twentyTwoPos := by
  norm_num [twentyTwoPos, twentyTwoCap, maximumUpperTwentyTwo]

lemma one_add_negTwentyTwo_le_twentyTwoPos : 1 + 18 / 125 ≤ twentyTwoPos := by
  norm_num [twentyTwoPos, twentyTwoCap, maximumUpperTwentyTwo]

lemma capNormTwentyTwo_le_twentyTwoPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyTwo t ≤ twentyTwoPos := by
  by_cases hsmall : t ≤ 8 / 9
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyTwo 0 = 1 := by norm_num [capNormTwentyTwo]
      rw [h0]
      exact one_le_twentyTwoPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyTwo_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (9 / 8 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyTwo (1 / t) ≤ fTwentyTwo r₀ := hmax hmem
      rw [fTwentyTwo_inv_eq_capNormTwentyTwo htpos] at hle
      have hup' : fTwentyTwo r₀ ≤ twentyTwoCap := by simpa [twentyTwoCap] using hup
      dsimp [twentyTwoPos]
      linarith
  · have hlarge : 8 / 9 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyTwo_le_complementCap hlarge).trans complementCap_le_twentyTwoPos


lemma power_mean_twentyTwo_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 21 + v ^ 21) ^ 22 ≤ 2 * (u ^ 22 + v ^ 22) ^ 21 := by
  have hfactor : 2 * (u ^ 22 + v ^ 22) ^ 21 - (u ^ 21 + v ^ 21) ^ 22 =
      (u - v) ^ 2 * (
        1 * u ^ 460 * v ^ 0 +
        2 * u ^ 459 * v ^ 1 +
        3 * u ^ 458 * v ^ 2 +
        4 * u ^ 457 * v ^ 3 +
        5 * u ^ 456 * v ^ 4 +
        6 * u ^ 455 * v ^ 5 +
        7 * u ^ 454 * v ^ 6 +
        8 * u ^ 453 * v ^ 7 +
        9 * u ^ 452 * v ^ 8 +
        10 * u ^ 451 * v ^ 9 +
        11 * u ^ 450 * v ^ 10 +
        12 * u ^ 449 * v ^ 11 +
        13 * u ^ 448 * v ^ 12 +
        14 * u ^ 447 * v ^ 13 +
        15 * u ^ 446 * v ^ 14 +
        16 * u ^ 445 * v ^ 15 +
        17 * u ^ 444 * v ^ 16 +
        18 * u ^ 443 * v ^ 17 +
        19 * u ^ 442 * v ^ 18 +
        20 * u ^ 441 * v ^ 19 +
        21 * u ^ 440 * v ^ 20 +
        21 * u ^ 438 * v ^ 22 +
        42 * u ^ 437 * v ^ 23 +
        63 * u ^ 436 * v ^ 24 +
        84 * u ^ 435 * v ^ 25 +
        105 * u ^ 434 * v ^ 26 +
        126 * u ^ 433 * v ^ 27 +
        147 * u ^ 432 * v ^ 28 +
        168 * u ^ 431 * v ^ 29 +
        189 * u ^ 430 * v ^ 30 +
        210 * u ^ 429 * v ^ 31 +
        231 * u ^ 428 * v ^ 32 +
        252 * u ^ 427 * v ^ 33 +
        273 * u ^ 426 * v ^ 34 +
        294 * u ^ 425 * v ^ 35 +
        315 * u ^ 424 * v ^ 36 +
        336 * u ^ 423 * v ^ 37 +
        357 * u ^ 422 * v ^ 38 +
        378 * u ^ 421 * v ^ 39 +
        399 * u ^ 420 * v ^ 40 +
        420 * u ^ 419 * v ^ 41 +
        210 * u ^ 418 * v ^ 42 +
        210 * u ^ 416 * v ^ 44 +
        420 * u ^ 415 * v ^ 45 +
        630 * u ^ 414 * v ^ 46 +
        840 * u ^ 413 * v ^ 47 +
        1050 * u ^ 412 * v ^ 48 +
        1260 * u ^ 411 * v ^ 49 +
        1470 * u ^ 410 * v ^ 50 +
        1680 * u ^ 409 * v ^ 51 +
        1890 * u ^ 408 * v ^ 52 +
        2100 * u ^ 407 * v ^ 53 +
        2310 * u ^ 406 * v ^ 54 +
        2520 * u ^ 405 * v ^ 55 +
        2730 * u ^ 404 * v ^ 56 +
        2940 * u ^ 403 * v ^ 57 +
        3150 * u ^ 402 * v ^ 58 +
        3360 * u ^ 401 * v ^ 59 +
        3570 * u ^ 400 * v ^ 60 +
        3780 * u ^ 399 * v ^ 61 +
        3990 * u ^ 398 * v ^ 62 +
        2660 * u ^ 397 * v ^ 63 +
        1330 * u ^ 396 * v ^ 64 +
        1330 * u ^ 394 * v ^ 66 +
        2660 * u ^ 393 * v ^ 67 +
        3990 * u ^ 392 * v ^ 68 +
        5320 * u ^ 391 * v ^ 69 +
        6650 * u ^ 390 * v ^ 70 +
        7980 * u ^ 389 * v ^ 71 +
        9310 * u ^ 388 * v ^ 72 +
        10640 * u ^ 387 * v ^ 73 +
        11970 * u ^ 386 * v ^ 74 +
        13300 * u ^ 385 * v ^ 75 +
        14630 * u ^ 384 * v ^ 76 +
        15960 * u ^ 383 * v ^ 77 +
        17290 * u ^ 382 * v ^ 78 +
        18620 * u ^ 381 * v ^ 79 +
        19950 * u ^ 380 * v ^ 80 +
        21280 * u ^ 379 * v ^ 81 +
        22610 * u ^ 378 * v ^ 82 +
        23940 * u ^ 377 * v ^ 83 +
        17955 * u ^ 376 * v ^ 84 +
        11970 * u ^ 375 * v ^ 85 +
        5985 * u ^ 374 * v ^ 86 +
        5985 * u ^ 372 * v ^ 88 +
        11970 * u ^ 371 * v ^ 89 +
        17955 * u ^ 370 * v ^ 90 +
        23940 * u ^ 369 * v ^ 91 +
        29925 * u ^ 368 * v ^ 92 +
        35910 * u ^ 367 * v ^ 93 +
        41895 * u ^ 366 * v ^ 94 +
        47880 * u ^ 365 * v ^ 95 +
        53865 * u ^ 364 * v ^ 96 +
        59850 * u ^ 363 * v ^ 97 +
        65835 * u ^ 362 * v ^ 98 +
        71820 * u ^ 361 * v ^ 99 +
        77805 * u ^ 360 * v ^ 100 +
        83790 * u ^ 359 * v ^ 101 +
        89775 * u ^ 358 * v ^ 102 +
        95760 * u ^ 357 * v ^ 103 +
        101745 * u ^ 356 * v ^ 104 +
        81396 * u ^ 355 * v ^ 105 +
        61047 * u ^ 354 * v ^ 106 +
        40698 * u ^ 353 * v ^ 107 +
        20349 * u ^ 352 * v ^ 108 +
        20349 * u ^ 350 * v ^ 110 +
        40698 * u ^ 349 * v ^ 111 +
        61047 * u ^ 348 * v ^ 112 +
        81396 * u ^ 347 * v ^ 113 +
        101745 * u ^ 346 * v ^ 114 +
        122094 * u ^ 345 * v ^ 115 +
        142443 * u ^ 344 * v ^ 116 +
        162792 * u ^ 343 * v ^ 117 +
        183141 * u ^ 342 * v ^ 118 +
        203490 * u ^ 341 * v ^ 119 +
        223839 * u ^ 340 * v ^ 120 +
        244188 * u ^ 339 * v ^ 121 +
        264537 * u ^ 338 * v ^ 122 +
        284886 * u ^ 337 * v ^ 123 +
        305235 * u ^ 336 * v ^ 124 +
        325584 * u ^ 335 * v ^ 125 +
        271320 * u ^ 334 * v ^ 126 +
        217056 * u ^ 333 * v ^ 127 +
        162792 * u ^ 332 * v ^ 128 +
        108528 * u ^ 331 * v ^ 129 +
        54264 * u ^ 330 * v ^ 130 +
        54264 * u ^ 328 * v ^ 132 +
        108528 * u ^ 327 * v ^ 133 +
        162792 * u ^ 326 * v ^ 134 +
        217056 * u ^ 325 * v ^ 135 +
        271320 * u ^ 324 * v ^ 136 +
        325584 * u ^ 323 * v ^ 137 +
        379848 * u ^ 322 * v ^ 138 +
        434112 * u ^ 321 * v ^ 139 +
        488376 * u ^ 320 * v ^ 140 +
        542640 * u ^ 319 * v ^ 141 +
        596904 * u ^ 318 * v ^ 142 +
        651168 * u ^ 317 * v ^ 143 +
        705432 * u ^ 316 * v ^ 144 +
        759696 * u ^ 315 * v ^ 145 +
        813960 * u ^ 314 * v ^ 146 +
        697680 * u ^ 313 * v ^ 147 +
        581400 * u ^ 312 * v ^ 148 +
        465120 * u ^ 311 * v ^ 149 +
        348840 * u ^ 310 * v ^ 150 +
        232560 * u ^ 309 * v ^ 151 +
        116280 * u ^ 308 * v ^ 152 +
        116280 * u ^ 306 * v ^ 154 +
        232560 * u ^ 305 * v ^ 155 +
        348840 * u ^ 304 * v ^ 156 +
        465120 * u ^ 303 * v ^ 157 +
        581400 * u ^ 302 * v ^ 158 +
        697680 * u ^ 301 * v ^ 159 +
        813960 * u ^ 300 * v ^ 160 +
        930240 * u ^ 299 * v ^ 161 +
        1046520 * u ^ 298 * v ^ 162 +
        1162800 * u ^ 297 * v ^ 163 +
        1279080 * u ^ 296 * v ^ 164 +
        1395360 * u ^ 295 * v ^ 165 +
        1511640 * u ^ 294 * v ^ 166 +
        1627920 * u ^ 293 * v ^ 167 +
        1424430 * u ^ 292 * v ^ 168 +
        1220940 * u ^ 291 * v ^ 169 +
        1017450 * u ^ 290 * v ^ 170 +
        813960 * u ^ 289 * v ^ 171 +
        610470 * u ^ 288 * v ^ 172 +
        406980 * u ^ 287 * v ^ 173 +
        203490 * u ^ 286 * v ^ 174 +
        203490 * u ^ 284 * v ^ 176 +
        406980 * u ^ 283 * v ^ 177 +
        610470 * u ^ 282 * v ^ 178 +
        813960 * u ^ 281 * v ^ 179 +
        1017450 * u ^ 280 * v ^ 180 +
        1220940 * u ^ 279 * v ^ 181 +
        1424430 * u ^ 278 * v ^ 182 +
        1627920 * u ^ 277 * v ^ 183 +
        1831410 * u ^ 276 * v ^ 184 +
        2034900 * u ^ 275 * v ^ 185 +
        2238390 * u ^ 274 * v ^ 186 +
        2441880 * u ^ 273 * v ^ 187 +
        2645370 * u ^ 272 * v ^ 188 +
        2351440 * u ^ 271 * v ^ 189 +
        2057510 * u ^ 270 * v ^ 190 +
        1763580 * u ^ 269 * v ^ 191 +
        1469650 * u ^ 268 * v ^ 192 +
        1175720 * u ^ 267 * v ^ 193 +
        881790 * u ^ 266 * v ^ 194 +
        587860 * u ^ 265 * v ^ 195 +
        293930 * u ^ 264 * v ^ 196 +
        293930 * u ^ 262 * v ^ 198 +
        587860 * u ^ 261 * v ^ 199 +
        881790 * u ^ 260 * v ^ 200 +
        1175720 * u ^ 259 * v ^ 201 +
        1469650 * u ^ 258 * v ^ 202 +
        1763580 * u ^ 257 * v ^ 203 +
        2057510 * u ^ 256 * v ^ 204 +
        2351440 * u ^ 255 * v ^ 205 +
        2645370 * u ^ 254 * v ^ 206 +
        2939300 * u ^ 253 * v ^ 207 +
        3233230 * u ^ 252 * v ^ 208 +
        3527160 * u ^ 251 * v ^ 209 +
        3174444 * u ^ 250 * v ^ 210 +
        2821728 * u ^ 249 * v ^ 211 +
        2469012 * u ^ 248 * v ^ 212 +
        2116296 * u ^ 247 * v ^ 213 +
        1763580 * u ^ 246 * v ^ 214 +
        1410864 * u ^ 245 * v ^ 215 +
        1058148 * u ^ 244 * v ^ 216 +
        705432 * u ^ 243 * v ^ 217 +
        352716 * u ^ 242 * v ^ 218 +
        352716 * u ^ 240 * v ^ 220 +
        705432 * u ^ 239 * v ^ 221 +
        1058148 * u ^ 238 * v ^ 222 +
        1410864 * u ^ 237 * v ^ 223 +
        1763580 * u ^ 236 * v ^ 224 +
        2116296 * u ^ 235 * v ^ 225 +
        2469012 * u ^ 234 * v ^ 226 +
        2821728 * u ^ 233 * v ^ 227 +
        3174444 * u ^ 232 * v ^ 228 +
        3527160 * u ^ 231 * v ^ 229 +
        3879876 * u ^ 230 * v ^ 230 +
        3527160 * u ^ 229 * v ^ 231 +
        3174444 * u ^ 228 * v ^ 232 +
        2821728 * u ^ 227 * v ^ 233 +
        2469012 * u ^ 226 * v ^ 234 +
        2116296 * u ^ 225 * v ^ 235 +
        1763580 * u ^ 224 * v ^ 236 +
        1410864 * u ^ 223 * v ^ 237 +
        1058148 * u ^ 222 * v ^ 238 +
        705432 * u ^ 221 * v ^ 239 +
        352716 * u ^ 220 * v ^ 240 +
        352716 * u ^ 218 * v ^ 242 +
        705432 * u ^ 217 * v ^ 243 +
        1058148 * u ^ 216 * v ^ 244 +
        1410864 * u ^ 215 * v ^ 245 +
        1763580 * u ^ 214 * v ^ 246 +
        2116296 * u ^ 213 * v ^ 247 +
        2469012 * u ^ 212 * v ^ 248 +
        2821728 * u ^ 211 * v ^ 249 +
        3174444 * u ^ 210 * v ^ 250 +
        3527160 * u ^ 209 * v ^ 251 +
        3233230 * u ^ 208 * v ^ 252 +
        2939300 * u ^ 207 * v ^ 253 +
        2645370 * u ^ 206 * v ^ 254 +
        2351440 * u ^ 205 * v ^ 255 +
        2057510 * u ^ 204 * v ^ 256 +
        1763580 * u ^ 203 * v ^ 257 +
        1469650 * u ^ 202 * v ^ 258 +
        1175720 * u ^ 201 * v ^ 259 +
        881790 * u ^ 200 * v ^ 260 +
        587860 * u ^ 199 * v ^ 261 +
        293930 * u ^ 198 * v ^ 262 +
        293930 * u ^ 196 * v ^ 264 +
        587860 * u ^ 195 * v ^ 265 +
        881790 * u ^ 194 * v ^ 266 +
        1175720 * u ^ 193 * v ^ 267 +
        1469650 * u ^ 192 * v ^ 268 +
        1763580 * u ^ 191 * v ^ 269 +
        2057510 * u ^ 190 * v ^ 270 +
        2351440 * u ^ 189 * v ^ 271 +
        2645370 * u ^ 188 * v ^ 272 +
        2441880 * u ^ 187 * v ^ 273 +
        2238390 * u ^ 186 * v ^ 274 +
        2034900 * u ^ 185 * v ^ 275 +
        1831410 * u ^ 184 * v ^ 276 +
        1627920 * u ^ 183 * v ^ 277 +
        1424430 * u ^ 182 * v ^ 278 +
        1220940 * u ^ 181 * v ^ 279 +
        1017450 * u ^ 180 * v ^ 280 +
        813960 * u ^ 179 * v ^ 281 +
        610470 * u ^ 178 * v ^ 282 +
        406980 * u ^ 177 * v ^ 283 +
        203490 * u ^ 176 * v ^ 284 +
        203490 * u ^ 174 * v ^ 286 +
        406980 * u ^ 173 * v ^ 287 +
        610470 * u ^ 172 * v ^ 288 +
        813960 * u ^ 171 * v ^ 289 +
        1017450 * u ^ 170 * v ^ 290 +
        1220940 * u ^ 169 * v ^ 291 +
        1424430 * u ^ 168 * v ^ 292 +
        1627920 * u ^ 167 * v ^ 293 +
        1511640 * u ^ 166 * v ^ 294 +
        1395360 * u ^ 165 * v ^ 295 +
        1279080 * u ^ 164 * v ^ 296 +
        1162800 * u ^ 163 * v ^ 297 +
        1046520 * u ^ 162 * v ^ 298 +
        930240 * u ^ 161 * v ^ 299 +
        813960 * u ^ 160 * v ^ 300 +
        697680 * u ^ 159 * v ^ 301 +
        581400 * u ^ 158 * v ^ 302 +
        465120 * u ^ 157 * v ^ 303 +
        348840 * u ^ 156 * v ^ 304 +
        232560 * u ^ 155 * v ^ 305 +
        116280 * u ^ 154 * v ^ 306 +
        116280 * u ^ 152 * v ^ 308 +
        232560 * u ^ 151 * v ^ 309 +
        348840 * u ^ 150 * v ^ 310 +
        465120 * u ^ 149 * v ^ 311 +
        581400 * u ^ 148 * v ^ 312 +
        697680 * u ^ 147 * v ^ 313 +
        813960 * u ^ 146 * v ^ 314 +
        759696 * u ^ 145 * v ^ 315 +
        705432 * u ^ 144 * v ^ 316 +
        651168 * u ^ 143 * v ^ 317 +
        596904 * u ^ 142 * v ^ 318 +
        542640 * u ^ 141 * v ^ 319 +
        488376 * u ^ 140 * v ^ 320 +
        434112 * u ^ 139 * v ^ 321 +
        379848 * u ^ 138 * v ^ 322 +
        325584 * u ^ 137 * v ^ 323 +
        271320 * u ^ 136 * v ^ 324 +
        217056 * u ^ 135 * v ^ 325 +
        162792 * u ^ 134 * v ^ 326 +
        108528 * u ^ 133 * v ^ 327 +
        54264 * u ^ 132 * v ^ 328 +
        54264 * u ^ 130 * v ^ 330 +
        108528 * u ^ 129 * v ^ 331 +
        162792 * u ^ 128 * v ^ 332 +
        217056 * u ^ 127 * v ^ 333 +
        271320 * u ^ 126 * v ^ 334 +
        325584 * u ^ 125 * v ^ 335 +
        305235 * u ^ 124 * v ^ 336 +
        284886 * u ^ 123 * v ^ 337 +
        264537 * u ^ 122 * v ^ 338 +
        244188 * u ^ 121 * v ^ 339 +
        223839 * u ^ 120 * v ^ 340 +
        203490 * u ^ 119 * v ^ 341 +
        183141 * u ^ 118 * v ^ 342 +
        162792 * u ^ 117 * v ^ 343 +
        142443 * u ^ 116 * v ^ 344 +
        122094 * u ^ 115 * v ^ 345 +
        101745 * u ^ 114 * v ^ 346 +
        81396 * u ^ 113 * v ^ 347 +
        61047 * u ^ 112 * v ^ 348 +
        40698 * u ^ 111 * v ^ 349 +
        20349 * u ^ 110 * v ^ 350 +
        20349 * u ^ 108 * v ^ 352 +
        40698 * u ^ 107 * v ^ 353 +
        61047 * u ^ 106 * v ^ 354 +
        81396 * u ^ 105 * v ^ 355 +
        101745 * u ^ 104 * v ^ 356 +
        95760 * u ^ 103 * v ^ 357 +
        89775 * u ^ 102 * v ^ 358 +
        83790 * u ^ 101 * v ^ 359 +
        77805 * u ^ 100 * v ^ 360 +
        71820 * u ^ 99 * v ^ 361 +
        65835 * u ^ 98 * v ^ 362 +
        59850 * u ^ 97 * v ^ 363 +
        53865 * u ^ 96 * v ^ 364 +
        47880 * u ^ 95 * v ^ 365 +
        41895 * u ^ 94 * v ^ 366 +
        35910 * u ^ 93 * v ^ 367 +
        29925 * u ^ 92 * v ^ 368 +
        23940 * u ^ 91 * v ^ 369 +
        17955 * u ^ 90 * v ^ 370 +
        11970 * u ^ 89 * v ^ 371 +
        5985 * u ^ 88 * v ^ 372 +
        5985 * u ^ 86 * v ^ 374 +
        11970 * u ^ 85 * v ^ 375 +
        17955 * u ^ 84 * v ^ 376 +
        23940 * u ^ 83 * v ^ 377 +
        22610 * u ^ 82 * v ^ 378 +
        21280 * u ^ 81 * v ^ 379 +
        19950 * u ^ 80 * v ^ 380 +
        18620 * u ^ 79 * v ^ 381 +
        17290 * u ^ 78 * v ^ 382 +
        15960 * u ^ 77 * v ^ 383 +
        14630 * u ^ 76 * v ^ 384 +
        13300 * u ^ 75 * v ^ 385 +
        11970 * u ^ 74 * v ^ 386 +
        10640 * u ^ 73 * v ^ 387 +
        9310 * u ^ 72 * v ^ 388 +
        7980 * u ^ 71 * v ^ 389 +
        6650 * u ^ 70 * v ^ 390 +
        5320 * u ^ 69 * v ^ 391 +
        3990 * u ^ 68 * v ^ 392 +
        2660 * u ^ 67 * v ^ 393 +
        1330 * u ^ 66 * v ^ 394 +
        1330 * u ^ 64 * v ^ 396 +
        2660 * u ^ 63 * v ^ 397 +
        3990 * u ^ 62 * v ^ 398 +
        3780 * u ^ 61 * v ^ 399 +
        3570 * u ^ 60 * v ^ 400 +
        3360 * u ^ 59 * v ^ 401 +
        3150 * u ^ 58 * v ^ 402 +
        2940 * u ^ 57 * v ^ 403 +
        2730 * u ^ 56 * v ^ 404 +
        2520 * u ^ 55 * v ^ 405 +
        2310 * u ^ 54 * v ^ 406 +
        2100 * u ^ 53 * v ^ 407 +
        1890 * u ^ 52 * v ^ 408 +
        1680 * u ^ 51 * v ^ 409 +
        1470 * u ^ 50 * v ^ 410 +
        1260 * u ^ 49 * v ^ 411 +
        1050 * u ^ 48 * v ^ 412 +
        840 * u ^ 47 * v ^ 413 +
        630 * u ^ 46 * v ^ 414 +
        420 * u ^ 45 * v ^ 415 +
        210 * u ^ 44 * v ^ 416 +
        210 * u ^ 42 * v ^ 418 +
        420 * u ^ 41 * v ^ 419 +
        399 * u ^ 40 * v ^ 420 +
        378 * u ^ 39 * v ^ 421 +
        357 * u ^ 38 * v ^ 422 +
        336 * u ^ 37 * v ^ 423 +
        315 * u ^ 36 * v ^ 424 +
        294 * u ^ 35 * v ^ 425 +
        273 * u ^ 34 * v ^ 426 +
        252 * u ^ 33 * v ^ 427 +
        231 * u ^ 32 * v ^ 428 +
        210 * u ^ 31 * v ^ 429 +
        189 * u ^ 30 * v ^ 430 +
        168 * u ^ 29 * v ^ 431 +
        147 * u ^ 28 * v ^ 432 +
        126 * u ^ 27 * v ^ 433 +
        105 * u ^ 26 * v ^ 434 +
        84 * u ^ 25 * v ^ 435 +
        63 * u ^ 24 * v ^ 436 +
        42 * u ^ 23 * v ^ 437 +
        21 * u ^ 22 * v ^ 438 +
        21 * u ^ 20 * v ^ 440 +
        20 * u ^ 19 * v ^ 441 +
        19 * u ^ 18 * v ^ 442 +
        18 * u ^ 17 * v ^ 443 +
        17 * u ^ 16 * v ^ 444 +
        16 * u ^ 15 * v ^ 445 +
        15 * u ^ 14 * v ^ 446 +
        14 * u ^ 13 * v ^ 447 +
        13 * u ^ 12 * v ^ 448 +
        12 * u ^ 11 * v ^ 449 +
        11 * u ^ 10 * v ^ 450 +
        10 * u ^ 9 * v ^ 451 +
        9 * u ^ 8 * v ^ 452 +
        8 * u ^ 7 * v ^ 453 +
        7 * u ^ 6 * v ^ 454 +
        6 * u ^ 5 * v ^ 455 +
        5 * u ^ 4 * v ^ 456 +
        4 * u ^ 3 * v ^ 457 +
        3 * u ^ 2 * v ^ 458 +
        2 * u ^ 1 * v ^ 459 +
        1 * u ^ 0 * v ^ 460) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 22 + v ^ 22) ^ 21 -
      (u ^ 21 + v ^ 21) ^ 22 := by
    rw [hfactor]
    positivity
  linarith


variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyTwo_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 22 q a =
      22 / (∑ b ∈ t, (q a / q b) ^ 22) -
        21 / (∑ b ∈ t, (q a / q b) ^ 21) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-21 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-22 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 21 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 22 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-21 : ℝ) = ((q b) ^ 21)⁻¹ := by
    rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-22 : ℝ) = ((q b) ^ 22)⁻¹ := by
    rw [show (-22 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 21) =
      q a ^ 21 * ∑ b ∈ t, q b ^ (-21 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 21) = ∑ b ∈ t, q a ^ 21 * ((q b) ^ 21)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 21 * ∑ b ∈ t, ((q b) ^ 21)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 21 * ∑ b ∈ t, q b ^ (-21 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 22) =
      q a ^ 22 * ∑ b ∈ t, q b ^ (-22 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 22) = ∑ b ∈ t, q a ^ 22 * ((q b) ^ 22)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 22 * ∑ b ∈ t, ((q b) ^ 22)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 22 * ∑ b ∈ t, q b ^ (-22 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-two coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyTwo_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 22 q a =
      22 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22) -
        21 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 21) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 21) =
          (q a / q a) ^ 21 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 21) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 21 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 22) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 22) =
          (q a / q a) ^ 22 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 22) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 22 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyTwo_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-two coefficient on at most three actions is at most
`twentyTwoPos`. -/
lemma menuCoeff_twentyTwo_le_twentyTwoPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 22 q a ≤ twentyTwoPos := by
  classical
  rw [menuCoeff_twentyTwo_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyTwo] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 21) (c := twentyTwoPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyTwo_two hu hv)
      (fun u hu => by simpa [capNormTwentyTwo] using capNormTwentyTwo_le_twentyTwoPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_twenty_div_sum_neg_twentyTwo {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-21 : ℝ)) / (∑ a ∈ t, q a ^ (-22 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-22 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-22 : ℝ) ≤ q a ^ (-21 : ℝ) := by
    intro a ha
    rw [show (-21 : ℝ) = 1 + (-22) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyTwo_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 22 q a =
      (q a ^ (-22 : ℝ) / (∑ b ∈ t, q b ^ (-22 : ℝ))) *
        (22 - 21 * q a / ((∑ b ∈ t, q b ^ (-21 : ℝ)) /
          (∑ b ∈ t, q b ^ (-22 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-21 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-22 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-21 : ℝ) = q a * q a ^ (-22 : ℝ) := by
    rw [show (-21 : ℝ) = 1 + (-22) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 484/441`. -/
lemma rpow_neg_twentyTwo_mul_le {x : ℝ} (hx : 22 / 21 ≤ x) :
    x ^ (-22 : ℝ) * (21 * x - 22) ≤ (21 / 22) ^ 43 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-22 : ℝ) = (x ^ (22 : ℕ))⁻¹ := by
    rw [show (-22 : ℝ) = -((22 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (22 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (21 / 22 : ℝ) ^ 43 * x ^ 22 - (21 * x - 22) =
      ((441 * x - 484) ^ 2 * (
        (3685975927806112219127687339549342762856035687969181 : ℝ) * x ^ 20 +
        (8090758952644708907291613026493795452255425274272488 : ℝ) * x ^ 19 +
        (13319480724762037792956260900758493193508931403904368 : ℝ) * x ^ 18 +
        (19490940803582241245021406730059291627084876188933376 : ℝ) * x ^ 17 +
        (26739272530991510098045240525364787833075623796609280 : ℝ) * x ^ 16 +
        (35215803823128954795792915412997434860431569843697664 : ℝ) * x ^ 15 +
        (45091135053953476511015267354208355747219258741665792 : ℝ) * x ^ 14 +
        (56557458674735296744622972204565841740600249383780352 : ℝ) * x ^ 13 +
        (69831147955540519449993669762780273985843165055483904 : ℝ) * x ^ 12 +
        (85155645277101565668422615684519154973918094953021440 : ℝ) * x ^ 11 +
        (102804683776709463859111565964712013850598625290223616 : ℝ) * x ^ 10 +
        (123085879895924256049004323876117785290512639803260928 : ℝ) * x ^ 9 +
        (146344738530830578053729252802065968451985171890044928 : ℝ) * x ^ 8 +
        (172969117091384614842502950808791034751552681794338816 : ℝ) * x ^ 7 +
        (203394199883941092283215326023942810543613940691107840 : ℝ) * x ^ 6 +
        (238108039894367319522482159445111583499583727394095104 : ℝ) * x ^ 5 +
        (277657731328068920781035035135257668513970366921572352 : ℝ) * x ^ 4 +
        (322656283223974448158513702294032920914193655678369792 : ℝ) * x ^ 3 +
        (373790272175317337524022676530099110698781161201598464 : ℝ) * x ^ 2 +
        (431828360741982554867232308009471224676477102331002880 : ℝ) * x ^ 1 +
        (497630777616951325132715326372819220817654565543346176 : ℝ) * x ^ 0) / 5298772520065297710013152795217779063266385813905550082048) := by
    ring_nf
  have hnonneg : 0 ≤ (21 / 22 : ℝ) ^ 43 * x ^ 22 - (21 * x - 22) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyTwo_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 22 q a ≤ (21 / 22) ^ 43 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-21 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-22 : ℝ)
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
    exact min_le_sum_neg_twenty_div_sum_neg_twentyTwo ht hq hmin
  have hZ₁₁min : q a₀ ^ (-22 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 22 q a =
      (q a ^ (-22 : ℝ) / Z₁₁) * (22 - 21 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyTwo_eq_ratio ht hq ha
  have hM : 0 ≤ (21 / 22 : ℝ) ^ 43 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 22 q a
  · linarith
  have hcneg : menuCoeff t 22 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-22 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 22 - 21 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-22 : ℝ) / Z₁₁) * (22 - 21 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (22 : ℝ) / 21 < q a / μ := by
    have h1 : 22 < (21 * q a) / μ := by linarith [hbracket]
    have h2 : 22 * μ < 21 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 22 / 21 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-22 : ℝ) = q a₀ ^ (-22 : ℝ) * x ^ (-22 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-22 : ℝ) / Z₁₁ ≤ x ^ (-22 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-22 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 21 * q a / q a₀ - 22 = 21 * x - 22 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-22 : ℝ) / Z₁₁) * (22 - 21 * q a / μ)) =
        (q a ^ (-22 : ℝ) / Z₁₁) * (21 * q a / μ - 22) := by ring
    _ ≤ (q a ^ (-22 : ℝ) / Z₁₁) * (21 * q a / q a₀ - 22) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 21 * q a / μ = 21 * (q a / μ) := by ring
      have h2q0 : 21 * q a / q a₀ = 21 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-22 : ℝ) / Z₁₁) * (21 * x - 22) := by rw [hfactor]
    _ ≤ x ^ (-22 : ℝ) * (21 * x - 22) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (21 / 22) ^ 43 := rpow_neg_twentyTwo_mul_le hx

lemma neg_twentyTwo_constant_le_18_125 : (21 / 22 : ℝ) ^ 43 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyTwo_le_twentyTwoCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 22 q a|) ≤ twentyTwoCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyTwoPos - 1 = twentyTwoCap := by
    dsimp [twentyTwoPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 22 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyTwoPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyTwo_le_twentyTwoPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyTwo_le ht hq ha₀ hmin ha).trans
      neg_twentyTwo_constant_le_18_125)
    one_le_twentyTwoPos one_add_negTwentyTwo_le_twentyTwoPos

lemma menuMeanBound_fin_three_twentyTwo_twentyTwoCap :
    MenuMeanBound (Fin 3) 3 22 twentyTwoCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyTwo_le_twentyTwoCap ht hcard hq

lemma universalMenuBound_three_twentyTwo_twentyTwoCap :
    UniversalMenuBound 3 22 twentyTwoCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyTwo_le_twentyTwoCap ht hcard hq

lemma sharpMenuConstant_three_twentyTwo_le_twentyTwoCap :
    sharpMenuConstant 3 22 ≤ twentyTwoCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyTwo_twentyTwoCap

noncomputable def twentyTwoRationalWitnessValue : ℝ := fTwentyTwo maximizerUpperTwentyTwo

lemma sum_abs_menuCoeff_twentyTwo_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 22
      (witnessQ maximizerUpperTwentyTwo) a|) = twentyTwoRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyTwo_twoLevel_of_nine_eighths_le
    (by norm_num [maximizerUpperTwentyTwo] : 9 / 8 ≤ maximizerUpperTwentyTwo)]
  rfl

lemma twentyTwoRationalWitnessValue_le_sharpMenuConstant :
    twentyTwoRationalWitnessValue ≤ sharpMenuConstant 3 22 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 22) (c := twentyTwoRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyTwo)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyTwo]) i)
    sum_abs_menuCoeff_twentyTwo_twoLevel_maximizerUpper

lemma twentyTwoWitnessValue_le_twentyTwoRationalWitnessValue :
    twentyTwoWitnessValue ≤ twentyTwoRationalWitnessValue := by
  norm_num [twentyTwoWitnessValue, maximumLowerTwentyTwo, twentyTwoRationalWitnessValue,
    fTwentyTwo, fTwentyTwoNum, fTwentyTwoDen, maximizerUpperTwentyTwo]

lemma twentyTwoWitnessValue_le_sharpMenuConstant :
    twentyTwoWitnessValue ≤ sharpMenuConstant 3 22 :=
  twentyTwoWitnessValue_le_twentyTwoRationalWitnessValue.trans
    twentyTwoRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyTwo_bracket_twentyTwoCap :
    twentyTwoWitnessValue ≤ sharpMenuConstant 3 22 ∧
      sharpMenuConstant 3 22 ≤ twentyTwoCap :=
  ⟨twentyTwoWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyTwo_le_twentyTwoCap⟩

lemma twentyTwoCap_bracket_width :
    twentyTwoCap - twentyTwoWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyTwoCap, twentyTwoWitnessValue, maximumUpperTwentyTwo, maximumLowerTwentyTwo]

lemma twentyTwoCap_eq_explicit : twentyTwoCap = 1327146700061821 / 1000000000000000 := by
  rfl

lemma twentyTwoPos_eq_explicit : twentyTwoPos = 2327146700061821 / 2000000000000000 := by
  norm_num [twentyTwoPos, twentyTwoCap, maximumUpperTwentyTwo]

lemma twentyTwoCap_lt_four_thirds : twentyTwoCap < 4 / 3 := by
  norm_num [twentyTwoCap, maximumUpperTwentyTwo]

lemma sharpMenuConstant_three_twentyTwo_lt_four_thirds :
    sharpMenuConstant 3 22 < 4 / 3 :=
  sharpMenuConstant_three_twentyTwo_le_twentyTwoCap.trans_lt twentyTwoCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyTwo_explicit :
    MenuMeanBound (Fin 3) 3 22 (1327146700061821 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyTwo_le_twentyTwoCap (A := Fin 3) ht hcard hq
  norm_num [twentyTwoCap, maximumUpperTwentyTwo] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyTwo_bracket_explicit :
    (1327146700061820 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 22 ∧
      sharpMenuConstant 3 22 ≤ 1327146700061821 / 1000000000000000 := by
  simpa only [twentyTwoWitnessValue, twentyTwoCap, maximumLowerTwentyTwo, maximumUpperTwentyTwo] using
    sharpMenuConstant_three_twentyTwo_bracket_twentyTwoCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyTwoTight

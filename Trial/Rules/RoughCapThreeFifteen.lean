import Trial.Rules.RoughCapThreeFourteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifteen: exact two-level scalar classification

The exponent-fifteen maximizer lies in `[6/5, 3/2)`, so the classified domain is
`[6/5, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFifteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFifteenNum (r : ℝ) : ℝ :=
  r ^ 29 + 58 * r ^ 15 - 58 * r ^ 14 - 4

noncomputable def fFifteenDen (r : ℝ) : ℝ := (r ^ 15 + 2) * (r ^ 14 + 2)

noncomputable def fFifteen (r : ℝ) : ℝ := fFifteenNum r / fFifteenDen r

noncomputable def critFifteen (r : ℝ) : ℝ :=
  196 * r ^ 30 - 225 * r ^ 29 - 116 * r ^ 15 - 900 * r + 784

noncomputable def critFifteenDeriv (r : ℝ) : ℝ :=
  5880 * r ^ 29 - 6525 * r ^ 28 - 1740 * r ^ 14 - 900

noncomputable def capNormFifteen (t : ℝ) : ℝ :=
  15 / (1 + 2 * t ^ 15) - 14 / (1 + 2 * t ^ 14)

lemma menuCoeff_fifteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 15 (witnessQ r) a =
      if a = 0 then
        r ^ 14 * (r ^ 15 + 30 * r - 28) / ((r ^ 15 + 2) * (r ^ 14 + 2))
      else
        (-14 * r ^ 15 + 15 * r ^ 14 + 2) / ((r ^ 15 + 2) * (r ^ 14 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFifteenDeriv_pos_of_six_fifths_le {r : ℝ} (hr : 6 / 5 ≤ r) :
    0 < critFifteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h14 : (10 : ℝ) ≤ r ^ 14 :=
    (by norm_num : (10 : ℝ) ≤ (6 / 5 : ℝ) ^ 14).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 14)
  have hlin : (1932 / 5 : ℝ) ≤ 5880 * r - 6525 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 28)
  have hr28 : (10 : ℝ) * r ^ 14 ≤ r ^ 28 := by
    calc
      (10 : ℝ) * r ^ 14 ≤ r ^ 14 * r ^ 14 :=
        mul_le_mul_of_nonneg_right h14 (by positivity)
      _ = r ^ 28 := by ring
  have hrem : 1740 * r ^ 14 + 900 < (1932 / 5 : ℝ) * r ^ 28 := by
    have h900 : (900 : ℝ) ≤ 90 * r ^ 14 := by nlinarith [h14]
    have hr14pos : 0 < r ^ 14 := by positivity
    calc
      1740 * r ^ 14 + 900 ≤ 1740 * r ^ 14 + 90 * r ^ 14 := by linarith
      _ = 1830 * r ^ 14 := by ring
      _ < 3864 * r ^ 14 := by nlinarith
      _ = (1932 / 5 : ℝ) * (10 * r ^ 14) := by ring
      _ ≤ (1932 / 5 : ℝ) * r ^ 28 :=
        mul_le_mul_of_nonneg_left hr28 (by norm_num)
  have hidentity : (5880 * r - 6525) * r ^ 28 =
      5880 * r ^ 29 - 6525 * r ^ 28 := by ring
  unfold critFifteenDeriv
  linarith

lemma fifteen_negative_numerator_neg {r : ℝ} (hr : 6 / 5 ≤ r) :
    -14 * r ^ 15 + 15 * r ^ 14 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h14 : (10 : ℝ) ≤ r ^ 14 :=
    (by norm_num : (10 : ℝ) ≤ (6 / 5 : ℝ) ^ 14).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 14)
  have hlin : (8 / 5 : ℝ) ≤ 14 * r - 15 := by linarith
  have hprod : (10 : ℝ) * (8 / 5) ≤ r ^ 14 * (14 * r - 15) :=
    mul_le_mul h14 hlin (by norm_num) (by positivity)
  have hfactor : -14 * r ^ 15 + 15 * r ^ 14 + 2 =
      2 - r ^ 14 * (14 * r - 15) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fFifteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFifteenDen r := by
  unfold fFifteenDen
  positivity

lemma fFifteen_inv_eq_capNormFifteen {t : ℝ} (ht : 0 < t) :
    fFifteen (1 / t) = 2 * capNormFifteen t - 1 := by
  unfold fFifteen fFifteenNum fFifteenDen capNormFifteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 6/5`, the exponent-fifteen absolute coefficient sum is `fFifteen`. -/
lemma sum_abs_menuCoeff_fifteen_twoLevel_of_six_fifths_le {r : ℝ}
    (hr : 6 / 5 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 15
      (witnessQ r) a|) = fFifteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 15 + 2) * (r ^ 14 + 2) := by positivity
  have hc0num : 0 < r ^ 14 * (r ^ 15 + 30 * r - 28) := by
    apply mul_pos (pow_pos hrpos 14)
    nlinarith [pow_pos hrpos 15]
  have hc0 : 0 < r ^ 14 * (r ^ 15 + 30 * r - 28) /
      ((r ^ 15 + 2) * (r ^ 14 + 2)) := div_pos hc0num hD
  have hcrnum : -14 * r ^ 15 + 15 * r ^ 14 + 2 < 0 :=
    fifteen_negative_numerator_neg hr
  have hcr : (-(14 * r ^ 15) + 15 * r ^ 14 + 2) /
      ((r ^ 15 + 2) * (r ^ 14 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fifteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFifteen fFifteenNum fFifteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFifteenNum (r : ℝ) :
    HasDerivAt fFifteenNum (29 * r ^ 28 + 870 * r ^ 14 - 812 * r ^ 13) r := by
  unfold fFifteenNum
  convert (((hasDerivAt_pow 29 r).add ((hasDerivAt_pow 15 r).const_mul (58 : ℝ))).sub
    ((hasDerivAt_pow 14 r).const_mul (58 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFifteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFifteen
      (-4 * r ^ 13 * critFifteen r / ((r ^ 15 + 2) ^ 2 * (r ^ 14 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFifteenNum (29 * r ^ 28 + 870 * r ^ 14 - 812 * r ^ 13) r :=
    hasDerivAt_fFifteenNum r
  have hD : HasDerivAt fFifteenDen
      ((15 * r ^ 14) * (r ^ 14 + 2) + (r ^ 15 + 2) * (14 * r ^ 13)) r := by
    unfold fFifteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 15 + 2) (15 * r ^ 14) r := by
      simpa using (hasDerivAt_pow 15 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 14 + 2) (14 * r ^ 13) r := by
      simpa using (hasDerivAt_pow 14 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFifteenDen r ≠ 0 := (fFifteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFifteen
  refine h.congr_deriv ?_
  unfold critFifteen fFifteenNum fFifteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFifteen (r : ℝ) :
    HasDerivAt critFifteen (critFifteenDeriv r) r := by
  unfold critFifteen critFifteenDeriv
  convert (((((hasDerivAt_pow 30 r).const_mul (196 : ℝ)).sub
    ((hasDerivAt_pow 29 r).const_mul (225 : ℝ))).sub
    ((hasDerivAt_pow 15 r).const_mul (116 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (900 : ℝ))) |>.add_const 784 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFifteen : StrictMonoOn critFifteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (6 / 5 : ℝ))
  · intro r _
    exact (hasDerivAt_critFifteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFifteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 6 / 5 ≤ r := interior_subset hr
    exact critFifteenDeriv_pos_of_six_fifths_le hr'


noncomputable def maximizerLowerFifteen : ℝ := 1200997512551250087 / 1000000000000000000
noncomputable def maximizerUpperFifteen : ℝ := 1200997512551250088 / 1000000000000000000

lemma maximizerFifteen_interval_width :
    maximizerUpperFifteen - maximizerLowerFifteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperFifteen, maximizerLowerFifteen]

lemma critFifteen_lower_neg : critFifteen maximizerLowerFifteen < 0 := by
  norm_num [critFifteen, maximizerLowerFifteen]

lemma critFifteen_upper_pos : 0 < critFifteen maximizerUpperFifteen := by
  norm_num [critFifteen, maximizerUpperFifteen]

lemma exists_critFifteen_root :
    ∃ r ∈ Ioo maximizerLowerFifteen maximizerUpperFifteen, critFifteen r = 0 := by
  have hcont : ContinuousOn critFifteen
      (Icc maximizerLowerFifteen maximizerUpperFifteen) := by
    unfold critFifteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFifteen maximizerLowerFifteen)
      (critFifteen maximizerUpperFifteen) := by
    constructor
    · exact critFifteen_lower_neg.le
    · exact critFifteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFifteen, maximizerUpperFifteen] :
      maximizerLowerFifteen ≤ maximizerUpperFifteen) hcont hzero
  have hrlow : r ≠ maximizerLowerFifteen := by
    intro h
    subst r
    exact (ne_of_lt critFifteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFifteen := by
    intro h
    subst r
    exact (ne_of_gt critFifteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFifteen_neg_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFifteen r₀ = 0) : critFifteen r < 0 := by
  have hlt := strictMonoOn_critFifteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFifteen_pos_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFifteen r₀ = 0) : 0 < critFifteen r := by
  have hlt := strictMonoOn_critFifteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFifteen_Ici : ContinuousOn fFifteen (Set.Ici (6 / 5 : ℝ)) := by
  intro r hr
  change 6 / 5 ≤ r at hr
  exact (hasDerivAt_fFifteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFifteen_pos_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFifteen r₀ = 0) : 0 < deriv fFifteen r := by
  rw [(hasDerivAt_fFifteen (by linarith : 0 < r)).deriv]
  have hcrit := critFifteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 13 * critFifteen r := by
    have hpos : 0 < (4 * r ^ 13) * (-critFifteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFifteen_neg_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFifteen r₀ = 0) : deriv fFifteen r < 0 := by
  rw [(hasDerivAt_fFifteen (by linarith : 0 < r)).deriv]
  have hcrit := critFifteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 13 * critFifteen r < 0 := by
    have hpos : 0 < (4 * r ^ 13) * critFifteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFifteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFifteen maximizerUpperFifteen,
      critFifteen r₀ = 0 ∧
      IsMaxOn fFifteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fFifteen r < fFifteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFifteen_root
  have hr₀2 : 6 / 5 ≤ r₀ := by
    have hlow : 6 / 5 ≤ maximizerLowerFifteen := by
      norm_num [maximizerLowerFifteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFifteen (Icc (6 / 5 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (6 / 5 : ℝ) r₀)
    · exact continuousOn_fFifteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFifteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFifteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFifteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 6 / 5 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFifteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (6 / 5 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFifteenNum (r : ℝ) : ℝ :=
  29 * r ^ 15 + 870 * r - 812

noncomputable def criticalValueFifteenDen (r : ℝ) : ℝ :=
  29 * r ^ 15 + 30 * r + 28

noncomputable def criticalValueFifteen (r : ℝ) : ℝ :=
  criticalValueFifteenNum r / criticalValueFifteenDen r

lemma criticalValueFifteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFifteenDen r := by
  unfold criticalValueFifteenDen
  positivity

lemma fFifteen_eq_criticalValueFifteen_of_critFifteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFifteen r = 0) : fFifteen r = criticalValueFifteen r := by
  have hD : 0 < fFifteenDen r := fFifteenDen_pos hr
  have hB : 0 < criticalValueFifteenDen r := criticalValueFifteenDen_pos hr.le
  change fFifteenNum r / fFifteenDen r = criticalValueFifteenNum r / criticalValueFifteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFifteenNum r * criticalValueFifteenDen r -
      criticalValueFifteenNum r * fFifteenDen r = 4 * critFifteen r := by
    unfold fFifteenNum fFifteenDen criticalValueFifteenNum criticalValueFifteenDen critFifteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFifteenNum (r : ℝ) :
    HasDerivAt criticalValueFifteenNum (435 * r ^ 14 + 870) r := by
  unfold criticalValueFifteenNum
  convert (((hasDerivAt_pow 15 r).const_mul (29 : ℝ)).add
    ((hasDerivAt_id r).const_mul (870 : ℝ))) |>.sub_const 812 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFifteenDen (r : ℝ) :
    HasDerivAt criticalValueFifteenDen (435 * r ^ 14 + 30) r := by
  unfold criticalValueFifteenDen
  convert (((hasDerivAt_pow 15 r).const_mul (29 : ℝ)).add
    ((hasDerivAt_id r).const_mul (30 : ℝ))) |>.add_const 28 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFifteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFifteen
      (24360 * (-14 * r ^ 15 + 15 * r ^ 14 + 2) / (criticalValueFifteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFifteenNum (435 * r ^ 14 + 870) r :=
    hasDerivAt_criticalValueFifteenNum r
  have hD : HasDerivAt criticalValueFifteenDen (435 * r ^ 14 + 30) r :=
    hasDerivAt_criticalValueFifteenDen r
  have hne : criticalValueFifteenDen r ≠ 0 := (criticalValueFifteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFifteen
  refine h.congr_deriv ?_
  have hB : 0 < 29 * r ^ 15 + 30 * r + 28 := by positivity
  unfold criticalValueFifteenNum criticalValueFifteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFifteen :
    StrictAntiOn criticalValueFifteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (6 / 5 : ℝ))
  · intro r hr
    change 6 / 5 ≤ r at hr
    exact (hasDerivAt_criticalValueFifteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 6 / 5 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFifteen hr0).deriv]
    have hnum : 24360 * (-14 * r ^ 15 + 15 * r ^ 14 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fifteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFifteenDen_pos hr0))


noncomputable def maximumLowerFifteen : ℝ := 1326928226642520 / 1000000000000000
noncomputable def maximumUpperFifteen : ℝ := 1326928226642521 / 1000000000000000
noncomputable def fifteenWitnessValue : ℝ := maximumLowerFifteen
noncomputable def fifteenCap : ℝ := maximumUpperFifteen
noncomputable def fifteenPos : ℝ := (fifteenCap + 1) / 2

lemma maximumLowerFifteen_le_criticalValueFifteen_upper :
    maximumLowerFifteen ≤ criticalValueFifteen maximizerUpperFifteen := by
  norm_num [maximumLowerFifteen, criticalValueFifteen, criticalValueFifteenNum,
    criticalValueFifteenDen, maximizerUpperFifteen]

lemma criticalValueFifteen_lower_le_maximumUpperFifteen :
    criticalValueFifteen maximizerLowerFifteen ≤ maximumUpperFifteen := by
  norm_num [maximumUpperFifteen, criticalValueFifteen, criticalValueFifteenNum,
    criticalValueFifteenDen, maximizerLowerFifteen]

lemma fFifteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFifteen maximizerUpperFifteen)
    (hroot : critFifteen r₀ = 0) :
    maximumLowerFifteen ≤ fFifteen r₀ ∧ fFifteen r₀ ≤ maximumUpperFifteen := by
  have hLdom : 6 / 5 ≤ maximizerLowerFifteen := by
    norm_num [maximizerLowerFifteen]
  have hUdom : 6 / 5 ≤ maximizerUpperFifteen := by
    norm_num [maximizerUpperFifteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFifteen_eq_criticalValueFifteen_of_critFifteen_eq_zero hrpos hroot
  have hlower : criticalValueFifteen maximizerUpperFifteen ≤ fFifteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFifteen hrdom hUdom hr₀.2).le
  have hupper : fFifteen r₀ ≤ criticalValueFifteen maximizerLowerFifteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueFifteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFifteen_le_criticalValueFifteen_upper.trans hlower,
    hupper.trans criticalValueFifteen_lower_le_maximumUpperFifteen⟩

theorem exists_twoLevelFifteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFifteen maximizerUpperFifteen,
      critFifteen r₀ = 0 ∧
      IsMaxOn fFifteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fFifteen r < fFifteen r₀) ∧
      maximumLowerFifteen ≤ fFifteen r₀ ∧ fFifteen r₀ ≤ maximumUpperFifteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFifteen_unique_maximizer
  have hbounds := fFifteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFifteen_value_width :
    maximumUpperFifteen - maximumLowerFifteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperFifteen, maximumLowerFifteen]

lemma fFifteen_le_sharpMenuConstant {r : ℝ} (hr : 6 / 5 ≤ r) :
    fFifteen r ≤ sharpMenuConstant 3 15 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 15) (c := fFifteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fifteen_twoLevel_of_six_fifths_le hr)

lemma maximumLowerFifteen_le_sharpMenuConstant :
    maximumLowerFifteen ≤ sharpMenuConstant 3 15 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFifteen_root
  have hLdom : 6 / 5 ≤ maximizerLowerFifteen := by
    norm_num [maximizerLowerFifteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFifteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fFifteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFifteenM8

namespace SafeAgents.Rough.Cap4.ThreeActionFifteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58173/50000`. Every coefficient after shifting by `5/6` is nonnegative. -/
lemma capNormFifteen_le_complementCap {t : ℝ} (ht : 5 / 6 ≤ t) :
    capNormFifteen t ≤ 58173 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₅ : 0 < 1 + 2 * t ^ 15 := by positivity
  have h₁₄ : 0 < 1 + 2 * t ^ 14 := by positivity
  have hg : capNormFifteen t =
      (1 + 30 * t ^ 14 - 28 * t ^ 15) /
        ((1 + 2 * t ^ 15) * (1 + 2 * t ^ 14)) := by
    unfold capNormFifteen
    field_simp [h₁₅.ne', h₁₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₅ h₁₄)]
  have hu : 0 ≤ t - 5 / 6 := by linarith
  have hcert : (58173 / 50000 : ℝ) *
        ((1 + 2 * t ^ 15) * (1 + 2 * t ^ 14)) -
        (1 + 30 * t ^ 14 - 28 * t ^ 15) =
        (1269101734217308670059/153523555361620387430400000 : ℝ) * (t - 5 / 6) ^ 0 +
        (323796063704877734375/8187922952619753996288 : ℝ) * (t - 5 / 6) ^ 1 +
        (19743441714708428828125/682326912718312833024 : ℝ) * (t - 5 / 6) ^ 2 +
        (4302005738616565765625/12635683568857645056 : ℝ) * (t - 5 / 6) ^ 3 +
        (9503245219494846990625/4211894522952548352 : ℝ) * (t - 5 / 6) ^ 4 +
        (7668084251721826830625/701982420492091392 : ℝ) * (t - 5 / 6) ^ 5 +
        (1271177339759273526125/29249267520503808 : ℝ) * (t - 5 / 6) ^ 6 +
        (733443413996763508025/4874877920083968 : ℝ) * (t - 5 / 6) ^ 7 +
        (1497636905393679820055/3249918613389312 : ℝ) * (t - 5 / 6) ^ 8 +
        (2021936635386198127597/1624959306694656 : ℝ) * (t - 5 / 6) ^ 9 +
        (1991249985878581240813/677066377789440 : ℝ) * (t - 5 / 6) ^ 10 +
        (3420226864104367594277/564221981491200 : ℝ) * (t - 5 / 6) ^ 11 +
        (3414206951072945908517/313456656384000 : ℝ) * (t - 5 / 6) ^ 12 +
        (4462669051903909859593/261213880320000 : ℝ) * (t - 5 / 6) ^ 13 +
        (637463240928196976239/27209779200000 : ℝ) * (t - 5 / 6) ^ 14 +
        (127490873340792341219/4534963200000 : ℝ) * (t - 5 / 6) ^ 15 +
        (57115849642578125/1934917632 : ℝ) * (t - 5 / 6) ^ 16 +
        (8735365239453125/322486272 : ℝ) * (t - 5 / 6) ^ 17 +
        (1747073047890625/80621568 : ℝ) * (t - 5 / 6) ^ 18 +
        (202292668703125/13436928 : ℝ) * (t - 5 / 6) ^ 19 +
        (40458533740625/4478976 : ℝ) * (t - 5 / 6) ^ 20 +
        (1155958106875/248832 : ℝ) * (t - 5 / 6) ^ 21 +
        (21017420125/10368 : ℝ) * (t - 5 / 6) ^ 22 +
        (1279321225/1728 : ℝ) * (t - 5 / 6) ^ 23 +
        (255864245/1152 : ℝ) * (t - 5 / 6) ^ 24 +
        (51172849/960 : ℝ) * (t - 5 / 6) ^ 25 +
        (3936373/400 : ℝ) * (t - 5 / 6) ^ 26 +
        (3936373/3000 : ℝ) * (t - 5 / 6) ^ 27 +
        (562339/5000 : ℝ) * (t - 5 / 6) ^ 28 +
        (58173/12500 : ℝ) * (t - 5 / 6) ^ 29 := by
    ring
  have hpoly : 0 ≤ (58173 / 50000 : ℝ) *
      ((1 + 2 * t ^ 15) * (1 + 2 * t ^ 14)) -
      (1 + 30 * t ^ 14 - 28 * t ^ 15) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_fifteenPos : 1 ≤ fifteenPos := by
  norm_num [fifteenPos, fifteenCap, maximumUpperFifteen]

lemma complementCap_le_fifteenPos : 58173 / 50000 ≤ fifteenPos := by
  norm_num [fifteenPos, fifteenCap, maximumUpperFifteen]

lemma one_add_negFifteen_le_fifteenPos : 1 + 17 / 125 ≤ fifteenPos := by
  norm_num [fifteenPos, fifteenCap, maximumUpperFifteen]

lemma capNormFifteen_le_fifteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFifteen t ≤ fifteenPos := by
  by_cases hsmall : t ≤ 5 / 6
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFifteen 0 = 1 := by norm_num [capNormFifteen]
      rw [h0]
      exact one_le_fifteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFifteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (6 / 5 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFifteen (1 / t) ≤ fFifteen r₀ := hmax hmem
      rw [fFifteen_inv_eq_capNormFifteen htpos] at hle
      have hup' : fFifteen r₀ ≤ fifteenCap := by simpa [fifteenCap] using hup
      dsimp [fifteenPos]
      linarith
  · have hlarge : 5 / 6 ≤ t := le_of_not_ge hsmall
    exact (capNormFifteen_le_complementCap hlarge).trans complementCap_le_fifteenPos


lemma power_mean_fifteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 14 + v ^ 14) ^ 15 ≤ 2 * (u ^ 15 + v ^ 15) ^ 14 := by
  have hfactor : 2 * (u ^ 15 + v ^ 15) ^ 14 - (u ^ 14 + v ^ 14) ^ 15 =
      (u - v) ^ 2 * (
        1 * u ^ 208 +
        2 * u ^ 207 * v ^ 1 +
        3 * u ^ 206 * v ^ 2 +
        4 * u ^ 205 * v ^ 3 +
        5 * u ^ 204 * v ^ 4 +
        6 * u ^ 203 * v ^ 5 +
        7 * u ^ 202 * v ^ 6 +
        8 * u ^ 201 * v ^ 7 +
        9 * u ^ 200 * v ^ 8 +
        10 * u ^ 199 * v ^ 9 +
        11 * u ^ 198 * v ^ 10 +
        12 * u ^ 197 * v ^ 11 +
        13 * u ^ 196 * v ^ 12 +
        14 * u ^ 195 * v ^ 13 +
        14 * u ^ 193 * v ^ 15 +
        28 * u ^ 192 * v ^ 16 +
        42 * u ^ 191 * v ^ 17 +
        56 * u ^ 190 * v ^ 18 +
        70 * u ^ 189 * v ^ 19 +
        84 * u ^ 188 * v ^ 20 +
        98 * u ^ 187 * v ^ 21 +
        112 * u ^ 186 * v ^ 22 +
        126 * u ^ 185 * v ^ 23 +
        140 * u ^ 184 * v ^ 24 +
        154 * u ^ 183 * v ^ 25 +
        168 * u ^ 182 * v ^ 26 +
        182 * u ^ 181 * v ^ 27 +
        91 * u ^ 180 * v ^ 28 +
        91 * u ^ 178 * v ^ 30 +
        182 * u ^ 177 * v ^ 31 +
        273 * u ^ 176 * v ^ 32 +
        364 * u ^ 175 * v ^ 33 +
        455 * u ^ 174 * v ^ 34 +
        546 * u ^ 173 * v ^ 35 +
        637 * u ^ 172 * v ^ 36 +
        728 * u ^ 171 * v ^ 37 +
        819 * u ^ 170 * v ^ 38 +
        910 * u ^ 169 * v ^ 39 +
        1001 * u ^ 168 * v ^ 40 +
        1092 * u ^ 167 * v ^ 41 +
        728 * u ^ 166 * v ^ 42 +
        364 * u ^ 165 * v ^ 43 +
        364 * u ^ 163 * v ^ 45 +
        728 * u ^ 162 * v ^ 46 +
        1092 * u ^ 161 * v ^ 47 +
        1456 * u ^ 160 * v ^ 48 +
        1820 * u ^ 159 * v ^ 49 +
        2184 * u ^ 158 * v ^ 50 +
        2548 * u ^ 157 * v ^ 51 +
        2912 * u ^ 156 * v ^ 52 +
        3276 * u ^ 155 * v ^ 53 +
        3640 * u ^ 154 * v ^ 54 +
        4004 * u ^ 153 * v ^ 55 +
        3003 * u ^ 152 * v ^ 56 +
        2002 * u ^ 151 * v ^ 57 +
        1001 * u ^ 150 * v ^ 58 +
        1001 * u ^ 148 * v ^ 60 +
        2002 * u ^ 147 * v ^ 61 +
        3003 * u ^ 146 * v ^ 62 +
        4004 * u ^ 145 * v ^ 63 +
        5005 * u ^ 144 * v ^ 64 +
        6006 * u ^ 143 * v ^ 65 +
        7007 * u ^ 142 * v ^ 66 +
        8008 * u ^ 141 * v ^ 67 +
        9009 * u ^ 140 * v ^ 68 +
        10010 * u ^ 139 * v ^ 69 +
        8008 * u ^ 138 * v ^ 70 +
        6006 * u ^ 137 * v ^ 71 +
        4004 * u ^ 136 * v ^ 72 +
        2002 * u ^ 135 * v ^ 73 +
        2002 * u ^ 133 * v ^ 75 +
        4004 * u ^ 132 * v ^ 76 +
        6006 * u ^ 131 * v ^ 77 +
        8008 * u ^ 130 * v ^ 78 +
        10010 * u ^ 129 * v ^ 79 +
        12012 * u ^ 128 * v ^ 80 +
        14014 * u ^ 127 * v ^ 81 +
        16016 * u ^ 126 * v ^ 82 +
        18018 * u ^ 125 * v ^ 83 +
        15015 * u ^ 124 * v ^ 84 +
        12012 * u ^ 123 * v ^ 85 +
        9009 * u ^ 122 * v ^ 86 +
        6006 * u ^ 121 * v ^ 87 +
        3003 * u ^ 120 * v ^ 88 +
        3003 * u ^ 118 * v ^ 90 +
        6006 * u ^ 117 * v ^ 91 +
        9009 * u ^ 116 * v ^ 92 +
        12012 * u ^ 115 * v ^ 93 +
        15015 * u ^ 114 * v ^ 94 +
        18018 * u ^ 113 * v ^ 95 +
        21021 * u ^ 112 * v ^ 96 +
        24024 * u ^ 111 * v ^ 97 +
        20592 * u ^ 110 * v ^ 98 +
        17160 * u ^ 109 * v ^ 99 +
        13728 * u ^ 108 * v ^ 100 +
        10296 * u ^ 107 * v ^ 101 +
        6864 * u ^ 106 * v ^ 102 +
        3432 * u ^ 105 * v ^ 103 +
        3432 * u ^ 103 * v ^ 105 +
        6864 * u ^ 102 * v ^ 106 +
        10296 * u ^ 101 * v ^ 107 +
        13728 * u ^ 100 * v ^ 108 +
        17160 * u ^ 99 * v ^ 109 +
        20592 * u ^ 98 * v ^ 110 +
        24024 * u ^ 97 * v ^ 111 +
        21021 * u ^ 96 * v ^ 112 +
        18018 * u ^ 95 * v ^ 113 +
        15015 * u ^ 94 * v ^ 114 +
        12012 * u ^ 93 * v ^ 115 +
        9009 * u ^ 92 * v ^ 116 +
        6006 * u ^ 91 * v ^ 117 +
        3003 * u ^ 90 * v ^ 118 +
        3003 * u ^ 88 * v ^ 120 +
        6006 * u ^ 87 * v ^ 121 +
        9009 * u ^ 86 * v ^ 122 +
        12012 * u ^ 85 * v ^ 123 +
        15015 * u ^ 84 * v ^ 124 +
        18018 * u ^ 83 * v ^ 125 +
        16016 * u ^ 82 * v ^ 126 +
        14014 * u ^ 81 * v ^ 127 +
        12012 * u ^ 80 * v ^ 128 +
        10010 * u ^ 79 * v ^ 129 +
        8008 * u ^ 78 * v ^ 130 +
        6006 * u ^ 77 * v ^ 131 +
        4004 * u ^ 76 * v ^ 132 +
        2002 * u ^ 75 * v ^ 133 +
        2002 * u ^ 73 * v ^ 135 +
        4004 * u ^ 72 * v ^ 136 +
        6006 * u ^ 71 * v ^ 137 +
        8008 * u ^ 70 * v ^ 138 +
        10010 * u ^ 69 * v ^ 139 +
        9009 * u ^ 68 * v ^ 140 +
        8008 * u ^ 67 * v ^ 141 +
        7007 * u ^ 66 * v ^ 142 +
        6006 * u ^ 65 * v ^ 143 +
        5005 * u ^ 64 * v ^ 144 +
        4004 * u ^ 63 * v ^ 145 +
        3003 * u ^ 62 * v ^ 146 +
        2002 * u ^ 61 * v ^ 147 +
        1001 * u ^ 60 * v ^ 148 +
        1001 * u ^ 58 * v ^ 150 +
        2002 * u ^ 57 * v ^ 151 +
        3003 * u ^ 56 * v ^ 152 +
        4004 * u ^ 55 * v ^ 153 +
        3640 * u ^ 54 * v ^ 154 +
        3276 * u ^ 53 * v ^ 155 +
        2912 * u ^ 52 * v ^ 156 +
        2548 * u ^ 51 * v ^ 157 +
        2184 * u ^ 50 * v ^ 158 +
        1820 * u ^ 49 * v ^ 159 +
        1456 * u ^ 48 * v ^ 160 +
        1092 * u ^ 47 * v ^ 161 +
        728 * u ^ 46 * v ^ 162 +
        364 * u ^ 45 * v ^ 163 +
        364 * u ^ 43 * v ^ 165 +
        728 * u ^ 42 * v ^ 166 +
        1092 * u ^ 41 * v ^ 167 +
        1001 * u ^ 40 * v ^ 168 +
        910 * u ^ 39 * v ^ 169 +
        819 * u ^ 38 * v ^ 170 +
        728 * u ^ 37 * v ^ 171 +
        637 * u ^ 36 * v ^ 172 +
        546 * u ^ 35 * v ^ 173 +
        455 * u ^ 34 * v ^ 174 +
        364 * u ^ 33 * v ^ 175 +
        273 * u ^ 32 * v ^ 176 +
        182 * u ^ 31 * v ^ 177 +
        91 * u ^ 30 * v ^ 178 +
        91 * u ^ 28 * v ^ 180 +
        182 * u ^ 27 * v ^ 181 +
        168 * u ^ 26 * v ^ 182 +
        154 * u ^ 25 * v ^ 183 +
        140 * u ^ 24 * v ^ 184 +
        126 * u ^ 23 * v ^ 185 +
        112 * u ^ 22 * v ^ 186 +
        98 * u ^ 21 * v ^ 187 +
        84 * u ^ 20 * v ^ 188 +
        70 * u ^ 19 * v ^ 189 +
        56 * u ^ 18 * v ^ 190 +
        42 * u ^ 17 * v ^ 191 +
        28 * u ^ 16 * v ^ 192 +
        14 * u ^ 15 * v ^ 193 +
        14 * u ^ 13 * v ^ 195 +
        13 * u ^ 12 * v ^ 196 +
        12 * u ^ 11 * v ^ 197 +
        11 * u ^ 10 * v ^ 198 +
        10 * u ^ 9 * v ^ 199 +
        9 * u ^ 8 * v ^ 200 +
        8 * u ^ 7 * v ^ 201 +
        7 * u ^ 6 * v ^ 202 +
        6 * u ^ 5 * v ^ 203 +
        5 * u ^ 4 * v ^ 204 +
        4 * u ^ 3 * v ^ 205 +
        3 * u ^ 2 * v ^ 206 +
        2 * u ^ 1 * v ^ 207 +
        1 * v ^ 208) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 15 + v ^ 15) ^ 14 - (u ^ 14 + v ^ 14) ^ 15 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fifteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 15 q a =
      15 / (∑ b ∈ t, (q a / q b) ^ 15) -
        14 / (∑ b ∈ t, (q a / q b) ^ 14) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-14 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-15 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 14 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 15 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-14 : ℝ) = ((q b) ^ 14)⁻¹ := by
    rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-15 : ℝ) = ((q b) ^ 15)⁻¹ := by
    rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 14) =
      q a ^ 14 * ∑ b ∈ t, q b ^ (-14 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 14) = ∑ b ∈ t, q a ^ 14 * ((q b) ^ 14)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 14 * ∑ b ∈ t, ((q b) ^ 14)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 14 * ∑ b ∈ t, q b ^ (-14 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 15) =
      q a ^ 15 * ∑ b ∈ t, q b ^ (-15 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 15) = ∑ b ∈ t, q a ^ 15 * ((q b) ^ 15)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 15 * ∑ b ∈ t, ((q b) ^ 15)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 15 * ∑ b ∈ t, q b ^ (-15 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fifteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_fifteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 15 q a =
      15 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15) -
        14 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 14) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 14) =
          (q a / q a) ^ 14 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 14) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 15) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 15) =
          (q a / q a) ^ 15 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 15) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fifteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fifteen coefficient on at most three actions is at most
`fifteenPos`. -/
lemma menuCoeff_fifteen_le_fifteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 15 q a ≤ fifteenPos := by
  classical
  rw [menuCoeff_fifteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFifteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 14) (c := fifteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fifteen_two hu hv)
      (fun u hu => by simpa [capNormFifteen] using capNormFifteen_le_fifteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFifteenM8

namespace SafeAgents.Rough.Cap4.ThreeActionFifteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_fourteen_div_sum_neg_fifteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-14 : ℝ)) / (∑ a ∈ t, q a ^ (-15 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-15 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-15 : ℝ) ≤ q a ^ (-14 : ℝ) := by
    intro a ha
    rw [show (-14 : ℝ) = 1 + (-15) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fifteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 15 q a =
      (q a ^ (-15 : ℝ) / (∑ b ∈ t, q b ^ (-15 : ℝ))) *
        (15 - 14 * q a / ((∑ b ∈ t, q b ^ (-14 : ℝ)) /
          (∑ b ∈ t, q b ^ (-15 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-14 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-15 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-14 : ℝ) = q a * q a ^ (-15 : ℝ) := by
    rw [show (-14 : ℝ) = 1 + (-15) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 225/196`. -/
lemma rpow_neg_fifteen_mul_le {x : ℝ} (hx : 15 / 14 ≤ x) :
    x ^ (-15 : ℝ) * (14 * x - 15) ≤ (14 / 15) ^ 29 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-15 : ℝ) = (x ^ (15 : ℕ))⁻¹ := by
    rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (15 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (14 / 15 : ℝ) ^ 29 * x ^ 15 - (14 * x - 15) =
      ((196 * x - 225) ^ 2 * (
        (44998795805848373114515226624 : ℝ) * x ^ 13 +
        (103313561799141672966999244800 : ℝ) * x ^ 12 +
        (177899628098011809318174720000 : ℝ) * x ^ 11 +
        (272295349129609912221696000000 : ℝ) * x ^ 10 +
        (390729933381136672512000000000 : ℝ) * x ^ 9 +
        (538250418433198477440000000000 : ℝ) * x ^ 8 +
        (720871096115890818000000000000 : ℝ) * x ^ 7 +
        (945749251463996700000000000000 : ℝ) * x ^ 6 +
        (1221391731004204921875000000000 : ℝ) * x ^ 5 +
        (1557897616076791992187500000000 : ℝ) * x ^ 4 +
        (1967243163158193969726562500000 : ℝ) * x ^ 3 +
        (2463616206181411743164062500000 : ℝ) * x ^ 2 +
        (3063808419677138328552246093750 : ℝ) * x ^ 1 +
        (3787675244106352329254150390625 : ℝ) * x ^ 0) /
        12783403948858939111232757568359375) := by
    ring_nf
  have hnonneg : 0 ≤ (14 / 15 : ℝ) ^ 29 * x ^ 15 - (14 * x - 15) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_fifteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 15 q a ≤ (14 / 15) ^ 29 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-14 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-15 : ℝ)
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
    exact min_le_sum_neg_fourteen_div_sum_neg_fifteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-15 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 15 q a =
      (q a ^ (-15 : ℝ) / Z₁₁) * (15 - 14 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fifteen_eq_ratio ht hq ha
  have hM : 0 ≤ (14 / 15 : ℝ) ^ 29 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 15 q a
  · linarith
  have hcneg : menuCoeff t 15 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-15 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 15 - 14 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-15 : ℝ) / Z₁₁) * (15 - 14 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (15 : ℝ) / 14 < q a / μ := by
    have h1 : 15 < (14 * q a) / μ := by linarith [hbracket]
    have h2 : 15 * μ < 14 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 15 / 14 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-15 : ℝ) = q a₀ ^ (-15 : ℝ) * x ^ (-15 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-15 : ℝ) / Z₁₁ ≤ x ^ (-15 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-15 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 14 * q a / q a₀ - 15 = 14 * x - 15 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-15 : ℝ) / Z₁₁) * (15 - 14 * q a / μ)) =
        (q a ^ (-15 : ℝ) / Z₁₁) * (14 * q a / μ - 15) := by ring
    _ ≤ (q a ^ (-15 : ℝ) / Z₁₁) * (14 * q a / q a₀ - 15) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 14 * q a / μ = 14 * (q a / μ) := by ring
      have h2q0 : 14 * q a / q a₀ = 14 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-15 : ℝ) / Z₁₁) * (14 * x - 15) := by rw [hfactor]
    _ ≤ x ^ (-15 : ℝ) * (14 * x - 15) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (14 / 15) ^ 29 := rpow_neg_fifteen_mul_le hx

lemma neg_fifteen_constant_le_17_125 : (14 / 15 : ℝ) ^ 29 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fifteen_le_fifteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 15 q a|) ≤ fifteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fifteenPos - 1 = fifteenCap := by
    dsimp [fifteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 15 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fifteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fifteen_le_fifteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fifteen_le ht hq ha₀ hmin ha).trans
      neg_fifteen_constant_le_17_125)
    one_le_fifteenPos one_add_negFifteen_le_fifteenPos

lemma menuMeanBound_fin_three_fifteen_fifteenCap :
    MenuMeanBound (Fin 3) 3 15 fifteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fifteen_le_fifteenCap ht hcard hq

lemma universalMenuBound_three_fifteen_fifteenCap :
    UniversalMenuBound 3 15 fifteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fifteen_le_fifteenCap ht hcard hq

lemma sharpMenuConstant_three_fifteen_le_fifteenCap :
    sharpMenuConstant 3 15 ≤ fifteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fifteen_fifteenCap

noncomputable def fifteenRationalWitnessValue : ℝ := fFifteen maximizerUpperFifteen

lemma sum_abs_menuCoeff_fifteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 15
      (witnessQ maximizerUpperFifteen) a|) = fifteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fifteen_twoLevel_of_six_fifths_le
    (by norm_num [maximizerUpperFifteen] : 6 / 5 ≤ maximizerUpperFifteen)]
  rfl

lemma fifteenRationalWitnessValue_le_sharpMenuConstant :
    fifteenRationalWitnessValue ≤ sharpMenuConstant 3 15 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 15) (c := fifteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFifteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFifteen]) i)
    sum_abs_menuCoeff_fifteen_twoLevel_maximizerUpper

lemma fifteenWitnessValue_le_fifteenRationalWitnessValue :
    fifteenWitnessValue ≤ fifteenRationalWitnessValue := by
  norm_num [fifteenWitnessValue, maximumLowerFifteen, fifteenRationalWitnessValue,
    fFifteen, fFifteenNum, fFifteenDen, maximizerUpperFifteen]

lemma fifteenWitnessValue_le_sharpMenuConstant :
    fifteenWitnessValue ≤ sharpMenuConstant 3 15 :=
  fifteenWitnessValue_le_fifteenRationalWitnessValue.trans
    fifteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fifteen_bracket_fifteenCap :
    fifteenWitnessValue ≤ sharpMenuConstant 3 15 ∧
      sharpMenuConstant 3 15 ≤ fifteenCap :=
  ⟨fifteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fifteen_le_fifteenCap⟩

lemma fifteenCap_bracket_width :
    fifteenCap - fifteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [fifteenCap, fifteenWitnessValue, maximumUpperFifteen, maximumLowerFifteen]

lemma fifteenCap_eq_explicit : fifteenCap = 1326928226642521 / 1000000000000000 := by
  rfl

lemma fifteenPos_eq_explicit : fifteenPos = 2326928226642521 / 2000000000000000 := by
  norm_num [fifteenPos, fifteenCap, maximumUpperFifteen]

lemma fifteenCap_lt_four_thirds : fifteenCap < 4 / 3 := by
  norm_num [fifteenCap, maximumUpperFifteen]

lemma sharpMenuConstant_three_fifteen_lt_four_thirds :
    sharpMenuConstant 3 15 < 4 / 3 :=
  sharpMenuConstant_three_fifteen_le_fifteenCap.trans_lt fifteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fifteen_explicit :
    MenuMeanBound (Fin 3) 3 15 (1326928226642521 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fifteen_le_fifteenCap (A := Fin 3) ht hcard hq
  norm_num [fifteenCap, maximumUpperFifteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fifteen_bracket_explicit :
    (1326928226642520 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 15 ∧
      sharpMenuConstant 3 15 ≤ 1326928226642521 / 1000000000000000 := by
  simpa only [fifteenWitnessValue, fifteenCap, maximumLowerFifteen, maximumUpperFifteen] using
    sharpMenuConstant_three_fifteen_bracket_fifteenCap

end SafeAgents.Rough.Cap4.ThreeActionFifteenM8

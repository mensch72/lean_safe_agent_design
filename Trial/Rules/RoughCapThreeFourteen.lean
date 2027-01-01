import Trial.Rules.RoughCapThreeThirteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fourteen: exact two-level scalar classification

The exponent-fourteen maximizer lies in `[6/5, 3/2)`, so the classified domain is
`[6/5, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFourteenM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFourteenNum (r : ℝ) : ℝ :=
  r ^ 27 + 54 * r ^ 14 - 54 * r ^ 13 - 4

noncomputable def fFourteenDen (r : ℝ) : ℝ := (r ^ 14 + 2) * (r ^ 13 + 2)

noncomputable def fFourteen (r : ℝ) : ℝ := fFourteenNum r / fFourteenDen r

noncomputable def critFourteen (r : ℝ) : ℝ :=
  169 * r ^ 28 - 196 * r ^ 27 - 108 * r ^ 14 - 784 * r + 676

noncomputable def critFourteenDeriv (r : ℝ) : ℝ :=
  4732 * r ^ 27 - 5292 * r ^ 26 - 1512 * r ^ 13 - 784

noncomputable def capNormFourteen (t : ℝ) : ℝ :=
  14 / (1 + 2 * t ^ 14) - 13 / (1 + 2 * t ^ 13)

lemma menuCoeff_fourteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 14 (witnessQ r) a =
      if a = 0 then
        r ^ 13 * (r ^ 14 + 28 * r - 26) / ((r ^ 14 + 2) * (r ^ 13 + 2))
      else
        (-13 * r ^ 14 + 14 * r ^ 13 + 2) / ((r ^ 14 + 2) * (r ^ 13 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFourteenDeriv_pos_of_six_fifths_le {r : ℝ} (hr : 6 / 5 ≤ r) :
    0 < critFourteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h13 : (10 : ℝ) ≤ r ^ 13 :=
    (by norm_num : (10 : ℝ) ≤ (6 / 5 : ℝ) ^ 13).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 13)
  have hlin : (1932 / 5 : ℝ) ≤ 4732 * r - 5292 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 26)
  have hr26 : (10 : ℝ) * r ^ 13 ≤ r ^ 26 := by
    calc
      (10 : ℝ) * r ^ 13 ≤ r ^ 13 * r ^ 13 :=
        mul_le_mul_of_nonneg_right h13 (by positivity)
      _ = r ^ 26 := by ring
  have hrem : 1512 * r ^ 13 + 784 < (1932 / 5 : ℝ) * r ^ 26 := by
    have h784 : (784 : ℝ) ≤ 79 * r ^ 13 := by nlinarith [h13]
    have hr13pos : 0 < r ^ 13 := by positivity
    calc
      1512 * r ^ 13 + 784 ≤ 1512 * r ^ 13 + 79 * r ^ 13 := by linarith
      _ = 1591 * r ^ 13 := by ring
      _ < 3864 * r ^ 13 := by nlinarith
      _ = (1932 / 5 : ℝ) * (10 * r ^ 13) := by ring
      _ ≤ (1932 / 5 : ℝ) * r ^ 26 :=
        mul_le_mul_of_nonneg_left hr26 (by norm_num)
  have hidentity : (4732 * r - 5292) * r ^ 26 =
      4732 * r ^ 27 - 5292 * r ^ 26 := by ring
  unfold critFourteenDeriv
  linarith

lemma fourteen_negative_numerator_neg {r : ℝ} (hr : 6 / 5 ≤ r) :
    -13 * r ^ 14 + 14 * r ^ 13 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h13 : (10 : ℝ) ≤ r ^ 13 :=
    (by norm_num : (10 : ℝ) ≤ (6 / 5 : ℝ) ^ 13).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 13)
  have hlin : (8 / 5 : ℝ) ≤ 13 * r - 14 := by linarith
  have hprod : (10 : ℝ) * (8 / 5) ≤ r ^ 13 * (13 * r - 14) :=
    mul_le_mul h13 hlin (by norm_num) (by positivity)
  have hfactor : -13 * r ^ 14 + 14 * r ^ 13 + 2 =
      2 - r ^ 13 * (13 * r - 14) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fFourteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFourteenDen r := by
  unfold fFourteenDen
  positivity

lemma fFourteen_inv_eq_capNormFourteen {t : ℝ} (ht : 0 < t) :
    fFourteen (1 / t) = 2 * capNormFourteen t - 1 := by
  unfold fFourteen fFourteenNum fFourteenDen capNormFourteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 6/5`, the exponent-fourteen absolute coefficient sum is `fFourteen`. -/
lemma sum_abs_menuCoeff_fourteen_twoLevel_of_six_fifths_le {r : ℝ}
    (hr : 6 / 5 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 14
      (witnessQ r) a|) = fFourteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 14 + 2) * (r ^ 13 + 2) := by positivity
  have hc0num : 0 < r ^ 13 * (r ^ 14 + 28 * r - 26) := by
    apply mul_pos (pow_pos hrpos 13)
    nlinarith [pow_pos hrpos 14]
  have hc0 : 0 < r ^ 13 * (r ^ 14 + 28 * r - 26) /
      ((r ^ 14 + 2) * (r ^ 13 + 2)) := div_pos hc0num hD
  have hcrnum : -13 * r ^ 14 + 14 * r ^ 13 + 2 < 0 :=
    fourteen_negative_numerator_neg hr
  have hcr : (-(13 * r ^ 14) + 14 * r ^ 13 + 2) /
      ((r ^ 14 + 2) * (r ^ 13 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fourteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFourteen fFourteenNum fFourteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFourteenNum (r : ℝ) :
    HasDerivAt fFourteenNum (27 * r ^ 26 + 756 * r ^ 13 - 702 * r ^ 12) r := by
  unfold fFourteenNum
  convert (((hasDerivAt_pow 27 r).add ((hasDerivAt_pow 14 r).const_mul (54 : ℝ))).sub
    ((hasDerivAt_pow 13 r).const_mul (54 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFourteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFourteen
      (-4 * r ^ 12 * critFourteen r / ((r ^ 14 + 2) ^ 2 * (r ^ 13 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFourteenNum (27 * r ^ 26 + 756 * r ^ 13 - 702 * r ^ 12) r :=
    hasDerivAt_fFourteenNum r
  have hD : HasDerivAt fFourteenDen
      ((14 * r ^ 13) * (r ^ 13 + 2) + (r ^ 14 + 2) * (13 * r ^ 12)) r := by
    unfold fFourteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 14 + 2) (14 * r ^ 13) r := by
      simpa using (hasDerivAt_pow 14 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 13 + 2) (13 * r ^ 12) r := by
      simpa using (hasDerivAt_pow 13 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFourteenDen r ≠ 0 := (fFourteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFourteen
  refine h.congr_deriv ?_
  unfold critFourteen fFourteenNum fFourteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFourteen (r : ℝ) :
    HasDerivAt critFourteen (critFourteenDeriv r) r := by
  unfold critFourteen critFourteenDeriv
  convert (((((hasDerivAt_pow 28 r).const_mul (169 : ℝ)).sub
    ((hasDerivAt_pow 27 r).const_mul (196 : ℝ))).sub
    ((hasDerivAt_pow 14 r).const_mul (108 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (784 : ℝ))) |>.add_const 676 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFourteen : StrictMonoOn critFourteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (6 / 5 : ℝ))
  · intro r _
    exact (hasDerivAt_critFourteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFourteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 6 / 5 ≤ r := interior_subset hr
    exact critFourteenDeriv_pos_of_six_fifths_le hr'


noncomputable def maximizerLowerFourteen : ℝ := 1217416892454145353 / 1000000000000000000
noncomputable def maximizerUpperFourteen : ℝ := 1217416892454145354 / 1000000000000000000

lemma maximizerFourteen_interval_width :
    maximizerUpperFourteen - maximizerLowerFourteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperFourteen, maximizerLowerFourteen]

lemma critFourteen_lower_neg : critFourteen maximizerLowerFourteen < 0 := by
  norm_num [critFourteen, maximizerLowerFourteen]

lemma critFourteen_upper_pos : 0 < critFourteen maximizerUpperFourteen := by
  norm_num [critFourteen, maximizerUpperFourteen]

lemma exists_critFourteen_root :
    ∃ r ∈ Ioo maximizerLowerFourteen maximizerUpperFourteen, critFourteen r = 0 := by
  have hcont : ContinuousOn critFourteen
      (Icc maximizerLowerFourteen maximizerUpperFourteen) := by
    unfold critFourteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFourteen maximizerLowerFourteen)
      (critFourteen maximizerUpperFourteen) := by
    constructor
    · exact critFourteen_lower_neg.le
    · exact critFourteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFourteen, maximizerUpperFourteen] :
      maximizerLowerFourteen ≤ maximizerUpperFourteen) hcont hzero
  have hrlow : r ≠ maximizerLowerFourteen := by
    intro h
    subst r
    exact (ne_of_lt critFourteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFourteen := by
    intro h
    subst r
    exact (ne_of_gt critFourteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFourteen_neg_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFourteen r₀ = 0) : critFourteen r < 0 := by
  have hlt := strictMonoOn_critFourteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFourteen_pos_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFourteen r₀ = 0) : 0 < critFourteen r := by
  have hlt := strictMonoOn_critFourteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFourteen_Ici : ContinuousOn fFourteen (Set.Ici (6 / 5 : ℝ)) := by
  intro r hr
  change 6 / 5 ≤ r at hr
  exact (hasDerivAt_fFourteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFourteen_pos_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critFourteen r₀ = 0) : 0 < deriv fFourteen r := by
  rw [(hasDerivAt_fFourteen (by linarith : 0 < r)).deriv]
  have hcrit := critFourteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 12 * critFourteen r := by
    have hpos : 0 < (4 * r ^ 12) * (-critFourteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFourteen_neg_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critFourteen r₀ = 0) : deriv fFourteen r < 0 := by
  rw [(hasDerivAt_fFourteen (by linarith : 0 < r)).deriv]
  have hcrit := critFourteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 12 * critFourteen r < 0 := by
    have hpos : 0 < (4 * r ^ 12) * critFourteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFourteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFourteen maximizerUpperFourteen,
      critFourteen r₀ = 0 ∧
      IsMaxOn fFourteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fFourteen r < fFourteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFourteen_root
  have hr₀2 : 6 / 5 ≤ r₀ := by
    have hlow : 6 / 5 ≤ maximizerLowerFourteen := by
      norm_num [maximizerLowerFourteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFourteen (Icc (6 / 5 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (6 / 5 : ℝ) r₀)
    · exact continuousOn_fFourteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFourteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFourteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFourteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 6 / 5 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFourteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueFourteenNum (r : ℝ) : ℝ :=
  27 * r ^ 14 + 756 * r - 702

noncomputable def criticalValueFourteenDen (r : ℝ) : ℝ :=
  27 * r ^ 14 + 28 * r + 26

noncomputable def criticalValueFourteen (r : ℝ) : ℝ :=
  criticalValueFourteenNum r / criticalValueFourteenDen r

lemma criticalValueFourteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFourteenDen r := by
  unfold criticalValueFourteenDen
  positivity

lemma fFourteen_eq_criticalValueFourteen_of_critFourteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFourteen r = 0) : fFourteen r = criticalValueFourteen r := by
  have hD : 0 < fFourteenDen r := fFourteenDen_pos hr
  have hB : 0 < criticalValueFourteenDen r := criticalValueFourteenDen_pos hr.le
  change fFourteenNum r / fFourteenDen r = criticalValueFourteenNum r / criticalValueFourteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFourteenNum r * criticalValueFourteenDen r -
      criticalValueFourteenNum r * fFourteenDen r = 4 * critFourteen r := by
    unfold fFourteenNum fFourteenDen criticalValueFourteenNum criticalValueFourteenDen critFourteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFourteenNum (r : ℝ) :
    HasDerivAt criticalValueFourteenNum (378 * r ^ 13 + 756) r := by
  unfold criticalValueFourteenNum
  convert (((hasDerivAt_pow 14 r).const_mul (27 : ℝ)).add
    ((hasDerivAt_id r).const_mul (756 : ℝ))) |>.sub_const 702 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFourteenDen (r : ℝ) :
    HasDerivAt criticalValueFourteenDen (378 * r ^ 13 + 28) r := by
  unfold criticalValueFourteenDen
  convert (((hasDerivAt_pow 14 r).const_mul (27 : ℝ)).add
    ((hasDerivAt_id r).const_mul (28 : ℝ))) |>.add_const 26 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFourteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFourteen
      (19656 * (-13 * r ^ 14 + 14 * r ^ 13 + 2) / (criticalValueFourteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFourteenNum (378 * r ^ 13 + 756) r :=
    hasDerivAt_criticalValueFourteenNum r
  have hD : HasDerivAt criticalValueFourteenDen (378 * r ^ 13 + 28) r :=
    hasDerivAt_criticalValueFourteenDen r
  have hne : criticalValueFourteenDen r ≠ 0 := (criticalValueFourteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFourteen
  refine h.congr_deriv ?_
  have hB : 0 < 27 * r ^ 14 + 28 * r + 26 := by positivity
  unfold criticalValueFourteenNum criticalValueFourteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFourteen :
    StrictAntiOn criticalValueFourteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (6 / 5 : ℝ))
  · intro r hr
    change 6 / 5 ≤ r at hr
    exact (hasDerivAt_criticalValueFourteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 6 / 5 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFourteen hr0).deriv]
    have hnum : 19656 * (-13 * r ^ 14 + 14 * r ^ 13 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fourteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFourteenDen_pos hr0))


noncomputable def maximumLowerFourteen : ℝ := 1326866659109867 / 1000000000000000
noncomputable def maximumUpperFourteen : ℝ := 1326866659109868 / 1000000000000000
noncomputable def fourteenWitnessValue : ℝ := maximumLowerFourteen
noncomputable def fourteenCap : ℝ := maximumUpperFourteen
noncomputable def fourteenPos : ℝ := (fourteenCap + 1) / 2

lemma maximumLowerFourteen_le_criticalValueFourteen_upper :
    maximumLowerFourteen ≤ criticalValueFourteen maximizerUpperFourteen := by
  norm_num [maximumLowerFourteen, criticalValueFourteen, criticalValueFourteenNum,
    criticalValueFourteenDen, maximizerUpperFourteen]

lemma criticalValueFourteen_lower_le_maximumUpperFourteen :
    criticalValueFourteen maximizerLowerFourteen ≤ maximumUpperFourteen := by
  norm_num [maximumUpperFourteen, criticalValueFourteen, criticalValueFourteenNum,
    criticalValueFourteenDen, maximizerLowerFourteen]

lemma fFourteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFourteen maximizerUpperFourteen)
    (hroot : critFourteen r₀ = 0) :
    maximumLowerFourteen ≤ fFourteen r₀ ∧ fFourteen r₀ ≤ maximumUpperFourteen := by
  have hLdom : 6 / 5 ≤ maximizerLowerFourteen := by
    norm_num [maximizerLowerFourteen]
  have hUdom : 6 / 5 ≤ maximizerUpperFourteen := by
    norm_num [maximizerUpperFourteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFourteen_eq_criticalValueFourteen_of_critFourteen_eq_zero hrpos hroot
  have hlower : criticalValueFourteen maximizerUpperFourteen ≤ fFourteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFourteen hrdom hUdom hr₀.2).le
  have hupper : fFourteen r₀ ≤ criticalValueFourteen maximizerLowerFourteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueFourteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFourteen_le_criticalValueFourteen_upper.trans hlower,
    hupper.trans criticalValueFourteen_lower_le_maximumUpperFourteen⟩

theorem exists_twoLevelFourteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFourteen maximizerUpperFourteen,
      critFourteen r₀ = 0 ∧
      IsMaxOn fFourteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fFourteen r < fFourteen r₀) ∧
      maximumLowerFourteen ≤ fFourteen r₀ ∧ fFourteen r₀ ≤ maximumUpperFourteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFourteen_unique_maximizer
  have hbounds := fFourteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFourteen_value_width :
    maximumUpperFourteen - maximumLowerFourteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperFourteen, maximumLowerFourteen]

lemma fFourteen_le_sharpMenuConstant {r : ℝ} (hr : 6 / 5 ≤ r) :
    fFourteen r ≤ sharpMenuConstant 3 14 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 14) (c := fFourteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fourteen_twoLevel_of_six_fifths_le hr)

lemma maximumLowerFourteen_le_sharpMenuConstant :
    maximumLowerFourteen ≤ sharpMenuConstant 3 14 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFourteen_root
  have hLdom : 6 / 5 ≤ maximizerLowerFourteen := by
    norm_num [maximizerLowerFourteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFourteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fFourteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFourteenM7

namespace SafeAgents.Rough.Cap4.ThreeActionFourteenM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `5/6` is nonnegative. -/
lemma capNormFourteen_le_complementCap {t : ℝ} (ht : 5 / 6 ≤ t) :
    capNormFourteen t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₄ : 0 < 1 + 2 * t ^ 14 := by positivity
  have h₁₃ : 0 < 1 + 2 * t ^ 13 := by positivity
  have hg : capNormFourteen t =
      (1 + 28 * t ^ 13 - 26 * t ^ 14) /
        ((1 + 2 * t ^ 14) * (1 + 2 * t ^ 13)) := by
    unfold capNormFourteen
    field_simp [h₁₄.ne', h₁₃.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₄ h₁₃)]
  have hu : 0 ≤ t - 5 / 6 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 14) * (1 + 2 * t ^ 13)) -
        (1 + 28 * t ^ 13 - 26 * t ^ 14) =
        (1163/250 : ℝ) * (t - 5 / 6) ^ 27 +
        (10467/100 : ℝ) * (t - 5 / 6) ^ 26 +
        (45357/40 : ℝ) * (t - 5 / 6) ^ 25 +
        (377975/48 : ℝ) * (t - 5 / 6) ^ 24 +
        (1889875/48 : ℝ) * (t - 5 / 6) ^ 23 +
        (43467125/288 : ℝ) * (t - 5 / 6) ^ 22 +
        (2390691875/5184 : ℝ) * (t - 5 / 6) ^ 21 +
        (11953459375/10368 : ℝ) * (t - 5 / 6) ^ 20 +
        (298836484375/124416 : ℝ) * (t - 5 / 6) ^ 19 +
        (28389466015625/6718464 : ℝ) * (t - 5 / 6) ^ 18 +
        (28389466015625/4478976 : ℝ) * (t - 5 / 6) ^ 17 +
        (219373146484375/26873856 : ℝ) * (t - 5 / 6) ^ 16 +
        (1096865732421875/120932352 : ℝ) * (t - 5 / 6) ^ 15 +
        (263670503599247563/30233088000 : ℝ) * (t - 5 / 6) ^ 14 +
        (1318403525629724663/181398528000 : ℝ) * (t - 5 / 6) ^ 13 +
        (3428692744057041487/653034700800 : ℝ) * (t - 5 / 6) ^ 12 +
        (3432486823607311951/1044855521280 : ℝ) * (t - 5 / 6) ^ 11 +
        (2229743942809271317/1253826625536 : ℝ) * (t - 5 / 6) ^ 10 +
        (56391820749944090125/67706637778944 : ℝ) * (t - 5 / 6) ^ 9 +
        (15278098501857952475/45137758519296 : ℝ) * (t - 5 / 6) ^ 8 +
        (16267556055497478875/135413275557888 : ℝ) * (t - 5 / 6) ^ 7 +
        (91208562358510114375/2437438960041984 : ℝ) * (t - 5 / 6) ^ 6 +
        (49278651555513615625/4874877920083968 : ℝ) * (t - 5 / 6) ^ 5 +
        (65930183507645234375/29249267520503808 : ℝ) * (t - 5 / 6) ^ 4 +
        (392716411622546171875/1052973630738137088 : ℝ) * (t - 5 / 6) ^ 3 +
        (77281508175965234375/2105947261476274176 : ℝ) * (t - 5 / 6) ^ 2 +
        (9198696982755859375/12635683568857645056 : ℝ) * (t - 5 / 6) ^ 1 +
        (892443469129284027967/255872592269367312384000 : ℝ) * (t - 5 / 6) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 14) * (1 + 2 * t ^ 13)) -
      (1 + 28 * t ^ 13 - 26 * t ^ 14) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_fourteenPos : 1 ≤ fourteenPos := by
  norm_num [fourteenPos, fourteenCap, maximumUpperFourteen]

lemma complementCap_le_fourteenPos : 1163 / 1000 ≤ fourteenPos := by
  norm_num [fourteenPos, fourteenCap, maximumUpperFourteen]

lemma one_add_negFourteen_le_fourteenPos : 1 + 17 / 125 ≤ fourteenPos := by
  norm_num [fourteenPos, fourteenCap, maximumUpperFourteen]

lemma capNormFourteen_le_fourteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFourteen t ≤ fourteenPos := by
  by_cases hsmall : t ≤ 5 / 6
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFourteen 0 = 1 := by norm_num [capNormFourteen]
      rw [h0]
      exact one_le_fourteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFourteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (6 / 5 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fFourteen (1 / t) ≤ fFourteen r₀ := hmax hmem
      rw [fFourteen_inv_eq_capNormFourteen htpos] at hle
      have hup' : fFourteen r₀ ≤ fourteenCap := by simpa [fourteenCap] using hup
      dsimp [fourteenPos]
      linarith
  · have hlarge : 5 / 6 ≤ t := le_of_not_ge hsmall
    exact (capNormFourteen_le_complementCap hlarge).trans complementCap_le_fourteenPos


lemma power_mean_fourteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 13 + v ^ 13) ^ 14 ≤ 2 * (u ^ 14 + v ^ 14) ^ 13 := by
  have hfactor : 2 * (u ^ 14 + v ^ 14) ^ 13 - (u ^ 13 + v ^ 13) ^ 14 =
      (u - v) ^ 2 * (
        1 * u ^ 180 +
        2 * u ^ 179 * v ^ 1 +
        3 * u ^ 178 * v ^ 2 +
        4 * u ^ 177 * v ^ 3 +
        5 * u ^ 176 * v ^ 4 +
        6 * u ^ 175 * v ^ 5 +
        7 * u ^ 174 * v ^ 6 +
        8 * u ^ 173 * v ^ 7 +
        9 * u ^ 172 * v ^ 8 +
        10 * u ^ 171 * v ^ 9 +
        11 * u ^ 170 * v ^ 10 +
        12 * u ^ 169 * v ^ 11 +
        13 * u ^ 168 * v ^ 12 +
        13 * u ^ 166 * v ^ 14 +
        26 * u ^ 165 * v ^ 15 +
        39 * u ^ 164 * v ^ 16 +
        52 * u ^ 163 * v ^ 17 +
        65 * u ^ 162 * v ^ 18 +
        78 * u ^ 161 * v ^ 19 +
        91 * u ^ 160 * v ^ 20 +
        104 * u ^ 159 * v ^ 21 +
        117 * u ^ 158 * v ^ 22 +
        130 * u ^ 157 * v ^ 23 +
        143 * u ^ 156 * v ^ 24 +
        156 * u ^ 155 * v ^ 25 +
        78 * u ^ 154 * v ^ 26 +
        78 * u ^ 152 * v ^ 28 +
        156 * u ^ 151 * v ^ 29 +
        234 * u ^ 150 * v ^ 30 +
        312 * u ^ 149 * v ^ 31 +
        390 * u ^ 148 * v ^ 32 +
        468 * u ^ 147 * v ^ 33 +
        546 * u ^ 146 * v ^ 34 +
        624 * u ^ 145 * v ^ 35 +
        702 * u ^ 144 * v ^ 36 +
        780 * u ^ 143 * v ^ 37 +
        858 * u ^ 142 * v ^ 38 +
        572 * u ^ 141 * v ^ 39 +
        286 * u ^ 140 * v ^ 40 +
        286 * u ^ 138 * v ^ 42 +
        572 * u ^ 137 * v ^ 43 +
        858 * u ^ 136 * v ^ 44 +
        1144 * u ^ 135 * v ^ 45 +
        1430 * u ^ 134 * v ^ 46 +
        1716 * u ^ 133 * v ^ 47 +
        2002 * u ^ 132 * v ^ 48 +
        2288 * u ^ 131 * v ^ 49 +
        2574 * u ^ 130 * v ^ 50 +
        2860 * u ^ 129 * v ^ 51 +
        2145 * u ^ 128 * v ^ 52 +
        1430 * u ^ 127 * v ^ 53 +
        715 * u ^ 126 * v ^ 54 +
        715 * u ^ 124 * v ^ 56 +
        1430 * u ^ 123 * v ^ 57 +
        2145 * u ^ 122 * v ^ 58 +
        2860 * u ^ 121 * v ^ 59 +
        3575 * u ^ 120 * v ^ 60 +
        4290 * u ^ 119 * v ^ 61 +
        5005 * u ^ 118 * v ^ 62 +
        5720 * u ^ 117 * v ^ 63 +
        6435 * u ^ 116 * v ^ 64 +
        5148 * u ^ 115 * v ^ 65 +
        3861 * u ^ 114 * v ^ 66 +
        2574 * u ^ 113 * v ^ 67 +
        1287 * u ^ 112 * v ^ 68 +
        1287 * u ^ 110 * v ^ 70 +
        2574 * u ^ 109 * v ^ 71 +
        3861 * u ^ 108 * v ^ 72 +
        5148 * u ^ 107 * v ^ 73 +
        6435 * u ^ 106 * v ^ 74 +
        7722 * u ^ 105 * v ^ 75 +
        9009 * u ^ 104 * v ^ 76 +
        10296 * u ^ 103 * v ^ 77 +
        8580 * u ^ 102 * v ^ 78 +
        6864 * u ^ 101 * v ^ 79 +
        5148 * u ^ 100 * v ^ 80 +
        3432 * u ^ 99 * v ^ 81 +
        1716 * u ^ 98 * v ^ 82 +
        1716 * u ^ 96 * v ^ 84 +
        3432 * u ^ 95 * v ^ 85 +
        5148 * u ^ 94 * v ^ 86 +
        6864 * u ^ 93 * v ^ 87 +
        8580 * u ^ 92 * v ^ 88 +
        10296 * u ^ 91 * v ^ 89 +
        12012 * u ^ 90 * v ^ 90 +
        10296 * u ^ 89 * v ^ 91 +
        8580 * u ^ 88 * v ^ 92 +
        6864 * u ^ 87 * v ^ 93 +
        5148 * u ^ 86 * v ^ 94 +
        3432 * u ^ 85 * v ^ 95 +
        1716 * u ^ 84 * v ^ 96 +
        1716 * u ^ 82 * v ^ 98 +
        3432 * u ^ 81 * v ^ 99 +
        5148 * u ^ 80 * v ^ 100 +
        6864 * u ^ 79 * v ^ 101 +
        8580 * u ^ 78 * v ^ 102 +
        10296 * u ^ 77 * v ^ 103 +
        9009 * u ^ 76 * v ^ 104 +
        7722 * u ^ 75 * v ^ 105 +
        6435 * u ^ 74 * v ^ 106 +
        5148 * u ^ 73 * v ^ 107 +
        3861 * u ^ 72 * v ^ 108 +
        2574 * u ^ 71 * v ^ 109 +
        1287 * u ^ 70 * v ^ 110 +
        1287 * u ^ 68 * v ^ 112 +
        2574 * u ^ 67 * v ^ 113 +
        3861 * u ^ 66 * v ^ 114 +
        5148 * u ^ 65 * v ^ 115 +
        6435 * u ^ 64 * v ^ 116 +
        5720 * u ^ 63 * v ^ 117 +
        5005 * u ^ 62 * v ^ 118 +
        4290 * u ^ 61 * v ^ 119 +
        3575 * u ^ 60 * v ^ 120 +
        2860 * u ^ 59 * v ^ 121 +
        2145 * u ^ 58 * v ^ 122 +
        1430 * u ^ 57 * v ^ 123 +
        715 * u ^ 56 * v ^ 124 +
        715 * u ^ 54 * v ^ 126 +
        1430 * u ^ 53 * v ^ 127 +
        2145 * u ^ 52 * v ^ 128 +
        2860 * u ^ 51 * v ^ 129 +
        2574 * u ^ 50 * v ^ 130 +
        2288 * u ^ 49 * v ^ 131 +
        2002 * u ^ 48 * v ^ 132 +
        1716 * u ^ 47 * v ^ 133 +
        1430 * u ^ 46 * v ^ 134 +
        1144 * u ^ 45 * v ^ 135 +
        858 * u ^ 44 * v ^ 136 +
        572 * u ^ 43 * v ^ 137 +
        286 * u ^ 42 * v ^ 138 +
        286 * u ^ 40 * v ^ 140 +
        572 * u ^ 39 * v ^ 141 +
        858 * u ^ 38 * v ^ 142 +
        780 * u ^ 37 * v ^ 143 +
        702 * u ^ 36 * v ^ 144 +
        624 * u ^ 35 * v ^ 145 +
        546 * u ^ 34 * v ^ 146 +
        468 * u ^ 33 * v ^ 147 +
        390 * u ^ 32 * v ^ 148 +
        312 * u ^ 31 * v ^ 149 +
        234 * u ^ 30 * v ^ 150 +
        156 * u ^ 29 * v ^ 151 +
        78 * u ^ 28 * v ^ 152 +
        78 * u ^ 26 * v ^ 154 +
        156 * u ^ 25 * v ^ 155 +
        143 * u ^ 24 * v ^ 156 +
        130 * u ^ 23 * v ^ 157 +
        117 * u ^ 22 * v ^ 158 +
        104 * u ^ 21 * v ^ 159 +
        91 * u ^ 20 * v ^ 160 +
        78 * u ^ 19 * v ^ 161 +
        65 * u ^ 18 * v ^ 162 +
        52 * u ^ 17 * v ^ 163 +
        39 * u ^ 16 * v ^ 164 +
        26 * u ^ 15 * v ^ 165 +
        13 * u ^ 14 * v ^ 166 +
        13 * u ^ 12 * v ^ 168 +
        12 * u ^ 11 * v ^ 169 +
        11 * u ^ 10 * v ^ 170 +
        10 * u ^ 9 * v ^ 171 +
        9 * u ^ 8 * v ^ 172 +
        8 * u ^ 7 * v ^ 173 +
        7 * u ^ 6 * v ^ 174 +
        6 * u ^ 5 * v ^ 175 +
        5 * u ^ 4 * v ^ 176 +
        4 * u ^ 3 * v ^ 177 +
        3 * u ^ 2 * v ^ 178 +
        2 * u ^ 1 * v ^ 179 +
        1 * v ^ 180) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 14 + v ^ 14) ^ 13 - (u ^ 13 + v ^ 13) ^ 14 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fourteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 14 q a =
      14 / (∑ b ∈ t, (q a / q b) ^ 14) -
        13 / (∑ b ∈ t, (q a / q b) ^ 13) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-13 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-14 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 13 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 14 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-13 : ℝ) = ((q b) ^ 13)⁻¹ := by
    rw [show (-13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-14 : ℝ) = ((q b) ^ 14)⁻¹ := by
    rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 13) =
      q a ^ 13 * ∑ b ∈ t, q b ^ (-13 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 13) = ∑ b ∈ t, q a ^ 13 * ((q b) ^ 13)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 13 * ∑ b ∈ t, ((q b) ^ 13)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 13 * ∑ b ∈ t, q b ^ (-13 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 14) =
      q a ^ 14 * ∑ b ∈ t, q b ^ (-14 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 14) = ∑ b ∈ t, q a ^ 14 * ((q b) ^ 14)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 14 * ∑ b ∈ t, ((q b) ^ 14)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 14 * ∑ b ∈ t, q b ^ (-14 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fourteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_fourteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 14 q a =
      14 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14) -
        13 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 13) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 13) =
          (q a / q a) ^ 13 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 13) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 14) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 14) =
          (q a / q a) ^ 14 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 14) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 14 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fourteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fourteen coefficient on at most three actions is at most
`fourteenPos`. -/
lemma menuCoeff_fourteen_le_fourteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 14 q a ≤ fourteenPos := by
  classical
  rw [menuCoeff_fourteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFourteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 13) (c := fourteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fourteen_two hu hv)
      (fun u hu => by simpa [capNormFourteen] using capNormFourteen_le_fourteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFourteenM7

namespace SafeAgents.Rough.Cap4.ThreeActionFourteenM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_thirteen_div_sum_neg_fourteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-13 : ℝ)) / (∑ a ∈ t, q a ^ (-14 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-14 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-14 : ℝ) ≤ q a ^ (-13 : ℝ) := by
    intro a ha
    rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fourteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 14 q a =
      (q a ^ (-14 : ℝ) / (∑ b ∈ t, q b ^ (-14 : ℝ))) *
        (14 - 13 * q a / ((∑ b ∈ t, q b ^ (-13 : ℝ)) /
          (∑ b ∈ t, q b ^ (-14 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-13 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-14 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-13 : ℝ) = q a * q a ^ (-14 : ℝ) := by
    rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 196/169`. -/
lemma rpow_neg_fourteen_mul_le {x : ℝ} (hx : 14 / 13 ≤ x) :
    x ^ (-14 : ℝ) * (13 * x - 14) ≤ (13 / 14) ^ 27 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-14 : ℝ) = (x ^ (14 : ℕ))⁻¹ := by
    rw [show (-14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (14 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (13 / 14 : ℝ) ^ 27 * x ^ 14 - (13 * x - 14) =
      ((169 * x - 196) ^ 2 * (
        (41753905413413116367045797 : ℝ) * x ^ 12 +
        (96849295396792553940129896 : ℝ) * x ^ 11 +
        (168483389625189413363302896 : ℝ) * x ^ 10 +
        (260534472319819526778756352 : ℝ) * x ^ 9 +
        (377697903658909964856776960 : ℝ) * x ^ 8 +
        (525648206748968187777005568 : ℝ) * x ^ 7 +
        (711232090394067409891569664 : ℝ) * x ^ 6 +
        (942698155315213608376991744 : ℝ) * x ^ 5 +
        (1229970078384642607379447808 : ℝ) * x ^ 4 +
        (1584971304164299480909742080 : ℝ) * x ^ 3 +
        (2022010728862857799314440192 : ℝ) * x ^ 2 +
        (2558240577883508092516171776 : ℝ) * x ^ 1 +
        (3214199700417740936751087616 : ℝ) * x ^ 0) /
        8819763977946281130444984418304) := by
    ring_nf
  have hnonneg : 0 ≤ (13 / 14 : ℝ) ^ 27 * x ^ 14 - (13 * x - 14) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_fourteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 14 q a ≤ (13 / 14) ^ 27 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-13 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-14 : ℝ)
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
    exact min_le_sum_neg_thirteen_div_sum_neg_fourteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-14 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 14 q a =
      (q a ^ (-14 : ℝ) / Z₁₁) * (14 - 13 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fourteen_eq_ratio ht hq ha
  have hM : 0 ≤ (13 / 14 : ℝ) ^ 27 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 14 q a
  · linarith
  have hcneg : menuCoeff t 14 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-14 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 14 - 13 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-14 : ℝ) / Z₁₁) * (14 - 13 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (14 : ℝ) / 13 < q a / μ := by
    have h1 : 14 < (13 * q a) / μ := by linarith [hbracket]
    have h2 : 14 * μ < 13 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 14 / 13 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-14 : ℝ) = q a₀ ^ (-14 : ℝ) * x ^ (-14 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-14 : ℝ) / Z₁₁ ≤ x ^ (-14 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-14 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 13 * q a / q a₀ - 14 = 13 * x - 14 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-14 : ℝ) / Z₁₁) * (14 - 13 * q a / μ)) =
        (q a ^ (-14 : ℝ) / Z₁₁) * (13 * q a / μ - 14) := by ring
    _ ≤ (q a ^ (-14 : ℝ) / Z₁₁) * (13 * q a / q a₀ - 14) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 13 * q a / μ = 13 * (q a / μ) := by ring
      have h2q0 : 13 * q a / q a₀ = 13 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-14 : ℝ) / Z₁₁) * (13 * x - 14) := by rw [hfactor]
    _ ≤ x ^ (-14 : ℝ) * (13 * x - 14) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (13 / 14) ^ 27 := rpow_neg_fourteen_mul_le hx

lemma neg_fourteen_constant_le_17_125 : (13 / 14 : ℝ) ^ 27 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fourteen_le_fourteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 14 q a|) ≤ fourteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fourteenPos - 1 = fourteenCap := by
    dsimp [fourteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 14 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fourteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fourteen_le_fourteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fourteen_le ht hq ha₀ hmin ha).trans
      neg_fourteen_constant_le_17_125)
    one_le_fourteenPos one_add_negFourteen_le_fourteenPos

lemma menuMeanBound_fin_three_fourteen_fourteenCap :
    MenuMeanBound (Fin 3) 3 14 fourteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fourteen_le_fourteenCap ht hcard hq

lemma universalMenuBound_three_fourteen_fourteenCap :
    UniversalMenuBound 3 14 fourteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fourteen_le_fourteenCap ht hcard hq

lemma sharpMenuConstant_three_fourteen_le_fourteenCap :
    sharpMenuConstant 3 14 ≤ fourteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fourteen_fourteenCap

noncomputable def fourteenRationalWitnessValue : ℝ := fFourteen maximizerUpperFourteen

lemma sum_abs_menuCoeff_fourteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 14
      (witnessQ maximizerUpperFourteen) a|) = fourteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fourteen_twoLevel_of_six_fifths_le
    (by norm_num [maximizerUpperFourteen] : 6 / 5 ≤ maximizerUpperFourteen)]
  rfl

lemma fourteenRationalWitnessValue_le_sharpMenuConstant :
    fourteenRationalWitnessValue ≤ sharpMenuConstant 3 14 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 14) (c := fourteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFourteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFourteen]) i)
    sum_abs_menuCoeff_fourteen_twoLevel_maximizerUpper

lemma fourteenWitnessValue_le_fourteenRationalWitnessValue :
    fourteenWitnessValue ≤ fourteenRationalWitnessValue := by
  norm_num [fourteenWitnessValue, maximumLowerFourteen, fourteenRationalWitnessValue,
    fFourteen, fFourteenNum, fFourteenDen, maximizerUpperFourteen]

lemma fourteenWitnessValue_le_sharpMenuConstant :
    fourteenWitnessValue ≤ sharpMenuConstant 3 14 :=
  fourteenWitnessValue_le_fourteenRationalWitnessValue.trans
    fourteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fourteen_bracket_fourteenCap :
    fourteenWitnessValue ≤ sharpMenuConstant 3 14 ∧
      sharpMenuConstant 3 14 ≤ fourteenCap :=
  ⟨fourteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fourteen_le_fourteenCap⟩

lemma fourteenCap_bracket_width :
    fourteenCap - fourteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [fourteenCap, fourteenWitnessValue, maximumUpperFourteen, maximumLowerFourteen]

lemma fourteenCap_eq_explicit : fourteenCap = 1326866659109868 / 1000000000000000 := by
  rfl

lemma fourteenPos_eq_explicit : fourteenPos = 2326866659109868 / 2000000000000000 := by
  norm_num [fourteenPos, fourteenCap, maximumUpperFourteen]

lemma fourteenCap_lt_four_thirds : fourteenCap < 4 / 3 := by
  norm_num [fourteenCap, maximumUpperFourteen]

lemma sharpMenuConstant_three_fourteen_lt_four_thirds :
    sharpMenuConstant 3 14 < 4 / 3 :=
  sharpMenuConstant_three_fourteen_le_fourteenCap.trans_lt fourteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fourteen_explicit :
    MenuMeanBound (Fin 3) 3 14 (1326866659109868 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fourteen_le_fourteenCap (A := Fin 3) ht hcard hq
  norm_num [fourteenCap, maximumUpperFourteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fourteen_bracket_explicit :
    (1326866659109867 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 14 ∧
      sharpMenuConstant 3 14 ≤ 1326866659109868 / 1000000000000000 := by
  simpa only [fourteenWitnessValue, fourteenCap, maximumLowerFourteen, maximumUpperFourteen] using
    sharpMenuConstant_three_fourteen_bracket_fourteenCap

end SafeAgents.Rough.Cap4.ThreeActionFourteenM7

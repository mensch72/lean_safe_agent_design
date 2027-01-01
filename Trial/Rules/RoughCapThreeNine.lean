import Trial.Rules.RoughCapThreeEight
import Trial.Rules.RoughCapThreePowerMeanPropagation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent nine: exact two-level scalar classification

The exponent-nine maximizer lies below `3/2`, so the classified domain is
`[4/3, ∞)` rather than the exponent-eight domain.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionNineM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

set_option maxHeartbeats 8000000

noncomputable def fNineNum (r : ℝ) : ℝ :=
  r ^ 17 + 34 * r ^ 9 - 34 * r ^ 8 - 4

noncomputable def fNineDen (r : ℝ) : ℝ := (r ^ 9 + 2) * (r ^ 8 + 2)

noncomputable def fNine (r : ℝ) : ℝ := fNineNum r / fNineDen r

noncomputable def critNine (r : ℝ) : ℝ :=
  64 * r ^ 18 - 81 * r ^ 17 - 68 * r ^ 9 - 324 * r + 256

noncomputable def critNineDeriv (r : ℝ) : ℝ :=
  1152 * r ^ 17 - 1377 * r ^ 16 - 612 * r ^ 8 - 324

noncomputable def capNormNine (t : ℝ) : ℝ :=
  9 / (1 + 2 * t ^ 9) - 8 / (1 + 2 * t ^ 8)

lemma menuCoeff_nine_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 9 (witnessQ r) a =
      if a = 0 then
        r ^ 8 * (r ^ 9 + 18 * r - 16) / ((r ^ 9 + 2) * (r ^ 8 + 2))
      else
        (-8 * r ^ 9 + 9 * r ^ 8 + 2) / ((r ^ 9 + 2) * (r ^ 8 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critNineDeriv_pos_of_four_thirds_le {r : ℝ} (hr : 4 / 3 ≤ r) :
    0 < critNineDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h8 : (4 / 3 : ℝ) ^ 8 ≤ r ^ 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hr 8
    norm_num at h ⊢
    exact h
  have h8' : (4 / 3 : ℝ) ^ 8 * r ^ 8 ≤ r ^ 16 := by
    calc
      (4 / 3 : ℝ) ^ 8 * r ^ 8 ≤ r ^ 8 * r ^ 8 :=
        mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = r ^ 16 := by ring
  have hlin : (159 : ℝ) ≤ 1152 * r - 1377 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 16)
  have hprod := mul_le_mul_of_nonneg_left h8' (by norm_num : (0 : ℝ) ≤ 159)
  have hA : (1000 : ℝ) ≤ 159 * (4 / 3 : ℝ) ^ 8 := by norm_num
  have hcoef := mul_le_mul_of_nonneg_right hA (pow_nonneg hr0 8)
  have hlow : 1000 * r ^ 8 ≤ (1152 * r - 1377) * r ^ 16 := by
    calc
      1000 * r ^ 8 ≤ (159 * (4 / 3 : ℝ) ^ 8) * r ^ 8 := hcoef
      _ = 159 * ((4 / 3 : ℝ) ^ 8 * r ^ 8) := by ring
      _ ≤ 159 * r ^ 16 := hprod
      _ ≤ (1152 * r - 1377) * r ^ 16 := hmul
  have hidentity : (1152 * r - 1377) * r ^ 16 =
      1152 * r ^ 17 - 1377 * r ^ 16 := by ring
  rw [hidentity] at hlow
  have hmargin : (324 : ℝ) < 388 * (4 / 3 : ℝ) ^ 8 := by norm_num
  have hmargin' : 388 * (4 / 3 : ℝ) ^ 8 ≤ 388 * r ^ 8 :=
    mul_le_mul_of_nonneg_left h8 (by norm_num)
  unfold critNineDeriv
  linarith

lemma nine_negative_numerator_neg {r : ℝ} (hr : 4 / 3 ≤ r) :
    -8 * r ^ 9 + 9 * r ^ 8 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h8 : (4 / 3 : ℝ) ^ 8 ≤ r ^ 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hr 8
    norm_num at h ⊢
    exact h
  have hlin : (5 / 3 : ℝ) ≤ 8 * r - 9 := by linarith
  have hprod : (4 / 3 : ℝ) ^ 8 * (5 / 3) ≤ r ^ 8 * (8 * r - 9) :=
    mul_le_mul h8 hlin (by norm_num) (by positivity)
  have hfactor : -8 * r ^ 9 + 9 * r ^ 8 + 2 =
      2 - r ^ 8 * (8 * r - 9) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fNineDen_pos {r : ℝ} (hr : 0 < r) : 0 < fNineDen r := by
  unfold fNineDen
  positivity

lemma fNine_inv_eq_capNormNine {t : ℝ} (ht : 0 < t) :
    fNine (1 / t) = 2 * capNormNine t - 1 := by
  unfold fNine fNineNum fNineDen capNormNine
  field_simp [ht.ne']
  ring

/-- On `r ≥ 4/3`, the exponent-nine absolute coefficient sum is `fNine`. -/
lemma sum_abs_menuCoeff_nine_twoLevel_of_four_thirds_le {r : ℝ}
    (hr : 4 / 3 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 9
      (witnessQ r) a|) = fNine r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 9 + 2) * (r ^ 8 + 2) := by positivity
  have hc0num : 0 < r ^ 8 * (r ^ 9 + 18 * r - 16) := by
    apply mul_pos (pow_pos hrpos 8)
    nlinarith [pow_pos hrpos 9]
  have hc0 : 0 < r ^ 8 * (r ^ 9 + 18 * r - 16) /
      ((r ^ 9 + 2) * (r ^ 8 + 2)) := div_pos hc0num hD
  have hcrnum : -8 * r ^ 9 + 9 * r ^ 8 + 2 < 0 :=
    nine_negative_numerator_neg hr
  have hcr : (-(8 * r ^ 9) + 9 * r ^ 8 + 2) /
      ((r ^ 9 + 2) * (r ^ 8 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_nine_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fNine fNineNum fNineDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fNineNum (r : ℝ) :
    HasDerivAt fNineNum (17 * r ^ 16 + 306 * r ^ 8 - 272 * r ^ 7) r := by
  unfold fNineNum
  convert (((hasDerivAt_pow 17 r).add ((hasDerivAt_pow 9 r).const_mul (34 : ℝ))).sub
    ((hasDerivAt_pow 8 r).const_mul (34 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fNine {r : ℝ} (hr : 0 < r) :
    HasDerivAt fNine
      (-4 * r ^ 7 * critNine r / ((r ^ 9 + 2) ^ 2 * (r ^ 8 + 2) ^ 2)) r := by
  have hN : HasDerivAt fNineNum (17 * r ^ 16 + 306 * r ^ 8 - 272 * r ^ 7) r :=
    hasDerivAt_fNineNum r
  have hD : HasDerivAt fNineDen
      ((9 * r ^ 8) * (r ^ 8 + 2) + (r ^ 9 + 2) * (8 * r ^ 7)) r := by
    unfold fNineDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 9 + 2) (9 * r ^ 8) r := by
      simpa using (hasDerivAt_pow 9 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 8 + 2) (8 * r ^ 7) r := by
      simpa using (hasDerivAt_pow 8 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fNineDen r ≠ 0 := (fNineDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fNine
  refine h.congr_deriv ?_
  unfold critNine fNineNum fNineDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critNine (r : ℝ) :
    HasDerivAt critNine (critNineDeriv r) r := by
  unfold critNine critNineDeriv
  convert (((((hasDerivAt_pow 18 r).const_mul (64 : ℝ)).sub
    ((hasDerivAt_pow 17 r).const_mul (81 : ℝ))).sub
    ((hasDerivAt_pow 9 r).const_mul (68 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (324 : ℝ))) |>.add_const 256 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critNine : StrictMonoOn critNine (Set.Ici (4 / 3 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (4 / 3 : ℝ))
  · intro r _
    exact (hasDerivAt_critNine r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critNine r).hasDerivWithinAt
  · intro r hr
    have hr' : 4 / 3 ≤ r := interior_subset hr
    exact critNineDeriv_pos_of_four_thirds_le hr'

noncomputable def maximizerLowerNine : ℝ := 136707525996241 / 100000000000000
noncomputable def maximizerUpperNine : ℝ := 136707525996242 / 100000000000000

lemma maximizerNine_interval_width :
    maximizerUpperNine - maximizerLowerNine = 1 / 100000000000000 := by
  norm_num [maximizerUpperNine, maximizerLowerNine]

lemma critNine_lower_neg : critNine maximizerLowerNine < 0 := by
  norm_num [critNine, maximizerLowerNine]

lemma critNine_upper_pos : 0 < critNine maximizerUpperNine := by
  norm_num [critNine, maximizerUpperNine]

lemma exists_critNine_root :
    ∃ r ∈ Ioo maximizerLowerNine maximizerUpperNine, critNine r = 0 := by
  have hcont : ContinuousOn critNine
      (Icc maximizerLowerNine maximizerUpperNine) := by
    unfold critNine
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critNine maximizerLowerNine)
      (critNine maximizerUpperNine) := by
    constructor
    · exact critNine_lower_neg.le
    · exact critNine_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerNine, maximizerUpperNine] :
      maximizerLowerNine ≤ maximizerUpperNine) hcont hzero
  have hrlow : r ≠ maximizerLowerNine := by
    intro h
    subst r
    exact (ne_of_lt critNine_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperNine := by
    intro h
    subst r
    exact (ne_of_gt critNine_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critNine_neg_of_lt_root {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r < r₀) (hroot : critNine r₀ = 0) : critNine r < 0 := by
  have hlt := strictMonoOn_critNine hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critNine_pos_of_root_lt {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r₀ < r) (hroot : critNine r₀ = 0) : 0 < critNine r := by
  have hlt := strictMonoOn_critNine hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fNine_Ici : ContinuousOn fNine (Set.Ici (4 / 3 : ℝ)) := by
  intro r hr
  change 4 / 3 ≤ r at hr
  exact (hasDerivAt_fNine (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fNine_pos_of_lt_root {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r < r₀) (hroot : critNine r₀ = 0) : 0 < deriv fNine r := by
  rw [(hasDerivAt_fNine (by linarith : 0 < r)).deriv]
  have hcrit := critNine_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 7 * critNine r := by
    have hpos : 0 < (4 * r ^ 7) * (-critNine r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fNine_neg_of_root_lt {r r₀ : ℝ} (hr : 4 / 3 ≤ r) (hr₀ : 4 / 3 ≤ r₀)
    (h : r₀ < r) (hroot : critNine r₀ = 0) : deriv fNine r < 0 := by
  rw [(hasDerivAt_fNine (by linarith : 0 < r)).deriv]
  have hcrit := critNine_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 7 * critNine r < 0 := by
    have hpos : 0 < (4 * r ^ 7) * critNine r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelNine_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerNine maximizerUpperNine,
      critNine r₀ = 0 ∧
      IsMaxOn fNine (Set.Ici (4 / 3 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (4 / 3 : ℝ), r ≠ r₀ → fNine r < fNine r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critNine_root
  have hr₀2 : 4 / 3 ≤ r₀ := by
    have hlow : 4 / 3 ≤ maximizerLowerNine := by
      norm_num [maximizerLowerNine]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fNine (Icc (4 / 3 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (4 / 3 : ℝ) r₀)
    · exact continuousOn_fNine_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fNine_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fNine (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fNine_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 4 / 3 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fNine_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (4 / 3 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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

noncomputable def criticalValueNineNum (r : ℝ) : ℝ :=
  17 * r ^ 9 + 306 * r - 272

noncomputable def criticalValueNineDen (r : ℝ) : ℝ :=
  17 * r ^ 9 + 18 * r + 16

noncomputable def criticalValueNine (r : ℝ) : ℝ :=
  criticalValueNineNum r / criticalValueNineDen r

lemma criticalValueNineDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueNineDen r := by
  unfold criticalValueNineDen
  positivity

lemma fNine_eq_criticalValueNine_of_critNine_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critNine r = 0) : fNine r = criticalValueNine r := by
  have hD : 0 < fNineDen r := fNineDen_pos hr
  have hB : 0 < criticalValueNineDen r := criticalValueNineDen_pos hr.le
  change fNineNum r / fNineDen r = criticalValueNineNum r / criticalValueNineDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fNineNum r * criticalValueNineDen r -
      criticalValueNineNum r * fNineDen r = 4 * critNine r := by
    unfold fNineNum fNineDen criticalValueNineNum criticalValueNineDen critNine
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueNineNum (r : ℝ) :
    HasDerivAt criticalValueNineNum (153 * r ^ 8 + 306) r := by
  unfold criticalValueNineNum
  convert (((hasDerivAt_pow 9 r).const_mul (17 : ℝ)).add
    ((hasDerivAt_id r).const_mul (306 : ℝ))) |>.sub_const 272 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueNineDen (r : ℝ) :
    HasDerivAt criticalValueNineDen (153 * r ^ 8 + 18) r := by
  unfold criticalValueNineDen
  convert (((hasDerivAt_pow 9 r).const_mul (17 : ℝ)).add
    ((hasDerivAt_id r).const_mul (18 : ℝ))) |>.add_const 16 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueNine {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueNine
      (4896 * (-8 * r ^ 9 + 9 * r ^ 8 + 2) / (criticalValueNineDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueNineNum (153 * r ^ 8 + 306) r :=
    hasDerivAt_criticalValueNineNum r
  have hD : HasDerivAt criticalValueNineDen (153 * r ^ 8 + 18) r :=
    hasDerivAt_criticalValueNineDen r
  have hne : criticalValueNineDen r ≠ 0 := (criticalValueNineDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueNine
  refine h.congr_deriv ?_
  have hB : 0 < 17 * r ^ 9 + 18 * r + 16 := by positivity
  unfold criticalValueNineNum criticalValueNineDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueNine :
    StrictAntiOn criticalValueNine (Set.Ici (4 / 3 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (4 / 3 : ℝ))
  · intro r hr
    change 4 / 3 ≤ r at hr
    exact (hasDerivAt_criticalValueNine (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 4 / 3 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueNine hr0).deriv]
    have hnum : 4896 * (-8 * r ^ 9 + 9 * r ^ 8 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (nine_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueNineDen_pos hr0))

noncomputable def maximumLowerNine : ℝ := 132616286271973 / 100000000000000
noncomputable def maximumUpperNine : ℝ := 132616286271975 / 100000000000000
noncomputable def nineWitnessValue : ℝ := maximumLowerNine
noncomputable def nineCap : ℝ := maximumUpperNine
noncomputable def ninePos : ℝ := (nineCap + 1) / 2

lemma maximumLowerNine_le_criticalValueNine_upper :
    maximumLowerNine ≤ criticalValueNine maximizerUpperNine := by
  norm_num [maximumLowerNine, criticalValueNine, criticalValueNineNum,
    criticalValueNineDen, maximizerUpperNine]

lemma criticalValueNine_lower_le_maximumUpperNine :
    criticalValueNine maximizerLowerNine ≤ maximumUpperNine := by
  norm_num [maximumUpperNine, criticalValueNine, criticalValueNineNum,
    criticalValueNineDen, maximizerLowerNine]

lemma fNine_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerNine maximizerUpperNine)
    (hroot : critNine r₀ = 0) :
    maximumLowerNine ≤ fNine r₀ ∧ fNine r₀ ≤ maximumUpperNine := by
  have hLdom : 4 / 3 ≤ maximizerLowerNine := by
    norm_num [maximizerLowerNine]
  have hUdom : 4 / 3 ≤ maximizerUpperNine := by
    norm_num [maximizerUpperNine]
  have hrdom : 4 / 3 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fNine_eq_criticalValueNine_of_critNine_eq_zero hrpos hroot
  have hlower : criticalValueNine maximizerUpperNine ≤ fNine r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueNine hrdom hUdom hr₀.2).le
  have hupper : fNine r₀ ≤ criticalValueNine maximizerLowerNine := by
    rw [hid]
    exact (strictAntiOn_criticalValueNine hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerNine_le_criticalValueNine_upper.trans hlower,
    hupper.trans criticalValueNine_lower_le_maximumUpperNine⟩

theorem exists_twoLevelNine_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerNine maximizerUpperNine,
      critNine r₀ = 0 ∧
      IsMaxOn fNine (Set.Ici (4 / 3 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (4 / 3 : ℝ), r ≠ r₀ → fNine r < fNine r₀) ∧
      maximumLowerNine ≤ fNine r₀ ∧ fNine r₀ ≤ maximumUpperNine := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelNine_unique_maximizer
  have hbounds := fNine_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumNine_value_width :
    maximumUpperNine - maximumLowerNine = 1 / 50000000000000 := by
  norm_num [maximumUpperNine, maximumLowerNine]

lemma fNine_le_sharpMenuConstant {r : ℝ} (hr : 4 / 3 ≤ r) :
    fNine r ≤ sharpMenuConstant 3 9 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 9) (c := fNine r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_nine_twoLevel_of_four_thirds_le hr)

lemma maximumLowerNine_le_sharpMenuConstant :
    maximumLowerNine ≤ sharpMenuConstant 3 9 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critNine_root
  have hLdom : 4 / 3 ≤ maximizerLowerNine := by
    norm_num [maximizerLowerNine]
  have hrdom : 4 / 3 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fNine_maximizer_value_bounds hr₀ hroot).1.trans
    (fNine_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionNineM7

namespace SafeAgents.Rough.Cap4.ThreeActionNineM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Outside the classified region, the normalized coefficient is at most
`29/25`.  Every coefficient after shifting by `3/4` is nonnegative. -/
lemma capNormNine_le_complementCap {t : ℝ} (ht : 3 / 4 ≤ t) :
    capNormNine t ≤ 29 / 25 := by
  have ht0 : 0 ≤ t := by linarith
  have h₉ : 0 < 1 + 2 * t ^ 9 := by positivity
  have h₈ : 0 < 1 + 2 * t ^ 8 := by positivity
  have hg : capNormNine t =
      (1 + 18 * t ^ 8 - 16 * t ^ 9) /
        ((1 + 2 * t ^ 9) * (1 + 2 * t ^ 8)) := by
    unfold capNormNine
    field_simp [h₉.ne', h₈.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₉ h₈)]
  have hu : 0 ≤ t - 3 / 4 := by linarith
  have hcert : (29 / 25 : ℝ) *
        ((1 + 2 * t ^ 9) * (1 + 2 * t ^ 8)) -
        (1 + 18 * t ^ 8 - 16 * t ^ 9) =
        (14164331 / 21474836480 : ℝ) +
        (14843971629 / 26843545600 : ℝ) * (t - 3 / 4) ^1 +
        (15375046671 / 838860800 : ℝ) * (t - 3 / 4) ^2 +
        (25529526297 / 209715200 : ℝ) * (t - 3 / 4) ^3 +
        (48532697829 / 104857600 : ℝ) * (t - 3 / 4) ^4 +
        (6655460931 / 5242880 : ℝ) * (t - 3 / 4) ^5 +
        (1853091009 / 655360 : ℝ) * (t - 3 / 4) ^6 +
        (4389731931 / 819200 : ℝ) * (t - 3 / 4) ^7 +
        (7026616301 / 819200 : ℝ) * (t - 3 / 4) ^8 +
        (2316471631 / 204800 : ℝ) * (t - 3 / 4) ^9 +
        (154181313 / 12800 : ℝ) * (t - 3 / 4) ^10 +
        (32705127 / 3200 : ℝ) * (t - 3 / 4) ^11 +
        (10901709 / 1600 : ℝ) * (t - 3 / 4) ^12 +
        (279531 / 80 : ℝ) * (t - 3 / 4) ^13 +
        (13311 / 10 : ℝ) * (t - 3 / 4) ^14 +
        (8874 / 25 : ℝ) * (t - 3 / 4) ^15 +
        (1479 / 25 : ℝ) * (t - 3 / 4) ^16 +
        (116 / 25 : ℝ) * (t - 3 / 4) ^ 17 := by
    ring
  have hpoly : 0 ≤ (29 / 25 : ℝ) *
      ((1 + 2 * t ^ 9) * (1 + 2 * t ^ 8)) -
      (1 + 18 * t ^ 8 - 16 * t ^ 9) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_ninePos : 1 ≤ ninePos := by
  norm_num [ninePos, nineCap, maximumUpperNine]

lemma complementCap_le_ninePos : 29 / 25 ≤ ninePos := by
  norm_num [ninePos, nineCap, maximumUpperNine]

lemma one_add_negNine_le_ninePos : 1 + 17 / 125 ≤ ninePos := by
  norm_num [ninePos, nineCap, maximumUpperNine]

lemma capNormNine_le_ninePos {t : ℝ} (ht : 0 ≤ t) :
    capNormNine t ≤ ninePos := by
  by_cases hsmall : t ≤ 3 / 4
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormNine 0 = 1 := by norm_num [capNormNine]
      rw [h0]
      exact one_le_ninePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelNine_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (4 / 3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fNine (1 / t) ≤ fNine r₀ := hmax hmem
      rw [fNine_inv_eq_capNormNine htpos] at hle
      have hup' : fNine r₀ ≤ nineCap := by simpa [nineCap] using hup
      dsimp [ninePos]
      linarith
  · have hlarge : 3 / 4 ≤ t := le_of_not_ge hsmall
    exact (capNormNine_le_complementCap hlarge).trans complementCap_le_ninePos

lemma power_mean_nine_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 8 + v ^ 8) ^ 9 ≤ 2 * (u ^ 9 + v ^ 9) ^ 8 := by
  have hfactor : 2 * (u ^ 9 + v ^ 9) ^ 8 - (u ^ 8 + v ^ 8) ^ 9 =
      (u - v) ^ 2 * (
        u ^ 70 + 2 * u ^ 69 * v + 3 * u ^ 68 * v ^ 2 + 4 * u ^ 67 * v ^ 3 +
        5 * u ^ 66 * v ^ 4 + 6 * u ^ 65 * v ^ 5 + 7 * u ^ 64 * v ^ 6 + 8 * u ^ 63 * v ^ 7 +
        8 * u ^ 61 * v ^ 9 + 16 * u ^ 60 * v ^ 10 + 24 * u ^ 59 * v ^ 11 + 32 * u ^ 58 * v ^ 12 +
        40 * u ^ 57 * v ^ 13 + 48 * u ^ 56 * v ^ 14 + 56 * u ^ 55 * v ^ 15 + 28 * u ^ 54 * v ^ 16 +
        28 * u ^ 52 * v ^ 18 + 56 * u ^ 51 * v ^ 19 + 84 * u ^ 50 * v ^ 20 + 112 * u ^ 49 * v ^ 21 +
        140 * u ^ 48 * v ^ 22 + 168 * u ^ 47 * v ^ 23 + 112 * u ^ 46 * v ^ 24 + 56 * u ^ 45 * v ^ 25 +
        56 * u ^ 43 * v ^ 27 + 112 * u ^ 42 * v ^ 28 + 168 * u ^ 41 * v ^ 29 + 224 * u ^ 40 * v ^ 30 +
        280 * u ^ 39 * v ^ 31 + 210 * u ^ 38 * v ^ 32 + 140 * u ^ 37 * v ^ 33 + 70 * u ^ 36 * v ^ 34 +
        70 * u ^ 34 * v ^ 36 + 140 * u ^ 33 * v ^ 37 + 210 * u ^ 32 * v ^ 38 + 280 * u ^ 31 * v ^ 39 +
        224 * u ^ 30 * v ^ 40 + 168 * u ^ 29 * v ^ 41 + 112 * u ^ 28 * v ^ 42 + 56 * u ^ 27 * v ^ 43 +
        56 * u ^ 25 * v ^ 45 + 112 * u ^ 24 * v ^ 46 + 168 * u ^ 23 * v ^ 47 + 140 * u ^ 22 * v ^ 48 +
        112 * u ^ 21 * v ^ 49 + 84 * u ^ 20 * v ^ 50 + 56 * u ^ 19 * v ^ 51 + 28 * u ^ 18 * v ^ 52 +
        28 * u ^ 16 * v ^ 54 + 56 * u ^ 15 * v ^ 55 + 48 * u ^ 14 * v ^ 56 + 40 * u ^ 13 * v ^ 57 +
        32 * u ^ 12 * v ^ 58 + 24 * u ^ 11 * v ^ 59 + 16 * u ^ 10 * v ^ 60 + 8 * u ^ 9 * v ^ 61 +
        8 * u ^ 7 * v ^ 63 + 7 * u ^ 6 * v ^ 64 + 6 * u ^ 5 * v ^ 65 + 5 * u ^ 4 * v ^ 66 +
        4 * u ^ 3 * v ^ 67 + 3 * u ^ 2 * v ^ 68 + 2 * u * v ^ 69 + v ^ 70) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 9 + v ^ 9) ^ 8 - (u ^ 8 + v ^ 8) ^ 9 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_nine_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 9 q a =
      9 / (∑ b ∈ t, (q a / q b) ^ 9) -
        8 / (∑ b ∈ t, (q a / q b) ^ 8) := by
  have hZ₈pos : 0 < ∑ b ∈ t, q b ^ (-8 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₉pos : 0 < ∑ b ∈ t, q b ^ (-9 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₈pos : 0 < ∑ b ∈ t, (q a / q b) ^ 8 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₉pos : 0 < ∑ b ∈ t, (q a / q b) ^ 9 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₈ (b : A) (hb : b ∈ t) : q b ^ (-8 : ℝ) = ((q b) ^ 8)⁻¹ := by
    rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₉ (b : A) (hb : b ∈ t) : q b ^ (-9 : ℝ) = ((q b) ^ 9)⁻¹ := by
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₈ : (∑ b ∈ t, (q a / q b) ^ 8) =
      q a ^ 8 * ∑ b ∈ t, q b ^ (-8 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 8) = ∑ b ∈ t, q a ^ 8 * ((q b) ^ 8)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 8 * ∑ b ∈ t, ((q b) ^ 8)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 8 * ∑ b ∈ t, q b ^ (-8 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₈ b hb).symm)
  have hN₉ : (∑ b ∈ t, (q a / q b) ^ 9) =
      q a ^ 9 * ∑ b ∈ t, q b ^ (-9 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 9) = ∑ b ∈ t, q a ^ 9 * ((q b) ^ 9)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 9 * ∑ b ∈ t, ((q b) ^ 9)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 9 * ∑ b ∈ t, q b ^ (-9 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₉ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₈, hN₉]
  field_simp [hZ₈pos.ne', hZ₉pos.ne', hN₈pos.ne', hN₉pos.ne']
  rw [hpow₈ a ha, hpow₉ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-nine coefficient using only the other entries' ratios. -/
lemma menuCoeff_nine_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 9 q a =
      9 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9) -
        8 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8) := by
  classical
  have hsum₈ : (∑ b ∈ t, (q a / q b) ^ 8) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 8) =
          (q a / q a) ^ 8 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 8) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 8 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₉ : (∑ b ∈ t, (q a / q b) ^ 9) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 9) =
          (q a / q a) ^ 9 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 9) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_nine_eq_normalized ht hq ha
  rwa [hsum₈, hsum₉] at hcoeff

/-- Every exponent-nine coefficient on at most three actions is at most
`ninePos`. -/
lemma menuCoeff_nine_le_ninePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 9 q a ≤ ninePos := by
  classical
  rw [menuCoeff_nine_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormNine] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 8) (c := ninePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_nine_two hu hv)
      (fun u hu => by simpa [capNormNine] using capNormNine_le_ninePos hu))



end SafeAgents.Rough.Cap4.ThreeActionNineM7

namespace SafeAgents.Rough.Cap4.ThreeActionNineM7

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_eight_div_sum_neg_nine {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-8 : ℝ)) / (∑ a ∈ t, q a ^ (-9 : ℝ)) := by
  have hZ₉ : 0 < ∑ a ∈ t, q a ^ (-9 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-9 : ℝ) ≤ q a ^ (-8 : ℝ) := by
    intro a ha
    rw [show (-8 : ℝ) = 1 + (-9) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₉).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_nine_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 9 q a =
      (q a ^ (-9 : ℝ) / (∑ b ∈ t, q b ^ (-9 : ℝ))) *
        (9 - 8 * q a / ((∑ b ∈ t, q b ^ (-8 : ℝ)) /
          (∑ b ∈ t, q b ^ (-9 : ℝ)))) := by
  have hZ₈ : 0 < ∑ b ∈ t, q b ^ (-8 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₉ : 0 < ∑ b ∈ t, q b ^ (-9 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-8 : ℝ) = q a * q a ^ (-9 : ℝ) := by
    rw [show (-8 : ℝ) = 1 + (-9) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₈.ne', hZ₉.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 81/64`. -/
lemma rpow_neg_nine_mul_le {{x : ℝ}} (hx : 9 / 8 ≤ x) :
    x ^ (-9 : ℝ) * (8 * x - 9) ≤ (8 / 9) ^ 17 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-9 : ℝ) = (x ^ (9 : ℕ))⁻¹ := by
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (9 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (8 / 9 : ℝ) ^ 17 * x ^ 9 - (8 * x - 9) =
      ((64 * x - 81) ^ 2 * (549755813888 * x ^ 7 + 1391569403904 * x ^ 6 +
        2641807540224 * x ^ 5 + 4458050224128 * x ^ 4 +
        7052774768640 * x ^ 3 + 10711401679872 * x ^ 2 +
        15816054042936 * x + 22876792454961)) / 16677181699666569 := by
    ring
  have hnonneg : 0 ≤ (8 / 9 : ℝ) ^ 17 * x ^ 9 - (8 * x - 9) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_nine_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 9 q a ≤ (8 / 9) ^ 17 := by
  let Z₈ : ℝ := ∑ b ∈ t, q b ^ (-8 : ℝ)
  let Z₉ : ℝ := ∑ b ∈ t, q b ^ (-9 : ℝ)
  let μ : ℝ := Z₈ / Z₉
  let x : ℝ := q a / q a₀
  have hZ₈ : 0 < Z₈ := by
    dsimp [Z₈]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₉ : 0 < Z₉ := by
    dsimp [Z₉]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₈ hZ₉
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₈, Z₉]
    exact min_le_sum_neg_eight_div_sum_neg_nine ht hq hmin
  have hZ₉min : q a₀ ^ (-9 : ℝ) ≤ Z₉ := by
    dsimp [Z₉]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 9 q a =
      (q a ^ (-9 : ℝ) / Z₉) * (9 - 8 * q a / μ) := by
    dsimp [μ, Z₈, Z₉]
    exact menuCoeff_nine_eq_ratio ht hq ha
  have hM : 0 ≤ (8 / 9 : ℝ) ^ 17 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 9 q a
  · linarith
  have hcneg : menuCoeff t 9 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-9 : ℝ) / Z₉ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₉
  have hbracket : 9 - 8 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-9 : ℝ) / Z₉) * (9 - 8 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (9 : ℝ) / 8 < q a / μ := by
    have h1 : 9 < (8 * q a) / μ := by linarith [hbracket]
    have h2 : 9 * μ < 8 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 9 / 8 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-9 : ℝ) = q a₀ ^ (-9 : ℝ) * x ^ (-9 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-9 : ℝ) / Z₉ ≤ x ^ (-9 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₉).2
    have hmul := mul_le_mul_of_nonneg_right hZ₉min
      (Real.rpow_nonneg hx0.le (-9 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 8 * q a / q a₀ - 9 = 8 * x - 9 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-9 : ℝ) / Z₉) * (9 - 8 * q a / μ)) =
        (q a ^ (-9 : ℝ) / Z₉) * (8 * q a / μ - 9) := by ring
    _ ≤ (q a ^ (-9 : ℝ) / Z₉) * (8 * q a / q a₀ - 9) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 8 * q a / μ = 8 * (q a / μ) := by ring
      have h2q0 : 8 * q a / q a₀ = 8 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-9 : ℝ) / Z₉) * (8 * x - 9) := by rw [hfactor]
    _ ≤ x ^ (-9 : ℝ) * (8 * x - 9) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (8 / 9) ^ 17 := rpow_neg_nine_mul_le hx

lemma neg_nine_constant_le_17_125 : (8 / 9 : ℝ) ^ 17 ≤ 17 / 125 := by
  norm_num

/-- The exponent-nine constant is slightly larger than the exponent-eight
shortcut `27/200`, so the exact constant (or a larger rational) is necessary. -/
lemma neg_nine_constant_gt_27_200 : 27 / 200 < (8 / 9 : ℝ) ^ 17 := by
  norm_num

lemma sum_abs_menuCoeff_nine_le_nineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 9 q a|) ≤ nineCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * ninePos - 1 = nineCap := by
    dsimp [ninePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 9 q a) ht hcard (sum_menuCoeff ht hq)
    (P := ninePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_nine_le_ninePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_nine_le ht hq ha₀ hmin ha).trans
      neg_nine_constant_le_17_125)
    one_le_ninePos one_add_negNine_le_ninePos

lemma menuMeanBound_fin_three_nine_nineCap :
    MenuMeanBound (Fin 3) 3 9 nineCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_nine_le_nineCap ht hcard hq

lemma universalMenuBound_three_nine_nineCap :
    UniversalMenuBound 3 9 nineCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_nine_le_nineCap ht hcard hq

lemma sharpMenuConstant_three_nine_le_nineCap :
    sharpMenuConstant 3 9 ≤ nineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_nine_nineCap

noncomputable def nineRationalWitnessValue : ℝ := fNine maximizerUpperNine

lemma sum_abs_menuCoeff_nine_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 9
      (witnessQ maximizerUpperNine) a|) = nineRationalWitnessValue := by
  rw [sum_abs_menuCoeff_nine_twoLevel_of_four_thirds_le
    (by norm_num [maximizerUpperNine] : 4 / 3 ≤ maximizerUpperNine)]
  rfl

lemma nineRationalWitnessValue_le_sharpMenuConstant :
    nineRationalWitnessValue ≤ sharpMenuConstant 3 9 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 9) (c := nineRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperNine)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperNine]) i)
    sum_abs_menuCoeff_nine_twoLevel_maximizerUpper

lemma nineWitnessValue_le_nineRationalWitnessValue :
    nineWitnessValue ≤ nineRationalWitnessValue := by
  norm_num [nineWitnessValue, maximumLowerNine, nineRationalWitnessValue,
    fNine, fNineNum, fNineDen, maximizerUpperNine]

lemma nineWitnessValue_le_sharpMenuConstant :
    nineWitnessValue ≤ sharpMenuConstant 3 9 :=
  nineWitnessValue_le_nineRationalWitnessValue.trans
    nineRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_nine_bracket_nineCap :
    nineWitnessValue ≤ sharpMenuConstant 3 9 ∧
      sharpMenuConstant 3 9 ≤ nineCap :=
  ⟨nineWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_nine_le_nineCap⟩

lemma nineCap_bracket_width :
    nineCap - nineWitnessValue = 1 / 50000000000000 := by
  norm_num [nineCap, nineWitnessValue, maximumUpperNine, maximumLowerNine]

lemma nineCap_eq_explicit : nineCap = 132616286271975 / 100000000000000 := by
  rfl

lemma ninePos_eq_explicit : ninePos = 232616286271975 / 200000000000000 := by
  norm_num [ninePos, nineCap, maximumUpperNine]

lemma nineCap_lt_four_thirds : nineCap < 4 / 3 := by
  norm_num [nineCap, maximumUpperNine]

lemma sharpMenuConstant_three_nine_lt_four_thirds :
    sharpMenuConstant 3 9 < 4 / 3 :=
  sharpMenuConstant_three_nine_le_nineCap.trans_lt nineCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_nine_explicit :
    MenuMeanBound (Fin 3) 3 9 (132616286271975 / 100000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_nine_le_nineCap (A := Fin 3) ht hcard hq
  norm_num [nineCap, maximumUpperNine] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_nine_bracket_explicit :
    (132616286271973 / 100000000000000 : ℝ) ≤ sharpMenuConstant 3 9 ∧
      sharpMenuConstant 3 9 ≤ 132616286271975 / 100000000000000 := by
  simpa only [nineWitnessValue, nineCap, maximumLowerNine, maximumUpperNine] using
    sharpMenuConstant_three_nine_bracket_nineCap

end SafeAgents.Rough.Cap4.ThreeActionNineM7

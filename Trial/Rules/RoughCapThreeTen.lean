import Trial.Rules.RoughCapThreeEight
import Trial.Rules.RoughCapThreePowerMeanPropagation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent ten: exact two-level scalar classification

The exponent-ten maximizer lies below `3/2`, so the classified domain is
`[5/4, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

set_option maxHeartbeats 16000000

noncomputable def fTenNum (r : ℝ) : ℝ :=
  r ^ 19 + 38 * r ^ 10 - 38 * r ^ 9 - 4

noncomputable def fTenDen (r : ℝ) : ℝ := (r ^ 10 + 2) * (r ^ 9 + 2)

noncomputable def fTen (r : ℝ) : ℝ := fTenNum r / fTenDen r

noncomputable def critTen (r : ℝ) : ℝ :=
  81 * r ^ 20 - 100 * r ^ 19 - 76 * r ^ 10 - 400 * r + 324

noncomputable def critTenDeriv (r : ℝ) : ℝ :=
  1620 * r ^ 19 - 1900 * r ^ 18 - 760 * r ^ 9 - 400

noncomputable def capNormTen (t : ℝ) : ℝ :=
  10 / (1 + 2 * t ^ 10) - 9 / (1 + 2 * t ^ 9)

lemma menuCoeff_ten_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 10 (witnessQ r) a =
      if a = 0 then
        r ^ 9 * (r ^ 10 + 20 * r - 18) / ((r ^ 10 + 2) * (r ^ 9 + 2))
      else
        (-9 * r ^ 10 + 10 * r ^ 9 + 2) / ((r ^ 10 + 2) * (r ^ 9 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critTenDeriv_pos_of_five_quarters_le {r : ℝ} (hr : 5 / 4 ≤ r) :
    0 < critTenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h9 : (5 / 4 : ℝ) ^ 9 ≤ r ^ 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 9
    norm_num at h ⊢
    exact h
  have h9' : (5 / 4 : ℝ) ^ 9 * r ^ 9 ≤ r ^ 18 := by
    calc
      (5 / 4 : ℝ) ^ 9 * r ^ 9 ≤ r ^ 9 * r ^ 9 :=
        mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = r ^ 18 := by ring
  have hlin : (125 : ℝ) ≤ 1620 * r - 1900 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 18)
  have hprod := mul_le_mul_of_nonneg_left h9' (by norm_num : (0 : ℝ) ≤ 125)
  have hA : (900 : ℝ) ≤ 125 * (5 / 4 : ℝ) ^ 9 := by norm_num
  have hcoef := mul_le_mul_of_nonneg_right hA (pow_nonneg hr0 9)
  have hlow : 900 * r ^ 9 ≤ (1620 * r - 1900) * r ^ 18 := by
    calc
      900 * r ^ 9 ≤ (125 * (5 / 4 : ℝ) ^ 9) * r ^ 9 := hcoef
      _ = 125 * ((5 / 4 : ℝ) ^ 9 * r ^ 9) := by ring
      _ ≤ 125 * r ^ 18 := hprod
      _ ≤ (1620 * r - 1900) * r ^ 18 := hmul
  have hidentity : (1620 * r - 1900) * r ^ 18 =
      1620 * r ^ 19 - 1900 * r ^ 18 := by ring
  rw [hidentity] at hlow
  have hmargin : (400 : ℝ) < 140 * (5 / 4 : ℝ) ^ 9 := by norm_num
  have hmargin' : 140 * (5 / 4 : ℝ) ^ 9 ≤ 140 * r ^ 9 :=
    mul_le_mul_of_nonneg_left h9 (by norm_num)
  unfold critTenDeriv
  linarith

lemma ten_negative_numerator_neg {r : ℝ} (hr : 5 / 4 ≤ r) :
    -9 * r ^ 10 + 10 * r ^ 9 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h9 : (5 / 4 : ℝ) ^ 9 ≤ r ^ 9 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 9
    norm_num at h ⊢
    exact h
  have hlin : (5 / 4 : ℝ) ≤ 9 * r - 10 := by linarith
  have hprod : (5 / 4 : ℝ) ^ 9 * (5 / 4) ≤ r ^ 9 * (9 * r - 10) :=
    mul_le_mul h9 hlin (by norm_num) (by positivity)
  have hfactor : -9 * r ^ 10 + 10 * r ^ 9 + 2 =
      2 - r ^ 9 * (9 * r - 10) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fTenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTenDen r := by
  unfold fTenDen
  positivity

lemma fTen_inv_eq_capNormTen {t : ℝ} (ht : 0 < t) :
    fTen (1 / t) = 2 * capNormTen t - 1 := by
  unfold fTen fTenNum fTenDen capNormTen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 5/4`, the exponent-ten absolute coefficient sum is `fTen`. -/
lemma sum_abs_menuCoeff_ten_twoLevel_of_five_quarters_le {r : ℝ}
    (hr : 5 / 4 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 10
      (witnessQ r) a|) = fTen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 10 + 2) * (r ^ 9 + 2) := by positivity
  have hc0num : 0 < r ^ 9 * (r ^ 10 + 20 * r - 18) := by
    apply mul_pos (pow_pos hrpos 9)
    nlinarith [pow_pos hrpos 10]
  have hc0 : 0 < r ^ 9 * (r ^ 10 + 20 * r - 18) /
      ((r ^ 10 + 2) * (r ^ 9 + 2)) := div_pos hc0num hD
  have hcrnum : -9 * r ^ 10 + 10 * r ^ 9 + 2 < 0 :=
    ten_negative_numerator_neg hr
  have hcr : (-(9 * r ^ 10) + 10 * r ^ 9 + 2) /
      ((r ^ 10 + 2) * (r ^ 9 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_ten_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTen fTenNum fTenDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fTenNum (r : ℝ) :
    HasDerivAt fTenNum (19 * r ^ 18 + 380 * r ^ 9 - 342 * r ^ 8) r := by
  unfold fTenNum
  convert (((hasDerivAt_pow 19 r).add ((hasDerivAt_pow 10 r).const_mul (38 : ℝ))).sub
    ((hasDerivAt_pow 9 r).const_mul (38 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTen
      (-4 * r ^ 8 * critTen r / ((r ^ 10 + 2) ^ 2 * (r ^ 9 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTenNum (19 * r ^ 18 + 380 * r ^ 9 - 342 * r ^ 8) r :=
    hasDerivAt_fTenNum r
  have hD : HasDerivAt fTenDen
      ((10 * r ^ 9) * (r ^ 9 + 2) + (r ^ 10 + 2) * (9 * r ^ 8)) r := by
    unfold fTenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 10 + 2) (10 * r ^ 9) r := by
      simpa using (hasDerivAt_pow 10 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 9 + 2) (9 * r ^ 8) r := by
      simpa using (hasDerivAt_pow 9 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTenDen r ≠ 0 := (fTenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTen
  refine h.congr_deriv ?_
  unfold critTen fTenNum fTenDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critTen (r : ℝ) :
    HasDerivAt critTen (critTenDeriv r) r := by
  unfold critTen critTenDeriv
  convert (((((hasDerivAt_pow 20 r).const_mul (81 : ℝ)).sub
    ((hasDerivAt_pow 19 r).const_mul (100 : ℝ))).sub
    ((hasDerivAt_pow 10 r).const_mul (76 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (400 : ℝ))) |>.add_const 324 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTen : StrictMonoOn critTen (Set.Ici (5 / 4 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (5 / 4 : ℝ))
  · intro r _
    exact (hasDerivAt_critTen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTen r).hasDerivWithinAt
  · intro r hr
    have hr' : 5 / 4 ≤ r := interior_subset hr
    exact critTenDeriv_pos_of_five_quarters_le hr'

noncomputable def maximizerLowerTen : ℝ := 132272776959149 / 100000000000000
noncomputable def maximizerUpperTen : ℝ := 132272776959150 / 100000000000000

lemma maximizerTen_interval_width :
    maximizerUpperTen - maximizerLowerTen = 1 / 100000000000000 := by
  norm_num [maximizerUpperTen, maximizerLowerTen]

lemma critTen_lower_neg : critTen maximizerLowerTen < 0 := by
  norm_num [critTen, maximizerLowerTen]

lemma critTen_upper_pos : 0 < critTen maximizerUpperTen := by
  norm_num [critTen, maximizerUpperTen]

lemma exists_critTen_root :
    ∃ r ∈ Ioo maximizerLowerTen maximizerUpperTen, critTen r = 0 := by
  have hcont : ContinuousOn critTen
      (Icc maximizerLowerTen maximizerUpperTen) := by
    unfold critTen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTen maximizerLowerTen)
      (critTen maximizerUpperTen) := by
    constructor
    · exact critTen_lower_neg.le
    · exact critTen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTen, maximizerUpperTen] :
      maximizerLowerTen ≤ maximizerUpperTen) hcont hzero
  have hrlow : r ≠ maximizerLowerTen := by
    intro h
    subst r
    exact (ne_of_lt critTen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTen := by
    intro h
    subst r
    exact (ne_of_gt critTen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTen_neg_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critTen r₀ = 0) : critTen r < 0 := by
  have hlt := strictMonoOn_critTen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTen_pos_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critTen r₀ = 0) : 0 < critTen r := by
  have hlt := strictMonoOn_critTen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTen_Ici : ContinuousOn fTen (Set.Ici (5 / 4 : ℝ)) := by
  intro r hr
  change 5 / 4 ≤ r at hr
  exact (hasDerivAt_fTen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTen_pos_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critTen r₀ = 0) : 0 < deriv fTen r := by
  rw [(hasDerivAt_fTen (by linarith : 0 < r)).deriv]
  have hcrit := critTen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 8 * critTen r := by
    have hpos : 0 < (4 * r ^ 8) * (-critTen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTen_neg_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critTen r₀ = 0) : deriv fTen r < 0 := by
  rw [(hasDerivAt_fTen (by linarith : 0 < r)).deriv]
  have hcrit := critTen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 8 * critTen r < 0 := by
    have hpos : 0 < (4 * r ^ 8) * critTen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTen maximizerUpperTen,
      critTen r₀ = 0 ∧
      IsMaxOn fTen (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fTen r < fTen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTen_root
  have hr₀2 : 5 / 4 ≤ r₀ := by
    have hlow : 5 / 4 ≤ maximizerLowerTen := by
      norm_num [maximizerLowerTen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTen (Icc (5 / 4 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (5 / 4 : ℝ) r₀)
    · exact continuousOn_fTen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 5 / 4 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (5 / 4 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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

noncomputable def criticalValueTenNum (r : ℝ) : ℝ :=
  19 * r ^ 10 + 380 * r - 342

noncomputable def criticalValueTenDen (r : ℝ) : ℝ :=
  19 * r ^ 10 + 20 * r + 18

noncomputable def criticalValueTen (r : ℝ) : ℝ :=
  criticalValueTenNum r / criticalValueTenDen r

lemma criticalValueTenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTenDen r := by
  unfold criticalValueTenDen
  positivity

lemma fTen_eq_criticalValueTen_of_critTen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTen r = 0) : fTen r = criticalValueTen r := by
  have hD : 0 < fTenDen r := fTenDen_pos hr
  have hB : 0 < criticalValueTenDen r := criticalValueTenDen_pos hr.le
  change fTenNum r / fTenDen r = criticalValueTenNum r / criticalValueTenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTenNum r * criticalValueTenDen r -
      criticalValueTenNum r * fTenDen r = 4 * critTen r := by
    unfold fTenNum fTenDen criticalValueTenNum criticalValueTenDen critTen
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueTenNum (r : ℝ) :
    HasDerivAt criticalValueTenNum (190 * r ^ 9 + 380) r := by
  unfold criticalValueTenNum
  convert (((hasDerivAt_pow 10 r).const_mul (19 : ℝ)).add
    ((hasDerivAt_id r).const_mul (380 : ℝ))) |>.sub_const 342 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTenDen (r : ℝ) :
    HasDerivAt criticalValueTenDen (190 * r ^ 9 + 20) r := by
  unfold criticalValueTenDen
  convert (((hasDerivAt_pow 10 r).const_mul (19 : ℝ)).add
    ((hasDerivAt_id r).const_mul (20 : ℝ))) |>.add_const 18 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTen
      (6840 * (-9 * r ^ 10 + 10 * r ^ 9 + 2) / (criticalValueTenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTenNum (190 * r ^ 9 + 380) r :=
    hasDerivAt_criticalValueTenNum r
  have hD : HasDerivAt criticalValueTenDen (190 * r ^ 9 + 20) r :=
    hasDerivAt_criticalValueTenDen r
  have hne : criticalValueTenDen r ≠ 0 := (criticalValueTenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTen
  refine h.congr_deriv ?_
  have hB : 0 < 19 * r ^ 10 + 20 * r + 18 := by positivity
  unfold criticalValueTenNum criticalValueTenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTen :
    StrictAntiOn criticalValueTen (Set.Ici (5 / 4 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (5 / 4 : ℝ))
  · intro r hr
    change 5 / 4 ≤ r at hr
    exact (hasDerivAt_criticalValueTen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 5 / 4 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTen hr0).deriv]
    have hnum : 6840 * (-9 * r ^ 10 + 10 * r ^ 9 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (ten_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTenDen_pos hr0))

noncomputable def maximumLowerTen : ℝ := 132639541686270 / 100000000000000
noncomputable def maximumUpperTen : ℝ := 132639541686272 / 100000000000000
noncomputable def tenWitnessValue : ℝ := maximumLowerTen
noncomputable def tenCap : ℝ := maximumUpperTen
noncomputable def tenPos : ℝ := (tenCap + 1) / 2

lemma maximumLowerTen_le_criticalValueTen_upper :
    maximumLowerTen ≤ criticalValueTen maximizerUpperTen := by
  norm_num [maximumLowerTen, criticalValueTen, criticalValueTenNum,
    criticalValueTenDen, maximizerUpperTen]

lemma criticalValueTen_lower_le_maximumUpperTen :
    criticalValueTen maximizerLowerTen ≤ maximumUpperTen := by
  norm_num [maximumUpperTen, criticalValueTen, criticalValueTenNum,
    criticalValueTenDen, maximizerLowerTen]

lemma fTen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTen maximizerUpperTen)
    (hroot : critTen r₀ = 0) :
    maximumLowerTen ≤ fTen r₀ ∧ fTen r₀ ≤ maximumUpperTen := by
  have hLdom : 5 / 4 ≤ maximizerLowerTen := by
    norm_num [maximizerLowerTen]
  have hUdom : 5 / 4 ≤ maximizerUpperTen := by
    norm_num [maximizerUpperTen]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTen_eq_criticalValueTen_of_critTen_eq_zero hrpos hroot
  have hlower : criticalValueTen maximizerUpperTen ≤ fTen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTen hrdom hUdom hr₀.2).le
  have hupper : fTen r₀ ≤ criticalValueTen maximizerLowerTen := by
    rw [hid]
    exact (strictAntiOn_criticalValueTen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTen_le_criticalValueTen_upper.trans hlower,
    hupper.trans criticalValueTen_lower_le_maximumUpperTen⟩

theorem exists_twoLevelTen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTen maximizerUpperTen,
      critTen r₀ = 0 ∧
      IsMaxOn fTen (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fTen r < fTen r₀) ∧
      maximumLowerTen ≤ fTen r₀ ∧ fTen r₀ ≤ maximumUpperTen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTen_unique_maximizer
  have hbounds := fTen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTen_value_width :
    maximumUpperTen - maximumLowerTen = 1 / 50000000000000 := by
  norm_num [maximumUpperTen, maximumLowerTen]

lemma fTen_le_sharpMenuConstant {r : ℝ} (hr : 5 / 4 ≤ r) :
    fTen r ≤ sharpMenuConstant 3 10 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 10) (c := fTen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_ten_twoLevel_of_five_quarters_le hr)

lemma maximumLowerTen_le_sharpMenuConstant :
    maximumLowerTen ≤ sharpMenuConstant 3 10 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTen_root
  have hLdom : 5 / 4 ≤ maximizerLowerTen := by
    norm_num [maximizerLowerTen]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTen_maximizer_value_bounds hr₀ hroot).1.trans
    (fTen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTenM8

namespace SafeAgents.Rough.Cap4.ThreeActionTenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Outside the classified region, the normalized coefficient is at most
`29/25`.  Every coefficient after shifting by `4/5` is nonnegative. -/
lemma capNormTen_le_complementCap {t : ℝ} (ht : 4 / 5 ≤ t) :
    capNormTen t ≤ 29 / 25 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₀ : 0 < 1 + 2 * t ^ 10 := by positivity
  have h₉ : 0 < 1 + 2 * t ^ 9 := by positivity
  have hg : capNormTen t =
      (1 + 20 * t ^ 9 - 18 * t ^ 10) /
        ((1 + 2 * t ^ 10) * (1 + 2 * t ^ 9)) := by
    unfold capNormTen
    field_simp [h₁₀.ne', h₉.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₀ h₉)]
  have hu : 0 ≤ t - 4 / 5 := by linarith
  have hcert : (29 / 25 : ℝ) *
        ((1 + 2 * t ^ 10) * (1 + 2 * t ^ 9)) -
        (1 + 20 * t ^ 9 - 18 * t ^ 10) =
        (17043782518004/476837158203125 : ℝ) +
        (206497726726144/95367431640625 : ℝ) * (t - 4 / 5) ^ 1 +
        (720939885133824/19073486328125 : ℝ) * (t - 4 / 5) ^ 2 +
        (948371503939584/3814697265625 : ℝ) * (t - 4 / 5) ^ 3 +
        (779291503939584/762939453125 : ℝ) * (t - 4 / 5) ^ 4 +
        (478880627954688/152587890625 : ℝ) * (t - 4 / 5) ^ 5 +
        (241347532973568/30517578125 : ℝ) * (t - 4 / 5) ^ 6 +
        (103196711737728/6103515625 : ℝ) * (t - 4 / 5) ^ 7 +
        (37332595026648/1220703125 : ℝ) * (t - 4 / 5) ^ 8 +
        (11271752126198/244140625 : ℝ) * (t - 4 / 5) ^ 9 +
        (2810087445612/48828125 : ℝ) * (t - 4 / 5) ^ 10 +
        (574587666432/9765625 : ℝ) * (t - 4 / 5) ^ 11 +
        (95764611072/1953125 : ℝ) * (t - 4 / 5) ^ 12 +
        (12891389952/390625 : ℝ) * (t - 4 / 5) ^ 13 +
        (1381220352/78125 : ℝ) * (t - 4 / 5) ^ 14 +
        (115101696/15625 : ℝ) * (t - 4 / 5) ^ 15 +
        (7193856/3125 : ℝ) * (t - 4 / 5) ^ 16 +
        (317376/625 : ℝ) * (t - 4 / 5) ^ 17 +
        (8816/125 : ℝ) * (t - 4 / 5) ^ 18 +
        (116/25 : ℝ) * (t - 4 / 5) ^ 19 := by
    ring
  have hpoly : 0 ≤ (29 / 25 : ℝ) *
      ((1 + 2 * t ^ 10) * (1 + 2 * t ^ 9)) -
      (1 + 20 * t ^ 9 - 18 * t ^ 10) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_tenPos : 1 ≤ tenPos := by
  norm_num [tenPos, tenCap, maximumUpperTen]

lemma complementCap_le_tenPos : 29 / 25 ≤ tenPos := by
  norm_num [tenPos, tenCap, maximumUpperTen]

lemma one_add_negTen_le_tenPos : 1 + 17 / 125 ≤ tenPos := by
  norm_num [tenPos, tenCap, maximumUpperTen]

lemma capNormTen_le_tenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTen t ≤ tenPos := by
  by_cases hsmall : t ≤ 4 / 5
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTen 0 = 1 := by norm_num [capNormTen]
      rw [h0]
      exact one_le_tenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (5 / 4 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTen (1 / t) ≤ fTen r₀ := hmax hmem
      rw [fTen_inv_eq_capNormTen htpos] at hle
      have hup' : fTen r₀ ≤ tenCap := by simpa [tenCap] using hup
      dsimp [tenPos]
      linarith
  · have hlarge : 4 / 5 ≤ t := le_of_not_ge hsmall
    exact (capNormTen_le_complementCap hlarge).trans complementCap_le_tenPos

lemma power_mean_ten_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 9 + v ^ 9) ^ 10 ≤ 2 * (u ^ 10 + v ^ 10) ^ 9 := by
  have hfactor : 2 * (u ^ 10 + v ^ 10) ^ 9 - (u ^ 9 + v ^ 9) ^ 10 =
      (u - v) ^ 2 * (
        u ^ 88 + 2 * u ^ 87 * v ^ 1 + 3 * u ^ 86 * v ^ 2 + 4 * u ^ 85 * v ^ 3 + 5 * u ^ 84 * v ^ 4 +
        6 * u ^ 83 * v ^ 5 + 7 * u ^ 82 * v ^ 6 + 8 * u ^ 81 * v ^ 7 + 9 * u ^ 80 * v ^ 8 + 9 * u ^ 78 * v ^ 10 +
        18 * u ^ 77 * v ^ 11 + 27 * u ^ 76 * v ^ 12 + 36 * u ^ 75 * v ^ 13 + 45 * u ^ 74 * v ^ 14 +
        54 * u ^ 73 * v ^ 15 + 63 * u ^ 72 * v ^ 16 + 72 * u ^ 71 * v ^ 17 + 36 * u ^ 70 * v ^ 18 +
        36 * u ^ 68 * v ^ 20 + 72 * u ^ 67 * v ^ 21 + 108 * u ^ 66 * v ^ 22 + 144 * u ^ 65 * v ^ 23 +
        180 * u ^ 64 * v ^ 24 + 216 * u ^ 63 * v ^ 25 + 252 * u ^ 62 * v ^ 26 + 168 * u ^ 61 * v ^ 27 +
        84 * u ^ 60 * v ^ 28 + 84 * u ^ 58 * v ^ 30 + 168 * u ^ 57 * v ^ 31 + 252 * u ^ 56 * v ^ 32 +
        336 * u ^ 55 * v ^ 33 + 420 * u ^ 54 * v ^ 34 + 504 * u ^ 53 * v ^ 35 + 378 * u ^ 52 * v ^ 36 +
        252 * u ^ 51 * v ^ 37 + 126 * u ^ 50 * v ^ 38 + 126 * u ^ 48 * v ^ 40 + 252 * u ^ 47 * v ^ 41 +
        378 * u ^ 46 * v ^ 42 + 504 * u ^ 45 * v ^ 43 + 630 * u ^ 44 * v ^ 44 + 504 * u ^ 43 * v ^ 45 +
        378 * u ^ 42 * v ^ 46 + 252 * u ^ 41 * v ^ 47 + 126 * u ^ 40 * v ^ 48 + 126 * u ^ 38 * v ^ 50 +
        252 * u ^ 37 * v ^ 51 + 378 * u ^ 36 * v ^ 52 + 504 * u ^ 35 * v ^ 53 + 420 * u ^ 34 * v ^ 54 +
        336 * u ^ 33 * v ^ 55 + 252 * u ^ 32 * v ^ 56 + 168 * u ^ 31 * v ^ 57 + 84 * u ^ 30 * v ^ 58 +
        84 * u ^ 28 * v ^ 60 + 168 * u ^ 27 * v ^ 61 + 252 * u ^ 26 * v ^ 62 + 216 * u ^ 25 * v ^ 63 +
        180 * u ^ 24 * v ^ 64 + 144 * u ^ 23 * v ^ 65 + 108 * u ^ 22 * v ^ 66 + 72 * u ^ 21 * v ^ 67 +
        36 * u ^ 20 * v ^ 68 + 36 * u ^ 18 * v ^ 70 + 72 * u ^ 17 * v ^ 71 + 63 * u ^ 16 * v ^ 72 +
        54 * u ^ 15 * v ^ 73 + 45 * u ^ 14 * v ^ 74 + 36 * u ^ 13 * v ^ 75 + 27 * u ^ 12 * v ^ 76 +
        18 * u ^ 11 * v ^ 77 + 9 * u ^ 10 * v ^ 78 + 9 * u ^ 8 * v ^ 80 + 8 * u ^ 7 * v ^ 81 + 7 * u ^ 6 * v ^ 82 +
        6 * u ^ 5 * v ^ 83 + 5 * u ^ 4 * v ^ 84 + 4 * u ^ 3 * v ^ 85 + 3 * u ^ 2 * v ^ 86 + 2 * u ^ 1 * v ^ 87 +
        v ^ 88) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 10 + v ^ 10) ^ 9 - (u ^ 9 + v ^ 9) ^ 10 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_ten_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 10 q a =
      10 / (∑ b ∈ t, (q a / q b) ^ 10) -
        9 / (∑ b ∈ t, (q a / q b) ^ 9) := by
  have hZ₈pos : 0 < ∑ b ∈ t, q b ^ (-9 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₉pos : 0 < ∑ b ∈ t, q b ^ (-10 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₈pos : 0 < ∑ b ∈ t, (q a / q b) ^ 9 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₉pos : 0 < ∑ b ∈ t, (q a / q b) ^ 10 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₈ (b : A) (hb : b ∈ t) : q b ^ (-9 : ℝ) = ((q b) ^ 9)⁻¹ := by
    rw [show (-9 : ℝ) = -((9 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₉ (b : A) (hb : b ∈ t) : q b ^ (-10 : ℝ) = ((q b) ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₈ : (∑ b ∈ t, (q a / q b) ^ 9) =
      q a ^ 9 * ∑ b ∈ t, q b ^ (-9 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 9) = ∑ b ∈ t, q a ^ 9 * ((q b) ^ 9)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 9 * ∑ b ∈ t, ((q b) ^ 9)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 9 * ∑ b ∈ t, q b ^ (-9 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₈ b hb).symm)
  have hN₉ : (∑ b ∈ t, (q a / q b) ^ 10) =
      q a ^ 10 * ∑ b ∈ t, q b ^ (-10 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 10) = ∑ b ∈ t, q a ^ 10 * ((q b) ^ 10)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 10 * ∑ b ∈ t, ((q b) ^ 10)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 10 * ∑ b ∈ t, q b ^ (-10 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₉ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₈, hN₉]
  field_simp [hZ₈pos.ne', hZ₉pos.ne', hN₈pos.ne', hN₉pos.ne']
  rw [hpow₈ a ha, hpow₉ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-ten coefficient using only the other entries' ratios. -/
lemma menuCoeff_ten_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 10 q a =
      10 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10) -
        9 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9) := by
  classical
  have hsum₈ : (∑ b ∈ t, (q a / q b) ^ 9) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 9) =
          (q a / q a) ^ 9 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 9) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 9 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₉ : (∑ b ∈ t, (q a / q b) ^ 10) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 10) =
          (q a / q a) ^ 10 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 10) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_ten_eq_normalized ht hq ha
  rwa [hsum₈, hsum₉] at hcoeff

/-- Every exponent-ten coefficient on at most three actions is at most
`tenPos`. -/
lemma menuCoeff_ten_le_tenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 10 q a ≤ tenPos := by
  classical
  rw [menuCoeff_ten_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 9) (c := tenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_ten_two hu hv)
      (fun u hu => by simpa [capNormTen] using capNormTen_le_tenPos hu))



end SafeAgents.Rough.Cap4.ThreeActionTenM8

namespace SafeAgents.Rough.Cap4.ThreeActionTenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_nine_div_sum_neg_ten {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-9 : ℝ)) / (∑ a ∈ t, q a ^ (-10 : ℝ)) := by
  have hZ₉ : 0 < ∑ a ∈ t, q a ^ (-10 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-10 : ℝ) ≤ q a ^ (-9 : ℝ) := by
    intro a ha
    rw [show (-9 : ℝ) = 1 + (-10) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₉).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_ten_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 10 q a =
      (q a ^ (-10 : ℝ) / (∑ b ∈ t, q b ^ (-10 : ℝ))) *
        (10 - 9 * q a / ((∑ b ∈ t, q b ^ (-9 : ℝ)) /
          (∑ b ∈ t, q b ^ (-10 : ℝ)))) := by
  have hZ₈ : 0 < ∑ b ∈ t, q b ^ (-9 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₉ : 0 < ∑ b ∈ t, q b ^ (-10 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-9 : ℝ) = q a * q a ^ (-10 : ℝ) := by
    rw [show (-9 : ℝ) = 1 + (-10) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₈.ne', hZ₉.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 100/81`. -/
lemma rpow_neg_ten_mul_le {x : ℝ} (hx : 10 / 9 ≤ x) :
    x ^ (-10 : ℝ) * (9 * x - 10) ≤ (9 / 10) ^ 19 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-10 : ℝ) = (x ^ (10 : ℕ))⁻¹ := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (10 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (9 / 10 : ℝ) ^ 19 * x ^ 10 - (9 * x - 10) =
      ((81 * x - 100) ^ 2 * (205891132094649 * x ^ 8 +
        508373165665800 * x ^ 7 + 941431788270000 * x ^ 6 +
        1549681956000000 * x ^ 5 + 2391484500000000 * x ^ 4 +
        3542940000000000 * x ^ 3 + 5103000000000000 * x ^ 2 +
        7200000000000000 * x + 10000000000000000)) /
        10000000000000000000 := by
    ring
  have hnonneg : 0 ≤ (9 / 10 : ℝ) ^ 19 * x ^ 10 - (9 * x - 10) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_ten_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 10 q a ≤ (9 / 10) ^ 19 := by
  let Z₈ : ℝ := ∑ b ∈ t, q b ^ (-9 : ℝ)
  let Z₉ : ℝ := ∑ b ∈ t, q b ^ (-10 : ℝ)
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
    exact min_le_sum_neg_nine_div_sum_neg_ten ht hq hmin
  have hZ₉min : q a₀ ^ (-10 : ℝ) ≤ Z₉ := by
    dsimp [Z₉]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 10 q a =
      (q a ^ (-10 : ℝ) / Z₉) * (10 - 9 * q a / μ) := by
    dsimp [μ, Z₈, Z₉]
    exact menuCoeff_ten_eq_ratio ht hq ha
  have hM : 0 ≤ (9 / 10 : ℝ) ^ 19 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 10 q a
  · linarith
  have hcneg : menuCoeff t 10 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-10 : ℝ) / Z₉ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₉
  have hbracket : 10 - 9 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-10 : ℝ) / Z₉) * (10 - 9 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (10 : ℝ) / 9 < q a / μ := by
    have h1 : 10 < (9 * q a) / μ := by linarith [hbracket]
    have h2 : 10 * μ < 9 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 10 / 9 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-10 : ℝ) = q a₀ ^ (-10 : ℝ) * x ^ (-10 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-10 : ℝ) / Z₉ ≤ x ^ (-10 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₉).2
    have hmul := mul_le_mul_of_nonneg_right hZ₉min
      (Real.rpow_nonneg hx0.le (-10 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 9 * q a / q a₀ - 10 = 9 * x - 10 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-10 : ℝ) / Z₉) * (10 - 9 * q a / μ)) =
        (q a ^ (-10 : ℝ) / Z₉) * (9 * q a / μ - 10) := by ring
    _ ≤ (q a ^ (-10 : ℝ) / Z₉) * (9 * q a / q a₀ - 10) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 9 * q a / μ = 9 * (q a / μ) := by ring
      have h2q0 : 9 * q a / q a₀ = 9 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-10 : ℝ) / Z₉) * (9 * x - 10) := by rw [hfactor]
    _ ≤ x ^ (-10 : ℝ) * (9 * x - 10) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (9 / 10) ^ 19 := rpow_neg_ten_mul_le hx

lemma neg_ten_constant_le_17_125 : (9 / 10 : ℝ) ^ 19 ≤ 17 / 125 := by
  norm_num

/-- The exponent-ten constant is slightly larger than the shortcut `27/200`,
so the exact constant (or a larger rational) is necessary. -/
lemma neg_ten_constant_gt_27_200 : 27 / 200 < (9 / 10 : ℝ) ^ 19 := by
  norm_num

lemma sum_abs_menuCoeff_ten_le_tenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 10 q a|) ≤ tenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * tenPos - 1 = tenCap := by
    dsimp [tenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 10 q a) ht hcard (sum_menuCoeff ht hq)
    (P := tenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_ten_le_tenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_ten_le ht hq ha₀ hmin ha).trans
      neg_ten_constant_le_17_125)
    one_le_tenPos one_add_negTen_le_tenPos

lemma menuMeanBound_fin_three_ten_tenCap :
    MenuMeanBound (Fin 3) 3 10 tenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_ten_le_tenCap ht hcard hq

lemma universalMenuBound_three_ten_tenCap :
    UniversalMenuBound 3 10 tenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_ten_le_tenCap ht hcard hq

lemma sharpMenuConstant_three_ten_le_tenCap :
    sharpMenuConstant 3 10 ≤ tenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_ten_tenCap

noncomputable def tenRationalWitnessValue : ℝ := fTen maximizerUpperTen

lemma sum_abs_menuCoeff_ten_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 10
      (witnessQ maximizerUpperTen) a|) = tenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_ten_twoLevel_of_five_quarters_le
    (by norm_num [maximizerUpperTen] : 5 / 4 ≤ maximizerUpperTen)]
  rfl

lemma tenRationalWitnessValue_le_sharpMenuConstant :
    tenRationalWitnessValue ≤ sharpMenuConstant 3 10 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 10) (c := tenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTen]) i)
    sum_abs_menuCoeff_ten_twoLevel_maximizerUpper

lemma tenWitnessValue_le_tenRationalWitnessValue :
    tenWitnessValue ≤ tenRationalWitnessValue := by
  norm_num [tenWitnessValue, maximumLowerTen, tenRationalWitnessValue,
    fTen, fTenNum, fTenDen, maximizerUpperTen]

lemma tenWitnessValue_le_sharpMenuConstant :
    tenWitnessValue ≤ sharpMenuConstant 3 10 :=
  tenWitnessValue_le_tenRationalWitnessValue.trans
    tenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_ten_bracket_tenCap :
    tenWitnessValue ≤ sharpMenuConstant 3 10 ∧
      sharpMenuConstant 3 10 ≤ tenCap :=
  ⟨tenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_ten_le_tenCap⟩

lemma tenCap_bracket_width :
    tenCap - tenWitnessValue = 1 / 50000000000000 := by
  norm_num [tenCap, tenWitnessValue, maximumUpperTen, maximumLowerTen]

lemma tenCap_eq_explicit : tenCap = 132639541686272 / 100000000000000 := by
  rfl

lemma tenPos_eq_explicit : tenPos = 232639541686272 / 200000000000000 := by
  norm_num [tenPos, tenCap, maximumUpperTen]

lemma tenCap_lt_four_thirds : tenCap < 4 / 3 := by
  norm_num [tenCap, maximumUpperTen]

lemma sharpMenuConstant_three_ten_lt_four_thirds :
    sharpMenuConstant 3 10 < 4 / 3 :=
  sharpMenuConstant_three_ten_le_tenCap.trans_lt tenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_ten_explicit :
    MenuMeanBound (Fin 3) 3 10 (132639541686272 / 100000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_ten_le_tenCap (A := Fin 3) ht hcard hq
  norm_num [tenCap, maximumUpperTen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_ten_bracket_explicit :
    (132639541686270 / 100000000000000 : ℝ) ≤ sharpMenuConstant 3 10 ∧
      sharpMenuConstant 3 10 ≤ 132639541686272 / 100000000000000 := by
  simpa only [tenWitnessValue, tenCap, maximumLowerTen, maximumUpperTen] using
    sharpMenuConstant_three_ten_bracket_tenCap

end SafeAgents.Rough.Cap4.ThreeActionTenM8

import Trial.Rules.RoughCapThreeEleven
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent twelve: exact two-level scalar classification

The exponent-twelve maximizer lies below `3/2`, so the classified domain is
`[5/4, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwelveM9

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

noncomputable def fTwelveNum (r : ℝ) : ℝ :=
  r ^ 23 + 46 * r ^ 12 - 46 * r ^ 11 - 4

noncomputable def fTwelveDen (r : ℝ) : ℝ := (r ^ 12 + 2) * (r ^ 11 + 2)

noncomputable def fTwelve (r : ℝ) : ℝ := fTwelveNum r / fTwelveDen r

noncomputable def critTwelve (r : ℝ) : ℝ :=
  121 * r ^ 24 - 144 * r ^ 23 - 92 * r ^ 12 - 576 * r + 484

noncomputable def critTwelveDeriv (r : ℝ) : ℝ :=
  2904 * r ^ 23 - 3312 * r ^ 22 - 1104 * r ^ 11 - 576

noncomputable def capNormTwelve (t : ℝ) : ℝ :=
  12 / (1 + 2 * t ^ 12) - 11 / (1 + 2 * t ^ 11)

lemma menuCoeff_twelve_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 12 (witnessQ r) a =
      if a = 0 then
        r ^ 11 * (r ^ 12 + 24 * r - 22) / ((r ^ 12 + 2) * (r ^ 11 + 2))
      else
        (-11 * r ^ 12 + 12 * r ^ 11 + 2) / ((r ^ 12 + 2) * (r ^ 11 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critTwelveDeriv_pos_of_five_quarters_le {r : ℝ} (hr : 5 / 4 ≤ r) :
    0 < critTwelveDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h11 : (9 : ℝ) ≤ r ^ 11 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 11
    norm_num at h
    exact (by norm_num : (9 : ℝ) ≤ 48828125 / 4194304).trans h
  have hlin : (318 : ℝ) ≤ 2904 * r - 3312 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 22)
  have hr22 : (9 : ℝ) * r ^ 11 ≤ r ^ 22 := by
    calc
      (9 : ℝ) * r ^ 11 ≤ r ^ 11 * r ^ 11 :=
        mul_le_mul_of_nonneg_right h11 (by positivity)
      _ = r ^ 22 := by ring
  have hrem : 1104 * r ^ 11 + 576 < 318 * r ^ 22 := by
    have h576 : (576 : ℝ) ≤ 64 * r ^ 11 := by nlinarith [h11]
    have hr11pos : 0 < r ^ 11 := by positivity
    calc
      1104 * r ^ 11 + 576 ≤ 1104 * r ^ 11 + 64 * r ^ 11 := by linarith
      _ = 1168 * r ^ 11 := by ring
      _ < 2862 * r ^ 11 := by nlinarith [hr11pos]
      _ = 318 * (9 * r ^ 11) := by ring
      _ ≤ 318 * r ^ 22 := mul_le_mul_of_nonneg_left hr22 (by norm_num)
  have hidentity : (2904 * r - 3312) * r ^ 22 =
      2904 * r ^ 23 - 3312 * r ^ 22 := by ring
  unfold critTwelveDeriv
  linarith

lemma twelve_negative_numerator_neg {r : ℝ} (hr : 5 / 4 ≤ r) :
    -11 * r ^ 12 + 12 * r ^ 11 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h11 : (9 : ℝ) ≤ r ^ 11 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 11
    norm_num at h
    exact (by norm_num : (9 : ℝ) ≤ 48828125 / 4194304).trans h
  have hlin : (3 / 2 : ℝ) ≤ 11 * r - 12 := by linarith
  have hprod : (9 : ℝ) * (3 / 2) ≤ r ^ 11 * (11 * r - 12) :=
    mul_le_mul h11 hlin (by norm_num) (by positivity)
  have hfactor : -11 * r ^ 12 + 12 * r ^ 11 + 2 =
      2 - r ^ 11 * (11 * r - 12) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fTwelveDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwelveDen r := by
  unfold fTwelveDen
  positivity

lemma fTwelve_inv_eq_capNormTwelve {t : ℝ} (ht : 0 < t) :
    fTwelve (1 / t) = 2 * capNormTwelve t - 1 := by
  unfold fTwelve fTwelveNum fTwelveDen capNormTwelve
  field_simp [ht.ne']
  ring

/-- On `r ≥ 5/4`, the exponent-twelve absolute coefficient sum is `fTwelve`. -/
lemma sum_abs_menuCoeff_twelve_twoLevel_of_five_quarters_le {r : ℝ}
    (hr : 5 / 4 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 12
      (witnessQ r) a|) = fTwelve r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 12 + 2) * (r ^ 11 + 2) := by positivity
  have hc0num : 0 < r ^ 11 * (r ^ 12 + 24 * r - 22) := by
    apply mul_pos (pow_pos hrpos 11)
    nlinarith [pow_pos hrpos 12]
  have hc0 : 0 < r ^ 11 * (r ^ 12 + 24 * r - 22) /
      ((r ^ 12 + 2) * (r ^ 11 + 2)) := div_pos hc0num hD
  have hcrnum : -11 * r ^ 12 + 12 * r ^ 11 + 2 < 0 :=
    twelve_negative_numerator_neg hr
  have hcr : (-(11 * r ^ 12) + 12 * r ^ 11 + 2) /
      ((r ^ 12 + 2) * (r ^ 11 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twelve_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwelve fTwelveNum fTwelveDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fTwelveNum (r : ℝ) :
    HasDerivAt fTwelveNum (23 * r ^ 22 + 552 * r ^ 11 - 506 * r ^ 10) r := by
  unfold fTwelveNum
  convert (((hasDerivAt_pow 23 r).add ((hasDerivAt_pow 12 r).const_mul (46 : ℝ))).sub
    ((hasDerivAt_pow 11 r).const_mul (46 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwelve {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwelve
      (-4 * r ^ 10 * critTwelve r / ((r ^ 12 + 2) ^ 2 * (r ^ 11 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwelveNum (23 * r ^ 22 + 552 * r ^ 11 - 506 * r ^ 10) r :=
    hasDerivAt_fTwelveNum r
  have hD : HasDerivAt fTwelveDen
      ((12 * r ^ 11) * (r ^ 11 + 2) + (r ^ 12 + 2) * (11 * r ^ 10)) r := by
    unfold fTwelveDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 12 + 2) (12 * r ^ 11) r := by
      simpa using (hasDerivAt_pow 12 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 11 + 2) (11 * r ^ 10) r := by
      simpa using (hasDerivAt_pow 11 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwelveDen r ≠ 0 := (fTwelveDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwelve
  refine h.congr_deriv ?_
  unfold critTwelve fTwelveNum fTwelveDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critTwelve (r : ℝ) :
    HasDerivAt critTwelve (critTwelveDeriv r) r := by
  unfold critTwelve critTwelveDeriv
  convert (((((hasDerivAt_pow 24 r).const_mul (121 : ℝ)).sub
    ((hasDerivAt_pow 23 r).const_mul (144 : ℝ))).sub
    ((hasDerivAt_pow 12 r).const_mul (92 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (576 : ℝ))) |>.add_const 484 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwelve : StrictMonoOn critTwelve (Set.Ici (5 / 4 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (5 / 4 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwelve r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwelve r).hasDerivWithinAt
  · intro r hr
    have hr' : 5 / 4 ≤ r := interior_subset hr
    exact critTwelveDeriv_pos_of_five_quarters_le hr'

noncomputable def maximizerLowerTwelve : ℝ := 1259840885480581263 / 1000000000000000000
noncomputable def maximizerUpperTwelve : ℝ := 1259840885480581264 / 1000000000000000000

lemma maximizerTwelve_interval_width :
    maximizerUpperTwelve - maximizerLowerTwelve = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwelve, maximizerLowerTwelve]

lemma critTwelve_lower_neg : critTwelve maximizerLowerTwelve < 0 := by
  norm_num [critTwelve, maximizerLowerTwelve]

lemma critTwelve_upper_pos : 0 < critTwelve maximizerUpperTwelve := by
  norm_num [critTwelve, maximizerUpperTwelve]

lemma exists_critTwelve_root :
    ∃ r ∈ Ioo maximizerLowerTwelve maximizerUpperTwelve, critTwelve r = 0 := by
  have hcont : ContinuousOn critTwelve
      (Icc maximizerLowerTwelve maximizerUpperTwelve) := by
    unfold critTwelve
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwelve maximizerLowerTwelve)
      (critTwelve maximizerUpperTwelve) := by
    constructor
    · exact critTwelve_lower_neg.le
    · exact critTwelve_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwelve, maximizerUpperTwelve] :
      maximizerLowerTwelve ≤ maximizerUpperTwelve) hcont hzero
  have hrlow : r ≠ maximizerLowerTwelve := by
    intro h
    subst r
    exact (ne_of_lt critTwelve_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwelve := by
    intro h
    subst r
    exact (ne_of_gt critTwelve_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwelve_neg_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critTwelve r₀ = 0) : critTwelve r < 0 := by
  have hlt := strictMonoOn_critTwelve hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwelve_pos_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critTwelve r₀ = 0) : 0 < critTwelve r := by
  have hlt := strictMonoOn_critTwelve hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwelve_Ici : ContinuousOn fTwelve (Set.Ici (5 / 4 : ℝ)) := by
  intro r hr
  change 5 / 4 ≤ r at hr
  exact (hasDerivAt_fTwelve (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwelve_pos_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critTwelve r₀ = 0) : 0 < deriv fTwelve r := by
  rw [(hasDerivAt_fTwelve (by linarith : 0 < r)).deriv]
  have hcrit := critTwelve_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 10 * critTwelve r := by
    have hpos : 0 < (4 * r ^ 10) * (-critTwelve r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwelve_neg_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critTwelve r₀ = 0) : deriv fTwelve r < 0 := by
  rw [(hasDerivAt_fTwelve (by linarith : 0 < r)).deriv]
  have hcrit := critTwelve_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 10 * critTwelve r < 0 := by
    have hpos : 0 < (4 * r ^ 10) * critTwelve r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwelve_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwelve maximizerUpperTwelve,
      critTwelve r₀ = 0 ∧
      IsMaxOn fTwelve (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fTwelve r < fTwelve r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwelve_root
  have hr₀2 : 5 / 4 ≤ r₀ := by
    have hlow : 5 / 4 ≤ maximizerLowerTwelve := by
      norm_num [maximizerLowerTwelve]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwelve (Icc (5 / 4 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (5 / 4 : ℝ) r₀)
    · exact continuousOn_fTwelve_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwelve_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwelve (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwelve_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 5 / 4 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwelve_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

noncomputable def criticalValueTwelveNum (r : ℝ) : ℝ :=
  23 * r ^ 12 + 552 * r - 506

noncomputable def criticalValueTwelveDen (r : ℝ) : ℝ :=
  23 * r ^ 12 + 24 * r + 22

noncomputable def criticalValueTwelve (r : ℝ) : ℝ :=
  criticalValueTwelveNum r / criticalValueTwelveDen r

lemma criticalValueTwelveDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwelveDen r := by
  unfold criticalValueTwelveDen
  positivity

lemma fTwelve_eq_criticalValueTwelve_of_critTwelve_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwelve r = 0) : fTwelve r = criticalValueTwelve r := by
  have hD : 0 < fTwelveDen r := fTwelveDen_pos hr
  have hB : 0 < criticalValueTwelveDen r := criticalValueTwelveDen_pos hr.le
  change fTwelveNum r / fTwelveDen r = criticalValueTwelveNum r / criticalValueTwelveDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwelveNum r * criticalValueTwelveDen r -
      criticalValueTwelveNum r * fTwelveDen r = 4 * critTwelve r := by
    unfold fTwelveNum fTwelveDen criticalValueTwelveNum criticalValueTwelveDen critTwelve
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueTwelveNum (r : ℝ) :
    HasDerivAt criticalValueTwelveNum (276 * r ^ 11 + 552) r := by
  unfold criticalValueTwelveNum
  convert (((hasDerivAt_pow 12 r).const_mul (23 : ℝ)).add
    ((hasDerivAt_id r).const_mul (552 : ℝ))) |>.sub_const 506 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwelveDen (r : ℝ) :
    HasDerivAt criticalValueTwelveDen (276 * r ^ 11 + 24) r := by
  unfold criticalValueTwelveDen
  convert (((hasDerivAt_pow 12 r).const_mul (23 : ℝ)).add
    ((hasDerivAt_id r).const_mul (24 : ℝ))) |>.add_const 22 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwelve {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwelve
      (12144 * (-11 * r ^ 12 + 12 * r ^ 11 + 2) / (criticalValueTwelveDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwelveNum (276 * r ^ 11 + 552) r :=
    hasDerivAt_criticalValueTwelveNum r
  have hD : HasDerivAt criticalValueTwelveDen (276 * r ^ 11 + 24) r :=
    hasDerivAt_criticalValueTwelveDen r
  have hne : criticalValueTwelveDen r ≠ 0 := (criticalValueTwelveDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwelve
  refine h.congr_deriv ?_
  have hB : 0 < 23 * r ^ 12 + 24 * r + 22 := by positivity
  unfold criticalValueTwelveNum criticalValueTwelveDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwelve :
    StrictAntiOn criticalValueTwelve (Set.Ici (5 / 4 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (5 / 4 : ℝ))
  · intro r hr
    change 5 / 4 ≤ r at hr
    exact (hasDerivAt_criticalValueTwelve (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 5 / 4 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwelve hr0).deriv]
    have hnum : 12144 * (-11 * r ^ 12 + 12 * r ^ 11 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twelve_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwelveDen_pos hr0))

noncomputable def maximumLowerTwelve : ℝ := 1326691878818527 / 1000000000000000
noncomputable def maximumUpperTwelve : ℝ := 1326691878818528 / 1000000000000000
noncomputable def twelveWitnessValue : ℝ := maximumLowerTwelve
noncomputable def twelveCap : ℝ := maximumUpperTwelve
noncomputable def twelvePos : ℝ := (twelveCap + 1) / 2

lemma maximumLowerTwelve_le_criticalValueTwelve_upper :
    maximumLowerTwelve ≤ criticalValueTwelve maximizerUpperTwelve := by
  norm_num [maximumLowerTwelve, criticalValueTwelve, criticalValueTwelveNum,
    criticalValueTwelveDen, maximizerUpperTwelve]

lemma criticalValueTwelve_lower_le_maximumUpperTwelve :
    criticalValueTwelve maximizerLowerTwelve ≤ maximumUpperTwelve := by
  norm_num [maximumUpperTwelve, criticalValueTwelve, criticalValueTwelveNum,
    criticalValueTwelveDen, maximizerLowerTwelve]

lemma fTwelve_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwelve maximizerUpperTwelve)
    (hroot : critTwelve r₀ = 0) :
    maximumLowerTwelve ≤ fTwelve r₀ ∧ fTwelve r₀ ≤ maximumUpperTwelve := by
  have hLdom : 5 / 4 ≤ maximizerLowerTwelve := by
    norm_num [maximizerLowerTwelve]
  have hUdom : 5 / 4 ≤ maximizerUpperTwelve := by
    norm_num [maximizerUpperTwelve]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwelve_eq_criticalValueTwelve_of_critTwelve_eq_zero hrpos hroot
  have hlower : criticalValueTwelve maximizerUpperTwelve ≤ fTwelve r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwelve hrdom hUdom hr₀.2).le
  have hupper : fTwelve r₀ ≤ criticalValueTwelve maximizerLowerTwelve := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwelve hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwelve_le_criticalValueTwelve_upper.trans hlower,
    hupper.trans criticalValueTwelve_lower_le_maximumUpperTwelve⟩

theorem exists_twoLevelTwelve_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwelve maximizerUpperTwelve,
      critTwelve r₀ = 0 ∧
      IsMaxOn fTwelve (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fTwelve r < fTwelve r₀) ∧
      maximumLowerTwelve ≤ fTwelve r₀ ∧ fTwelve r₀ ≤ maximumUpperTwelve := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwelve_unique_maximizer
  have hbounds := fTwelve_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwelve_value_width :
    maximumUpperTwelve - maximumLowerTwelve = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwelve, maximumLowerTwelve]

lemma fTwelve_le_sharpMenuConstant {r : ℝ} (hr : 5 / 4 ≤ r) :
    fTwelve r ≤ sharpMenuConstant 3 12 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 12) (c := fTwelve r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twelve_twoLevel_of_five_quarters_le hr)

lemma maximumLowerTwelve_le_sharpMenuConstant :
    maximumLowerTwelve ≤ sharpMenuConstant 3 12 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwelve_root
  have hLdom : 5 / 4 ≤ maximizerLowerTwelve := by
    norm_num [maximizerLowerTwelve]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwelve_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwelve_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwelveM9

namespace SafeAgents.Rough.Cap4.ThreeActionTwelveM9

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`.  Every coefficient after shifting by `4/5` is nonnegative. -/
lemma capNormTwelve_le_complementCap {t : ℝ} (ht : 4 / 5 ≤ t) :
    capNormTwelve t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₂ : 0 < 1 + 2 * t ^ 12 := by positivity
  have h₁₁ : 0 < 1 + 2 * t ^ 11 := by positivity
  have hg : capNormTwelve t =
      (1 + 24 * t ^ 11 - 22 * t ^ 12) /
        ((1 + 2 * t ^ 12) * (1 + 2 * t ^ 11)) := by
    unfold capNormTwelve
    field_simp [h₁₂.ne', h₁₁.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₂ h₁₁)]
  have hu : 0 ≤ t - 4 / 5 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 12) * (1 + 2 * t ^ 11)) -
        (1 + 24 * t ^ 11 - 22 * t ^ 12) =
        (4150017592227303/11920928955078125000 : ℝ) * (t - 4 / 5) ^ 0 +
        (78985892251041792/298023223876953125 : ℝ) * (t - 4 / 5) ^ 1 +
        (1385780803690364928/59604644775390625 : ℝ) * (t - 4 / 5) ^ 2 +
        (2542649206458138624/11920928955078125 : ℝ) * (t - 4 / 5) ^ 3 +
        (531146901614534656/476837158203125 : ℝ) * (t - 4 / 5) ^ 4 +
        (2019572382669039616/476837158203125 : ℝ) * (t - 4 / 5) ^ 5 +
        (1257482237001779712/95367431640625 : ℝ) * (t - 4 / 5) ^ 6 +
        (676820783179651968/19073486328125 : ℝ) * (t - 4 / 5) ^ 7 +
        (317972537683575984/3814697265625 : ℝ) * (t - 4 / 5) ^ 8 +
        (25813580223631332/152587890625 : ℝ) * (t - 4 / 5) ^ 9 +
        (44773493223386081/152587890625 : ℝ) * (t - 4 / 5) ^ 10 +
        (52789088706473323/122070312500 : ℝ) * (t - 4 / 5) ^ 11 +
        (13191400753278487/24414062500 : ℝ) * (t - 4 / 5) ^ 12 +
        (697590747234304/1220703125 : ℝ) * (t - 4 / 5) ^ 13 +
        (24913955258368/48828125 : ℝ) * (t - 4 / 5) ^ 14 +
        (18685466443776/48828125 : ℝ) * (t - 4 / 5) ^ 15 +
        (2335683305472/9765625 : ℝ) * (t - 4 / 5) ^ 16 +
        (240437987328/1953125 : ℝ) * (t - 4 / 5) ^ 17 +
        (20036498944/390625 : ℝ) * (t - 4 / 5) ^ 18 +
        (263638144/15625 : ℝ) * (t - 4 / 5) ^ 19 +
        (65909536/15625 : ℝ) * (t - 4 / 5) ^ 20 +
        (2353912/3125 : ℝ) * (t - 4 / 5) ^ 21 +
        (53498/625 : ℝ) * (t - 4 / 5) ^ 22 +
        (1163/250 : ℝ) * (t - 4 / 5) ^ 23 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 12) * (1 + 2 * t ^ 11)) -
      (1 + 24 * t ^ 11 - 22 * t ^ 12) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_twelvePos : 1 ≤ twelvePos := by
  norm_num [twelvePos, twelveCap, maximumUpperTwelve]

lemma complementCap_le_twelvePos : 1163 / 1000 ≤ twelvePos := by
  norm_num [twelvePos, twelveCap, maximumUpperTwelve]

lemma one_add_negTwelve_le_twelvePos : 1 + 17 / 125 ≤ twelvePos := by
  norm_num [twelvePos, twelveCap, maximumUpperTwelve]

lemma capNormTwelve_le_twelvePos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwelve t ≤ twelvePos := by
  by_cases hsmall : t ≤ 4 / 5
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwelve 0 = 1 := by norm_num [capNormTwelve]
      rw [h0]
      exact one_le_twelvePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwelve_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (5 / 4 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwelve (1 / t) ≤ fTwelve r₀ := hmax hmem
      rw [fTwelve_inv_eq_capNormTwelve htpos] at hle
      have hup' : fTwelve r₀ ≤ twelveCap := by simpa [twelveCap] using hup
      dsimp [twelvePos]
      linarith
  · have hlarge : 4 / 5 ≤ t := le_of_not_ge hsmall
    exact (capNormTwelve_le_complementCap hlarge).trans complementCap_le_twelvePos

lemma power_mean_twelve_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 11 + v ^ 11) ^ 12 ≤ 2 * (u ^ 12 + v ^ 12) ^ 11 := by
  have hfactor : 2 * (u ^ 12 + v ^ 12) ^ 11 - (u ^ 11 + v ^ 11) ^ 12 =
      (u - v) ^ 2 * (
        1 * u ^ 130 +
        2 * u ^ 129 * v ^ 1 +
        3 * u ^ 128 * v ^ 2 +
        4 * u ^ 127 * v ^ 3 +
        5 * u ^ 126 * v ^ 4 +
        6 * u ^ 125 * v ^ 5 +
        7 * u ^ 124 * v ^ 6 +
        8 * u ^ 123 * v ^ 7 +
        9 * u ^ 122 * v ^ 8 +
        10 * u ^ 121 * v ^ 9 +
        11 * u ^ 120 * v ^ 10 +
        11 * u ^ 118 * v ^ 12 +
        22 * u ^ 117 * v ^ 13 +
        33 * u ^ 116 * v ^ 14 +
        44 * u ^ 115 * v ^ 15 +
        55 * u ^ 114 * v ^ 16 +
        66 * u ^ 113 * v ^ 17 +
        77 * u ^ 112 * v ^ 18 +
        88 * u ^ 111 * v ^ 19 +
        99 * u ^ 110 * v ^ 20 +
        110 * u ^ 109 * v ^ 21 +
        55 * u ^ 108 * v ^ 22 +
        55 * u ^ 106 * v ^ 24 +
        110 * u ^ 105 * v ^ 25 +
        165 * u ^ 104 * v ^ 26 +
        220 * u ^ 103 * v ^ 27 +
        275 * u ^ 102 * v ^ 28 +
        330 * u ^ 101 * v ^ 29 +
        385 * u ^ 100 * v ^ 30 +
        440 * u ^ 99 * v ^ 31 +
        495 * u ^ 98 * v ^ 32 +
        330 * u ^ 97 * v ^ 33 +
        165 * u ^ 96 * v ^ 34 +
        165 * u ^ 94 * v ^ 36 +
        330 * u ^ 93 * v ^ 37 +
        495 * u ^ 92 * v ^ 38 +
        660 * u ^ 91 * v ^ 39 +
        825 * u ^ 90 * v ^ 40 +
        990 * u ^ 89 * v ^ 41 +
        1155 * u ^ 88 * v ^ 42 +
        1320 * u ^ 87 * v ^ 43 +
        990 * u ^ 86 * v ^ 44 +
        660 * u ^ 85 * v ^ 45 +
        330 * u ^ 84 * v ^ 46 +
        330 * u ^ 82 * v ^ 48 +
        660 * u ^ 81 * v ^ 49 +
        990 * u ^ 80 * v ^ 50 +
        1320 * u ^ 79 * v ^ 51 +
        1650 * u ^ 78 * v ^ 52 +
        1980 * u ^ 77 * v ^ 53 +
        2310 * u ^ 76 * v ^ 54 +
        1848 * u ^ 75 * v ^ 55 +
        1386 * u ^ 74 * v ^ 56 +
        924 * u ^ 73 * v ^ 57 +
        462 * u ^ 72 * v ^ 58 +
        462 * u ^ 70 * v ^ 60 +
        924 * u ^ 69 * v ^ 61 +
        1386 * u ^ 68 * v ^ 62 +
        1848 * u ^ 67 * v ^ 63 +
        2310 * u ^ 66 * v ^ 64 +
        2772 * u ^ 65 * v ^ 65 +
        2310 * u ^ 64 * v ^ 66 +
        1848 * u ^ 63 * v ^ 67 +
        1386 * u ^ 62 * v ^ 68 +
        924 * u ^ 61 * v ^ 69 +
        462 * u ^ 60 * v ^ 70 +
        462 * u ^ 58 * v ^ 72 +
        924 * u ^ 57 * v ^ 73 +
        1386 * u ^ 56 * v ^ 74 +
        1848 * u ^ 55 * v ^ 75 +
        2310 * u ^ 54 * v ^ 76 +
        1980 * u ^ 53 * v ^ 77 +
        1650 * u ^ 52 * v ^ 78 +
        1320 * u ^ 51 * v ^ 79 +
        990 * u ^ 50 * v ^ 80 +
        660 * u ^ 49 * v ^ 81 +
        330 * u ^ 48 * v ^ 82 +
        330 * u ^ 46 * v ^ 84 +
        660 * u ^ 45 * v ^ 85 +
        990 * u ^ 44 * v ^ 86 +
        1320 * u ^ 43 * v ^ 87 +
        1155 * u ^ 42 * v ^ 88 +
        990 * u ^ 41 * v ^ 89 +
        825 * u ^ 40 * v ^ 90 +
        660 * u ^ 39 * v ^ 91 +
        495 * u ^ 38 * v ^ 92 +
        330 * u ^ 37 * v ^ 93 +
        165 * u ^ 36 * v ^ 94 +
        165 * u ^ 34 * v ^ 96 +
        330 * u ^ 33 * v ^ 97 +
        495 * u ^ 32 * v ^ 98 +
        440 * u ^ 31 * v ^ 99 +
        385 * u ^ 30 * v ^ 100 +
        330 * u ^ 29 * v ^ 101 +
        275 * u ^ 28 * v ^ 102 +
        220 * u ^ 27 * v ^ 103 +
        165 * u ^ 26 * v ^ 104 +
        110 * u ^ 25 * v ^ 105 +
        55 * u ^ 24 * v ^ 106 +
        55 * u ^ 22 * v ^ 108 +
        110 * u ^ 21 * v ^ 109 +
        99 * u ^ 20 * v ^ 110 +
        88 * u ^ 19 * v ^ 111 +
        77 * u ^ 18 * v ^ 112 +
        66 * u ^ 17 * v ^ 113 +
        55 * u ^ 16 * v ^ 114 +
        44 * u ^ 15 * v ^ 115 +
        33 * u ^ 14 * v ^ 116 +
        22 * u ^ 13 * v ^ 117 +
        11 * u ^ 12 * v ^ 118 +
        11 * u ^ 10 * v ^ 120 +
        10 * u ^ 9 * v ^ 121 +
        9 * u ^ 8 * v ^ 122 +
        8 * u ^ 7 * v ^ 123 +
        7 * u ^ 6 * v ^ 124 +
        6 * u ^ 5 * v ^ 125 +
        5 * u ^ 4 * v ^ 126 +
        4 * u ^ 3 * v ^ 127 +
        3 * u ^ 2 * v ^ 128 +
        2 * u ^ 1 * v ^ 129 +
        1 * v ^ 130) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 12 + v ^ 12) ^ 11 - (u ^ 11 + v ^ 11) ^ 12 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twelve_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 12 q a =
      12 / (∑ b ∈ t, (q a / q b) ^ 12) -
        11 / (∑ b ∈ t, (q a / q b) ^ 11) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-11 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-12 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 11 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 12 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-11 : ℝ) = ((q b) ^ 11)⁻¹ := by
    rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-12 : ℝ) = ((q b) ^ 12)⁻¹ := by
    rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 11) =
      q a ^ 11 * ∑ b ∈ t, q b ^ (-11 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 11) = ∑ b ∈ t, q a ^ 11 * ((q b) ^ 11)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 11 * ∑ b ∈ t, ((q b) ^ 11)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 11 * ∑ b ∈ t, q b ^ (-11 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 12) =
      q a ^ 12 * ∑ b ∈ t, q b ^ (-12 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 12) = ∑ b ∈ t, q a ^ 12 * ((q b) ^ 12)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 12 * ∑ b ∈ t, ((q b) ^ 12)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 12 * ∑ b ∈ t, q b ^ (-12 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twelve coefficient using only the other entries' ratios. -/
lemma menuCoeff_twelve_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 12 q a =
      12 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12) -
        11 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 11) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 11) =
          (q a / q a) ^ 11 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 11) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 12) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 12) =
          (q a / q a) ^ 12 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 12) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twelve_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twelve coefficient on at most three actions is at most
`twelvePos`. -/
lemma menuCoeff_twelve_le_twelvePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 12 q a ≤ twelvePos := by
  classical
  rw [menuCoeff_twelve_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwelve] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 11) (c := twelvePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twelve_two hu hv)
      (fun u hu => by simpa [capNormTwelve] using capNormTwelve_le_twelvePos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwelveM9

namespace SafeAgents.Rough.Cap4.ThreeActionTwelveM9

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_eleven_div_sum_neg_twelve {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-11 : ℝ)) / (∑ a ∈ t, q a ^ (-12 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-12 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-12 : ℝ) ≤ q a ^ (-11 : ℝ) := by
    intro a ha
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twelve_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 12 q a =
      (q a ^ (-12 : ℝ) / (∑ b ∈ t, q b ^ (-12 : ℝ))) *
        (12 - 11 * q a / ((∑ b ∈ t, q b ^ (-11 : ℝ)) /
          (∑ b ∈ t, q b ^ (-12 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-11 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-12 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-11 : ℝ) = q a * q a ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 144/121`. -/
lemma rpow_neg_twelve_mul_le {x : ℝ} (hx : 12 / 11 ≤ x) :
    x ^ (-12 : ℝ) * (11 * x - 12) ≤ (11 / 12) ^ 23 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-12 : ℝ) = (x ^ (12 : ℕ))⁻¹ := by
    rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (12 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (11 / 12 : ℝ) ^ 23 * x ^ 12 - (11 * x - 12) =
      ((121 * x - 144) ^ 2 * (61159090448414546291 * x ^ 10 +
        145568744207796606048 * x ^ 9 +
        259858254123008817408 * x ^ 8 +
        412337064393534652416 * x ^ 7 +
        613393980089555681280 * x ^ 6 +
        875987436028720840704 * x ^ 5 +
        1216247018618389266432 * x ^ 4 +
        1654210821072472768512 * x ^ 3 +
        2214728537303641227264 * x ^ 2 +
        2928566660897376829440 * x ^ 1 +
        3833759992447475122176)) /
        6624737266949237011120128 := by
    ring_nf
  have hnonneg : 0 ≤ (11 / 12 : ℝ) ^ 23 * x ^ 12 - (11 * x - 12) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_twelve_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 12 q a ≤ (11 / 12) ^ 23 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-11 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-12 : ℝ)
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
    exact min_le_sum_neg_eleven_div_sum_neg_twelve ht hq hmin
  have hZ₁₁min : q a₀ ^ (-12 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 12 q a =
      (q a ^ (-12 : ℝ) / Z₁₁) * (12 - 11 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twelve_eq_ratio ht hq ha
  have hM : 0 ≤ (11 / 12 : ℝ) ^ 23 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 12 q a
  · linarith
  have hcneg : menuCoeff t 12 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-12 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 12 - 11 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-12 : ℝ) / Z₁₁) * (12 - 11 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (12 : ℝ) / 11 < q a / μ := by
    have h1 : 12 < (11 * q a) / μ := by linarith [hbracket]
    have h2 : 12 * μ < 11 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 12 / 11 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-12 : ℝ) = q a₀ ^ (-12 : ℝ) * x ^ (-12 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-12 : ℝ) / Z₁₁ ≤ x ^ (-12 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-12 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 11 * q a / q a₀ - 12 = 11 * x - 12 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-12 : ℝ) / Z₁₁) * (12 - 11 * q a / μ)) =
        (q a ^ (-12 : ℝ) / Z₁₁) * (11 * q a / μ - 12) := by ring
    _ ≤ (q a ^ (-12 : ℝ) / Z₁₁) * (11 * q a / q a₀ - 12) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 11 * q a / μ = 11 * (q a / μ) := by ring
      have h2q0 : 11 * q a / q a₀ = 11 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-12 : ℝ) / Z₁₁) * (11 * x - 12) := by rw [hfactor]
    _ ≤ x ^ (-12 : ℝ) * (11 * x - 12) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (11 / 12) ^ 23 := rpow_neg_twelve_mul_le hx

lemma neg_twelve_constant_le_17_125 : (11 / 12 : ℝ) ^ 23 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twelve_le_twelveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 12 q a|) ≤ twelveCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twelvePos - 1 = twelveCap := by
    dsimp [twelvePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 12 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twelvePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_twelve_le_twelvePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twelve_le ht hq ha₀ hmin ha).trans
      neg_twelve_constant_le_17_125)
    one_le_twelvePos one_add_negTwelve_le_twelvePos

lemma menuMeanBound_fin_three_twelve_twelveCap :
    MenuMeanBound (Fin 3) 3 12 twelveCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twelve_le_twelveCap ht hcard hq

lemma universalMenuBound_three_twelve_twelveCap :
    UniversalMenuBound 3 12 twelveCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twelve_le_twelveCap ht hcard hq

lemma sharpMenuConstant_three_twelve_le_twelveCap :
    sharpMenuConstant 3 12 ≤ twelveCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twelve_twelveCap

noncomputable def twelveRationalWitnessValue : ℝ := fTwelve maximizerUpperTwelve

lemma sum_abs_menuCoeff_twelve_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 12
      (witnessQ maximizerUpperTwelve) a|) = twelveRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twelve_twoLevel_of_five_quarters_le
    (by norm_num [maximizerUpperTwelve] : 5 / 4 ≤ maximizerUpperTwelve)]
  rfl

lemma twelveRationalWitnessValue_le_sharpMenuConstant :
    twelveRationalWitnessValue ≤ sharpMenuConstant 3 12 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 12) (c := twelveRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwelve)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwelve]) i)
    sum_abs_menuCoeff_twelve_twoLevel_maximizerUpper

lemma twelveWitnessValue_le_twelveRationalWitnessValue :
    twelveWitnessValue ≤ twelveRationalWitnessValue := by
  norm_num [twelveWitnessValue, maximumLowerTwelve, twelveRationalWitnessValue,
    fTwelve, fTwelveNum, fTwelveDen, maximizerUpperTwelve]

lemma twelveWitnessValue_le_sharpMenuConstant :
    twelveWitnessValue ≤ sharpMenuConstant 3 12 :=
  twelveWitnessValue_le_twelveRationalWitnessValue.trans
    twelveRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twelve_bracket_twelveCap :
    twelveWitnessValue ≤ sharpMenuConstant 3 12 ∧
      sharpMenuConstant 3 12 ≤ twelveCap :=
  ⟨twelveWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twelve_le_twelveCap⟩

lemma twelveCap_bracket_width :
    twelveCap - twelveWitnessValue = 1 / 1000000000000000 := by
  norm_num [twelveCap, twelveWitnessValue, maximumUpperTwelve, maximumLowerTwelve]

lemma twelveCap_eq_explicit : twelveCap = 1326691878818528 / 1000000000000000 := by
  rfl

lemma twelvePos_eq_explicit : twelvePos = 2326691878818528 / 2000000000000000 := by
  norm_num [twelvePos, twelveCap, maximumUpperTwelve]

lemma twelveCap_lt_four_thirds : twelveCap < 4 / 3 := by
  norm_num [twelveCap, maximumUpperTwelve]

lemma sharpMenuConstant_three_twelve_lt_four_thirds :
    sharpMenuConstant 3 12 < 4 / 3 :=
  sharpMenuConstant_three_twelve_le_twelveCap.trans_lt twelveCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twelve_explicit :
    MenuMeanBound (Fin 3) 3 12 (1326691878818528 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twelve_le_twelveCap (A := Fin 3) ht hcard hq
  norm_num [twelveCap, maximumUpperTwelve] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twelve_bracket_explicit :
    (1326691878818527 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 12 ∧
      sharpMenuConstant 3 12 ≤ 1326691878818528 / 1000000000000000 := by
  simpa only [twelveWitnessValue, twelveCap, maximumLowerTwelve, maximumUpperTwelve] using
    sharpMenuConstant_three_twelve_bracket_twelveCap

end SafeAgents.Rough.Cap4.ThreeActionTwelveM9

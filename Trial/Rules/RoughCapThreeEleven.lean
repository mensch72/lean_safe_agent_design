import Trial.Rules.RoughCapThreeTen
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent eleven: exact two-level scalar classification

The exponent-eleven maximizer lies below `3/2`, so the classified domain is
`[5/4, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionElevenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

noncomputable def fElevenNum (r : ℝ) : ℝ :=
  r ^ 21 + 42 * r ^ 11 - 42 * r ^ 10 - 4

noncomputable def fElevenDen (r : ℝ) : ℝ := (r ^ 11 + 2) * (r ^ 10 + 2)

noncomputable def fEleven (r : ℝ) : ℝ := fElevenNum r / fElevenDen r

noncomputable def critEleven (r : ℝ) : ℝ :=
  100 * r ^ 22 - 121 * r ^ 21 - 84 * r ^ 11 - 484 * r + 400

noncomputable def critElevenDeriv (r : ℝ) : ℝ :=
  2200 * r ^ 21 - 2541 * r ^ 20 - 924 * r ^ 10 - 484

noncomputable def capNormEleven (t : ℝ) : ℝ :=
  11 / (1 + 2 * t ^ 11) - 10 / (1 + 2 * t ^ 10)

lemma menuCoeff_eleven_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 11 (witnessQ r) a =
      if a = 0 then
        r ^ 10 * (r ^ 11 + 22 * r - 20) / ((r ^ 11 + 2) * (r ^ 10 + 2))
      else
        (-10 * r ^ 11 + 11 * r ^ 10 + 2) / ((r ^ 11 + 2) * (r ^ 10 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critElevenDeriv_pos_of_five_quarters_le {r : ℝ} (hr : 5 / 4 ≤ r) :
    0 < critElevenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h10 : (9 : ℝ) ≤ r ^ 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 10
    norm_num at h
    exact (by norm_num : (9 : ℝ) ≤ 9765625 / 1048576).trans h
  have hlin : (209 : ℝ) ≤ 2200 * r - 2541 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 20)
  have hr20 : (9 : ℝ) * r ^ 10 ≤ r ^ 20 := by
    calc
      (9 : ℝ) * r ^ 10 ≤ r ^ 10 * r ^ 10 :=
        mul_le_mul_of_nonneg_right h10 (by positivity)
      _ = r ^ 20 := by ring
  have hrem : 924 * r ^ 10 + 484 < 209 * r ^ 20 := by
    have h484 : (484 : ℝ) ≤ 54 * r ^ 10 := by nlinarith [h10]
    have hr10pos : 0 < r ^ 10 := by positivity
    calc
      924 * r ^ 10 + 484 ≤ 924 * r ^ 10 + 54 * r ^ 10 := by linarith
      _ = 978 * r ^ 10 := by ring
      _ < 1881 * r ^ 10 := by nlinarith [hr10pos]
      _ = 209 * (9 * r ^ 10) := by ring
      _ ≤ 209 * r ^ 20 := by nlinarith [hr20]
  have hidentity : (2200 * r - 2541) * r ^ 20 =
      2200 * r ^ 21 - 2541 * r ^ 20 := by ring
  unfold critElevenDeriv
  linarith

lemma eleven_negative_numerator_neg {r : ℝ} (hr : 5 / 4 ≤ r) :
    -10 * r ^ 11 + 11 * r ^ 10 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h10 : (9 : ℝ) ≤ r ^ 10 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 4) hr 10
    norm_num at h
    exact (by norm_num : (9 : ℝ) ≤ 9765625 / 1048576).trans h
  have hlin : (3 / 2 : ℝ) ≤ 10 * r - 11 := by linarith
  have hprod : (9 : ℝ) * (3 / 2) ≤ r ^ 10 * (10 * r - 11) :=
    mul_le_mul h10 hlin (by norm_num) (by positivity)
  have hfactor : -10 * r ^ 11 + 11 * r ^ 10 + 2 =
      2 - r ^ 10 * (10 * r - 11) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fElevenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fElevenDen r := by
  unfold fElevenDen
  positivity

lemma fEleven_inv_eq_capNormEleven {t : ℝ} (ht : 0 < t) :
    fEleven (1 / t) = 2 * capNormEleven t - 1 := by
  unfold fEleven fElevenNum fElevenDen capNormEleven
  field_simp [ht.ne']
  ring

/-- On `r ≥ 5/4`, the exponent-eleven absolute coefficient sum is `fEleven`. -/
lemma sum_abs_menuCoeff_eleven_twoLevel_of_five_quarters_le {r : ℝ}
    (hr : 5 / 4 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 11
      (witnessQ r) a|) = fEleven r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 11 + 2) * (r ^ 10 + 2) := by positivity
  have hc0num : 0 < r ^ 10 * (r ^ 11 + 22 * r - 20) := by
    apply mul_pos (pow_pos hrpos 10)
    nlinarith [pow_pos hrpos 11]
  have hc0 : 0 < r ^ 10 * (r ^ 11 + 22 * r - 20) /
      ((r ^ 11 + 2) * (r ^ 10 + 2)) := div_pos hc0num hD
  have hcrnum : -10 * r ^ 11 + 11 * r ^ 10 + 2 < 0 :=
    eleven_negative_numerator_neg hr
  have hcr : (-(10 * r ^ 11) + 11 * r ^ 10 + 2) /
      ((r ^ 11 + 2) * (r ^ 10 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_eleven_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fEleven fElevenNum fElevenDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fElevenNum (r : ℝ) :
    HasDerivAt fElevenNum (21 * r ^ 20 + 462 * r ^ 10 - 420 * r ^ 9) r := by
  unfold fElevenNum
  convert (((hasDerivAt_pow 21 r).add ((hasDerivAt_pow 11 r).const_mul (42 : ℝ))).sub
    ((hasDerivAt_pow 10 r).const_mul (42 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fEleven {r : ℝ} (hr : 0 < r) :
    HasDerivAt fEleven
      (-4 * r ^ 9 * critEleven r / ((r ^ 11 + 2) ^ 2 * (r ^ 10 + 2) ^ 2)) r := by
  have hN : HasDerivAt fElevenNum (21 * r ^ 20 + 462 * r ^ 10 - 420 * r ^ 9) r :=
    hasDerivAt_fElevenNum r
  have hD : HasDerivAt fElevenDen
      ((11 * r ^ 10) * (r ^ 10 + 2) + (r ^ 11 + 2) * (10 * r ^ 9)) r := by
    unfold fElevenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 11 + 2) (11 * r ^ 10) r := by
      simpa using (hasDerivAt_pow 11 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 10 + 2) (10 * r ^ 9) r := by
      simpa using (hasDerivAt_pow 10 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fElevenDen r ≠ 0 := (fElevenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fEleven
  refine h.congr_deriv ?_
  unfold critEleven fElevenNum fElevenDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critEleven (r : ℝ) :
    HasDerivAt critEleven (critElevenDeriv r) r := by
  unfold critEleven critElevenDeriv
  convert (((((hasDerivAt_pow 22 r).const_mul (100 : ℝ)).sub
    ((hasDerivAt_pow 21 r).const_mul (121 : ℝ))).sub
    ((hasDerivAt_pow 11 r).const_mul (84 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (484 : ℝ))) |>.add_const 400 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critEleven : StrictMonoOn critEleven (Set.Ici (5 / 4 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (5 / 4 : ℝ))
  · intro r _
    exact (hasDerivAt_critEleven r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critEleven r).hasDerivWithinAt
  · intro r hr
    have hr' : 5 / 4 ≤ r := interior_subset hr
    exact critElevenDeriv_pos_of_five_quarters_le hr'

noncomputable def maximizerLowerEleven : ℝ := 128790376285167842 / 100000000000000000
noncomputable def maximizerUpperEleven : ℝ := 128790376285167843 / 100000000000000000

lemma maximizerEleven_interval_width :
    maximizerUpperEleven - maximizerLowerEleven = 1 / 100000000000000000 := by
  norm_num [maximizerUpperEleven, maximizerLowerEleven]

lemma critEleven_lower_neg : critEleven maximizerLowerEleven < 0 := by
  norm_num [critEleven, maximizerLowerEleven]

lemma critEleven_upper_pos : 0 < critEleven maximizerUpperEleven := by
  norm_num [critEleven, maximizerUpperEleven]

lemma exists_critEleven_root :
    ∃ r ∈ Ioo maximizerLowerEleven maximizerUpperEleven, critEleven r = 0 := by
  have hcont : ContinuousOn critEleven
      (Icc maximizerLowerEleven maximizerUpperEleven) := by
    unfold critEleven
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critEleven maximizerLowerEleven)
      (critEleven maximizerUpperEleven) := by
    constructor
    · exact critEleven_lower_neg.le
    · exact critEleven_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerEleven, maximizerUpperEleven] :
      maximizerLowerEleven ≤ maximizerUpperEleven) hcont hzero
  have hrlow : r ≠ maximizerLowerEleven := by
    intro h
    subst r
    exact (ne_of_lt critEleven_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperEleven := by
    intro h
    subst r
    exact (ne_of_gt critEleven_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critEleven_neg_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critEleven r₀ = 0) : critEleven r < 0 := by
  have hlt := strictMonoOn_critEleven hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critEleven_pos_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critEleven r₀ = 0) : 0 < critEleven r := by
  have hlt := strictMonoOn_critEleven hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fEleven_Ici : ContinuousOn fEleven (Set.Ici (5 / 4 : ℝ)) := by
  intro r hr
  change 5 / 4 ≤ r at hr
  exact (hasDerivAt_fEleven (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fEleven_pos_of_lt_root {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r < r₀) (hroot : critEleven r₀ = 0) : 0 < deriv fEleven r := by
  rw [(hasDerivAt_fEleven (by linarith : 0 < r)).deriv]
  have hcrit := critEleven_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 9 * critEleven r := by
    have hpos : 0 < (4 * r ^ 9) * (-critEleven r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fEleven_neg_of_root_lt {r r₀ : ℝ} (hr : 5 / 4 ≤ r) (hr₀ : 5 / 4 ≤ r₀)
    (h : r₀ < r) (hroot : critEleven r₀ = 0) : deriv fEleven r < 0 := by
  rw [(hasDerivAt_fEleven (by linarith : 0 < r)).deriv]
  have hcrit := critEleven_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 9 * critEleven r < 0 := by
    have hpos : 0 < (4 * r ^ 9) * critEleven r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelEleven_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerEleven maximizerUpperEleven,
      critEleven r₀ = 0 ∧
      IsMaxOn fEleven (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fEleven r < fEleven r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEleven_root
  have hr₀2 : 5 / 4 ≤ r₀ := by
    have hlow : 5 / 4 ≤ maximizerLowerEleven := by
      norm_num [maximizerLowerEleven]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fEleven (Icc (5 / 4 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (5 / 4 : ℝ) r₀)
    · exact continuousOn_fEleven_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fEleven_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fEleven (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fEleven_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 5 / 4 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fEleven_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

noncomputable def criticalValueElevenNum (r : ℝ) : ℝ :=
  21 * r ^ 11 + 462 * r - 420

noncomputable def criticalValueElevenDen (r : ℝ) : ℝ :=
  21 * r ^ 11 + 22 * r + 20

noncomputable def criticalValueEleven (r : ℝ) : ℝ :=
  criticalValueElevenNum r / criticalValueElevenDen r

lemma criticalValueElevenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueElevenDen r := by
  unfold criticalValueElevenDen
  positivity

lemma fEleven_eq_criticalValueEleven_of_critEleven_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critEleven r = 0) : fEleven r = criticalValueEleven r := by
  have hD : 0 < fElevenDen r := fElevenDen_pos hr
  have hB : 0 < criticalValueElevenDen r := criticalValueElevenDen_pos hr.le
  change fElevenNum r / fElevenDen r = criticalValueElevenNum r / criticalValueElevenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fElevenNum r * criticalValueElevenDen r -
      criticalValueElevenNum r * fElevenDen r = 4 * critEleven r := by
    unfold fElevenNum fElevenDen criticalValueElevenNum criticalValueElevenDen critEleven
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueElevenNum (r : ℝ) :
    HasDerivAt criticalValueElevenNum (231 * r ^ 10 + 462) r := by
  unfold criticalValueElevenNum
  convert (((hasDerivAt_pow 11 r).const_mul (21 : ℝ)).add
    ((hasDerivAt_id r).const_mul (462 : ℝ))) |>.sub_const 420 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueElevenDen (r : ℝ) :
    HasDerivAt criticalValueElevenDen (231 * r ^ 10 + 22) r := by
  unfold criticalValueElevenDen
  convert (((hasDerivAt_pow 11 r).const_mul (21 : ℝ)).add
    ((hasDerivAt_id r).const_mul (22 : ℝ))) |>.add_const 20 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueEleven {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueEleven
      (9240 * (-10 * r ^ 11 + 11 * r ^ 10 + 2) / (criticalValueElevenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueElevenNum (231 * r ^ 10 + 462) r :=
    hasDerivAt_criticalValueElevenNum r
  have hD : HasDerivAt criticalValueElevenDen (231 * r ^ 10 + 22) r :=
    hasDerivAt_criticalValueElevenDen r
  have hne : criticalValueElevenDen r ≠ 0 := (criticalValueElevenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueEleven
  refine h.congr_deriv ?_
  have hB : 0 < 21 * r ^ 11 + 22 * r + 20 := by positivity
  unfold criticalValueElevenNum criticalValueElevenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueEleven :
    StrictAntiOn criticalValueEleven (Set.Ici (5 / 4 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (5 / 4 : ℝ))
  · intro r hr
    change 5 / 4 ≤ r at hr
    exact (hasDerivAt_criticalValueEleven (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 5 / 4 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueEleven hr0).deriv]
    have hnum : 9240 * (-10 * r ^ 11 + 11 * r ^ 10 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (eleven_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueElevenDen_pos hr0))

noncomputable def maximumLowerEleven : ℝ := 1326564757240971 / 1000000000000000
noncomputable def maximumUpperEleven : ℝ := 1326564757240972 / 1000000000000000
noncomputable def elevenWitnessValue : ℝ := maximumLowerEleven
noncomputable def elevenCap : ℝ := maximumUpperEleven
noncomputable def elevenPos : ℝ := (elevenCap + 1) / 2

lemma maximumLowerEleven_le_criticalValueEleven_upper :
    maximumLowerEleven ≤ criticalValueEleven maximizerUpperEleven := by
  norm_num [maximumLowerEleven, criticalValueEleven, criticalValueElevenNum,
    criticalValueElevenDen, maximizerUpperEleven]

lemma criticalValueEleven_lower_le_maximumUpperEleven :
    criticalValueEleven maximizerLowerEleven ≤ maximumUpperEleven := by
  norm_num [maximumUpperEleven, criticalValueEleven, criticalValueElevenNum,
    criticalValueElevenDen, maximizerLowerEleven]

lemma fEleven_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerEleven maximizerUpperEleven)
    (hroot : critEleven r₀ = 0) :
    maximumLowerEleven ≤ fEleven r₀ ∧ fEleven r₀ ≤ maximumUpperEleven := by
  have hLdom : 5 / 4 ≤ maximizerLowerEleven := by
    norm_num [maximizerLowerEleven]
  have hUdom : 5 / 4 ≤ maximizerUpperEleven := by
    norm_num [maximizerUpperEleven]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fEleven_eq_criticalValueEleven_of_critEleven_eq_zero hrpos hroot
  have hlower : criticalValueEleven maximizerUpperEleven ≤ fEleven r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueEleven hrdom hUdom hr₀.2).le
  have hupper : fEleven r₀ ≤ criticalValueEleven maximizerLowerEleven := by
    rw [hid]
    exact (strictAntiOn_criticalValueEleven hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerEleven_le_criticalValueEleven_upper.trans hlower,
    hupper.trans criticalValueEleven_lower_le_maximumUpperEleven⟩

theorem exists_twoLevelEleven_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerEleven maximizerUpperEleven,
      critEleven r₀ = 0 ∧
      IsMaxOn fEleven (Set.Ici (5 / 4 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (5 / 4 : ℝ), r ≠ r₀ → fEleven r < fEleven r₀) ∧
      maximumLowerEleven ≤ fEleven r₀ ∧ fEleven r₀ ≤ maximumUpperEleven := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelEleven_unique_maximizer
  have hbounds := fEleven_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumEleven_value_width :
    maximumUpperEleven - maximumLowerEleven = 1 / 1000000000000000 := by
  norm_num [maximumUpperEleven, maximumLowerEleven]

lemma fEleven_le_sharpMenuConstant {r : ℝ} (hr : 5 / 4 ≤ r) :
    fEleven r ≤ sharpMenuConstant 3 11 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 11) (c := fEleven r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_eleven_twoLevel_of_five_quarters_le hr)

lemma maximumLowerEleven_le_sharpMenuConstant :
    maximumLowerEleven ≤ sharpMenuConstant 3 11 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEleven_root
  have hLdom : 5 / 4 ≤ maximizerLowerEleven := by
    norm_num [maximizerLowerEleven]
  have hrdom : 5 / 4 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fEleven_maximizer_value_bounds hr₀ hroot).1.trans
    (fEleven_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionElevenM8

namespace SafeAgents.Rough.Cap4.ThreeActionElevenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Outside the classified region, the normalized coefficient is at most
`29/25`.  Every coefficient after shifting by `4/5` is nonnegative. -/
lemma capNormEleven_le_complementCap {t : ℝ} (ht : 4 / 5 ≤ t) :
    capNormEleven t ≤ 29 / 25 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₁ : 0 < 1 + 2 * t ^ 11 := by positivity
  have h₁₀ : 0 < 1 + 2 * t ^ 10 := by positivity
  have hg : capNormEleven t =
      (1 + 22 * t ^ 10 - 20 * t ^ 11) /
        ((1 + 2 * t ^ 11) * (1 + 2 * t ^ 10)) := by
    unfold capNormEleven
    field_simp [h₁₁.ne', h₁₀.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₁ h₁₀)]
  have hu : 0 ≤ t - 4 / 5 := by linarith
  have hcert : (29 / 25 : ℝ) *
        ((1 + 2 * t ^ 11) * (1 + 2 * t ^ 10)) -
        (1 + 22 * t ^ 10 - 20 * t ^ 11) =
        (82802028100564/11920928955078125) +
        (2555530325262336/2384185791015625) * (t - 4 / 5) ^ 1 +
        (2882885162631168/95367431640625) * (t - 4 / 5) ^ 2 +
        (4458968174166016/19073486328125) * (t - 4 / 5) ^ 3 +
        (4145139195936768/3814697265625) * (t - 4 / 5) ^ 4 +
        (14250841582731264/3814697265625) * (t - 4 / 5) ^ 5 +
        (8045261055154176/762939453125) * (t - 4 / 5) ^ 6 +
        (779327255909376/30517578125) * (t - 4 / 5) ^ 7 +
        (324868174460352/6103515625) * (t - 4 / 5) ^ 8 +
        (115173663694016/1220703125) * (t - 4 / 5) ^ 9 +
        (171825925228524/1220703125) * (t - 4 / 5) ^ 10 +
        (42907994979006/244140625) * (t - 4 / 5) ^ 11 +
        (1787606073344/9765625) * (t - 4 / 5) ^ 12 +
        (309393358848/1953125) * (t - 4 / 5) ^ 13 +
        (44199051264/390625) * (t - 4 / 5) ^ 14 +
        (25782779904/390625) * (t - 4 / 5) ^ 15 +
        (2417135616/78125) * (t - 4 / 5) ^ 16 +
        (35546112/3125) * (t - 4 / 5) ^ 17 +
        (1974784/625) * (t - 4 / 5) ^ 18 +
        (77952/125) * (t - 4 / 5) ^ 19 +
        (9744/125) * (t - 4 / 5) ^ 20 +
        (116/25) * (t - 4 / 5) ^ 21 := by
    ring
  have hpoly : 0 ≤ (29 / 25 : ℝ) *
      ((1 + 2 * t ^ 11) * (1 + 2 * t ^ 10)) -
      (1 + 22 * t ^ 10 - 20 * t ^ 11) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_elevenPos : 1 ≤ elevenPos := by
  norm_num [elevenPos, elevenCap, maximumUpperEleven]

lemma complementCap_le_elevenPos : 29 / 25 ≤ elevenPos := by
  norm_num [elevenPos, elevenCap, maximumUpperEleven]

lemma one_add_negEleven_le_elevenPos : 1 + 17 / 125 ≤ elevenPos := by
  norm_num [elevenPos, elevenCap, maximumUpperEleven]

lemma capNormEleven_le_elevenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormEleven t ≤ elevenPos := by
  by_cases hsmall : t ≤ 4 / 5
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormEleven 0 = 1 := by norm_num [capNormEleven]
      rw [h0]
      exact one_le_elevenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelEleven_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (5 / 4 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fEleven (1 / t) ≤ fEleven r₀ := hmax hmem
      rw [fEleven_inv_eq_capNormEleven htpos] at hle
      have hup' : fEleven r₀ ≤ elevenCap := by simpa [elevenCap] using hup
      dsimp [elevenPos]
      linarith
  · have hlarge : 4 / 5 ≤ t := le_of_not_ge hsmall
    exact (capNormEleven_le_complementCap hlarge).trans complementCap_le_elevenPos

lemma power_mean_eleven_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 10 + v ^ 10) ^ 11 ≤ 2 * (u ^ 11 + v ^ 11) ^ 10 := by
  have hfactor : 2 * (u ^ 11 + v ^ 11) ^ 10 - (u ^ 10 + v ^ 10) ^ 11 =
      (u - v) ^ 2 * (
        1 * u ^ 108 +
        2 * u ^ 107 * v +
        3 * u ^ 106 * v ^ 2 +
        4 * u ^ 105 * v ^ 3 +
        5 * u ^ 104 * v ^ 4 +
        6 * u ^ 103 * v ^ 5 +
        7 * u ^ 102 * v ^ 6 +
        8 * u ^ 101 * v ^ 7 +
        9 * u ^ 100 * v ^ 8 +
        10 * u ^ 99 * v ^ 9 +
        10 * u ^ 97 * v ^ 11 +
        20 * u ^ 96 * v ^ 12 +
        30 * u ^ 95 * v ^ 13 +
        40 * u ^ 94 * v ^ 14 +
        50 * u ^ 93 * v ^ 15 +
        60 * u ^ 92 * v ^ 16 +
        70 * u ^ 91 * v ^ 17 +
        80 * u ^ 90 * v ^ 18 +
        90 * u ^ 89 * v ^ 19 +
        45 * u ^ 88 * v ^ 20 +
        45 * u ^ 86 * v ^ 22 +
        90 * u ^ 85 * v ^ 23 +
        135 * u ^ 84 * v ^ 24 +
        180 * u ^ 83 * v ^ 25 +
        225 * u ^ 82 * v ^ 26 +
        270 * u ^ 81 * v ^ 27 +
        315 * u ^ 80 * v ^ 28 +
        360 * u ^ 79 * v ^ 29 +
        240 * u ^ 78 * v ^ 30 +
        120 * u ^ 77 * v ^ 31 +
        120 * u ^ 75 * v ^ 33 +
        240 * u ^ 74 * v ^ 34 +
        360 * u ^ 73 * v ^ 35 +
        480 * u ^ 72 * v ^ 36 +
        600 * u ^ 71 * v ^ 37 +
        720 * u ^ 70 * v ^ 38 +
        840 * u ^ 69 * v ^ 39 +
        630 * u ^ 68 * v ^ 40 +
        420 * u ^ 67 * v ^ 41 +
        210 * u ^ 66 * v ^ 42 +
        210 * u ^ 64 * v ^ 44 +
        420 * u ^ 63 * v ^ 45 +
        630 * u ^ 62 * v ^ 46 +
        840 * u ^ 61 * v ^ 47 +
        1050 * u ^ 60 * v ^ 48 +
        1260 * u ^ 59 * v ^ 49 +
        1008 * u ^ 58 * v ^ 50 +
        756 * u ^ 57 * v ^ 51 +
        504 * u ^ 56 * v ^ 52 +
        252 * u ^ 55 * v ^ 53 +
        252 * u ^ 53 * v ^ 55 +
        504 * u ^ 52 * v ^ 56 +
        756 * u ^ 51 * v ^ 57 +
        1008 * u ^ 50 * v ^ 58 +
        1260 * u ^ 49 * v ^ 59 +
        1050 * u ^ 48 * v ^ 60 +
        840 * u ^ 47 * v ^ 61 +
        630 * u ^ 46 * v ^ 62 +
        420 * u ^ 45 * v ^ 63 +
        210 * u ^ 44 * v ^ 64 +
        210 * u ^ 42 * v ^ 66 +
        420 * u ^ 41 * v ^ 67 +
        630 * u ^ 40 * v ^ 68 +
        840 * u ^ 39 * v ^ 69 +
        720 * u ^ 38 * v ^ 70 +
        600 * u ^ 37 * v ^ 71 +
        480 * u ^ 36 * v ^ 72 +
        360 * u ^ 35 * v ^ 73 +
        240 * u ^ 34 * v ^ 74 +
        120 * u ^ 33 * v ^ 75 +
        120 * u ^ 31 * v ^ 77 +
        240 * u ^ 30 * v ^ 78 +
        360 * u ^ 29 * v ^ 79 +
        315 * u ^ 28 * v ^ 80 +
        270 * u ^ 27 * v ^ 81 +
        225 * u ^ 26 * v ^ 82 +
        180 * u ^ 25 * v ^ 83 +
        135 * u ^ 24 * v ^ 84 +
        90 * u ^ 23 * v ^ 85 +
        45 * u ^ 22 * v ^ 86 +
        45 * u ^ 20 * v ^ 88 +
        90 * u ^ 19 * v ^ 89 +
        80 * u ^ 18 * v ^ 90 +
        70 * u ^ 17 * v ^ 91 +
        60 * u ^ 16 * v ^ 92 +
        50 * u ^ 15 * v ^ 93 +
        40 * u ^ 14 * v ^ 94 +
        30 * u ^ 13 * v ^ 95 +
        20 * u ^ 12 * v ^ 96 +
        10 * u ^ 11 * v ^ 97 +
        10 * u ^ 9 * v ^ 99 +
        9 * u ^ 8 * v ^ 100 +
        8 * u ^ 7 * v ^ 101 +
        7 * u ^ 6 * v ^ 102 +
        6 * u ^ 5 * v ^ 103 +
        5 * u ^ 4 * v ^ 104 +
        4 * u ^ 3 * v ^ 105 +
        3 * u ^ 2 * v ^ 106 +
        2 * u * v ^ 107 +
        1 * v ^ 108) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 11 + v ^ 11) ^ 10 - (u ^ 10 + v ^ 10) ^ 11 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_eleven_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 11 q a =
      11 / (∑ b ∈ t, (q a / q b) ^ 11) -
        10 / (∑ b ∈ t, (q a / q b) ^ 10) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-10 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-11 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 10 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 11 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-10 : ℝ) = ((q b) ^ 10)⁻¹ := by
    rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-11 : ℝ) = ((q b) ^ 11)⁻¹ := by
    rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 10) =
      q a ^ 10 * ∑ b ∈ t, q b ^ (-10 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 10) = ∑ b ∈ t, q a ^ 10 * ((q b) ^ 10)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 10 * ∑ b ∈ t, ((q b) ^ 10)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 10 * ∑ b ∈ t, q b ^ (-10 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 11) =
      q a ^ 11 * ∑ b ∈ t, q b ^ (-11 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 11) = ∑ b ∈ t, q a ^ 11 * ((q b) ^ 11)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 11 * ∑ b ∈ t, ((q b) ^ 11)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 11 * ∑ b ∈ t, q b ^ (-11 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-eleven coefficient using only the other entries' ratios. -/
lemma menuCoeff_eleven_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 11 q a =
      11 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11) -
        10 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 10) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 10) =
          (q a / q a) ^ 10 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 10) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 10 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 11) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 11) =
          (q a / q a) ^ 11 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 11) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 11 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_eleven_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-eleven coefficient on at most three actions is at most
`elevenPos`. -/
lemma menuCoeff_eleven_le_elevenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 11 q a ≤ elevenPos := by
  classical
  rw [menuCoeff_eleven_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormEleven] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 10) (c := elevenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_eleven_two hu hv)
      (fun u hu => by simpa [capNormEleven] using capNormEleven_le_elevenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionElevenM8

namespace SafeAgents.Rough.Cap4.ThreeActionElevenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_ten_div_sum_neg_eleven {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-10 : ℝ)) / (∑ a ∈ t, q a ^ (-11 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-11 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-11 : ℝ) ≤ q a ^ (-10 : ℝ) := by
    intro a ha
    rw [show (-10 : ℝ) = 1 + (-11) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_eleven_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 11 q a =
      (q a ^ (-11 : ℝ) / (∑ b ∈ t, q b ^ (-11 : ℝ))) *
        (11 - 10 * q a / ((∑ b ∈ t, q b ^ (-10 : ℝ)) /
          (∑ b ∈ t, q b ^ (-11 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-10 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-11 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-10 : ℝ) = q a * q a ^ (-11 : ℝ) := by
    rw [show (-10 : ℝ) = 1 + (-11) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 121/100`. -/
lemma rpow_neg_eleven_mul_le {x : ℝ} (hx : 11 / 10 ≤ x) :
    x ^ (-11 : ℝ) * (10 * x - 11) ≤ (10 / 11) ^ 21 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-11 : ℝ) = (x ^ (11 : ℕ))⁻¹ := by
    rw [show (-11 : ℝ) = -((11 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (11 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (10 / 11 : ℝ) ^ 21 * x ^ 11 - (10 * x - 11) =
      ((100 * x - 121) ^ 2 * (100000000000000000 * x ^ 9 +
        242000000000000000 * x ^ 8 + 439230000000000000 * x ^ 7 +
        708624400000000000 * x ^ 6 + 1071794405000000000 * x ^ 5 +
        1556245476060000000 * x ^ 4 + 2196899863704700000 * x ^ 3 +
        3037998668665928000 * x ^ 2 + 4135475687721494490 * x +
        5559917313492231481)) /
        7400249944258160101211 := by
    ring_nf
  have hnonneg : 0 ≤ (10 / 11 : ℝ) ^ 21 * x ^ 11 - (10 * x - 11) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_eleven_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 11 q a ≤ (10 / 11) ^ 21 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-10 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-11 : ℝ)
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
    exact min_le_sum_neg_ten_div_sum_neg_eleven ht hq hmin
  have hZ₁₁min : q a₀ ^ (-11 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 11 q a =
      (q a ^ (-11 : ℝ) / Z₁₁) * (11 - 10 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_eleven_eq_ratio ht hq ha
  have hM : 0 ≤ (10 / 11 : ℝ) ^ 21 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 11 q a
  · linarith
  have hcneg : menuCoeff t 11 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-11 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 11 - 10 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-11 : ℝ) / Z₁₁) * (11 - 10 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (11 : ℝ) / 10 < q a / μ := by
    have h1 : 11 < (10 * q a) / μ := by linarith [hbracket]
    have h2 : 11 * μ < 10 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 11 / 10 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-11 : ℝ) = q a₀ ^ (-11 : ℝ) * x ^ (-11 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-11 : ℝ) / Z₁₁ ≤ x ^ (-11 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-11 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 10 * q a / q a₀ - 11 = 10 * x - 11 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-11 : ℝ) / Z₁₁) * (11 - 10 * q a / μ)) =
        (q a ^ (-11 : ℝ) / Z₁₁) * (10 * q a / μ - 11) := by ring
    _ ≤ (q a ^ (-11 : ℝ) / Z₁₁) * (10 * q a / q a₀ - 11) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 10 * q a / μ = 10 * (q a / μ) := by ring
      have h2q0 : 10 * q a / q a₀ = 10 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-11 : ℝ) / Z₁₁) * (10 * x - 11) := by rw [hfactor]
    _ ≤ x ^ (-11 : ℝ) * (10 * x - 11) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (10 / 11) ^ 21 := rpow_neg_eleven_mul_le hx

lemma neg_eleven_constant_le_17_125 : (10 / 11 : ℝ) ^ 21 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_eleven_le_elevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 11 q a|) ≤ elevenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * elevenPos - 1 = elevenCap := by
    dsimp [elevenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 11 q a) ht hcard (sum_menuCoeff ht hq)
    (P := elevenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_eleven_le_elevenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_eleven_le ht hq ha₀ hmin ha).trans
      neg_eleven_constant_le_17_125)
    one_le_elevenPos one_add_negEleven_le_elevenPos

lemma menuMeanBound_fin_three_eleven_elevenCap :
    MenuMeanBound (Fin 3) 3 11 elevenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eleven_le_elevenCap ht hcard hq

lemma universalMenuBound_three_eleven_elevenCap :
    UniversalMenuBound 3 11 elevenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eleven_le_elevenCap ht hcard hq

lemma sharpMenuConstant_three_eleven_le_elevenCap :
    sharpMenuConstant 3 11 ≤ elevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_eleven_elevenCap

noncomputable def elevenRationalWitnessValue : ℝ := fEleven maximizerUpperEleven

lemma sum_abs_menuCoeff_eleven_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 11
      (witnessQ maximizerUpperEleven) a|) = elevenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_eleven_twoLevel_of_five_quarters_le
    (by norm_num [maximizerUpperEleven] : 5 / 4 ≤ maximizerUpperEleven)]
  rfl

lemma elevenRationalWitnessValue_le_sharpMenuConstant :
    elevenRationalWitnessValue ≤ sharpMenuConstant 3 11 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 11) (c := elevenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperEleven)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperEleven]) i)
    sum_abs_menuCoeff_eleven_twoLevel_maximizerUpper

lemma elevenWitnessValue_le_elevenRationalWitnessValue :
    elevenWitnessValue ≤ elevenRationalWitnessValue := by
  norm_num [elevenWitnessValue, maximumLowerEleven, elevenRationalWitnessValue,
    fEleven, fElevenNum, fElevenDen, maximizerUpperEleven]

lemma elevenWitnessValue_le_sharpMenuConstant :
    elevenWitnessValue ≤ sharpMenuConstant 3 11 :=
  elevenWitnessValue_le_elevenRationalWitnessValue.trans
    elevenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_eleven_bracket_elevenCap :
    elevenWitnessValue ≤ sharpMenuConstant 3 11 ∧
      sharpMenuConstant 3 11 ≤ elevenCap :=
  ⟨elevenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_eleven_le_elevenCap⟩

lemma elevenCap_bracket_width :
    elevenCap - elevenWitnessValue = 1 / 1000000000000000 := by
  norm_num [elevenCap, elevenWitnessValue, maximumUpperEleven, maximumLowerEleven]

lemma elevenCap_eq_explicit : elevenCap = 1326564757240972 / 1000000000000000 := by
  rfl

lemma elevenPos_eq_explicit : elevenPos = 2326564757240972 / 2000000000000000 := by
  norm_num [elevenPos, elevenCap, maximumUpperEleven]

lemma elevenCap_lt_four_thirds : elevenCap < 4 / 3 := by
  norm_num [elevenCap, maximumUpperEleven]

lemma sharpMenuConstant_three_eleven_lt_four_thirds :
    sharpMenuConstant 3 11 < 4 / 3 :=
  sharpMenuConstant_three_eleven_le_elevenCap.trans_lt elevenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_eleven_explicit :
    MenuMeanBound (Fin 3) 3 11 (1326564757240972 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_eleven_le_elevenCap (A := Fin 3) ht hcard hq
  norm_num [elevenCap, maximumUpperEleven] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_eleven_bracket_explicit :
    (1326564757240971 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 11 ∧
      sharpMenuConstant 3 11 ≤ 1326564757240972 / 1000000000000000 := by
  simpa only [elevenWitnessValue, elevenCap, maximumLowerEleven, maximumUpperEleven] using
    sharpMenuConstant_three_eleven_bracket_elevenCap

end SafeAgents.Rough.Cap4.ThreeActionElevenM8

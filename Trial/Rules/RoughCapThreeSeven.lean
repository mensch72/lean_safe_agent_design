import Trial.Rules.RoughCapFourThreeActionFiveSix
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Three-action exponent seven: exact two-level scalar classification

All endpoints are rational.  The critical polynomial is strictly increasing on
`[3/2, ∞)`, and the reduced critical value is strictly decreasing there.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionSevenM10

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

set_option maxHeartbeats 2000000

noncomputable def fSevenNum (r : ℝ) : ℝ :=
  r ^ 13 + 26 * r ^ 7 - 26 * r ^ 6 - 4

noncomputable def fSevenDen (r : ℝ) : ℝ := (r ^ 7 + 2) * (r ^ 6 + 2)

noncomputable def fSeven (r : ℝ) : ℝ := fSevenNum r / fSevenDen r

noncomputable def critSeven (r : ℝ) : ℝ :=
  36 * r ^ 14 - 49 * r ^ 13 - 52 * r ^ 7 - 196 * r + 144

noncomputable def critSevenDeriv (r : ℝ) : ℝ :=
  504 * r ^ 13 - 637 * r ^ 12 - 364 * r ^ 6 - 196

noncomputable def capNormSeven (t : ℝ) : ℝ :=
  7 / (1 + 2 * t ^ 7) - 6 / (1 + 2 * t ^ 6)

lemma menuCoeff_seven_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 7 (witnessQ r) a =
      if a = 0 then
        r ^ 6 * (r ^ 7 + 14 * r - 12) / ((r ^ 7 + 2) * (r ^ 6 + 2))
      else
        (-6 * r ^ 7 + 7 * r ^ 6 + 2) / ((r ^ 7 + 2) * (r ^ 6 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma critSevenDeriv_pos_of_three_halves_le {r : ℝ} (hr : 3 / 2 ≤ r) :
    0 < critSevenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h6 : (3 / 2 : ℝ) ^ 6 ≤ r ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 6
    norm_num at h ⊢
    exact h
  have h6' : (3 / 2 : ℝ) ^ 6 * r ^ 6 ≤ r ^ 12 := by
    calc
      (3 / 2 : ℝ) ^ 6 * r ^ 6 ≤ r ^ 6 * r ^ 6 :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = r ^ 12 := by ring
  have hlin : (119 : ℝ) ≤ 504 * r - 637 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 12)
  have hprod := mul_le_mul_of_nonneg_left h6' (by norm_num : (0 : ℝ) ≤ 119)
  unfold critSevenDeriv
  nlinarith [h6, hmul, hprod]

lemma fSevenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fSevenDen r := by
  unfold fSevenDen
  positivity

lemma fSeven_inv_eq_capNormSeven {t : ℝ} (ht : 0 < t) :
    fSeven (1 / t) = 2 * capNormSeven t - 1 := by
  unfold fSeven fSevenNum fSevenDen capNormSeven
  field_simp [ht.ne']
  ring

/-- On `r ≥ 3/2`, the exponent-seven absolute coefficient sum is `fSeven`. -/
lemma sum_abs_menuCoeff_seven_twoLevel_of_three_halves_le {r : ℝ}
    (hr : 3 / 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 7
      (witnessQ r) a|) = fSeven r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 7 + 2) * (r ^ 6 + 2) := by positivity
  have hc0num : 0 < r ^ 6 * (r ^ 7 + 14 * r - 12) := by
    apply mul_pos (pow_pos hrpos 6)
    nlinarith [pow_pos hrpos 7]
  have hc0 : 0 < r ^ 6 * (r ^ 7 + 14 * r - 12) /
      ((r ^ 7 + 2) * (r ^ 6 + 2)) := div_pos hc0num hD
  have h6 : (3 / 2 : ℝ) ^ 6 ≤ r ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 6
    norm_num at h ⊢
    exact h
  have hlin : (2 : ℝ) ≤ 6 * r - 7 := by linarith
  have hprod : (3 / 2 : ℝ) ^ 6 * 2 ≤ r ^ 6 * (6 * r - 7) :=
    mul_le_mul h6 hlin (by norm_num) (by positivity)
  have hcrnum : -6 * r ^ 7 + 7 * r ^ 6 + 2 < 0 := by
    have hfactor : -6 * r ^ 7 + 7 * r ^ 6 + 2 =
        2 - r ^ 6 * (6 * r - 7) := by ring
    rw [hfactor]
    norm_num at hprod
    linarith
  have hcr : (-(6 * r ^ 7) + 7 * r ^ 6 + 2) /
      ((r ^ 7 + 2) * (r ^ 6 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_seven_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fSeven fSevenNum fSevenDen
  field_simp [hD.ne']
  ring

lemma hasDerivAt_fSevenNum (r : ℝ) :
    HasDerivAt fSevenNum (13 * r ^ 12 + 182 * r ^ 6 - 156 * r ^ 5) r := by
  unfold fSevenNum
  convert (((hasDerivAt_pow 13 r).add ((hasDerivAt_pow 7 r).const_mul (26 : ℝ))).sub
    ((hasDerivAt_pow 6 r).const_mul (26 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fSeven {r : ℝ} (hr : 0 < r) :
    HasDerivAt fSeven
      (-4 * r ^ 5 * critSeven r / ((r ^ 7 + 2) ^ 2 * (r ^ 6 + 2) ^ 2)) r := by
  have hN : HasDerivAt fSevenNum (13 * r ^ 12 + 182 * r ^ 6 - 156 * r ^ 5) r :=
    hasDerivAt_fSevenNum r
  have hD : HasDerivAt fSevenDen
      ((7 * r ^ 6) * (r ^ 6 + 2) + (r ^ 7 + 2) * (6 * r ^ 5)) r := by
    unfold fSevenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 7 + 2) (7 * r ^ 6) r := by
      simpa using (hasDerivAt_pow 7 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 6 + 2) (6 * r ^ 5) r := by
      simpa using (hasDerivAt_pow 6 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fSevenDen r ≠ 0 := (fSevenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fSeven
  refine h.congr_deriv ?_
  unfold critSeven fSevenNum fSevenDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critSeven (r : ℝ) :
    HasDerivAt critSeven (critSevenDeriv r) r := by
  unfold critSeven critSevenDeriv
  convert (((((hasDerivAt_pow 14 r).const_mul (36 : ℝ)).sub
    ((hasDerivAt_pow 13 r).const_mul (49 : ℝ))).sub
    ((hasDerivAt_pow 7 r).const_mul (52 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (196 : ℝ))) |>.add_const 144 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critSeven : StrictMonoOn critSeven (Set.Ici (3 / 2 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (3 / 2 : ℝ))
  · intro r _
    exact (hasDerivAt_critSeven r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critSeven r).hasDerivWithinAt
  · intro r hr
    have hr' : 3 / 2 ≤ r := interior_subset hr
    exact critSevenDeriv_pos_of_three_halves_le hr'

noncomputable def maximizerLowerSeven : ℝ := 15056385401 / 10000000000
noncomputable def maximizerUpperSeven : ℝ := 15056385402 / 10000000000

lemma maximizerSeven_interval_width :
    maximizerUpperSeven - maximizerLowerSeven = 1 / 10000000000 := by
  norm_num [maximizerUpperSeven, maximizerLowerSeven]

lemma critSeven_lower_neg : critSeven maximizerLowerSeven < 0 := by
  norm_num [critSeven, maximizerLowerSeven]

lemma critSeven_upper_pos : 0 < critSeven maximizerUpperSeven := by
  norm_num [critSeven, maximizerUpperSeven]

lemma exists_critSeven_root :
    ∃ r ∈ Ioo maximizerLowerSeven maximizerUpperSeven, critSeven r = 0 := by
  have hcont : ContinuousOn critSeven
      (Icc maximizerLowerSeven maximizerUpperSeven) := by
    unfold critSeven
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSeven maximizerLowerSeven)
      (critSeven maximizerUpperSeven) := by
    constructor
    · exact critSeven_lower_neg.le
    · exact critSeven_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerSeven, maximizerUpperSeven] :
      maximizerLowerSeven ≤ maximizerUpperSeven) hcont hzero
  have hrlow : r ≠ maximizerLowerSeven := by
    intro h
    subst r
    exact (ne_of_lt critSeven_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperSeven := by
    intro h
    subst r
    exact (ne_of_gt critSeven_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critSeven_neg_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r < r₀) (hroot : critSeven r₀ = 0) : critSeven r < 0 := by
  have hlt := strictMonoOn_critSeven hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critSeven_pos_of_root_lt {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r₀ < r) (hroot : critSeven r₀ = 0) : 0 < critSeven r := by
  have hlt := strictMonoOn_critSeven hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fSeven_Ici : ContinuousOn fSeven (Set.Ici (3 / 2 : ℝ)) := by
  intro r hr
  change 3 / 2 ≤ r at hr
  exact (hasDerivAt_fSeven (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fSeven_pos_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r < r₀) (hroot : critSeven r₀ = 0) : 0 < deriv fSeven r := by
  rw [(hasDerivAt_fSeven (by linarith : 0 < r)).deriv]
  have hcrit := critSeven_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 5 * critSeven r := by
    have hpos : 0 < (4 * r ^ 5) * (-critSeven r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fSeven_neg_of_root_lt {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r₀ < r) (hroot : critSeven r₀ = 0) : deriv fSeven r < 0 := by
  rw [(hasDerivAt_fSeven (by linarith : 0 < r)).deriv]
  have hcrit := critSeven_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 5 * critSeven r < 0 := by
    have hpos : 0 < (4 * r ^ 5) * critSeven r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelSeven_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerSeven maximizerUpperSeven,
      critSeven r₀ = 0 ∧
      IsMaxOn fSeven (Set.Ici (3 / 2 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (3 / 2 : ℝ), r ≠ r₀ → fSeven r < fSeven r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSeven_root
  have hr₀2 : 3 / 2 ≤ r₀ := by
    have hlow : 3 / 2 ≤ maximizerLowerSeven := by
      norm_num [maximizerLowerSeven]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fSeven (Icc (3 / 2 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (3 / 2 : ℝ) r₀)
    · exact continuousOn_fSeven_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fSeven_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fSeven (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fSeven_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 3 / 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fSeven_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (3 / 2 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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

noncomputable def criticalValueSevenNum (r : ℝ) : ℝ :=
  13 * r ^ 7 + 182 * r - 156

noncomputable def criticalValueSevenDen (r : ℝ) : ℝ :=
  13 * r ^ 7 + 14 * r + 12

noncomputable def criticalValueSeven (r : ℝ) : ℝ :=
  criticalValueSevenNum r / criticalValueSevenDen r

lemma criticalValueSevenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueSevenDen r := by
  unfold criticalValueSevenDen
  positivity

lemma fSeven_eq_criticalValueSeven_of_critSeven_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSeven r = 0) : fSeven r = criticalValueSeven r := by
  have hD : 0 < fSevenDen r := fSevenDen_pos hr
  have hB : 0 < criticalValueSevenDen r := criticalValueSevenDen_pos hr.le
  change fSevenNum r / fSevenDen r = criticalValueSevenNum r / criticalValueSevenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fSevenNum r * criticalValueSevenDen r -
      criticalValueSevenNum r * fSevenDen r = 4 * critSeven r := by
    unfold fSevenNum fSevenDen criticalValueSevenNum criticalValueSevenDen critSeven
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueSevenNum (r : ℝ) :
    HasDerivAt criticalValueSevenNum (91 * r ^ 6 + 182) r := by
  unfold criticalValueSevenNum
  convert (((hasDerivAt_pow 7 r).const_mul (13 : ℝ)).add
    ((hasDerivAt_id r).const_mul (182 : ℝ))) |>.sub_const 156 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSevenDen (r : ℝ) :
    HasDerivAt criticalValueSevenDen (91 * r ^ 6 + 14) r := by
  unfold criticalValueSevenDen
  convert (((hasDerivAt_pow 7 r).const_mul (13 : ℝ)).add
    ((hasDerivAt_id r).const_mul (14 : ℝ))) |>.add_const 12 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSeven {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueSeven
      (2184 * (-6 * r ^ 7 + 7 * r ^ 6 + 2) / (criticalValueSevenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueSevenNum (91 * r ^ 6 + 182) r :=
    hasDerivAt_criticalValueSevenNum r
  have hD : HasDerivAt criticalValueSevenDen (91 * r ^ 6 + 14) r :=
    hasDerivAt_criticalValueSevenDen r
  have hne : criticalValueSevenDen r ≠ 0 := (criticalValueSevenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueSeven
  refine h.congr_deriv ?_
  have hB : 0 < 13 * r ^ 7 + 14 * r + 12 := by positivity
  unfold criticalValueSevenNum criticalValueSevenDen
  field_simp [hB.ne']
  ring

lemma seven_negative_numerator_neg {r : ℝ} (hr : 3 / 2 ≤ r) :
    -6 * r ^ 7 + 7 * r ^ 6 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h6 : (3 / 2 : ℝ) ^ 6 ≤ r ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 6
    norm_num at h ⊢
    exact h
  have hlin : (2 : ℝ) ≤ 6 * r - 7 := by linarith
  have hprod : (3 / 2 : ℝ) ^ 6 * 2 ≤ r ^ 6 * (6 * r - 7) :=
    mul_le_mul h6 hlin (by norm_num) (by positivity)
  have hfactor : -6 * r ^ 7 + 7 * r ^ 6 + 2 =
      2 - r ^ 6 * (6 * r - 7) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma strictAntiOn_criticalValueSeven :
    StrictAntiOn criticalValueSeven (Set.Ici (3 / 2 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (3 / 2 : ℝ))
  · intro r hr
    change 3 / 2 ≤ r at hr
    exact (hasDerivAt_criticalValueSeven (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 3 / 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueSeven hr0).deriv]
    have hnum : 2184 * (-6 * r ^ 7 + 7 * r ^ 6 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (seven_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueSevenDen_pos hr0))

noncomputable def maximumLowerSeven : ℝ := 1325335032 / 1000000000
noncomputable def maximumUpperSeven : ℝ := 1325335033 / 1000000000
noncomputable def sevenWitnessValue : ℝ := maximumLowerSeven
noncomputable def sevenCap : ℝ := maximumUpperSeven
noncomputable def sevenPos : ℝ := (sevenCap + 1) / 2

lemma maximumLowerSeven_le_criticalValueSeven_upper :
    maximumLowerSeven ≤ criticalValueSeven maximizerUpperSeven := by
  norm_num [maximumLowerSeven, criticalValueSeven, criticalValueSevenNum,
    criticalValueSevenDen, maximizerUpperSeven]

lemma criticalValueSeven_lower_le_maximumUpperSeven :
    criticalValueSeven maximizerLowerSeven ≤ maximumUpperSeven := by
  norm_num [maximumUpperSeven, criticalValueSeven, criticalValueSevenNum,
    criticalValueSevenDen, maximizerLowerSeven]

lemma fSeven_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerSeven maximizerUpperSeven)
    (hroot : critSeven r₀ = 0) :
    maximumLowerSeven ≤ fSeven r₀ ∧ fSeven r₀ ≤ maximumUpperSeven := by
  have hLdom : 3 / 2 ≤ maximizerLowerSeven := by
    norm_num [maximizerLowerSeven]
  have hUdom : 3 / 2 ≤ maximizerUpperSeven := by
    norm_num [maximizerUpperSeven]
  have hrdom : 3 / 2 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fSeven_eq_criticalValueSeven_of_critSeven_eq_zero hrpos hroot
  have hlower : criticalValueSeven maximizerUpperSeven ≤ fSeven r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueSeven hrdom hUdom hr₀.2).le
  have hupper : fSeven r₀ ≤ criticalValueSeven maximizerLowerSeven := by
    rw [hid]
    exact (strictAntiOn_criticalValueSeven hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerSeven_le_criticalValueSeven_upper.trans hlower,
    hupper.trans criticalValueSeven_lower_le_maximumUpperSeven⟩

theorem exists_twoLevelSeven_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerSeven maximizerUpperSeven,
      critSeven r₀ = 0 ∧
      IsMaxOn fSeven (Set.Ici (3 / 2 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (3 / 2 : ℝ), r ≠ r₀ → fSeven r < fSeven r₀) ∧
      maximumLowerSeven ≤ fSeven r₀ ∧ fSeven r₀ ≤ maximumUpperSeven := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelSeven_unique_maximizer
  have hbounds := fSeven_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumSeven_value_width :
    maximumUpperSeven - maximumLowerSeven = 1 / 1000000000 := by
  norm_num [maximumUpperSeven, maximumLowerSeven]

lemma fSeven_le_sharpMenuConstant {r : ℝ} (hr : 3 / 2 ≤ r) :
    fSeven r ≤ sharpMenuConstant 3 7 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 7) (c := fSeven r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_seven_twoLevel_of_three_halves_le hr)

lemma maximumLowerSeven_le_sharpMenuConstant :
    maximumLowerSeven ≤ sharpMenuConstant 3 7 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSeven_root
  have hLdom : 3 / 2 ≤ maximizerLowerSeven := by
    norm_num [maximizerLowerSeven]
  have hrdom : 3 / 2 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fSeven_maximizer_value_bounds hr₀ hroot).1.trans
    (fSeven_le_sharpMenuConstant hrdom)

/-- Outside the classified region, the normalized coefficient is at most
`23253/20000`.  Every coefficient in the shift by `2/3` is nonnegative. -/
lemma capNormSeven_le_complementCap {t : ℝ} (ht : 2 / 3 ≤ t) :
    capNormSeven t ≤ 23253 / 20000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₇ : 0 < 1 + 2 * t ^ 7 := by positivity
  have h₆ : 0 < 1 + 2 * t ^ 6 := by positivity
  have hg : capNormSeven t =
      (1 + 14 * t ^ 6 - 12 * t ^ 7) /
        ((1 + 2 * t ^ 7) * (1 + 2 * t ^ 6)) := by
    unfold capNormSeven
    field_simp [h₇.ne', h₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₇ h₆)]
  have hu : 0 ≤ t - 2 / 3 := by linarith
  have hcert : (23253 / 20000 : ℝ) *
        ((1 + 2 * t ^ 7) * (1 + 2 * t ^ 6)) -
        (1 + 14 * t ^ 6 - 12 * t ^ 7) =
      348901 / 10628820000 + (4981312 / 110716875 : ℝ) * (t - 2 / 3) +
        (113394547 / 12301875 : ℝ) * (t - 2 / 3) ^ 2 +
        (651029743 / 12301875 : ℝ) * (t - 2 / 3) ^ 3 +
        (4126157 / 26244 : ℝ) * (t - 2 / 3) ^ 4 +
        (97364617 / 303750 : ℝ) * (t - 2 / 3) ^ 5 +
        (1269073813 / 2430000 : ℝ) * (t - 2 / 3) ^ 6 +
        (579100709 / 810000 : ℝ) * (t - 2 / 3) ^ 7 +
        (4433572 / 5625 : ℝ) * (t - 2 / 3) ^ 8 +
        (2216786 / 3375 : ℝ) * (t - 2 / 3) ^ 9 +
        (2216786 / 5625 : ℝ) * (t - 2 / 3) ^ 10 +
        (100763 / 625 : ℝ) * (t - 2 / 3) ^ 11 +
        (100763 / 2500 : ℝ) * (t - 2 / 3) ^ 12 +
        (23253 / 5000 : ℝ) * (t - 2 / 3) ^ 13 := by
    ring
  have hpoly : 0 ≤ (23253 / 20000 : ℝ) *
      ((1 + 2 * t ^ 7) * (1 + 2 * t ^ 6)) -
      (1 + 14 * t ^ 6 - 12 * t ^ 7) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_sevenPos : 1 ≤ sevenPos := by
  norm_num [sevenPos, sevenCap, maximumUpperSeven]

lemma complementCap_le_sevenPos : 23253 / 20000 ≤ sevenPos := by
  norm_num [sevenPos, sevenCap, maximumUpperSeven]

lemma one_add_negSeven_le_sevenPos : 1 + 27 / 200 ≤ sevenPos := by
  norm_num [sevenPos, sevenCap, maximumUpperSeven]

lemma capNormSeven_le_sevenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormSeven t ≤ sevenPos := by
  by_cases hsmall : t ≤ 2 / 3
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormSeven 0 = 1 := by norm_num [capNormSeven]
      rw [h0]
      exact one_le_sevenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelSeven_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (3 / 2 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fSeven (1 / t) ≤ fSeven r₀ := hmax hmem
      rw [fSeven_inv_eq_capNormSeven htpos] at hle
      have hup' : fSeven r₀ ≤ sevenCap := by simpa [sevenCap] using hup
      dsimp [sevenPos]
      linarith
  · have hlarge : 2 / 3 ≤ t := le_of_not_ge hsmall
    exact (capNormSeven_le_complementCap hlarge).trans complementCap_le_sevenPos


/-! ## Finite-menu positive coefficient bound -/

lemma power_mean_seven_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 6 + v ^ 6) ^ 7 ≤ 2 * (u ^ 7 + v ^ 7) ^ 6 := by
  have hfactor : 2 * (u ^ 7 + v ^ 7) ^ 6 - (u ^ 6 + v ^ 6) ^ 7 =
      (u - v) ^ 2 * (u ^ 40 + 2 * u ^ 39 * v + 3 * u ^ 38 * v ^ 2 +
        4 * u ^ 37 * v ^ 3 + 5 * u ^ 36 * v ^ 4 + 6 * u ^ 35 * v ^ 5 +
        6 * u ^ 33 * v ^ 7 + 12 * u ^ 32 * v ^ 8 + 18 * u ^ 31 * v ^ 9 +
        24 * u ^ 30 * v ^ 10 + 30 * u ^ 29 * v ^ 11 + 15 * u ^ 28 * v ^ 12 +
        15 * u ^ 26 * v ^ 14 + 30 * u ^ 25 * v ^ 15 + 45 * u ^ 24 * v ^ 16 +
        60 * u ^ 23 * v ^ 17 + 40 * u ^ 22 * v ^ 18 + 20 * u ^ 21 * v ^ 19 +
        20 * u ^ 19 * v ^ 21 + 40 * u ^ 18 * v ^ 22 + 60 * u ^ 17 * v ^ 23 +
        45 * u ^ 16 * v ^ 24 + 30 * u ^ 15 * v ^ 25 + 15 * u ^ 14 * v ^ 26 +
        15 * u ^ 12 * v ^ 28 + 30 * u ^ 11 * v ^ 29 + 24 * u ^ 10 * v ^ 30 +
        18 * u ^ 9 * v ^ 31 + 12 * u ^ 8 * v ^ 32 + 6 * u ^ 7 * v ^ 33 +
        6 * u ^ 5 * v ^ 35 + 5 * u ^ 4 * v ^ 36 + 4 * u ^ 3 * v ^ 37 +
        3 * u ^ 2 * v ^ 38 + 2 * u * v ^ 39 + v ^ 40) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 7 + v ^ 7) ^ 6 - (u ^ 6 + v ^ 6) ^ 7 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

/-- Scale the selected entry to one in the exponent-seven coefficient formula. -/
lemma menuCoeff_seven_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 7 q a =
      7 / (∑ b ∈ t, (q a / q b) ^ 7) -
        6 / (∑ b ∈ t, (q a / q b) ^ 6) := by
  have hZ₆pos : 0 < ∑ b ∈ t, q b ^ (-6 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₇pos : 0 < ∑ b ∈ t, q b ^ (-7 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₆pos : 0 < ∑ b ∈ t, (q a / q b) ^ 6 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₇pos : 0 < ∑ b ∈ t, (q a / q b) ^ 7 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₆ (b : A) (hb : b ∈ t) : q b ^ (-6 : ℝ) = ((q b) ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₇ (b : A) (hb : b ∈ t) : q b ^ (-7 : ℝ) = ((q b) ^ 7)⁻¹ := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₆ : (∑ b ∈ t, (q a / q b) ^ 6) =
      q a ^ 6 * ∑ b ∈ t, q b ^ (-6 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 6) = ∑ b ∈ t, q a ^ 6 * ((q b) ^ 6)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 6 * ∑ b ∈ t, ((q b) ^ 6)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 6 * ∑ b ∈ t, q b ^ (-6 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₆ b hb).symm)
  have hN₇ : (∑ b ∈ t, (q a / q b) ^ 7) =
      q a ^ 7 * ∑ b ∈ t, q b ^ (-7 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 7) = ∑ b ∈ t, q a ^ 7 * ((q b) ^ 7)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 7 * ∑ b ∈ t, ((q b) ^ 7)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 7 * ∑ b ∈ t, q b ^ (-7 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₇ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₆, hN₇]
  field_simp [hZ₆pos.ne', hZ₇pos.ne', hN₆pos.ne', hN₇pos.ne']
  rw [hpow₆ a ha, hpow₇ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-seven coefficient using only the other entries' ratios. -/
lemma menuCoeff_seven_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 7 q a =
      7 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7) -
        6 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6) := by
  classical
  have hsum₆ : (∑ b ∈ t, (q a / q b) ^ 6) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 6) =
          (q a / q a) ^ 6 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 6) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 6 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₇ : (∑ b ∈ t, (q a / q b) ^ 7) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 7) =
          (q a / q a) ^ 7 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 7) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 7 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_seven_eq_normalized ht hq ha
  rwa [hsum₆, hsum₇] at hcoeff

/-- Every exponent-seven coefficient on at most three actions is at most
`sevenPos`. -/
lemma menuCoeff_seven_le_sevenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 7 q a ≤ sevenPos := by
  classical
  rw [menuCoeff_seven_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormSeven] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 6) (c := sevenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_seven_two hu hv)
      (fun u hu => by simpa [capNormSeven] using capNormSeven_le_sevenPos hu))


/-! ## Exact negative-part bound -/

lemma min_le_sum_neg_six_div_sum_neg_seven {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-6 : ℝ)) / (∑ a ∈ t, q a ^ (-7 : ℝ)) := by
  have hZ₇ : 0 < ∑ a ∈ t, q a ^ (-7 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-7 : ℝ) ≤ q a ^ (-6 : ℝ) := by
    intro a ha
    rw [show (-6 : ℝ) = 1 + (-7) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₇).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_seven_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 7 q a =
      (q a ^ (-7 : ℝ) / (∑ b ∈ t, q b ^ (-7 : ℝ))) *
        (7 - 6 * q a / ((∑ b ∈ t, q b ^ (-6 : ℝ)) /
          (∑ b ∈ t, q b ^ (-7 : ℝ)))) := by
  have hZ₆ : 0 < ∑ b ∈ t, q b ^ (-6 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₇ : 0 < ∑ b ∈ t, q b ^ (-7 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-6 : ℝ) = q a * q a ^ (-7 : ℝ) := by
    rw [show (-6 : ℝ) = 1 + (-7) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₆.ne', hZ₇.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 49/36`. -/
lemma rpow_neg_seven_mul_le {x : ℝ} (hx : 7 / 6 ≤ x) :
    x ^ (-7 : ℝ) * (6 * x - 7) ≤ (6 / 7) ^ 13 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-7 : ℝ) = (x ^ (7 : ℕ))⁻¹ := by
    rw [show (-7 : ℝ) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (7 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (6 / 7 : ℝ) ^ 13 * x ^ 7 - (6 * x - 7) =
      ((36 * x - 49) ^ 2 * (10077696 * x ^ 5 + 27433728 * x ^ 4 +
        56010528 * x ^ 3 + 101648736 * x ^ 2 + 172944030 * x + 282475249)) /
        96889010407 := by
    ring
  have hnonneg : 0 ≤ (6 / 7 : ℝ) ^ 13 * x ^ 7 - (6 * x - 7) := by
    rw [hfactor]
    positivity
  linarith

/-- Every exponent-seven menu coefficient has negative part at most
`(6/7)^13`, on any nonempty finite menu. -/
lemma neg_menuCoeff_seven_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 7 q a ≤ (6 / 7) ^ 13 := by
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let Z₇ : ℝ := ∑ b ∈ t, q b ^ (-7 : ℝ)
  let μ : ℝ := Z₆ / Z₇
  let x : ℝ := q a / q a₀
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₇ : 0 < Z₇ := by
    dsimp [Z₇]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₆ hZ₇
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₆, Z₇]
    exact min_le_sum_neg_six_div_sum_neg_seven ht hq hmin
  have hZ₇min : q a₀ ^ (-7 : ℝ) ≤ Z₇ := by
    dsimp [Z₇]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 7 q a =
      (q a ^ (-7 : ℝ) / Z₇) * (7 - 6 * q a / μ) := by
    dsimp [μ, Z₆, Z₇]
    exact menuCoeff_seven_eq_ratio ht hq ha
  have hM : 0 ≤ (6 / 7 : ℝ) ^ 13 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 7 q a
  · linarith
  have hcneg : menuCoeff t 7 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-7 : ℝ) / Z₇ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₇
  have hbracket : 7 - 6 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-7 : ℝ) / Z₇) * (7 - 6 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (7 : ℝ) / 6 < q a / μ := by
    have h1 : 7 < (6 * q a) / μ := by linarith [hbracket]
    have h2 : 7 * μ < 6 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 7 / 6 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-7 : ℝ) = q a₀ ^ (-7 : ℝ) * x ^ (-7 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-7 : ℝ) / Z₇ ≤ x ^ (-7 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₇).2
    have hmul := mul_le_mul_of_nonneg_right hZ₇min
      (Real.rpow_nonneg hx0.le (-7 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 6 * q a / q a₀ - 7 = 6 * x - 7 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-7 : ℝ) / Z₇) * (7 - 6 * q a / μ)) =
        (q a ^ (-7 : ℝ) / Z₇) * (6 * q a / μ - 7) := by ring
    _ ≤ (q a ^ (-7 : ℝ) / Z₇) * (6 * q a / q a₀ - 7) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 6 * q a / μ = 6 * (q a / μ) := by ring
      have h2q0 : 6 * q a / q a₀ = 6 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-7 : ℝ) / Z₇) * (6 * x - 7) := by rw [hfactor]
    _ ≤ x ^ (-7 : ℝ) * (6 * x - 7) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (6 / 7) ^ 13 := rpow_neg_seven_mul_le hx

lemma neg_seven_constant_le_27_200 : (6 / 7 : ℝ) ^ 13 ≤ 27 / 200 := by
  norm_num

/-! ## Absolute-sum cap and sharp-constant bracket -/

lemma sum_abs_menuCoeff_seven_le_sevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 7 q a|) ≤ sevenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * sevenPos - 1 = sevenCap := by
    dsimp [sevenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 7 q a) ht hcard (sum_menuCoeff ht hq)
    (P := sevenPos) (N := 27 / 200) (by norm_num)
    (fun a ha => menuCoeff_seven_le_sevenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_seven_le ht hq ha₀ hmin ha).trans
      neg_seven_constant_le_27_200)
    one_le_sevenPos one_add_negSeven_le_sevenPos

lemma menuMeanBound_fin_three_seven_sevenCap :
    MenuMeanBound (Fin 3) 3 7 sevenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_seven_le_sevenCap ht hcard hq

lemma universalMenuBound_three_seven_sevenCap :
    UniversalMenuBound 3 7 sevenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_seven_le_sevenCap ht hcard hq

lemma sharpMenuConstant_three_seven_le_sevenCap :
    sharpMenuConstant 3 7 ≤ sevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_seven_sevenCap

/-- The upper root endpoint is an explicit symmetric rational witness. -/
noncomputable def sevenRationalWitnessValue : ℝ := fSeven maximizerUpperSeven

lemma sum_abs_menuCoeff_seven_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 7
      (witnessQ maximizerUpperSeven) a|) = sevenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_seven_twoLevel_of_three_halves_le
    (by norm_num [maximizerUpperSeven] : 3 / 2 ≤ maximizerUpperSeven)]
  rfl

lemma sevenRationalWitnessValue_le_sharpMenuConstant :
    sevenRationalWitnessValue ≤ sharpMenuConstant 3 7 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 7) (c := sevenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperSeven)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperSeven]) i)
    sum_abs_menuCoeff_seven_twoLevel_maximizerUpper

lemma sevenWitnessValue_le_sevenRationalWitnessValue :
    sevenWitnessValue ≤ sevenRationalWitnessValue := by
  norm_num [sevenWitnessValue, maximumLowerSeven, sevenRationalWitnessValue,
    fSeven, fSevenNum, fSevenDen, maximizerUpperSeven]

lemma sevenWitnessValue_le_sharpMenuConstant :
    sevenWitnessValue ≤ sharpMenuConstant 3 7 :=
  sevenWitnessValue_le_sevenRationalWitnessValue.trans
    sevenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_seven_bracket_sevenCap :
    sevenWitnessValue ≤ sharpMenuConstant 3 7 ∧
      sharpMenuConstant 3 7 ≤ sevenCap :=
  ⟨sevenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_seven_le_sevenCap⟩

lemma sevenCap_bracket_width :
    sevenCap - sevenWitnessValue = 1 / 1000000000 := by
  norm_num [sevenCap, sevenWitnessValue, maximumUpperSeven, maximumLowerSeven]

lemma sevenCap_eq_explicit : sevenCap = 1325335033 / 1000000000 := by
  rfl

lemma sevenPos_eq_explicit : sevenPos = 2325335033 / 2000000000 := by
  norm_num [sevenPos, sevenCap, maximumUpperSeven]

lemma sevenCap_lt_seven_fifths : sevenCap < 7 / 5 := by
  norm_num [sevenCap, maximumUpperSeven]

lemma sharpMenuConstant_three_seven_lt_seven_fifths :
    sharpMenuConstant 3 7 < 7 / 5 :=
  sharpMenuConstant_three_seven_le_sevenCap.trans_lt sevenCap_lt_seven_fifths

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_seven_explicit :
    MenuMeanBound (Fin 3) 3 7 (1325335033 / 1000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_seven_le_sevenCap (A := Fin 3) ht hcard hq
  norm_num [sevenCap, maximumUpperSeven] at h
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_seven_bracket_explicit :
    (1325335032 / 1000000000 : ℝ) ≤ sharpMenuConstant 3 7 ∧
      sharpMenuConstant 3 7 ≤ 1325335033 / 1000000000 := by
  simpa only [sevenWitnessValue, sevenCap, maximumLowerSeven, maximumUpperSeven] using
    sharpMenuConstant_three_seven_bracket_sevenCap

end SafeAgents.Rough.Cap4.ThreeActionSevenM10

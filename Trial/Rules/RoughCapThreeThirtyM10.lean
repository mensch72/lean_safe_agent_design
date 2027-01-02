import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty: two-level scalar classification

The exponent-thirty maximizer lies in `[12/11, 3/2)`, so the classified domain is
`[12/11, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyNum (r : ℝ) : ℝ :=
  r ^ 59 + 118 * r ^ 30 - 118 * r ^ 29 - 4

noncomputable def fThirtyDen (r : ℝ) : ℝ := (r ^ 30 + 2) * (r ^ 29 + 2)

noncomputable def fThirty (r : ℝ) : ℝ := fThirtyNum r / fThirtyDen r

noncomputable def critThirty (r : ℝ) : ℝ :=
  841 * r ^ 60 - 900 * r ^ 59 - 236 * r ^ 30 - 3600 * r + 3364

noncomputable def critThirtyDeriv (r : ℝ) : ℝ :=
  50460 * r ^ 59 - 53100 * r ^ 58 - 7080 * r ^ 29 - 3600

noncomputable def capNormThirty (t : ℝ) : ℝ :=
  30 / (1 + 2 * t ^ 30) - 29 / (1 + 2 * t ^ 29)

lemma menuCoeff_thirty_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 30 (witnessQ r) a =
      if a = 0 then
        r ^ 29 * (r ^ 30 + 60 * r - 58) / ((r ^ 30 + 2) * (r ^ 29 + 2))
      else
        (-29 * r ^ 30 + 30 * r ^ 29 + 2) / ((r ^ 30 + 2) * (r ^ 29 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyDeriv_pos_of_twelve_elevenths_le {r : ℝ} (hr : 12 / 11 ≤ r) :
    0 < critThirtyDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 29 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 29).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 29)
  have hlin : (21420 / 11 : ℝ) ≤ 50460 * r - 53100 := by linarith
  have h38 : (8 : ℝ) * r ^ 29 ≤ r ^ 58 := by
    calc
      (8 : ℝ) * r ^ 29 ≤ r ^ 29 * r ^ 29 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 29)
      _ = r ^ 58 := by ring
  have hmul : (21420 / 11 : ℝ) * (8 * r ^ 29) ≤
      (50460 * r - 53100) * r ^ 58 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 29)
    · linarith
  have hid : (50460 * r - 53100) * r ^ 58 =
      50460 * r ^ 59 - 53100 * r ^ 58 := by ring
  unfold critThirtyDeriv
  rw [← hid]
  linarith



lemma thirty_negative_numerator_neg {r : ℝ} (hr : 12 / 11 ≤ r) :
    -29 * r ^ 30 + 30 * r ^ 29 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 29 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 29).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 29)
  have hlin : (5 / 4 : ℝ) ≤ 29 * r - 30 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 29 * (29 * r - 30) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -29 * r ^ 30 + 30 * r ^ 29 + 2 =
      2 - r ^ 29 * (29 * r - 30) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyDen r := by
  unfold fThirtyDen
  positivity

lemma fThirty_inv_eq_capNormThirty {t : ℝ} (ht : 0 < t) :
    fThirty (1 / t) = 2 * capNormThirty t - 1 := by
  unfold fThirty fThirtyNum fThirtyDen capNormThirty
  field_simp [ht.ne']
  ring

/-- On `r ≥ 12/11`, the exponent-thirty absolute coefficient sum is `fThirty`. -/
lemma sum_abs_menuCoeff_thirty_twoLevel_of_twelve_elevenths_le {r : ℝ}
    (hr : 12 / 11 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 30
      (witnessQ r) a|) = fThirty r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 30 + 2) * (r ^ 29 + 2) := by positivity
  have hc0num : 0 < r ^ 29 * (r ^ 30 + 60 * r - 58) := by
    apply mul_pos (pow_pos hrpos 29)
    nlinarith [pow_pos hrpos 30]
  have hc0 : 0 < r ^ 29 * (r ^ 30 + 60 * r - 58) /
      ((r ^ 30 + 2) * (r ^ 29 + 2)) := div_pos hc0num hD
  have hcrnum : -29 * r ^ 30 + 30 * r ^ 29 + 2 < 0 :=
    thirty_negative_numerator_neg hr
  have hcr : (-(29 * r ^ 30) + 30 * r ^ 29 + 2) /
      ((r ^ 30 + 2) * (r ^ 29 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirty_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirty fThirtyNum fThirtyDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyNum (r : ℝ) :
    HasDerivAt fThirtyNum (59 * r ^ 58 + 3540 * r ^ 29 - 3422 * r ^ 28) r := by
  unfold fThirtyNum
  convert (((hasDerivAt_pow 59 r).add ((hasDerivAt_pow 30 r).const_mul (118 : ℝ))).sub
    ((hasDerivAt_pow 29 r).const_mul (118 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirty {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirty
      (-4 * r ^ 28 * critThirty r / ((r ^ 30 + 2) ^ 2 * (r ^ 29 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyNum (59 * r ^ 58 + 3540 * r ^ 29 - 3422 * r ^ 28) r :=
    hasDerivAt_fThirtyNum r
  have hD : HasDerivAt fThirtyDen
      ((30 * r ^ 29) * (r ^ 29 + 2) + (r ^ 30 + 2) * (29 * r ^ 28)) r := by
    unfold fThirtyDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 30 + 2) (30 * r ^ 29) r := by
      simpa using (hasDerivAt_pow 30 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 29 + 2) (29 * r ^ 28) r := by
      simpa using (hasDerivAt_pow 29 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyDen r ≠ 0 := (fThirtyDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirty
  refine h.congr_deriv ?_
  unfold critThirty fThirtyNum fThirtyDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirty (r : ℝ) :
    HasDerivAt critThirty (critThirtyDeriv r) r := by
  unfold critThirty critThirtyDeriv
  convert (((((hasDerivAt_pow 60 r).const_mul (841 : ℝ)).sub
    ((hasDerivAt_pow 59 r).const_mul (900 : ℝ))).sub
    ((hasDerivAt_pow 30 r).const_mul (236 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (3600 : ℝ))) |>.add_const 3364 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirty : StrictMonoOn critThirty (Set.Ici (12 / 11 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (12 / 11 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirty r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirty r).hasDerivWithinAt
  · intro r hr
    have hr' : 12 / 11 ≤ r := interior_subset hr
    exact critThirtyDeriv_pos_of_twelve_elevenths_le hr'


noncomputable def maximizerLowerThirty : ℝ := 1094171027785416450 / 1000000000000000000
noncomputable def maximizerUpperThirty : ℝ := 1094171027785416451 / 1000000000000000000

lemma maximizerThirty_interval_width :
    maximizerUpperThirty - maximizerLowerThirty = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirty, maximizerLowerThirty]

lemma critThirty_lower_neg : critThirty maximizerLowerThirty < 0 := by
  norm_num [critThirty, maximizerLowerThirty]

lemma critThirty_upper_pos : 0 < critThirty maximizerUpperThirty := by
  norm_num [critThirty, maximizerUpperThirty]

lemma exists_critThirty_root :
    ∃ r ∈ Ioo maximizerLowerThirty maximizerUpperThirty, critThirty r = 0 := by
  have hcont : ContinuousOn critThirty
      (Icc maximizerLowerThirty maximizerUpperThirty) := by
    unfold critThirty
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirty maximizerLowerThirty)
      (critThirty maximizerUpperThirty) := by
    constructor
    · exact critThirty_lower_neg.le
    · exact critThirty_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirty, maximizerUpperThirty] :
      maximizerLowerThirty ≤ maximizerUpperThirty) hcont hzero
  have hrlow : r ≠ maximizerLowerThirty := by
    intro h
    subst r
    exact (ne_of_lt critThirty_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirty := by
    intro h
    subst r
    exact (ne_of_gt critThirty_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirty_neg_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critThirty r₀ = 0) : critThirty r < 0 := by
  have hlt := strictMonoOn_critThirty hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirty_pos_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critThirty r₀ = 0) : 0 < critThirty r := by
  have hlt := strictMonoOn_critThirty hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirty_Ici : ContinuousOn fThirty (Set.Ici (12 / 11 : ℝ)) := by
  intro r hr
  change 12 / 11 ≤ r at hr
  exact (hasDerivAt_fThirty (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirty_pos_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critThirty r₀ = 0) : 0 < deriv fThirty r := by
  rw [(hasDerivAt_fThirty (by linarith : 0 < r)).deriv]
  have hcrit := critThirty_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 28 * critThirty r := by
    have hpos : 0 < (4 * r ^ 28) * (-critThirty r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirty_neg_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critThirty r₀ = 0) : deriv fThirty r < 0 := by
  rw [(hasDerivAt_fThirty (by linarith : 0 < r)).deriv]
  have hcrit := critThirty_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 28 * critThirty r < 0 := by
    have hpos : 0 < (4 * r ^ 28) * critThirty r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirty_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirty maximizerUpperThirty,
      critThirty r₀ = 0 ∧
      IsMaxOn fThirty (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fThirty r < fThirty r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirty_root
  have hr₀2 : 12 / 11 ≤ r₀ := by
    have hlow : 12 / 11 ≤ maximizerLowerThirty := by
      norm_num [maximizerLowerThirty]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirty (Icc (12 / 11 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (12 / 11 : ℝ) r₀)
    · exact continuousOn_fThirty_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirty_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirty (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirty_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 12 / 11 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirty_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (12 / 11 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyNum (r : ℝ) : ℝ :=
  59 * r ^ 30 + 3540 * r - 3422

noncomputable def criticalValueThirtyDen (r : ℝ) : ℝ :=
  59 * r ^ 30 + 60 * r + 58

noncomputable def criticalValueThirty (r : ℝ) : ℝ :=
  criticalValueThirtyNum r / criticalValueThirtyDen r

lemma criticalValueThirtyDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyDen r := by
  unfold criticalValueThirtyDen
  positivity

lemma fThirty_eq_criticalValueThirty_of_critThirty_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirty r = 0) : fThirty r = criticalValueThirty r := by
  have hD : 0 < fThirtyDen r := fThirtyDen_pos hr
  have hB : 0 < criticalValueThirtyDen r := criticalValueThirtyDen_pos hr.le
  change fThirtyNum r / fThirtyDen r = criticalValueThirtyNum r / criticalValueThirtyDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyNum r * criticalValueThirtyDen r -
      criticalValueThirtyNum r * fThirtyDen r = 4 * critThirty r := by
    unfold fThirtyNum fThirtyDen criticalValueThirtyNum criticalValueThirtyDen critThirty
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyNum (r : ℝ) :
    HasDerivAt criticalValueThirtyNum (1770 * r ^ 29 + 3540) r := by
  unfold criticalValueThirtyNum
  convert (((hasDerivAt_pow 30 r).const_mul (59 : ℝ)).add
    ((hasDerivAt_id r).const_mul (3540 : ℝ))) |>.sub_const 3422 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyDen (r : ℝ) :
    HasDerivAt criticalValueThirtyDen (1770 * r ^ 29 + 60) r := by
  unfold criticalValueThirtyDen
  convert (((hasDerivAt_pow 30 r).const_mul (59 : ℝ)).add
    ((hasDerivAt_id r).const_mul (60 : ℝ))) |>.add_const 58 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirty {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirty
      (205320 * (-29 * r ^ 30 + 30 * r ^ 29 + 2) / (criticalValueThirtyDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyNum (1770 * r ^ 29 + 3540) r :=
    hasDerivAt_criticalValueThirtyNum r
  have hD : HasDerivAt criticalValueThirtyDen (1770 * r ^ 29 + 60) r :=
    hasDerivAt_criticalValueThirtyDen r
  have hne : criticalValueThirtyDen r ≠ 0 := (criticalValueThirtyDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirty
  refine h.congr_deriv ?_
  have hB : 0 < 59 * r ^ 30 + 60 * r + 58 := by positivity
  unfold criticalValueThirtyNum criticalValueThirtyDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirty :
    StrictAntiOn criticalValueThirty (Set.Ici (12 / 11 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (12 / 11 : ℝ))
  · intro r hr
    change 12 / 11 ≤ r at hr
    exact (hasDerivAt_criticalValueThirty (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 12 / 11 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirty hr0).deriv]
    have hnum : 205320 * (-29 * r ^ 30 + 30 * r ^ 29 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirty_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyDen_pos hr0))


noncomputable def maximumLowerThirty : ℝ := 1327232160497491 / 1000000000000000
noncomputable def maximumUpperThirty : ℝ := 1327232160497492 / 1000000000000000
noncomputable def thirtyWitnessValue : ℝ := maximumLowerThirty
noncomputable def thirtyCap : ℝ := maximumUpperThirty
noncomputable def thirtyPos : ℝ := (thirtyCap + 1) / 2

lemma maximumLowerThirty_le_criticalValueThirty_upper :
    maximumLowerThirty ≤ criticalValueThirty maximizerUpperThirty := by
  norm_num [maximumLowerThirty, criticalValueThirty, criticalValueThirtyNum,
    criticalValueThirtyDen, maximizerUpperThirty]

lemma criticalValueThirty_lower_le_maximumUpperThirty :
    criticalValueThirty maximizerLowerThirty ≤ maximumUpperThirty := by
  norm_num [maximumUpperThirty, criticalValueThirty, criticalValueThirtyNum,
    criticalValueThirtyDen, maximizerLowerThirty]

lemma fThirty_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirty maximizerUpperThirty)
    (hroot : critThirty r₀ = 0) :
    maximumLowerThirty ≤ fThirty r₀ ∧ fThirty r₀ ≤ maximumUpperThirty := by
  have hLdom : 12 / 11 ≤ maximizerLowerThirty := by
    norm_num [maximizerLowerThirty]
  have hUdom : 12 / 11 ≤ maximizerUpperThirty := by
    norm_num [maximizerUpperThirty]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirty_eq_criticalValueThirty_of_critThirty_eq_zero hrpos hroot
  have hlower : criticalValueThirty maximizerUpperThirty ≤ fThirty r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirty hrdom hUdom hr₀.2).le
  have hupper : fThirty r₀ ≤ criticalValueThirty maximizerLowerThirty := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirty hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirty_le_criticalValueThirty_upper.trans hlower,
    hupper.trans criticalValueThirty_lower_le_maximumUpperThirty⟩

theorem exists_twoLevelThirty_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirty maximizerUpperThirty,
      critThirty r₀ = 0 ∧
      IsMaxOn fThirty (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fThirty r < fThirty r₀) ∧
      maximumLowerThirty ≤ fThirty r₀ ∧ fThirty r₀ ≤ maximumUpperThirty := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirty_unique_maximizer
  have hbounds := fThirty_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirty_value_width :
    maximumUpperThirty - maximumLowerThirty = 1 / 1000000000000000 := by
  norm_num [maximumUpperThirty, maximumLowerThirty]

lemma fThirty_le_sharpMenuConstant {r : ℝ} (hr : 12 / 11 ≤ r) :
    fThirty r ≤ sharpMenuConstant 3 30 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 30) (c := fThirty r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirty_twoLevel_of_twelve_elevenths_le hr)

lemma maximumLowerThirty_le_sharpMenuConstant :
    maximumLowerThirty ≤ sharpMenuConstant 3 30 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirty_root
  have hLdom : 12 / 11 ≤ maximizerLowerThirty := by
    norm_num [maximizerLowerThirty]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirty_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirty_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58152/50000`. Every coefficient after shifting by `11/12` is nonnegative. -/
lemma capNormThirty_le_complementCap {t : ℝ} (ht : 11 / 12 ≤ t) :
    capNormThirty t ≤ 58152 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 30 := by positivity
  have hB : 0 < 1 + 2 * t ^ 29 := by positivity
  have hg : capNormThirty t =
      (1 + 60 * t ^ 29 - 58 * t ^ 30) /
        ((1 + 2 * t ^ 30) * (1 + 2 * t ^ 29)) := by
    unfold capNormThirty
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 11 / 12 := by linarith
  have hcert : (58152/50000 : ℝ) *
        ((1 + 2 * t ^ 30) * (1 + 2 * t ^ 29)) -
        (1 + 60 * t ^ 29 - 58 * t ^ 30) =
        (14538/3125 : ℝ) * (t - 11/12) ^ 59 +
        (1572527/6250 : ℝ) * (t - 11/12) ^ 58 +
        (501636113/75000 : ℝ) * (t - 11/12) ^ 57 +
        (104841947617/900000 : ℝ) * (t - 11/12) ^ 56 +
        (8072829966509/5400000 : ℝ) * (t - 11/12) ^ 55 +
        (976812425947589/64800000 : ℝ) * (t - 11/12) ^ 54 +
        (10744936685423479/86400000 : ℝ) * (t - 11/12) ^ 53 +
        (894899726800269751/1036800000 : ℝ) * (t - 11/12) ^ 52 +
        (127970660932438574393/24883200000 : ℝ) * (t - 11/12) ^ 51 +
        (23930513594366013411491/895795200000 : ℝ) * (t - 11/12) ^ 50 +
        (263235649538026147526401/2149908480000 : ℝ) * (t - 11/12) ^ 49 +
        (12898546827363281228793649/25798901760000 : ℝ) * (t - 11/12) ^ 48 +
        (141884015100996093516730139/77396705280000 : ℝ) * (t - 11/12) ^ 47 +
        (5642618139016536949857652451/928760463360000 : ℝ) * (t - 11/12) ^ 46 +
        (203940341310169121187712295729/11145125560320000 : ℝ) * (t - 11/12) ^ 45 +
        (2243343754411860333064835253019/44580502241280000 : ℝ) * (t - 11/12) ^ 44 +
        (271444594283835100300845065615299/2139864107581440000 : ℝ) * (t - 11/12) ^ 43 +
        (7552546652720823673076453884472731/25678369290977280000 : ℝ) * (t - 11/12) ^ 42 +
        (581546092259503422826886949104400287/924421294475182080000 : ℝ) * (t - 11/12) ^ 41 +
        (13804067768896633878680316528741291023/11093055533702184960000 : ℝ) * (t - 11/12) ^ 40 +
        (151844745457862972665483481816154201253/66558333202213109760000 : ℝ) * (t - 11/12) ^ 39 +
        (3101971228639200727309162557101435825597/798699998426557317120000 : ℝ) * (t - 11/12) ^ 38 +
        (58937453344144813818874088584927280686343/9584399981118687805440000 : ℝ) * (t - 11/12) ^ 37 +
        (1042936674394214748881815393655017532145287/115012799773424253665280000 : ℝ) * (t - 11/12) ^ 36 +
        (11472303418336362237699969330205192853598157/920102398187394029322240000 : ℝ) * (t - 11/12) ^ 35 +
        (883367363211899892302897638425799849727058089/55206143891243641759334400000 : ℝ) * (t - 11/12) ^ 34 +
        (12706899763125021527741681414278813222996912511/662473726694923701112012800000 : ℝ) * (t - 11/12) ^ 33 +
        (1537534871338127604856743451127736399982626413831/71547162483051759720097382400000 : ℝ) * (t - 11/12) ^ 32 +
        (2416126226388486236203453994629300057115555793163/107320743724577639580146073600000 : ℝ) * (t - 11/12) ^ 31 +
        (28410311834430208951062700859340760327611873032083/1287848924694931674961752883200000 : ℝ) * (t - 11/12) ^ 30 +
        (312513430178756190547985090429780467349802175079249/15454187096339180099541034598400000 : ℝ) * (t - 11/12) ^ 29 +
        (3215864007326880113878795196144342809786027711071281/185450245156070161194492415180800000 : ℝ) * (t - 11/12) ^ 28 +
        (247621528566885144455984253388815686410448932086235837/17803223534982735474671271857356800000 : ℝ) * (t - 11/12) ^ 27 +
        (247621528587732426390319674040439880798426185811378877/23737631379976980632895029143142400000 : ℝ) * (t - 11/12) ^ 26 +
        (416586807139939926629985891687408374530774251335086151/56970315311944753518948069943541760000 : ℝ) * (t - 11/12) ^ 25 +
        (3273182065539963127723434520553338851484503246695826551/683643783743337042227376839322501120000 : ℝ) * (t - 11/12) ^ 24 +
        (36005003216352227686785014389678697662825984699377135901/12305588107380066760092783107805020160000 : ℝ) * (t - 11/12) ^ 23 +
        (246196387855546828676479585530381017207904102315894626869/147667057288560801121113397293660241920000 : ℝ) * (t - 11/12) ^ 22 +
        (1567882620243123193521567719618211535818076565817177076831/1772004687462729613453360767523922903040000 : ℝ) * (t - 11/12) ^ 21 +
        (9286697053771583498178979094029580875934357049396719172383/21264056249552755361440329210287074836480000 : ℝ) * (t - 11/12) ^ 20 +
        (102153950574012358324988887656088844664724307280768301926997/510337349989266128674567901046889796075520000 : ℝ) * (t - 11/12) ^ 19 +
        (520740514236712787688302582272066323642827236438540008123613/6124048199871193544094814812562677552906240000 : ℝ) * (t - 11/12) ^ 18 +
        (818327517018021068245125915642844579443531214069516552706249/24496192799484774176379259250250710211624960000 : ℝ) * (t - 11/12) ^ 17 +
        (3559028562299314485755552303520226913717975297870721968329721/293954313593817290116551111003008522539499520000 : ℝ) * (t - 11/12) ^ 16 +
        (3559707695404019643708015199117180368957939195922333183595513/881862940781451870349653333009025567618498560000 : ℝ) * (t - 11/12) ^ 15 +
        (7835144833533873766703519334897279176758213750552244164842071/6349413173626453466517503997664984086853189632000 : ℝ) * (t - 11/12) ^ 14 +
        (26261426911249851850258128589144032510534549677589793218966797/76192958083517441598210047971979809042238275584000 : ℝ) * (t - 11/12) ^ 13 +
        (80118576824176967245190655412903568047632082854511678582588973/914315497002209299178520575663757708506859307008000 : ℝ) * (t - 11/12) ^ 12 +
        (886601698989984571287411347172979404766590679633110992528851951/43887143856106046360568987631860370008329246736384000 : ℝ) * (t - 11/12) ^ 11 +
        (11085965225466319771717968840810076820943037811271079762130972483/2633228631366362781634139257911622200499754804183040000 : ℝ) * (t - 11/12) ^ 10 +
        (125059549033523052094422798833574347888747814991045388520562952161/157993717881981766898048355474697332029985288250982400000 : ℝ) * (t - 11/12) ^ 9 +
        (84827339535313894940214279973224133527809395239297515488799155963/631974871527927067592193421898789328119941153003929600000 : ℝ) * (t - 11/12) ^ 8 +
        (77844032545716400243095121079133167810528847960560986766034367661/3791849229167562405553160531392735968719646918023577600000 : ℝ) * (t - 11/12) ^ 7 +
        (128218085669262834191254214338768101925811996851268433346828671749/45502190750010748866637926376712831624635763016282931200000 : ℝ) * (t - 11/12) ^ 6 +
        (1670416679942808322853474632219156219608148697704819545033631312183/4914236601001160877596896048684985815460662405758556569600000 : ℝ) * (t - 11/12) ^ 5 +
        (2017980493796224422136168191041624850738826144579967076218266167607/58970839212013930531162752584219829785527948869102678835200000 : ℝ) * (t - 11/12) ^ 4 +
        (3667566843743254433629841453826119114215947765885740628658353417851/1415300141088334332747906062021275914852670772858464292044800000 : ℝ) * (t - 11/12) ^ 3 +
        (1984771340961598665456447987764827948334859412727109563580003223219/16983601693060011992974872744255310978232049274301571504537600000 : ℝ) * (t - 11/12) ^ 2 +
        (117676245792147626483213764268432464790981738014464536364019868581/203803220316720143915698472931063731738784591291618858054451200000 : ℝ) * (t - 11/12) ^ 1 +
        (16017933451106091703461310586409910181650216276274874363762133/2445638643800641726988381675172764780865415095499426296653414400000 : ℝ) * (t - 11/12) ^ 0 := by
    ring
  have hpoly : 0 ≤ (58152 / 50000 : ℝ) *
      ((1 + 2 * t ^ 30) * (1 + 2 * t ^ 29)) -
      (1 + 60 * t ^ 29 - 58 * t ^ 30) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_thirtyPos : 1 ≤ thirtyPos := by
  norm_num [thirtyPos, thirtyCap, maximumUpperThirty]

lemma complementCap_le_thirtyPos : 58152 / 50000 ≤ thirtyPos := by
  norm_num [thirtyPos, thirtyCap, maximumUpperThirty]

lemma one_add_negThirty_le_thirtyPos : 1 + 18 / 125 ≤ thirtyPos := by
  norm_num [thirtyPos, thirtyCap, maximumUpperThirty]

lemma capNormThirty_le_thirtyPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirty t ≤ thirtyPos := by
  by_cases hsmall : t ≤ 11 / 12
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirty 0 = 1 := by norm_num [capNormThirty]
      rw [h0]
      exact one_le_thirtyPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirty_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (12 / 11 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirty (1 / t) ≤ fThirty r₀ := hmax hmem
      rw [fThirty_inv_eq_capNormThirty htpos] at hle
      have hup' : fThirty r₀ ≤ thirtyCap := by simpa [thirtyCap] using hup
      dsimp [thirtyPos]
      linarith
  · have hlarge : 11 / 12 ≤ t := le_of_not_ge hsmall
    exact (capNormThirty_le_complementCap hlarge).trans complementCap_le_thirtyPos


lemma power_mean_thirty_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 29 + v ^ 29) ^ 30 ≤ 2 * (u ^ 30 + v ^ 30) ^ 29 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 29, v ^ 29]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (30 : ℝ) / 29) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 29) ^ ((30 : ℝ) / 29) = u ^ 30 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 29) ^ ((30 : ℝ) / 29) = v ^ 30 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 29 + 1 / 2 * v ^ 29
  let B : ℝ := 1 / 2 * u ^ 30 + 1 / 2 * v ^ 30
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((30 : ℝ) / 29) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 29
  have hleft : (A ^ ((30 : ℝ) / 29)) ^ (29 : ℕ) = A ^ (30 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 29 + 1 / 2 * v ^ 29 = (u ^ 29 + v ^ 29) / 2 by ring,
    show 1 / 2 * u ^ 30 + 1 / 2 * v ^ 30 = (u ^ 30 + v ^ 30) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirty_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 30 q a =
      30 / (∑ b ∈ t, (q a / q b) ^ 30) -
        29 / (∑ b ∈ t, (q a / q b) ^ 29) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-29 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-30 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 29 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 30 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-29 : ℝ) = ((q b) ^ 29)⁻¹ := by
    rw [show (-29 : ℝ) = -((29 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-30 : ℝ) = ((q b) ^ 30)⁻¹ := by
    rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 29) =
      q a ^ 29 * ∑ b ∈ t, q b ^ (-29 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 29) = ∑ b ∈ t, q a ^ 29 * ((q b) ^ 29)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 29 * ∑ b ∈ t, ((q b) ^ 29)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 29 * ∑ b ∈ t, q b ^ (-29 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 30) =
      q a ^ 30 * ∑ b ∈ t, q b ^ (-30 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 30) = ∑ b ∈ t, q a ^ 30 * ((q b) ^ 30)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 30 * ∑ b ∈ t, ((q b) ^ 30)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 30 * ∑ b ∈ t, q b ^ (-30 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirty_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 30 q a =
      30 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30) -
        29 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 29) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 29) =
          (q a / q a) ^ 29 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 29) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 30) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 30) =
          (q a / q a) ^ 30 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 30) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirty_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty coefficient on at most three actions is at most
`thirtyPos`. -/
lemma menuCoeff_thirty_le_thirtyPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 30 q a ≤ thirtyPos := by
  classical
  rw [menuCoeff_thirty_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirty] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 29) (c := thirtyPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirty_two hu hv)
      (fun u hu => by simpa [capNormThirty] using capNormThirty_le_thirtyPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-29 : ℝ)) / (∑ a ∈ t, q a ^ (-30 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-30 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-30 : ℝ) ≤ q a ^ (-29 : ℝ) := by
    intro a ha
    rw [show (-29 : ℝ) = 1 + (-30) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirty_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 30 q a =
      (q a ^ (-30 : ℝ) / (∑ b ∈ t, q b ^ (-30 : ℝ))) *
        (30 - 29 * q a / ((∑ b ∈ t, q b ^ (-29 : ℝ)) /
          (∑ b ∈ t, q b ^ (-30 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-29 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-30 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-29 : ℝ) = q a * q a ^ (-30 : ℝ) := by
    rw [show (-29 : ℝ) = 1 + (-30) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar maximum behind the negative-part bound occurs at
`x = 900/841`. -/
lemma rpow_neg_thirty_mul_le {x : ℝ} (hx : 30 / 29 ≤ x) :
    x ^ (-30 : ℝ) * (29 * x - 30) ≤ (29 / 30) ^ 59 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-30 : ℝ) = (x ^ (30 : ℕ))⁻¹ := by
    rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (30 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (29 / 30 : ℝ) ^ 59 * x ^ 30 - (29 * x - 30) =
      ((841 * x - 900) ^ 2 * (
        (270327286118160588989857767377333770909763255636669388064983703914372346019760149 : ℝ) * x ^ 28 +
        (578583965532329441357602831485375490651098525738412483373330162955850443324100200 : ℝ) * x ^ 27 +
        (928761419106593039040147232467606316740764577582469503631386111760283113540470000 : ℝ) * x ^ 26 +
        (1325224379224627404100091175934753365147345413910776937405069362797074597204000000 : ℝ) * x ^ 25 +
        (1772743670187521795020930526666584465862976921105379375244593380673851274500000000 : ℝ) * x ^ 24 +
        (2276531704878149273035202103210358172570767033048525238126231689807086060000000000 : ℝ) * x ^ 23 +
        (2842280963284252956821595967147296172650779292153331153427518756596243000000000000 : ℝ) * x ^ 22 +
        (3476205696559643500784014092655092991860983676491249244891818421520800000000000000 : ℝ) * x ^ 21 +
        (4185087119817644523833310664462879493768425650948144899468449645410000000000000000 : ℝ) * x ^ 20 +
        (4976322377904452465913567972012936377845928241317651485693757010000000000000000000 : ℝ) * x ^ 19 +
        (5857977591112256767246649574664455426952995194892360250697763900000000000000000000 : ℝ) * x ^ 18 +
        (6838845312291900668712984045657347163667965420477514939740120000000000000000000000 : ℝ) * x ^ 17 +
        (7928506753251608979780213370411312110078794631350269995537000000000000000000000000 : ℝ) * x ^ 16 +
        (9137399166831635703396203097702600620780463949054550621400000000000000000000000000 : ℝ) * x ^ 15 +
        (10476888801785891115665767098605835602219828716853782350000000000000000000000000000 : ℝ) * x ^ 14 +
        (11959349880754406029773051622665400925244988784993616000000000000000000000000000000 : ℝ) * x ^ 13 +
        (13598250087361950970238383607816634524096932848573300000000000000000000000000000000 : ℝ) * x ^ 12 +
        (15408243087029698938089236514417673588191250762180000000000000000000000000000000000 : ℝ) * x ^ 11 +
        (17405268647655426862288673827225671710798678031000000000000000000000000000000000000 : ℝ) * x ^ 10 +
        (19606660971136972496476383308721577745439402000000000000000000000000000000000000000 : ℝ) * x ^ 9 +
        (22031265895035004767146471137624127193151290000000000000000000000000000000000000000 : ℝ) * x ^ 8 +
        (24699567675765420666411875234978637587022000000000000000000000000000000000000000000 : ℝ) * x ^ 7 +
        (27633826120870403620945077146473775702700000000000000000000000000000000000000000000 : ℝ) * x ^ 6 +
        (30858224898454258295632201125152952240000000000000000000000000000000000000000000000 : ℝ) * x ^ 5 +
        (34399031917123504342633993525363725000000000000000000000000000000000000000000000000 : ℝ) * x ^ 4 +
        (38284772740104161789185990415862600000000000000000000000000000000000000000000000000 : ℝ) * x ^ 3 +
        (42546418073014320473667774952230000000000000000000000000000000000000000000000000000 : ℝ) * x ^ 2 +
        (47217586446468528468596817228000000000000000000000000000000000000000000000000000000 : ℝ) * x ^ 1 +
        (52334763302736053721351152100000000000000000000000000000000000000000000000000000000 : ℝ) * x ^ 0) / 1413038609173873450476481106700000000000000000000000000000000000000000000000000000000000) := by
    ring_nf
  have hnonneg : 0 ≤ (29 / 30 : ℝ) ^ 59 * x ^ 30 - (29 * x - 30) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_thirty_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 30 q a ≤ (29 / 30) ^ 59 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-29 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-30 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-30 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 30 q a =
      (q a ^ (-30 : ℝ) / Z₁₁) * (30 - 29 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirty_eq_ratio ht hq ha
  have hM : 0 ≤ (29 / 30 : ℝ) ^ 59 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 30 q a
  · linarith
  have hcneg : menuCoeff t 30 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-30 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 30 - 29 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-30 : ℝ) / Z₁₁) * (30 - 29 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (30 : ℝ) / 29 < q a / μ := by
    have h1 : 30 < (29 * q a) / μ := by linarith [hbracket]
    have h2 : 30 * μ < 29 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 30 / 29 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-30 : ℝ) = q a₀ ^ (-30 : ℝ) * x ^ (-30 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-30 : ℝ) / Z₁₁ ≤ x ^ (-30 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-30 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 29 * q a / q a₀ - 30 = 29 * x - 30 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-30 : ℝ) / Z₁₁) * (30 - 29 * q a / μ)) =
        (q a ^ (-30 : ℝ) / Z₁₁) * (29 * q a / μ - 30) := by ring
    _ ≤ (q a ^ (-30 : ℝ) / Z₁₁) * (29 * q a / q a₀ - 30) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 29 * q a / μ = 29 * (q a / μ) := by ring
      have h2q0 : 29 * q a / q a₀ = 29 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-30 : ℝ) / Z₁₁) * (29 * x - 30) := by rw [hfactor]
    _ ≤ x ^ (-30 : ℝ) * (29 * x - 30) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (29 / 30) ^ 59 := rpow_neg_thirty_mul_le hx

lemma neg_thirty_constant_le_18_125 : (29 / 30 : ℝ) ^ 59 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirty_le_thirtyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 30 q a|) ≤ thirtyCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyPos - 1 = thirtyCap := by
    dsimp [thirtyPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 30 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirty_le_thirtyPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirty_le ht hq ha₀ hmin ha).trans
      neg_thirty_constant_le_18_125)
    one_le_thirtyPos one_add_negThirty_le_thirtyPos

lemma menuMeanBound_fin_three_thirty_thirtyCap :
    MenuMeanBound (Fin 3) 3 30 thirtyCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirty_le_thirtyCap ht hcard hq

lemma universalMenuBound_three_thirty_thirtyCap :
    UniversalMenuBound 3 30 thirtyCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirty_le_thirtyCap ht hcard hq

lemma sharpMenuConstant_three_thirty_le_thirtyCap :
    sharpMenuConstant 3 30 ≤ thirtyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirty_thirtyCap

noncomputable def thirtyRationalWitnessValue : ℝ := fThirty maximizerUpperThirty

lemma sum_abs_menuCoeff_thirty_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 30
      (witnessQ maximizerUpperThirty) a|) = thirtyRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirty_twoLevel_of_twelve_elevenths_le
    (by norm_num [maximizerUpperThirty] : 12 / 11 ≤ maximizerUpperThirty)]
  rfl

lemma thirtyRationalWitnessValue_le_sharpMenuConstant :
    thirtyRationalWitnessValue ≤ sharpMenuConstant 3 30 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 30) (c := thirtyRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirty)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirty]) i)
    sum_abs_menuCoeff_thirty_twoLevel_maximizerUpper

lemma thirtyWitnessValue_le_thirtyRationalWitnessValue :
    thirtyWitnessValue ≤ thirtyRationalWitnessValue := by
  norm_num [thirtyWitnessValue, maximumLowerThirty, thirtyRationalWitnessValue,
    fThirty, fThirtyNum, fThirtyDen, maximizerUpperThirty]

lemma thirtyWitnessValue_le_sharpMenuConstant :
    thirtyWitnessValue ≤ sharpMenuConstant 3 30 :=
  thirtyWitnessValue_le_thirtyRationalWitnessValue.trans
    thirtyRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirty_bracket_thirtyCap :
    thirtyWitnessValue ≤ sharpMenuConstant 3 30 ∧
      sharpMenuConstant 3 30 ≤ thirtyCap :=
  ⟨thirtyWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirty_le_thirtyCap⟩

lemma thirtyCap_bracket_width :
    thirtyCap - thirtyWitnessValue = 1 / 1000000000000000 := by
  norm_num [thirtyCap, thirtyWitnessValue, maximumUpperThirty, maximumLowerThirty]

lemma thirtyCap_eq_explicit : thirtyCap = 1327232160497492 / 1000000000000000 := by
  rfl

lemma thirtyPos_eq_explicit : thirtyPos = 2327232160497492 / 2000000000000000 := by
  norm_num [thirtyPos, thirtyCap, maximumUpperThirty]

lemma thirtyCap_lt_four_thirds : thirtyCap < 4 / 3 := by
  norm_num [thirtyCap, maximumUpperThirty]

lemma sharpMenuConstant_three_thirty_lt_four_thirds :
    sharpMenuConstant 3 30 < 4 / 3 :=
  sharpMenuConstant_three_thirty_le_thirtyCap.trans_lt thirtyCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirty_explicit :
    MenuMeanBound (Fin 3) 3 30 (1327232160497492 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirty_le_thirtyCap (A := Fin 3) ht hcard hq
  norm_num [thirtyCap, maximumUpperThirty] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirty_bracket_explicit :
    (1327232160497491 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 30 ∧
      sharpMenuConstant 3 30 ≤ 1327232160497492 / 1000000000000000 := by
  simpa only [thirtyWitnessValue, thirtyCap, maximumLowerThirty, maximumUpperThirty] using
    sharpMenuConstant_three_thirty_bracket_thirtyCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyTightM10

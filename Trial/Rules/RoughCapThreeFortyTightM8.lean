import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent forty: two-level scalar classification

The critical point is approximately `1.06952018298293739028`, below the
previous `107/100` cutoff.  We classify on `[106/100, ∞)`; its reciprocal
`100/106` is used for the complementary normalized-coefficient estimate.
The packaged rational bracket has width `17/10^19`, and the negative
coefficient bound is certified by `(39/40)^79 ≤ 17/125`.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFortyNum (r : ℝ) : ℝ :=
  r ^ 79 + 158 * r ^ 40 - 158 * r ^ 39 - 4

noncomputable def fFortyDen (r : ℝ) : ℝ := (r ^ 40 + 2) * (r ^ 39 + 2)

noncomputable def fForty (r : ℝ) : ℝ := fFortyNum r / fFortyDen r

noncomputable def critForty (r : ℝ) : ℝ :=
  1521 * r ^ 80 - 1600 * r ^ 79 - 316 * r ^ 40 - 6400 * r + 6084

noncomputable def critFortyDeriv (r : ℝ) : ℝ :=
  121680 * r ^ 79 - 126400 * r ^ 78 - 12640 * r ^ 39 - 6400

noncomputable def capNormForty (t : ℝ) : ℝ :=
  40 / (1 + 2 * t ^ 40) - 39 / (1 + 2 * t ^ 39)

lemma menuCoeff_forty_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 40 (witnessQ r) a =
      if a = 0 then
        r ^ 39 * (r ^ 40 + 80 * r - 78) / ((r ^ 40 + 2) * (r ^ 39 + 2))
      else
        (-39 * r ^ 40 + 40 * r ^ 39 + 2) / ((r ^ 40 + 2) * (r ^ 39 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFortyDeriv_pos_of_cutoff_le {r : ℝ} (hr : 106 / 100 ≤ r) :
    0 < critFortyDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h36 : (9 : ℝ) ≤ r ^ 39 :=
    (by norm_num : (9 : ℝ) ≤ (106 / 100 : ℝ) ^ 39).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 39)
  have hlin : (2500 : ℝ) ≤ 121680 * r - 126400 := by linarith
  have h72 : (9 : ℝ) * r ^ 39 ≤ r ^ 78 := by
    calc
      (9 : ℝ) * r ^ 39 ≤ r ^ 39 * r ^ 39 :=
        mul_le_mul_of_nonneg_right h36 (pow_nonneg hr0 39)
      _ = r ^ 78 := by ring
  have hmul : (2500 : ℝ) * (9 * r ^ 39) ≤
      (121680 * r - 126400) * r ^ 78 := by
    apply mul_le_mul hlin h72
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 39)
    · linarith
  have hid : (121680 * r - 126400) * r ^ 78 =
      121680 * r ^ 79 - 126400 * r ^ 78 := by ring
  unfold critFortyDeriv
  rw [← hid]
  nlinarith [h36]



lemma forty_negative_numerator_neg {r : ℝ} (hr : 106 / 100 ≤ r) :
    -39 * r ^ 40 + 40 * r ^ 39 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h36 : (9 : ℝ) ≤ r ^ 39 :=
    (by norm_num : (9 : ℝ) ≤ (106 / 100 : ℝ) ^ 39).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 106 / 100) hr 39)
  have hlin : (13 / 10 : ℝ) ≤ 39 * r - 40 := by linarith
  have hprod : (9 : ℝ) * (13 / 10) ≤ r ^ 39 * (39 * r - 40) :=
    mul_le_mul h36 hlin (by norm_num) (pow_nonneg hrpos.le 39)
  have hfactor : -39 * r ^ 40 + 40 * r ^ 39 + 2 =
      2 - r ^ 39 * (39 * r - 40) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFortyDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFortyDen r := by
  unfold fFortyDen
  positivity

lemma fForty_inv_eq_capNormForty {t : ℝ} (ht : 0 < t) :
    fForty (1 / t) = 2 * capNormForty t - 1 := by
  unfold fForty fFortyNum fFortyDen capNormForty
  field_simp [ht.ne']
  ring

/-- On `r ≥ 106/100`, the exponent-forty absolute coefficient sum is `fForty`. -/
lemma sum_abs_menuCoeff_forty_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 106 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 40
      (witnessQ r) a|) = fForty r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 40 + 2) * (r ^ 39 + 2) := by positivity
  have hc0num : 0 < r ^ 39 * (r ^ 40 + 80 * r - 78) := by
    apply mul_pos (pow_pos hrpos 39)
    nlinarith [pow_pos hrpos 40]
  have hc0 : 0 < r ^ 39 * (r ^ 40 + 80 * r - 78) /
      ((r ^ 40 + 2) * (r ^ 39 + 2)) := div_pos hc0num hD
  have hcrnum : -39 * r ^ 40 + 40 * r ^ 39 + 2 < 0 :=
    forty_negative_numerator_neg hr
  have hcr : (-(39 * r ^ 40) + 40 * r ^ 39 + 2) /
      ((r ^ 40 + 2) * (r ^ 39 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_forty_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fForty fFortyNum fFortyDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFortyNum (r : ℝ) :
    HasDerivAt fFortyNum (79 * r ^ 78 + 6320 * r ^ 39 - 6162 * r ^ 38) r := by
  unfold fFortyNum
  convert (((hasDerivAt_pow 79 r).add ((hasDerivAt_pow 40 r).const_mul (158 : ℝ))).sub
    ((hasDerivAt_pow 39 r).const_mul (158 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fForty {r : ℝ} (hr : 0 < r) :
    HasDerivAt fForty
      (-4 * r ^ 38 * critForty r / ((r ^ 40 + 2) ^ 2 * (r ^ 39 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFortyNum (79 * r ^ 78 + 6320 * r ^ 39 - 6162 * r ^ 38) r :=
    hasDerivAt_fFortyNum r
  have hD : HasDerivAt fFortyDen
      ((40 * r ^ 39) * (r ^ 39 + 2) + (r ^ 40 + 2) * (39 * r ^ 38)) r := by
    unfold fFortyDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 40 + 2) (40 * r ^ 39) r := by
      simpa using (hasDerivAt_pow 40 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 39 + 2) (39 * r ^ 38) r := by
      simpa using (hasDerivAt_pow 39 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFortyDen r ≠ 0 := (fFortyDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fForty
  refine h.congr_deriv ?_
  unfold critForty fFortyNum fFortyDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critForty (r : ℝ) :
    HasDerivAt critForty (critFortyDeriv r) r := by
  unfold critForty critFortyDeriv
  convert (((((hasDerivAt_pow 80 r).const_mul (1521 : ℝ)).sub
    ((hasDerivAt_pow 79 r).const_mul (1600 : ℝ))).sub
    ((hasDerivAt_pow 40 r).const_mul (316 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (6400 : ℝ))) |>.add_const 6084 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critForty : StrictMonoOn critForty (Set.Ici (106 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (106 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critForty r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critForty r).hasDerivWithinAt
  · intro r hr
    have hr' : 106 / 100 ≤ r := interior_subset hr
    exact critFortyDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerForty : ℝ := 1069520182982937390 / 1000000000000000000
noncomputable def maximizerUpperForty : ℝ := 1069520182982937391 / 1000000000000000000

lemma maximizerForty_interval_width :
    maximizerUpperForty - maximizerLowerForty = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperForty, maximizerLowerForty]

lemma critForty_lower_neg : critForty maximizerLowerForty < 0 := by
  norm_num [critForty, maximizerLowerForty]

lemma critForty_upper_pos : 0 < critForty maximizerUpperForty := by
  norm_num [critForty, maximizerUpperForty]

lemma exists_critForty_root :
    ∃ r ∈ Ioo maximizerLowerForty maximizerUpperForty, critForty r = 0 := by
  have hcont : ContinuousOn critForty
      (Icc maximizerLowerForty maximizerUpperForty) := by
    unfold critForty
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critForty maximizerLowerForty)
      (critForty maximizerUpperForty) := by
    constructor
    · exact critForty_lower_neg.le
    · exact critForty_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerForty, maximizerUpperForty] :
      maximizerLowerForty ≤ maximizerUpperForty) hcont hzero
  have hrlow : r ≠ maximizerLowerForty := by
    intro h
    subst r
    exact (ne_of_lt critForty_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperForty := by
    intro h
    subst r
    exact (ne_of_gt critForty_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critForty_neg_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critForty r₀ = 0) : critForty r < 0 := by
  have hlt := strictMonoOn_critForty hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critForty_pos_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critForty r₀ = 0) : 0 < critForty r := by
  have hlt := strictMonoOn_critForty hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fForty_Ici : ContinuousOn fForty (Set.Ici (106 / 100 : ℝ)) := by
  intro r hr
  change 106 / 100 ≤ r at hr
  exact (hasDerivAt_fForty (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fForty_pos_of_lt_root {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critForty r₀ = 0) : 0 < deriv fForty r := by
  rw [(hasDerivAt_fForty (by linarith : 0 < r)).deriv]
  have hcrit := critForty_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 38 * critForty r := by
    have hpos : 0 < (4 * r ^ 38) * (-critForty r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fForty_neg_of_root_lt {r r₀ : ℝ} (hr : 106 / 100 ≤ r) (hr₀ : 106 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critForty r₀ = 0) : deriv fForty r < 0 := by
  rw [(hasDerivAt_fForty (by linarith : 0 < r)).deriv]
  have hcrit := critForty_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 38 * critForty r < 0 := by
    have hpos : 0 < (4 * r ^ 38) * critForty r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelForty_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerForty maximizerUpperForty,
      critForty r₀ = 0 ∧
      IsMaxOn fForty (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fForty r < fForty r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critForty_root
  have hr₀2 : 106 / 100 ≤ r₀ := by
    have hlow : 106 / 100 ≤ maximizerLowerForty := by
      norm_num [maximizerLowerForty]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fForty (Icc (106 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (106 / 100 : ℝ) r₀)
    · exact continuousOn_fForty_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fForty_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fForty (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fForty_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 106 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fForty_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (106 / 100 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFortyNum (r : ℝ) : ℝ :=
  79 * r ^ 40 + 6320 * r - 6162

noncomputable def criticalValueFortyDen (r : ℝ) : ℝ :=
  79 * r ^ 40 + 80 * r + 78

noncomputable def criticalValueForty (r : ℝ) : ℝ :=
  criticalValueFortyNum r / criticalValueFortyDen r

lemma criticalValueFortyDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFortyDen r := by
  unfold criticalValueFortyDen
  positivity

lemma fForty_eq_criticalValueForty_of_critForty_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critForty r = 0) : fForty r = criticalValueForty r := by
  have hD : 0 < fFortyDen r := fFortyDen_pos hr
  have hB : 0 < criticalValueFortyDen r := criticalValueFortyDen_pos hr.le
  change fFortyNum r / fFortyDen r = criticalValueFortyNum r / criticalValueFortyDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFortyNum r * criticalValueFortyDen r -
      criticalValueFortyNum r * fFortyDen r = 4 * critForty r := by
    unfold fFortyNum fFortyDen criticalValueFortyNum criticalValueFortyDen critForty
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFortyNum (r : ℝ) :
    HasDerivAt criticalValueFortyNum (3160 * r ^ 39 + 6320) r := by
  unfold criticalValueFortyNum
  convert (((hasDerivAt_pow 40 r).const_mul (79 : ℝ)).add
    ((hasDerivAt_id r).const_mul (6320 : ℝ))) |>.sub_const 6162 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFortyDen (r : ℝ) :
    HasDerivAt criticalValueFortyDen (3160 * r ^ 39 + 80) r := by
  unfold criticalValueFortyDen
  convert (((hasDerivAt_pow 40 r).const_mul (79 : ℝ)).add
    ((hasDerivAt_id r).const_mul (80 : ℝ))) |>.add_const 78 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueForty {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueForty
      (492960 * (-39 * r ^ 40 + 40 * r ^ 39 + 2) / (criticalValueFortyDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFortyNum (3160 * r ^ 39 + 6320) r :=
    hasDerivAt_criticalValueFortyNum r
  have hD : HasDerivAt criticalValueFortyDen (3160 * r ^ 39 + 80) r :=
    hasDerivAt_criticalValueFortyDen r
  have hne : criticalValueFortyDen r ≠ 0 := (criticalValueFortyDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueForty
  refine h.congr_deriv ?_
  have hB : 0 < 79 * r ^ 40 + 80 * r + 78 := by positivity
  unfold criticalValueFortyNum criticalValueFortyDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueForty :
    StrictAntiOn criticalValueForty (Set.Ici (106 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (106 / 100 : ℝ))
  · intro r hr
    change 106 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueForty (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 106 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueForty hr0).deriv]
    have hnum : 492960 * (-39 * r ^ 40 + 40 * r ^ 39 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (forty_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFortyDen_pos hr0))


noncomputable def maximumLowerForty : ℝ := 13272749801411168883 / 10000000000000000000
noncomputable def maximumUpperForty : ℝ := 13272749801411168944 / 10000000000000000000
noncomputable def fortyWitnessValue : ℝ := 13272749801411168927 / 10000000000000000000
noncomputable def fortyCap : ℝ := maximumUpperForty
noncomputable def fortyPos : ℝ := (fortyCap + 1) / 2

lemma maximumLowerForty_le_criticalValueForty_upper :
    maximumLowerForty ≤ criticalValueForty maximizerUpperForty := by
  norm_num [maximumLowerForty, criticalValueForty, criticalValueFortyNum,
    criticalValueFortyDen, maximizerUpperForty]

lemma criticalValueForty_lower_le_maximumUpperForty :
    criticalValueForty maximizerLowerForty ≤ maximumUpperForty := by
  norm_num [maximumUpperForty, criticalValueForty, criticalValueFortyNum,
    criticalValueFortyDen, maximizerLowerForty]

lemma fForty_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerForty maximizerUpperForty)
    (hroot : critForty r₀ = 0) :
    maximumLowerForty ≤ fForty r₀ ∧ fForty r₀ ≤ maximumUpperForty := by
  have hLdom : 106 / 100 ≤ maximizerLowerForty := by
    norm_num [maximizerLowerForty]
  have hUdom : 106 / 100 ≤ maximizerUpperForty := by
    norm_num [maximizerUpperForty]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fForty_eq_criticalValueForty_of_critForty_eq_zero hrpos hroot
  have hlower : criticalValueForty maximizerUpperForty ≤ fForty r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueForty hrdom hUdom hr₀.2).le
  have hupper : fForty r₀ ≤ criticalValueForty maximizerLowerForty := by
    rw [hid]
    exact (strictAntiOn_criticalValueForty hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerForty_le_criticalValueForty_upper.trans hlower,
    hupper.trans criticalValueForty_lower_le_maximumUpperForty⟩

theorem exists_twoLevelForty_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerForty maximizerUpperForty,
      critForty r₀ = 0 ∧
      IsMaxOn fForty (Set.Ici (106 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (106 / 100 : ℝ), r ≠ r₀ → fForty r < fForty r₀) ∧
      maximumLowerForty ≤ fForty r₀ ∧ fForty r₀ ≤ maximumUpperForty := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelForty_unique_maximizer
  have hbounds := fForty_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumForty_value_width :
    maximumUpperForty - maximumLowerForty = 61 / 10000000000000000000 := by
  norm_num [maximumUpperForty, maximumLowerForty]

lemma fForty_le_sharpMenuConstant {r : ℝ} (hr : 106 / 100 ≤ r) :
    fForty r ≤ sharpMenuConstant 3 40 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 40) (c := fForty r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_forty_twoLevel_of_cutoff_le hr)

lemma maximumLowerForty_le_sharpMenuConstant :
    maximumLowerForty ≤ sharpMenuConstant 3 40 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critForty_root
  have hLdom : 106 / 100 ≤ maximizerLowerForty := by
    norm_num [maximizerLowerForty]
  have hrdom : 106 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fForty_maximizer_value_bounds hr₀ hroot).1.trans
    (fForty_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`29/25`. On `[100/106, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormFortySign (t : ℝ) : ℝ :=
  6084 * t ^ 80 - 6400 * t ^ 79 - 316 * t ^ 40 - 1600 * t + 1521

lemma hasDerivAt_capNormFortySign (t : ℝ) :
    HasDerivAt capNormFortySign
      (486720 * t ^ 79 - 505600 * t ^ 78 - 12640 * t ^ 39 - 1600) t := by
  unfold capNormFortySign
  convert (((((hasDerivAt_pow 80 t).const_mul (6084 : ℝ)).sub
    ((hasDerivAt_pow 79 t).const_mul (6400 : ℝ))).sub
    ((hasDerivAt_pow 40 t).const_mul (316 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1600 : ℝ))) |>.add_const 1521 using 1 <;>
    norm_num <;> ring

lemma capNormFortySignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    486720 * t ^ 79 - 505600 * t ^ 78 - 12640 * t ^ 39 - 1600 < 0 := by
  have hpow : t ^ 79 ≤ t ^ 78 := by
    rw [show 79 = 78 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 78]
  have h36 := pow_nonneg ht0 39
  have h72 := pow_nonneg ht0 78
  nlinarith

lemma strictAntiOn_capNormFortySign :
    StrictAntiOn capNormFortySign (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFortySign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFortySign t).deriv]
    exact capNormFortySignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFortySign_endpoint_neg :
    capNormFortySign (100 / 106 : ℝ) < 0 := by
  norm_num [capNormFortySign]

lemma hasDerivAt_capNormForty {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormForty
      (2 * t ^ 38 * capNormFortySign t /
        ((1 + 2 * t ^ 40) ^ 2 * (1 + 2 * t ^ 39) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 40) (80 * t ^ 39) t := by
    convert ((hasDerivAt_pow 40 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 39) (78 * t ^ 38) t := by
    convert ((hasDerivAt_pow 39 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 40 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 39 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (40 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (39 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormForty
  refine h.congr_deriv ?_
  unfold capNormFortySign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormForty_Icc :
    StrictAntiOn capNormForty (Icc (100 / 106 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 106 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormForty (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormForty ht0).deriv]
    have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    have hsign : capNormFortySign t < 0 :=
      (strictAntiOn_capNormFortySign hleft hmem ht.1).trans
        capNormFortySign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 40 := by positivity
    have hB : 0 < 1 + 2 * t ^ 39 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 38) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormForty_endpoint_le_complementCap :
    capNormForty (100 / 106 : ℝ) ≤ 29 / 25 := by
  norm_num [capNormForty]

lemma capNormForty_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormForty t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 40 := by positivity
  have hB : 0 < 1 + 2 * t ^ 39 := by positivity
  have hg : capNormForty t =
      (1 + 80 * t ^ 39 - 78 * t ^ 40) /
        ((1 + 2 * t ^ 40) * (1 + 2 * t ^ 39)) := by
    unfold capNormForty
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 40 * t - 39 + 2 * t ^ 40 := by
    nlinarith [pow_nonneg ht0 40]
  have hfactor : (1 + 2 * t ^ 40) * (1 + 2 * t ^ 39) -
      (1 + 80 * t ^ 39 - 78 * t ^ 40) =
      2 * t ^ 39 * (40 * t - 39 + 2 * t ^ 40) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 40) * (1 + 2 * t ^ 39) -
      (1 + 80 * t ^ 39 - 78 * t ^ 40) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormForty_le_complementCap {t : ℝ} (ht : 100 / 106 ≤ t) :
    capNormForty t ≤ 29 / 25 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 106 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 106 : ℝ) ∈ Icc (100 / 106 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormForty_Icc.antitoneOn hleft hmem ht).trans
      capNormForty_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormForty_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 29 / 25)


lemma one_le_fortyPos : 1 ≤ fortyPos := by
  norm_num [fortyPos, fortyCap, maximumUpperForty]

lemma complementCap_le_fortyPos : 29 / 25 ≤ fortyPos := by
  norm_num [fortyPos, fortyCap, maximumUpperForty]

lemma one_add_negForty_le_fortyPos : 1 + 17 / 125 ≤ fortyPos := by
  norm_num [fortyPos, fortyCap, maximumUpperForty]

lemma capNormForty_le_fortyPos {t : ℝ} (ht : 0 ≤ t) :
    capNormForty t ≤ fortyPos := by
  by_cases hsmall : t ≤ 100 / 106
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormForty 0 = 1 := by norm_num [capNormForty]
      rw [h0]
      exact one_le_fortyPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelForty_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (106 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fForty (1 / t) ≤ fForty r₀ := hmax hmem
      rw [fForty_inv_eq_capNormForty htpos] at hle
      have hup' : fForty r₀ ≤ fortyCap := by simpa [fortyCap] using hup
      dsimp [fortyPos]
      linarith
  · have hlarge : 100 / 106 ≤ t := le_of_not_ge hsmall
    exact (capNormForty_le_complementCap hlarge).trans complementCap_le_fortyPos


lemma power_mean_forty_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 39 + v ^ 39) ^ 40 ≤ 2 * (u ^ 40 + v ^ 40) ^ 39 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 39, v ^ 39]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (40 : ℝ) / 39) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 39) ^ ((40 : ℝ) / 39) = u ^ 40 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 39) ^ ((40 : ℝ) / 39) = v ^ 40 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 39 + 1 / 2 * v ^ 39
  let B : ℝ := 1 / 2 * u ^ 40 + 1 / 2 * v ^ 40
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((40 : ℝ) / 39) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 39
  have hleft : (A ^ ((40 : ℝ) / 39)) ^ (39 : ℕ) = A ^ (40 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 39 + 1 / 2 * v ^ 39 = (u ^ 39 + v ^ 39) / 2 by ring,
    show 1 / 2 * u ^ 40 + 1 / 2 * v ^ 40 = (u ^ 40 + v ^ 40) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_forty_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 40 q a =
      40 / (∑ b ∈ t, (q a / q b) ^ 40) -
        39 / (∑ b ∈ t, (q a / q b) ^ 39) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-39 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-40 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 39 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 40 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-39 : ℝ) = ((q b) ^ 39)⁻¹ := by
    rw [show (-39 : ℝ) = -((39 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-40 : ℝ) = ((q b) ^ 40)⁻¹ := by
    rw [show (-40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 39) =
      q a ^ 39 * ∑ b ∈ t, q b ^ (-39 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 39) = ∑ b ∈ t, q a ^ 39 * ((q b) ^ 39)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 39 * ∑ b ∈ t, ((q b) ^ 39)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 39 * ∑ b ∈ t, q b ^ (-39 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 40) =
      q a ^ 40 * ∑ b ∈ t, q b ^ (-40 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 40) = ∑ b ∈ t, q a ^ 40 * ((q b) ^ 40)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 40 * ∑ b ∈ t, ((q b) ^ 40)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 40 * ∑ b ∈ t, q b ^ (-40 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-forty coefficient using only the other entries' ratios. -/
lemma menuCoeff_forty_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 40 q a =
      40 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40) -
        39 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 39) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 39) =
          (q a / q a) ^ 39 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 39) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 40) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 40) =
          (q a / q a) ^ 40 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 40) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 40 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_forty_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-forty coefficient on at most three actions is at most
`fortyPos`. -/
lemma menuCoeff_forty_le_fortyPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 40 q a ≤ fortyPos := by
  classical
  rw [menuCoeff_forty_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormForty] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 39) (c := fortyPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_forty_two hu hv)
      (fun u hu => by simpa [capNormForty] using capNormForty_le_fortyPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

namespace SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-39 : ℝ)) / (∑ a ∈ t, q a ^ (-40 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-40 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-40 : ℝ) ≤ q a ^ (-39 : ℝ) := by
    intro a ha
    rw [show (-39 : ℝ) = 1 + (-40) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_forty_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 40 q a =
      (q a ^ (-40 : ℝ) / (∑ b ∈ t, q b ^ (-40 : ℝ))) *
        (40 - 39 * q a / ((∑ b ∈ t, q b ^ (-39 : ℝ)) /
          (∑ b ∈ t, q b ^ (-40 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-39 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-40 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-39 : ℝ) = q a * q a ^ (-40 : ℝ) := by
    rw [show (-39 : ℝ) = 1 + (-40) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (40/39)^2`. -/
lemma bernoulliForty_left_identity (x : ℝ) :
    (39 / 40 : ℝ) ^ 79 * ((40 / 39 : ℝ) ^ 2) ^ 40 *
      (1 + 40 * (x / ((40 / 39 : ℝ) ^ 2) - 1)) = 39 * x - 40 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliForty_right_identity (x : ℝ) :
    (39 / 40 : ℝ) ^ 79 * ((40 / 39 : ℝ) ^ 2) ^ 40 *
      (x / ((40 / 39 : ℝ) ^ 2)) ^ 40 =
    (39 / 40 : ℝ) ^ 79 * x ^ 40 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_forty_mul_le {x : ℝ} (hx : 40 / 39 ≤ x) :
    x ^ (-40 : ℝ) * (39 * x - 40) ≤ (39 / 40 : ℝ) ^ 79 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-40 : ℝ) = (x ^ (40 : ℕ))⁻¹ := by
    rw [show (-40 : ℝ) = -((40 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (40 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((40 / 39 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((40 / 39 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 40
  have hM : 0 ≤ (39 / 40 : ℝ) ^ 79 * ((40 / 39 : ℝ) ^ 2) ^ 40 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliForty_left_identity, bernoulliForty_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_forty_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 40 q a ≤ (39 / 40) ^ 79 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-39 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-40 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-40 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 40 q a =
      (q a ^ (-40 : ℝ) / Z₁₁) * (40 - 39 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_forty_eq_ratio ht hq ha
  have hM : 0 ≤ (39 / 40 : ℝ) ^ 79 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 40 q a
  · linarith
  have hcneg : menuCoeff t 40 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-40 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 40 - 39 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-40 : ℝ) / Z₁₁) * (40 - 39 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (40 : ℝ) / 39 < q a / μ := by
    have h1 : 40 < (39 * q a) / μ := by linarith [hbracket]
    have h2 : 40 * μ < 39 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 40 / 39 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-40 : ℝ) = q a₀ ^ (-40 : ℝ) * x ^ (-40 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-40 : ℝ) / Z₁₁ ≤ x ^ (-40 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-40 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 39 * q a / q a₀ - 40 = 39 * x - 40 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-40 : ℝ) / Z₁₁) * (40 - 39 * q a / μ)) =
        (q a ^ (-40 : ℝ) / Z₁₁) * (39 * q a / μ - 40) := by ring
    _ ≤ (q a ^ (-40 : ℝ) / Z₁₁) * (39 * q a / q a₀ - 40) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 39 * q a / μ = 39 * (q a / μ) := by ring
      have h2q0 : 39 * q a / q a₀ = 39 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-40 : ℝ) / Z₁₁) * (39 * x - 40) := by rw [hfactor]
    _ ≤ x ^ (-40 : ℝ) * (39 * x - 40) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (39 / 40) ^ 79 := rpow_neg_forty_mul_le hx

lemma neg_forty_constant_le_17_125 : (39 / 40 : ℝ) ^ 79 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_forty_le_fortyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 40 q a|) ≤ fortyCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fortyPos - 1 = fortyCap := by
    dsimp [fortyPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 40 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fortyPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_forty_le_fortyPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_forty_le ht hq ha₀ hmin ha).trans
      neg_forty_constant_le_17_125)
    one_le_fortyPos one_add_negForty_le_fortyPos

lemma menuMeanBound_fin_three_forty_fortyCap :
    MenuMeanBound (Fin 3) 3 40 fortyCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_forty_le_fortyCap ht hcard hq

lemma universalMenuBound_three_forty_fortyCap :
    UniversalMenuBound 3 40 fortyCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_forty_le_fortyCap ht hcard hq

lemma sharpMenuConstant_three_forty_le_fortyCap :
    sharpMenuConstant 3 40 ≤ fortyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_forty_fortyCap

noncomputable def fortyRationalWitnessValue : ℝ := fForty maximizerUpperForty

lemma sum_abs_menuCoeff_forty_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 40
      (witnessQ maximizerUpperForty) a|) = fortyRationalWitnessValue := by
  rw [sum_abs_menuCoeff_forty_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperForty] : 106 / 100 ≤ maximizerUpperForty)]
  rfl

lemma fortyRationalWitnessValue_le_sharpMenuConstant :
    fortyRationalWitnessValue ≤ sharpMenuConstant 3 40 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 40) (c := fortyRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperForty)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperForty]) i)
    sum_abs_menuCoeff_forty_twoLevel_maximizerUpper

lemma fortyWitnessValue_le_fortyRationalWitnessValue :
    fortyWitnessValue ≤ fortyRationalWitnessValue := by
  norm_num [fortyWitnessValue, maximumLowerForty, fortyRationalWitnessValue,
    fForty, fFortyNum, fFortyDen, maximizerUpperForty]

lemma fortyWitnessValue_le_sharpMenuConstant :
    fortyWitnessValue ≤ sharpMenuConstant 3 40 :=
  fortyWitnessValue_le_fortyRationalWitnessValue.trans
    fortyRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_forty_bracket_fortyCap :
    fortyWitnessValue ≤ sharpMenuConstant 3 40 ∧
      sharpMenuConstant 3 40 ≤ fortyCap :=
  ⟨fortyWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_forty_le_fortyCap⟩

lemma fortyCap_bracket_width :
    fortyCap - fortyWitnessValue = 17 / 10000000000000000000 := by
  norm_num [fortyCap, fortyWitnessValue, maximumUpperForty, maximumLowerForty]

lemma fortyCap_eq_explicit : fortyCap = 13272749801411168944 / 10000000000000000000 := by
  rfl

lemma fortyPos_eq_explicit : fortyPos = 23272749801411168944 / 20000000000000000000 := by
  norm_num [fortyPos, fortyCap, maximumUpperForty]

lemma fortyCap_lt_four_thirds : fortyCap < 4 / 3 := by
  norm_num [fortyCap, maximumUpperForty]

lemma sharpMenuConstant_three_forty_lt_four_thirds :
    sharpMenuConstant 3 40 < 4 / 3 :=
  sharpMenuConstant_three_forty_le_fortyCap.trans_lt fortyCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_forty_explicit :
    MenuMeanBound (Fin 3) 3 40 (13272749801411168944 / 10000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_forty_le_fortyCap (A := Fin 3) ht hcard hq
  norm_num [fortyCap, maximumUpperForty] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_forty_bracket_explicit :
    (13272749801411168927 / 10000000000000000000 : ℝ) ≤ sharpMenuConstant 3 40 ∧
      sharpMenuConstant 3 40 ≤ 13272749801411168944 / 10000000000000000000 := by
  simpa only [fortyWitnessValue, fortyCap, maximumLowerForty, maximumUpperForty] using
    sharpMenuConstant_three_forty_bracket_fortyCap

end SafeAgents.Rough.Cap4.ThreeActionFortyTightM8

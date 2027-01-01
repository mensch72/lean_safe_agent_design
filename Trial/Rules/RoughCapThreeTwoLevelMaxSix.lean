import Trial.Rules.RoughCapThreeExactCaseFiveSix
import Trial.Rules.RoughCapThreeExponentSixPositiveSOS

/-!
# The exact exponent-six two-level maximum

This file completes the exponent-six analogue of the exponent-five argument in
`RoughCapThreeExactCaseFiveSix`.  All endpoints and value bounds are rational.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.ExactCaseFiveSix.M7
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

/-- Derivative of the exponent-six numerator. -/
lemma hasDerivAt_fSixNum (r : ℝ) :
    HasDerivAt fSixNum (11 * r ^ 10 + 132 * r ^ 5 - 110 * r ^ 4) r := by
  unfold fSixNum
  convert (((hasDerivAt_pow 11 r).add ((hasDerivAt_pow 6 r).const_mul (22 : ℝ))).sub
    ((hasDerivAt_pow 5 r).const_mul (22 : ℝ)) |>.sub_const 4) using 1 <;>
    norm_num <;> ring

/-- The exact derivative formula for `fSix` on the positive half-line. -/
lemma hasDerivAt_fSix {r : ℝ} (hr : 0 < r) :
    HasDerivAt fSix
      (-4 * r ^ 4 * critSix r / ((r ^ 6 + 2) ^ 2 * (r ^ 5 + 2) ^ 2)) r := by
  have hN : HasDerivAt fSixNum (11 * r ^ 10 + 132 * r ^ 5 - 110 * r ^ 4) r :=
    hasDerivAt_fSixNum r
  have hD : HasDerivAt fSixDen
      ((6 * r ^ 5) * (r ^ 5 + 2) + (r ^ 6 + 2) * (5 * r ^ 4)) r := by
    unfold fSixDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 6 + 2) (6 * r ^ 5) r := by
      simpa using (hasDerivAt_pow 6 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 5 + 2) (5 * r ^ 4) r := by
      simpa using (hasDerivAt_pow 5 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fSixDen r ≠ 0 := (fSixDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fSix
  refine h.congr_deriv ?_
  unfold critSix fSixNum fSixDen
  field_simp [hDne]
  ring

lemma hasDerivAt_critSix (r : ℝ) :
    HasDerivAt critSix (critSixDeriv r) r := by
  unfold critSix critSixDeriv
  convert (((((hasDerivAt_pow 12 r).const_mul (25 : ℝ)).sub
    ((hasDerivAt_pow 11 r).const_mul (36 : ℝ))).sub
    ((hasDerivAt_pow 6 r).const_mul (44 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (144 : ℝ))) |>.add_const 100 using 1 <;>
    norm_num <;> ring

/-- The exponent-six critical polynomial is strictly increasing on `[3/2, ∞)`. -/
lemma strictMonoOn_critSix : StrictMonoOn critSix (Set.Ici (3 / 2 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (3 / 2 : ℝ))
  · intro r _
    exact (hasDerivAt_critSix r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critSix r).hasDerivWithinAt
  · intro r hr
    have hr' : 3 / 2 ≤ r := interior_subset hr
    exact critSixDeriv_pos_of_three_halves_le hr'

/-- Rational endpoints of width `10⁻⁸` around the exponent-six maximizer. -/
noncomputable def maximizerLowerSix : ℝ := 162255296 / 100000000
noncomputable def maximizerUpperSix : ℝ := 162255297 / 100000000

lemma maximizerSix_interval_width :
    maximizerUpperSix - maximizerLowerSix = 1 / 100000000 := by
  norm_num [maximizerUpperSix, maximizerLowerSix]

lemma critSix_lower_neg : critSix maximizerLowerSix < 0 := by
  norm_num [critSix, maximizerLowerSix]

lemma critSix_upper_pos : 0 < critSix maximizerUpperSix := by
  norm_num [critSix, maximizerUpperSix]

/-- The exponent-six critical polynomial has a root in the certified interval. -/
lemma exists_critSix_root :
    ∃ r ∈ Ioo maximizerLowerSix maximizerUpperSix, critSix r = 0 := by
  have hcont : ContinuousOn critSix
      (Icc maximizerLowerSix maximizerUpperSix) := by
    unfold critSix
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSix maximizerLowerSix)
      (critSix maximizerUpperSix) := by
    constructor
    · exact critSix_lower_neg.le
    · exact critSix_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerSix, maximizerUpperSix] :
      maximizerLowerSix ≤ maximizerUpperSix) hcont hzero
  have hrlow : r ≠ maximizerLowerSix := by
    intro h
    subst r
    exact (ne_of_lt critSix_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperSix := by
    intro h
    subst r
    exact (ne_of_gt critSix_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critSix_neg_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r < r₀) (hroot : critSix r₀ = 0) : critSix r < 0 := by
  have hlt := strictMonoOn_critSix hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critSix_pos_of_root_lt {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r₀ < r) (hroot : critSix r₀ = 0) : 0 < critSix r := by
  have hlt := strictMonoOn_critSix hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fSix_Ici : ContinuousOn fSix (Set.Ici (3 / 2 : ℝ)) := by
  intro r hr
  change 3 / 2 ≤ r at hr
  exact (hasDerivAt_fSix (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fSix_pos_of_lt_root {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r < r₀) (hroot : critSix r₀ = 0) : 0 < deriv fSix r := by
  rw [(hasDerivAt_fSix (by linarith : 0 < r)).deriv]
  have hcrit := critSix_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 4 * critSix r := by
    have hpos : 0 < (4 * r ^ 4) * (-critSix r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fSix_neg_of_root_lt {r r₀ : ℝ} (hr : 3 / 2 ≤ r) (hr₀ : 3 / 2 ≤ r₀)
    (h : r₀ < r) (hroot : critSix r₀ = 0) : deriv fSix r < 0 := by
  rw [(hasDerivAt_fSix (by linarith : 0 < r)).deriv]
  have hcrit := critSix_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 4 * critSix r < 0 := by
    have hpos : 0 < (4 * r ^ 4) * critSix r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

/-- The exponent-six two-level sum has a unique global maximizer on `[3/2, ∞)`. -/
theorem exists_twoLevelSix_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerSix maximizerUpperSix,
      critSix r₀ = 0 ∧
      IsMaxOn fSix (Set.Ici (3 / 2 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (3 / 2 : ℝ), r ≠ r₀ → fSix r < fSix r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSix_root
  have hr₀2 : 3 / 2 ≤ r₀ := by
    have hlow : 3 / 2 ≤ maximizerLowerSix := by
      norm_num [maximizerLowerSix]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fSix (Icc (3 / 2 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (3 / 2 : ℝ) r₀)
    · exact continuousOn_fSix_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fSix_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fSix (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fSix_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 3 / 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fSix_neg_of_root_lt (by linarith) hr₀2 hr hroot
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

/-- The simplified numerator of the exponent-six critical value. -/
noncomputable def criticalValueSixNum (r : ℝ) : ℝ :=
  11 * r ^ 6 + 132 * r - 110

/-- The simplified denominator of the exponent-six critical value. -/
noncomputable def criticalValueSixDen (r : ℝ) : ℝ :=
  11 * r ^ 6 + 12 * r + 10

/-- At a critical point, `fSix` simplifies to this rational function. -/
noncomputable def criticalValueSix (r : ℝ) : ℝ :=
  criticalValueSixNum r / criticalValueSixDen r

lemma criticalValueSixDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueSixDen r := by
  unfold criticalValueSixDen
  positivity

/-- The exact critical-value identity.  The polynomial identity behind it is
`fSixNum * criticalValueSixDen - criticalValueSixNum * fSixDen = 4 * critSix`. -/
lemma fSix_eq_criticalValueSix_of_critSix_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSix r = 0) : fSix r = criticalValueSix r := by
  have hD : 0 < fSixDen r := fSixDen_pos hr
  have hB : 0 < criticalValueSixDen r := criticalValueSixDen_pos hr.le
  change fSixNum r / fSixDen r = criticalValueSixNum r / criticalValueSixDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fSixNum r * criticalValueSixDen r -
      criticalValueSixNum r * fSixDen r = 4 * critSix r := by
    unfold fSixNum fSixDen criticalValueSixNum criticalValueSixDen critSix
    ring
  rw [hroot] at hid
  linarith

lemma hasDerivAt_criticalValueSixNum (r : ℝ) :
    HasDerivAt criticalValueSixNum (66 * r ^ 5 + 132) r := by
  unfold criticalValueSixNum
  convert (((hasDerivAt_pow 6 r).const_mul (11 : ℝ)).add
    ((hasDerivAt_id r).const_mul (132 : ℝ))) |>.sub_const 110 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSixDen (r : ℝ) :
    HasDerivAt criticalValueSixDen (66 * r ^ 5 + 12) r := by
  unfold criticalValueSixDen
  convert (((hasDerivAt_pow 6 r).const_mul (11 : ℝ)).add
    ((hasDerivAt_id r).const_mul (12 : ℝ))) |>.add_const 10 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSix {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueSix
      (1320 * (-5 * r ^ 6 + 6 * r ^ 5 + 2) / (criticalValueSixDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueSixNum (66 * r ^ 5 + 132) r :=
    hasDerivAt_criticalValueSixNum r
  have hD : HasDerivAt criticalValueSixDen (66 * r ^ 5 + 12) r :=
    hasDerivAt_criticalValueSixDen r
  have hne : criticalValueSixDen r ≠ 0 := (criticalValueSixDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueSix
  refine h.congr_deriv ?_
  have hB : 0 < 11 * r ^ 6 + 12 * r + 10 := by positivity
  unfold criticalValueSixNum criticalValueSixDen
  field_simp [hB.ne']
  ring

/-- The negative-coefficient numerator is negative throughout the six-case domain. -/
lemma six_negative_numerator_neg {r : ℝ} (hr : 3 / 2 ≤ r) :
    -5 * r ^ 6 + 6 * r ^ 5 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h5 : (3 / 2 : ℝ) ^ 5 ≤ r ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 5
    norm_num at h ⊢
    exact h
  have hlin : (3 / 2 : ℝ) ≤ 5 * r - 6 := by linarith
  have hprod : (3 / 2 : ℝ) ^ 5 * (3 / 2) ≤ r ^ 5 * (5 * r - 6) :=
    mul_le_mul h5 hlin (by norm_num) (by positivity)
  have hfactor : -5 * r ^ 6 + 6 * r ^ 5 + 2 =
      2 - r ^ 5 * (5 * r - 6) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

/-- The simplified critical value is strictly decreasing on `[3/2, ∞)`. -/
lemma strictAntiOn_criticalValueSix :
    StrictAntiOn criticalValueSix (Set.Ici (3 / 2 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (3 / 2 : ℝ))
  · intro r hr
    change 3 / 2 ≤ r at hr
    exact (hasDerivAt_criticalValueSix (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 3 / 2 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueSix hr0).deriv]
    have hnum : 1320 * (-5 * r ^ 6 + 6 * r ^ 5 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (six_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueSixDen_pos hr0))

/-- A rational lower endpoint for the exponent-six two-level maximum value. -/
noncomputable def maximumLowerSix : ℝ := 132454428 / 100000000

/-- A rational upper endpoint for the exponent-six two-level maximum value. -/
noncomputable def maximumUpperSix : ℝ := 132454430 / 100000000

lemma maximumLowerSix_le_criticalValueSix_upper :
    maximumLowerSix ≤ criticalValueSix maximizerUpperSix := by
  norm_num [maximumLowerSix, criticalValueSix, criticalValueSixNum,
    criticalValueSixDen, maximizerUpperSix]

lemma criticalValueSix_lower_le_maximumUpperSix :
    criticalValueSix maximizerLowerSix ≤ maximumUpperSix := by
  norm_num [maximumUpperSix, criticalValueSix, criticalValueSixNum,
    criticalValueSixDen, maximizerLowerSix]

/-- Exact rational bounds for the value at any critical point in the certified
maximizer interval. -/
lemma fSix_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerSix maximizerUpperSix)
    (hroot : critSix r₀ = 0) :
    maximumLowerSix ≤ fSix r₀ ∧ fSix r₀ ≤ maximumUpperSix := by
  have hLdom : 3 / 2 ≤ maximizerLowerSix := by
    norm_num [maximizerLowerSix]
  have hUdom : 3 / 2 ≤ maximizerUpperSix := by
    norm_num [maximizerUpperSix]
  have hrdom : 3 / 2 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fSix_eq_criticalValueSix_of_critSix_eq_zero hrpos hroot
  have hlower : criticalValueSix maximizerUpperSix ≤ fSix r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueSix hrdom hUdom hr₀.2).le
  have hupper : fSix r₀ ≤ criticalValueSix maximizerLowerSix := by
    rw [hid]
    exact (strictAntiOn_criticalValueSix hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerSix_le_criticalValueSix_upper.trans hlower,
    hupper.trans criticalValueSix_lower_le_maximumUpperSix⟩

/-- The complete exponent-six classification, including rational bounds for
both the maximizing ratio and the maximum value. -/
theorem exists_twoLevelSix_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerSix maximizerUpperSix,
      critSix r₀ = 0 ∧
      IsMaxOn fSix (Set.Ici (3 / 2 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (3 / 2 : ℝ), r ≠ r₀ → fSix r < fSix r₀) ∧
      maximumLowerSix ≤ fSix r₀ ∧ fSix r₀ ≤ maximumUpperSix := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelSix_unique_maximizer
  have hbounds := fSix_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumSix_value_width :
    maximumUpperSix - maximumLowerSix = 1 / 50000000 := by
  norm_num [maximumUpperSix, maximumLowerSix]

lemma maximumSix_value_width_lt_one_10000 :
    maximumUpperSix - maximumLowerSix < 1 / 10000 := by
  rw [maximumSix_value_width]
  norm_num

/-- Every two-level exponent-six value in the sign-case domain is a lower
bound for the sharp universal menu constant. -/
lemma fSix_le_sharpMenuConstant {r : ℝ} (hr : 3 / 2 ≤ r) :
    fSix r ≤ sharpMenuConstant 3 6 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 6) (c := fSix r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_six_twoLevel_of_three_halves_le hr)

/-- The classified two-level maximum improves the lower endpoint for the sharp
universal constant. -/
lemma maximumLowerSix_le_sharpMenuConstant :
    maximumLowerSix ≤ sharpMenuConstant 3 6 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSix_root
  have hLdom : 3 / 2 ≤ maximizerLowerSix := by
    norm_num [maximizerLowerSix]
  have hrdom : 3 / 2 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fSix_maximizer_value_bounds hr₀ hroot).1.trans
    (fSix_le_sharpMenuConstant hrdom)

/-- The exact value at the previous rational witness `r = 86/53`. -/
lemma fSix_86_53_eq_witness :
    fSix (86 / 53) =
      274531713646811042593 / 207265033075978544319 := by
  norm_num [fSix, fSixNum, fSixDen]

/-- The new lower endpoint is strictly above the previous `86/53` witness value. -/
lemma witness_86_53_lt_maximumLowerSix :
    (274531713646811042593 / 207265033075978544319 : ℝ) < maximumLowerSix := by
  norm_num [maximumLowerSix]

/-- The certified maximizing ratio lies just below the previous witness ratio. -/
lemma maximizerUpperSix_lt_86_53 : maximizerUpperSix < 86 / 53 := by
  norm_num [maximizerUpperSix]

/-- The two-level maximum value is strictly below the existing global cap. -/
lemma maximumUpperSix_lt_6623_5000 : maximumUpperSix < 6623 / 5000 := by
  norm_num [maximumUpperSix]

/-- A tight rational bracket for the sharp exponent-six constant.  The upper
endpoint is the proved global cap; the lower endpoint comes from the exact
two-level classification. -/
theorem sharpMenuConstant_three_six_tight_bracket :
    maximumLowerSix ≤ sharpMenuConstant 3 6 ∧
      sharpMenuConstant 3 6 ≤ 6623 / 5000 ∧
      6623 / 5000 - maximumLowerSix < 1 / 10000 := by
  refine ⟨maximumLowerSix_le_sharpMenuConstant, ?_, ?_⟩
  · exact SafeAgents.Rough.Cap3.BelowSevenFifths.PositiveSOS.M10.sharpMenuConstant_three_six_le_6623_5000
  · norm_num [maximumLowerSix]

end SafeAgents.Rough.Cap3.TwoLevelMaxSix.M8

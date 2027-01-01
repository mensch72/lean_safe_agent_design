import Trial.Rules.RoughCapThreeFifteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent sixteen: exact two-level scalar classification

The exponent-sixteen maximizer lies in `[6/5, 3/2)`, so the classified domain is
`[6/5, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionSixteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fSixteenNum (r : ℝ) : ℝ :=
  r ^ 31 + 62 * r ^ 16 - 62 * r ^ 15 - 4

noncomputable def fSixteenDen (r : ℝ) : ℝ := (r ^ 16 + 2) * (r ^ 15 + 2)

noncomputable def fSixteen (r : ℝ) : ℝ := fSixteenNum r / fSixteenDen r

noncomputable def critSixteen (r : ℝ) : ℝ :=
  225 * r ^ 32 - 256 * r ^ 31 - 124 * r ^ 16 - 1024 * r + 900

noncomputable def critSixteenDeriv (r : ℝ) : ℝ :=
  7200 * r ^ 31 - 7936 * r ^ 30 - 1984 * r ^ 15 - 1024

noncomputable def capNormSixteen (t : ℝ) : ℝ :=
  16 / (1 + 2 * t ^ 16) - 15 / (1 + 2 * t ^ 15)

lemma menuCoeff_sixteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 16 (witnessQ r) a =
      if a = 0 then
        r ^ 15 * (r ^ 16 + 32 * r - 30) / ((r ^ 16 + 2) * (r ^ 15 + 2))
      else
        (-15 * r ^ 16 + 16 * r ^ 15 + 2) / ((r ^ 16 + 2) * (r ^ 15 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critSixteenDeriv_pos_of_six_fifths_le {r : ℝ} (hr : 7 / 6 ≤ r) :
    0 < critSixteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h15 : (10 : ℝ) ≤ r ^ 15 :=
    (by norm_num : (10 : ℝ) ≤ (7 / 6 : ℝ) ^ 15).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 6) hr 15)
  have hlin : (1932 / 5 : ℝ) ≤ 7200 * r - 7936 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 30)
  have hr28 : (10 : ℝ) * r ^ 15 ≤ r ^ 30 := by
    calc
      (10 : ℝ) * r ^ 15 ≤ r ^ 15 * r ^ 15 :=
        mul_le_mul_of_nonneg_right h15 (by positivity)
      _ = r ^ 30 := by ring
  have hrem : 1984 * r ^ 15 + 1024 < (1932 / 5 : ℝ) * r ^ 30 := by
    have h1024 : (1024 : ℝ) ≤ 103 * r ^ 15 := by nlinarith [h15]
    have hr15pos : 0 < r ^ 15 := by positivity
    calc
      1984 * r ^ 15 + 1024 ≤ 1984 * r ^ 15 + 103 * r ^ 15 := by linarith
      _ = 2087 * r ^ 15 := by ring
      _ < 3864 * r ^ 15 := by nlinarith
      _ = (1932 / 5 : ℝ) * (10 * r ^ 15) := by ring
      _ ≤ (1932 / 5 : ℝ) * r ^ 30 :=
        mul_le_mul_of_nonneg_left hr28 (by norm_num)
  have hidentity : (7200 * r - 7936) * r ^ 30 =
      7200 * r ^ 31 - 7936 * r ^ 30 := by ring
  unfold critSixteenDeriv
  linarith

lemma sixteen_negative_numerator_neg {r : ℝ} (hr : 7 / 6 ≤ r) :
    -15 * r ^ 16 + 16 * r ^ 15 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h15 : (10 : ℝ) ≤ r ^ 15 :=
    (by norm_num : (10 : ℝ) ≤ (7 / 6 : ℝ) ^ 15).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 6) hr 15)
  have hlin : (3 / 2 : ℝ) ≤ 15 * r - 16 := by linarith
  have hprod : (10 : ℝ) * (3 / 2) ≤ r ^ 15 * (15 * r - 16) :=
    mul_le_mul h15 hlin (by norm_num) (by positivity)
  have hfactor : -15 * r ^ 16 + 16 * r ^ 15 + 2 =
      2 - r ^ 15 * (15 * r - 16) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fSixteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fSixteenDen r := by
  unfold fSixteenDen
  positivity

lemma fSixteen_inv_eq_capNormSixteen {t : ℝ} (ht : 0 < t) :
    fSixteen (1 / t) = 2 * capNormSixteen t - 1 := by
  unfold fSixteen fSixteenNum fSixteenDen capNormSixteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 6/5`, the exponent-sixteen absolute coefficient sum is `fSixteen`. -/
lemma sum_abs_menuCoeff_sixteen_twoLevel_of_six_fifths_le {r : ℝ}
    (hr : 7 / 6 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 16
      (witnessQ r) a|) = fSixteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 16 + 2) * (r ^ 15 + 2) := by positivity
  have hc0num : 0 < r ^ 15 * (r ^ 16 + 32 * r - 30) := by
    apply mul_pos (pow_pos hrpos 15)
    nlinarith [pow_pos hrpos 16]
  have hc0 : 0 < r ^ 15 * (r ^ 16 + 32 * r - 30) /
      ((r ^ 16 + 2) * (r ^ 15 + 2)) := div_pos hc0num hD
  have hcrnum : -15 * r ^ 16 + 16 * r ^ 15 + 2 < 0 :=
    sixteen_negative_numerator_neg hr
  have hcr : (-(15 * r ^ 16) + 16 * r ^ 15 + 2) /
      ((r ^ 16 + 2) * (r ^ 15 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_sixteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fSixteen fSixteenNum fSixteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fSixteenNum (r : ℝ) :
    HasDerivAt fSixteenNum (31 * r ^ 30 + 992 * r ^ 15 - 930 * r ^ 14) r := by
  unfold fSixteenNum
  convert (((hasDerivAt_pow 31 r).add ((hasDerivAt_pow 16 r).const_mul (62 : ℝ))).sub
    ((hasDerivAt_pow 15 r).const_mul (62 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fSixteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fSixteen
      (-4 * r ^ 14 * critSixteen r / ((r ^ 16 + 2) ^ 2 * (r ^ 15 + 2) ^ 2)) r := by
  have hN : HasDerivAt fSixteenNum (31 * r ^ 30 + 992 * r ^ 15 - 930 * r ^ 14) r :=
    hasDerivAt_fSixteenNum r
  have hD : HasDerivAt fSixteenDen
      ((16 * r ^ 15) * (r ^ 15 + 2) + (r ^ 16 + 2) * (15 * r ^ 14)) r := by
    unfold fSixteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 16 + 2) (16 * r ^ 15) r := by
      simpa using (hasDerivAt_pow 16 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 15 + 2) (15 * r ^ 14) r := by
      simpa using (hasDerivAt_pow 15 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fSixteenDen r ≠ 0 := (fSixteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fSixteen
  refine h.congr_deriv ?_
  unfold critSixteen fSixteenNum fSixteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critSixteen (r : ℝ) :
    HasDerivAt critSixteen (critSixteenDeriv r) r := by
  unfold critSixteen critSixteenDeriv
  convert (((((hasDerivAt_pow 32 r).const_mul (225 : ℝ)).sub
    ((hasDerivAt_pow 31 r).const_mul (256 : ℝ))).sub
    ((hasDerivAt_pow 16 r).const_mul (124 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1024 : ℝ))) |>.add_const 900 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critSixteen : StrictMonoOn critSixteen (Set.Ici (7 / 6 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (7 / 6 : ℝ))
  · intro r _
    exact (hasDerivAt_critSixteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critSixteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 7 / 6 ≤ r := interior_subset hr
    exact critSixteenDeriv_pos_of_six_fifths_le hr'


noncomputable def maximizerLowerSixteen : ℝ := 1186879621630254502 / 1000000000000000000
noncomputable def maximizerUpperSixteen : ℝ := 1186879621630254503 / 1000000000000000000

lemma maximizerSixteen_interval_width :
    maximizerUpperSixteen - maximizerLowerSixteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperSixteen, maximizerLowerSixteen]

lemma critSixteen_lower_neg : critSixteen maximizerLowerSixteen < 0 := by
  norm_num [critSixteen, maximizerLowerSixteen]

lemma critSixteen_upper_pos : 0 < critSixteen maximizerUpperSixteen := by
  norm_num [critSixteen, maximizerUpperSixteen]

lemma exists_critSixteen_root :
    ∃ r ∈ Ioo maximizerLowerSixteen maximizerUpperSixteen, critSixteen r = 0 := by
  have hcont : ContinuousOn critSixteen
      (Icc maximizerLowerSixteen maximizerUpperSixteen) := by
    unfold critSixteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSixteen maximizerLowerSixteen)
      (critSixteen maximizerUpperSixteen) := by
    constructor
    · exact critSixteen_lower_neg.le
    · exact critSixteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerSixteen, maximizerUpperSixteen] :
      maximizerLowerSixteen ≤ maximizerUpperSixteen) hcont hzero
  have hrlow : r ≠ maximizerLowerSixteen := by
    intro h
    subst r
    exact (ne_of_lt critSixteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperSixteen := by
    intro h
    subst r
    exact (ne_of_gt critSixteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critSixteen_neg_of_lt_root {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r < r₀) (hroot : critSixteen r₀ = 0) : critSixteen r < 0 := by
  have hlt := strictMonoOn_critSixteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critSixteen_pos_of_root_lt {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r₀ < r) (hroot : critSixteen r₀ = 0) : 0 < critSixteen r := by
  have hlt := strictMonoOn_critSixteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fSixteen_Ici : ContinuousOn fSixteen (Set.Ici (7 / 6 : ℝ)) := by
  intro r hr
  change 7 / 6 ≤ r at hr
  exact (hasDerivAt_fSixteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fSixteen_pos_of_lt_root {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r < r₀) (hroot : critSixteen r₀ = 0) : 0 < deriv fSixteen r := by
  rw [(hasDerivAt_fSixteen (by linarith : 0 < r)).deriv]
  have hcrit := critSixteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 14 * critSixteen r := by
    have hpos : 0 < (4 * r ^ 14) * (-critSixteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fSixteen_neg_of_root_lt {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r₀ < r) (hroot : critSixteen r₀ = 0) : deriv fSixteen r < 0 := by
  rw [(hasDerivAt_fSixteen (by linarith : 0 < r)).deriv]
  have hcrit := critSixteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 14 * critSixteen r < 0 := by
    have hpos : 0 < (4 * r ^ 14) * critSixteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelSixteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerSixteen maximizerUpperSixteen,
      critSixteen r₀ = 0 ∧
      IsMaxOn fSixteen (Set.Ici (7 / 6 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (7 / 6 : ℝ), r ≠ r₀ → fSixteen r < fSixteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSixteen_root
  have hr₀2 : 7 / 6 ≤ r₀ := by
    have hlow : 7 / 6 ≤ maximizerLowerSixteen := by
      norm_num [maximizerLowerSixteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fSixteen (Icc (7 / 6 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (7 / 6 : ℝ) r₀)
    · exact continuousOn_fSixteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fSixteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fSixteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fSixteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 7 / 6 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fSixteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (7 / 6 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueSixteenNum (r : ℝ) : ℝ :=
  31 * r ^ 16 + 992 * r - 930

noncomputable def criticalValueSixteenDen (r : ℝ) : ℝ :=
  31 * r ^ 16 + 32 * r + 30

noncomputable def criticalValueSixteen (r : ℝ) : ℝ :=
  criticalValueSixteenNum r / criticalValueSixteenDen r

lemma criticalValueSixteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueSixteenDen r := by
  unfold criticalValueSixteenDen
  positivity

lemma fSixteen_eq_criticalValueSixteen_of_critSixteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSixteen r = 0) : fSixteen r = criticalValueSixteen r := by
  have hD : 0 < fSixteenDen r := fSixteenDen_pos hr
  have hB : 0 < criticalValueSixteenDen r := criticalValueSixteenDen_pos hr.le
  change fSixteenNum r / fSixteenDen r = criticalValueSixteenNum r / criticalValueSixteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fSixteenNum r * criticalValueSixteenDen r -
      criticalValueSixteenNum r * fSixteenDen r = 4 * critSixteen r := by
    unfold fSixteenNum fSixteenDen criticalValueSixteenNum criticalValueSixteenDen critSixteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueSixteenNum (r : ℝ) :
    HasDerivAt criticalValueSixteenNum (496 * r ^ 15 + 992) r := by
  unfold criticalValueSixteenNum
  convert (((hasDerivAt_pow 16 r).const_mul (31 : ℝ)).add
    ((hasDerivAt_id r).const_mul (992 : ℝ))) |>.sub_const 930 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSixteenDen (r : ℝ) :
    HasDerivAt criticalValueSixteenDen (496 * r ^ 15 + 32) r := by
  unfold criticalValueSixteenDen
  convert (((hasDerivAt_pow 16 r).const_mul (31 : ℝ)).add
    ((hasDerivAt_id r).const_mul (32 : ℝ))) |>.add_const 30 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSixteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueSixteen
      (29760 * (-15 * r ^ 16 + 16 * r ^ 15 + 2) / (criticalValueSixteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueSixteenNum (496 * r ^ 15 + 992) r :=
    hasDerivAt_criticalValueSixteenNum r
  have hD : HasDerivAt criticalValueSixteenDen (496 * r ^ 15 + 32) r :=
    hasDerivAt_criticalValueSixteenDen r
  have hne : criticalValueSixteenDen r ≠ 0 := (criticalValueSixteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueSixteen
  refine h.congr_deriv ?_
  have hB : 0 < 31 * r ^ 16 + 32 * r + 30 := by positivity
  unfold criticalValueSixteenNum criticalValueSixteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueSixteen :
    StrictAntiOn criticalValueSixteen (Set.Ici (7 / 6 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (7 / 6 : ℝ))
  · intro r hr
    change 7 / 6 ≤ r at hr
    exact (hasDerivAt_criticalValueSixteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 7 / 6 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueSixteen hr0).deriv]
    have hnum : 29760 * (-15 * r ^ 16 + 16 * r ^ 15 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (sixteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueSixteenDen_pos hr0))


noncomputable def maximumLowerSixteen : ℝ := 1326978267481829 / 1000000000000000
noncomputable def maximumUpperSixteen : ℝ := 1326978267481830 / 1000000000000000
noncomputable def sixteenWitnessValue : ℝ := maximumLowerSixteen
noncomputable def sixteenCap : ℝ := maximumUpperSixteen
noncomputable def sixteenPos : ℝ := (sixteenCap + 1) / 2

lemma maximumLowerSixteen_le_criticalValueSixteen_upper :
    maximumLowerSixteen ≤ criticalValueSixteen maximizerUpperSixteen := by
  norm_num [maximumLowerSixteen, criticalValueSixteen, criticalValueSixteenNum,
    criticalValueSixteenDen, maximizerUpperSixteen]

lemma criticalValueSixteen_lower_le_maximumUpperSixteen :
    criticalValueSixteen maximizerLowerSixteen ≤ maximumUpperSixteen := by
  norm_num [maximumUpperSixteen, criticalValueSixteen, criticalValueSixteenNum,
    criticalValueSixteenDen, maximizerLowerSixteen]

lemma fSixteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerSixteen maximizerUpperSixteen)
    (hroot : critSixteen r₀ = 0) :
    maximumLowerSixteen ≤ fSixteen r₀ ∧ fSixteen r₀ ≤ maximumUpperSixteen := by
  have hLdom : 7 / 6 ≤ maximizerLowerSixteen := by
    norm_num [maximizerLowerSixteen]
  have hUdom : 7 / 6 ≤ maximizerUpperSixteen := by
    norm_num [maximizerUpperSixteen]
  have hrdom : 7 / 6 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fSixteen_eq_criticalValueSixteen_of_critSixteen_eq_zero hrpos hroot
  have hlower : criticalValueSixteen maximizerUpperSixteen ≤ fSixteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueSixteen hrdom hUdom hr₀.2).le
  have hupper : fSixteen r₀ ≤ criticalValueSixteen maximizerLowerSixteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueSixteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerSixteen_le_criticalValueSixteen_upper.trans hlower,
    hupper.trans criticalValueSixteen_lower_le_maximumUpperSixteen⟩

theorem exists_twoLevelSixteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerSixteen maximizerUpperSixteen,
      critSixteen r₀ = 0 ∧
      IsMaxOn fSixteen (Set.Ici (7 / 6 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (7 / 6 : ℝ), r ≠ r₀ → fSixteen r < fSixteen r₀) ∧
      maximumLowerSixteen ≤ fSixteen r₀ ∧ fSixteen r₀ ≤ maximumUpperSixteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelSixteen_unique_maximizer
  have hbounds := fSixteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumSixteen_value_width :
    maximumUpperSixteen - maximumLowerSixteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperSixteen, maximumLowerSixteen]

lemma fSixteen_le_sharpMenuConstant {r : ℝ} (hr : 7 / 6 ≤ r) :
    fSixteen r ≤ sharpMenuConstant 3 16 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 16) (c := fSixteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_sixteen_twoLevel_of_six_fifths_le hr)

lemma maximumLowerSixteen_le_sharpMenuConstant :
    maximumLowerSixteen ≤ sharpMenuConstant 3 16 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSixteen_root
  have hLdom : 7 / 6 ≤ maximizerLowerSixteen := by
    norm_num [maximizerLowerSixteen]
  have hrdom : 7 / 6 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fSixteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fSixteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionSixteenM10

namespace SafeAgents.Rough.Cap4.ThreeActionSixteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58173/50000`. Every coefficient after shifting by `5/6` is nonnegative. -/
lemma capNormSixteen_le_complementCap {t : ℝ} (ht : 6 / 7 ≤ t) :
    capNormSixteen t ≤ 579 / 500 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₆ : 0 < 1 + 2 * t ^ 16 := by positivity
  have h₁₅ : 0 < 1 + 2 * t ^ 15 := by positivity
  have hg : capNormSixteen t =
      (1 + 32 * t ^ 15 - 30 * t ^ 16) /
        ((1 + 2 * t ^ 16) * (1 + 2 * t ^ 15)) := by
    unfold capNormSixteen
    field_simp [h₁₆.ne', h₁₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₆ h₁₅)]
  have hu : 0 ≤ t - 6 / 7 := by linarith
  have hcert : (579 / 500 : ℝ) *
        ((1 + 2 * t ^ 16) * (1 + 2 * t ^ 15)) -
        (1 + 32 * t ^ 15 - 30 * t ^ 16) =
        (6242791443323412734800613/15777538203484580661504274300 : ℝ) * (t - 6 / 7) ^ 0 +
        (658895947646554808396292096/563483507267306452196581225 : ℝ) * (t - 6 / 7) ^ 1 +
        (4231420604445639087705673728/80497643895329493170940175 : ℝ) * (t - 6 / 7) ^ 2 +
        (272936268846517683272435712/459986536544739960976801 : ℝ) * (t - 6 / 7) ^ 3 +
        (958797119610861026864495616/234687008441193857641225 : ℝ) * (t - 6 / 7) ^ 4 +
        (3540253957886188839422098944/167633577457995612600875 : ℝ) * (t - 6 / 7) ^ 5 +
        (2169499434948892964604900096/23947653922570801800125 : ℝ) * (t - 6 / 7) ^ 6 +
        (1618499765398612410292447872/4789530784514160360025 : ℝ) * (t - 6 / 7) ^ 7 +
        (759915655474901086325631168/684218683502022908575 : ℝ) * (t - 6 / 7) ^ 8 +
        (62759999232846962350428384/19549105242914940245 : ℝ) * (t - 6 / 7) ^ 9 +
        (567624529744449695220132144/69818233010410500875 : ℝ) * (t - 6 / 7) ^ 10 +
        (25668199769692935395555784/1424861898171642875 : ℝ) * (t - 6 / 7) ^ 11 +
        (1423518839315285155111188/40710339947761225 : ℝ) * (t - 6 / 7) ^ 12 +
        (346577072118010120728162/5815762849680175 : ℝ) * (t - 6 / 7) ^ 13 +
        (103960103388765162805647/1163152569936035 : ℝ) * (t - 6 / 7) ^ 14 +
        (981821750843541359182051/8308232642400250 : ℝ) * (t - 6 / 7) ^ 15 +
        (163636424244278270256057/1186890377485750 : ℝ) * (t - 6 / 7) ^ 16 +
        (481283487908025974784/3391115364245 : ℝ) * (t - 6 / 7) ^ 17 +
        (8912657183481962496/69206436005 : ℝ) * (t - 6 / 7) ^ 18 +
        (1016355643730399232/9886633715 : ℝ) * (t - 6 / 7) ^ 19 +
        (508177821865199616/7061881225 : ℝ) * (t - 6 / 7) ^ 20 +
        (310553113362066432/7061881225 : ℝ) * (t - 6 / 7) ^ 21 +
        (4705350202455552/201768035 : ℝ) * (t - 6 / 7) ^ 22 +
        (306870665377536/28824005 : ℝ) * (t - 6 / 7) ^ 23 +
        (17048370298752/4117715 : ℝ) * (t - 6 / 7) ^ 24 +
        (2841395049792/2100875 : ℝ) * (t - 6 / 7) ^ 25 +
        (109284424992/300125 : ℝ) * (t - 6 / 7) ^ 26 +
        (674595216/8575 : ℝ) * (t - 6 / 7) ^ 27 +
        (112432536/8575 : ℝ) * (t - 6 / 7) ^ 28 +
        (1938492/1225 : ℝ) * (t - 6 / 7) ^ 29 +
        (107694/875 : ℝ) * (t - 6 / 7) ^ 30 +
        (579/125 : ℝ) * (t - 6 / 7) ^ 31 := by
    ring
  have hpoly : 0 ≤ (579 / 500 : ℝ) *
      ((1 + 2 * t ^ 16) * (1 + 2 * t ^ 15)) -
      (1 + 32 * t ^ 15 - 30 * t ^ 16) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_sixteenPos : 1 ≤ sixteenPos := by
  norm_num [sixteenPos, sixteenCap, maximumUpperSixteen]

lemma complementCap_le_sixteenPos : 579 / 500 ≤ sixteenPos := by
  norm_num [sixteenPos, sixteenCap, maximumUpperSixteen]

lemma one_add_negSixteen_le_sixteenPos : 1 + 17 / 125 ≤ sixteenPos := by
  norm_num [sixteenPos, sixteenCap, maximumUpperSixteen]

lemma capNormSixteen_le_sixteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormSixteen t ≤ sixteenPos := by
  by_cases hsmall : t ≤ 6 / 7
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormSixteen 0 = 1 := by norm_num [capNormSixteen]
      rw [h0]
      exact one_le_sixteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelSixteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (7 / 6 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fSixteen (1 / t) ≤ fSixteen r₀ := hmax hmem
      rw [fSixteen_inv_eq_capNormSixteen htpos] at hle
      have hup' : fSixteen r₀ ≤ sixteenCap := by simpa [sixteenCap] using hup
      dsimp [sixteenPos]
      linarith
  · have hlarge : 6 / 7 ≤ t := le_of_not_ge hsmall
    exact (capNormSixteen_le_complementCap hlarge).trans complementCap_le_sixteenPos


lemma power_mean_sixteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 15 + v ^ 15) ^ 16 ≤ 2 * (u ^ 16 + v ^ 16) ^ 15 := by
  have hfactor : 2 * (u ^ 16 + v ^ 16) ^ 15 - (u ^ 15 + v ^ 15) ^ 16 =
      (u - v) ^ 2 * (
        1 * u ^ 238 +
        2 * u ^ 237 * v ^ 1 +
        3 * u ^ 236 * v ^ 2 +
        4 * u ^ 235 * v ^ 3 +
        5 * u ^ 234 * v ^ 4 +
        6 * u ^ 233 * v ^ 5 +
        7 * u ^ 232 * v ^ 6 +
        8 * u ^ 231 * v ^ 7 +
        9 * u ^ 230 * v ^ 8 +
        10 * u ^ 229 * v ^ 9 +
        11 * u ^ 228 * v ^ 10 +
        12 * u ^ 227 * v ^ 11 +
        13 * u ^ 226 * v ^ 12 +
        14 * u ^ 225 * v ^ 13 +
        15 * u ^ 224 * v ^ 14 +
        15 * u ^ 222 * v ^ 16 +
        30 * u ^ 221 * v ^ 17 +
        45 * u ^ 220 * v ^ 18 +
        60 * u ^ 219 * v ^ 19 +
        75 * u ^ 218 * v ^ 20 +
        90 * u ^ 217 * v ^ 21 +
        105 * u ^ 216 * v ^ 22 +
        120 * u ^ 215 * v ^ 23 +
        135 * u ^ 214 * v ^ 24 +
        150 * u ^ 213 * v ^ 25 +
        165 * u ^ 212 * v ^ 26 +
        180 * u ^ 211 * v ^ 27 +
        195 * u ^ 210 * v ^ 28 +
        210 * u ^ 209 * v ^ 29 +
        105 * u ^ 208 * v ^ 30 +
        105 * u ^ 206 * v ^ 32 +
        210 * u ^ 205 * v ^ 33 +
        315 * u ^ 204 * v ^ 34 +
        420 * u ^ 203 * v ^ 35 +
        525 * u ^ 202 * v ^ 36 +
        630 * u ^ 201 * v ^ 37 +
        735 * u ^ 200 * v ^ 38 +
        840 * u ^ 199 * v ^ 39 +
        945 * u ^ 198 * v ^ 40 +
        1050 * u ^ 197 * v ^ 41 +
        1155 * u ^ 196 * v ^ 42 +
        1260 * u ^ 195 * v ^ 43 +
        1365 * u ^ 194 * v ^ 44 +
        910 * u ^ 193 * v ^ 45 +
        455 * u ^ 192 * v ^ 46 +
        455 * u ^ 190 * v ^ 48 +
        910 * u ^ 189 * v ^ 49 +
        1365 * u ^ 188 * v ^ 50 +
        1820 * u ^ 187 * v ^ 51 +
        2275 * u ^ 186 * v ^ 52 +
        2730 * u ^ 185 * v ^ 53 +
        3185 * u ^ 184 * v ^ 54 +
        3640 * u ^ 183 * v ^ 55 +
        4095 * u ^ 182 * v ^ 56 +
        4550 * u ^ 181 * v ^ 57 +
        5005 * u ^ 180 * v ^ 58 +
        5460 * u ^ 179 * v ^ 59 +
        4095 * u ^ 178 * v ^ 60 +
        2730 * u ^ 177 * v ^ 61 +
        1365 * u ^ 176 * v ^ 62 +
        1365 * u ^ 174 * v ^ 64 +
        2730 * u ^ 173 * v ^ 65 +
        4095 * u ^ 172 * v ^ 66 +
        5460 * u ^ 171 * v ^ 67 +
        6825 * u ^ 170 * v ^ 68 +
        8190 * u ^ 169 * v ^ 69 +
        9555 * u ^ 168 * v ^ 70 +
        10920 * u ^ 167 * v ^ 71 +
        12285 * u ^ 166 * v ^ 72 +
        13650 * u ^ 165 * v ^ 73 +
        15015 * u ^ 164 * v ^ 74 +
        12012 * u ^ 163 * v ^ 75 +
        9009 * u ^ 162 * v ^ 76 +
        6006 * u ^ 161 * v ^ 77 +
        3003 * u ^ 160 * v ^ 78 +
        3003 * u ^ 158 * v ^ 80 +
        6006 * u ^ 157 * v ^ 81 +
        9009 * u ^ 156 * v ^ 82 +
        12012 * u ^ 155 * v ^ 83 +
        15015 * u ^ 154 * v ^ 84 +
        18018 * u ^ 153 * v ^ 85 +
        21021 * u ^ 152 * v ^ 86 +
        24024 * u ^ 151 * v ^ 87 +
        27027 * u ^ 150 * v ^ 88 +
        30030 * u ^ 149 * v ^ 89 +
        25025 * u ^ 148 * v ^ 90 +
        20020 * u ^ 147 * v ^ 91 +
        15015 * u ^ 146 * v ^ 92 +
        10010 * u ^ 145 * v ^ 93 +
        5005 * u ^ 144 * v ^ 94 +
        5005 * u ^ 142 * v ^ 96 +
        10010 * u ^ 141 * v ^ 97 +
        15015 * u ^ 140 * v ^ 98 +
        20020 * u ^ 139 * v ^ 99 +
        25025 * u ^ 138 * v ^ 100 +
        30030 * u ^ 137 * v ^ 101 +
        35035 * u ^ 136 * v ^ 102 +
        40040 * u ^ 135 * v ^ 103 +
        45045 * u ^ 134 * v ^ 104 +
        38610 * u ^ 133 * v ^ 105 +
        32175 * u ^ 132 * v ^ 106 +
        25740 * u ^ 131 * v ^ 107 +
        19305 * u ^ 130 * v ^ 108 +
        12870 * u ^ 129 * v ^ 109 +
        6435 * u ^ 128 * v ^ 110 +
        6435 * u ^ 126 * v ^ 112 +
        12870 * u ^ 125 * v ^ 113 +
        19305 * u ^ 124 * v ^ 114 +
        25740 * u ^ 123 * v ^ 115 +
        32175 * u ^ 122 * v ^ 116 +
        38610 * u ^ 121 * v ^ 117 +
        45045 * u ^ 120 * v ^ 118 +
        51480 * u ^ 119 * v ^ 119 +
        45045 * u ^ 118 * v ^ 120 +
        38610 * u ^ 117 * v ^ 121 +
        32175 * u ^ 116 * v ^ 122 +
        25740 * u ^ 115 * v ^ 123 +
        19305 * u ^ 114 * v ^ 124 +
        12870 * u ^ 113 * v ^ 125 +
        6435 * u ^ 112 * v ^ 126 +
        6435 * u ^ 110 * v ^ 128 +
        12870 * u ^ 109 * v ^ 129 +
        19305 * u ^ 108 * v ^ 130 +
        25740 * u ^ 107 * v ^ 131 +
        32175 * u ^ 106 * v ^ 132 +
        38610 * u ^ 105 * v ^ 133 +
        45045 * u ^ 104 * v ^ 134 +
        40040 * u ^ 103 * v ^ 135 +
        35035 * u ^ 102 * v ^ 136 +
        30030 * u ^ 101 * v ^ 137 +
        25025 * u ^ 100 * v ^ 138 +
        20020 * u ^ 99 * v ^ 139 +
        15015 * u ^ 98 * v ^ 140 +
        10010 * u ^ 97 * v ^ 141 +
        5005 * u ^ 96 * v ^ 142 +
        5005 * u ^ 94 * v ^ 144 +
        10010 * u ^ 93 * v ^ 145 +
        15015 * u ^ 92 * v ^ 146 +
        20020 * u ^ 91 * v ^ 147 +
        25025 * u ^ 90 * v ^ 148 +
        30030 * u ^ 89 * v ^ 149 +
        27027 * u ^ 88 * v ^ 150 +
        24024 * u ^ 87 * v ^ 151 +
        21021 * u ^ 86 * v ^ 152 +
        18018 * u ^ 85 * v ^ 153 +
        15015 * u ^ 84 * v ^ 154 +
        12012 * u ^ 83 * v ^ 155 +
        9009 * u ^ 82 * v ^ 156 +
        6006 * u ^ 81 * v ^ 157 +
        3003 * u ^ 80 * v ^ 158 +
        3003 * u ^ 78 * v ^ 160 +
        6006 * u ^ 77 * v ^ 161 +
        9009 * u ^ 76 * v ^ 162 +
        12012 * u ^ 75 * v ^ 163 +
        15015 * u ^ 74 * v ^ 164 +
        13650 * u ^ 73 * v ^ 165 +
        12285 * u ^ 72 * v ^ 166 +
        10920 * u ^ 71 * v ^ 167 +
        9555 * u ^ 70 * v ^ 168 +
        8190 * u ^ 69 * v ^ 169 +
        6825 * u ^ 68 * v ^ 170 +
        5460 * u ^ 67 * v ^ 171 +
        4095 * u ^ 66 * v ^ 172 +
        2730 * u ^ 65 * v ^ 173 +
        1365 * u ^ 64 * v ^ 174 +
        1365 * u ^ 62 * v ^ 176 +
        2730 * u ^ 61 * v ^ 177 +
        4095 * u ^ 60 * v ^ 178 +
        5460 * u ^ 59 * v ^ 179 +
        5005 * u ^ 58 * v ^ 180 +
        4550 * u ^ 57 * v ^ 181 +
        4095 * u ^ 56 * v ^ 182 +
        3640 * u ^ 55 * v ^ 183 +
        3185 * u ^ 54 * v ^ 184 +
        2730 * u ^ 53 * v ^ 185 +
        2275 * u ^ 52 * v ^ 186 +
        1820 * u ^ 51 * v ^ 187 +
        1365 * u ^ 50 * v ^ 188 +
        910 * u ^ 49 * v ^ 189 +
        455 * u ^ 48 * v ^ 190 +
        455 * u ^ 46 * v ^ 192 +
        910 * u ^ 45 * v ^ 193 +
        1365 * u ^ 44 * v ^ 194 +
        1260 * u ^ 43 * v ^ 195 +
        1155 * u ^ 42 * v ^ 196 +
        1050 * u ^ 41 * v ^ 197 +
        945 * u ^ 40 * v ^ 198 +
        840 * u ^ 39 * v ^ 199 +
        735 * u ^ 38 * v ^ 200 +
        630 * u ^ 37 * v ^ 201 +
        525 * u ^ 36 * v ^ 202 +
        420 * u ^ 35 * v ^ 203 +
        315 * u ^ 34 * v ^ 204 +
        210 * u ^ 33 * v ^ 205 +
        105 * u ^ 32 * v ^ 206 +
        105 * u ^ 30 * v ^ 208 +
        210 * u ^ 29 * v ^ 209 +
        195 * u ^ 28 * v ^ 210 +
        180 * u ^ 27 * v ^ 211 +
        165 * u ^ 26 * v ^ 212 +
        150 * u ^ 25 * v ^ 213 +
        135 * u ^ 24 * v ^ 214 +
        120 * u ^ 23 * v ^ 215 +
        105 * u ^ 22 * v ^ 216 +
        90 * u ^ 21 * v ^ 217 +
        75 * u ^ 20 * v ^ 218 +
        60 * u ^ 19 * v ^ 219 +
        45 * u ^ 18 * v ^ 220 +
        30 * u ^ 17 * v ^ 221 +
        15 * u ^ 16 * v ^ 222 +
        15 * u ^ 14 * v ^ 224 +
        14 * u ^ 13 * v ^ 225 +
        13 * u ^ 12 * v ^ 226 +
        12 * u ^ 11 * v ^ 227 +
        11 * u ^ 10 * v ^ 228 +
        10 * u ^ 9 * v ^ 229 +
        9 * u ^ 8 * v ^ 230 +
        8 * u ^ 7 * v ^ 231 +
        7 * u ^ 6 * v ^ 232 +
        6 * u ^ 5 * v ^ 233 +
        5 * u ^ 4 * v ^ 234 +
        4 * u ^ 3 * v ^ 235 +
        3 * u ^ 2 * v ^ 236 +
        2 * u ^ 1 * v ^ 237 +
        1 * v ^ 238) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 16 + v ^ 16) ^ 15 - (u ^ 15 + v ^ 15) ^ 16 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_sixteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 16 q a =
      16 / (∑ b ∈ t, (q a / q b) ^ 16) -
        15 / (∑ b ∈ t, (q a / q b) ^ 15) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-15 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-16 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 15 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 16 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-15 : ℝ) = ((q b) ^ 15)⁻¹ := by
    rw [show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-16 : ℝ) = ((q b) ^ 16)⁻¹ := by
    rw [show (-16 : ℝ) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 15) =
      q a ^ 15 * ∑ b ∈ t, q b ^ (-15 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 15) = ∑ b ∈ t, q a ^ 15 * ((q b) ^ 15)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 15 * ∑ b ∈ t, ((q b) ^ 15)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 15 * ∑ b ∈ t, q b ^ (-15 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 16) =
      q a ^ 16 * ∑ b ∈ t, q b ^ (-16 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 16) = ∑ b ∈ t, q a ^ 16 * ((q b) ^ 16)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 16 * ∑ b ∈ t, ((q b) ^ 16)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 16 * ∑ b ∈ t, q b ^ (-16 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-sixteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_sixteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 16 q a =
      16 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16) -
        15 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 15) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 15) =
          (q a / q a) ^ 15 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 15) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 15 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 16) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 16) =
          (q a / q a) ^ 16 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 16) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_sixteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-sixteen coefficient on at most three actions is at most
`sixteenPos`. -/
lemma menuCoeff_sixteen_le_sixteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 16 q a ≤ sixteenPos := by
  classical
  rw [menuCoeff_sixteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormSixteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 15) (c := sixteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_sixteen_two hu hv)
      (fun u hu => by simpa [capNormSixteen] using capNormSixteen_le_sixteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionSixteenM10

namespace SafeAgents.Rough.Cap4.ThreeActionSixteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_fifteen_div_sum_neg_sixteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-15 : ℝ)) / (∑ a ∈ t, q a ^ (-16 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-16 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-16 : ℝ) ≤ q a ^ (-15 : ℝ) := by
    intro a ha
    rw [show (-15 : ℝ) = 1 + (-16) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_sixteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 16 q a =
      (q a ^ (-16 : ℝ) / (∑ b ∈ t, q b ^ (-16 : ℝ))) *
        (16 - 15 * q a / ((∑ b ∈ t, q b ^ (-15 : ℝ)) /
          (∑ b ∈ t, q b ^ (-16 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-15 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-16 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-15 : ℝ) = q a * q a ^ (-16 : ℝ) := by
    rw [show (-15 : ℝ) = 1 + (-16) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 256/225`. -/
lemma rpow_neg_sixteen_mul_le {x : ℝ} (hx : 16 / 15 ≤ x) :
    x ^ (-16 : ℝ) * (15 * x - 16) ≤ (15 / 16) ^ 31 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-16 : ℝ) = (x ^ (16 : ℕ))⁻¹ := by
    rw [show (-16 : ℝ) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (16 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (15 / 16 : ℝ) ^ 31 * x ^ 16 - (15 * x - 16) =
      ((225 * x - 256) ^ 2 * (
        (56815128661595284938812255859375 : ℝ) * x ^ 14 +
        (129285981665496826171875000000000 : ℝ) * x ^ 13 +
        (220648075375781250000000000000000 : ℝ) * x ^ 12 +
        (334731302496000000000000000000000 : ℝ) * x ^ 11 +
        (476062296883200000000000000000000 : ℝ) * x ^ 10 +
        (649983722677862400000000000000000 : ℝ) * x ^ 9 +
        (862793208176836608000000000000000 : ℝ) * x ^ 8 +
        (1121905073235658014720000000000000 : ℝ) * x ^ 7 +
        (1436038493741642258841600000000000 : ℝ) * x ^ 6 +
        (1815436318014125522288640000000000 : ℝ) * x ^ 5 +
        (2272119409567901098117693440000000 : ℝ) * x ^ 4 +
        (2820182151997006938754567372800000 : ℝ) * x ^ 3 +
        (3476135630313347811916740820992000 : ℝ) * x ^ 2 +
        (4259306016766850789028922770063360 : ℝ) * x ^ 1 +
        (5192296858534827628530496329220096 : ℝ) * x ^ 0) /
        21267647932558653966460912964485513216) := by
    ring_nf
  have hnonneg : 0 ≤ (15 / 16 : ℝ) ^ 31 * x ^ 16 - (15 * x - 16) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_sixteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 16 q a ≤ (15 / 16) ^ 31 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-15 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-16 : ℝ)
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
    exact min_le_sum_neg_fifteen_div_sum_neg_sixteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-16 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 16 q a =
      (q a ^ (-16 : ℝ) / Z₁₁) * (16 - 15 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_sixteen_eq_ratio ht hq ha
  have hM : 0 ≤ (15 / 16 : ℝ) ^ 31 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 16 q a
  · linarith
  have hcneg : menuCoeff t 16 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-16 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 16 - 15 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-16 : ℝ) / Z₁₁) * (16 - 15 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (16 : ℝ) / 15 < q a / μ := by
    have h1 : 16 < (15 * q a) / μ := by linarith [hbracket]
    have h2 : 16 * μ < 15 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 16 / 15 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-16 : ℝ) = q a₀ ^ (-16 : ℝ) * x ^ (-16 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-16 : ℝ) / Z₁₁ ≤ x ^ (-16 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-16 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 15 * q a / q a₀ - 16 = 15 * x - 16 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-16 : ℝ) / Z₁₁) * (16 - 15 * q a / μ)) =
        (q a ^ (-16 : ℝ) / Z₁₁) * (15 * q a / μ - 16) := by ring
    _ ≤ (q a ^ (-16 : ℝ) / Z₁₁) * (15 * q a / q a₀ - 16) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 15 * q a / μ = 15 * (q a / μ) := by ring
      have h2q0 : 15 * q a / q a₀ = 15 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-16 : ℝ) / Z₁₁) * (15 * x - 16) := by rw [hfactor]
    _ ≤ x ^ (-16 : ℝ) * (15 * x - 16) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (15 / 16) ^ 31 := rpow_neg_sixteen_mul_le hx

lemma neg_sixteen_constant_le_17_125 : (15 / 16 : ℝ) ^ 31 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_sixteen_le_sixteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 16 q a|) ≤ sixteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * sixteenPos - 1 = sixteenCap := by
    dsimp [sixteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 16 q a) ht hcard (sum_menuCoeff ht hq)
    (P := sixteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_sixteen_le_sixteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_sixteen_le ht hq ha₀ hmin ha).trans
      neg_sixteen_constant_le_17_125)
    one_le_sixteenPos one_add_negSixteen_le_sixteenPos

lemma menuMeanBound_fin_three_sixteen_sixteenCap :
    MenuMeanBound (Fin 3) 3 16 sixteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_sixteen_le_sixteenCap ht hcard hq

lemma universalMenuBound_three_sixteen_sixteenCap :
    UniversalMenuBound 3 16 sixteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_sixteen_le_sixteenCap ht hcard hq

lemma sharpMenuConstant_three_sixteen_le_sixteenCap :
    sharpMenuConstant 3 16 ≤ sixteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_sixteen_sixteenCap

noncomputable def sixteenRationalWitnessValue : ℝ := fSixteen maximizerUpperSixteen

lemma sum_abs_menuCoeff_sixteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 16
      (witnessQ maximizerUpperSixteen) a|) = sixteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_sixteen_twoLevel_of_six_fifths_le
    (by norm_num [maximizerUpperSixteen] : 7 / 6 ≤ maximizerUpperSixteen)]
  rfl

lemma sixteenRationalWitnessValue_le_sharpMenuConstant :
    sixteenRationalWitnessValue ≤ sharpMenuConstant 3 16 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 16) (c := sixteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperSixteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperSixteen]) i)
    sum_abs_menuCoeff_sixteen_twoLevel_maximizerUpper

lemma sixteenWitnessValue_le_sixteenRationalWitnessValue :
    sixteenWitnessValue ≤ sixteenRationalWitnessValue := by
  norm_num [sixteenWitnessValue, maximumLowerSixteen, sixteenRationalWitnessValue,
    fSixteen, fSixteenNum, fSixteenDen, maximizerUpperSixteen]

lemma sixteenWitnessValue_le_sharpMenuConstant :
    sixteenWitnessValue ≤ sharpMenuConstant 3 16 :=
  sixteenWitnessValue_le_sixteenRationalWitnessValue.trans
    sixteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_sixteen_bracket_sixteenCap :
    sixteenWitnessValue ≤ sharpMenuConstant 3 16 ∧
      sharpMenuConstant 3 16 ≤ sixteenCap :=
  ⟨sixteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_sixteen_le_sixteenCap⟩

lemma sixteenCap_bracket_width :
    sixteenCap - sixteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [sixteenCap, sixteenWitnessValue, maximumUpperSixteen, maximumLowerSixteen]

lemma sixteenCap_eq_explicit : sixteenCap = 1326978267481830 / 1000000000000000 := by
  rfl

lemma sixteenPos_eq_explicit : sixteenPos = 2326978267481830 / 2000000000000000 := by
  norm_num [sixteenPos, sixteenCap, maximumUpperSixteen]

lemma sixteenCap_lt_four_thirds : sixteenCap < 4 / 3 := by
  norm_num [sixteenCap, maximumUpperSixteen]

lemma sharpMenuConstant_three_sixteen_lt_four_thirds :
    sharpMenuConstant 3 16 < 4 / 3 :=
  sharpMenuConstant_three_sixteen_le_sixteenCap.trans_lt sixteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_sixteen_explicit :
    MenuMeanBound (Fin 3) 3 16 (1326978267481830 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_sixteen_le_sixteenCap (A := Fin 3) ht hcard hq
  norm_num [sixteenCap, maximumUpperSixteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_sixteen_bracket_explicit :
    (1326978267481829 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 16 ∧
      sharpMenuConstant 3 16 ≤ 1326978267481830 / 1000000000000000 := by
  simpa only [sixteenWitnessValue, sixteenCap, maximumLowerSixteen, maximumUpperSixteen] using
    sharpMenuConstant_three_sixteen_bracket_sixteenCap

end SafeAgents.Rough.Cap4.ThreeActionSixteenM10

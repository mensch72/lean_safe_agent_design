import Trial.Rules.RoughCapThreeSeventeen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent eighteen: exact two-level scalar classification

The exponent-eighteen maximizer lies in `[8/7, 3/2)`, so the classified domain is
`[8/7, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionEighteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fEighteenNum (r : ℝ) : ℝ :=
  r ^ 35 + 70 * r ^ 18 - 70 * r ^ 17 - 4

noncomputable def fEighteenDen (r : ℝ) : ℝ := (r ^ 18 + 2) * (r ^ 17 + 2)

noncomputable def fEighteen (r : ℝ) : ℝ := fEighteenNum r / fEighteenDen r

noncomputable def critEighteen (r : ℝ) : ℝ :=
  289 * r ^ 36 - 324 * r ^ 35 - 140 * r ^ 18 - 1296 * r + 1156

noncomputable def critEighteenDeriv (r : ℝ) : ℝ :=
  10404 * r ^ 35 - 11340 * r ^ 34 - 2520 * r ^ 17 - 1296

noncomputable def capNormEighteen (t : ℝ) : ℝ :=
  18 / (1 + 2 * t ^ 18) - 17 / (1 + 2 * t ^ 17)

lemma menuCoeff_eighteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 18 (witnessQ r) a =
      if a = 0 then
        r ^ 17 * (r ^ 18 + 36 * r - 34) / ((r ^ 18 + 2) * (r ^ 17 + 2))
      else
        (-17 * r ^ 18 + 18 * r ^ 17 + 2) / ((r ^ 18 + 2) * (r ^ 17 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critEighteenDeriv_pos_of_eight_sevenths_le {r : ℝ} (hr : 8 / 7 ≤ r) :
    0 < critEighteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h17 : (9 : ℝ) ≤ r ^ 17 :=
    (by norm_num : (9 : ℝ) ≤ (8 / 7 : ℝ) ^ 17).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) hr 17)
  have hlin : (500 : ℝ) ≤ 10404 * r - 11340 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 34)
  have hr34 : (9 : ℝ) * r ^ 17 ≤ r ^ 34 := by
    calc
      (9 : ℝ) * r ^ 17 ≤ r ^ 17 * r ^ 17 :=
        mul_le_mul_of_nonneg_right h17 (by positivity)
      _ = r ^ 34 := by ring
  have hrem : 2520 * r ^ 17 + 1296 < (500 : ℝ) * r ^ 34 := by
    have h1296 : (1296 : ℝ) ≤ 144 * r ^ 17 := by nlinarith [h17]
    have hr17pos : 0 < r ^ 17 := by positivity
    calc
      2520 * r ^ 17 + 1296 ≤ 2520 * r ^ 17 + 144 * r ^ 17 := by linarith
      _ = 2664 * r ^ 17 := by ring
      _ < 4500 * r ^ 17 := by nlinarith
      _ = (500 : ℝ) * (9 * r ^ 17) := by ring
      _ ≤ (500 : ℝ) * r ^ 34 :=
        mul_le_mul_of_nonneg_left hr34 (by norm_num)
  have hidentity : (10404 * r - 11340) * r ^ 34 =
      10404 * r ^ 35 - 11340 * r ^ 34 := by ring
  unfold critEighteenDeriv
  linarith


lemma eighteen_negative_numerator_neg {r : ℝ} (hr : 8 / 7 ≤ r) :
    -17 * r ^ 18 + 18 * r ^ 17 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h17 : (9 : ℝ) ≤ r ^ 17 :=
    (by norm_num : (9 : ℝ) ≤ (8 / 7 : ℝ) ^ 17).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 7) hr 17)
  have hlin : (4 / 3 : ℝ) ≤ 17 * r - 18 := by linarith
  have hprod : (9 : ℝ) * (4 / 3) ≤ r ^ 17 * (17 * r - 18) :=
    mul_le_mul h17 hlin (by norm_num) (by positivity)
  have hfactor : -17 * r ^ 18 + 18 * r ^ 17 + 2 =
      2 - r ^ 17 * (17 * r - 18) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fEighteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fEighteenDen r := by
  unfold fEighteenDen
  positivity

lemma fEighteen_inv_eq_capNormEighteen {t : ℝ} (ht : 0 < t) :
    fEighteen (1 / t) = 2 * capNormEighteen t - 1 := by
  unfold fEighteen fEighteenNum fEighteenDen capNormEighteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 8/7`, the exponent-eighteen absolute coefficient sum is `fEighteen`. -/
lemma sum_abs_menuCoeff_eighteen_twoLevel_of_eight_sevenths_le {r : ℝ}
    (hr : 8 / 7 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 18
      (witnessQ r) a|) = fEighteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 18 + 2) * (r ^ 17 + 2) := by positivity
  have hc0num : 0 < r ^ 17 * (r ^ 18 + 36 * r - 34) := by
    apply mul_pos (pow_pos hrpos 17)
    nlinarith [pow_pos hrpos 18]
  have hc0 : 0 < r ^ 17 * (r ^ 18 + 36 * r - 34) /
      ((r ^ 18 + 2) * (r ^ 17 + 2)) := div_pos hc0num hD
  have hcrnum : -17 * r ^ 18 + 18 * r ^ 17 + 2 < 0 :=
    eighteen_negative_numerator_neg hr
  have hcr : (-(17 * r ^ 18) + 18 * r ^ 17 + 2) /
      ((r ^ 18 + 2) * (r ^ 17 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_eighteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fEighteen fEighteenNum fEighteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fEighteenNum (r : ℝ) :
    HasDerivAt fEighteenNum (35 * r ^ 34 + 1260 * r ^ 17 - 1190 * r ^ 16) r := by
  unfold fEighteenNum
  convert (((hasDerivAt_pow 35 r).add ((hasDerivAt_pow 18 r).const_mul (70 : ℝ))).sub
    ((hasDerivAt_pow 17 r).const_mul (70 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fEighteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fEighteen
      (-4 * r ^ 16 * critEighteen r / ((r ^ 18 + 2) ^ 2 * (r ^ 17 + 2) ^ 2)) r := by
  have hN : HasDerivAt fEighteenNum (35 * r ^ 34 + 1260 * r ^ 17 - 1190 * r ^ 16) r :=
    hasDerivAt_fEighteenNum r
  have hD : HasDerivAt fEighteenDen
      ((18 * r ^ 17) * (r ^ 17 + 2) + (r ^ 18 + 2) * (17 * r ^ 16)) r := by
    unfold fEighteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 18 + 2) (18 * r ^ 17) r := by
      simpa using (hasDerivAt_pow 18 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 17 + 2) (17 * r ^ 16) r := by
      simpa using (hasDerivAt_pow 17 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fEighteenDen r ≠ 0 := (fEighteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fEighteen
  refine h.congr_deriv ?_
  unfold critEighteen fEighteenNum fEighteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critEighteen (r : ℝ) :
    HasDerivAt critEighteen (critEighteenDeriv r) r := by
  unfold critEighteen critEighteenDeriv
  convert (((((hasDerivAt_pow 36 r).const_mul (289 : ℝ)).sub
    ((hasDerivAt_pow 35 r).const_mul (324 : ℝ))).sub
    ((hasDerivAt_pow 18 r).const_mul (140 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1296 : ℝ))) |>.add_const 1156 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critEighteen : StrictMonoOn critEighteen (Set.Ici (8 / 7 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (8 / 7 : ℝ))
  · intro r _
    exact (hasDerivAt_critEighteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critEighteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 8 / 7 ≤ r := interior_subset hr
    exact critEighteenDeriv_pos_of_eight_sevenths_le hr'


noncomputable def maximizerLowerEighteen : ℝ := 1163852982083889640 / 1000000000000000000
noncomputable def maximizerUpperEighteen : ℝ := 1163852982083889641 / 1000000000000000000

lemma maximizerEighteen_interval_width :
    maximizerUpperEighteen - maximizerLowerEighteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperEighteen, maximizerLowerEighteen]

lemma critEighteen_lower_neg : critEighteen maximizerLowerEighteen < 0 := by
  norm_num [critEighteen, maximizerLowerEighteen]

lemma critEighteen_upper_pos : 0 < critEighteen maximizerUpperEighteen := by
  norm_num [critEighteen, maximizerUpperEighteen]

lemma exists_critEighteen_root :
    ∃ r ∈ Ioo maximizerLowerEighteen maximizerUpperEighteen, critEighteen r = 0 := by
  have hcont : ContinuousOn critEighteen
      (Icc maximizerLowerEighteen maximizerUpperEighteen) := by
    unfold critEighteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critEighteen maximizerLowerEighteen)
      (critEighteen maximizerUpperEighteen) := by
    constructor
    · exact critEighteen_lower_neg.le
    · exact critEighteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerEighteen, maximizerUpperEighteen] :
      maximizerLowerEighteen ≤ maximizerUpperEighteen) hcont hzero
  have hrlow : r ≠ maximizerLowerEighteen := by
    intro h
    subst r
    exact (ne_of_lt critEighteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperEighteen := by
    intro h
    subst r
    exact (ne_of_gt critEighteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critEighteen_neg_of_lt_root {r r₀ : ℝ} (hr : 8 / 7 ≤ r) (hr₀ : 8 / 7 ≤ r₀)
    (h : r < r₀) (hroot : critEighteen r₀ = 0) : critEighteen r < 0 := by
  have hlt := strictMonoOn_critEighteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critEighteen_pos_of_root_lt {r r₀ : ℝ} (hr : 8 / 7 ≤ r) (hr₀ : 8 / 7 ≤ r₀)
    (h : r₀ < r) (hroot : critEighteen r₀ = 0) : 0 < critEighteen r := by
  have hlt := strictMonoOn_critEighteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fEighteen_Ici : ContinuousOn fEighteen (Set.Ici (8 / 7 : ℝ)) := by
  intro r hr
  change 8 / 7 ≤ r at hr
  exact (hasDerivAt_fEighteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fEighteen_pos_of_lt_root {r r₀ : ℝ} (hr : 8 / 7 ≤ r) (hr₀ : 8 / 7 ≤ r₀)
    (h : r < r₀) (hroot : critEighteen r₀ = 0) : 0 < deriv fEighteen r := by
  rw [(hasDerivAt_fEighteen (by linarith : 0 < r)).deriv]
  have hcrit := critEighteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 16 * critEighteen r := by
    have hpos : 0 < (4 * r ^ 16) * (-critEighteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fEighteen_neg_of_root_lt {r r₀ : ℝ} (hr : 8 / 7 ≤ r) (hr₀ : 8 / 7 ≤ r₀)
    (h : r₀ < r) (hroot : critEighteen r₀ = 0) : deriv fEighteen r < 0 := by
  rw [(hasDerivAt_fEighteen (by linarith : 0 < r)).deriv]
  have hcrit := critEighteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 16 * critEighteen r < 0 := by
    have hpos : 0 < (4 * r ^ 16) * critEighteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelEighteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerEighteen maximizerUpperEighteen,
      critEighteen r₀ = 0 ∧
      IsMaxOn fEighteen (Set.Ici (8 / 7 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (8 / 7 : ℝ), r ≠ r₀ → fEighteen r < fEighteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEighteen_root
  have hr₀2 : 8 / 7 ≤ r₀ := by
    have hlow : 8 / 7 ≤ maximizerLowerEighteen := by
      norm_num [maximizerLowerEighteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fEighteen (Icc (8 / 7 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (8 / 7 : ℝ) r₀)
    · exact continuousOn_fEighteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fEighteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fEighteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fEighteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 8 / 7 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fEighteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (8 / 7 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueEighteenNum (r : ℝ) : ℝ :=
  35 * r ^ 18 + 1260 * r - 1190

noncomputable def criticalValueEighteenDen (r : ℝ) : ℝ :=
  35 * r ^ 18 + 36 * r + 34

noncomputable def criticalValueEighteen (r : ℝ) : ℝ :=
  criticalValueEighteenNum r / criticalValueEighteenDen r

lemma criticalValueEighteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueEighteenDen r := by
  unfold criticalValueEighteenDen
  positivity

lemma fEighteen_eq_criticalValueEighteen_of_critEighteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critEighteen r = 0) : fEighteen r = criticalValueEighteen r := by
  have hD : 0 < fEighteenDen r := fEighteenDen_pos hr
  have hB : 0 < criticalValueEighteenDen r := criticalValueEighteenDen_pos hr.le
  change fEighteenNum r / fEighteenDen r = criticalValueEighteenNum r / criticalValueEighteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fEighteenNum r * criticalValueEighteenDen r -
      criticalValueEighteenNum r * fEighteenDen r = 4 * critEighteen r := by
    unfold fEighteenNum fEighteenDen criticalValueEighteenNum criticalValueEighteenDen critEighteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueEighteenNum (r : ℝ) :
    HasDerivAt criticalValueEighteenNum (630 * r ^ 17 + 1260) r := by
  unfold criticalValueEighteenNum
  convert (((hasDerivAt_pow 18 r).const_mul (35 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1260 : ℝ))) |>.sub_const 1190 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueEighteenDen (r : ℝ) :
    HasDerivAt criticalValueEighteenDen (630 * r ^ 17 + 36) r := by
  unfold criticalValueEighteenDen
  convert (((hasDerivAt_pow 18 r).const_mul (35 : ℝ)).add
    ((hasDerivAt_id r).const_mul (36 : ℝ))) |>.add_const 34 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueEighteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueEighteen
      (42840 * (-17 * r ^ 18 + 18 * r ^ 17 + 2) / (criticalValueEighteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueEighteenNum (630 * r ^ 17 + 1260) r :=
    hasDerivAt_criticalValueEighteenNum r
  have hD : HasDerivAt criticalValueEighteenDen (630 * r ^ 17 + 36) r :=
    hasDerivAt_criticalValueEighteenDen r
  have hne : criticalValueEighteenDen r ≠ 0 := (criticalValueEighteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueEighteen
  refine h.congr_deriv ?_
  have hB : 0 < 35 * r ^ 18 + 36 * r + 34 := by positivity
  unfold criticalValueEighteenNum criticalValueEighteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueEighteen :
    StrictAntiOn criticalValueEighteen (Set.Ici (8 / 7 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (8 / 7 : ℝ))
  · intro r hr
    change 8 / 7 ≤ r at hr
    exact (hasDerivAt_criticalValueEighteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 8 / 7 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueEighteen hr0).deriv]
    have hnum : 42840 * (-17 * r ^ 18 + 18 * r ^ 17 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (eighteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueEighteenDen_pos hr0))


noncomputable def maximumLowerEighteen : ℝ := 1327053848603392 / 1000000000000000
noncomputable def maximumUpperEighteen : ℝ := 1327053848603393 / 1000000000000000
noncomputable def eighteenWitnessValue : ℝ := maximumLowerEighteen
noncomputable def eighteenCap : ℝ := maximumUpperEighteen
noncomputable def eighteenPos : ℝ := (eighteenCap + 1) / 2

lemma maximumLowerEighteen_le_criticalValueEighteen_upper :
    maximumLowerEighteen ≤ criticalValueEighteen maximizerUpperEighteen := by
  norm_num [maximumLowerEighteen, criticalValueEighteen, criticalValueEighteenNum,
    criticalValueEighteenDen, maximizerUpperEighteen]

lemma criticalValueEighteen_lower_le_maximumUpperEighteen :
    criticalValueEighteen maximizerLowerEighteen ≤ maximumUpperEighteen := by
  norm_num [maximumUpperEighteen, criticalValueEighteen, criticalValueEighteenNum,
    criticalValueEighteenDen, maximizerLowerEighteen]

lemma fEighteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerEighteen maximizerUpperEighteen)
    (hroot : critEighteen r₀ = 0) :
    maximumLowerEighteen ≤ fEighteen r₀ ∧ fEighteen r₀ ≤ maximumUpperEighteen := by
  have hLdom : 8 / 7 ≤ maximizerLowerEighteen := by
    norm_num [maximizerLowerEighteen]
  have hUdom : 8 / 7 ≤ maximizerUpperEighteen := by
    norm_num [maximizerUpperEighteen]
  have hrdom : 8 / 7 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fEighteen_eq_criticalValueEighteen_of_critEighteen_eq_zero hrpos hroot
  have hlower : criticalValueEighteen maximizerUpperEighteen ≤ fEighteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueEighteen hrdom hUdom hr₀.2).le
  have hupper : fEighteen r₀ ≤ criticalValueEighteen maximizerLowerEighteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueEighteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerEighteen_le_criticalValueEighteen_upper.trans hlower,
    hupper.trans criticalValueEighteen_lower_le_maximumUpperEighteen⟩

theorem exists_twoLevelEighteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerEighteen maximizerUpperEighteen,
      critEighteen r₀ = 0 ∧
      IsMaxOn fEighteen (Set.Ici (8 / 7 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (8 / 7 : ℝ), r ≠ r₀ → fEighteen r < fEighteen r₀) ∧
      maximumLowerEighteen ≤ fEighteen r₀ ∧ fEighteen r₀ ≤ maximumUpperEighteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelEighteen_unique_maximizer
  have hbounds := fEighteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumEighteen_value_width :
    maximumUpperEighteen - maximumLowerEighteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperEighteen, maximumLowerEighteen]

lemma fEighteen_le_sharpMenuConstant {r : ℝ} (hr : 8 / 7 ≤ r) :
    fEighteen r ≤ sharpMenuConstant 3 18 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 18) (c := fEighteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_eighteen_twoLevel_of_eight_sevenths_le hr)

lemma maximumLowerEighteen_le_sharpMenuConstant :
    maximumLowerEighteen ≤ sharpMenuConstant 3 18 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critEighteen_root
  have hLdom : 8 / 7 ≤ maximizerLowerEighteen := by
    norm_num [maximizerLowerEighteen]
  have hrdom : 8 / 7 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fEighteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fEighteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionEighteenM10

namespace SafeAgents.Rough.Cap4.ThreeActionEighteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `7/8` is nonnegative. -/
lemma capNormEighteen_le_complementCap {t : ℝ} (ht : 7 / 8 ≤ t) :
    capNormEighteen t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₈ : 0 < 1 + 2 * t ^ 18 := by positivity
  have h₁₇ : 0 < 1 + 2 * t ^ 17 := by positivity
  have hg : capNormEighteen t =
      (1 + 36 * t ^ 17 - 34 * t ^ 18) /
        ((1 + 2 * t ^ 18) * (1 + 2 * t ^ 17)) := by
    unfold capNormEighteen
    field_simp [h₁₈.ne', h₁₇.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₈ h₁₇)]
  have hu : 0 ≤ t - 7 / 8 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 18) * (1 + 2 * t ^ 17)) -
        (1 + 36 * t ^ 17 - 34 * t ^ 18) =
        (1163/250 : ℝ) * (t - 7 / 8) ^ 35 +
        (56987/400 : ℝ) * (t - 7 / 8) ^ 34 +
        (6781453/3200 : ℝ) * (t - 7 / 8) ^ 33 +
        (522171881/25600 : ℝ) * (t - 7 / 8) ^ 32 +
        (3655203167/25600 : ℝ) * (t - 7 / 8) ^ 31 +
        (793179087239/1024000 : ℝ) * (t - 7 / 8) ^ 30 +
        (5552253610673/1638400 : ℝ) * (t - 7 / 8) ^ 29 +
        (161015354709517/13107200 : ℝ) * (t - 7 / 8) ^ 28 +
        (7889752380766333/209715200 : ℝ) * (t - 7 / 8) ^ 27 +
        (165684799996092993/1677721600 : ℝ) * (t - 7 / 8) ^ 26 +
        (15077316799644462363/67108864000 : ℝ) * (t - 7 / 8) ^ 25 +
        (9594656145228294231/21474836480 : ℝ) * (t - 7 / 8) ^ 24 +
        (67162593016598059617/85899345920 : ℝ) * (t - 7 / 8) ^ 23 +
        (831782882744022122949/687194767360 : ℝ) * (t - 7 / 8) ^ 22 +
        (9149611710184243352439/5497558138880 : ℝ) * (t - 7 / 8) ^ 21 +
        (448330973799027924269511/219902325555200 : ℝ) * (t - 7 / 8) ^ 20 +
        (3138316816593195469886577/1407374883553280 : ℝ) * (t - 7 / 8) ^ 19 +
        (613817858176176176777929181/281474976710656000 : ℝ) * (t - 7 / 8) ^ 18 +
        (4296726148164466786371955979/2251799813685248000 : ℝ) * (t - 7 / 8) ^ 17 +
        (26911134334636376878569551119/18014398509481984000 : ℝ) * (t - 7 / 8) ^ 16 +
        (7535216501829074423362320337/7205759403792793600 : ℝ) * (t - 7 / 8) ^ 15 +
        (37678365220477386384316913429/57646075230342348800 : ℝ) * (t - 7 / 8) ^ 14 +
        (839395763797375285638578309099/2305843009213693952000 : ℝ) * (t - 7 / 8) ^ 13 +
        (3323671110891646839944124594271/18446744073709551616000 : ℝ) * (t - 7 / 8) ^ 12 +
        (23319204209258536702193583737497/295147905179352825856000 : ℝ) * (t - 7 / 8) ^ 11 +
        (72262897391362864835538534513869/2361183241434822606848000 : ℝ) * (t - 7 / 8) ^ 10 +
        (39486791306526985863190195420743/3777893186295716170956800 : ℝ) * (t - 7 / 8) ^ 9 +
        (475671707391781709618783365835751/151115727451828646838272000 : ℝ) * (t - 7 / 8) ^ 8 +
        (506385284263566545630074485025767/604462909807314587353088000 : ℝ) * (t - 7 / 8) ^ 7 +
        (952710909390902039324832958123107/4835703278458516698824704000 : ℝ) * (t - 7 / 8) ^ 6 +
        (1562091040093638966479603452324593/38685626227668133590597632000 : ℝ) * (t - 7 / 8) ^ 5 +
        (426935849741336136252739054658697/61897001964269013744956211200 : ℝ) * (t - 7 / 8) ^ 4 +
        (17687481850678022341872431494414011/19807040628566084398385987584000 : ℝ) * (t - 7 / 8) ^ 3 +
        (11410834487021856193416339589650039/158456325028528675187087900672000 : ℝ) * (t - 7 / 8) ^ 2 +
        (2154413157783287728008956592765489/1267650600228229401496703205376000 : ℝ) * (t - 7 / 8) ^ 1 +
        (114786939528986379705336837907773/10141204801825835211973625643008000 : ℝ) * (t - 7 / 8) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 18) * (1 + 2 * t ^ 17)) -
      (1 + 36 * t ^ 17 - 34 * t ^ 18) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_eighteenPos : 1 ≤ eighteenPos := by
  norm_num [eighteenPos, eighteenCap, maximumUpperEighteen]

lemma complementCap_le_eighteenPos : 1163 / 1000 ≤ eighteenPos := by
  norm_num [eighteenPos, eighteenCap, maximumUpperEighteen]

lemma one_add_negEighteen_le_eighteenPos : 1 + 17 / 125 ≤ eighteenPos := by
  norm_num [eighteenPos, eighteenCap, maximumUpperEighteen]

lemma capNormEighteen_le_eighteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormEighteen t ≤ eighteenPos := by
  by_cases hsmall : t ≤ 7 / 8
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormEighteen 0 = 1 := by norm_num [capNormEighteen]
      rw [h0]
      exact one_le_eighteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelEighteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (8 / 7 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fEighteen (1 / t) ≤ fEighteen r₀ := hmax hmem
      rw [fEighteen_inv_eq_capNormEighteen htpos] at hle
      have hup' : fEighteen r₀ ≤ eighteenCap := by simpa [eighteenCap] using hup
      dsimp [eighteenPos]
      linarith
  · have hlarge : 7 / 8 ≤ t := le_of_not_ge hsmall
    exact (capNormEighteen_le_complementCap hlarge).trans complementCap_le_eighteenPos


lemma power_mean_eighteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 17 + v ^ 17) ^ 18 ≤ 2 * (u ^ 18 + v ^ 18) ^ 17 := by
  have hfactor : 2 * (u ^ 18 + v ^ 18) ^ 17 - (u ^ 17 + v ^ 17) ^ 18 =
      (u - v) ^ 2 * (
        1 * u ^ 304 * v ^ 0 +
        2 * u ^ 303 * v ^ 1 +
        3 * u ^ 302 * v ^ 2 +
        4 * u ^ 301 * v ^ 3 +
        5 * u ^ 300 * v ^ 4 +
        6 * u ^ 299 * v ^ 5 +
        7 * u ^ 298 * v ^ 6 +
        8 * u ^ 297 * v ^ 7 +
        9 * u ^ 296 * v ^ 8 +
        10 * u ^ 295 * v ^ 9 +
        11 * u ^ 294 * v ^ 10 +
        12 * u ^ 293 * v ^ 11 +
        13 * u ^ 292 * v ^ 12 +
        14 * u ^ 291 * v ^ 13 +
        15 * u ^ 290 * v ^ 14 +
        16 * u ^ 289 * v ^ 15 +
        17 * u ^ 288 * v ^ 16 +
        17 * u ^ 286 * v ^ 18 +
        34 * u ^ 285 * v ^ 19 +
        51 * u ^ 284 * v ^ 20 +
        68 * u ^ 283 * v ^ 21 +
        85 * u ^ 282 * v ^ 22 +
        102 * u ^ 281 * v ^ 23 +
        119 * u ^ 280 * v ^ 24 +
        136 * u ^ 279 * v ^ 25 +
        153 * u ^ 278 * v ^ 26 +
        170 * u ^ 277 * v ^ 27 +
        187 * u ^ 276 * v ^ 28 +
        204 * u ^ 275 * v ^ 29 +
        221 * u ^ 274 * v ^ 30 +
        238 * u ^ 273 * v ^ 31 +
        255 * u ^ 272 * v ^ 32 +
        272 * u ^ 271 * v ^ 33 +
        136 * u ^ 270 * v ^ 34 +
        136 * u ^ 268 * v ^ 36 +
        272 * u ^ 267 * v ^ 37 +
        408 * u ^ 266 * v ^ 38 +
        544 * u ^ 265 * v ^ 39 +
        680 * u ^ 264 * v ^ 40 +
        816 * u ^ 263 * v ^ 41 +
        952 * u ^ 262 * v ^ 42 +
        1088 * u ^ 261 * v ^ 43 +
        1224 * u ^ 260 * v ^ 44 +
        1360 * u ^ 259 * v ^ 45 +
        1496 * u ^ 258 * v ^ 46 +
        1632 * u ^ 257 * v ^ 47 +
        1768 * u ^ 256 * v ^ 48 +
        1904 * u ^ 255 * v ^ 49 +
        2040 * u ^ 254 * v ^ 50 +
        1360 * u ^ 253 * v ^ 51 +
        680 * u ^ 252 * v ^ 52 +
        680 * u ^ 250 * v ^ 54 +
        1360 * u ^ 249 * v ^ 55 +
        2040 * u ^ 248 * v ^ 56 +
        2720 * u ^ 247 * v ^ 57 +
        3400 * u ^ 246 * v ^ 58 +
        4080 * u ^ 245 * v ^ 59 +
        4760 * u ^ 244 * v ^ 60 +
        5440 * u ^ 243 * v ^ 61 +
        6120 * u ^ 242 * v ^ 62 +
        6800 * u ^ 241 * v ^ 63 +
        7480 * u ^ 240 * v ^ 64 +
        8160 * u ^ 239 * v ^ 65 +
        8840 * u ^ 238 * v ^ 66 +
        9520 * u ^ 237 * v ^ 67 +
        7140 * u ^ 236 * v ^ 68 +
        4760 * u ^ 235 * v ^ 69 +
        2380 * u ^ 234 * v ^ 70 +
        2380 * u ^ 232 * v ^ 72 +
        4760 * u ^ 231 * v ^ 73 +
        7140 * u ^ 230 * v ^ 74 +
        9520 * u ^ 229 * v ^ 75 +
        11900 * u ^ 228 * v ^ 76 +
        14280 * u ^ 227 * v ^ 77 +
        16660 * u ^ 226 * v ^ 78 +
        19040 * u ^ 225 * v ^ 79 +
        21420 * u ^ 224 * v ^ 80 +
        23800 * u ^ 223 * v ^ 81 +
        26180 * u ^ 222 * v ^ 82 +
        28560 * u ^ 221 * v ^ 83 +
        30940 * u ^ 220 * v ^ 84 +
        24752 * u ^ 219 * v ^ 85 +
        18564 * u ^ 218 * v ^ 86 +
        12376 * u ^ 217 * v ^ 87 +
        6188 * u ^ 216 * v ^ 88 +
        6188 * u ^ 214 * v ^ 90 +
        12376 * u ^ 213 * v ^ 91 +
        18564 * u ^ 212 * v ^ 92 +
        24752 * u ^ 211 * v ^ 93 +
        30940 * u ^ 210 * v ^ 94 +
        37128 * u ^ 209 * v ^ 95 +
        43316 * u ^ 208 * v ^ 96 +
        49504 * u ^ 207 * v ^ 97 +
        55692 * u ^ 206 * v ^ 98 +
        61880 * u ^ 205 * v ^ 99 +
        68068 * u ^ 204 * v ^ 100 +
        74256 * u ^ 203 * v ^ 101 +
        61880 * u ^ 202 * v ^ 102 +
        49504 * u ^ 201 * v ^ 103 +
        37128 * u ^ 200 * v ^ 104 +
        24752 * u ^ 199 * v ^ 105 +
        12376 * u ^ 198 * v ^ 106 +
        12376 * u ^ 196 * v ^ 108 +
        24752 * u ^ 195 * v ^ 109 +
        37128 * u ^ 194 * v ^ 110 +
        49504 * u ^ 193 * v ^ 111 +
        61880 * u ^ 192 * v ^ 112 +
        74256 * u ^ 191 * v ^ 113 +
        86632 * u ^ 190 * v ^ 114 +
        99008 * u ^ 189 * v ^ 115 +
        111384 * u ^ 188 * v ^ 116 +
        123760 * u ^ 187 * v ^ 117 +
        136136 * u ^ 186 * v ^ 118 +
        116688 * u ^ 185 * v ^ 119 +
        97240 * u ^ 184 * v ^ 120 +
        77792 * u ^ 183 * v ^ 121 +
        58344 * u ^ 182 * v ^ 122 +
        38896 * u ^ 181 * v ^ 123 +
        19448 * u ^ 180 * v ^ 124 +
        19448 * u ^ 178 * v ^ 126 +
        38896 * u ^ 177 * v ^ 127 +
        58344 * u ^ 176 * v ^ 128 +
        77792 * u ^ 175 * v ^ 129 +
        97240 * u ^ 174 * v ^ 130 +
        116688 * u ^ 173 * v ^ 131 +
        136136 * u ^ 172 * v ^ 132 +
        155584 * u ^ 171 * v ^ 133 +
        175032 * u ^ 170 * v ^ 134 +
        194480 * u ^ 169 * v ^ 135 +
        170170 * u ^ 168 * v ^ 136 +
        145860 * u ^ 167 * v ^ 137 +
        121550 * u ^ 166 * v ^ 138 +
        97240 * u ^ 165 * v ^ 139 +
        72930 * u ^ 164 * v ^ 140 +
        48620 * u ^ 163 * v ^ 141 +
        24310 * u ^ 162 * v ^ 142 +
        24310 * u ^ 160 * v ^ 144 +
        48620 * u ^ 159 * v ^ 145 +
        72930 * u ^ 158 * v ^ 146 +
        97240 * u ^ 157 * v ^ 147 +
        121550 * u ^ 156 * v ^ 148 +
        145860 * u ^ 155 * v ^ 149 +
        170170 * u ^ 154 * v ^ 150 +
        194480 * u ^ 153 * v ^ 151 +
        218790 * u ^ 152 * v ^ 152 +
        194480 * u ^ 151 * v ^ 153 +
        170170 * u ^ 150 * v ^ 154 +
        145860 * u ^ 149 * v ^ 155 +
        121550 * u ^ 148 * v ^ 156 +
        97240 * u ^ 147 * v ^ 157 +
        72930 * u ^ 146 * v ^ 158 +
        48620 * u ^ 145 * v ^ 159 +
        24310 * u ^ 144 * v ^ 160 +
        24310 * u ^ 142 * v ^ 162 +
        48620 * u ^ 141 * v ^ 163 +
        72930 * u ^ 140 * v ^ 164 +
        97240 * u ^ 139 * v ^ 165 +
        121550 * u ^ 138 * v ^ 166 +
        145860 * u ^ 137 * v ^ 167 +
        170170 * u ^ 136 * v ^ 168 +
        194480 * u ^ 135 * v ^ 169 +
        175032 * u ^ 134 * v ^ 170 +
        155584 * u ^ 133 * v ^ 171 +
        136136 * u ^ 132 * v ^ 172 +
        116688 * u ^ 131 * v ^ 173 +
        97240 * u ^ 130 * v ^ 174 +
        77792 * u ^ 129 * v ^ 175 +
        58344 * u ^ 128 * v ^ 176 +
        38896 * u ^ 127 * v ^ 177 +
        19448 * u ^ 126 * v ^ 178 +
        19448 * u ^ 124 * v ^ 180 +
        38896 * u ^ 123 * v ^ 181 +
        58344 * u ^ 122 * v ^ 182 +
        77792 * u ^ 121 * v ^ 183 +
        97240 * u ^ 120 * v ^ 184 +
        116688 * u ^ 119 * v ^ 185 +
        136136 * u ^ 118 * v ^ 186 +
        123760 * u ^ 117 * v ^ 187 +
        111384 * u ^ 116 * v ^ 188 +
        99008 * u ^ 115 * v ^ 189 +
        86632 * u ^ 114 * v ^ 190 +
        74256 * u ^ 113 * v ^ 191 +
        61880 * u ^ 112 * v ^ 192 +
        49504 * u ^ 111 * v ^ 193 +
        37128 * u ^ 110 * v ^ 194 +
        24752 * u ^ 109 * v ^ 195 +
        12376 * u ^ 108 * v ^ 196 +
        12376 * u ^ 106 * v ^ 198 +
        24752 * u ^ 105 * v ^ 199 +
        37128 * u ^ 104 * v ^ 200 +
        49504 * u ^ 103 * v ^ 201 +
        61880 * u ^ 102 * v ^ 202 +
        74256 * u ^ 101 * v ^ 203 +
        68068 * u ^ 100 * v ^ 204 +
        61880 * u ^ 99 * v ^ 205 +
        55692 * u ^ 98 * v ^ 206 +
        49504 * u ^ 97 * v ^ 207 +
        43316 * u ^ 96 * v ^ 208 +
        37128 * u ^ 95 * v ^ 209 +
        30940 * u ^ 94 * v ^ 210 +
        24752 * u ^ 93 * v ^ 211 +
        18564 * u ^ 92 * v ^ 212 +
        12376 * u ^ 91 * v ^ 213 +
        6188 * u ^ 90 * v ^ 214 +
        6188 * u ^ 88 * v ^ 216 +
        12376 * u ^ 87 * v ^ 217 +
        18564 * u ^ 86 * v ^ 218 +
        24752 * u ^ 85 * v ^ 219 +
        30940 * u ^ 84 * v ^ 220 +
        28560 * u ^ 83 * v ^ 221 +
        26180 * u ^ 82 * v ^ 222 +
        23800 * u ^ 81 * v ^ 223 +
        21420 * u ^ 80 * v ^ 224 +
        19040 * u ^ 79 * v ^ 225 +
        16660 * u ^ 78 * v ^ 226 +
        14280 * u ^ 77 * v ^ 227 +
        11900 * u ^ 76 * v ^ 228 +
        9520 * u ^ 75 * v ^ 229 +
        7140 * u ^ 74 * v ^ 230 +
        4760 * u ^ 73 * v ^ 231 +
        2380 * u ^ 72 * v ^ 232 +
        2380 * u ^ 70 * v ^ 234 +
        4760 * u ^ 69 * v ^ 235 +
        7140 * u ^ 68 * v ^ 236 +
        9520 * u ^ 67 * v ^ 237 +
        8840 * u ^ 66 * v ^ 238 +
        8160 * u ^ 65 * v ^ 239 +
        7480 * u ^ 64 * v ^ 240 +
        6800 * u ^ 63 * v ^ 241 +
        6120 * u ^ 62 * v ^ 242 +
        5440 * u ^ 61 * v ^ 243 +
        4760 * u ^ 60 * v ^ 244 +
        4080 * u ^ 59 * v ^ 245 +
        3400 * u ^ 58 * v ^ 246 +
        2720 * u ^ 57 * v ^ 247 +
        2040 * u ^ 56 * v ^ 248 +
        1360 * u ^ 55 * v ^ 249 +
        680 * u ^ 54 * v ^ 250 +
        680 * u ^ 52 * v ^ 252 +
        1360 * u ^ 51 * v ^ 253 +
        2040 * u ^ 50 * v ^ 254 +
        1904 * u ^ 49 * v ^ 255 +
        1768 * u ^ 48 * v ^ 256 +
        1632 * u ^ 47 * v ^ 257 +
        1496 * u ^ 46 * v ^ 258 +
        1360 * u ^ 45 * v ^ 259 +
        1224 * u ^ 44 * v ^ 260 +
        1088 * u ^ 43 * v ^ 261 +
        952 * u ^ 42 * v ^ 262 +
        816 * u ^ 41 * v ^ 263 +
        680 * u ^ 40 * v ^ 264 +
        544 * u ^ 39 * v ^ 265 +
        408 * u ^ 38 * v ^ 266 +
        272 * u ^ 37 * v ^ 267 +
        136 * u ^ 36 * v ^ 268 +
        136 * u ^ 34 * v ^ 270 +
        272 * u ^ 33 * v ^ 271 +
        255 * u ^ 32 * v ^ 272 +
        238 * u ^ 31 * v ^ 273 +
        221 * u ^ 30 * v ^ 274 +
        204 * u ^ 29 * v ^ 275 +
        187 * u ^ 28 * v ^ 276 +
        170 * u ^ 27 * v ^ 277 +
        153 * u ^ 26 * v ^ 278 +
        136 * u ^ 25 * v ^ 279 +
        119 * u ^ 24 * v ^ 280 +
        102 * u ^ 23 * v ^ 281 +
        85 * u ^ 22 * v ^ 282 +
        68 * u ^ 21 * v ^ 283 +
        51 * u ^ 20 * v ^ 284 +
        34 * u ^ 19 * v ^ 285 +
        17 * u ^ 18 * v ^ 286 +
        17 * u ^ 16 * v ^ 288 +
        16 * u ^ 15 * v ^ 289 +
        15 * u ^ 14 * v ^ 290 +
        14 * u ^ 13 * v ^ 291 +
        13 * u ^ 12 * v ^ 292 +
        12 * u ^ 11 * v ^ 293 +
        11 * u ^ 10 * v ^ 294 +
        10 * u ^ 9 * v ^ 295 +
        9 * u ^ 8 * v ^ 296 +
        8 * u ^ 7 * v ^ 297 +
        7 * u ^ 6 * v ^ 298 +
        6 * u ^ 5 * v ^ 299 +
        5 * u ^ 4 * v ^ 300 +
        4 * u ^ 3 * v ^ 301 +
        3 * u ^ 2 * v ^ 302 +
        2 * u ^ 1 * v ^ 303 +
        1 * u ^ 0 * v ^ 304) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 18 + v ^ 18) ^ 17 - (u ^ 17 + v ^ 17) ^ 18 := by
    rw [hfactor]
    positivity
  linarith


variable {A : Type} [DecidableEq A]

lemma menuCoeff_eighteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 18 q a =
      18 / (∑ b ∈ t, (q a / q b) ^ 18) -
        17 / (∑ b ∈ t, (q a / q b) ^ 17) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-17 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-18 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 17 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 18 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-17 : ℝ) = ((q b) ^ 17)⁻¹ := by
    rw [show (-17 : ℝ) = -((17 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-18 : ℝ) = ((q b) ^ 18)⁻¹ := by
    rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 17) =
      q a ^ 17 * ∑ b ∈ t, q b ^ (-17 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 17) = ∑ b ∈ t, q a ^ 17 * ((q b) ^ 17)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 17 * ∑ b ∈ t, ((q b) ^ 17)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 17 * ∑ b ∈ t, q b ^ (-17 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 18) =
      q a ^ 18 * ∑ b ∈ t, q b ^ (-18 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 18) = ∑ b ∈ t, q a ^ 18 * ((q b) ^ 18)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 18 * ∑ b ∈ t, ((q b) ^ 18)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 18 * ∑ b ∈ t, q b ^ (-18 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-eighteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_eighteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 18 q a =
      18 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18) -
        17 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 17) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 17) =
          (q a / q a) ^ 17 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 17) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 18) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 18) =
          (q a / q a) ^ 18 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 18) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_eighteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-eighteen coefficient on at most three actions is at most
`eighteenPos`. -/
lemma menuCoeff_eighteen_le_eighteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 18 q a ≤ eighteenPos := by
  classical
  rw [menuCoeff_eighteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormEighteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 17) (c := eighteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_eighteen_two hu hv)
      (fun u hu => by simpa [capNormEighteen] using capNormEighteen_le_eighteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionEighteenM10

namespace SafeAgents.Rough.Cap4.ThreeActionEighteenM10

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_seventeen_div_sum_neg_eighteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-17 : ℝ)) / (∑ a ∈ t, q a ^ (-18 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-18 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-18 : ℝ) ≤ q a ^ (-17 : ℝ) := by
    intro a ha
    rw [show (-17 : ℝ) = 1 + (-18) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_eighteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 18 q a =
      (q a ^ (-18 : ℝ) / (∑ b ∈ t, q b ^ (-18 : ℝ))) *
        (18 - 17 * q a / ((∑ b ∈ t, q b ^ (-17 : ℝ)) /
          (∑ b ∈ t, q b ^ (-18 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-17 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-18 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-17 : ℝ) = q a * q a ^ (-18 : ℝ) := by
    rw [show (-17 : ℝ) = 1 + (-18) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 324/289`. -/
lemma rpow_neg_eighteen_mul_le {x : ℝ} (hx : 18 / 17 ≤ x) :
    x ^ (-18 : ℝ) * (17 * x - 18) ≤ (17 / 18) ^ 35 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-18 : ℝ) = (x ^ (18 : ℕ))⁻¹ := by
    rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (18 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (17 / 18 : ℝ) ^ 35 * x ^ 18 - (17 * x - 18) =
      ((289 * x - 324) ^ 2 * (
        (139288917338851014461418017489467720433 : ℝ) * x ^ 16 +
        (312315634725174592979234862744550459656 : ℝ) * x ^ 15 +
        (525208991267940665010062779563500080944 : ℝ) * x ^ 14 +
        (785087488677336911018502147998034723072 : ℝ) * x ^ 13 +
        (1100209110430178024091672560343266653440 : ℝ) * x ^ 12 +
        (1480142913962813895386997548309557352448 : ℝ) * x ^ 11 +
        (1935965472242019558672266689484472938496 : ℝ) * x ^ 10 +
        (2480485666856804100879147434079957417984 : ℝ) * x ^ 9 +
        (3128501818578910362527506019799807885312 : ℝ) * x ^ 8 +
        (3897095690963348548477170128470348922880 : ℝ) * x ^ 7 +
        (4805968526848918417568385584037482201088 : ℝ) * x ^ 6 +
        (5877824986595971943222989352229547278336 : ℝ) * x ^ 5 +
        (7138811661921059349727575303226889601024 : ℝ) * x ^ 4 +
        (8619017753120555020059696985743191703552 : ℝ) * x ^ 3 +
        (10353046534890236628148820403042983608320 : ℝ) * x ^ 2 +
        (12380667413349708576775890419694308425728 : ℝ) * x ^ 1 +
        (14747559712960682275277163588165279154176 : ℝ) * x ^ 0) /
        86007768245986699029416418046179908027154432) := by
    ring_nf
  have hnonneg : 0 ≤ (17 / 18 : ℝ) ^ 35 * x ^ 18 - (17 * x - 18) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_eighteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 18 q a ≤ (17 / 18) ^ 35 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-17 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-18 : ℝ)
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
    exact min_le_sum_neg_seventeen_div_sum_neg_eighteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-18 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 18 q a =
      (q a ^ (-18 : ℝ) / Z₁₁) * (18 - 17 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_eighteen_eq_ratio ht hq ha
  have hM : 0 ≤ (17 / 18 : ℝ) ^ 35 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 18 q a
  · linarith
  have hcneg : menuCoeff t 18 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-18 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 18 - 17 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-18 : ℝ) / Z₁₁) * (18 - 17 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (18 : ℝ) / 17 < q a / μ := by
    have h1 : 18 < (17 * q a) / μ := by linarith [hbracket]
    have h2 : 18 * μ < 17 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 18 / 17 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-18 : ℝ) = q a₀ ^ (-18 : ℝ) * x ^ (-18 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-18 : ℝ) / Z₁₁ ≤ x ^ (-18 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-18 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 17 * q a / q a₀ - 18 = 17 * x - 18 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-18 : ℝ) / Z₁₁) * (18 - 17 * q a / μ)) =
        (q a ^ (-18 : ℝ) / Z₁₁) * (17 * q a / μ - 18) := by ring
    _ ≤ (q a ^ (-18 : ℝ) / Z₁₁) * (17 * q a / q a₀ - 18) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 17 * q a / μ = 17 * (q a / μ) := by ring
      have h2q0 : 17 * q a / q a₀ = 17 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-18 : ℝ) / Z₁₁) * (17 * x - 18) := by rw [hfactor]
    _ ≤ x ^ (-18 : ℝ) * (17 * x - 18) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (17 / 18) ^ 35 := rpow_neg_eighteen_mul_le hx

lemma neg_eighteen_constant_le_17_125 : (17 / 18 : ℝ) ^ 35 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_eighteen_le_eighteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 18 q a|) ≤ eighteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * eighteenPos - 1 = eighteenCap := by
    dsimp [eighteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 18 q a) ht hcard (sum_menuCoeff ht hq)
    (P := eighteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_eighteen_le_eighteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_eighteen_le ht hq ha₀ hmin ha).trans
      neg_eighteen_constant_le_17_125)
    one_le_eighteenPos one_add_negEighteen_le_eighteenPos

lemma menuMeanBound_fin_three_eighteen_eighteenCap :
    MenuMeanBound (Fin 3) 3 18 eighteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eighteen_le_eighteenCap ht hcard hq

lemma universalMenuBound_three_eighteen_eighteenCap :
    UniversalMenuBound 3 18 eighteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_eighteen_le_eighteenCap ht hcard hq

lemma sharpMenuConstant_three_eighteen_le_eighteenCap :
    sharpMenuConstant 3 18 ≤ eighteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_eighteen_eighteenCap

noncomputable def eighteenRationalWitnessValue : ℝ := fEighteen maximizerUpperEighteen

lemma sum_abs_menuCoeff_eighteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 18
      (witnessQ maximizerUpperEighteen) a|) = eighteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_eighteen_twoLevel_of_eight_sevenths_le
    (by norm_num [maximizerUpperEighteen] : 8 / 7 ≤ maximizerUpperEighteen)]
  rfl

lemma eighteenRationalWitnessValue_le_sharpMenuConstant :
    eighteenRationalWitnessValue ≤ sharpMenuConstant 3 18 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 18) (c := eighteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperEighteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperEighteen]) i)
    sum_abs_menuCoeff_eighteen_twoLevel_maximizerUpper

lemma eighteenWitnessValue_le_eighteenRationalWitnessValue :
    eighteenWitnessValue ≤ eighteenRationalWitnessValue := by
  norm_num [eighteenWitnessValue, maximumLowerEighteen, eighteenRationalWitnessValue,
    fEighteen, fEighteenNum, fEighteenDen, maximizerUpperEighteen]

lemma eighteenWitnessValue_le_sharpMenuConstant :
    eighteenWitnessValue ≤ sharpMenuConstant 3 18 :=
  eighteenWitnessValue_le_eighteenRationalWitnessValue.trans
    eighteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_eighteen_bracket_eighteenCap :
    eighteenWitnessValue ≤ sharpMenuConstant 3 18 ∧
      sharpMenuConstant 3 18 ≤ eighteenCap :=
  ⟨eighteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_eighteen_le_eighteenCap⟩

lemma eighteenCap_bracket_width :
    eighteenCap - eighteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [eighteenCap, eighteenWitnessValue, maximumUpperEighteen, maximumLowerEighteen]

lemma eighteenCap_eq_explicit : eighteenCap = 1327053848603393 / 1000000000000000 := by
  rfl

lemma eighteenPos_eq_explicit : eighteenPos = 2327053848603393 / 2000000000000000 := by
  norm_num [eighteenPos, eighteenCap, maximumUpperEighteen]

lemma eighteenCap_lt_four_thirds : eighteenCap < 4 / 3 := by
  norm_num [eighteenCap, maximumUpperEighteen]

lemma sharpMenuConstant_three_eighteen_lt_four_thirds :
    sharpMenuConstant 3 18 < 4 / 3 :=
  sharpMenuConstant_three_eighteen_le_eighteenCap.trans_lt eighteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_eighteen_explicit :
    MenuMeanBound (Fin 3) 3 18 (1327053848603393 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_eighteen_le_eighteenCap (A := Fin 3) ht hcard hq
  norm_num [eighteenCap, maximumUpperEighteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_eighteen_bracket_explicit :
    (1327053848603392 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 18 ∧
      sharpMenuConstant 3 18 ≤ 1327053848603393 / 1000000000000000 := by
  simpa only [eighteenWitnessValue, eighteenCap, maximumLowerEighteen, maximumUpperEighteen] using
    sharpMenuConstant_three_eighteen_bracket_eighteenCap

end SafeAgents.Rough.Cap4.ThreeActionEighteenM10

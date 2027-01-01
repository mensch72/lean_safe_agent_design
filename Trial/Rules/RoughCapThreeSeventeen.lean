import Trial.Rules.RoughCapThreeSixteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent seventeen: exact two-level scalar classification

The exponent-seventeen maximizer lies in `[7/6, 3/2)`, so the classified domain is
`[7/6, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fSeventeenNum (r : ℝ) : ℝ :=
  r ^ 33 + 66 * r ^ 17 - 66 * r ^ 16 - 4

noncomputable def fSeventeenDen (r : ℝ) : ℝ := (r ^ 17 + 2) * (r ^ 16 + 2)

noncomputable def fSeventeen (r : ℝ) : ℝ := fSeventeenNum r / fSeventeenDen r

noncomputable def critSeventeen (r : ℝ) : ℝ :=
  256 * r ^ 34 - 289 * r ^ 33 - 132 * r ^ 17 - 1156 * r + 1024

noncomputable def critSeventeenDeriv (r : ℝ) : ℝ :=
  8704 * r ^ 33 - 9537 * r ^ 32 - 2244 * r ^ 16 - 1156

noncomputable def capNormSeventeen (t : ℝ) : ℝ :=
  17 / (1 + 2 * t ^ 17) - 16 / (1 + 2 * t ^ 16)

lemma menuCoeff_seventeen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 17 (witnessQ r) a =
      if a = 0 then
        r ^ 16 * (r ^ 17 + 34 * r - 32) / ((r ^ 17 + 2) * (r ^ 16 + 2))
      else
        (-16 * r ^ 17 + 17 * r ^ 16 + 2) / ((r ^ 17 + 2) * (r ^ 16 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critSeventeenDeriv_pos_of_seven_sixths_le {r : ℝ} (hr : 7 / 6 ≤ r) :
    0 < critSeventeenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h16 : (10 : ℝ) ≤ r ^ 16 :=
    (by norm_num : (10 : ℝ) ≤ (7 / 6 : ℝ) ^ 16).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 6) hr 16)
  have hlin : (1932 / 5 : ℝ) ≤ 8704 * r - 9537 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 32)
  have hr32 : (10 : ℝ) * r ^ 16 ≤ r ^ 32 := by
    calc
      (10 : ℝ) * r ^ 16 ≤ r ^ 16 * r ^ 16 :=
        mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = r ^ 32 := by ring
  have hrem : 2244 * r ^ 16 + 1156 < (1932 / 5 : ℝ) * r ^ 32 := by
    have h1156 : (1156 : ℝ) ≤ 116 * r ^ 16 := by nlinarith [h16]
    have hr16pos : 0 < r ^ 16 := by positivity
    calc
      2244 * r ^ 16 + 1156 ≤ 2244 * r ^ 16 + 116 * r ^ 16 := by linarith
      _ = 2360 * r ^ 16 := by ring
      _ < 3864 * r ^ 16 := by nlinarith
      _ = (1932 / 5 : ℝ) * (10 * r ^ 16) := by ring
      _ ≤ (1932 / 5 : ℝ) * r ^ 32 :=
        mul_le_mul_of_nonneg_left hr32 (by norm_num)
  have hidentity : (8704 * r - 9537) * r ^ 32 =
      8704 * r ^ 33 - 9537 * r ^ 32 := by ring
  unfold critSeventeenDeriv
  linarith

lemma seventeen_negative_numerator_neg {r : ℝ} (hr : 7 / 6 ≤ r) :
    -16 * r ^ 17 + 17 * r ^ 16 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h16 : (10 : ℝ) ≤ r ^ 16 :=
    (by norm_num : (10 : ℝ) ≤ (7 / 6 : ℝ) ^ 16).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 6) hr 16)
  have hlin : (3 / 2 : ℝ) ≤ 16 * r - 17 := by linarith
  have hprod : (10 : ℝ) * (3 / 2) ≤ r ^ 16 * (16 * r - 17) :=
    mul_le_mul h16 hlin (by norm_num) (by positivity)
  have hfactor : -16 * r ^ 17 + 17 * r ^ 16 + 2 =
      2 - r ^ 16 * (16 * r - 17) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith

lemma fSeventeenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fSeventeenDen r := by
  unfold fSeventeenDen
  positivity

lemma fSeventeen_inv_eq_capNormSeventeen {t : ℝ} (ht : 0 < t) :
    fSeventeen (1 / t) = 2 * capNormSeventeen t - 1 := by
  unfold fSeventeen fSeventeenNum fSeventeenDen capNormSeventeen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 7/6`, the exponent-seventeen absolute coefficient sum is `fSeventeen`. -/
lemma sum_abs_menuCoeff_seventeen_twoLevel_of_seven_sixths_le {r : ℝ}
    (hr : 7 / 6 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 17
      (witnessQ r) a|) = fSeventeen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 17 + 2) * (r ^ 16 + 2) := by positivity
  have hc0num : 0 < r ^ 16 * (r ^ 17 + 34 * r - 32) := by
    apply mul_pos (pow_pos hrpos 16)
    nlinarith [pow_pos hrpos 17]
  have hc0 : 0 < r ^ 16 * (r ^ 17 + 34 * r - 32) /
      ((r ^ 17 + 2) * (r ^ 16 + 2)) := div_pos hc0num hD
  have hcrnum : -16 * r ^ 17 + 17 * r ^ 16 + 2 < 0 :=
    seventeen_negative_numerator_neg hr
  have hcr : (-(16 * r ^ 17) + 17 * r ^ 16 + 2) /
      ((r ^ 17 + 2) * (r ^ 16 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_seventeen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fSeventeen fSeventeenNum fSeventeenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fSeventeenNum (r : ℝ) :
    HasDerivAt fSeventeenNum (33 * r ^ 32 + 1122 * r ^ 16 - 1056 * r ^ 15) r := by
  unfold fSeventeenNum
  convert (((hasDerivAt_pow 33 r).add ((hasDerivAt_pow 17 r).const_mul (66 : ℝ))).sub
    ((hasDerivAt_pow 16 r).const_mul (66 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fSeventeen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fSeventeen
      (-4 * r ^ 15 * critSeventeen r / ((r ^ 17 + 2) ^ 2 * (r ^ 16 + 2) ^ 2)) r := by
  have hN : HasDerivAt fSeventeenNum (33 * r ^ 32 + 1122 * r ^ 16 - 1056 * r ^ 15) r :=
    hasDerivAt_fSeventeenNum r
  have hD : HasDerivAt fSeventeenDen
      ((17 * r ^ 16) * (r ^ 16 + 2) + (r ^ 17 + 2) * (16 * r ^ 15)) r := by
    unfold fSeventeenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 17 + 2) (17 * r ^ 16) r := by
      simpa using (hasDerivAt_pow 17 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 16 + 2) (16 * r ^ 15) r := by
      simpa using (hasDerivAt_pow 16 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fSeventeenDen r ≠ 0 := (fSeventeenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fSeventeen
  refine h.congr_deriv ?_
  unfold critSeventeen fSeventeenNum fSeventeenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critSeventeen (r : ℝ) :
    HasDerivAt critSeventeen (critSeventeenDeriv r) r := by
  unfold critSeventeen critSeventeenDeriv
  convert (((((hasDerivAt_pow 34 r).const_mul (256 : ℝ)).sub
    ((hasDerivAt_pow 33 r).const_mul (289 : ℝ))).sub
    ((hasDerivAt_pow 17 r).const_mul (132 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1156 : ℝ))) |>.add_const 1024 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critSeventeen : StrictMonoOn critSeventeen (Set.Ici (7 / 6 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (7 / 6 : ℝ))
  · intro r _
    exact (hasDerivAt_critSeventeen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critSeventeen r).hasDerivWithinAt
  · intro r hr
    have hr' : 7 / 6 ≤ r := interior_subset hr
    exact critSeventeenDeriv_pos_of_seven_sixths_le hr'


noncomputable def maximizerLowerSeventeen : ℝ := 1174611709912500437 / 1000000000000000000
noncomputable def maximizerUpperSeventeen : ℝ := 1174611709912500438 / 1000000000000000000

lemma maximizerSeventeen_interval_width :
    maximizerUpperSeventeen - maximizerLowerSeventeen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperSeventeen, maximizerLowerSeventeen]

lemma critSeventeen_lower_neg : critSeventeen maximizerLowerSeventeen < 0 := by
  norm_num [critSeventeen, maximizerLowerSeventeen]

lemma critSeventeen_upper_pos : 0 < critSeventeen maximizerUpperSeventeen := by
  norm_num [critSeventeen, maximizerUpperSeventeen]

lemma exists_critSeventeen_root :
    ∃ r ∈ Ioo maximizerLowerSeventeen maximizerUpperSeventeen, critSeventeen r = 0 := by
  have hcont : ContinuousOn critSeventeen
      (Icc maximizerLowerSeventeen maximizerUpperSeventeen) := by
    unfold critSeventeen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSeventeen maximizerLowerSeventeen)
      (critSeventeen maximizerUpperSeventeen) := by
    constructor
    · exact critSeventeen_lower_neg.le
    · exact critSeventeen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerSeventeen, maximizerUpperSeventeen] :
      maximizerLowerSeventeen ≤ maximizerUpperSeventeen) hcont hzero
  have hrlow : r ≠ maximizerLowerSeventeen := by
    intro h
    subst r
    exact (ne_of_lt critSeventeen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperSeventeen := by
    intro h
    subst r
    exact (ne_of_gt critSeventeen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critSeventeen_neg_of_lt_root {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r < r₀) (hroot : critSeventeen r₀ = 0) : critSeventeen r < 0 := by
  have hlt := strictMonoOn_critSeventeen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critSeventeen_pos_of_root_lt {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r₀ < r) (hroot : critSeventeen r₀ = 0) : 0 < critSeventeen r := by
  have hlt := strictMonoOn_critSeventeen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fSeventeen_Ici : ContinuousOn fSeventeen (Set.Ici (7 / 6 : ℝ)) := by
  intro r hr
  change 7 / 6 ≤ r at hr
  exact (hasDerivAt_fSeventeen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fSeventeen_pos_of_lt_root {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r < r₀) (hroot : critSeventeen r₀ = 0) : 0 < deriv fSeventeen r := by
  rw [(hasDerivAt_fSeventeen (by linarith : 0 < r)).deriv]
  have hcrit := critSeventeen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 15 * critSeventeen r := by
    have hpos : 0 < (4 * r ^ 15) * (-critSeventeen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fSeventeen_neg_of_root_lt {r r₀ : ℝ} (hr : 7 / 6 ≤ r) (hr₀ : 7 / 6 ≤ r₀)
    (h : r₀ < r) (hroot : critSeventeen r₀ = 0) : deriv fSeventeen r < 0 := by
  rw [(hasDerivAt_fSeventeen (by linarith : 0 < r)).deriv]
  have hcrit := critSeventeen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 15 * critSeventeen r < 0 := by
    have hpos : 0 < (4 * r ^ 15) * critSeventeen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelSeventeen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerSeventeen maximizerUpperSeventeen,
      critSeventeen r₀ = 0 ∧
      IsMaxOn fSeventeen (Set.Ici (7 / 6 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (7 / 6 : ℝ), r ≠ r₀ → fSeventeen r < fSeventeen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSeventeen_root
  have hr₀2 : 7 / 6 ≤ r₀ := by
    have hlow : 7 / 6 ≤ maximizerLowerSeventeen := by
      norm_num [maximizerLowerSeventeen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fSeventeen (Icc (7 / 6 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (7 / 6 : ℝ) r₀)
    · exact continuousOn_fSeventeen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fSeventeen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fSeventeen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fSeventeen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 7 / 6 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fSeventeen_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueSeventeenNum (r : ℝ) : ℝ :=
  33 * r ^ 17 + 1122 * r - 1056

noncomputable def criticalValueSeventeenDen (r : ℝ) : ℝ :=
  33 * r ^ 17 + 34 * r + 32

noncomputable def criticalValueSeventeen (r : ℝ) : ℝ :=
  criticalValueSeventeenNum r / criticalValueSeventeenDen r

lemma criticalValueSeventeenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueSeventeenDen r := by
  unfold criticalValueSeventeenDen
  positivity

lemma fSeventeen_eq_criticalValueSeventeen_of_critSeventeen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSeventeen r = 0) : fSeventeen r = criticalValueSeventeen r := by
  have hD : 0 < fSeventeenDen r := fSeventeenDen_pos hr
  have hB : 0 < criticalValueSeventeenDen r := criticalValueSeventeenDen_pos hr.le
  change fSeventeenNum r / fSeventeenDen r = criticalValueSeventeenNum r / criticalValueSeventeenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fSeventeenNum r * criticalValueSeventeenDen r -
      criticalValueSeventeenNum r * fSeventeenDen r = 4 * critSeventeen r := by
    unfold fSeventeenNum fSeventeenDen criticalValueSeventeenNum criticalValueSeventeenDen critSeventeen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueSeventeenNum (r : ℝ) :
    HasDerivAt criticalValueSeventeenNum (561 * r ^ 16 + 1122) r := by
  unfold criticalValueSeventeenNum
  convert (((hasDerivAt_pow 17 r).const_mul (33 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1122 : ℝ))) |>.sub_const 1056 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSeventeenDen (r : ℝ) :
    HasDerivAt criticalValueSeventeenDen (561 * r ^ 16 + 34) r := by
  unfold criticalValueSeventeenDen
  convert (((hasDerivAt_pow 17 r).const_mul (33 : ℝ)).add
    ((hasDerivAt_id r).const_mul (34 : ℝ))) |>.add_const 32 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueSeventeen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueSeventeen
      (35904 * (-16 * r ^ 17 + 17 * r ^ 16 + 2) / (criticalValueSeventeenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueSeventeenNum (561 * r ^ 16 + 1122) r :=
    hasDerivAt_criticalValueSeventeenNum r
  have hD : HasDerivAt criticalValueSeventeenDen (561 * r ^ 16 + 34) r :=
    hasDerivAt_criticalValueSeventeenDen r
  have hne : criticalValueSeventeenDen r ≠ 0 := (criticalValueSeventeenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueSeventeen
  refine h.congr_deriv ?_
  have hB : 0 < 33 * r ^ 17 + 34 * r + 32 := by positivity
  unfold criticalValueSeventeenNum criticalValueSeventeenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueSeventeen :
    StrictAntiOn criticalValueSeventeen (Set.Ici (7 / 6 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (7 / 6 : ℝ))
  · intro r hr
    change 7 / 6 ≤ r at hr
    exact (hasDerivAt_criticalValueSeventeen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 7 / 6 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueSeventeen hr0).deriv]
    have hnum : 35904 * (-16 * r ^ 17 + 17 * r ^ 16 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (seventeen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueSeventeenDen_pos hr0))


noncomputable def maximumLowerSeventeen : ℝ := 1327019489181928 / 1000000000000000
noncomputable def maximumUpperSeventeen : ℝ := 1327019489181929 / 1000000000000000
noncomputable def seventeenWitnessValue : ℝ := maximumLowerSeventeen
noncomputable def seventeenCap : ℝ := maximumUpperSeventeen
noncomputable def seventeenPos : ℝ := (seventeenCap + 1) / 2

lemma maximumLowerSeventeen_le_criticalValueSeventeen_upper :
    maximumLowerSeventeen ≤ criticalValueSeventeen maximizerUpperSeventeen := by
  norm_num [maximumLowerSeventeen, criticalValueSeventeen, criticalValueSeventeenNum,
    criticalValueSeventeenDen, maximizerUpperSeventeen]

lemma criticalValueSeventeen_lower_le_maximumUpperSeventeen :
    criticalValueSeventeen maximizerLowerSeventeen ≤ maximumUpperSeventeen := by
  norm_num [maximumUpperSeventeen, criticalValueSeventeen, criticalValueSeventeenNum,
    criticalValueSeventeenDen, maximizerLowerSeventeen]

lemma fSeventeen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerSeventeen maximizerUpperSeventeen)
    (hroot : critSeventeen r₀ = 0) :
    maximumLowerSeventeen ≤ fSeventeen r₀ ∧ fSeventeen r₀ ≤ maximumUpperSeventeen := by
  have hLdom : 7 / 6 ≤ maximizerLowerSeventeen := by
    norm_num [maximizerLowerSeventeen]
  have hUdom : 7 / 6 ≤ maximizerUpperSeventeen := by
    norm_num [maximizerUpperSeventeen]
  have hrdom : 7 / 6 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fSeventeen_eq_criticalValueSeventeen_of_critSeventeen_eq_zero hrpos hroot
  have hlower : criticalValueSeventeen maximizerUpperSeventeen ≤ fSeventeen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueSeventeen hrdom hUdom hr₀.2).le
  have hupper : fSeventeen r₀ ≤ criticalValueSeventeen maximizerLowerSeventeen := by
    rw [hid]
    exact (strictAntiOn_criticalValueSeventeen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerSeventeen_le_criticalValueSeventeen_upper.trans hlower,
    hupper.trans criticalValueSeventeen_lower_le_maximumUpperSeventeen⟩

theorem exists_twoLevelSeventeen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerSeventeen maximizerUpperSeventeen,
      critSeventeen r₀ = 0 ∧
      IsMaxOn fSeventeen (Set.Ici (7 / 6 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (7 / 6 : ℝ), r ≠ r₀ → fSeventeen r < fSeventeen r₀) ∧
      maximumLowerSeventeen ≤ fSeventeen r₀ ∧ fSeventeen r₀ ≤ maximumUpperSeventeen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelSeventeen_unique_maximizer
  have hbounds := fSeventeen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumSeventeen_value_width :
    maximumUpperSeventeen - maximumLowerSeventeen = 1 / 1000000000000000 := by
  norm_num [maximumUpperSeventeen, maximumLowerSeventeen]

lemma fSeventeen_le_sharpMenuConstant {r : ℝ} (hr : 7 / 6 ≤ r) :
    fSeventeen r ≤ sharpMenuConstant 3 17 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 17) (c := fSeventeen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_seventeen_twoLevel_of_seven_sixths_le hr)

lemma maximumLowerSeventeen_le_sharpMenuConstant :
    maximumLowerSeventeen ≤ sharpMenuConstant 3 17 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSeventeen_root
  have hLdom : 7 / 6 ≤ maximizerLowerSeventeen := by
    norm_num [maximizerLowerSeventeen]
  have hrdom : 7 / 6 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fSeventeen_maximizer_value_bounds hr₀ hroot).1.trans
    (fSeventeen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

namespace SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `6/7` is nonnegative. -/
lemma capNormSeventeen_le_complementCap {t : ℝ} (ht : 6 / 7 ≤ t) :
    capNormSeventeen t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₇ : 0 < 1 + 2 * t ^ 17 := by positivity
  have h₁₆ : 0 < 1 + 2 * t ^ 16 := by positivity
  have hg : capNormSeventeen t =
      (1 + 34 * t ^ 16 - 32 * t ^ 17) /
        ((1 + 2 * t ^ 17) * (1 + 2 * t ^ 16)) := by
    unfold capNormSeventeen
    field_simp [h₁₇.ne', h₁₆.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₇ h₁₆)]
  have hu : 0 ≤ t - 6 / 7 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 17) * (1 + 2 * t ^ 16)) -
        (1 + 34 * t ^ 16 - 32 * t ^ 17) =
        (1163/250 : ℝ) * (t - 6 / 7) ^ 33 +
        (115137/875 : ℝ) * (t - 6 / 7) ^ 32 +
        (11053152/6125 : ℝ) * (t - 6 / 7) ^ 31 +
        (685295424/42875 : ℝ) * (t - 6 / 7) ^ 30 +
        (6167658816/60025 : ℝ) * (t - 6 / 7) ^ 29 +
        (1073172633984/2100875 : ℝ) * (t - 6 / 7) ^ 28 +
        (4292690535936/2100875 : ℝ) * (t - 6 / 7) ^ 27 +
        (695415866821632/102942875 : ℝ) * (t - 6 / 7) ^ 26 +
        (13560609403021824/720600125 : ℝ) * (t - 6 / 7) ^ 25 +
        (9040406268681216/201768035 : ℝ) * (t - 6 / 7) ^ 24 +
        (650909251345047552/7061881225 : ℝ) * (t - 6 / 7) ^ 23 +
        (8165952425965142016/49433168575 : ℝ) * (t - 6 / 7) ^ 22 +
        (89825476685616562176/346032180025 : ℝ) * (t - 6 / 7) ^ 21 +
        (124373736949315239936/346032180025 : ℝ) * (t - 6 / 7) ^ 20 +
        (1492484843391782879232/3391115364245 : ℝ) * (t - 6 / 7) ^ 19 +
        (56714424048887749410816/118689037748575 : ℝ) * (t - 6 / 7) ^ 18 +
        (7656447816976633536522123/16616465284800500 : ℝ) * (t - 6 / 7) ^ 17 +
        (45938737973861938345683927/116315256993603500 : ℝ) * (t - 6 / 7) ^ 16 +
        (61252187693919705053989776/203551699738806125 : ℝ) * (t - 6 / 7) ^ 15 +
        (58031203777597731377788488/284972379634328575 : ℝ) * (t - 6 / 7) ^ 14 +
        (34826069845617946780661136/284972379634328575 : ℝ) * (t - 6 / 7) ^ 13 +
        (4530858086015441347552618896/69818233010410500875 : ℝ) * (t - 6 / 7) ^ 12 +
        (14863969750003392219581712384/488727631072873506125 : ℝ) * (t - 6 / 7) ^ 11 +
        (42938822483311446973609181568/3421093417510114542875 : ℝ) * (t - 6 / 7) ^ 10 +
        (21827860691330752909537205376/4789530784514160360025 : ℝ) * (t - 6 / 7) ^ 9 +
        (244559939258962917151287732864/167633577457995612600875 : ℝ) * (t - 6 / 7) ^ 8 +
        (485255626791350265887942873088/1173435042205969288206125 : ℝ) * (t - 6 / 7) ^ 7 +
        (121920506341085503374191290368/1173435042205969288206125 : ℝ) * (t - 6 / 7) ^ 6 +
        (1308677017793217205466331574272/57498317068092495122100125 : ℝ) * (t - 6 / 7) ^ 5 +
        (332054019821849547458336477184/80497643895329493170940175 : ℝ) * (t - 6 / 7) ^ 4 +
        (1563406909361979845092060299264/2817417536336532260982906125 : ℝ) * (t - 6 / 7) ^ 3 +
        (864263259151366785255485374464/19721922754355725826880342875 : ℝ) * (t - 6 / 7) ^ 2 +
        (12482885597298727674843611136/27610691856098016157632480025 : ℝ) * (t - 6 / 7) ^ 1 +
        (4547522698677693903462333301/7730993719707444524137094407000 : ℝ) * (t - 6 / 7) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 17) * (1 + 2 * t ^ 16)) -
      (1 + 34 * t ^ 16 - 32 * t ^ 17) := by
    rw [hcert]
    positivity
  linarith



lemma one_le_seventeenPos : 1 ≤ seventeenPos := by
  norm_num [seventeenPos, seventeenCap, maximumUpperSeventeen]

lemma complementCap_le_seventeenPos : 1163 / 1000 ≤ seventeenPos := by
  norm_num [seventeenPos, seventeenCap, maximumUpperSeventeen]

lemma one_add_negSeventeen_le_seventeenPos : 1 + 17 / 125 ≤ seventeenPos := by
  norm_num [seventeenPos, seventeenCap, maximumUpperSeventeen]

lemma capNormSeventeen_le_seventeenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormSeventeen t ≤ seventeenPos := by
  by_cases hsmall : t ≤ 6 / 7
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormSeventeen 0 = 1 := by norm_num [capNormSeventeen]
      rw [h0]
      exact one_le_seventeenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelSeventeen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (7 / 6 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fSeventeen (1 / t) ≤ fSeventeen r₀ := hmax hmem
      rw [fSeventeen_inv_eq_capNormSeventeen htpos] at hle
      have hup' : fSeventeen r₀ ≤ seventeenCap := by simpa [seventeenCap] using hup
      dsimp [seventeenPos]
      linarith
  · have hlarge : 6 / 7 ≤ t := le_of_not_ge hsmall
    exact (capNormSeventeen_le_complementCap hlarge).trans complementCap_le_seventeenPos


lemma power_mean_seventeen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 16 + v ^ 16) ^ 17 ≤ 2 * (u ^ 17 + v ^ 17) ^ 16 := by
  have hfactor : 2 * (u ^ 17 + v ^ 17) ^ 16 - (u ^ 16 + v ^ 16) ^ 17 =
      (u - v) ^ 2 * (
        1 * u ^ 270 +
        2 * u ^ 269 * v ^ 1 +
        3 * u ^ 268 * v ^ 2 +
        4 * u ^ 267 * v ^ 3 +
        5 * u ^ 266 * v ^ 4 +
        6 * u ^ 265 * v ^ 5 +
        7 * u ^ 264 * v ^ 6 +
        8 * u ^ 263 * v ^ 7 +
        9 * u ^ 262 * v ^ 8 +
        10 * u ^ 261 * v ^ 9 +
        11 * u ^ 260 * v ^ 10 +
        12 * u ^ 259 * v ^ 11 +
        13 * u ^ 258 * v ^ 12 +
        14 * u ^ 257 * v ^ 13 +
        15 * u ^ 256 * v ^ 14 +
        16 * u ^ 255 * v ^ 15 +
        16 * u ^ 253 * v ^ 17 +
        32 * u ^ 252 * v ^ 18 +
        48 * u ^ 251 * v ^ 19 +
        64 * u ^ 250 * v ^ 20 +
        80 * u ^ 249 * v ^ 21 +
        96 * u ^ 248 * v ^ 22 +
        112 * u ^ 247 * v ^ 23 +
        128 * u ^ 246 * v ^ 24 +
        144 * u ^ 245 * v ^ 25 +
        160 * u ^ 244 * v ^ 26 +
        176 * u ^ 243 * v ^ 27 +
        192 * u ^ 242 * v ^ 28 +
        208 * u ^ 241 * v ^ 29 +
        224 * u ^ 240 * v ^ 30 +
        240 * u ^ 239 * v ^ 31 +
        120 * u ^ 238 * v ^ 32 +
        120 * u ^ 236 * v ^ 34 +
        240 * u ^ 235 * v ^ 35 +
        360 * u ^ 234 * v ^ 36 +
        480 * u ^ 233 * v ^ 37 +
        600 * u ^ 232 * v ^ 38 +
        720 * u ^ 231 * v ^ 39 +
        840 * u ^ 230 * v ^ 40 +
        960 * u ^ 229 * v ^ 41 +
        1080 * u ^ 228 * v ^ 42 +
        1200 * u ^ 227 * v ^ 43 +
        1320 * u ^ 226 * v ^ 44 +
        1440 * u ^ 225 * v ^ 45 +
        1560 * u ^ 224 * v ^ 46 +
        1680 * u ^ 223 * v ^ 47 +
        1120 * u ^ 222 * v ^ 48 +
        560 * u ^ 221 * v ^ 49 +
        560 * u ^ 219 * v ^ 51 +
        1120 * u ^ 218 * v ^ 52 +
        1680 * u ^ 217 * v ^ 53 +
        2240 * u ^ 216 * v ^ 54 +
        2800 * u ^ 215 * v ^ 55 +
        3360 * u ^ 214 * v ^ 56 +
        3920 * u ^ 213 * v ^ 57 +
        4480 * u ^ 212 * v ^ 58 +
        5040 * u ^ 211 * v ^ 59 +
        5600 * u ^ 210 * v ^ 60 +
        6160 * u ^ 209 * v ^ 61 +
        6720 * u ^ 208 * v ^ 62 +
        7280 * u ^ 207 * v ^ 63 +
        5460 * u ^ 206 * v ^ 64 +
        3640 * u ^ 205 * v ^ 65 +
        1820 * u ^ 204 * v ^ 66 +
        1820 * u ^ 202 * v ^ 68 +
        3640 * u ^ 201 * v ^ 69 +
        5460 * u ^ 200 * v ^ 70 +
        7280 * u ^ 199 * v ^ 71 +
        9100 * u ^ 198 * v ^ 72 +
        10920 * u ^ 197 * v ^ 73 +
        12740 * u ^ 196 * v ^ 74 +
        14560 * u ^ 195 * v ^ 75 +
        16380 * u ^ 194 * v ^ 76 +
        18200 * u ^ 193 * v ^ 77 +
        20020 * u ^ 192 * v ^ 78 +
        21840 * u ^ 191 * v ^ 79 +
        17472 * u ^ 190 * v ^ 80 +
        13104 * u ^ 189 * v ^ 81 +
        8736 * u ^ 188 * v ^ 82 +
        4368 * u ^ 187 * v ^ 83 +
        4368 * u ^ 185 * v ^ 85 +
        8736 * u ^ 184 * v ^ 86 +
        13104 * u ^ 183 * v ^ 87 +
        17472 * u ^ 182 * v ^ 88 +
        21840 * u ^ 181 * v ^ 89 +
        26208 * u ^ 180 * v ^ 90 +
        30576 * u ^ 179 * v ^ 91 +
        34944 * u ^ 178 * v ^ 92 +
        39312 * u ^ 177 * v ^ 93 +
        43680 * u ^ 176 * v ^ 94 +
        48048 * u ^ 175 * v ^ 95 +
        40040 * u ^ 174 * v ^ 96 +
        32032 * u ^ 173 * v ^ 97 +
        24024 * u ^ 172 * v ^ 98 +
        16016 * u ^ 171 * v ^ 99 +
        8008 * u ^ 170 * v ^ 100 +
        8008 * u ^ 168 * v ^ 102 +
        16016 * u ^ 167 * v ^ 103 +
        24024 * u ^ 166 * v ^ 104 +
        32032 * u ^ 165 * v ^ 105 +
        40040 * u ^ 164 * v ^ 106 +
        48048 * u ^ 163 * v ^ 107 +
        56056 * u ^ 162 * v ^ 108 +
        64064 * u ^ 161 * v ^ 109 +
        72072 * u ^ 160 * v ^ 110 +
        80080 * u ^ 159 * v ^ 111 +
        68640 * u ^ 158 * v ^ 112 +
        57200 * u ^ 157 * v ^ 113 +
        45760 * u ^ 156 * v ^ 114 +
        34320 * u ^ 155 * v ^ 115 +
        22880 * u ^ 154 * v ^ 116 +
        11440 * u ^ 153 * v ^ 117 +
        11440 * u ^ 151 * v ^ 119 +
        22880 * u ^ 150 * v ^ 120 +
        34320 * u ^ 149 * v ^ 121 +
        45760 * u ^ 148 * v ^ 122 +
        57200 * u ^ 147 * v ^ 123 +
        68640 * u ^ 146 * v ^ 124 +
        80080 * u ^ 145 * v ^ 125 +
        91520 * u ^ 144 * v ^ 126 +
        102960 * u ^ 143 * v ^ 127 +
        90090 * u ^ 142 * v ^ 128 +
        77220 * u ^ 141 * v ^ 129 +
        64350 * u ^ 140 * v ^ 130 +
        51480 * u ^ 139 * v ^ 131 +
        38610 * u ^ 138 * v ^ 132 +
        25740 * u ^ 137 * v ^ 133 +
        12870 * u ^ 136 * v ^ 134 +
        12870 * u ^ 134 * v ^ 136 +
        25740 * u ^ 133 * v ^ 137 +
        38610 * u ^ 132 * v ^ 138 +
        51480 * u ^ 131 * v ^ 139 +
        64350 * u ^ 130 * v ^ 140 +
        77220 * u ^ 129 * v ^ 141 +
        90090 * u ^ 128 * v ^ 142 +
        102960 * u ^ 127 * v ^ 143 +
        91520 * u ^ 126 * v ^ 144 +
        80080 * u ^ 125 * v ^ 145 +
        68640 * u ^ 124 * v ^ 146 +
        57200 * u ^ 123 * v ^ 147 +
        45760 * u ^ 122 * v ^ 148 +
        34320 * u ^ 121 * v ^ 149 +
        22880 * u ^ 120 * v ^ 150 +
        11440 * u ^ 119 * v ^ 151 +
        11440 * u ^ 117 * v ^ 153 +
        22880 * u ^ 116 * v ^ 154 +
        34320 * u ^ 115 * v ^ 155 +
        45760 * u ^ 114 * v ^ 156 +
        57200 * u ^ 113 * v ^ 157 +
        68640 * u ^ 112 * v ^ 158 +
        80080 * u ^ 111 * v ^ 159 +
        72072 * u ^ 110 * v ^ 160 +
        64064 * u ^ 109 * v ^ 161 +
        56056 * u ^ 108 * v ^ 162 +
        48048 * u ^ 107 * v ^ 163 +
        40040 * u ^ 106 * v ^ 164 +
        32032 * u ^ 105 * v ^ 165 +
        24024 * u ^ 104 * v ^ 166 +
        16016 * u ^ 103 * v ^ 167 +
        8008 * u ^ 102 * v ^ 168 +
        8008 * u ^ 100 * v ^ 170 +
        16016 * u ^ 99 * v ^ 171 +
        24024 * u ^ 98 * v ^ 172 +
        32032 * u ^ 97 * v ^ 173 +
        40040 * u ^ 96 * v ^ 174 +
        48048 * u ^ 95 * v ^ 175 +
        43680 * u ^ 94 * v ^ 176 +
        39312 * u ^ 93 * v ^ 177 +
        34944 * u ^ 92 * v ^ 178 +
        30576 * u ^ 91 * v ^ 179 +
        26208 * u ^ 90 * v ^ 180 +
        21840 * u ^ 89 * v ^ 181 +
        17472 * u ^ 88 * v ^ 182 +
        13104 * u ^ 87 * v ^ 183 +
        8736 * u ^ 86 * v ^ 184 +
        4368 * u ^ 85 * v ^ 185 +
        4368 * u ^ 83 * v ^ 187 +
        8736 * u ^ 82 * v ^ 188 +
        13104 * u ^ 81 * v ^ 189 +
        17472 * u ^ 80 * v ^ 190 +
        21840 * u ^ 79 * v ^ 191 +
        20020 * u ^ 78 * v ^ 192 +
        18200 * u ^ 77 * v ^ 193 +
        16380 * u ^ 76 * v ^ 194 +
        14560 * u ^ 75 * v ^ 195 +
        12740 * u ^ 74 * v ^ 196 +
        10920 * u ^ 73 * v ^ 197 +
        9100 * u ^ 72 * v ^ 198 +
        7280 * u ^ 71 * v ^ 199 +
        5460 * u ^ 70 * v ^ 200 +
        3640 * u ^ 69 * v ^ 201 +
        1820 * u ^ 68 * v ^ 202 +
        1820 * u ^ 66 * v ^ 204 +
        3640 * u ^ 65 * v ^ 205 +
        5460 * u ^ 64 * v ^ 206 +
        7280 * u ^ 63 * v ^ 207 +
        6720 * u ^ 62 * v ^ 208 +
        6160 * u ^ 61 * v ^ 209 +
        5600 * u ^ 60 * v ^ 210 +
        5040 * u ^ 59 * v ^ 211 +
        4480 * u ^ 58 * v ^ 212 +
        3920 * u ^ 57 * v ^ 213 +
        3360 * u ^ 56 * v ^ 214 +
        2800 * u ^ 55 * v ^ 215 +
        2240 * u ^ 54 * v ^ 216 +
        1680 * u ^ 53 * v ^ 217 +
        1120 * u ^ 52 * v ^ 218 +
        560 * u ^ 51 * v ^ 219 +
        560 * u ^ 49 * v ^ 221 +
        1120 * u ^ 48 * v ^ 222 +
        1680 * u ^ 47 * v ^ 223 +
        1560 * u ^ 46 * v ^ 224 +
        1440 * u ^ 45 * v ^ 225 +
        1320 * u ^ 44 * v ^ 226 +
        1200 * u ^ 43 * v ^ 227 +
        1080 * u ^ 42 * v ^ 228 +
        960 * u ^ 41 * v ^ 229 +
        840 * u ^ 40 * v ^ 230 +
        720 * u ^ 39 * v ^ 231 +
        600 * u ^ 38 * v ^ 232 +
        480 * u ^ 37 * v ^ 233 +
        360 * u ^ 36 * v ^ 234 +
        240 * u ^ 35 * v ^ 235 +
        120 * u ^ 34 * v ^ 236 +
        120 * u ^ 32 * v ^ 238 +
        240 * u ^ 31 * v ^ 239 +
        224 * u ^ 30 * v ^ 240 +
        208 * u ^ 29 * v ^ 241 +
        192 * u ^ 28 * v ^ 242 +
        176 * u ^ 27 * v ^ 243 +
        160 * u ^ 26 * v ^ 244 +
        144 * u ^ 25 * v ^ 245 +
        128 * u ^ 24 * v ^ 246 +
        112 * u ^ 23 * v ^ 247 +
        96 * u ^ 22 * v ^ 248 +
        80 * u ^ 21 * v ^ 249 +
        64 * u ^ 20 * v ^ 250 +
        48 * u ^ 19 * v ^ 251 +
        32 * u ^ 18 * v ^ 252 +
        16 * u ^ 17 * v ^ 253 +
        16 * u ^ 15 * v ^ 255 +
        15 * u ^ 14 * v ^ 256 +
        14 * u ^ 13 * v ^ 257 +
        13 * u ^ 12 * v ^ 258 +
        12 * u ^ 11 * v ^ 259 +
        11 * u ^ 10 * v ^ 260 +
        10 * u ^ 9 * v ^ 261 +
        9 * u ^ 8 * v ^ 262 +
        8 * u ^ 7 * v ^ 263 +
        7 * u ^ 6 * v ^ 264 +
        6 * u ^ 5 * v ^ 265 +
        5 * u ^ 4 * v ^ 266 +
        4 * u ^ 3 * v ^ 267 +
        3 * u ^ 2 * v ^ 268 +
        2 * u ^ 1 * v ^ 269 +
        1 * v ^ 270) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 17 + v ^ 17) ^ 16 - (u ^ 16 + v ^ 16) ^ 17 := by
    rw [hfactor]
    positivity
  linarith



variable {A : Type} [DecidableEq A]

lemma menuCoeff_seventeen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 17 q a =
      17 / (∑ b ∈ t, (q a / q b) ^ 17) -
        16 / (∑ b ∈ t, (q a / q b) ^ 16) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-16 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-17 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 16 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 17 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-16 : ℝ) = ((q b) ^ 16)⁻¹ := by
    rw [show (-16 : ℝ) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-17 : ℝ) = ((q b) ^ 17)⁻¹ := by
    rw [show (-17 : ℝ) = -((17 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 16) =
      q a ^ 16 * ∑ b ∈ t, q b ^ (-16 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 16) = ∑ b ∈ t, q a ^ 16 * ((q b) ^ 16)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 16 * ∑ b ∈ t, ((q b) ^ 16)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 16 * ∑ b ∈ t, q b ^ (-16 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 17) =
      q a ^ 17 * ∑ b ∈ t, q b ^ (-17 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 17) = ∑ b ∈ t, q a ^ 17 * ((q b) ^ 17)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 17 * ∑ b ∈ t, ((q b) ^ 17)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 17 * ∑ b ∈ t, q b ^ (-17 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-seventeen coefficient using only the other entries' ratios. -/
lemma menuCoeff_seventeen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 17 q a =
      17 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17) -
        16 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 16) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 16) =
          (q a / q a) ^ 16 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 16) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 16 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 17) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 17) =
          (q a / q a) ^ 17 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 17) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 17 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_seventeen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-seventeen coefficient on at most three actions is at most
`seventeenPos`. -/
lemma menuCoeff_seventeen_le_seventeenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 17 q a ≤ seventeenPos := by
  classical
  rw [menuCoeff_seventeen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormSeventeen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 16) (c := seventeenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_seventeen_two hu hv)
      (fun u hu => by simpa [capNormSeventeen] using capNormSeventeen_le_seventeenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

namespace SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_sixteen_div_sum_neg_seventeen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-16 : ℝ)) / (∑ a ∈ t, q a ^ (-17 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-17 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-17 : ℝ) ≤ q a ^ (-16 : ℝ) := by
    intro a ha
    rw [show (-16 : ℝ) = 1 + (-17) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_seventeen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 17 q a =
      (q a ^ (-17 : ℝ) / (∑ b ∈ t, q b ^ (-17 : ℝ))) *
        (17 - 16 * q a / ((∑ b ∈ t, q b ^ (-16 : ℝ)) /
          (∑ b ∈ t, q b ^ (-17 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-16 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-17 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-16 : ℝ) = q a * q a ^ (-17 : ℝ) := by
    rw [show (-16 : ℝ) = 1 + (-17) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 289/256`. -/
lemma rpow_neg_seventeen_mul_le {x : ℝ} (hx : 17 / 16 ≤ x) :
    x ^ (-17 : ℝ) * (16 * x - 17) ≤ (16 / 17) ^ 33 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-17 : ℝ) = (x ^ (17 : ℕ))⁻¹ := by
    rw [show (-17 : ℝ) = -((17 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (17 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (16 / 17 : ℝ) ^ 33 * x ^ 17 - (16 * x - 17) =
      ((256 * x - 289) ^ 2 * (
        (83076749736557242056487941267521536 : ℝ) * x ^ 15 +
        (187571724014570648080664179893075968 : ℝ) * x ^ 14 +
        (317626337344985843527218445248626688 : ℝ) * x ^ 13 +
        (478093809857817233225865263941943296 : ℝ) * x ^ 12 +
        (674653862543501857432983697652449280 : ℝ) * x ^ 11 +
        (913945154414400172491245102913552384 : ℝ) * x ^ 10 +
        (1203718129804903352180852111454502912 : ℝ) * x ^ 9 +
        (1553011337114361914197617233081925632 : ℝ) * x ^ 8 +
        (1972354730387917645912110558225629184 : ℝ) * x ^ 7 +
        (2474003980391094616617187288746557440 : ℝ) * x ^ 6 +
        (3072210411587222572744546246455197696 : ℝ) * x ^ 5 +
        (3783531856315514162740797721131614208 : ℝ) * x ^ 4 +
        (4627190489641076402805070650485506048 : ℝ) * x ^ 3 +
        (5625484591673015362304481926641934336 : ℝ) * x ^ 2 +
        (6804262194448248213055225767855129840 : ℝ) * x ^ 1 +
        (8193465725814765556554001028792218849 : ℝ) * x ^ 0) /
        40254497110927943179349807054456171205137) := by
    ring_nf
  have hnonneg : 0 ≤ (16 / 17 : ℝ) ^ 33 * x ^ 17 - (16 * x - 17) := by
    rw [hfactor]
    positivity
  linarith



lemma neg_menuCoeff_seventeen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 17 q a ≤ (16 / 17) ^ 33 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-16 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-17 : ℝ)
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
    exact min_le_sum_neg_sixteen_div_sum_neg_seventeen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-17 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 17 q a =
      (q a ^ (-17 : ℝ) / Z₁₁) * (17 - 16 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_seventeen_eq_ratio ht hq ha
  have hM : 0 ≤ (16 / 17 : ℝ) ^ 33 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 17 q a
  · linarith
  have hcneg : menuCoeff t 17 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-17 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 17 - 16 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-17 : ℝ) / Z₁₁) * (17 - 16 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (17 : ℝ) / 16 < q a / μ := by
    have h1 : 17 < (16 * q a) / μ := by linarith [hbracket]
    have h2 : 17 * μ < 16 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 17 / 16 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-17 : ℝ) = q a₀ ^ (-17 : ℝ) * x ^ (-17 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-17 : ℝ) / Z₁₁ ≤ x ^ (-17 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-17 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 16 * q a / q a₀ - 17 = 16 * x - 17 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-17 : ℝ) / Z₁₁) * (17 - 16 * q a / μ)) =
        (q a ^ (-17 : ℝ) / Z₁₁) * (16 * q a / μ - 17) := by ring
    _ ≤ (q a ^ (-17 : ℝ) / Z₁₁) * (16 * q a / q a₀ - 17) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 16 * q a / μ = 16 * (q a / μ) := by ring
      have h2q0 : 16 * q a / q a₀ = 16 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-17 : ℝ) / Z₁₁) * (16 * x - 17) := by rw [hfactor]
    _ ≤ x ^ (-17 : ℝ) * (16 * x - 17) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (16 / 17) ^ 33 := rpow_neg_seventeen_mul_le hx

lemma neg_seventeen_constant_le_17_125 : (16 / 17 : ℝ) ^ 33 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_seventeen_le_seventeenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 17 q a|) ≤ seventeenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * seventeenPos - 1 = seventeenCap := by
    dsimp [seventeenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 17 q a) ht hcard (sum_menuCoeff ht hq)
    (P := seventeenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_seventeen_le_seventeenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_seventeen_le ht hq ha₀ hmin ha).trans
      neg_seventeen_constant_le_17_125)
    one_le_seventeenPos one_add_negSeventeen_le_seventeenPos

lemma menuMeanBound_fin_three_seventeen_seventeenCap :
    MenuMeanBound (Fin 3) 3 17 seventeenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_seventeen_le_seventeenCap ht hcard hq

lemma universalMenuBound_three_seventeen_seventeenCap :
    UniversalMenuBound 3 17 seventeenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_seventeen_le_seventeenCap ht hcard hq

lemma sharpMenuConstant_three_seventeen_le_seventeenCap :
    sharpMenuConstant 3 17 ≤ seventeenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_seventeen_seventeenCap

noncomputable def seventeenRationalWitnessValue : ℝ := fSeventeen maximizerUpperSeventeen

lemma sum_abs_menuCoeff_seventeen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 17
      (witnessQ maximizerUpperSeventeen) a|) = seventeenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_seventeen_twoLevel_of_seven_sixths_le
    (by norm_num [maximizerUpperSeventeen] : 7 / 6 ≤ maximizerUpperSeventeen)]
  rfl

lemma seventeenRationalWitnessValue_le_sharpMenuConstant :
    seventeenRationalWitnessValue ≤ sharpMenuConstant 3 17 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 17) (c := seventeenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperSeventeen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperSeventeen]) i)
    sum_abs_menuCoeff_seventeen_twoLevel_maximizerUpper

lemma seventeenWitnessValue_le_seventeenRationalWitnessValue :
    seventeenWitnessValue ≤ seventeenRationalWitnessValue := by
  norm_num [seventeenWitnessValue, maximumLowerSeventeen, seventeenRationalWitnessValue,
    fSeventeen, fSeventeenNum, fSeventeenDen, maximizerUpperSeventeen]

lemma seventeenWitnessValue_le_sharpMenuConstant :
    seventeenWitnessValue ≤ sharpMenuConstant 3 17 :=
  seventeenWitnessValue_le_seventeenRationalWitnessValue.trans
    seventeenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_seventeen_bracket_seventeenCap :
    seventeenWitnessValue ≤ sharpMenuConstant 3 17 ∧
      sharpMenuConstant 3 17 ≤ seventeenCap :=
  ⟨seventeenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_seventeen_le_seventeenCap⟩

lemma seventeenCap_bracket_width :
    seventeenCap - seventeenWitnessValue = 1 / 1000000000000000 := by
  norm_num [seventeenCap, seventeenWitnessValue, maximumUpperSeventeen, maximumLowerSeventeen]

lemma seventeenCap_eq_explicit : seventeenCap = 1327019489181929 / 1000000000000000 := by
  rfl

lemma seventeenPos_eq_explicit : seventeenPos = 2327019489181929 / 2000000000000000 := by
  norm_num [seventeenPos, seventeenCap, maximumUpperSeventeen]

lemma seventeenCap_lt_four_thirds : seventeenCap < 4 / 3 := by
  norm_num [seventeenCap, maximumUpperSeventeen]

lemma sharpMenuConstant_three_seventeen_lt_four_thirds :
    sharpMenuConstant 3 17 < 4 / 3 :=
  sharpMenuConstant_three_seventeen_le_seventeenCap.trans_lt seventeenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_seventeen_explicit :
    MenuMeanBound (Fin 3) 3 17 (1327019489181929 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_seventeen_le_seventeenCap (A := Fin 3) ht hcard hq
  norm_num [seventeenCap, maximumUpperSeventeen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_seventeen_bracket_explicit :
    (1327019489181928 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 17 ∧
      sharpMenuConstant 3 17 ≤ 1327019489181929 / 1000000000000000 := by
  simpa only [seventeenWitnessValue, seventeenCap, maximumLowerSeventeen, maximumUpperSeventeen] using
    sharpMenuConstant_three_seventeen_bracket_seventeenCap

end SafeAgents.Rough.Cap4.ThreeActionSeventeenM2

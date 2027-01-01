import Trial.Rules.RoughCapThreeEighteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent nineteen: exact two-level scalar classification

The exponent-nineteen maximizer lies in `[9/8, 3/2)`, so the classified domain is
`[9/8, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionNineteenTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fNineteenNum (r : ℝ) : ℝ :=
  r ^ 37 + 74 * r ^ 19 - 74 * r ^ 18 - 4

noncomputable def fNineteenDen (r : ℝ) : ℝ := (r ^ 19 + 2) * (r ^ 18 + 2)

noncomputable def fNineteen (r : ℝ) : ℝ := fNineteenNum r / fNineteenDen r

noncomputable def critNineteen (r : ℝ) : ℝ :=
  324 * r ^ 38 - 361 * r ^ 37 - 148 * r ^ 19 - 1444 * r + 1296

noncomputable def critNineteenDeriv (r : ℝ) : ℝ :=
  12312 * r ^ 37 - 13357 * r ^ 36 - 2812 * r ^ 18 - 1444

noncomputable def capNormNineteen (t : ℝ) : ℝ :=
  19 / (1 + 2 * t ^ 19) - 18 / (1 + 2 * t ^ 18)

lemma menuCoeff_nineteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 19 (witnessQ r) a =
      if a = 0 then
        r ^ 18 * (r ^ 19 + 38 * r - 36) / ((r ^ 19 + 2) * (r ^ 18 + 2))
      else
        (-18 * r ^ 19 + 19 * r ^ 18 + 2) / ((r ^ 19 + 2) * (r ^ 18 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critNineteenDeriv_pos_of_nine_eighths_le {r : ℝ} (hr : 9 / 8 ≤ r) :
    0 < critNineteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 18 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 18).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 18)
  have hlin : (490 : ℝ) ≤ 12312 * r - 13357 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 36)
  have hr36 : (8 : ℝ) * r ^ 18 ≤ r ^ 36 := by
    calc
      (8 : ℝ) * r ^ 18 ≤ r ^ 18 * r ^ 18 :=
        mul_le_mul_of_nonneg_right h18 (by positivity)
      _ = r ^ 36 := by ring
  have hrem : 2812 * r ^ 18 + 1444 < (490 : ℝ) * r ^ 36 := by
    have h1444 : (1444 : ℝ) ≤ 181 * r ^ 18 := by nlinarith [h18]
    have hr18pos : 0 < r ^ 18 := by positivity
    calc
      2812 * r ^ 18 + 1444 ≤ 2812 * r ^ 18 + 181 * r ^ 18 := by linarith
      _ = 2993 * r ^ 18 := by ring
      _ < 3920 * r ^ 18 := by nlinarith
      _ = (490 : ℝ) * (8 * r ^ 18) := by ring
      _ ≤ (490 : ℝ) * r ^ 36 :=
        mul_le_mul_of_nonneg_left hr36 (by norm_num)
  have hidentity : (12312 * r - 13357) * r ^ 36 =
      12312 * r ^ 37 - 13357 * r ^ 36 := by ring
  unfold critNineteenDeriv
  linarith


lemma nineteen_negative_numerator_neg {r : ℝ} (hr : 9 / 8 ≤ r) :
    -18 * r ^ 19 + 19 * r ^ 18 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 18 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 18).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 18)
  have hlin : (5 / 4 : ℝ) ≤ 18 * r - 19 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 18 * (18 * r - 19) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -18 * r ^ 19 + 19 * r ^ 18 + 2 =
      2 - r ^ 18 * (18 * r - 19) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fNineteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fNineteenDen r := by
  unfold fNineteenDen
  positivity

lemma fNineteen_inv_eq_capNormNineteen {t : ℝ} (ht : 0 < t) :
    fNineteen (1 / t) = 2 * capNormNineteen t - 1 := by
  unfold fNineteen fNineteenNum fNineteenDen capNormNineteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 9/8`, the exponent-nineteen absolute coefficient sum is `fNineteen`. -/
lemma sum_abs_menuCoeff_nineteen_twoLevel_of_nine_eighths_le {r : ℝ}
    (hr : 9 / 8 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 19
      (witnessQ r) a|) = fNineteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 19 + 2) * (r ^ 18 + 2) := by positivity
  have hc0num : 0 < r ^ 18 * (r ^ 19 + 38 * r - 36) := by
    apply mul_pos (pow_pos hrpos 18)
    nlinarith [pow_pos hrpos 19]
  have hc0 : 0 < r ^ 18 * (r ^ 19 + 38 * r - 36) /
      ((r ^ 19 + 2) * (r ^ 18 + 2)) := div_pos hc0num hD
  have hcrnum : -18 * r ^ 19 + 19 * r ^ 18 + 2 < 0 :=
    nineteen_negative_numerator_neg hr
  have hcr : (-(18 * r ^ 19) + 19 * r ^ 18 + 2) /
      ((r ^ 19 + 2) * (r ^ 18 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_nineteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fNineteen fNineteenNum fNineteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fNineteenNum (r : ℝ) :
    HasDerivAt fNineteenNum (37 * r ^ 36 + 1406 * r ^ 18 - 1332 * r ^ 17) r := by
  unfold fNineteenNum
  convert (((hasDerivAt_pow 37 r).add ((hasDerivAt_pow 19 r).const_mul (74 : ℝ))).sub
    ((hasDerivAt_pow 18 r).const_mul (74 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fNineteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fNineteen
      (-4 * r ^ 17 * critNineteen r / ((r ^ 19 + 2) ^ 2 * (r ^ 18 + 2) ^ 2)) r := by
  have hN : HasDerivAt fNineteenNum (37 * r ^ 36 + 1406 * r ^ 18 - 1332 * r ^ 17) r :=
    hasDerivAt_fNineteenNum r
  have hD : HasDerivAt fNineteenDen
      ((19 * r ^ 18) * (r ^ 18 + 2) + (r ^ 19 + 2) * (18 * r ^ 17)) r := by
    unfold fNineteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 19 + 2) (19 * r ^ 18) r := by
      simpa using (hasDerivAt_pow 19 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 18 + 2) (18 * r ^ 17) r := by
      simpa using (hasDerivAt_pow 18 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fNineteenDen r ≠ 0 := (fNineteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fNineteen
  refine h.congr_deriv ?_
  unfold critNineteen fNineteenNum fNineteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critNineteen (r : ℝ) :
    HasDerivAt critNineteen (critNineteenDeriv r) r := by
  unfold critNineteen critNineteenDeriv
  convert (((((hasDerivAt_pow 38 r).const_mul (324 : ℝ)).sub
    ((hasDerivAt_pow 37 r).const_mul (361 : ℝ))).sub
    ((hasDerivAt_pow 19 r).const_mul (148 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1444 : ℝ))) |>.add_const 1296 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critNineteen : StrictMonoOn critNineteen (Set.Ici (9 / 8 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (9 / 8 : ℝ))
  · intro r _
    exact (hasDerivAt_critNineteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critNineteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 9 / 8 ≤ r := interior_subset hr
    exact critNineteenDeriv_pos_of_nine_eighths_le hr'


noncomputable def maximizerLowerNineteen : ℝ := 1154341415939655830 / 1000000000000000000
noncomputable def maximizerUpperNineteen : ℝ := 1154341415939655831 / 1000000000000000000

lemma maximizerNineteen_interval_width :
    maximizerUpperNineteen - maximizerLowerNineteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperNineteen, maximizerLowerNineteen]

lemma critNineteen_lower_neg : critNineteen maximizerLowerNineteen < 0 := by
  norm_num [critNineteen, maximizerLowerNineteen]

lemma critNineteen_upper_pos : 0 < critNineteen maximizerUpperNineteen := by
  norm_num [critNineteen, maximizerUpperNineteen]

lemma exists_critNineteen_root :
    ∃ r ∈ Ioo maximizerLowerNineteen maximizerUpperNineteen, critNineteen r = 0 := by
  have hcont : ContinuousOn critNineteen
      (Icc maximizerLowerNineteen maximizerUpperNineteen) := by
    unfold critNineteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critNineteen maximizerLowerNineteen)
      (critNineteen maximizerUpperNineteen) := by
    constructor
    · exact critNineteen_lower_neg.le
    · exact critNineteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerNineteen, maximizerUpperNineteen] :
      maximizerLowerNineteen ≤ maximizerUpperNineteen) hcont hzero
  have hrlow : r ≠ maximizerLowerNineteen := by
    intro h
    subst r
    exact (ne_of_lt critNineteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperNineteen := by
    intro h
    subst r
    exact (ne_of_gt critNineteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critNineteen_neg_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critNineteen r₀ = 0) : critNineteen r < 0 := by
  have hlt := strictMonoOn_critNineteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critNineteen_pos_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critNineteen r₀ = 0) : 0 < critNineteen r := by
  have hlt := strictMonoOn_critNineteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fNineteen_Ici : ContinuousOn fNineteen (Set.Ici (9 / 8 : ℝ)) := by
  intro r hr
  change 9 / 8 ≤ r at hr
  exact (hasDerivAt_fNineteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fNineteen_pos_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critNineteen r₀ = 0) : 0 < deriv fNineteen r := by
  rw [(hasDerivAt_fNineteen (by linarith : 0 < r)).deriv]
  have hcrit := critNineteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 17 * critNineteen r := by
    have hpos : 0 < (4 * r ^ 17) * (-critNineteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fNineteen_neg_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critNineteen r₀ = 0) : deriv fNineteen r < 0 := by
  rw [(hasDerivAt_fNineteen (by linarith : 0 < r)).deriv]
  have hcrit := critNineteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 17 * critNineteen r < 0 := by
    have hpos : 0 < (4 * r ^ 17) * critNineteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelNineteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerNineteen maximizerUpperNineteen,
      critNineteen r₀ = 0 ∧
      IsMaxOn fNineteen (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fNineteen r < fNineteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critNineteen_root
  have hr₀2 : 9 / 8 ≤ r₀ := by
    have hlow : 9 / 8 ≤ maximizerLowerNineteen := by
      norm_num [maximizerLowerNineteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fNineteen (Icc (9 / 8 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (9 / 8 : ℝ) r₀)
    · exact continuousOn_fNineteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fNineteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fNineteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fNineteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 9 / 8 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fNineteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (9 / 8 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueNineteenNum (r : ℝ) : ℝ :=
  37 * r ^ 19 + 1406 * r - 1332

noncomputable def criticalValueNineteenDen (r : ℝ) : ℝ :=
  37 * r ^ 19 + 38 * r + 36

noncomputable def criticalValueNineteen (r : ℝ) : ℝ :=
  criticalValueNineteenNum r / criticalValueNineteenDen r

lemma criticalValueNineteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueNineteenDen r := by
  unfold criticalValueNineteenDen
  positivity

lemma fNineteen_eq_criticalValueNineteen_of_critNineteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critNineteen r = 0) : fNineteen r = criticalValueNineteen r := by
  have hD : 0 < fNineteenDen r := fNineteenDen_pos hr
  have hB : 0 < criticalValueNineteenDen r := criticalValueNineteenDen_pos hr.le
  change fNineteenNum r / fNineteenDen r = criticalValueNineteenNum r / criticalValueNineteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fNineteenNum r * criticalValueNineteenDen r -
      criticalValueNineteenNum r * fNineteenDen r = 4 * critNineteen r := by
    unfold fNineteenNum fNineteenDen criticalValueNineteenNum criticalValueNineteenDen critNineteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueNineteenNum (r : ℝ) :
    HasDerivAt criticalValueNineteenNum (703 * r ^ 18 + 1406) r := by
  unfold criticalValueNineteenNum
  convert (((hasDerivAt_pow 19 r).const_mul (37 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1406 : ℝ))) |>.sub_const 1332 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueNineteenDen (r : ℝ) :
    HasDerivAt criticalValueNineteenDen (703 * r ^ 18 + 38) r := by
  unfold criticalValueNineteenDen
  convert (((hasDerivAt_pow 19 r).const_mul (37 : ℝ)).add
    ((hasDerivAt_id r).const_mul (38 : ℝ))) |>.add_const 36 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueNineteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueNineteen
      (50616 * (-18 * r ^ 19 + 19 * r ^ 18 + 2) / (criticalValueNineteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueNineteenNum (703 * r ^ 18 + 1406) r :=
    hasDerivAt_criticalValueNineteenNum r
  have hD : HasDerivAt criticalValueNineteenDen (703 * r ^ 18 + 38) r :=
    hasDerivAt_criticalValueNineteenDen r
  have hne : criticalValueNineteenDen r ≠ 0 := (criticalValueNineteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueNineteen
  refine h.congr_deriv ?_
  have hB : 0 < 37 * r ^ 19 + 38 * r + 36 := by positivity
  unfold criticalValueNineteenNum criticalValueNineteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueNineteen :
    StrictAntiOn criticalValueNineteen (Set.Ici (9 / 8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (9 / 8 : ℝ))
  · intro r hr
    change 9 / 8 ≤ r at hr
    exact (hasDerivAt_criticalValueNineteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 9 / 8 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueNineteen hr0).deriv]
    have hnum : 50616 * (-18 * r ^ 19 + 19 * r ^ 18 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (nineteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueNineteenDen_pos hr0))


noncomputable def maximumLowerNineteen : ℝ := 1327082788499088 / 1000000000000000
noncomputable def maximumUpperNineteen : ℝ := 1327082788499089 / 1000000000000000
noncomputable def nineteenWitnessValue : ℝ := maximumLowerNineteen
noncomputable def nineteenCap : ℝ := maximumUpperNineteen
noncomputable def nineteenPos : ℝ := (nineteenCap + 1) / 2

lemma maximumLowerNineteen_le_criticalValueNineteen_upper :
    maximumLowerNineteen ≤ criticalValueNineteen maximizerUpperNineteen := by
  norm_num [maximumLowerNineteen, criticalValueNineteen, criticalValueNineteenNum,
    criticalValueNineteenDen, maximizerUpperNineteen]

lemma criticalValueNineteen_lower_le_maximumUpperNineteen :
    criticalValueNineteen maximizerLowerNineteen ≤ maximumUpperNineteen := by
  norm_num [maximumUpperNineteen, criticalValueNineteen, criticalValueNineteenNum,
    criticalValueNineteenDen, maximizerLowerNineteen]

lemma fNineteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerNineteen maximizerUpperNineteen)
    (hroot : critNineteen r₀ = 0) :
    maximumLowerNineteen ≤ fNineteen r₀ ∧ fNineteen r₀ ≤ maximumUpperNineteen := by
  have hLdom : 9 / 8 ≤ maximizerLowerNineteen := by
    norm_num [maximizerLowerNineteen]
  have hUdom : 9 / 8 ≤ maximizerUpperNineteen := by
    norm_num [maximizerUpperNineteen]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fNineteen_eq_criticalValueNineteen_of_critNineteen_eq_zero hrpos hroot
  have hlower : criticalValueNineteen maximizerUpperNineteen ≤ fNineteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueNineteen hrdom hUdom hr₀.2).le
  have hupper : fNineteen r₀ ≤ criticalValueNineteen maximizerLowerNineteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueNineteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerNineteen_le_criticalValueNineteen_upper.trans hlower,
    hupper.trans criticalValueNineteen_lower_le_maximumUpperNineteen⟩

theorem exists_twoLevelNineteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerNineteen maximizerUpperNineteen,
      critNineteen r₀ = 0 ∧
      IsMaxOn fNineteen (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fNineteen r < fNineteen r₀) ∧
      maximumLowerNineteen ≤ fNineteen r₀ ∧ fNineteen r₀ ≤ maximumUpperNineteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelNineteen_unique_maximizer
  have hbounds := fNineteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumNineteen_value_width :
    maximumUpperNineteen - maximumLowerNineteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperNineteen, maximumLowerNineteen]

lemma fNineteen_le_sharpMenuConstant {r : ℝ} (hr : 9 / 8 ≤ r) :
    fNineteen r ≤ sharpMenuConstant 3 19 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 19) (c := fNineteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_nineteen_twoLevel_of_nine_eighths_le hr)

lemma maximumLowerNineteen_le_sharpMenuConstant :
    maximumLowerNineteen ≤ sharpMenuConstant 3 19 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critNineteen_root
  have hLdom : 9 / 8 ≤ maximizerLowerNineteen := by
    norm_num [maximizerLowerNineteen]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fNineteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fNineteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionNineteenTight

namespace SafeAgents.Rough.Cap4.ThreeActionNineteenTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `8/9` is nonnegative. -/
lemma capNormNineteen_le_complementCap {t : ℝ} (ht : 8 / 9 ≤ t) :
    capNormNineteen t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₉ : 0 < 1 + 2 * t ^ 19 := by positivity
  have h₁₈ : 0 < 1 + 2 * t ^ 18 := by positivity
  have hg : capNormNineteen t =
      (1 + 38 * t ^ 18 - 36 * t ^ 19) /
        ((1 + 2 * t ^ 19) * (1 + 2 * t ^ 18)) := by
    unfold capNormNineteen
    field_simp [h₁₉.ne', h₁₈.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₉ h₁₈)]
  have hu : 0 ≤ t - 8 / 9 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 19) * (1 + 2 * t ^ 18)) -
        (1 + 38 * t ^ 18 - 36 * t ^ 19) =
        (1163/250 : ℝ) * (t - 8 / 9) ^ 37 +
        (172124/1125 : ℝ) * (t - 8 / 9) ^ 36 +
        (2753984/1125 : ℝ) * (t - 8 / 9) ^ 35 +
        (154223104/6075 : ℝ) * (t - 8 / 9) ^ 34 +
        (10487171072/54675 : ℝ) * (t - 8 / 9) ^ 33 +
        (922871054336/820125 : ℝ) * (t - 8 / 9) ^ 32 +
        (118127494955008/22143375 : ℝ) * (t - 8 / 9) ^ 31 +
        (4185088392691712/199290375 : ℝ) * (t - 8 / 9) ^ 30 +
        (8370176785383424/119574225 : ℝ) * (t - 8 / 9) ^ 29 +
        (1941881014208954368/9685512225 : ℝ) * (t - 8 / 9) ^ 28 +
        (217490673591402889216/435848050125 : ℝ) * (t - 8 / 9) ^ 27 +
        (158175035339202101248/145282683375 : ℝ) * (t - 8 / 9) ^ 26 +
        (8225101837638509264896/3922632451125 : ℝ) * (t - 8 / 9) ^ 25 +
        (5061601130854467239936/1412147682405 : ℝ) * (t - 8 / 9) ^ 24 +
        (23138748026763278811136/4236443047215 : ℝ) * (t - 8 / 9) ^ 23 +
        (4257529636924443301249024/571919811374025 : ℝ) * (t - 8 / 9) ^ 22 +
        (46832826006168876313739264/5147278302366225 : ℝ) * (t - 8 / 9) ^ 21 +
        (154272838608556298445258752/15441834907098675 : ℝ) * (t - 8 / 9) ^ 20 +
        (246836542732444576244545388441/25015772549499853500 : ℝ) * (t - 8 / 9) ^ 19 +
        (1974692471888490398005562618401/225141952945498681500 : ℝ) * (t - 8 / 9) ^ 18 +
        (78987745234483124215384732612/11257097647274934075 : ℝ) * (t - 8 / 9) ^ 17 +
        (7673123297718056304263541931568/1519708182382116100125 : ℝ) * (t - 8 / 9) ^ 16 +
        (44644422773393062375486430083072/13677373641439044901125 : ℝ) * (t - 8 / 9) ^ 15 +
        (77648105920334662546985567473664/41032120924317134703375 : ℝ) * (t - 8 / 9) ^ 14 +
        (1087350914374825659730710805676032/1107867264956562636991125 : ℝ) * (t - 8 / 9) ^ 13 +
        (4526983135500759834716837067358208/9970805384609063732920125 : ℝ) * (t - 8 / 9) ^ 12 +
        (223366815546524776862532233068544/1196496646153087647950415 : ℝ) * (t - 8 / 9) ^ 11 +
        (19769548036579008318845752426102784/290748685015200298451950845 : ℝ) * (t - 8 / 9) ^ 10 +
        (1431287757864582055131909412486119424/65418454128420067151688940125 : ℝ) * (t - 8 / 9) ^ 9 +
        (406431071618630557034813165777453056/65418454128420067151688940125 : ℝ) * (t - 8 / 9) ^ 8 +
        (2751495301128574058936941162270818304/1766298261467341813095601383375 : ℝ) * (t - 8 / 9) ^ 7 +
        (5476388859457585686477753160357117952/15896684353206076317860412450375 : ℝ) * (t - 8 / 9) ^ 6 +
        (3164642337495610325967263175798685696/47690053059618228953581237351125 : ℝ) * (t - 8 / 9) ^ 5 +
        (13778755528197168645753997756725198848/1287631432609692181746693408480375 : ℝ) * (t - 8 / 9) ^ 4 +
        (15363125172053886773012805022413488128/11588682893487229635720240676323375 : ℝ) * (t - 8 / 9) ^ 3 +
        (3685937236408671327599487471899901952/34766048680461688907160722028970125 : ℝ) * (t - 8 / 9) ^ 2 +
        (8940959833837033658599879104457080832/2816049943117396801480018484346580125 : ℝ) * (t - 8 / 9) ^ 1 +
        (6033970609056756271912849276044594331/202755595904452569706561330872953769000 : ℝ) * (t - 8 / 9) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 19) * (1 + 2 * t ^ 18)) -
      (1 + 38 * t ^ 18 - 36 * t ^ 19) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_nineteenPos : 1 ≤ nineteenPos := by
  norm_num [nineteenPos, nineteenCap, maximumUpperNineteen]

lemma complementCap_le_nineteenPos : 1163 / 1000 ≤ nineteenPos := by
  norm_num [nineteenPos, nineteenCap, maximumUpperNineteen]

lemma one_add_negNineteen_le_nineteenPos : 1 + 17 / 125 ≤ nineteenPos := by
  norm_num [nineteenPos, nineteenCap, maximumUpperNineteen]

lemma capNormNineteen_le_nineteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormNineteen t ≤ nineteenPos := by
  by_cases hsmall : t ≤ 8 / 9
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormNineteen 0 = 1 := by norm_num [capNormNineteen]
      rw [h0]
      exact one_le_nineteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelNineteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (9 / 8 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fNineteen (1 / t) ≤ fNineteen r₀ := hmax hmem
      rw [fNineteen_inv_eq_capNormNineteen htpos] at hle
      have hup' : fNineteen r₀ ≤ nineteenCap := by simpa [nineteenCap] using hup
      dsimp [nineteenPos]
      linarith
  · have hlarge : 8 / 9 ≤ t := le_of_not_ge hsmall
    exact (capNormNineteen_le_complementCap hlarge).trans complementCap_le_nineteenPos


lemma power_mean_nineteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 18 + v ^ 18) ^ 19 ≤ 2 * (u ^ 19 + v ^ 19) ^ 18 := by
  have hfactor : 2 * (u ^ 19 + v ^ 19) ^ 18 - (u ^ 18 + v ^ 18) ^ 19 =
      (u - v) ^ 2 * (
        1 * u ^ 0 * v ^ 340 +
        2 * u ^ 1 * v ^ 339 +
        3 * u ^ 2 * v ^ 338 +
        4 * u ^ 3 * v ^ 337 +
        5 * u ^ 4 * v ^ 336 +
        6 * u ^ 5 * v ^ 335 +
        7 * u ^ 6 * v ^ 334 +
        8 * u ^ 7 * v ^ 333 +
        9 * u ^ 8 * v ^ 332 +
        10 * u ^ 9 * v ^ 331 +
        11 * u ^ 10 * v ^ 330 +
        12 * u ^ 11 * v ^ 329 +
        13 * u ^ 12 * v ^ 328 +
        14 * u ^ 13 * v ^ 327 +
        15 * u ^ 14 * v ^ 326 +
        16 * u ^ 15 * v ^ 325 +
        17 * u ^ 16 * v ^ 324 +
        18 * u ^ 17 * v ^ 323 +
        18 * u ^ 19 * v ^ 321 +
        36 * u ^ 20 * v ^ 320 +
        54 * u ^ 21 * v ^ 319 +
        72 * u ^ 22 * v ^ 318 +
        90 * u ^ 23 * v ^ 317 +
        108 * u ^ 24 * v ^ 316 +
        126 * u ^ 25 * v ^ 315 +
        144 * u ^ 26 * v ^ 314 +
        162 * u ^ 27 * v ^ 313 +
        180 * u ^ 28 * v ^ 312 +
        198 * u ^ 29 * v ^ 311 +
        216 * u ^ 30 * v ^ 310 +
        234 * u ^ 31 * v ^ 309 +
        252 * u ^ 32 * v ^ 308 +
        270 * u ^ 33 * v ^ 307 +
        288 * u ^ 34 * v ^ 306 +
        306 * u ^ 35 * v ^ 305 +
        153 * u ^ 36 * v ^ 304 +
        153 * u ^ 38 * v ^ 302 +
        306 * u ^ 39 * v ^ 301 +
        459 * u ^ 40 * v ^ 300 +
        612 * u ^ 41 * v ^ 299 +
        765 * u ^ 42 * v ^ 298 +
        918 * u ^ 43 * v ^ 297 +
        1071 * u ^ 44 * v ^ 296 +
        1224 * u ^ 45 * v ^ 295 +
        1377 * u ^ 46 * v ^ 294 +
        1530 * u ^ 47 * v ^ 293 +
        1683 * u ^ 48 * v ^ 292 +
        1836 * u ^ 49 * v ^ 291 +
        1989 * u ^ 50 * v ^ 290 +
        2142 * u ^ 51 * v ^ 289 +
        2295 * u ^ 52 * v ^ 288 +
        2448 * u ^ 53 * v ^ 287 +
        1632 * u ^ 54 * v ^ 286 +
        816 * u ^ 55 * v ^ 285 +
        816 * u ^ 57 * v ^ 283 +
        1632 * u ^ 58 * v ^ 282 +
        2448 * u ^ 59 * v ^ 281 +
        3264 * u ^ 60 * v ^ 280 +
        4080 * u ^ 61 * v ^ 279 +
        4896 * u ^ 62 * v ^ 278 +
        5712 * u ^ 63 * v ^ 277 +
        6528 * u ^ 64 * v ^ 276 +
        7344 * u ^ 65 * v ^ 275 +
        8160 * u ^ 66 * v ^ 274 +
        8976 * u ^ 67 * v ^ 273 +
        9792 * u ^ 68 * v ^ 272 +
        10608 * u ^ 69 * v ^ 271 +
        11424 * u ^ 70 * v ^ 270 +
        12240 * u ^ 71 * v ^ 269 +
        9180 * u ^ 72 * v ^ 268 +
        6120 * u ^ 73 * v ^ 267 +
        3060 * u ^ 74 * v ^ 266 +
        3060 * u ^ 76 * v ^ 264 +
        6120 * u ^ 77 * v ^ 263 +
        9180 * u ^ 78 * v ^ 262 +
        12240 * u ^ 79 * v ^ 261 +
        15300 * u ^ 80 * v ^ 260 +
        18360 * u ^ 81 * v ^ 259 +
        21420 * u ^ 82 * v ^ 258 +
        24480 * u ^ 83 * v ^ 257 +
        27540 * u ^ 84 * v ^ 256 +
        30600 * u ^ 85 * v ^ 255 +
        33660 * u ^ 86 * v ^ 254 +
        36720 * u ^ 87 * v ^ 253 +
        39780 * u ^ 88 * v ^ 252 +
        42840 * u ^ 89 * v ^ 251 +
        34272 * u ^ 90 * v ^ 250 +
        25704 * u ^ 91 * v ^ 249 +
        17136 * u ^ 92 * v ^ 248 +
        8568 * u ^ 93 * v ^ 247 +
        8568 * u ^ 95 * v ^ 245 +
        17136 * u ^ 96 * v ^ 244 +
        25704 * u ^ 97 * v ^ 243 +
        34272 * u ^ 98 * v ^ 242 +
        42840 * u ^ 99 * v ^ 241 +
        51408 * u ^ 100 * v ^ 240 +
        59976 * u ^ 101 * v ^ 239 +
        68544 * u ^ 102 * v ^ 238 +
        77112 * u ^ 103 * v ^ 237 +
        85680 * u ^ 104 * v ^ 236 +
        94248 * u ^ 105 * v ^ 235 +
        102816 * u ^ 106 * v ^ 234 +
        111384 * u ^ 107 * v ^ 233 +
        92820 * u ^ 108 * v ^ 232 +
        74256 * u ^ 109 * v ^ 231 +
        55692 * u ^ 110 * v ^ 230 +
        37128 * u ^ 111 * v ^ 229 +
        18564 * u ^ 112 * v ^ 228 +
        18564 * u ^ 114 * v ^ 226 +
        37128 * u ^ 115 * v ^ 225 +
        55692 * u ^ 116 * v ^ 224 +
        74256 * u ^ 117 * v ^ 223 +
        92820 * u ^ 118 * v ^ 222 +
        111384 * u ^ 119 * v ^ 221 +
        129948 * u ^ 120 * v ^ 220 +
        148512 * u ^ 121 * v ^ 219 +
        167076 * u ^ 122 * v ^ 218 +
        185640 * u ^ 123 * v ^ 217 +
        204204 * u ^ 124 * v ^ 216 +
        222768 * u ^ 125 * v ^ 215 +
        190944 * u ^ 126 * v ^ 214 +
        159120 * u ^ 127 * v ^ 213 +
        127296 * u ^ 128 * v ^ 212 +
        95472 * u ^ 129 * v ^ 211 +
        63648 * u ^ 130 * v ^ 210 +
        31824 * u ^ 131 * v ^ 209 +
        31824 * u ^ 133 * v ^ 207 +
        63648 * u ^ 134 * v ^ 206 +
        95472 * u ^ 135 * v ^ 205 +
        127296 * u ^ 136 * v ^ 204 +
        159120 * u ^ 137 * v ^ 203 +
        190944 * u ^ 138 * v ^ 202 +
        222768 * u ^ 139 * v ^ 201 +
        254592 * u ^ 140 * v ^ 200 +
        286416 * u ^ 141 * v ^ 199 +
        318240 * u ^ 142 * v ^ 198 +
        350064 * u ^ 143 * v ^ 197 +
        306306 * u ^ 144 * v ^ 196 +
        262548 * u ^ 145 * v ^ 195 +
        218790 * u ^ 146 * v ^ 194 +
        175032 * u ^ 147 * v ^ 193 +
        131274 * u ^ 148 * v ^ 192 +
        87516 * u ^ 149 * v ^ 191 +
        43758 * u ^ 150 * v ^ 190 +
        43758 * u ^ 152 * v ^ 188 +
        87516 * u ^ 153 * v ^ 187 +
        131274 * u ^ 154 * v ^ 186 +
        175032 * u ^ 155 * v ^ 185 +
        218790 * u ^ 156 * v ^ 184 +
        262548 * u ^ 157 * v ^ 183 +
        306306 * u ^ 158 * v ^ 182 +
        350064 * u ^ 159 * v ^ 181 +
        393822 * u ^ 160 * v ^ 180 +
        437580 * u ^ 161 * v ^ 179 +
        388960 * u ^ 162 * v ^ 178 +
        340340 * u ^ 163 * v ^ 177 +
        291720 * u ^ 164 * v ^ 176 +
        243100 * u ^ 165 * v ^ 175 +
        194480 * u ^ 166 * v ^ 174 +
        145860 * u ^ 167 * v ^ 173 +
        97240 * u ^ 168 * v ^ 172 +
        48620 * u ^ 169 * v ^ 171 +
        48620 * u ^ 171 * v ^ 169 +
        97240 * u ^ 172 * v ^ 168 +
        145860 * u ^ 173 * v ^ 167 +
        194480 * u ^ 174 * v ^ 166 +
        243100 * u ^ 175 * v ^ 165 +
        291720 * u ^ 176 * v ^ 164 +
        340340 * u ^ 177 * v ^ 163 +
        388960 * u ^ 178 * v ^ 162 +
        437580 * u ^ 179 * v ^ 161 +
        393822 * u ^ 180 * v ^ 160 +
        350064 * u ^ 181 * v ^ 159 +
        306306 * u ^ 182 * v ^ 158 +
        262548 * u ^ 183 * v ^ 157 +
        218790 * u ^ 184 * v ^ 156 +
        175032 * u ^ 185 * v ^ 155 +
        131274 * u ^ 186 * v ^ 154 +
        87516 * u ^ 187 * v ^ 153 +
        43758 * u ^ 188 * v ^ 152 +
        43758 * u ^ 190 * v ^ 150 +
        87516 * u ^ 191 * v ^ 149 +
        131274 * u ^ 192 * v ^ 148 +
        175032 * u ^ 193 * v ^ 147 +
        218790 * u ^ 194 * v ^ 146 +
        262548 * u ^ 195 * v ^ 145 +
        306306 * u ^ 196 * v ^ 144 +
        350064 * u ^ 197 * v ^ 143 +
        318240 * u ^ 198 * v ^ 142 +
        286416 * u ^ 199 * v ^ 141 +
        254592 * u ^ 200 * v ^ 140 +
        222768 * u ^ 201 * v ^ 139 +
        190944 * u ^ 202 * v ^ 138 +
        159120 * u ^ 203 * v ^ 137 +
        127296 * u ^ 204 * v ^ 136 +
        95472 * u ^ 205 * v ^ 135 +
        63648 * u ^ 206 * v ^ 134 +
        31824 * u ^ 207 * v ^ 133 +
        31824 * u ^ 209 * v ^ 131 +
        63648 * u ^ 210 * v ^ 130 +
        95472 * u ^ 211 * v ^ 129 +
        127296 * u ^ 212 * v ^ 128 +
        159120 * u ^ 213 * v ^ 127 +
        190944 * u ^ 214 * v ^ 126 +
        222768 * u ^ 215 * v ^ 125 +
        204204 * u ^ 216 * v ^ 124 +
        185640 * u ^ 217 * v ^ 123 +
        167076 * u ^ 218 * v ^ 122 +
        148512 * u ^ 219 * v ^ 121 +
        129948 * u ^ 220 * v ^ 120 +
        111384 * u ^ 221 * v ^ 119 +
        92820 * u ^ 222 * v ^ 118 +
        74256 * u ^ 223 * v ^ 117 +
        55692 * u ^ 224 * v ^ 116 +
        37128 * u ^ 225 * v ^ 115 +
        18564 * u ^ 226 * v ^ 114 +
        18564 * u ^ 228 * v ^ 112 +
        37128 * u ^ 229 * v ^ 111 +
        55692 * u ^ 230 * v ^ 110 +
        74256 * u ^ 231 * v ^ 109 +
        92820 * u ^ 232 * v ^ 108 +
        111384 * u ^ 233 * v ^ 107 +
        102816 * u ^ 234 * v ^ 106 +
        94248 * u ^ 235 * v ^ 105 +
        85680 * u ^ 236 * v ^ 104 +
        77112 * u ^ 237 * v ^ 103 +
        68544 * u ^ 238 * v ^ 102 +
        59976 * u ^ 239 * v ^ 101 +
        51408 * u ^ 240 * v ^ 100 +
        42840 * u ^ 241 * v ^ 99 +
        34272 * u ^ 242 * v ^ 98 +
        25704 * u ^ 243 * v ^ 97 +
        17136 * u ^ 244 * v ^ 96 +
        8568 * u ^ 245 * v ^ 95 +
        8568 * u ^ 247 * v ^ 93 +
        17136 * u ^ 248 * v ^ 92 +
        25704 * u ^ 249 * v ^ 91 +
        34272 * u ^ 250 * v ^ 90 +
        42840 * u ^ 251 * v ^ 89 +
        39780 * u ^ 252 * v ^ 88 +
        36720 * u ^ 253 * v ^ 87 +
        33660 * u ^ 254 * v ^ 86 +
        30600 * u ^ 255 * v ^ 85 +
        27540 * u ^ 256 * v ^ 84 +
        24480 * u ^ 257 * v ^ 83 +
        21420 * u ^ 258 * v ^ 82 +
        18360 * u ^ 259 * v ^ 81 +
        15300 * u ^ 260 * v ^ 80 +
        12240 * u ^ 261 * v ^ 79 +
        9180 * u ^ 262 * v ^ 78 +
        6120 * u ^ 263 * v ^ 77 +
        3060 * u ^ 264 * v ^ 76 +
        3060 * u ^ 266 * v ^ 74 +
        6120 * u ^ 267 * v ^ 73 +
        9180 * u ^ 268 * v ^ 72 +
        12240 * u ^ 269 * v ^ 71 +
        11424 * u ^ 270 * v ^ 70 +
        10608 * u ^ 271 * v ^ 69 +
        9792 * u ^ 272 * v ^ 68 +
        8976 * u ^ 273 * v ^ 67 +
        8160 * u ^ 274 * v ^ 66 +
        7344 * u ^ 275 * v ^ 65 +
        6528 * u ^ 276 * v ^ 64 +
        5712 * u ^ 277 * v ^ 63 +
        4896 * u ^ 278 * v ^ 62 +
        4080 * u ^ 279 * v ^ 61 +
        3264 * u ^ 280 * v ^ 60 +
        2448 * u ^ 281 * v ^ 59 +
        1632 * u ^ 282 * v ^ 58 +
        816 * u ^ 283 * v ^ 57 +
        816 * u ^ 285 * v ^ 55 +
        1632 * u ^ 286 * v ^ 54 +
        2448 * u ^ 287 * v ^ 53 +
        2295 * u ^ 288 * v ^ 52 +
        2142 * u ^ 289 * v ^ 51 +
        1989 * u ^ 290 * v ^ 50 +
        1836 * u ^ 291 * v ^ 49 +
        1683 * u ^ 292 * v ^ 48 +
        1530 * u ^ 293 * v ^ 47 +
        1377 * u ^ 294 * v ^ 46 +
        1224 * u ^ 295 * v ^ 45 +
        1071 * u ^ 296 * v ^ 44 +
        918 * u ^ 297 * v ^ 43 +
        765 * u ^ 298 * v ^ 42 +
        612 * u ^ 299 * v ^ 41 +
        459 * u ^ 300 * v ^ 40 +
        306 * u ^ 301 * v ^ 39 +
        153 * u ^ 302 * v ^ 38 +
        153 * u ^ 304 * v ^ 36 +
        306 * u ^ 305 * v ^ 35 +
        288 * u ^ 306 * v ^ 34 +
        270 * u ^ 307 * v ^ 33 +
        252 * u ^ 308 * v ^ 32 +
        234 * u ^ 309 * v ^ 31 +
        216 * u ^ 310 * v ^ 30 +
        198 * u ^ 311 * v ^ 29 +
        180 * u ^ 312 * v ^ 28 +
        162 * u ^ 313 * v ^ 27 +
        144 * u ^ 314 * v ^ 26 +
        126 * u ^ 315 * v ^ 25 +
        108 * u ^ 316 * v ^ 24 +
        90 * u ^ 317 * v ^ 23 +
        72 * u ^ 318 * v ^ 22 +
        54 * u ^ 319 * v ^ 21 +
        36 * u ^ 320 * v ^ 20 +
        18 * u ^ 321 * v ^ 19 +
        18 * u ^ 323 * v ^ 17 +
        17 * u ^ 324 * v ^ 16 +
        16 * u ^ 325 * v ^ 15 +
        15 * u ^ 326 * v ^ 14 +
        14 * u ^ 327 * v ^ 13 +
        13 * u ^ 328 * v ^ 12 +
        12 * u ^ 329 * v ^ 11 +
        11 * u ^ 330 * v ^ 10 +
        10 * u ^ 331 * v ^ 9 +
        9 * u ^ 332 * v ^ 8 +
        8 * u ^ 333 * v ^ 7 +
        7 * u ^ 334 * v ^ 6 +
        6 * u ^ 335 * v ^ 5 +
        5 * u ^ 336 * v ^ 4 +
        4 * u ^ 337 * v ^ 3 +
        3 * u ^ 338 * v ^ 2 +
        2 * u ^ 339 * v ^ 1 +
        1 * u ^ 340 * v ^ 0) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 19 + v ^ 19) ^ 18 - (u ^ 18 + v ^ 18) ^ 19 := by
    rw [hfactor]
    positivity
  linarith


variable {A : Type} [DecidableEq A]

lemma menuCoeff_nineteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 19 q a =
      19 / (∑ b ∈ t, (q a / q b) ^ 19) -
        18 / (∑ b ∈ t, (q a / q b) ^ 18) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-18 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-19 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 18 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 19 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-18 : ℝ) = ((q b) ^ 18)⁻¹ := by
    rw [show (-18 : ℝ) = -((18 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-19 : ℝ) = ((q b) ^ 19)⁻¹ := by
    rw [show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 18) =
      q a ^ 18 * ∑ b ∈ t, q b ^ (-18 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 18) = ∑ b ∈ t, q a ^ 18 * ((q b) ^ 18)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 18 * ∑ b ∈ t, ((q b) ^ 18)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 18 * ∑ b ∈ t, q b ^ (-18 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 19) =
      q a ^ 19 * ∑ b ∈ t, q b ^ (-19 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 19) = ∑ b ∈ t, q a ^ 19 * ((q b) ^ 19)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 19 * ∑ b ∈ t, ((q b) ^ 19)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 19 * ∑ b ∈ t, q b ^ (-19 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-nineteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_nineteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 19 q a =
      19 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19) -
        18 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 18) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 18) =
          (q a / q a) ^ 18 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 18) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 18 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 19) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 19) =
          (q a / q a) ^ 19 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 19) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_nineteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-nineteen coefficient on at most three actions is at most
`nineteenPos`. -/
lemma menuCoeff_nineteen_le_nineteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 19 q a ≤ nineteenPos := by
  classical
  rw [menuCoeff_nineteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormNineteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 18) (c := nineteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_nineteen_two hu hv)
      (fun u hu => by simpa [capNormNineteen] using capNormNineteen_le_nineteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionNineteenTight

namespace SafeAgents.Rough.Cap4.ThreeActionNineteenTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_eighteen_div_sum_neg_nineteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-18 : ℝ)) / (∑ a ∈ t, q a ^ (-19 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-19 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-19 : ℝ) ≤ q a ^ (-18 : ℝ) := by
    intro a ha
    rw [show (-18 : ℝ) = 1 + (-19) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_nineteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 19 q a =
      (q a ^ (-19 : ℝ) / (∑ b ∈ t, q b ^ (-19 : ℝ))) *
        (19 - 18 * q a / ((∑ b ∈ t, q b ^ (-18 : ℝ)) /
          (∑ b ∈ t, q b ^ (-19 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-18 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-19 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-18 : ℝ) = q a * q a ^ (-19 : ℝ) := by
    rw [show (-18 : ℝ) = 1 + (-19) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 361/324`. -/
lemma rpow_neg_nineteen_mul_le {x : ℝ} (hx : 19 / 18 ≤ x) :
    x ^ (-19 : ℝ) * (18 * x - 19) ≤ (18 / 19) ^ 37 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-19 : ℝ) = (x ^ (19 : ℕ))⁻¹ := by
    rw [show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (19 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (18 / 19 : ℝ) ^ 37 * x ^ 19 - (18 * x - 19) =
      ((324 * x - 361) ^ 2 * (
        (265456074833292280954988944586975024775168 : ℝ) * x ^ 17 +
        (591541006264311811263895117258629530517504 : ℝ) * x ^ 16 +
        (988640292876928536417898783936876206096384 : ℝ) * x ^ 15 +
        (1468720764315107825707248810704577409056768 : ℝ) * x ^ 14 +
        (2045556311411087673920975388365557271101440 : ℝ) * x ^ 13 +
        (2734984549701491297353600426666541388398592 : ℝ) * x ^ 12 +
        (3555198537600652524903574217174048399425536 : ℝ) * x ^ 11 +
        (4527078208373317677214075105466777679691776 : ℝ) * x ^ 10 +
        (5674566782023498894007920531505231744335872 : ℝ) * x ^ 9 +
        (7025098108060641634900066227274995403653120 : ℝ) * x ^ 8 +
        (8610081662687903682774124379169446527131648 : ℝ) * x ^ 7 +
        (10465452795388327371991444110707643758567424 : ℝ) * x ^ 6 +
        (12632296802663945565009219961818665678744064 : ℝ) * x ^ 5 +
        (15157556514877393372639268206797610717087488 : ℝ) * x ^ 4 +
        (18094834331583131638633517932056671524036320 : ℝ) * x ^ 3 +
        (21505301049223079906326584274806447473834112 : ℝ) * x ^ 2 +
        (25458725412631566625217254570695827188834866 : ℝ) * x ^ 1 +
        (30034640110980377619945846078500632729311721 : ℝ) * x ^ 0) /
        206007596521214410095208558252435839890349094339) := by
    ring_nf
  have hnonneg : 0 ≤ (18 / 19 : ℝ) ^ 37 * x ^ 19 - (18 * x - 19) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_nineteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 19 q a ≤ (18 / 19) ^ 37 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-18 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-19 : ℝ)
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
    exact min_le_sum_neg_eighteen_div_sum_neg_nineteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-19 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 19 q a =
      (q a ^ (-19 : ℝ) / Z₁₁) * (19 - 18 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_nineteen_eq_ratio ht hq ha
  have hM : 0 ≤ (18 / 19 : ℝ) ^ 37 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 19 q a
  · linarith
  have hcneg : menuCoeff t 19 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-19 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 19 - 18 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-19 : ℝ) / Z₁₁) * (19 - 18 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (19 : ℝ) / 18 < q a / μ := by
    have h1 : 19 < (18 * q a) / μ := by linarith [hbracket]
    have h2 : 19 * μ < 18 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 19 / 18 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-19 : ℝ) = q a₀ ^ (-19 : ℝ) * x ^ (-19 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-19 : ℝ) / Z₁₁ ≤ x ^ (-19 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-19 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 18 * q a / q a₀ - 19 = 18 * x - 19 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-19 : ℝ) / Z₁₁) * (19 - 18 * q a / μ)) =
        (q a ^ (-19 : ℝ) / Z₁₁) * (18 * q a / μ - 19) := by ring
    _ ≤ (q a ^ (-19 : ℝ) / Z₁₁) * (18 * q a / q a₀ - 19) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 18 * q a / μ = 18 * (q a / μ) := by ring
      have h2q0 : 18 * q a / q a₀ = 18 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-19 : ℝ) / Z₁₁) * (18 * x - 19) := by rw [hfactor]
    _ ≤ x ^ (-19 : ℝ) * (18 * x - 19) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (18 / 19) ^ 37 := rpow_neg_nineteen_mul_le hx

lemma neg_nineteen_constant_le_17_125 : (18 / 19 : ℝ) ^ 37 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_nineteen_le_nineteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 19 q a|) ≤ nineteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * nineteenPos - 1 = nineteenCap := by
    dsimp [nineteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 19 q a) ht hcard (sum_menuCoeff ht hq)
    (P := nineteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_nineteen_le_nineteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_nineteen_le ht hq ha₀ hmin ha).trans
      neg_nineteen_constant_le_17_125)
    one_le_nineteenPos one_add_negNineteen_le_nineteenPos

lemma menuMeanBound_fin_three_nineteen_nineteenCap :
    MenuMeanBound (Fin 3) 3 19 nineteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_nineteen_le_nineteenCap ht hcard hq

lemma universalMenuBound_three_nineteen_nineteenCap :
    UniversalMenuBound 3 19 nineteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_nineteen_le_nineteenCap ht hcard hq

lemma sharpMenuConstant_three_nineteen_le_nineteenCap :
    sharpMenuConstant 3 19 ≤ nineteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_nineteen_nineteenCap

noncomputable def nineteenRationalWitnessValue : ℝ := fNineteen maximizerUpperNineteen

lemma sum_abs_menuCoeff_nineteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 19
      (witnessQ maximizerUpperNineteen) a|) = nineteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_nineteen_twoLevel_of_nine_eighths_le
    (by norm_num [maximizerUpperNineteen] : 9 / 8 ≤ maximizerUpperNineteen)]
  rfl

lemma nineteenRationalWitnessValue_le_sharpMenuConstant :
    nineteenRationalWitnessValue ≤ sharpMenuConstant 3 19 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 19) (c := nineteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperNineteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperNineteen]) i)
    sum_abs_menuCoeff_nineteen_twoLevel_maximizerUpper

lemma nineteenWitnessValue_le_nineteenRationalWitnessValue :
    nineteenWitnessValue ≤ nineteenRationalWitnessValue := by
  norm_num [nineteenWitnessValue, maximumLowerNineteen, nineteenRationalWitnessValue,
    fNineteen, fNineteenNum, fNineteenDen, maximizerUpperNineteen]

lemma nineteenWitnessValue_le_sharpMenuConstant :
    nineteenWitnessValue ≤ sharpMenuConstant 3 19 :=
  nineteenWitnessValue_le_nineteenRationalWitnessValue.trans
    nineteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_nineteen_bracket_nineteenCap :
    nineteenWitnessValue ≤ sharpMenuConstant 3 19 ∧
      sharpMenuConstant 3 19 ≤ nineteenCap :=
  ⟨nineteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_nineteen_le_nineteenCap⟩

lemma nineteenCap_bracket_width :
    nineteenCap - nineteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [nineteenCap, nineteenWitnessValue, maximumUpperNineteen, maximumLowerNineteen]

lemma nineteenCap_eq_explicit : nineteenCap = 1327082788499089 / 1000000000000000 := by
  rfl

lemma nineteenPos_eq_explicit : nineteenPos = 2327082788499089 / 2000000000000000 := by
  norm_num [nineteenPos, nineteenCap, maximumUpperNineteen]

lemma nineteenCap_lt_four_thirds : nineteenCap < 4 / 3 := by
  norm_num [nineteenCap, maximumUpperNineteen]

lemma sharpMenuConstant_three_nineteen_lt_four_thirds :
    sharpMenuConstant 3 19 < 4 / 3 :=
  sharpMenuConstant_three_nineteen_le_nineteenCap.trans_lt nineteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_nineteen_explicit :
    MenuMeanBound (Fin 3) 3 19 (1327082788499089 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_nineteen_le_nineteenCap (A := Fin 3) ht hcard hq
  norm_num [nineteenCap, maximumUpperNineteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_nineteen_bracket_explicit :
    (1327082788499088 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 19 ∧
      sharpMenuConstant 3 19 ≤ 1327082788499089 / 1000000000000000 := by
  simpa only [nineteenWitnessValue, nineteenCap, maximumLowerNineteen, maximumUpperNineteen] using
    sharpMenuConstant_three_nineteen_bracket_nineteenCap

end SafeAgents.Rough.Cap4.ThreeActionNineteenTight

import Trial.Rules.RoughCapThreeNineteen
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty: exact two-level scalar classification

The exponent-twenty maximizer lies in `[9/8, 3/2)`, so the classified domain is
`[9/8, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyNum (r : ℝ) : ℝ :=
  r ^ 39 + 78 * r ^ 20 - 78 * r ^ 19 - 4

noncomputable def fTwentyDen (r : ℝ) : ℝ := (r ^ 20 + 2) * (r ^ 19 + 2)

noncomputable def fTwenty (r : ℝ) : ℝ := fTwentyNum r / fTwentyDen r

noncomputable def critTwenty (r : ℝ) : ℝ :=
  361 * r ^ 40 - 400 * r ^ 39 - 156 * r ^ 20 - 1600 * r + 1444

noncomputable def critTwentyDeriv (r : ℝ) : ℝ :=
  14440 * r ^ 39 - 15600 * r ^ 38 - 3120 * r ^ 19 - 1600

noncomputable def capNormTwenty (t : ℝ) : ℝ :=
  20 / (1 + 2 * t ^ 20) - 19 / (1 + 2 * t ^ 19)

lemma menuCoeff_twenty_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 20 (witnessQ r) a =
      if a = 0 then
        r ^ 19 * (r ^ 20 + 40 * r - 38) / ((r ^ 20 + 2) * (r ^ 19 + 2))
      else
        (-19 * r ^ 20 + 20 * r ^ 19 + 2) / ((r ^ 20 + 2) * (r ^ 19 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyDeriv_pos_of_nine_eighths_le {r : ℝ} (hr : 9 / 8 ≤ r) :
    0 < critTwentyDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 19 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 19).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 19)
  have hlin : (645 : ℝ) ≤ 14440 * r - 15600 := by linarith
  have h38 : (8 : ℝ) * r ^ 19 ≤ r ^ 38 := by
    calc
      (8 : ℝ) * r ^ 19 ≤ r ^ 19 * r ^ 19 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 19)
      _ = r ^ 38 := by ring
  have hmul : (645 : ℝ) * (8 * r ^ 19) ≤
      (14440 * r - 15600) * r ^ 38 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 19)
    · linarith
  have hid : (14440 * r - 15600) * r ^ 38 =
      14440 * r ^ 39 - 15600 * r ^ 38 := by ring
  unfold critTwentyDeriv
  rw [← hid]
  linarith



lemma twenty_negative_numerator_neg {r : ℝ} (hr : 9 / 8 ≤ r) :
    -19 * r ^ 20 + 20 * r ^ 19 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 19 :=
    (by norm_num : (8 : ℝ) ≤ (9 / 8 : ℝ) ^ 19).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hr 19)
  have hlin : (5 / 4 : ℝ) ≤ 19 * r - 20 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 19 * (19 * r - 20) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -19 * r ^ 20 + 20 * r ^ 19 + 2 =
      2 - r ^ 19 * (19 * r - 20) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyDen r := by
  unfold fTwentyDen
  positivity

lemma fTwenty_inv_eq_capNormTwenty {t : ℝ} (ht : 0 < t) :
    fTwenty (1 / t) = 2 * capNormTwenty t - 1 := by
  unfold fTwenty fTwentyNum fTwentyDen capNormTwenty
  field_simp [ht.ne']
  ring

/-- On `r ≥ 9/8`, the exponent-twenty absolute coefficient sum is `fTwenty`. -/
lemma sum_abs_menuCoeff_twenty_twoLevel_of_nine_eighths_le {r : ℝ}
    (hr : 9 / 8 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 20
      (witnessQ r) a|) = fTwenty r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 20 + 2) * (r ^ 19 + 2) := by positivity
  have hc0num : 0 < r ^ 19 * (r ^ 20 + 40 * r - 38) := by
    apply mul_pos (pow_pos hrpos 19)
    nlinarith [pow_pos hrpos 20]
  have hc0 : 0 < r ^ 19 * (r ^ 20 + 40 * r - 38) /
      ((r ^ 20 + 2) * (r ^ 19 + 2)) := div_pos hc0num hD
  have hcrnum : -19 * r ^ 20 + 20 * r ^ 19 + 2 < 0 :=
    twenty_negative_numerator_neg hr
  have hcr : (-(19 * r ^ 20) + 20 * r ^ 19 + 2) /
      ((r ^ 20 + 2) * (r ^ 19 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twenty_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwenty fTwentyNum fTwentyDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyNum (r : ℝ) :
    HasDerivAt fTwentyNum (39 * r ^ 38 + 1560 * r ^ 19 - 1482 * r ^ 18) r := by
  unfold fTwentyNum
  convert (((hasDerivAt_pow 39 r).add ((hasDerivAt_pow 20 r).const_mul (78 : ℝ))).sub
    ((hasDerivAt_pow 19 r).const_mul (78 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwenty {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwenty
      (-4 * r ^ 18 * critTwenty r / ((r ^ 20 + 2) ^ 2 * (r ^ 19 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyNum (39 * r ^ 38 + 1560 * r ^ 19 - 1482 * r ^ 18) r :=
    hasDerivAt_fTwentyNum r
  have hD : HasDerivAt fTwentyDen
      ((20 * r ^ 19) * (r ^ 19 + 2) + (r ^ 20 + 2) * (19 * r ^ 18)) r := by
    unfold fTwentyDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 20 + 2) (20 * r ^ 19) r := by
      simpa using (hasDerivAt_pow 20 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 19 + 2) (19 * r ^ 18) r := by
      simpa using (hasDerivAt_pow 19 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyDen r ≠ 0 := (fTwentyDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwenty
  refine h.congr_deriv ?_
  unfold critTwenty fTwentyNum fTwentyDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwenty (r : ℝ) :
    HasDerivAt critTwenty (critTwentyDeriv r) r := by
  unfold critTwenty critTwentyDeriv
  convert (((((hasDerivAt_pow 40 r).const_mul (361 : ℝ)).sub
    ((hasDerivAt_pow 39 r).const_mul (400 : ℝ))).sub
    ((hasDerivAt_pow 20 r).const_mul (156 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (1600 : ℝ))) |>.add_const 1444 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwenty : StrictMonoOn critTwenty (Set.Ici (9 / 8 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (9 / 8 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwenty r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwenty r).hasDerivWithinAt
  · intro r hr
    have hr' : 9 / 8 ≤ r := interior_subset hr
    exact critTwentyDeriv_pos_of_nine_eighths_le hr'


noncomputable def maximizerLowerTwenty : ℝ := 1145872266613564177 / 1000000000000000000
noncomputable def maximizerUpperTwenty : ℝ := 1145872266613564178 / 1000000000000000000

lemma maximizerTwenty_interval_width :
    maximizerUpperTwenty - maximizerLowerTwenty = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwenty, maximizerLowerTwenty]

lemma critTwenty_lower_neg : critTwenty maximizerLowerTwenty < 0 := by
  norm_num [critTwenty, maximizerLowerTwenty]

lemma critTwenty_upper_pos : 0 < critTwenty maximizerUpperTwenty := by
  norm_num [critTwenty, maximizerUpperTwenty]

lemma exists_critTwenty_root :
    ∃ r ∈ Ioo maximizerLowerTwenty maximizerUpperTwenty, critTwenty r = 0 := by
  have hcont : ContinuousOn critTwenty
      (Icc maximizerLowerTwenty maximizerUpperTwenty) := by
    unfold critTwenty
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwenty maximizerLowerTwenty)
      (critTwenty maximizerUpperTwenty) := by
    constructor
    · exact critTwenty_lower_neg.le
    · exact critTwenty_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwenty, maximizerUpperTwenty] :
      maximizerLowerTwenty ≤ maximizerUpperTwenty) hcont hzero
  have hrlow : r ≠ maximizerLowerTwenty := by
    intro h
    subst r
    exact (ne_of_lt critTwenty_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwenty := by
    intro h
    subst r
    exact (ne_of_gt critTwenty_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwenty_neg_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwenty r₀ = 0) : critTwenty r < 0 := by
  have hlt := strictMonoOn_critTwenty hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwenty_pos_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwenty r₀ = 0) : 0 < critTwenty r := by
  have hlt := strictMonoOn_critTwenty hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwenty_Ici : ContinuousOn fTwenty (Set.Ici (9 / 8 : ℝ)) := by
  intro r hr
  change 9 / 8 ≤ r at hr
  exact (hasDerivAt_fTwenty (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwenty_pos_of_lt_root {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r < r₀) (hroot : critTwenty r₀ = 0) : 0 < deriv fTwenty r := by
  rw [(hasDerivAt_fTwenty (by linarith : 0 < r)).deriv]
  have hcrit := critTwenty_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 18 * critTwenty r := by
    have hpos : 0 < (4 * r ^ 18) * (-critTwenty r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwenty_neg_of_root_lt {r r₀ : ℝ} (hr : 9 / 8 ≤ r) (hr₀ : 9 / 8 ≤ r₀)
    (h : r₀ < r) (hroot : critTwenty r₀ = 0) : deriv fTwenty r < 0 := by
  rw [(hasDerivAt_fTwenty (by linarith : 0 < r)).deriv]
  have hcrit := critTwenty_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 18 * critTwenty r < 0 := by
    have hpos : 0 < (4 * r ^ 18) * critTwenty r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwenty_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwenty maximizerUpperTwenty,
      critTwenty r₀ = 0 ∧
      IsMaxOn fTwenty (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwenty r < fTwenty r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwenty_root
  have hr₀2 : 9 / 8 ≤ r₀ := by
    have hlow : 9 / 8 ≤ maximizerLowerTwenty := by
      norm_num [maximizerLowerTwenty]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwenty (Icc (9 / 8 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (9 / 8 : ℝ) r₀)
    · exact continuousOn_fTwenty_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwenty_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwenty (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwenty_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 9 / 8 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwenty_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentyNum (r : ℝ) : ℝ :=
  39 * r ^ 20 + 1560 * r - 1482

noncomputable def criticalValueTwentyDen (r : ℝ) : ℝ :=
  39 * r ^ 20 + 40 * r + 38

noncomputable def criticalValueTwenty (r : ℝ) : ℝ :=
  criticalValueTwentyNum r / criticalValueTwentyDen r

lemma criticalValueTwentyDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyDen r := by
  unfold criticalValueTwentyDen
  positivity

lemma fTwenty_eq_criticalValueTwenty_of_critTwenty_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwenty r = 0) : fTwenty r = criticalValueTwenty r := by
  have hD : 0 < fTwentyDen r := fTwentyDen_pos hr
  have hB : 0 < criticalValueTwentyDen r := criticalValueTwentyDen_pos hr.le
  change fTwentyNum r / fTwentyDen r = criticalValueTwentyNum r / criticalValueTwentyDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyNum r * criticalValueTwentyDen r -
      criticalValueTwentyNum r * fTwentyDen r = 4 * critTwenty r := by
    unfold fTwentyNum fTwentyDen criticalValueTwentyNum criticalValueTwentyDen critTwenty
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyNum (r : ℝ) :
    HasDerivAt criticalValueTwentyNum (780 * r ^ 19 + 1560) r := by
  unfold criticalValueTwentyNum
  convert (((hasDerivAt_pow 20 r).const_mul (39 : ℝ)).add
    ((hasDerivAt_id r).const_mul (1560 : ℝ))) |>.sub_const 1482 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyDen (r : ℝ) :
    HasDerivAt criticalValueTwentyDen (780 * r ^ 19 + 40) r := by
  unfold criticalValueTwentyDen
  convert (((hasDerivAt_pow 20 r).const_mul (39 : ℝ)).add
    ((hasDerivAt_id r).const_mul (40 : ℝ))) |>.add_const 38 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwenty {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwenty
      (59280 * (-19 * r ^ 20 + 20 * r ^ 19 + 2) / (criticalValueTwentyDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyNum (780 * r ^ 19 + 1560) r :=
    hasDerivAt_criticalValueTwentyNum r
  have hD : HasDerivAt criticalValueTwentyDen (780 * r ^ 19 + 40) r :=
    hasDerivAt_criticalValueTwentyDen r
  have hne : criticalValueTwentyDen r ≠ 0 := (criticalValueTwentyDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwenty
  refine h.congr_deriv ?_
  have hB : 0 < 39 * r ^ 20 + 40 * r + 38 := by positivity
  unfold criticalValueTwentyNum criticalValueTwentyDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwenty :
    StrictAntiOn criticalValueTwenty (Set.Ici (9 / 8 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (9 / 8 : ℝ))
  · intro r hr
    change 9 / 8 ≤ r at hr
    exact (hasDerivAt_criticalValueTwenty (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 9 / 8 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwenty hr0).deriv]
    have hnum : 59280 * (-19 * r ^ 20 + 20 * r ^ 19 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twenty_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyDen_pos hr0))


noncomputable def maximumLowerTwenty : ℝ := 1327107391470229 / 1000000000000000
noncomputable def maximumUpperTwenty : ℝ := 1327107391470230 / 1000000000000000
noncomputable def twentyWitnessValue : ℝ := maximumLowerTwenty
noncomputable def twentyCap : ℝ := maximumUpperTwenty
noncomputable def twentyPos : ℝ := (twentyCap + 1) / 2

lemma maximumLowerTwenty_le_criticalValueTwenty_upper :
    maximumLowerTwenty ≤ criticalValueTwenty maximizerUpperTwenty := by
  norm_num [maximumLowerTwenty, criticalValueTwenty, criticalValueTwentyNum,
    criticalValueTwentyDen, maximizerUpperTwenty]

lemma criticalValueTwenty_lower_le_maximumUpperTwenty :
    criticalValueTwenty maximizerLowerTwenty ≤ maximumUpperTwenty := by
  norm_num [maximumUpperTwenty, criticalValueTwenty, criticalValueTwentyNum,
    criticalValueTwentyDen, maximizerLowerTwenty]

lemma fTwenty_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwenty maximizerUpperTwenty)
    (hroot : critTwenty r₀ = 0) :
    maximumLowerTwenty ≤ fTwenty r₀ ∧ fTwenty r₀ ≤ maximumUpperTwenty := by
  have hLdom : 9 / 8 ≤ maximizerLowerTwenty := by
    norm_num [maximizerLowerTwenty]
  have hUdom : 9 / 8 ≤ maximizerUpperTwenty := by
    norm_num [maximizerUpperTwenty]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwenty_eq_criticalValueTwenty_of_critTwenty_eq_zero hrpos hroot
  have hlower : criticalValueTwenty maximizerUpperTwenty ≤ fTwenty r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwenty hrdom hUdom hr₀.2).le
  have hupper : fTwenty r₀ ≤ criticalValueTwenty maximizerLowerTwenty := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwenty hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwenty_le_criticalValueTwenty_upper.trans hlower,
    hupper.trans criticalValueTwenty_lower_le_maximumUpperTwenty⟩

theorem exists_twoLevelTwenty_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwenty maximizerUpperTwenty,
      critTwenty r₀ = 0 ∧
      IsMaxOn fTwenty (Set.Ici (9 / 8 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (9 / 8 : ℝ), r ≠ r₀ → fTwenty r < fTwenty r₀) ∧
      maximumLowerTwenty ≤ fTwenty r₀ ∧ fTwenty r₀ ≤ maximumUpperTwenty := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwenty_unique_maximizer
  have hbounds := fTwenty_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwenty_value_width :
    maximumUpperTwenty - maximumLowerTwenty = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwenty, maximumLowerTwenty]

lemma fTwenty_le_sharpMenuConstant {r : ℝ} (hr : 9 / 8 ≤ r) :
    fTwenty r ≤ sharpMenuConstant 3 20 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 20) (c := fTwenty r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twenty_twoLevel_of_nine_eighths_le hr)

lemma maximumLowerTwenty_le_sharpMenuConstant :
    maximumLowerTwenty ≤ sharpMenuConstant 3 20 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwenty_root
  have hLdom : 9 / 8 ≤ maximizerLowerTwenty := by
    norm_num [maximizerLowerTwenty]
  have hrdom : 9 / 8 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwenty_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwenty_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `8/9` is nonnegative. -/
lemma capNormTwenty_le_complementCap {t : ℝ} (ht : 8 / 9 ≤ t) :
    capNormTwenty t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 20 := by positivity
  have hB : 0 < 1 + 2 * t ^ 19 := by positivity
  have hg : capNormTwenty t =
      (1 + 40 * t ^ 19 - 38 * t ^ 20) /
        ((1 + 2 * t ^ 20) * (1 + 2 * t ^ 19)) := by
    unfold capNormTwenty
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 8 / 9 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 20) * (1 + 2 * t ^ 19)) -
        (1 + 40 * t ^ 19 - 38 * t ^ 20) =
        (1163 / 250 : ℝ) * (t - 8 / 9) ^ 39 +
        (60476 / 375 : ℝ) * (t - 8 / 9) ^ 38 +
        (9192352 / 3375 : ℝ) * (t - 8 / 9) ^ 37 +
        (2720936192 / 91125 : ℝ) * (t - 8 / 9) ^ 36 +
        (21767489536 / 91125 : ℝ) * (t - 8 / 9) ^ 35 +
        (1218979414016 / 820125 : ℝ) * (t - 8 / 9) ^ 34 +
        (165781200306176 / 22143375 : ℝ) * (t - 8 / 9) ^ 33 +
        (2084106518134784 / 66430125 : ℝ) * (t - 8 / 9) ^ 32 +
        (66691408580313088 / 597871125 : ℝ) * (t - 8 / 9) ^ 31 +
        (16539469327917645824 / 48427561125 : ℝ) * (t - 8 / 9) ^ 30 +
        (132315754623341166592 / 145282683375 : ℝ) * (t - 8 / 9) ^ 29 +
        (2790659552055922786304 / 1307544150375 : ℝ) * (t - 8 / 9) ^ 28 +
        (156276934915131676033024 / 35303692060125 : ℝ) * (t - 8 / 9) ^ 27 +
        (96170421486234877558784 / 11767897353375 : ℝ) * (t - 8 / 9) ^ 26 +
        (1428817690652632466587648 / 105911076180375 : ℝ) * (t - 8 / 9) ^ 25 +
        (11430541525221059732701184 / 571919811374025 : ℝ) * (t - 8 / 9) ^ 24 +
        (45722166100884238930804736 / 1715759434122075 : ℝ) * (t - 8 / 9) ^ 23 +
        (494875209562511762545180672 / 15441834907098675 : ℝ) * (t - 8 / 9) ^ 22 +
        (43549018441501035103975899136 / 1250788627474992675 : ℝ) * (t - 8 / 9) ^ 21 +
        (2567100037472734937622498910003 / 75047317648499560500 : ℝ) * (t - 8 / 9) ^ 20 +
        (20536800734342321682169617361427 / 675425858836496044500 : ℝ) * (t - 8 / 9) ^ 19 +
        (111485511909785515224023659725718 / 4559124547146348300375 : ℝ) * (t - 8 / 9) ^ 18 +
        (81080478330035092118840774897584 / 4559124547146348300375 : ℝ) * (t - 8 / 9) ^ 17 +
        (479435613244863548475592900485248 / 41032120924317134703375 : ℝ) * (t - 8 / 9) ^ 16 +
        (7671189944881815337300858944008192 / 1107867264956562636991125 : ℝ) * (t - 8 / 9) ^ 15 +
        (2455041006793940326430499287302144 / 664720358973937582194675 : ℝ) * (t - 8 / 9) ^ 14 +
        (10579233239567753375754335453708288 / 5982483230765438239752075 : ℝ) * (t - 8 / 9) ^ 13 +
        (44054773921349777054112028725084160 / 58149737003040059690390169 : ℝ) * (t - 8 / 9) ^ 12 +
        (1262194865714471200951342217887219712 / 4361230275228004476779262675 : ℝ) * (t - 8 / 9) ^ 11 +
        (19282362934014461827391630779376205824 / 196255362385260201455066820375 : ℝ) * (t - 8 / 9) ^ 10 +
        (156694929519670430534931760525172801536 / 5298894784402025439286804150125 : ℝ) * (t - 8 / 9) ^ 9 +
        (41786978859609241518776406266397851648 / 5298894784402025439286804150125 : ℝ) * (t - 8 / 9) ^ 8 +
        (88951387877672539543592002426740146176 / 47690053059618228953581237351125 : ℝ) * (t - 8 / 9) ^ 7 +
        (503094051529418250925622987126814539776 / 1287631432609692181746693408480375 : ℝ) * (t - 8 / 9) ^ 6 +
        (55203254375771277427510589632079200256 / 772578859565815309048016045088225 : ℝ) * (t - 8 / 9) ^ 5 +
        (379823948766139224540304981815940087808 / 34766048680461688907160722028970125 : ℝ) * (t - 8 / 9) ^ 4 +
        (3588593291209194679687160685456013656064 / 2816049943117396801480018484346580125 : ℝ) * (t - 8 / 9) ^ 3 +
        (793070961112011849271171321610387849216 / 8448149829352190404440055453039740375 : ℝ) * (t - 8 / 9) ^ 2 +
        (167048853336037517415818917398647406592 / 76033348464169713639960499077357663375 : ℝ) * (t - 8 / 9) ^ 1 +
        (245913584390229873994494429051313208587 / 16423203268260658146231467800709255289000 : ℝ) * (t - 8 / 9) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 20) * (1 + 2 * t ^ 19)) -
      (1 + 40 * t ^ 19 - 38 * t ^ 20) := by
    rw [hcert]
    positivity
  linarith



lemma one_le_twentyPos : 1 ≤ twentyPos := by
  norm_num [twentyPos, twentyCap, maximumUpperTwenty]

lemma complementCap_le_twentyPos : 1163 / 1000 ≤ twentyPos := by
  norm_num [twentyPos, twentyCap, maximumUpperTwenty]

lemma one_add_negTwenty_le_twentyPos : 1 + 18 / 125 ≤ twentyPos := by
  norm_num [twentyPos, twentyCap, maximumUpperTwenty]

lemma capNormTwenty_le_twentyPos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwenty t ≤ twentyPos := by
  by_cases hsmall : t ≤ 8 / 9
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwenty 0 = 1 := by norm_num [capNormTwenty]
      rw [h0]
      exact one_le_twentyPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwenty_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (9 / 8 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwenty (1 / t) ≤ fTwenty r₀ := hmax hmem
      rw [fTwenty_inv_eq_capNormTwenty htpos] at hle
      have hup' : fTwenty r₀ ≤ twentyCap := by simpa [twentyCap] using hup
      dsimp [twentyPos]
      linarith
  · have hlarge : 8 / 9 ≤ t := le_of_not_ge hsmall
    exact (capNormTwenty_le_complementCap hlarge).trans complementCap_le_twentyPos


lemma power_mean_twenty_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 19 + v ^ 19) ^ 20 ≤ 2 * (u ^ 20 + v ^ 20) ^ 19 := by
  have hfactor : 2 * (u ^ 20 + v ^ 20) ^ 19 - (u ^ 19 + v ^ 19) ^ 20 =
      (u - v) ^ 2 * (
        1 * u ^ 378 * v ^ 0 +
        2 * u ^ 377 * v ^ 1 +
        3 * u ^ 376 * v ^ 2 +
        4 * u ^ 375 * v ^ 3 +
        5 * u ^ 374 * v ^ 4 +
        6 * u ^ 373 * v ^ 5 +
        7 * u ^ 372 * v ^ 6 +
        8 * u ^ 371 * v ^ 7 +
        9 * u ^ 370 * v ^ 8 +
        10 * u ^ 369 * v ^ 9 +
        11 * u ^ 368 * v ^ 10 +
        12 * u ^ 367 * v ^ 11 +
        13 * u ^ 366 * v ^ 12 +
        14 * u ^ 365 * v ^ 13 +
        15 * u ^ 364 * v ^ 14 +
        16 * u ^ 363 * v ^ 15 +
        17 * u ^ 362 * v ^ 16 +
        18 * u ^ 361 * v ^ 17 +
        19 * u ^ 360 * v ^ 18 +
        19 * u ^ 358 * v ^ 20 +
        38 * u ^ 357 * v ^ 21 +
        57 * u ^ 356 * v ^ 22 +
        76 * u ^ 355 * v ^ 23 +
        95 * u ^ 354 * v ^ 24 +
        114 * u ^ 353 * v ^ 25 +
        133 * u ^ 352 * v ^ 26 +
        152 * u ^ 351 * v ^ 27 +
        171 * u ^ 350 * v ^ 28 +
        190 * u ^ 349 * v ^ 29 +
        209 * u ^ 348 * v ^ 30 +
        228 * u ^ 347 * v ^ 31 +
        247 * u ^ 346 * v ^ 32 +
        266 * u ^ 345 * v ^ 33 +
        285 * u ^ 344 * v ^ 34 +
        304 * u ^ 343 * v ^ 35 +
        323 * u ^ 342 * v ^ 36 +
        342 * u ^ 341 * v ^ 37 +
        171 * u ^ 340 * v ^ 38 +
        171 * u ^ 338 * v ^ 40 +
        342 * u ^ 337 * v ^ 41 +
        513 * u ^ 336 * v ^ 42 +
        684 * u ^ 335 * v ^ 43 +
        855 * u ^ 334 * v ^ 44 +
        1026 * u ^ 333 * v ^ 45 +
        1197 * u ^ 332 * v ^ 46 +
        1368 * u ^ 331 * v ^ 47 +
        1539 * u ^ 330 * v ^ 48 +
        1710 * u ^ 329 * v ^ 49 +
        1881 * u ^ 328 * v ^ 50 +
        2052 * u ^ 327 * v ^ 51 +
        2223 * u ^ 326 * v ^ 52 +
        2394 * u ^ 325 * v ^ 53 +
        2565 * u ^ 324 * v ^ 54 +
        2736 * u ^ 323 * v ^ 55 +
        2907 * u ^ 322 * v ^ 56 +
        1938 * u ^ 321 * v ^ 57 +
        969 * u ^ 320 * v ^ 58 +
        969 * u ^ 318 * v ^ 60 +
        1938 * u ^ 317 * v ^ 61 +
        2907 * u ^ 316 * v ^ 62 +
        3876 * u ^ 315 * v ^ 63 +
        4845 * u ^ 314 * v ^ 64 +
        5814 * u ^ 313 * v ^ 65 +
        6783 * u ^ 312 * v ^ 66 +
        7752 * u ^ 311 * v ^ 67 +
        8721 * u ^ 310 * v ^ 68 +
        9690 * u ^ 309 * v ^ 69 +
        10659 * u ^ 308 * v ^ 70 +
        11628 * u ^ 307 * v ^ 71 +
        12597 * u ^ 306 * v ^ 72 +
        13566 * u ^ 305 * v ^ 73 +
        14535 * u ^ 304 * v ^ 74 +
        15504 * u ^ 303 * v ^ 75 +
        11628 * u ^ 302 * v ^ 76 +
        7752 * u ^ 301 * v ^ 77 +
        3876 * u ^ 300 * v ^ 78 +
        3876 * u ^ 298 * v ^ 80 +
        7752 * u ^ 297 * v ^ 81 +
        11628 * u ^ 296 * v ^ 82 +
        15504 * u ^ 295 * v ^ 83 +
        19380 * u ^ 294 * v ^ 84 +
        23256 * u ^ 293 * v ^ 85 +
        27132 * u ^ 292 * v ^ 86 +
        31008 * u ^ 291 * v ^ 87 +
        34884 * u ^ 290 * v ^ 88 +
        38760 * u ^ 289 * v ^ 89 +
        42636 * u ^ 288 * v ^ 90 +
        46512 * u ^ 287 * v ^ 91 +
        50388 * u ^ 286 * v ^ 92 +
        54264 * u ^ 285 * v ^ 93 +
        58140 * u ^ 284 * v ^ 94 +
        46512 * u ^ 283 * v ^ 95 +
        34884 * u ^ 282 * v ^ 96 +
        23256 * u ^ 281 * v ^ 97 +
        11628 * u ^ 280 * v ^ 98 +
        11628 * u ^ 278 * v ^ 100 +
        23256 * u ^ 277 * v ^ 101 +
        34884 * u ^ 276 * v ^ 102 +
        46512 * u ^ 275 * v ^ 103 +
        58140 * u ^ 274 * v ^ 104 +
        69768 * u ^ 273 * v ^ 105 +
        81396 * u ^ 272 * v ^ 106 +
        93024 * u ^ 271 * v ^ 107 +
        104652 * u ^ 270 * v ^ 108 +
        116280 * u ^ 269 * v ^ 109 +
        127908 * u ^ 268 * v ^ 110 +
        139536 * u ^ 267 * v ^ 111 +
        151164 * u ^ 266 * v ^ 112 +
        162792 * u ^ 265 * v ^ 113 +
        135660 * u ^ 264 * v ^ 114 +
        108528 * u ^ 263 * v ^ 115 +
        81396 * u ^ 262 * v ^ 116 +
        54264 * u ^ 261 * v ^ 117 +
        27132 * u ^ 260 * v ^ 118 +
        27132 * u ^ 258 * v ^ 120 +
        54264 * u ^ 257 * v ^ 121 +
        81396 * u ^ 256 * v ^ 122 +
        108528 * u ^ 255 * v ^ 123 +
        135660 * u ^ 254 * v ^ 124 +
        162792 * u ^ 253 * v ^ 125 +
        189924 * u ^ 252 * v ^ 126 +
        217056 * u ^ 251 * v ^ 127 +
        244188 * u ^ 250 * v ^ 128 +
        271320 * u ^ 249 * v ^ 129 +
        298452 * u ^ 248 * v ^ 130 +
        325584 * u ^ 247 * v ^ 131 +
        352716 * u ^ 246 * v ^ 132 +
        302328 * u ^ 245 * v ^ 133 +
        251940 * u ^ 244 * v ^ 134 +
        201552 * u ^ 243 * v ^ 135 +
        151164 * u ^ 242 * v ^ 136 +
        100776 * u ^ 241 * v ^ 137 +
        50388 * u ^ 240 * v ^ 138 +
        50388 * u ^ 238 * v ^ 140 +
        100776 * u ^ 237 * v ^ 141 +
        151164 * u ^ 236 * v ^ 142 +
        201552 * u ^ 235 * v ^ 143 +
        251940 * u ^ 234 * v ^ 144 +
        302328 * u ^ 233 * v ^ 145 +
        352716 * u ^ 232 * v ^ 146 +
        403104 * u ^ 231 * v ^ 147 +
        453492 * u ^ 230 * v ^ 148 +
        503880 * u ^ 229 * v ^ 149 +
        554268 * u ^ 228 * v ^ 150 +
        604656 * u ^ 227 * v ^ 151 +
        529074 * u ^ 226 * v ^ 152 +
        453492 * u ^ 225 * v ^ 153 +
        377910 * u ^ 224 * v ^ 154 +
        302328 * u ^ 223 * v ^ 155 +
        226746 * u ^ 222 * v ^ 156 +
        151164 * u ^ 221 * v ^ 157 +
        75582 * u ^ 220 * v ^ 158 +
        75582 * u ^ 218 * v ^ 160 +
        151164 * u ^ 217 * v ^ 161 +
        226746 * u ^ 216 * v ^ 162 +
        302328 * u ^ 215 * v ^ 163 +
        377910 * u ^ 214 * v ^ 164 +
        453492 * u ^ 213 * v ^ 165 +
        529074 * u ^ 212 * v ^ 166 +
        604656 * u ^ 211 * v ^ 167 +
        680238 * u ^ 210 * v ^ 168 +
        755820 * u ^ 209 * v ^ 169 +
        831402 * u ^ 208 * v ^ 170 +
        739024 * u ^ 207 * v ^ 171 +
        646646 * u ^ 206 * v ^ 172 +
        554268 * u ^ 205 * v ^ 173 +
        461890 * u ^ 204 * v ^ 174 +
        369512 * u ^ 203 * v ^ 175 +
        277134 * u ^ 202 * v ^ 176 +
        184756 * u ^ 201 * v ^ 177 +
        92378 * u ^ 200 * v ^ 178 +
        92378 * u ^ 198 * v ^ 180 +
        184756 * u ^ 197 * v ^ 181 +
        277134 * u ^ 196 * v ^ 182 +
        369512 * u ^ 195 * v ^ 183 +
        461890 * u ^ 194 * v ^ 184 +
        554268 * u ^ 193 * v ^ 185 +
        646646 * u ^ 192 * v ^ 186 +
        739024 * u ^ 191 * v ^ 187 +
        831402 * u ^ 190 * v ^ 188 +
        923780 * u ^ 189 * v ^ 189 +
        831402 * u ^ 188 * v ^ 190 +
        739024 * u ^ 187 * v ^ 191 +
        646646 * u ^ 186 * v ^ 192 +
        554268 * u ^ 185 * v ^ 193 +
        461890 * u ^ 184 * v ^ 194 +
        369512 * u ^ 183 * v ^ 195 +
        277134 * u ^ 182 * v ^ 196 +
        184756 * u ^ 181 * v ^ 197 +
        92378 * u ^ 180 * v ^ 198 +
        92378 * u ^ 178 * v ^ 200 +
        184756 * u ^ 177 * v ^ 201 +
        277134 * u ^ 176 * v ^ 202 +
        369512 * u ^ 175 * v ^ 203 +
        461890 * u ^ 174 * v ^ 204 +
        554268 * u ^ 173 * v ^ 205 +
        646646 * u ^ 172 * v ^ 206 +
        739024 * u ^ 171 * v ^ 207 +
        831402 * u ^ 170 * v ^ 208 +
        755820 * u ^ 169 * v ^ 209 +
        680238 * u ^ 168 * v ^ 210 +
        604656 * u ^ 167 * v ^ 211 +
        529074 * u ^ 166 * v ^ 212 +
        453492 * u ^ 165 * v ^ 213 +
        377910 * u ^ 164 * v ^ 214 +
        302328 * u ^ 163 * v ^ 215 +
        226746 * u ^ 162 * v ^ 216 +
        151164 * u ^ 161 * v ^ 217 +
        75582 * u ^ 160 * v ^ 218 +
        75582 * u ^ 158 * v ^ 220 +
        151164 * u ^ 157 * v ^ 221 +
        226746 * u ^ 156 * v ^ 222 +
        302328 * u ^ 155 * v ^ 223 +
        377910 * u ^ 154 * v ^ 224 +
        453492 * u ^ 153 * v ^ 225 +
        529074 * u ^ 152 * v ^ 226 +
        604656 * u ^ 151 * v ^ 227 +
        554268 * u ^ 150 * v ^ 228 +
        503880 * u ^ 149 * v ^ 229 +
        453492 * u ^ 148 * v ^ 230 +
        403104 * u ^ 147 * v ^ 231 +
        352716 * u ^ 146 * v ^ 232 +
        302328 * u ^ 145 * v ^ 233 +
        251940 * u ^ 144 * v ^ 234 +
        201552 * u ^ 143 * v ^ 235 +
        151164 * u ^ 142 * v ^ 236 +
        100776 * u ^ 141 * v ^ 237 +
        50388 * u ^ 140 * v ^ 238 +
        50388 * u ^ 138 * v ^ 240 +
        100776 * u ^ 137 * v ^ 241 +
        151164 * u ^ 136 * v ^ 242 +
        201552 * u ^ 135 * v ^ 243 +
        251940 * u ^ 134 * v ^ 244 +
        302328 * u ^ 133 * v ^ 245 +
        352716 * u ^ 132 * v ^ 246 +
        325584 * u ^ 131 * v ^ 247 +
        298452 * u ^ 130 * v ^ 248 +
        271320 * u ^ 129 * v ^ 249 +
        244188 * u ^ 128 * v ^ 250 +
        217056 * u ^ 127 * v ^ 251 +
        189924 * u ^ 126 * v ^ 252 +
        162792 * u ^ 125 * v ^ 253 +
        135660 * u ^ 124 * v ^ 254 +
        108528 * u ^ 123 * v ^ 255 +
        81396 * u ^ 122 * v ^ 256 +
        54264 * u ^ 121 * v ^ 257 +
        27132 * u ^ 120 * v ^ 258 +
        27132 * u ^ 118 * v ^ 260 +
        54264 * u ^ 117 * v ^ 261 +
        81396 * u ^ 116 * v ^ 262 +
        108528 * u ^ 115 * v ^ 263 +
        135660 * u ^ 114 * v ^ 264 +
        162792 * u ^ 113 * v ^ 265 +
        151164 * u ^ 112 * v ^ 266 +
        139536 * u ^ 111 * v ^ 267 +
        127908 * u ^ 110 * v ^ 268 +
        116280 * u ^ 109 * v ^ 269 +
        104652 * u ^ 108 * v ^ 270 +
        93024 * u ^ 107 * v ^ 271 +
        81396 * u ^ 106 * v ^ 272 +
        69768 * u ^ 105 * v ^ 273 +
        58140 * u ^ 104 * v ^ 274 +
        46512 * u ^ 103 * v ^ 275 +
        34884 * u ^ 102 * v ^ 276 +
        23256 * u ^ 101 * v ^ 277 +
        11628 * u ^ 100 * v ^ 278 +
        11628 * u ^ 98 * v ^ 280 +
        23256 * u ^ 97 * v ^ 281 +
        34884 * u ^ 96 * v ^ 282 +
        46512 * u ^ 95 * v ^ 283 +
        58140 * u ^ 94 * v ^ 284 +
        54264 * u ^ 93 * v ^ 285 +
        50388 * u ^ 92 * v ^ 286 +
        46512 * u ^ 91 * v ^ 287 +
        42636 * u ^ 90 * v ^ 288 +
        38760 * u ^ 89 * v ^ 289 +
        34884 * u ^ 88 * v ^ 290 +
        31008 * u ^ 87 * v ^ 291 +
        27132 * u ^ 86 * v ^ 292 +
        23256 * u ^ 85 * v ^ 293 +
        19380 * u ^ 84 * v ^ 294 +
        15504 * u ^ 83 * v ^ 295 +
        11628 * u ^ 82 * v ^ 296 +
        7752 * u ^ 81 * v ^ 297 +
        3876 * u ^ 80 * v ^ 298 +
        3876 * u ^ 78 * v ^ 300 +
        7752 * u ^ 77 * v ^ 301 +
        11628 * u ^ 76 * v ^ 302 +
        15504 * u ^ 75 * v ^ 303 +
        14535 * u ^ 74 * v ^ 304 +
        13566 * u ^ 73 * v ^ 305 +
        12597 * u ^ 72 * v ^ 306 +
        11628 * u ^ 71 * v ^ 307 +
        10659 * u ^ 70 * v ^ 308 +
        9690 * u ^ 69 * v ^ 309 +
        8721 * u ^ 68 * v ^ 310 +
        7752 * u ^ 67 * v ^ 311 +
        6783 * u ^ 66 * v ^ 312 +
        5814 * u ^ 65 * v ^ 313 +
        4845 * u ^ 64 * v ^ 314 +
        3876 * u ^ 63 * v ^ 315 +
        2907 * u ^ 62 * v ^ 316 +
        1938 * u ^ 61 * v ^ 317 +
        969 * u ^ 60 * v ^ 318 +
        969 * u ^ 58 * v ^ 320 +
        1938 * u ^ 57 * v ^ 321 +
        2907 * u ^ 56 * v ^ 322 +
        2736 * u ^ 55 * v ^ 323 +
        2565 * u ^ 54 * v ^ 324 +
        2394 * u ^ 53 * v ^ 325 +
        2223 * u ^ 52 * v ^ 326 +
        2052 * u ^ 51 * v ^ 327 +
        1881 * u ^ 50 * v ^ 328 +
        1710 * u ^ 49 * v ^ 329 +
        1539 * u ^ 48 * v ^ 330 +
        1368 * u ^ 47 * v ^ 331 +
        1197 * u ^ 46 * v ^ 332 +
        1026 * u ^ 45 * v ^ 333 +
        855 * u ^ 44 * v ^ 334 +
        684 * u ^ 43 * v ^ 335 +
        513 * u ^ 42 * v ^ 336 +
        342 * u ^ 41 * v ^ 337 +
        171 * u ^ 40 * v ^ 338 +
        171 * u ^ 38 * v ^ 340 +
        342 * u ^ 37 * v ^ 341 +
        323 * u ^ 36 * v ^ 342 +
        304 * u ^ 35 * v ^ 343 +
        285 * u ^ 34 * v ^ 344 +
        266 * u ^ 33 * v ^ 345 +
        247 * u ^ 32 * v ^ 346 +
        228 * u ^ 31 * v ^ 347 +
        209 * u ^ 30 * v ^ 348 +
        190 * u ^ 29 * v ^ 349 +
        171 * u ^ 28 * v ^ 350 +
        152 * u ^ 27 * v ^ 351 +
        133 * u ^ 26 * v ^ 352 +
        114 * u ^ 25 * v ^ 353 +
        95 * u ^ 24 * v ^ 354 +
        76 * u ^ 23 * v ^ 355 +
        57 * u ^ 22 * v ^ 356 +
        38 * u ^ 21 * v ^ 357 +
        19 * u ^ 20 * v ^ 358 +
        19 * u ^ 18 * v ^ 360 +
        18 * u ^ 17 * v ^ 361 +
        17 * u ^ 16 * v ^ 362 +
        16 * u ^ 15 * v ^ 363 +
        15 * u ^ 14 * v ^ 364 +
        14 * u ^ 13 * v ^ 365 +
        13 * u ^ 12 * v ^ 366 +
        12 * u ^ 11 * v ^ 367 +
        11 * u ^ 10 * v ^ 368 +
        10 * u ^ 9 * v ^ 369 +
        9 * u ^ 8 * v ^ 370 +
        8 * u ^ 7 * v ^ 371 +
        7 * u ^ 6 * v ^ 372 +
        6 * u ^ 5 * v ^ 373 +
        5 * u ^ 4 * v ^ 374 +
        4 * u ^ 3 * v ^ 375 +
        3 * u ^ 2 * v ^ 376 +
        2 * u ^ 1 * v ^ 377 +
        1 * u ^ 0 * v ^ 378) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 20 + v ^ 20) ^ 19 - (u ^ 19 + v ^ 19) ^ 20 := by
    rw [hfactor]
    positivity
  linarith



variable {A : Type} [DecidableEq A]

lemma menuCoeff_twenty_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 20 q a =
      20 / (∑ b ∈ t, (q a / q b) ^ 20) -
        19 / (∑ b ∈ t, (q a / q b) ^ 19) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-19 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-20 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 19 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 20 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-19 : ℝ) = ((q b) ^ 19)⁻¹ := by
    rw [show (-19 : ℝ) = -((19 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-20 : ℝ) = ((q b) ^ 20)⁻¹ := by
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 19) =
      q a ^ 19 * ∑ b ∈ t, q b ^ (-19 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 19) = ∑ b ∈ t, q a ^ 19 * ((q b) ^ 19)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 19 * ∑ b ∈ t, ((q b) ^ 19)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 19 * ∑ b ∈ t, q b ^ (-19 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 20) =
      q a ^ 20 * ∑ b ∈ t, q b ^ (-20 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 20) = ∑ b ∈ t, q a ^ 20 * ((q b) ^ 20)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 20 * ∑ b ∈ t, ((q b) ^ 20)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 20 * ∑ b ∈ t, q b ^ (-20 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty coefficient using only the other entries' ratios. -/
lemma menuCoeff_twenty_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 20 q a =
      20 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20) -
        19 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 19) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 19) =
          (q a / q a) ^ 19 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 19) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 19 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 20) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 20) =
          (q a / q a) ^ 20 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 20) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 20 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twenty_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty coefficient on at most three actions is at most
`twentyPos`. -/
lemma menuCoeff_twenty_le_twentyPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 20 q a ≤ twentyPos := by
  classical
  rw [menuCoeff_twenty_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwenty] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 19) (c := twentyPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twenty_two hu hv)
      (fun u hu => by simpa [capNormTwenty] using capNormTwenty_le_twentyPos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyTight

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyTight

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_nineteen_div_sum_neg_twenty {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-19 : ℝ)) / (∑ a ∈ t, q a ^ (-20 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-20 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-20 : ℝ) ≤ q a ^ (-19 : ℝ) := by
    intro a ha
    rw [show (-19 : ℝ) = 1 + (-20) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twenty_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 20 q a =
      (q a ^ (-20 : ℝ) / (∑ b ∈ t, q b ^ (-20 : ℝ))) *
        (20 - 19 * q a / ((∑ b ∈ t, q b ^ (-19 : ℝ)) /
          (∑ b ∈ t, q b ^ (-20 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-19 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-20 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-19 : ℝ) = q a * q a ^ (-20 : ℝ) := by
    rw [show (-19 : ℝ) = 1 + (-20) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 400/361`. -/
lemma rpow_neg_twenty_mul_le {x : ℝ} (hx : 20 / 19 ≤ x) :
    x ^ (-20 : ℝ) * (19 * x - 20) ≤ (19 / 20) ^ 39 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-20 : ℝ) = (x ^ (20 : ℕ))⁻¹ := by
    rw [show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (20 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (19 / 20 : ℝ) ^ 39 * x ^ 20 - (19 * x - 20) =
      ((361 * x - 400) ^ 2 * (
        (570658162108627174778971075491512021856922699 : ℝ) * x ^ 18 +
        (1264616425725489583997719834884237167549967200 : ℝ) * x ^ 17 +
        (2101855555222420361215046816982111635817120000 : ℝ) * x ^ 16 +
        (3105234430614840792192128261469417005824000000 : ℝ) * x ^ 15 +
        (4300878712762937385307656871841297792000000000 : ℝ) * x ^ 14 +
        (5718619895086454141129294455633858560000000000 : ℝ) * x ^ 13 +
        (7392491092447863155661137800450048000000000000 : ℝ) * x ^ 12 +
        (9361286701952181281407060135116800000000000000 : ℝ) * x ^ 11 +
        (11669193949801888023914617896960000000000000000 : ℝ) * x ^ 10 +
        (14366505324471391842307932160000000000000000000 : ℝ) * x ^ 9 +
        (17510422002125796151289446400000000000000000000 : ℝ) * x ^ 8 +
        (21165959609721435791032320000000000000000000000 : ℝ) * x ^ 7 +
        (25406969060607448317952000000000000000000000000 : ℝ) * x ^ 6 +
        (30317286754613618278400000000000000000000000000 : ℝ) * x ^ 5 +
        (35992030179596697600000000000000000000000000000 : ℝ) * x ^ 4 +
        (42539056906633216000000000000000000000000000000 : ℝ) * x ^ 3 +
        (50080607161548800000000000000000000000000000000 : ℝ) * x ^ 2 +
        (58755152609280000000000000000000000000000000000 : ℝ) * x ^ 1 +
        (68719476736000000000000000000000000000000000000 : ℝ) * x ^ 0) /
        549755813888000000000000000000000000000000000000000) := by
    ring_nf
  have hnonneg : 0 ≤ (19 / 20 : ℝ) ^ 39 * x ^ 20 - (19 * x - 20) := by
    rw [hfactor]
    positivity
  linarith




lemma neg_menuCoeff_twenty_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 20 q a ≤ (19 / 20) ^ 39 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-19 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-20 : ℝ)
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
    exact min_le_sum_neg_nineteen_div_sum_neg_twenty ht hq hmin
  have hZ₁₁min : q a₀ ^ (-20 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 20 q a =
      (q a ^ (-20 : ℝ) / Z₁₁) * (20 - 19 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twenty_eq_ratio ht hq ha
  have hM : 0 ≤ (19 / 20 : ℝ) ^ 39 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 20 q a
  · linarith
  have hcneg : menuCoeff t 20 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-20 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 20 - 19 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-20 : ℝ) / Z₁₁) * (20 - 19 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (20 : ℝ) / 19 < q a / μ := by
    have h1 : 20 < (19 * q a) / μ := by linarith [hbracket]
    have h2 : 20 * μ < 19 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 20 / 19 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-20 : ℝ) = q a₀ ^ (-20 : ℝ) * x ^ (-20 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-20 : ℝ) / Z₁₁ ≤ x ^ (-20 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-20 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 19 * q a / q a₀ - 20 = 19 * x - 20 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-20 : ℝ) / Z₁₁) * (20 - 19 * q a / μ)) =
        (q a ^ (-20 : ℝ) / Z₁₁) * (19 * q a / μ - 20) := by ring
    _ ≤ (q a ^ (-20 : ℝ) / Z₁₁) * (19 * q a / q a₀ - 20) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 19 * q a / μ = 19 * (q a / μ) := by ring
      have h2q0 : 19 * q a / q a₀ = 19 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-20 : ℝ) / Z₁₁) * (19 * x - 20) := by rw [hfactor]
    _ ≤ x ^ (-20 : ℝ) * (19 * x - 20) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (19 / 20) ^ 39 := rpow_neg_twenty_mul_le hx

lemma neg_twenty_constant_le_17_125 : (19 / 20 : ℝ) ^ 39 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twenty_le_twentyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 20 q a|) ≤ twentyCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyPos - 1 = twentyCap := by
    dsimp [twentyPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 20 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twenty_le_twentyPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twenty_le ht hq ha₀ hmin ha).trans
      neg_twenty_constant_le_17_125)
    one_le_twentyPos one_add_negTwenty_le_twentyPos

lemma menuMeanBound_fin_three_twenty_twentyCap :
    MenuMeanBound (Fin 3) 3 20 twentyCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twenty_le_twentyCap ht hcard hq

lemma universalMenuBound_three_twenty_twentyCap :
    UniversalMenuBound 3 20 twentyCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twenty_le_twentyCap ht hcard hq

lemma sharpMenuConstant_three_twenty_le_twentyCap :
    sharpMenuConstant 3 20 ≤ twentyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twenty_twentyCap

noncomputable def twentyRationalWitnessValue : ℝ := fTwenty maximizerUpperTwenty

lemma sum_abs_menuCoeff_twenty_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 20
      (witnessQ maximizerUpperTwenty) a|) = twentyRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twenty_twoLevel_of_nine_eighths_le
    (by norm_num [maximizerUpperTwenty] : 9 / 8 ≤ maximizerUpperTwenty)]
  rfl

lemma twentyRationalWitnessValue_le_sharpMenuConstant :
    twentyRationalWitnessValue ≤ sharpMenuConstant 3 20 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 20) (c := twentyRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwenty)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwenty]) i)
    sum_abs_menuCoeff_twenty_twoLevel_maximizerUpper

lemma twentyWitnessValue_le_twentyRationalWitnessValue :
    twentyWitnessValue ≤ twentyRationalWitnessValue := by
  norm_num [twentyWitnessValue, maximumLowerTwenty, twentyRationalWitnessValue,
    fTwenty, fTwentyNum, fTwentyDen, maximizerUpperTwenty]

lemma twentyWitnessValue_le_sharpMenuConstant :
    twentyWitnessValue ≤ sharpMenuConstant 3 20 :=
  twentyWitnessValue_le_twentyRationalWitnessValue.trans
    twentyRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twenty_bracket_twentyCap :
    twentyWitnessValue ≤ sharpMenuConstant 3 20 ∧
      sharpMenuConstant 3 20 ≤ twentyCap :=
  ⟨twentyWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twenty_le_twentyCap⟩

lemma twentyCap_bracket_width :
    twentyCap - twentyWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyCap, twentyWitnessValue, maximumUpperTwenty, maximumLowerTwenty]

lemma twentyCap_eq_explicit : twentyCap = 1327107391470230 / 1000000000000000 := by
  rfl

lemma twentyPos_eq_explicit : twentyPos = 2327107391470230 / 2000000000000000 := by
  norm_num [twentyPos, twentyCap, maximumUpperTwenty]

lemma twentyCap_lt_four_thirds : twentyCap < 4 / 3 := by
  norm_num [twentyCap, maximumUpperTwenty]

lemma sharpMenuConstant_three_twenty_lt_four_thirds :
    sharpMenuConstant 3 20 < 4 / 3 :=
  sharpMenuConstant_three_twenty_le_twentyCap.trans_lt twentyCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twenty_explicit :
    MenuMeanBound (Fin 3) 3 20 (1327107391470230 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twenty_le_twentyCap (A := Fin 3) ht hcard hq
  norm_num [twentyCap, maximumUpperTwenty] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twenty_bracket_explicit :
    (1327107391470229 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 20 ∧
      sharpMenuConstant 3 20 ≤ 1327107391470230 / 1000000000000000 := by
  simpa only [twentyWitnessValue, twentyCap, maximumLowerTwenty, maximumUpperTwenty] using
    sharpMenuConstant_three_twenty_bracket_twentyCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyTight

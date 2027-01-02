import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent twenty-nine: two-level scalar classification

The exponent-twenty-nine maximizer lies in `[12/11, 3/2)`, so the classified domain is
`[12/11, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fTwentyNineNum (r : ℝ) : ℝ :=
  r ^ 57 + 114 * r ^ 29 - 114 * r ^ 28 - 4

noncomputable def fTwentyNineDen (r : ℝ) : ℝ := (r ^ 29 + 2) * (r ^ 28 + 2)

noncomputable def fTwentyNine (r : ℝ) : ℝ := fTwentyNineNum r / fTwentyNineDen r

noncomputable def critTwentyNine (r : ℝ) : ℝ :=
  784 * r ^ 58 - 841 * r ^ 57 - 228 * r ^ 29 - 3364 * r + 3136

noncomputable def critTwentyNineDeriv (r : ℝ) : ℝ :=
  45472 * r ^ 57 - 47937 * r ^ 56 - 6612 * r ^ 28 - 3364

noncomputable def capNormTwentyNine (t : ℝ) : ℝ :=
  29 / (1 + 2 * t ^ 29) - 28 / (1 + 2 * t ^ 28)

lemma menuCoeff_twentyNine_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 29 (witnessQ r) a =
      if a = 0 then
        r ^ 28 * (r ^ 29 + 58 * r - 56) / ((r ^ 29 + 2) * (r ^ 28 + 2))
      else
        (-28 * r ^ 29 + 29 * r ^ 28 + 2) / ((r ^ 29 + 2) * (r ^ 28 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critTwentyNineDeriv_pos_of_twelve_elevenths_le {r : ℝ} (hr : 12 / 11 ≤ r) :
    0 < critTwentyNineDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 28 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 28).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 28)
  have hlin : (18357 / 11 : ℝ) ≤ 45472 * r - 47937 := by linarith
  have h38 : (8 : ℝ) * r ^ 28 ≤ r ^ 56 := by
    calc
      (8 : ℝ) * r ^ 28 ≤ r ^ 28 * r ^ 28 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 28)
      _ = r ^ 56 := by ring
  have hmul : (18357 / 11 : ℝ) * (8 * r ^ 28) ≤
      (45472 * r - 47937) * r ^ 56 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 28)
    · linarith
  have hid : (45472 * r - 47937) * r ^ 56 =
      45472 * r ^ 57 - 47937 * r ^ 56 := by ring
  unfold critTwentyNineDeriv
  rw [← hid]
  linarith



lemma twentyNine_negative_numerator_neg {r : ℝ} (hr : 12 / 11 ≤ r) :
    -28 * r ^ 29 + 29 * r ^ 28 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 28 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 28).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 28)
  have hlin : (5 / 4 : ℝ) ≤ 28 * r - 29 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 28 * (28 * r - 29) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -28 * r ^ 29 + 29 * r ^ 28 + 2 =
      2 - r ^ 28 * (28 * r - 29) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fTwentyNineDen_pos {r : ℝ} (hr : 0 < r) : 0 < fTwentyNineDen r := by
  unfold fTwentyNineDen
  positivity

lemma fTwentyNine_inv_eq_capNormTwentyNine {t : ℝ} (ht : 0 < t) :
    fTwentyNine (1 / t) = 2 * capNormTwentyNine t - 1 := by
  unfold fTwentyNine fTwentyNineNum fTwentyNineDen capNormTwentyNine
  field_simp [ht.ne']
  ring

/-- On `r ≥ 12/11`, the exponent-twenty-nine absolute coefficient sum is `fTwentyNine`. -/
lemma sum_abs_menuCoeff_twentyNine_twoLevel_of_twelve_elevenths_le {r : ℝ}
    (hr : 12 / 11 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 29
      (witnessQ r) a|) = fTwentyNine r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 29 + 2) * (r ^ 28 + 2) := by positivity
  have hc0num : 0 < r ^ 28 * (r ^ 29 + 58 * r - 56) := by
    apply mul_pos (pow_pos hrpos 28)
    nlinarith [pow_pos hrpos 29]
  have hc0 : 0 < r ^ 28 * (r ^ 29 + 58 * r - 56) /
      ((r ^ 29 + 2) * (r ^ 28 + 2)) := div_pos hc0num hD
  have hcrnum : -28 * r ^ 29 + 29 * r ^ 28 + 2 < 0 :=
    twentyNine_negative_numerator_neg hr
  have hcr : (-(28 * r ^ 29) + 29 * r ^ 28 + 2) /
      ((r ^ 29 + 2) * (r ^ 28 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_twentyNine_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fTwentyNine fTwentyNineNum fTwentyNineDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fTwentyNineNum (r : ℝ) :
    HasDerivAt fTwentyNineNum (57 * r ^ 56 + 3306 * r ^ 28 - 3192 * r ^ 27) r := by
  unfold fTwentyNineNum
  convert (((hasDerivAt_pow 57 r).add ((hasDerivAt_pow 29 r).const_mul (114 : ℝ))).sub
    ((hasDerivAt_pow 28 r).const_mul (114 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fTwentyNine {r : ℝ} (hr : 0 < r) :
    HasDerivAt fTwentyNine
      (-4 * r ^ 27 * critTwentyNine r / ((r ^ 29 + 2) ^ 2 * (r ^ 28 + 2) ^ 2)) r := by
  have hN : HasDerivAt fTwentyNineNum (57 * r ^ 56 + 3306 * r ^ 28 - 3192 * r ^ 27) r :=
    hasDerivAt_fTwentyNineNum r
  have hD : HasDerivAt fTwentyNineDen
      ((29 * r ^ 28) * (r ^ 28 + 2) + (r ^ 29 + 2) * (28 * r ^ 27)) r := by
    unfold fTwentyNineDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 29 + 2) (29 * r ^ 28) r := by
      simpa using (hasDerivAt_pow 29 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 28 + 2) (28 * r ^ 27) r := by
      simpa using (hasDerivAt_pow 28 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fTwentyNineDen r ≠ 0 := (fTwentyNineDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fTwentyNine
  refine h.congr_deriv ?_
  unfold critTwentyNine fTwentyNineNum fTwentyNineDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critTwentyNine (r : ℝ) :
    HasDerivAt critTwentyNine (critTwentyNineDeriv r) r := by
  unfold critTwentyNine critTwentyNineDeriv
  convert (((((hasDerivAt_pow 58 r).const_mul (784 : ℝ)).sub
    ((hasDerivAt_pow 57 r).const_mul (841 : ℝ))).sub
    ((hasDerivAt_pow 29 r).const_mul (228 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (3364 : ℝ))) |>.add_const 3136 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critTwentyNine : StrictMonoOn critTwentyNine (Set.Ici (12 / 11 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (12 / 11 : ℝ))
  · intro r _
    exact (hasDerivAt_critTwentyNine r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critTwentyNine r).hasDerivWithinAt
  · intro r hr
    have hr' : 12 / 11 ≤ r := interior_subset hr
    exact critTwentyNineDeriv_pos_of_twelve_elevenths_le hr'


noncomputable def maximizerLowerTwentyNine : ℝ := 1097632350878253669 / 1000000000000000000
noncomputable def maximizerUpperTwentyNine : ℝ := 1097632350878253670 / 1000000000000000000

lemma maximizerTwentyNine_interval_width :
    maximizerUpperTwentyNine - maximizerLowerTwentyNine = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperTwentyNine, maximizerLowerTwentyNine]

lemma critTwentyNine_lower_neg : critTwentyNine maximizerLowerTwentyNine < 0 := by
  norm_num [critTwentyNine, maximizerLowerTwentyNine]

lemma critTwentyNine_upper_pos : 0 < critTwentyNine maximizerUpperTwentyNine := by
  norm_num [critTwentyNine, maximizerUpperTwentyNine]

lemma exists_critTwentyNine_root :
    ∃ r ∈ Ioo maximizerLowerTwentyNine maximizerUpperTwentyNine, critTwentyNine r = 0 := by
  have hcont : ContinuousOn critTwentyNine
      (Icc maximizerLowerTwentyNine maximizerUpperTwentyNine) := by
    unfold critTwentyNine
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critTwentyNine maximizerLowerTwentyNine)
      (critTwentyNine maximizerUpperTwentyNine) := by
    constructor
    · exact critTwentyNine_lower_neg.le
    · exact critTwentyNine_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerTwentyNine, maximizerUpperTwentyNine] :
      maximizerLowerTwentyNine ≤ maximizerUpperTwentyNine) hcont hzero
  have hrlow : r ≠ maximizerLowerTwentyNine := by
    intro h
    subst r
    exact (ne_of_lt critTwentyNine_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperTwentyNine := by
    intro h
    subst r
    exact (ne_of_gt critTwentyNine_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critTwentyNine_neg_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyNine r₀ = 0) : critTwentyNine r < 0 := by
  have hlt := strictMonoOn_critTwentyNine hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critTwentyNine_pos_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyNine r₀ = 0) : 0 < critTwentyNine r := by
  have hlt := strictMonoOn_critTwentyNine hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fTwentyNine_Ici : ContinuousOn fTwentyNine (Set.Ici (12 / 11 : ℝ)) := by
  intro r hr
  change 12 / 11 ≤ r at hr
  exact (hasDerivAt_fTwentyNine (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fTwentyNine_pos_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critTwentyNine r₀ = 0) : 0 < deriv fTwentyNine r := by
  rw [(hasDerivAt_fTwentyNine (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyNine_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 27 * critTwentyNine r := by
    have hpos : 0 < (4 * r ^ 27) * (-critTwentyNine r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fTwentyNine_neg_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critTwentyNine r₀ = 0) : deriv fTwentyNine r < 0 := by
  rw [(hasDerivAt_fTwentyNine (by linarith : 0 < r)).deriv]
  have hcrit := critTwentyNine_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 27 * critTwentyNine r < 0 := by
    have hpos : 0 < (4 * r ^ 27) * critTwentyNine r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelTwentyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyNine maximizerUpperTwentyNine,
      critTwentyNine r₀ = 0 ∧
      IsMaxOn fTwentyNine (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fTwentyNine r < fTwentyNine r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyNine_root
  have hr₀2 : 12 / 11 ≤ r₀ := by
    have hlow : 12 / 11 ≤ maximizerLowerTwentyNine := by
      norm_num [maximizerLowerTwentyNine]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fTwentyNine (Icc (12 / 11 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (12 / 11 : ℝ) r₀)
    · exact continuousOn_fTwentyNine_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fTwentyNine_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fTwentyNine (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fTwentyNine_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 12 / 11 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fTwentyNine_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueTwentyNineNum (r : ℝ) : ℝ :=
  57 * r ^ 29 + 3306 * r - 3192

noncomputable def criticalValueTwentyNineDen (r : ℝ) : ℝ :=
  57 * r ^ 29 + 58 * r + 56

noncomputable def criticalValueTwentyNine (r : ℝ) : ℝ :=
  criticalValueTwentyNineNum r / criticalValueTwentyNineDen r

lemma criticalValueTwentyNineDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueTwentyNineDen r := by
  unfold criticalValueTwentyNineDen
  positivity

lemma fTwentyNine_eq_criticalValueTwentyNine_of_critTwentyNine_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critTwentyNine r = 0) : fTwentyNine r = criticalValueTwentyNine r := by
  have hD : 0 < fTwentyNineDen r := fTwentyNineDen_pos hr
  have hB : 0 < criticalValueTwentyNineDen r := criticalValueTwentyNineDen_pos hr.le
  change fTwentyNineNum r / fTwentyNineDen r = criticalValueTwentyNineNum r / criticalValueTwentyNineDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fTwentyNineNum r * criticalValueTwentyNineDen r -
      criticalValueTwentyNineNum r * fTwentyNineDen r = 4 * critTwentyNine r := by
    unfold fTwentyNineNum fTwentyNineDen criticalValueTwentyNineNum criticalValueTwentyNineDen critTwentyNine
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueTwentyNineNum (r : ℝ) :
    HasDerivAt criticalValueTwentyNineNum (1653 * r ^ 28 + 3306) r := by
  unfold criticalValueTwentyNineNum
  convert (((hasDerivAt_pow 29 r).const_mul (57 : ℝ)).add
    ((hasDerivAt_id r).const_mul (3306 : ℝ))) |>.sub_const 3192 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyNineDen (r : ℝ) :
    HasDerivAt criticalValueTwentyNineDen (1653 * r ^ 28 + 58) r := by
  unfold criticalValueTwentyNineDen
  convert (((hasDerivAt_pow 29 r).const_mul (57 : ℝ)).add
    ((hasDerivAt_id r).const_mul (58 : ℝ))) |>.add_const 56 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueTwentyNine {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueTwentyNine
      (185136 * (-28 * r ^ 29 + 29 * r ^ 28 + 2) / (criticalValueTwentyNineDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueTwentyNineNum (1653 * r ^ 28 + 3306) r :=
    hasDerivAt_criticalValueTwentyNineNum r
  have hD : HasDerivAt criticalValueTwentyNineDen (1653 * r ^ 28 + 58) r :=
    hasDerivAt_criticalValueTwentyNineDen r
  have hne : criticalValueTwentyNineDen r ≠ 0 := (criticalValueTwentyNineDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueTwentyNine
  refine h.congr_deriv ?_
  have hB : 0 < 57 * r ^ 29 + 58 * r + 56 := by positivity
  unfold criticalValueTwentyNineNum criticalValueTwentyNineDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueTwentyNine :
    StrictAntiOn criticalValueTwentyNine (Set.Ici (12 / 11 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (12 / 11 : ℝ))
  · intro r hr
    change 12 / 11 ≤ r at hr
    exact (hasDerivAt_criticalValueTwentyNine (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 12 / 11 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueTwentyNine hr0).deriv]
    have hnum : 185136 * (-28 * r ^ 29 + 29 * r ^ 28 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (twentyNine_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueTwentyNineDen_pos hr0))


noncomputable def maximumLowerTwentyNine : ℝ := 1327225246583319 / 1000000000000000
noncomputable def maximumUpperTwentyNine : ℝ := 1327225246583320 / 1000000000000000
noncomputable def twentyNineWitnessValue : ℝ := maximumLowerTwentyNine
noncomputable def twentyNineCap : ℝ := maximumUpperTwentyNine
noncomputable def twentyNinePos : ℝ := (twentyNineCap + 1) / 2

lemma maximumLowerTwentyNine_le_criticalValueTwentyNine_upper :
    maximumLowerTwentyNine ≤ criticalValueTwentyNine maximizerUpperTwentyNine := by
  norm_num [maximumLowerTwentyNine, criticalValueTwentyNine, criticalValueTwentyNineNum,
    criticalValueTwentyNineDen, maximizerUpperTwentyNine]

lemma criticalValueTwentyNine_lower_le_maximumUpperTwentyNine :
    criticalValueTwentyNine maximizerLowerTwentyNine ≤ maximumUpperTwentyNine := by
  norm_num [maximumUpperTwentyNine, criticalValueTwentyNine, criticalValueTwentyNineNum,
    criticalValueTwentyNineDen, maximizerLowerTwentyNine]

lemma fTwentyNine_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerTwentyNine maximizerUpperTwentyNine)
    (hroot : critTwentyNine r₀ = 0) :
    maximumLowerTwentyNine ≤ fTwentyNine r₀ ∧ fTwentyNine r₀ ≤ maximumUpperTwentyNine := by
  have hLdom : 12 / 11 ≤ maximizerLowerTwentyNine := by
    norm_num [maximizerLowerTwentyNine]
  have hUdom : 12 / 11 ≤ maximizerUpperTwentyNine := by
    norm_num [maximizerUpperTwentyNine]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fTwentyNine_eq_criticalValueTwentyNine_of_critTwentyNine_eq_zero hrpos hroot
  have hlower : criticalValueTwentyNine maximizerUpperTwentyNine ≤ fTwentyNine r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyNine hrdom hUdom hr₀.2).le
  have hupper : fTwentyNine r₀ ≤ criticalValueTwentyNine maximizerLowerTwentyNine := by
    rw [hid]
    exact (strictAntiOn_criticalValueTwentyNine hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerTwentyNine_le_criticalValueTwentyNine_upper.trans hlower,
    hupper.trans criticalValueTwentyNine_lower_le_maximumUpperTwentyNine⟩

theorem exists_twoLevelTwentyNine_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerTwentyNine maximizerUpperTwentyNine,
      critTwentyNine r₀ = 0 ∧
      IsMaxOn fTwentyNine (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fTwentyNine r < fTwentyNine r₀) ∧
      maximumLowerTwentyNine ≤ fTwentyNine r₀ ∧ fTwentyNine r₀ ≤ maximumUpperTwentyNine := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelTwentyNine_unique_maximizer
  have hbounds := fTwentyNine_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumTwentyNine_value_width :
    maximumUpperTwentyNine - maximumLowerTwentyNine = 1 / 1000000000000000 := by
  norm_num [maximumUpperTwentyNine, maximumLowerTwentyNine]

lemma fTwentyNine_le_sharpMenuConstant {r : ℝ} (hr : 12 / 11 ≤ r) :
    fTwentyNine r ≤ sharpMenuConstant 3 29 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 29) (c := fTwentyNine r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_twentyNine_twoLevel_of_twelve_elevenths_le hr)

lemma maximumLowerTwentyNine_le_sharpMenuConstant :
    maximumLowerTwentyNine ≤ sharpMenuConstant 3 29 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critTwentyNine_root
  have hLdom : 12 / 11 ≤ maximizerLowerTwentyNine := by
    norm_num [maximizerLowerTwentyNine]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fTwentyNine_maximizer_value_bounds hr₀ hroot).1.trans
    (fTwentyNine_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`58061/50000`. Every coefficient after shifting by `11/12` is nonnegative. -/
lemma capNormTwentyNine_le_complementCap {t : ℝ} (ht : 11 / 12 ≤ t) :
    capNormTwentyNine t ≤ 58061 / 50000 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 29 := by positivity
  have hB : 0 < 1 + 2 * t ^ 28 := by positivity
  have hg : capNormTwentyNine t =
      (1 + 58 * t ^ 28 - 56 * t ^ 29) /
        ((1 + 2 * t ^ 29) * (1 + 2 * t ^ 28)) := by
    unfold capNormTwentyNine
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hu : 0 ≤ t - 11 / 12 := by linarith
  have hcert : (58061/50000 : ℝ) *
        ((1 + 2 * t ^ 29) * (1 + 2 * t ^ 28)) -
        (1 + 58 * t ^ 28 - 56 * t ^ 29) =
        (58061/12500 : ℝ) * (t - 11/12) ^ 57 +
        (12134749/50000 : ℝ) * (t - 11/12) ^ 56 +
        (934375673/150000 : ℝ) * (t - 11/12) ^ 55 +
        (113059456433/1080000 : ℝ) * (t - 11/12) ^ 54 +
        (1243654020763/960000 : ℝ) * (t - 11/12) ^ 53 +
        (725050294104829/57600000 : ℝ) * (t - 11/12) ^ 52 +
        (103682192056990547/1036800000 : ℝ) * (t - 11/12) ^ 51 +
        (2769795702093890327/4147200000 : ℝ) * (t - 11/12) ^ 50 +
        (30467752723032793597/7962624000 : ℝ) * (t - 11/12) ^ 49 +
        (16422118717714675748783/859963392000 : ℝ) * (t - 11/12) ^ 48 +
        (180643305894861433236613/2149908480000 : ℝ) * (t - 11/12) ^ 47 +
        (8490235377058487362120811/25798901760000 : ℝ) * (t - 11/12) ^ 46 +
        (2148029550395797302616565183/1857520926720000 : ℝ) * (t - 11/12) ^ 45 +
        (1817563465719520794521709001/495338913792000 : ℝ) * (t - 11/12) ^ 44 +
        (31417882764580288019589541303/2972033482752000 : ℝ) * (t - 11/12) ^ 43 +
        (14860658547646476233265853036319/534966026895360000 : ℝ) * (t - 11/12) ^ 42 +
        (1144270708168778669961470683796563/17118912860651520000 : ℝ) * (t - 11/12) ^ 41 +
        (30356828787301128244271957552485289/205426954327818240000 : ℝ) * (t - 11/12) ^ 40 +
        (333925116660312410686991533077338179/1109305553370218496000 : ℝ) * (t - 11/12) ^ 39 +
        (2513225878022351301486304696318913663/4437222213480873984000 : ℝ) * (t - 11/12) ^ 38 +
        (525264208506671422010637681530652955567/532466665617704878080000 : ℝ) * (t - 11/12) ^ 37 +
        (30540361837459324108332790911853678987967/19168799962237375610880000 : ℝ) * (t - 11/12) ^ 36 +
        (30540361837459324108332790911853678987967/12779199974824917073920000 : ℝ) * (t - 11/12) ^ 35 +
        (102243820064537737232244560878814490524933/30670079939579800977408000 : ℝ) * (t - 11/12) ^ 34 +
        (19119594352068556862429732884338309728162471/4416491511299491340746752000 : ℝ) * (t - 11/12) ^ 33 +
        (2313470916600295380353997679004935477107658991/441649151129949134074675200000 : ℝ) * (t - 11/12) ^ 32 +
        (1957552314046403783376459574542637711398788377/331236863347461850556006400000 : ℝ) * (t - 11/12) ^ 31 +
        (667525339089823690131372714919039459586986836557/107320743724577639580146073600000 : ℝ) * (t - 11/12) ^ 30 +
        (5244841949991521924693307245096873791454303888477/858565949796621116641168588800000 : ℝ) * (t - 11/12) ^ 29 +
        (57693261449921590224956835981507018605463919628287/10302791397559453399694023065600000 : ℝ) * (t - 11/12) ^ 28 +
        (888476226331980190536916563752767185621600289977943/185450245156070161194492415180800000 : ℝ) * (t - 11/12) ^ 27 +
        (315265757741559323707031231685360102312270322384547/82422331180475627197552184524800000 : ℝ) * (t - 11/12) ^ 26 +
        (45083003368571169961529392270354612713667761909300493/15825087586651320421930019428761600000 : ℝ) * (t - 11/12) ^ 25 +
        (225415017195638658549180672045264216341040917315219777/113940630623889507037896139887083520000 : ℝ) * (t - 11/12) ^ 24 +
        (145856777030598570934696787096022309207943075623148571/113940630623889507037896139887083520000 : ℝ) * (t - 11/12) ^ 23 +
        (1054336171159258010252329830527744494210296911316222469/1367287567486674084454753678645002240000 : ℝ) * (t - 11/12) ^ 22 +
        (127574696846770764282821874909594608492628804062610617437/295334114577121602242226794587320483840000 : ℝ) * (t - 11/12) ^ 21 +
        (53098689355938136065568949410411466426032421009038563649/236267291661697281793781435669856387072000 : ℝ) * (t - 11/12) ^ 20 +
        (768535266935280719067102298703394064243500026732467762241/7088018749850918453813443070095691612160000 : ℝ) * (t - 11/12) ^ 19 +
        (12355766239434297190442927772742878846135363889613833357333/255168674994633064337283950523444898037760000 : ℝ) * (t - 11/12) ^ 18 +
        (5436649531099865964818540739913865192836065433364021608703/272179919994275268626436213891674557906944000 : ℝ) * (t - 11/12) ^ 17 +
        (123989485769224865013621405489317781411394176105331718664113/16330795199656516117586172833500473474416640000 : ℝ) * (t - 11/12) ^ 16 +
        (194872036131442442349872863898939269135485637829277852926413/73488578398454322529137777750752130634874880000 : ℝ) * (t - 11/12) ^ 15 +
        (249358710377807920073247306800816161000157117024648139069601/293954313593817290116551111003008522539499520000 : ℝ) * (t - 11/12) ^ 14 +
        (1747299083244758925175511591840455706414778573095326906543207/7054903526251614962797226664072204540947988480000 : ℝ) * (t - 11/12) ^ 13 +
        (50092957009732928678960367084326116629743028325956172592153269/761929580835174415982100479719798090422382755840000 : ℝ) * (t - 11/12) ^ 12 +
        (24086684461496333425664952271152877519550682865290589302271441/1523859161670348831964200959439596180844765511680000 : ℝ) * (t - 11/12) ^ 11 +
        (62724975805141323740504349899754986367791193057157636663484807/18286309940044185983570411513275154170137186140160000 : ℝ) * (t - 11/12) ^ 10 +
        (3530520673146851772309602446721359659937944396704440139953484801/5266457262732725563268278515823244400999509608366080000 : ℝ) * (t - 11/12) ^ 9 +
        (827937832012186067044619676012762236715430846234079088373910779/7021943016976967417691038021097659201332679477821440000 : ℝ) * (t - 11/12) ^ 8 +
        (1965338893507760360905626106604283701452271553106387299313828597/105329145254654511265365570316464888019990192167321600000 : ℝ) * (t - 11/12) ^ 7 +
        (10028556613791799241267886746488944272878918030953187583827118497/3791849229167562405553160531392735968719646918023577600000 : ℝ) * (t - 11/12) ^ 6 +
        (9990290249926431495945447241677701967349904019377573514940718039/30334793833340499244425284251141887749757175344188620800000 : ℝ) * (t - 11/12) ^ 5 +
        (12489584228740304712581558355439764053140230131489973737522669197/364017526000085990933103411013702652997086104130263449600000 : ℝ) * (t - 11/12) ^ 4 +
        (159740420368385645006874098784720220412099345725030520840860117007/58970839212013930531162752584219829785527948869102678835200000 : ℝ) * (t - 11/12) ^ 3 +
        (30796663707007785191724801564444562087018209261223017913174755331/235883356848055722124651010336879319142111795476410715340800000 : ℝ) * (t - 11/12) ^ 2 +
        (13684924825744167768384149516341379990290055804326934665858813079/11322401128706674661983248496170207318821366182867714336358400000 : ℝ) * (t - 11/12) ^ 1 +
        (1644389543904508179356353332107346609850106252646287187819823/407606440633440287831396945862127463477569182583237716108902400000 : ℝ) * (t - 11/12) ^ 0 := by
    ring
  have hpoly : 0 ≤ (58061 / 50000 : ℝ) *
      ((1 + 2 * t ^ 29) * (1 + 2 * t ^ 28)) -
      (1 + 58 * t ^ 28 - 56 * t ^ 29) := by
    rw [hcert]
    positivity
  linarith


lemma one_le_twentyNinePos : 1 ≤ twentyNinePos := by
  norm_num [twentyNinePos, twentyNineCap, maximumUpperTwentyNine]

lemma complementCap_le_twentyNinePos : 58061 / 50000 ≤ twentyNinePos := by
  norm_num [twentyNinePos, twentyNineCap, maximumUpperTwentyNine]

lemma one_add_negTwentyNine_le_twentyNinePos : 1 + 18 / 125 ≤ twentyNinePos := by
  norm_num [twentyNinePos, twentyNineCap, maximumUpperTwentyNine]

lemma capNormTwentyNine_le_twentyNinePos {t : ℝ} (ht : 0 ≤ t) :
    capNormTwentyNine t ≤ twentyNinePos := by
  by_cases hsmall : t ≤ 11 / 12
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormTwentyNine 0 = 1 := by norm_num [capNormTwentyNine]
      rw [h0]
      exact one_le_twentyNinePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelTwentyNine_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (12 / 11 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fTwentyNine (1 / t) ≤ fTwentyNine r₀ := hmax hmem
      rw [fTwentyNine_inv_eq_capNormTwentyNine htpos] at hle
      have hup' : fTwentyNine r₀ ≤ twentyNineCap := by simpa [twentyNineCap] using hup
      dsimp [twentyNinePos]
      linarith
  · have hlarge : 11 / 12 ≤ t := le_of_not_ge hsmall
    exact (capNormTwentyNine_le_complementCap hlarge).trans complementCap_le_twentyNinePos


lemma power_mean_twentyNine_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 28 + v ^ 28) ^ 29 ≤ 2 * (u ^ 29 + v ^ 29) ^ 28 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 28, v ^ 28]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (29 : ℝ) / 28) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 28) ^ ((29 : ℝ) / 28) = u ^ 29 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 28) ^ ((29 : ℝ) / 28) = v ^ 29 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 28 + 1 / 2 * v ^ 28
  let B : ℝ := 1 / 2 * u ^ 29 + 1 / 2 * v ^ 29
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((29 : ℝ) / 28) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 28
  have hleft : (A ^ ((29 : ℝ) / 28)) ^ (28 : ℕ) = A ^ (29 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 28 + 1 / 2 * v ^ 28 = (u ^ 28 + v ^ 28) / 2 by ring,
    show 1 / 2 * u ^ 29 + 1 / 2 * v ^ 29 = (u ^ 29 + v ^ 29) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_twentyNine_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 29 q a =
      29 / (∑ b ∈ t, (q a / q b) ^ 29) -
        28 / (∑ b ∈ t, (q a / q b) ^ 28) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-28 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-29 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 28 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 29 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-28 : ℝ) = ((q b) ^ 28)⁻¹ := by
    rw [show (-28 : ℝ) = -((28 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-29 : ℝ) = ((q b) ^ 29)⁻¹ := by
    rw [show (-29 : ℝ) = -((29 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 28) =
      q a ^ 28 * ∑ b ∈ t, q b ^ (-28 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 28) = ∑ b ∈ t, q a ^ 28 * ((q b) ^ 28)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 28 * ∑ b ∈ t, ((q b) ^ 28)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 28 * ∑ b ∈ t, q b ^ (-28 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 29) =
      q a ^ 29 * ∑ b ∈ t, q b ^ (-29 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 29) = ∑ b ∈ t, q a ^ 29 * ((q b) ^ 29)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 29 * ∑ b ∈ t, ((q b) ^ 29)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 29 * ∑ b ∈ t, q b ^ (-29 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-twenty-nine coefficient using only the other entries' ratios. -/
lemma menuCoeff_twentyNine_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 29 q a =
      29 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29) -
        28 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 28) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 28) =
          (q a / q a) ^ 28 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 28) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 28 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 29) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 29) =
          (q a / q a) ^ 29 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 29) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 29 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_twentyNine_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-twenty-nine coefficient on at most three actions is at most
`twentyNinePos`. -/
lemma menuCoeff_twentyNine_le_twentyNinePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 29 q a ≤ twentyNinePos := by
  classical
  rw [menuCoeff_twentyNine_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormTwentyNine] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 28) (c := twentyNinePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_twentyNine_two hu hv)
      (fun u hu => by simpa [capNormTwentyNine] using capNormTwentyNine_le_twentyNinePos hu))

end SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

namespace SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-28 : ℝ)) / (∑ a ∈ t, q a ^ (-29 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-29 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-29 : ℝ) ≤ q a ^ (-28 : ℝ) := by
    intro a ha
    rw [show (-28 : ℝ) = 1 + (-29) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_twentyNine_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 29 q a =
      (q a ^ (-29 : ℝ) / (∑ b ∈ t, q b ^ (-29 : ℝ))) *
        (29 - 28 * q a / ((∑ b ∈ t, q b ^ (-28 : ℝ)) /
          (∑ b ∈ t, q b ^ (-29 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-28 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-29 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-28 : ℝ) = q a * q a ^ (-29 : ℝ) := by
    rw [show (-28 : ℝ) = 1 + (-29) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar maximum behind the negative-part bound occurs at
`x = 841/784`. -/
lemma rpow_neg_twentyNine_mul_le {x : ℝ} (hx : 29 / 28 ≤ x) :
    x ^ (-29 : ℝ) * (28 * x - 29) ≤ (28 / 29) ^ 57 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-29 : ℝ) = (x ^ (29 : ℕ))⁻¹ := by
    rw [show (-29 : ℝ) = -((29 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (29 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (28 / 29 : ℝ) ^ 57 * x ^ 29 - (28 * x - 29) =
      ((784 * x - 841) ^ 2 * (
        (50046724783674093271518737461357191731641673162058620435236917194747489026048 : ℝ) * x ^ 27 +
        (107370651895586511329967495420921934301812875329824744352128182042812852731904 : ℝ) * x ^ 26 +
        (172765404803931612299431116675373750155276712026242238520675639855878078726144 : ℝ) * x ^ 25 +
        (247101539864126676775206750210866197075829446962703609856952743399308612599808 : ℝ) * x ^ 24 +
        (331333537987453021632571551223435063362201155764722155436379555482810177290240 : ℝ) * x ^ 23 +
        (426507406297114272234172461090166665746343630609384692941829397185270447603712 : ℝ) * x ^ 22 +
        (533768941511715927007349761572663937340290168664423402922735897370256616718336 : ℝ) * x ^ 21 +
        (654372711095266901768485640645204622890938821934081751979622288175489525743616 : ℝ) * x ^ 20 +
        (789691812863532394688403669330923754888634557273447828560867522193922229010432 : ℝ) * x ^ 19 +
        (941228478767333820766648931274527888125484215797859444188902474723765015019520 : ℝ) * x ^ 18 +
        (1110625594014873109172483324390389986358272255146173178340757244090503846166528 : ℝ) * x ^ 17 +
        (1299679208580484626364645374506935962700334369078754605266108778682904083431424 : ℝ) * x ^ 16 +
        (1510352124512163947708829493992807278933116034984909024168193800737690300186624 : ℝ) * x ^ 15 +
        (1744788649333420164866930775340591925251031023931742430392103003324721898979328 : ℝ) * x ^ 14 +
        (2005330613278161022211764917175798755196953021765573137700107451434162423070720 : ℝ) * x ^ 13 +
        (2294534756145487645823257544686866330776377539190268039191551519260041629663232 : ℝ) * x ^ 12 +
        (2615191598263076919031817053283492341446896498549367199961863207179593046818816 : ℝ) * x ^ 11 +
        (2970345919455766686697452472434386784575564165294141707159565218358694443483136 : ℝ) * x ^ 10 +
        (3363318980086713143901544292589928176780962287219039848264079692754647003430912 : ℝ) * x ^ 9 +
        (3797732629233251549437699718136586461698159618087020022006029835669519508439040 : ℝ) * x ^ 8 +
        (4277535456944416812156837673597592697707346748407835498000541640800981124907008 : ℝ) * x ^ 7 +
        (4807031160373275015702490927897391890973112824285821937804058639340363992530944 : ℝ) * x ^ 6 +
        (5390909307461749688586113289559325797025331711512097271738399017901244243247104 : ℝ) * x ^ 5 +
        (6034278696861576958430684928819067873067840243187675872491561988538083063758848 : ℝ) * x ^ 4 +
        (6742703528992062901307671695813185694688102737724324256969339435002827190451200 : ℝ) * x ^ 3 +
        (7522242620660226908162936188808730530614798697095922153208753881927133640122752 : ℝ) * x ^ 2 +
        (8379491914606150530006661697374403657705564855521835966096505808326109868831796 : ℝ) * x ^ 1 +
        (9321630555798640999650267840597716238267698470229978898792541514288701586888281 : ℝ) * x ^ 0) / 227345247625373055340470382364337701335110897990438955362651294991987143002618285309) := by
    ring_nf
  have hnonneg : 0 ≤ (28 / 29 : ℝ) ^ 57 * x ^ 29 - (28 * x - 29) := by
    rw [hfactor]
    positivity
  linarith


lemma neg_menuCoeff_twentyNine_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 29 q a ≤ (28 / 29) ^ 57 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-28 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-29 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-29 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 29 q a =
      (q a ^ (-29 : ℝ) / Z₁₁) * (29 - 28 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_twentyNine_eq_ratio ht hq ha
  have hM : 0 ≤ (28 / 29 : ℝ) ^ 57 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 29 q a
  · linarith
  have hcneg : menuCoeff t 29 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-29 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 29 - 28 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-29 : ℝ) / Z₁₁) * (29 - 28 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (29 : ℝ) / 28 < q a / μ := by
    have h1 : 29 < (28 * q a) / μ := by linarith [hbracket]
    have h2 : 29 * μ < 28 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 29 / 28 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-29 : ℝ) = q a₀ ^ (-29 : ℝ) * x ^ (-29 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-29 : ℝ) / Z₁₁ ≤ x ^ (-29 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-29 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 28 * q a / q a₀ - 29 = 28 * x - 29 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-29 : ℝ) / Z₁₁) * (29 - 28 * q a / μ)) =
        (q a ^ (-29 : ℝ) / Z₁₁) * (28 * q a / μ - 29) := by ring
    _ ≤ (q a ^ (-29 : ℝ) / Z₁₁) * (28 * q a / q a₀ - 29) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 28 * q a / μ = 28 * (q a / μ) := by ring
      have h2q0 : 28 * q a / q a₀ = 28 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-29 : ℝ) / Z₁₁) * (28 * x - 29) := by rw [hfactor]
    _ ≤ x ^ (-29 : ℝ) * (28 * x - 29) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (28 / 29) ^ 57 := rpow_neg_twentyNine_mul_le hx

lemma neg_twentyNine_constant_le_18_125 : (28 / 29 : ℝ) ^ 57 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_twentyNine_le_twentyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 29 q a|) ≤ twentyNineCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * twentyNinePos - 1 = twentyNineCap := by
    dsimp [twentyNinePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 29 q a) ht hcard (sum_menuCoeff ht hq)
    (P := twentyNinePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_twentyNine_le_twentyNinePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_twentyNine_le ht hq ha₀ hmin ha).trans
      neg_twentyNine_constant_le_18_125)
    one_le_twentyNinePos one_add_negTwentyNine_le_twentyNinePos

lemma menuMeanBound_fin_three_twentyNine_twentyNineCap :
    MenuMeanBound (Fin 3) 3 29 twentyNineCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyNine_le_twentyNineCap ht hcard hq

lemma universalMenuBound_three_twentyNine_twentyNineCap :
    UniversalMenuBound 3 29 twentyNineCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_twentyNine_le_twentyNineCap ht hcard hq

lemma sharpMenuConstant_three_twentyNine_le_twentyNineCap :
    sharpMenuConstant 3 29 ≤ twentyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_twentyNine_twentyNineCap

noncomputable def twentyNineRationalWitnessValue : ℝ := fTwentyNine maximizerUpperTwentyNine

lemma sum_abs_menuCoeff_twentyNine_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 29
      (witnessQ maximizerUpperTwentyNine) a|) = twentyNineRationalWitnessValue := by
  rw [sum_abs_menuCoeff_twentyNine_twoLevel_of_twelve_elevenths_le
    (by norm_num [maximizerUpperTwentyNine] : 12 / 11 ≤ maximizerUpperTwentyNine)]
  rfl

lemma twentyNineRationalWitnessValue_le_sharpMenuConstant :
    twentyNineRationalWitnessValue ≤ sharpMenuConstant 3 29 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 29) (c := twentyNineRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperTwentyNine)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperTwentyNine]) i)
    sum_abs_menuCoeff_twentyNine_twoLevel_maximizerUpper

lemma twentyNineWitnessValue_le_twentyNineRationalWitnessValue :
    twentyNineWitnessValue ≤ twentyNineRationalWitnessValue := by
  norm_num [twentyNineWitnessValue, maximumLowerTwentyNine, twentyNineRationalWitnessValue,
    fTwentyNine, fTwentyNineNum, fTwentyNineDen, maximizerUpperTwentyNine]

lemma twentyNineWitnessValue_le_sharpMenuConstant :
    twentyNineWitnessValue ≤ sharpMenuConstant 3 29 :=
  twentyNineWitnessValue_le_twentyNineRationalWitnessValue.trans
    twentyNineRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_twentyNine_bracket_twentyNineCap :
    twentyNineWitnessValue ≤ sharpMenuConstant 3 29 ∧
      sharpMenuConstant 3 29 ≤ twentyNineCap :=
  ⟨twentyNineWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_twentyNine_le_twentyNineCap⟩

lemma twentyNineCap_bracket_width :
    twentyNineCap - twentyNineWitnessValue = 1 / 1000000000000000 := by
  norm_num [twentyNineCap, twentyNineWitnessValue, maximumUpperTwentyNine, maximumLowerTwentyNine]

lemma twentyNineCap_eq_explicit : twentyNineCap = 1327225246583320 / 1000000000000000 := by
  rfl

lemma twentyNinePos_eq_explicit : twentyNinePos = 2327225246583320 / 2000000000000000 := by
  norm_num [twentyNinePos, twentyNineCap, maximumUpperTwentyNine]

lemma twentyNineCap_lt_four_thirds : twentyNineCap < 4 / 3 := by
  norm_num [twentyNineCap, maximumUpperTwentyNine]

lemma sharpMenuConstant_three_twentyNine_lt_four_thirds :
    sharpMenuConstant 3 29 < 4 / 3 :=
  sharpMenuConstant_three_twentyNine_le_twentyNineCap.trans_lt twentyNineCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_twentyNine_explicit :
    MenuMeanBound (Fin 3) 3 29 (1327225246583320 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_twentyNine_le_twentyNineCap (A := Fin 3) ht hcard hq
  norm_num [twentyNineCap, maximumUpperTwentyNine] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_twentyNine_bracket_explicit :
    (1327225246583319 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 29 ∧
      sharpMenuConstant 3 29 ≤ 1327225246583320 / 1000000000000000 := by
  simpa only [twentyNineWitnessValue, twentyNineCap, maximumLowerTwentyNine, maximumUpperTwentyNine] using
    sharpMenuConstant_three_twentyNine_bracket_twentyNineCap

end SafeAgents.Rough.Cap4.ThreeActionTwentyNineTightM7

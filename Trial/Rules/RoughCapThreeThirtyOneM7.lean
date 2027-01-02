import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-one: two-level scalar classification

The exponent-thirty-one maximizer lies in `[12/11, 3/2)`, so the classified domain is
`[12/11, ∞)` for the classified two-level profile. All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyOneNum (r : ℝ) : ℝ :=
  r ^ 61 + 122 * r ^ 31 - 122 * r ^ 30 - 4

noncomputable def fThirtyOneDen (r : ℝ) : ℝ := (r ^ 31 + 2) * (r ^ 30 + 2)

noncomputable def fThirtyOne (r : ℝ) : ℝ := fThirtyOneNum r / fThirtyOneDen r

noncomputable def critThirtyOne (r : ℝ) : ℝ :=
  900 * r ^ 62 - 961 * r ^ 61 - 244 * r ^ 31 - 3844 * r + 3600

noncomputable def critThirtyOneDeriv (r : ℝ) : ℝ :=
  55800 * r ^ 61 - 58621 * r ^ 60 - 7564 * r ^ 30 - 3844

noncomputable def capNormThirtyOne (t : ℝ) : ℝ :=
  31 / (1 + 2 * t ^ 31) - 30 / (1 + 2 * t ^ 30)

lemma menuCoeff_thirtyOne_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 31 (witnessQ r) a =
      if a = 0 then
        r ^ 30 * (r ^ 31 + 62 * r - 60) / ((r ^ 31 + 2) * (r ^ 30 + 2))
      else
        (-30 * r ^ 31 + 31 * r ^ 30 + 2) / ((r ^ 31 + 2) * (r ^ 30 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyOneDeriv_pos_of_twelve_elevenths_le {r : ℝ} (hr : 12 / 11 ≤ r) :
    0 < critThirtyOneDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h19 : (8 : ℝ) ≤ r ^ 30 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 30).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 30)
  have hlin : (24769 / 11 : ℝ) ≤ 55800 * r - 58621 := by linarith
  have h38 : (8 : ℝ) * r ^ 30 ≤ r ^ 60 := by
    calc
      (8 : ℝ) * r ^ 30 ≤ r ^ 30 * r ^ 30 :=
        mul_le_mul_of_nonneg_right h19 (pow_nonneg hr0 30)
      _ = r ^ 60 := by ring
  have hmul : (24769 / 11 : ℝ) * (8 * r ^ 30) ≤
      (55800 * r - 58621) * r ^ 60 := by
    apply mul_le_mul hlin h38
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 30)
    · linarith
  have hid : (55800 * r - 58621) * r ^ 60 =
      55800 * r ^ 61 - 58621 * r ^ 60 := by ring
  unfold critThirtyOneDeriv
  rw [← hid]
  linarith



lemma thirtyOne_negative_numerator_neg {r : ℝ} (hr : 12 / 11 ≤ r) :
    -30 * r ^ 31 + 31 * r ^ 30 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h18 : (8 : ℝ) ≤ r ^ 30 :=
    (by norm_num : (8 : ℝ) ≤ (12 / 11 : ℝ) ^ 30).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12 / 11) hr 30)
  have hlin : (5 / 4 : ℝ) ≤ 30 * r - 31 := by linarith
  have hprod : (8 : ℝ) * (5 / 4) ≤ r ^ 30 * (30 * r - 31) :=
    mul_le_mul h18 hlin (by norm_num) (by positivity)
  have hfactor : -30 * r ^ 31 + 31 * r ^ 30 + 2 =
      2 - r ^ 30 * (30 * r - 31) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyOneDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyOneDen r := by
  unfold fThirtyOneDen
  positivity

lemma fThirtyOne_inv_eq_capNormThirtyOne {t : ℝ} (ht : 0 < t) :
    fThirtyOne (1 / t) = 2 * capNormThirtyOne t - 1 := by
  unfold fThirtyOne fThirtyOneNum fThirtyOneDen capNormThirtyOne
  field_simp [ht.ne']
  ring

/-- On `r ≥ 12/11`, the exponent-thirty-one absolute coefficient sum is `fThirtyOne`. -/
lemma sum_abs_menuCoeff_thirtyOne_twoLevel_of_twelve_elevenths_le {r : ℝ}
    (hr : 12 / 11 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 31
      (witnessQ r) a|) = fThirtyOne r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 31 + 2) * (r ^ 30 + 2) := by positivity
  have hc0num : 0 < r ^ 30 * (r ^ 31 + 62 * r - 60) := by
    apply mul_pos (pow_pos hrpos 30)
    nlinarith [pow_pos hrpos 31]
  have hc0 : 0 < r ^ 30 * (r ^ 31 + 62 * r - 60) /
      ((r ^ 31 + 2) * (r ^ 30 + 2)) := div_pos hc0num hD
  have hcrnum : -30 * r ^ 31 + 31 * r ^ 30 + 2 < 0 :=
    thirtyOne_negative_numerator_neg hr
  have hcr : (-(30 * r ^ 31) + 31 * r ^ 30 + 2) /
      ((r ^ 31 + 2) * (r ^ 30 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyOne_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyOne fThirtyOneNum fThirtyOneDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyOneNum (r : ℝ) :
    HasDerivAt fThirtyOneNum (61 * r ^ 60 + 3782 * r ^ 30 - 3660 * r ^ 29) r := by
  unfold fThirtyOneNum
  convert (((hasDerivAt_pow 61 r).add ((hasDerivAt_pow 31 r).const_mul (122 : ℝ))).sub
    ((hasDerivAt_pow 30 r).const_mul (122 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyOne {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyOne
      (-4 * r ^ 29 * critThirtyOne r / ((r ^ 31 + 2) ^ 2 * (r ^ 30 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyOneNum (61 * r ^ 60 + 3782 * r ^ 30 - 3660 * r ^ 29) r :=
    hasDerivAt_fThirtyOneNum r
  have hD : HasDerivAt fThirtyOneDen
      ((31 * r ^ 30) * (r ^ 30 + 2) + (r ^ 31 + 2) * (30 * r ^ 29)) r := by
    unfold fThirtyOneDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 31 + 2) (31 * r ^ 30) r := by
      simpa using (hasDerivAt_pow 31 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 30 + 2) (30 * r ^ 29) r := by
      simpa using (hasDerivAt_pow 30 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyOneDen r ≠ 0 := (fThirtyOneDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyOne
  refine h.congr_deriv ?_
  unfold critThirtyOne fThirtyOneNum fThirtyOneDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyOne (r : ℝ) :
    HasDerivAt critThirtyOne (critThirtyOneDeriv r) r := by
  unfold critThirtyOne critThirtyOneDeriv
  convert (((((hasDerivAt_pow 62 r).const_mul (900 : ℝ)).sub
    ((hasDerivAt_pow 61 r).const_mul (961 : ℝ))).sub
    ((hasDerivAt_pow 31 r).const_mul (244 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (3844 : ℝ))) |>.add_const 3600 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyOne : StrictMonoOn critThirtyOne (Set.Ici (12 / 11 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (12 / 11 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyOne r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyOne r).hasDerivWithinAt
  · intro r hr
    have hr' : 12 / 11 ≤ r := interior_subset hr
    exact critThirtyOneDeriv_pos_of_twelve_elevenths_le hr'


noncomputable def maximizerLowerThirtyOne : ℝ := 1090946605164940444 / 1000000000000000000
noncomputable def maximizerUpperThirtyOne : ℝ := 1090946605164940445 / 1000000000000000000

lemma maximizerThirtyOne_interval_width :
    maximizerUpperThirtyOne - maximizerLowerThirtyOne = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyOne, maximizerLowerThirtyOne]

lemma critThirtyOne_lower_neg : critThirtyOne maximizerLowerThirtyOne < 0 := by
  norm_num [critThirtyOne, maximizerLowerThirtyOne]

lemma critThirtyOne_upper_pos : 0 < critThirtyOne maximizerUpperThirtyOne := by
  norm_num [critThirtyOne, maximizerUpperThirtyOne]

lemma exists_critThirtyOne_root :
    ∃ r ∈ Ioo maximizerLowerThirtyOne maximizerUpperThirtyOne, critThirtyOne r = 0 := by
  have hcont : ContinuousOn critThirtyOne
      (Icc maximizerLowerThirtyOne maximizerUpperThirtyOne) := by
    unfold critThirtyOne
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyOne maximizerLowerThirtyOne)
      (critThirtyOne maximizerUpperThirtyOne) := by
    constructor
    · exact critThirtyOne_lower_neg.le
    · exact critThirtyOne_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyOne, maximizerUpperThirtyOne] :
      maximizerLowerThirtyOne ≤ maximizerUpperThirtyOne) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyOne := by
    intro h
    subst r
    exact (ne_of_lt critThirtyOne_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyOne := by
    intro h
    subst r
    exact (ne_of_gt critThirtyOne_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyOne_neg_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyOne r₀ = 0) : critThirtyOne r < 0 := by
  have hlt := strictMonoOn_critThirtyOne hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyOne_pos_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyOne r₀ = 0) : 0 < critThirtyOne r := by
  have hlt := strictMonoOn_critThirtyOne hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyOne_Ici : ContinuousOn fThirtyOne (Set.Ici (12 / 11 : ℝ)) := by
  intro r hr
  change 12 / 11 ≤ r at hr
  exact (hasDerivAt_fThirtyOne (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyOne_pos_of_lt_root {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyOne r₀ = 0) : 0 < deriv fThirtyOne r := by
  rw [(hasDerivAt_fThirtyOne (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyOne_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 29 * critThirtyOne r := by
    have hpos : 0 < (4 * r ^ 29) * (-critThirtyOne r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyOne_neg_of_root_lt {r r₀ : ℝ} (hr : 12 / 11 ≤ r) (hr₀ : 12 / 11 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyOne r₀ = 0) : deriv fThirtyOne r < 0 := by
  rw [(hasDerivAt_fThirtyOne (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyOne_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 29 * critThirtyOne r < 0 := by
    have hpos : 0 < (4 * r ^ 29) * critThirtyOne r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyOne_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyOne maximizerUpperThirtyOne,
      critThirtyOne r₀ = 0 ∧
      IsMaxOn fThirtyOne (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fThirtyOne r < fThirtyOne r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyOne_root
  have hr₀2 : 12 / 11 ≤ r₀ := by
    have hlow : 12 / 11 ≤ maximizerLowerThirtyOne := by
      norm_num [maximizerLowerThirtyOne]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyOne (Icc (12 / 11 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (12 / 11 : ℝ) r₀)
    · exact continuousOn_fThirtyOne_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyOne_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyOne (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyOne_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 12 / 11 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyOne_neg_of_root_lt (by linarith) hr₀2 hr hroot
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


noncomputable def criticalValueThirtyOneNum (r : ℝ) : ℝ :=
  61 * r ^ 31 + 3782 * r - 3660

noncomputable def criticalValueThirtyOneDen (r : ℝ) : ℝ :=
  61 * r ^ 31 + 62 * r + 60

noncomputable def criticalValueThirtyOne (r : ℝ) : ℝ :=
  criticalValueThirtyOneNum r / criticalValueThirtyOneDen r

lemma criticalValueThirtyOneDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyOneDen r := by
  unfold criticalValueThirtyOneDen
  positivity

lemma fThirtyOne_eq_criticalValueThirtyOne_of_critThirtyOne_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyOne r = 0) : fThirtyOne r = criticalValueThirtyOne r := by
  have hD : 0 < fThirtyOneDen r := fThirtyOneDen_pos hr
  have hB : 0 < criticalValueThirtyOneDen r := criticalValueThirtyOneDen_pos hr.le
  change fThirtyOneNum r / fThirtyOneDen r = criticalValueThirtyOneNum r / criticalValueThirtyOneDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyOneNum r * criticalValueThirtyOneDen r -
      criticalValueThirtyOneNum r * fThirtyOneDen r = 4 * critThirtyOne r := by
    unfold fThirtyOneNum fThirtyOneDen criticalValueThirtyOneNum criticalValueThirtyOneDen critThirtyOne
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyOneNum (r : ℝ) :
    HasDerivAt criticalValueThirtyOneNum (1891 * r ^ 30 + 3782) r := by
  unfold criticalValueThirtyOneNum
  convert (((hasDerivAt_pow 31 r).const_mul (61 : ℝ)).add
    ((hasDerivAt_id r).const_mul (3782 : ℝ))) |>.sub_const 3660 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyOneDen (r : ℝ) :
    HasDerivAt criticalValueThirtyOneDen (1891 * r ^ 30 + 62) r := by
  unfold criticalValueThirtyOneDen
  convert (((hasDerivAt_pow 31 r).const_mul (61 : ℝ)).add
    ((hasDerivAt_id r).const_mul (62 : ℝ))) |>.add_const 60 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyOne {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyOne
      (226920 * (-30 * r ^ 31 + 31 * r ^ 30 + 2) / (criticalValueThirtyOneDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyOneNum (1891 * r ^ 30 + 3782) r :=
    hasDerivAt_criticalValueThirtyOneNum r
  have hD : HasDerivAt criticalValueThirtyOneDen (1891 * r ^ 30 + 62) r :=
    hasDerivAt_criticalValueThirtyOneDen r
  have hne : criticalValueThirtyOneDen r ≠ 0 := (criticalValueThirtyOneDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyOne
  refine h.congr_deriv ?_
  have hB : 0 < 61 * r ^ 31 + 62 * r + 60 := by positivity
  unfold criticalValueThirtyOneNum criticalValueThirtyOneDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyOne :
    StrictAntiOn criticalValueThirtyOne (Set.Ici (12 / 11 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (12 / 11 : ℝ))
  · intro r hr
    change 12 / 11 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyOne (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 12 / 11 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyOne hr0).deriv]
    have hnum : 226920 * (-30 * r ^ 31 + 31 * r ^ 30 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyOne_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyOneDen_pos hr0))


noncomputable def maximumLowerThirtyOne : ℝ := 1327238405576359 / 1000000000000000
noncomputable def maximumUpperThirtyOne : ℝ := 1327238405576360 / 1000000000000000
noncomputable def thirtyOneWitnessValue : ℝ := maximumLowerThirtyOne
noncomputable def thirtyOneCap : ℝ := maximumUpperThirtyOne
noncomputable def thirtyOnePos : ℝ := (thirtyOneCap + 1) / 2

lemma maximumLowerThirtyOne_le_criticalValueThirtyOne_upper :
    maximumLowerThirtyOne ≤ criticalValueThirtyOne maximizerUpperThirtyOne := by
  norm_num [maximumLowerThirtyOne, criticalValueThirtyOne, criticalValueThirtyOneNum,
    criticalValueThirtyOneDen, maximizerUpperThirtyOne]

lemma criticalValueThirtyOne_lower_le_maximumUpperThirtyOne :
    criticalValueThirtyOne maximizerLowerThirtyOne ≤ maximumUpperThirtyOne := by
  norm_num [maximumUpperThirtyOne, criticalValueThirtyOne, criticalValueThirtyOneNum,
    criticalValueThirtyOneDen, maximizerLowerThirtyOne]

lemma fThirtyOne_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyOne maximizerUpperThirtyOne)
    (hroot : critThirtyOne r₀ = 0) :
    maximumLowerThirtyOne ≤ fThirtyOne r₀ ∧ fThirtyOne r₀ ≤ maximumUpperThirtyOne := by
  have hLdom : 12 / 11 ≤ maximizerLowerThirtyOne := by
    norm_num [maximizerLowerThirtyOne]
  have hUdom : 12 / 11 ≤ maximizerUpperThirtyOne := by
    norm_num [maximizerUpperThirtyOne]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyOne_eq_criticalValueThirtyOne_of_critThirtyOne_eq_zero hrpos hroot
  have hlower : criticalValueThirtyOne maximizerUpperThirtyOne ≤ fThirtyOne r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyOne hrdom hUdom hr₀.2).le
  have hupper : fThirtyOne r₀ ≤ criticalValueThirtyOne maximizerLowerThirtyOne := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyOne hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyOne_le_criticalValueThirtyOne_upper.trans hlower,
    hupper.trans criticalValueThirtyOne_lower_le_maximumUpperThirtyOne⟩

theorem exists_twoLevelThirtyOne_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyOne maximizerUpperThirtyOne,
      critThirtyOne r₀ = 0 ∧
      IsMaxOn fThirtyOne (Set.Ici (12 / 11 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (12 / 11 : ℝ), r ≠ r₀ → fThirtyOne r < fThirtyOne r₀) ∧
      maximumLowerThirtyOne ≤ fThirtyOne r₀ ∧ fThirtyOne r₀ ≤ maximumUpperThirtyOne := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyOne_unique_maximizer
  have hbounds := fThirtyOne_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyOne_value_width :
    maximumUpperThirtyOne - maximumLowerThirtyOne = 1 / 1000000000000000 := by
  norm_num [maximumUpperThirtyOne, maximumLowerThirtyOne]

lemma fThirtyOne_le_sharpMenuConstant {r : ℝ} (hr : 12 / 11 ≤ r) :
    fThirtyOne r ≤ sharpMenuConstant 3 31 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 31) (c := fThirtyOne r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyOne_twoLevel_of_twelve_elevenths_le hr)

lemma maximumLowerThirtyOne_le_sharpMenuConstant :
    maximumLowerThirtyOne ≤ sharpMenuConstant 3 31 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyOne_root
  have hLdom : 12 / 11 ≤ maximizerLowerThirtyOne := by
    norm_num [maximizerLowerThirtyOne]
  have hrdom : 12 / 11 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyOne_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyOne_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`11636191239/10000000000`. On `[11/12, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyOneSign (t : ℝ) : ℝ :=
  3600 * t ^ 62 - 3844 * t ^ 61 - 244 * t ^ 31 - 961 * t + 900

lemma hasDerivAt_capNormThirtyOneSign (t : ℝ) :
    HasDerivAt capNormThirtyOneSign
      (223200 * t ^ 61 - 234484 * t ^ 60 - 7564 * t ^ 30 - 961) t := by
  unfold capNormThirtyOneSign
  convert (((((hasDerivAt_pow 62 t).const_mul (3600 : ℝ)).sub
    ((hasDerivAt_pow 61 t).const_mul (3844 : ℝ))).sub
    ((hasDerivAt_pow 31 t).const_mul (244 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (961 : ℝ))) |>.add_const 900 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyOneSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    223200 * t ^ 61 - 234484 * t ^ 60 - 7564 * t ^ 30 - 961 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 60)
  have hpow : t ^ 61 ≤ t ^ 60 := by
    rw [show 61 = 60 + 1 by norm_num, pow_succ]
    nlinarith
  have h30 := pow_nonneg ht0 30
  have h60 := pow_nonneg ht0 60
  nlinarith

lemma strictAntiOn_capNormThirtyOneSign :
    StrictAntiOn capNormThirtyOneSign (Icc (11 / 12 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (11 / 12 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyOneSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyOneSign t).deriv]
    exact capNormThirtyOneSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyOneSign_endpoint_neg :
    capNormThirtyOneSign (11 / 12 : ℝ) < 0 := by
  norm_num [capNormThirtyOneSign]

lemma hasDerivAt_capNormThirtyOne {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyOne
      (2 * t ^ 29 * capNormThirtyOneSign t /
        ((1 + 2 * t ^ 31) ^ 2 * (1 + 2 * t ^ 30) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 31) (62 * t ^ 30) t := by
    convert ((hasDerivAt_pow 31 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 30) (60 * t ^ 29) t := by
    convert ((hasDerivAt_pow 30 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 31 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 30 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (31 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (30 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyOne
  refine h.congr_deriv ?_
  unfold capNormThirtyOneSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyOne_Icc :
    StrictAntiOn capNormThirtyOne (Icc (11 / 12 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (11 / 12 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyOne (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyOne ht0).deriv]
    have hmem : t ∈ Icc (11 / 12 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (11 / 12 : ℝ) ∈ Icc (11 / 12 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyOneSign t < 0 :=
      (strictAntiOn_capNormThirtyOneSign hleft hmem ht.1).trans
        capNormThirtyOneSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 31 := by positivity
    have hB : 0 < 1 + 2 * t ^ 30 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 29) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyOne_endpoint_le_complementCap :
    capNormThirtyOne (11 / 12 : ℝ) ≤ 11636191239 / 10000000000 := by
  norm_num [capNormThirtyOne]

lemma capNormThirtyOne_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyOne t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 31 := by positivity
  have hB : 0 < 1 + 2 * t ^ 30 := by positivity
  have hg : capNormThirtyOne t =
      (1 + 62 * t ^ 30 - 60 * t ^ 31) /
        ((1 + 2 * t ^ 31) * (1 + 2 * t ^ 30)) := by
    unfold capNormThirtyOne
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 31 * t - 30 + 2 * t ^ 31 := by
    nlinarith [pow_nonneg ht0 31]
  have hfactor : (1 + 2 * t ^ 31) * (1 + 2 * t ^ 30) -
      (1 + 62 * t ^ 30 - 60 * t ^ 31) =
      2 * t ^ 30 * (31 * t - 30 + 2 * t ^ 31) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 31) * (1 + 2 * t ^ 30) -
      (1 + 62 * t ^ 30 - 60 * t ^ 31) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyOne_le_complementCap {t : ℝ} (ht : 11 / 12 ≤ t) :
    capNormThirtyOne t ≤ 11636191239 / 10000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (11 / 12 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (11 / 12 : ℝ) ∈ Icc (11 / 12 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyOne_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyOne_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyOne_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 11636191239 / 10000000000)


lemma one_le_thirtyOnePos : 1 ≤ thirtyOnePos := by
  norm_num [thirtyOnePos, thirtyOneCap, maximumUpperThirtyOne]

lemma complementCap_le_thirtyOnePos : 11636191239 / 10000000000 ≤ thirtyOnePos := by
  norm_num [thirtyOnePos, thirtyOneCap, maximumUpperThirtyOne]

lemma one_add_negThirtyOne_le_thirtyOnePos : 1 + 18 / 125 ≤ thirtyOnePos := by
  norm_num [thirtyOnePos, thirtyOneCap, maximumUpperThirtyOne]

lemma capNormThirtyOne_le_thirtyOnePos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyOne t ≤ thirtyOnePos := by
  by_cases hsmall : t ≤ 11 / 12
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyOne 0 = 1 := by norm_num [capNormThirtyOne]
      rw [h0]
      exact one_le_thirtyOnePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyOne_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (12 / 11 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyOne (1 / t) ≤ fThirtyOne r₀ := hmax hmem
      rw [fThirtyOne_inv_eq_capNormThirtyOne htpos] at hle
      have hup' : fThirtyOne r₀ ≤ thirtyOneCap := by simpa [thirtyOneCap] using hup
      dsimp [thirtyOnePos]
      linarith
  · have hlarge : 11 / 12 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyOne_le_complementCap hlarge).trans complementCap_le_thirtyOnePos


lemma power_mean_thirtyOne_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 30 + v ^ 30) ^ 31 ≤ 2 * (u ^ 31 + v ^ 31) ^ 30 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 30, v ^ 30]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (31 : ℝ) / 30) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 30) ^ ((31 : ℝ) / 30) = u ^ 31 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 30) ^ ((31 : ℝ) / 30) = v ^ 31 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 30 + 1 / 2 * v ^ 30
  let B : ℝ := 1 / 2 * u ^ 31 + 1 / 2 * v ^ 31
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((31 : ℝ) / 30) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 30
  have hleft : (A ^ ((31 : ℝ) / 30)) ^ (30 : ℕ) = A ^ (31 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 30 + 1 / 2 * v ^ 30 = (u ^ 30 + v ^ 30) / 2 by ring,
    show 1 / 2 * u ^ 31 + 1 / 2 * v ^ 31 = (u ^ 31 + v ^ 31) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyOne_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 31 q a =
      31 / (∑ b ∈ t, (q a / q b) ^ 31) -
        30 / (∑ b ∈ t, (q a / q b) ^ 30) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-30 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-31 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 30 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 31 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-30 : ℝ) = ((q b) ^ 30)⁻¹ := by
    rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-31 : ℝ) = ((q b) ^ 31)⁻¹ := by
    rw [show (-31 : ℝ) = -((31 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 30) =
      q a ^ 30 * ∑ b ∈ t, q b ^ (-30 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 30) = ∑ b ∈ t, q a ^ 30 * ((q b) ^ 30)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 30 * ∑ b ∈ t, ((q b) ^ 30)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 30 * ∑ b ∈ t, q b ^ (-30 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 31) =
      q a ^ 31 * ∑ b ∈ t, q b ^ (-31 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 31) = ∑ b ∈ t, q a ^ 31 * ((q b) ^ 31)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 31 * ∑ b ∈ t, ((q b) ^ 31)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 31 * ∑ b ∈ t, q b ^ (-31 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-one coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyOne_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 31 q a =
      31 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31) -
        30 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 30) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 30) =
          (q a / q a) ^ 30 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 30) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 30 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 31) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 31) =
          (q a / q a) ^ 31 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 31) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 31 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyOne_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-one coefficient on at most three actions is at most
`thirtyOnePos`. -/
lemma menuCoeff_thirtyOne_le_thirtyOnePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 31 q a ≤ thirtyOnePos := by
  classical
  rw [menuCoeff_thirtyOne_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyOne] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 30) (c := thirtyOnePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyOne_two hu hv)
      (fun u hu => by simpa [capNormThirtyOne] using capNormThirtyOne_le_thirtyOnePos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-30 : ℝ)) / (∑ a ∈ t, q a ^ (-31 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-31 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-31 : ℝ) ≤ q a ^ (-30 : ℝ) := by
    intro a ha
    rw [show (-30 : ℝ) = 1 + (-31) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyOne_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 31 q a =
      (q a ^ (-31 : ℝ) / (∑ b ∈ t, q b ^ (-31 : ℝ))) *
        (31 - 30 * q a / ((∑ b ∈ t, q b ^ (-30 : ℝ)) /
          (∑ b ∈ t, q b ^ (-31 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-30 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-31 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-30 : ℝ) = q a * q a ^ (-31 : ℝ) := by
    rw [show (-30 : ℝ) = 1 + (-31) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (31/30)^2`. -/
lemma bernoulliThirtyOne_left_identity (x : ℝ) :
    (30 / 31 : ℝ) ^ 61 * ((31 / 30 : ℝ) ^ 2) ^ 31 *
      (1 + 31 * (x / ((31 / 30 : ℝ) ^ 2) - 1)) = 30 * x - 31 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyOne_right_identity (x : ℝ) :
    (30 / 31 : ℝ) ^ 61 * ((31 / 30 : ℝ) ^ 2) ^ 31 *
      (x / ((31 / 30 : ℝ) ^ 2)) ^ 31 =
    (30 / 31 : ℝ) ^ 61 * x ^ 31 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyOne_mul_le {x : ℝ} (hx : 31 / 30 ≤ x) :
    x ^ (-31 : ℝ) * (30 * x - 31) ≤ (30 / 31 : ℝ) ^ 61 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-31 : ℝ) = (x ^ (31 : ℕ))⁻¹ := by
    rw [show (-31 : ℝ) = -((31 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (31 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((31 / 30 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((31 / 30 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 31
  have hM : 0 ≤ (30 / 31 : ℝ) ^ 61 * ((31 / 30 : ℝ) ^ 2) ^ 31 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyOne_left_identity, bernoulliThirtyOne_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyOne_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 31 q a ≤ (30 / 31) ^ 61 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-30 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-31 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-31 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 31 q a =
      (q a ^ (-31 : ℝ) / Z₁₁) * (31 - 30 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyOne_eq_ratio ht hq ha
  have hM : 0 ≤ (30 / 31 : ℝ) ^ 61 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 31 q a
  · linarith
  have hcneg : menuCoeff t 31 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-31 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 31 - 30 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-31 : ℝ) / Z₁₁) * (31 - 30 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (31 : ℝ) / 30 < q a / μ := by
    have h1 : 31 < (30 * q a) / μ := by linarith [hbracket]
    have h2 : 31 * μ < 30 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 31 / 30 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-31 : ℝ) = q a₀ ^ (-31 : ℝ) * x ^ (-31 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-31 : ℝ) / Z₁₁ ≤ x ^ (-31 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-31 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 30 * q a / q a₀ - 31 = 30 * x - 31 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-31 : ℝ) / Z₁₁) * (31 - 30 * q a / μ)) =
        (q a ^ (-31 : ℝ) / Z₁₁) * (30 * q a / μ - 31) := by ring
    _ ≤ (q a ^ (-31 : ℝ) / Z₁₁) * (30 * q a / q a₀ - 31) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 30 * q a / μ = 30 * (q a / μ) := by ring
      have h2q0 : 30 * q a / q a₀ = 30 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-31 : ℝ) / Z₁₁) * (30 * x - 31) := by rw [hfactor]
    _ ≤ x ^ (-31 : ℝ) * (30 * x - 31) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (30 / 31) ^ 61 := rpow_neg_thirtyOne_mul_le hx

lemma neg_thirtyOne_constant_le_18_125 : (30 / 31 : ℝ) ^ 61 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyOne_le_thirtyOneCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 31 q a|) ≤ thirtyOneCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyOnePos - 1 = thirtyOneCap := by
    dsimp [thirtyOnePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 31 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyOnePos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyOne_le_thirtyOnePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyOne_le ht hq ha₀ hmin ha).trans
      neg_thirtyOne_constant_le_18_125)
    one_le_thirtyOnePos one_add_negThirtyOne_le_thirtyOnePos

lemma menuMeanBound_fin_three_thirtyOne_thirtyOneCap :
    MenuMeanBound (Fin 3) 3 31 thirtyOneCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyOne_le_thirtyOneCap ht hcard hq

lemma universalMenuBound_three_thirtyOne_thirtyOneCap :
    UniversalMenuBound 3 31 thirtyOneCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyOne_le_thirtyOneCap ht hcard hq

lemma sharpMenuConstant_three_thirtyOne_le_thirtyOneCap :
    sharpMenuConstant 3 31 ≤ thirtyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyOne_thirtyOneCap

noncomputable def thirtyOneRationalWitnessValue : ℝ := fThirtyOne maximizerUpperThirtyOne

lemma sum_abs_menuCoeff_thirtyOne_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 31
      (witnessQ maximizerUpperThirtyOne) a|) = thirtyOneRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyOne_twoLevel_of_twelve_elevenths_le
    (by norm_num [maximizerUpperThirtyOne] : 12 / 11 ≤ maximizerUpperThirtyOne)]
  rfl

lemma thirtyOneRationalWitnessValue_le_sharpMenuConstant :
    thirtyOneRationalWitnessValue ≤ sharpMenuConstant 3 31 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 31) (c := thirtyOneRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyOne)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyOne]) i)
    sum_abs_menuCoeff_thirtyOne_twoLevel_maximizerUpper

lemma thirtyOneWitnessValue_le_thirtyOneRationalWitnessValue :
    thirtyOneWitnessValue ≤ thirtyOneRationalWitnessValue := by
  norm_num [thirtyOneWitnessValue, maximumLowerThirtyOne, thirtyOneRationalWitnessValue,
    fThirtyOne, fThirtyOneNum, fThirtyOneDen, maximizerUpperThirtyOne]

lemma thirtyOneWitnessValue_le_sharpMenuConstant :
    thirtyOneWitnessValue ≤ sharpMenuConstant 3 31 :=
  thirtyOneWitnessValue_le_thirtyOneRationalWitnessValue.trans
    thirtyOneRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyOne_bracket_thirtyOneCap :
    thirtyOneWitnessValue ≤ sharpMenuConstant 3 31 ∧
      sharpMenuConstant 3 31 ≤ thirtyOneCap :=
  ⟨thirtyOneWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyOne_le_thirtyOneCap⟩

lemma thirtyOneCap_bracket_width :
    thirtyOneCap - thirtyOneWitnessValue = 1 / 1000000000000000 := by
  norm_num [thirtyOneCap, thirtyOneWitnessValue, maximumUpperThirtyOne, maximumLowerThirtyOne]

lemma thirtyOneCap_eq_explicit : thirtyOneCap = 1327238405576360 / 1000000000000000 := by
  rfl

lemma thirtyOnePos_eq_explicit : thirtyOnePos = 2327238405576360 / 2000000000000000 := by
  norm_num [thirtyOnePos, thirtyOneCap, maximumUpperThirtyOne]

lemma thirtyOneCap_lt_four_thirds : thirtyOneCap < 4 / 3 := by
  norm_num [thirtyOneCap, maximumUpperThirtyOne]

lemma sharpMenuConstant_three_thirtyOne_lt_four_thirds :
    sharpMenuConstant 3 31 < 4 / 3 :=
  sharpMenuConstant_three_thirtyOne_le_thirtyOneCap.trans_lt thirtyOneCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyOne_explicit :
    MenuMeanBound (Fin 3) 3 31 (1327238405576360 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyOne_le_thirtyOneCap (A := Fin 3) ht hcard hq
  norm_num [thirtyOneCap, maximumUpperThirtyOne] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyOne_bracket_explicit :
    (1327238405576359 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 31 ∧
      sharpMenuConstant 3 31 ≤ 1327238405576360 / 1000000000000000 := by
  simpa only [thirtyOneWitnessValue, thirtyOneCap, maximumLowerThirtyOne, maximumUpperThirtyOne] using
    sharpMenuConstant_three_thirtyOne_bracket_thirtyOneCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyOneTightM7

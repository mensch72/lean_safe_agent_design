import Trial.Rules.RoughCapThreeTwelve
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirteen: exact two-level scalar classification

The exponent-thirteen maximizer lies in `[6/5, 3/2)`, so the classified domain is
`[6/5, ∞)` for the classified two-level profile.  All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirteenNum (r : ℝ) : ℝ :=
  r ^ 25 + 50 * r ^ 13 - 50 * r ^ 12 - 4

noncomputable def fThirteenDen (r : ℝ) : ℝ := (r ^ 13 + 2) * (r ^ 12 + 2)

noncomputable def fThirteen (r : ℝ) : ℝ := fThirteenNum r / fThirteenDen r

noncomputable def critThirteen (r : ℝ) : ℝ :=
  144 * r ^ 26 - 169 * r ^ 25 - 100 * r ^ 13 - 676 * r + 576

noncomputable def critThirteenDeriv (r : ℝ) : ℝ :=
  3744 * r ^ 25 - 4225 * r ^ 24 - 1300 * r ^ 12 - 676

noncomputable def capNormThirteen (t : ℝ) : ℝ :=
  13 / (1 + 2 * t ^ 13) - 12 / (1 + 2 * t ^ 12)

lemma menuCoeff_thirteen_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 13 (witnessQ r) a =
      if a = 0 then
        r ^ 12 * (r ^ 13 + 26 * r - 24) / ((r ^ 13 + 2) * (r ^ 12 + 2))
      else
        (-12 * r ^ 13 + 13 * r ^ 12 + 2) / ((r ^ 13 + 2) * (r ^ 12 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirteenDeriv_pos_of_six_fifths_le {r : ℝ} (hr : 6 / 5 ≤ r) :
    0 < critThirteenDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have h12 : (8 : ℝ) ≤ r ^ 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 12
    norm_num at h
    exact (by norm_num : (8 : ℝ) ≤ 2176782336 / 244140625).trans h
  have hlin : (1339 / 5 : ℝ) ≤ 3744 * r - 4225 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlin (pow_nonneg hr0 24)
  have hr24 : (8 : ℝ) * r ^ 12 ≤ r ^ 24 := by
    calc
      (8 : ℝ) * r ^ 12 ≤ r ^ 12 * r ^ 12 :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      _ = r ^ 24 := by ring
  have hrem : 1300 * r ^ 12 + 676 < (1339 / 5 : ℝ) * r ^ 24 := by
    have h676 : (676 : ℝ) ≤ 85 * r ^ 12 := by nlinarith [h12]
    have hr12pos : 0 < r ^ 12 := by positivity
    calc
      1300 * r ^ 12 + 676 ≤ 1300 * r ^ 12 + 85 * r ^ 12 := by linarith
      _ = 1385 * r ^ 12 := by ring
      _ < (10712 / 5 : ℝ) * r ^ 12 := by nlinarith
      _ = (1339 / 5 : ℝ) * (8 * r ^ 12) := by ring
      _ ≤ (1339 / 5 : ℝ) * r ^ 24 :=
        mul_le_mul_of_nonneg_left hr24 (by norm_num)
  have hidentity : (3744 * r - 4225) * r ^ 24 =
      3744 * r ^ 25 - 4225 * r ^ 24 := by ring
  unfold critThirteenDeriv
  linarith


lemma thirteen_negative_numerator_neg {r : ℝ} (hr : 6 / 5 ≤ r) :
    -12 * r ^ 13 + 13 * r ^ 12 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h12 : (8 : ℝ) ≤ r ^ 12 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 / 5) hr 12
    norm_num at h
    exact (by norm_num : (8 : ℝ) ≤ 2176782336 / 244140625).trans h
  have hlin : (7 / 5 : ℝ) ≤ 12 * r - 13 := by linarith
  have hprod : (8 : ℝ) * (7 / 5) ≤ r ^ 12 * (12 * r - 13) :=
    mul_le_mul h12 hlin (by norm_num) (by positivity)
  have hfactor : -12 * r ^ 13 + 13 * r ^ 12 + 2 =
      2 - r ^ 12 * (12 * r - 13) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirteenDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirteenDen r := by
  unfold fThirteenDen
  positivity

lemma fThirteen_inv_eq_capNormThirteen {t : ℝ} (ht : 0 < t) :
    fThirteen (1 / t) = 2 * capNormThirteen t - 1 := by
  unfold fThirteen fThirteenNum fThirteenDen capNormThirteen
  field_simp [ht.ne']
  ring

/-- On `r ≥ 6/5`, the exponent-thirteen absolute coefficient sum is `fThirteen`. -/
lemma sum_abs_menuCoeff_thirteen_twoLevel_of_six_fifths_le {r : ℝ}
    (hr : 6 / 5 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 13
      (witnessQ r) a|) = fThirteen r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 13 + 2) * (r ^ 12 + 2) := by positivity
  have hc0num : 0 < r ^ 12 * (r ^ 13 + 26 * r - 24) := by
    apply mul_pos (pow_pos hrpos 12)
    nlinarith [pow_pos hrpos 13]
  have hc0 : 0 < r ^ 12 * (r ^ 13 + 26 * r - 24) /
      ((r ^ 13 + 2) * (r ^ 12 + 2)) := div_pos hc0num hD
  have hcrnum : -12 * r ^ 13 + 13 * r ^ 12 + 2 < 0 :=
    thirteen_negative_numerator_neg hr
  have hcr : (-(12 * r ^ 13) + 13 * r ^ 12 + 2) /
      ((r ^ 13 + 2) * (r ^ 12 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirteen_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirteen fThirteenNum fThirteenDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirteenNum (r : ℝ) :
    HasDerivAt fThirteenNum (25 * r ^ 24 + 650 * r ^ 12 - 600 * r ^ 11) r := by
  unfold fThirteenNum
  convert (((hasDerivAt_pow 25 r).add ((hasDerivAt_pow 13 r).const_mul (50 : ℝ))).sub
    ((hasDerivAt_pow 12 r).const_mul (50 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirteen {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirteen
      (-4 * r ^ 11 * critThirteen r / ((r ^ 13 + 2) ^ 2 * (r ^ 12 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirteenNum (25 * r ^ 24 + 650 * r ^ 12 - 600 * r ^ 11) r :=
    hasDerivAt_fThirteenNum r
  have hD : HasDerivAt fThirteenDen
      ((13 * r ^ 12) * (r ^ 12 + 2) + (r ^ 13 + 2) * (12 * r ^ 11)) r := by
    unfold fThirteenDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 13 + 2) (13 * r ^ 12) r := by
      simpa using (hasDerivAt_pow 13 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 12 + 2) (12 * r ^ 11) r := by
      simpa using (hasDerivAt_pow 12 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirteenDen r ≠ 0 := (fThirteenDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirteen
  refine h.congr_deriv ?_
  unfold critThirteen fThirteenNum fThirteenDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirteen (r : ℝ) :
    HasDerivAt critThirteen (critThirteenDeriv r) r := by
  unfold critThirteen critThirteenDeriv
  convert (((((hasDerivAt_pow 26 r).const_mul (144 : ℝ)).sub
    ((hasDerivAt_pow 25 r).const_mul (169 : ℝ))).sub
    ((hasDerivAt_pow 13 r).const_mul (100 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (676 : ℝ))) |>.add_const 576 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirteen : StrictMonoOn critThirteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (6 / 5 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirteen r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirteen r).hasDerivWithinAt
  · intro r hr
    have hr' : 6 / 5 ≤ r := interior_subset hr
    exact critThirteenDeriv_pos_of_six_fifths_le hr'


noncomputable def maximizerLowerThirteen : ℝ := 1236748802475488954 / 1000000000000000000
noncomputable def maximizerUpperThirteen : ℝ := 1236748802475488955 / 1000000000000000000

lemma maximizerThirteen_interval_width :
    maximizerUpperThirteen - maximizerLowerThirteen = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirteen, maximizerLowerThirteen]

lemma critThirteen_lower_neg : critThirteen maximizerLowerThirteen < 0 := by
  norm_num [critThirteen, maximizerLowerThirteen]

lemma critThirteen_upper_pos : 0 < critThirteen maximizerUpperThirteen := by
  norm_num [critThirteen, maximizerUpperThirteen]

lemma exists_critThirteen_root :
    ∃ r ∈ Ioo maximizerLowerThirteen maximizerUpperThirteen, critThirteen r = 0 := by
  have hcont : ContinuousOn critThirteen
      (Icc maximizerLowerThirteen maximizerUpperThirteen) := by
    unfold critThirteen
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirteen maximizerLowerThirteen)
      (critThirteen maximizerUpperThirteen) := by
    constructor
    · exact critThirteen_lower_neg.le
    · exact critThirteen_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirteen, maximizerUpperThirteen] :
      maximizerLowerThirteen ≤ maximizerUpperThirteen) hcont hzero
  have hrlow : r ≠ maximizerLowerThirteen := by
    intro h
    subst r
    exact (ne_of_lt critThirteen_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirteen := by
    intro h
    subst r
    exact (ne_of_gt critThirteen_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirteen_neg_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critThirteen r₀ = 0) : critThirteen r < 0 := by
  have hlt := strictMonoOn_critThirteen hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirteen_pos_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critThirteen r₀ = 0) : 0 < critThirteen r := by
  have hlt := strictMonoOn_critThirteen hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirteen_Ici : ContinuousOn fThirteen (Set.Ici (6 / 5 : ℝ)) := by
  intro r hr
  change 6 / 5 ≤ r at hr
  exact (hasDerivAt_fThirteen (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirteen_pos_of_lt_root {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r < r₀) (hroot : critThirteen r₀ = 0) : 0 < deriv fThirteen r := by
  rw [(hasDerivAt_fThirteen (by linarith : 0 < r)).deriv]
  have hcrit := critThirteen_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 11 * critThirteen r := by
    have hpos : 0 < (4 * r ^ 11) * (-critThirteen r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirteen_neg_of_root_lt {r r₀ : ℝ} (hr : 6 / 5 ≤ r) (hr₀ : 6 / 5 ≤ r₀)
    (h : r₀ < r) (hroot : critThirteen r₀ = 0) : deriv fThirteen r < 0 := by
  rw [(hasDerivAt_fThirteen (by linarith : 0 < r)).deriv]
  have hcrit := critThirteen_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 11 * critThirteen r < 0 := by
    have hpos : 0 < (4 * r ^ 11) * critThirteen r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirteen_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirteen maximizerUpperThirteen,
      critThirteen r₀ = 0 ∧
      IsMaxOn fThirteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fThirteen r < fThirteen r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirteen_root
  have hr₀2 : 6 / 5 ≤ r₀ := by
    have hlow : 6 / 5 ≤ maximizerLowerThirteen := by
      norm_num [maximizerLowerThirteen]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirteen (Icc (6 / 5 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (6 / 5 : ℝ) r₀)
    · exact continuousOn_fThirteen_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirteen_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirteen (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirteen_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 6 / 5 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirteen_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (6 / 5 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirteenNum (r : ℝ) : ℝ :=
  25 * r ^ 13 + 650 * r - 600

noncomputable def criticalValueThirteenDen (r : ℝ) : ℝ :=
  25 * r ^ 13 + 26 * r + 24

noncomputable def criticalValueThirteen (r : ℝ) : ℝ :=
  criticalValueThirteenNum r / criticalValueThirteenDen r

lemma criticalValueThirteenDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirteenDen r := by
  unfold criticalValueThirteenDen
  positivity

lemma fThirteen_eq_criticalValueThirteen_of_critThirteen_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirteen r = 0) : fThirteen r = criticalValueThirteen r := by
  have hD : 0 < fThirteenDen r := fThirteenDen_pos hr
  have hB : 0 < criticalValueThirteenDen r := criticalValueThirteenDen_pos hr.le
  change fThirteenNum r / fThirteenDen r = criticalValueThirteenNum r / criticalValueThirteenDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirteenNum r * criticalValueThirteenDen r -
      criticalValueThirteenNum r * fThirteenDen r = 4 * critThirteen r := by
    unfold fThirteenNum fThirteenDen criticalValueThirteenNum criticalValueThirteenDen critThirteen
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirteenNum (r : ℝ) :
    HasDerivAt criticalValueThirteenNum (325 * r ^ 12 + 650) r := by
  unfold criticalValueThirteenNum
  convert (((hasDerivAt_pow 13 r).const_mul (25 : ℝ)).add
    ((hasDerivAt_id r).const_mul (650 : ℝ))) |>.sub_const 600 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirteenDen (r : ℝ) :
    HasDerivAt criticalValueThirteenDen (325 * r ^ 12 + 26) r := by
  unfold criticalValueThirteenDen
  convert (((hasDerivAt_pow 13 r).const_mul (25 : ℝ)).add
    ((hasDerivAt_id r).const_mul (26 : ℝ))) |>.add_const 24 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirteen {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirteen
      (15600 * (-12 * r ^ 13 + 13 * r ^ 12 + 2) / (criticalValueThirteenDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirteenNum (325 * r ^ 12 + 650) r :=
    hasDerivAt_criticalValueThirteenNum r
  have hD : HasDerivAt criticalValueThirteenDen (325 * r ^ 12 + 26) r :=
    hasDerivAt_criticalValueThirteenDen r
  have hne : criticalValueThirteenDen r ≠ 0 := (criticalValueThirteenDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirteen
  refine h.congr_deriv ?_
  have hB : 0 < 25 * r ^ 13 + 26 * r + 24 := by positivity
  unfold criticalValueThirteenNum criticalValueThirteenDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirteen :
    StrictAntiOn criticalValueThirteen (Set.Ici (6 / 5 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (6 / 5 : ℝ))
  · intro r hr
    change 6 / 5 ≤ r at hr
    exact (hasDerivAt_criticalValueThirteen (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 6 / 5 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirteen hr0).deriv]
    have hnum : 15600 * (-12 * r ^ 13 + 13 * r ^ 12 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirteen_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirteenDen_pos hr0))


noncomputable def maximumLowerThirteen : ℝ := 1326789732560053 / 1000000000000000
noncomputable def maximumUpperThirteen : ℝ := 1326789732560054 / 1000000000000000
noncomputable def thirteenWitnessValue : ℝ := maximumLowerThirteen
noncomputable def thirteenCap : ℝ := maximumUpperThirteen
noncomputable def thirteenPos : ℝ := (thirteenCap + 1) / 2

lemma maximumLowerThirteen_le_criticalValueThirteen_upper :
    maximumLowerThirteen ≤ criticalValueThirteen maximizerUpperThirteen := by
  norm_num [maximumLowerThirteen, criticalValueThirteen, criticalValueThirteenNum,
    criticalValueThirteenDen, maximizerUpperThirteen]

lemma criticalValueThirteen_lower_le_maximumUpperThirteen :
    criticalValueThirteen maximizerLowerThirteen ≤ maximumUpperThirteen := by
  norm_num [maximumUpperThirteen, criticalValueThirteen, criticalValueThirteenNum,
    criticalValueThirteenDen, maximizerLowerThirteen]

lemma fThirteen_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirteen maximizerUpperThirteen)
    (hroot : critThirteen r₀ = 0) :
    maximumLowerThirteen ≤ fThirteen r₀ ∧ fThirteen r₀ ≤ maximumUpperThirteen := by
  have hLdom : 6 / 5 ≤ maximizerLowerThirteen := by
    norm_num [maximizerLowerThirteen]
  have hUdom : 6 / 5 ≤ maximizerUpperThirteen := by
    norm_num [maximizerUpperThirteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirteen_eq_criticalValueThirteen_of_critThirteen_eq_zero hrpos hroot
  have hlower : criticalValueThirteen maximizerUpperThirteen ≤ fThirteen r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirteen hrdom hUdom hr₀.2).le
  have hupper : fThirteen r₀ ≤ criticalValueThirteen maximizerLowerThirteen := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirteen hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirteen_le_criticalValueThirteen_upper.trans hlower,
    hupper.trans criticalValueThirteen_lower_le_maximumUpperThirteen⟩

theorem exists_twoLevelThirteen_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirteen maximizerUpperThirteen,
      critThirteen r₀ = 0 ∧
      IsMaxOn fThirteen (Set.Ici (6 / 5 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (6 / 5 : ℝ), r ≠ r₀ → fThirteen r < fThirteen r₀) ∧
      maximumLowerThirteen ≤ fThirteen r₀ ∧ fThirteen r₀ ≤ maximumUpperThirteen := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirteen_unique_maximizer
  have hbounds := fThirteen_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirteen_value_width :
    maximumUpperThirteen - maximumLowerThirteen = 1 / 1000000000000000 := by
  norm_num [maximumUpperThirteen, maximumLowerThirteen]

lemma fThirteen_le_sharpMenuConstant {r : ℝ} (hr : 6 / 5 ≤ r) :
    fThirteen r ≤ sharpMenuConstant 3 13 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 13) (c := fThirteen r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirteen_twoLevel_of_six_fifths_le hr)

lemma maximumLowerThirteen_le_sharpMenuConstant :
    maximumLowerThirteen ≤ sharpMenuConstant 3 13 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirteen_root
  have hLdom : 6 / 5 ≤ maximizerLowerThirteen := by
    norm_num [maximizerLowerThirteen]
  have hrdom : 6 / 5 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirteen_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirteen_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirteenM8

namespace SafeAgents.Rough.Cap4.ThreeActionThirteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163/1000`. Every coefficient after shifting by `5/6` is nonnegative. -/
lemma capNormThirteen_le_complementCap {t : ℝ} (ht : 5 / 6 ≤ t) :
    capNormThirteen t ≤ 1163 / 1000 := by
  have ht0 : 0 ≤ t := by linarith
  have h₁₃ : 0 < 1 + 2 * t ^ 13 := by positivity
  have h₁₂ : 0 < 1 + 2 * t ^ 12 := by positivity
  have hg : capNormThirteen t =
      (1 + 26 * t ^ 12 - 24 * t ^ 13) /
        ((1 + 2 * t ^ 13) * (1 + 2 * t ^ 12)) := by
    unfold capNormThirteen
    field_simp [h₁₃.ne', h₁₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₁₃ h₁₂)]
  have hu : 0 ≤ t - 5 / 6 := by linarith
  have hcert : (1163 / 1000 : ℝ) *
        ((1 + 2 * t ^ 13) * (1 + 2 * t ^ 12)) -
        (1 + 26 * t ^ 12 - 24 * t ^ 13) =
        (1163/250 : ℝ) * (t - 5 / 6) ^ 25 +
        (1163/12 : ℝ) * (t - 5 / 6) ^ 24 +
        (5815/6 : ℝ) * (t - 5 / 6) ^ 23 +
        (668725/108 : ℝ) * (t - 5 / 6) ^ 22 +
        (36779875/1296 : ℝ) * (t - 5 / 6) ^ 21 +
        (257459125/2592 : ℝ) * (t - 5 / 6) ^ 20 +
        (6436478125/23328 : ℝ) * (t - 5 / 6) ^ 19 +
        (87352203125/139968 : ℝ) * (t - 5 / 6) ^ 18 +
        (436761015625/373248 : ℝ) * (t - 5 / 6) ^ 17 +
        (37124686328125/20155392 : ℝ) * (t - 5 / 6) ^ 16 +
        (37124686328125/15116544 : ℝ) * (t - 5 / 6) ^ 15 +
        (84374287109375/30233088 : ℝ) * (t - 5 / 6) ^ 14 +
        (369141087726751721/136048896000 : ℝ) * (t - 5 / 6) ^ 13 +
        (1845901011098540941/816293376000 : ℝ) * (t - 5 / 6) ^ 12 +
        (263863802868376267/163258675200 : ℝ) * (t - 5 / 6) ^ 11 +
        (581996361821108773/587731230720 : ℝ) * (t - 5 / 6) ^ 10 +
        (2934577393803525305/5642219814912 : ℝ) * (t - 5 / 6) ^ 9 +
        (883008648596984525/3761479876608 : ℝ) * (t - 5 / 6) ^ 8 +
        (4650868875563687425/50779978334208 : ℝ) * (t - 5 / 6) ^ 7 +
        (9466290538109128625/304679870005248 : ℝ) * (t - 5 / 6) ^ 6 +
        (11083029566434120625/1218719480020992 : ℝ) * (t - 5 / 6) ^ 5 +
        (48301211620057859375/21936950640377856 : ℝ) * (t - 5 / 6) ^ 4 +
        (26352366570775390625/65810851921133568 : ℝ) * (t - 5 / 6) ^ 3 +
        (5933946688791171875/131621703842267136 : ℝ) * (t - 5 / 6) ^ 2 +
        (15280224351555859375/9476762676643233792 : ℝ) * (t - 5 / 6) ^ 1 +
        (121528603088531815447/7107572007482425344000 : ℝ) * (t - 5 / 6) ^ 0 := by
    ring
  have hpoly : 0 ≤ (1163 / 1000 : ℝ) *
      ((1 + 2 * t ^ 13) * (1 + 2 * t ^ 12)) -
      (1 + 26 * t ^ 12 - 24 * t ^ 13) := by
    rw [hcert]
    positivity
  linarith

lemma one_le_thirteenPos : 1 ≤ thirteenPos := by
  norm_num [thirteenPos, thirteenCap, maximumUpperThirteen]

lemma complementCap_le_thirteenPos : 1163 / 1000 ≤ thirteenPos := by
  norm_num [thirteenPos, thirteenCap, maximumUpperThirteen]

lemma one_add_negThirteen_le_thirteenPos : 1 + 17 / 125 ≤ thirteenPos := by
  norm_num [thirteenPos, thirteenCap, maximumUpperThirteen]

lemma capNormThirteen_le_thirteenPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirteen t ≤ thirteenPos := by
  by_cases hsmall : t ≤ 5 / 6
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirteen 0 = 1 := by norm_num [capNormThirteen]
      rw [h0]
      exact one_le_thirteenPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirteen_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (6 / 5 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirteen (1 / t) ≤ fThirteen r₀ := hmax hmem
      rw [fThirteen_inv_eq_capNormThirteen htpos] at hle
      have hup' : fThirteen r₀ ≤ thirteenCap := by simpa [thirteenCap] using hup
      dsimp [thirteenPos]
      linarith
  · have hlarge : 5 / 6 ≤ t := le_of_not_ge hsmall
    exact (capNormThirteen_le_complementCap hlarge).trans complementCap_le_thirteenPos


lemma power_mean_thirteen_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 12 + v ^ 12) ^ 13 ≤ 2 * (u ^ 13 + v ^ 13) ^ 12 := by
  have hfactor : 2 * (u ^ 13 + v ^ 13) ^ 12 - (u ^ 12 + v ^ 12) ^ 13 =
      (u - v) ^ 2 * (
        1 * u ^ 154 +
        2 * u ^ 153 * v ^ 1 +
        3 * u ^ 152 * v ^ 2 +
        4 * u ^ 151 * v ^ 3 +
        5 * u ^ 150 * v ^ 4 +
        6 * u ^ 149 * v ^ 5 +
        7 * u ^ 148 * v ^ 6 +
        8 * u ^ 147 * v ^ 7 +
        9 * u ^ 146 * v ^ 8 +
        10 * u ^ 145 * v ^ 9 +
        11 * u ^ 144 * v ^ 10 +
        12 * u ^ 143 * v ^ 11 +
        12 * u ^ 141 * v ^ 13 +
        24 * u ^ 140 * v ^ 14 +
        36 * u ^ 139 * v ^ 15 +
        48 * u ^ 138 * v ^ 16 +
        60 * u ^ 137 * v ^ 17 +
        72 * u ^ 136 * v ^ 18 +
        84 * u ^ 135 * v ^ 19 +
        96 * u ^ 134 * v ^ 20 +
        108 * u ^ 133 * v ^ 21 +
        120 * u ^ 132 * v ^ 22 +
        132 * u ^ 131 * v ^ 23 +
        66 * u ^ 130 * v ^ 24 +
        66 * u ^ 128 * v ^ 26 +
        132 * u ^ 127 * v ^ 27 +
        198 * u ^ 126 * v ^ 28 +
        264 * u ^ 125 * v ^ 29 +
        330 * u ^ 124 * v ^ 30 +
        396 * u ^ 123 * v ^ 31 +
        462 * u ^ 122 * v ^ 32 +
        528 * u ^ 121 * v ^ 33 +
        594 * u ^ 120 * v ^ 34 +
        660 * u ^ 119 * v ^ 35 +
        440 * u ^ 118 * v ^ 36 +
        220 * u ^ 117 * v ^ 37 +
        220 * u ^ 115 * v ^ 39 +
        440 * u ^ 114 * v ^ 40 +
        660 * u ^ 113 * v ^ 41 +
        880 * u ^ 112 * v ^ 42 +
        1100 * u ^ 111 * v ^ 43 +
        1320 * u ^ 110 * v ^ 44 +
        1540 * u ^ 109 * v ^ 45 +
        1760 * u ^ 108 * v ^ 46 +
        1980 * u ^ 107 * v ^ 47 +
        1485 * u ^ 106 * v ^ 48 +
        990 * u ^ 105 * v ^ 49 +
        495 * u ^ 104 * v ^ 50 +
        495 * u ^ 102 * v ^ 52 +
        990 * u ^ 101 * v ^ 53 +
        1485 * u ^ 100 * v ^ 54 +
        1980 * u ^ 99 * v ^ 55 +
        2475 * u ^ 98 * v ^ 56 +
        2970 * u ^ 97 * v ^ 57 +
        3465 * u ^ 96 * v ^ 58 +
        3960 * u ^ 95 * v ^ 59 +
        3168 * u ^ 94 * v ^ 60 +
        2376 * u ^ 93 * v ^ 61 +
        1584 * u ^ 92 * v ^ 62 +
        792 * u ^ 91 * v ^ 63 +
        792 * u ^ 89 * v ^ 65 +
        1584 * u ^ 88 * v ^ 66 +
        2376 * u ^ 87 * v ^ 67 +
        3168 * u ^ 86 * v ^ 68 +
        3960 * u ^ 85 * v ^ 69 +
        4752 * u ^ 84 * v ^ 70 +
        5544 * u ^ 83 * v ^ 71 +
        4620 * u ^ 82 * v ^ 72 +
        3696 * u ^ 81 * v ^ 73 +
        2772 * u ^ 80 * v ^ 74 +
        1848 * u ^ 79 * v ^ 75 +
        924 * u ^ 78 * v ^ 76 +
        924 * u ^ 76 * v ^ 78 +
        1848 * u ^ 75 * v ^ 79 +
        2772 * u ^ 74 * v ^ 80 +
        3696 * u ^ 73 * v ^ 81 +
        4620 * u ^ 72 * v ^ 82 +
        5544 * u ^ 71 * v ^ 83 +
        4752 * u ^ 70 * v ^ 84 +
        3960 * u ^ 69 * v ^ 85 +
        3168 * u ^ 68 * v ^ 86 +
        2376 * u ^ 67 * v ^ 87 +
        1584 * u ^ 66 * v ^ 88 +
        792 * u ^ 65 * v ^ 89 +
        792 * u ^ 63 * v ^ 91 +
        1584 * u ^ 62 * v ^ 92 +
        2376 * u ^ 61 * v ^ 93 +
        3168 * u ^ 60 * v ^ 94 +
        3960 * u ^ 59 * v ^ 95 +
        3465 * u ^ 58 * v ^ 96 +
        2970 * u ^ 57 * v ^ 97 +
        2475 * u ^ 56 * v ^ 98 +
        1980 * u ^ 55 * v ^ 99 +
        1485 * u ^ 54 * v ^ 100 +
        990 * u ^ 53 * v ^ 101 +
        495 * u ^ 52 * v ^ 102 +
        495 * u ^ 50 * v ^ 104 +
        990 * u ^ 49 * v ^ 105 +
        1485 * u ^ 48 * v ^ 106 +
        1980 * u ^ 47 * v ^ 107 +
        1760 * u ^ 46 * v ^ 108 +
        1540 * u ^ 45 * v ^ 109 +
        1320 * u ^ 44 * v ^ 110 +
        1100 * u ^ 43 * v ^ 111 +
        880 * u ^ 42 * v ^ 112 +
        660 * u ^ 41 * v ^ 113 +
        440 * u ^ 40 * v ^ 114 +
        220 * u ^ 39 * v ^ 115 +
        220 * u ^ 37 * v ^ 117 +
        440 * u ^ 36 * v ^ 118 +
        660 * u ^ 35 * v ^ 119 +
        594 * u ^ 34 * v ^ 120 +
        528 * u ^ 33 * v ^ 121 +
        462 * u ^ 32 * v ^ 122 +
        396 * u ^ 31 * v ^ 123 +
        330 * u ^ 30 * v ^ 124 +
        264 * u ^ 29 * v ^ 125 +
        198 * u ^ 28 * v ^ 126 +
        132 * u ^ 27 * v ^ 127 +
        66 * u ^ 26 * v ^ 128 +
        66 * u ^ 24 * v ^ 130 +
        132 * u ^ 23 * v ^ 131 +
        120 * u ^ 22 * v ^ 132 +
        108 * u ^ 21 * v ^ 133 +
        96 * u ^ 20 * v ^ 134 +
        84 * u ^ 19 * v ^ 135 +
        72 * u ^ 18 * v ^ 136 +
        60 * u ^ 17 * v ^ 137 +
        48 * u ^ 16 * v ^ 138 +
        36 * u ^ 15 * v ^ 139 +
        24 * u ^ 14 * v ^ 140 +
        12 * u ^ 13 * v ^ 141 +
        12 * u ^ 11 * v ^ 143 +
        11 * u ^ 10 * v ^ 144 +
        10 * u ^ 9 * v ^ 145 +
        9 * u ^ 8 * v ^ 146 +
        8 * u ^ 7 * v ^ 147 +
        7 * u ^ 6 * v ^ 148 +
        6 * u ^ 5 * v ^ 149 +
        5 * u ^ 4 * v ^ 150 +
        4 * u ^ 3 * v ^ 151 +
        3 * u ^ 2 * v ^ 152 +
        2 * u ^ 1 * v ^ 153 +
        1 * v ^ 154) := by
    ring
  have hnonneg : 0 ≤ 2 * (u ^ 13 + v ^ 13) ^ 12 - (u ^ 12 + v ^ 12) ^ 13 := by
    rw [hfactor]
    positivity
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirteen_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 13 q a =
      13 / (∑ b ∈ t, (q a / q b) ^ 13) -
        12 / (∑ b ∈ t, (q a / q b) ^ 12) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-12 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-13 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 12 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 13 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-12 : ℝ) = ((q b) ^ 12)⁻¹ := by
    rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-13 : ℝ) = ((q b) ^ 13)⁻¹ := by
    rw [show (-13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 12) =
      q a ^ 12 * ∑ b ∈ t, q b ^ (-12 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 12) = ∑ b ∈ t, q a ^ 12 * ((q b) ^ 12)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 12 * ∑ b ∈ t, ((q b) ^ 12)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 12 * ∑ b ∈ t, q b ^ (-12 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 13) =
      q a ^ 13 * ∑ b ∈ t, q b ^ (-13 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 13) = ∑ b ∈ t, q a ^ 13 * ((q b) ^ 13)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 13 * ∑ b ∈ t, ((q b) ^ 13)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 13 * ∑ b ∈ t, q b ^ (-13 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirteen coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirteen_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 13 q a =
      13 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13) -
        12 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 12) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 12) =
          (q a / q a) ^ 12 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 12) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 12 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 13) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 13) =
          (q a / q a) ^ 13 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 13) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 13 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirteen_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirteen coefficient on at most three actions is at most
`thirteenPos`. -/
lemma menuCoeff_thirteen_le_thirteenPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 13 q a ≤ thirteenPos := by
  classical
  rw [menuCoeff_thirteen_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirteen] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 12) (c := thirteenPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirteen_two hu hv)
      (fun u hu => by simpa [capNormThirteen] using capNormThirteen_le_thirteenPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirteenM8

namespace SafeAgents.Rough.Cap4.ThreeActionThirteenM8

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

lemma min_le_sum_neg_twelve_div_sum_neg_thirteen {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-12 : ℝ)) / (∑ a ∈ t, q a ^ (-13 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-13 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-13 : ℝ) ≤ q a ^ (-12 : ℝ) := by
    intro a ha
    rw [show (-12 : ℝ) = 1 + (-13) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirteen_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 13 q a =
      (q a ^ (-13 : ℝ) / (∑ b ∈ t, q b ^ (-13 : ℝ))) *
        (13 - 12 * q a / ((∑ b ∈ t, q b ^ (-12 : ℝ)) /
          (∑ b ∈ t, q b ^ (-13 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-12 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-13 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-12 : ℝ) = q a * q a ^ (-13 : ℝ) := by
    rw [show (-12 : ℝ) = 1 + (-13) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The exact scalar maximum behind the negative-part bound occurs at
`x = 169/144`. -/
lemma rpow_neg_thirteen_mul_le {x : ℝ} (hx : 13 / 12 ≤ x) :
    x ^ (-13 : ℝ) * (12 * x - 13) ≤ (12 / 13) ^ 25 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-13 : ℝ) = (x ^ (13 : ℕ))⁻¹ := by
    rw [show (-13 : ℝ) = -((13 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (13 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have hfactor : (12 / 13 : ℝ) ^ 25 * x ^ 13 - (12 * x - 13) =
      ((144 * x - 169) ^ 2 * (
        (46005119909369701466112/1 : ℝ) * x ^ 11 +
        (107984239787270549274624/1 : ℝ) * x ^ 10 +
        (190097255458840862785536/1 : ℝ) * x ^ 9 +
        (297467001597630609358848/1 : ℝ) * x ^ 8 +
        (436388222829857404354560/1 : ℝ) * x ^ 7 +
        (614580080485382511132672/1 : ℝ) * x ^ 6 +
        (841491012979406841053184/1 : ℝ) * x ^ 5 +
        (1128666517408886953476096/1 : ℝ) * x ^ 4 +
        (1490192511266421055761408/1 : ℝ) * x ^ 3 +
        (1943229432129823753269120/1 : ℝ) * x ^ 2 +
        (2508655218284265525921732/1 : ℝ) * x ^ 1 +
        (3211838877954855105157369/1 : ℝ) * x ^ 0)) /
        7056410014866816666030739693 := by
    ring_nf
  have hnonneg : 0 ≤ (12 / 13 : ℝ) ^ 25 * x ^ 13 - (12 * x - 13) := by
    rw [hfactor]
    positivity
  linarith

lemma neg_menuCoeff_thirteen_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 13 q a ≤ (12 / 13) ^ 25 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-12 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-13 : ℝ)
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
    exact min_le_sum_neg_twelve_div_sum_neg_thirteen ht hq hmin
  have hZ₁₁min : q a₀ ^ (-13 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 13 q a =
      (q a ^ (-13 : ℝ) / Z₁₁) * (13 - 12 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirteen_eq_ratio ht hq ha
  have hM : 0 ≤ (12 / 13 : ℝ) ^ 25 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 13 q a
  · linarith
  have hcneg : menuCoeff t 13 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-13 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 13 - 12 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-13 : ℝ) / Z₁₁) * (13 - 12 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (13 : ℝ) / 12 < q a / μ := by
    have h1 : 13 < (12 * q a) / μ := by linarith [hbracket]
    have h2 : 13 * μ < 12 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 13 / 12 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-13 : ℝ) = q a₀ ^ (-13 : ℝ) * x ^ (-13 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-13 : ℝ) / Z₁₁ ≤ x ^ (-13 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-13 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 12 * q a / q a₀ - 13 = 12 * x - 13 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-13 : ℝ) / Z₁₁) * (13 - 12 * q a / μ)) =
        (q a ^ (-13 : ℝ) / Z₁₁) * (12 * q a / μ - 13) := by ring
    _ ≤ (q a ^ (-13 : ℝ) / Z₁₁) * (12 * q a / q a₀ - 13) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 12 * q a / μ = 12 * (q a / μ) := by ring
      have h2q0 : 12 * q a / q a₀ = 12 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-13 : ℝ) / Z₁₁) * (12 * x - 13) := by rw [hfactor]
    _ ≤ x ^ (-13 : ℝ) * (12 * x - 13) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (12 / 13) ^ 25 := rpow_neg_thirteen_mul_le hx

lemma neg_thirteen_constant_le_17_125 : (12 / 13 : ℝ) ^ 25 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirteen_le_thirteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 13 q a|) ≤ thirteenCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirteenPos - 1 = thirteenCap := by
    dsimp [thirteenPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 13 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirteenPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirteen_le_thirteenPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirteen_le ht hq ha₀ hmin ha).trans
      neg_thirteen_constant_le_17_125)
    one_le_thirteenPos one_add_negThirteen_le_thirteenPos

lemma menuMeanBound_fin_three_thirteen_thirteenCap :
    MenuMeanBound (Fin 3) 3 13 thirteenCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirteen_le_thirteenCap ht hcard hq

lemma universalMenuBound_three_thirteen_thirteenCap :
    UniversalMenuBound 3 13 thirteenCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirteen_le_thirteenCap ht hcard hq

lemma sharpMenuConstant_three_thirteen_le_thirteenCap :
    sharpMenuConstant 3 13 ≤ thirteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirteen_thirteenCap

noncomputable def thirteenRationalWitnessValue : ℝ := fThirteen maximizerUpperThirteen

lemma sum_abs_menuCoeff_thirteen_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 13
      (witnessQ maximizerUpperThirteen) a|) = thirteenRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirteen_twoLevel_of_six_fifths_le
    (by norm_num [maximizerUpperThirteen] : 6 / 5 ≤ maximizerUpperThirteen)]
  rfl

lemma thirteenRationalWitnessValue_le_sharpMenuConstant :
    thirteenRationalWitnessValue ≤ sharpMenuConstant 3 13 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 13) (c := thirteenRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirteen)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirteen]) i)
    sum_abs_menuCoeff_thirteen_twoLevel_maximizerUpper

lemma thirteenWitnessValue_le_thirteenRationalWitnessValue :
    thirteenWitnessValue ≤ thirteenRationalWitnessValue := by
  norm_num [thirteenWitnessValue, maximumLowerThirteen, thirteenRationalWitnessValue,
    fThirteen, fThirteenNum, fThirteenDen, maximizerUpperThirteen]

lemma thirteenWitnessValue_le_sharpMenuConstant :
    thirteenWitnessValue ≤ sharpMenuConstant 3 13 :=
  thirteenWitnessValue_le_thirteenRationalWitnessValue.trans
    thirteenRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirteen_bracket_thirteenCap :
    thirteenWitnessValue ≤ sharpMenuConstant 3 13 ∧
      sharpMenuConstant 3 13 ≤ thirteenCap :=
  ⟨thirteenWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirteen_le_thirteenCap⟩

lemma thirteenCap_bracket_width :
    thirteenCap - thirteenWitnessValue = 1 / 1000000000000000 := by
  norm_num [thirteenCap, thirteenWitnessValue, maximumUpperThirteen, maximumLowerThirteen]

lemma thirteenCap_eq_explicit : thirteenCap = 1326789732560054 / 1000000000000000 := by
  rfl

lemma thirteenPos_eq_explicit : thirteenPos = 2326789732560054 / 2000000000000000 := by
  norm_num [thirteenPos, thirteenCap, maximumUpperThirteen]

lemma thirteenCap_lt_four_thirds : thirteenCap < 4 / 3 := by
  norm_num [thirteenCap, maximumUpperThirteen]

lemma sharpMenuConstant_three_thirteen_lt_four_thirds :
    sharpMenuConstant 3 13 < 4 / 3 :=
  sharpMenuConstant_three_thirteen_le_thirteenCap.trans_lt thirteenCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirteen_explicit :
    MenuMeanBound (Fin 3) 3 13 (1326789732560054 / 1000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirteen_le_thirteenCap (A := Fin 3) ht hcard hq
  norm_num [thirteenCap, maximumUpperThirteen] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirteen_bracket_explicit :
    (1326789732560053 / 1000000000000000 : ℝ) ≤ sharpMenuConstant 3 13 ∧
      sharpMenuConstant 3 13 ≤ 1326789732560054 / 1000000000000000 := by
  simpa only [thirteenWitnessValue, thirteenCap, maximumLowerThirteen, maximumUpperThirteen] using
    sharpMenuConstant_three_thirteen_bracket_thirteenCap

end SafeAgents.Rough.Cap4.ThreeActionThirteenM8

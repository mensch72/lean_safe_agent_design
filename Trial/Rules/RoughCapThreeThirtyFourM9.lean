import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-four: two-level scalar classification

The critical point is approximately `1.082474264589189006`, below the former
`13/12` cutoff.  We therefore classify on `[27/25, ∞)`; its reciprocal
`25/27` is used for the complementary normalized-coefficient estimate.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyFourNum (r : ℝ) : ℝ :=
  r ^ 67 + 134 * r ^ 34 - 134 * r ^ 33 - 4

noncomputable def fThirtyFourDen (r : ℝ) : ℝ := (r ^ 34 + 2) * (r ^ 33 + 2)

noncomputable def fThirtyFour (r : ℝ) : ℝ := fThirtyFourNum r / fThirtyFourDen r

noncomputable def critThirtyFour (r : ℝ) : ℝ :=
  1089 * r ^ 68 - 1156 * r ^ 67 - 268 * r ^ 34 - 4624 * r + 4356

noncomputable def critThirtyFourDeriv (r : ℝ) : ℝ :=
  74052 * r ^ 67 - 77452 * r ^ 66 - 9112 * r ^ 33 - 4624

noncomputable def capNormThirtyFour (t : ℝ) : ℝ :=
  34 / (1 + 2 * t ^ 34) - 33 / (1 + 2 * t ^ 33)

lemma menuCoeff_thirtyFour_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 34 (witnessQ r) a =
      if a = 0 then
        r ^ 33 * (r ^ 34 + 68 * r - 66) / ((r ^ 34 + 2) * (r ^ 33 + 2))
      else
        (-33 * r ^ 34 + 34 * r ^ 33 + 2) / ((r ^ 34 + 2) * (r ^ 33 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyFourDeriv_pos_of_twentySeven_twentyFifths_le {r : ℝ} (hr : 27 / 25 ≤ r) :
    0 < critThirtyFourDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h33 : (12 : ℝ) ≤ r ^ 33 :=
    (by norm_num : (12 : ℝ) ≤ (27 / 25 : ℝ) ^ 33).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 25) hr 33)
  have hlin : (63104 / 25 : ℝ) ≤ 74052 * r - 77452 := by linarith
  have h66 : (12 : ℝ) * r ^ 33 ≤ r ^ 66 := by
    calc
      (12 : ℝ) * r ^ 33 ≤ r ^ 33 * r ^ 33 :=
        mul_le_mul_of_nonneg_right h33 (pow_nonneg hr0 33)
      _ = r ^ 66 := by ring
  have hmul : (63104 / 25 : ℝ) * (12 * r ^ 33) ≤
      (74052 * r - 77452) * r ^ 66 := by
    apply mul_le_mul hlin h66
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 33)
    · linarith
  have hid : (74052 * r - 77452) * r ^ 66 =
      74052 * r ^ 67 - 77452 * r ^ 66 := by ring
  unfold critThirtyFourDeriv
  rw [← hid]
  nlinarith [h33]



lemma thirtyFour_negative_numerator_neg {r : ℝ} (hr : 27 / 25 ≤ r) :
    -33 * r ^ 34 + 34 * r ^ 33 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h33 : (12 : ℝ) ≤ r ^ 33 :=
    (by norm_num : (12 : ℝ) ≤ (27 / 25 : ℝ) ^ 33).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 25) hr 33)
  have hlin : (41 / 25 : ℝ) ≤ 33 * r - 34 := by linarith
  have hprod : (12 : ℝ) * (41 / 25) ≤ r ^ 33 * (33 * r - 34) :=
    mul_le_mul h33 hlin (by norm_num) (by positivity)
  have hfactor : -33 * r ^ 34 + 34 * r ^ 33 + 2 =
      2 - r ^ 33 * (33 * r - 34) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyFourDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyFourDen r := by
  unfold fThirtyFourDen
  positivity

lemma fThirtyFour_inv_eq_capNormThirtyFour {t : ℝ} (ht : 0 < t) :
    fThirtyFour (1 / t) = 2 * capNormThirtyFour t - 1 := by
  unfold fThirtyFour fThirtyFourNum fThirtyFourDen capNormThirtyFour
  field_simp [ht.ne']
  ring

/-- On `r ≥ 27/25`, the exponent-thirty-four absolute coefficient sum is `fThirtyFour`. -/
lemma sum_abs_menuCoeff_thirtyFour_twoLevel_of_twentySeven_twentyFifths_le {r : ℝ}
    (hr : 27 / 25 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 34
      (witnessQ r) a|) = fThirtyFour r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 34 + 2) * (r ^ 33 + 2) := by positivity
  have hc0num : 0 < r ^ 33 * (r ^ 34 + 68 * r - 66) := by
    apply mul_pos (pow_pos hrpos 33)
    nlinarith [pow_pos hrpos 34]
  have hc0 : 0 < r ^ 33 * (r ^ 34 + 68 * r - 66) /
      ((r ^ 34 + 2) * (r ^ 33 + 2)) := div_pos hc0num hD
  have hcrnum : -33 * r ^ 34 + 34 * r ^ 33 + 2 < 0 :=
    thirtyFour_negative_numerator_neg hr
  have hcr : (-(33 * r ^ 34) + 34 * r ^ 33 + 2) /
      ((r ^ 34 + 2) * (r ^ 33 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyFour_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyFour fThirtyFourNum fThirtyFourDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyFourNum (r : ℝ) :
    HasDerivAt fThirtyFourNum (67 * r ^ 66 + 4556 * r ^ 33 - 4422 * r ^ 32) r := by
  unfold fThirtyFourNum
  convert (((hasDerivAt_pow 67 r).add ((hasDerivAt_pow 34 r).const_mul (134 : ℝ))).sub
    ((hasDerivAt_pow 33 r).const_mul (134 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyFour
      (-4 * r ^ 32 * critThirtyFour r / ((r ^ 34 + 2) ^ 2 * (r ^ 33 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyFourNum (67 * r ^ 66 + 4556 * r ^ 33 - 4422 * r ^ 32) r :=
    hasDerivAt_fThirtyFourNum r
  have hD : HasDerivAt fThirtyFourDen
      ((34 * r ^ 33) * (r ^ 33 + 2) + (r ^ 34 + 2) * (33 * r ^ 32)) r := by
    unfold fThirtyFourDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 34 + 2) (34 * r ^ 33) r := by
      simpa using (hasDerivAt_pow 34 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 33 + 2) (33 * r ^ 32) r := by
      simpa using (hasDerivAt_pow 33 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyFourDen r ≠ 0 := (fThirtyFourDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyFour
  refine h.congr_deriv ?_
  unfold critThirtyFour fThirtyFourNum fThirtyFourDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyFour (r : ℝ) :
    HasDerivAt critThirtyFour (critThirtyFourDeriv r) r := by
  unfold critThirtyFour critThirtyFourDeriv
  convert (((((hasDerivAt_pow 68 r).const_mul (1089 : ℝ)).sub
    ((hasDerivAt_pow 67 r).const_mul (1156 : ℝ))).sub
    ((hasDerivAt_pow 34 r).const_mul (268 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (4624 : ℝ))) |>.add_const 4356 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyFour : StrictMonoOn critThirtyFour (Set.Ici (27 / 25 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (27 / 25 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyFour r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyFour r).hasDerivWithinAt
  · intro r hr
    have hr' : 27 / 25 ≤ r := interior_subset hr
    exact critThirtyFourDeriv_pos_of_twentySeven_twentyFifths_le hr'


noncomputable def maximizerLowerThirtyFour : ℝ := 1082474264589189006 / 1000000000000000000
noncomputable def maximizerUpperThirtyFour : ℝ := 1082474264589189007 / 1000000000000000000

lemma maximizerThirtyFour_interval_width :
    maximizerUpperThirtyFour - maximizerLowerThirtyFour = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyFour, maximizerLowerThirtyFour]

lemma critThirtyFour_lower_neg : critThirtyFour maximizerLowerThirtyFour < 0 := by
  norm_num [critThirtyFour, maximizerLowerThirtyFour]

lemma critThirtyFour_upper_pos : 0 < critThirtyFour maximizerUpperThirtyFour := by
  norm_num [critThirtyFour, maximizerUpperThirtyFour]

lemma exists_critThirtyFour_root :
    ∃ r ∈ Ioo maximizerLowerThirtyFour maximizerUpperThirtyFour, critThirtyFour r = 0 := by
  have hcont : ContinuousOn critThirtyFour
      (Icc maximizerLowerThirtyFour maximizerUpperThirtyFour) := by
    unfold critThirtyFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyFour maximizerLowerThirtyFour)
      (critThirtyFour maximizerUpperThirtyFour) := by
    constructor
    · exact critThirtyFour_lower_neg.le
    · exact critThirtyFour_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyFour, maximizerUpperThirtyFour] :
      maximizerLowerThirtyFour ≤ maximizerUpperThirtyFour) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyFour := by
    intro h
    subst r
    exact (ne_of_lt critThirtyFour_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyFour := by
    intro h
    subst r
    exact (ne_of_gt critThirtyFour_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyFour_neg_of_lt_root {r r₀ : ℝ} (hr : 27 / 25 ≤ r) (hr₀ : 27 / 25 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyFour r₀ = 0) : critThirtyFour r < 0 := by
  have hlt := strictMonoOn_critThirtyFour hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyFour_pos_of_root_lt {r r₀ : ℝ} (hr : 27 / 25 ≤ r) (hr₀ : 27 / 25 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyFour r₀ = 0) : 0 < critThirtyFour r := by
  have hlt := strictMonoOn_critThirtyFour hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyFour_Ici : ContinuousOn fThirtyFour (Set.Ici (27 / 25 : ℝ)) := by
  intro r hr
  change 27 / 25 ≤ r at hr
  exact (hasDerivAt_fThirtyFour (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyFour_pos_of_lt_root {r r₀ : ℝ} (hr : 27 / 25 ≤ r) (hr₀ : 27 / 25 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyFour r₀ = 0) : 0 < deriv fThirtyFour r := by
  rw [(hasDerivAt_fThirtyFour (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyFour_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 32 * critThirtyFour r := by
    have hpos : 0 < (4 * r ^ 32) * (-critThirtyFour r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyFour_neg_of_root_lt {r r₀ : ℝ} (hr : 27 / 25 ≤ r) (hr₀ : 27 / 25 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyFour r₀ = 0) : deriv fThirtyFour r < 0 := by
  rw [(hasDerivAt_fThirtyFour (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyFour_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 32 * critThirtyFour r < 0 := by
    have hpos : 0 < (4 * r ^ 32) * critThirtyFour r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyFour maximizerUpperThirtyFour,
      critThirtyFour r₀ = 0 ∧
      IsMaxOn fThirtyFour (Set.Ici (27 / 25 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (27 / 25 : ℝ), r ≠ r₀ → fThirtyFour r < fThirtyFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyFour_root
  have hr₀2 : 27 / 25 ≤ r₀ := by
    have hlow : 27 / 25 ≤ maximizerLowerThirtyFour := by
      norm_num [maximizerLowerThirtyFour]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyFour (Icc (27 / 25 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (27 / 25 : ℝ) r₀)
    · exact continuousOn_fThirtyFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyFour_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 27 / 25 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (27 / 25 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyFourNum (r : ℝ) : ℝ :=
  67 * r ^ 34 + 4556 * r - 4422

noncomputable def criticalValueThirtyFourDen (r : ℝ) : ℝ :=
  67 * r ^ 34 + 68 * r + 66

noncomputable def criticalValueThirtyFour (r : ℝ) : ℝ :=
  criticalValueThirtyFourNum r / criticalValueThirtyFourDen r

lemma criticalValueThirtyFourDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyFourDen r := by
  unfold criticalValueThirtyFourDen
  positivity

lemma fThirtyFour_eq_criticalValueThirtyFour_of_critThirtyFour_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyFour r = 0) : fThirtyFour r = criticalValueThirtyFour r := by
  have hD : 0 < fThirtyFourDen r := fThirtyFourDen_pos hr
  have hB : 0 < criticalValueThirtyFourDen r := criticalValueThirtyFourDen_pos hr.le
  change fThirtyFourNum r / fThirtyFourDen r = criticalValueThirtyFourNum r / criticalValueThirtyFourDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyFourNum r * criticalValueThirtyFourDen r -
      criticalValueThirtyFourNum r * fThirtyFourDen r = 4 * critThirtyFour r := by
    unfold fThirtyFourNum fThirtyFourDen criticalValueThirtyFourNum criticalValueThirtyFourDen critThirtyFour
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyFourNum (r : ℝ) :
    HasDerivAt criticalValueThirtyFourNum (2278 * r ^ 33 + 4556) r := by
  unfold criticalValueThirtyFourNum
  convert (((hasDerivAt_pow 34 r).const_mul (67 : ℝ)).add
    ((hasDerivAt_id r).const_mul (4556 : ℝ))) |>.sub_const 4422 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyFourDen (r : ℝ) :
    HasDerivAt criticalValueThirtyFourDen (2278 * r ^ 33 + 68) r := by
  unfold criticalValueThirtyFourDen
  convert (((hasDerivAt_pow 34 r).const_mul (67 : ℝ)).add
    ((hasDerivAt_id r).const_mul (68 : ℝ))) |>.add_const 66 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyFour {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyFour
      (300696 * (-33 * r ^ 34 + 34 * r ^ 33 + 2) / (criticalValueThirtyFourDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyFourNum (2278 * r ^ 33 + 4556) r :=
    hasDerivAt_criticalValueThirtyFourNum r
  have hD : HasDerivAt criticalValueThirtyFourDen (2278 * r ^ 33 + 68) r :=
    hasDerivAt_criticalValueThirtyFourDen r
  have hne : criticalValueThirtyFourDen r ≠ 0 := (criticalValueThirtyFourDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyFour
  refine h.congr_deriv ?_
  have hB : 0 < 67 * r ^ 34 + 68 * r + 66 := by positivity
  unfold criticalValueThirtyFourNum criticalValueThirtyFourDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyFour :
    StrictAntiOn criticalValueThirtyFour (Set.Ici (27 / 25 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (27 / 25 : ℝ))
  · intro r hr
    change 27 / 25 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyFour (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 27 / 25 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyFour hr0).deriv]
    have hnum : 300696 * (-33 * r ^ 34 + 34 * r ^ 33 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyFour_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyFourDen_pos hr0))


noncomputable def maximumLowerThirtyFour : ℝ := 1327253902424941500 / 1000000000000000000
noncomputable def maximumUpperThirtyFour : ℝ := 1327253902424941506 / 1000000000000000000
noncomputable def thirtyFourWitnessValue : ℝ := maximumLowerThirtyFour
noncomputable def thirtyFourCap : ℝ := maximumUpperThirtyFour
noncomputable def thirtyFourPos : ℝ := (thirtyFourCap + 1) / 2

lemma maximumLowerThirtyFour_le_criticalValueThirtyFour_upper :
    maximumLowerThirtyFour ≤ criticalValueThirtyFour maximizerUpperThirtyFour := by
  norm_num [maximumLowerThirtyFour, criticalValueThirtyFour, criticalValueThirtyFourNum,
    criticalValueThirtyFourDen, maximizerUpperThirtyFour]

lemma criticalValueThirtyFour_lower_le_maximumUpperThirtyFour :
    criticalValueThirtyFour maximizerLowerThirtyFour ≤ maximumUpperThirtyFour := by
  norm_num [maximumUpperThirtyFour, criticalValueThirtyFour, criticalValueThirtyFourNum,
    criticalValueThirtyFourDen, maximizerLowerThirtyFour]

lemma fThirtyFour_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyFour maximizerUpperThirtyFour)
    (hroot : critThirtyFour r₀ = 0) :
    maximumLowerThirtyFour ≤ fThirtyFour r₀ ∧ fThirtyFour r₀ ≤ maximumUpperThirtyFour := by
  have hLdom : 27 / 25 ≤ maximizerLowerThirtyFour := by
    norm_num [maximizerLowerThirtyFour]
  have hUdom : 27 / 25 ≤ maximizerUpperThirtyFour := by
    norm_num [maximizerUpperThirtyFour]
  have hrdom : 27 / 25 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyFour_eq_criticalValueThirtyFour_of_critThirtyFour_eq_zero hrpos hroot
  have hlower : criticalValueThirtyFour maximizerUpperThirtyFour ≤ fThirtyFour r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyFour hrdom hUdom hr₀.2).le
  have hupper : fThirtyFour r₀ ≤ criticalValueThirtyFour maximizerLowerThirtyFour := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyFour hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyFour_le_criticalValueThirtyFour_upper.trans hlower,
    hupper.trans criticalValueThirtyFour_lower_le_maximumUpperThirtyFour⟩

theorem exists_twoLevelThirtyFour_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyFour maximizerUpperThirtyFour,
      critThirtyFour r₀ = 0 ∧
      IsMaxOn fThirtyFour (Set.Ici (27 / 25 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (27 / 25 : ℝ), r ≠ r₀ → fThirtyFour r < fThirtyFour r₀) ∧
      maximumLowerThirtyFour ≤ fThirtyFour r₀ ∧ fThirtyFour r₀ ≤ maximumUpperThirtyFour := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyFour_unique_maximizer
  have hbounds := fThirtyFour_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyFour_value_width :
    maximumUpperThirtyFour - maximumLowerThirtyFour = 6 / 1000000000000000000 := by
  norm_num [maximumUpperThirtyFour, maximumLowerThirtyFour]

lemma fThirtyFour_le_sharpMenuConstant {r : ℝ} (hr : 27 / 25 ≤ r) :
    fThirtyFour r ≤ sharpMenuConstant 3 34 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 34) (c := fThirtyFour r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyFour_twoLevel_of_twentySeven_twentyFifths_le hr)

lemma maximumLowerThirtyFour_le_sharpMenuConstant :
    maximumLowerThirtyFour ≤ sharpMenuConstant 3 34 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyFour_root
  have hLdom : 27 / 25 ≤ maximizerLowerThirtyFour := by
    norm_num [maximizerLowerThirtyFour]
  have hrdom : 27 / 25 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyFour_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyFour_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`1163189198274357/1000000000000000`. On `[25/27, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyFourSign (t : ℝ) : ℝ :=
  4356 * t ^ 68 - 4624 * t ^ 67 - 268 * t ^ 34 - 1156 * t + 1089

lemma hasDerivAt_capNormThirtyFourSign (t : ℝ) :
    HasDerivAt capNormThirtyFourSign
      (296208 * t ^ 67 - 309808 * t ^ 66 - 9112 * t ^ 33 - 1156) t := by
  unfold capNormThirtyFourSign
  convert (((((hasDerivAt_pow 68 t).const_mul (4356 : ℝ)).sub
    ((hasDerivAt_pow 67 t).const_mul (4624 : ℝ))).sub
    ((hasDerivAt_pow 34 t).const_mul (268 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1156 : ℝ))) |>.add_const 1089 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyFourSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    296208 * t ^ 67 - 309808 * t ^ 66 - 9112 * t ^ 33 - 1156 < 0 := by
  have hmul := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ht0 66)
  have hpow : t ^ 67 ≤ t ^ 66 := by
    rw [show 67 = 66 + 1 by norm_num, pow_succ]
    nlinarith
  have h33 := pow_nonneg ht0 33
  have h66 := pow_nonneg ht0 66
  nlinarith

lemma strictAntiOn_capNormThirtyFourSign :
    StrictAntiOn capNormThirtyFourSign (Icc (25 / 27 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (25 / 27 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyFourSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyFourSign t).deriv]
    exact capNormThirtyFourSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyFourSign_endpoint_neg :
    capNormThirtyFourSign (25 / 27 : ℝ) < 0 := by
  norm_num [capNormThirtyFourSign]

lemma hasDerivAt_capNormThirtyFour {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyFour
      (2 * t ^ 32 * capNormThirtyFourSign t /
        ((1 + 2 * t ^ 34) ^ 2 * (1 + 2 * t ^ 33) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 34) (68 * t ^ 33) t := by
    convert ((hasDerivAt_pow 34 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 33) (66 * t ^ 32) t := by
    convert ((hasDerivAt_pow 33 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 34 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 33 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (34 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (33 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyFour
  refine h.congr_deriv ?_
  unfold capNormThirtyFourSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyFour_Icc :
    StrictAntiOn capNormThirtyFour (Icc (25 / 27 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (25 / 27 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyFour (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyFour ht0).deriv]
    have hmem : t ∈ Icc (25 / 27 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (25 / 27 : ℝ) ∈ Icc (25 / 27 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyFourSign t < 0 :=
      (strictAntiOn_capNormThirtyFourSign hleft hmem ht.1).trans
        capNormThirtyFourSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 34 := by positivity
    have hB : 0 < 1 + 2 * t ^ 33 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 32) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyFour_endpoint_le_complementCap :
    capNormThirtyFour (25 / 27 : ℝ) ≤ 1163189198274357 / 1000000000000000 := by
  norm_num [capNormThirtyFour]

lemma capNormThirtyFour_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyFour t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 34 := by positivity
  have hB : 0 < 1 + 2 * t ^ 33 := by positivity
  have hg : capNormThirtyFour t =
      (1 + 68 * t ^ 33 - 66 * t ^ 34) /
        ((1 + 2 * t ^ 34) * (1 + 2 * t ^ 33)) := by
    unfold capNormThirtyFour
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 34 * t - 33 + 2 * t ^ 34 := by
    nlinarith [pow_nonneg ht0 34]
  have hfactor : (1 + 2 * t ^ 34) * (1 + 2 * t ^ 33) -
      (1 + 68 * t ^ 33 - 66 * t ^ 34) =
      2 * t ^ 33 * (34 * t - 33 + 2 * t ^ 34) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 34) * (1 + 2 * t ^ 33) -
      (1 + 68 * t ^ 33 - 66 * t ^ 34) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyFour_le_complementCap {t : ℝ} (ht : 25 / 27 ≤ t) :
    capNormThirtyFour t ≤ 1163189198274357 / 1000000000000000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (25 / 27 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (25 / 27 : ℝ) ∈ Icc (25 / 27 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyFour_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyFour_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyFour_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 1163189198274357 / 1000000000000000)


lemma one_le_thirtyFourPos : 1 ≤ thirtyFourPos := by
  norm_num [thirtyFourPos, thirtyFourCap, maximumUpperThirtyFour]

lemma complementCap_le_thirtyFourPos : 1163189198274357 / 1000000000000000 ≤ thirtyFourPos := by
  norm_num [thirtyFourPos, thirtyFourCap, maximumUpperThirtyFour]

lemma one_add_negThirtyFour_le_thirtyFourPos : 1 + 18 / 125 ≤ thirtyFourPos := by
  norm_num [thirtyFourPos, thirtyFourCap, maximumUpperThirtyFour]

lemma capNormThirtyFour_le_thirtyFourPos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyFour t ≤ thirtyFourPos := by
  by_cases hsmall : t ≤ 25 / 27
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyFour 0 = 1 := by norm_num [capNormThirtyFour]
      rw [h0]
      exact one_le_thirtyFourPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyFour_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (27 / 25 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyFour (1 / t) ≤ fThirtyFour r₀ := hmax hmem
      rw [fThirtyFour_inv_eq_capNormThirtyFour htpos] at hle
      have hup' : fThirtyFour r₀ ≤ thirtyFourCap := by simpa [thirtyFourCap] using hup
      dsimp [thirtyFourPos]
      linarith
  · have hlarge : 25 / 27 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyFour_le_complementCap hlarge).trans complementCap_le_thirtyFourPos


lemma power_mean_thirtyFour_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 33 + v ^ 33) ^ 34 ≤ 2 * (u ^ 34 + v ^ 34) ^ 33 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 33, v ^ 33]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (34 : ℝ) / 33) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 33) ^ ((34 : ℝ) / 33) = u ^ 34 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 33) ^ ((34 : ℝ) / 33) = v ^ 34 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 33 + 1 / 2 * v ^ 33
  let B : ℝ := 1 / 2 * u ^ 34 + 1 / 2 * v ^ 34
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((34 : ℝ) / 33) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 33
  have hleft : (A ^ ((34 : ℝ) / 33)) ^ (33 : ℕ) = A ^ (34 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 33 + 1 / 2 * v ^ 33 = (u ^ 33 + v ^ 33) / 2 by ring,
    show 1 / 2 * u ^ 34 + 1 / 2 * v ^ 34 = (u ^ 34 + v ^ 34) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyFour_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 34 q a =
      34 / (∑ b ∈ t, (q a / q b) ^ 34) -
        33 / (∑ b ∈ t, (q a / q b) ^ 33) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-33 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-34 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 33 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 34 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-33 : ℝ) = ((q b) ^ 33)⁻¹ := by
    rw [show (-33 : ℝ) = -((33 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-34 : ℝ) = ((q b) ^ 34)⁻¹ := by
    rw [show (-34 : ℝ) = -((34 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 33) =
      q a ^ 33 * ∑ b ∈ t, q b ^ (-33 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 33) = ∑ b ∈ t, q a ^ 33 * ((q b) ^ 33)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 33 * ∑ b ∈ t, ((q b) ^ 33)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 33 * ∑ b ∈ t, q b ^ (-33 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 34) =
      q a ^ 34 * ∑ b ∈ t, q b ^ (-34 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 34) = ∑ b ∈ t, q a ^ 34 * ((q b) ^ 34)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 34 * ∑ b ∈ t, ((q b) ^ 34)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 34 * ∑ b ∈ t, q b ^ (-34 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-four coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyFour_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 34 q a =
      34 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34) -
        33 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 33) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 33) =
          (q a / q a) ^ 33 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 33) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 33 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 34) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 34) =
          (q a / q a) ^ 34 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 34) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 34 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyFour_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-four coefficient on at most three actions is at most
`thirtyFourPos`. -/
lemma menuCoeff_thirtyFour_le_thirtyFourPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 34 q a ≤ thirtyFourPos := by
  classical
  rw [menuCoeff_thirtyFour_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyFour] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 33) (c := thirtyFourPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyFour_two hu hv)
      (fun u hu => by simpa [capNormThirtyFour] using capNormThirtyFour_le_thirtyFourPos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-33 : ℝ)) / (∑ a ∈ t, q a ^ (-34 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-34 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-34 : ℝ) ≤ q a ^ (-33 : ℝ) := by
    intro a ha
    rw [show (-33 : ℝ) = 1 + (-34) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyFour_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 34 q a =
      (q a ^ (-34 : ℝ) / (∑ b ∈ t, q b ^ (-34 : ℝ))) *
        (34 - 33 * q a / ((∑ b ∈ t, q b ^ (-33 : ℝ)) /
          (∑ b ∈ t, q b ^ (-34 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-33 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-34 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-33 : ℝ) = q a * q a ^ (-34 : ℝ) := by
    rw [show (-33 : ℝ) = 1 + (-34) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (34/33)^2`. -/
lemma bernoulliThirtyFour_left_identity (x : ℝ) :
    (33 / 34 : ℝ) ^ 67 * ((34 / 33 : ℝ) ^ 2) ^ 34 *
      (1 + 34 * (x / ((34 / 33 : ℝ) ^ 2) - 1)) = 33 * x - 34 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyFour_right_identity (x : ℝ) :
    (33 / 34 : ℝ) ^ 67 * ((34 / 33 : ℝ) ^ 2) ^ 34 *
      (x / ((34 / 33 : ℝ) ^ 2)) ^ 34 =
    (33 / 34 : ℝ) ^ 67 * x ^ 34 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyFour_mul_le {x : ℝ} (hx : 34 / 33 ≤ x) :
    x ^ (-34 : ℝ) * (33 * x - 34) ≤ (33 / 34 : ℝ) ^ 67 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-34 : ℝ) = (x ^ (34 : ℕ))⁻¹ := by
    rw [show (-34 : ℝ) = -((34 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (34 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((34 / 33 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((34 / 33 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 34
  have hM : 0 ≤ (33 / 34 : ℝ) ^ 67 * ((34 / 33 : ℝ) ^ 2) ^ 34 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyFour_left_identity, bernoulliThirtyFour_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyFour_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 34 q a ≤ (33 / 34) ^ 67 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-33 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-34 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-34 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 34 q a =
      (q a ^ (-34 : ℝ) / Z₁₁) * (34 - 33 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyFour_eq_ratio ht hq ha
  have hM : 0 ≤ (33 / 34 : ℝ) ^ 67 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 34 q a
  · linarith
  have hcneg : menuCoeff t 34 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-34 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 34 - 33 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-34 : ℝ) / Z₁₁) * (34 - 33 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (34 : ℝ) / 33 < q a / μ := by
    have h1 : 34 < (33 * q a) / μ := by linarith [hbracket]
    have h2 : 34 * μ < 33 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 34 / 33 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-34 : ℝ) = q a₀ ^ (-34 : ℝ) * x ^ (-34 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-34 : ℝ) / Z₁₁ ≤ x ^ (-34 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-34 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 33 * q a / q a₀ - 34 = 33 * x - 34 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-34 : ℝ) / Z₁₁) * (34 - 33 * q a / μ)) =
        (q a ^ (-34 : ℝ) / Z₁₁) * (33 * q a / μ - 34) := by ring
    _ ≤ (q a ^ (-34 : ℝ) / Z₁₁) * (33 * q a / q a₀ - 34) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 33 * q a / μ = 33 * (q a / μ) := by ring
      have h2q0 : 33 * q a / q a₀ = 33 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-34 : ℝ) / Z₁₁) * (33 * x - 34) := by rw [hfactor]
    _ ≤ x ^ (-34 : ℝ) * (33 * x - 34) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (33 / 34) ^ 67 := rpow_neg_thirtyFour_mul_le hx

lemma neg_thirtyFour_constant_le_18_125 : (33 / 34 : ℝ) ^ 67 ≤ 18 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyFour_le_thirtyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 34 q a|) ≤ thirtyFourCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyFourPos - 1 = thirtyFourCap := by
    dsimp [thirtyFourPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 34 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyFourPos) (N := 18 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyFour_le_thirtyFourPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyFour_le ht hq ha₀ hmin ha).trans
      neg_thirtyFour_constant_le_18_125)
    one_le_thirtyFourPos one_add_negThirtyFour_le_thirtyFourPos

lemma menuMeanBound_fin_three_thirtyFour_thirtyFourCap :
    MenuMeanBound (Fin 3) 3 34 thirtyFourCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyFour_le_thirtyFourCap ht hcard hq

lemma universalMenuBound_three_thirtyFour_thirtyFourCap :
    UniversalMenuBound 3 34 thirtyFourCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyFour_le_thirtyFourCap ht hcard hq

lemma sharpMenuConstant_three_thirtyFour_le_thirtyFourCap :
    sharpMenuConstant 3 34 ≤ thirtyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyFour_thirtyFourCap

noncomputable def thirtyFourRationalWitnessValue : ℝ := fThirtyFour maximizerUpperThirtyFour

lemma sum_abs_menuCoeff_thirtyFour_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 34
      (witnessQ maximizerUpperThirtyFour) a|) = thirtyFourRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyFour_twoLevel_of_twentySeven_twentyFifths_le
    (by norm_num [maximizerUpperThirtyFour] : 27 / 25 ≤ maximizerUpperThirtyFour)]
  rfl

lemma thirtyFourRationalWitnessValue_le_sharpMenuConstant :
    thirtyFourRationalWitnessValue ≤ sharpMenuConstant 3 34 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 34) (c := thirtyFourRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyFour)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyFour]) i)
    sum_abs_menuCoeff_thirtyFour_twoLevel_maximizerUpper

lemma thirtyFourWitnessValue_le_thirtyFourRationalWitnessValue :
    thirtyFourWitnessValue ≤ thirtyFourRationalWitnessValue := by
  norm_num [thirtyFourWitnessValue, maximumLowerThirtyFour, thirtyFourRationalWitnessValue,
    fThirtyFour, fThirtyFourNum, fThirtyFourDen, maximizerUpperThirtyFour]

lemma thirtyFourWitnessValue_le_sharpMenuConstant :
    thirtyFourWitnessValue ≤ sharpMenuConstant 3 34 :=
  thirtyFourWitnessValue_le_thirtyFourRationalWitnessValue.trans
    thirtyFourRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyFour_bracket_thirtyFourCap :
    thirtyFourWitnessValue ≤ sharpMenuConstant 3 34 ∧
      sharpMenuConstant 3 34 ≤ thirtyFourCap :=
  ⟨thirtyFourWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyFour_le_thirtyFourCap⟩

lemma thirtyFourCap_bracket_width :
    thirtyFourCap - thirtyFourWitnessValue = 6 / 1000000000000000000 := by
  norm_num [thirtyFourCap, thirtyFourWitnessValue, maximumUpperThirtyFour, maximumLowerThirtyFour]

lemma thirtyFourCap_eq_explicit : thirtyFourCap = 1327253902424941506 / 1000000000000000000 := by
  rfl

lemma thirtyFourPos_eq_explicit : thirtyFourPos = 2327253902424941506 / 2000000000000000000 := by
  norm_num [thirtyFourPos, thirtyFourCap, maximumUpperThirtyFour]

lemma thirtyFourCap_lt_four_thirds : thirtyFourCap < 4 / 3 := by
  norm_num [thirtyFourCap, maximumUpperThirtyFour]

lemma sharpMenuConstant_three_thirtyFour_lt_four_thirds :
    sharpMenuConstant 3 34 < 4 / 3 :=
  sharpMenuConstant_three_thirtyFour_le_thirtyFourCap.trans_lt thirtyFourCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyFour_explicit :
    MenuMeanBound (Fin 3) 3 34 (1327253902424941506 / 1000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyFour_le_thirtyFourCap (A := Fin 3) ht hcard hq
  norm_num [thirtyFourCap, maximumUpperThirtyFour] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyFour_bracket_explicit :
    (1327253902424941500 / 1000000000000000000 : ℝ) ≤ sharpMenuConstant 3 34 ∧
      sharpMenuConstant 3 34 ≤ 1327253902424941506 / 1000000000000000000 := by
  simpa only [thirtyFourWitnessValue, thirtyFourCap, maximumLowerThirtyFour, maximumUpperThirtyFour] using
    sharpMenuConstant_three_thirtyFour_bracket_thirtyFourCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyFourTightM9

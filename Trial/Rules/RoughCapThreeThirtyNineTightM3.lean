import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent thirty-nine: two-level scalar classification

The critical point is approximately `1.07138910131508202763`, still above
the `107/100` cutoff.  We classify on `[107/100, ∞)`; its reciprocal
`100/107` is used for the complementary normalized-coefficient estimate.
The packaged rational bracket has width `59/10^19`, and the negative
coefficient bound is certified by `(38/39)^77 ≤ 17/125`.
All endpoints are rational.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fThirtyNineNum (r : ℝ) : ℝ :=
  r ^ 77 + 154 * r ^ 39 - 154 * r ^ 38 - 4

noncomputable def fThirtyNineDen (r : ℝ) : ℝ := (r ^ 39 + 2) * (r ^ 38 + 2)

noncomputable def fThirtyNine (r : ℝ) : ℝ := fThirtyNineNum r / fThirtyNineDen r

noncomputable def critThirtyNine (r : ℝ) : ℝ :=
  1444 * r ^ 78 - 1521 * r ^ 77 - 308 * r ^ 39 - 6084 * r + 5776

noncomputable def critThirtyNineDeriv (r : ℝ) : ℝ :=
  112632 * r ^ 77 - 117117 * r ^ 76 - 12012 * r ^ 38 - 6084

noncomputable def capNormThirtyNine (t : ℝ) : ℝ :=
  39 / (1 + 2 * t ^ 39) - 38 / (1 + 2 * t ^ 38)

lemma menuCoeff_thirtyNine_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 39 (witnessQ r) a =
      if a = 0 then
        r ^ 38 * (r ^ 39 + 78 * r - 76) / ((r ^ 39 + 2) * (r ^ 38 + 2))
      else
        (-38 * r ^ 39 + 39 * r ^ 38 + 2) / ((r ^ 39 + 2) * (r ^ 38 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critThirtyNineDeriv_pos_of_cutoff_le {r : ℝ} (hr : 107 / 100 ≤ r) :
    0 < critThirtyNineDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h36 : (12 : ℝ) ≤ r ^ 38 :=
    (by norm_num : (12 : ℝ) ≤ (107 / 100 : ℝ) ^ 38).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 107 / 100) hr 38)
  have hlin : (3000 : ℝ) ≤ 112632 * r - 117117 := by linarith
  have h72 : (12 : ℝ) * r ^ 38 ≤ r ^ 76 := by
    calc
      (12 : ℝ) * r ^ 38 ≤ r ^ 38 * r ^ 38 :=
        mul_le_mul_of_nonneg_right h36 (pow_nonneg hr0 38)
      _ = r ^ 76 := by ring
  have hmul : (3000 : ℝ) * (12 * r ^ 38) ≤
      (112632 * r - 117117) * r ^ 76 := by
    apply mul_le_mul hlin h72
    · exact mul_nonneg (by norm_num) (pow_nonneg hr0 38)
    · linarith
  have hid : (112632 * r - 117117) * r ^ 76 =
      112632 * r ^ 77 - 117117 * r ^ 76 := by ring
  unfold critThirtyNineDeriv
  rw [← hid]
  nlinarith [h36]



lemma thirtyNine_negative_numerator_neg {r : ℝ} (hr : 107 / 100 ≤ r) :
    -38 * r ^ 39 + 39 * r ^ 38 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h36 : (12 : ℝ) ≤ r ^ 38 :=
    (by norm_num : (12 : ℝ) ≤ (107 / 100 : ℝ) ^ 38).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 107 / 100) hr 38)
  have hlin : (159 / 100 : ℝ) ≤ 38 * r - 39 := by linarith
  have hprod : (12 : ℝ) * (159 / 100) ≤ r ^ 38 * (38 * r - 39) :=
    mul_le_mul h36 hlin (by norm_num) (pow_nonneg hrpos.le 38)
  have hfactor : -38 * r ^ 39 + 39 * r ^ 38 + 2 =
      2 - r ^ 38 * (38 * r - 39) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fThirtyNineDen_pos {r : ℝ} (hr : 0 < r) : 0 < fThirtyNineDen r := by
  unfold fThirtyNineDen
  positivity

lemma fThirtyNine_inv_eq_capNormThirtyNine {t : ℝ} (ht : 0 < t) :
    fThirtyNine (1 / t) = 2 * capNormThirtyNine t - 1 := by
  unfold fThirtyNine fThirtyNineNum fThirtyNineDen capNormThirtyNine
  field_simp [ht.ne']
  ring

/-- On `r ≥ 107/100`, the exponent-thirty-nine absolute coefficient sum is `fThirtyNine`. -/
lemma sum_abs_menuCoeff_thirtyNine_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 107 / 100 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 39
      (witnessQ r) a|) = fThirtyNine r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 39 + 2) * (r ^ 38 + 2) := by positivity
  have hc0num : 0 < r ^ 38 * (r ^ 39 + 78 * r - 76) := by
    apply mul_pos (pow_pos hrpos 38)
    nlinarith [pow_pos hrpos 39]
  have hc0 : 0 < r ^ 38 * (r ^ 39 + 78 * r - 76) /
      ((r ^ 39 + 2) * (r ^ 38 + 2)) := div_pos hc0num hD
  have hcrnum : -38 * r ^ 39 + 39 * r ^ 38 + 2 < 0 :=
    thirtyNine_negative_numerator_neg hr
  have hcr : (-(38 * r ^ 39) + 39 * r ^ 38 + 2) /
      ((r ^ 39 + 2) * (r ^ 38 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_thirtyNine_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fThirtyNine fThirtyNineNum fThirtyNineDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fThirtyNineNum (r : ℝ) :
    HasDerivAt fThirtyNineNum (77 * r ^ 76 + 6006 * r ^ 38 - 5852 * r ^ 37) r := by
  unfold fThirtyNineNum
  convert (((hasDerivAt_pow 77 r).add ((hasDerivAt_pow 39 r).const_mul (154 : ℝ))).sub
    ((hasDerivAt_pow 38 r).const_mul (154 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fThirtyNine {r : ℝ} (hr : 0 < r) :
    HasDerivAt fThirtyNine
      (-4 * r ^ 37 * critThirtyNine r / ((r ^ 39 + 2) ^ 2 * (r ^ 38 + 2) ^ 2)) r := by
  have hN : HasDerivAt fThirtyNineNum (77 * r ^ 76 + 6006 * r ^ 38 - 5852 * r ^ 37) r :=
    hasDerivAt_fThirtyNineNum r
  have hD : HasDerivAt fThirtyNineDen
      ((39 * r ^ 38) * (r ^ 38 + 2) + (r ^ 39 + 2) * (38 * r ^ 37)) r := by
    unfold fThirtyNineDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 39 + 2) (39 * r ^ 38) r := by
      simpa using (hasDerivAt_pow 39 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 38 + 2) (38 * r ^ 37) r := by
      simpa using (hasDerivAt_pow 38 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fThirtyNineDen r ≠ 0 := (fThirtyNineDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fThirtyNine
  refine h.congr_deriv ?_
  unfold critThirtyNine fThirtyNineNum fThirtyNineDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critThirtyNine (r : ℝ) :
    HasDerivAt critThirtyNine (critThirtyNineDeriv r) r := by
  unfold critThirtyNine critThirtyNineDeriv
  convert (((((hasDerivAt_pow 78 r).const_mul (1444 : ℝ)).sub
    ((hasDerivAt_pow 77 r).const_mul (1521 : ℝ))).sub
    ((hasDerivAt_pow 39 r).const_mul (308 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (6084 : ℝ))) |>.add_const 5776 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critThirtyNine : StrictMonoOn critThirtyNine (Set.Ici (107 / 100 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (107 / 100 : ℝ))
  · intro r _
    exact (hasDerivAt_critThirtyNine r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critThirtyNine r).hasDerivWithinAt
  · intro r hr
    have hr' : 107 / 100 ≤ r := interior_subset hr
    exact critThirtyNineDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerThirtyNine : ℝ := 1071389101315082027 / 1000000000000000000
noncomputable def maximizerUpperThirtyNine : ℝ := 1071389101315082028 / 1000000000000000000

lemma maximizerThirtyNine_interval_width :
    maximizerUpperThirtyNine - maximizerLowerThirtyNine = 1 / 1000000000000000000 := by
  norm_num [maximizerUpperThirtyNine, maximizerLowerThirtyNine]

lemma critThirtyNine_lower_neg : critThirtyNine maximizerLowerThirtyNine < 0 := by
  norm_num [critThirtyNine, maximizerLowerThirtyNine]

lemma critThirtyNine_upper_pos : 0 < critThirtyNine maximizerUpperThirtyNine := by
  norm_num [critThirtyNine, maximizerUpperThirtyNine]

lemma exists_critThirtyNine_root :
    ∃ r ∈ Ioo maximizerLowerThirtyNine maximizerUpperThirtyNine, critThirtyNine r = 0 := by
  have hcont : ContinuousOn critThirtyNine
      (Icc maximizerLowerThirtyNine maximizerUpperThirtyNine) := by
    unfold critThirtyNine
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThirtyNine maximizerLowerThirtyNine)
      (critThirtyNine maximizerUpperThirtyNine) := by
    constructor
    · exact critThirtyNine_lower_neg.le
    · exact critThirtyNine_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerThirtyNine, maximizerUpperThirtyNine] :
      maximizerLowerThirtyNine ≤ maximizerUpperThirtyNine) hcont hzero
  have hrlow : r ≠ maximizerLowerThirtyNine := by
    intro h
    subst r
    exact (ne_of_lt critThirtyNine_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperThirtyNine := by
    intro h
    subst r
    exact (ne_of_gt critThirtyNine_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critThirtyNine_neg_of_lt_root {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyNine r₀ = 0) : critThirtyNine r < 0 := by
  have hlt := strictMonoOn_critThirtyNine hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critThirtyNine_pos_of_root_lt {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyNine r₀ = 0) : 0 < critThirtyNine r := by
  have hlt := strictMonoOn_critThirtyNine hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fThirtyNine_Ici : ContinuousOn fThirtyNine (Set.Ici (107 / 100 : ℝ)) := by
  intro r hr
  change 107 / 100 ≤ r at hr
  exact (hasDerivAt_fThirtyNine (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fThirtyNine_pos_of_lt_root {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r < r₀) (hroot : critThirtyNine r₀ = 0) : 0 < deriv fThirtyNine r := by
  rw [(hasDerivAt_fThirtyNine (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyNine_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 37 * critThirtyNine r := by
    have hpos : 0 < (4 * r ^ 37) * (-critThirtyNine r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fThirtyNine_neg_of_root_lt {r r₀ : ℝ} (hr : 107 / 100 ≤ r) (hr₀ : 107 / 100 ≤ r₀)
    (h : r₀ < r) (hroot : critThirtyNine r₀ = 0) : deriv fThirtyNine r < 0 := by
  rw [(hasDerivAt_fThirtyNine (by linarith : 0 < r)).deriv]
  have hcrit := critThirtyNine_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 37 * critThirtyNine r < 0 := by
    have hpos : 0 < (4 * r ^ 37) * critThirtyNine r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelThirtyNine_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyNine maximizerUpperThirtyNine,
      critThirtyNine r₀ = 0 ∧
      IsMaxOn fThirtyNine (Set.Ici (107 / 100 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (107 / 100 : ℝ), r ≠ r₀ → fThirtyNine r < fThirtyNine r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyNine_root
  have hr₀2 : 107 / 100 ≤ r₀ := by
    have hlow : 107 / 100 ≤ maximizerLowerThirtyNine := by
      norm_num [maximizerLowerThirtyNine]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fThirtyNine (Icc (107 / 100 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (107 / 100 : ℝ) r₀)
    · exact continuousOn_fThirtyNine_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fThirtyNine_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fThirtyNine (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fThirtyNine_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 107 / 100 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fThirtyNine_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (107 / 100 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueThirtyNineNum (r : ℝ) : ℝ :=
  77 * r ^ 39 + 6006 * r - 5852

noncomputable def criticalValueThirtyNineDen (r : ℝ) : ℝ :=
  77 * r ^ 39 + 78 * r + 76

noncomputable def criticalValueThirtyNine (r : ℝ) : ℝ :=
  criticalValueThirtyNineNum r / criticalValueThirtyNineDen r

lemma criticalValueThirtyNineDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueThirtyNineDen r := by
  unfold criticalValueThirtyNineDen
  positivity

lemma fThirtyNine_eq_criticalValueThirtyNine_of_critThirtyNine_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critThirtyNine r = 0) : fThirtyNine r = criticalValueThirtyNine r := by
  have hD : 0 < fThirtyNineDen r := fThirtyNineDen_pos hr
  have hB : 0 < criticalValueThirtyNineDen r := criticalValueThirtyNineDen_pos hr.le
  change fThirtyNineNum r / fThirtyNineDen r = criticalValueThirtyNineNum r / criticalValueThirtyNineDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fThirtyNineNum r * criticalValueThirtyNineDen r -
      criticalValueThirtyNineNum r * fThirtyNineDen r = 4 * critThirtyNine r := by
    unfold fThirtyNineNum fThirtyNineDen criticalValueThirtyNineNum criticalValueThirtyNineDen critThirtyNine
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueThirtyNineNum (r : ℝ) :
    HasDerivAt criticalValueThirtyNineNum (3003 * r ^ 38 + 6006) r := by
  unfold criticalValueThirtyNineNum
  convert (((hasDerivAt_pow 39 r).const_mul (77 : ℝ)).add
    ((hasDerivAt_id r).const_mul (6006 : ℝ))) |>.sub_const 5852 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyNineDen (r : ℝ) :
    HasDerivAt criticalValueThirtyNineDen (3003 * r ^ 38 + 78) r := by
  unfold criticalValueThirtyNineDen
  convert (((hasDerivAt_pow 39 r).const_mul (77 : ℝ)).add
    ((hasDerivAt_id r).const_mul (78 : ℝ))) |>.add_const 76 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueThirtyNine {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueThirtyNine
      (456456 * (-38 * r ^ 39 + 39 * r ^ 38 + 2) / (criticalValueThirtyNineDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueThirtyNineNum (3003 * r ^ 38 + 6006) r :=
    hasDerivAt_criticalValueThirtyNineNum r
  have hD : HasDerivAt criticalValueThirtyNineDen (3003 * r ^ 38 + 78) r :=
    hasDerivAt_criticalValueThirtyNineDen r
  have hne : criticalValueThirtyNineDen r ≠ 0 := (criticalValueThirtyNineDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueThirtyNine
  refine h.congr_deriv ?_
  have hB : 0 < 77 * r ^ 39 + 78 * r + 76 := by positivity
  unfold criticalValueThirtyNineNum criticalValueThirtyNineDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueThirtyNine :
    StrictAntiOn criticalValueThirtyNine (Set.Ici (107 / 100 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (107 / 100 : ℝ))
  · intro r hr
    change 107 / 100 ≤ r at hr
    exact (hasDerivAt_criticalValueThirtyNine (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 107 / 100 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueThirtyNine hr0).deriv]
    have hnum : 456456 * (-38 * r ^ 39 + 39 * r ^ 38 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (thirtyNine_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueThirtyNineDen_pos hr0))


noncomputable def maximumLowerThirtyNine : ℝ := 13272721382129687882 / 10000000000000000000
noncomputable def maximumUpperThirtyNine : ℝ := 13272721382129687941 / 10000000000000000000
noncomputable def thirtyNineWitnessValue : ℝ := maximumLowerThirtyNine
noncomputable def thirtyNineCap : ℝ := maximumUpperThirtyNine
noncomputable def thirtyNinePos : ℝ := (thirtyNineCap + 1) / 2

lemma maximumLowerThirtyNine_le_criticalValueThirtyNine_upper :
    maximumLowerThirtyNine ≤ criticalValueThirtyNine maximizerUpperThirtyNine := by
  norm_num [maximumLowerThirtyNine, criticalValueThirtyNine, criticalValueThirtyNineNum,
    criticalValueThirtyNineDen, maximizerUpperThirtyNine]

lemma criticalValueThirtyNine_lower_le_maximumUpperThirtyNine :
    criticalValueThirtyNine maximizerLowerThirtyNine ≤ maximumUpperThirtyNine := by
  norm_num [maximumUpperThirtyNine, criticalValueThirtyNine, criticalValueThirtyNineNum,
    criticalValueThirtyNineDen, maximizerLowerThirtyNine]

lemma fThirtyNine_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerThirtyNine maximizerUpperThirtyNine)
    (hroot : critThirtyNine r₀ = 0) :
    maximumLowerThirtyNine ≤ fThirtyNine r₀ ∧ fThirtyNine r₀ ≤ maximumUpperThirtyNine := by
  have hLdom : 107 / 100 ≤ maximizerLowerThirtyNine := by
    norm_num [maximizerLowerThirtyNine]
  have hUdom : 107 / 100 ≤ maximizerUpperThirtyNine := by
    norm_num [maximizerUpperThirtyNine]
  have hrdom : 107 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fThirtyNine_eq_criticalValueThirtyNine_of_critThirtyNine_eq_zero hrpos hroot
  have hlower : criticalValueThirtyNine maximizerUpperThirtyNine ≤ fThirtyNine r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyNine hrdom hUdom hr₀.2).le
  have hupper : fThirtyNine r₀ ≤ criticalValueThirtyNine maximizerLowerThirtyNine := by
    rw [hid]
    exact (strictAntiOn_criticalValueThirtyNine hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerThirtyNine_le_criticalValueThirtyNine_upper.trans hlower,
    hupper.trans criticalValueThirtyNine_lower_le_maximumUpperThirtyNine⟩

theorem exists_twoLevelThirtyNine_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerThirtyNine maximizerUpperThirtyNine,
      critThirtyNine r₀ = 0 ∧
      IsMaxOn fThirtyNine (Set.Ici (107 / 100 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (107 / 100 : ℝ), r ≠ r₀ → fThirtyNine r < fThirtyNine r₀) ∧
      maximumLowerThirtyNine ≤ fThirtyNine r₀ ∧ fThirtyNine r₀ ≤ maximumUpperThirtyNine := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelThirtyNine_unique_maximizer
  have hbounds := fThirtyNine_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumThirtyNine_value_width :
    maximumUpperThirtyNine - maximumLowerThirtyNine = 59 / 10000000000000000000 := by
  norm_num [maximumUpperThirtyNine, maximumLowerThirtyNine]

lemma fThirtyNine_le_sharpMenuConstant {r : ℝ} (hr : 107 / 100 ≤ r) :
    fThirtyNine r ≤ sharpMenuConstant 3 39 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 39) (c := fThirtyNine r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_thirtyNine_twoLevel_of_cutoff_le hr)

lemma maximumLowerThirtyNine_le_sharpMenuConstant :
    maximumLowerThirtyNine ≤ sharpMenuConstant 3 39 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critThirtyNine_root
  have hLdom : 107 / 100 ≤ maximizerLowerThirtyNine := by
    norm_num [maximizerLowerThirtyNine]
  have hrdom : 107 / 100 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fThirtyNine_maximizer_value_bounds hr₀ hroot).1.trans
    (fThirtyNine_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2327/2000`. On `[100/107, 1]` this follows from monotonicity;
on `[1, ∞)` the coefficient is at most one. -/
noncomputable def capNormThirtyNineSign (t : ℝ) : ℝ :=
  5776 * t ^ 78 - 6084 * t ^ 77 - 308 * t ^ 39 - 1521 * t + 1444

lemma hasDerivAt_capNormThirtyNineSign (t : ℝ) :
    HasDerivAt capNormThirtyNineSign
      (450528 * t ^ 77 - 468468 * t ^ 76 - 12012 * t ^ 38 - 1521) t := by
  unfold capNormThirtyNineSign
  convert (((((hasDerivAt_pow 78 t).const_mul (5776 : ℝ)).sub
    ((hasDerivAt_pow 77 t).const_mul (6084 : ℝ))).sub
    ((hasDerivAt_pow 39 t).const_mul (308 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (1521 : ℝ))) |>.add_const 1444 using 1 <;>
    norm_num <;> ring

lemma capNormThirtyNineSignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    450528 * t ^ 77 - 468468 * t ^ 76 - 12012 * t ^ 38 - 1521 < 0 := by
  have hpow : t ^ 77 ≤ t ^ 76 := by
    rw [show 77 = 76 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 76]
  have h36 := pow_nonneg ht0 38
  have h72 := pow_nonneg ht0 76
  nlinarith

lemma strictAntiOn_capNormThirtyNineSign :
    StrictAntiOn capNormThirtyNineSign (Icc (100 / 107 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 107 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyNineSign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormThirtyNineSign t).deriv]
    exact capNormThirtyNineSignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormThirtyNineSign_endpoint_neg :
    capNormThirtyNineSign (100 / 107 : ℝ) < 0 := by
  norm_num [capNormThirtyNineSign]

lemma hasDerivAt_capNormThirtyNine {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormThirtyNine
      (2 * t ^ 37 * capNormThirtyNineSign t /
        ((1 + 2 * t ^ 39) ^ 2 * (1 + 2 * t ^ 38) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 39) (78 * t ^ 38) t := by
    convert ((hasDerivAt_pow 39 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 38) (76 * t ^ 37) t := by
    convert ((hasDerivAt_pow 38 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 39 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 38 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (39 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (38 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormThirtyNine
  refine h.congr_deriv ?_
  unfold capNormThirtyNineSign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormThirtyNine_Icc :
    StrictAntiOn capNormThirtyNine (Icc (100 / 107 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (100 / 107 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormThirtyNine (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormThirtyNine ht0).deriv]
    have hmem : t ∈ Icc (100 / 107 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (100 / 107 : ℝ) ∈ Icc (100 / 107 : ℝ) 1 := by norm_num
    have hsign : capNormThirtyNineSign t < 0 :=
      (strictAntiOn_capNormThirtyNineSign hleft hmem ht.1).trans
        capNormThirtyNineSign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 39 := by positivity
    have hB : 0 < 1 + 2 * t ^ 38 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 37) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormThirtyNine_endpoint_le_complementCap :
    capNormThirtyNine (100 / 107 : ℝ) ≤ 2327 / 2000 := by
  norm_num [capNormThirtyNine]

lemma capNormThirtyNine_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormThirtyNine t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 39 := by positivity
  have hB : 0 < 1 + 2 * t ^ 38 := by positivity
  have hg : capNormThirtyNine t =
      (1 + 78 * t ^ 38 - 76 * t ^ 39) /
        ((1 + 2 * t ^ 39) * (1 + 2 * t ^ 38)) := by
    unfold capNormThirtyNine
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 39 * t - 38 + 2 * t ^ 39 := by
    nlinarith [pow_nonneg ht0 39]
  have hfactor : (1 + 2 * t ^ 39) * (1 + 2 * t ^ 38) -
      (1 + 78 * t ^ 38 - 76 * t ^ 39) =
      2 * t ^ 38 * (39 * t - 38 + 2 * t ^ 39) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 39) * (1 + 2 * t ^ 38) -
      (1 + 78 * t ^ 38 - 76 * t ^ 39) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormThirtyNine_le_complementCap {t : ℝ} (ht : 100 / 107 ≤ t) :
    capNormThirtyNine t ≤ 2327 / 2000 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (100 / 107 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (100 / 107 : ℝ) ∈ Icc (100 / 107 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormThirtyNine_Icc.antitoneOn hleft hmem ht).trans
      capNormThirtyNine_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormThirtyNine_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2327 / 2000)


lemma one_le_thirtyNinePos : 1 ≤ thirtyNinePos := by
  norm_num [thirtyNinePos, thirtyNineCap, maximumUpperThirtyNine]

lemma complementCap_le_thirtyNinePos : 2327 / 2000 ≤ thirtyNinePos := by
  norm_num [thirtyNinePos, thirtyNineCap, maximumUpperThirtyNine]

lemma one_add_negThirtyNine_le_thirtyNinePos : 1 + 17 / 125 ≤ thirtyNinePos := by
  norm_num [thirtyNinePos, thirtyNineCap, maximumUpperThirtyNine]

lemma capNormThirtyNine_le_thirtyNinePos {t : ℝ} (ht : 0 ≤ t) :
    capNormThirtyNine t ≤ thirtyNinePos := by
  by_cases hsmall : t ≤ 100 / 107
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormThirtyNine 0 = 1 := by norm_num [capNormThirtyNine]
      rw [h0]
      exact one_le_thirtyNinePos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelThirtyNine_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (107 / 100 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith
      have hle : fThirtyNine (1 / t) ≤ fThirtyNine r₀ := hmax hmem
      rw [fThirtyNine_inv_eq_capNormThirtyNine htpos] at hle
      have hup' : fThirtyNine r₀ ≤ thirtyNineCap := by simpa [thirtyNineCap] using hup
      dsimp [thirtyNinePos]
      linarith
  · have hlarge : 100 / 107 ≤ t := le_of_not_ge hsmall
    exact (capNormThirtyNine_le_complementCap hlarge).trans complementCap_le_thirtyNinePos


lemma power_mean_thirtyNine_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 38 + v ^ 38) ^ 39 ≤ 2 * (u ^ 39 + v ^ 39) ^ 38 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 38, v ^ 38]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (39 : ℝ) / 38) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 38) ^ ((39 : ℝ) / 38) = u ^ 39 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 38) ^ ((39 : ℝ) / 38) = v ^ 39 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 38 + 1 / 2 * v ^ 38
  let B : ℝ := 1 / 2 * u ^ 39 + 1 / 2 * v ^ 39
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((39 : ℝ) / 38) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 38
  have hleft : (A ^ ((39 : ℝ) / 38)) ^ (38 : ℕ) = A ^ (39 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 38 + 1 / 2 * v ^ 38 = (u ^ 38 + v ^ 38) / 2 by ring,
    show 1 / 2 * u ^ 39 + 1 / 2 * v ^ 39 = (u ^ 39 + v ^ 39) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_thirtyNine_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 39 q a =
      39 / (∑ b ∈ t, (q a / q b) ^ 39) -
        38 / (∑ b ∈ t, (q a / q b) ^ 38) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-38 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-39 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 38 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 39 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-38 : ℝ) = ((q b) ^ 38)⁻¹ := by
    rw [show (-38 : ℝ) = -((38 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-39 : ℝ) = ((q b) ^ 39)⁻¹ := by
    rw [show (-39 : ℝ) = -((39 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 38) =
      q a ^ 38 * ∑ b ∈ t, q b ^ (-38 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 38) = ∑ b ∈ t, q a ^ 38 * ((q b) ^ 38)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 38 * ∑ b ∈ t, ((q b) ^ 38)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 38 * ∑ b ∈ t, q b ^ (-38 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 39) =
      q a ^ 39 * ∑ b ∈ t, q b ^ (-39 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 39) = ∑ b ∈ t, q a ^ 39 * ((q b) ^ 39)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 39 * ∑ b ∈ t, ((q b) ^ 39)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 39 * ∑ b ∈ t, q b ^ (-39 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-thirty-nine coefficient using only the other entries' ratios. -/
lemma menuCoeff_thirtyNine_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 39 q a =
      39 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39) -
        38 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 38) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 38) =
          (q a / q a) ^ 38 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 38) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 38 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 39) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 39) =
          (q a / q a) ^ 39 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 39) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 39 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_thirtyNine_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-thirty-nine coefficient on at most three actions is at most
`thirtyNinePos`. -/
lemma menuCoeff_thirtyNine_le_thirtyNinePos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 39 q a ≤ thirtyNinePos := by
  classical
  rw [menuCoeff_thirtyNine_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormThirtyNine] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 38) (c := thirtyNinePos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_thirtyNine_two hu hv)
      (fun u hu => by simpa [capNormThirtyNine] using capNormThirtyNine_le_thirtyNinePos hu))

end SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

namespace SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-38 : ℝ)) / (∑ a ∈ t, q a ^ (-39 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-39 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-39 : ℝ) ≤ q a ^ (-38 : ℝ) := by
    intro a ha
    rw [show (-38 : ℝ) = 1 + (-39) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_thirtyNine_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 39 q a =
      (q a ^ (-39 : ℝ) / (∑ b ∈ t, q b ^ (-39 : ℝ))) *
        (39 - 38 * q a / ((∑ b ∈ t, q b ^ (-38 : ℝ)) /
          (∑ b ∈ t, q b ^ (-39 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-38 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-39 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-38 : ℝ) = q a * q a ^ (-39 : ℝ) := by
    rw [show (-38 : ℝ) = 1 + (-39) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (39/38)^2`. -/
lemma bernoulliThirtyNine_left_identity (x : ℝ) :
    (38 / 39 : ℝ) ^ 77 * ((39 / 38 : ℝ) ^ 2) ^ 39 *
      (1 + 39 * (x / ((39 / 38 : ℝ) ^ 2) - 1)) = 38 * x - 39 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliThirtyNine_right_identity (x : ℝ) :
    (38 / 39 : ℝ) ^ 77 * ((39 / 38 : ℝ) ^ 2) ^ 39 *
      (x / ((39 / 38 : ℝ) ^ 2)) ^ 39 =
    (38 / 39 : ℝ) ^ 77 * x ^ 39 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_thirtyNine_mul_le {x : ℝ} (hx : 39 / 38 ≤ x) :
    x ^ (-39 : ℝ) * (38 * x - 39) ≤ (38 / 39 : ℝ) ^ 77 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-39 : ℝ) = (x ^ (39 : ℕ))⁻¹ := by
    rw [show (-39 : ℝ) = -((39 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (39 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((39 / 38 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((39 / 38 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 39
  have hM : 0 ≤ (38 / 39 : ℝ) ^ 77 * ((39 / 38 : ℝ) ^ 2) ^ 39 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliThirtyNine_left_identity, bernoulliThirtyNine_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_thirtyNine_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 39 q a ≤ (38 / 39) ^ 77 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-38 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-39 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-39 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 39 q a =
      (q a ^ (-39 : ℝ) / Z₁₁) * (39 - 38 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_thirtyNine_eq_ratio ht hq ha
  have hM : 0 ≤ (38 / 39 : ℝ) ^ 77 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 39 q a
  · linarith
  have hcneg : menuCoeff t 39 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-39 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 39 - 38 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-39 : ℝ) / Z₁₁) * (39 - 38 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (39 : ℝ) / 38 < q a / μ := by
    have h1 : 39 < (38 * q a) / μ := by linarith [hbracket]
    have h2 : 39 * μ < 38 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 39 / 38 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-39 : ℝ) = q a₀ ^ (-39 : ℝ) * x ^ (-39 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-39 : ℝ) / Z₁₁ ≤ x ^ (-39 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-39 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 38 * q a / q a₀ - 39 = 38 * x - 39 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-39 : ℝ) / Z₁₁) * (39 - 38 * q a / μ)) =
        (q a ^ (-39 : ℝ) / Z₁₁) * (38 * q a / μ - 39) := by ring
    _ ≤ (q a ^ (-39 : ℝ) / Z₁₁) * (38 * q a / q a₀ - 39) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 38 * q a / μ = 38 * (q a / μ) := by ring
      have h2q0 : 38 * q a / q a₀ = 38 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-39 : ℝ) / Z₁₁) * (38 * x - 39) := by rw [hfactor]
    _ ≤ x ^ (-39 : ℝ) * (38 * x - 39) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (38 / 39) ^ 77 := rpow_neg_thirtyNine_mul_le hx

lemma neg_thirtyNine_constant_le_17_125 : (38 / 39 : ℝ) ^ 77 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_thirtyNine_le_thirtyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 39 q a|) ≤ thirtyNineCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * thirtyNinePos - 1 = thirtyNineCap := by
    dsimp [thirtyNinePos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 39 q a) ht hcard (sum_menuCoeff ht hq)
    (P := thirtyNinePos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_thirtyNine_le_thirtyNinePos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_thirtyNine_le ht hq ha₀ hmin ha).trans
      neg_thirtyNine_constant_le_17_125)
    one_le_thirtyNinePos one_add_negThirtyNine_le_thirtyNinePos

lemma menuMeanBound_fin_three_thirtyNine_thirtyNineCap :
    MenuMeanBound (Fin 3) 3 39 thirtyNineCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyNine_le_thirtyNineCap ht hcard hq

lemma universalMenuBound_three_thirtyNine_thirtyNineCap :
    UniversalMenuBound 3 39 thirtyNineCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_thirtyNine_le_thirtyNineCap ht hcard hq

lemma sharpMenuConstant_three_thirtyNine_le_thirtyNineCap :
    sharpMenuConstant 3 39 ≤ thirtyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_thirtyNine_thirtyNineCap

noncomputable def thirtyNineRationalWitnessValue : ℝ := fThirtyNine maximizerUpperThirtyNine

lemma sum_abs_menuCoeff_thirtyNine_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 39
      (witnessQ maximizerUpperThirtyNine) a|) = thirtyNineRationalWitnessValue := by
  rw [sum_abs_menuCoeff_thirtyNine_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperThirtyNine] : 107 / 100 ≤ maximizerUpperThirtyNine)]
  rfl

lemma thirtyNineRationalWitnessValue_le_sharpMenuConstant :
    thirtyNineRationalWitnessValue ≤ sharpMenuConstant 3 39 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 39) (c := thirtyNineRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperThirtyNine)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperThirtyNine]) i)
    sum_abs_menuCoeff_thirtyNine_twoLevel_maximizerUpper

lemma thirtyNineWitnessValue_le_thirtyNineRationalWitnessValue :
    thirtyNineWitnessValue ≤ thirtyNineRationalWitnessValue := by
  norm_num [thirtyNineWitnessValue, maximumLowerThirtyNine, thirtyNineRationalWitnessValue,
    fThirtyNine, fThirtyNineNum, fThirtyNineDen, maximizerUpperThirtyNine]

lemma thirtyNineWitnessValue_le_sharpMenuConstant :
    thirtyNineWitnessValue ≤ sharpMenuConstant 3 39 :=
  thirtyNineWitnessValue_le_thirtyNineRationalWitnessValue.trans
    thirtyNineRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_thirtyNine_bracket_thirtyNineCap :
    thirtyNineWitnessValue ≤ sharpMenuConstant 3 39 ∧
      sharpMenuConstant 3 39 ≤ thirtyNineCap :=
  ⟨thirtyNineWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_thirtyNine_le_thirtyNineCap⟩

lemma thirtyNineCap_bracket_width :
    thirtyNineCap - thirtyNineWitnessValue = 59 / 10000000000000000000 := by
  norm_num [thirtyNineCap, thirtyNineWitnessValue, maximumUpperThirtyNine, maximumLowerThirtyNine]

lemma thirtyNineCap_eq_explicit : thirtyNineCap = 13272721382129687941 / 10000000000000000000 := by
  rfl

lemma thirtyNinePos_eq_explicit : thirtyNinePos = 23272721382129687941 / 20000000000000000000 := by
  norm_num [thirtyNinePos, thirtyNineCap, maximumUpperThirtyNine]

lemma thirtyNineCap_lt_four_thirds : thirtyNineCap < 4 / 3 := by
  norm_num [thirtyNineCap, maximumUpperThirtyNine]

lemma sharpMenuConstant_three_thirtyNine_lt_four_thirds :
    sharpMenuConstant 3 39 < 4 / 3 :=
  sharpMenuConstant_three_thirtyNine_le_thirtyNineCap.trans_lt thirtyNineCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_thirtyNine_explicit :
    MenuMeanBound (Fin 3) 3 39 (13272721382129687941 / 10000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_thirtyNine_le_thirtyNineCap (A := Fin 3) ht hcard hq
  norm_num [thirtyNineCap, maximumUpperThirtyNine] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_thirtyNine_bracket_explicit :
    (13272721382129687882 / 10000000000000000000 : ℝ) ≤ sharpMenuConstant 3 39 ∧
      sharpMenuConstant 3 39 ≤ 13272721382129687941 / 10000000000000000000 := by
  simpa only [thirtyNineWitnessValue, thirtyNineCap, maximumLowerThirtyNine, maximumUpperThirtyNine] using
    sharpMenuConstant_three_thirtyNine_bracket_thirtyNineCap

end SafeAgents.Rough.Cap4.ThreeActionThirtyNineTightM3

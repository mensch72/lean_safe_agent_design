import Trial.Rules.RoughCapThreeTwentyThree
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue

set_option maxRecDepth 4000

/-!
# Three-action exponent fifty: two-level scalar classification

The critical point is approximately
`1.0550954935408034422730781946163303891006943312429297456229684461612720871208045668900334781986952145497757302`,
above the `21/20` cutoff.  We classify the two-level signs on `[21/20, ∞)`;
its reciprocal `20/21` is used for the complementary normalized-coefficient
estimate.  The critical-point interval has width `1/10^60`, and the packaged
rational bracket has width `1/10^52`, strictly below `1/10^51`.  The negative
coefficient bound is certified by `(49/50)^99 ≤ 17/125`.  Outside the
classified region the normalized coefficient is at most `2909/2500`.  The
explicit cap is
`13272945966021471238473428343382768042442733418681567/10000000000000000000000000000000000000000000000000000`.
All endpoints are rational.  Arbitrary menus use the power-mean positive
coefficient estimate and the Bernoulli negative-coefficient estimate.  These
are explicit finite rational bounds, not a claim of optimality or exactness.
-/

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyM5

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


noncomputable def fFiftyNum (r : ℝ) : ℝ :=
  r ^ 99 + 198 * r ^ 50 - 198 * r ^ 49 - 4

noncomputable def fFiftyDen (r : ℝ) : ℝ := (r ^ 50 + 2) * (r ^ 49 + 2)

noncomputable def fFifty (r : ℝ) : ℝ := fFiftyNum r / fFiftyDen r

noncomputable def critFifty (r : ℝ) : ℝ :=
  2401 * r ^ 100 - 2500 * r ^ 99 - 396 * r ^ 50 - 10000 * r + 9604

noncomputable def critFiftyDeriv (r : ℝ) : ℝ :=
  240100 * r ^ 99 - 247500 * r ^ 98 - 19800 * r ^ 49 - 10000

noncomputable def capNormFifty (t : ℝ) : ℝ :=
  50 / (1 + 2 * t ^ 50) - 49 / (1 + 2 * t ^ 49)

lemma menuCoeff_fifty_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 50 (witnessQ r) a =
      if a = 0 then
        r ^ 49 * (r ^ 50 + 100 * r - 98) / ((r ^ 50 + 2) * (r ^ 49 + 2))
      else
        (-49 * r ^ 50 + 50 * r ^ 49 + 2) / ((r ^ 50 + 2) * (r ^ 49 + 2)) := by
  fin_cases a <;>
    norm_num [witnessQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring


lemma critFiftyDeriv_pos_of_cutoff_le {r : ℝ} (hr : 21 / 20 ≤ r) :
    0 < critFiftyDeriv r := by
  have hr0 : 0 ≤ r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 49 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 49).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 49)
  have hlin : (4605 : ℝ) ≤ 240100 * r - 247500 := by linarith
  have hp0 : 0 ≤ r ^ 49 := pow_nonneg hr0 49
  have hp2 : 0 ≤ (r ^ 49) ^ 2 := sq_nonneg _
  have hstep1 : (4605 : ℝ) * (r ^ 49) ^ 2 ≤
      (240100 * r - 247500) * (r ^ 49) ^ 2 :=
    mul_le_mul_of_nonneg_right hlin hp2
  have hsq : (9 : ℝ) * r ^ 49 ≤ (r ^ 49) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h47 hp0
  have hstep2 : (4605 * 9 : ℝ) * r ^ 49 ≤ (4605 : ℝ) * (r ^ 49) ^ 2 := by
    nlinarith [hsq]
  have hed : critFiftyDeriv r =
      (240100 * r - 247500) * (r ^ 49) ^ 2 - 19800 * r ^ 49 - 10000 := by
    unfold critFiftyDeriv
    ring
  have hlow : (21645 : ℝ) * r ^ 49 - 10000 ≤ critFiftyDeriv r := by
    rw [hed]
    nlinarith [hstep1, hstep2]
  nlinarith [hlow, h47]


lemma fifty_negative_numerator_neg {r : ℝ} (hr : 21 / 20 ≤ r) :
    -49 * r ^ 50 + 50 * r ^ 49 + 2 < 0 := by
  have hrpos : 0 < r := by linarith
  have h47 : (9 : ℝ) ≤ r ^ 49 :=
    (by norm_num : (9 : ℝ) ≤ (21 / 20 : ℝ) ^ 49).trans
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 21 / 20) hr 49)
  have hlin : (1 : ℝ) ≤ 49 * r - 50 := by linarith
  have hprod : (9 : ℝ) * 1 ≤ r ^ 49 * (49 * r - 50) :=
    mul_le_mul h47 hlin (by norm_num) (pow_nonneg hrpos.le 49)
  have hfactor : -49 * r ^ 50 + 50 * r ^ 49 + 2 =
      2 - r ^ 49 * (49 * r - 50) := by ring
  rw [hfactor]
  norm_num at hprod
  linarith


lemma fFiftyDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFiftyDen r := by
  unfold fFiftyDen
  positivity

lemma fFifty_inv_eq_capNormFifty {t : ℝ} (ht : 0 < t) :
    fFifty (1 / t) = 2 * capNormFifty t - 1 := by
  unfold fFifty fFiftyNum fFiftyDen capNormFifty
  field_simp [ht.ne']
  ring

/-- On `r ≥ 21/20`, the exponent-fifty absolute coefficient sum is `fFifty`. -/
lemma sum_abs_menuCoeff_fifty_twoLevel_of_cutoff_le {r : ℝ}
    (hr : 21 / 20 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 50
      (witnessQ r) a|) = fFifty r := by
  have hrpos : 0 < r := by linarith
  have hD : 0 < (r ^ 50 + 2) * (r ^ 49 + 2) := by positivity
  have hc0num : 0 < r ^ 49 * (r ^ 50 + 100 * r - 98) := by
    apply mul_pos (pow_pos hrpos 49)
    nlinarith [pow_pos hrpos 50, hr]
  have hc0 : 0 < r ^ 49 * (r ^ 50 + 100 * r - 98) /
      ((r ^ 50 + 2) * (r ^ 49 + 2)) := div_pos hc0num hD
  have hcrnum : -49 * r ^ 50 + 50 * r ^ 49 + 2 < 0 :=
    fifty_negative_numerator_neg hr
  have hcr : (-(49 * r ^ 50) + 50 * r ^ 49 + 2) /
      ((r ^ 50 + 2) * (r ^ 49 + 2)) < 0 := by
    convert div_neg_of_neg_of_pos hcrnum hD using 1 <;> ring
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_fifty_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFifty fFiftyNum fFiftyDen
  field_simp [hD.ne']
  ring


lemma hasDerivAt_fFiftyNum (r : ℝ) :
    HasDerivAt fFiftyNum (99 * r ^ 98 + 9900 * r ^ 49 - 9702 * r ^ 48) r := by
  unfold fFiftyNum
  convert (((hasDerivAt_pow 99 r).add ((hasDerivAt_pow 50 r).const_mul (198 : ℝ))).sub
    ((hasDerivAt_pow 49 r).const_mul (198 : ℝ))) |>.sub_const 4 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_fFifty {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFifty
      (-4 * r ^ 48 * critFifty r / ((r ^ 50 + 2) ^ 2 * (r ^ 49 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFiftyNum (99 * r ^ 98 + 9900 * r ^ 49 - 9702 * r ^ 48) r :=
    hasDerivAt_fFiftyNum r
  have hD : HasDerivAt fFiftyDen
      ((50 * r ^ 49) * (r ^ 49 + 2) + (r ^ 50 + 2) * (49 * r ^ 48)) r := by
    unfold fFiftyDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 50 + 2) (50 * r ^ 49) r := by
      simpa using (hasDerivAt_pow 50 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 49 + 2) (49 * r ^ 48) r := by
      simpa using (hasDerivAt_pow 49 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFiftyDen r ≠ 0 := (fFiftyDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFifty
  refine h.congr_deriv ?_
  unfold critFifty fFiftyNum fFiftyDen
  field_simp [hDne]
  ring


lemma hasDerivAt_critFifty (r : ℝ) :
    HasDerivAt critFifty (critFiftyDeriv r) r := by
  unfold critFifty critFiftyDeriv
  convert (((((hasDerivAt_pow 100 r).const_mul (2401 : ℝ)).sub
    ((hasDerivAt_pow 99 r).const_mul (2500 : ℝ))).sub
    ((hasDerivAt_pow 50 r).const_mul (396 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (10000 : ℝ))) |>.add_const 9604 using 1 <;>
    norm_num <;> ring

lemma strictMonoOn_critFifty : StrictMonoOn critFifty (Set.Ici (21 / 20 : ℝ)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (21 / 20 : ℝ))
  · intro r _
    exact (hasDerivAt_critFifty r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFifty r).hasDerivWithinAt
  · intro r hr
    have hr' : 21 / 20 ≤ r := interior_subset hr
    exact critFiftyDeriv_pos_of_cutoff_le hr'


noncomputable def maximizerLowerFifty : ℝ :=
  1055095493540803442273078194616330389100694331242929745622968 / 1000000000000000000000000000000000000000000000000000000000000
noncomputable def maximizerUpperFifty : ℝ :=
  1055095493540803442273078194616330389100694331242929745622969 / 1000000000000000000000000000000000000000000000000000000000000

lemma maximizerFifty_interval_width :
    maximizerUpperFifty - maximizerLowerFifty =
      1 / 1000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [maximizerUpperFifty, maximizerLowerFifty]

lemma maximizerUpperFifty_lt_53_50 :
    maximizerUpperFifty < 53 / 50 := by
  norm_num [maximizerUpperFifty]

lemma critFifty_lower_neg : critFifty maximizerLowerFifty < 0 := by
  norm_num [critFifty, maximizerLowerFifty]

lemma critFifty_upper_pos : 0 < critFifty maximizerUpperFifty := by
  norm_num [critFifty, maximizerUpperFifty]

lemma exists_critFifty_root :
    ∃ r ∈ Ioo maximizerLowerFifty maximizerUpperFifty, critFifty r = 0 := by
  have hcont : ContinuousOn critFifty
      (Icc maximizerLowerFifty maximizerUpperFifty) := by
    unfold critFifty
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFifty maximizerLowerFifty)
      (critFifty maximizerUpperFifty) := by
    constructor
    · exact critFifty_lower_neg.le
    · exact critFifty_upper_pos.le
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFifty, maximizerUpperFifty] :
      maximizerLowerFifty ≤ maximizerUpperFifty) hcont hzero
  have hrlow : r ≠ maximizerLowerFifty := by
    intro h
    subst r
    exact (ne_of_lt critFifty_lower_neg) hreq
  have hrhigh : r ≠ maximizerUpperFifty := by
    intro h
    subst r
    exact (ne_of_gt critFifty_upper_pos) hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFifty_neg_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFifty r₀ = 0) : critFifty r < 0 := by
  have hlt := strictMonoOn_critFifty hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFifty_pos_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFifty r₀ = 0) : 0 < critFifty r := by
  have hlt := strictMonoOn_critFifty hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFifty_Ici : ContinuousOn fFifty (Set.Ici (21 / 20 : ℝ)) := by
  intro r hr
  change 21 / 20 ≤ r at hr
  exact (hasDerivAt_fFifty (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFifty_pos_of_lt_root {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r < r₀) (hroot : critFifty r₀ = 0) : 0 < deriv fFifty r := by
  rw [(hasDerivAt_fFifty (by linarith : 0 < r)).deriv]
  have hcrit := critFifty_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 48 * critFifty r := by
    have hpos : 0 < (4 * r ^ 48) * (-critFifty r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFifty_neg_of_root_lt {r r₀ : ℝ} (hr : 21 / 20 ≤ r) (hr₀ : 21 / 20 ≤ r₀)
    (h : r₀ < r) (hroot : critFifty r₀ = 0) : deriv fFifty r < 0 := by
  rw [(hasDerivAt_fFifty (by linarith : 0 < r)).deriv]
  have hcrit := critFifty_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 48 * critFifty r < 0 := by
    have hpos : 0 < (4 * r ^ 48) * critFifty r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

theorem exists_twoLevelFifty_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFifty maximizerUpperFifty,
      critFifty r₀ = 0 ∧
      IsMaxOn fFifty (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      ∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFifty r < fFifty r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFifty_root
  have hr₀2 : 21 / 20 ≤ r₀ := by
    have hlow : 21 / 20 ≤ maximizerLowerFifty := by
      norm_num [maximizerLowerFifty]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFifty (Icc (21 / 20 : ℝ) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (21 / 20 : ℝ) r₀)
    · exact continuousOn_fFifty_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFifty_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFifty (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFifty_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 21 / 20 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFifty_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc (21 / 20 : ℝ) r₀ := ⟨hr₀2, le_rfl⟩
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


noncomputable def criticalValueFiftyNum (r : ℝ) : ℝ :=
  99 * r ^ 50 + 9900 * r - 9702

noncomputable def criticalValueFiftyDen (r : ℝ) : ℝ :=
  99 * r ^ 50 + 100 * r + 98

noncomputable def criticalValueFifty (r : ℝ) : ℝ :=
  criticalValueFiftyNum r / criticalValueFiftyDen r

lemma criticalValueFiftyDen_pos {r : ℝ} (hr : 0 ≤ r) :
    0 < criticalValueFiftyDen r := by
  unfold criticalValueFiftyDen
  positivity

lemma fFifty_eq_criticalValueFifty_of_critFifty_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critFifty r = 0) : fFifty r = criticalValueFifty r := by
  have hD : 0 < fFiftyDen r := fFiftyDen_pos hr
  have hB : 0 < criticalValueFiftyDen r := criticalValueFiftyDen_pos hr.le
  change fFiftyNum r / fFiftyDen r = criticalValueFiftyNum r / criticalValueFiftyDen r
  apply (div_eq_div_iff hD.ne' hB.ne').2
  have hid : fFiftyNum r * criticalValueFiftyDen r -
      criticalValueFiftyNum r * fFiftyDen r = 4 * critFifty r := by
    unfold fFiftyNum fFiftyDen criticalValueFiftyNum criticalValueFiftyDen critFifty
    ring
  rw [hroot] at hid
  linarith


lemma hasDerivAt_criticalValueFiftyNum (r : ℝ) :
    HasDerivAt criticalValueFiftyNum (4950 * r ^ 49 + 9900) r := by
  unfold criticalValueFiftyNum
  convert (((hasDerivAt_pow 50 r).const_mul (99 : ℝ)).add
    ((hasDerivAt_id r).const_mul (9900 : ℝ))) |>.sub_const 9702 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFiftyDen (r : ℝ) :
    HasDerivAt criticalValueFiftyDen (4950 * r ^ 49 + 100) r := by
  unfold criticalValueFiftyDen
  convert (((hasDerivAt_pow 50 r).const_mul (99 : ℝ)).add
    ((hasDerivAt_id r).const_mul (100 : ℝ))) |>.add_const 98 using 1 <;>
    norm_num <;> ring

lemma hasDerivAt_criticalValueFifty {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt criticalValueFifty
      (970200 * (-49 * r ^ 50 + 50 * r ^ 49 + 2) / (criticalValueFiftyDen r) ^ 2) r := by
  have hN : HasDerivAt criticalValueFiftyNum (4950 * r ^ 49 + 9900) r :=
    hasDerivAt_criticalValueFiftyNum r
  have hD : HasDerivAt criticalValueFiftyDen (4950 * r ^ 49 + 100) r :=
    hasDerivAt_criticalValueFiftyDen r
  have hne : criticalValueFiftyDen r ≠ 0 := (criticalValueFiftyDen_pos hr).ne'
  have h := hN.div hD hne
  unfold criticalValueFifty
  refine h.congr_deriv ?_
  have hB : 0 < 99 * r ^ 50 + 100 * r + 98 := by positivity
  unfold criticalValueFiftyNum criticalValueFiftyDen
  field_simp [hB.ne']
  ring

lemma strictAntiOn_criticalValueFifty :
    StrictAntiOn criticalValueFifty (Set.Ici (21 / 20 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (21 / 20 : ℝ))
  · intro r hr
    change 21 / 20 ≤ r at hr
    exact (hasDerivAt_criticalValueFifty (by linarith : 0 ≤ r)).continuousAt.continuousWithinAt
  · intro r hr
    rw [interior_Ici] at hr
    change 21 / 20 < r at hr
    have hr0 : 0 ≤ r := by linarith
    rw [(hasDerivAt_criticalValueFifty hr0).deriv]
    have hnum : 970200 * (-49 * r ^ 50 + 50 * r ^ 49 + 2) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) (fifty_negative_numerator_neg hr.le)
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (criticalValueFiftyDen_pos hr0))


noncomputable def maximumLowerFifty : ℝ :=
  13272945966021471238473428343382768042442733418681566 / 10000000000000000000000000000000000000000000000000000
noncomputable def maximumUpperFifty : ℝ :=
  13272945966021471238473428343382768042442733418681567 / 10000000000000000000000000000000000000000000000000000
noncomputable def fiftyWitnessValue : ℝ :=
  13272945966021471238473428343382768042442733418681566 / 10000000000000000000000000000000000000000000000000000
noncomputable def fiftyCap : ℝ := maximumUpperFifty
noncomputable def fiftyPos : ℝ := (fiftyCap + 1) / 2

lemma maximumLowerFifty_le_criticalValueFifty_upper :
    maximumLowerFifty ≤ criticalValueFifty maximizerUpperFifty := by
  norm_num [maximumLowerFifty, criticalValueFifty, criticalValueFiftyNum,
    criticalValueFiftyDen, maximizerUpperFifty]

lemma criticalValueFifty_lower_le_maximumUpperFifty :
    criticalValueFifty maximizerLowerFifty ≤ maximumUpperFifty := by
  norm_num [maximumUpperFifty, criticalValueFifty, criticalValueFiftyNum,
    criticalValueFiftyDen, maximizerLowerFifty]

lemma fFifty_maximizer_value_bounds {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo maximizerLowerFifty maximizerUpperFifty)
    (hroot : critFifty r₀ = 0) :
    maximumLowerFifty ≤ fFifty r₀ ∧ fFifty r₀ ≤ maximumUpperFifty := by
  have hLdom : 21 / 20 ≤ maximizerLowerFifty := by
    norm_num [maximizerLowerFifty]
  have hUdom : 21 / 20 ≤ maximizerUpperFifty := by
    norm_num [maximizerUpperFifty]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  have hrpos : 0 < r₀ := by linarith
  have hid := fFifty_eq_criticalValueFifty_of_critFifty_eq_zero hrpos hroot
  have hlower : criticalValueFifty maximizerUpperFifty ≤ fFifty r₀ := by
    rw [hid]
    exact (strictAntiOn_criticalValueFifty hrdom hUdom hr₀.2).le
  have hupper : fFifty r₀ ≤ criticalValueFifty maximizerLowerFifty := by
    rw [hid]
    exact (strictAntiOn_criticalValueFifty hLdom hrdom hr₀.1).le
  exact ⟨maximumLowerFifty_le_criticalValueFifty_upper.trans hlower,
    hupper.trans criticalValueFifty_lower_le_maximumUpperFifty⟩

theorem exists_twoLevelFifty_unique_maximizer_with_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFifty maximizerUpperFifty,
      critFifty r₀ = 0 ∧
      IsMaxOn fFifty (Set.Ici (21 / 20 : ℝ)) r₀ ∧
      (∀ r ∈ Set.Ici (21 / 20 : ℝ), r ≠ r₀ → fFifty r < fFifty r₀) ∧
      maximumLowerFifty ≤ fFifty r₀ ∧ fFifty r₀ ≤ maximumUpperFifty := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFifty_unique_maximizer
  have hbounds := fFifty_maximizer_value_bounds hr₀ hroot
  exact ⟨r₀, hr₀, hroot, hmax, hunique, hbounds.1, hbounds.2⟩

lemma maximumFifty_value_width :
    maximumUpperFifty - maximumLowerFifty =
      1 / 10000000000000000000000000000000000000000000000000000 := by
  norm_num [maximumUpperFifty, maximumLowerFifty]

lemma fFifty_le_sharpMenuConstant {r : ℝ} (hr : 21 / 20 ≤ r) :
    fFifty r ≤ sharpMenuConstant 3 50 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 50) (c := fFifty r) (by norm_num)
    (q := witnessQ r) (fun i => witnessQ_pos (r := r) (by linarith) i)
    (sum_abs_menuCoeff_fifty_twoLevel_of_cutoff_le hr)

lemma maximumLowerFifty_le_sharpMenuConstant :
    maximumLowerFifty ≤ sharpMenuConstant 3 50 := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFifty_root
  have hLdom : 21 / 20 ≤ maximizerLowerFifty := by
    norm_num [maximizerLowerFifty]
  have hrdom : 21 / 20 ≤ r₀ := hLdom.trans hr₀.1.le
  exact (fFifty_maximizer_value_bounds hr₀ hroot).1.trans
    (fFifty_le_sharpMenuConstant hrdom)

end SafeAgents.Rough.Cap4.ThreeActionFiftyM5

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyM5

set_option maxHeartbeats 16000000

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.HigherExponentWitnessM7
open SafeAgents.Rough.Cap3.SharpBudget


/-- Outside the classified region, the normalized coefficient is at most
`2909/2500`.  On `[20/21, 1]` this follows from monotonicity; on `[1, ∞)`
the coefficient is at most one. -/
noncomputable def capNormFiftySign (t : ℝ) : ℝ :=
  9604 * t ^ 100 - 10000 * t ^ 99 - 396 * t ^ 50 - 2500 * t + 2401

lemma hasDerivAt_capNormFiftySign (t : ℝ) :
    HasDerivAt capNormFiftySign
      (960400 * t ^ 99 - 990000 * t ^ 98 - 19800 * t ^ 49 - 2500) t := by
  unfold capNormFiftySign
  convert (((((hasDerivAt_pow 100 t).const_mul (9604 : ℝ)).sub
    ((hasDerivAt_pow 99 t).const_mul (10000 : ℝ))).sub
    ((hasDerivAt_pow 50 t).const_mul (396 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (2500 : ℝ))) |>.add_const 2401 using 1 <;>
    norm_num <;> ring

lemma capNormFiftySignDeriv_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    960400 * t ^ 99 - 990000 * t ^ 98 - 19800 * t ^ 49 - 2500 < 0 := by
  have hpow : t ^ 99 ≤ t ^ 98 := by
    rw [show 99 = 98 + 1 by norm_num, pow_succ]
    nlinarith [pow_nonneg ht0 98]
  have h47 := pow_nonneg ht0 49
  have h94 := pow_nonneg ht0 98
  nlinarith

lemma strictAntiOn_capNormFiftySign :
    StrictAntiOn capNormFiftySign (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFiftySign t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_capNormFiftySign t).deriv]
    exact capNormFiftySignDeriv_neg (by linarith [ht.1]) ht.2.le

lemma capNormFiftySign_endpoint_neg :
    capNormFiftySign (20 / 21 : ℝ) < 0 := by
  norm_num [capNormFiftySign]

lemma hasDerivAt_capNormFifty {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt capNormFifty
      (2 * t ^ 48 * capNormFiftySign t /
        ((1 + 2 * t ^ 50) ^ 2 * (1 + 2 * t ^ 49) ^ 2)) t := by
  have hA : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 50) (100 * t ^ 49) t := by
    convert ((hasDerivAt_pow 50 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hB : HasDerivAt (fun x : ℝ => 1 + 2 * x ^ 49) (98 * t ^ 48) t := by
    convert ((hasDerivAt_pow 49 t).const_mul (2 : ℝ)).const_add 1 using 1 <;>
      norm_num <;> ring
  have hA0 : 1 + 2 * t ^ 50 ≠ 0 := by positivity
  have hB0 : 1 + 2 * t ^ 49 ≠ 0 := by positivity
  have h₁ := (hasDerivAt_const t (50 : ℝ)).div hA hA0
  have h₂ := (hasDerivAt_const t (49 : ℝ)).div hB hB0
  have h := h₁.sub h₂
  unfold capNormFifty
  refine h.congr_deriv ?_
  unfold capNormFiftySign
  field_simp [hA0, hB0]
  ring

lemma strictAntiOn_capNormFifty_Icc :
    StrictAntiOn capNormFifty (Icc (20 / 21 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (20 / 21 : ℝ) 1)
  · intro t ht
    exact (hasDerivAt_capNormFifty (by linarith [ht.1] :
      0 ≤ t)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [(hasDerivAt_capNormFifty ht0).deriv]
    have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    have hsign : capNormFiftySign t < 0 :=
      (strictAntiOn_capNormFiftySign hleft hmem ht.1).trans
        capNormFiftySign_endpoint_neg
    have htpos : 0 < t := by linarith [ht.1]
    have hA : 0 < 1 + 2 * t ^ 50 := by positivity
    have hB : 0 < 1 + 2 * t ^ 49 := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t ^ 48) hsign)
      (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hB))

lemma capNormFifty_endpoint_le_complementCap :
    capNormFifty (20 / 21 : ℝ) ≤ 2909 / 2500 := by
  norm_num [capNormFifty]

lemma capNormFifty_le_one_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    capNormFifty t ≤ 1 := by
  have ht0 : 0 ≤ t := by linarith
  have hA : 0 < 1 + 2 * t ^ 50 := by positivity
  have hB : 0 < 1 + 2 * t ^ 49 := by positivity
  have hg : capNormFifty t =
      (1 + 100 * t ^ 49 - 98 * t ^ 50) /
        ((1 + 2 * t ^ 50) * (1 + 2 * t ^ 49)) := by
    unfold capNormFifty
    field_simp [hA.ne', hB.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hA hB)]
  have hbracket : 0 ≤ 2 * t ^ 50 + 50 * t - 49 := by
    nlinarith [pow_nonneg ht0 50]
  have hfactor : (1 + 2 * t ^ 50) * (1 + 2 * t ^ 49) -
      (1 + 100 * t ^ 49 - 98 * t ^ 50) =
      2 * t ^ 49 * (2 * t ^ 50 + 50 * t - 49) := by ring
  have hnonneg : 0 ≤ (1 + 2 * t ^ 50) * (1 + 2 * t ^ 49) -
      (1 + 100 * t ^ 49 - 98 * t ^ 50) := by
    rw [hfactor]
    exact mul_nonneg (by positivity) hbracket
  linarith

lemma capNormFifty_le_complementCap {t : ℝ} (ht : 20 / 21 ≤ t) :
    capNormFifty t ≤ 2909 / 2500 := by
  by_cases ht1 : t ≤ 1
  · have hmem : t ∈ Icc (20 / 21 : ℝ) 1 := ⟨ht, ht1⟩
    have hleft : (20 / 21 : ℝ) ∈ Icc (20 / 21 : ℝ) 1 := by norm_num
    exact (strictAntiOn_capNormFifty_Icc.antitoneOn hleft hmem ht).trans
      capNormFifty_endpoint_le_complementCap
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    exact (capNormFifty_le_one_of_one_le ht1').trans
      (by norm_num : (1 : ℝ) ≤ 2909 / 2500)


lemma one_le_fiftyPos : 1 ≤ fiftyPos := by
  norm_num [fiftyPos, fiftyCap, maximumUpperFifty]

lemma complementCap_le_fiftyPos : 2909 / 2500 ≤ fiftyPos := by
  norm_num [fiftyPos, fiftyCap, maximumUpperFifty]

lemma one_add_negFifty_le_fiftyPos : 1 + 17 / 125 ≤ fiftyPos := by
  norm_num [fiftyPos, fiftyCap, maximumUpperFifty]

lemma capNormFifty_le_fiftyPos {t : ℝ} (ht : 0 ≤ t) :
    capNormFifty t ≤ fiftyPos := by
  by_cases hsmall : t ≤ 20 / 21
  · by_cases hzero : t = 0
    · subst t
      have h0 : capNormFifty 0 = 1 := by norm_num [capNormFifty]
      rw [h0]
      exact one_le_fiftyPos
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
      obtain ⟨r₀, _hr₀, _hroot, hmax, _hunique, _hlower, hup⟩ :=
        exists_twoLevelFifty_unique_maximizer_with_value_bounds
      have hmem : 1 / t ∈ Set.Ici (21 / 20 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ htpos]
        nlinarith [hsmall, htpos]
      have hle : fFifty (1 / t) ≤ fFifty r₀ := hmax hmem
      rw [fFifty_inv_eq_capNormFifty htpos] at hle
      have hup' : fFifty r₀ ≤ fiftyCap := by simpa [fiftyCap] using hup
      dsimp [fiftyPos]
      linarith
  · have hlarge : 20 / 21 ≤ t := le_of_not_ge hsmall
    exact (capNormFifty_le_complementCap hlarge).trans complementCap_le_fiftyPos


lemma power_mean_fifty_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u ^ 49 + v ^ 49) ^ 50 ≤ 2 * (u ^ 50 + v ^ 50) ^ 49 := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![1 / 2, 1 / 2] ![u ^ 49, v ^ 49]
    (by intro i hi; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])
    (by intro i hi; fin_cases i <;> simp [hu, hv])
    (p := (50 : ℝ) / 49) (by norm_num)
  norm_num [Fin.sum_univ_two] at h
  have hupow : (u ^ 49) ^ ((50 : ℝ) / 49) = u ^ 50 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num [Real.rpow_natCast]
  have hvpow : (v ^ 49) ^ ((50 : ℝ) / 49) = v ^ 50 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
    norm_num [Real.rpow_natCast]
  rw [hupow, hvpow] at h
  let A : ℝ := 1 / 2 * u ^ 49 + 1 / 2 * v ^ 49
  let B : ℝ := 1 / 2 * u ^ 50 + 1 / 2 * v ^ 50
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAB : A ^ ((50 : ℝ) / 49) ≤ B := by exact h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hAB 49
  have hleft : (A ^ ((50 : ℝ) / 49)) ^ (49 : ℕ) = A ^ (50 : ℕ) := by
    rw [← Real.rpow_mul_natCast hA]
    norm_num [Real.rpow_natCast]
  rw [hleft] at hpow
  dsimp [A, B] at hpow
  rw [show 1 / 2 * u ^ 49 + 1 / 2 * v ^ 49 = (u ^ 49 + v ^ 49) / 2 by ring,
    show 1 / 2 * u ^ 50 + 1 / 2 * v ^ 50 = (u ^ 50 + v ^ 50) / 2 by ring,
    div_pow, div_pow] at hpow
  norm_num at hpow
  linarith

variable {A : Type} [DecidableEq A]

lemma menuCoeff_fifty_eq_normalized {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 50 q a =
      50 / (∑ b ∈ t, (q a / q b) ^ 50) -
        49 / (∑ b ∈ t, (q a / q b) ^ 49) := by
  have hZ₁₀pos : 0 < ∑ b ∈ t, q b ^ (-49 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁pos : 0 < ∑ b ∈ t, q b ^ (-50 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hN₁₀pos : 0 < ∑ b ∈ t, (q a / q b) ^ 49 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hN₁₁pos : 0 < ∑ b ∈ t, (q a / q b) ^ 50 :=
    sum_pos (fun b hb => pow_pos (div_pos (hq a ha) (hq b hb)) _) ht
  have hpow₁₀ (b : A) (hb : b ∈ t) : q b ^ (-49 : ℝ) = ((q b) ^ 49)⁻¹ := by
    rw [show (-49 : ℝ) = -((49 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hpow₁₁ (b : A) (hb : b ∈ t) : q b ^ (-50 : ℝ) = ((q b) ^ 50)⁻¹ := by
    rw [show (-50 : ℝ) = -((50 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hN₁₀ : (∑ b ∈ t, (q a / q b) ^ 49) =
      q a ^ 49 * ∑ b ∈ t, q b ^ (-49 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 49) = ∑ b ∈ t, q a ^ 49 * ((q b) ^ 49)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 49 * ∑ b ∈ t, ((q b) ^ 49)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 49 * ∑ b ∈ t, q b ^ (-49 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₀ b hb).symm)
  have hN₁₁ : (∑ b ∈ t, (q a / q b) ^ 50) =
      q a ^ 50 * ∑ b ∈ t, q b ^ (-50 : ℝ) := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 50) = ∑ b ∈ t, q a ^ 50 * ((q b) ^ 50)⁻¹ := by
        apply sum_congr rfl
        intro b hb
        rw [div_pow, div_eq_mul_inv]
      _ = q a ^ 50 * ∑ b ∈ t, ((q b) ^ 50)⁻¹ := by rw [Finset.mul_sum]
      _ = q a ^ 50 * ∑ b ∈ t, q b ^ (-50 : ℝ) := by
        congr 1
        exact sum_congr rfl (fun b hb => (hpow₁₁ b hb).symm)
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  rw [hN₁₀, hN₁₁]
  field_simp [hZ₁₀pos.ne', hZ₁₁pos.ne', hN₁₀pos.ne', hN₁₁pos.ne']
  rw [hpow₁₀ a ha, hpow₁₁ a ha]
  field_simp [(hq a ha).ne']

/-- The exponent-fifty coefficient using only the other entries' ratios. -/
lemma menuCoeff_fifty_eq_normalized_erase {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 50 q a =
      50 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50) -
        49 / (1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49) := by
  classical
  have hsum₁₀ : (∑ b ∈ t, (q a / q b) ^ 49) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 49) =
          (q a / q a) ^ 49 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 49) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 49 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum₁₁ : (∑ b ∈ t, (q a / q b) ^ 50) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 50) =
          (q a / q a) ^ 50 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 :=
        (add_sum_erase t (fun b => (q a / q b) ^ 50) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 50 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hcoeff := menuCoeff_fifty_eq_normalized ht hq ha
  rwa [hsum₁₁, hsum₁₀] at hcoeff

/-- Every exponent-fifty coefficient on at most three actions is at most
`fiftyPos`. -/
lemma menuCoeff_fifty_le_fiftyPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 50 q a ≤ fiftyPos := by
  classical
  rw [menuCoeff_fifty_eq_normalized_erase ht hq ha]
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  simpa [capNormFifty] using
    (SafeAgents.Rough.Cap3.PowerMeanPropagation.M9.normalized_pos_sum_le_of_power_mean_general
      (A := A) (s := t.erase a) (f := fun b => q a / q b) (n := 49) (c := fiftyPos)
      (by norm_num) hcardErase hratio
      (fun u v hu hv => power_mean_fifty_two hu hv)
      (fun u hu => by simpa [capNormFifty] using capNormFifty_le_fiftyPos hu))

end SafeAgents.Rough.Cap4.ThreeActionFiftyM5

namespace SafeAgents.Rough.Cap4.ThreeActionFiftyM5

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
    q a₀ ≤ (∑ a ∈ t, q a ^ (-49 : ℝ)) / (∑ a ∈ t, q a ^ (-50 : ℝ)) := by
  have hZ₁₁ : 0 < ∑ a ∈ t, q a ^ (-50 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-50 : ℝ) ≤ q a ^ (-49 : ℝ) := by
    intro a ha
    rw [show (-49 : ℝ) = 1 + (-50) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₁₁).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

lemma menuCoeff_fifty_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 50 q a =
      (q a ^ (-50 : ℝ) / (∑ b ∈ t, q b ^ (-50 : ℝ))) *
        (50 - 49 * q a / ((∑ b ∈ t, q b ^ (-49 : ℝ)) /
          (∑ b ∈ t, q b ^ (-50 : ℝ)))) := by
  have hZ₁₀ : 0 < ∑ b ∈ t, q b ^ (-49 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₁₁ : 0 < ∑ b ∈ t, q b ^ (-50 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-49 : ℝ) = q a * q a ^ (-50 : ℝ) := by
    rw [show (-49 : ℝ) = 1 + (-50) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁₀.ne', hZ₁₁.ne']
  rw [hpow]
  ring

/-- The scalar negative-part estimate follows from Bernoulli's inequality,
with the tangent point `x = (50/49)^2`. -/
lemma bernoulliFifty_left_identity (x : ℝ) :
    (49 / 50 : ℝ) ^ 99 * ((50 / 49 : ℝ) ^ 2) ^ 50 *
      (1 + 50 * (x / ((50 / 49 : ℝ) ^ 2) - 1)) = 49 * x - 50 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma bernoulliFifty_right_identity (x : ℝ) :
    (49 / 50 : ℝ) ^ 99 * ((50 / 49 : ℝ) ^ 2) ^ 50 *
      (x / ((50 / 49 : ℝ) ^ 2)) ^ 50 =
    (49 / 50 : ℝ) ^ 99 * x ^ 50 := by
  norm_num [div_pow, ← pow_mul]
  ring

lemma rpow_neg_fifty_mul_le {x : ℝ} (hx : 50 / 49 ≤ x) :
    x ^ (-50 : ℝ) * (49 * x - 50) ≤ (49 / 50 : ℝ) ^ 99 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-50 : ℝ) = (x ^ (50 : ℕ))⁻¹ := by
    rw [show (-50 : ℝ) = -((50 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (50 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  have ha0 : 0 ≤ x / ((50 / 49 : ℝ) ^ 2) := by positivity
  have ha : -1 ≤ x / ((50 / 49 : ℝ) ^ 2) := by linarith
  have hbern := one_add_mul_sub_le_pow ha 50
  have hM : 0 ≤ (49 / 50 : ℝ) ^ 99 * ((50 / 49 : ℝ) ^ 2) ^ 50 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbern hM
  simp only [Nat.cast_ofNat] at hmul
  rw [bernoulliFifty_left_identity, bernoulliFifty_right_identity] at hmul
  exact hmul


lemma neg_menuCoeff_fifty_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 50 q a ≤ (49 / 50) ^ 99 := by
  let Z₁₀ : ℝ := ∑ b ∈ t, q b ^ (-49 : ℝ)
  let Z₁₁ : ℝ := ∑ b ∈ t, q b ^ (-50 : ℝ)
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
  have hZ₁₁min : q a₀ ^ (-50 : ℝ) ≤ Z₁₁ := by
    dsimp [Z₁₁]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 50 q a =
      (q a ^ (-50 : ℝ) / Z₁₁) * (50 - 49 * q a / μ) := by
    dsimp [μ, Z₁₀, Z₁₁]
    exact menuCoeff_fifty_eq_ratio ht hq ha
  have hM : 0 ≤ (49 / 50 : ℝ) ^ 99 := by positivity
  by_cases hc : 0 ≤ menuCoeff t 50 q a
  · linarith
  have hcneg : menuCoeff t 50 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-50 : ℝ) / Z₁₁ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₁₁
  have hbracket : 50 - 49 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-50 : ℝ) / Z₁₁) * (50 - 49 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (50 : ℝ) / 49 < q a / μ := by
    have h1 : 50 < (49 * q a) / μ := by linarith [hbracket]
    have h2 : 50 * μ < 49 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 50 / 49 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-50 : ℝ) = q a₀ ^ (-50 : ℝ) * x ^ (-50 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-50 : ℝ) / Z₁₁ ≤ x ^ (-50 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₁₁).2
    have hmul := mul_le_mul_of_nonneg_right hZ₁₁min
      (Real.rpow_nonneg hx0.le (-50 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : 49 * q a / q a₀ - 50 = 49 * x - 50 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-50 : ℝ) / Z₁₁) * (50 - 49 * q a / μ)) =
        (q a ^ (-50 : ℝ) / Z₁₁) * (49 * q a / μ - 50) := by ring
    _ ≤ (q a ^ (-50 : ℝ) / Z₁₁) * (49 * q a / q a₀ - 50) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 49 * q a / μ = 49 * (q a / μ) := by ring
      have h2q0 : 49 * q a / q a₀ = 49 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-50 : ℝ) / Z₁₁) * (49 * x - 50) := by rw [hfactor]
    _ ≤ x ^ (-50 : ℝ) * (49 * x - 50) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ (49 / 50) ^ 99 := rpow_neg_fifty_mul_le hx

lemma neg_fifty_constant_le_17_125 : (49 / 50 : ℝ) ^ 99 ≤ 17 / 125 := by
  norm_num

lemma sum_abs_menuCoeff_fifty_le_fiftyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 50 q a|) ≤ fiftyCap := by
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image t q ht
  have heq : 2 * fiftyPos - 1 = fiftyCap := by
    dsimp [fiftyPos]
    ring
  rw [← heq]
  exact SafeAgents.Rough.Cap4.ThreeActionExactM10.sum_abs_le_two_mul_sub_one_of_card_le_three
    (fun a => menuCoeff t 50 q a) ht hcard (sum_menuCoeff ht hq)
    (P := fiftyPos) (N := 17 / 125) (by norm_num)
    (fun a ha => menuCoeff_fifty_le_fiftyPos ht hcard hq ha)
    (fun a ha => (neg_menuCoeff_fifty_le ht hq ha₀ hmin ha).trans
      neg_fifty_constant_le_17_125)
    one_le_fiftyPos one_add_negFifty_le_fiftyPos

lemma menuMeanBound_fin_three_fifty_fiftyCap :
    MenuMeanBound (Fin 3) 3 50 fiftyCap := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fifty_le_fiftyCap ht hcard hq

lemma universalMenuBound_three_fifty_fiftyCap :
    UniversalMenuBound 3 50 fiftyCap := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_fifty_le_fiftyCap ht hcard hq

lemma sharpMenuConstant_three_fifty_le_fiftyCap :
    sharpMenuConstant 3 50 ≤ fiftyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_fifty_fiftyCap

noncomputable def fiftyRationalWitnessValue : ℝ := fFifty maximizerUpperFifty

lemma sum_abs_menuCoeff_fifty_twoLevel_maximizerUpper :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 50
      (witnessQ maximizerUpperFifty) a|) = fiftyRationalWitnessValue := by
  rw [sum_abs_menuCoeff_fifty_twoLevel_of_cutoff_le
    (by norm_num [maximizerUpperFifty] : 21 / 20 ≤ maximizerUpperFifty)]
  rfl

lemma fiftyRationalWitnessValue_le_sharpMenuConstant :
    fiftyRationalWitnessValue ≤ sharpMenuConstant 3 50 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := 3) (by norm_num) (s := 50) (c := fiftyRationalWitnessValue) (by norm_num)
    (q := witnessQ maximizerUpperFifty)
    (fun i => witnessQ_pos (by norm_num [maximizerUpperFifty]) i)
    sum_abs_menuCoeff_fifty_twoLevel_maximizerUpper

lemma fiftyWitnessValue_le_fiftyRationalWitnessValue :
    fiftyWitnessValue ≤ fiftyRationalWitnessValue := by
  norm_num [fiftyWitnessValue, maximumLowerFifty, fiftyRationalWitnessValue,
    fFifty, fFiftyNum, fFiftyDen, maximizerUpperFifty]

lemma fiftyWitnessValue_le_sharpMenuConstant :
    fiftyWitnessValue ≤ sharpMenuConstant 3 50 :=
  fiftyWitnessValue_le_fiftyRationalWitnessValue.trans
    fiftyRationalWitnessValue_le_sharpMenuConstant

theorem sharpMenuConstant_three_fifty_bracket_fiftyCap :
    fiftyWitnessValue ≤ sharpMenuConstant 3 50 ∧
      sharpMenuConstant 3 50 ≤ fiftyCap :=
  ⟨fiftyWitnessValue_le_sharpMenuConstant, sharpMenuConstant_three_fifty_le_fiftyCap⟩

lemma fiftyCap_bracket_width :
    fiftyCap - fiftyWitnessValue =
      1 / 10000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyCap, fiftyWitnessValue, maximumUpperFifty, maximumLowerFifty]

lemma fiftyCap_bracket_width_lt :
    fiftyCap - fiftyWitnessValue <
      1 / 1000000000000000000000000000000000000000000000000000 := by
  rw [fiftyCap_bracket_width]
  norm_num

lemma fiftyCap_eq_explicit :
    fiftyCap = 13272945966021471238473428343382768042442733418681567 / 10000000000000000000000000000000000000000000000000000 := by
  rfl

lemma fiftyPos_eq_explicit :
    fiftyPos = 23272945966021471238473428343382768042442733418681567 / 20000000000000000000000000000000000000000000000000000 := by
  norm_num [fiftyPos, fiftyCap, maximumUpperFifty]

lemma fiftyCap_lt_four_thirds : fiftyCap < 4 / 3 := by
  norm_num [fiftyCap, maximumUpperFifty]

lemma sharpMenuConstant_three_fifty_lt_four_thirds :
    sharpMenuConstant 3 50 < 4 / 3 :=
  sharpMenuConstant_three_fifty_le_fiftyCap.trans_lt fiftyCap_lt_four_thirds

/-- The finite-menu cap with its rational endpoint displayed explicitly. -/
lemma menuMeanBound_fin_three_fifty_explicit :
    MenuMeanBound (Fin 3) 3 50
      (13272945966021471238473428343382768042442733418681567 / 10000000000000000000000000000000000000000000000000000 : ℝ) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have h := sum_abs_menuCoeff_fifty_le_fiftyCap (A := Fin 3) ht hcard hq
  norm_num [fiftyCap, maximumUpperFifty] at h ⊢
  exact h

/-- The sharp-constant bracket with both rational endpoints displayed. -/
theorem sharpMenuConstant_three_fifty_bracket_explicit :
    (13272945966021471238473428343382768042442733418681566 / 10000000000000000000000000000000000000000000000000000 : ℝ) ≤
        sharpMenuConstant 3 50 ∧
      sharpMenuConstant 3 50 ≤
        13272945966021471238473428343382768042442733418681567 / 10000000000000000000000000000000000000000000000000000 := by
  simpa only [fiftyWitnessValue, fiftyCap, maximumLowerFifty, maximumUpperFifty] using
    sharpMenuConstant_three_fifty_bracket_fiftyCap

end SafeAgents.Rough.Cap4.ThreeActionFiftyM5
